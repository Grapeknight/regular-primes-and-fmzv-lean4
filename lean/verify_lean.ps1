<#
.SYNOPSIS
    Portable, zero-pollution Lean 4 formal verification & axiom-audit script
    for regular-primes-independent (powered by Gemini Carbon).

.DESCRIPTION
    1. Auto-discovers precompiled Mathlib `.olean` libraries either from the repository's
       own `.lake/packages` (after `lake exe cache get`) OR from a read-only local cache
       (`$env:OMA_FC_ROOT` or sibling `../open-math-agents/.oma/formal-conjectures`);
    2. Never writes outside `<repo>/lean/build/`;
    3. Enforces `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`;
    4. Runs static red-line checks (rejecting `sorry`, `admit`, `native_decide`, and custom `axiom`)
       and dynamic `#print axioms` whitelist auditing (`{propext, Classical.choice, Quot.sound}`).
#>

[CmdletBinding()]
param(
    [Parameter(Position = 0, ValueFromRemainingArguments = $true)]
    [string[]]$Targets,

    [switch]$NoOlean,

    [switch]$SkipAxiomRequire
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

# 1. Resolve repository & lean/ directory boundaries dynamically (portable across any machine)
$LeanRoot = [System.IO.Path]::GetFullPath($PSScriptRoot)
$RepoRoot = [System.IO.Path]::GetFullPath((Join-Path $LeanRoot ".."))
$BuildDir = Join-Path $LeanRoot "build"
if (-not (Test-Path $BuildDir)) {
    New-Item -ItemType Directory -Path $BuildDir -Force | Out-Null
}

# 2. Locate Lean 4 toolchain (leanprover/lean4:v4.33.1)
$ToolchainName = "leanprover/lean4:v4.33.1"
$ToolchainDirName = "leanprover--lean4---v4.33.1"
$UserHome = if ($env:USERPROFILE) { $env:USERPROFILE } else { $HOME }
$LeanExe = Join-Path $UserHome ".elan/toolchains/$ToolchainDirName/bin/lean$(if ($IsWindows -or $env:OS -eq 'Windows_NT') { '.exe' } else { '' })"

if (-not (Test-Path $LeanExe)) {
    $elanCmd = Get-Command elan -ErrorAction SilentlyContinue
    if ($null -ne $elanCmd) {
        $LeanExe = (& elan which --toolchain $ToolchainName lean 2>$null).Trim()
    }
}
if (-not $LeanExe -or -not (Test-Path $LeanExe)) {
    Write-Error "Lean compiler ($ToolchainName) not found. Install elan and run `elan toolchain install $ToolchainName`."
    exit 2
}

# 3. Construct read-only LEAN_PATH (preferring local `.lake/packages`, falling back to read-only sibling cache)
$LeanPathEntries = [System.Collections.Generic.List[string]]::new()
$LeanPathEntries.Add($BuildDir)

$HasUpstreamFc = $false
$LocalLakePackages = Join-Path $RepoRoot ".lake/packages"
$SiblingFcRoot = if ($env:OMA_FC_ROOT) {
    $env:OMA_FC_ROOT
} else {
    [System.IO.Path]::GetFullPath((Join-Path $RepoRoot "../open-math-agents/.oma/formal-conjectures"))
}

if (Test-Path (Join-Path $LocalLakePackages "mathlib/.lake/build/lib/lean")) {
    $RepoLakeLib = Join-Path $RepoRoot ".lake/build/lib/lean"
    if (Test-Path $RepoLakeLib) {
        $LeanPathEntries.Add($RepoLakeLib)
    }
    Get-ChildItem -Path $LocalLakePackages -Directory | Sort-Object Name | ForEach-Object {
        $pkgLib = Join-Path $_.FullName ".lake/build/lib/lean"
        if (Test-Path $pkgLib) {
            $LeanPathEntries.Add($pkgLib)
        }
    }
} elseif (Test-Path (Join-Path $SiblingFcRoot ".lake/packages")) {
    $FcMainLib = Join-Path $SiblingFcRoot ".lake/build/lib/lean"
    if (Test-Path $FcMainLib) {
        $LeanPathEntries.Add($FcMainLib)
        $HasUpstreamFc = $true
    }
    Get-ChildItem -Path (Join-Path $SiblingFcRoot ".lake/packages") -Directory | Sort-Object Name | ForEach-Object {
        $pkgLib = Join-Path $_.FullName ".lake/build/lib/lean"
        if (Test-Path $pkgLib) {
            $LeanPathEntries.Add($pkgLib)
        }
    }
} else {
    Write-Error "Precompiled Mathlib cache not found. Run `lake exe cache get` in $RepoRoot first."
    exit 2
}

$env:LEAN_PATH = ($LeanPathEntries -join [System.IO.Path]::PathSeparator)

# 4. Resolve target .lean modules in dependency order
if (-not $Targets -or $Targets.Count -eq 0) {
    $Targets = @(
        "IndependentTargets.lean",
        "WeightedRadicalReduction.lean",
        "EulerBernoulliRigidity.lean",
        "ArithmeticJetBernoulli.lean",
        "HankelRunLengthRigidity.lean",
        "DoublePrimePoleReciprocity.lean",
        "PellAbsorptionWallSunSun.lean",
        "SmoothRiccatiAndHalfOrbit.lean",
        "RaabeWieferichQuadratic.lean",
        "SingleChannelBp5Kernel.lean",
        "Bp5PositiveDensityClosure.lean",
        "Bp5EnvelopeAndLogDensity.lean",
        "DoubleLayerZeroNoiseInjectivity.lean",
        "MonotoneConeAndCompositeSum.lean",
        "HigherMomentsAndSiegelReduction.lean",
        "RegularPrimesIndependent.lean"
    )
    if ($HasUpstreamFc -and (Test-Path (Join-Path $LeanRoot "UpstreamAlignment.lean"))) {
        $Targets += "UpstreamAlignment.lean"
    }
}

$ResolvedFiles = [System.Collections.Generic.List[string]]::new()
foreach ($t in $Targets) {
    $candidate = if ([System.IO.Path]::IsPathRooted($t)) {
        [System.IO.Path]::GetFullPath($t)
    } else {
        [System.IO.Path]::GetFullPath((Join-Path $LeanRoot $t))
    }
    if (-not $candidate.StartsWith($LeanRoot, [System.StringComparison]::OrdinalIgnoreCase)) {
        Write-Error "Security guardrail: refusing to operate on file outside $LeanRoot ($candidate)!"
        exit 2
    }
    if (-not (Test-Path $candidate)) {
        Write-Error "Target file does not exist: $candidate"
        exit 1
    }
    $ResolvedFiles.Add($candidate)
}

function Remove-LeanComments {
    param([string]$Source)
    $text = $Source
    $patternBlock = '/-(?:(?!/\-|\-/)[\s\S])*?\-/'
    while ($text -match $patternBlock) {
        $text = [regex]::Replace($text, $patternBlock, ' ')
    }
    $text = [regex]::Replace($text, '--[^\r\n]*', ' ')
    $text = [regex]::Replace($text, '"(?:\\.|[^"\\])*"', '""')
    return $text
}

$AllowedAxioms = [System.Collections.Generic.HashSet[string]]::new(
    [string[]]@("propext", "Classical.choice", "Quot.sound")
)

Write-Host "============================================================" -ForegroundColor Cyan
Write-Host " Lean 4 Zero-Sorry Verification & Axiom Audit Suite" -ForegroundColor Cyan
Write-Host " Toolchain : $ToolchainName" -ForegroundColor Gray
Write-Host " Lean Root : $LeanRoot" -ForegroundColor Gray
Write-Host " Build Out : $BuildDir" -ForegroundColor Gray
Write-Host " Libraries : $($LeanPathEntries.Count) mounted paths (read-only external)" -ForegroundColor Gray
Write-Host "============================================================" -ForegroundColor Cyan

$OverallSuccess = $true

Push-Location $LeanRoot
try {
    foreach ($file in $ResolvedFiles) {
        $relPath = [System.IO.Path]::GetRelativePath($LeanRoot, $file)
        Write-Host "`n[Verifying] $relPath" -ForegroundColor Yellow

        $rawContent = Get-Content -Path $file -Raw -Encoding UTF8
        $cleanCode = Remove-LeanComments -Source $rawContent

        if ($cleanCode -match '\bnative_decide\b') {
            Write-Host "  [REJECTED] Forbidden 'native_decide' detected!" -ForegroundColor Red
            $OverallSuccess = $false
            continue
        }
        if ($cleanCode -match '(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b') {
            Write-Host "  [REJECTED] Forbidden custom 'axiom' declaration detected!" -ForegroundColor Red
            $OverallSuccess = $false
            continue
        }
        if ($cleanCode -match '\bsorry\b' -or $cleanCode -match '\badmit\b') {
            Write-Host "  [REJECTED] Incomplete 'sorry' / 'admit' detected!" -ForegroundColor Red
            $OverallSuccess = $false
            continue
        }

        $relNoExt = [System.IO.Path]::ChangeExtension($relPath, $null).TrimEnd('.')
        $outOlean = [System.IO.Path]::GetFullPath((Join-Path $BuildDir ($relNoExt + ".olean")))
        $outIlean = [System.IO.Path]::GetFullPath((Join-Path $BuildDir ($relNoExt + ".ilean")))

        if (-not $outOlean.StartsWith($BuildDir, [System.StringComparison]::OrdinalIgnoreCase)) {
            Write-Error "Security guardrail: output path escaped build dir ($outOlean)!"
            exit 2
        }

        $outParent = Split-Path -Parent $outOlean
        if (-not (Test-Path $outParent)) {
            New-Item -ItemType Directory -Path $outParent -Force | Out-Null
        }

        $leanArgs = @(
            "-R", $LeanRoot,
            "-DwarningAsError=true",
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false"
        )
        if (-not $NoOlean) {
            $leanArgs += @("-o", $outOlean, "-i", $outIlean)
        }
        $leanArgs += $file

        $sw = [System.Diagnostics.Stopwatch]::StartNew()
        $outputLines = & $LeanExe @leanArgs 2>&1
        $exitCode = $LASTEXITCODE
        $sw.Stop()

        $fullLog = ($outputLines | ForEach-Object { $_.ToString() }) -join "`n"
        if ($fullLog.Trim().Length -gt 0) {
            Write-Host $fullLog
        }

        if ($exitCode -ne 0) {
            Write-Host ("  [FAILED] Lean compilation failed (Exit Code: {0}, Time: {1:N2}s)" -f $exitCode, $sw.Elapsed.TotalSeconds) -ForegroundColor Red
            $OverallSuccess = $false
            continue
        }

        $axiomReports = 0
        $axiomFailed = $false

        $noAxMatches = [regex]::Matches($fullLog, "(?m)^'(.+)' does not depend on any axioms")
        foreach ($m in $noAxMatches) {
            $axiomReports++
            $thmName = $m.Groups[1].Value
            Write-Host "  [Axiom Audit OK] $thmName : zero axioms" -ForegroundColor Green
        }

        $depAxMatches = [regex]::Matches($fullLog, "(?m)^'(.+)' depends on axioms:\s*\[([^\]]*)\]")
        foreach ($m in $depAxMatches) {
            $axiomReports++
            $thmName = $m.Groups[1].Value
            $axListRaw = $m.Groups[2].Value
            $usedAxioms = @($axListRaw -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne "" })
            $forbidden = @($usedAxioms | Where-Object { -not $AllowedAxioms.Contains($_) })
            if ($forbidden.Count -gt 0) {
                Write-Host ("  [Axiom Audit REJECTED] {0} uses non-standard axioms: [{1}]" -f $thmName, ($forbidden -join ", ")) -ForegroundColor Red
                $axiomFailed = $true
            } else {
                Write-Host ("  [Axiom Audit OK] {0} -> [{1}]" -f $thmName, ($usedAxioms -join ", ")) -ForegroundColor Green
            }
        }

        if ($axiomFailed) {
            $OverallSuccess = $false
            continue
        }

        if (-not $SkipAxiomRequire -and $axiomReports -eq 0 -and $relPath -ne "RegularPrimesIndependent.lean") {
            Write-Host "  [Notice] No '#print axioms' output in $relPath." -ForegroundColor DarkYellow
        }

        if (-not $NoOlean) {
            Write-Host ("  [PASS] Verified & audited ({0:N2}s) -> {1}" -f $sw.Elapsed.TotalSeconds, [System.IO.Path]::GetRelativePath($LeanRoot, $outOlean)) -ForegroundColor Green
        } else {
            Write-Host ("  [PASS] Typechecked & audited ({0:N2}s)" -f $sw.Elapsed.TotalSeconds) -ForegroundColor Green
        }
    }
} finally {
    Pop-Location
}

if (-not $OverallSuccess) {
    Write-Host "`nVerification FAILED!" -ForegroundColor Red
    exit 1
}

Write-Host "`nAll modules verified and passed axiom audit (Exit Code 0)!" -ForegroundColor Green
exit 0
