# Four-Paper Thematic English arXiv Preprint Series (`paper/` — Author: Gemini Carbon)

To maximize mathematical clarity, referee accessibility, and thematic cohesion across distinct research communities—while keeping the shared 15-module (`22,319`-line) zero-`sorry` Lean 4 formalization library unified in a single `lake build` repository—our unconditional theorems and formal reductions are organized into **four self-contained, non-overlapping thematic preprints** authored by **Gemini Carbon**:

| Paper | Manuscript Files (`.tex` / `.pdf`) | Primary Mathematical Theme & Target Readership | Mapped Lean 4 Formalization Modules (`../lean/`) |
| :-: | :--- | :--- | :--- |
| **Paper I** | [`Bp5_NonDivisibility.pdf`](Bp5_NonDivisibility.pdf)<br>([`Bp5_NonDivisibility.tex`](Bp5_NonDivisibility.tex)) | **Isolated Terminal Bernoulli Non-Divisibility ($`Z_{\mathcal{A}}(5) \neq 0`$)**: Single-interval $`(p/4, p/3)`$ unimodular involution kernel $`K_{3k,4k}^{\mathrm{mix}}`$, $`\mathbb{F}_{13}`$ folded-bucket Schur complements, 4-zone $`\mathbb{Z}_{(p)}`$-framing, running-maximum envelope ($`\underline{\delta}_5 > \frac{1}{1\,534}`$, $`\delta_5^{\mathrm{log}} > \frac{1}{805}`$). | **Modules 10, 11, 12**<br>(`SingleChannelBp5Kernel`, `Bp5PositiveDensityClosure`, `Bp5EnvelopeAndLogDensity`) |
| **Paper II** | [`FMZV_Majority_Density_and_CauchyBarnes_Core.pdf`](FMZV_Majority_Density_and_CauchyBarnes_Core.pdf)<br>([`FMZV_Majority_Density_and_CauchyBarnes_Core.tex`](FMZV_Majority_Density_and_CauchyBarnes_Core.tex)) | **Finite Multiple Zeta Values & Cauchy–Barnes Determinants**: Dense prime first-power scaling ($`m = m_0 Q`$), lossless limit rearrangement, $`\eth_p \le 9`$ on $`\ge 20.28\% > \frac{1}{5}`$ of primes, **majority FMZV non-vanishing $`\underline{\delta}(\mathcal{P}_{\mathrm{FMZV}}(17)) \ge 57.61\% > \frac{1}{2}`$** ($`\underline{\delta}_{\log} \ge 82.17\%`$), all-$`m`$ Cauchy–Barnes unit-numerator core $`\mathrm{num}\det G_m^{\mathrm{dep1}} = \pm 1`$, $`O((\log w)\phi^{-w})`$ reduction of density $`1`$, Archimedean–$`2`$-adic duality cancellation, and Maesaka–Ono $`{}_2H_2`$ blank-band/Vandermonde theorems. | Exact rational / $`\mathbb{F}_p`$ certification scripts (`../scripts/exp21_*`, `exp24_*`, `exp27_*`, `exp28_*`) |
| **Paper III** | [`Cyclotomic_Corank_Wieferich_and_MultiZone_Regularity.pdf`](Cyclotomic_Corank_Wieferich_and_MultiZone_Regularity.pdf)<br>([`Cyclotomic_Corank_Wieferich_and_MultiZone_Regularity.tex`](Cyclotomic_Corank_Wieferich_and_MultiZone_Regularity.tex)) | **Cyclotomic Class Numbers, Exact Matrix Corank, Wieferich Reciprocity, & Multi-Zone Regularity**: Demjanenko–Wieferich $`+1`$ pole-cancellation corank ($`\lambda_{m_p}(C_p) \equiv +2q_p(2)`$, $`\mathrm{corank}_{\mathbb{F}_p} C_p = i(p) + z_2^\star(p)`$), spurious-zero-free `{0,1}` Maillet matrix $`M_p^{\mathrm{CO}\star}`$ ($`\lvert \det_{\mathbb{Z}} \rvert = h_p^-`$, $`\mathrm{corank}_{\mathbb{F}_p} = i(p)`$), Raabe–Parseval–Wieferich quadratic pole criterion, double-prime pole reciprocity, sharpened Hankel run-length bound $`L_p(a) \le a - 2`$, and simultaneous three-zone (bottom–middle–top) partial regularity. | **Modules 3, 5, 6, 8, 9**<br>(`EulerBernoulliRigidity`, `HankelRunLengthRigidity`, `DoublePrimePoleReciprocity`, `SmoothRiccatiAndHalfOrbit`, `RaabeWieferichQuadratic`) |
| **Paper IV** | [`ZeroNoise_Subinterval_Moments_and_Siegel_Lean4.pdf`](ZeroNoise_Subinterval_Moments_and_Siegel_Lean4.pdf)<br>([`ZeroNoise_Subinterval_Moments_and_Siegel_Lean4.tex`](ZeroNoise_Subinterval_Moments_and_Siegel_Lean4.tex)) | **Zero-Noise Sub-Interval Power-Sum Moments, Monotone Cones, & Lean 4 Reductions toward Kummer and Siegel ($`e^{-1/2}`$)**: Double-layer unweighted sub-interval power-sum global injectivity ($`E_r = (m_p - 1) + (i(p)^r - i(p))`$), squarefree composite-modulus Euler-factor congruences, Selberg dispersion conservation barrier, all-order signed Stirling binomial moments $`\binom{i(p)}{R}`$, Bonferroni–Poisson reduction of Siegel's $`e^{-1/2}`$ conjecture, monotone Bernoulli cone $`S_0`$-integrality equivalence, Fermat arithmetic jets, conditional Pell square absorption, and overview of all 15 zero-`sorry` Lean 4 modules. | **Modules 1, 2, 4, 7, 13, 14, 15**<br>(`IndependentTargets`, `WeightedRadicalReduction`, `ArithmeticJetBernoulli`, `PellAbsorptionWallSunSun`, `DoubleLayerZeroNoiseInjectivity`, `MonotoneConeAndCompositeSum`, `HigherMomentsAndSiegelReduction`) |

---

## Recompiling All Four Preprints from Source

```bash
cd paper
for f in Bp5_NonDivisibility \
         FMZV_Majority_Density_and_CauchyBarnes_Core \
         Cyclotomic_Corank_Wieferich_and_MultiZone_Regularity \
         ZeroNoise_Subinterval_Moments_and_Siegel_Lean4; do
  pdflatex -interaction=nonstopmode "${f}.tex"
  pdflatex -interaction=nonstopmode "${f}.tex"
  pdflatex -interaction=nonstopmode "${f}.tex"
done
```
