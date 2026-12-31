/-
Copyright (c) 2026 Gemini Carbon. All rights reserved.
Released under Apache 2.0 license.
-/
import IndependentTargets
import WeightedRadicalReduction
import EulerBernoulliRigidity
import ArithmeticJetBernoulli
import HankelRunLengthRigidity
import DoublePrimePoleReciprocity
import PellAbsorptionWallSunSun
import SmoothRiccatiAndHalfOrbit
import RaabeWieferichQuadratic
import SingleChannelBp5Kernel
import Bp5PositiveDensityClosure
import Bp5EnvelopeAndLogDensity
import DoubleLayerZeroNoiseInjectivity
import MonotoneConeAndCompositeSum
import HigherMomentsAndSiegelReduction

/-!
# `RegularPrimesIndependent`: Umbrella Entry Module

Imports all 15 pure-Mathlib formalization modules (22,200+ lines, zero `sorry`,
zero `native_decide`, zero custom axioms) developed using **Gemini Carbon**:

1. `IndependentTargets` — Regular prime & Siegel asymptotic density definitions and foundational reductions.
2. `WeightedRadicalReduction` — Log-weighted irregularity slope reduction ($C < 2 \implies$ infinitely many regular primes).
3. `EulerBernoulliRigidity` — Formal power-series Riccati ODE, Euler quadratic convolution, and pole symmetry bounds.
4. `ArithmeticJetBernoulli` — Characteristic-0 Fermat/Buium 1st-order arithmetic jet shifted-block Bernoulli moments.
5. `HankelRunLengthRigidity` — Reciprocal power-series block-Toeplitz zipper lemmas & irregular run-length bound $L_p(a) \le a - 2$.
6. `DoublePrimePoleReciprocity` — Dyadic gluing index $2n = p + q - 2$ exact binomial divisibility & bidirectional pole reciprocity.
7. `PellAbsorptionWallSunSun` — Pell square-absorption theorem ($N_m = L_{6m}/2$) for non-Wall–Sun–Sun primes under EMW spectral height.
8. `SmoothRiccatiAndHalfOrbit` — Denominator-free Riccati convolution for tangent/smooth Bernoulli numbers & Voronoï half-integrality.
9. `RaabeWieferichQuadratic` — Eisenstein half-harmonic congruence & Raabe–Parseval–Wieferich quadratic pole criterion.
10. `SingleChannelBp5Kernel` — Single-interval $(p/4, p/3)$ Raabe congruences, unimodular involution $M_{C_3}$, and $\mathbb{Z}[X]$ rank-drop divisibility.
11. `Bp5PositiveDensityClosure` — $\mathbb{F}_{13}$ non-singularity of all 10 folded-bucket Schur complements, 12-segment rational integrals, and $p \nmid \mathrm{num}(B_{p-5})$ positive lower density ($\delta_5 = 810893 / 1362012624$).
12. `Bp5EnvelopeAndLogDensity` — Running-maximum monotone envelope enhancement ($\underline{\delta}_5 \ge 25137683 / 38543441622 > 1 / 1534$) and logarithmic lower / natural upper density ($\ge 810893 / 652127258 > 1 / 805$).
13. `DoubleLayerZeroNoiseInjectivity` — Universal double-layer symmetric sub-interval Raabe factorizations, global injectivity of unweighted odd power sums on regular indices, exact zero-noise collision energy $E_2 = (m_p - 1) + i(p)(i(p) - 1)$, high-dimensional Parseval character-sum formula, and direct equivalence with `IsRegularPrime`.
14. `MonotoneConeAndCompositeSum` — Monotone non-increasing Bernoulli product cone $\mathcal{P}(\bm{w}) = \prod_{j=1}^N B_{2j}^{w_j}$, regular-prime denominator exposure & $S_0$-integrality equivalence with `RegularPrimeConjecture`, and universal Euler-factor congruence $S_m^{(2)}(k) \equiv \prod_{q \mid m, q \neq p}(1 - q^{2k-1}) S_p^{(2)}(k) \pmod p$ for squarefree odd composite moduli.
15. `HigherMomentsAndSiegelReduction` — All-order zero-noise collision energy $E_r = (m_p - 1) + (i(p)^r - i(p))$, signed first-kind Stirling-number pure collision binomial moments $R! \binom{i(p)}{R} = \sum_{r=2}^R s(R, r)(E_r - (m_p - 1))$, zero-sum hyperplane character convolution, Bonferroni alternating sandwich inequalities, and the unconditional Poisson binomial-moment reduction theorem for `RegularPrimeDensityConjecture` ($e^{-1/2}$).
-/
