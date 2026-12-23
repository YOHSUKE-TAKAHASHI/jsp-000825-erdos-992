/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# JSP-000825 / Erdős Problem #992: Metric Discrepancy of Scaled Integer Sequences

*Original Problem Sources:*
- P. Erdős, *Problems and results on diophantine approximations*, Compositio Mathematica 16 (1964),
  52–65 (Section II, p. 53 eq. (3) and p. 56 eq. (10)).
- Erdős Problem #992 (`https://www.erdosproblems.com/992`).

*Solution Reference:*
- I. Berkes and W. Philipp, *The size of trigonometric and Walsh series and uniform distribution
  mod 1*, Journal of the London Mathematical Society (2) 50 (1994), 454–464.
-/

namespace Erdos992

open MeasureTheory Filter
open scoped Classical

/-- Unnormalized open-interval discrepancy $D(x_1,\dots,x_N) = \sup_{0 \le a < b \le 1}
|N_N(a,b) - (b-a)N|$, matching Erdős (1964), *Compositio Math.* 16, pp. 52–53, eq. (3). -/
noncomputable def discrepancyOpen (x : ℕ → ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    d = |(((Finset.Icc 1 N).filter (fun n =>
      a < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < b)).card : ℝ) -
        (b - a) * (N : ℝ)| }

/-- Unnormalized half-open interval discrepancy $\sup_{0 \le a \le b \le 1}
|\#\{1 \le n \le N : \{x_n \alpha\} \in [a,b)\} - (b-a)N|$. -/
noncomputable def discrepancyIco (x : ℕ → ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    d = |(((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) -
        (b - a) * (N : ℝ)| }

/-- Unnormalized subinterval discrepancy $\sup_{I \subseteq [0,1]}
|\#\{1 \le n \le N : \{x_n \alpha\} \in I\} - |I| N|$ over all intervals $I \subseteq [0,1]$,
matching the formulation on `erdosproblems.com/992`. -/
noncomputable def discrepancyInterval (x : ℕ → ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ I : Set ℝ, I ⊆ Set.Icc 0 1 ∧ I.OrdConnected ∧
    d = |(((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ I)).card : ℝ) -
        (volume I).toReal * (N : ℝ)| }

/-- Magnitude of the trigonometric cosine sum $\big|\sum_{n=1}^N \cos(2\pi x_n \alpha)\big|$
studied in Berkes–Philipp (1994), Theorem 1. -/
noncomputable def trigCosineSumAbs (x : ℕ → ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  |∑ n ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (x n : ℝ) * α)|

/-- Proposition that for every strictly increasing sequence of positive integers $(x_n)_{n \ge 1}$
and almost every $\alpha \in [0,1]$, $D_N(\alpha) \ll N^{1/2} (\log N)^{o(1)}$, i.e., for every
$\varepsilon > 0$ there exists $C > 0$ such that $D_N(\alpha) \le C N^{1/2} (\log N)^\varepsilon$
for all sufficiently large $N$. -/
def Erdos992ConjectureLogSmallO (D : (ℕ → ℕ) → ℝ → ℕ → ℝ) : Prop :=
  ∀ x : ℕ → ℕ, (∀ n ≥ 1, 0 < x n) → StrictMonoOn x (Set.Ici 1) →
    ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          D x α N ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ε

/-- Proposition that for every strictly increasing sequence of positive integers $(x_n)_{n \ge 1}$
and almost every $\alpha \in [0,1]$, $D_N(\alpha) \ll N^{1/2} (\log \log N)^{O(1)}$
(Erdős 1964, p. 56; second question of Erdős #992). -/
def Erdos992ConjectureIteratedLog (D : (ℕ → ℕ) → ℝ → ℕ → ℝ) : Prop :=
  ∀ x : ℕ → ℕ, (∀ n ≥ 1, 0 < x n) → StrictMonoOn x (Set.Ici 1) →
    ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        D x α N ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (Real.log (N : ℝ))) ^ c

end Erdos992
