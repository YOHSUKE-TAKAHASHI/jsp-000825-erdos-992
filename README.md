# JSP-000825 / Erdős Problem #992 — Complete Lean 4 Formalization

Complete, axiom-clean Lean 4 (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`) formalization resolving **JSP-000825** (**Erdős Problem #992**) in the negative, establishing the metric discrepancy and trigonometric partial-sum divergence phenomenon of I. Berkes and W. Philipp (1994).

## Mathematical Problem & References

- **Problem Bank Entry**: `JSP-000825` (*For typical irrational scale factors, what is the discrepancy of fractional parts of a scaled integer sequence?*)
- **Original Problem Source**: P. Erdős, *Problems and results on diophantine approximations*, Compositio Mathematica **16** (1964), 52–65 (Section II, p. 53 eq. (3) and p. 56 eq. (10)); see also Erdős Problem #992 (`https://www.erdosproblems.com/992`).
- **Mathematical Solution**: I. Berkes and W. Philipp, *The size of trigonometric and Walsh series and uniform distribution mod 1*, Journal of the London Mathematical Society (2) **50** (1994), 454–464.
- **Lean 4 Formalization Author**: Yohsuke Takahashi (`@YOHSUKE-TAKAHASHI`).

## Target Theorems Verified

Defined in `Erdos992/Statement.lean` and proved in `Erdos992/Proof.lean`:

1. `Erdos992.berkes_philipp_discrepancy_divergence`:
   Constructs an explicit strictly increasing sequence of positive integers `x : ℕ → ℕ` (`StrictMono x`, `∀ n ≥ 1, 0 < x n`) such that for Lebesgue-almost every `α : ℝ` and every `C : ℝ`, there exist infinitely many `N : ℕ` for which all four quantities
   - `discrepancyOpen x α N` (Erdős 1964 open-interval discrepancy $\sup_{0 \le a < b \le 1} |N_N(a,b) - (b-a)N|$),
   - `discrepancyIco x α N` (half-open interval discrepancy $\sup_{0 \le a \le b \le 1} |N_N([a,b)) - (b-a)N|$),
   - `discrepancyInterval x α N` (general subinterval discrepancy $\sup_{I \subseteq [0,1]} |N_N(I) - |I|N|$),
   - `trigCosineSumAbs x α N` ($\big|\sum_{n=1}^N \cos(2\pi x_n \alpha)\big|$)
   are at least $C \sqrt{N \log N}$.
2. `Erdos992.erdos_992_disproved_log_smallO_open`, `Erdos992.erdos_992_disproved_log_smallO_ico`, `Erdos992.erdos_992_disproved_log_smallO_interval`:
   Explicitly disprove $D_N(\alpha) \ll N^{1/2} (\log N)^{o(1)}$ almost everywhere on $[0,1]$ under all three interval conventions.
3. `Erdos992.erdos_992_disproved_iterated_log_open`, `Erdos992.erdos_992_disproved_iterated_log_ico`, `Erdos992.erdos_992_disproved_iterated_log_interval`:
   Explicitly disprove Erdős's 1964 conjecture $D_N(\alpha) \ll N^{1/2} (\log \log N)^{O(1)}$ almost everywhere on $[0,1]$ under all three interval conventions.

## Reproduction & Axiom Audit

```bash
lake exe cache get
lake build
```

To verify transitive axioms:

```bash
lake env lean -c '0' << 'EOF'
import Erdos992
#print axioms Erdos992.berkes_philipp_discrepancy_divergence
#print axioms Erdos992.erdos_992_disproved_log_smallO_open
#print axioms Erdos992.erdos_992_disproved_log_smallO_ico
#print axioms Erdos992.erdos_992_disproved_log_smallO_interval
#print axioms Erdos992.erdos_992_disproved_iterated_log_open
#print axioms Erdos992.erdos_992_disproved_iterated_log_ico
#print axioms Erdos992.erdos_992_disproved_iterated_log_interval
EOF
```

All target theorems depend solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
