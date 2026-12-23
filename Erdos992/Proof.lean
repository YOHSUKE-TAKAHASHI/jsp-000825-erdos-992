/-
Copyright (c) 2026 Yohsuke Takahashi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yohsuke Takahashi
-/
import Erdos992.Statement
import Mathlib.Data.Nat.Log

namespace Erdos992

open MeasureTheory Filter Set
open scoped Classical

/-! ### Section 1: Dyadic Progression Block Sequence -/

def kOf (m : ℕ) : ℕ := Nat.log 2 (m + 16)
def rOf (m : ℕ) : ℕ := Nat.log 2 (kOf m)
def uOf (m : ℕ) : ℕ := Nat.log 2 (rOf m)
def sOf (m : ℕ) : ℕ := kOf m + rOf m + uOf m

/-- Length of block `m`: an exact power of two $2^{k(m)+r(m)+u(m)}$. -/
def blockLen (m : ℕ) : ℕ := 2 ^ (sOf m)

/-- Bit-width of block `m`: satisfies $2^{b(m)} = 16 \cdot L(m)$. -/
def bitWidth (m : ℕ) : ℕ := sOf m + 4

/-- Cumulative dyadic exponent shift $p(m) = \sum_{i < m} b(i)$. -/
def shiftExp : ℕ → ℕ
  | 0 => 0
  | m + 1 => shiftExp m + bitWidth m

/-- Cumulative term count $M(m) = \sum_{i < m} L(i)$. -/
def cumLen (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, blockLen i

/-- Recursive `(block, offset)` decomposition of a 0-based index `n : ℕ`. -/
def coords : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let c := coords n
    if c.2 + 1 < blockLen c.1 then (c.1, c.2 + 1) else (c.1 + 1, 0)

/-- 0-indexed sequence $x_0(n) = 2^{p(m)} (j + 1)$ where `coords n = (m, j)`. -/
def seq0 (n : ℕ) : ℕ := 2 ^ (shiftExp (coords n).1) * ((coords n).2 + 1)

/-- 1-indexed strictly increasing positive integer sequence (`seq 0 = 0`, `seq (n + 1) = seq0 n`). -/
def seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => seq0 n

lemma kOf_ge_four (m : ℕ) : 4 ≤ kOf m := by
  unfold kOf
  have h16 : 2 ^ 4 ≤ m + 16 := by omega
  exact Nat.le_log_of_pow_le (by norm_num) h16

lemma rOf_ge_two (m : ℕ) : 2 ≤ rOf m := by
  unfold rOf
  exact Nat.le_log_of_pow_le (by norm_num) (kOf_ge_four m)

lemma uOf_ge_one (m : ℕ) : 1 ≤ uOf m := by
  unfold uOf
  have hr : 2 ^ 1 ≤ rOf m := by have := rOf_ge_two m; omega
  exact Nat.le_log_of_pow_le (by norm_num) hr

lemma sOf_ge_seven (m : ℕ) : 7 ≤ sOf m := by
  unfold sOf
  have := kOf_ge_four m
  have := rOf_ge_two m
  have := uOf_ge_one m
  omega

lemma blockLen_pos (m : ℕ) : 0 < blockLen m := by
  unfold blockLen
  exact Nat.pow_pos (by norm_num)

lemma blockLen_ge_128 (m : ℕ) : 128 ≤ blockLen m := by
  unfold blockLen
  calc 128 = 2 ^ 7 := by norm_num
    _ ≤ 2 ^ (sOf m) := Nat.pow_le_pow_right (by norm_num) (sOf_ge_seven m)

lemma pow_bitWidth (m : ℕ) : 2 ^ (bitWidth m) = 16 * blockLen m := by
  unfold bitWidth blockLen
  rw [pow_add]
  ring

lemma pow_bitWidth_real (m : ℕ) : ((2 : ℝ) ^ (bitWidth m)) = 16 * (blockLen m : ℝ) := by
  exact_mod_cast pow_bitWidth m

lemma blockLen_lt_pow_bitWidth (m : ℕ) : blockLen m < 2 ^ (bitWidth m) := by
  rw [pow_bitWidth]
  have := blockLen_pos m
  omega

lemma two_lt_pow_bitWidth (m : ℕ) : 2 < 2 ^ (bitWidth m) := by
  have h1 := blockLen_ge_128 m
  have h2 := pow_bitWidth m
  omega

lemma kOf_mono : Monotone kOf := fun _ _ hab =>
  Nat.log_mono_right (by omega)

lemma rOf_mono : Monotone rOf := fun _ _ hab =>
  Nat.log_mono_right (kOf_mono hab)

lemma uOf_mono : Monotone uOf := fun _ _ hab =>
  Nat.log_mono_right (rOf_mono hab)

lemma blockLen_mono : Monotone blockLen := by
  intro a b hab
  unfold blockLen sOf
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 := kOf_mono hab
  have h2 := rOf_mono hab
  have h3 := uOf_mono hab
  omega

@[simp] lemma cumLen_zero : cumLen 0 = 0 := by
  simp [cumLen]

lemma cumLen_succ (m : ℕ) : cumLen (m + 1) = cumLen m + blockLen m := by
  simp [cumLen, Finset.sum_range_succ]

lemma cumLen_strictMono : StrictMono cumLen := by
  refine strictMono_nat_of_lt_succ (fun m => ?_)
  rw [cumLen_succ]
  have := blockLen_pos m
  omega

lemma cumLen_ge_mul (m : ℕ) : m * 128 ≤ cumLen m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cumLen_succ]
    have := blockLen_ge_128 m
    linarith

lemma cumLen_succ_le_mul (m : ℕ) : cumLen (m + 1) ≤ (m + 1) * blockLen m := by
  unfold cumLen
  calc ∑ i ∈ Finset.range (m + 1), blockLen i
      ≤ ∑ _i ∈ Finset.range (m + 1), blockLen m :=
        Finset.sum_le_sum (fun i hi => blockLen_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (m + 1) * blockLen m := by simp

lemma coords_snd_lt (n : ℕ) : (coords n).2 < blockLen (coords n).1 := by
  induction n with
  | zero => exact blockLen_pos 0
  | succ n ih =>
    simp only [coords]
    split_ifs with h
    · exact h
    · exact blockLen_pos _

lemma coords_eq_sum (n : ℕ) : cumLen (coords n).1 + (coords n).2 = n := by
  induction n with
  | zero => simp [coords]
  | succ n ih =>
    simp only [coords]
    split_ifs with h
    · dsimp; omega
    · dsimp
      have hlt := coords_snd_lt n
      rw [cumLen_succ]
      omega

lemma coords_of_block (m j : ℕ) (hj : j < blockLen m) :
    coords (cumLen m + j) = (m, j) := by
  have hsum : cumLen (coords (cumLen m + j)).1 + (coords (cumLen m + j)).2 = cumLen m + j :=
    coords_eq_sum (cumLen m + j)
  have hc2 : (coords (cumLen m + j)).2 < blockLen (coords (cumLen m + j)).1 :=
    coords_snd_lt (cumLen m + j)
  have hm_eq : (coords (cumLen m + j)).1 = m := by
    rcases lt_trichotomy (coords (cumLen m + j)).1 m with hlt | heq | hgt
    · have hle : cumLen ((coords (cumLen m + j)).1 + 1) ≤ cumLen m :=
        cumLen_strictMono.monotone (by omega)
      rw [cumLen_succ] at hle
      omega
    · exact heq
    · have hle : cumLen (m + 1) ≤ cumLen (coords (cumLen m + j)).1 :=
        cumLen_strictMono.monotone (by omega)
      rw [cumLen_succ] at hle
      omega
  ext
  · exact hm_eq
  · rw [hm_eq] at hsum; omega

lemma seq0_strictMono : StrictMono seq0 := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  unfold seq0
  simp only [coords]
  split_ifs with h
  · dsimp
    have hp : 0 < 2 ^ (shiftExp (coords n).1) := Nat.pow_pos (by norm_num)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp
  · dsimp
    have hlt := coords_snd_lt n
    have heq : (coords n).2 + 1 = blockLen (coords n).1 := by omega
    rw [heq, shiftExp, pow_add, mul_one]
    have hp : 0 < 2 ^ (shiftExp (coords n).1) := Nat.pow_pos (by norm_num)
    exact Nat.mul_lt_mul_of_pos_left (blockLen_lt_pow_bitWidth _) hp

lemma seq0_pos (n : ℕ) : 0 < seq0 n := by
  unfold seq0
  have hp : 0 < 2 ^ (shiftExp (coords n).1) := Nat.pow_pos (by norm_num)
  exact Nat.mul_pos hp (Nat.succ_pos _)

lemma seq_strictMono : StrictMono seq := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  cases n with
  | zero => exact seq0_pos 0
  | succ n => exact seq0_strictMono (Nat.lt_succ_self n)

lemma seq_strictMonoOn : StrictMonoOn seq (Set.Ici 1) :=
  seq_strictMono.strictMonoOn _

lemma seq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < seq n := by
  cases n with
  | zero => omega
  | succ k => exact seq0_pos k

lemma seq_block_eval (m j : ℕ) (hj : j < blockLen m) :
    seq (cumLen m + j + 1) = 2 ^ (shiftExp m) * (j + 1) := by
  simp only [seq, seq0]
  rw [coords_of_block m j hj]

lemma shiftExp_succ (m : ℕ) : shiftExp (m + 1) = shiftExp m + bitWidth m := rfl

/-! ### Section 2: Divergence of Sum of Event Probabilities $\sum 2^{-b(m)}$ -/

lemma nat_log_two_eq {x e : ℕ} (h1 : 2 ^ e ≤ x) (h2 : x < 2 ^ (e + 1)) :
    Nat.log 2 x = e := by
  have hx : x ≠ 0 := by
    have : 0 < 2 ^ e := Nat.pow_pos (by norm_num)
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hx⟩)).2 ⟨h1, h2⟩

lemma prob_sum_shell_k {u r k : ℕ}
    (hu : 2 ≤ u) (hr1 : 2 ^ u ≤ r) (hr2 : r < 2 ^ (u + 1))
    (hk1 : 2 ^ r ≤ k) (hk2 : k < 2 ^ (r + 1)) :
    ∑ m ∈ Finset.Ico (2 ^ k - 16) (2 ^ (k + 1) - 16), (1 / ((2 : ℝ) ^ (bitWidth m))) =
      1 / (16 * ((2 : ℝ) ^ (r + u))) := by
  have hr4 : 4 ≤ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
      _ ≤ r := hr1
  have hk16 : 16 ≤ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr4
      _ ≤ k := hk1
  have hpow16 : 16 ≤ 2 ^ k := le_trans hk16 (Nat.lt_pow_self (by norm_num) |>.le)
  have hpow16_succ : 16 ≤ 2 ^ (k + 1) :=
    le_trans hpow16 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hconst : ∀ m ∈ Finset.Ico (2 ^ k - 16) (2 ^ (k + 1) - 16),
      (1 / ((2 : ℝ) ^ (bitWidth m))) = 1 / (16 * ((2 : ℝ) ^ (k + (r + u)))) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hk_eq : kOf m = k := nat_log_two_eq (by omega) (by omega)
    have hr_eq : rOf m = r := by
      unfold rOf; rw [hk_eq]; exact nat_log_two_eq hk1 hk2
    have hu_eq : uOf m = u := by
      unfold uOf; rw [hr_eq]; exact nat_log_two_eq hr1 hr2
    rw [pow_bitWidth_real]
    unfold blockLen sOf
    rw [hk_eq, hr_eq, hu_eq, Nat.add_assoc]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico]
  have hcard : 2 ^ (k + 1) - 16 - (2 ^ k - 16) = 2 ^ k := by
    rw [pow_succ]; omega
  rw [hcard, nsmul_eq_mul]
  push_cast
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  rw [pow_add (2 : ℝ) k (r + u)]
  field_simp [h2k]

lemma prob_sum_shell_r {u r : ℕ} (hu : 2 ≤ u) (hr1 : 2 ^ u ≤ r) (hr2 : r < 2 ^ (u + 1)) :
    (1 / (16 * ((2 : ℝ) ^ u))) ≤
      ∑ m ∈ Finset.Ico (2 ^ (2 ^ r) - 16) (2 ^ (2 ^ (r + 1)) - 16),
        (1 / ((2 : ℝ) ^ (bitWidth m))) := by
  have hr4 : 4 ≤ r := le_trans (by norm_num : 4 ≤ 2 ^ 2)
    (le_trans (Nat.pow_le_pow_right (by norm_num) hu) hr1)
  have h_step : ∀ d : ℕ, d ≤ 2 ^ r →
      (d : ℝ) * (1 / (16 * ((2 : ℝ) ^ (r + u)))) ≤
        ∑ m ∈ Finset.Ico (2 ^ (2 ^ r) - 16) (2 ^ (2 ^ r + d) - 16),
          (1 / ((2 : ℝ) ^ (bitWidth m))) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_lt : d < 2 ^ r := Nat.lt_of_succ_le hd
      have hk1 : 2 ^ r ≤ 2 ^ r + d := by omega
      have hk2 : 2 ^ r + d < 2 ^ (r + 1) := by rw [pow_succ]; omega
      have h16_a : 16 ≤ 2 ^ (2 ^ r) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (2 ^ r) := Nat.pow_le_pow_right (by norm_num)
            (le_trans (by norm_num : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hr4))
      have hab : 2 ^ (2 ^ r) - 16 ≤ 2 ^ (2 ^ r + d) - 16 := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1; omega
      have hbc : 2 ^ (2 ^ r + d) - 16 ≤ 2 ^ (2 ^ r + (d + 1)) - 16 := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ^ r + d ≤ 2 ^ r + (d + 1))
        omega
      have h_split := Finset.sum_Ico_consecutive
        (fun m => (1 / ((2 : ℝ) ^ (bitWidth m)))) hab hbc
      have h_eq_c : 2 ^ (2 ^ r + (d + 1)) = 2 ^ (2 ^ r + d + 1) := by
        rw [Nat.add_assoc]
      rw [← h_split, h_eq_c, prob_sum_shell_k hu hr1 hr2 hk1 hk2]
      have ih' := ih (le_of_lt hd_lt)
      push_cast
      linarith
  have hfinal := h_step (2 ^ r) le_rfl
  have hexp : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
  rw [hexp] at hfinal
  refine le_trans ?_ hfinal
  push_cast
  have h2r : ((2 : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by norm_num)
  rw [pow_add (2 : ℝ) r u]
  apply le_of_eq
  field_simp [h2r]

lemma prob_sum_shell_u {u : ℕ} (hu : 2 ≤ u) :
    (1 / 16 : ℝ) ≤
      ∑ m ∈ Finset.Ico (2 ^ (2 ^ (2 ^ u)) - 16) (2 ^ (2 ^ (2 ^ (u + 1))) - 16),
        (1 / ((2 : ℝ) ^ (bitWidth m))) := by
  have h_step : ∀ d : ℕ, d ≤ 2 ^ u →
      (d : ℝ) * (1 / (16 * ((2 : ℝ) ^ u))) ≤
        ∑ m ∈ Finset.Ico (2 ^ (2 ^ (2 ^ u)) - 16) (2 ^ (2 ^ (2 ^ u + d)) - 16),
          (1 / ((2 : ℝ) ^ (bitWidth m))) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hd_lt : d < 2 ^ u := Nat.lt_of_succ_le hd
      have hr1 : 2 ^ u ≤ 2 ^ u + d := by omega
      have hr2 : 2 ^ u + d < 2 ^ (u + 1) := by rw [pow_succ]; omega
      have hu4 : 4 ≤ 2 ^ u := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hu)
      have h16_a : 16 ≤ 2 ^ (2 ^ (2 ^ u)) := by
        have h4 : 4 ≤ 2 ^ (2 ^ u) := le_trans (by norm_num : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hu4)
        exact le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) h4)
      have hle1 : 2 ^ (2 ^ (2 ^ u)) ≤ 2 ^ (2 ^ (2 ^ u + d)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr1)
      have hle2 : 2 ^ (2 ^ (2 ^ u + d)) ≤ 2 ^ (2 ^ (2 ^ u + (d + 1))) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ^ u + d ≤ 2 ^ u + (d + 1)))
      have hab : 2 ^ (2 ^ (2 ^ u)) - 16 ≤ 2 ^ (2 ^ (2 ^ u + d)) - 16 := by omega
      have hbc : 2 ^ (2 ^ (2 ^ u + d)) - 16 ≤ 2 ^ (2 ^ (2 ^ u + (d + 1))) - 16 := by omega
      have h_split := Finset.sum_Ico_consecutive
        (fun m => (1 / ((2 : ℝ) ^ (bitWidth m)))) hab hbc
      have h_eq_c : 2 ^ (2 ^ (2 ^ u + (d + 1))) = 2 ^ (2 ^ (2 ^ u + d + 1)) := by
        rw [Nat.add_assoc]
      rw [← h_split, h_eq_c]
      have hpiece := prob_sum_shell_r hu hr1 hr2
      have ih' := ih (le_of_lt hd_lt)
      push_cast
      linarith
  have hfinal := h_step (2 ^ u) le_rfl
  have hexp : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [pow_succ]; ring
  rw [hexp] at hfinal
  refine le_trans ?_ hfinal
  push_cast
  have h2u : ((2 : ℝ) ^ u) ≠ 0 := pow_ne_zero u (by norm_num)
  apply le_of_eq
  field_simp [h2u]

lemma prob_sum_unbounded (A : ℕ) (T : ℝ) :
    ∃ B : ℕ, A ≤ B ∧ T ≤ ∑ m ∈ Finset.Ico A B, (1 / ((2 : ℝ) ^ (bitWidth m))) := by
  let U : ℕ := max 2 (A + 16)
  have hU2 : 2 ≤ U := le_max_left _ _
  have hUA : A ≤ 2 ^ (2 ^ (2 ^ U)) - 16 := by
    have h1 : U < 2 ^ U := Nat.lt_pow_self (by norm_num)
    have h2 : 2 ^ U < 2 ^ (2 ^ U) := Nat.lt_pow_self (by norm_num)
    have h3 : 2 ^ (2 ^ U) < 2 ^ (2 ^ (2 ^ U)) := Nat.lt_pow_self (by norm_num)
    have hAU : A + 16 ≤ U := le_max_right _ _
    omega
  let W : ℕ := Nat.ceil (max 0 (16 * T))
  have hW_sum : (W : ℝ) * (1 / 16 : ℝ) ≤
      ∑ m ∈ Finset.Ico (2 ^ (2 ^ (2 ^ U)) - 16) (2 ^ (2 ^ (2 ^ (U + W))) - 16),
        (1 / ((2 : ℝ) ^ (bitWidth m))) := by
    induction W with
    | zero => simp
    | succ w ih =>
      have hw_u : 2 ≤ U + w := by omega
      have h_piece := prob_sum_shell_u hw_u
      have h16_base : 16 ≤ 2 ^ (2 ^ (2 ^ U)) := by
        have h2 : 4 ≤ 2 ^ U := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hU2)
        have h3 : 16 ≤ 2 ^ (2 ^ U) := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) h2)
        exact le_trans h3 (Nat.lt_pow_self (by norm_num) |>.le)
      have hmono : ∀ a b : ℕ, a ≤ b → 2 ^ (2 ^ (2 ^ a)) ≤ 2 ^ (2 ^ (2 ^ b)) := fun a b hab =>
        Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hab))
      have hle1 := hmono U (U + w) (Nat.le_add_right U w)
      have hle2 := hmono (U + w) (U + (w + 1)) (by omega)
      have hab : 2 ^ (2 ^ (2 ^ U)) - 16 ≤ 2 ^ (2 ^ (2 ^ (U + w))) - 16 := by omega
      have hbc : 2 ^ (2 ^ (2 ^ (U + w))) - 16 ≤ 2 ^ (2 ^ (2 ^ (U + (w + 1)))) - 16 := by omega
      have h_split := Finset.sum_Ico_consecutive
        (fun m => (1 / ((2 : ℝ) ^ (bitWidth m)))) hab hbc
      have h_eq_c : 2 ^ (2 ^ (2 ^ (U + (w + 1)))) = 2 ^ (2 ^ (2 ^ (U + w + 1))) := by
        rw [Nat.add_assoc]
      rw [← h_split, h_eq_c]
      push_cast
      linarith
  refine ⟨2 ^ (2 ^ (2 ^ (U + W))) - 16, ?_, ?_⟩
  · have hmono : 2 ^ (2 ^ (2 ^ U)) ≤ 2 ^ (2 ^ (2 ^ (U + W))) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right U W)))
    omega
  · have hsub : Finset.Ico (2 ^ (2 ^ (2 ^ U)) - 16) (2 ^ (2 ^ (2 ^ (U + W))) - 16) ⊆
        Finset.Ico A (2 ^ (2 ^ (2 ^ (U + W))) - 16) :=
      Finset.Ico_subset_Ico_left hUA
    have hsum_le :
        ∑ m ∈ Finset.Ico (2 ^ (2 ^ (2 ^ U)) - 16) (2 ^ (2 ^ (2 ^ (U + W))) - 16),
            (1 / ((2 : ℝ) ^ (bitWidth m))) ≤
          ∑ m ∈ Finset.Ico A (2 ^ (2 ^ (2 ^ (U + W))) - 16),
            (1 / ((2 : ℝ) ^ (bitWidth m))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        div_nonneg zero_le_one (pow_nonneg (by norm_num) _))
    have hTW : T ≤ (W : ℝ) * (1 / 16 : ℝ) := by
      have hceil : 16 * T ≤ (W : ℝ) := le_trans (le_max_right 0 (16 * T)) (Nat.le_ceil _)
      linarith
    linarith

lemma blockLen_real_decomp (m : ℕ) :
    (blockLen m : ℝ) = ((2 : ℝ) ^ (kOf m)) * ((2 : ℝ) ^ (rOf m)) * ((2 : ℝ) ^ (uOf m)) := by
  unfold blockLen sOf
  push_cast
  rw [pow_add, pow_add]

lemma hm_succ_lt_pow_kOf (m : ℕ) : m + 1 < 2 ^ (kOf m + 1) := by
  have hlt : m + 16 < 2 ^ (Nat.log 2 (m + 16) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (m + 16)
  unfold kOf
  omega

lemma rOf_le_kOf (m : ℕ) : rOf m ≤ kOf m := Nat.log_le_self 2 (kOf m)

lemma uOf_le_kOf (m : ℕ) : uOf m ≤ kOf m :=
  le_trans (Nat.log_le_self 2 (rOf m)) (rOf_le_kOf m)

lemma kOf_lt_pow_rOf_succ (m : ℕ) : kOf m < 2 ^ (rOf m + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (kOf m)

lemma blockLen_eq_pow_sOf (m : ℕ) : blockLen m = 2 ^ (sOf m) := rfl

lemma sOf_def (m : ℕ) : sOf m = kOf m + rOf m + uOf m := rfl

def tower3 (U : ℕ) : ℕ := 2 ^ (2 ^ (2 ^ U))

lemma uOf_ge_of_tower {U m : ℕ} (hm : tower3 U ≤ m) : U ≤ uOf m := by
  unfold tower3 at hm
  have hk : 2 ^ (2 ^ U) ≤ kOf m := by
    unfold kOf
    exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hr : 2 ^ U ≤ rOf m := by
    unfold rOf
    exact Nat.le_log_of_pow_le (by norm_num) hk
  unfold uOf
  exact Nat.le_log_of_pow_le (by norm_num) hr

-- Seal computable arithmetic definitions to prevent expensive kernel/whnf unfolding downstream.
attribute [irreducible] kOf rOf uOf sOf blockLen bitWidth shiftExp cumLen seq tower3

/-! ### Section 3: Almost-Everywhere Infinitely Many Hits (`Event m α`) -/

def Event (m : ℕ) (α : ℝ) : Prop :=
  (1 : ℝ) / ((2 : ℝ) ^ (bitWidth m)) ≤ Int.fract (((2 : ℝ) ^ (shiftExp m)) * α) ∧
    Int.fract (((2 : ℝ) ^ (shiftExp m)) * α) < 2 / ((2 : ℝ) ^ (bitWidth m))

lemma event_add_int (m : ℕ) (α : ℝ) (z : ℤ) : Event m (α + (z : ℝ)) ↔ Event m α := by
  unfold Event
  have hmul : ((2 : ℝ) ^ (shiftExp m)) * (α + (z : ℝ)) =
      ((2 : ℝ) ^ (shiftExp m)) * α + (((2 ^ (shiftExp m) : ℤ) * z : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, Int.fract_add_intCast]

lemma pow_shiftExp_add_prod (A d : ℕ) :
    ((2 : ℝ) ^ (shiftExp (A + d))) =
      ((2 : ℝ) ^ (shiftExp A)) * ∏ m ∈ Finset.Ico A (A + d), ((2 : ℝ) ^ (bitWidth m)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, shiftExp_succ, pow_add, ih, Finset.prod_Ico_succ_top (Nat.le_add_right A d)]
    ring

lemma mul_add_lt_mul {Q P t s : ℕ} (ht : t < P) (hs : s < Q) : Q * t + s < Q * P := by
  have h1 : t + 1 ≤ P := ht
  calc Q * t + s < Q * t + Q := Nat.add_lt_add_left hs _
    _ = Q * (t + 1) := by ring
    _ ≤ Q * P := Nat.mul_le_mul_left Q h1

lemma avoid_subset_dyadic (A d : ℕ) :
    ∃ S : Finset ℕ,
      (∀ t ∈ S, t < 2 ^ (shiftExp (A + d))) ∧
      (S.card : ℝ) ≤ ((2 : ℝ) ^ (shiftExp A)) *
        ∏ m ∈ Finset.Ico A (A + d), (((2 : ℝ) ^ (bitWidth m)) - 1) ∧
      {α ∈ Set.Ico (0 : ℝ) 1 | ∀ m ∈ Finset.Ico A (A + d), ¬ Event m α} ⊆
        ⋃ t ∈ S, Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d)))) := by
  induction d with
  | zero =>
    refine ⟨Finset.range (2 ^ (shiftExp A)), ?_, ?_, ?_⟩
    · intro t ht; exact Finset.mem_range.1 ht
    · simp
    · intro α hα
      have hα0 : 0 ≤ α := hα.1.1
      have hα1 : α < 1 := hα.1.2
      set P : ℕ := 2 ^ (shiftExp A)
      have hP_nat : 0 < P := Nat.pow_pos (by norm_num)
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 hP_nat
      let t : ℕ := Nat.floor ((P : ℝ) * α)
      have ht_lt : t < P := by
        refine (Nat.floor_lt (mul_nonneg (le_of_lt hP_pos) hα0)).2 ?_
        calc (P : ℝ) * α < (P : ℝ) * 1 := mul_lt_mul_of_pos_left hα1 hP_pos
          _ = (P : ℝ) := mul_one _
      refine Set.mem_iUnion₂.2 ⟨t, Finset.mem_range.2 ht_lt, ?_⟩
      have h1 : (t : ℝ) ≤ (P : ℝ) * α := Nat.floor_le (mul_nonneg (le_of_lt hP_pos) hα0)
      have h2 : (P : ℝ) * α < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      have hP_eq : ((2 : ℝ) ^ (shiftExp A)) = (P : ℝ) := by push_cast [P]; rfl
      rw [Nat.add_zero, hP_eq]
      constructor
      · exact (div_le_iff₀ hP_pos).2 (by linarith)
      · exact (lt_div_iff₀ hP_pos).2 (by linarith)
  | succ d ih =>
    rcases ih with ⟨S, hS_lt, hS_card, hS_sub⟩
    let B := A + d
    set P : ℕ := 2 ^ (shiftExp B)
    set Q : ℕ := 2 ^ (bitWidth B)
    have hQ2 : 2 < Q := two_lt_pow_bitWidth B
    let T_sub : Finset ℕ := (Finset.range Q).erase 1
    have h1_mem : 1 ∈ Finset.range Q := Finset.mem_range.2 (by omega)
    have hT_card_nat : T_sub.card = Q - 1 := by
      simp [T_sub, Finset.card_erase_of_mem h1_mem]
    have hQ_eq : ((2 : ℝ) ^ (bitWidth B)) = (Q : ℝ) := by push_cast [Q]; rfl
    have hP_eq : ((2 : ℝ) ^ (shiftExp B)) = (P : ℝ) := by push_cast [P]; rfl
    have hT_card : (T_sub.card : ℝ) = ((2 : ℝ) ^ (bitWidth B)) - 1 := by
      rw [hT_card_nat, hQ_eq, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
    let S' : Finset ℕ := S.biUnion (fun t => T_sub.image (fun s => Q * t + s))
    refine ⟨S', ?_, ?_, ?_⟩
    · intro t' ht'
      rcases Finset.mem_biUnion.1 ht' with ⟨t, ht, hmem⟩
      rcases Finset.mem_image.1 hmem with ⟨s, hs, rfl⟩
      have ht_bound : t < P := hS_lt t ht
      have hs_bound : s < Q := Finset.mem_range.1 (Finset.mem_of_mem_erase hs)
      have h_shift : 2 ^ (shiftExp (A + (d + 1))) = Q * P := by
        rw [← Nat.add_assoc, shiftExp_succ, pow_add, mul_comm]
      rw [h_shift]
      exact mul_add_lt_mul ht_bound hs_bound
    · have hcard_le : S'.card ≤ S.card * T_sub.card := by
        calc S'.card ≤ ∑ t ∈ S, (T_sub.image (fun s => Q * t + s)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _t ∈ S, T_sub.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = S.card * T_sub.card := by simp
      have hcard_real : (S'.card : ℝ) ≤ (S.card : ℝ) * (T_sub.card : ℝ) := by
        simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hcard_le
      have hT_nonneg : 0 ≤ (((2 : ℝ) ^ (bitWidth B)) - 1) := by
        rw [hQ_eq]
        have : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.2 (by omega)
        linarith
      calc (S'.card : ℝ) ≤ (S.card : ℝ) * (((2 : ℝ) ^ (bitWidth B)) - 1) := by
            rwa [hT_card] at hcard_real
        _ ≤ (((2 : ℝ) ^ (shiftExp A)) *
              ∏ m ∈ Finset.Ico A B, (((2 : ℝ) ^ (bitWidth m)) - 1)) *
              (((2 : ℝ) ^ (bitWidth B)) - 1) :=
            mul_le_mul_of_nonneg_right hS_card hT_nonneg
        _ = ((2 : ℝ) ^ (shiftExp A)) *
              ∏ m ∈ Finset.Ico A (A + (d + 1)), (((2 : ℝ) ^ (bitWidth m)) - 1) := by
            rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right A d)]
            ring
    · intro α hα
      have hα_prev : α ∈ {α ∈ Set.Ico (0 : ℝ) 1 | ∀ m ∈ Finset.Ico A B, ¬ Event m α} := by
        refine ⟨hα.1, fun m hm => hα.2 m ?_⟩
        exact Finset.Ico_subset_Ico_right (by omega) hm
      have hnotB : ¬ Event B α := hα.2 B (by rw [Finset.mem_Ico]; omega)
      rcases Set.mem_iUnion₂.1 (hS_sub hα_prev) with ⟨t, ht, hα_t⟩
      rw [hP_eq] at hα_t
      have hpB : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 (Nat.pow_pos (by norm_num))
      have hbB : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 (by omega)
      have ht1 : (t : ℝ) ≤ (P : ℝ) * α := by
        have := (div_le_iff₀ hpB).1 hα_t.1
        linarith
      have ht2 : (P : ℝ) * α < (t : ℝ) + 1 := by
        have := (lt_div_iff₀ hpB).1 hα_t.2
        linarith
      let y : ℝ := (P : ℝ) * α - (t : ℝ)
      have hy0 : 0 ≤ y := by dsimp [y]; linarith
      have hy1 : y < 1 := by dsimp [y]; linarith
      have hfract_y : Int.fract (((2 : ℝ) ^ (shiftExp B)) * α) = y := by
        rw [hP_eq]
        have heq : (P : ℝ) * α = y + ((t : ℤ) : ℝ) := by push_cast; dsimp [y]; ring
        rw [heq, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hy0, hy1⟩]
      let s : ℕ := Nat.floor ((Q : ℝ) * y)
      have hs_lt : s < Q := by
        refine (Nat.floor_lt (mul_nonneg (le_of_lt hbB) hy0)).2 ?_
        calc (Q : ℝ) * y < (Q : ℝ) * 1 := mul_lt_mul_of_pos_left hy1 hbB
          _ = (Q : ℝ) := mul_one _
      have hs1 : (s : ℝ) ≤ (Q : ℝ) * y := Nat.floor_le (mul_nonneg (le_of_lt hbB) hy0)
      have hs2 : (Q : ℝ) * y < (s : ℝ) + 1 := Nat.lt_floor_add_one _
      have hs_ne_one : s ≠ 1 := by
        intro hs_eq
        rw [hs_eq] at hs1 hs2
        push_cast at hs1 hs2
        apply hnotB
        unfold Event
        rw [hfract_y, hQ_eq]
        constructor
        · exact (div_le_iff₀ hbB).2 (by linarith)
        · exact (lt_div_iff₀ hbB).2 (by linarith)
      have hs_mem : s ∈ T_sub :=
        Finset.mem_erase.2 ⟨hs_ne_one, Finset.mem_range.2 hs_lt⟩
      let t' : ℕ := Q * t + s
      have ht'_mem : t' ∈ S' :=
        Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨s, hs_mem, rfl⟩⟩
      refine Set.mem_iUnion₂.2 ⟨t', ht'_mem, ?_⟩
      have hpB_next : ((2 : ℝ) ^ (shiftExp (A + (d + 1)))) = (Q : ℝ) * (P : ℝ) := by
        rw [← Nat.add_assoc, shiftExp_succ, pow_add, hP_eq, hQ_eq, mul_comm]
      rw [hpB_next]
      have hbp_pos : 0 < (Q : ℝ) * (P : ℝ) := mul_pos hbB hpB
      have ht'_cast : (t' : ℝ) = (Q : ℝ) * (t : ℝ) + (s : ℝ) := by
        dsimp [t']; push_cast; ring
      rw [ht'_cast]
      constructor
      · rw [div_le_iff₀ hbp_pos]
        have : (Q : ℝ) * y = (Q : ℝ) * (P : ℝ) * α - (Q : ℝ) * (t : ℝ) := by dsimp [y]; ring
        linarith
      · rw [lt_div_iff₀ hbp_pos]
        have : (Q : ℝ) * y = (Q : ℝ) * (P : ℝ) * α - (Q : ℝ) * (t : ℝ) := by dsimp [y]; ring
        linarith

lemma prod_one_sub_le_exp_neg_sum (A d : ℕ) :
    (∏ m ∈ Finset.Ico A (A + d), (1 - 1 / ((2 : ℝ) ^ (bitWidth m)))) ≤
      Real.exp (- ∑ m ∈ Finset.Ico A (A + d), (1 / ((2 : ℝ) ^ (bitWidth m)))) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro m _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (bitWidth m) := pow_pos (by norm_num) _
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (bitWidth m) := one_le_pow₀ (by norm_num)
    have : 1 / ((2 : ℝ) ^ (bitWidth m)) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
    linarith
  · intro m _
    have h := Real.add_one_le_exp (-(1 / ((2 : ℝ) ^ (bitWidth m))))
    linarith

lemma volume_avoid_tail_int_zero (z : ℤ) (A : ℕ) :
    volume {α ∈ Set.Ico (z : ℝ) ((z : ℝ) + 1) | ∀ m ≥ A, ¬ Event m α} = 0 := by
  set E_tail := {α ∈ Set.Ico (z : ℝ) ((z : ℝ) + 1) | ∀ m ≥ A, ¬ Event m α}
  have h_le_exp : ∀ T : ℝ, volume E_tail ≤ ENNReal.ofReal (Real.exp (-T)) := by
    intro T
    rcases prob_sum_unbounded A T with ⟨B, hAB, hT_sum⟩
    let d := B - A
    have hB : A + d = B := Nat.add_sub_of_le hAB
    rcases avoid_subset_dyadic A d with ⟨S, _, hS_card, hS_sub⟩
    have h_shift_sub :
        E_tail ⊆ ⋃ t ∈ S, Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ)) := by
      intro α hα
      have h_sub0 : α - (z : ℝ) ∈ {β ∈ Set.Ico (0 : ℝ) 1 | ∀ m ∈ Finset.Ico A (A + d), ¬ Event m β} := by
        refine ⟨⟨by linarith [hα.1.1], by linarith [hα.1.2]⟩, fun m hm hev => ?_⟩
        have htr := (event_add_int m (α - (z : ℝ)) z).2 hev
        have heq : α - (z : ℝ) + (z : ℝ) = α := by ring
        rw [heq] at htr
        exact hα.2 m (Finset.mem_Ico.1 hm).1 htr
      rcases Set.mem_iUnion₂.1 (hS_sub h_sub0) with ⟨t, ht, ht1, ht2⟩
      exact Set.mem_iUnion₂.2 ⟨t, ht, by linarith, by linarith⟩
    have h_meas1 : volume E_tail ≤
        volume (⋃ t ∈ S, Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))) :=
      measure_mono h_shift_sub
    have h_meas2 :
        volume (⋃ t ∈ S, Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))) ≤
        ∑ t ∈ S, volume (Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))) :=
      measure_biUnion_finset_le S _
    have h_ivl : ∀ t : ℕ,
        volume (Set.Ico ((t : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))
          (((t : ℝ) + 1) / ((2 : ℝ) ^ (shiftExp (A + d))) + (z : ℝ))) =
        ENNReal.ofReal (1 / ((2 : ℝ) ^ (shiftExp (A + d)))) := by
      intro t
      rw [Real.volume_Ico]
      congr 1
      ring
    simp_rw [h_ivl] at h_meas2
    rw [Finset.sum_const, nsmul_eq_mul] at h_meas2
    have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (shiftExp (A + d)) := pow_pos (by norm_num) _
    have h_ofReal_mul :
        (S.card : ENNReal) * ENNReal.ofReal (1 / ((2 : ℝ) ^ (shiftExp (A + d)))) =
        ENNReal.ofReal ((S.card : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d)))) := by
      have hc : (S.card : ENNReal) = ENNReal.ofReal (S.card : ℝ) :=
        (ENNReal.ofReal_natCast S.card).symm
      rw [hc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring
    rw [h_ofReal_mul] at h_meas2
    have h_ratio :
        (S.card : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) ≤
          Real.exp (-T) := by
      have h1 : (S.card : ℝ) / ((2 : ℝ) ^ (shiftExp (A + d))) ≤
          (((2 : ℝ) ^ (shiftExp A)) *
            ∏ m ∈ Finset.Ico A (A + d), (((2 : ℝ) ^ (bitWidth m)) - 1)) /
            ((2 : ℝ) ^ (shiftExp (A + d))) :=
        div_le_div_of_nonneg_right hS_card (le_of_lt hp_pos)
      have h2 :
          (((2 : ℝ) ^ (shiftExp A)) *
            ∏ m ∈ Finset.Ico A (A + d), (((2 : ℝ) ^ (bitWidth m)) - 1)) /
            ((2 : ℝ) ^ (shiftExp (A + d))) =
          ∏ m ∈ Finset.Ico A (A + d), (1 - 1 / ((2 : ℝ) ^ (bitWidth m))) := by
        rw [pow_shiftExp_add_prod A d]
        have hpA_ne : ((2 : ℝ) ^ (shiftExp A)) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [mul_div_mul_left _ _ hpA_ne, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl (fun m _ => ?_)
        have hbm : ((2 : ℝ) ^ (bitWidth m)) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hbm]
      have h3 := prod_one_sub_le_exp_neg_sum A d
      have h4 : Real.exp (- ∑ m ∈ Finset.Ico A (A + d), (1 / ((2 : ℝ) ^ (bitWidth m)))) ≤
          Real.exp (-T) := by
        apply Real.exp_le_exp.2
        rw [hB]
        linarith
      linarith
    exact le_trans h_meas1 (le_trans h_meas2 (ENNReal.ofReal_le_ofReal h_ratio))
  by_contra hne
  have htop : volume E_tail ≠ ⊤ := by
    have h0 := h_le_exp 0
    simp at h0
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h0
  have hpos : 0 < (volume E_tail).toReal :=
    ENNReal.toReal_pos hne htop
  let δ : ℝ := (volume E_tail).toReal / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbound := h_le_exp (- Real.log δ)
  rw [neg_neg, Real.exp_log hδ] at hbound
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (le_of_lt hδ)] at htoReal
  dsimp [δ] at htoReal
  linarith

lemma ae_frequently_event : ∀ᵐ α : ℝ ∂volume, ∃ᶠ m in atTop, Event m α := by
  rw [ae_iff]
  have h_cover :
      {α : ℝ | ¬ ∃ᶠ m in atTop, Event m α} ⊆
        ⋃ z : ℤ, ⋃ A : ℕ, {α ∈ Set.Ico (z : ℝ) ((z : ℝ) + 1) | ∀ m ≥ A, ¬ Event m α} := by
    intro α hα
    have hnot : ¬ ∃ᶠ m in atTop, Event m α := hα
    rw [Filter.frequently_atTop] at hnot
    have hex : ∃ A : ℕ, ∀ m ≥ A, ¬ Event m α := by
      by_contra h
      apply hnot
      intro A
      by_contra hA
      exact h ⟨A, fun m hm hev => hA ⟨m, hm, hev⟩⟩
    rcases hex with ⟨A, hA⟩
    let z : ℤ := Int.floor α
    refine Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨A, ?_⟩⟩
    exact ⟨⟨Int.floor_le α, Int.lt_floor_add_one α⟩, hA⟩
  exact measure_mono_null h_cover
    (measure_iUnion_null (fun z => measure_iUnion_null (volume_avoid_tail_int_zero z)))

/-! ### Section 4: Deterministic Discrepancy & Cosine Jump on Hit Blocks -/

lemma bddAbove_discrepancyOpen (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    BddAbove { d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      d = |(((Finset.Icc 1 N).filter (fun n =>
        a < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < b)).card : ℝ) -
          (b - a) * (N : ℝ)| } := by
  refine ⟨2 * (N : ℝ), ?_⟩
  rintro d ⟨a, b, ha, hab, hb, rfl⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n =>
      a < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < b)).card : ℝ) ≤ (N : ℝ) := by
    have h1 : ((Finset.Icc 1 N).filter (fun n =>
        a < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < b)).card ≤
        (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 N).card ≤ N := by simp
    exact Nat.cast_le.2 (le_trans h1 h2)
  have hcard0 : (0 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n =>
      a < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < b)).card : ℝ) :=
    Nat.cast_nonneg _
  have hlen0 : 0 ≤ (b - a) * (N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hlen1 : (b - a) * (N : ℝ) ≤ 1 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

lemma bddAbove_discrepancyIco (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    BddAbove { d : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      d = |(((Finset.Icc 1 N).filter (fun n =>
        Int.fract ((x n : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) -
          (b - a) * (N : ℝ)| } := by
  refine ⟨2 * (N : ℝ), ?_⟩
  rintro d ⟨a, b, ha, hab, hb, rfl⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Icc 1 N)
      (fun n => Int.fract ((x n : ℝ) * α) ∈ Set.Ico a b)
    have h2 : (Finset.Icc 1 N).card ≤ N := by simp
    exact Nat.cast_le.2 (le_trans h1 h2)
  have hcard0 : (0 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) := Nat.cast_nonneg _
  have hlen0 : 0 ≤ (b - a) * (N : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hlen1 : (b - a) * (N : ℝ) ≤ 1 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

lemma bddAbove_discrepancyInterval (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    BddAbove { d : ℝ | ∃ I : Set ℝ, I ⊆ Set.Icc 0 1 ∧ I.OrdConnected ∧
      d = |(((Finset.Icc 1 N).filter (fun n =>
        Int.fract ((x n : ℝ) * α) ∈ I)).card : ℝ) -
          (volume I).toReal * (N : ℝ)| } := by
  refine ⟨2 * (N : ℝ), ?_⟩
  rintro d ⟨I, hI, _, rfl⟩
  have hcard : (((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ I)).card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_filter_le (Finset.Icc 1 N) (fun n => Int.fract ((x n : ℝ) * α) ∈ I)
    have h2 : (Finset.Icc 1 N).card ≤ N := by simp
    exact Nat.cast_le.2 (le_trans h1 h2)
  have hcard0 : (0 : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ I)).card : ℝ) := Nat.cast_nonneg _
  have hvol_le : volume I ≤ 1 := by
    have hsub := measure_mono (μ := volume) hI
    rw [Real.volume_Icc] at hsub
    norm_num at hsub
    exact hsub
  have hvol1 : (volume I).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hvol_le
    simpa using this
  have hlen0 : 0 ≤ (volume I).toReal * (N : ℝ) :=
    mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hlen1 : (volume I).toReal * (N : ℝ) ≤ 1 * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hvol1 (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

lemma le_discrepancyOpen_quarter (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun n =>
      0 < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < 1 / 4)).card : ℝ) -
        (1 / 4 : ℝ) * (N : ℝ)| ≤ discrepancyOpen x α N := by
  apply le_csSup (bddAbove_discrepancyOpen x α N)
  refine ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [sub_zero]

lemma le_discrepancyIco_quarter (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun n =>
      Int.fract ((x n : ℝ) * α) ∈ Set.Ico (0 : ℝ) (1 / 4))).card : ℝ) -
        (1 / 4 : ℝ) * (N : ℝ)| ≤ discrepancyIco x α N := by
  apply le_csSup (bddAbove_discrepancyIco x α N)
  refine ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [sub_zero]

lemma le_discrepancyInterval_quarter (x : ℕ → ℕ) (α : ℝ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun n =>
      0 < Int.fract ((x n : ℝ) * α) ∧ Int.fract ((x n : ℝ) * α) < 1 / 4)).card : ℝ) -
        (1 / 4 : ℝ) * (N : ℝ)| ≤ discrepancyInterval x α N := by
  apply le_csSup (bddAbove_discrepancyInterval x α N)
  refine ⟨Set.Ioo (0 : ℝ) (1 / 4), ?_, Set.ordConnected_Ioo, ?_⟩
  · intro z hz; exact ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) (by norm_num)⟩
  · have hvol : (volume (Set.Ioo (0 : ℝ) (1 / 4))).toReal = 1 / 4 := by
      rw [Real.volume_Ioo]
      norm_num
    rw [hvol]
    congr 1
    congr 1
    congr 1
    congr 1
    ext n
    simp [Set.mem_Ioo]

lemma block_hit_pointwise {m j : ℕ} {α : ℝ} (hev : Event m α) (hj : j < blockLen m) :
    0 < Int.fract ((seq (cumLen m + j + 1) : ℝ) * α) ∧
      Int.fract ((seq (cumLen m + j + 1) : ℝ) * α) < 1 / 4 ∧
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α) := by
  let δ : ℝ := Int.fract (((2 : ℝ) ^ (shiftExp m)) * α)
  let K : ℤ := Int.floor (((2 : ℝ) ^ (shiftExp m)) * α)
  have h_decomp : ((2 : ℝ) ^ (shiftExp m)) * α = δ + (K : ℝ) := by
    dsimp [δ, K]
    unfold Int.fract
    ring
  have hbw_pos : (0 : ℝ) < (2 : ℝ) ^ (bitWidth m) := pow_pos (by norm_num) _
  have hδ1 : (1 : ℝ) / ((2 : ℝ) ^ (bitWidth m)) ≤ δ := hev.1
  have hδ2 : δ < 2 / ((2 : ℝ) ^ (bitWidth m)) := hev.2
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos one_pos hbw_pos) hδ1
  have hj_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos j)
  have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (blockLen m : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hj)
  have hL_pos : (0 : ℝ) < (blockLen m : ℝ) := Nat.cast_pos.2 (blockLen_pos m)
  have hmul_pos : 0 < ((j + 1 : ℕ) : ℝ) * δ := mul_pos hj_pos hδ_pos
  have hmul_lt : ((j + 1 : ℕ) : ℝ) * δ < 1 / 8 := by
    calc ((j + 1 : ℕ) : ℝ) * δ ≤ (blockLen m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right hj_le (le_of_lt hδ_pos)
      _ < (blockLen m : ℝ) * (2 / ((2 : ℝ) ^ (bitWidth m))) :=
          mul_lt_mul_of_pos_left hδ2 hL_pos
      _ = (blockLen m : ℝ) * (2 / (16 * (blockLen m : ℝ))) := by
          rw [pow_bitWidth_real]
      _ = 1 / 8 := by
          have hL_ne : (blockLen m : ℝ) ≠ 0 := ne_of_gt hL_pos
          field_simp [hL_ne]
          norm_num
  have hseq_eval : ((seq (cumLen m + j + 1) : ℝ) * α) =
      ((j + 1 : ℕ) : ℝ) * δ + ((((j + 1 : ℤ) * K) : ℤ) : ℝ) := by
    rw [seq_block_eval m j hj]
    push_cast
    calc ((2 : ℝ) ^ (shiftExp m)) * ((j : ℝ) + 1) * α
        = ((j : ℝ) + 1) * (((2 : ℝ) ^ (shiftExp m)) * α) := by ring
      _ = ((j : ℝ) + 1) * (δ + (K : ℝ)) := by rw [h_decomp]
      _ = ((j : ℝ) + 1) * δ + ((j : ℝ) + 1) * (K : ℝ) := by ring
  have hfract_eq : Int.fract ((seq (cumLen m + j + 1) : ℝ) * α) = ((j + 1 : ℕ) : ℝ) * δ := by
    rw [hseq_eval, Int.fract_add_intCast]
    exact Int.fract_eq_self.2 ⟨le_of_lt hmul_pos, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hfract_eq]; exact hmul_pos
  · rw [hfract_eq]; linarith
  · have hcos_eq :
        Real.cos (2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α) =
          Real.cos (2 * Real.pi * (((j + 1 : ℕ) : ℝ) * δ)) := by
      have harg : 2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α =
          2 * Real.pi * (((j + 1 : ℕ) : ℝ) * δ) +
            ((((j + 1 : ℤ) * K) : ℤ) : ℝ) * (2 * Real.pi) := by
        calc 2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α
            = 2 * Real.pi * ((seq (cumLen m + j + 1) : ℝ) * α) := by ring
          _ = 2 * Real.pi * (((j + 1 : ℕ) : ℝ) * δ + ((((j + 1 : ℤ) * K) : ℤ) : ℝ)) := by
              rw [hseq_eval]
          _ = 2 * Real.pi * (((j + 1 : ℕ) : ℝ) * δ) +
                ((((j + 1 : ℤ) * K) : ℤ) : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq, ← Real.cos_pi_div_three]
    have hpi : 0 < Real.pi := Real.pi_pos
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · exact mul_nonneg (by linarith) (le_of_lt hmul_pos)
    · linarith
    · nlinarith

lemma filter_card_add_block (P : ℕ → Prop) [DecidablePred P] (A k : ℕ) (hP : ∀ j < k, P (A + j + 1)) :
    ((Finset.Icc 1 (A + k)).filter P).card = ((Finset.Icc 1 A).filter P).card + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_ins : Finset.Icc 1 (A + (k + 1)) = insert (A + k + 1) (Finset.Icc 1 (A + k)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : A + k + 1 ∉ Finset.Icc 1 (A + k) := by
      simp only [Finset.mem_Icc]; omega
    rw [h_ins, Finset.filter_insert, if_pos (hP k (Nat.lt_succ_self k)),
      Finset.card_insert_of_notMem (fun h => h_not_mem (Finset.mem_of_mem_filter _ h)),
      ih (fun j hj => hP j (Nat.lt_succ_of_lt hj))]
    omega

lemma sum_Icc_add_block (f : ℕ → ℝ) (A k : ℕ) :
    ∑ n ∈ Finset.Icc 1 (A + k), f n =
      (∑ n ∈ Finset.Icc 1 A, f n) + ∑ j ∈ Finset.range k, f (A + j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h_ins : Finset.Icc 1 (A + (k + 1)) = insert (A + k + 1) (Finset.Icc 1 (A + k)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : A + k + 1 ∉ Finset.Icc 1 (A + k) := by
      simp only [Finset.mem_Icc]; omega
    rw [h_ins, Finset.sum_insert h_not_mem, ih, Finset.sum_range_succ]
    ring

lemma max_abs_pair_of_sub {u v Δ : ℝ} (h : Δ ≤ v - u) :
    Δ / 2 ≤ |u| ∨ Δ / 2 ≤ |v| := by
  by_contra hnot
  have h1 : |u| < Δ / 2 := lt_of_not_ge (fun hu => hnot (Or.inl hu))
  have h2 : |v| < Δ / 2 := lt_of_not_ge (fun hv => hnot (Or.inr hv))
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  linarith

lemma block_hit_jumps {m : ℕ} {α : ℝ} (hev : Event m α) :
    (∃ N : ℕ, cumLen m ≤ N ∧ N ≤ cumLen (m + 1) ∧
      (3 / 8 : ℝ) * (blockLen m : ℝ) ≤ discrepancyOpen seq α N ∧
      (3 / 8 : ℝ) * (blockLen m : ℝ) ≤ discrepancyInterval seq α N) ∧
    (∃ N : ℕ, cumLen m ≤ N ∧ N ≤ cumLen (m + 1) ∧
      (3 / 8 : ℝ) * (blockLen m : ℝ) ≤ discrepancyIco seq α N) ∧
    (∃ N : ℕ, cumLen m ≤ N ∧ N ≤ cumLen (m + 1) ∧
      (1 / 4 : ℝ) * (blockLen m : ℝ) ≤ trigCosineSumAbs seq α N) := by
  have hL_le : cumLen m ≤ cumLen (m + 1) := cumLen_strictMono.monotone (Nat.le_succ m)
  refine ⟨?_, ?_, ?_⟩
  · set c0 : ℕ := ((Finset.Icc 1 (cumLen m)).filter (fun n =>
      0 < Int.fract ((seq n : ℝ) * α) ∧ Int.fract ((seq n : ℝ) * α) < 1 / 4)).card
    set c1 : ℕ := ((Finset.Icc 1 (cumLen (m + 1))).filter (fun n =>
      0 < Int.fract ((seq n : ℝ) * α) ∧ Int.fract ((seq n : ℝ) * α) < 1 / 4)).card
    have hcard_eq : c1 = c0 + blockLen m := by
      dsimp only [c0, c1]
      rw [cumLen_succ]
      exact filter_card_add_block _ (cumLen m) (blockLen m) (fun j hj => by
        have hp := block_hit_pointwise hev hj
        exact ⟨hp.1, hp.2.1⟩)
    have hdiff : (3 / 4 : ℝ) * (blockLen m : ℝ) ≤
        ((c1 : ℝ) - (1 / 4 : ℝ) * (cumLen (m + 1) : ℝ)) -
          ((c0 : ℝ) - (1 / 4 : ℝ) * (cumLen m : ℝ)) := by
      rw [hcard_eq, cumLen_succ]
      push_cast
      linarith
    rcases max_abs_pair_of_sub hdiff with hu | hv
    · refine ⟨cumLen m, le_rfl, hL_le, ?_, ?_⟩
      · exact le_trans (by linarith) (le_discrepancyOpen_quarter seq α (cumLen m))
      · exact le_trans (by linarith) (le_discrepancyInterval_quarter seq α (cumLen m))
    · refine ⟨cumLen (m + 1), hL_le, le_rfl, ?_, ?_⟩
      · exact le_trans (by linarith) (le_discrepancyOpen_quarter seq α (cumLen (m + 1)))
      · exact le_trans (by linarith) (le_discrepancyInterval_quarter seq α (cumLen (m + 1)))
  · set c0 : ℕ := ((Finset.Icc 1 (cumLen m)).filter (fun n =>
      Int.fract ((seq n : ℝ) * α) ∈ Set.Ico (0 : ℝ) (1 / 4))).card
    set c1 : ℕ := ((Finset.Icc 1 (cumLen (m + 1))).filter (fun n =>
      Int.fract ((seq n : ℝ) * α) ∈ Set.Ico (0 : ℝ) (1 / 4))).card
    have hcard_eq : c1 = c0 + blockLen m := by
      dsimp only [c0, c1]
      rw [cumLen_succ]
      exact filter_card_add_block _ (cumLen m) (blockLen m) (fun j hj => by
        have hp := block_hit_pointwise hev hj
        exact ⟨le_of_lt hp.1, hp.2.1⟩)
    have hdiff : (3 / 4 : ℝ) * (blockLen m : ℝ) ≤
        ((c1 : ℝ) - (1 / 4 : ℝ) * (cumLen (m + 1) : ℝ)) -
          ((c0 : ℝ) - (1 / 4 : ℝ) * (cumLen m : ℝ)) := by
      rw [hcard_eq, cumLen_succ]
      push_cast
      linarith
    rcases max_abs_pair_of_sub hdiff with hu | hv
    · refine ⟨cumLen m, le_rfl, hL_le, ?_⟩
      exact le_trans (by linarith) (le_discrepancyIco_quarter seq α (cumLen m))
    · refine ⟨cumLen (m + 1), hL_le, le_rfl, ?_⟩
      exact le_trans (by linarith) (le_discrepancyIco_quarter seq α (cumLen (m + 1)))
  · set s0 : ℝ := ∑ n ∈ Finset.Icc 1 (cumLen m), Real.cos (2 * Real.pi * (seq n : ℝ) * α)
    set s1 : ℝ := ∑ n ∈ Finset.Icc 1 (cumLen (m + 1)), Real.cos (2 * Real.pi * (seq n : ℝ) * α)
    have hdiff : (1 / 2 : ℝ) * (blockLen m : ℝ) ≤ s1 - s0 := by
      dsimp only [s0, s1]
      rw [cumLen_succ, sum_Icc_add_block (fun n => Real.cos (2 * Real.pi * (seq n : ℝ) * α))
        (cumLen m) (blockLen m)]
      have hblk : (1 / 2 : ℝ) * (blockLen m : ℝ) ≤
          ∑ j ∈ Finset.range (blockLen m),
            Real.cos (2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α) := by
        calc (1 / 2 : ℝ) * (blockLen m : ℝ)
            = ∑ _j ∈ Finset.range (blockLen m), (1 / 2 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ j ∈ Finset.range (blockLen m),
                Real.cos (2 * Real.pi * (seq (cumLen m + j + 1) : ℝ) * α) :=
              Finset.sum_le_sum (fun j hj => (block_hit_pointwise hev (Finset.mem_range.1 hj)).2.2)
      linarith
    rcases max_abs_pair_of_sub hdiff with hu | hv
    · refine ⟨cumLen m, le_rfl, hL_le, ?_⟩
      unfold trigCosineSumAbs
      linarith
    · refine ⟨cumLen (m + 1), hL_le, le_rfl, ?_⟩
      unfold trigCosineSumAbs
      linarith

lemma blockLen_sq_ge_n_log_n {m N : ℕ} (hm : 1 ≤ m) (hN1 : cumLen m ≤ N) (hN2 : N ≤ cumLen (m + 1)) :
    ((2 : ℝ) ^ (uOf m)) * ((N : ℝ) * Real.log (N : ℝ)) ≤ 20 * ((blockLen m : ℝ) ^ 2) := by
  have hN_ge : 128 ≤ N := by
    have := cumLen_ge_mul m
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (by omega))
  have hM_le1 : cumLen (m + 1) ≤ (m + 1) * blockLen m := cumLen_succ_le_mul m
  have hm_lt_pow : m + 1 < 2 ^ (kOf m + 1) := hm_succ_lt_pow_kOf m
  have hM_le2 : cumLen (m + 1) ≤ 2 ^ (kOf m + 1) * blockLen m :=
    le_trans hM_le1 (Nat.mul_le_mul_right _ (le_of_lt hm_lt_pow))
  have hr_le_k : rOf m ≤ kOf m := rOf_le_kOf m
  have hu_le_k : uOf m ≤ kOf m := uOf_le_kOf m
  have hexp_le : kOf m + 1 + sOf m ≤ 5 * kOf m := by
    rw [sOf_def]
    have := kOf_ge_four m
    omega
  have hN_le_5k : N ≤ 2 ^ (5 * kOf m) := by
    calc N ≤ cumLen (m + 1) := hN2
      _ ≤ 2 ^ (kOf m + 1) * blockLen m := hM_le2
      _ = 2 ^ (kOf m + 1 + sOf m) := by rw [blockLen_eq_pow_sOf, ← pow_add]
      _ ≤ 2 ^ (5 * kOf m) := Nat.pow_le_pow_right (by norm_num) hexp_le
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    norm_num at h
    exact h
  have hN_le_exp : (N : ℝ) ≤ Real.exp (5 * (kOf m : ℝ)) := by
    calc (N : ℝ) ≤ ((2 ^ (5 * kOf m) : ℕ) : ℝ) := Nat.cast_le.2 hN_le_5k
      _ = (2 : ℝ) ^ (5 * kOf m) := by push_cast; rfl
      _ ≤ (Real.exp 1) ^ (5 * kOf m) := pow_le_pow_left₀ (by norm_num) h2_le_exp1 _
      _ = Real.exp (((5 * kOf m : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 (5 * kOf m)).symm
      _ = Real.exp (5 * (kOf m : ℝ)) := by push_cast; ring_nf
  have hlog_le_5k : Real.log (N : ℝ) ≤ 5 * (kOf m : ℝ) :=
    (Real.log_le_iff_le_exp hN_pos).2 hN_le_exp
  have hk_lt_r : kOf m < 2 ^ (rOf m + 1) := kOf_lt_pow_rOf_succ m
  have hlog_le_r : Real.log (N : ℝ) ≤ 10 * ((2 : ℝ) ^ (rOf m)) := by
    have hk_real : (kOf m : ℝ) ≤ 2 * ((2 : ℝ) ^ (rOf m)) := by
      have hnat : kOf m ≤ 2 * 2 ^ (rOf m) := by
        have h1 := le_of_lt hk_lt_r
        rw [pow_succ, mul_comm] at h1
        exact h1
      exact_mod_cast hnat
    linarith
  have hN_real : (N : ℝ) ≤ 2 * ((2 : ℝ) ^ (kOf m)) * (blockLen m : ℝ) := by
    have h1 : N ≤ 2 * 2 ^ (kOf m) * blockLen m := by
      calc N ≤ cumLen (m + 1) := hN2
        _ ≤ 2 ^ (kOf m + 1) * blockLen m := hM_le2
        _ = 2 * 2 ^ (kOf m) * blockLen m := by rw [pow_succ, mul_comm (2 ^ kOf m) 2]
    exact_mod_cast h1
  have hrhs_nonneg : 0 ≤ 2 * ((2 : ℝ) ^ (kOf m)) * (blockLen m : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)
  have hprod_le :
      (N : ℝ) * Real.log (N : ℝ) ≤
        20 * ((2 : ℝ) ^ (kOf m)) * ((2 : ℝ) ^ (rOf m)) * (blockLen m : ℝ) := by
    calc (N : ℝ) * Real.log (N : ℝ)
        ≤ (2 * ((2 : ℝ) ^ (kOf m)) * (blockLen m : ℝ)) * (10 * ((2 : ℝ) ^ (rOf m))) :=
          mul_le_mul hN_real hlog_le_r hlog_nonneg hrhs_nonneg
      _ = 20 * ((2 : ℝ) ^ (kOf m)) * ((2 : ℝ) ^ (rOf m)) * (blockLen m : ℝ) := by ring
  calc ((2 : ℝ) ^ (uOf m)) * ((N : ℝ) * Real.log (N : ℝ))
      ≤ ((2 : ℝ) ^ (uOf m)) * (20 * ((2 : ℝ) ^ (kOf m)) * ((2 : ℝ) ^ (rOf m)) * (blockLen m : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (by norm_num) _)
    _ = 20 * (((2 : ℝ) ^ (kOf m)) * ((2 : ℝ) ^ (rOf m)) * ((2 : ℝ) ^ (uOf m))) * (blockLen m : ℝ) := by
        ring
    _ = 20 * ((blockLen m : ℝ) ^ 2) := by
        rw [← blockLen_real_decomp m]
        ring

lemma c_sqrt_le_quarter_blockLen {m N : ℕ} {C : ℝ}
    (hm : 1 ≤ m) (hN1 : cumLen m ≤ N) (hN2 : N ≤ cumLen (m + 1))
    (hu : 320 * (max C 0) ^ 2 ≤ ((2 : ℝ) ^ (uOf m))) :
    C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (1 / 4 : ℝ) * (blockLen m : ℝ) := by
  have hN_ge : 128 ≤ N := by have := cumLen_ge_mul m; omega
  have hNL_nonneg : 0 ≤ (N : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 (by omega)))
  have hmain := blockLen_sq_ge_n_log_n hm hN1 hN2
  have hsq : ((max C 0) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ^ 2 ≤
      ((1 / 4 : ℝ) * (blockLen m : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hNL_nonneg]
    have h1 : 320 * (max C 0) ^ 2 * ((N : ℝ) * Real.log (N : ℝ)) ≤
        ((2 : ℝ) ^ (uOf m)) * ((N : ℝ) * Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hu hNL_nonneg
    linarith
  have hnonneg_rhs : 0 ≤ (1 / 4 : ℝ) * (blockLen m : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hnonneg_lhs : 0 ≤ (max C 0) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
    mul_nonneg (le_max_right C 0) (Real.sqrt_nonneg _)
  have habs : (max C 0) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤
      (1 / 4 : ℝ) * (blockLen m : ℝ) :=
    (sq_le_sq₀ hnonneg_lhs hnonneg_rhs).1 hsq
  calc C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
      ≤ (max C 0) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    _ ≤ (1 / 4 : ℝ) * (blockLen m : ℝ) := habs

lemma ae_seq_divergence_all :
    ∀ᵐ α : ℝ ∂volume, ∀ C : ℝ,
      (∃ᶠ N : ℕ in atTop,
        C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyOpen seq α N ∧
        C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyInterval seq α N) ∧
      (∃ᶠ N : ℕ in atTop,
        C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyIco seq α N) ∧
      (∃ᶠ N : ℕ in atTop,
        C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ trigCosineSumAbs seq α N) := by
  refine ae_frequently_event.mono (fun α hfreq C => ?_)
  let U : ℕ := Nat.ceil (320 * (max C 0) ^ 2)
  have hU_pow : 320 * (max C 0) ^ 2 ≤ ((2 : ℝ) ^ U) := by
    have h1 : 320 * (max C 0) ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
    have h2 : (U : ℝ) ≤ ((2 : ℝ) ^ U) := by
      exact_mod_cast le_of_lt (Nat.lt_pow_self (by norm_num))
    linarith
  have h_mk : ∀ N0 : ℕ, ∃ m : ℕ, 1 ≤ m ∧ N0 ≤ cumLen m ∧ U ≤ uOf m ∧ Event m α := by
    intro N0
    rw [Filter.frequently_atTop] at hfreq
    rcases hfreq (max 1 (max N0 (tower3 U))) with ⟨m, hm, hev⟩
    refine ⟨m, le_trans (le_max_left _ _) hm, ?_,
      uOf_ge_of_tower (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)), hev⟩
    have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have := cumLen_ge_mul m
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Filter.frequently_atTop]; intro N0
    rcases h_mk N0 with ⟨m, hm1, hmN0, hmU, hev⟩
    rcases (block_hit_jumps hev).1 with ⟨N, hN1, hN2, hd_open, hd_int⟩
    have hu_real : 320 * (max C 0) ^ 2 ≤ ((2 : ℝ) ^ (uOf m)) :=
      le_trans hU_pow (pow_le_pow_right₀ (by norm_num) hmU)
    have hcs := c_sqrt_le_quarter_blockLen hm1 hN1 hN2 hu_real
    have hq : (1 / 4 : ℝ) * (blockLen m : ℝ) ≤ (3 / 8 : ℝ) * (blockLen m : ℝ) := by
      have : (0 : ℝ) ≤ (blockLen m : ℝ) := Nat.cast_nonneg _; linarith
    exact ⟨N, le_trans hmN0 hN1, le_trans hcs (le_trans hq hd_open),
      le_trans hcs (le_trans hq hd_int)⟩
  · rw [Filter.frequently_atTop]; intro N0
    rcases h_mk N0 with ⟨m, hm1, hmN0, hmU, hev⟩
    rcases (block_hit_jumps hev).2.1 with ⟨N, hN1, hN2, hd_ico⟩
    have hu_real : 320 * (max C 0) ^ 2 ≤ ((2 : ℝ) ^ (uOf m)) :=
      le_trans hU_pow (pow_le_pow_right₀ (by norm_num) hmU)
    have hcs := c_sqrt_le_quarter_blockLen hm1 hN1 hN2 hu_real
    have hq : (1 / 4 : ℝ) * (blockLen m : ℝ) ≤ (3 / 8 : ℝ) * (blockLen m : ℝ) := by
      have : (0 : ℝ) ≤ (blockLen m : ℝ) := Nat.cast_nonneg _; linarith
    exact ⟨N, le_trans hmN0 hN1, le_trans hcs (le_trans hq hd_ico)⟩
  · rw [Filter.frequently_atTop]; intro N0
    rcases h_mk N0 with ⟨m, hm1, hmN0, hmU, hev⟩
    rcases (block_hit_jumps hev).2.2 with ⟨N, hN1, hN2, hd_cos⟩
    have hu_real : 320 * (max C 0) ^ 2 ≤ ((2 : ℝ) ^ (uOf m)) :=
      le_trans hU_pow (pow_le_pow_right₀ (by norm_num) hmU)
    have hcs := c_sqrt_le_quarter_blockLen hm1 hN1 hN2 hu_real
    exact ⟨N, le_trans hmN0 hN1, le_trans hcs hd_cos⟩

/-- **Main Constructive Theorem (Berkes–Philipp 1994 / Disproof of Erdős Problem #992):**
There exists a strictly increasing sequence of positive integers `x` (`seq`) such that for
Lebesgue-almost every real `α`, and for every constant `C : ℝ`, each of `discrepancyOpen`,
`discrepancyIco`, `discrepancyInterval`, and `trigCosineSumAbs` exceeds
`C * √(N log N)` for infinitely many `N`. -/
theorem berkes_philipp_discrepancy_divergence :
    ∃ x : ℕ → ℕ, StrictMono x ∧ (∀ n ≥ 1, 0 < x n) ∧
      ∀ᵐ α : ℝ ∂volume, ∀ C : ℝ,
        (∃ᶠ N : ℕ in atTop,
          C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyOpen x α N ∧
          C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyInterval x α N) ∧
        (∃ᶠ N : ℕ in atTop,
          C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ discrepancyIco x α N) ∧
        (∃ᶠ N : ℕ in atTop,
          C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ trigCosineSumAbs x α N) :=
  ⟨seq, seq_strictMono, seq_pos, ae_seq_divergence_all⟩

/-! ### Section 5: Explicit Disproofs of Both Erdős #992 Conjectures -/

lemma sqrt_n_log_n_eq_rpow {N : ℕ} (hN : 4 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) =
      Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.2 (by omega))
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hN0]

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  rw [Real.exp_neg] at hhalf
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hexp_pos).1 hhalf
    norm_num at hmul
    exact hmul
  have h1 : (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [h1, Real.exp_add]
  nlinarith

lemma log_log_rpow_le_log_half {N : ℕ} {c : ℝ} (hN : 4 ≤ N) (hc : 0 < c) :
    (Real.log (Real.log (N : ℝ))) ^ c ≤
      ((2 * c) ^ c) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.2 hN
  have hexp1_le_N : Real.exp 1 ≤ (N : ℝ) := le_trans exp_one_le_four hN_ge4
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1_le_N
  have hy_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlog_ge1
  let δ : ℝ := 1 / (2 * c)
  have hδ_pos : 0 < δ := div_pos one_pos (mul_pos (by norm_num) hc)
  have hyd_pos : 0 < (Real.log (N : ℝ)) ^ δ := Real.rpow_pos_of_pos hy_pos δ
  have h_log_yd : Real.log ((Real.log (N : ℝ)) ^ δ) ≤ (Real.log (N : ℝ)) ^ δ := by
    have h1 := Real.add_one_le_exp (Real.log ((Real.log (N : ℝ)) ^ δ))
    rw [Real.exp_log hyd_pos] at h1
    linarith
  rw [Real.log_rpow hy_pos] at h_log_yd
  have h_loglog_le : Real.log (Real.log (N : ℝ)) ≤ (2 * c) * (Real.log (N : ℝ)) ^ δ := by
    have hc2 : 0 < 2 * c := mul_pos (by norm_num) hc
    dsimp [δ] at h_log_yd
    have hmul := mul_le_mul_of_nonneg_left h_log_yd (le_of_lt hc2)
    have hcancel : (2 * c) * (1 / (2 * c) * Real.log (Real.log (N : ℝ))) =
        Real.log (Real.log (N : ℝ)) := by
      field_simp [ne_of_gt hc2]
    linarith
  calc (Real.log (Real.log (N : ℝ))) ^ c
      ≤ ((2 * c) * (Real.log (N : ℝ)) ^ δ) ^ c :=
        Real.rpow_le_rpow hloglog_nonneg h_loglog_le (le_of_lt hc)
    _ = ((2 * c) ^ c) * (((Real.log (N : ℝ)) ^ δ) ^ c) :=
        Real.mul_rpow (le_of_lt (mul_pos (by norm_num) hc)) (le_of_lt hyd_pos)
    _ = ((2 * c) ^ c) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (le_of_lt hy_pos)]
        congr 2
        dsimp [δ]
        field_simp [ne_of_gt hc]

lemma exists_alpha_in_Icc_from_ae {P Q : ℝ → Prop}
    (hP : ∀ᵐ α : ℝ ∂volume, P α)
    (hQ : ∀ᵐ α ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), Q α) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, P α ∧ Q α := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_rest : ∀ᵐ α ∂μ, P α := ae_restrict_of_ae hP
  have hPQ : ∀ᵐ α ∂μ, P α ∧ Q α := hP_rest.and hQ
  have hne : μ Set.univ ≠ 0 := by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have h_nonempty : ({α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ P α ∧ Q α}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hzero : μ {α : ℝ | P α ∧ Q α} = 0 := by
      dsimp [μ]
      rw [Measure.restrict_apply' measurableSet_Icc]
      have heq : {α : ℝ | P α ∧ Q α} ∩ Set.Icc 0 1 =
          {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ P α ∧ Q α} := by
        ext α; simp [and_comm]
      rw [heq, hemp, measure_empty]
    have hcompl : μ ({α : ℝ | P α ∧ Q α}ᶜ) = 0 := ae_iff.1 hPQ
    have huniv : μ Set.univ ≤ μ {α : ℝ | P α ∧ Q α} + μ ({α : ℝ | P α ∧ Q α}ᶜ) := by
      rw [← Set.union_compl_self {α : ℝ | P α ∧ Q α}]
      exact measure_union_le (μ := μ) _ _
    rw [hzero, hcompl, add_zero, le_zero_iff] at huniv
    exact hne huniv
  rcases h_nonempty with ⟨α, hα1, hα2⟩
  exact ⟨α, hα1, hα2⟩

private lemma refute_log_smallO_of_div {D : (ℕ → ℕ) → ℝ → ℕ → ℝ}
    (hdiv : ∀ᵐ α : ℝ ∂volume, ∀ C : ℝ,
      ∃ᶠ N : ℕ in atTop, C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ D seq α N) :
    ¬ Erdos992ConjectureLogSmallO D := by
  intro hconj
  have hQ := hconj seq seq_pos seq_strictMonoOn
  rcases exists_alpha_in_Icc_from_ae hdiv hQ with ⟨α, _, hα_div, hα_conj⟩
  rcases hα_conj ((1 : ℝ) / 2) (by norm_num) with ⟨C, hC_pos, hev_ub⟩
  have hev4 : ∀ᶠ N : ℕ in atTop, 4 ≤ N := eventually_ge_atTop 4
  have hev_comb := hev_ub.and hev4
  have hfreq := hα_div (C + 1)
  rcases (hfreq.and_eventually hev_comb).exists with ⟨N, hlb, hub, hN4⟩
  rw [mul_assoc, sqrt_n_log_n_eq_rpow hN4] at hub
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    apply Real.sqrt_pos.2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (Nat.one_lt_cast.2 (by omega))
    exact mul_pos hN_pos hL_pos
  nlinarith

private lemma refute_iterated_log_of_div {D : (ℕ → ℕ) → ℝ → ℕ → ℝ}
    (hdiv : ∀ᵐ α : ℝ ∂volume, ∀ C : ℝ,
      ∃ᶠ N : ℕ in atTop, C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ D seq α N) :
    ¬ Erdos992ConjectureIteratedLog D := by
  intro hconj
  have hQ := hconj seq seq_pos seq_strictMonoOn
  rcases exists_alpha_in_Icc_from_ae hdiv hQ with ⟨α, _, hα_div, hα_conj⟩
  rcases hα_conj with ⟨C, c, hC_pos, hc_pos, hev_ub⟩
  let C' : ℝ := C * ((2 * c) ^ c)
  have hev4 : ∀ᶠ N : ℕ in atTop, 4 ≤ N := eventually_ge_atTop 4
  have hev_comb := hev_ub.and hev4
  have hfreq := hα_div (C' + 1)
  rcases (hfreq.and_eventually hev_comb).exists with ⟨N, hlb, hub, hN4⟩
  have hll := log_log_rpow_le_log_half hN4 hc_pos
  have hN_half_nonneg : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hub2 : D seq α N ≤ C' * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    calc D seq α N
        ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (Real.log (N : ℝ))) ^ c := hub
      _ ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2) * (((2 * c) ^ c) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hll (mul_nonneg (le_of_lt hC_pos) hN_half_nonneg)
      _ = C' * ((N : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) := by
          dsimp [C']; ring
      _ = C' * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
          rw [sqrt_n_log_n_eq_rpow hN4]
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    apply Real.sqrt_pos.2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (Nat.one_lt_cast.2 (by omega))
    exact mul_pos hN_pos hL_pos
  nlinarith

theorem erdos_992_disproved_log_smallO_open :
    ¬ Erdos992ConjectureLogSmallO discrepancyOpen :=
  refute_log_smallO_of_div (ae_seq_divergence_all.mono (fun _ h C => ((h C).1.mono (fun _ hN => hN.1))))

theorem erdos_992_disproved_log_smallO_ico :
    ¬ Erdos992ConjectureLogSmallO discrepancyIco :=
  refute_log_smallO_of_div (ae_seq_divergence_all.mono (fun _ h C => (h C).2.1))

theorem erdos_992_disproved_log_smallO_interval :
    ¬ Erdos992ConjectureLogSmallO discrepancyInterval :=
  refute_log_smallO_of_div (ae_seq_divergence_all.mono (fun _ h C => ((h C).1.mono (fun _ hN => hN.2))))

theorem erdos_992_disproved_iterated_log_open :
    ¬ Erdos992ConjectureIteratedLog discrepancyOpen :=
  refute_iterated_log_of_div (ae_seq_divergence_all.mono (fun _ h C => ((h C).1.mono (fun _ hN => hN.1))))

theorem erdos_992_disproved_iterated_log_ico :
    ¬ Erdos992ConjectureIteratedLog discrepancyIco :=
  refute_iterated_log_of_div (ae_seq_divergence_all.mono (fun _ h C => (h C).2.1))

theorem erdos_992_disproved_iterated_log_interval :
    ¬ Erdos992ConjectureIteratedLog discrepancyInterval :=
  refute_iterated_log_of_div (ae_seq_divergence_all.mono (fun _ h C => ((h C).1.mono (fun _ hN => hN.2))))

end Erdos992
