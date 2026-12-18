import Mathlib

open Finset
open scoped Real

private noncomputable def ramp (x : ℝ) := 1/2 + (1/π) * Real.arctan x

private lemma rampPos (U x : ℝ) (hu : 0 < U) (hx : U ≤ x) :
    |ramp x - 1| ≤ 1/U := by
  have hp := Real.pi_pos
  have hx' := hu.trans_le hx
  have hn := Real.arctan_lt_pi_div_two x
  have he : ramp x - 1 = -(Real.arctan x⁻¹ / π) := by
    rw [ramp, Real.arctan_inv_of_pos hx']
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg
    (div_nonneg (Real.arctan_nonneg.mpr (by positivity)) hp.le)]
  exact (div_le_self (Real.arctan_nonneg.mpr (by positivity))
    (by linarith [Real.pi_gt_three])).trans ((Real.arctan_le_self
      (by positivity)).trans (by rw [← one_div]; exact one_div_le_one_div_of_le hu hx))

private lemma rampGap (U u : ℝ) (hu : 0 < U) (hp : 0 ≤ u) (n : ℕ) :
    |ramp (U*(u-n)) - (if n ≤ ⌊u⌋₊ then 1 else 0)| ≤
      1/U + (if n = ⌊u⌋₊ then 1 else 0) + (if n = ⌊u⌋₊ + 1 then 1 else 0) := by
  have hn := Nat.floor_le hp
  have hn' := Nat.lt_floor_add_one u
  have hm (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 := by
    have h := Real.pi_pos
    unfold ramp
    constructor <;> field_simp <;>
      linarith [Real.arctan_lt_pi_div_two x,Real.neg_pi_div_two_lt_arctan x]
  have ht : 0 < 1/U := by positivity
  by_cases h : n = ⌊u⌋₊
  · rw [ite_eq_left h, ite_eq_left (le_of_eq h), ite_eq_right (by omega : n ≠ ⌊u⌋₊+1)]
    exact abs_le.mpr ⟨by linarith [(hm (U*(u-n))).1], by linarith [(hm (U*(u-n))).2]⟩
  by_cases h' : n = ⌊u⌋₊+1
  · rw [ite_eq_right h, ite_eq_left h', ite_eq_right (by omega : ¬n ≤ ⌊u⌋₊)]
    exact abs_le.mpr ⟨by linarith [(hm (U*(u-n))).1], by linarith [(hm (U*(u-n))).2]⟩
  rw [ite_eq_right h, ite_eq_right h', add_zero, add_zero]
  by_cases hl : n ≤ ⌊u⌋₊
  · have hd : (n:ℝ)+1 ≤ ⌊u⌋₊ := by exact_mod_cast (show n+1 ≤ ⌊u⌋₊ by omega)
    rw [ite_eq_left hl]
    exact rampPos U _ hu (le_mul_of_one_le_right hu.le (by linarith))
  · have hd : (⌊u⌋₊:ℝ)+2 ≤ n := by exact_mod_cast (show ⌊u⌋₊+2 ≤ n by omega)
    rw [ite_eq_right hl, sub_zero, show ramp (U*(u-n)) = -(ramp (U*(n-u)) - 1) by
      unfold ramp
      rw [show U*(u-n) = -(U*(n-u)) by ring, Real.arctan_neg]
      ring, abs_neg]
    exact rampPos U _ hu (le_mul_of_one_le_right hu.le (by linarith))

private lemma triangleBox (n M : ℕ) (f : ℕ → ℕ → ℝ) (hn : n ≤ M) :
    (∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n-a), f a b) =
    ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, f a b * (if a+b ≤ n then 1 else 0) := by
  calc
    _ = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 (n-a), f a b := by
      apply sum_subset (Icc_subset_Icc le_rfl hn)
      intro a ha ha'
      have h : n < a := by simp only [mem_Icc] at ha ha'; omega
      simp [Nat.sub_eq_zero_of_le h.le]
    _ = _ := by
      refine sum_congr rfl (fun a _ => ?_)
      simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
      congr 1
      ext b
      simp only [mem_filter, mem_Icc]
      omega

private lemma diagonalSize (M n : ℕ) :
    (∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, if a+b=n then (1:ℝ) else 0) ≤ n := by
  have hs (a : ℕ) (ha : a ∈ Icc 1 M) :
      (∑ b ∈ Icc 1 M, if a+b=n then (1:ℝ) else 0) ≤ if a ≤ n then 1 else 0 := by
    rw [sum_boole]
    split
    · have hc : ((Icc 1 M).filter (fun b => a+b=n)).card ≤ 1 := by
        apply card_le_one.mpr
        intro b hb c hc
        simp only [mem_filter] at hb hc
        omega
      exact_mod_cast hc
    · rename_i h
      have he : (Icc 1 M).filter (fun b => a+b=n) = ∅ := by
        ext b
        simp only [mem_filter, notMem_empty, iff_false]
        omega
      simp [he]
  apply (sum_le_sum hs).trans
  rw [sum_boole]
  have h : ((Icc 1 M).filter (fun a => a ≤ n)) ⊆ Icc 1 n := by
    intro a ha
    simp only [mem_filter, mem_Icc] at *
    omega
  exact_mod_cast (card_le_card h).trans (by rw [Nat.card_Icc]; omega : (Icc 1 n).card ≤ n)

theorem Conjectures.TriangleLogSaving.D04b : (∃ C : ℝ, 0 < C ∧
  ∀ (X : ℕ) (u : ℝ),
    3 ≤ X → (X : ℝ) ≤ u → u < (X : ℝ) ^ 2 + 1 →
    let U : ℝ := (X : ℝ) ^ 4
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
    let S : ℕ → ℝ := fun N => ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
    let SU : ℝ :=
      ∑ a ∈ Finset.Icc 1 (2 * X ^ 2), ∑ b ∈ Finset.Icc 1 (2 * X ^ 2),
        z a * z b * ((1 / 2 : ℝ) + (1 / Real.pi) * Real.arctan (U * (u - (a : ℝ) - (b : ℝ))))
    |SU - S ⌊u⌋₊| ≤ C * u * (Real.log (X : ℝ)) ^ 2) := by
  refine ⟨45, by norm_num, ?_⟩
  intro X u hx hl hh U z S SU
  have ht : (3:ℝ) ≤ X := by exact_mod_cast hx
  have xp : (0:ℝ) < X := by linarith
  have up : 0 ≤ u := by linarith
  have hp : 0 < U := by unfold U; positivity
  have hlog : 1 ≤ Real.log X := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 3) ht]
  let M := 2*X^2
  let A := Icc 1 M
  let n := ⌊u⌋₊
  have hnu : (n:ℝ) ≤ u := Nat.floor_le up
  have hn : n ≤ M := by
    have hm : (n:ℝ) ≤ M := by unfold M; push_cast; nlinarith
    exact_mod_cast hm
  have hz (a : ℕ) (ha : a ∈ A) : |z a| ≤ 3 * Real.log X := by
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    have hb : (a:ℝ) ≤ 2 * (X:ℝ)^2 := by exact_mod_cast ha2
    have ha' : (0:ℝ) < a := by exact_mod_cast ha1
    have he := Real.log_le_log ha' hb
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at he
    norm_num at he
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ X by linarith)
    unfold z
    exact abs_le.mpr ⟨by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := a)],
      by linarith [ArithmeticFunction.vonMangoldt_le_log (n := a)]⟩
  let H := fun a b : ℕ => 1/U + (if a+b=n then (1:ℝ) else 0) + (if a+b=n+1 then 1 else 0)
  have htot : (∑ a ∈ A, ∑ b ∈ A, H a b) ≤ 5 * u := by
    unfold H A
    simp_rw [sum_add_distrib]
    have hM : (∑ _a ∈ Icc 1 M, ∑ _b ∈ Icc 1 M, (1:ℝ)/U) = 4 := by
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, M, U]
      push_cast
      field_simp
      ring
    rw [hM]
    have he := diagonalSize M (n+1)
    rw [Nat.cast_add_one] at he
    linarith [diagonalSize M n]
  have he : S n = ∑ a ∈ A, ∑ b ∈ A, z a * z b * (if a+b ≤ n then 1 else 0) :=
    triangleBox n M (fun a b => z a*z b) hn
  change |SU - S n| ≤ _
  rw [he]
  unfold SU
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, (3 * Real.log X)^2 * H a b := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum (fun a ha => ?_)
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum (fun b hb => ?_)
      rw [← mul_sub, abs_mul, abs_mul, sq, show u - a - b = u - ↑(a+b : ℕ) by
        rw [Nat.cast_add]
        ring]
      exact mul_le_mul (mul_le_mul (hz a ha) (hz b hb) (abs_nonneg _) (by linarith))
        (rampGap U u hp up (a+b)) (abs_nonneg _) (by positivity)
    _ ≤ (3 * Real.log X)^2 * (5*u) := by
      simp_rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left htot (sq_nonneg _)
    _ = _ := by ring
