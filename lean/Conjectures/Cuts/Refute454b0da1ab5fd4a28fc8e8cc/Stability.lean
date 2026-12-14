import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.StabilityReal
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.StabilityFourth
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.Fourier

/-! A vector with small off-diagonal error must concentrate at a point or a frequency. -/

noncomputable section
namespace TFI
open Finset

variable {q : ℕ} [Fact q.Prime]

namespace Stability

private theorem FT_le_one (v : ZMod q → ℂ) (j : ZMod q) :
    ‖FT v j‖ ≤ ∑ i, ‖v i‖ := by
  unfold FT
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul, AddChar.norm_apply, mul_one])

private theorem sum_sq_aux (v : ZMod q → ℂ) (s : Finset (ZMod q)) :
    (∑ i ∈ s, ‖v i‖) ^ 2 ≤ (q : ℝ) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  apply sq_sum_le_card_mul_sum_sq.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (s.card_le_univ.trans_eq (ZMod.card q))

private theorem FT_sq_le (v : ZMod q → ℂ) (j : ZMod q) :
    ‖FT v j‖ ^ 2 / (q : ℝ) ≤ A v := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out) : 0 < (q : ℝ))).mpr
  rw [mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (FT_le_one v j) 2).trans (sum_sq_aux v _)

private theorem FT_drop_two (v : ZMod q → ℂ) (a b j : ZMod q) (hb : b ≠ a) :
    ‖FT v j‖ ^ 2 / (q : ℝ) ≤
      A v - ‖v a‖ ^ 2 - ‖v b‖ ^ 2 + 4 * A v / Real.sqrt q := by
  let s := (univ.erase a).erase b
  let L := ∑ i, ‖v i‖
  let R := ∑ i ∈ s, ‖v i‖
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hA := A_nonneg v
  have hsq : (Real.sqrt (q : ℝ)) ^ 2 = q := Real.sq_sqrt hq.le
  have hsA := Real.sq_sqrt hA
  have he (f : ZMod q → ℝ) : (∑ i ∈ s, f i) + f b + f a = ∑ i, f i := by
    dsimp only [s]
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hb, mem_univ b⟩),
      sum_erase_add _ _ (mem_univ a)]
  have he' : R + ‖v b‖ + ‖v a‖ = L := he _
  have hR : 0 ≤ R := sum_nonneg fun _ _ => norm_nonneg _
  have hL : 0 ≤ L := sum_nonneg fun _ _ => norm_nonneg _
  have hLL : L ≤ Real.sqrt (q : ℝ) * Real.sqrt (A v) := by
    rw [← Real.sqrt_mul hq.le]
    exact Real.le_sqrt_of_sq_le (sum_sq_aux v _)
  have hLR : L - R ≤ 2 * Real.sqrt (A v) := by
    linarith only [he', point_le v a, point_le v b]
  have hLR' : L + R ≤ 2 * (Real.sqrt (q : ℝ) * Real.sqrt (A v)) := by
    linarith only [he', hLL, norm_nonneg (v a), norm_nonneg (v b)]
  have hd : L ^ 2 - R ^ 2 ≤ 4 * Real.sqrt (q : ℝ) * A v := by
    rw [sq_sub_sq]
    apply (mul_le_mul hLR' hLR (by linarith [norm_nonneg (v a), norm_nonneg (v b)])
      (by positivity)).trans_eq
    linarith only [congrArg (fun x => Real.sqrt (q : ℝ) * x) hsA]
  have hR' : R ^ 2 ≤ (q : ℝ) * (A v - ‖v a‖ ^ 2 - ‖v b‖ ^ 2) := by
    refine (sum_sq_aux v s).trans_eq ?_
    congr 1
    unfold A
    linarith only [he (fun i => ‖v i‖ ^ 2)]
  have hconv : 4 * A v / Real.sqrt q * (q : ℝ) = 4 * Real.sqrt (q : ℝ) * A v := by
    field_simp
    rw [hsq]
  apply (div_le_iff₀ hq).mpr
  have hj : ‖FT v j‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (FT_le_one v j) 2
  linarith only [hj, hd, hR', hconv]

private theorem energy (v : ZMod q → ℂ) {a b : ZMod q}
    (hmax : ∀ i ∈ univ, ‖v i‖ ^ 2 ≤ ‖v a‖ ^ 2)
    (hmax' : ∀ i ∈ univ.erase a, ‖v i‖ ^ 2 ≤ ‖v b‖ ^ 2) :
    (∑ i, ‖v i‖ ^ 4) ≤ ‖v a‖ ^ 2 * A v ∧
    (∑ i, ‖v i‖ ^ 4) ≤ (‖v a‖ ^ 2) ^ 2 + ‖v b‖ ^ 2 * (A v - ‖v a‖ ^ 2) := by
  have he (s : Finset (ZMod q)) (r : ℝ) (hr : ∀ i ∈ s, ‖v i‖ ^ 2 ≤ r) :
      (∑ i ∈ s, ‖v i‖ ^ 4) ≤ r * ∑ i ∈ s, ‖v i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      _ = ‖v i‖ ^ 2 * ‖v i‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  refine ⟨he _ _ hmax, ?_⟩
  unfold A
  rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add univ
    (fun i => ‖v i‖ ^ 2) (mem_univ a)]
  linarith only [he _ _ hmax']

private theorem conv (v : ZMod q → ℂ) {j : ZMod q}
    (hj : ∀ i ∈ univ, ‖FT v i‖ ^ 2 ≤ ‖FT v j‖ ^ 2) :
    A (fun s => ∑ a, v a * v (s-a)) ≤ (q : ℝ) * (‖FT v j‖ ^ 2 / q) * A v := by
  have hsum : (∑ i, ‖FT v i‖ ^ 4) ≤ ‖FT v j‖ ^ 2 * ∑ i, ‖FT v i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      _ = ‖FT v i‖ ^ 2 * ‖FT v i‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hj i hi) (sq_nonneg _)
  rw [sum_norm_FT_sq] at hsum
  unfold A at *
  rw [sum_norm_conv_sq]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out) : 0 < (q : ℝ))).mpr
  exact hsum.trans_eq (by field_simp)

theorem bound (hq : 11 ≤ q) (v h : ZMod q → ℂ) (hv : v 0 = 0) {j : ZMod q}
    (hj : ∀ i ∈ univ, ‖FT v i‖ ^ 2 ≤ ‖FT v j‖ ^ 2) :
    A v ^ 2 ≤ V v h + (∑ i, ‖v i‖ ^ 4) + ‖FT v j‖ ^ 2 / q * A v +
       12 * (A v ^ 2 / Real.sqrt q) := by
  have hq' : (11 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : (Real.sqrt (q : ℝ)) ^ 2 = q := Real.sq_sqrt (by positivity)
  have hc := A_nonneg (fun s => ∑ a, v a * v (s-a))
  apply absorb (Q := Real.sqrt q) (H := Real.sqrt (A h))
    (W := Real.sqrt (A (fun s => ∑ a, v a * v (s-a)))) (by nlinarith [Real.sqrt_nonneg (q : ℝ)])
    (A_nonneg v) (FT_sq_le v j)
  · rw [hs, Real.sq_sqrt hc]
    exact conv v hj
  rw [hs, Real.sq_sqrt (A_nonneg h)]
  exact fourth hq v h hv

end Stability

open Stability in
theorem stability (hq : 11 ≤ q) (v h : ZMod q → ℂ) (hv : v 0 = 0) :
    (∃ a, A v ≤ ‖v a‖ ^ 2 + 3 * Real.sqrt (V v h) + 100 * A v / Real.sqrt q) ∨
    ∃ j, A v ≤ ‖FT v j‖ ^ 2 / (q : ℝ) + 3 * Real.sqrt (V v h) + 100 * A v / Real.sqrt q := by
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun i => ‖v i‖ ^ 2) univ_nonempty
  have hcard : 1 < (univ : Finset (ZMod q)).card := by
    rw [card_univ, ZMod.card]
    omega
  obtain ⟨b, hb, hb'⟩ := univ.exists_mem_ne hcard a
  obtain ⟨c, hc, hc'⟩ := (univ.erase a).exists_max_image (fun i => ‖v i‖ ^ 2)
    ⟨b, mem_erase.mpr ⟨hb', hb⟩⟩
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i => ‖FT v i‖ ^ 2) univ_nonempty
  have hV : 0 ≤ V v h := by
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  obtain ⟨hf, hf'⟩ := energy v ha hc'
  rcases choices (by positivity) (A_nonneg v) hV (by positivity) (by positivity)
    (by positivity) hf hf' (FT_drop_two v a c j (mem_erase.mp hc).1)
    (bound hq v h hv hj) with h | h
  · exact Or.inl ⟨a, h⟩
  · exact Or.inr ⟨j, h⟩

end TFI
