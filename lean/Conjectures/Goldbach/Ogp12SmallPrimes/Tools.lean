import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDirichlet
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDyadic
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIScales
import Conjectures.Goldbach.Ogp12DiagonalWeighted.ConicLifts

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
noncomputable section

lemma moduli_le {X θ : ℝ} (hX : 1 ≤ X) (hθ : θ ≤ 1) {q : ℕ} (hq : q ∈ moduli X θ) :
    (q : ℝ) ≤ X := ((mem_moduli hX).mp hq).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hX hθ).trans_eq (Real.rpow_one _))

lemma modulus_range {X θ : ℝ} (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    1 ≤ ⌊X ^ θ⌋₊ ∧ (⌊X ^ θ⌋₊ : ℝ) ≤ X := by
  have h := Real.one_le_rpow hX hθ
  exact ⟨Nat.le_floor (by simpa using h), (Nat.floor_le (zero_le_one.trans h)).trans
    ((Real.rpow_le_rpow_of_exponent_le hX hθ').trans_eq (Real.rpow_one X))⟩

def cost (X : ℝ) := 25 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ)

lemma cost_negligible {θ : ℝ} (hθ : θ < 1 / 8) (j : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∑ _q ∈ moduli X θ, cost X ≤ X / Real.log X ^ j := by
  filter_upwards [eventually_gt_atTop 1, power_saving (show 7 / 8 + θ < 1 by linarith) 25 3 j]
    with X hx h
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  rw [sum_const, nsmul_eq_mul, moduli, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Real.rpow_add hx0, ← mul_assoc, mul_comm _ (X ^ θ)] at h
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X ^ θ))
    (by unfold cost; positivity : 0 ≤ cost X)).trans h

def node (X : ℝ) (N i : ℕ) : ℝ := (i : ℝ) * X / N

lemma node_range {X : ℝ} (hx : 0 < X) {N : ℕ} (hn : 1 ≤ N) {i : ℕ} (hi : i ∈ range (N + 1)) :
    node X N i = 0 ∨ X / N ≤ node X N i ∧ node X N i ≤ X := by
  rcases i.eq_zero_or_pos with rfl | hi'
  · left; simp [node]
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  right
  constructor
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hx.le (Nat.one_le_cast.mpr hi')) hn'.le
  · rw [node, div_le_iff₀ hn', mul_comm X]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) hx.le

lemma node_cover {X y : ℝ} (hx : 0 < X) (hy : 0 ≤ y) (hyX : y ≤ X) {N : ℕ} (hn : 1 ≤ N) :
    ∃ i ∈ range (N + 1), ∃ j ∈ range (N + 1),
      node X N i ≤ y ∧ y ≤ node X N j ∧ node X N j - node X N i ≤ X / N := by
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hn
  let r := y * N / X
  have hr : 0 ≤ r := by unfold r; positivity
  have hrN : r ≤ N := (div_le_iff₀ hx).mpr (by rw [mul_comm (N : ℝ)]; gcongr)
  have hl := Nat.floor_le hr
  have hu := Nat.le_ceil r
  refine ⟨⌊r⌋₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hl.trans hrN))),
    ⌈r⌉₊, mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_le.mpr hrN)), ?_, ?_, ?_⟩
  · rw [node, div_le_iff₀ hn']
    exact (le_div_iff₀ hx).mp hl
  · rw [node, le_div_iff₀ hn']
    exact (div_le_iff₀ hx).mp hu
  · rw [node, node, ← sub_div, ← sub_mul]
    apply div_le_div_of_nonneg_right _ hn'.le
    apply mul_le_of_le_one_left hx.le
    have hh : ⌈r⌉₊ ≤ ⌊r⌋₊ + 1 := Nat.ceil_le.mpr (by
      push_cast; exact (Nat.lt_floor_add_one r).le)
    have hr' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hr'
    linarith

lemma mesh_algebra {X L N : ℝ} (hx : 0 < X) (hl : 7 ≤ L) (k j m : ℕ) (hm : m = k + j + 1)
    (hn : L ^ m ≤ N) (hn' : N + 1 ≤ 3 * L ^ m) :
    2 * ((N + 1) * (X / L ^ (m + j + 1))) + X * L ^ k / N ≤ X / L ^ j := by
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * ((3 * L ^ m) * (X / L ^ (m + j + 1))) + X * L ^ k / L ^ m := by gcongr
    _ = 7 * X / L ^ (j + 1) := by
      rw [Nat.add_assoc m, pow_add L m, hm, Nat.add_assoc k, pow_add L k]
      field_simp
      ring
    _ ≤ _ := by rw [pow_succ]; field_simp; linarith

lemma split_weight {w e b T : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (hb : e ≤ b) (ht : 0 < T) :
    w * e ≤ T * e + w ^ 2 * b / T := by
  have hb' := he.trans hb
  rcases le_total w T with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h he) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
    rw [mul_right_comm, sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h hw) hb he (by positivity)

def labels (U V q : ℕ) := (Icc 1 (U * V)).filter fun d => Odd d ∧ d.Coprime q

lemma typeI_as_labels {n U V q : ℕ} (hu : 1 ≤ U) (hn : 1 ≤ n) (ho : Odd n) (hc : n.Coprime q) :
    typeI U V n = ∑ d ∈ labels U V q, divisorWeight U V n d * (if d ∣ n then 1 else 0) := by
  simpa only [labels, Ogp12DiagonalWeighted_aux.labels, one_mul] using
    (Ogp12DiagonalWeighted_aux.typeI_as_labels (a := 1) (b := 1) (q := q) hu hn ho (by simpa using hc))

lemma small_convolution (U V : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (U * V), shortCoeff U V d * f d) = ∑ m ∈ Icc 1 U, vonMangoldt m *
      ∑ n ∈ Icc 1 V, (moebius n : ℝ) * f (m * n) := by
  let S := Icc 1 U ×ˢ Icc 1 V
  have hm : ∀ z ∈ S, z.1 * z.2 ∈ Icc 1 (U * V) := by
    intro z hz
    obtain ⟨ha, hb⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,
      Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2⟩
  let F := fun z : ℕ × ℕ => vonMangoldt z.1 * (moebius z.2 : ℝ) * f (z.1 * z.2)
  refine Eq.trans (b := ∑ z ∈ S, F z) ?_ (by simp [F, S, sum_product, mul_sum, mul_assoc])
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun d hd => ?_
  have h0 : d ≠ 0 := (show 0 < d from (mem_Icc.mp hd).1).ne'
  have he : S.filter (fun z => z.1 * z.2 = d) =
      d.divisorsAntidiagonal.filter (fun z => z.1 ≤ U ∧ z.2 ≤ V) := by
    ext z
    simp only [S, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
    constructor
    · exact fun h => ⟨⟨h.2, h0⟩, h.1.1.2, h.1.2.2⟩
    · rintro ⟨⟨he, _⟩, h1, h2⟩
      have hz := mul_ne_zero_iff.mp (he ▸ h0 : z.1 * z.2 ≠ 0)
      exact ⟨⟨⟨Nat.pos_of_ne_zero hz.1, h1⟩, Nat.pos_of_ne_zero hz.2, h2⟩, he⟩
  rw [he, shortCoeff, ArithmeticFunction.mul_apply, sum_mul, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  simp only [smallPart, F, Nat.mem_divisorsAntidiagonal.mp hz |>.1, intCoe_apply]
  by_cases ha : z.1 ≤ U <;> by_cases hb : z.2 ≤ V <;> simp [ha, hb]

lemma typeI_large_floor {X : ℝ} (hx : 1 ≤ X) (ht : 2 ≤ X ^ (1 / 8 : ℝ))
    {g : ℕ} (hg : 0 < g) (hgX : (g : ℝ) ≤ X ^ (1 / 8 : ℝ)) :
    X ^ (3 / 8 : ℝ) ≤ ((largeCut X / g : ℕ) : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hy : 1 ≤ X ^ (3 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  by_contra! hn
  have hh : largeCut X < (largeCut X / g + 1) * g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)
  have h1 : X ^ (5 / 8 : ℝ) < (((largeCut X / g + 1) * g : ℕ) : ℝ) := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast (show largeCut X + 1 ≤ _ from hh)
  push_cast at h1
  have hh' := mul_le_mul (show ((largeCut X / g : ℕ) : ℝ) + 1 ≤ 2 * X ^ (3 / 8 : ℝ) by linarith)
    hgX (by positivity) (by positivity)
  rw [mul_assoc, ← Real.rpow_add hx0] at hh'
  have hh'' := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ X ^ (3 / 8 + 1 / 8 : ℝ))
  rw [← Real.rpow_add hx0, show (1 / 8 + (3 / 8 + 1 / 8) : ℝ) = 5 / 8 by norm_num] at hh''
  exact h1.not_ge (hh'.trans hh'')

lemma typeI_coeff_budget {L l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ L) (hL : 514 ≤ L) (J : ℕ) :
    1 / L ^ (J + 10) + (1 / L ^ (J + 10) +
      2 * l * (1 / L ^ (J + 10)) * (1 + l) ^ 8) ≤ 1 / L ^ J := by
  have hl0 : 0 < L := by linarith
  have hh : 1 + l ≤ 2 * L := by linarith
  refine le_trans (b := 1 / L ^ (J + 10) + (1 / L ^ (J + 10) +
      2 * L * (1 / L ^ (J + 10)) * (2 * L) ^ 8)) (by gcongr) ?_
  rw [pow_add]
  field_simp
  nlinarith [one_le_pow₀ (by linarith : 1 ≤ L) (n := 9),
    mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L ^ 9)]

set_option maxHeartbeats 600000 in

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
