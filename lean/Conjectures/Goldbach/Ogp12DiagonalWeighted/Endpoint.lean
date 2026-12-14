import Conjectures.Goldbach.Ogp12DiagonalWeighted.Vaughan

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter ArithmeticFunction
noncomputable section

theorem primitive_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |trimmed a b X q c - ∑ z ∈ primitivePairs a b X q c, weight a b z| ≤
      32 * Real.log X ^ 3 * Real.sqrt X := by
  have hs : primitivePairs a b X q c ⊆ retained a b X q c := filter_subset _ _
  have hm : ∀ z ∈ (retained a b X q c \ primitivePairs a b X q c).filter (fun z => weight a b z ≠ 0),
      normSq a b z ∈ powers ⌊X⌋₊ := by
    intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    obtain ⟨hr, hnot⟩ := mem_sdiff.mp hz
    obtain ⟨hz, hp, _⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨normSq_mem ha hz, (powers_of_weight hw).2, fun hn =>
      hnot (mem_filter.mpr ⟨hr, prime_primitive ha hb hp hn⟩)⟩
  have hp := powers_le (N := ⌊X⌋₊) (Nat.le_floor (by push_cast; linarith))
    (Nat.floor_le (by linarith : 0 ≤ X)) le_rfl
  rw [trimmed, ← sum_sdiff_eq_sub hs, abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg a b z),
    support_mass]
  refine (mass_on_norms ha hb (by linarith : 1 ≤ X) (filter_subset _ _) hm).trans ?_
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 16 * Real.log X ^ 2)).trans_eq (by ring)

def cost (a b : ℕ) (X : ℝ) : ℝ := 48 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ)

lemma sqrt_cost {X : ℝ} (hx : 1 ≤ X) : Real.sqrt X ≤ X ^ (7 / 8 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

theorem split_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (q c : ℕ) :
    |mass a b X q c - (firstSum a b X θ q c + secondSum a b X θ q c)| ≤ cost a b X := by
  have hx1 : 1 ≤ X := by linarith
  have hl0 : 0 ≤ Real.log X := by linarith
  rw [← primitive_split ha hx1 hθ hθ' q c]
  refine (abs_sub_le _ (trimmed a b X q c) _).trans
    ((add_le_add (trim_error ha hb hx hl q c) (primitive_error ha hb hx hl q c)).trans ?_)
  unfold cost
  have hsq : 32 * Real.log X ^ 3 * Real.sqrt X ≤ 32 * Real.log X ^ 3 * X ^ (7 / 8 : ℝ) :=
    mul_le_mul_of_nonneg_left (sqrt_cost hx1) (by positivity)
  have hpos : 0 ≤ Real.log X ^ 3 * X ^ (7 / 8 : ℝ) := by positivity
  linarith

lemma nonunit_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : θ < 1 / 8)
    {q c : ℕ} (hq : q ∈ moduli X θ) (hc : ¬ c.Coprime q) :
    err a b X q c ≤ cost a b X := by
  have hx1 : 1 ≤ X := by linarith
  have hl0 : 0 ≤ Real.log X := by linarith
  have hq' := (mem_moduli hx1).mp hq
  have hqx : (q : ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hq'.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  rw [err, mainTerm, density, ite_eq_right hc, zero_mul, sub_zero,
    abs_of_nonneg (mass_nonneg a b X q c)]
  refine (nonunit_mass ha hb hx hl hq'.1 hqx hc).trans ?_
  unfold cost
  gcongr
  exact sqrt_cost hx1

lemma cost_negligible (a b : ℕ) {θ : ℝ} (hθ : θ < 1 / 8) (j : ℕ) : ∀ᶠ X : ℝ in atTop,
    ∑ _q ∈ moduli X θ, cost a b X ≤ X / Real.log X ^ j := by
  filter_upwards [eventually_gt_atTop 1,
    power_saving (show 7 / 8 + θ < 1 by linarith) 48 3 j]
    with X hx h
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx
  rw [sum_const, nsmul_eq_mul, moduli, Nat.card_Icc, Nat.add_sub_cancel]
  rw [Real.rpow_add hx0, ← mul_assoc, mul_comm _ (X ^ θ)] at h
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ X ^ θ))
    (by unfold cost; positivity : 0 ≤ cost a b X)).trans h

def unitModuli (X θ : ℝ) (c : ℕ → ℕ) : Finset ℕ :=
  (moduli X θ).filter fun q => (c q).Coprime q

theorem endpoint_budget {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ}
    (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) :
    ∑ q ∈ moduli X θ, err a b X q (c q) ≤ (∑ _q ∈ moduli X θ, cost a b X) +
      ((∑ q ∈ unitModuli X θ c, |firstSum a b X θ q (c q) - mainTerm a b X q (c q)|) +
      ∑ q ∈ unitModuli X θ c, |secondSum a b X θ q (c q)|) := by
  rw [← sum_add_distrib, unitModuli, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  split
  next =>
    have he := split_error ha hb hx hl hθ hθ' q (c q)
    refine (abs_sub_le _ (firstSum a b X θ q (c q) + secondSum a b X θ q (c q)) _).trans
      (add_le_add he ?_)
    rw [add_sub_right_comm]
    exact abs_add_le _ _
  next hc => rw [add_zero]; exact nonunit_error ha hb hx hl hθ' hq hc

def Endpoint (a b : ℕ) (θ : ℝ) : Prop :=
  ∀ J : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
    ∑ q ∈ moduli X θ, err a b X q (c q) ≤ X / Real.log X ^ J

theorem endpoint_of_sums {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hi : ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |firstSum a b X θ q (c q) - mainTerm a b X q (c q)| ≤
        X / Real.log X ^ j)
    (hii : ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |secondSum a b X θ q (c q)| ≤ X / Real.log X ^ j) :
    Endpoint a b θ := by
  intro j
  filter_upwards [eventually_ge_atTop 4,
    log_large 3,
    cost_negligible a b hθ' (j + 1), hi (j + 1), hii (j + 1)] with X hx hl he hi' hii'
  intro c
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  refine (endpoint_budget ha hb hx (by linarith) hθ hθ' c).trans
    ((add_le_add he (add_le_add (hi' c) (hii' c))).trans ?_)
  rw [pow_succ]
  field_simp
  linarith

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
