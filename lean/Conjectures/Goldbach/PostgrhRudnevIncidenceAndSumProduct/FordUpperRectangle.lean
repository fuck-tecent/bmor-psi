import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperScaling
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperStopping
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpperWeight

namespace Conjectures.Goldbach.Ford

open Finset

/-- The normalized prime-subset window mass at the scale of a single rectangle side. -/
noncomputable def normalizedWindowMass (t : ℝ) : ℝ :=
  (∑ S ∈ (UpperWeight.primesUpTo (2*t)).powerset,
    windowLength (∏ p ∈ S, p) / (∏ p ∈ S, p : ℕ)) / (Real.log (2*t))^2

private theorem rectangle_cover {t s : ℝ} (ht : 2 ≤ t) (hs : 2 ≤ s) :
    squarefreeRect t s ⊆ stoppingLayer ⌊4*t*s⌋₊ t ∪ stoppingLayer ⌊4*t*s⌋₊ s := by
  intro n hn
  obtain ⟨hsf,u,v,rfl,hu,hu',hv,hv'⟩ := mem_squarefreeRect.mp hn
  have hu1 : 1 < u := by exact_mod_cast lt_trans (by linarith : 1 < t) hu
  have hv1 : 1 < v := by exact_mod_cast lt_trans (by linarith : 1 < s) hv
  have hsize : u*v ≤ ⌊4*t*s⌋₊ := Nat.le_floor (by
    rw [Nat.cast_mul]
    calc
      (u:ℝ)*v ≤ (2*t)*(2*s) := mul_le_mul hu' hv' (Nat.cast_nonneg _) (by linarith)
      _ = _ := by ring)
  have hne : u.maxPrimeFac ≠ v.maxPrimeFac := by
    intro h
    have hcop := Nat.coprime_of_squarefree_mul hsf
    have hpr := Nat.prime_maxPrimeFac_of_one_lt hu1
    have hdu : u.maxPrimeFac ∣ u := Nat.maxPrimeFac_dvd
    have hdv : u.maxPrimeFac ∣ v := h ▸ Nat.maxPrimeFac_dvd
    exact hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hdu hdv)
  rcases lt_or_gt_of_ne hne with h | h
  · exact mem_union_left _ (mem_stoppingLayer (by linarith) hu hu' hsf hsize h)
  · apply mem_union_right
    rw [Nat.mul_comm] at hsf hsize ⊢
    exact mem_stoppingLayer (by linarith) hv hv' hsf hsize h

/-- All prime and cofactor sieve estimates in the rectangle are included in the constant. -/
theorem squarefree_rectangle_mass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, 2 ≤ t → 2 ≤ s →
      ((squarefreeRect t s).card : ℝ) ≤ C*t*s*(normalizedWindowMass t + normalizedWindowMass s) := by
  obtain ⟨K,hK,H⟩ := stopping_layer_bound
  let D := 9 * UpperWeight.denominatorConstant
  have hD : 0 < D := mul_pos (by norm_num) UpperWeight.denominatorConstant_pos
  refine ⟨4*K*D, by positivity, ?_⟩
  intro t s ht hs
  let X := ⌊4*t*s⌋₊
  have layer (z : ℝ) (hz : 2 ≤ z) :
      ((stoppingLayer X z).card : ℝ) ≤ K*X*D*normalizedWindowMass z := by
    have hsum := UpperWeight.squarefree_stopping_log_bound (T := stoppingCofactors X z) hz
      (fun a ha => (mem_filter.mp ha).2.1) (fun a ha => (mem_filter.mp ha).2.2)
    apply (H X z (by linarith)).trans
    calc
      _ ≤ K*X*((9*UpperWeight.denominatorConstant)/(Real.log (2*z))^2 *
          ∑ S ∈ (UpperWeight.primesUpTo (2*z)).powerset, windowLength (∏ q ∈ S, q) / (∏ q ∈ S, q : ℕ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by unfold normalizedWindowMass D; ring
  have hx : (X : ℝ) ≤ 4*t*s := Nat.floor_le (by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ s by linarith)])
  have hn (z : ℝ) : 0 ≤ normalizedWindowMass z := by
    unfold normalizedWindowMass
    exact div_nonneg (sum_nonneg (fun _ _ => div_nonneg MeasureTheory.measureReal_nonneg (Nat.cast_nonneg _))) (sq_nonneg _)
  have hc := (card_le_card (rectangle_cover ht hs)).trans (card_union_le _ _)
  calc
    _ ≤ ((stoppingLayer X t).card : ℝ) + ((stoppingLayer X s).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := add_le_add (layer t ht) (layer s hs)
    _ = (K*D*(normalizedWindowMass t + normalizedWindowMass s))*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hK.le hD.le) (add_nonneg (hn t) (hn s)))
    _ = _ := by ring

theorem squarefree_rectangle_of_normalized_mass
    (h : ∃ K T : ℝ, 0 < K ∧ ∀ t : ℝ, T ≤ t → normalizedWindowMass t ≤ K / logWeight t) :
    SquarefreeRectEstimate := by
  obtain ⟨K,T,hK,H⟩ := h
  obtain ⟨C,hC,hrect⟩ := squarefree_rectangle_mass_bound
  refine ⟨C*K,max 2 T, mul_pos hC hK, ?_⟩
  intro t s ht hs
  have ht' := (le_max_left 2 T).trans ht
  have hs' := (le_max_left 2 T).trans hs
  apply (hrect t s ht' hs').trans
  calc
    _ ≤ C*t*s*(K/logWeight t + K/logWeight s) :=
      mul_le_mul_of_nonneg_left (add_le_add (H t ((le_max_right _ _).trans ht))
        (H s ((le_max_right _ _).trans hs)))
        (mul_nonneg (mul_nonneg hC.le (by linarith)) (by linarith))
    _ = _ := by ring

end Conjectures.Goldbach.Ford
