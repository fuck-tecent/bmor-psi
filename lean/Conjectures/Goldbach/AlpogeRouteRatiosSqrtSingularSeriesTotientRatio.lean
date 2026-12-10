import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloor

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatioAux

theorem factor_le (x : ℝ) (hx : 3 ≤ x) : (1 - x⁻¹)⁻¹ ≤ (x - 1) / (x - 2) := by
  have hx0 : x ≠ 0 := by linarith
  have e : 1 - x⁻¹ = (x - 1) / x := by
    rw [eq_div_iff hx0, sub_mul, one_mul, inv_mul_cancel₀ hx0]
  rw [e, inv_div, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem main (C₀ : ℝ) (hC : 2 / Real.pi ≤ C₀) (inst : DecidablePred (fun p : ℕ => 2 < p))
    (N : ℕ) (hN : 2 ≤ N) (hev : Even N) :
    (1 / 4 : ℝ) * (N : ℝ) / (N.totient : ℝ) ≤
      2 * C₀ * (∏ p ∈ @Finset.filter ℕ (fun p => 2 < p) inst N.primeFactors,
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) * (Real.pi / 8) := by
  obtain rfl : inst = fun p => Nat.decLt 2 p := Subsingleton.elim _ _
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hφ := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors N)
  push_cast at hφ
  have hsplit := Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => 2 < p)
    (fun p : ℕ => (1 - ((p : ℝ))⁻¹))
  have hsing : N.primeFactors.filter (fun p => ¬ 2 < p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp, _, _⟩, h2⟩
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨⟨Nat.prime_two, hev.two_dvd, by omega⟩, by omega⟩
  rw [hsing, Finset.prod_singleton] at hsplit
  have hge : ∀ p ∈ N.primeFactors.filter (fun p => 2 < p), (3 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have h3 : 3 ≤ p := hp.2
    exact_mod_cast h3
  have hApos : 0 < ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 - ((p : ℝ))⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have h3 := hge p hp
    have h1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hAB : (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 - ((p : ℝ))⁻¹))⁻¹ ≤
      ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [← Finset.prod_inv_distrib]
    have h0 : ∀ p ∈ N.primeFactors.filter (fun p => 2 < p), 0 ≤ (1 - ((p : ℝ))⁻¹)⁻¹ := by
      intro p hp
      have h3 := hge p hp
      have h1 : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact inv_nonneg.mpr (by linarith)
    exact Finset.prod_le_prod₀ h0 (fun p hp => factor_le _ (hge p hp))
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 - ((p : ℝ))⁻¹) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    ⟨_, rfl⟩
  rw [← hA] at hsplit hApos hAB
  rw [← hB] at hAB
  rw [← hB, hφ, ← hsplit]
  have hpi := Real.pi_pos
  have hAinv : 0 < A⁻¹ := inv_pos.mpr hApos
  have hC' : 1 / 2 ≤ Real.pi / 4 * C₀ := by
    have h := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ Real.pi / 4)
    have e : Real.pi / 4 * (2 / Real.pi) = 1 / 2 := by
      field_simp
      norm_num
    linarith
  have e1 : (1 / 4 : ℝ) * (N : ℝ) / ((N : ℝ) * (A * (1 - (((2 : ℕ) : ℝ))⁻¹))) =
      1 / 2 * A⁻¹ := by
    have h2 : (1 - (((2 : ℕ) : ℝ))⁻¹) = 1 / 2 := by norm_num
    rw [h2]
    field_simp
    norm_num
  rw [e1]
  have hB0 : 0 ≤ B := hAinv.le.trans hAB
  calc 1 / 2 * A⁻¹ ≤ 1 / 2 * B := by linarith
    _ ≤ Real.pi / 4 * C₀ * B := mul_le_mul_of_nonneg_right hC' hB0
    _ = 2 * C₀ * B * (Real.pi / 8) := by ring

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatioAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatio : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    ∀ N : ℕ, 2 ≤ N → Even N →
      (1/4 : ℝ)*(N : ℝ)/(N.totient : ℝ) ≤ SS N*(Real.pi/8)) := by
  intro C₀ SS N hN hev
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesTotientRatioAux.main C₀ Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloor.1 _ N hN hev
