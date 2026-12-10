import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFinitePrimitiveConductorActualBudget.Support
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient

open MeasureTheory

namespace OneSidedOscSmallMain
noncomputable section

private def ceilWeight (q : ℕ) : ℕ :=
  (q * (∑ d ∈ q.divisors, d) + q.totient - 1) / q.totient

private lemma sum_inv_divisors_eq (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, 1 / (d : ℝ)) = (∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hq.ne'⟩
  · intro a ha b hb hab
    have ha_dvd : a ∣ q := Nat.dvd_of_mem_divisors ha
    have hb_dvd : b ∣ q := Nat.dvd_of_mem_divisors hb
    have hmul : a * (q / a) = b * (q / b) := by
      rw [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' hb_dvd]
    rw [hab] at hmul
    have hpos : 0 < q / b := Nat.div_pos (Nat.le_of_dvd hq hb_dvd) (Nat.pos_of_mem_divisors hb)
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    refine ⟨q / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hq.ne'⟩, ?_⟩
    exact Nat.div_div_self hdvd hq.ne'
  · intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have hcast : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp [hd0, hqR]
    linarith

private lemma single_weight_le {q : ℕ} (hq3 : 3 ≤ q) (hq24 : q ≤ 24) (hmod : Nat.mod q 4 ≠ 2) :
    (q.totient : ℝ) * ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)) ≤
      (ceilWeight q : ℝ) := by
  have hq0 : 0 < q := by omega
  have hφ0 : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
  rw [sum_inv_divisors_eq q hq0]
  have hsimp : (q.totient : ℝ) * ((q : ℝ) / (q.totient : ℝ)) ^ 2 *
      ((∑ d ∈ q.divisors, (d : ℝ)) / (q : ℝ)) =
      ((q : ℝ) * (∑ d ∈ q.divisors, (d : ℝ))) / (q.totient : ℝ) := by
    field_simp [hφ0.ne', hqR.ne']
  rw [hsimp, div_le_iff₀ hφ0]
  have hnat : ∀ n : Fin 25, 3 ≤ n.val → Nat.mod n.val 4 ≠ 2 →
      n.val * (∑ d ∈ n.val.divisors, d) ≤ ceilWeight n.val * n.val.totient := by decide
  have hqnat := hnat ⟨q, by omega⟩ hq3 hmod
  have hcast : ((q * ∑ d ∈ q.divisors, d : ℕ) : ℝ) ≤ ((ceilWeight q * q.totient : ℕ) : ℝ) := by
    exact_mod_cast hqnat
  simpa [Nat.cast_mul, Nat.cast_sum] using hcast

private lemma sum_ceilWeight_good :
    (∑ q ∈ (Finset.Icc (3 : ℕ) 24).filter (fun q => Nat.mod q 4 ≠ 2), ceilWeight q) ≤ 750 := by
  decide

open scoped Classical in
private lemma count_le_totient (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤ q.totient := by
  classical
  have h := Finset.card_le_univ (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem small_main_budget_24 : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun x =>
      if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20 * (1 - x)) * (sinc x) ^ 2 : ℝ) : ℂ)
    let K : ℕ → ℂ → ℂ := fun q z =>
      ((q : ℂ) / (q.totient : ℂ)) ^ 2 * riemannZeta z *
        (∏' p : ℕ, if p.Prime ∧ ¬ p ∣ q then
          (1 - 2 / (p : ℂ) + (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2 else 1) *
        (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1)))
    let count : ℕ → ℕ := fun q =>
      if hq : q = 0 then 0 else
        letI : NeZero q := ⟨hq⟩
        if q = 1 then 1 else (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card
    ∀ N : ℕ, 4000000000000000000 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 →
      let z := fun y : ℝ => (δ : ℂ) + (y : ℂ) * Complex.I
      let f := fun y : ℝ =>
        (∑ q ∈ N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24),
          (count q : ℂ) * ((N : ℂ) / q) ^ (z y) * K q (z y)) *
          ((Real.pi / 8 : ℝ) : ℂ) * mellin w (z y + 2)
      MeasureTheory.Integrable f ∧
      ‖(∫ y : ℝ, f y) / (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 / 512) := by
  classical
  intro sinc w K count N hN δ hδ hδ1 z f
  have hN0 : 0 < N := by omega
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
  let g := fun (q : ℕ) (y : ℝ) => ((N : ℂ) / q) ^ (z y) * K q (z y) * ((Real.pi / 8 : ℝ) : ℂ) * mellin w (z y + 2)
  let Iq := fun q : ℕ => (∫ y : ℝ, g q y) / ((2 * Real.pi : ℝ) : ℂ)
  have hs (q : ℕ) (hq : q ∈ Q) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
      N q (by have hh := (Finset.mem_filter.mp hq).2.1; omega)
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1 hN0 δ hδ hδ1
  have hi (q : ℕ) (hq : q ∈ Q) : MeasureTheory.Integrable (fun y => (count q : ℂ) * g q y) :=
    ((hs q hq).1 : MeasureTheory.Integrable (g q)).const_mul _
  have hfeq : f = fun y : ℝ => ∑ q ∈ Q, (count q : ℂ) * g q y := by
    funext y
    dsimp only [f, g, Q]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [hfeq]
  refine ⟨MeasureTheory.integrable_finsetSum Q hi, ?_⟩
  have heq : (∫ y : ℝ, ∑ q ∈ Q, (count q : ℂ) * g q y) / (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (∑ q ∈ Q, (count q : ℂ) * Iq q) / (N.totient : ℂ) := by
    rw [MeasureTheory.integral_finsetSum _ hi, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    rw [MeasureTheory.integral_const_mul]
    dsimp only [Iq]
    push_cast
    ring
  rw [heq, norm_div, Complex.norm_natCast]
  have h2bound :
      (2 * ‖∑ q ∈ Q, (count q : ℂ) * Iq q‖) / (N.totient : ℝ) ≤ 1 / 256 := by
    apply SmallConductorMain.normalized (by exact_mod_cast hN) hφ (SqrtPrincipalEndpoint.totient_bound hN0)
    let c : ℝ := 20 * 500000000 * (1 + Real.log (N : ℝ))
    have hc : 0 ≤ c := by dsimp [c]; positivity
    let good := Q.filter (fun q => Nat.mod q 4 ≠ 2)
    let allGood := (Finset.Icc (3 : ℕ) 24).filter (fun q => Nat.mod q 4 ≠ 2)
    have hsubQ : Q ⊆ Finset.Icc (3 : ℕ) 24 := fun q hq => Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
    have hgood_sub : good ⊆ allGood := fun q hq =>
      Finset.mem_filter.mpr ⟨hsubQ (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    have hsum_good : (∑ q ∈ Q, (count q : ℂ) * Iq q) = ∑ q ∈ good, (count q : ℂ) * Iq q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Q) fun q hqQ hqnot => ?_
      have hmod2 : Nat.mod q 4 = 2 := by
        by_contra hne
        exact hqnot (Finset.mem_filter.mpr ⟨hqQ, hne⟩)
      obtain ⟨hq3, hq24⟩ := Finset.mem_Icc.mp (hsubQ hqQ)
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      have hemp : (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun χ _ => FiniteActualBudget.imprimitive_small hq3 hq24 hmod2 χ)
      have hc0 : count q = 0 := by
        simp [count, dif_neg hq0, show q ≠ 1 by omega, hemp]
      simp [hc0]
    have hloc : ∀ q ∈ good, ‖(count q : ℂ) * Iq q‖ ≤ (ceilWeight q : ℝ) * c := by
      intro q hq
      obtain ⟨hqQ, hmod⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq3, hq24⟩ := Finset.mem_Icc.mp (hsubQ hqQ)
      have hq0 : q ≠ 0 := by omega
      letI : NeZero q := ⟨hq0⟩
      have hcount : (count q : ℝ) ≤ (q.totient : ℝ) := by
        have h1 : count q ≤ q.totient := by
          simp only [count, dite_eq_right hq0, ite_eq_right (show q ≠ 1 by omega)]
          exact count_le_totient q
        exact_mod_cast h1
      have hsingle : ‖Iq q‖ ≤
          ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)) *
            20 * Real.exp 20 * (1 + Real.log (N : ℝ)) := (hs q hqQ).2
      have hexp : 20 * Real.exp 20 * (1 + Real.log (N : ℝ)) ≤ c := by
        dsimp only [c]
        have h1 := SmallConductorMain.exp_bound
        have h2 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
        nlinarith
      have hdiv_nn : 0 ≤ ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)) :=
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      rw [norm_mul, Complex.norm_natCast]
      calc (count q : ℝ) * ‖Iq q‖
          ≤ (q.totient : ℝ) * (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
              (∑ d ∈ q.divisors, 1 / (d : ℝ)) * (20 * Real.exp 20 * (1 + Real.log (N : ℝ)))) := by
            refine mul_le_mul hcount (by linarith only [hsingle]) (norm_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (q.totient : ℝ) * (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
              (∑ d ∈ q.divisors, 1 / (d : ℝ)) * c) := by
            gcongr
        _ = ((q.totient : ℝ) * ((q : ℝ) / (q.totient : ℝ)) ^ 2 *
              (∑ d ∈ q.divisors, 1 / (d : ℝ))) * c := by ring
        _ ≤ (ceilWeight q : ℝ) * c :=
            mul_le_mul_of_nonneg_right (single_weight_le hq3 hq24 hmod) hc
    have hnorm_sum : ‖∑ q ∈ Q, (count q : ℂ) * Iq q‖ ≤ 750 * c := by
      rw [hsum_good]
      calc ‖∑ q ∈ good, (count q : ℂ) * Iq q‖
          ≤ ∑ q ∈ good, ‖(count q : ℂ) * Iq q‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ good, (ceilWeight q : ℝ) * c := Finset.sum_le_sum hloc
        _ ≤ ∑ q ∈ allGood, (ceilWeight q : ℝ) * c :=
            Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) hc)
        _ = ((∑ q ∈ allGood, ceilWeight q : ℕ) : ℝ) * c := by
            rw [← Finset.sum_mul, Nat.cast_sum]
        _ ≤ 750 * c :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast sum_ceilWeight_good) hc
    dsimp only [c] at hnorm_sum
    have h1log : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    nlinarith
  have hhalf : ‖∑ q ∈ Q, (count q : ℂ) * Iq q‖ / (N.totient : ℝ) =
      ((2 * ‖∑ q ∈ Q, (count q : ℂ) * Iq q‖) / (N.totient : ℝ)) / 2 := by ring
  linarith

end
end OneSidedOscSmallMain
