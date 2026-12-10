import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound

namespace Cond25SmallMain

open MeasureTheory
open scoped Classical

private theorem local_count_totient (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)).card ≤ q.totient := by
  classical
  have h := Finset.card_le_univ
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive))
  rwa [← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h

private theorem local_ratio_24 {q : ℕ} (hq3 : 3 ≤ q) (hq24 : q ≤ 24) :
    (q : ℝ) / (q.totient : ℝ) ≤ 3 := by
  have hnum : ∀ t : Fin 25, 3 ≤ t.val → t.val ≤ 3 * t.val.totient := by decide
  have h := hnum ⟨q, by omega⟩ hq3
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  exact (div_le_iff₀ hφ).mpr (by exact_mod_cast h)

private theorem sum_div_24 :
    (∑ q ∈ Finset.Icc (3 : ℕ) 24, ∑ d ∈ q.divisors, q / d) = 487 := by
  decide

set_option maxHeartbeats 1100000 in
theorem small_main_budget_24 :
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
      ‖(∫ y : ℝ, f y) / (((N.totient : ℝ) * (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 / 256 := by
  classical
  intro sinc w K count N hN δ hδ hδ1 z f
  have hsingle_all := Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
  dsimp only at hsingle_all
  have hN0 : 0 < N := by omega
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hN0
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let Q := N.divisors.filter (fun q => 3 ≤ q ∧ q ≤ 24)
  let g := fun (q : ℕ) (y : ℝ) =>
    ((N : ℂ) / q) ^ (z y) * K q (z y) * ((Real.pi / 8 : ℝ) : ℂ) * mellin w (z y + 2)
  let Iq := fun q : ℕ => (∫ y : ℝ, g q y) / ((2 * Real.pi : ℝ) : ℂ)
  have hs (q : ℕ) (hq : q ∈ Q) := hsingle_all N q
    (by have hh := (Finset.mem_filter.mp hq).2.1; omega)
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
  apply SmallConductorMain.normalized (by exact_mod_cast hN) hφ (SqrtPrincipalEndpoint.totient_bound hN0)
  let C : ℝ := 3 * 20 * 500000000 * (1 + Real.log (N : ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hloc (q : ℕ) (hq : q ∈ Q) :
      ‖(count q : ℂ) * Iq q‖ ≤ C * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := by
    obtain ⟨hq3, hq24⟩ := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by omega
    have hqφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    letI : NeZero q := ⟨hq0⟩
    have hcount : count q ≤ q.totient := by
      simp only [count, dite_eq_right hq0, ite_eq_right (show q ≠ 1 by omega)]
      exact local_count_totient q
    have hsingle : ‖Iq q‖ ≤
        ((q : ℝ) / q.totient) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)) *
          20 * Real.exp 20 * (1 + Real.log (N : ℝ)) :=
      (hs q hq).2
    have hdiv_eq : (q : ℝ) * (∑ d ∈ q.divisors, 1 / (d : ℝ)) = ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      rw [mul_one_div, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
    have hratio := local_ratio_24 hq3 hq24
    have hsum_nn : 0 ≤ ∑ d ∈ q.divisors, 1 / (d : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hprod_eq : (q.totient : ℝ) * (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ))) =
        ((q : ℝ) / (q.totient : ℝ)) * ((q : ℝ) * (∑ d ∈ q.divisors, 1 / (d : ℝ))) := by
      field_simp [hqφpos.ne']
    have h1 : (q.totient : ℝ) * (((q : ℝ) / (q.totient : ℝ)) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ))) ≤
        3 * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := by
      rw [hprod_eq, hdiv_eq]
      exact mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
    have hexp := SmallConductorMain.exp_bound
    rw [norm_mul, Complex.norm_natCast]
    calc (count q : ℝ) * ‖Iq q‖
        ≤ (q.totient : ℝ) * (((q : ℝ) / q.totient) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)) *
            20 * Real.exp 20 * (1 + Real.log (N : ℝ))) :=
          mul_le_mul (by exact_mod_cast hcount) hsingle (norm_nonneg _) (Nat.cast_nonneg _)
      _ = ((q.totient : ℝ) * (((q : ℝ) / q.totient) ^ 2 * (∑ d ∈ q.divisors, 1 / (d : ℝ)))) *
            (20 * Real.exp 20 * (1 + Real.log (N : ℝ))) := by ring
      _ ≤ (3 * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ)) * (20 * 500000000 * (1 + Real.log (N : ℝ))) := by
          have hright : 20 * Real.exp 20 * (1 + Real.log (N : ℝ)) ≤
              20 * 500000000 * (1 + Real.log (N : ℝ)) := by
            gcongr
          exact mul_le_mul h1 hright (by positivity) (by positivity)
      _ = C * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := by dsimp [C]; ring
  have hsub : Q ⊆ Finset.Icc (3 : ℕ) 24 := fun q hq => Finset.mem_Icc.mpr (Finset.mem_filter.mp hq).2
  calc ‖∑ q ∈ Q, (count q : ℂ) * Iq q‖
      ≤ ∑ q ∈ Q, ‖(count q : ℂ) * Iq q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Q, C * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := Finset.sum_le_sum hloc
    _ ≤ ∑ q ∈ Finset.Icc (3 : ℕ) 24, C * ((∑ d ∈ q.divisors, q / d : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => mul_nonneg hC (Nat.cast_nonneg _)
    _ = C * ((∑ q ∈ Finset.Icc (3 : ℕ) 24, ∑ d ∈ q.divisors, q / d : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
    _ = 14610000000000 * (1 + Real.log (N : ℝ)) := by
        rw [sum_div_24]
        dsimp only [C]
        norm_num
        ring
    _ ≤ 27000000000000 * (1 + Real.log (N : ℝ)) := by
        gcongr
        norm_num

end Cond25SmallMain
