import Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeCharacterEstimate.JointDickman.SquarefreeDirichletSeries
import Conjectures.EmberEdisonNumberTheory.OaiDickmanSquarefreeCharacterEstimate.PrimeNumberTheoremAnd.PerronFormula

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreePerron.lean
Apache License 2.0.
-/

namespace OAI



namespace JointDickman
open Complex MeasureTheory

noncomputable def squarefreeRieszSum (z x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ))

theorem squarefree_perron_term (z : ℝ) {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0)
    (s : ℂ) :
    LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s =
      (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s := by
  rw [←squarefreeDirichletSummand_term,squarefreeDirichletSummand]
  calc
    _ = (squarefreeWeight z n:ℂ)*(Perron.f x s*(n:ℂ)^(-s)) := by ring
    _ = _ := congrArg ((squarefreeWeight z n:ℂ) * ·) (by
      simpa only [Complex.ofReal_natCast] using
        (Perron.f_mul_eq_f hx (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn) s))

theorem squarefree_perron_term_integrable (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun n => (squarefreeWeight z n:ℂ))
      ((σ:ℂ)+(t:ℂ)*I) n * Perron.f x ((σ:ℂ)+(t:ℂ)*I)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [squarefree_perron_term z hx hn]
    exact (Perron.isIntegrable (div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hn))
      (by linarith : σ ≠ 0) (by linarith : σ ≠ -1)).const_mul _

theorem squarefree_perron_interchange {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      ∑' n : ℕ, VerticalIntegral' (fun s =>
        LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ := by
  let weight : ℕ → ℂ := fun n => (squarefreeWeight z n : ℂ)
  let point : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * I
  let kernel : ℝ → ℂ := fun t => Perron.f x (point t)
  let terms : ℕ → ℝ → ℂ := fun n t => LSeries.term weight (point t) n * kernel t
  have ha : LSeriesSummable weight (σ : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ => by
        simpa only [weight, Complex.norm_real, Real.norm_eq_abs] using squarefreeWeight_abs_le_one hz hz1 n)
      (by simpa only [Complex.ofReal_re] using hσ)
  have hnorm (n : ℕ) (t : ℝ) :
      ‖terms n t‖ = ‖LSeries.term weight (σ : ℂ) n‖ * ‖kernel t‖ := by
    have hre : (point t).re = σ := by simp [point, Complex.add_re, Complex.mul_re]
    have hterm : ‖LSeries.term weight (point t) n‖ = ‖LSeries.term weight (σ : ℂ) n‖ := by
      simp only [LSeries.norm_term_eq, hre, Complex.ofReal_re]
    change ‖LSeries.term weight (point t) n * kernel t‖ = _
    rw [norm_mul, hterm]
  have hfactor : (fun n : ℕ => ∫ t : ℝ, ‖terms n t‖) =
      fun n => ‖LSeries.term weight (σ : ℂ) n‖ * ∫ t : ℝ, ‖kernel t‖ := by
    funext n
    calc
      _ = ∫ t : ℝ, ‖LSeries.term weight (σ : ℂ) n‖ * ‖kernel t‖ :=
        integral_congr_ae (Filter.Eventually.of_forall (hnorm n))
      _ = _ := integral_const_mul _ _
  have hn : Summable (fun n : ℕ => ∫ t : ℝ, ‖terms n t‖) := by
    rw [hfactor]
    exact ha.norm.mul_right (∫ t : ℝ, ‖kernel t‖)
  have hterm_integrable (n : ℕ) : Integrable (terms n) :=
    squarefree_perron_term_integrable z hx hσ n
  have he := integral_tsum_of_summable_integral_norm hterm_integrable hn
  let scalar : ℂ := 1 / (2 * (Real.pi : ℂ) * I)
  simp only [VerticalIntegral', VerticalIntegral, smul_eq_mul]
  change scalar * (I * ∫ t : ℝ, LSeries weight (point t) * kernel t) =
    ∑' n : ℕ, scalar * (I * ∫ t : ℝ, terms n t)
  rw [tsum_mul_left, tsum_mul_left, he]
  apply congrArg (fun v : ℂ => scalar * (I * v))
  apply integral_congr_ae
  filter_upwards [] with t
  change (∑' n : ℕ, LSeries.term weight (point t) n) * kernel t =
    ∑' n : ℕ, LSeries.term weight (point t) n * kernel t
  exact tsum_mul_right.symm

theorem squarefree_perron_term_value (z : ℝ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ)
    (n : ℕ) (hxn : x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s =>
      LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) σ =
      if (n:ℝ) < x then (squarefreeWeight z n:ℂ)*(1-(n:ℂ)/(x:ℂ)) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [VerticalIntegral',VerticalIntegral]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : (fun s => LSeries.term (fun n => (squarefreeWeight z n:ℂ)) s n * Perron.f x s) =
      (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) :=
    funext (squarefree_perron_term z hx hn)
  rw [he]
  have hc : VerticalIntegral' (fun s => (squarefreeWeight z n:ℂ)*Perron.f (x/(n:ℝ)) s) σ =
      (squarefreeWeight z n:ℂ)*VerticalIntegral' (Perron.f (x/(n:ℝ))) σ := by
    simp only [VerticalIntegral',VerticalIntegral,integral_const_mul,smul_eq_mul]
    ring
  rw [hc]
  by_cases hnx : (n:ℝ) < x
  · rw [ite_eq_left hnx,Perron.formulaGtOne ((one_lt_div hn0).mpr hnx) (by linarith : 0 < σ)]
    congr 1
    push_cast
    field_simp
  · rw [ite_eq_right hnx]
    have hlt : x < (n:ℝ) := lt_of_le_of_ne (le_of_not_gt hnx) hxn
    have hv := Perron.formulaLtOne (div_pos hx hn0) ((div_lt_one hn0).mpr hlt)
      (by linarith : 0 < σ)
    simp only [VerticalIntegral',hv,smul_zero,mul_zero]

theorem squarefree_perron_riesz {z x σ : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hx : 0 < x) (hσ : 1 < σ) (hxnat : ∀ n : ℕ, x ≠ (n:ℝ)) :
    VerticalIntegral' (fun s => LSeries (fun n => (squarefreeWeight z n:ℂ)) s * Perron.f x s) σ =
      squarefreeRieszSum z x := by
  rw [squarefree_perron_interchange hz hz1 hx hσ]
  simp_rw [squarefree_perron_term_value z hx hσ _ (hxnat _)]
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊+1))]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnle : n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : (n:ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hnle
    rw [ite_eq_left (lt_of_le_of_ne hnreal (hxnat n).symm)]
  · intro n hn
    have hnle : ¬ n ≤ ⌊x⌋₊ := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn
    have hnreal : ¬ (n:ℝ) ≤ x := by simpa only [Nat.le_floor_iff hx.le] using hnle
    exact ite_eq_right (not_lt_of_ge (le_of_lt (lt_of_not_ge hnreal)))

end JointDickman

end OAI
