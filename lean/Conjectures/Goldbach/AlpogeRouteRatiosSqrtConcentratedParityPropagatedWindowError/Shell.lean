import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedParityPropagatedWindowError.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace WindowPropagation
open MeasureTheory Set Finset
noncomputable section

lemma delta_integral (f g : ℝ → ℂ) (μ : Measure ℝ)
    (hi : Integrable (fun u => f u - g u) μ) :
    ‖(∫ u, f u ∂μ)-(∫ u, g u ∂μ)‖ ≤ ‖∫ u, f u-g u ∂μ‖ := by
  by_cases hg : Integrable g μ
  · have hf : Integrable f μ := by
      change Integrable (f-g) μ at hi
      simpa only [sub_add_cancel] using hi.add hg
    rw [integral_sub hf hg]
  · have hf : ¬ Integrable f μ := by
      intro h
      apply hg
      change Integrable (f-g) μ at hi
      simpa only [sub_sub_cancel] using h.sub hi
    rw [integral_undef hg,integral_undef hf,sub_self,norm_zero]
    exact norm_nonneg _

def weightedWave (P : ℝ → Prop) [DecidablePred P] (n : ℝ → ℕ) (r u : ℝ) :=
  ∑' γ : ℝ, ((if P γ ∧ |γ| ≤ r then n γ else 0 : ℕ):ℂ)*phase (γ*u)

lemma shell_difference (P : ℝ → Prop) [DecidablePred P] (n : ℝ → ℕ) (r s : ℝ)
    (hrs : r ≤ s) (hs : {γ : ℝ | P γ ∧ |γ| ≤ s}.Finite) (u : ℝ) :
    weightedWave P n s u - weightedWave P n r u =
      ∑ γ ∈ hs.toFinset.filter (fun γ => r < |γ|), (n γ:ℂ)*phase (γ*u) := by
  classical
  let V := hs.toFinset
  have htr (a : ℝ) (h : a ≤ s) : weightedWave P n a u =
      ∑ γ ∈ V, ((if P γ ∧ |γ| ≤ a then n γ else 0 : ℕ):ℂ)*phase (γ*u) := by
    unfold weightedWave
    apply tsum_eq_sum
    intro γ hn
    have ha : ¬(P γ ∧ |γ|≤a) := fun hγ => hn (hs.mem_toFinset.mpr ⟨hγ.1,hγ.2.trans h⟩)
    simp [ha]
  rw [htr _ le_rfl,htr _ hrs,←sum_sub_distrib,Finset.sum_filter]
  apply sum_congr rfl
  intro γ hγ
  have mem := hs.mem_toFinset.mp hγ
  change P γ ∧ |γ|≤s at mem
  by_cases h : r < |γ|
  · simp [mem,h,not_le.mpr h]
  · simp [mem,h,le_of_not_gt h]

lemma shell_bound (V : Finset ℝ) (m : ℝ → ℕ) (f g : ℝ → ℂ)
    (p : ℝ → ℝ → ℂ) (C R L : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hV : ∀ γ ∈ V, R < |γ|)
    (hdelta : ∀ u, f u - g u = ∑ γ ∈ V, (m γ:ℂ)*p γ u)
    (hp : ∀ γ ∈ V, IntegrableOn (p γ) (Ioi 0) ∧ ‖∫ u in Ioi (0:ℝ), p γ u‖ ≤ C/γ^2)
    (hsum : (∑ γ ∈ V, (m γ:ℝ)*R/(R^2+γ^2)) ≤ L) :
    ‖(∫ u in Ioi (0:ℝ), f u)-(∫ u in Ioi (0:ℝ), g u)‖ ≤ C*(2/R)*L := by
  have hI (γ) (hγ : γ ∈ V) : IntegrableOn (fun u => (m γ:ℂ)*p γ u) (Ioi 0) :=
    (hp γ hγ).1.const_mul _
  have hD : IntegrableOn (fun u => f u-g u) (Ioi 0) := by
    simp_rw [hdelta]; exact integrable_finsetSum _ hI
  refine (delta_integral f g _ hD).trans ?_
  simp_rw [hdelta]
  rw [integral_finsetSum _ hI]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ γ ∈ V, C*(2/R)*((m γ:ℝ)*R/(R^2+γ^2)) := by
      apply sum_le_sum; intro γ hγ
      rw [integral_const_mul,norm_mul, Complex.norm_natCast]
      have hab := hV γ hγ
      have hsq : R^2 < γ^2 := by
        have h := pow_lt_pow_left₀ hab hR.le (by decide : (2:ℕ) ≠ 0)
        simpa only [sq_abs] using h
      have hγs : 0 < γ^2 := lt_trans (sq_pos_of_pos hR) hsq
      have hden : 0 < R^2+γ^2 := by positivity
      calc
        _ ≤ (m γ:ℝ)*(C/γ^2) := mul_le_mul_of_nonneg_left (hp γ hγ).2 (Nat.cast_nonneg _)
        _ ≤ _ := by
          field_simp
          apply (div_le_iff₀ hγs).2
          nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m γ)) hC) (sub_nonneg.mpr hsq.le)]
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
end
end WindowPropagation



