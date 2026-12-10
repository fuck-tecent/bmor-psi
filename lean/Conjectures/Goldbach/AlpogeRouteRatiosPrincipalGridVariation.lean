import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic

open MeasureTheory Set
namespace PrincipalGrid
noncomputable section

private theorem cell {F : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContDiff ℝ 1 F) :
    |F b - (∫ x in a..b, F x)/(b-a)| ≤ ∫ x in a..b, |deriv F x| := by
  let V := ∫ x in a..b, |deriv F x|
  have hd : Continuous (deriv F) := hc.continuous_deriv_one
  have hpt (x : ℝ) (hx : x ∈ Ioc a b) : |F b-F x| ≤ V := by
    rw [← intervalIntegral.integral_deriv_eq_sub (a:=x) (b:=b)
      (fun y _ => (hc.differentiable (by norm_num)) y) (hd.intervalIntegrable x b)]
    exact (intervalIntegral.abs_integral_le_integral_abs hx.2).trans
      (intervalIntegral.integral_mono_interval hx.1.le hx.2 le_rfl
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hd.abs.intervalIntegrable a b))
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x => F b-F x) (a:=a) (b:=b) (C:=V) (fun x hx => by
      rw [uIoc_of_le hab.le] at hx
      simpa only [Real.norm_eq_abs] using hpt x hx)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab.le)] at he
  rw [intervalIntegral.integral_sub (f:=fun _ => F b) (g:=F) intervalIntegrable_const
    (hc.continuous.intervalIntegrable a b),intervalIntegral.integral_const,smul_eq_mul] at he
  rw [show F b-(∫ x in a..b,F x)/(b-a) = ((b-a)*F b-(∫ x in a..b,F x))/(b-a) by
    field_simp [(sub_pos.mpr hab).ne'],abs_div,abs_of_pos (sub_pos.mpr hab)]
  exact (div_le_iff₀ (sub_pos.mpr hab)).2 he

private theorem cells {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    HasSum (fun k : ℕ => ∫ x in (k:ℝ)*δ..((k:ℝ)+1)*δ, g x) (∫ x in Ioi (0:ℝ), g x) := by
  let t := fun k : ℕ => (k:ℝ)*δ
  have hmono : StrictMono t := fun _ _ h => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) hδ
  have hcover : (⋃ k : ℕ, Ioc (t k) (t (k+1))) = Ioi 0 := by
    have h := iUnion_Ioc_map_succ_eq_Ioi (f:=t) (fun k => hmono.monotone (bot_le : (⊥:ℕ) ≤ k)) (by
      rintro ⟨c,hc⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (c/δ)
      exact (not_lt_of_ge (hc (mem_range_self n))) ((div_lt_iff₀ hδ).mp hn))
    simpa [t,Nat.succ_eq_add_one,Order.succ] using h
  have hdis : Pairwise (fun i j : ℕ => Disjoint (Ioc (t i) (t (i+1))) (Ioc (t j) (t (j+1)))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hmono.monotone h)
    · exact (Ioc_disjoint_Ioc_of_le (hmono.monotone h)).symm
  have h := hasSum_integral_iUnion (s:=fun k : ℕ => Ioc (t k) (t (k+1)))
    (fun _ => measurableSet_Ioc) hdis (hcover.symm ▸ hg)
  rw [hcover] at h
  apply h.congr_fun
  intro k
  rw [intervalIntegral.integral_of_le (by nlinarith only [hδ] : (k:ℝ)*δ ≤ ((k:ℝ)+1)*δ)]
  simp [t]

end
end PrincipalGrid

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalGridVariation : (∀ (F : ℝ → ℝ) (δ : ℝ), 0 < δ → ContDiff ℝ 1 F →
      MeasureTheory.IntegrableOn F (Set.Ioi 0) →
      MeasureTheory.IntegrableOn (deriv F) (Set.Ioi 0) →
      Summable (fun k : ℕ => F (((k : ℝ)+1)*δ)) ∧
      |(∑' k : ℕ, F (((k : ℝ)+1)*δ)) -
        (∫ u in Set.Ioi (0 : ℝ), F u)/δ| ≤
        ∫ u in Set.Ioi (0 : ℝ), |deriv F u|) := by
  intro F δ hδ hc hi hd
  let avg := fun k : ℕ => (∫ x in (k:ℝ)*δ..((k:ℝ)+1)*δ, F x)/δ
  let err := fun k : ℕ => F (((k:ℝ)+1)*δ)-avg k
  have havg : HasSum avg ((∫ x in Set.Ioi (0:ℝ), F x)/δ) := (PrincipalGrid.cells hδ hi).div_const δ
  have hV := PrincipalGrid.cells hδ hd.abs
  have hbound (k : ℕ) : ‖err k‖ ≤ ∫ x in (k:ℝ)*δ..((k:ℝ)+1)*δ, |deriv F x| := by
    have h := PrincipalGrid.cell (a:=(k:ℝ)*δ) (b:=((k:ℝ)+1)*δ) (by nlinarith only [hδ]) hc
    simpa only [err,avg,Real.norm_eq_abs,show ((k:ℝ)+1)*δ-(k:ℝ)*δ=δ by ring] using h
  have he : Summable err := Summable.of_norm_bounded hV.summable hbound
  have hs : HasSum (fun k : ℕ => F (((k:ℝ)+1)*δ)) ((∑' k, err k)+(∫ x in Set.Ioi (0:ℝ), F x)/δ) :=
    (he.hasSum.add havg).congr_fun fun k => by simp only [err,sub_add_cancel,Pi.add_apply]
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq,add_sub_cancel_right,← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hV hbound

