import Conjectures.Cuts.Refute20a9f61063251284452456cd.TiltPoly

noncomputable section
open MeasureTheory Set Filter
namespace Shift20.TiltData

theorem poly_cont (K : ℕ) (d : ℕ → ℂ) : Continuous (poly K d) := by
  unfold poly
  apply continuous_finsetSum
  intro n hn
  have hn' : (n:ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.mp hn).1; omega)
  simp_rw [Complex.cpow_def_of_ne_zero hn']
  fun_prop

theorem F_cont (K : ℕ) : Continuous (fun x : ℝ => Shift18.F K (x:ℂ)) := by
  have h := poly_cont K (fun _ => 1)
  have he : (fun x : ℝ => Shift18.F K (x:ℂ)) = poly K (fun _ => 1) := by
    funext x
    simp [poly,Shift18.F]
  rwa [he]

theorem tilt_cont (P : ℕ) : Continuous (tiltWeight P) :=
  ((poly_cont (bank P) _).norm).pow 2

theorem tilt_le (P : ℕ) (y : ℝ) : tiltWeight P y ≤ (bank P : ℝ)^2 := by
  have hterm : ∀ n ∈ Finset.Icc 1 (bank P), ‖(n:ℂ)^(-1/2-Complex.I*(y:ℂ))‖ ≤ 1 := by
    intro n hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [show (n:ℂ) = ((n:ℝ):ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
    have hr : (-1/2-Complex.I*(y:ℂ)).re = -(1/2:ℝ) := by norm_num [Complex.mul_re]
    rw [hr]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  unfold tiltWeight
  gcongr
  unfold tiltPoly poly
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 (bank P), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      dsimp only
      split_ifs <;> simp [hterm n hn]
    _ = _ := by simp

theorem int_cont {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) (s t : ℝ) :
    Continuous (fun x => ∫ y in Icc s t, f x y) := by
  exact continuous_parametric_integral_of_continuous hf isCompact_Icc

theorem energy_cont (K : ℕ) (u v : ℝ) :
    Continuous (fun y : ℝ => ∫ h in Icc u v, ‖Shift18.F K ((y+h:ℝ):ℂ)‖^2) := by
  apply int_cont
  exact ((F_cont K).comp (continuous_fst.add continuous_snd)).norm.pow 2

theorem rect_const (c l : ℝ) (hl : 0 ≤ l) :
    (∫ _x in Icc (-l) l, ∫ _y in Icc (-l) l, c) = (2*l)^2*c := by
  simp only [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
    max_eq_left (by linarith : 0 ≤ l - -l)]
  ring

theorem rect_dom {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ y, 0 ≤ f y)
    {u l A B : ℝ} (hl : 0 < l) (hlow : A ≤ u-2*l) (hhi : u+2*l ≤ B) :
    (∫ x in Icc (-l) l, ∫ y in Icc (-l) l, f (u+x+y)) ≤ (2*l) * ∫ y in Icc A B, f y := by
  have hh : ∀ x ∈ Icc (-l) l,
      (∫ y in Icc (-l) l, f (u+x+y)) ≤ ∫ y in Icc A B, f y := by
    intro x hx
    have h1 : -l ≤ l := by linarith
    have hs : Icc (u+x-l) (u+x+l) ⊆ Icc A B := by
      apply Icc_subset_Icc <;> linarith [hx.1,hx.2]
    have he : (∫ y in Icc (-l) l, f (u+x+y)) =
        ∫ y in Icc (u+x-l) (u+x+l), f y := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h1,
        ← intervalIntegral.integral_of_le (by linarith : u+x-l ≤ u+x+l)]
      convert intervalIntegral.integral_comp_add_right f (u+x) using 2 <;> ring
    rw [he]
    exact setIntegral_mono_set (hf.integrableOn_Icc) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall hs)
  have hI := int_cont (f := fun x y => f (u+x+y))
    (hf.comp ((continuous_const.add continuous_fst).add continuous_snd)) (-l) l
  refine (setIntegral_mono_on hI.integrableOn_Icc (continuous_const.integrableOn_Icc)
    measurableSet_Icc hh).trans_eq ?_
  simp only [setIntegral_const, Real.volume_real_Icc, smul_eq_mul,
    max_eq_left (by linarith : 0 ≤ l - -l)]
  rw [show l - -l = 2*l by ring]

end Shift20.TiltData
