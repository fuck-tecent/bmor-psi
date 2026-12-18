import Conjectures.TriangleLogSaving.SM12.Oscillation
import Conjectures.TriangleLogSaving.SM12.Update

noncomputable section

namespace Mesh12

open MeasureTheory Set Complex
open scoped BigOperators

private def phase (A B φ x : ℝ) : ℂ :=
  Complex.exp (I * ((A*Real.cos (2*Real.pi*x+φ)+B*Real.sin (2*Real.pi*x+φ):ℝ):ℂ))

private theorem phase_continuous (A B φ : ℝ) : Continuous (phase A B φ) := by
  unfold phase
  fun_prop

private theorem extract_phases {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin 14 ↪ ι) (F : Fin 14 → ℝ → ℂ) (H : (ι → ℝ) → ℂ)
    (hF : ∀ j, Continuous (F j)) (hH : Continuous H)
    (hupdate : ∀ x j u, H (Function.update x (e j) u) = H x) (s : Finset (Fin 14)) :
    (∫ x in cube ι, H x * ∏ j ∈ s, F j (x (e j))) =
      (∏ j ∈ s, ∫ t in Set.Icc (0:ℝ) 1, F j t) * (∫ x in cube ι, H x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    have hh : Continuous (fun x : ι → ℝ => H x * ∏ k ∈ insert j s, F k (x (e k))) := by
      apply hH.mul
      exact continuous_finsetProd _ (fun k _ => (hF k).comp (continuous_apply _))
    rw [cube_update_integral _ hh (e j)]
    have hfibre (x : ι → ℝ) : (∫ t in Set.Icc (0:ℝ) 1,
          H (Function.update x (e j) t) * ∏ k ∈ insert j s, F k (Function.update x (e j) t (e k))) =
          (∫ t in Set.Icc (0:ℝ) 1, F j t) * (H x * ∏ k ∈ s, F k (x (e k))) := by
      have hprod (t : ℝ) : (∏ k ∈ s, F k (Function.update x (e j) t (e k))) =
          ∏ k ∈ s, F k (x (e k)) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hne : e k ≠ e j := fun he => hjs (e.injective he ▸ hk)
        rw [Function.update_of_ne hne]
      rw [← integral_mul_const]
      apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [hupdate, Finset.prod_insert hjs, Function.update_self, hprod]
      ring
    simp_rw [hfibre]
    rw [integral_const_mul, ih, Finset.prod_insert hjs, mul_assoc]

private theorem phase_decay_product {c y : ℝ} (hc : 0 < c)
    (A B φ : Fin 14 → ℝ) (hab : ∀ j, c ≤ A j ∧ c * |y| ≤ |B j|) (u v : ℝ) :
    ∏ j : Fin 14, ‖∫ t in Set.Icc (0:ℝ) 1, phase (u*A j) (v*B j) (φ j) t‖
       ≤ (120/min 1 c^(1/3:ℝ))^14 / ((1+|u|)^2*(1+|y| * |v|)^2) := by
  let d := min 1 c
  let T := 1+|u|
  let U := 1+|y| * |v|
  have hd : 0 < d := lt_min (by norm_num) hc
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdc : d ≤ c := min_le_right _ _
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg u]
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg v)]
  let V := max T U
  have hV : 1 ≤ V := hT.trans (le_max_left _ _)
  have hVpos : 0 < V := zero_lt_one.trans_le hV
  have hpowpos : 0 < (d*V)^(1/3:ℝ) := by positivity
  have hterm (j : Fin 14) :
      ‖∫ t in Set.Icc (0:ℝ) 1, phase (u*A j) (v*B j) (φ j) t‖ ≤
            120 / (d*V)^(1/3:ℝ) := by
    have hA : 0 ≤ A j := hc.le.trans (hab j).1
    let R := Real.sqrt ((u*A j)^2+(v*B j)^2)
    have hRa : |u*A j| ≤ R := by
      dsimp [R]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v*B j)])
    have hRb : |v*B j| ≤ R := by
      dsimp [R]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u*A j)])
    have hleft : d*T ≤ 1+R := by
      calc
        _ = d + d * |u| := by dsimp [T]; ring
        _ ≤ 1+|u*A j| := by
          rw [abs_mul, abs_of_nonneg hA, mul_comm |u|]
          gcongr
          exact hdc.trans (hab j).1
        _ ≤ _ := by linarith
    have hright : d*U ≤ 1+R := by
      calc
        _ = d + (d * |y|) * |v| := by dsimp [U]; ring
        _ ≤ 1+|v*B j| := by
          rw [abs_mul, mul_comm |v|]
          gcongr
          exact (mul_le_mul_of_nonneg_right hdc (abs_nonneg y)).trans (hab j).2
        _ ≤ _ := by linarith
    have hV' : d*V ≤ 1+R := by
      dsimp [V]
      rw [mul_max_of_nonneg _ _ hd.le]
      exact max_le hleft hright
    apply (phase_decay (u*A j) (v*B j) (φ j)).trans
    exact div_le_div_of_nonneg_left (by norm_num) hpowpos
      (Real.rpow_le_rpow (by positivity) hV' (by norm_num))
  have hp : (∏ j : Fin 14, ‖∫ t in Set.Icc (0:ℝ) 1, phase (u*A j) (v*B j) (φ j) t‖)
      ≤ (120 / (d*V)^(1/3:ℝ))^14 := by
    calc
      _ ≤ ∏ _ : Fin 14, 120 / (d*V)^(1/3:ℝ) :=
        Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hterm j)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hd' : d ^ (1/3:ℝ) = min 1 (c ^ (1/3:ℝ)) := by
    by_cases h : c ≤ 1
    · rw [show d=c by dsimp [d]; exact min_eq_right h,
        min_eq_right (by simpa using Real.rpow_le_rpow hc.le h (by norm_num : 0 ≤ (1/3:ℝ)))]
    · have h' := le_of_not_ge h
      rw [show d=1 by dsimp [d]; exact min_eq_left h',
        min_eq_left (Real.one_le_rpow h' (by norm_num)), Real.one_rpow]
  have hV' : T^2*U^2 ≤ (V^(1/3:ℝ))^14 := calc
    _ ≤ V^2*V^2 := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = V^4 := by ring
    _ = V^(4:ℝ) := by norm_num
    _ ≤ V^((1/3:ℝ)*14) := Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
    _ = _ := Real.rpow_mul_natCast hVpos.le (1/3:ℝ) 14
  apply hp.trans
  rw [Real.mul_rpow hd.le hVpos.le, ← div_div, div_pow, hd']
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact mul_pos (pow_pos (zero_lt_one.trans_le hT) _) (pow_pos (zero_lt_one.trans_le hU) _))
    hV'

theorem ellipse_characteristic {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (F : (ι → ℝ) → ℂ), Ellipses c y F → ∀ u v : ℝ,
      ‖∫ x in cube ι, Complex.exp (Complex.I * ((u*(F x).re+v*(F x).im:ℝ):ℂ))‖
          ≤ C / ((1+|u|)^2*(1+|y| * |v|)^2) := by
  refine ⟨(120/min 1 c^(1/3:ℝ))^14, by positivity, ?_⟩
  intro y F hFE u v
  obtain ⟨e,A,B,φ,G,hG,hupdate,hab,hF⟩ := hFE
  let H : (ι → ℝ) → ℂ := fun x => Complex.exp (I * ((u*(G x).re+v*(G x).im:ℝ):ℂ))
  have hH : Continuous H := by dsimp [H]; fun_prop
  have hHupdate (x : ι → ℝ) (j : Fin 14) (r : ℝ) :
      H (Function.update x (e j) r) = H x := by simp [H, hupdate]
  have hExp (x : ι → ℝ) :
      Complex.exp (I * ((u*(F x).re+v*(F x).im:ℝ):ℂ)) =
          H x * ∏ j : Fin 14, phase (u*A j) (v*B j) (φ j) (x (e j)) := by
    rw [hF x]
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [show ∀ x y z w : ℝ, u*(x+y)+v*(z+w)=(u*x+v*z)+(u*y+v*w) by intros; ring,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.ofReal_add, mul_add,
      Complex.exp_add]
    unfold H
    congr 1
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    unfold phase
    push_cast
    ring_nf
  simp_rw [hExp]
  rw [extract_phases e _ H (fun j => phase_continuous _ _ _) hH hHupdate Finset.univ,
    norm_mul, norm_prod]
  have hI : ‖∫ x in cube ι, H x‖ ≤ 1 := by
    have hv : volume.real (cube ι) = 1 := by
      simp [cube, MeasureTheory.measureReal_def, Real.volume_Icc_pi]
    have hnorm (x : ι → ℝ) : ‖H x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [hnorm, integral_const, measureReal_restrict_apply_univ, hv, one_smul, le_refl]
  calc
    _ ≤ (∏ j : Fin 14, ‖∫ t in Set.Icc (0:ℝ) 1, phase (u*A j) (v*B j) (φ j) t‖) * 1 :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ _ := by rw [mul_one]; exact phase_decay_product hc A B φ hab u v

end Mesh12
