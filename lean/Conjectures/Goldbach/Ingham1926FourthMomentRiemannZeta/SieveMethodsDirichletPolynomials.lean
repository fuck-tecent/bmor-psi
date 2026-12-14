import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsTransforms
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesVerticalOrder
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.SieveMethodsLargeSieve

/- Adapted from AnalyticNumberTheory.SieveMethods.DirichletPolynomials, lixiang90 and contributors, Apache 2.0. -/
open Complex Real Finset MeasureTheory Filter
open scoped Topology Matrix Classical InnerProductSpace FourierTransform
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.DirichletLFunctions
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.SieveMethods

noncomputable section

section InternalAnalyticCore

private theorem complex_mul_star_dp (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem hilbert_inequality_separated {κ : Type*} (J : Finset κ) (x : κ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hx : ∀ r ∈ J, ∀ s ∈ J, r ≠ s → δ ≤ |x r - x s|) (u : κ → ℂ) :
    ‖∑ r ∈ J, ∑ s ∈ J,
        (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ))‖ ≤
      Real.pi * δ⁻¹ * ∑ r ∈ J, ‖u r‖ ^ 2 := by
  by_cases hJ : J.card = 0
  · rw [Finset.card_eq_zero.mp hJ]; simp
  let R := J.card
  have hinj : Set.InjOn x (J : Set κ) := by
    intro r hr s hs heq
    by_contra hne
    have h := hx r hr s hs hne
    rw [heq, sub_self, abs_zero] at h
    linarith
  let Sx : Finset ℝ := J.image x
  have hSx_card : Sx.card = R := Finset.card_image_of_injOn hinj
  let y : Fin R → ℝ := fun i => Sx.orderEmbOfFin hSx_card i
  have hy_mem : ∀ i : Fin R, y i ∈ Sx := fun i => Sx.orderEmbOfFin_mem hSx_card i
  have hy_strict : StrictMono y := fun _ _ hij => (Sx.orderEmbOfFin hSx_card).strictMono hij
  have hchoose : ∀ i : Fin R, ∃ r ∈ J, x r = y i := fun i => Finset.mem_image.mp (hy_mem i)
  let σ : Fin R → κ := fun i => (hchoose i).choose
  have hσ_mem : ∀ i : Fin R, σ i ∈ J := fun i => (hchoose i).choose_spec.1
  have hσ_eq : ∀ i : Fin R, x (σ i) = y i := fun i => (hchoose i).choose_spec.2
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    apply (Sx.orderEmbOfFin hSx_card).injective
    change y i = y j
    rw [← hσ_eq i, ← hσ_eq j, hij]
  have hσ_bij : ∀ r ∈ J, ∃ i : Fin R, σ i = r := by
    have himg : (Finset.univ.image σ) = J := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
        exact hσ_mem i
      · rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin]
    intro r hr
    rw [← himg, Finset.mem_image] at hr
    rcases hr with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hy_spaced : ∀ i j : Fin R, i < j → δ ≤ y j - y i := by
    intro i j hij
    have hne : σ j ≠ σ i := fun h => hij.ne' (hσ_inj h)
    have h1 := hx (σ j) (hσ_mem j) (σ i) (hσ_mem i) hne
    rw [hσ_eq j, hσ_eq i, abs_of_pos (sub_pos.mpr (hy_strict hij))] at h1
    exact h1
  have hrew_sum :
      ∑ r ∈ J, ∑ s ∈ J, (if r = s then (0 : ℂ) else u r * star (u s) / ((x r - x s : ℝ) : ℂ)) =
        ∑ i : Fin R, ∑ j : Fin R,
          (if i = j then (0 : ℂ) else u (σ i) * star (u (σ j)) / ((y i - y j : ℝ) : ℂ)) := by
    symm
    refine Finset.sum_bij (fun i _ => σ i) (fun i _ => hσ_mem i)
      (fun i₁ _ i₂ _ h => hσ_inj h) (fun r hr => ?_) (fun i _ => ?_)
    · obtain ⟨i, hi⟩ := hσ_bij r hr
      exact ⟨i, Finset.mem_univ i, hi⟩
    · refine Finset.sum_bij (fun j _ => σ j) (fun j _ => hσ_mem j)
        (fun j₁ _ j₂ _ h => hσ_inj h) (fun s hs => ?_) (fun j _ => ?_)
      · obtain ⟨j, hj⟩ := hσ_bij s hs
        exact ⟨j, Finset.mem_univ j, hj⟩
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : σ i ≠ σ j := fun h => hij (hσ_inj h)
          simp only [hij, hne, ↓reduceIte, hσ_eq i, hσ_eq j]
  have hrew_norm : ∑ r ∈ J, ‖u r‖ ^ 2 = ∑ i : Fin R, ‖u (σ i)‖ ^ 2 := by
    symm
    refine Finset.sum_bij (fun i _ => σ i) (fun i _ => hσ_mem i)
      (fun i₁ _ i₂ _ h => hσ_inj h) (fun r hr => ?_) (fun _ _ => rfl)
    obtain ⟨i, hi⟩ := hσ_bij r hr
    exact ⟨i, Finset.mem_univ i, hi⟩
  rw [hrew_sum, hrew_norm]
  exact hilbert_inequality_real hδ hy_spaced (fun i => u (σ i))

end InternalAnalyticCore

section MeanValueTheorem

private theorem intervalIntegral_finset_sum_dp {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ S, f i t = ∑ i ∈ S, ∫ t in a..b, f i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hint_s : IntervalIntegrable (fun t : ℝ => ∑ i ∈ s, f i t) volume a b := by
      have hsum : (fun t : ℝ => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by
        funext t; simp
      rw [hsum]
      exact IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_congr (fun t _ => by rw [Finset.sum_insert hx]),
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hint_s,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert hx]

private theorem natCast_cpow_neg_vertical_dp {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have hexp : ((Real.log n : ℝ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((Real.log n * (-σ) : ℝ) : ℂ) + (-((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hn_pos]

private theorem natCast_cpow_neg_it_dp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  congr 1
  push_cast
  ring

private theorem star_natCast_cpow_mul_self_dp {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    star ((m : ℂ) ^ (-(t : ℂ) * Complex.I)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I) = 1 := by
  rw [natCast_cpow_neg_it_dp hm t, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hexp0 : (starRingEnd ℂ) (-((t * Real.log m : ℝ) : ℂ) * Complex.I) +
      -((t * Real.log m : ℝ) : ℂ) * Complex.I = 0 := by
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hexp0, Complex.exp_zero]

private theorem integral_cexp_log_div_sub (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hne : m ≠ n) (t₀ t₁ : ℝ) :
    ∫ t in t₀..t₁, (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      (((m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) -
          (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
        (-Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ))) := by
  let α : ℝ := Real.log n - Real.log m
  have hα_ne : α ≠ 0 := by
    intro h0
    have hlog : Real.log (n : ℝ) = Real.log (m : ℝ) := sub_eq_zero.mp h0
    have hmn : (n : ℝ) = (m : ℝ) :=
      Real.log_injOn_pos (by positivity : (0 : ℝ) < n) (by positivity : (0 : ℝ) < m) hlog
    exact hne (by exact_mod_cast hmn.symm)
  have hfun : ∀ t : ℝ,
      (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) := by
    intro t
    rw [natCast_cpow_neg_it_dp hm t, natCast_cpow_neg_it_dp hn t]
    have hstar : star (Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((Real.log n : ℝ) : ℂ) * (t : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul]
      ring
    rw [hstar, ← Complex.exp_add]
    congr 1
    dsimp [α]
    push_cast
    ring
  have hIα_ne : Complex.I * (α : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα_ne)
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (Complex.I * (α : ℂ)))
        (Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) t := by
    intro t _
    have hc : HasDerivAt (fun u : ℝ => Complex.I * (α : ℂ) * (u : ℂ)) (Complex.I * (α : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (α : ℂ))
    have he := hc.cexp.div_const (Complex.I * (α : ℂ))
    convert he using 1
    rw [mul_div_cancel_right₀ _ hIα_ne]
  have hcont : IntervalIntegrable (fun u : ℝ => Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)))
      volume t₀ t₁ := by
    refine Continuous.intervalIntegrable ?_ t₀ t₁
    exact (continuous_const.mul Complex.continuous_ofReal).cexp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
  have hint_congr :
      ∫ t in t₀..t₁, (m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        ∫ t in t₀..t₁, Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) :=
    intervalIntegral.integral_congr fun t _ => hfun t
  rw [hint_congr, hint, ← hfun t₁, ← hfun t₀, sub_div]
  have hden : Complex.I * (α : ℂ) = -Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ) := by
    dsimp [α]; push_cast; ring
  rw [hden]

private theorem norm_integral_dirichlet_sub_diag_le (a : ℕ → ℂ) (N : ℕ) (σ t₀ t₁ : ℝ)
    (_ht : t₀ ≤ t₁) :
    ‖(∫ t in t₀..t₁, ‖dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        (t₁ - t₀) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)‖ ≤
      2 * Real.pi * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hzero : ∀ t : ℝ, dirichletPoly a 0 ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := fun t => by
      simp [dirichletPoly]
    simp [hzero]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  let S : Finset ℕ := Finset.Icc 1 N
  let c : ℕ → ℂ := fun n => a n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hc_norm : ∀ n ∈ S, ‖c n‖ ^ 2 = ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      mul_pow, ← Real.rpow_two ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le]
    congr 2
    ring
  have hpoly_eq : ∀ t : ℝ,
      dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ∑ n ∈ S, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    dsimp [dirichletPoly, S]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [natCast_cpow_neg_vertical_dp hn1 σ t, ← natCast_cpow_neg_it_dp hn1 t]
    dsimp [c]
    ring
  have hnorm_sq_eq : ∀ t : ℝ,
      ((‖dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    intro t
    rw [hpoly_eq t, ← complex_mul_star_dp, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  have hcont_fn : ∀ m n : ℕ, m ∈ S → n ∈ S →
      IntervalIntegrable (fun t : ℝ =>
        (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) volume t₀ t₁ := by
    intro m n hm hn
    refine Continuous.intervalIntegrable ?_ t₀ t₁
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hc1 : Continuous fun t : ℝ => c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      have hrew : (fun t : ℝ => c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          fun t : ℝ => c m * Complex.exp (-((t * Real.log m : ℝ) : ℂ) * Complex.I) := by
        funext t; rw [natCast_cpow_neg_it_dp hm1 t]
      rw [hrew]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))
    have hc2 : Continuous fun t : ℝ => star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
      have hrew : (fun t : ℝ => star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
          fun t : ℝ => star (c n * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)) := by
        funext t; rw [natCast_cpow_neg_it_dp hn1 t]
      rw [hrew]
      exact continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const)))
    exact hc1.mul hc2
  have hintC :
      ((∫ t in t₀..t₁, ‖dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          ∫ t in t₀..t₁, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr fun t _ => hnorm_sq_eq t]
    rw [intervalIntegral_finset_sum_dp S
      (fun m t => ∑ n ∈ S, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
        star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) t₀ t₁ fun m hm => by
      have hsum : (fun t : ℝ => ∑ n ∈ S, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
          ∑ n ∈ S, fun t : ℝ => (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
        funext t; simp
      rw [hsum]
      exact IntervalIntegrable.sum S fun n hn => hcont_fn m n hm hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact intervalIntegral_finset_sum_dp S
      (fun n t => (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
        star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) t₀ t₁ fun n hn => hcont_fn m n hm hn
  have hdiag_term : ∀ m ∈ S,
      ∫ t in t₀..t₁, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          star (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        ((t₁ - t₀) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hconst : ∀ t : ℝ,
        (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro t
      rw [star_mul]
      calc
        c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (star ((m : ℂ) ^ (-(t : ℂ) * Complex.I)) * star (c m))
            = (c m * star (c m)) *
                (star ((m : ℂ) ^ (-(t : ℂ) * Complex.I)) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
              ring
        _ = ((‖c m‖ ^ 2 : ℝ) : ℂ) * 1 := by
              rw [complex_mul_star_dp, star_natCast_cpow_mul_self_dp hm1 t]
        _ = ((‖c m‖ ^ 2 : ℝ) : ℂ) := mul_one _
    rw [intervalIntegral.integral_congr fun t _ => hconst t, intervalIntegral.integral_const,
      Complex.real_smul, Complex.ofReal_sub]
  have hoff_term : ∀ m ∈ S, ∀ n ∈ S, m ≠ n →
      ∫ t in t₀..t₁, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) *
            star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) -
          c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) *
            star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
          (-Complex.I * ((Real.log m - Real.log n : ℝ) : ℂ)) := by
    intro m hm n hn hne
    have hfun : ∀ t : ℝ,
        (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          (c m * star (c n)) *
            ((m : ℂ) ^ (-(t : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
      intro t; rw [star_mul]; ring
    rw [intervalIntegral.integral_congr fun t _ => hfun t, intervalIntegral.integral_const_mul,
      integral_cexp_log_div_sub m n (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 hne t₀ t₁]
    have h1 : ∀ u : ℝ,
        (c m * star (c n)) *
            ((m : ℂ) ^ (-(u : ℂ) * Complex.I) * star ((n : ℂ) ^ (-(u : ℂ) * Complex.I))) =
          c m * (m : ℂ) ^ (-(u : ℂ) * Complex.I) *
            star (c n * (n : ℂ) ^ (-(u : ℂ) * Complex.I)) := by
      intro u; simp only [star_mul]; ring
    rw [mul_div_assoc', mul_sub, h1 t₁, h1 t₀]
  have hsplit_sum :
      ∑ m ∈ S, ∑ n ∈ S,
          ∫ t in t₀..t₁, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        (((t₁ - t₀) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) +
          (Complex.I) * ∑ m ∈ S, ∑ n ∈ S,
            (if m = n then (0 : ℂ) else
              (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) *
                star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) /
                  ((Real.log m - Real.log n : ℝ) : ℂ)) -
          (Complex.I) * ∑ m ∈ S, ∑ n ∈ S,
            (if m = n then (0 : ℂ) else
              (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) *
                star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) /
                  ((Real.log m - Real.log n : ℝ) : ℂ)) := by
    have hsplit1 : ∀ m ∈ S,
        ∑ n ∈ S,
            ∫ t in t₀..t₁, (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          ((t₁ - t₀ : ℝ) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) +
            ∑ n ∈ S, (if m = n then (0 : ℂ) else
              Complex.I * ((c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) *
                  star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I))) /
                ((Real.log m - Real.log n : ℝ) : ℂ)) -
              Complex.I * ((c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) *
                  star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
                ((Real.log m - Real.log n : ℝ) : ℂ))) := by
      intro m hm
      rw [← Finset.add_sum_erase S _ hm, hdiag_term m hm]
      congr 1
      · rw [Complex.ofReal_sub]
      · rw [← Finset.sum_erase_add S _ hm]
        have hdiag0 : (if m = m then (0 : ℂ) else
            Complex.I * ((c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) *
                star (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I))) /
              ((Real.log m - Real.log m : ℝ) : ℂ)) -
            Complex.I * ((c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) *
                star (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
              ((Real.log m - Real.log m : ℝ) : ℂ))) = 0 := by simp
        rw [hdiag0, add_zero]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hne : m ≠ n := (Finset.mem_erase.mp hn).1.symm
        rw [hoff_term m hm n (Finset.mem_erase.mp hn).2 hne]
        simp only [hne, ↓reduceIte]
        have hinvI : (-Complex.I)⁻¹ = Complex.I := by
          rw [inv_neg, inv_I, neg_neg]
        rw [div_eq_mul_inv, mul_inv, hinvI]
        ring
    rw [Finset.sum_congr rfl hsplit1, Finset.sum_add_distrib]
    have hdiagC :
        ∑ m ∈ S, ((t₁ - t₀ : ℝ) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) =
          (((t₁ - t₀) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) := by
      rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun n hn => by rw [hc_norm n hn]
    rw [hdiagC]
    have hif_sub : ∀ m n : ℕ,
        (if m = n then (0 : ℂ) else
          Complex.I * ((c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I))) /
            ((Real.log m - Real.log n : ℝ) : ℂ)) -
          Complex.I * ((c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
            ((Real.log m - Real.log n : ℝ) : ℂ))) =
        (if m = n then (0 : ℂ) else
          Complex.I * ((c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I))) /
            ((Real.log m - Real.log n : ℝ) : ℂ))) -
        (if m = n then (0 : ℂ) else
          Complex.I * ((c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I))) /
            ((Real.log m - Real.log n : ℝ) : ℂ))) := by
      intro m n; split_ifs <;> simp
    simp_rw [hif_sub, Finset.sum_sub_distrib]
    have hpull1 : ∀ t : ℝ,
        ∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            Complex.I * ((c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) *
                star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) /
              ((Real.log m - Real.log n : ℝ) : ℂ))) =
          Complex.I * ∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ)) := by
      intro t
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hmn : m = n
      · simp [hmn]
      · simp only [hmn, ↓reduceIte]
    rw [hpull1 t₁, hpull1 t₀]
    ring
  have hlog_spaced : ∀ m ∈ S, ∀ n ∈ S, m ≠ n →
      (N : ℝ)⁻¹ ≤ |Real.log m - Real.log n| := by
    intro m hm n hn hne
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmN := (Finset.mem_Icc.mp hm).2
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hnN := (Finset.mem_Icc.mp hn).2
    have hlog_step : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ N → (N : ℝ)⁻¹ ≤ Real.log b - Real.log a := by
      intro p q hp1 hpq hqN
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 1 ≤ q)
      have h1 : Real.log ((p : ℝ) / (q : ℝ)) ≤ (p : ℝ) / (q : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
      have h2 : Real.log (q : ℝ) - Real.log (p : ℝ) = -Real.log ((p : ℝ) / (q : ℝ)) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne', neg_sub]
      have hqp1_nat : 1 ≤ q - p := by omega
      have hqp1 : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
        have h' : (1 : ℝ) ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast hqp1_nat
        rwa [Nat.cast_sub hpq.le] at h'
      have hqN_R : (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqN
      calc
        (N : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hq_pos hqN_R
        _ = 1 / (q : ℝ) := (one_div _).symm
        _ ≤ ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by gcongr
        _ = 1 - (p : ℝ) / (q : ℝ) := by field_simp [hq_pos.ne']
        _ ≤ -Real.log ((p : ℝ) / (q : ℝ)) := by linarith
        _ = Real.log (q : ℝ) - Real.log (p : ℝ) := h2.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hlog_step m n hm1 hlt hnN
      have habs : |Real.log m - Real.log n| = Real.log n - Real.log m := by
        rw [← neg_sub (Real.log n) (Real.log m), abs_neg, abs_of_nonneg]
        have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
      rwa [habs]
    · have h := hlog_step n m hn1 hgt hmN
      have habs : |Real.log m - Real.log n| = Real.log m - Real.log n := by
        rw [abs_of_nonneg]
        have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        linarith
      rwa [habs]
  have hhilb_u : ∀ t : ℝ,
      ‖∑ m ∈ S, ∑ n ∈ S,
          (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))‖ ≤
        Real.pi * (N : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
    intro t
    have hN_inv_pos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hN1)
    have hh := hilbert_inequality_separated S (fun n => Real.log n) hN_inv_pos hlog_spaced
      (fun n => c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
    have hinv_inv : ((N : ℝ)⁻¹)⁻¹ = (N : ℝ) := inv_inv _
    have hnorm_sum :
        ∑ n ∈ S, ‖c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 =
          ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_unit : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := by
        rw [natCast_cpow_neg_it_dp hn1 t]
        have hrew : -((t * Real.log n : ℝ) : ℂ) * Complex.I =
            ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hn_unit, mul_one, hc_norm n hn]
    have hdec :
        ∑ m ∈ S, ∑ n ∈ S,
            (if m = n then (0 : ℂ) else
              (c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
                star (c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) /
                  ((Real.log m - Real.log n : ℝ) : ℂ)) =
          ∑ r ∈ S, ∑ s ∈ S,
            @ite ℂ (r = s) (Classical.propDecidable _) 0
              ((c r * (r : ℂ) ^ (-(t : ℂ) * Complex.I)) *
                star (c s * (s : ℂ) ^ (-(t : ℂ) * Complex.I)) /
                  ((Real.log r - Real.log s : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
    rw [hdec]
    rwa [hinv_inv, hnorm_sum] at hh
  have hdiffC :
      (((∫ t in t₀..t₁, ‖dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
          (t₁ - t₀) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) : ℝ) : ℂ) =
        Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))) -
          Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))) := by
    rw [Complex.ofReal_sub, hintC, hsplit_sum]
    ring
  rw [← Complex.norm_real, hdiffC]
  calc
    ‖Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))) -
          Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ)))‖
        ≤ ‖Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ)))‖ +
          ‖Complex.I * (∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ)))‖ := norm_sub_le _ _
    _ = ‖∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₁ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))‖ +
          ‖∑ m ∈ S, ∑ n ∈ S, (if m = n then (0 : ℂ) else
            (c m * (m : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) *
              star (c n * (n : ℂ) ^ (-(t₀ : ℂ) * Complex.I)) /
                ((Real.log m - Real.log n : ℝ) : ℂ))‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
    _ ≤ Real.pi * (N : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) +
          Real.pi * (N : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
          by exact add_le_add (hhilb_u t₁) (hhilb_u t₀)
    _ = 2 * Real.pi * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := by
          ring

theorem dirichletPoly_mean_sq_asymp (a : ℕ → ℂ) (N : ℕ) (σ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ‖(∫ t in t₀..t₁, ‖dirichletPoly a N ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) -
        (t₁ - t₀) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)‖ ≤
      2 * Real.pi * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) :=
  norm_integral_dirichlet_sub_diag_le a N σ t₀ t₁ ht

end MeanValueTheorem

section CharacterLargeSieve

end CharacterLargeSieve

section HybridLargeSieve

open scoped FourierTransform

end HybridLargeSieve

end

end AnalyticNumberTheory.SieveMethods
