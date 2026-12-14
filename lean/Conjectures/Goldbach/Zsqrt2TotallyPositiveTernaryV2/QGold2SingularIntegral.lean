import Mathlib
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Arithmetic
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Torus
import Conjectures.Goldbach.Zsqrt2TotallyPositiveTernaryV2.QGold2Shared

/- Adapted for the basis 1, 1 + √2 from the public Goldbach proof modules
   AntQgold5RademacherMitsuiObstructionFreeTernary/QGold5SingularIntegral.lean (Apache-2.0). -/
namespace QGold2Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 1: 1D Dirichlet kernel and 2D box kernel -/

/-- Centered 1D exponential sum over `[-L, L]`. -/
noncomputable def dirichletSum (L : ℕ) (β : ℝ) : ℂ :=
  ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e1 (β * (u : ℝ))

/-- 2D box exponential kernel over `primeBox z`. -/
noncomputable def boxKernel (z : QGold) (β1 β2 : ℝ) : ℂ :=
  ∑ x ∈ primeBox z, e2 β1 β2 x

/-- 1D truncated singular integral over `[-δ, δ]`. -/
noncomputable def singularIntegral1D (L : ℕ) (r : ℤ) (δ : ℝ) : ℂ :=
  ∫ β in (-δ)..δ, (dirichletSum L β) ^ 3 * e1 (-(β * (r : ℝ)))

/-- 2D truncated singular integral over `[-δ, δ]^2`. -/
noncomputable def singularIntegral2D (z : QGold) (δ : ℝ) : ℂ :=
  ∫ β1 in (-δ)..δ, ∫ β2 in (-δ)..δ,
    (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z

lemma continuous_e1_mul_const (c : ℝ) : Continuous (fun β : ℝ => e1 (β * c)) := by
  unfold e1
  fun_prop

lemma continuous_dirichletSum (L : ℕ) : Continuous (dirichletSum L) := by
  unfold dirichletSum e1
  fun_prop

lemma continuous_boxKernel (z : QGold) : Continuous (fun p : ℝ × ℝ => boxKernel z p.1 p.2) := by
  unfold boxKernel e2 e1
  fun_prop

lemma norm_boxKernel_le (z : QGold) (β1 β2 : ℝ) :
    ‖boxKernel z β1 β2‖ ≤ ((primeBox z).card : ℝ) := by
  unfold boxKernel
  calc ‖∑ x ∈ primeBox z, e2 β1 β2 x‖
      ≤ ∑ x ∈ primeBox z, ‖e2 β1 β2 x‖ := norm_sum_le _ _
    _ = ∑ _x ∈ primeBox z, (1 : ℝ) := Finset.sum_congr rfl fun x _ => norm_e2 β1 β2 x
    _ = ((primeBox z).card : ℝ) := by simp

lemma dirichletSum_neg (L : ℕ) (β : ℝ) : dirichletSum L (-β) = dirichletSum L β := by
  unfold dirichletSum
  refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  · intro u1 _ u2 _ h; omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv
    exact ⟨-v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg v⟩
  · intro u _; congr 1; push_cast; ring

lemma star_dirichletSum (L : ℕ) (β : ℝ) : star (dirichletSum L β) = dirichletSum L β := by
  unfold dirichletSum
  rw [star_sum]
  have h : ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), star (e1 (β * (u : ℝ))) =
      dirichletSum L (-β) := by
    unfold dirichletSum
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← e1_neg]; congr 1; ring
  rw [h, dirichletSum_neg]
  rfl

lemma boxKernel_eq_mul (z : QGold) (β1 β2 : ℝ) :
    boxKernel z β1 β2 =
      (e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β1) *
      (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β2) := by
  set L : ℤ := (boxHalfWidth z : ℤ)
  set aC : ℤ := z.re / 3
  set bC : ℤ := z.im / 3
  unfold boxKernel primeBox
  rw [Finset.sum_image]
  · have hshift : ∀ (c : ℤ) (β : ℝ),
        ∑ u ∈ Finset.Icc (c - L) (c + L), e1 (β * (u : ℝ)) =
          e1 (β * (c : ℝ)) * dirichletSum (boxHalfWidth z) β := by
      intro c β
      unfold dirichletSum
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => u - c) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u1 _ u2 _ h; omega
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        exact ⟨c + v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _
        rw [← e1_add]; congr 1; push_cast; ring
    have hsep : ∀ p : ℤ × ℤ, e2 β1 β2 (⟨p.1, p.2⟩ : QGold) =
        e1 (β1 * (p.1 : ℝ)) * e1 (β2 * (p.2 : ℝ)) := by
      intro p; unfold e2; rw [e1_add]
    simp_rw [hsep]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hshift aC β1, hshift bC β2]
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

lemma boxKernel_cube_mul_e2 (z : QGold) (β1 β2 : ℝ) :
    (boxKernel z β1 β2) ^ 3 * e2 (-β1) (-β2) z =
      ((dirichletSum (boxHalfWidth z) β1) ^ 3 * e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ)))) *
      ((dirichletSum (boxHalfWidth z) β2) ^ 3 * e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ)))) := by
  rw [boxKernel_eq_mul]
  have he2 : e2 (-β1) (-β2) z = e1 (-(β1 * (z.re : ℝ))) * e1 (-(β2 * (z.im : ℝ))) := by
    unfold e2; rw [← e1_add]; congr 1; ring
  have h1 : e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β1 * (z.re : ℝ))) =
      e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ))) := by
    rw [pow_three, ← e1_add, ← e1_add, ← e1_add]
    congr 1
    have hm : (3 : ℝ) * ((z.re / 3 : ℤ) : ℝ) + ((z.re % 3 : ℤ) : ℝ) = (z.re : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod z.re 3
    linear_combination β1 * hm
  have h2 : e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β2 * (z.im : ℝ))) =
      e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ))) := by
    rw [pow_three, ← e1_add, ← e1_add, ← e1_add]
    congr 1
    have hm : (3 : ℝ) * ((z.im / 3 : ℤ) : ℝ) + ((z.im % 3 : ℤ) : ℝ) = (z.im : ℝ) := by
      exact_mod_cast Int.mul_ediv_add_emod z.im 3
    linear_combination β2 * hm
  rw [he2]
  calc ((e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β1) *
        (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) * dirichletSum (boxHalfWidth z) β2)) ^ 3 *
        (e1 (-(β1 * (z.re : ℝ))) * e1 (-(β2 * (z.im : ℝ))))
      = ((dirichletSum (boxHalfWidth z) β1) ^ 3 *
          (e1 (β1 * ((z.re / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β1 * (z.re : ℝ))))) *
        ((dirichletSum (boxHalfWidth z) β2) ^ 3 *
          (e1 (β2 * ((z.im / 3 : ℤ) : ℝ)) ^ 3 * e1 (-(β2 * (z.im : ℝ))))) := by ring
    _ = ((dirichletSum (boxHalfWidth z) β1) ^ 3 * e1 (-(β1 * ((z.re % 3 : ℤ) : ℝ)))) *
        ((dirichletSum (boxHalfWidth z) β2) ^ 3 * e1 (-(β2 * ((z.im % 3 : ℤ) : ℝ)))) := by
        rw [h1, h2]

lemma singularIntegral2D_eq_mul (z : QGold) (δ : ℝ) :
    singularIntegral2D z δ =
      singularIntegral1D (boxHalfWidth z) (z.re % 3) δ *
      singularIntegral1D (boxHalfWidth z) (z.im % 3) δ := by
  unfold singularIntegral2D singularIntegral1D
  simp_rw [boxKernel_cube_mul_e2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]

/-! ### Section 2: Reality and norm bounds for `e1 β - 1` and `dirichletSum` -/

lemma singularIntegral1D_im_eq_zero (L : ℕ) (r : ℤ) (δ : ℝ) :
    (singularIntegral1D L r δ).im = 0 := by
  set f : ℝ → ℂ := fun β => (dirichletSum L β) ^ 3 * e1 (-(β * (r : ℝ)))
  have hf_cont : Continuous f := by
    dsimp [f]
    refine ((continuous_dirichletSum L).pow 3).mul ?_
    have : (fun β : ℝ => e1 (-(β * (r : ℝ)))) = fun β : ℝ => e1 (β * (-(r : ℝ))) := by
      ext β; congr 1; ring
    rw [this]; exact continuous_e1_mul_const _
  have him_pull : (∫ β in (-δ)..δ, f β).im = ∫ β in (-δ)..δ, (f β).im := by
    have h := Complex.imCLM.intervalIntegral_comp_comm (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
    simpa using h.symm
  have hodd : ∀ β : ℝ, (f (-β)).im = -(f β).im := by
    intro β
    have hstar : f (-β) = star (f β) := by
      dsimp [f]
      rw [map_mul, map_pow, ← Complex.star_def, star_dirichletSum,
        dirichletSum_neg, ← e1_neg]
      congr 2; ring
    rw [hstar, Complex.star_def, Complex.conj_im]
  have hneg : ∫ β in (-δ)..δ, (f (-β)).im = ∫ β in (-δ)..δ, (f β).im := by
    simpa [neg_neg] using intervalIntegral.integral_comp_neg (fun β : ℝ => (f β).im) (a := -δ) (b := δ)
  simp_rw [hodd, intervalIntegral.integral_neg] at hneg
  change (∫ β in (-δ)..δ, f β).im = 0
  rw [him_pull]
  linarith

lemma norm_e1_sub_one_eq (t : ℝ) :
    ‖e1 t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hfac : e1 t - 1 = e1 (t / 2) * (e1 (t / 2) - e1 (-(t / 2))) := by
    rw [mul_sub, ← e1_add, ← e1_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, e1_zero]
  have hsin : e1 (t / 2) - e1 (-(t / 2)) = ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    unfold e1
    have h1 : (((2 * Real.pi * (t / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (((2 * Real.pi * (-(t / 2)) : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hfac, norm_mul, norm_e1, one_mul, hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma norm_e1_sub_one_le (t : ℝ) : ‖e1 t - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [norm_e1_sub_one_eq]
  have h := Real.abs_sin_le_abs (x := Real.pi * t)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

lemma jordan_sin_lower {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    (2 / Real.pi) * x ≤ Real.sin x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 / Real.pi := by positivity
  have h2pi_le1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one hpi]; linarith [Real.two_le_pi]
  set x0 : ℝ := Real.arccos (2 / Real.pi)
  have hx0_nn : 0 ≤ x0 := Real.arccos_nonneg _
  have hx0_le : x0 ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr h2pi_pos.le
  have hcos_x0 : Real.cos x0 = 2 / Real.pi :=
    Real.cos_arccos (by linarith) h2pi_le1
  let g : ℝ → ℝ := fun u => Real.sin u - (2 / Real.pi) * u
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (Real.cos u - 2 / Real.pi) u := fun u =>
    (Real.hasDerivAt_sin u).sub (by simpa using (hasDerivAt_id u).const_mul (2 / Real.pi))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  rcases le_total x x0 with hle | hge
  · have hmono : MonotoneOn g (Set.Icc 0 x0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x0) hg_cont.continuousOn
      · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg_deriv u).deriv]
        have hcos_ge : Real.cos x0 ≤ Real.cos u :=
          Real.strictAntiOn_cos.antitoneOn ⟨hu.1.le, hu.2.le.trans (hx0_le.trans (by linarith))⟩
            ⟨hx0_nn, hx0_le.trans (by linarith)⟩ hu.2.le
        linarith
    have h0 : g 0 ≤ g x := hmono ⟨le_rfl, hx0_nn⟩ ⟨hx0, hle⟩ hx0
    dsimp [g] at h0
    simp only [Real.sin_zero, mul_zero, sub_zero] at h0
    linarith
  · have hanti : AntitoneOn g (Set.Icc x0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x0 (Real.pi / 2)) hg_cont.continuousOn
      · exact fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hg_deriv u).deriv]
        have hcos_le : Real.cos u ≤ Real.cos x0 :=
          Real.strictAntiOn_cos.antitoneOn ⟨hx0_nn, hx0_le.trans (by linarith)⟩
            ⟨hx0_nn.trans hu.1.le, hu.2.le.trans (by linarith)⟩ hu.1.le
        linarith
    have h1 : g (Real.pi / 2) ≤ g x := hanti ⟨hge, hx1⟩ ⟨hx0_le, le_rfl⟩ hx1
    dsimp [g] at h1
    have hval : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
    rw [Real.sin_pi_div_two, hval, sub_self] at h1
    linarith

lemma four_mul_abs_le_norm_e1_sub_one {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    4 * |β| ≤ ‖e1 β - 1‖ := by
  rw [norm_e1_sub_one_eq]
  have hsin_abs : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
    rcases le_or_gt 0 β with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg h])
    · rw [abs_of_neg h]
      have h1 : Real.pi * (-β) = -(Real.pi * β) := by ring
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(Real.pi * β))
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_of_neg h])
      rw [Real.sin_neg] at hpos
      rw [h1, Real.sin_neg, abs_of_nonpos (by linarith)]
  rw [hsin_abs]
  have hj := jordan_sin_lower (x := Real.pi * |β|) (by positivity)
    (by nlinarith [Real.pi_pos])
  have hsimp : (2 / Real.pi) * (Real.pi * |β|) = 2 * |β| := by
    field_simp [Real.pi_pos.ne']
  linarith

lemma norm_dirichletSum_le {L : ℕ} {β : ℝ} (hβ0 : β ≠ 0) (hβ1 : |β| ≤ 1 / 2) :
    ‖dirichletSum L β‖ ≤ 1 / (2 * |β|) := by
  have htel : (e1 β - 1) * dirichletSum L β =
      e1 (β * (((L : ℤ) + 1 : ℤ) : ℝ)) - e1 (β * ((-(L : ℤ) : ℤ) : ℝ)) := by
    unfold dirichletSum
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ u ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e1 β * e1 (β * (u : ℝ)) =
        ∑ u ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1), e1 (β * (u : ℝ)) := by
      refine Finset.sum_bij (fun u _ => u + 1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro u1 _ u2 _ h; omega
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        exact ⟨v - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u _
        rw [← e1_add]; congr 1; push_cast; ring
    rw [hshift]
    have hI1 : Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1) =
        insert ((L : ℤ) + 1) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (-(L : ℤ)) (L : ℤ) =
        insert (-(L : ℤ)) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, hI2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hnorm_rhs : ‖(e1 β - 1) * dirichletSum L β‖ ≤ 2 := by
    rw [htel]
    calc ‖e1 (β * (((L : ℤ) + 1 : ℤ) : ℝ)) - e1 (β * ((-(L : ℤ) : ℤ) : ℝ))‖
        ≤ ‖e1 (β * (((L : ℤ) + 1 : ℤ) : ℝ))‖ + ‖e1 (β * ((-(L : ℤ) : ℤ) : ℝ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_e1, norm_e1]
      _ = 2 := by norm_num
  rw [norm_mul] at hnorm_rhs
  have hlow := four_mul_abs_le_norm_e1_sub_one hβ1
  have habs_pos : 0 < |β| := abs_pos.mpr hβ0
  have hmul : 4 * |β| * ‖dirichletSum L β‖ ≤ 2 := by
    nlinarith [norm_nonneg (dirichletSum L β)]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Section 3: Full 1D integral and tail estimate -/

lemma singularIntegral1D_half_eq_card (L : ℕ) (r : ℤ) :
    singularIntegral1D L r (1 / 2) =
      ((((Finset.Icc (-(L : ℤ)) (L : ℤ)) ×ˢ
         ((Finset.Icc (-(L : ℤ)) (L : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ)))).filter
         (fun t => t.1 + t.2.1 + t.2.2 = r)).card : ℂ) := by
  set f : ℝ → ℂ := fun β => (dirichletSum L β) ^ 3 * e1 (-(β * (r : ℝ)))
  have hper : Function.Periodic f 1 := by
    intro β
    dsimp [f]
    have hdir : dirichletSum L (β + 1) = dirichletSum L β := by
      unfold dirichletSum
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [add_mul, one_mul, e1_add, e1_int, mul_one]
    have hr : e1 (-((β + 1) * (r : ℝ))) = e1 (-(β * (r : ℝ))) := by
      have : -((β + 1) * (r : ℝ)) = -(β * (r : ℝ)) + ((-r : ℤ) : ℝ) := by push_cast; ring
      rw [this, e1_add, e1_int, mul_one]
    rw [hdir, hr]
  have hf_cont : Continuous f := by
    dsimp [f]
    refine ((continuous_dirichletSum L).pow 3).mul ?_
    have : (fun β : ℝ => e1 (-(β * (r : ℝ)))) = fun β : ℝ => e1 (β * (-(r : ℝ))) := by
      ext β; congr 1; ring
    rw [this]; exact continuous_e1_mul_const _
  have hshift : singularIntegral1D L r (1 / 2) = ∫ β in (0 : ℝ)..1, f β := by
    unfold singularIntegral1D
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    have h3 : (0 : ℝ) + 1 = 1 := by norm_num
    rw [h2, h3] at h1
    exact h1
  rw [hshift]
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hexpand : ∀ β : ℝ, f β =
      ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I, e1 (β * ((u + v + w - r : ℤ) : ℝ)) := by
    intro β
    dsimp [f]
    unfold dirichletSum
    have hmul3 : ∀ a b c d : ℂ, a * (b * c) * d = ((a * b) * c) * d := fun _ _ _ _ => by ring
    rw [pow_three, hmul3]
    change (∑ u ∈ I, e1 (β * (u : ℝ))) * (∑ v ∈ I, e1 (β * (v : ℝ))) *
      (∑ w ∈ I, e1 (β * (w : ℝ))) * e1 (-(β * (r : ℝ))) = _
    calc (∑ u ∈ I, e1 (β * (u : ℝ))) * (∑ v ∈ I, e1 (β * (v : ℝ))) *
          (∑ w ∈ I, e1 (β * (w : ℝ))) * e1 (-(β * (r : ℝ)))
        = ∑ u ∈ I, e1 (β * (u : ℝ)) * (∑ v ∈ I, e1 (β * (v : ℝ))) *
          (∑ w ∈ I, e1 (β * (w : ℝ))) * e1 (-(β * (r : ℝ))) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ u ∈ I, ∑ v ∈ I, e1 (β * (u : ℝ)) * e1 (β * (v : ℝ)) *
          (∑ w ∈ I, e1 (β * (w : ℝ))) * e1 (-(β * (r : ℝ))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum (a := e1 (β * (u : ℝ))), Finset.sum_mul, Finset.sum_mul]
      _ = ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I,
          e1 (β * (u : ℝ)) * e1 (β * (v : ℝ)) * e1 (β * (w : ℝ)) * e1 (-(β * (r : ℝ))) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum (a := e1 (β * (u : ℝ)) * e1 (β * (v : ℝ))), Finset.sum_mul]
      _ = ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I, e1 (β * ((u + v + w - r : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun w _ => ?_
            rw [← e1_add, ← e1_add, ← e1_add]
            congr 1; push_cast; ring
  simp_rw [hexpand]
  rw [integral_finset_sum_01]
  · have hstep :
        ∑ u ∈ I, ∫ β in (0 : ℝ)..1, ∑ v ∈ I, ∑ w ∈ I, e1 (β * ((u + v + w - r : ℤ) : ℝ)) =
        ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I, if u + v + w = r then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_finset_sum_01]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [integral_finset_sum_01]
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [integral_e1_int]; simp [sub_eq_zero]
        · intro w _; exact (continuous_e1_mul_const _).intervalIntegrable 0 1
      · intro v _
        exact intervalIntegrable_finset_sum_01 I _ fun w _ =>
          (continuous_e1_mul_const _).intervalIntegrable 0 1
    have hcard_eq :
        ∑ u ∈ I, ∑ v ∈ I, ∑ w ∈ I, (if u + v + w = r then (1 : ℂ) else 0) =
        ∑ t ∈ I ×ˢ (I ×ˢ I), if t.1 + t.2.1 + t.2.2 = r then (1 : ℂ) else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_product]
    rw [hstep, hcard_eq, Finset.sum_boole]
  · intro u _
    exact intervalIntegrable_finset_sum_01 I _ fun v _ =>
      intervalIntegrable_finset_sum_01 I _ fun w _ =>
        (continuous_e1_mul_const _).intervalIntegrable 0 1

lemma singularIntegral1D_half_lower {L : ℕ} {r : ℤ} (hL : 4 ≤ L) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    (L : ℝ) ^ 2 / 4 ≤ (singularIntegral1D L r (1 / 2)).re := by
  rw [singularIntegral1D_half_eq_card]
  simp only [Complex.natCast_re]
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set H : ℤ := ((L / 2 : ℕ) : ℤ)
  set A := (Finset.Icc (0 : ℤ) H) ×ˢ (Finset.Icc (-H) (0 : ℤ))
  have hH_le : 2 * H ≤ (L : ℤ) := by dsimp [H]; omega
  have hH_ge : (L : ℤ) ≤ 2 * H + 1 := by dsimp [H]; omega
  have hcard_le : A.card ≤ ((I ×ˢ (I ×ˢ I)).filter (fun t => t.1 + t.2.1 + t.2.2 = r)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p.1, (p.2, r - p.1 - p.2))) ?_ ?_
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      have hp1 := Finset.mem_Icc.mp hp'.1
      have hp2 := Finset.mem_Icc.mp hp'.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, by omega⟩
    · intro p1 _ p2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  have hA_card : A.card = (L / 2 + 1) ^ 2 := by
    simp only [A, Finset.card_product, Int.card_Icc, sq]
    have h1 : (H + 1 - 0).toNat = L / 2 + 1 := by dsimp [H]; omega
    have h2 : (0 + 1 - -H).toNat = L / 2 + 1 := by dsimp [H]; omega
    rw [h1, h2]
  have hL_le : (L : ℝ) / 2 ≤ ((L / 2 + 1 : ℕ) : ℝ) := by
    have : (L : ℝ) ≤ 2 * ((L / 2 + 1 : ℕ) : ℝ) := by
      have : L ≤ 2 * (L / 2 + 1) := by omega
      exact_mod_cast this
    linarith
  have hcast : ((A.card : ℕ) : ℝ) ≤
      ((((I ×ˢ (I ×ˢ I)).filter (fun t => t.1 + t.2.1 + t.2.2 = r)).card : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hsq : (L : ℝ) ^ 2 / 4 ≤ ((A.card : ℕ) : ℝ) := by
    rw [hA_card, Nat.cast_pow]
    have hLnn : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    nlinarith
  exact hsq.trans hcast

lemma singularIntegral1D_tail_bound {L : ℕ} {r : ℤ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ‖singularIntegral1D L r (1 / 2) - singularIntegral1D L r δ‖ ≤ 1 / (8 * δ ^ 2) := by
  set f : ℝ → ℂ := fun β => (dirichletSum L β) ^ 3 * e1 (-(β * (r : ℝ)))
  have hf_cont : Continuous f := by
    dsimp [f]
    refine ((continuous_dirichletSum L).pow 3).mul ?_
    have : (fun β : ℝ => e1 (-(β * (r : ℝ)))) = fun β : ℝ => e1 (β * (-(r : ℝ))) := by
      ext β; congr 1; ring
    rw [this]; exact continuous_e1_mul_const _
  have hsplit : singularIntegral1D L r (1 / 2) - singularIntegral1D L r δ =
      (∫ β in (-(1 / 2 : ℝ))..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β) := by
    change (∫ β in (-(1 / 2 : ℝ))..(1 / 2), f β) - (∫ β in (-δ)..δ, f β) =
      (∫ β in (-(1 / 2 : ℝ))..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (-δ))
      (hf_cont.intervalIntegrable (μ := volume) (-δ) δ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (1 / 2))
    linear_combination -h1 - h2
  rw [hsplit]
  have hpos_int : ‖∫ β in δ..(1 / 2 : ℝ), f β‖ ≤ 1 / (16 * δ ^ 2) := by
    have hbound : ∀ β ∈ Set.Ioc δ (1 / 2 : ℝ), ‖f β‖ ≤ 1 / (8 * β ^ 3) := by
      intro β hβ
      have hβ_pos : 0 < β := lt_trans hδ0 hβ.1
      have hβ_abs : |β| = β := abs_of_pos hβ_pos
      have hd := norm_dirichletSum_le (L := L) hβ_pos.ne' (by rw [hβ_abs]; exact hβ.2)
      rw [hβ_abs] at hd
      dsimp [f]
      rw [norm_mul, norm_pow, norm_e1, mul_one]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hd 3
      calc ‖dirichletSum L β‖ ^ 3 ≤ (1 / (2 * β)) ^ 3 := h3
        _ = 1 / (8 * β ^ 3) := by ring
    have hg_cont : ContinuousOn (fun β : ℝ => 1 / (8 * β ^ 3)) (Set.uIcc δ (1 / 2 : ℝ)) := by
      intro β hβ
      rw [Set.uIcc_of_le hδ1] at hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le hδ0 hβ.1
      exact ContinuousAt.continuousWithinAt (by
        refine continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3)) ?_
        exact mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 3 hβ_pos.ne'))
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hδ1
      (Filter.Eventually.of_forall hbound) (hg_cont.intervalIntegrable (μ := volume))
    have hderiv : ∀ β ∈ Set.uIcc δ (1 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => -(1 : ℝ) / (16 * u ^ 2)) (1 / (8 * β ^ 3)) β := by
      intro β hβ
      rw [Set.uIcc_of_le hδ1] at hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le hδ0 hβ.1
      have h1 : HasDerivAt (fun u : ℝ => 16 * u ^ 2) (32 * β) β := by
        convert (hasDerivAt_pow 2 β).const_mul (16 : ℝ) using 1; ring
      have h2 := (hasDerivAt_const β (-(1 : ℝ))).div h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ_pos.ne'))
      convert h2 using 1
      field_simp [hβ_pos.ne']
      ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    rw [heval] at hle
    have hneg_nonpos : -(1 : ℝ) / (16 * (1 / 2 : ℝ) ^ 2) ≤ 0 := by norm_num
    have hneg_simp : -(-(1 : ℝ) / (16 * δ ^ 2)) = 1 / (16 * δ ^ 2) := by ring
    linarith
  have hneg_int : ‖∫ β in (-(1 / 2 : ℝ))..(-δ), f β‖ ≤ 1 / (16 * δ ^ 2) := by
    have hcomp : ∫ β in (-(1 / 2 : ℝ))..(-δ), f β = ∫ β in δ..(1 / 2 : ℝ), f (-β) := by
      have := intervalIntegral.integral_comp_neg f (a := δ) (b := 1 / 2)
      simpa using this.symm
    rw [hcomp]
    have hnorm_eq : ∀ β : ℝ, ‖f (-β)‖ = ‖f β‖ := by
      intro β
      have hstar : f (-β) = star (f β) := by
        dsimp [f]
        rw [map_mul, map_pow, ← Complex.star_def, star_dirichletSum,
          dirichletSum_neg, ← e1_neg]
        congr 2; ring
      rw [hstar, norm_star]
    have hbound : ∀ β ∈ Set.Ioc δ (1 / 2 : ℝ), ‖f (-β)‖ ≤ 1 / (8 * β ^ 3) := by
      intro β hβ
      rw [hnorm_eq]
      have hβ_pos : 0 < β := lt_trans hδ0 hβ.1
      have hβ_abs : |β| = β := abs_of_pos hβ_pos
      have hd := norm_dirichletSum_le (L := L) hβ_pos.ne' (by rw [hβ_abs]; exact hβ.2)
      rw [hβ_abs] at hd
      dsimp [f]
      rw [norm_mul, norm_pow, norm_e1, mul_one]
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hd 3
      calc ‖dirichletSum L β‖ ^ 3 ≤ (1 / (2 * β)) ^ 3 := h3
        _ = 1 / (8 * β ^ 3) := by ring
    have hg_cont : ContinuousOn (fun β : ℝ => 1 / (8 * β ^ 3)) (Set.uIcc δ (1 / 2 : ℝ)) := by
      intro β hβ
      rw [Set.uIcc_of_le hδ1] at hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le hδ0 hβ.1
      exact ContinuousAt.continuousWithinAt (by
        refine continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3)) ?_
        exact mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 3 hβ_pos.ne'))
    have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hδ1
      (Filter.Eventually.of_forall hbound) (hg_cont.intervalIntegrable (μ := volume))
    have hderiv : ∀ β ∈ Set.uIcc δ (1 / 2 : ℝ),
        HasDerivAt (fun u : ℝ => -(1 : ℝ) / (16 * u ^ 2)) (1 / (8 * β ^ 3)) β := by
      intro β hβ
      rw [Set.uIcc_of_le hδ1] at hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le hδ0 hβ.1
      have h1 : HasDerivAt (fun u : ℝ => 16 * u ^ 2) (32 * β) β := by
        convert (hasDerivAt_pow 2 β).const_mul (16 : ℝ) using 1; ring
      have h2 := (hasDerivAt_const β (-(1 : ℝ))).div h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ_pos.ne'))
      convert h2 using 1
      field_simp [hβ_pos.ne']
      ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    rw [heval] at hle
    have hneg_nonpos : -(1 : ℝ) / (16 * (1 / 2 : ℝ) ^ 2) ≤ 0 := by norm_num
    have hneg_simp : -(-(1 : ℝ) / (16 * δ ^ 2)) = 1 / (16 * δ ^ 2) := by ring
    linarith
  calc ‖(∫ β in (-(1 / 2 : ℝ))..(-δ), f β) + (∫ β in δ..(1 / 2 : ℝ), f β)‖
      ≤ ‖∫ β in (-(1 / 2 : ℝ))..(-δ), f β‖ + ‖∫ β in δ..(1 / 2 : ℝ), f β‖ := norm_add_le _ _
    _ ≤ 1 / (16 * δ ^ 2) + 1 / (16 * δ ^ 2) := add_le_add hneg_int hpos_int
    _ = 1 / (8 * δ ^ 2) := by ring

lemma singularIntegral1D_lower {L : ℕ} {r : ℤ} {δ : ℝ} (hL : 4 ≤ L) (hr0 : 0 ≤ r) (hr2 : r ≤ 2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (L : ℝ) ^ 2 / 4 - 1 / (8 * δ ^ 2) ≤ (singularIntegral1D L r δ).re := by
  have hhalf := singularIntegral1D_half_lower hL hr0 hr2
  have htail := singularIntegral1D_tail_bound (L := L) (r := r) hδ0 hδ1
  have hre_diff : |(singularIntegral1D L r (1 / 2)).re - (singularIntegral1D L r δ).re| ≤
      ‖singularIntegral1D L r (1 / 2) - singularIntegral1D L r δ‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (singularIntegral1D L r (1 / 2) - singularIntegral1D L r δ)
  have h1 := (abs_le.mp (hre_diff.trans htail)).2
  linarith

/-! ### Section 4: 2D singular integral main theorem -/

theorem singularIntegral2D_lower_bound {z : QGold} {δ : ℝ}
    (hN : 40000 ≤ qnorm z) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hδ_large : 1 / (8 * δ ^ 2) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8) :
    (qnorm z : ℝ) ^ 2 / (64 * (80 : ℝ) ^ 4) ≤ (singularIntegral2D z δ).re ∧
    (singularIntegral2D z δ).im = 0 := by
  have hM200 : (200 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) := by
    have : Real.sqrt (40000 : ℝ) ≤ Real.sqrt (qnorm z : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hN)
    rwa [show (40000 : ℝ) = 200 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hL_ge : Real.sqrt (qnorm z : ℝ) / 80 ≤ (boxHalfWidth z : ℝ) := by
    unfold boxHalfWidth
    have hlt := Nat.lt_floor_add_one (Real.sqrt (qnorm z : ℝ) / 40)
    linarith
  have hL4 : 4 ≤ boxHalfWidth z := by
    unfold boxHalfWidth
    exact Nat.le_floor (by linarith)
  have hr1_0 : 0 ≤ z.re % 3 := Int.emod_nonneg z.re (by decide)
  have hr1_2 : z.re % 3 ≤ 2 := by
    have := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 3); omega
  have hr2_0 : 0 ≤ z.im % 3 := Int.emod_nonneg z.im (by decide)
  have hr2_2 : z.im % 3 ≤ 2 := by
    have := Int.emod_lt_of_pos z.im (by decide : (0 : ℤ) < 3); omega
  have h1 := singularIntegral1D_lower hL4 hr1_0 hr1_2 hδ0 hδ1
  have h2 := singularIntegral1D_lower hL4 hr2_0 hr2_2 hδ0 hδ1
  have him1 := singularIntegral1D_im_eq_zero (boxHalfWidth z) (z.re % 3) δ
  have him2 := singularIntegral1D_im_eq_zero (boxHalfWidth z) (z.im % 3) δ
  rw [singularIntegral2D_eq_mul]
  constructor
  · rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
    have h1' : (boxHalfWidth z : ℝ) ^ 2 / 8 ≤ (singularIntegral1D (boxHalfWidth z) (z.re % 3) δ).re := by
      linarith
    have h2' : (boxHalfWidth z : ℝ) ^ 2 / 8 ≤ (singularIntegral1D (boxHalfWidth z) (z.im % 3) δ).re := by
      linarith
    have hL2 : (qnorm z : ℝ) / (80 : ℝ) ^ 2 ≤ (boxHalfWidth z : ℝ) ^ 2 := by
      have hsq : (Real.sqrt (qnorm z : ℝ) / 80) ^ 2 ≤ (boxHalfWidth z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hL_ge 2
      rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hprod : ((boxHalfWidth z : ℝ) ^ 2 / 8) * ((boxHalfWidth z : ℝ) ^ 2 / 8) ≤
        (singularIntegral1D (boxHalfWidth z) (z.re % 3) δ).re *
        (singularIntegral1D (boxHalfWidth z) (z.im % 3) δ).re :=
      mul_le_mul h1' h2' (by positivity) (by linarith [show (0 : ℝ) ≤ (boxHalfWidth z : ℝ) ^ 2 / 8 by positivity])
    have hL4_pow : (qnorm z : ℝ) ^ 2 / (64 * (80 : ℝ) ^ 4) ≤
        ((boxHalfWidth z : ℝ) ^ 2 / 8) * ((boxHalfWidth z : ℝ) ^ 2 / 8) := by
      have hmul := mul_le_mul hL2 hL2 (by positivity) (by positivity)
      nlinarith
    exact hL4_pow.trans hprod
  · rw [Complex.mul_im, him1, him2]; ring

end QGold2Mitsui
