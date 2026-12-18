import Conjectures.TriangleLogSaving.SM12.Defs
noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate
namespace Mesh12
private def gd (j : ℤ) : ℝ := 1 / (1 + |(j : ℝ)|)^2

private lemma gd_summable : Summable gd := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have hx := (summable_nat_add_iff 1).mpr hs
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa [gd, add_comm] using hx
  · simpa [gd, add_comm] using hx

private def gD : ℝ := 1 + ∑' j : ℤ, gd j

private lemma gd_nonneg (j : ℤ) : 0 ≤ gd j := by
  unfold gd
  positivity

private lemma gD_pos : 0 < gD := by
  have hp : 0 ≤ ∑' j : ℤ, gd j := tsum_nonneg gd_nonneg
  unfold gD
  linarith

private lemma gd_sum (n j : ℕ) : ∑ i ∈ Finset.range n, gd ((j : ℤ) - (i : ℤ)) ≤ gD := by
  let a : ℕ → ℤ := fun i => (j : ℤ) - (i : ℤ)
  have hi : Function.Injective a := by
    intro k l hk
    dsimp [a] at hk
    omega
  calc
    _ = ∑ d ∈ (Finset.range n).image a, gd d := (Finset.sum_image hi.injOn).symm
    _ ≤ ∑' d : ℤ, gd d := gd_summable.sum_le_tsum _ (fun i _ => gd_nonneg i)
    _ ≤ gD := by unfold gD; linarith

private def gset (r t : ℝ) := Finset.range (⌊t/(2*r)⌋₊ + 1)

private lemma gset_pos (r t : ℝ) : 0 < ((gset r t).card : ℝ) := by
  simp [gset]
  positivity

private lemma gset_size (r t : ℝ) (hr : 0 < r) :
    t ≤ 2*r*((gset r t).card : ℝ) := by
  have h := (div_lt_iff₀ (by positivity : 0 < 2*r)).mp (Nat.lt_floor_add_one (t/(2*r)))
  simp only [gset, Finset.card_range, Nat.cast_add, Nat.cast_one]
  linarith

private lemma gset_freq (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t)
    (i : ℕ) (hi : i ∈ gset r t) : |(i:ℝ)/t| * r ≤ 1/2 := by
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (i:ℝ) ≤ t/(2*r) := le_trans (Nat.cast_le.mpr hi') (Nat.floor_le (by positivity))
  rcases ht.eq_or_lt with h | h
  · subst t
    norm_num
  rw [abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)/t), div_mul_eq_mul_div, div_le_iff₀ h]
  linarith [(le_div_iff₀ (by positivity : 0 < 2*r)).mp h1]

private lemma gset_diff (r t : ℝ) (ht : 0 ≤ t)
    (i j : ℕ) (hi : i ∈ gset r t) (hj : j ∈ gset r t) :
    1 / (1+t*|(i:ℝ)/t-(j:ℝ)/t|)^2 = gd ((i:ℤ)-(j:ℤ)) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [gset] at hi hj
    subst i
    subst j
    norm_num [gd]
  unfold gd
  rw [← sub_div, abs_div, abs_of_pos h, mul_div_cancel₀ _ h.ne']
  simp


private def ggrid (r y : ℝ) : Finset (ℕ × ℕ) := gset r 1 ×ˢ gset r |y|

private def gexp (u v : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((u*z.re + v*z.im : ℝ) : ℂ))

private def gphase (y : ℝ) (i : ℕ × ℕ) (z : ℂ) :=
  gexp (i.1 : ℝ) ((i.2:ℝ)/|y|) z

private def gkernel (r y : ℝ) (z : ℂ) : ℝ :=
  ‖∑ i ∈ ggrid r y, gphase y i z‖^2

private lemma gphase_mul (y : ℝ) (i j : ℕ × ℕ) (z : ℂ) :
    gphase y i z * conj (gphase y j z) =
      gexp ((i.1:ℝ)-j.1) ((i.2:ℝ)/|y|-(j.2:ℝ)/|y|) z := by
  unfold gphase gexp
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

private lemma gphase_lower (r y : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ ≤ r)
    (i : ℕ × ℕ) (hi : i ∈ ggrid r y) : 1/2 ≤ (gphase y i z).re := by
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hi
  have hu' : |(i.1:ℝ)| * r ≤ 1/2 := by
    simpa using gset_freq r 1 hr (by norm_num) i.1 hu
  have hv' := gset_freq r |y| hr (abs_nonneg y) i.2 hv
  have ht : |(i.1:ℝ)*z.re + (i.2:ℝ)/|y| * z.im| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm z).trans hz)
      (abs_nonneg (i.1:ℝ))).trans hu'
    have h2 := (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz)
      (abs_nonneg ((i.2:ℝ)/|y|))).trans hv'
    linarith
  unfold gphase gexp
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  nlinarith [sq_le_sq.mpr (ht.trans (le_abs_self (1:ℝ)))]

private lemma gkernel_lower (r y : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ((ggrid r y).card:ℝ)^2 / 4 ≤ gkernel r y z := by
  have h1 : ((ggrid r y).card:ℝ) / 2 ≤ ‖∑ i ∈ ggrid r y, gphase y i z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    have h := Finset.sum_le_sum (s := ggrid r y) (gphase_lower r y hr z hz)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using h
  unfold gkernel
  nlinarith [pow_le_pow_left₀ (by positivity) h1 2]

private lemma gkernel_eq (r y : ℝ) (z : ℂ) :
    gkernel r y z =
      ∑ i ∈ ggrid r y, ∑ j ∈ ggrid r y,
          (gexp ((i.1:ℝ)-j.1) ((i.2:ℝ)/|y|-(j.2:ℝ)/|y|) z).re := by
  have hx := congrArg Complex.re (Complex.mul_conj (∑ i ∈ ggrid r y, gphase y i z))
  rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq, map_sum, Finset.sum_mul_sum] at hx
  unfold gkernel
  rw [← hx]
  simp only [Complex.re_sum, gphase_mul]

private lemma gd2_sum (r y : ℝ) (i : ℕ × ℕ) :
    ∑ j ∈ ggrid r y, gd ((i.1:ℤ) - j.1) * gd ((i.2:ℤ) - j.2) ≤ gD^2 := by
  unfold ggrid
  rw [Finset.sum_product, pow_two]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (gd_sum _ i.1) (gd_sum _ i.2)
    (Finset.sum_nonneg fun j _ => gd_nonneg _) gD_pos.le

variable {ι : Type} [Fintype ι]

private lemma gexp_int {F : (ι → ℝ) → ℂ} (hf : Continuous F)
    (u v : ℝ) :
    IntegrableOn (fun x => gexp u v (F x)) (cube ι) := by
  have h : Continuous (fun x => gexp u v (F x)) := by unfold gexp; fun_prop
  exact h.continuousOn.integrableOn_compact (by unfold cube; exact isCompact_Icc)

private lemma gkernel_int {F : (ι → ℝ) → ℂ} (hf : Continuous F)
    (r y : ℝ) :
    IntegrableOn (fun x => gkernel r y (F x)) (cube ι) := by
  have h : Continuous (fun x => gkernel r y (F x)) := by
    unfold gkernel gphase gexp
    fun_prop
  exact h.continuousOn.integrableOn_compact (by unfold cube; exact isCompact_Icc)

private lemma g_top {F : (ι → ℝ) → ℂ} (hf : Continuous F)
    (r y C : ℝ) (hC : 0 < C)
    (he : ∀ u v : ℝ, ‖∫ x in cube ι, gexp u v (F x)‖ ≤
      C / ((1+|u|)^2 * (1+|y| * |v|)^2)) :
    (∫ x in cube ι, gkernel r y (F x)) ≤ (ggrid r y).card * (C * gD^2) := by
  let D := ggrid r y
  let e (i j : ℕ × ℕ) (x : ι → ℝ) :=
    gexp ((i.1:ℝ)-j.1) ((i.2:ℝ)/|y|-(j.2:ℝ)/|y|) (F x)
  have h0 (i j : ℕ × ℕ) : Integrable (e i j) (volume.restrict (cube ι)) :=
    gexp_int hf _ _
  have h1 (i : ℕ × ℕ) : Integrable (fun x => ∑ j ∈ D, (e i j x).re)
      (volume.restrict (cube ι)) := by
    exact integrable_finsetSum _ (fun j _ => (h0 i j).re)
  simp_rw [gkernel_eq]
  change (∫ x in cube ι, ∑ i ∈ D, ∑ j ∈ D, (e i j x).re) ≤ (D.card:ℝ) * (C*gD^2)
  rw [integral_finsetSum _ (fun i _ => h1 i)]
  calc
    _ ≤ ∑ _i ∈ D, C * gD^2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [integral_finsetSum D (f := fun j x => (e i j x).re) (fun j _ => (h0 i j).re)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (gd2_sum r y i) hC.le)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have h2 := integral_re (h0 i j)
      change (∫ x in cube ι, (e i j x).re) = (∫ x in cube ι, e i j x).re at h2
      rw [h2]
      refine le_trans (Complex.re_le_norm _) (le_trans (he _ _) ?_)
      have h3 := gset_diff r |y| (abs_nonneg y) i.2 j.2
        (Finset.mem_product.mp hi).2 (Finset.mem_product.mp hj).2
      rw [← h3]
      unfold gd
      push_cast
      exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv, one_mul])
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma g_bottom {F : (ι → ℝ) → ℂ} (hf : Continuous F) (r y : ℝ) (hr:0<r) :
    volume.real {x : ι → ℝ | x∈cube ι ∧ ‖F x‖ ≤ r} * (((ggrid r y).card:ℝ)^2/4)
    ≤ (∫ x in cube ι, gkernel r y (F x)) := by
  let E : Set (ι → ℝ) := {x | x ∈ cube ι ∧ ‖F x‖ ≤ r}
  have hsub : E ⊆ cube ι := fun _ hx => hx.1
  have hK : IsCompact E := (show IsCompact (cube ι) from isCompact_Icc).of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le hf.norm continuous_const)) hsub
  have hE : MeasurableSet E := hK.isClosed.measurableSet
  have hi := gkernel_int hf r y
  calc
    _ = (∫ _x in E, ((ggrid r y).card:ℝ)^2/4) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ (∫ x in E, gkernel r y (F x)) := setIntegral_mono_on
      (integrableOn_const hK.measure_lt_top.ne) (hi.mono_set hsub) hE
      (fun x hx => gkernel_lower r y hr _ hx.2)
    _ ≤ _ := setIntegral_mono_set hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall fun _ hx => hsub hx)

private lemma g_counts (r y d K : ℝ) (hr : 0 < r) (hd : 0 ≤ d) (hk : 0 < K)
    (hg : d * (((ggrid r y).card : ℝ)^2 / 4) ≤ (ggrid r y).card * K) :
    d ≤ 16*K*r ∧ |y| * d ≤ 16*K*r^2 := by
  let P := ((gset r 1).card : ℝ)
  let Q := ((gset r |y|).card : ℝ)
  have hP : 0 < P := gset_pos _ _
  have hQ : 1 ≤ Q := by simp [Q, gset]
  have hG : ((ggrid r y).card:ℝ) = P*Q := by simp [ggrid, P, Q]
  rw [hG] at hg
  have hD : d * (P*Q) ≤ 4*K := by
    apply le_of_mul_le_mul_right _ (mul_pos hP (zero_lt_one.trans_le hQ))
    nlinarith only [hg]
  have h1 : 1 ≤ 2*r*P := gset_size _ _ hr
  have h2 : |y| ≤ 2*r*Q := gset_size _ _ hr
  constructor
  · have hl := mul_le_mul h1 hQ zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_left hl hd
    nlinarith only [h3, mul_le_mul_of_nonneg_right hD hr.le, mul_pos hk hr]
  · have hl := mul_le_mul h1 h2 (abs_nonneg y) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right hl hd
    nlinarith only [h3, mul_le_mul_of_nonneg_right hD (sq_nonneg r)]

theorem ellipse_small [DecidableEq ι] {c : ℝ} (_hc : 0 < c)
    (he : ∃ C : ℝ, 0 < C ∧ ∀ (y : ℝ) (F : (ι → ℝ) → ℂ), Ellipses c y F →
      ∀ u v : ℝ, ‖∫ x in cube ι, Complex.exp (Complex.I * ((u * (F x).re + v * (F x).im : ℝ) : ℂ))‖ ≤
        C / ((1+|u|)^2 * (1+|y| * |v|)^2))
    {D : Set ℂ} {Y : (ι → ℝ) → ℂ → ℂ}
    (hY : ∀ z ∈ D, Ellipses c z.im (fun x => Y x z)) : Small D Y := by
  obtain ⟨C,hC,hbound⟩ := he
  have hK : 0 < C*gD^2 := mul_pos hC (pow_pos gD_pos 2)
  refine ⟨16*(C*gD^2), by positivity, ?_⟩
  intro z hz r hr _
  have hf : Continuous (fun x => Y x z) := by
    obtain ⟨e,A,B,φ,G,hg,_,_,hF⟩ := hY z hz
    rw [funext hF]
    fun_prop
  exact g_counts r z.im _ _ hr measureReal_nonneg hK
    ((g_bottom hf r z.im hr).trans (g_top hf r z.im C hC (hbound z.im _ (hY z hz))))

end Mesh12
