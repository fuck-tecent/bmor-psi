import Mathlib

namespace WeightedMoment84
open Set MeasureTheory FourierTransform
open scoped FourierTransform
noncomputable section

def profile (n η : ℝ) (b : ℝ → ℂ) (x : ℝ) : ℂ :=
  b (Real.log (n*x)) * (((n*x)^η*Real.exp (-84*x) : ℝ) : ℂ)

def moment (n η : ℝ) (b : ℝ → ℂ) (j : ℕ) (θ : ℝ) : ℂ :=
  ((n^η : ℝ) : ℂ) * ∫ u in Ioi (0:ℝ),
    let x := Real.exp u / n
    b u * ((x^(1+η+(j:ℝ)) : ℝ) : ℂ) *
      Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(x:ℂ))

def coeff (n : ℝ) (f : ℝ → ℂ) (j : ℕ) :=
  (Ioi (1/n)).indicator (fun x : ℝ => (x:ℂ)^j*f x)

private lemma poly_exp {p a c : ℝ} (hp : 0≤p) (ha : 0≤a) (hc : 0<c) :
    IntegrableOn (fun x : ℝ => x^p*Real.exp (-c*x)) (Ioi a) := by
  have h : IntegrableOn (fun x : ℝ => x^p*Real.exp (-c*x)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=p) (p:=1) (b:=c)
      (by linarith) (by norm_num) hc
  exact h.mono_set (Ioi_subset_Ioi ha)

theorem spaces {n η : ℝ} (hn : 0<n) (he : 0≤η) (b : ℝ → ℂ)
    (hm : Measurable b) {k : ℝ} (hb : ∀ u>0, ‖b u‖≤k) (j : ℕ) :
    Integrable (coeff n (profile n η b) j) ∧ MemLp (coeff n (profile n η b) j) 2 := by
  let f := fun x : ℝ => (x:ℂ)^j * profile n η b x
  have hfm : Measurable f := by unfold f profile; fun_prop
  have hf (x : ℝ) (hx : x ∈ Ioi (1/n)) :
      ‖f x‖ ≤ (k*n^η)*(x^((j:ℝ)+η)*Real.exp (-84*x)) := by
    have hxp : 0<x := (one_div_pos.mpr hn).trans hx
    have hl : 0<Real.log (n*x) := Real.log_pos (by
      simpa [mul_comm n x] using ((div_lt_iff₀ hn).mp hx : 1<x*n))
    have hh := hb _ hl
    simp only [f,profile,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hxp,abs_of_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hn hxp) _) (Real.exp_pos _)),
      Real.mul_rpow hn.le hxp.le,Real.rpow_add hxp,Real.rpow_natCast]
    have hk := (norm_nonneg _).trans hh
    simp only [abs_of_pos (Real.rpow_pos_of_pos hn η), abs_of_pos (Real.rpow_pos_of_pos hxp η), abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ x^j*(k*(n^η*x^η*Real.exp (-84*x))) := by gcongr
      _ = _ := by ring
  have hbase := poly_exp (p:=(j:ℝ)+η) (a:=1/n) (c:=84) (by positivity) (by positivity) (by norm_num)
  have h₁ : IntegrableOn f (Ioi (1/n)) := by
    apply (hbase.const_mul (k*n^η)).mono' hfm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx using hf x hx
  have h₂ : IntegrableOn (fun x => ‖f x‖^2) (Ioi (1/n)) := by
    apply ((poly_exp (p:=((j:ℝ)+η)*2) (a:=1/n) (c:=168) (by positivity)
      (by positivity) (by norm_num)).const_mul ((k*n^η)^2)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    have hxp := (one_div_pos.mpr hn).trans hx
    have h := pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2
    rw [mul_pow (k*n^η),mul_pow (x^((j:ℝ)+η)),← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-84*x) = -168*x by push_cast; ring,
      ← Real.rpow_mul_natCast hxp.le] at h
    simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖f x‖),mul_comm (2:ℝ)] using h
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).mpr h₁,
    (memLp_two_iff_integrable_sq_norm (hfm.indicator measurableSet_Ioi).aestronglyMeasurable).mpr ?_⟩
  convert! (integrable_indicator_iff measurableSet_Ioi).mpr h₂ using 1
  ext x
  by_cases hx : x ∈ Ioi (1/n) <;> simp only [coeff, Set.indicator_of_mem, Set.indicator_of_notMem, hx, f, norm_zero, zero_pow, Nat.ofNat_pos, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]

/- 换元部分沿用 cb71e952 的 ConcentratedZeroMomentCutoffTransform 中对指数映射的验证。 -/
theorem transform {n : ℝ} (hn : 0<n) (η : ℝ) (b : ℝ → ℂ) (j : ℕ) (θ : ℝ) :
    moment n η b j θ = 𝓕 (coeff n (profile n η b) j) (-θ) := by
  let X (u : ℝ) := Real.exp u/n
  have hx (u : ℝ) : 0<X u := div_pos (Real.exp_pos _) hn
  have himg : X '' (Ioi (0:ℝ)) = Ioi (1/n) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (div_lt_div_iff_of_pos_right hn).mpr (Real.one_lt_exp_iff.mpr hu)
    · intro hy
      have hny : 1<n*y := by simpa only [mul_comm y n] using ((div_lt_iff₀ hn).mp hy : (1:ℝ)<y*n)
      refine ⟨Real.log (n*y),Real.log_pos hny,?_⟩
      dsimp only [X]; rw [Real.exp_log (by linarith)]; field_simp
  have hder (u : ℝ) (_ : u ∈ Ioi 0) : HasDerivWithinAt X (X u) (Ioi 0) u :=
    ((Real.hasDerivAt_exp u).div_const n).hasDerivWithinAt
  have hinj : (Ioi (0:ℝ)).InjOn X := fun _ _ _ _ he =>
    Real.exp_injective ((div_left_inj' hn.ne').mp he)
  let g := fun x : ℝ => Complex.exp (((2*Real.pi*x*θ:ℝ):ℂ)*Complex.I) *
    ((x:ℂ)^j*profile n η b x)
  have hft : 𝓕 (coeff n (profile n η b) j) (-θ) = ∫ x in Ioi (1/n), g x := by
    rw [Real.fourier_real_eq_integral_exp_smul,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ Ioi (1/n) <;> simp [coeff,Set.indicator,h,g,smul_eq_mul]
  rw [hft,← himg,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj,
    moment,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have hnX : n*X u=Real.exp u := by dsimp [X];field_simp
  have hp : (X u)^(1+η+(j:ℝ)) = X u*(X u)^η*(X u)^j := by
    rw [Real.rpow_add (hx u),Real.rpow_add (hx u),Real.rpow_one,Real.rpow_natCast]
  have hphase : (-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(X u:ℂ) =
      (((2*Real.pi*X u*θ:ℝ):ℂ)*Complex.I) + (((-84*X u:ℝ):ℂ)) := by push_cast; ring
  change ((n^η:ℝ):ℂ)*(b u*(((X u)^(1+η+(j:ℝ)):ℝ):ℂ)*Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(X u:ℂ))) = |X u| • g (X u)
  rw [abs_of_pos (hx u),Complex.real_smul]
  simp only [g,profile,hnX,Real.log_exp,hp,hphase,Complex.exp_add,← Complex.ofReal_exp]
  rw [← hnX,Real.mul_rpow hn.le (hx u).le]
  push_cast
  ring
end
end WeightedMoment84
