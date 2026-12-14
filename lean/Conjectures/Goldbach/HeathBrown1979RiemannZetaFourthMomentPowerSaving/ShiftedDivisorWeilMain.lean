import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorMainTermCore
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace HeathBrown1979

open Real MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff FourierTransform

noncomputable section

def phaseCorr (h t x : ℝ) : ℂ :=
  Complex.exp (((t * (Real.log (1 + h / x) - h / x) : ℝ) : ℂ) * Complex.I)

theorem phaseCorr_absorb {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) (t : ℝ) (z : ℂ) :
    z * ((((x + h) / x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) =
      (z * phaseCorr h t x) * Complex.exp (((t * h / x : ℝ) : ℂ) * Complex.I) := by
  have hr : 0 < (x + h) / x := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, mul_assoc, phaseCorr, ← Complex.exp_add]
  congr 2
  rw [add_div, div_self hx.ne']
  push_cast
  ring

@[simp] theorem norm_phaseCorr (h t x : ℝ) : ‖phaseCorr h t x‖ = 1 := by
  simp [phaseCorr, Complex.norm_exp]

private lemma wmNormTwist {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) (t : ℝ) :
    ‖(((x + h) / x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  simpa [norm_mul, Complex.norm_exp] using congrArg norm (phaseCorr_absorb hh hx t 1)

/-- In the physical variable `x=m`, the modulus is `g*a*r`. Before changing
variables this is the progression of the complementary divisor modulo `max a r`. -/
def weilAPModulus (g a r : ℕ) : ℕ := g * a * r

def weilAPResidue (h g a r : ℕ) : ℤ :=
  if r ≤ a then (g : ℤ) * r * (-(h / g : ℕ) : ℤ) * Nat.gcdA r a
  else (g : ℤ) * a * (h / g : ℕ) * Nat.gcdA a r - h

def weilDivisorLimit (M : ℝ) (h g : ℕ) : ℕ :=
  ⌊2 * Real.sqrt (4 * M + h) / g⌋₊

def weilDivisorWeight (h g a r : ℕ) (x : ℝ) : ℝ :=
  w0 (Real.log (((g : ℝ) * r) ^ 2 / x)) *
    w0 (Real.log (((g : ℝ) * a) ^ 2 / (x + h)))

def weilAPKernel (W : ℝ → ℂ) (γ : ℝ) (h g a r : ℕ) (x : ℝ) : ℂ :=
  W x * Complex.exp (((γ / x : ℝ) : ℂ) * Complex.I) * weilDivisorWeight h g a r x

def weilAPFourierTerm (h g a r : ℕ) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) : ℂ :=
  eC ((k : ℝ) * (weilAPResidue h g a r : ℝ) / weilAPModulus g a r) *
    ∫ x in (M / 2)..(4 * M),
      weilAPKernel W γ h g a r x * eC (-((k : ℝ) * x / weilAPModulus g a r))

/-- Sum over primitive divisor pairs, including the factor four from the two
smooth hyperbola identities and the progression density. -/
def weilPrimitiveSum (h : ℕ) (M : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  4 * ∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
    ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a),
      (((weilAPModulus g a r : ℝ)⁻¹ : ℝ) : ℂ) * F g a r

/-- Nonzero first-Poisson modes, with the two orientations encoded by
`weilAPResidue`. In particular, the diagonal `r=a=1` occurs only once. -/
def doublePoissonNonzeroSum (h : ℕ) (M γ : ℝ) (W : ℝ → ℂ) : ℂ :=
  weilPrimitiveSum h M fun g a r =>
    ∑' k : ℤ, if k = 0 then 0 else weilAPFourierTerm h g a r M γ W k

def doublePoissonZeroSum (h : ℕ) (M γ : ℝ) (W : ℝ → ℂ) : ℂ :=
  weilPrimitiveSum h M fun g a r =>
    ∫ x in (M / 2)..(4 * M), weilAPKernel W γ h g a r x

private lemma wmLogBound {X e : ℝ} (hX : 1 ≤ X) (he : 0 < e) :
    1 + Real.log X ≤ (1 + 1 / e) * X ^ e := by
  have hr := Real.one_le_rpow hX he.le
  have hl := Real.log_le_rpow_div (zero_le_one.trans hX) he
  calc 1 + Real.log X ≤ X ^ e + X ^ e / e := add_le_add hr hl
    _ = _ := by ring

private def wmPolynomial (h : ℕ) (x : ℝ) : ℂ :=
  (estermannC2 h : ℂ) * (Real.log x) ^ 2 +
    (estermannC1 h : ℂ) * Real.log x + (estermannC0 h : ℂ)

private lemma wmPolynomialBound {D K L : ℝ} {h : ℕ} {x : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (hlog : |Real.log x| ≤ L)
    (hb : |estermannC2 h| ≤ K * D * L^2 ∧ |estermannC1 h| ≤ K * D * L^2 ∧
      |estermannC0 h| ≤ K * D * L^2) :
    ‖wmPolynomial h x‖ ≤ 3 * K * D * L^4 := by
  have hL0 := zero_le_one.trans hL
  have hL2 : L ≤ L^2 := by nlinarith
  unfold wmPolynomial
  calc ‖_‖ ≤ (‖(estermannC2 h : ℂ) * (Real.log x) ^ 2‖ +
        ‖(estermannC1 h : ℂ) * Real.log x‖) + ‖(estermannC0 h : ℂ)‖ :=
      (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ (K * D * L^2 * L^2 + K * D * L^2 * L^2) + K * D * L^2 * L^2 := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      apply add_le_add
      · exact add_le_add (mul_le_mul hb.1 (pow_le_pow_left₀ (abs_nonneg _) hlog 2)
            (by positivity) (by positivity))
          (mul_le_mul hb.2.1 (hlog.trans hL2) (abs_nonneg _) (by positivity))
      · exact hb.2.2.trans (le_mul_of_one_le_right (by positivity) (hL.trans hL2))
    _ = _ := by ring

/-- Original complex-power block minus the Estermann integral. -/
def weilShiftError (h : ℕ) (M t : ℝ) (W : ℝ → ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc 1 ⌊4 * M⌋₊,
    ((m.divisors.card * (m + h).divisors.card : ℕ) : ℂ) * W (m : ℝ) *
      ((((m : ℝ) + (h : ℝ)) / (m : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) -
  ∫ x in (M / 2)..(4 * M),
    W x * ((((x + (h : ℝ)) / x : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) * wmPolynomial h x

private theorem wmTrivial {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (M t A : ℝ) (W : ℝ → ℂ),
    1 ≤ h → 4 ≤ M → (h : ℝ) ≤ M → 0 ≤ A → (∀ x, ‖W x‖ ≤ A) →
    ‖weilShiftError h M t W‖ ≤ C * (A * M) * M ^ δ := by
  let e := δ/5
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨K,hK,hcoeff⟩ := abs_estermannC_le
  obtain ⟨D,hD,hdiv⟩ := divisor_card_le_rpow he
  let B := 1 + 1/e
  let S := D^2
  let P := 3 * K * D * B^4
  have hB : 0 < B := by dsimp [B]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨4 * (S + P) * (5:ℝ)^δ, by positivity, ?_⟩
  intro h M t A W hh hM hhM hA hW
  have hM0 : 0 < M := by linarith
  let X := 5*M
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  let L := 1 + Real.log X
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonneg hX]
  have hdd (n : ℕ) (hn : 1 ≤ n) (hnX : (n:ℝ) ≤ X) :
      (n.divisors.card : ℝ) ≤ D * X^e :=
    (hdiv n hn).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnX he.le) hD.le)
  have hcast : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hhX : (h:ℝ) ≤ X := by dsimp [X]; linarith
  have hpoly {x : ℝ} (hx : x ∈ Set.Icc (M/2) (4*M)) : ‖wmPolynomial h x‖ ≤ P * X^δ := by
    have hx1 : 1 ≤ x := by linarith [hx.1]
    have hxX : x ≤ X := by dsimp [X]; linarith [hx.2]
    have hlog : |Real.log x| ≤ L := by
      rw [abs_of_nonneg (Real.log_nonneg hx1)]
      dsimp [L]; linarith only [Real.log_le_log (zero_lt_one.trans_le hx1) hxX]
    have hc := hcoeff h hh
    have hc' : K * (h.divisors.card : ℝ) * (1 + Real.log (h:ℝ))^2 ≤ K * (D * X^e) * L^2 := by
      gcongr
      · exact hdd h hh hhX
      · dsimp [L]; linarith only [Real.log_le_log (zero_lt_one.trans_le hcast) hhX]
    have hbase := wmPolynomialBound hK.le (mul_nonneg hD.le (Real.rpow_nonneg hX0.le e))
      hL hlog ⟨hc.1.trans hc',hc.2.1.trans hc',hc.2.2.trans hc'⟩
    refine hbase.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hL) (wmLogBound hX he) 4) (by positivity)).trans_eq ?_)
    dsimp only [P,B]
    rw [show δ = e + e * (4:ℕ) by dsimp [e]; ring, Real.rpow_add hX0,
      Real.rpow_mul hX0.le, Real.rpow_natCast]
    ring
  have hs : ‖∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊,
      ((m.divisors.card * (m+h).divisors.card : ℕ) : ℂ) * W (m:ℝ) *
        ((((m:ℝ)+(h:ℝ))/(m:ℝ) : ℝ) : ℂ)^((t:ℂ)*Complex.I)‖ ≤ 4*M*(S*X^δ*A) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => S*X^δ*A) ?_).trans ?_)
    · intro m hm
      obtain ⟨hm1,hm2⟩ := Finset.mem_Icc.mp hm
      have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm1
      have hmM := (Nat.le_floor_iff (by positivity : 0 ≤ 4*M)).mp hm2
      have hd1 := hdd m hm1 (by dsimp [X]; linarith)
      have hd2 := hdd (m+h) (by omega) (by push_cast; dsimp [X]; linarith)
      rw [norm_mul,norm_mul,wmNormTwist (Nat.cast_nonneg _) hm0, mul_one]
      simp only [Nat.cast_mul, norm_mul, Complex.norm_natCast]
      apply mul_le_mul _ (hW _) (norm_nonneg _) (by positivity)
      refine (mul_le_mul hd1 hd2 (by positivity) (by positivity)).trans ?_
      calc D * X^e * (D * X^e) = S * X^(e+e) := by dsimp [S]; rw [Real.rpow_add hX0]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hX (by dsimp [e]; linarith)) hS.le
    · simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := M/2) (b := 4*M) (C := A*(P*X^δ)) (f := fun x =>
      W x * ((((x + (h:ℝ))/x : ℝ) : ℂ)^((t:ℂ)*Complex.I)) * wmPolynomial h x) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [norm_mul,norm_mul,wmNormTwist (Nat.cast_nonneg _) (by linarith [hx.1] : 0 < x),mul_one]
      exact mul_le_mul (hW _) (hpoly ⟨hx.1.le,hx.2⟩) (norm_nonneg _) hA)
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)] at hi
  unfold weilShiftError
  refine (norm_sub_le ..).trans ((add_le_add hs hi).trans ?_)
  dsimp only [X]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hM0.le]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA hP.le)
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 5) δ)) (Real.rpow_nonneg hM0.le δ)) hM0.le]

/-- Large twist, or a bounded dyadic scale: no cancellation is needed. -/
theorem perShiftOscWeil_regimeZero (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (M t A : ℝ) (W : ℝ → ℂ),
    1 ≤ h → 4 ≤ M → (h : ℝ) ≤ M ^ (1 / 3 : ℝ) → 4 ≤ t → 0 ≤ A →
    (∀ k : ℕ, k ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv k W x‖ ≤ A * M ^ (-(k : ℝ))) →
    (M ^ (1 / 4 : ℝ) ≤ t * (h : ℝ) / M ∨ M < 64) →
    ‖(∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card * (m+h).divisors.card : ℕ) : ℂ) *
      W (m:ℝ) * ((((m:ℝ)+(h:ℝ))/(m:ℝ) : ℝ) : ℂ)^((t:ℂ)*Complex.I)) -
      ∫ x in (M/2)..(4*M), W x * ((((x+(h:ℝ))/x : ℝ) : ℂ)^((t:ℂ)*Complex.I)) *
        ((estermannC2 h : ℂ) * (Real.log x)^2 + (estermannC1 h : ℂ) * Real.log x +
          (estermannC0 h : ℂ))‖ ≤ C*(A*M)*M^(-(1/4:ℝ)+δ)*(1+t*(h:ℝ)/M) := by
  obtain ⟨K,hK,hbd⟩ := wmTrivial hδ
  refine ⟨64*K,by positivity,?_⟩
  intro h M t A W hh hM hhM ht hA hj hreg
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hW (x : ℝ) : ‖W x‖ ≤ A := by simpa using hj 0 (by omega) x
  have hhM' : (h:ℝ) ≤ M := hhM.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/3:ℝ) ≤ 1))
  have hγ : 0 ≤ t*(h:ℝ)/M :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hM0.le
  have hq : M^(1/4:ℝ) ≤ 64*(1 + t*(h:ℝ)/M) := by
    rcases hreg with hreg | hreg
    · linarith
    · have hqM : M^(1/4:ℝ) ≤ M := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/4:ℝ) ≤ 1)
      linarith
  apply (hbd h M t A W hh hM hhM' hA hW).trans
  calc K*(A*M)*M^δ = (K*(A*M)*M^(-(1/4:ℝ)+δ))*M^(1/4:ℝ) := by
          rw [mul_assoc (K*(A*M)),← Real.rpow_add hM0]; ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by ring)

private def wmSafe (y : ℝ) : ℝ :=
  1/4 + (y-1/4) * (1 - w0 (8*y-5/2))

private lemma wmSafe_high {y : ℝ} (hy : 3/8 ≤ y) : wmSafe y = y := by
  rw [wmSafe,w0_eq_zero_of_ge (by linarith : 1/2 ≤ 8*y-5/2)]
  ring

private lemma wmSafe_pos (y : ℝ) : 0 < wmSafe y := by
  rcases le_or_gt y (1/4) with hy | hy
  · simp [wmSafe,w0_eq_one_of_le (by linarith : 8*y-5/2 ≤ -1/2)]
  · unfold wmSafe
    linarith only [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr (w0_le_one (8*y-5/2)))]

private lemma wmSafe_smooth : ContDiff ℝ (⊤ : ℕ∞) wmSafe := by
  unfold wmSafe
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (contDiff_const.sub (w0_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

private def wmAngle (t c y : ℝ) := t * (Real.log (1 + c / wmSafe y) - c / wmSafe y)

private lemma wmAngle_smooth (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ContDiff ℝ 4 (wmAngle t c) := by
  have hd : ContDiff ℝ 4 (fun y => c / wmSafe y) :=
    contDiff_const.div (wmSafe_smooth.of_le (by simp)) (fun y => (wmSafe_pos y).ne')
  exact contDiff_const.mul (((contDiff_const.add hd).log (fun y =>
    (show 0 < 1 + c / wmSafe y by have := wmSafe_pos y; positivity).ne')).sub hd)

private def wmInv (y : ℝ) := (wmSafe y)⁻¹
private lemma wmInv_smooth : ContDiff ℝ (⊤ : ℕ∞) wmInv :=
  wmSafe_smooth.inv fun y => (wmSafe_pos y).ne'

private lemma wmAngle_deriv (t : ℝ) {c y : ℝ} (hc : 0 ≤ c) (hy : 3/8 < y) :
    deriv (wmAngle t c) y = (t*c^2) * (wmInv y ^ 2 * wmInv (y+c)) := by
  have hy0 : 0 < y := by linarith
  have hyc : 0 < y+c := by linarith
  have he : wmAngle t c =ᶠ[𝓝 y] fun x => t * (Real.log (1+c/x)-c/x) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [wmAngle,wmSafe_high hz.le]
  have hd := (hasDerivAt_const y c).div (hasDerivAt_id y) hy0.ne'
  have hd' := ((((hd.const_add 1).log (by dsimp; positivity)).sub hd).const_mul t).deriv
  simp only [Pi.sub_apply,Pi.div_apply,id_eq,zero_mul,zero_sub,mul_one] at hd'
  rw [he.deriv_eq,hd',wmInv,wmInv,wmSafe_high hy.le,wmSafe_high (by linarith)]
  field_simp [hy0.ne',hyc.ne']; ring

private def wmSup (B : ℕ → ℝ) : ℝ := 1 + ∑ k ∈ Finset.range 5, |B k|

private lemma wmSup_pos (B : ℕ → ℝ) : 0 < wmSup B := by unfold wmSup; positivity

private lemma wmSup_le (B : ℕ → ℝ) {i : ℕ} (hi : i ≤ 4) : B i ≤ wmSup B := by
  have h := Finset.single_le_sum (f := fun k => |B k|) (fun k _ => abs_nonneg (B k))
    (Finset.mem_range.mpr (by omega : i < 5))
  unfold wmSup; linarith only [le_abs_self (B i),h]

private lemma wmLeibniz {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {f g : ℝ → E} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g)
    {k : ℕ} (hk : k ≤ 4) {x B C : ℝ} (hB : 0 ≤ B)
    (_hC : 0 ≤ C) (hfb : ∀ i ≤ k, ‖iteratedDeriv i f x‖ ≤ B)
    (hgc : ∀ i ≤ k, ‖iteratedDeriv i g x‖ ≤ C) :
    ‖iteratedDeriv k (fun y => f y * g y) x‖ ≤ (2:ℝ)^k * B * C := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (show (k : ℕ∞ω) ≤ 4 by exact_mod_cast hk)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ((Finset.sum_le_sum (g := fun i => (k.choose i : ℝ) * (B*C)) ?_).trans_eq ?_)
  · intro i hi
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb _ (Finset.mem_range_succ_iff.mp hi))
      (by positivity)) (hgc _ (Nat.sub_le ..)) (norm_nonneg _) (by positivity)
  · rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
    push_cast; ring

private lemma wmFixedJet (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Icc (0:ℝ) 5, ∀ k : ℕ, k ≤ 4 → ‖iteratedDeriv k f x‖ ≤ B := by
  have h (k : ℕ) := (isCompact_Icc (a := (0:ℝ)) (b := 5)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv k (by simp)).continuousOn
  choose B hB using h
  exact ⟨wmSup B,wmSup_pos B,fun x hx k hk => (hB k x hx).trans (wmSup_le B hk)⟩

private lemma wmAngle_jet :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (t c y : ℝ), 0 ≤ t → c ∈ Icc (0:ℝ) 1 → t*c^2 ≤ 1 →
      y ∈ Icc (1/2:ℝ) 4 → ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ‖iteratedDeriv i (wmAngle t c) y‖ ≤ B := by
  obtain ⟨B,hB,hbi⟩ := wmFixedJet wmInv wmInv_smooth
  obtain ⟨D,hD,hdi⟩ := wmFixedJet (fun y => wmInv y ^ 2) (wmInv_smooth.pow 2)
  refine ⟨max 1 (16*D*B),le_max_left ..,?_⟩
  intro t c y ht hc htc hy i hi hik
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have he : deriv (wmAngle t c) =ᶠ[𝓝 y] fun z => (t*c^2) * (wmInv z^2 * wmInv (z+c)) := by
    filter_upwards [lt_mem_nhds (by linarith [hy.1] : 3/8 < y)] with z hz
    exact wmAngle_deriv t hc.1 hz
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
    norm_mul,Real.norm_of_nonneg (mul_nonneg ht (sq_nonneg c))]
  have hr := wmLeibniz ((wmInv_smooth.pow 2).of_le (by simp))
    ((wmInv_smooth.of_le (by simp)).comp (contDiff_id.add contDiff_const))
    (k := j) (x := y) (by omega) hD.le hB.le
    (fun i hi => hdi _ ⟨by linarith [hy.1],by linarith [hy.2]⟩ i (by omega))
    (g := fun z => wmInv (z+c)) (by
      intro i hi; rw [iteratedDeriv_comp_add_const]
      exact hbi _ ⟨by linarith [hy.1,hc.1],by linarith [hy.2,hc.2]⟩ i (by omega))
  have hp : (2:ℝ)^j ≤ 16 := by
    calc (2:ℝ)^j ≤ 2^4 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  apply le_trans _ (le_max_right ..)
  calc t*c^2*‖_‖ ≤ 1*((2:ℝ)^j*D*B) := mul_le_mul htc hr (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; gcongr

private def wmCis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
private lemma wmCis_smooth : ContDiff ℝ 4 wmCis :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

private lemma wmCis_jet (k : ℕ) (u : ℝ) : ‖iteratedDeriv k wmCis u‖ = 1 := by
  have hd : deriv wmCis = fun x => Complex.I * wmCis x := by
    funext x
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).cexp.deriv
    change deriv (fun v : ℝ => Complex.exp ((v:ℂ)*Complex.I)) x = _
    simpa [wmCis,mul_comm] using h
  induction k with
  | zero => simp [wmCis,Complex.norm_exp]
  | succ k ih => rw [iteratedDeriv_succ',hd,iteratedDeriv_const_mul_field,norm_mul,Complex.norm_I,one_mul,ih]

private lemma wmNormalizedPhaseJets :
    ∃ P : ℝ, 0 < P ∧ ∀ (t c y : ℝ), 0 ≤ t → c ∈ Icc (0:ℝ) 1 → t*c^2 ≤ 1 →
      y ∈ Icc (1/2:ℝ) 4 → ∀ k : ℕ, k ≤ 4 →
        ‖iteratedDeriv k (wmCis ∘ wmAngle t c) y‖ ≤ P := by
  obtain ⟨B,hB,hjet⟩ := wmAngle_jet
  let F (k : ℕ) : ℝ := k.factorial * 1 * B^k
  refine ⟨wmSup F,wmSup_pos F,?_⟩
  intro t c y ht hc htc hy k hk
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_comp_le wmCis_smooth (wmAngle_smooth t hc.1)
    (show (k : ℕ∞ω) ≤ 4 by exact_mod_cast hk) y (C := 1) (D := B) ?_ ?_).trans (wmSup_le F hk)
  · intro i _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,wmCis_jet]
  · intro i hi hi'
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hjet t c y ht hc htc hy i hi (hi'.trans hk)).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hB hi)

theorem phaseCorr_parameter_bound {M t h : ℝ} (hM : 1 ≤ M) (_ht : 0 ≤ t) (hh : 0 ≤ h)
    (hh' : h ≤ M^(1/3:ℝ)) (hreg : t*h/M < M^(1/4:ℝ)) :
    h/M ∈ Icc (0:ℝ) 1 ∧ t*(h/M)^2 ≤ M^(-(5/12:ℝ)) ∧ M^(-(5/12:ℝ)) ≤ 1 := by
  have hM0 := zero_lt_one.trans_le hM
  have hr : h/M ≤ M^(-(2/3:ℝ)) := by
    apply (div_le_div_of_nonneg_right hh' hM0.le).trans_eq
    rw [show -(2/3:ℝ) = 1/3-1 by norm_num,Real.rpow_sub hM0,Real.rpow_one]
  have h' : h/M ≤ 1 := hr.trans (Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num))
  refine ⟨⟨div_nonneg hh hM0.le,h'⟩,?_,Real.rpow_le_one_of_one_le_of_nonpos hM (by norm_num)⟩
  calc t*(h/M)^2 = (t*h/M)*(h/M) := by ring
    _ ≤ M^(1/4:ℝ) * M^(-(2/3:ℝ)) := mul_le_mul hreg.le hr (div_nonneg hh hM0.le) (by positivity)
    _ = _ := by rw [← Real.rpow_add hM0]; norm_num

set_option maxHeartbeats 1200000 in
/-- Absorption preserves all four dyadic derivative bounds, with an absolute
constant. Smoothness at the singularities of the raw phase uses the support of `W`. -/
theorem phaseCorr_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ {M h t A : ℝ} {W : ℝ → ℂ},
    1 ≤ M → 0 ≤ h → h ≤ M^(1/3:ℝ) → 0 ≤ t → t*h/M < M^(1/4:ℝ) → 0 ≤ A →
    ContDiff ℝ 4 W → (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) →
    (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W x‖ ≤ A*M^(-(k:ℝ))) →
    ContDiff ℝ 4 (fun x => W x * phaseCorr h t x) ∧
    (∀ x, x ∉ Icc (M/2) (4*M) → W x * phaseCorr h t x = 0) ∧
    ∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k (fun y => W y * phaseCorr h t y) x‖ ≤
      (C*A)*M^(-(k:ℝ)) := by
  obtain ⟨P,hP,hphase⟩ := wmNormalizedPhaseJets
  refine ⟨16*P,by positivity,?_⟩
  intro M h t A W hM hh hh' ht hreg hA hW hs hj
  have hM0 := zero_lt_one.trans_le hM
  obtain ⟨hc,hd,hd'⟩ := phaseCorr_parameter_bound hM ht hh hh' hreg
  let F := wmCis ∘ wmAngle t (h/M)
  let U (y : ℝ) := W (M*y)
  have hF : ContDiff ℝ 4 F := wmCis_smooth.comp (wmAngle_smooth _ hc.1)
  have hU : ContDiff ℝ 4 U := hW.comp (contDiff_const.mul contDiff_id)
  have hs' (x : ℝ) (hx : x ∉ Icc (M/2) (4*M)) : W x * phaseCorr h t x = 0 := by
    rw [hs x hx,zero_mul]
  have hEq : (fun x => W x * phaseCorr h t x) = fun x => (fun y => U y * F y) (M⁻¹*x) := by
    funext x
    change W x * _ = W (M*(M⁻¹*x)) * _
    rw [mul_inv_cancel_left₀ hM0.ne']
    by_cases hx : x ∈ Icc (M/2) (4*M)
    · have hy : 3/8 ≤ M⁻¹*x := by
        rw [← div_eq_inv_mul]; exact (le_div_iff₀ hM0).mpr (by linarith [hx.1])
      unfold F Function.comp wmAngle wmCis phaseCorr
      rw [wmSafe_high hy, show (h/M)/(M⁻¹*x) = h/x by rw [← div_eq_inv_mul]; field_simp]
    · rw [hs x hx,zero_mul,zero_mul]
  refine ⟨hEq ▸ (hU.mul hF).comp (contDiff_const.mul contDiff_id),hs',?_⟩
  intro k hk x
  have hle : (k : ℕ∞ω) ≤ 4 := by exact_mod_cast hk
  by_cases hx : x ∈ Icc (M/2) (4*M)
  · let y := M⁻¹*x
    have hy : y ∈ Icc (1/2:ℝ) 4 := by
      dsimp [y]; rw [← div_eq_inv_mul]
      exact ⟨(le_div_iff₀ hM0).mpr (by linarith [hx.1]),(div_le_iff₀ hM0).mpr hx.2⟩
    have hUb (i : ℕ) (hi : i ≤ k) : ‖iteratedDeriv i U y‖ ≤ A := by
      dsimp only [U]; rw [iteratedDeriv_comp_const_smul (hW.of_le (by exact_mod_cast hi.trans hk)),
        norm_smul,norm_pow,Real.norm_of_nonneg hM0.le]
      apply (mul_le_mul_of_nonneg_left (hj i (hi.trans hk) _) (by positivity)).trans_eq
      rw [Real.rpow_neg hM0.le,Real.rpow_natCast]; field_simp
    have hb := wmLeibniz hU hF hk hA hP.le hUb
      (fun i hi => hphase t (h/M) y ht hc (hd.trans hd') hy i (hi.trans hk))
    rw [hEq,iteratedDeriv_comp_const_smul ((hU.mul hF).of_le hle),norm_smul,norm_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr hM0.le),Real.rpow_neg hM0.le,Real.rpow_natCast,inv_pow]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
    have hk' : (2:ℝ)^k ≤ 16 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans_eq (by norm_num)
    calc (M ^ k)⁻¹ * (2^k * A * P) ≤ (M ^ k)⁻¹ * (16 * A * P) := by gcongr
      _ = _ := by ring
  · have he : (fun y => W y * phaseCorr h t y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact hs' y hy
    rw [he.iteratedDeriv_eq]; simp; positivity

theorem weilAPResidue_dvd {h g a r : ℕ} (hg : g ∣ h) (hr : r.Coprime a) :
    ((g*r : ℕ) : ℤ) ∣ weilAPResidue h g a r ∧
      ((g*a : ℕ) : ℤ) ∣ weilAPResidue h g a r + h := by
  have hg' : (h:ℤ) = g * ((h/g:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg).symm
  unfold weilAPResidue
  split_ifs with hle
  · have hb := Nat.gcd_eq_gcd_ab r a
    rw [hr.gcd_eq_one,Nat.cast_one] at hb
    constructor
    · exact ⟨-((h/g:ℕ):ℤ)*Nat.gcdA r a, by push_cast; ring⟩
    · refine ⟨((h/g:ℕ):ℤ)*Nat.gcdB r a,?_⟩
      simp only [Nat.cast_mul]; linear_combination hg' + ((g:ℤ)*(h/g:ℕ))*hb
  · have hb := Nat.gcd_eq_gcd_ab a r
    rw [hr.symm.gcd_eq_one,Nat.cast_one] at hb
    constructor
    · refine ⟨-((h/g:ℕ):ℤ)*Nat.gcdB a r,?_⟩
      simp only [Nat.cast_mul]; linear_combination -hg' - ((g:ℤ)*(h/g:ℕ))*hb
    · exact ⟨((h/g:ℕ):ℤ)*Nat.gcdA a r,by push_cast; ring⟩

/-- Both complementary-divisor congruences select exactly one progression. -/
theorem weilAPResidue_iff {h g a r : ℕ} (hg : g ∣ h) (hr : r.Coprime a) (z : ℤ) :
    (((g*r:ℕ):ℤ) ∣ z ∧ ((g*a:ℕ):ℤ) ∣ z+h) ↔
      ((weilAPModulus g a r : ℕ) : ℤ) ∣ z - weilAPResidue h g a r := by
  obtain ⟨hUr,hUa⟩ := weilAPResidue_dvd hg hr
  have hl : (g*r).lcm (g*a) = weilAPModulus g a r := by
    rw [Nat.lcm_mul_left,hr.lcm_eq_mul,weilAPModulus]; ring
  constructor
  · rintro ⟨h1,h2⟩
    rw [← hl]
    have h2' : ((g*a:ℕ):ℤ) ∣ z-weilAPResidue h g a r := by
      simpa only [add_sub_add_right_eq_sub] using dvd_sub h2 hUa
    simpa only [Int.lcm,Int.natAbs_natCast] using Int.coe_lcm_dvd (dvd_sub h1 hUr) h2'
  · intro hm
    have hd1 : ((g*r:ℕ):ℤ) ∣ z - weilAPResidue h g a r :=
      (Int.natCast_dvd_natCast.mpr (hl ▸ Nat.dvd_lcm_left (g*r) (g*a))).trans hm
    have hd2 : ((g*a:ℕ):ℤ) ∣ z - weilAPResidue h g a r :=
      (Int.natCast_dvd_natCast.mpr (hl ▸ Nat.dvd_lcm_right (g*r) (g*a))).trans hm
    exact ⟨by simpa using dvd_add hd1 hUr,
      by convert dvd_add hd2 hUa using 1; ring⟩

private lemma wmKernel_support {h g a r : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    ∀ x, x ∉ Icc (M/2) (4*M) → weilAPKernel W γ h g a r x = 0 :=
  fun x hx => by simp [weilAPKernel,hs x hx]

private lemma wmKernel_smooth {h g a r : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hM : 0 < M) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r)
    (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    ContDiff ℝ 2 (weilAPKernel W γ h g a r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Icc (M/2) (4*M)
  · have hx0 : 0 < x := by linarith [hx.1]
    have hxh : 0 < x+h := by positivity
    have hw (d : ℕ) (hd : 0 < d) (v : ℝ → ℝ) (hv : ContDiffAt ℝ 2 v x) (hpos : 0 < v x) :
        ContDiffAt ℝ 2 (fun z => w0 (Real.log (((g:ℝ)*d)^2 / v z))) x :=
      ((w0_contDiff.of_le (by simp)).contDiffAt).comp x
        ((contDiffAt_const.div hv hpos.ne').log (by dsimp; positivity))
    have hden := hw r hr id contDiffAt_id hx0
    have hden' := hw a ha (fun y : ℝ => y+h) (contDiffAt_id.add contDiffAt_const) hxh
    exact (hW.contDiffAt.mul ((wmCis_smooth.of_le (by norm_num)).contDiffAt.comp x
      (contDiffAt_const.div contDiffAt_id hx0.ne'))).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hden.mul hden'))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact wmKernel_support hs y hy

private lemma wmIntervalFourier {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x, x ∉ Icc a b → F x = 0) (k q : ℝ) :
    (∫ x in a..b, F x * eC (-(k*x/q))) = 𝓕 F (k/q) := by
  rw [fourier_eq_integral_eC,intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply Eq.trans _ (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Icc a b) (f := fun x => F x * eC (-(k/q*x))) (fun x hx => by rw [hF x hx,zero_mul]))
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  congr 2; ring

private theorem wmSummableModes {F : ℝ → ℂ} {a b q : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 2 F) (hs : ∀ x, x ∉ Icc a b → F x = 0) (hq : 0 < q) (u : ℝ) :
    Summable fun k : ℤ => eC ((k:ℝ)*u/q) * ∫ x in a..b, F x * eC (-((k:ℝ)*x/q)) := by
  let G (x : ℝ) := F (q*x)
  have hg : ContDiff ℝ 2 G := hf.comp (contDiff_const.mul contDiff_id)
  have hgs (x : ℝ) (hx : x ∉ Icc (a/q) (b/q)) : G x = 0 := by
    apply hs
    intro h; apply hx
    exact ⟨(div_le_iff₀ hq).mpr (by linarith only [h.1]),
      (le_div_iff₀ hq).mpr (by linarith only [h.2])⟩
  have hdec := fourier_decay_of_contDiff_two (div_le_div_of_nonneg_right hab hq.le) hg hgs
  have hgi : Summable (fun k : ℤ => 𝓕 G (k : ℝ)) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
      (hdec.comp_tendsto Int.tendsto_coe_cofinite)
  apply Summable.of_norm
  apply ((hgi.mul_left (q:ℂ)).norm).congr
  intro k
  change ‖(q:ℂ) * 𝓕 (fun x : ℝ => F (q*x)) (k:ℝ)‖ = _
  rw [AnalyticNumberTheory.AnalyticTools.Summation.fourier_scale_real _ hq,
    ← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hq.ne',Complex.ofReal_one,one_mul,
    norm_mul,norm_eC,one_mul,wmIntervalFourier hab hs]

/-- Absolute summability of the complete first-Poisson mode sequence. -/
theorem weilAPFourierTerm_summable {h g a r : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hM : 0 < M) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r)
    (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    Summable (weilAPFourierTerm h g a r M γ W) :=
  wmSummableModes (by linarith : M/2 ≤ 4*M) (wmKernel_smooth hM hg ha hr hW hs)
    (wmKernel_support hs) (by unfold weilAPModulus; positivity : 0 < (weilAPModulus g a r:ℝ)) _

/-- First Poisson summation on a primitive pair, including the absolutely
convergent separation of its zero mode. -/
theorem weilAP_poisson {h g a r : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hM : 0 < M) (hg : 0 < g) (ha : 0 < a) (hr : 0 < r)
    (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    (∑' n : ℤ, weilAPKernel W γ h g a r
      ((weilAPResidue h g a r:ℝ) + (weilAPModulus g a r:ℝ)*(n:ℝ))) =
    (((weilAPModulus g a r:ℝ)⁻¹:ℝ):ℂ) *
      ((∫ x in (M/2)..(4*M), weilAPKernel W γ h g a r x) +
        ∑' k : ℤ, if k = 0 then 0 else weilAPFourierTerm h g a r M γ W k) := by
  have hq : 0 < (weilAPModulus g a r : ℝ) := by unfold weilAPModulus; positivity
  have hab : M/2 ≤ 4*M := by linarith
  have hf := wmKernel_smooth (γ := γ) (h := h) hM hg ha hr hW hs
  have hF := wmKernel_support (γ := γ) (h := h) (g := g) (a := a) (r := r) hs
  rw [poisson_ap_of_contDiff_two hab hf hF hq]
  congr 1
  change (∑' k : ℤ, weilAPFourierTerm h g a r M γ W k) = _
  have hsum := weilAPFourierTerm_summable (γ := γ) (h := h) hM hg ha hr hW hs
  rw [hsum.tsum_eq_add_tsum_ite (0:ℤ)]
  simp [weilAPFourierTerm,eC_zero]

private lemma wmAP_discrete {h g a r : ℕ} {M : ℝ} (hM : 4 ≤ M)
    (hg : g ∣ h) (hg' : 0 < g) (ha : 0 < a) (hr : 0 < r) (hc : r.Coprime a)
    (F : ℝ → ℂ) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → F x = 0) :
    (∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊,
      if g*r ∣ m ∧ g*a ∣ m+h then F (m:ℝ) else 0) =
    ∑' n : ℤ, F ((weilAPResidue h g a r:ℝ)+(weilAPModulus g a r:ℝ)*(n:ℝ)) := by
  let L : ℤ := weilAPModulus g a r
  let U := weilAPResidue h g a r
  let V (z : ℤ) := if L ∣ z-U then F (z:ℝ) else 0
  have hL : 0 < L := by dsimp [L,weilAPModulus]; positivity
  have hV (z : ℤ) (hz : V z ≠ 0) : (z:ℝ) ∈ Icc (M/2) (4*M) := by
    by_contra hn
    exact hz (by simp [V,hs _ hn])
  have hNZ (z : ℤ) (hz : V z ≠ 0) : 0 ≤ z := by
    have h := (hV z hz).1
    exact_mod_cast (show (0:ℝ) ≤ z by linarith)
  have hc' (m : ℕ) : (g*r ∣ m ∧ g*a ∣ m+h) ↔ L ∣ (m:ℤ)-U := by
    simpa only [← Nat.cast_add,Int.natCast_dvd_natCast] using weilAPResidue_iff hg hc (m:ℤ)
  calc _ = ∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, V (m:ℤ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [V,← hc',Int.cast_natCast]
    _ = ∑' m : ℕ, V (m:ℤ) := by
          symm; apply tsum_eq_sum
          intro m hm; by_contra hn
          have h := hV (m:ℤ) hn
          simp only [Int.cast_natCast] at h
          apply hm; apply Finset.mem_Icc.mpr
          exact ⟨by have hp : (0:ℝ) < m := by linarith [h.1]
                    exact Nat.cast_pos.mp hp,
            (Nat.le_floor_iff (by linarith : 0 ≤ 4*M)).mpr h.2⟩
    _ = ∑' z : ℤ, V z := Int.ofNat_injective.tsum_eq (fun z hz =>
          ⟨z.toNat,Int.toNat_of_nonneg (hNZ z hz)⟩)
    _ = ∑' n : ℤ, V (U+L*n) := by
          symm
          apply Function.Injective.tsum_eq (g := fun n : ℤ => U+L*n)
          · intro n m he; exact mul_left_cancel₀ hL.ne' (add_left_cancel he)
          · intro z hz
            have hd : L ∣ z-U := by by_contra hn; exact hz (by simp [V,hn])
            obtain ⟨k,hk⟩ := hd
            exact ⟨k,by linarith only [hk]⟩
    _ = _ := by
          apply tsum_congr; intro n
          simp [V,U,L]

private abbrev WMTriple := (_ : ℕ) × (ℕ × ℕ)
private def wmPairs (M : ℝ) (h g : ℕ) : Finset (ℕ × ℕ) :=
  let R := Finset.Icc 1 (weilDivisorLimit M h g)
  (R ×ˢ R).filter fun p => p.2.Coprime p.1
private def wmTriples (h : ℕ) (M : ℝ) : Finset WMTriple := h.divisors.sigma (wmPairs M h)
private def wmFactors (p : WMTriple) := (p.1*p.2.1,p.1*p.2.2)
private def wmPrim (p : ℕ × ℕ) : WMTriple :=
  let g := p.2.gcd p.1
  ⟨g,p.1/g,p.2/g⟩

private lemma wmTriples_mem {h : ℕ} {M : ℝ} {g a r : ℕ} :
    (⟨g,a,r⟩ : WMTriple) ∈ wmTriples h M ↔
      g ∈ h.divisors ∧ (1 ≤ a ∧ a ≤ weilDivisorLimit M h g) ∧
      (1 ≤ r ∧ r ≤ weilDivisorLimit M h g) ∧ r.Coprime a := by
  simp [wmTriples,wmPairs,and_assoc]

private lemma wmTriples_sum {E : Type*} [AddCommMonoid E] (h : ℕ) (M : ℝ) (F : ℕ → ℕ → ℕ → E) :
    (∑ p ∈ wmTriples h M, F p.1 p.2.1 p.2.2) =
    ∑ g ∈ h.divisors, ∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g),
      ∑ r ∈ (Finset.Icc 1 (weilDivisorLimit M h g)).filter (fun r => r.Coprime a), F g a r := by
  simp only [wmTriples,wmPairs,Finset.sum_sigma,Finset.sum_filter,Finset.sum_product]

private lemma wmLimit {M : ℝ} {h g d : ℕ} (hg : 0 < g)
    (H : ((g*d:ℕ):ℝ) ≤ 2*Real.sqrt (4*M+h)) : d ≤ weilDivisorLimit M h g := by
  unfold weilDivisorLimit
  apply (Nat.le_floor_iff (by positivity)).mpr
  apply (le_div_iff₀ (Nat.cast_pos.mpr hg)).mpr
  simpa [mul_comm] using H

private lemma wmFactors_prim (p : ℕ × ℕ) : wmFactors (wmPrim p) = p := by
  rcases p with ⟨a,r⟩
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_right r a)) (Nat.mul_div_cancel' (Nat.gcd_dvd_left r a))

private lemma wmPrim_factors {h : ℕ} {M : ℝ} {p : WMTriple} (hp : p ∈ wmTriples h M) :
    wmPrim (wmFactors p) = p := by
  rcases p with ⟨g,a,r⟩
  obtain ⟨hg,_,_,hc⟩ := wmTriples_mem.mp hp
  have hg0 := Nat.pos_of_mem_divisors hg
  simp [wmPrim,wmFactors,Nat.gcd_mul_left,hc.gcd_eq_one,hg0]

private lemma wmPrimitiveReindex {m h : ℕ} {M : ℝ} (hm : 0 < m) (hh : 0 < h)
    (F : ℕ × ℕ → ℂ) (hbd : ∀ p ∈ (m+h).divisors ×ˢ m.divisors, F p ≠ 0 →
      (p.1:ℝ) ≤ 2*Real.sqrt (4*M+h) ∧ (p.2:ℝ) ≤ 2*Real.sqrt (4*M+h)) :
    (∑ p ∈ (m+h).divisors ×ˢ m.divisors, F p) =
    ∑ p ∈ wmTriples h M,
      if p.1*p.2.2 ∣ m ∧ p.1*p.2.1 ∣ m+h then F (wmFactors p) else 0 := by
  classical
  let S := (m+h).divisors ×ˢ m.divisors
  have H (p : ℕ × ℕ) (hp : p ∈ S) (hn : F p ≠ 0) : wmPrim p ∈ wmTriples h M := by
    rcases p with ⟨a,r⟩
    obtain ⟨ha,hr⟩ := Finset.mem_product.mp hp
    have hg := Nat.gcd_pos_of_pos_left a (Nat.pos_of_mem_divisors hr)
    have hda := Nat.gcd_dvd_right r a
    have hdr := Nat.gcd_dvd_left r a
    have ham := Nat.dvd_of_mem_divisors ha
    have hrm := Nat.dvd_of_mem_divisors hr
    obtain ⟨hA,hR⟩ := hbd (a,r) hp hn
    apply wmTriples_mem.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_add_iff_right (hdr.trans hrm)).mpr (hda.trans ham),hh.ne'⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors ha) hda) hg,wmLimit hg ?_⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors hr) hdr) hg,wmLimit hg ?_⟩,
      Nat.coprime_div_gcd_div_gcd hg⟩
    · simpa only [Nat.mul_div_cancel' hda] using hA
    · simpa only [Nat.mul_div_cancel' hdr] using hR
  have dm (p : ℕ × ℕ) (hp : p ∈ S) :
      (wmPrim p).1*(wmPrim p).2.2 ∣ m ∧ (wmPrim p).1*(wmPrim p).2.1 ∣ m+h := by
    obtain ⟨ha,hr⟩ := Finset.mem_product.mp hp
    change (wmFactors (wmPrim p)).2 ∣ m ∧ (wmFactors (wmPrim p)).1 ∣ m+h
    rw [wmFactors_prim]
    exact ⟨Nat.dvd_of_mem_divisors hr,Nat.dvd_of_mem_divisors ha⟩
  apply Finset.sum_bij_ne_zero (fun p _ _ => wmPrim p) H
  · intro p _ _ q _ _ he
    simpa only [wmFactors_prim] using congrArg wmFactors he
  · intro p hp hp'
    by_cases hd : p.1*p.2.2 ∣ m ∧ p.1*p.2.1 ∣ m+h
    · refine ⟨wmFactors p, Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd.2,by omega⟩,
        Nat.mem_divisors.mpr ⟨hd.1,hm.ne'⟩⟩,by simpa only [ite_eq_left hd] using hp',wmPrim_factors hp⟩
    · simp [hd] at hp'
  · intro p hp _
    rw [ite_eq_left (dm p hp),wmFactors_prim]

private def wmDW (x d : ℝ) := w0 (Real.log (d^2 / x))

private lemma wmDW_limit {x Y d : ℝ} (hx : 0 < x) (hY : x ≤ Y) (_hd : 0 ≤ d)
    (hn : wmDW x d ≠ 0) : d ≤ 2*Real.sqrt Y := by
  by_contra! h
  have hY0 := hx.le.trans hY
  have hf := mul_self_lt_mul_self (show 0 ≤ 2*Real.sqrt Y by positivity) h
  have h2 : (2:ℝ) ≤ d^2/x := (le_div_iff₀ hx).mpr (by nlinarith [Real.sq_sqrt hY0])
  exact hn (w0_eq_zero_of_ge (by
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) h2,Real.log_two_gt_d9]))

private lemma wmDW_card {n : ℕ} (hn : 0 < n) :
    (n.divisors.card:ℂ) = 2 * ∑ d ∈ n.divisors, (wmDW n d : ℂ) := by
  have hreal : (n.divisors.card:ℝ) = 2 * ∑ d ∈ n.divisors, wmDW n d := by
    rw [smooth_hyperbola_identity hn]
    congr 1; apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
    have hn0 : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
    unfold wmDW; congr 2; field_simp
  exact_mod_cast hreal

private lemma wmBlockPoint {m h : ℕ} {M γ : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hmM : (m:ℝ) ≤ 4*M) (W : ℝ → ℂ) :
    ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ) *
      Complex.exp (((γ/(m:ℝ):ℝ):ℂ)*Complex.I) =
    4 * ∑ p ∈ wmTriples h M, if p.1*p.2.2 ∣ m ∧ p.1*p.2.1 ∣ m+h then
      weilAPKernel W γ h p.1 p.2.1 p.2.2 (m:ℝ) else 0 := by
  let V := W (m:ℝ) * Complex.exp (((γ/(m:ℝ):ℝ):ℂ)*Complex.I)
  let F (p : ℕ × ℕ) : ℂ := V * wmDW m p.2 * wmDW ((m:ℝ)+h) p.1
  have H : ∀ p ∈ (m+h).divisors ×ˢ m.divisors, F p ≠ 0 →
      (p.1:ℝ) ≤ 2*Real.sqrt (4*M+h) ∧ (p.2:ℝ) ≤ 2*Real.sqrt (4*M+h) := by
    intro p _ hn
    have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    refine ⟨wmDW_limit (by positivity : 0 < (m:ℝ)+h) (by linarith) (Nat.cast_nonneg _) ?_,
      wmDW_limit hm0 (by linarith [Nat.cast_nonneg (α := ℝ) h]) (Nat.cast_nonneg _) ?_⟩
    · intro he; exact hn (by simp [F,he])
    · intro he; exact hn (by simp [F,he])
  calc _ = 4*((∑ a ∈ (m+h).divisors, (wmDW ((m:ℝ)+h) a:ℂ)) *
          (∑ r ∈ m.divisors, (wmDW m r:ℂ)) * V) := by
          rw [Nat.cast_mul,wmDW_card hm,wmDW_card (show 0 < m+h by omega),Nat.cast_add]; dsimp [V]; ring
    _ = 4*∑ p ∈ (m+h).divisors ×ˢ m.divisors, F p := by
          congr 1
          rw [Finset.sum_product,Finset.sum_mul _ _ (∑ r ∈ m.divisors, (wmDW m r:ℂ))]
          simp only [Finset.sum_mul,Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
          dsimp only [F]; ring
    _ = _ := by
          rw [wmPrimitiveReindex hm hh F H]
          congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs
          · simp only [wmFactors,F,V,weilAPKernel,weilDivisorWeight,wmDW,Nat.cast_mul,Complex.ofReal_mul]
            ring
          · rfl

/-- Exact smooth hyperbola and first AP Poisson decomposition. The zero
frequency is not an asymptotic replacement in this identity. -/
theorem shiftedDivisor_eq_doublePoisson {h : ℕ} {M γ : ℝ} (hh : 1 ≤ h) (hM : 4 ≤ M)
    (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    (∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊,
      ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ) *
        Complex.exp (((γ/(m:ℝ):ℝ):ℂ)*Complex.I)) =
    doublePoissonZeroSum h M γ W + doublePoissonNonzeroSum h M γ W := by
  rw [Finset.sum_congr rfl (fun m (hm : m ∈ Finset.Icc 1 ⌊4*M⌋₊) =>
    wmBlockPoint (Finset.mem_Icc.mp hm).1 hh ((Nat.le_floor_iff (by linarith : 0 ≤ 4*M)).mp
      (Finset.mem_Icc.mp hm).2) W),← Finset.mul_sum,Finset.sum_comm]
  unfold doublePoissonZeroSum doublePoissonNonzeroSum weilPrimitiveSum
  rw [← wmTriples_sum,← wmTriples_sum,← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  rintro ⟨g,a,r⟩ hp
  obtain ⟨hg,ha,hr,hc⟩ := wmTriples_mem.mp hp
  dsimp only
  rw [wmAP_discrete hM (Nat.dvd_of_mem_divisors hg) (Nat.pos_of_mem_divisors hg) ha.1 hr.1 hc _
      (wmKernel_support hs),
    weilAP_poisson (by linarith) (Nat.pos_of_mem_divisors hg) ha.1 hr.1 hW hs,mul_add]

private def wmRho (s : ℝ) := -deriv w0 s

private lemma wmRho_cont : Continuous wmRho :=
  (w0_contDiff.continuous_deriv (by simp)).neg

private lemma wmRho_primitive (a b : ℝ) :
    (∫ s in a..b, wmRho s) = w0 a - w0 b := by
  change (∫ s in a..b, -deriv w0 s) = _
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_deriv_eq_sub]
  · ring
  · exact fun x _ => w0_contDiff.differentiable (by simp) x
  · exact (w0_contDiff.continuous_deriv (by simp)).intervalIntegrable a b

private lemma wmRho_even (x : ℝ) : wmRho (-x) = wmRho x := by
  have hd := (w0_contDiff.differentiable (by simp) x).hasDerivAt.add
    ((w0_contDiff.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
  have he : (w0 + w0 ∘ Neg.neg) = (fun _ : ℝ => (1:ℝ)) := funext w0_add_neg
  rw [he] at hd
  have hh := hd.deriv
  simp at hh
  dsimp [wmRho]; linarith

private lemma wmRho_affine (c : ℝ) :
    (∫ s in (-1/2:ℝ)..(1/2:ℝ), wmRho s * (c+s/2)) = c := by
  have hmass : (∫ s in (-1/2:ℝ)..(1/2:ℝ), wmRho s) = 1 := by
    rw [wmRho_primitive,w0_eq_zero_of_ge le_rfl,w0_eq_one_of_le (by norm_num)]; ring
  have hodd : (∫ s in (-1/2:ℝ)..(1/2:ℝ), wmRho s * s) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := (-1/2:ℝ)) (b := (1/2:ℝ))
      (fun s => wmRho s*s)
    simp only [wmRho_even,mul_neg,intervalIntegral.integral_neg] at h
    norm_num at h
    linarith
  simp_rw [mul_add,mul_div_assoc']
  rw [intervalIntegral.integral_add,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_div,hmass,hodd]; ring
  · exact (wmRho_cont.mul continuous_const).intervalIntegrable ..
  · exact ((wmRho_cont.mul continuous_id).div_const _).intervalIntegrable ..

private def wmStep (v s : ℝ) := (Ici v).indicator wmRho s

private lemma wmStep_int (v : ℝ) :
    IntervalIntegrable (wmStep v) volume (-1/2:ℝ) (1/2:ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)).mp
    (wmRho_cont.intervalIntegrable _ _)).indicator measurableSet_Ici

private lemma wmStep_mass (v : ℝ) :
    (∫ s in (-1/2:ℝ)..(1/2:ℝ), wmStep v s) = w0 v := by
  unfold wmStep
  rw [intervalIntegral.integral_of_le (by norm_num),← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have he : Icc (-1/2:ℝ) (1/2:ℝ) ∩ Ici v = Icc (max (-1/2:ℝ) v) (1/2:ℝ) := by
    ext x; simp [and_left_comm,and_comm]
  rw [he]
  by_cases hv : v ≤ 1/2
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
      (max_le (by norm_num) hv),wmRho_primitive,w0_eq_zero_of_ge le_rfl,sub_zero]
    rcases le_total (-1/2:ℝ) v with hv | hv
    · rw [max_eq_right hv]
    · rw [max_eq_left hv,w0_eq_one_of_le (by norm_num),w0_eq_one_of_le hv]
  · rw [Set.Icc_eq_empty_of_lt ((lt_of_not_ge hv).trans_le (le_max_right ..)),
      w0_eq_zero_of_ge (le_of_not_ge hv)]
    simp

private lemma wmHarmonicError {y : ℝ} (hy : 0 < y) :
    |(harmonic ⌊y⌋₊ : ℝ) - (Real.log y + Real.eulerMascheroniConstant)| ≤ 3 / Real.sqrt y := by
  have hs := Real.sqrt_pos.mpr hy
  by_cases hy1 : 1 ≤ y
  · let n := ⌊y⌋₊
    have hn : 0 < n := Nat.floor_pos.mpr hy1
    have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hylo : (n:ℝ) ≤ y := Nat.floor_le hy.le
    have hyhi : y < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hlow := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
    have hupp := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simp only [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',hn.ne',↓reduceIte] at hlow hupp
    have hlog : Real.log ((n:ℝ)+1) - Real.log n ≤ 1/(n:ℝ) := by
      rw [← Real.log_div (by positivity) hn0.ne']
      apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
      field_simp; ring
    have hh : |(harmonic n:ℝ) - (Real.log y + Real.eulerMascheroniConstant)| ≤ 1/(n:ℝ) := by
      rw [abs_le]
      constructor <;> linarith only [hlow,hupp,hlog,Real.log_le_log hn0 hylo,Real.log_le_log hy hyhi.le]
    refine hh.trans ((div_le_div_iff₀ hn0 hs).mpr ?_)
    have hs' : Real.sqrt y ≤ y := by nlinarith [Real.sq_sqrt hy.le,Real.one_le_sqrt.mpr hy1]
    linarith
  · have hy' := lt_of_not_ge hy1
    rw [Nat.floor_eq_zero.mpr hy',harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
    have hylog : |Real.log y| ≤ 2 / Real.sqrt y := by
      rw [abs_of_nonpos (Real.log_nonpos hy.le hy'.le),← Real.log_inv]
      have h := Real.log_le_rpow_div (inv_nonneg.mpr hy.le) (by norm_num : (0:ℝ)<1/2)
      rw [← Real.sqrt_eq_rpow,Real.sqrt_inv] at h
      exact h.trans_eq (by ring)
    have hγ : |Real.eulerMascheroniConstant| ≤ 1 / Real.sqrt y := by
      rw [abs_of_nonneg (by linarith [Real.one_half_lt_eulerMascheroniConstant])]
      apply (show Real.eulerMascheroniConstant ≤ 1 by linarith [Real.eulerMascheroniConstant_lt_two_thirds]).trans
      simpa only [one_div] using one_le_inv₀ hs |>.mpr (Real.sqrt_le_one.mpr hy'.le)
    exact (abs_add_le ..).trans ((add_le_add hylog hγ).trans_eq (by ring))

private def wmSH (X : ℝ) :=
  ∑ n ∈ Finset.Icc 1 ⌊2*X⌋₊, (n:ℝ)⁻¹ * w0 (2*Real.log ((n:ℝ)/X))

private def wmSmear (X s : ℝ) :=
  ∑ n ∈ Finset.Icc 1 ⌊2*X⌋₊, (n:ℝ)⁻¹ * wmStep (2*Real.log ((n:ℝ)/X)) s

private lemma wmSmear_int (X : ℝ) : IntervalIntegrable (wmSmear X) volume (-1/2:ℝ) (1/2:ℝ) := by
  have he : wmSmear X = ∑ n ∈ Finset.Icc 1 ⌊2*X⌋₊,
      (fun s => (n:ℝ)⁻¹ * wmStep (2*Real.log ((n:ℝ)/X)) s) := by
    funext s; simp only [wmSmear,Finset.sum_apply]
  rw [he]; exact IntervalIntegrable.sum _ fun _ _ => (wmStep_int _).const_mul _

private lemma wmSH_eq_smear (X : ℝ) :
    wmSH X = ∫ s in (-1/2:ℝ)..(1/2:ℝ), wmSmear X s := by
  unfold wmSH wmSmear
  rw [intervalIntegral.integral_finsetSum (fun (n : ℕ) _ =>
    (wmStep_int (2*Real.log ((n:ℝ)/X))).const_mul (n:ℝ)⁻¹)]
  simp only [intervalIntegral.integral_const_mul,wmStep_mass]

private lemma wmSmear_eq {X s : ℝ} (hX : 0 < X) (hs : s ∈ Icc (-1/2:ℝ) (1/2:ℝ)) :
    wmSmear X s = wmRho s * (harmonic ⌊X*Real.exp (s/2)⌋₊ : ℝ) := by
  let Y := X*Real.exp (s/2)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hYX : Y ≤ 2*X := by
    have he : Real.exp (s/2) ≤ 2 :=
      (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith only [hs.2,Real.log_two_gt_d9])
    dsimp [Y]; nlinarith only [mul_le_mul_of_nonneg_left he hX.le]
  have hstep (n : ℕ) (hn : 1 ≤ n) : 2*Real.log ((n:ℝ)/X) ≤ s ↔ n ≤ ⌊Y⌋₊ := by
    rw [Nat.le_floor_iff hY.le]
    have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    calc 2*Real.log ((n:ℝ)/X) ≤ s ↔ Real.log ((n:ℝ)/X) ≤ s/2 := by constructor <;> intro H <;> linarith
      _ ↔ (n:ℝ)/X ≤ Real.exp (s/2) := Real.log_le_iff_le_exp (by positivity)
      _ ↔ _ := by rw [div_le_iff₀ hX]; dsimp [Y]; rw [mul_comm]
  unfold wmSmear
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,Finset.mul_sum]
  calc _ = ∑ n ∈ (Finset.Icc 1 ⌊2*X⌋₊).filter (fun n => n ≤ ⌊Y⌋₊), wmRho s * (n:ℝ)⁻¹ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n hn => ?_
              unfold wmStep; rw [Set.indicator_apply]; simp only [mem_Ici,hstep n (Finset.mem_Icc.mp hn).1]
              split_ifs <;> ring
    _ = _ := by
      have hEq : (Finset.Icc 1 ⌊2*X⌋₊).filter (fun n => n ≤ ⌊Y⌋₊) = Finset.Icc 1 ⌊Y⌋₊ := by
        ext n; simp only [Finset.mem_filter,Finset.mem_Icc]
        have hle := Nat.floor_mono hYX; omega
      rw [hEq]; push_cast; rfl

/-- Uniform even-smoothing of the harmonic sum; the constant term is exactly
Euler's constant, because the cutoff density has vanishing first moment. -/
private theorem wmSH_approx :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 0 < X →
      |wmSH X - (Real.log X + Real.eulerMascheroniConstant)| ≤ B / Real.sqrt X := by
  obtain ⟨D,hD,hDb⟩ := w0_iteratedDeriv_bound 1
  let E := Real.sqrt (Real.exp (-1/4))
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨3*D/E,by positivity,?_⟩
  intro X hX
  let c := Real.log X + Real.eulerMascheroniConstant
  have hcomp : wmSH X - c = ∫ s in (-1/2:ℝ)..(1/2:ℝ),
      wmSmear X s - wmRho s * (c+s/2) := by
    rw [intervalIntegral.integral_sub (g := fun s => wmRho s*(c+s/2)) (wmSmear_int X)
      ((wmRho_cont.mul (continuous_const.add (continuous_id.div_const 2))).intervalIntegrable _ _),
      ← wmSH_eq_smear,wmRho_affine]
  change |wmSH X-c| ≤ _
  rw [hcomp,← Real.norm_eq_abs]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1/2:ℝ)) (b := (1/2:ℝ)) (C := (3*D/E)/Real.sqrt X)
    (f := fun s => wmSmear X s - wmRho s * (c+s/2)) (by
      intro s hs
      rw [Set.uIoc_of_le (by norm_num)] at hs
      rw [wmSmear_eq hX ⟨hs.1.le,hs.2⟩,← mul_sub,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have he : E ≤ Real.sqrt (Real.exp (s/2)) :=
        Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (by linarith [hs.1]))
      have hA : |wmRho s| ≤ D := by simpa [wmRho,iteratedDeriv_one] using hDb s
      have hB := wmHarmonicError (mul_pos hX (Real.exp_pos (s/2)))
      rw [Real.log_mul hX.ne' (Real.exp_pos _).ne',Real.log_exp,Real.sqrt_mul hX.le] at hB
      have hEq : c+s/2 = Real.log X+s/2+Real.eulerMascheroniConstant := by dsimp [c]; ring
      rw [hEq]
      refine (mul_le_mul hA hB (abs_nonneg _) hD.le).trans ?_
      calc D*(3/(Real.sqrt X * Real.sqrt (Real.exp (s/2)))) ≤ D*(3/(Real.sqrt X * E)) := by gcongr
        _ = _ := by ring)
  norm_num at hbound ⊢
  exact hbound

private def wmDensity (h : ℕ) (M x : ℝ) :=
  4 * ∑ p ∈ wmTriples h M, (weilAPModulus p.1 p.2.1 p.2.2 : ℝ)⁻¹ *
    weilDivisorWeight h p.1 p.2.1 p.2.2 x

private theorem wmZero_integral {h : ℕ} {M γ : ℝ} {W : ℝ → ℂ}
    (hM : 0 < M) (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) :
    doublePoissonZeroSum h M γ W = ∫ x in (M/2)..(4*M),
      W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) * (wmDensity h M x:ℝ) := by
  let F (p : WMTriple) (x : ℝ) := (((weilAPModulus p.1 p.2.1 p.2.2:ℝ)⁻¹:ℝ):ℂ) *
    weilAPKernel W γ h p.1 p.2.1 p.2.2 x
  have hI (p : WMTriple) (hp : p ∈ wmTriples h M) : IntervalIntegrable (F p) volume (M/2) (4*M) := by
    rcases p with ⟨g,a,r⟩
    obtain ⟨hg,ha,hr,hc⟩ := wmTriples_mem.mp hp
    exact ((wmKernel_smooth hM (Nat.pos_of_mem_divisors hg) ha.1 hr.1 hW hs).continuous.intervalIntegrable
      _ _).const_mul _
  unfold doublePoissonZeroSum weilPrimitiveSum
  rw [← wmTriples_sum]
  calc _ = 4*∑ p ∈ wmTriples h M, ∫ x in (M/2)..(4*M), F p x := by
            simp only [F,intervalIntegral.integral_const_mul]
    _ = ∫ x in (M/2)..(4*M), (4:ℂ)*∑ p ∈ wmTriples h M, F p x := by
            rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum hI]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [wmDensity,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [F,weilAPKernel]; ring

private abbrev wmMu (d : ℕ) : ℝ := ((ArithmeticFunction.moebius d : ℤ):ℝ)

private lemma wmCoprime_ite {r a N : ℕ} (hr : 0 < r) (hrN : r ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, if d ∣ a ∧ d ∣ r then wmMu d else 0) =
      if r.Coprime a then 1 else 0 := by
  rw [← Finset.sum_filter]
  have he : (Finset.Icc 1 N).filter (fun d => d ∣ a ∧ d ∣ r) = (r.gcd a).divisors := by
    ext d
    have hg := Nat.gcd_pos_of_pos_left a hr
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,ha,hr⟩; exact ⟨Nat.dvd_gcd hr ha,hg.ne'⟩
    · rintro ⟨hd,_⟩
      have h := hd.trans (Nat.gcd_dvd_left r a)
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hr,(Nat.le_of_dvd hr h).trans hrN⟩,
        hd.trans (Nat.gcd_dvd_right r a),h⟩
  rw [he]
  have H := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (r.gcd a)
  change ((ArithmeticFunction.moebius * _ : ArithmeticFunction ℤ) (r.gcd a)) = _ at H
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at H
  simpa [wmMu,Nat.Coprime] using congrArg (fun z : ℤ => (z:ℝ)) H

private lemma wmMobiusPairs (N : ℕ) (A B : ℕ → ℝ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ r ∈ (Finset.Icc 1 N).filter (fun r => r.Coprime a), A a * B r) =
    ∑ d ∈ Finset.Icc 1 N, wmMu d * ((∑ a ∈ Finset.Icc 1 N, if d ∣ a then A a else 0) *
      (∑ r ∈ Finset.Icc 1 N, if d ∣ r then B r else 0)) := by
  let S := Finset.Icc 1 N
  let F (a r d : ℕ) := wmMu d * ((if d ∣ a then A a else 0) * (if d ∣ r then B r else 0))
  have pair (a r : ℕ) (hr : r ∈ S) :
      (if r.Coprime a then A a*B r else 0) = ∑ d ∈ S, F a r d := by
    calc _ = (if r.Coprime a then 1 else 0) * (A a*B r) := by split_ifs <;> ring
      _ = _ := by
        rw [← wmCoprime_ite (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2,Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases ha : d ∣ a <;> by_cases hd : d ∣ r <;> simp [F,ha,hd]
  calc _ = ∑ a ∈ S, ∑ r ∈ S, ∑ d ∈ S, F a r d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl (pair a)
    _ = ∑ d ∈ S, ∑ a ∈ S, ∑ r ∈ S, F a r d := by
      calc _ = ∑ a ∈ S, ∑ d ∈ S, ∑ r ∈ S, F a r d :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum,F,S]

private def wmSingle (x : ℝ) (g n : ℕ) := (n:ℝ)⁻¹ * wmDW x ((g:ℝ)*n)

private lemma wmSingle_sum {x M : ℝ} {h g d : ℕ} (hx : 0 < x) (hxM : x ≤ 4*M+h)
    (hg : 0 < g) (hd : 0 < d) :
    (∑ a ∈ Finset.Icc 1 (weilDivisorLimit M h g), if d ∣ a then wmSingle x g a else 0) =
    (d:ℝ)⁻¹ * wmSH (Real.sqrt x / ((g:ℝ)*d)) := by
  let X := Real.sqrt x / ((g:ℝ)*d)
  have hs := Real.sqrt_pos.mpr hx
  have hg0 : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hX : 0 < X := div_pos hs (mul_pos hg0 hd0)
  have comp (n : ℕ) :
      (d:ℝ)⁻¹ * ((n:ℝ)⁻¹ * w0 (2*Real.log ((n:ℝ)/X))) = wmSingle x g (d*n) := by
    have H : ((g:ℝ)*((d*n:ℕ):ℝ))^2/x = ((n:ℝ)/X)^2 := by
      dsimp [X]; push_cast; field_simp; ring_nf; rw [Real.sq_sqrt hx.le]
    unfold wmSingle wmDW
    rw [H,Real.log_pow]; push_cast; simp; ring
  have hposmem (n : ℕ) (hn : n ∈ Finset.Icc 1 ⌊2*X⌋₊) :
      d*n ∈ Finset.Icc 1 (weilDivisorLimit M h g) := by
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp hn
    have hb := (Nat.le_floor_iff (by positivity : 0 ≤ 2*X)).mp hn2
    have hb' : (n:ℝ)*((g:ℝ)*d) ≤ 2*Real.sqrt x := by
      apply (le_div_iff₀ (mul_pos hg0 hd0)).mp
      convert hb using 1; dsimp only [X]; ring
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hn1,wmLimit hg ?_⟩
    push_cast
    linarith only [hb',Real.sqrt_le_sqrt hxM]
  symm
  unfold wmSH
  rw [Finset.mul_sum]
  refine Finset.sum_bij_ne_zero (fun n _ _ => d*n) (fun n hn _ => hposmem n hn)
    (fun n _ _ m _ _ he => Nat.eq_of_mul_eq_mul_left hd he) ?_ ?_
  · intro a ha hn
    by_cases hda : d ∣ a
    · obtain ⟨n,rfl⟩ := hda
      have hn' : wmSingle x g (d*n) ≠ 0 := by simpa using hn
      have hW : wmDW x ((g:ℝ)*(d*n:ℕ)) ≠ 0 := fun he => hn' (by rw [wmSingle,he,mul_zero])
      have hle := wmDW_limit hx le_rfl (by positivity) hW
      have hc : (n:ℝ) ≤ 2*X := by
        dsimp [X]; rw [← mul_div_assoc,le_div_iff₀ (mul_pos hg0 hd0)]
        push_cast at hle; linarith only [hle]
      exact ⟨n,Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (Finset.mem_Icc.mp ha).1,
        (Nat.le_floor_iff (by positivity)).mpr hc⟩,comp n ▸ hn',rfl⟩
    · simp [hda] at hn
  · intro n _ _
    simpa only [dvd_mul_right,↓reduceIte] using comp n

private def wmST (x y : ℝ) (g d : ℕ) :=
  wmMu d / (d:ℝ)^2 * wmSH (Real.sqrt x / ((g:ℝ)*d)) * wmSH (Real.sqrt y / ((g:ℝ)*d))

private lemma wmST_finite {x y M : ℝ} {h g : ℕ} (_hx : 0 < x) (hxM : x ≤ 4*M+h)
    (hg : 0 < g) : ∀ d ∉ Finset.Icc 1 (weilDivisorLimit M h g), wmST x y g d = 0 := by
  intro d hd
  by_cases hd0 : d = 0
  · simp [wmST,hd0]
  · have hd1 := Nat.pos_of_ne_zero hd0
    have hlt : 2*Real.sqrt (4*M+h) / g < d :=
      (Nat.floor_lt (by positivity)).mp (by
        by_contra! hle; exact hd (Finset.mem_Icc.mpr ⟨hd1,hle⟩))
    have hgs : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
    have hds : 0 < (d:ℝ) := Nat.cast_pos.mpr hd1
    have hf : ⌊2*(Real.sqrt x / ((g:ℝ)*d))⌋₊ = 0 := Nat.floor_eq_zero.mpr (by
      rw [← mul_div_assoc,div_lt_iff₀ (mul_pos hgs hds)]
      linarith only [(div_lt_iff₀ hgs).mp hlt,Real.sqrt_le_sqrt hxM])
    simp [wmST,wmSH,hf]

private theorem wmDensity_eq {M x : ℝ} {h : ℕ} (hx : 0 < x) (hxM : x ≤ 4*M) :
    wmDensity h M x = 4*∑ g ∈ h.divisors, (g:ℝ)⁻¹ * ∑' d : ℕ, wmST x (x+h) g d := by
  unfold wmDensity
  rw [wmTriples_sum h M (fun g a r => (weilAPModulus g a r:ℝ)⁻¹ * weilDivisorWeight h g a r x)]
  congr 1; refine Finset.sum_congr rfl fun g hg => ?_
  have hg0 := Nat.pos_of_mem_divisors hg
  have hxY : x ≤ 4*M + h := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hy : 0 < x+h := by positivity
  have hyY : x+h ≤ 4*M+h := by linarith
  rw [tsum_eq_sum (wmST_finite hx hxY hg0)]
  let S := Finset.Icc 1 (weilDivisorLimit M h g)
  calc
    _ = (g:ℝ)⁻¹ * (∑ a ∈ S, ∑ r ∈ (S.filter (fun r => r.Coprime a)),
        wmSingle (x+h) g a * wmSingle x g r) := by
      simp only [Finset.mul_sum,S]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
      simp only [wmSingle,wmDW,weilAPModulus,Nat.cast_mul,mul_inv,weilDivisorWeight]; ring
    _ = _ := by
      rw [wmMobiusPairs]; congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [wmSingle_sum hy hyY hg0 (Finset.mem_Icc.mp hd).1,
        wmSingle_sum hx hxY hg0 (Finset.mem_Icc.mp hd).1]
      unfold wmST; ring

private def wmL (x : ℝ) (g d : ℕ) :=
  Real.log x / 2 + Real.eulerMascheroniConstant - Real.log g - Real.log d

private def wmMT (x : ℝ) (g d : ℕ) := wmMu d / (d:ℝ)^2 * (wmL x g d)^2

private def wmMomentTerm (j d : ℕ) :=
  if d = 0 then (0:ℝ) else wmMu d * Real.log (d:ℝ)^j / (d:ℝ)^2

private lemma wmMT_series (x : ℝ) (g : ℕ) :
    Summable (wmMT x g) ∧ (∑' d : ℕ, wmMT x g d) =
      moebiusLogMoment 0 * (Real.log x/2 + Real.eulerMascheroniConstant - Real.log g)^2 -
      2 * moebiusLogMoment 1 * (Real.log x/2 + Real.eulerMascheroniConstant - Real.log g) +
      moebiusLogMoment 2 := by
  let l := Real.log x/2 + Real.eulerMascheroniConstant - Real.log g
  have H (k : ℕ) : HasSum (wmMomentTerm k) (moebiusLogMoment k) :=
    (summable_moebiusLogMoment k).hasSum
  have H' := (((H 0).mul_left (l^2)).sub ((H 1).mul_left (2*l))).add (H 2)
  have he : wmMT x g = (fun d => l^2 * wmMomentTerm 0 d - 2*l * wmMomentTerm 1 d +
      wmMomentTerm 2 d) := by
    funext d; by_cases hd : d = 0
    · simp [hd,wmMT,wmMomentTerm]
    · simp only [wmMT,wmL,wmMomentTerm,hd,↓reduceIte,pow_zero,pow_one,mul_one,l]; ring
  rw [he]; change Summable _ ∧ _ = _
  exact ⟨H'.summable,H'.tsum_eq.trans (by dsimp only [l]; ring)⟩

private def wmMainReal (h : ℕ) (x : ℝ) :=
  estermannC2 h * (Real.log x)^2 + estermannC1 h * Real.log x + estermannC0 h

private theorem wmMainReal_eq {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    wmMainReal h x = 4*∑ g ∈ h.divisors, (g:ℝ)⁻¹ * ∑' d : ℕ, wmMT x g d := by
  let l := Real.log x + 2*Real.eulerMascheroniConstant
  let b₀ := moebiusLogMoment 0
  let b₁ := moebiusLogMoment 1
  let b₂ := moebiusLogMoment 2
  have H0 : ramanujanLogSum 0 h = b₀*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,moebiusLogMoment_zero] using tsum_ramanujanSumReal_div_sq hh
  have H1 : ramanujanLogSum 1 h = b₀*sigmaNegOneLog h + b₁*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,b₁,moebiusLogMoment_zero] using tsum_ramanujanSumReal_log_div_sq hh
  have H2 : ramanujanLogSum 2 h = b₀*sigmaNegOneLogSq h + 2*b₁*sigmaNegOneLog h + b₂*sigmaNegOne h := by
    simpa [ramanujanLogSum,b₀,b₁,b₂,moebiusLogMoment_zero] using tsum_ramanujanSumReal_log_sq_div_sq hh
  calc
    _ = (l^2*b₀-4*l*b₁+4*b₂)*sigmaNegOne h + (-4*l*b₀+8*b₁)*sigmaNegOneLog h +
        4*b₀*sigmaNegOneLogSq h := by
      simp only [wmMainReal,estermannC2,estermannC1,estermannC0,H0,H1,H2,l]; ring
    _ = _ := by
      simp only [sigmaNegOne,sigmaNegOneLog,sigmaNegOneLogSq,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [(wmMT_series x g).2]
      dsimp only [l,b₀,b₁,b₂]; ring

private lemma wmSH_nonneg (X : ℝ) : 0 ≤ wmSH X :=
  Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (w0_nonneg _)

private lemma wmSH_bound {X Y : ℝ} (hY : 1 ≤ Y) (hXY : 2*X ≤ Y) :
    |wmSH X| ≤ 1 + Real.log Y := by
  rw [abs_of_nonneg (wmSH_nonneg _)]
  calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2*X⌋₊, (n:ℝ)⁻¹ := Finset.sum_le_sum (fun n _ =>
            (mul_le_mul_of_nonneg_left (w0_le_one _) (by positivity)).trans_eq (mul_one _))
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hXY)) (fun _ _ _ => by positivity)
    _ = (harmonic ⌊Y⌋₊:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ _ := harmonic_floor_le_one_add_log Y hY

private lemma wmRoot4 {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  norm_num

private lemma wmScale4 {x M : ℝ} (hM : 0 < M) (hx : M/2 ≤ x) :
    (x^(1/4:ℝ))⁻¹ ≤ 2 * M^(-(1/4:ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h := Real.rpow_le_rpow hM.le (by linarith only [hx] : M ≤ 2*x) (by norm_num : (0:ℝ)≤1/4)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le] at h
  have h2 : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/4:ℝ) ≤ 1)
  have h' := h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [Real.rpow_neg hM.le,← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using h'

private lemma wmL_eq {x : ℝ} {g d : ℕ} (hx : 0 < x) (hg : 0 < g) (hd : 0 < d) :
    Real.log (Real.sqrt x/((g:ℝ)*d)) + Real.eulerMascheroniConstant = wmL x g d := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hx.le,wmL]; ring

private lemma wmLinearShift {x M : ℝ} {h : ℕ} (hM : 1 ≤ M) (hx : M/2 ≤ x)
    (hh : (h:ℝ) ≤ M^(1/3:ℝ)) (g d : ℕ) :
    |wmL (x+h) g d - wmL x g d| ≤ M^(-(1/4:ℝ)) := by
  have hM0 := zero_lt_one.trans_le hM
  have hx0 : 0 < x := by linarith
  have hxh : 0 < x+h := by positivity
  have hl := Real.log_le_log hx0 (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) h))
  rw [wmL,wmL,show Real.log (x+h)/2 + Real.eulerMascheroniConstant - Real.log (g:ℝ) - Real.log (d:ℝ) -
        (Real.log x/2 + Real.eulerMascheroniConstant - Real.log (g:ℝ) - Real.log (d:ℝ)) =
        (Real.log (x+h) - Real.log x)/2 by ring,abs_of_nonneg (by linarith),
      ← Real.log_div hxh.ne' hx0.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxh hx0)
  calc Real.log ((x+h)/x)/2 ≤ (h:ℝ)/(2*x) := by
          refine (div_le_div_of_nonneg_right hlog (by norm_num)).trans_eq ?_
          field_simp; ring
    _ ≤ (h:ℝ)/M := by gcongr; linarith
    _ ≤ M^(1/3:ℝ)/M := div_le_div_of_nonneg_right hh hM0.le
    _ = M^(1/3-1:ℝ) := by rw [Real.rpow_sub hM0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM (by norm_num)

private lemma wmApproxScale {B x M : ℝ} {g d : ℕ} (hM : 0 < M) (hx : M/2 ≤ x)
    (hg : 0 < g) (hd : 0 < d) (hB : 0 ≤ B)
    (H : ∀ X : ℝ, 0 < X → |wmSH X - (Real.log X + Real.eulerMascheroniConstant)| ≤ B / Real.sqrt X) :
    |wmSH (Real.sqrt x / ((g:ℝ)*d)) - wmL x g d| ≤
      2*B*M^(-(1/4:ℝ))*Real.sqrt g*Real.sqrt d := by
  have hx0 : 0 < x := by linarith
  have h := H (Real.sqrt x/((g:ℝ)*d)) (by positivity)
  rw [wmL_eq hx0 hg hd,Real.sqrt_div (Real.sqrt_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _),
    wmRoot4 hx0.le] at h
  refine h.trans ?_
  calc B / (x^(1/4:ℝ) / (Real.sqrt g * Real.sqrt d)) =
        (B*Real.sqrt g*Real.sqrt d) * (x^(1/4:ℝ))⁻¹ := by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (wmScale4 hM hx) (by positivity)).trans_eq (by ring)

private lemma wmSqrt_le {v : ℝ} (hv : 1 ≤ v) : Real.sqrt v ≤ v := by
  have h := Real.one_le_sqrt.mpr hv
  nlinarith [Real.sq_sqrt (zero_le_one.trans hv)]

private theorem wmTermError :
    ∃ K : ℝ, 0 < K ∧ ∀ {M x : ℝ} {h g d : ℕ},
    4 ≤ M → x ∈ Icc (M/2) (4*M) → (h:ℝ) ≤ M^(1/3:ℝ) → 1 ≤ g → (g:ℝ) ≤ M →
    |wmST x (x+h) g d - wmMT x g d| ≤
      K*(1+Real.log (10*M))*M^(-(1/4:ℝ))*Real.sqrt g*(d:ℝ)^(-(5/4:ℝ)) := by
  obtain ⟨B,hB,H⟩ := wmSH_approx
  refine ⟨14*(2*B+1),by positivity,?_⟩
  intro M x h g d hM hx hh hg hgM
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hy1 : 1 ≤ x+h := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hY : 1 ≤ 10*M := by linarith
  have hhM : (h:ℝ) ≤ M := hh.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/3:ℝ) ≤ 1))
  by_cases hd0 : d = 0
  · simp [hd0,wmST,wmMT,Real.zero_rpow (by norm_num : -(5/4:ℝ) ≠ 0)]
  have hd := Nat.pos_of_ne_zero hd0
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let Z := 1+Real.log (10*M)
  let Q := (d:ℝ)^(1/4:ℝ)
  let T := M^(-(1/4:ℝ))*Real.sqrt g*Real.sqrt d
  let X := Real.sqrt x / ((g:ℝ)*d)
  let Y := Real.sqrt (x+h) / ((g:ℝ)*d)
  let L := wmL x g d
  let V := Z*Q
  let E := (2*B+1)*T
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg hY]
  have hQ : 1 ≤ Q := Real.one_le_rpow hd1 (by norm_num)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ E := mul_nonneg (by positivity) hT
  have hV : 0 ≤ V := mul_nonneg (zero_le_one.trans hZ) (zero_le_one.trans hQ)
  have hVZ : Z ≤ V := le_mul_of_one_le_right (zero_le_one.trans hZ) hQ
  have hVQ : Q ≤ V := le_mul_of_one_le_left (zero_le_one.trans hQ) hZ
  have hA : |wmSH X-L| ≤ E := by
    have H' := wmApproxScale hM0 hx.1 hg hd hB.le H
    exact H'.trans (by dsimp only [E,T]; nlinarith only [hT])
  have hA' : |wmSH Y-L| ≤ E := by
    have H' := wmApproxScale hM0 (by linarith [hx.1,Nat.cast_nonneg (α := ℝ) h] : M/2 ≤ x+h) hg hd hB.le H
    have hs := wmLinearShift hM1 hx.1 hh g d
    have ht' : M^(-(1/4:ℝ)) ≤ T := calc
      _ ≤ M^(-(1/4:ℝ))*Real.sqrt g := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hg1)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hd1)
    refine (abs_sub_le (wmSH Y) (wmL (x+h) g d) L).trans ?_
    exact (add_le_add H' (hs.trans ht')).trans_eq (by dsimp [E,T]; ring)
  have hS : |wmSH Y| ≤ 7*V := by
    have hgd : 1 ≤ (g:ℝ)*d := one_le_mul_of_one_le_of_one_le hg1 hd1
    have hY' : 2*Y ≤ 10*M := by
      have hYx : Y ≤ x+h := (div_le_self (Real.sqrt_nonneg _) hgd).trans (wmSqrt_le hy1)
      linarith [hx.2]
    exact (wmSH_bound hY hY').trans (by dsimp only [Z] at hVZ; linarith only [hVZ,hV])
  have hL : |L| ≤ 7*V := by
    have hxlog := Real.log_le_log (zero_lt_one.trans_le hx1) (by linarith [hx.2] : x ≤ 10*M)
    have hglog := Real.log_le_log (zero_lt_one.trans_le hg1) (by linarith : (g:ℝ) ≤ 10*M)
    have hdlog := Real.log_le_rpow_div hdR.le (by norm_num : (0:ℝ)<1/4)
    have hlow : -(7*V) ≤ L := by
      dsimp only [L,wmL]
      dsimp only [Z] at hVZ
      dsimp only [Q] at hVQ
      linarith only [Real.log_nonneg hx1,Real.one_half_lt_eulerMascheroniConstant,hglog,
        hdlog,hVQ,hVZ,hV]
    refine abs_le.mpr ⟨hlow,?_⟩
    dsimp only [L,wmL]
    dsimp only [Z] at hVZ
    linarith only [hxlog,Real.eulerMascheroniConstant_lt_two_thirds,Real.log_nonneg hg1,
      Real.log_nonneg hd1,hVZ,hV,hZ.trans hVZ]
  have hprod : |wmSH X*wmSH Y-L^2| ≤ 14*E*V := by
    rw [show wmSH X*wmSH Y-L^2 = (wmSH X-L)*wmSH Y+L*(wmSH Y-L) by ring]
    apply (abs_add_le ..).trans; rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hA hS (abs_nonneg _) hE)
      (mul_le_mul hL hA' (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have hmu : |wmMu d| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hpower : Real.sqrt (d:ℝ)*Q/(d:ℝ)^2 = (d:ℝ)^(-(5/4:ℝ)) := by
    rw [show -(5/4:ℝ) = (1/2+1/4)-2 by norm_num,Real.rpow_sub hdR,Real.rpow_add hdR,Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  change |wmMu d/(d:ℝ)^2*wmSH X*wmSH Y - wmMu d/(d:ℝ)^2*L^2| ≤ _
  rw [show wmMu d/(d:ℝ)^2*wmSH X*wmSH Y - wmMu d/(d:ℝ)^2*L^2 =
    (wmMu d/(d:ℝ)^2)*(wmSH X*wmSH Y-L^2) by ring,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  apply (mul_le_mul (div_le_div_of_nonneg_right hmu (sq_nonneg _)) hprod (abs_nonneg _) (by positivity)).trans_eq
  change 1/(d:ℝ)^2*(14*E*V) = 14*(2*B+1)*Z*M^(-(1/4:ℝ))*Real.sqrt g*_
  rw [← hpower]
  dsimp only [V,E,T]; ring

private theorem wmDensity_error {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M x : ℝ} {h : ℕ}, 4 ≤ M → 1 ≤ h →
      (h:ℝ) ≤ M^(1/3:ℝ) → x ∈ Icc (M/2) (4*M) →
      |wmDensity h M x - wmMainReal h x| ≤ C*M^(-(1/4:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := wmTermError
  let e := δ/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D,hD,HD⟩ := divisor_card_le_rpow he
  let Zeta := ∑' d : ℕ, (d:ℝ)^(-(5/4:ℝ))
  have hsζ : Summable (fun d : ℕ => (d:ℝ)^(-(5/4:ℝ))) := Real.summable_nat_rpow.mpr (by norm_num)
  have hζ : 0 ≤ Zeta := tsum_nonneg fun _ => by positivity
  let C := 4*K*(1+Zeta)*D*(1+1/e)*(10:ℝ)^e
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M x h hM hh hh' hx
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hhM : (h:ℝ) ≤ M := hh'.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ M) (by norm_num : (1/3:ℝ) ≤ 1))
  let Z := 1 + Real.log (10*M)
  have hZ : 0 ≤ Z := by dsimp [Z]; linarith only [Real.log_nonneg (by linarith : 1 ≤ 10*M)]
  let B := K*Z*M^(-(1/4:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have H (g : ℕ) (hg : g ∈ h.divisors) :
      |(g:ℝ)⁻¹*((∑' d : ℕ, wmST x (x+h) g d)-(∑' d : ℕ, wmMT x g d))| ≤ B*Zeta := by
    have hg0 := Nat.pos_of_mem_divisors hg
    have hg1 : 1 ≤ (g:ℝ) := by exact_mod_cast hg0
    have hgM : (g:ℝ) ≤ M := (by exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hg) : (g:ℝ) ≤ h).trans hhM
    have hst : Summable (wmST x (x+h) g) := summable_of_ne_finset_zero
      (wmST_finite hx0 (by linarith [hx.2,Nat.cast_nonneg (α := ℝ) h] : x ≤ 4*M+h) hg0)
    have hmt := (wmMT_series x g).1
    have hE : |(∑' d : ℕ, wmST x (x+h) g d)-(∑' d : ℕ, wmMT x g d)| ≤ B*Real.sqrt g*Zeta := by
      rw [← hst.tsum_sub hmt,← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hst.sub hmt).norm).trans ?_
      apply ((hst.sub hmt).norm.tsum_le_tsum (g := fun d : ℕ =>
        B*Real.sqrt g*(d:ℝ)^(-(5/4:ℝ))) (fun d => ?_) (hsζ.mul_left _)).trans_eq (tsum_mul_left)
      exact HK hM hx hh' hg0 hgM
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (g:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
    have hgR : 0 < (g:ℝ) := Nat.cast_pos.mpr hg0
    calc (g:ℝ)⁻¹*(B*Real.sqrt g*Zeta) = (B*Zeta)*(Real.sqrt g/g) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hB hζ) ((div_le_one hgR).mpr (wmSqrt_le hg1))
  rw [wmDensity_eq hx0 hx.2,wmMainReal_eq hh,← mul_sub,← Finset.sum_sub_distrib,abs_mul]
  simp only [← mul_sub,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hsum := Finset.abs_sum_le_sum_abs (fun g : ℕ => (g:ℝ)⁻¹ * ((∑' d : ℕ, wmST x (x+h) g d)-
    (∑' d : ℕ, wmMT x g d))) h.divisors
  have hcard : (h.divisors.card:ℝ) ≤ D*M^e := (HD h hh).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hhM he.le) hD.le)
  have hlog : Z ≤ (1+1/e)*(10:ℝ)^e*M^e := by
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 10) hM0.le,mul_assoc] using
      wmLogBound (by linarith : 1 ≤ 10*M) he
  calc _ ≤ 4*∑ g ∈ h.divisors, B*Zeta :=
            mul_le_mul_of_nonneg_left (hsum.trans (Finset.sum_le_sum H)) (by norm_num)
    _ = 4*(h.divisors.card:ℝ)*(K*Z*M^(-(1/4:ℝ))*Zeta) := by simp [B]; ring
    _ ≤ 4*(D*M^e)*(K*((1+1/e)*(10:ℝ)^e*M^e)*M^(-(1/4:ℝ))*(1+Zeta)) := by gcongr; linarith
    _ = _ := by
      dsimp only [C]
      rw [show -(1/4:ℝ)+δ = e+e+(-(1/4:ℝ)) by dsimp [e]; ring,
        Real.rpow_add hM0,Real.rpow_add hM0]; ring

private lemma wmDensity_cont {M x : ℝ} (h : ℕ) (hx : 0 < x) :
    ContinuousAt (wmDensity h M) x := by
  have hw (g d : ℕ) (hg : 0 < g) (hd : 0 < d) {v : ℝ → ℝ} (hv : ContinuousAt v x) (hy : 0 < v x) :
      ContinuousAt (fun z => w0 (Real.log (((g:ℝ)*d)^2 / v z))) x :=
    w0_contDiff.continuous.continuousAt.comp ((continuousAt_const.div hv hy.ne').log (by dsimp; positivity))
  apply continuousAt_const.mul
  apply tendsto_finsetSum (wmTriples h M)
  rintro ⟨g,a,r⟩ hp
  obtain ⟨hg,ha,hr,hc⟩ := wmTriples_mem.mp hp
  exact continuousAt_const.mul ((hw g r (Nat.pos_of_mem_divisors hg) hr.1 continuousAt_id hx).mul
    (hw g a (Nat.pos_of_mem_divisors hg) ha.1 (continuousAt_id.add continuousAt_const) (by positivity)))

private lemma wmMainReal_cont (h : ℕ) {x : ℝ} (hx : 0 < x) : ContinuousAt (wmMainReal h) x := by
  have H := Real.continuousAt_log hx.ne'
  exact ((continuousAt_const.mul (H.pow 2)).add (continuousAt_const.mul H)).add continuousAt_const

private lemma wmPolynomial_cast (h : ℕ) (x : ℝ) :
    ((wmMainReal h x:ℝ):ℂ) = wmPolynomial h x := by simp [wmMainReal,wmPolynomial]

/-- The first Poisson zero mode has precisely the Estermann density, with a
uniform `M^(-1/4+δ)` error. No derivative loss and no dependence on `γ`. -/
theorem doublePoissonZeroSum_estermann (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℕ} {M γ A : ℝ} {W : ℝ → ℂ},
    1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ A → ContDiff ℝ 2 W →
    (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) → (∀ x, ‖W x‖ ≤ A) →
    ‖doublePoissonZeroSum h M γ W - ∫ x in (M/2)..(4*M),
      W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) *
        ((estermannC2 h : ℂ) * (Real.log x)^2 +
          (estermannC1 h : ℂ) * Real.log x + (estermannC0 h : ℂ))‖ ≤
      C*(A*M)*M^(-(1/4:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := wmDensity_error hδ
  refine ⟨4*K,by positivity,?_⟩
  intro h M γ A W hh hM hhM hA hW hs hWb
  have hM0 : 0 < M := by linarith
  have hab : M/2 ≤ 4*M := by linarith
  let F (x : ℝ) := W x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I)
  have HI (p : ℝ → ℝ) (hp : ∀ x : ℝ, 0 < x → ContinuousAt p x) :
      IntervalIntegrable (fun x => F x * (p x:ℂ)) volume (M/2) (4*M) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    exact (hW.continuous.continuousAt.mul (wmCis_smooth.continuous.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx0.ne'))).mul (Complex.continuous_ofReal.continuousAt.comp (hp x hx0))
  change ‖doublePoissonZeroSum h M γ W - ∫ x in (M/2)..(4*M), F x * wmPolynomial h x‖ ≤ _
  simp_rw [← wmPolynomial_cast]
  rw [wmZero_integral hM0 hW hs]
  change ‖(∫ x in (M/2)..(4*M), F x*(wmDensity h M x:ℂ)) -
    (∫ x in (M/2)..(4*M),F x*(wmMainReal h x:ℂ))‖ ≤ _
  rw [← intervalIntegral.integral_sub (HI _ (fun _ hx => wmDensity_cont h hx)) (HI _ (fun _ hx => wmMainReal_cont h hx))]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := M/2) (b := 4*M) (C := A*(K*M^(-(1/4:ℝ)+δ)))
    (f := fun x => F x*(wmDensity h M x:ℂ)-F x*(wmMainReal h x:ℂ)) (by
      intro x hx; rw [Set.uIoc_of_le hab] at hx
      rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      have hF : ‖F x‖ ≤ A := by simpa [F,norm_mul,Complex.norm_exp] using hWb x
      exact mul_le_mul hF (HK hM hh hhM ⟨hx.1.le,hx.2⟩) (abs_nonneg _) hA)
  refine hbd.trans ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*M-M/2)]
  calc _ ≤ A*(K*M^(-(1/4:ℝ)+δ))*(4*M) := by gcongr; linarith
    _ = _ := by ring

/-- Small-twist reduction of the original complex-power error to just the
nonzero Poisson modes. The weight supplied to those modes obeys `phaseCorr_weight`. -/
theorem perShiftOscWeil_small_reduction (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (M t A : ℝ) (W : ℝ → ℂ),
    1 ≤ h → 4 ≤ M → (h : ℝ) ≤ M ^ (1 / 3 : ℝ) → 4 ≤ t → 0 ≤ A →
    ContDiff ℝ 4 W → (∀ x : ℝ, x ∉ Icc (M/2) (4*M) → W x = 0) →
    (∀ k : ℕ, k ≤ 4 → ∀ x : ℝ, ‖iteratedDeriv k W x‖ ≤ A*M^(-(k:ℝ))) →
    t*(h:ℝ)/M < M^(1/4:ℝ) →
    ‖((∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊,
      ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) * W (m:ℝ) *
        ((((m:ℝ)+(h:ℝ))/(m:ℝ):ℝ):ℂ)^((t:ℂ)*Complex.I)) -
      ∫ x in (M/2)..(4*M), W x * ((((x+(h:ℝ))/x:ℝ):ℂ)^((t:ℂ)*Complex.I)) *
        ((estermannC2 h:ℂ)*(Real.log x)^2+(estermannC1 h:ℂ)*Real.log x+(estermannC0 h:ℂ))) -
      doublePoissonNonzeroSum h M (t*h) (fun x => W x * phaseCorr h t x)‖ ≤
        C*(A*M)*M^(-(1/4:ℝ)+δ) := by
  obtain ⟨K,hK,HK⟩ := doublePoissonZeroSum_estermann δ hδ
  refine ⟨K,hK,?_⟩
  intro h M t A W hh hM hhM ht hA hW hs hjet hreg
  let U (x : ℝ) := W x * phaseCorr h t x
  obtain ⟨_,_,Hw⟩ := phaseCorr_weight
  obtain ⟨hU,hUs,_⟩ := Hw (by linarith : 1 ≤ M) (Nat.cast_nonneg h) hhM (by linarith : 0 ≤ t)
    hreg hA hW hs hjet
  have hU2 : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hUb (x : ℝ) : ‖U x‖ ≤ A := by simpa [U,norm_mul] using hjet 0 (by omega) x
  let γ := t*(h:ℝ)
  have he (x : ℝ) (hx : 0 < x) :
      W x * ((((x+(h:ℝ))/x:ℝ):ℂ)^((t:ℂ)*Complex.I)) = U x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) :=
    phaseCorr_absorb (Nat.cast_nonneg _) hx t (W x)
  have hs' : (∑ m ∈ Finset.Icc 1 ⌊4*M⌋₊, ((m.divisors.card*(m+h).divisors.card:ℕ):ℂ) *
      W (m:ℝ) * ((((m:ℝ)+(h:ℝ))/(m:ℝ):ℝ):ℂ)^((t:ℂ)*Complex.I)) =
      doublePoissonZeroSum h M γ U + doublePoissonNonzeroSum h M γ U := by
    rw [← shiftedDivisor_eq_doublePoisson hh hM U hU2 hUs]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mul_assoc,he _ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1),← mul_assoc]
  have hij := intervalIntegral.integral_congr (μ := volume) (a := M/2) (b := 4*M)
    (f := fun x => W x * ((((x+(h:ℝ))/x:ℝ):ℂ)^((t:ℂ)*Complex.I)) * wmPolynomial h x)
    (g := fun x => U x * Complex.exp (((γ/x:ℝ):ℂ)*Complex.I) * wmPolynomial h x) (by
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact congrArg (fun z : ℂ => z * wmPolynomial h x) (he x (by linarith [hx.1])))
  change ‖(_ - ∫ x in (M/2)..(4*M),
    W x * ((((x+(h:ℝ))/x:ℝ):ℂ)^((t:ℂ)*Complex.I)) * wmPolynomial h x) - doublePoissonNonzeroSum h M γ U‖ ≤ _
  rw [hs',hij]
  convert HK (γ := γ) hh hM hhM hA hU2 hUs hUb using 1
  congr 1; abel

private lemma wmAPChar {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) {z : ℤ}
    (hz : ((g*r:ℕ):ℤ) ∣ z ∧ ((g*a:ℕ):ℤ) ∣ z+h) (k : ℤ) :
    eC ((k:ℝ)*(weilAPResidue h g a r:ℝ)/weilAPModulus g a r) =
      eC ((k:ℝ)*(z:ℝ)/weilAPModulus g a r) := by
  have hL : (weilAPModulus g a r:ℝ) ≠ 0 := by unfold weilAPModulus; positivity
  obtain ⟨b,hb⟩ := (weilAPResidue_iff hg hc z).mp hz
  have he : (z:ℝ) - (weilAPResidue h g a r:ℝ) = (weilAPModulus g a r:ℝ)*(b:ℝ) := by
    exact_mod_cast hb
  apply eC_eq_of_int_sub (k := -k*b)
  push_cast; field_simp [hL]; linear_combination -(k:ℝ)*he

/-- In the `s` orientation the character modulus is `a`. This formula is
valid even when `r>a`, so a smooth dyadic subdivision need not cut at `a=r`. -/
theorem weilAPFourierTerm_left {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    weilAPFourierTerm h g a r M γ W k =
      eC (-(k:ℝ)*((h/g:ℕ):ℝ)*(Nat.gcdA r a:ℝ)/a) *
        ∫ x in (M/2)..(4*M), weilAPKernel W γ h g a r x * eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
  let z : ℤ := (g:ℤ)*r*(-((h/g:ℕ):ℤ))*Nat.gcdA r a
  have hh : (h:ℤ) = g*((h/g:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg).symm
  have hb := Nat.gcd_eq_gcd_ab r a
  rw [hc.gcd_eq_one,Nat.cast_one] at hb
  have hz : ((g*r:ℕ):ℤ) ∣ z ∧ ((g*a:ℕ):ℤ) ∣ z+h := by
    refine ⟨⟨-((h/g:ℕ):ℤ)*Nat.gcdA r a,?_⟩,⟨((h/g:ℕ):ℤ)*Nat.gcdB r a,?_⟩⟩
    · simp only [z,Nat.cast_mul]; ring
    · simp only [z,Nat.cast_mul]; linear_combination hh + ((g:ℤ)*(h/g:ℕ))*hb
  rw [weilAPFourierTerm,wmAPChar hg hc hg0 ha hr hz]
  congr 2
  dsimp only [z,weilAPModulus]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg,Nat.cast_mul]
  field_simp

/-- In the dual `b` orientation the character modulus is `r` and the linear
Fourier phase is in `x+h`. Valid for every primitive pair, without a sharp cutoff. -/
theorem weilAPFourierTerm_right {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    weilAPFourierTerm h g a r M γ W k =
      eC ((k:ℝ)*((h/g:ℕ):ℝ)*(Nat.gcdA a r:ℝ)/r) *
        ∫ x in (M/2)..(4*M), weilAPKernel W γ h g a r x * eC (-((k:ℝ)*(x+h)/weilAPModulus g a r)) := by
  let z : ℤ := (g:ℤ)*a*((h/g:ℕ):ℤ)*Nat.gcdA a r-h
  have hh : (h:ℤ) = g*((h/g:ℕ):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg).symm
  have hb := Nat.gcd_eq_gcd_ab a r
  rw [hc.symm.gcd_eq_one,Nat.cast_one] at hb
  have hz : ((g*r:ℕ):ℤ) ∣ z ∧ ((g*a:ℕ):ℤ) ∣ z+h := by
    refine ⟨⟨-((h/g:ℕ):ℤ)*Nat.gcdB a r,?_⟩,⟨((h/g:ℕ):ℤ)*Nat.gcdA a r,?_⟩⟩
    · simp only [z,Nat.cast_mul]; linear_combination -hh - ((g:ℤ)*(h/g:ℕ))*hb
    · simp only [z,Nat.cast_mul]; ring
  have he : (k:ℝ)*(z:ℝ)/weilAPModulus g a r =
      (k:ℝ)*((h/g:ℕ):ℝ)*(Nat.gcdA a r:ℝ)/r + (-((k:ℝ)*h/weilAPModulus g a r)) := by
    dsimp only [z,weilAPModulus]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Nat.cast_mul]; field_simp; ring
  rw [weilAPFourierTerm,wmAPChar hg hc hg0 ha hr hz,he,eC_add,mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [mul_left_comm,← eC_add]
  congr 2; ring

private lemma wmInvChar {a r : ℕ} (ha : 0 < a) (hc : r.Coprime a) (l : ℤ) :
    eC ((l:ℝ)*(Nat.gcdA r a:ℝ)/a) = eC ((l:ℝ)*((r:ZMod a)⁻¹).val/a) := by
  let v : ℕ := ((r:ZMod a)⁻¹).val
  have hb := Nat.gcd_eq_gcd_ab r a
  rw [hc.gcd_eq_one,Nat.cast_one] at hb
  have h1 : (r:ZMod a)*(Nat.gcdA r a:ZMod a) = 1 := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,zero_mul,add_zero]
      using congrArg (fun z : ℤ => (z:ZMod a)) hb.symm
  have hu : IsUnit (r:ZMod a) := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have h2 : (Nat.gcdA r a:ZMod a) = (v:ZMod a) := hu.mul_left_cancel (h1.trans (ZMod.mul_val_inv hc).symm)
  have hd : (a:ℤ) ∣ (v:ℤ) - Nat.gcdA r a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa only [Int.cast_natCast] using h2)
  obtain ⟨j,hj⟩ := hd
  have he : (v:ℝ)-(Nat.gcdA r a:ℝ) = (a:ℝ)*(j:ℝ) := by exact_mod_cast hj
  change eC _ = eC ((l:ℝ)*(v:ℝ)/a)
  apply eC_eq_of_int_sub (k := -l*j)
  push_cast; field_simp; linear_combination -(l:ℝ)*he

/-- Unrestricted `s` orientation, expressed with the canonical inverse representative. -/
theorem weilAPFourierTerm_left_invVal {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    weilAPFourierTerm h g a r M γ W k =
      eC (-(k:ℝ)*((h/g:ℕ):ℝ)*((r:ZMod a)⁻¹).val/a) *
        ∫ x in (M/2)..(4*M), weilAPKernel W γ h g a r x * eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
  apply (weilAPFourierTerm_left hg hc hg0 ha hr M γ W k).trans
  have H := wmInvChar ha hc (-k*((h/g:ℕ):ℤ))
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast] at H
  exact congrArg (fun z : ℂ => z * ∫ x in (M/2)..(4*M),
    weilAPKernel W γ h g a r x * eC (-((k:ℝ)*x/weilAPModulus g a r))) H

/-- Unrestricted dual orientation, expressed with the canonical inverse representative. -/
theorem weilAPFourierTerm_right_invVal {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) (M γ : ℝ) (W : ℝ → ℂ) (k : ℤ) :
    weilAPFourierTerm h g a r M γ W k =
      eC ((k:ℝ)*((h/g:ℕ):ℝ)*((a:ZMod r)⁻¹).val/r) *
        ∫ x in (M/2)..(4*M), weilAPKernel W γ h g a r x * eC (-((k:ℝ)*(x+h)/weilAPModulus g a r)) := by
  apply (weilAPFourierTerm_right hg hc hg0 ha hr M γ W k).trans
  have H := wmInvChar hr hc.symm (k*((h/g:ℕ):ℤ))
  simp only [Int.cast_mul,Int.cast_natCast] at H
  exact congrArg (fun z : ℂ => z * ∫ x in (M/2)..(4*M),
    weilAPKernel W γ h g a r x * eC (-((k:ℝ)*(x+h)/weilAPModulus g a r))) H

/-- The only analytic input still needed after the first Poisson summation.
`W` here is the corrected weight and `γ=t*h` is the reciprocal-phase parameter. -/
def HasDoublePoissonNonzeroBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℕ) (M γ A : ℝ) (W : ℝ → ℂ),
    1 ≤ h → 64 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 0 ≤ γ → γ/M < M^(1/4:ℝ) → 0 ≤ A →
    ContDiff ℝ 4 W → (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) →
    (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W x‖ ≤ A*M^(-(k:ℝ))) →
    ‖doublePoissonNonzeroSum h M γ W‖ ≤ C*(A*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)

/-- This conclusion unfolds verbatim to the bridge's `HasPerShiftOscWeil`,
so a proof of the nonzero estimate is the entire remaining input to the glue. -/
theorem perShiftOscWeil_of_nonzero (H : HasDoublePoissonNonzeroBound) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (h : ℕ) (M t A : ℝ) (W : ℝ → ℂ),
    1 ≤ h → 4 ≤ M → (h:ℝ) ≤ M^(1/3:ℝ) → 4 ≤ t → 0 ≤ A →
    ContDiff ℝ 4 W → (∀ x, x ∉ Icc (M/2) (4*M) → W x = 0) →
    (∀ k : ℕ, k ≤ 4 → ∀ x, ‖iteratedDeriv k W x‖ ≤ A*M^(-(k:ℝ))) →
    ‖weilShiftError h M t W‖ ≤ C*(A*M)*M^(-(1/4:ℝ)+δ)*(1+t*(h:ℝ)/M) := by
  intro δ hδ
  obtain ⟨K₀,h₀,H₀⟩ := perShiftOscWeil_regimeZero δ hδ
  obtain ⟨K₁,h₁,H₁⟩ := perShiftOscWeil_small_reduction δ hδ
  obtain ⟨D,hD,HD⟩ := phaseCorr_weight
  obtain ⟨K,hK,HK⟩ := H δ hδ
  refine ⟨K₀+K₁+K*D,by positivity,?_⟩
  intro h M t A W hh hM hhM ht hA hW hs hj
  have hM0 : 0 < M := by linarith
  let γ := t*(h:ℝ)
  have hγ : 0 ≤ γ := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hg1 : 1 ≤ 1+γ/M := by linarith only [div_nonneg hγ hM0.le]
  let R := (A*M)*M^(-(1/4:ℝ)+δ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : 0 ≤ R*(1+γ/M) := mul_nonneg hR (zero_le_one.trans hg1)
  by_cases hr : M^(1/4:ℝ) ≤ γ/M ∨ M < 64
  · apply (H₀ h M t A W hh hM hhM ht hA hj hr).trans
    calc K₀*(A*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M) = K₀*(R*(1+γ/M)) := by dsimp [R]; ring
      _ ≤ (K₀+K₁+K*D)*(R*(1+γ/M)) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [h₁,mul_nonneg hK.le hD.le]) hR'
      _ = _ := by dsimp [R,γ]; ring
  · push Not at hr
    let U (x : ℝ) := W x * phaseCorr h t x
    obtain ⟨hU,hUs,hUj⟩ := HD (by linarith : 1 ≤ M) (Nat.cast_nonneg _) hhM (by linarith : 0 ≤ t)
      hr.1 hA hW hs hj
    have htail := HK h M γ (D*A) U hh hr.2 hhM hγ hr.1 (mul_nonneg hD.le hA) hU hUs hUj
    let N := doublePoissonNonzeroSum h M γ U
    have he : ‖weilShiftError h M t W-N‖ ≤ K₁*R := (H₁ h M t A W hh hM hhM ht hA hW hs hj hr.1).trans_eq
      (by dsimp only [R]; ring)
    have ht' : ‖N‖ ≤ (K*D)*(R*(1+γ/M)) := htail.trans_eq (by dsimp [R]; ring)
    calc ‖weilShiftError h M t W‖ = ‖(weilShiftError h M t W-N)+N‖ := by rw [sub_add_cancel]
      _ ≤ ‖weilShiftError h M t W-N‖+‖N‖ := norm_add_le ..
      _ ≤ (K₁*R)*(1+γ/M)+(K*D)*(R*(1+γ/M)) := add_le_add
        (he.trans (le_mul_of_one_le_right (mul_nonneg h₁.le hR) hg1)) ht'
      _ = (K₁+K*D)*(R*(1+γ/M)) := by ring
      _ ≤ (K₀+K₁+K*D)*(R*(1+γ/M)) := mul_le_mul_of_nonneg_right (by linarith) hR'
      _ = _ := by dsimp [R,γ]; ring

end

end HeathBrown1979
