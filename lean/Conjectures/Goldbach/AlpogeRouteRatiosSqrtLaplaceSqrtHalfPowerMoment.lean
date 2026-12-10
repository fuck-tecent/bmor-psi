import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorSharp
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMinorSharp
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanFiniteSieveBudget.Arithmetic

/-!
# The two-sided half-power moment

Use disjoint arcs of width 2Q²/(qX), the sharp approximations by team109
(b36fe260d and c9fd823bf), and the circle estimates of subfish-zhou
(GrhGoldbachExceptionDensity, bda6b09d2). The local window estimate of
fboostr (15ace6096) has error at most Q⁻². Each normalized Ramanujan
coefficient is bounded by one, so summing this error over q costs
only Q⁻¹. We use stardustlc666's FiniteRamanujan.arith (09b4598bb)
and sharper dyadic tail (aac717976), yaxin-lin's Fourier coefficient
(ac693f034), and adapt our signal energy argument from 1fa3c397a.
-/

open MeasureTheory Finset AddCircle GoldbachDensityCircle GoldbachDensity
open Conjectures.Goldbach

namespace HalfMoment
noncomputable section

def e (t : ℝ) := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
def z (b : ℝ) : ℂ := 1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I
def V (b : ℝ) : ℂ :=
  ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*z b^((-(3/2 : ℝ)) : ℂ)
def M (X : ℝ) (q : ℕ) (b : ℝ) := FiniteRamanujan.amp q * (X:ℂ) * V (X*b)
def P (Q : ℕ) := 2*(Q:ℝ)^2
def A (X : ℝ) (Q : ℕ) := arcModel X (P Q) Q (M X)
def w (X : ℝ) (n : ℕ) : ℂ :=
  Real.sqrt ((n:ℝ)/X) * ArithmeticFunction.vonMangoldt n * Real.exp (-(n:ℝ)/X)
def W (X : ℝ) := positiveFrequencySeries (w X)
def SS (N : ℕ) := 2*(∏' p : ℕ,
    if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1)*
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
def U (N : ℕ) := ∑ n ∈ range (N+1),
  Real.sqrt ((n:ℝ)*((N-n:ℕ):ℝ))/(N:ℝ)^2 *
    ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
def T (Q N : ℕ) := ∑ q ∈ Icc 1 Q, BinaryRamanujanEuler.a N q
def I (X : ℕ) := (Icc X (2*X)).filter (fun n => Even n)
def coeff (f : AddCircle (1:ℝ) → ℂ) (n : ℕ) := fourierCoeff (fun t => (f t)^2) (n:ℤ)
def g (y : ℝ) := y^2 * Real.exp (-y)
def window (y L : ℝ) := ∫ b in (-L)..L, (V b)^2 * e (-y*b)

private lemma z_re (b : ℝ) : (z b).re = 1 := by simp [z]
private lemma cont (X : ℝ) (q : ℕ) : Continuous (M X q) := by
  have h : Continuous (fun b => z (X*b)) := by unfold z; fun_prop
  have hh : ∀ b, z (X*b) ∈ Complex.slitPlane := fun b =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [z_re];norm_num))
  exact continuous_const.mul (continuous_const.mul (h.cpow continuous_const hh))

private lemma dom {X : ℝ} (hx : 0 < X) (q : ℕ) (b : ℝ) :
    ‖M X q b‖ ≤ ‖majorProfile X q b‖ := by
  have hz : 1 ≤ ‖z (X*b)‖ := (z_re _).symm.le.trans (Complex.re_le_norm _)
  have hv : ‖V (X*b)‖ ≤ (‖z (X*b)‖)⁻¹ := by
    rw [V, norm_mul, ← Complex.ofReal_neg, Complex.norm_cpow_real, Complex.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
    · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    · simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hz
        (show -(3/2:ℝ) ≤ -1 by norm_num)
  have he : majorProfile X q b = FiniteRamanujan.amp q * (X:ℂ) / z (X*b) := by
    have hn : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    unfold majorProfile FiniteRamanujan.amp z
    push_cast
    rw [show (X:ℂ)⁻¹-2*(Real.pi:ℂ)*b*Complex.I =
      (1-2*(Real.pi:ℂ)*(X*b)*Complex.I)/X by field_simp]
    rw [div_div_eq_mul_div]
  rw [M, he, norm_div, norm_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

private lemma energy_dom {X : ℝ} {Q : ℕ} (hx : 0 < X) (hsep : 2*P Q*Q < X) :
    (∫ t, ‖A X Q t‖^2 ∂haarAddCircle) ≤
      ∫ t, ‖arcModel X (P Q) Q (majorProfile X) t‖^2 ∂haarAddCircle := by
  have hp : 0 ≤ P Q := by unfold P; positivity
  have h1 := arcModel_memLp X (P Q) Q _ (cont X) 2
  have h2 := arcModel_memLp X (P Q) Q _ (majorProfile_continuous hx) 2
  refine integral_mono h1.norm.integrable_sq h2.norm.integrable_sq fun t => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold A
  by_cases h : ∃ i ∈ majorArcIndices Q, |arcCoordinate i t| ≤ arcWidth X (P Q) i.1
  · obtain ⟨i,hi,hw⟩ := h
    rw [arcModel_eq_of_mem _ hx hp hsep t hi hw, arcModel_eq_of_mem _ hx hp hsep t hi hw]
    exact dom hx _ _
  · push Not at h
    rw [arcModel_eq_zero_of_not_mem _ t h, norm_zero]
    exact norm_nonneg _

private lemma rescale {X : ℝ} (hx : 0 < X) (R : ℝ) (q n : ℕ) :
    (∫ t : ℝ in -(arcWidth X R q)..arcWidth X R q,
      fourier (-(n:ℤ)) (t : AddCircle (1:ℝ)) * M X q t ^ 2) =
    FiniteRamanujan.amp q ^ 2 * ((X:ℂ)*window ((n:ℝ)/X) (R/q)) := by
  let H (b : ℝ) := V b ^ 2 * e (-((n:ℝ)/X)*b)
  let r := arcWidth X R q
  have hr : X*r = R/q := by
    dsimp only [r, arcWidth]
    rw [← div_div, mul_div_cancel₀ _ hx.ne']
  calc
    _ = ∫ t in (-r)..r, (FiniteRamanujan.amp q ^ 2 * (X:ℂ)^2)*H (X*t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [H,M]
      have h : fourier (-(n:ℤ)) (t : AddCircle (1:ℝ)) = e (-((n:ℝ)/X)*(X*t)) := by
        rw [fourier_coe_apply, e, show -((n:ℝ)/X)*(X*t) = -(n:ℝ)*t by field_simp]
        push_cast
        congr 1
        ring
      rw [h]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left H hx.ne', mul_neg, hr, Complex.real_smul,
        Complex.ofReal_inv]
      change _ * ((X:ℂ)⁻¹*window _ _) = _
      have hn : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp

private lemma a_bound (n q : ℕ) (hq : 0 < q) : ‖(BinaryRamanujanEuler.a n q : ℂ)‖ ≤ 1 := by
  let S := (range q).filter (fun a => a.Coprime q)
  have hs : S.card = q.totient := by
    simpa only [S,Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : (0:ℝ) < q.totient := zero_lt_one.trans_le ht
  rw [← FiniteRamanujan.arith, norm_mul, norm_pow]
  have h₁ : ‖∑ a ∈ S, fourier (-(n:ℤ)) (arcCenter (q,a) : AddCircle (1:ℝ))‖ ≤
      (q.totient:ℝ) := by
    refine (norm_sum_le ..).trans ?_
    simp [hs]
  have h₂ : ‖FiniteRamanujan.amp q‖ ≤ 1/(q.totient:ℝ) := by
    rw [FiniteRamanujan.amp, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_moebius_le q) hp.le
  calc
    _ ≤ (q.totient:ℝ)*(1/(q.totient:ℝ))^2 :=
      mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg _) hp.le
    _ = 1/(q.totient:ℝ) := by field_simp
    _ ≤ 1 := div_le_self zero_le_one ht

private lemma model_error {X : ℝ} {Q : ℕ} (hx : 0 < X) (hQ : 0 < Q)
    (hsep : 2*P Q*Q < X) (n : ℕ) :
    ‖coeff (A X Q) n - (X:ℂ)*(↑(T Q n * (Real.pi/8)*g (n/X)) : ℂ)‖ ≤ X/(Q:ℝ) := by
  let y := (n:ℝ)/X
  let v := (Real.pi/8)*g y
  have hp : 0 ≤ P Q := by unfold P; positivity
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by positivity
  have hsum : coeff (A X Q) n =
      ∑ q ∈ Icc 1 Q, (BinaryRamanujanEuler.a n q : ℂ)*((X:ℂ)*window y (P Q/q)) := by
    unfold coeff A
    rw [arcModel_square_coeff _ _ _ _ (cont X) hx hp hsep, sum_arcIndices]
    apply sum_congr rfl
    intro q _
    simp only [rescale hx, ← sum_mul, ← mul_assoc]
    rw [FiniteRamanujan.arith]
  have hmain : (X:ℂ)*(↑(T Q n * (Real.pi/8)*g (n/X)) : ℂ) =
      ∑ q ∈ Icc 1 Q, (BinaryRamanujanEuler.a n q : ℂ)*((X:ℂ)*v) := by
    rw [← sum_mul, ← Complex.ofReal_sum]
    unfold T v y
    push_cast
    ring
  rw [hsum,hmain,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, X*(1/(Q:ℝ)^2) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
      have hpos : (0:ℝ) < q := by positivity
      have hl : (Q:ℝ) ≤ P Q/q := by
        rw [le_div_iff₀ hpos]
        unfold P
        have h' : (q:ℝ) ≤ Q := by exact_mod_cast h₂
        nlinarith only [mul_le_mul_of_nonneg_left h' hq0.le, sq_nonneg (Q:ℝ)]
      have hw : ‖window y (P Q/q) - (v:ℂ)‖ ≤ 1/(Q:ℝ)^2 := by
        have h := AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow y (P Q/q)
          (by dsimp only [y]; positivity) (hq1.trans hl)
        have hv : v = Real.pi*y^2*Real.exp (-y)/8 := by unfold v g; ring
        rw [hv]
        exact h.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_of_nonneg hx.le]
      exact (mul_le_of_le_one_left (by positivity) (a_bound n q h₁)).trans
        (mul_le_mul_of_nonneg_left hw hx.le)
    _ = _ := by rw [sum_const, nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]; field_simp

def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

structure Scale (X : ℝ) (Q : ℕ) : Prop where
  large : 256 ≤ X
  pos : 0 < Q
  upper : (Q:ℝ) ≤ X^(1/4:ℝ)/4
  lower : X^(1/4:ℝ) ≤ 8*(Q:ℝ)
  sq : (Q:ℝ)^2 ≤ X
  le : (Q:ℝ) ≤ X
  sep : 2*P Q*Q < X
  width : 4*P Q ≤ Real.sqrt X

private lemma choose_scale {X : ℝ} (hx : 256 ≤ X) : ∃ Q : ℕ, Scale X Q := by
  let R := X^(1/4:ℝ)
  have hx0 : 0 < X := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hr2 : R^2 = Real.sqrt X := by
    unfold R
    rw [← Real.rpow_mul_natCast hx0.le, Real.sqrt_eq_rpow]
    norm_num
  have hr4 : R^4 = X := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hr2, Real.sq_sqrt hx0.le]
  have h4 : 4 ≤ R := by
    by_contra! hl
    linarith only [hr4, hx, pow_lt_pow_left₀ hl hr.le (by decide : (4:ℕ) ≠ 0)]
  let Q := ⌊R/4⌋₊
  have hq : 0 < Q := Nat.floor_pos.mpr (by linarith)
  have hq1 : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hq2 : (Q:ℝ) ≤ R/4 := Nat.floor_le (by positivity)
  have hl : R ≤ 8*(Q:ℝ) := by
    have h : R/4 < (Q:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hw : 4*P Q ≤ Real.sqrt X := by
    unfold P
    rw [← hr2]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg Q) hq2 2]
  have hs : (Q:ℝ)^2 ≤ X := by
    have h : Real.sqrt X ≤ X := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
    unfold P at hw
    linarith
  have hle : (Q:ℝ) ≤ X := by nlinarith
  refine ⟨Q,hx,hq,hq2,hl,hs,hle,?_,hw⟩
  have hq3 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hq2 3
  unfold P
  rw [← hr4]
  nlinarith only [hq3, mul_le_mul_of_nonneg_right h4 (show 0 ≤ R^3 by positivity),
    show 0 < R^3 by positivity]

variable {X η : ℝ} {Q : ℕ}

private lemma save_quarter (h : Scale X Q) (he : 0 ≤ η) :
    (Q:ℝ)^(-1+η) ≤ 8*X^(-1/4+η) := by
  have hx : 0 < X := by linarith [h.large]
  have hq : (0:ℝ) < Q := by exact_mod_cast h.pos
  rw [Real.rpow_add hq, Real.rpow_neg hq.le, Real.rpow_one,
    show (-1/4:ℝ) = -(1/4) by ring, Real.rpow_add hx, Real.rpow_neg hx.le, ← mul_assoc]
  apply mul_le_mul _ (Real.rpow_le_rpow hq.le h.le he) (by positivity) (by positivity)
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hq (by positivity),one_mul]
  exact h.lower

private lemma W_lift (X t : ℝ) :
    W X (t:AddCircle (1:ℝ)) = ∑' n : ℕ, w X n*e (t*n) := by
  apply tsum_congr
  intro n
  rw [fourier_coe_apply,e]
  push_cast
  congr 2
  ring

private lemma minor_lift (h : Scale X Q) (t : ℝ)
    (hn : ∀ i ∈ majorArcIndices Q,
      arcWidth X (P Q) i.1 < |arcCoordinate i (t:AddCircle (1:ℝ))|) :
    ∀ (q : ℕ) (a : ℤ), 0 < q → q ≤ Q → a.natAbs.Coprime q →
      2*(Q:ℝ)/X < |t-(a:ℝ)/q| := by
  intro q a hq hqQ ha
  have hx : 0 < X := by linarith [h.large]
  have hp : 0 ≤ P Q := by unfold P; positivity
  have hi : (0:ℤ) < q := by exact_mod_cast hq
  let r := (a % (q:ℤ)).natAbs
  have hr : (r:ℤ) = a % q := Int.natAbs_of_nonneg (Int.emod_nonneg a hi.ne')
  have hlt : r < q := by exact_mod_cast (hr.trans_lt (Int.emod_lt_of_pos a hi))
  have hc : r.Coprime q := by
    unfold Nat.Coprime
    rw [← Int.gcd_natCast_natCast, hr, Int.gcd_emod]
    simpa only [Int.gcd, Int.natAbs_natCast] using ha
  let i := (q,r)
  have hmem : i ∈ majorArcIndices Q := mem_majorArcIndices.mpr ⟨hq,hqQ,hlt,hc⟩
  let k := a/(q:ℤ)
  have hk : (r:ℝ) + (q:ℝ)*k = a := by
    exact_mod_cast (show (r:ℤ) + (q:ℤ)*k = a by rw [hr]; exact Int.emod_add_mul_ediv ..)
  have hqr : (0:ℝ) < q := by positivity
  have he : (t : AddCircle (1:ℝ)) = ((t-(a:ℝ)/q + arcCenter i : ℝ) : AddCircle (1:ℝ)) := by
    have hc' : t-(a:ℝ)/q + arcCenter i = t-k := by
      change t-(a:ℝ)/q+(r:ℝ)/q = _
      rw [← hk]
      field_simp
      ring
    rw [hc', AddCircle.coe_sub,
      show (((k:ℝ)) : AddCircle (1:ℝ)) = 0 from
        (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩, sub_zero]
  by_contra! hbad
  have hw : |t-(a:ℝ)/q| ≤ arcWidth X (P Q) q := by
    apply hbad.trans
    rw [arcWidth,P, div_le_div_iff₀ hx (by positivity)]
    have h' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
    nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ (Q:ℝ)*X by positivity)]
  have hcoord := arcCoordinate_of_lift (hw.trans_lt (arcWidth_lt_half hx hp h.sep hq hqQ)) he
  have hcontra := hn i hmem
  rw [hcoord] at hcontra
  exact hcontra.not_ge hw

private lemma uniform_error (hgrh : GRH) (he : 0 < η) (he' : η < 1/8) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X Q}, Scale X Q →
      ∀ t, ‖W X t - A X Q t‖ ≤ B*X^(3/4+η) := by
  obtain ⟨B,hB,H⟩ := AlpogeRouteRatiosSqrtLaplaceSqrtMajorSharp hgrh η he he'
  obtain ⟨C,hC,G⟩ := AlpogeRouteRatiosSqrtLaplaceSqrtMinorSharp hgrh η he he'
  refine ⟨B+9*C,by positivity,?_⟩
  intro X Q h t
  have hx : 0 < X := by linarith [h.large]
  have hp : 0 ≤ P Q := by unfold P; positivity
  have hr : (0:ℝ) < Q := by exact_mod_cast h.pos
  by_cases ht : ∃ i ∈ majorArcIndices Q, |arcCoordinate i t| ≤ arcWidth X (P Q) i.1
  · obtain ⟨i,hi,hw⟩ := ht
    obtain ⟨hq,hqQ,_,hrq⟩ := mem_majorArcIndices.mp hi
    have hi' : (i.1:ℝ) ≤ X^(1/4:ℝ)/4 := (Nat.cast_le.mpr hqQ).trans h.upper
    have hw' : |arcCoordinate i t| ≤ 1/(4*(i.1:ℝ)*Real.sqrt X) := by
      refine hw.trans ?_
      have hj : (0:ℝ) < i.1 := by exact_mod_cast hq
      rw [arcWidth, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h.width
        (show 0 ≤ (i.1:ℝ)*Real.sqrt X by positivity),
        congrArg (fun a : ℝ => (i.1:ℝ)*a) (Real.sq_sqrt hx.le)]
    have heq : W X t = ∑' n : ℕ, w X n * e (((i.2:ℝ)/i.1+arcCoordinate i t)*n) := by
      rw [← W_lift,add_comm]
      exact congrArg (W X) (lift_arcCoordinate i t).symm
    rw [heq, A, arcModel_eq_of_mem _ hx hp h.sep t hi hw]
    refine (H X i.1 i.2 _ h.large hq hrq hi' hw').trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push Not at ht
    rw [A, arcModel_eq_zero_of_not_mem _ t ht, sub_zero]
    let r : ℝ := equivIco (1:ℝ) 0 t
    have hrt : (r:AddCircle (1:ℝ)) = t := coe_equivIco
    have hg := G X Q r (by linarith [h.large]) h.pos
      (minor_lift h r (by rw [hrt]; exact ht))
    have heq : W X t = ∑' n : ℕ,
        (↑(Real.sqrt ((n:ℝ)/X)*ArithmeticFunction.vonMangoldt n*Real.exp (-(n:ℝ)/X) : ℝ) : ℂ) *
          e (r*n) := by
      rw [← hrt, W_lift]
      simp only [w,Complex.ofReal_mul]
    rw [heq]
    refine hg.trans ?_
    have hh : X/(Q:ℝ)^(1-η) ≤ 8*X^(3/4+η) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hr.le, neg_sub, ← neg_add_eq_sub]
      refine (mul_le_mul_of_nonneg_left (save_quarter h he.le) hx.le).trans_eq ?_
      rw [mul_left_comm, show (3/4+η:ℝ) = 1+(-1/4+η) by ring,
        Real.rpow_add hx 1 (-1/4+η), Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hh hC.le, mul_nonneg hB.le
      (show 0 ≤ X^(3/4+η) by positivity)]

private lemma signal_energy (hx : 1 ≤ X) (hη : 0 < η) :
    Summable (fun n => ‖w X n‖) ∧
      (∫ t, ‖W X t‖^2 ∂haarAddCircle) ≤ ((η/2)⁻¹+4)^2*3*X^(1+η) := by
  have hx0 := zero_lt_one.trans_le hx
  have hw (n : ℕ) : ‖w X n‖ ≤ ‖mangoldtWeight (2*(X:ℝ)) n‖ := by
    have hl : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hz : 0 ≤ (n:ℝ)/X := by positivity
    have hs : Real.sqrt ((n:ℝ)/X) ≤ Real.exp ((n:ℝ)/(2*X)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      rw [sq, ← Real.exp_add, show (n:ℝ)/(2*X)+(n:ℝ)/(2*X)=(n:ℝ)/X by ring]
      linarith only [Real.add_one_le_exp ((n:ℝ)/X)]
    dsimp only [w]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg hl, Complex.norm_of_nonneg (Real.exp_pos _).le,
      GoldbachDensity.damped_norm]
    calc
      _ ≤ Real.exp ((n:ℝ)/(2*X))*ArithmeticFunction.vonMangoldt n*Real.exp (-(n:ℝ)/X) := by gcongr
      _ = _ := by
        rw [mul_comm _ (ArithmeticFunction.vonMangoldt n), mul_assoc, ← Real.exp_add,
          show (n:ℝ)/(2*X) + -(n:ℝ)/X = -(n:ℝ)/(2*X) by ring]
  have ht : 1 ≤ 2*X := by linarith
  have hs := mangoldtWeight_summable ht
  have hs' := hs.of_nonneg_of_le (fun n => norm_nonneg _) hw
  have hsq : Summable (fun n => ‖mangoldtWeight (2*X) n‖^2) := by
    have h := hs.mul_of_nonneg hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    simpa only [sq, Function.comp_def] using
      (h.comp_injective (show Function.Injective (fun n : ℕ => (n,n)) from fun _ _ h => (Prod.mk.inj h).1))
  refine ⟨hs', ?_⟩
  have hle (n : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (hw n) 2
  have ht' : 0 < η/2 := by positivity
  have hlog : Real.log (2*X)+2 ≤ ((η/2)⁻¹+4)*X^(η/2) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have ha := Real.log_le_rpow_div hx0.le ht'
    rw [div_eq_mul_inv] at ha
    linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2), ha, Real.one_le_rpow hx ht'.le]
  have he : (X^(η/2))^2 = X^η := by
    rw [← Real.rpow_mul_natCast hx0.le]; congr 1; ring
  rw [W, series_energy hs']
  refine ((hsq.of_nonneg_of_le (fun _ => sq_nonneg _) hle).tsum_le_tsum hle hsq).trans ?_
  rw [← series_energy hs]
  refine (mangoldt_series_energy ht).trans ?_
  calc
    _ ≤ (((η/2)⁻¹+4)*X^(η/2))^2 * (3*X) := by
      have hp := Real.log_nonneg ht
      have h : 2*X + 1 ≤ 3*X := by linarith
      gcongr
    _ = _ := by rw [mul_pow, he, Real.rpow_add hx0 1 η, Real.rpow_one]; ring

private lemma fourier_error (hgrh : GRH) (he : 0 < η) (he' : η < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Q}, Scale X Q → ∀ E : Finset ℕ,
      (∑ n ∈ E, ‖coeff (W X) n - coeff (A X Q) n‖^2)/X^3 ≤ C*X^(-1/2+3*η) := by
  obtain ⟨B,hB,HB⟩ := uniform_error hgrh he he'
  obtain ⟨D,hD,HD⟩ := major_model_energy he
  let J := ((η/2)⁻¹+4)^2*3
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨B^2*(2*(J+D)), by positivity, ?_⟩
  intro X Q h E
  have hx : 1 ≤ X := by linarith [h.large]
  have hx0 := zero_lt_one.trans_le hx
  obtain ⟨hs,hw⟩ := signal_energy hx he
  have ha := (energy_dom hx0 h.sep).trans (HD hx (by unfold P; positivity) h.le h.sep)
  have hf : MemLp (W X) 2 haarAddCircle :=
    (series_continuous hs).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : MemLp (A X Q) 2 haarAddCircle := arcModel_memLp _ _ _ _ (cont X) _
  have hsum : MemLp (fun t => W X t + A X Q t) 2 haarAddCircle := hf.add hg
  have hi : (∫ t, ‖W X t + A X Q t‖^2 ∂haarAddCircle) ≤ 2*(J+D)*X^(1+η) := by
    have h1 := hf.norm.integrable_sq
    have h2 := hg.norm.integrable_sq
    calc
      _ ≤ ∫ t, 2 * (‖W X t‖^2 + ‖A X Q t‖^2) ∂haarAddCircle := by
        refine integral_mono hsum.norm.integrable_sq ((h1.add h2).const_mul _) fun t => ?_
        change ‖W X t + A X Q t‖^2 ≤ 2*(‖W X t‖^2+‖A X Q t‖^2)
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (W X t) (A X Q t)) 2,
          sq_nonneg (‖W X t‖-‖A X Q t‖)]
      _ ≤ _ := by
        rw [integral_const_mul, integral_add h1 h2]
        unfold J
        linarith only [hw,ha]
  apply (div_le_iff₀ (by positivity)).2
  refine (finite_coefficient_error E _ _ hf hg (Filter.Eventually.of_forall (HB h))).trans ?_
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq ?_
  have hpow : (X^(3/4+η))^2*X^(1+η) = X^(-1/2+3*η)*X^3 := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0,
      ← Real.rpow_natCast X 3, ← Real.rpow_add hx0]
    congr 1
    ring
  rw [mul_pow]
  linear_combination (B^2*(2*(J+D))) * hpow

def gap (X : ℝ) (Q n : ℕ) := ‖coeff (W X) n - coeff (A X Q) n‖

private lemma recover {n : ℕ} (h : Scale X Q) (hn : X ≤ n) (hn' : (n:ℝ) ≤ 2*X) :
    (SS n*(Real.pi/8) - U n)^2 ≤ 2*(SS n - T Q n)^2 +
      (4 / (Real.exp (-2))^2) * ((gap X Q n)^2/X^2 + (1/(Q:ℝ))^2) := by
  have hx : 0 < X := by linarith only [h.large]
  have hq : (0:ℝ) < Q := by exact_mod_cast h.pos
  have hn0 : 0 < n := by exact_mod_cast (hx.trans_le hn)
  let y := (n:ℝ)/X
  have h₁ : 1 ≤ y := (one_le_div hx).mpr hn
  have h₂ : y ≤ 2 := (div_le_iff₀ hx).mpr hn'
  have hg : Real.exp (-2) ≤ g y := by
    refine (Real.exp_le_exp.mpr (neg_le_neg h₂)).trans ?_
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ h₁)
  let b := T Q n * (Real.pi/8)
  let r := Real.exp (-2)
  let a := (X:ℂ)*(↑(b*g y) : ℂ)
  have hc : coeff (W X) n = (↑(X*g y*U n) : ℂ) := by
    refine (AlpogeRouteRatiosSqrtLaplaceSqrtTargetCoefficient X hx n hn0).trans ?_
    apply congrArg Complex.ofReal
    change (n:ℝ)^2/X*Real.exp (-(n:ℝ)/X)*U n = _
    unfold g y
    rw [neg_div]
    field_simp
  have hnorm : ‖coeff (W X) n - a‖ = X*g y*|U n-b| := by
    unfold a
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show X*g y*U n-X*(b*g y)=X*g y*(U n-b) by ring, abs_mul, abs_of_pos
        (mul_pos hx ((Real.exp_pos _).trans_le hg))]
  have hb : r*|U n-b| ≤ gap X Q n / X + 1/Q := by
    apply le_of_mul_le_mul_left _ hx
    calc
      _ ≤ X * g y * |U n-b| := by rw [← mul_assoc]; gcongr
      _ = ‖coeff (W X) n - a‖ := hnorm.symm
      _ ≤ gap X Q n + X/Q := by
        rw [← sub_add_sub_cancel (coeff (W X) n) (coeff (A X Q) n) a]
        exact (norm_add_le ..).trans (add_le_add le_rfl (model_error hx h.pos h.sep n))
      _ = _ := by field_simp
  have hb' : (U n-b)^2 ≤ 2/r^2 * ((gap X Q n)^2/X^2 + (1/(Q:ℝ))^2) := by
    have hr : 0 < r := Real.exp_pos _
    have hb2 := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) hb 2
    rw [mul_pow, sq_abs] at hb2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← div_pow]
    nlinarith only [hb2, sq_nonneg (gap X Q n/X - 1/(Q:ℝ))]
  have hπ : ((SS n - T Q n)*(Real.pi/8))^2 ≤ (SS n-T Q n)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (by positivity) (by linarith [Real.pi_lt_four]))
  change _ ≤ _ + 4/r^2*_
  rw [show SS n*(Real.pi/8)-U n = (SS n-T Q n)*(Real.pi/8)-(U n-b) by unfold b;ring]
  rw [show (4:ℝ)/r^2 = 2*(2/r^2) by ring]
  linarith only [hπ,hb',sq_nonneg ((SS n-T Q n)*(Real.pi/8)+(U n-b))]

private lemma sum_bound {N : ℕ} (h : Scale (N:ℝ) Q) :
    (∑ n ∈ I N, (SS n*(Real.pi/8)-U n)^2)/(N:ℝ) ≤
      2*((∑ n ∈ I N, (SS n - T Q n)^2)/(N:ℝ)) +
      4/(Real.exp (-2))^2 * (((∑ n ∈ I N, gap N Q n ^ 2)/(N:ℝ)^3) +
        2*(1/(Q:ℝ))^2) := by
  let K := 4/(Real.exp (-2))^2
  have hx : 0 < (N:ℝ) := by linarith [h.large]
  have hn : 0 < N := by exact_mod_cast hx
  have hc : ((I N).card:ℝ) ≤ 2*(N:ℝ) := by
    have hh : (I N).card ≤ (Icc N (2*N)).card := card_filter_le _ _
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show (I N).card ≤ 2*N by omega)
  have hpt (n : ℕ) (hn : n ∈ I N) := recover (n:=n) h
    (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1)
    (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2)
  refine (div_le_div_of_nonneg_right (sum_le_sum hpt) hx.le).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← Finset.sum_div,
    sum_const, nsmul_eq_mul]
  calc
    _ ≤ (2*(∑ n ∈ I N, (SS n-T Q n)^2) +
          K*((∑ n ∈ I N, gap N Q n^2)/(N:ℝ)^2 + 2*(N:ℝ)*(1/(Q:ℝ))^2))/(N:ℝ) := by
      dsimp only [K]
      gcongr
    _ = _ := by dsimp only [K]; field_simp

private lemma tail_bound (he : 0 < η) (he' : η < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N Q : ℕ}, Scale N Q →
      ((∑ n ∈ I N, (SS n - T Q n)^2)/(N:ℝ)) ≤ C*(N:ℝ)^(-1/2+2*η) := by
  obtain ⟨C,hC,H⟩ := AlpogeRouteRatiosSqrtRamanujanSharperDyadicTail η he (by linarith)
  refine ⟨(C*9)^2, by positivity, ?_⟩
  intro N Q h
  have hx : 0 < (N:ℝ) := by linarith [h.large]
  have hn : 0 < N := by exact_mod_cast hx
  have hq : Q^2 ≤ N := by exact_mod_cast h.sq
  have hs : Real.sqrt ((∑ n ∈ I N, (SS n-T Q n)^2)/(N:ℝ)) ≤
      C*((Q:ℝ)^(-1+η)+(N:ℝ)^(-1/4+η)) := H N Q hn h.pos hq
  have h' : Real.sqrt ((∑ n ∈ I N, (SS n-T Q n)^2)/(N:ℝ)) ≤
      C*9*(N:ℝ)^(-1/4+η) := by
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [save_quarter h he.le]) hC.le
  have hh := (Real.sqrt_le_iff.mp h').2
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, show (-1/4+η)*((2:ℕ):ℝ) =
    -1/2+2*η by push_cast;ring] at hh
  exact hh

private lemma cutoff_bound (h : Scale X Q) :
    2*(1/(Q:ℝ))^2 ≤ 128*X^(-1/2:ℝ) := by
  have hx : 0 < X := by linarith [h.large]
  have hq : 1/(Q:ℝ) ≤ 8*X^(-1/4:ℝ) := by
    have ht := save_quarter h (show (0:ℝ) ≤ 0 from le_rfl)
    simpa only [add_zero,Real.rpow_neg (Nat.cast_nonneg Q),Real.rpow_one,one_div] using ht
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
  norm_num
  ring

def loss (N : ℕ) := (∑ n ∈ I N, (SS n*(Real.pi/8)-U n)^2)/(N:ℝ)

private lemma large_bound (hgrh : GRH) {ε : ℝ} (he : 0 < ε) (he' : ε < 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 256 ≤ (N:ℝ) → loss N ≤ C*(N:ℝ)^(-1/2+ε) := by
  let a := ε/4
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/8 := by unfold a; linarith
  obtain ⟨B,hB,HB⟩ := fourier_error hgrh ha ha'
  obtain ⟨D,hD,HD⟩ := tail_bound ha ha'
  let K := 4/(Real.exp (-2))^2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨2*D + K*(B+128), by positivity, ?_⟩
  intro N hN
  obtain ⟨Q,h⟩ := choose_scale hN
  have hx : 1 ≤ (N:ℝ) := by linarith
  let R := (N:ℝ)^(-1/2+ε)
  have htail : ((∑ n ∈ I N, (SS n-T Q n)^2)/(N:ℝ)) ≤ D*R := by
    refine (HD h).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a
    linarith
  have hgap : ((∑ n ∈ I N, gap N Q n^2)/(N:ℝ)^3) ≤ B*R := by
    refine (HB h (I N)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    apply Real.rpow_le_rpow_of_exponent_le hx
    unfold a
    linarith
  have hcut : 2*(1/(Q:ℝ))^2 ≤ 128*R := by
    exact (cutoff_bound h).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num))
  refine (sum_bound h).trans ?_
  calc
    _ ≤ 2*(D*R) + K*(B*R + 128*R) := by
      change _ + K * _ ≤ _
      gcongr
    _ = _ := by unfold R;ring

end
end HalfMoment

open HalfMoment

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtHalfPowerMoment : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let U := fun N : ℕ =>
      ∑ n ∈ Finset.range (N+1),
        Real.sqrt ((n : ℝ)*((N-n : ℕ) : ℝ))/(N : ℝ)^2 *
          ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n)
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2) →
    ∀ ε : ℝ, 0 < ε → ε < 1/8 →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (∑ N ∈ (Finset.Icc X (2*X)).filter (fun N => Even N),
          (SS N*(Real.pi/8)-U N)^2)/(X : ℝ) ≤ C*(X : ℝ)^(-1/2+ε)) := by

  intro _ _ _ hgrh ε he he'
  obtain ⟨C,hC,H⟩ := large_bound hgrh he he'
  let b (n : ℕ) := loss n/(n:ℝ)^(-1/2+ε)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (range 256) b
    ⟨0, Finset.mem_range.mpr (by decide)⟩
  refine ⟨max C (b m), lt_of_lt_of_le hC (le_max_left ..), ?_⟩
  intro n hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change loss n ≤ max C (b m)*(n:ℝ)^(-1/2+ε)
  rcases le_or_gt 256 n with h|h
  · exact (H n (by exact_mod_cast h)).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (by positivity))
  · apply (div_le_iff₀ (by positivity)).mp
    exact (hm n (mem_range.mpr h)).trans (le_max_right ..)
