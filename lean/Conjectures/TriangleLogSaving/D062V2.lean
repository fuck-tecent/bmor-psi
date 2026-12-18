import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.TriangleLogSaving.SD2V2

import Conjectures.TriangleLogSaving.D062V2.Density

/- The Cauchy-smoothed triangle as a convolution of signed local densities.
   The smoothed explicit formula converts the local density into a damped
   all-ordinate spectrum with uniformly bounded integral error.  Removing
   the two lower cutoffs uses the oscillatory primitive and a local mass
   estimate.  The beta integral gives the full double series; conjugate
   symmetry pairs the same signs, and exponential decay handles mixed signs.
   The pointwise estimate is uniform for X ≤ u ≤ X²+1 and 2u ≤ N. -/

section
/- The unit-window calculation adapts the Riemann-von Mangoldt subtraction
   from Conjectures.Goldbach.Backlund1918ZetaUnitIntervalZeroCount
   (CGandGameEngineLearner/goldbach-proofs, Apache-2.0).
   Here the analytic multiplicities are retained, not dropped.
   The local zero count and harmonic majorant are shared with S-D5-v2. -/
open Finset
open scoped ComplexConjugate

noncomputable section
namespace TriD062V2Local

def rho (y : ℝ) : ℂ := 1 / 2 + (y : ℂ) * Complex.I
def wt (y : ℝ) : ℝ := analyticOrderNatAt riemannZeta (rho y)

lemma wt_nonneg (y : ℝ) : 0 ≤ wt y := Nat.cast_nonneg _

lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

def good (Y : ℝ) (S : Finset ℝ) : Prop :=
  ∀ y ∈ S, 10 ≤ y ∧ y ≤ Y ∧ riemannZeta (rho y) = 0

lemma good.subset {Y : ℝ} {S U : Finset ℝ} (h : good Y S) (hu : U ⊆ S) :
    good Y U := fun y hy => h y (hu hy)

lemma zero_of_mult {y : ℝ} (hm : 0 < analyticOrderNatAt riemannZeta (rho y)) :
    riemannZeta (rho y) = 0 := by
  by_contra h
  have hne : rho y ≠ 1 := by
    intro he
    have := congrArg Complex.re he
    rw [rho_re, Complex.one_re] at this
    norm_num at this
  have ho := (analyticOn_riemannZeta _ hne).analyticOrderAt_eq_zero.mpr h
  simp [analyticOrderNatAt, ho] at hm

set_option maxHeartbeats 800000 in
lemma unit_bound {Y : ℝ} (hY : 6 ≤ Real.log Y) {S : Finset ℝ} (hS : good Y S)
    (a : ℝ) (ha : ∀ y ∈ S, a ≤ y ∧ y ≤ a + 1) :
    ∑ y ∈ S, wt y ≤ 100 * Real.log Y := by
  classical
  by_cases hs : S.Nonempty
  · let T := max 10 a
    have hT : 10 ≤ T := le_max_left _ _
    obtain ⟨z, hz⟩ := hs
    have hTY : T ≤ Y := (max_le (hS z hz).1 (ha z hz).1).trans (hS z hz).2.1
    have hlogTY := Real.log_le_log (by linarith : 0 < T) hTY
    have hc_ge12 : (12 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have he1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
      nlinarith
    obtain ⟨Zhi, hZhimem, hZhibd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+1) (by linarith)
    obtain ⟨Zlo, hZlomem, hZlobd⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T-1) (by linarith)
    have hsub : Zlo ⊆ Zhi := by
      intro s hs'
      obtain ⟨h1,h2,h3,h4,h5⟩ := (hZlomem s).mp hs'
      exact (hZhimem s).mpr ⟨h1,h2,h3,by linarith,h5⟩
    have hSS : S.image rho ⊆ Zhi \ Zlo := by
      intro s hs'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hs'
      obtain ⟨hy1, _, hy3⟩ := hS y hy
      have hyv : T ≤ y := max_le hy1 (ha y hy).1
      have hyu : y ≤ T + 1 := (ha y hy).2.trans (add_le_add_left (le_max_right _ _) _)
      rw [mem_sdiff, hZhimem, hZlomem, rho_re, rho_im]
      refine ⟨⟨by norm_num, by norm_num, by linarith, hyu, hy3⟩, ?_⟩
      intro h
      linarith [h.2.2.2.1]
    have hinj : Function.Injective rho := by
      intro x y h
      simpa only [rho_im] using congrArg Complex.im h
    have hsum_diff : ∑ y ∈ S, wt y ≤
        ((∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) -
        ((∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by
      have h1 := sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hSS
      rw [sum_image hinj.injOn] at h1
      have h2 : (∑ y ∈ S, analyticOrderNatAt riemannZeta (rho y)) +
          ∑ r ∈ Zlo, analyticOrderNatAt riemannZeta r ≤
          ∑ r ∈ Zhi, analyticOrderNatAt riemannZeta r := by
        exact (Nat.add_le_add_right h1 _).trans_eq (sum_sdiff hsub)
      rw [le_sub_iff_add_le]
      unfold wt
      exact_mod_cast h2
    set c : ℝ := 2 * Real.pi * Real.exp 1
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hMdiff : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
        ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) ≤ Real.log (T + 1) + 1 := by
      have hlog_eq : Real.log ((T + 1) / c) - Real.log ((T - 1) / c) = Real.log ((T + 1) / (T - 1)) := by
        rw [← Real.log_div (ne_of_gt (div_pos (by linarith) hc_pos)) (ne_of_gt (div_pos (by linarith) hc_pos))]
        congr 1; field_simp [hc_pos.ne']
      have hlog_rat : Real.log ((T + 1) / (T - 1)) ≤ 2 / (T - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < T + 1) (by linarith : 0 < T - 1))
        have h2 : (T + 1) / (T - 1) - 1 = 2 / (T - 1) := by field_simp [show T - 1 ≠ 0 by linarith]; ring
        linarith
      have hid : ((T + 1) / (2 * Real.pi)) * Real.log ((T + 1) / c) -
          ((T - 1) / (2 * Real.pi)) * Real.log ((T - 1) / c) =
          (2 * Real.log ((T + 1) / c) + (T - 1) * (Real.log ((T + 1) / c) - Real.log ((T - 1) / c))) /
            (2 * Real.pi) := by ring
      rw [hid, hlog_eq]
      have hterm1 : Real.log ((T + 1) / c) ≤ Real.log (T + 1) :=
        Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
      have hterm2 : (T - 1) * Real.log ((T + 1) / (T - 1)) ≤ 2 := by
        have hm := mul_le_mul_of_nonneg_left hlog_rat (by linarith : 0 ≤ T - 1)
        have hcancel : (T - 1) * (2 / (T - 1)) = 2 := by field_simp [show T - 1 ≠ 0 by linarith]
        linarith
      have hnum : 2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1)) ≤
          2 * Real.log (T + 1) + 2 := by linarith
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hlog_nn : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
      calc (2 * Real.log ((T + 1) / c) + (T - 1) * Real.log ((T + 1) / (T - 1))) / (2 * Real.pi)
          ≤ (2 * Real.log (T + 1) + 2) / (2 * Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * Real.log (T + 1) + 2) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) h2pi
        _ = Real.log (T + 1) + 1 := by ring
    have hlog_hi : Real.log (T + 1) ≤ 2 * Real.log T := by
      have hsq : T + 1 ≤ T ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h1; norm_num at h1; exact h1
    have hlog_lo : Real.log (T - 1) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
    have hup := (abs_le.mp hZhibd).2
    have hlo := (abs_le.mp hZlobd).1
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    linarith




def zeros (S : Finset ℝ) : Prop := ∀ y ∈ S, 0 < y ∧ riemannZeta (rho y) = 0

lemma zeros.subset {S T : Finset ℝ} (h : zeros S) (hs : T ⊆ S) : zeros T :=
  fun y hy => h y (hs hy)

lemma base_count {S : Finset ℝ} (h : zeros S) (hs : ∀ y ∈ S, y ≤ 11) :
    ∑ y ∈ S, wt y ≤ 10 := by
  obtain ⟨Z,hZ,hm⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit 11 (by norm_num)
  have hss : S.image rho ⊆ Z := by
    intro s hmem
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hmem
    rw [hZ,rho_re,rho_im]
    exact ⟨by norm_num,by norm_num,(h y hy).1,hs y hy,(h y hy).2⟩
  have hinj : Function.Injective rho := by
    intro x y he
    simpa only [rho_im] using congrArg Complex.im he
  have hsum := sum_le_sum_of_subset (f := analyticOrderNatAt riemannZeta) hss
  rw [sum_image hinj.injOn] at hsum
  have hr : ∑ y ∈ S, wt y ≤ ((∑ r ∈ Z, analyticOrderNatAt riemannZeta r : ℕ) : ℝ) := by
    unfold wt
    exact_mod_cast hsum
  have hlog : Real.log (11 / (2*Real.pi*Real.exp 1)) ≤ 0 := by
    apply Real.log_nonpos (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three,Real.exp_one_gt_two]
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 11 / (2*Real.pi)) hlog
  linarith [(abs_le.mp hm).2, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11)]

lemma interval_count {S : Finset ℝ} (h : zeros S) (n : ℕ)
    (hs : ∀ y ∈ S, y < (n:ℝ)+1)
    (a : ℝ) (ha : ∀ y ∈ S, a ≤ y ∧ y ≤ a+1) :
    ∑ y ∈ S, wt y ≤ 1300 * Real.log ((n:ℝ)+2) := by
  have hl : 1/2 ≤ Real.log ((n:ℝ)+2) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ n+2 by simp)]
  by_cases h10 : 10 ≤ a
  · let Y := Real.exp 6 * ((n:ℝ)+2)
    have hY : Real.log Y = 6 + Real.log ((n:ℝ)+2) := by
      unfold Y
      rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    have hS : good Y S := by
      intro y hy
      refine ⟨h10.trans (ha y hy).1,?_,(h y hy).2⟩
      have he := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 6)
      unfold Y
      exact (show y ≤ (n:ℝ)+2 by linarith [hs y hy]).trans
        (le_mul_of_one_le_left (by positivity) he)
    linarith [unit_bound (by linarith : 6 ≤ Real.log Y) hS a ha]
  · have h11 : ∀ y ∈ S, y ≤ 11 := by
      intro y hy
      linarith [(ha y hy).2]
    linarith [base_count h h11]

lemma exp_harmonic (u N : ℕ) (hu : 0 < u) :
    ∑ n ∈ range N, Real.exp (-(n:ℝ)/u)/((n:ℝ)+1) ≤
    2 * (1 + Real.log (u:ℝ)) := by
  let f := fun n : ℕ => 1/((n:ℝ)+1)
  have hf : ∀ n : ℕ, 0 ≤ f n := by intro n; unfold f; positivity
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u from hu)
  have he (n : ℕ) : Real.exp (-(n:ℝ)/u)/((n:ℝ)+1) ≤ 2 * (f n - f (u+n)) := by
    have hx := Real.add_one_le_exp ((n:ℝ)/u)
    rw [neg_div,Real.exp_neg]
    have h1 : (Real.exp ((n:ℝ)/u))⁻¹ ≤ ((n:ℝ)/u + 1)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hx
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    unfold f
    push_cast
    rw [show ((n:ℝ)/u+1)⁻¹ = (u:ℝ)/(n+u) by field_simp]
    field_simp
    nlinarith
  have ht : ∑ i ∈ range N, f i - ∑ i ∈ range N, f (u+i) ≤ ∑ i ∈ range u, f i := by
    have hl : ∑ i ∈ range N, f i ≤ ∑ i ∈ range (u+N), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hf i)
    rw [sum_range_add] at hl
    linarith
  have hhar : ∑ i ∈ range u, f i = (harmonic u:ℝ) := by
    simp [harmonic,f,one_div]
  refine (sum_le_sum (fun n (_ : n ∈ range N) => he n)).trans ?_
  rw [← mul_sum,sum_sub_distrib]
  linarith [harmonic_le_one_add_log u]

lemma log_ge_one {X : ℕ} (hx : 3 ≤ X) : 1 ≤ Real.log (X:ℝ) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3:ℝ) ≤ X := by exact_mod_cast hx
  linarith [Real.exp_one_lt_d9]

lemma log_absorb {X : ℕ} (hx : 3 ≤ X) (n : ℕ) :
    Real.log ((n:ℝ)+2) ≤ (4 * Real.log (X:ℝ)) * Real.exp ((n:ℝ)/(4*(X:ℝ)^4)) := by
  let U := (X:ℝ)^4
  have hu : 2 ≤ U := by
    have hx3 : (3:ℝ) ≤ X := by exact_mod_cast hx
    exact le_trans (by norm_num : (2:ℝ) ≤ 3^4) (pow_le_pow_left₀ (by norm_num) hx3 _)
  have hu0 : 0 < U := by linarith
  have hl : Real.log U = 4 * Real.log (X:ℝ) := by
    unfold U
    rw [Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+2)/U by positivity)
  rw [Real.log_div (by positivity) (by positivity),hl] at h1
  have h2 : ((n:ℝ)+2)/U-1 ≤ n/U := by field_simp; linarith
  have h3 : (n:ℝ)/U ≤ (4 * Real.log (X:ℝ)) * ((n:ℝ)/(4*U)) := by
    field_simp
    nlinarith [log_ge_one hx]
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n:ℝ)/(4*U)))
    (show 0 ≤ 4 * Real.log (X:ℝ) by linarith [log_ge_one hx])
  change _ ≤ (4 * Real.log (X:ℝ)) * Real.exp ((n:ℝ)/(4*U))
  linarith




end TriD062V2Local
end
end

section
open MeasureTheory TriD062V2Local
open scoped ComplexConjugate
noncomputable section
namespace TriD062V2Proof

def alpha (U y : ℝ) : ℂ := (wt y:ℂ) * (Real.exp (-|y|/U):ℂ)

def Z (U x : ℝ) : ℂ := ∑' y : ℝ, alpha U y * (x:ℂ)^(rho y - 1)

def Q (U u : ℝ) (p : ℝ × ℝ) : ℂ :=
  alpha U p.1 * alpha U p.2 * (u:ℂ)^(rho p.1 + rho p.2) *
  (Complex.Gamma (rho p.1) * Complex.Gamma (rho p.2) /
    Complex.Gamma (1 + rho p.1 + rho p.2))

def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

def pairC (U : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((mult p.1 * mult p.2:ℕ):ℂ)*(Real.exp (-(p.1+p.2)/U):ℂ)*
      Complex.Gamma (rho p.1)*Complex.Gamma (rho p.2)/Complex.Gamma (1+rho p.1+rho p.2)
  else 0

def e (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))

def F (U u : ℝ) : ℂ := ∑' p : ℝ × ℝ, pairC U p * e ((p.1+p.2) * Real.log u)

lemma rho_neg (y : ℝ) : rho (-y) = conj (rho y) := by
  simp [rho,map_ofNat]

/- The multiplicity symmetry follows the derivative criterion also used in
Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven (Apache-2.0). -/
lemma mult_neg (y : ℝ) : mult (-y) = mult y := by
  have hsymm (n : ℕ) : conj ∘ iteratedDeriv n riemannZeta ∘ conj = iteratedDeriv n riemannZeta := by
    induction n with
    | zero => funext s; simp
    | succ n ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
  have hz (v : ℝ) : AnalyticAt ℂ riemannZeta (rho v) := by
    apply analyticOn_riemannZeta
    intro he
    have h := congrArg Complex.re he
    rw [rho_re, Complex.one_re] at h
    norm_num at h
  suffices h : analyticOrderAt riemannZeta (rho (-y)) = analyticOrderAt riemannZeta (rho y) by
    simp only [mult, analyticOrderNatAt,h]
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hz _),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hz _),rho_neg]
  have hh (m : ℕ) : iteratedDeriv m riemannZeta (conj (rho y)) =
      conj (iteratedDeriv m riemannZeta (rho y)) := by
    simpa only [Function.comp_apply, Complex.conj_conj] using
      (congrFun (hsymm m) (conj (rho y))).symm
  simp [hh]

lemma wt_neg (y : ℝ) : wt (-y) = wt y := by
  exact congrArg Nat.cast (mult_neg y)

lemma alpha_neg (U y : ℝ) : alpha U (-y) = alpha U y := by
  simp [alpha,wt_neg]

lemma alpha_norm (U y : ℝ) : ‖alpha U y‖ = wt y * Real.exp (-|y|/U) := by
  simp only [alpha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg _), abs_of_pos (Real.exp_pos _)]

end TriD062V2Proof
end
end

section
open Finset TriD062V2Local
noncomputable section
namespace TriD062V2Proof

def fpos (y : ℝ) := if 0 < y then wt y / (1+y)^(3/2:ℝ) else 0

lemma fpos_nonneg (y : ℝ) : 0 ≤ fpos y := by
  unfold fpos
  split
  · exact div_nonneg (wt_nonneg y) (by positivity)
  · exact le_rfl

lemma unit_score (n : ℕ) :
    1300*Real.log ((n:ℝ)+2)/(1+(n:ℝ))^(3/2:ℝ) ≤
    10400 * (1/((n:ℝ)+1)^(5/4:ℝ)) := by
  have hlog := Real.log_le_rpow_div (show 0 ≤ (n:ℝ)+2 by positivity) (show (0:ℝ) < 1/4 by norm_num)
  have h1 : ((n:ℝ)+2)^(1/4:ℝ) ≤ (2*((n:ℝ)+1))^(1/4:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
  have h2 : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
  have h3 : 1300 * Real.log ((n:ℝ)+2) ≤ 10400 * ((n:ℝ)+1)^(1/4:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ ((n:ℝ)+1)^(1/4:ℝ) by positivity)]
  rw [add_comm 1 (n:ℝ),show (3/2:ℝ) = 1/4 + 5/4 by norm_num,Real.rpow_add (by positivity)]
  exact (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq (by field_simp)

theorem pos_sum : Summable (fun y : ℝ => if 0 < y then wt y / (1+y)^(3/2:ℝ) else 0) := by
  let q := fun n : ℕ => 10400 * (1/((n:ℝ)+1)^(5/4:ℝ))
  have hq : Summable q := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 5/4))
    simpa only [q,Nat.cast_add,Nat.cast_one] using hs.mul_left (10400:ℝ)
  change Summable fpos
  apply summable_of_sum_le (c:=∑' n, q n) fpos_nonneg
  intro U
  let S := U.filter (fun y => 0 < y ∧ 0 < analyticOrderNatAt riemannZeta (rho y))
  have hs : zeros S := by
    intro y hy
    obtain ⟨_,hp,hm⟩ := mem_filter.mp hy
    exact ⟨hp,zero_of_mult hm⟩
  have he : ∑ y ∈ S, fpos y = ∑ y ∈ U, fpos y := by
    apply sum_subset (filter_subset _ U)
    intro y hy hn
    unfold fpos
    split
    · rename_i hp
      have hm : analyticOrderNatAt riemannZeta (rho y) = 0 :=
        Nat.eq_zero_of_not_pos (fun h => hn (mem_filter.mpr ⟨hy,hp,h⟩))
      simp [wt,hm]
    · rfl
  rw [← he]
  let N := S.sup (fun y => ⌊y⌋₊) + 1
  have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range N := fun y hy =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun y => ⌊y⌋₊) hy))
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hq.sum_le_tsum (range N) (fun n _ => by unfold q; positivity))
  apply sum_le_sum
  intro n _
  let T := S.filter (fun y => ⌊y⌋₊ = n)
  have ht : zeros T := hs.subset (filter_subset _ _)
  have hv (y : ℝ) (hy : y ∈ T) : (n:ℝ) ≤ y ∧ y < (n:ℝ)+1 := by
    rw [← (mem_filter.mp hy).2]
    exact ⟨Nat.floor_le (ht y hy).1.le,Nat.lt_floor_add_one _⟩
  have hi := interval_count ht n (fun y hy => (hv y hy).2) n
    (fun y hy => ⟨(hv y hy).1,(hv y hy).2.le⟩)
  refine le_trans ?_ (unit_score n)
  refine le_trans ?_ (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (1+(n:ℝ))^(3/2:ℝ)))
  rw [sum_div]
  apply sum_le_sum
  intro y hy
  unfold fpos
  rw [ite_eq_left (ht y hy).1]
  exact div_le_div_of_nonneg_left (wt_nonneg _) (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith [(hv y hy).1]) (by norm_num))

end TriD062V2Proof
end
end

section
open TriD062V2Local

noncomputable section
namespace TriD062V2Proof

theorem even_sum (f : ℝ → ℝ) (hf : ∀ y, f (-y) = f y)
    (hs : Summable (fun y => if 0 < y then f y else 0)) :
    Summable f ∧ (∑' y, f y) = 2*(∑' y, if 0 < y then f y else 0) + f 0 := by
  let g := fun y : ℝ => if 0 < y then f y else 0
  have hg : Summable g := hs
  have hn : Summable (fun y : ℝ => g (-y)) := (Equiv.neg ℝ).summable_iff.mpr hg
  have hz : Summable (fun y : ℝ => if y = 0 then f y else 0) :=
    (hasSum_ite_eq (0:ℝ) (f 0)).summable.congr (by intro y; by_cases hy : y = 0 <;> simp [hy])
  have he (y : ℝ) : g y + g (-y) + (if y = 0 then f y else 0) = f y := by
    rcases lt_trichotomy y 0 with hy|hy|hy
    · simp [g, hf, hy,hy.not_gt,hy.ne]
    · simp [hy,g]
    · simp [g,hy,hy.not_gt,hy.ne']
  constructor
  · exact ((hg.add hn).add hz).congr he
  · calc
      _ = ∑' y : ℝ, (g y + g (-y) + (if y = 0 then f y else 0)) :=
        tsum_congr fun y => (he y).symm
      _ = _ := by
        rw [(hg.add hn).tsum_add hz, hg.tsum_add hn, tsum_ite_eq]
        have he' : (∑' y : ℝ, g (-y)) = ∑' y, g y := (Equiv.neg ℝ).tsum_eq g
        rw [he', two_mul]

theorem abs_sum : Summable (fun y : ℝ => wt y/(1+|y|)^(3/2:ℝ)) := by
  apply (even_sum _ (fun y => by simp [wt_neg]) ?_).1
  apply pos_sum.congr
  intro y
  by_cases h : 0 < y
  · simp [h,abs_of_pos h]
  · simp [h]

end TriD062V2Proof
end
end

section
open TriD062V2Local
noncomputable section
namespace TriD062V2Proof

theorem weight_square : Summable (fun y : ℝ => wt y/(1+|y|)^2) := by
  refine .of_nonneg_of_le (fun y => div_nonneg (wt_nonneg _) (by positivity)) ?_ abs_sum
  intro y
  apply div_le_div_of_nonneg_left (wt_nonneg _) (by positivity)
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (by norm_num)

theorem alpha_summable {U : ℝ} (hU : 1 ≤ U) : Summable (fun y => ‖alpha U y‖) := by
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (weight_square.mul_left ((2*U)^2))
  intro y
  rw [alpha_norm, neg_div, Real.exp_neg, ← div_eq_mul_inv,← mul_div_assoc, mul_comm ((2*U)^2)]
  have hU' : 0 < U := by linarith
  have h : 1 + |y| ≤ 2*U*Real.exp (|y|/(2*U)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
    rw [mul_add,mul_div_cancel₀ _ (by positivity : 2*U ≠ 0),mul_one]
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
    show |y|/(2*U)+|y|/(2*U) = |y|/U by ring] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (wt_nonneg _)

end TriD062V2Proof
end
end

section
open MeasureTheory TriD062V2Local
noncomputable section
namespace TriD062V2Proof

def win (v : ℝ) := Real.smoothTransition (2-16*v^2)

theorem win_smooth (n : ℕ) : ContDiff ℝ n win := by
  unfold win
  exact Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ n (fun v : ℝ => 2-16*v^2))

theorem win_spec (v : ℝ) : win (-v) = win v ∧ 0 ≤ win v ∧ win v ≤ 1 ∧
    (|v| ≤ 1/4 → win v = 1) ∧ (1/2 ≤ |v| → win v = 0) := by
  refine ⟨by simp [win],Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _,?_,?_⟩
  · intro hv
    apply Real.smoothTransition.one_of_one_le
    nlinarith [sq_abs v,abs_nonneg v]
  · intro hv
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_abs v]

theorem e_norm (x : ℝ) : ‖e x‖ = 1 := by
  simp [e,Complex.norm_exp]

theorem cpow_rho {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (x:ℂ)^(rho y-1) = e (y*Real.log x)/(Real.sqrt x:ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  unfold e
  rw [Complex.cpow_def_of_ne_zero hx', Complex.cpow_def_of_ne_zero hx',
    ← Complex.ofReal_log hx.le, ← Complex.exp_sub]
  congr 1
  unfold rho
  push_cast
  ring

def zFourier (W : ℝ → ℂ) (x y : ℝ) :=
  (mult y:ℂ)*W y*e (y*Real.log x)/(Real.sqrt x:ℂ)

theorem zFourier_alpha {x : ℝ} (hx : 0 < x) (U y : ℝ) :
    zFourier (fun y => (Real.exp (-|y|/U):ℂ)) x y = alpha U y * (x:ℂ)^(rho y-1) := by
  rw [cpow_rho hx]
  simp only [zFourier, alpha, wt, mult, Complex.ofReal_natCast,mul_div_assoc]

theorem zFourier_diff {W : ℝ → ℂ} {U C x : ℝ} (_hC : 0 < C) (hU : 1 ≤ U) (hx : 2 ≤ x)
    (hw : ∀ y : ℝ, ‖W y-(Real.exp (-|y|/U):ℂ)‖ ≤ C/(U*(1+|y|)^2)) :
    ∀ y : ℝ, ‖zFourier W x y - alpha U y * (x:ℂ)^(rho y-1)‖ ≤
      C/U * (wt y/(1+|y|)^2) := by
  intro y
  have hx' : 0 < x := by linarith
  have hu' : 0 < U := by linarith
  rw [← zFourier_alpha hx']
  unfold zFourier
  rw [← sub_div, ← sub_mul, ← mul_sub, norm_div, norm_mul,norm_mul,e_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_natCast]
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hwt : ((mult y : ℕ) : ℝ) = wt y := rfl
  rw [hwt]
  refine (div_le_self (mul_nonneg (wt_nonneg _) (norm_nonneg _)) hs).trans ?_
  exact (mul_le_mul_of_nonneg_left (hw y) (wt_nonneg _)).trans_eq (by field_simp)

theorem fourier_approx {W : ℝ → ℂ} {U C x : ℝ} (hC : 0 < C) (hU : 1 ≤ U) (hx : 2 ≤ x)
    (hw : ∀ y : ℝ, ‖W y-(Real.exp (-|y|/U):ℂ)‖ ≤ C/(U*(1+|y|)^2))
    (hz : Summable (fun y => ‖zFourier W x y‖)) :
    ‖(∑' y, zFourier W x y) - Z U x‖ ≤ C/U * (∑' y : ℝ, wt y/(1+|y|)^2) := by
  have hbound := zFourier_diff hC hU hx hw
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    (weight_square.mul_left (C/U))
  have hs' := hz.of_norm.sub hs.of_norm
  simp only [sub_sub_cancel] at hs'
  unfold Z
  rw [← hz.of_norm.tsum_sub hs', ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound (weight_square.mul_left (C/U)))

def Dsmooth (U x : ℝ) : ℝ :=
  let B := fun v => P U v * win v
  (∑ n ∈ Finset.Icc 1 ⌊2*x⌋₊,
    let v := Real.log ((n:ℝ)/x)
    ArithmeticFunction.vonMangoldt n * B v * Real.exp (-v/2)/x)
      - (∫ v : ℝ, B v * Real.exp (v/2))

def WF (U y : ℝ) : ℂ := ∫ v : ℝ, ((P U v * win v : ℝ):ℂ)*e (y*v)

theorem point_approx (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (X N : ℕ) (x : ℝ), 3 ≤ X → 2 ≤ x → 2*x ≤ N →
      let U := (X:ℝ)^4
      ‖(dens U N x:ℂ) + Z U x‖ ≤ C * (x/U + 1/x^2) := by
  obtain ⟨A,hA,hcut⟩ := smooth_cut
  obtain ⟨B,hB,hformula⟩ := Conjectures.TriangleLogSaving.SD2V2 hRH win win_smooth win_spec 2
  let M := ∑' y : ℝ, wt y/(1+|y|)^2
  have hM : 0 ≤ M := tsum_nonneg fun _ => div_nonneg (wt_nonneg _) (by positivity)
  refine ⟨A + B*M + B, by positivity, ?_⟩
  intro X N x hX hx hN U
  have hU : 1 ≤ U := one_le_pow₀ (by exact_mod_cast (show 1 ≤ X by omega))
  have hu : 0 < U := zero_lt_one.trans_le hU
  have hx' : 0 < x := by linarith
  have h1 : |dens U N x - Dsmooth U x| ≤ A*x/U :=
    hcut win (win_smooth 0).continuous
      (fun v => (win_spec v).2) U x N hU hx hN
  have h2 : Summable (fun y => ‖zFourier (WF U) x y‖) ∧
      ‖(Dsmooth U x:ℂ) + ∑' y, zFourier (WF U) x y‖ ≤ B/x^3 := (hformula X hX).2 x hx
  have h3 : ‖(∑' y, zFourier (WF U) x y) - Z U x‖ ≤ B/U*M :=
    fourier_approx hB hU hx (hformula X hX).1 h2.1
  have h4 : B/x^3 ≤ B*(1/x^2) := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left hB.le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by norm_num))
  calc
    _ = ‖((dens U N x:ℂ) - (Dsmooth U x:ℂ)) +
      ((Dsmooth U x:ℂ) + ∑' y, zFourier (WF U) x y) -
      ((∑' y, zFourier (WF U) x y) - Z U x)‖ := by congr 1; ring
    _ ≤ A*x/U + B*(1/x^2) + B/U*M := by
      apply (norm_sub_le _ _).trans
      apply add_le_add _ h3
      apply (norm_add_le _ _).trans
      apply add_le_add _ (h2.2.trans h4)
      rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := by
      have z := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ x by linarith)
        (by positivity : 0 ≤ B/U*M)
      have h5 : 0 ≤ A*(1/x^2) := by positivity
      have h6 : 0 ≤ B*M*(1/x^2) := by positivity
      have h7 : 0 ≤ B*(x/U) := by positivity
      simp only [div_eq_mul_inv] at z h5 h6 h7 ⊢
      linarith only [z,h5,h6,h7]

end TriD062V2Proof
end
end

section
open MeasureTheory
noncomputable section
namespace TriD062V2Proof

theorem integrated_approx (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (X N : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u → u ≤ (X:ℝ)^2+1 → 2*u ≤ N →
      let U := (X:ℝ)^4
      (∫ x in Set.Ioc (2:ℝ) u, ‖(dens U N x:ℂ) + Z U x‖) ≤ C := by
  obtain ⟨A,hA,hp⟩ := point_approx hRH
  refine ⟨5*A,by positivity,?_⟩
  intro X N u hX hu hu' hN U
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : 2 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hU : 0 < U := by unfold U; positivity
  let g := fun x : ℝ => u/U + 1/x^2
  have hi : IntervalIntegrable g volume 2 u := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h2]
    exact continuousOn_const.add (continuousOn_const.div
      (continuousOn_id.pow 2) (by
        intro x hx
        have : 0 < x := by linarith [hx.1]
        exact pow_ne_zero 2 this.ne'))
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mp hi
  have he : (∫ x in Set.Ioc (2:ℝ) u, g x) = (u*(u/U) - u⁻¹) - (2*(u/U) - 2⁻¹) := by
    rw [← intervalIntegral.integral_of_le h2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x*(u/U) - x⁻¹) ?_ hi
    intro x hx
    rw [Set.uIcc_of_le h2] at hx
    have : 0 < x := by linarith [hx.1]
    simpa only [g,one_mul,neg_div,sub_neg_eq_add,Pi.inv_apply] using!
      (((hasDerivAt_id' x).mul_const (u/U)).sub ((hasDerivAt_id' x).inv this.ne'))
  have hu2 : u^2 ≤ 4*U := by
    have h : u ≤ 2*(X:ℝ)^2 := by nlinarith
    unfold U
    nlinarith [pow_le_pow_left₀ hu0.le h 2]
  have hj : (∫ x in Set.Ioc (2:ℝ) u, g x) ≤ 5 := by
    rw [he]
    have hh : u*(u/U) ≤ 4 := by
      rw [← mul_div_assoc, ← sq]
      exact (div_le_iff₀ hU).mpr hu2
    linarith [inv_pos.mpr hu0, div_pos hu0 hU]
  refine le_trans (b := ∫ x in Set.Ioc (2:ℝ) u, A * g x) ?_ ?_
  · apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hi'.const_mul A)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply (hp X N x hX hx.1.le (by linarith [hx.2])).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (div_le_div_of_nonneg_right hx.2 hU.le) _) hA.le
  · rw [integral_const_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hj hA.le

end TriD062V2Proof
end
end

section
open MeasureTheory Set
namespace TriD062V2Proof

theorem beta_triangle {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) {u : ℝ} (hu : 0 < u) :
    (∫ x in Set.Ioc (0:ℝ) u, (x:ℂ)^(a-1) *
      (∫ y in Set.Ioc (0:ℝ) (u-x), (y:ℂ)^(b-1))) =
        (u:ℂ)^(a+b) * (Complex.Gamma a * Complex.Gamma b / Complex.Gamma (1+a+b)) := by
  have hb0 : b ≠ 0 := by intro he; simp [he] at hb
  have hb1 : 0 < (b+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
  have hv : -1 < (b-1).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  have he : (∫ x in Set.Ioc (0:ℝ) u, (x:ℂ)^(a-1) *
      (∫ y in Set.Ioc (0:ℝ) (u-x), (y:ℂ)^(b-1))) =
      (∫ x in Set.Ioc (0:ℝ) u, (x:ℂ)^(a-1)*((u:ℂ) - (x:ℂ))^(b+1-1)/b) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2), integral_cpow (.inl hv),
       sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hb0, sub_zero, Complex.ofReal_sub,
       show ∀ z w : ℂ, z + w - w = z by intros; ring, mul_div_assoc]
  rw [he, integral_div, ← intervalIntegral.integral_of_le hu.le, Complex.betaIntegral_scaled a (b+1) hu,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb1, Complex.Gamma_add_one _ hb0,
    show a+(b+1)-1=a+b by ring, show a+(b+1)=1+a+b by ring]
  have hg : Complex.Gamma (1+a+b) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp only [Complex.add_re,Complex.one_re];linarith)
  field_simp

end TriD062V2Proof
end

section
open MeasureTheory Set
namespace TriD062V2Proof

lemma integrate_summable {ι : Type} {μ : Measure ℝ} {A : ι → ℝ} (hA : Summable A)
    (F : ι → ℝ → ℂ) {K : ℝ → ℝ} (hK : Integrable K μ)
    (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ A i * K x)
    (h0 : ∀ i, A i = 0 → ∀ x, F i x = 0) :
    Summable (fun i => ‖∫ x, F i x ∂μ‖) ∧
    (∫ x, ∑' i, F i x ∂μ) = ∑' i, ∫ x, F i x ∂μ := by
  have hi (i : ι) : Integrable (F i) μ := (hK.const_mul _).mono' (hF i) (hb i)
  have hj : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => norm_nonneg _))
      (fun i => ?_) (hA.mul_right (∫ x, K x ∂μ))
    exact (integral_mono_ae (hi i).norm (hK.const_mul _) (hb i)).trans_eq
      (integral_const_mul _ _)
  refine ⟨Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => norm_integral_le_integral_norm _) hj, ?_⟩
  let S := Function.support A
  have : Countable S := Set.countable_coe_iff.mpr hA.countable_support
  have h1 (x : ℝ) : Function.support (fun i => F i x) ⊆ S := by
    intro i hi' h
    exact hi' (h0 i h x)
  have h2 : Function.support (fun i => ∫ x, F i x ∂μ) ⊆ S := by
    intro i hi' h
    exact hi' (by simp [h0 i h])
  rw [←tsum_subtype_eq_of_support_subset h2]
  simp_rw [←tsum_subtype_eq_of_support_subset (h1 _)]
  exact (integral_tsum_of_summable_integral_norm (F := fun i : S => F i)
    (fun i => hi i) (hj.subtype (· ∈ S))).symm

theorem expand (a : ℝ → ℂ) (ha : Summable (fun y => ‖a y‖)) (ρ : ℝ → ℂ)
    (hr : ∀ y, (ρ y).re = 1/2) (u : ℝ) (hu : 0 < u) :
    let Z := fun x : ℝ => ∑' y : ℝ, a y * (x:ℂ)^(ρ y - 1)
    let Q := fun p : ℝ × ℝ => a p.1 * a p.2 * (u:ℂ)^(ρ p.1 + ρ p.2) *
      (Complex.Gamma (ρ p.1) * Complex.Gamma (ρ p.2) / Complex.Gamma (1+ρ p.1+ρ p.2))
    Summable (fun p => ‖Q p‖) ∧
      (∫ x in Set.Ioc (0:ℝ) u, Z x * (∫ y in Set.Ioc (0:ℝ) (u-x), Z y)) = ∑' p, Q p := by
  intro Z Q
  let P := fun y x : ℝ => a y * (x:ℂ)^(ρ y - 1)
  let K := fun x : ℝ => ‖(x:ℂ)^(ρ 0 - 1)‖
  have hp (y : ℝ) : -1 < (ρ y - 1).re := by rw [Complex.sub_re,Complex.one_re,hr];norm_num
  have hP (y s t : ℝ) : IntervalIntegrable (P y) volume s t :=
    (intervalIntegral.intervalIntegrable_cpow' (hp y)).const_mul (a y)
  have hK (t : ℝ) : Integrable K (volume.restrict (Ioc 0 t)) :=
    (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := t) (hp 0)).1.norm
  have hm (y x : ℝ) (hx : 0 < x) : ‖P y x‖ = ‖a y‖ * K x := by
    unfold P K
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re,Complex.sub_re,hr,hr]
  have hi (t : ℝ) := integrate_summable ha P (hK t)
    (fun y => (hP y 0 t).1.aestronglyMeasurable)
    (fun y => by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with x hx
      exact (hm y x hx.1).le)
    (fun y hy x => by simp [P,norm_eq_zero.mp hy])
  let T := ∫ t in Ioc (0:ℝ) u, K t
  let G := fun y x : ℝ => ∫ t in (0:ℝ)..u-x, P y t
  have hc (y : ℝ) : Continuous (G y) := by
    exact (intervalIntegral.continuous_primitive (hP y) 0).comp (continuous_const.sub continuous_id)
  have hG (y x : ℝ) (hx : x ∈ Ioc (0:ℝ) u) : ‖G y x‖ ≤ ‖a y‖ * T := by
    unfold G
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
    apply (norm_integral_le_integral_norm _).trans
    refine (integral_mono_measure (Measure.restrict_mono
      (Ioc_subset_Ioc_right (sub_le_self u hx.1.le)) le_rfl)
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (hP y 0 u).1.norm).trans ?_
    unfold T
    rw [← integral_const_mul]
    exact le_of_eq (setIntegral_congr_fun measurableSet_Ioc (fun t ht => hm y t ht.1))

  let F := fun (p : ℝ × ℝ) (x : ℝ) => P p.1 x * G p.2 x
  have hF (p : ℝ × ℝ) : AEStronglyMeasurable (F p) (volume.restrict (Ioc (0:ℝ) u)) :=
    (hP p.1 0 u).1.aestronglyMeasurable.mul (hc p.2).aestronglyMeasurable
  have hb (p : ℝ × ℝ) : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) u),
      ‖F p x‖ ≤ ‖a p.1 * a p.2‖ * (K x * T) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold F
    rw [norm_mul,hm _ _ hx.1,norm_mul (a p.1) (a p.2)]
    exact (mul_le_mul_of_nonneg_left (hG p.2 x hx) (by unfold K; positivity)).trans_eq (by ring)
  have h0 (p : ℝ × ℝ) (h : ‖a p.1 * a p.2‖ = 0) (x : ℝ) : F p x = 0 := by
    rcases mul_eq_zero.mp (norm_eq_zero.mp h) with h'|h' <;> simp [F,P,G,h']
  have hmain := integrate_summable (ha.mul_norm ha) F ((hK u).mul_const T) hF hb h0
  have hQ (p : ℝ × ℝ) : (∫ x in Ioc (0:ℝ) u, F p x) = Q p := by
    have hρ (y : ℝ) : 0 < (ρ y).re := by rw [hr]; norm_num
    dsimp only [Q]
    rw [mul_assoc (a p.1 * a p.2),← beta_triangle (hρ p.1) (hρ p.2) hu, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only [F,P,G]
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),integral_const_mul]
    ring
  simp_rw [hQ] at hmain
  refine ⟨hmain.1, Eq.trans ?_ hmain.2⟩
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hp' : Summable (fun y => ‖P y x‖) := by
    simp_rw [hm _ x hx.1]
    exact ha.mul_right _
  have hg' : Summable (fun y => ‖∫ t in Ioc (0:ℝ) (u-x), P y t‖) := (hi (u-x)).1
  dsimp only [Z,F,G]
  rw [(hi (u-x)).2]
  simp_rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
  exact hp'.of_norm.tsum_mul_tsum hg'.of_norm (hp'.mul_norm hg').of_norm

end TriD062V2Proof
end

section
open Finset TriD062V2Local
namespace TriD062V2Proof
noncomputable section

private theorem prim_bin {X : ℕ} (hx : 3 ≤ X) (n : ℕ) {T : Finset ℝ}
    (ht : zeros T) (hn : ∀ y ∈ T, ⌊y⌋₊ = n) :
    (∑ y ∈ T, wt y * Real.exp (-y / (X:ℝ)^4) / (1+y)) ≤
    (5200 * Real.log (X:ℝ)) * (Real.exp (-(n:ℝ)/(2*(X:ℝ)^4))/((n:ℝ)+1)) := by
  let U := (X:ℝ)^4
  have hu : 0 < U := by unfold U; positivity
  have hr (y : ℝ) (hy : y ∈ T) : (n:ℝ) ≤ y ∧ y < (n:ℝ)+1 :=
    (Nat.floor_eq_iff (ht y hy).1.le).mp (hn y hy)
  have hw := interval_count ht n (fun y hy => (hr y hy).2) n
    (fun y hy => ⟨(hr y hy).1, (hr y hy).2.le⟩)
  have he : Real.exp ((n:ℝ)/(4*U)) * Real.exp (-(n:ℝ)/U) ≤ Real.exp (-(n:ℝ)/(2*U)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hq : 0 ≤ (n:ℝ) / U := by positivity
    linarith [show (n:ℝ) / (4*U) + -(n:ℝ)/U = -(n:ℝ)/(2*U) - (n:ℝ)/U/4 by ring]
  have hl : 0 ≤ Real.log (X:ℝ) := zero_le_one.trans (log_ge_one hx)
  calc
    _ ≤ ∑ y ∈ T, wt y * (Real.exp (-(n:ℝ)/U)/((n:ℝ)+1)) := by
      apply sum_le_sum
      intro y hy
      rw [← mul_div_assoc]
      exact div_le_div₀ (mul_nonneg (wt_nonneg y) (Real.exp_pos _).le) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (hr y hy).1) hu.le)) (wt_nonneg y))
        (by positivity) (by linarith [(hr y hy).1])
    _ ≤ (1300 * (4 * Real.log (X:ℝ) * Real.exp ((n:ℝ)/(4*U)))) *
        (Real.exp (-(n:ℝ)/U)/((n:ℝ)+1)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hw.trans (mul_le_mul_of_nonneg_left (log_absorb hx n) (by norm_num))) (by positivity)
    _ = (5200 * Real.log (X:ℝ)) *
        ((Real.exp ((n:ℝ)/(4*U)) * Real.exp (-(n:ℝ)/U))/((n:ℝ)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
      (by positivity)

private theorem prim_fin {X : ℕ} (hx : 3 ≤ X) {S : Finset ℝ} (hs : zeros S) :
    (∑ y ∈ S, wt y * Real.exp (-y / (X:ℝ)^4) / (1+y)) ≤ 62400 * Real.log (X:ℝ)^2 := by
  let N := S.sup (fun y => ⌊y⌋₊) + 1
  have hm : ∀ y ∈ S, ⌊y⌋₊ ∈ range N := by
    intro y hy
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun z => ⌊z⌋₊) hy))
  rw [← sum_fiberwise_of_maps_to hm]
  have hsum := sum_le_sum (fun n (_ : n ∈ range N) => prim_bin hx n
    (hs.subset (filter_subset (fun y => ⌊y⌋₊ = n) S)) (fun _ hy => (mem_filter.mp hy).2))
  rw [← mul_sum] at hsum
  have hh := exp_harmonic (2*X^4) N (by positivity)
  push_cast at hh
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hh
  push_cast at hh
  have hl := log_ge_one hx
  have hle : 2 * (1+(Real.log 2+4 * Real.log (X:ℝ))) ≤ 12*Real.log (X:ℝ) := by
    linarith [Real.log_two_lt_d9]
  refine (hsum.trans (mul_le_mul_of_nonneg_left (hh.trans hle) (by positivity))).trans_eq ?_
  ring

theorem prim_mass : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    (∑' y : ℝ, if 0 < y then wt y * Real.exp (-y/(X:ℝ)^4) / (1+y) else 0) ≤
      C * Real.log X ^ 2 := by
  classical
  refine ⟨62400, by norm_num, ?_⟩
  intro X hx
  apply Real.tsum_le_of_sum_le
  · intro y
    change 0 ≤ if 0 < y then _ else (0:ℝ)
    split
    · have := wt_nonneg y
      positivity
    · exact le_rfl
  intro S
  let T := S.filter (fun y => 0 < y ∧ 0 < analyticOrderNatAt riemannZeta (rho y))
  have ht : zeros T := by
    intro y hy
    obtain ⟨_,hp,hw⟩ := mem_filter.mp hy
    exact ⟨hp, zero_of_mult hw⟩
  refine le_trans ?_ (prim_fin hx ht)
  apply le_of_eq
  rw [← sum_subset (show T ⊆ S from filter_subset _ _)]
  · exact sum_congr rfl fun y hy => ite_eq_left (ht y hy).1
  intro y hy hyt
  by_cases hp : 0 < y
  · have hw : analyticOrderNatAt riemannZeta (rho y) = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos => hyt (mem_filter.mpr ⟨hy,hp,hpos⟩))
    simp [wt, hw]
  · exact ite_eq_right hp

end
end TriD062V2Proof
end

section
open MeasureTheory Set TriD062V2Local
namespace TriD062V2Proof

lemma primitive_general (U : ℝ) (ha : Summable (fun y => ‖alpha U y‖)) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (Z U) (Ioc 0 t) ∧
    ‖∫ x in Ioc (0:ℝ) t, Z U x‖ ≤ 3 * Real.sqrt t * ∑' y, ‖alpha U y‖ / (1 + |y|) := by
  let P := fun y x : ℝ => alpha U y * (x:ℂ)^(rho y - 1)
  let K := fun x : ℝ => x ^ (-(1/2:ℝ))
  have hp (y : ℝ) : -1 < (rho y - 1).re := by rw [Complex.sub_re,Complex.one_re,rho_re];norm_num
  have hP (y : ℝ) : Integrable (P y) (volume.restrict (Ioc 0 t)) :=
    ((intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := t) (hp y)).const_mul (alpha U y)).1
  have hK : Integrable K (volume.restrict (Ioc 0 t)) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (show -1 < -(1/2:ℝ) by norm_num)).1
  have hm (y x : ℝ) (hx : 0 < x) : ‖P y x‖ = ‖alpha U y‖ * K x := by
    unfold P K
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re,rho_re,
      show (1:ℝ)/2-1 = -(1/2) by ring]
  have h0 (y : ℝ) (hy : ‖alpha U y‖ = 0) (x : ℝ) : P y x = 0 :=
    by simp [P,norm_eq_zero.mp hy]
  have hi := integrate_summable ha P hK (fun y => (hP y).aestronglyMeasurable)
    (fun y => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hm y x hx.1).le) h0
  constructor
  · have hm' : AEStronglyMeasurable (Z U) (volume.restrict (Ioc 0 t)) := by
      let S := Function.support (fun y => ‖alpha U y‖)
      have : Countable S := Set.countable_coe_iff.mpr ha.countable_support
      have hsub (x : ℝ) : Function.support (fun y => P y x) ⊆ S := by
        intro y hy h
        exact hy (h0 y h x)
      change AEStronglyMeasurable (fun x => ∑' y, P y x) _
      simp_rw [← tsum_subtype_eq_of_support_subset (hsub _)]
      exact AEStronglyMeasurable.tsum (f := fun y : S => P y) (fun y => (hP y).aestronglyMeasurable)
    apply (hK.const_mul (∑' y, ‖alpha U y‖)).mono' hm'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hs : Summable (fun y => ‖P y x‖) := by
      simp_rw [hm _ x hx.1]
      exact ha.mul_right _
    refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
    simp_rw [hm _ x hx.1]
    exact tsum_mul_right
  have hv (y : ℝ) : ‖∫ x in Ioc (0:ℝ) t, P y x‖ ≤
      3*Real.sqrt t * (‖alpha U y‖ / (1+|y|)) := by
    have hr : 0 < ‖rho y‖ := lt_of_lt_of_le (by rw [rho_re];norm_num) (Complex.abs_re_le_norm _)
    have hd : 1+|y| ≤ 3 * ‖rho y‖ := by
      have h1 := Complex.abs_re_le_norm (rho y)
      have h2 := Complex.abs_im_le_norm (rho y)
      rw [rho_re,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h1
      rw [rho_im] at h2
      linarith
    have he : ‖(t:ℂ)^(rho y)‖ = Real.sqrt t := by
      rcases ht.eq_or_lt with he|he
      · rw [←he,Complex.ofReal_zero,Complex.zero_cpow (norm_pos_iff.mp hr),norm_zero,Real.sqrt_zero]
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos he,rho_re,Real.sqrt_eq_rpow]
    unfold P
    rw [integral_const_mul, ←intervalIntegral.integral_of_le ht, integral_cpow (.inl (hp y)),
      sub_add_cancel,Complex.ofReal_zero,Complex.zero_cpow (norm_pos_iff.mp hr),sub_zero,
      norm_mul,norm_div,he,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ hr (by positivity)]
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖alpha U y‖ * Real.sqrt t)).trans_eq
      (by ring)
  have hsum : Summable (fun y => ‖alpha U y‖ / (1+|y|)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => div_le_self (norm_nonneg _) (by simp)) ha
  change ‖∫ x in Ioc (0:ℝ) t, ∑' y, P y x‖ ≤ _
  rw [hi.2]
  exact (norm_tsum_le_tsum_norm hi.1).trans ((hi.1.tsum_le_tsum hv
    (hsum.mul_left _)).trans_eq tsum_mul_left)

theorem primitive_of_mass
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (∑' y : ℝ, if 0 < y then wt y * Real.exp (-y/(X:ℝ)^4) / (1+y) else 0)
        ≤ C * Real.log X ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ t : ℝ, 0 ≤ t →
      MeasureTheory.IntegrableOn (Z ((X:ℝ)^4)) (Set.Ioc 0 t) ∧
      ‖∫ x in Set.Ioc (0:ℝ) t, Z ((X:ℝ)^4) x‖ ≤ C * Real.sqrt t * Real.log X ^ 2 := by
  obtain ⟨C,hC,hp⟩ := hp
  have hw := wt_nonneg 0
  refine ⟨3*(2*C+4*wt 0), by positivity, ?_⟩
  intro X hX t ht
  let U := (X:ℝ)^4
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hu : 1 ≤ U := one_le_pow₀ (by linarith : (1:ℝ) ≤ X)
  have ha := alpha_summable hu
  obtain ⟨hi,hb⟩ := primitive_general U ha t ht
  let f := fun y : ℝ => ‖alpha U y‖ / (1+|y|)
  have hf : Summable f :=
    Summable.of_nonneg_of_le (fun _ => by unfold f;positivity)
      (fun y => div_le_self (norm_nonneg _) (by simp)) ha
  have hp' : Summable (fun y => if 0 < y then f y else 0) :=
    Summable.of_nonneg_of_le
      (fun y => by unfold f; split <;> positivity)
      (fun y => by split; exact le_rfl; unfold f; positivity) hf
  have hfe (y : ℝ) : f (-y) = f y := by simp only [f,alpha_neg,abs_neg]
  have hf0 : f 0 = wt 0 := by simp [f,alpha_norm]
  have he := (even_sum f hfe hp').2
  have he' (y : ℝ) : (if 0 < y then f y else 0) =
      (if 0 < y then wt y * Real.exp (-y/(X:ℝ)^4) / (1+y) else 0) := by
    by_cases hy : 0 < y
    · simp only [hy,ite_true,f,alpha_norm,abs_of_pos hy,U]
    · simp [hy]
  simp_rw [he',hf0] at he
  have hl : 1/2 ≤ Real.log (X:ℝ) :=
    (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hX')
  have hl' : wt 0 ≤ 4*wt 0 * Real.log X ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 4 * Real.log X ^ 2 by nlinarith) hw
    linarith
  have hs : (∑' y, f y) ≤ (2*C+4*wt 0) * Real.log X ^ 2 := by
    rw [he]
    linarith [hp X hX]
  exact ⟨hi, hb.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3*Real.sqrt t)).trans_eq
    (by ring))⟩

theorem primitive : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ∀ t : ℝ, 0 ≤ t →
    MeasureTheory.IntegrableOn (Z ((X:ℝ)^4)) (Set.Ioc 0 t) ∧
    ‖∫ x in Set.Ioc (0:ℝ) t, Z ((X:ℝ)^4) x‖ ≤ C * Real.sqrt t * Real.log X ^ 2 :=
  primitive_of_mass prim_mass

end TriD062V2Proof
end

section
namespace TriD062V2Proof
open scoped Real ComplexConjugate

lemma norm_gamma_half (t : ℝ) :
    ‖Complex.Gamma ((1/2:ℂ)+Complex.I*(t:ℂ))‖^2 ≤
      2*Real.pi*Real.exp (-Real.pi*|t|) := by
  let a := (1/2:ℂ)+Complex.I*(t:ℂ)
  have hconj : 1-a = conj a := by
    unfold a
    rw [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring
  have he : Complex.sin (π * a) = (Real.cosh (π*|t|):ℂ) := by
    have hh : Real.cosh (π*|t|) = Real.cosh (π*t) := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,mul_neg,Real.cosh_neg]
    rw [hh,Complex.ofReal_cosh,
      show (π:ℂ) * a = π/2 + ((π*t:ℝ):ℂ) * Complex.I by unfold a; push_cast; ring,
      Complex.sin_add,Complex.cos_mul_I,Complex.sin_pi_div_two,Complex.cos_pi_div_two,
      zero_mul,add_zero,one_mul]
  have hr := congrArg (fun z : ℂ => ‖z‖) (Complex.Gamma_mul_Gamma_one_sub a)
  rw [hconj,Complex.Gamma_conj, norm_mul,Complex.norm_conj,←sq,he,norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_of_nonneg (Real.cosh_pos _).le] at hr
  change ‖Complex.Gamma a‖^2 ≤ _
  rw [hr,neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _),
    Real.cosh_eq]
  nlinarith [mul_pos Real.pi_pos (Real.exp_pos (-(π*|t|)))]

lemma norm_gamma_unit (t : ℝ) (ht : t ≠ 0) :
    ‖Complex.Gamma (1+Complex.I*(t:ℂ))‖^2 = |t| * (Real.pi / Real.sinh (Real.pi * |t|)) := by
  let w := Complex.I*(t:ℂ)
  have hw : w ≠ 0 := by unfold w; exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
  have hconj : 1-w = conj (1+w) := by
    unfold w
    simp [sub_eq_add_neg]
  have he : Complex.sin (π * w) = (Real.sinh (π*t):ℂ)*Complex.I := by
    rw [show (π:ℂ) * w = ((π*t:ℝ):ℂ)*Complex.I by unfold w; push_cast; ring,
      Complex.sin_mul_I,Complex.ofReal_sinh]
  have habs : |Real.sinh (π*t)| = Real.sinh (π*|t|) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))]
    · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg,
        abs_of_nonpos (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))]
  have hr := congrArg (fun z : ℂ => ‖z‖) (Complex.Gamma_mul_Gamma_one_sub w)
  rw [hconj,Complex.Gamma_conj, norm_mul,Complex.norm_conj,he,norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le,norm_mul, Complex.norm_I,mul_one, Complex.norm_real,
    Real.norm_eq_abs,habs] at hr
  have hw' : ‖Complex.Gamma (1+w)‖ = |t| * ‖Complex.Gamma w‖ := by
    rw [add_comm,Complex.Gamma_add_one w hw,norm_mul,show ‖w‖ = |t| by simp [w]]
  change ‖Complex.Gamma (1+w)‖^2 = _
  rw [←hr, sq,←mul_assoc,←hw']

lemma sinh_bound {t : ℝ} (ht : 0 ≤ t) :
    (1+t)*Real.sinh (π*t) ≤ 2 * π*t*Real.exp (π*t) := by
  have ha : 0 ≤ π*t := by positivity
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(π*t) - π*t)) (Real.exp_pos (π*t)).le
  rw [←Real.exp_add,show π*t+(-(π*t)-π*t) = -(π*t) by ring] at hi
  have he : Real.sinh (π*t) ≤ π*t * Real.exp (π*t) := by
    rw [Real.sinh_eq]
    linarith
  have he' : Real.sinh (π*t) ≤ π * Real.exp (π*t) := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ π by linarith [Real.pi_gt_three])
      (Real.exp_pos (π*t)).le
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(π*t)), Real.exp_pos (π*t)]
  linarith [mul_le_mul_of_nonneg_left he' ht]

lemma norm_gamma_two (t : ℝ) :
    (1+|t|)^3 * Real.exp (-π*|t|) / 4 ≤
      ‖Complex.Gamma (1+(1+Complex.I*(t:ℂ)))‖^2 := by
  have hu : 1+Complex.I*(t:ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have he : ‖1+Complex.I*(t:ℂ)‖^2 = 1+|t|^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simp [pow_two]
  rw [add_comm (1:ℂ), Complex.Gamma_add_one _ hu,norm_mul, mul_pow, he]
  by_cases h : t = 0
  · norm_num [h,Complex.Gamma_one]
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (abs_pos.mpr h))
  have hl : (1+|t|)^2 ≤ 2 * (1+|t|^2) := by nlinarith [sq_nonneg (1-|t|)]
  rw [norm_gamma_unit t h,neg_mul,Real.exp_neg,←div_eq_mul_inv,←div_mul_eq_div_div,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) hs]
  calc
    _ = (1+|t|)^2 * ((1+|t|)*Real.sinh (π*|t|)) := by ring
    _ ≤ (2*(1+|t|^2)) * (2*π*|t| *Real.exp (π*|t|)) :=
      mul_le_mul hl (sinh_bound (abs_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

theorem gamma_bound (y z : ℝ) :
    let a := (1/2:ℂ)+Complex.I*(y:ℂ)
    let b := (1/2:ℂ)+Complex.I*(z:ℂ)
    ‖Complex.Gamma a * Complex.Gamma b / Complex.Gamma (1+a+b)‖ ≤
      4*π*Real.exp (-π*(|y|+|z|-|y+z|)/2)/(1+|y+z|)^(3/2:ℝ) := by
  intro a b
  have hs : 1+a+b = 1+(1+Complex.I*((y+z:ℝ):ℂ)) := by
    unfold a b
    push_cast
    ring
  have hl := norm_gamma_two (y+z)
  rw [←hs] at hl
  have hpos : 0 < (1+|y+z|)^3 * Real.exp (-π*|y+z|) / 4 := by positivity
  have hr : ((1+|y+z|)^(3/2:ℝ))^2 = (1+|y+z|)^3 := by
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [←sq_le_sq₀ (norm_nonneg _) (by positivity),norm_div,norm_mul,
    div_pow,mul_pow,div_pow,hr]
  calc
    _ ≤ ((2*π*Real.exp (-π*|y|)) * (2*π*Real.exp (-π*|z|))) /
        ((1+|y+z|)^3 * Real.exp (-π*|y+z|) / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul (norm_gamma_half y) (norm_gamma_half z)
        (sq_nonneg _) (by positivity)) hpos hl
    _ = _ := by
      have he : Real.exp (-π*|y|) * Real.exp (-π*|z|) =
          Real.exp (-π*(|y|+|z|-|y+z|)/2)^2 * Real.exp (-π*|y+z|) := by
        rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add]
        congr 1
        ring
      rw [show (2*π*Real.exp (-π*|y|)) * (2*π*Real.exp (-π*|z|)) =
        (2*π)^2 * (Real.exp (-π*|y|) * Real.exp (-π*|z|)) by ring, he]
      field_simp
      ring

theorem mixed_gamma : ∃ C : ℝ, 0 < C ∧ ∀ y z : ℝ, 0 ≤ y → 0 ≤ z →
    let a := (1/2:ℂ)+Complex.I*(y:ℂ)
    let b := (1/2:ℂ)-Complex.I*(z:ℂ)
    ‖Complex.Gamma a * Complex.Gamma b / Complex.Gamma (1+a+b)‖ ≤
      C * Real.exp (-min y z) / (1 + |y-z|)^(3/2:ℝ) := by
  refine ⟨4*π,by positivity,?_⟩
  intro y z hy hz a b
  have h := gamma_bound y (-z)
  dsimp only at h
  rw [Complex.ofReal_neg,mul_neg,← sub_eq_add_neg,abs_of_nonneg hy,abs_neg,abs_of_nonneg hz,
    ←sub_eq_add_neg] at h
  have he : y+z-|y-z| = 2*min y z := by
    rcases le_total y z with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [he] at h
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity)) (by positivity))
  nlinarith [mul_nonneg (show 0 ≤ π-1 by linarith [Real.pi_gt_three]) (le_min hy hz)]

lemma mixed_measure {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.exp (-π*(y+z-|y-z|)/2) / (1 + |y-z|)^(3/2:ℝ) ≤
      1 / ((1+y)^(3/2:ℝ)*(1+z)^(3/2:ℝ)) := by
  let m := min y z
  let d := |y-z|
  have hd : 0 ≤ d := abs_nonneg _
  have hm : 0 ≤ m := le_min hy hz
  have h1 : y+z-|y-z| = 2*m := by
    unfold m
    rcases le_total y z with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have h2 : (1+y)*(1+z) ≤ (1+m)^2 * (1+d) := by
    have he : (1+y)*(1+z) = (1+m)*(1+m+d) := by
      unfold m d
      rcases le_total y z with h|h
      · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [he,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h3 : (1+m)^3 ≤ Real.exp (π*m) := by
    calc
      _ ≤ Real.exp m ^ 3 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp m]) _
      _ = Real.exp (3*m) := by rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.pi_gt_three.le hm)
  rw [h1,show -π*(2*m)/2 = -(π*m) by ring,Real.exp_neg,←one_div,
    ←div_mul_eq_div_div,one_div,one_div,inv_le_inv₀ (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_natCast_mul (by positivity)]
  norm_num
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

theorem mixed_gamma_strong (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let a := (1/2:ℂ)+Complex.I*(y:ℂ)
    let b := (1/2:ℂ)-Complex.I*(z:ℂ)
    ‖Complex.Gamma a * Complex.Gamma b / Complex.Gamma (1+a+b)‖ ≤
      (4*π) / ((1+y)^(3/2:ℝ)*(1+z)^(3/2:ℝ)) := by
  intro a b
  have h := gamma_bound y (-z)
  dsimp only at h
  rw [Complex.ofReal_neg,mul_neg,←sub_eq_add_neg,abs_of_nonneg hy,abs_neg,abs_of_nonneg hz,
    ←sub_eq_add_neg, mul_div_assoc (4*π)] at h
  refine h.trans ?_
  rw [show 4*π / ((1+y)^(3/2:ℝ)*(1+z)^(3/2:ℝ)) =
    4*π*(1 / ((1+y)^(3/2:ℝ)*(1+z)^(3/2:ℝ))) by ring]
  exact mul_le_mul_of_nonneg_left (mixed_measure hy hz) (by positivity)

end TriD062V2Proof
end

section
open TriD062V2Local
open scoped ComplexConjugate
noncomputable section
namespace TriD062V2Proof

def posBlock (U u : ℝ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then Q U u p else 0

def negBlock (U u : ℝ) (p : ℝ × ℝ) : ℂ :=
  conj (posBlock U u (-p))

def rate (y : ℝ) := wt y / (1+|y|)^(3/2:ℝ)

lemma rate_nonneg (y : ℝ) : 0 ≤ rate y := div_nonneg (wt_nonneg _) (by positivity)

lemma e_norm_pair (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]

lemma cpow_pair {u : ℝ} (hu : 0 < u) (y z : ℝ) :
    (u:ℂ)^(rho y + rho z) = u * e ((y+z)*Real.log u) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'), ← Complex.ofReal_log hu.le]
  have he : (u:ℂ) = Complex.exp (Real.log u:ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log hu]
  unfold e
  rw [he, ← Complex.exp_add]
  congr 1
  unfold rho
  push_cast
  ring

lemma pos_formula (U : ℝ) {u : ℝ} (hu : 0 < u) (p : ℝ × ℝ) :
    posBlock U u p = (u:ℂ)*(pairC U p * e ((p.1+p.2)*Real.log u)) := by
  unfold posBlock pairC
  split
  · rename_i hp
    rw [Q,cpow_pair hu,alpha,alpha,abs_of_pos hp.1,abs_of_pos hp.2,
      neg_add,add_div,Real.exp_add]
    unfold mult wt
    push_cast
    ring
  · simp

lemma int_conj_alpha (U y : ℝ) : conj (alpha U y) = alpha U y := by simp only [alpha,map_mul,Complex.conj_ofReal]

lemma q_neg (U : ℝ) {u : ℝ} (hu : 0 < u) (p : ℝ × ℝ) :
    Q U u (-p) = conj (Q U u p) := by
  rcases p with ⟨y,z⟩
  simp only [Q,Prod.fst_neg,Prod.snd_neg,alpha_neg,cpow_pair hu]
  simp only [rho_neg]
  simp only [map_mul,map_div₀,map_add,map_one,Complex.conj_ofReal,int_conj_alpha,
    ← Complex.Gamma_conj,e,← Complex.exp_conj,Complex.conj_I]
  push_cast
  ring_nf

lemma mixed_ratio_le {y z : ℝ} (hy : 0 ≤ y) (hz : z ≤ 0) :
    ‖Complex.Gamma (rho y) * Complex.Gamma (rho z) /
      Complex.Gamma (1+rho y+rho z)‖ ≤
      (4*Real.pi) / ((1+|y|)^(3/2:ℝ)*(1+|z|)^(3/2:ℝ)) := by
  have h := mixed_gamma_strong y (-z) hy (neg_nonneg.mpr hz)
  dsimp only at h
  rw [abs_of_nonneg hy, abs_of_nonpos hz]
  rw [show rho y = (1/2:ℂ)+Complex.I*(y:ℂ) by unfold rho; ring,
      show rho z = (1/2:ℂ)-Complex.I*((-z:ℝ):ℂ) by unfold rho; push_cast; ring]
  exact h

lemma mixed_ratio_le' {y z : ℝ} (hp : ¬(0 < y ∧ 0 < z)) (hn : ¬(y < 0 ∧ z < 0)) :
    ‖Complex.Gamma (rho y) * Complex.Gamma (rho z) /
      Complex.Gamma (1+rho y+rho z)‖ ≤
      (4*Real.pi) / ((1+|y|)^(3/2:ℝ)*(1+|z|)^(3/2:ℝ)) := by
  have h : 0 ≤ y ∧ z ≤ 0 ∨ 0 ≤ z ∧ y ≤ 0 := by grind
  rcases h with ⟨hy,hz⟩|⟨hz,hy⟩
  · exact mixed_ratio_le hy hz
  · rw [mul_comm (Complex.Gamma (rho y)),add_right_comm,
      mul_comm ((1+|y|)^(3/2:ℝ))]
    exact mixed_ratio_le hz hy

lemma alpha_bound {U : ℝ} (hu : 1 ≤ U) (y : ℝ) : ‖alpha U y‖ ≤ wt y := by
  rw [alpha_norm]
  apply mul_le_of_le_one_right (wt_nonneg y)
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (by linarith))

lemma residual_point {U u : ℝ} (hU : 1 ≤ U) (hu : 0 < u) (p : ℝ × ℝ) :
    ‖Q U u p - posBlock U u p - negBlock U u p‖ ≤
    (4 * Real.pi * u)*(rate p.1 * rate p.2) := by
  have hzero : 0 ≤ (4*Real.pi*u)*(rate p.1*rate p.2) :=
    mul_nonneg (by positivity) (mul_nonneg (rate_nonneg _) (rate_nonneg _))
  unfold negBlock posBlock
  simp only [Prod.fst_neg,Prod.snd_neg,neg_pos]
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · have hn : ¬(p.1 < 0 ∧ p.2 < 0) := fun h => hp.1.not_gt h.1
    rw [ite_eq_left hp,ite_eq_right hn,map_zero,sub_self,sub_zero,norm_zero]
    exact hzero
  rw [ite_eq_right hp,sub_zero]
  by_cases hn : p.1 < 0 ∧ p.2 < 0
  · rw [ite_eq_left hn,q_neg U hu,Complex.conj_conj,sub_self,norm_zero]
    exact hzero
  rw [ite_eq_right hn,map_zero,sub_zero,Q,cpow_pair hu,norm_mul,norm_mul,norm_mul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,e_norm_pair,mul_one]
  have h1 := mul_le_mul (alpha_bound hU p.1) (alpha_bound hU p.2)
    (norm_nonneg _) (wt_nonneg _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 hu.le)
    (mixed_ratio_le' hp hn) (norm_nonneg _) (mul_nonneg
      (mul_nonneg (wt_nonneg _) (wt_nonneg _)) hu.le)).trans_eq ?_
  unfold rate
  ring

theorem reduce_pair : ∃ C : ℝ, 0 < C ∧ ∀ (U u : ℝ), 1 ≤ U → 0 < u →
    Summable (fun p => ‖Q U u p‖) → Summable (fun p => ‖pairC U p‖) ∧
    ‖(∑' p, Q U u p) - ((2*u*(F U u).re:ℝ):ℂ)‖ ≤ C*u := by
  have hr : Summable rate := abs_sum
  have hprod := hr.mul_of_nonneg hr rate_nonneg rate_nonneg
  let W := ∑' p : ℝ×ℝ, rate p.1*rate p.2
  refine ⟨4*Real.pi*(1+|W|), by positivity, ?_⟩
  intro U u hU hu h
  have hQ : Summable (Q U u) := h.of_norm
  have hp : Summable (posBlock U u) := by
    apply h.of_norm_bounded
    intro p
    unfold posBlock
    split <;> simp
  have hn' : Summable (fun p : ℝ×ℝ => posBlock U u (-p)) :=
    (Equiv.neg (ℝ×ℝ)).summable_iff.mpr hp
  have hn : Summable (negBlock U u) := hn'.star
  constructor
  · refine (hp.norm.div_const u).congr ?_
    intro p
    rw [pos_formula U hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu,norm_mul,e_norm_pair,mul_one]
    field_simp
  · have hplus : (∑' p, posBlock U u p) = (u:ℂ)*F U u := by
      simp_rw [pos_formula U hu]
      rw [tsum_mul_left]
      rfl
    have hminus : (∑' p,negBlock U u p) = conj (∑' p, posBlock U u p) := by
      unfold negBlock
      rw [← Complex.conj_tsum]
      exact congrArg (starRingEnd ℂ) ((Equiv.neg _).tsum_eq _)
    have hreal : (∑' p,posBlock U u p) + (∑' p,negBlock U u p) = ((2*u*(F U u).re:ℝ):ℂ) := by
      rw [hminus,Complex.add_conj,hplus]
      simp
      ring
    rw [← hreal, ← sub_sub, ← hQ.tsum_sub hp, ← (hQ.sub hp).tsum_sub hn]
    have hd := ((hQ.sub hp).sub hn).norm
    refine (norm_tsum_le_tsum_norm hd).trans ?_
    refine (hd.tsum_le_tsum (residual_point hU hu) (hprod.mul_left (4*Real.pi*u))).trans ?_
    rw [tsum_mul_left]
    change (4*Real.pi*u)*W ≤ _
    have ha : W ≤ 1+|W| := (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
    exact (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*Real.pi*u)).trans_eq (by ring)
end TriD062V2Proof
end
end

section
namespace TriD062V2Proof

theorem log_absorb_sqrt : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u →
    Real.sqrt u * Real.log X ^ 4 ≤ C*u := by
  refine ⟨4096, by norm_num, ?_⟩
  intro X u hx hu
  have hp : 0 < (X:ℝ) := by positivity
  have hpu := hp.trans_le hu
  have hlog : 0 ≤ Real.log (X:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have h1 : Real.log (X:ℝ) ≤ 8 * Real.exp (Real.log (X:ℝ)/8) := by
    linarith [Real.add_one_le_exp (Real.log (X:ℝ)/8)]
  have h2 : Real.exp (Real.log (X:ℝ)/8) ^ 4 ≤ Real.sqrt u := by
    apply (Real.le_sqrt (by positivity) hpu.le).mpr
    rw [← pow_mul, ← Real.exp_nat_mul]
    push_cast
    rw [show 8 * (Real.log (X:ℝ)/8) = Real.log (X:ℝ) by ring, Real.exp_log hp]
    exact hu
  have h3 := pow_le_pow_left₀ hlog h1 4
  rw [mul_pow] at h3
  refine (mul_le_mul_of_nonneg_left (h3.trans
    (mul_le_mul_of_nonneg_left h2 (by norm_num))) (Real.sqrt_nonneg u)).trans_eq ?_
  rw [← mul_assoc, mul_comm (Real.sqrt u), mul_assoc, Real.mul_self_sqrt hpu.le]
  norm_num

end TriD062V2Proof
end

section
open MeasureTheory Set
namespace TriD062V2Proof

lemma segment_glue {f : ℝ → ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c)) :
    (∫ x in Ioc a b, f x) + (∫ x in Ioc b c, f x) = ∫ x in Ioc a c, f x := by
  rw [←intervalIntegral.integral_of_le hab, ←intervalIntegral.integral_of_le hbc,
    ←intervalIntegral.integral_of_le (hab.trans hbc)]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Ioc_subset_Ioc_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
      (hf.mono_set (Ioc_subset_Ioc_left hab)))

lemma cut_band {a u B E M : ℝ} {g : ℝ → ℂ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hu : 4 ≤ u)
    (hg : IntegrableOn g (Ioc 0 u))
    (hg0 : IntegrableOn (fun x => g x * (∫ y in Ioc 0 (u-x), g y)) (Ioc a u))
    (hg2 : IntegrableOn (fun x => g x * (∫ y in Ioc 2 (u-x), g y)) (Ioc a u))
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ‖∫ y in Ioc 0 t, g y‖ ≤ B)
    (hE : ∀ t : ℝ, 0 ≤ t → t ≤ u → ‖∫ y in Ioc 0 t, g y‖ ≤ E)
    (hM : (∫ x in Ioc (u-2) u, ‖g x‖) ≤ M) :
    ‖(∫ x in Ioc a u, g x * (∫ y in Ioc 0 (u-x), g y)) -
      (∫ x in Ioc a u, g x * (∫ y in Ioc 2 (u-x), g y))‖ ≤ (2*E+M)*B := by
  have hB0 := (norm_nonneg _).trans (hB 2 (by norm_num) le_rfl)
  let D := fun x : ℝ => g x * (∫ y in Ioc 0 (u-x), g y) - g x * (∫ y in Ioc 2 (u-x), g y)
  have hd : IntegrableOn D (Ioc a u) := hg0.sub hg2
  have h1 : a ≤ u-2 := by linarith
  have h2 : u-2 ≤ u := by linarith
  have hmain : (∫ x in Ioc a (u-2), D x) = (∫ x in Ioc a (u-2), g x) *
      (∫ y in Ioc (0:ℝ) 2, g y) := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hx1 := hx.1
    have hx2 := hx.2
    dsimp only [D]
    rw [←segment_glue (show (0:ℝ) ≤ 2 by norm_num) (show 2 ≤ u-x by linarith)
      (hg.mono_set (Ioc_subset_Ioc_right (by linarith : u-x ≤ u)))]
    ring
  have hsub : ‖∫ x in Ioc a (u-2), g x‖ ≤ 2*E := by
    have hs := segment_glue ha h1 (hg.mono_set (Ioc_subset_Ioc_right h2))
    rw [eq_sub_of_add_eq' hs]
    exact (norm_sub_le _ _).trans (by linarith [hE (u-2) (by linarith) h2, hE a ha (by linarith)])
  have hlast : ‖∫ x in Ioc (u-2) u, D x‖ ≤ M*B := by
    apply (norm_integral_le_integral_norm _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hB0)
    rw [← integral_mul_const]
    have hi : Integrable D (volume.restrict (Ioc (u-2) u)) :=
      hd.mono_set (Ioc_subset_Ioc_left h1)
    have hj : Integrable g (volume.restrict (Ioc (u-2) u)) :=
      hg.mono_set (Ioc_subset_Ioc_left (by linarith))
    apply integral_mono_ae hi.norm (hj.norm.mul_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : u-x ≤ 2 := by linarith [hx.1]
    simp only [D, Ioc_eq_empty_of_le hx',setIntegral_empty,mul_zero,sub_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (u-x) (sub_nonneg.mpr hx.2) hx') (norm_nonneg _)
  rw [← integral_sub hg0 hg2]
  change ‖∫ x in Ioc a u, D x‖ ≤ _
  rw [←segment_glue h1 h2 hd,hmain,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).le.trans
    (mul_le_mul hsub (hB 2 (by norm_num) le_rfl) (norm_nonneg _)
      ((norm_nonneg _).trans hsub))) hlast)

theorem boundary : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (u : ℝ),
    3 ≤ X → (X:ℝ) ≤ u → 4 ≤ u →
    let g := Z ((X:ℝ)^4)
    (∫ x in Set.Ioc (u-2) u, ‖g x‖) ≤ A * Real.log X →
    ‖conv 0 0 u g g - conv 2 2 u g g‖ ≤ C*u := by
  intro A hA
  obtain ⟨C,hC,hp⟩ := primitive
  obtain ⟨K,hK,hlog⟩ := log_absorb_sqrt
  refine ⟨2*((2*C + A)*(2*C))*K, by positivity,?_⟩
  intro X u hx hxu hu g hlocal
  let L := Real.log (X:ℝ)
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hl : 1 ≤ L := by
    unfold L
    exact (Real.le_log_iff_exp_le (by linarith)).mpr
      (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 < L := by linarith
  have hu' : 1 ≤ Real.sqrt u := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  let E := C * Real.sqrt u * L^2
  let B := 2*C * L^2
  let M := A * Real.sqrt u * L^2
  have hE : ∀ t : ℝ, 0 ≤ t → t ≤ u → ‖∫ y in Ioc 0 t, g y‖ ≤ E := by
    intro t ht htu
    exact (hp X hx t ht).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htu) hC.le)
        (sq_nonneg L))
  have hB : ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ‖∫ y in Ioc 0 t, g y‖ ≤ B := by
    intro t ht ht2
    have hs : Real.sqrt t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    unfold B
    rw [mul_comm 2 C]
    exact (hp X hx t ht).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) (sq_nonneg L))
  have hM : (∫ x in Set.Ioc (u-2) u, ‖g x‖) ≤ M := by
    refine hlocal.trans ?_
    unfold M
    exact mul_le_mul (le_mul_of_one_le_right hA.le hu') (by nlinarith : L ≤ L^2) hl0.le
      (by positivity)
  have hg : IntegrableOn g (Ioc 0 u) := (hp X hx u (by linarith)).1
  have hg2 : IntegrableOn g (Ioc 2 u) := hg.mono_set (Ioc_subset_Ioc_left (by norm_num))
  have h02 : (0:ℝ) ≤ 2 := by norm_num
  have hcut (a : ℝ) (ha : 0 ≤ a) (ha2 : a ≤ 2) :
      ‖conv a 0 u g g - conv a 2 u g g‖ ≤ (2*E+M)*B := by
    have hga := hg.mono_set (Ioc_subset_Ioc_left ha)
    exact cut_band ha ha2 hu hg (conv_int ha le_rfl hga hg)
      (conv_int ha h02 hga hg2) hB hE hM
  have hc := hcut 0 le_rfl h02
  rw [conv_comm le_rfl h02 hg hg2] at hc
  calc
    _ = ‖(conv 0 0 u g g - conv 2 0 u g g) + (conv 2 0 u g g - conv 2 2 u g g)‖ := by
      congr 1
      ring
    _ ≤ (2*E+M)*B + (2*E+M)*B := (norm_add_le _ _).trans (add_le_add hc (hcut 2 h02 le_rfl))
    _ = 2*((2*C+A)*(2*C)) * (Real.sqrt u * Real.log X^4) := by unfold E M B L; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hlog X u hx hxu)
      (by positivity : 0 ≤ 2*((2*C+A)*(2*C)))).trans_eq (by ring)

end TriD062V2Proof
end

section
open MeasureTheory Set
namespace TriD062V2Proof

theorem small : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u → u ≤ 4 →
    let g := Z ((X:ℝ)^4)
    ‖conv 0 0 u g g - conv 2 2 u g g‖ ≤ C*u := by
  let m (X : ℕ) := ∫ x in Ioc (0:ℝ) 4, ‖Z ((X:ℝ)^4) x‖
  have hm (X : ℕ) : 0 ≤ m X := integral_nonneg fun _ => norm_nonneg _
  let M := m 3 + m 4
  refine ⟨2*M^2+1, by positivity, ?_⟩
  intro X u hx hxu hu
  let g := Z ((X:ℝ)^4)
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hX : 1 ≤ (X:ℝ)^4 := one_le_pow₀ (by linarith)
  have hg : IntegrableOn g (Ioc 0 4) :=
    (primitive_general _ (alpha_summable hX) 4 (by norm_num)).1
  have hmX : m X ≤ M := by
    have hX4 : X ≤ 4 := by exact_mod_cast (hxu.trans hu)
    rcases show X = 3 ∨ X = 4 by omega with rfl | rfl
    · exact le_add_of_nonneg_right (hm 4)
    · exact le_add_of_nonneg_left (hm 3)
  have hcon (a : ℝ) (ha : 0 ≤ a) : ‖conv a a u g g‖ ≤ M^2 := by
    have hs : Ioc a u ⊆ Ioc (0:ℝ) 4 := Ioc_subset_Ioc ha hu
    have hi := hg.mono_set hs
    have h₀ : 0 ≤ ∫ x in Ioc a u, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
    have h₁ : (∫ x in Ioc a u, ‖g x‖) ≤ M :=
      (setIntegral_mono_set hg.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall hs)).trans hmX
    rw [sq]
    exact (conv_bound ha ha hi hi).trans (mul_self_le_mul_self h₀ h₁)
  refine (norm_sub_le _ _).trans ((add_le_add (hcon 0 le_rfl) (hcon 2 (by norm_num))).trans ?_)
  exact le_trans (by linarith : M^2+M^2 ≤ 2*M^2+1)
    (le_mul_of_one_le_right (by positivity) (by linarith))
end TriD062V2Proof
end

section
open MeasureTheory TriD062V2Local
noncomputable section
namespace TriD062V2Proof

def realD (X N : ℕ) (x : ℝ) : ℂ := (dens ((X:ℝ)^4) N x:ℂ)

def specZ (X : ℕ) := Z ((X:ℝ)^4)

lemma z_mass {s : Set ℝ} {f g : ℝ → ℂ} (hf : IntegrableOn f s)
    (hg : IntegrableOn g s) :
    (∫ x in s, ‖g x‖) ≤ (∫ x in s, ‖f x + g x‖) + (∫ x in s, ‖f x‖) := by
  have hsum : IntegrableOn (fun x => f x + g x) s := hf.add hg
  rw [← integral_add hsum.norm hf.norm]
  refine integral_mono hg.norm (hsum.norm.add hf.norm) ?_
  intro x
  exact (show ‖g x‖ = ‖f x + g x - f x‖ by rw [add_sub_cancel_left]).trans_le (norm_sub_le _ _)

theorem bridge (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (X N : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u → u ≤ (X:ℝ)^2+1 → 2*u ≤ N →
      ‖conv 2 2 u (realD X N) (realD X N) - conv 2 2 u (specZ X) (specZ X)‖ ≤ C*u ∧
      (4 ≤ u → (∫ x in Set.Ioc (u-2) u, ‖specZ X x‖) ≤ C * Real.log X) := by
  obtain ⟨A,hA,ha⟩ := integrated_approx hRH
  obtain ⟨B,hB,hb⟩ := dens_final
  obtain ⟨_,_,hp⟩ := primitive
  refine ⟨max ((2*B+A)*A) (A+B),lt_max_of_lt_right (by positivity),?_⟩
  intro X N u hX hu hu' hN
  have hu3 : 3 ≤ u := (by exact_mod_cast hX : (3:ℝ) ≤ X).trans hu
  have hu0 : 0 ≤ u := by linarith
  let f := realD X N
  let g := specZ X
  have hf : IntegrableOn f (Set.Ioc 2 u) := (hb X N u hX hu hu').1
  have hf1 : (∫ x in Set.Ioc (2:ℝ) u, ‖f x‖) ≤ B*u := (hb X N u hX hu hu').2.1
  have hg : IntegrableOn g (Set.Ioc 2 u) :=
    (hp X hX u hu0).1.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))
  have he : (∫ x in Set.Ioc (2:ℝ) u, ‖f x + g x‖) ≤ A := ha X N u hX hu hu' hN
  constructor
  · apply (conv_diff (by norm_num) hf hg).trans
    have hg1 := (z_mass hf hg).trans (add_le_add he hf1)
    refine le_trans (b := ((2*B+A)*u)*A) ?_ ?_
    · refine mul_le_mul ?_ he (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      nlinarith [show A ≤ A*u by nlinarith]
    · rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
  · intro hu4
    have hsub : Set.Ioc (u-2) u ⊆ Set.Ioc (2:ℝ) u :=
      Set.Ioc_subset_Ioc_left (by linarith)
    have hf2 : (∫ x in Set.Ioc (u-2) u, ‖f x‖) ≤ B * Real.log X := by
      have hh := (hb X N u hX hu hu').2.2
      rwa [max_eq_right (show 2 ≤ u-2 by linarith)] at hh
    have he2 : (∫ x in Set.Ioc (u-2) u, ‖f x + g x‖) ≤ A := by
      refine le_trans ?_ he
      exact setIntegral_mono_set (hf.add hg).norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall hsub)
    apply (z_mass (hf.mono_set hsub) (hg.mono_set hsub)).trans
    have hlog := log_ge_one hX
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ (A+B))
      (by linarith : 0 ≤ Real.log X))
    nlinarith

theorem main_spectrum : ∃ C : ℝ, 0 < C ∧ ∀ (U u : ℝ), 1 ≤ U → 0 < u →
    Summable (fun p => ‖pairC U p‖) ∧
    ‖conv 0 0 u (Z U) (Z U) - ((2*u*(F U u).re:ℝ):ℂ)‖ ≤ C*u := by
  obtain ⟨C,hC,hq⟩ := reduce_pair
  refine ⟨C,hC,?_⟩
  intro U u hU hu
  have ha := expand (alpha U) (alpha_summable hU) rho rho_re u hu
  have hq' : Summable (fun p => ‖Q U u p‖) := ha.1
  have he : conv 0 0 u (Z U) (Z U) = ∑' p, Q U u p := ha.2
  rw [he]
  exact hq U u hU hu hq'

theorem real_conv (X N : ℕ) (u : ℝ) :
    conv 2 2 u (realD X N) (realD X N) =
    ((∫ x in Set.Ioc (2:ℝ) u, dens ((X:ℝ)^4) N x *
      (∫ y in Set.Ioc (2:ℝ) (u-x), dens ((X:ℝ)^4) N y)):ℝ) := by
  unfold conv realD
  simp_rw [integral_complex_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal]

end TriD062V2Proof
end
end

section
open MeasureTheory
noncomputable section
namespace TriD062V2Proof

theorem tot (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (X N : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u → u ≤ (X:ℝ)^2+1 → 2*u ≤ N →
      let U := (X:ℝ)^4
      Summable (fun p => ‖pairC U p‖) ∧
      |(∫ x in Set.Ioc (2:ℝ) u, dens U N x * (∫ y in Set.Ioc (2:ℝ) (u-x), dens U N y))
        - 2*u*(F U u).re| ≤ C*u := by
  obtain ⟨A,hA,ha⟩ := bridge hRH
  obtain ⟨B,hB,hb⟩ := boundary A hA
  obtain ⟨D,hD,hd⟩ := small
  obtain ⟨C,hC,hc⟩ := main_spectrum
  refine ⟨A + max B D + C, by positivity, ?_⟩
  intro X N u hX hu hu' hN U
  have hU : 1 ≤ U := one_le_pow₀ (by exact_mod_cast (show 1 ≤ X by omega))
  have hu0 : 0 < u := lt_of_lt_of_le (by exact_mod_cast (show 0 < X by omega)) hu
  obtain ⟨hsc,hq⟩ := hc U u hU hu0
  obtain ⟨he,hlocal⟩ := ha X N u hX hu hu' hN
  have hbnd : ‖conv 2 2 u (specZ X) (specZ X) - conv 0 0 u (specZ X) (specZ X)‖ ≤ max B D*u := by
    rw [norm_sub_rev]
    rcases le_total 4 u with h4|h4
    · exact (hb X u hX hu h4 (hlocal h4)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0.le)
    · exact (hd X u hX hu h4).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu0.le)
  refine ⟨hsc, ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← real_conv]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (conv 0 0 u (specZ X) (specZ X)) _).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hbnd)) hq

end TriD062V2Proof
end
end

section
open MeasureTheory
namespace TriD062V2Proof

theorem sf_meas_F (U : ℝ) (hs : Summable (fun p => ‖pairC U p‖)) : Measurable (F U) := by
  let f := fun (p : ℝ × ℝ) (y : ℝ) => pairC U p * e ((p.1 + p.2) * y)
  have hc : Continuous (fun y => ∑' p : ℝ × ℝ, f p y) := by
    refine continuous_tsum (fun p => ?_) hs ?_
    · unfold f e
      fun_prop
    · intro p y
      simp [f, e, Complex.norm_exp]
  exact hc.measurable.comp Real.measurable_log

theorem final_norm (C : ℝ) (_hC : 0 < C) (X : ℕ) (hX : 3 ≤ X)
    (hS : Measurable (S ((X : ℝ) ^ 4) (6 * X)))
    (hs : Summable (fun p => ‖pairC ((X : ℝ) ^ 4) p‖))
    (hbd : ∀ u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)),
      |S ((X : ℝ) ^ 4) (6 * X) u - 2 * u * (F ((X : ℝ) ^ 4) u).re| ≤ C * u) :
    let H := fun u => (S ((X : ℝ) ^ 4) (6 * X) u / u - 2 * (F ((X : ℝ) ^ 4) u).re) ^ 2 / u
    let I := Set.Icc (X : ℝ) (2 * (X : ℝ))
    IntegrableOn H I ∧ (∫ u in I, H u) ≤ C ^ 2 := by
  intro H I
  have hp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hF := Complex.continuous_re.measurable.comp (sf_meas_F _ hs)
  have hm : Measurable H := by
    exact ((((hS.div measurable_id).sub (measurable_const.mul hF)).pow_const (2 : ℕ))).div measurable_id
  have hb (u : ℝ) (hu : u ∈ I) : ‖H u‖ ≤ C ^ 2 / (X : ℝ) := by
    have hpos := hp.trans_le hu.1
    have hd := hbd u hu
    have hl : |S ((X : ℝ) ^ 4) (6 * X) u / u - 2 * (F ((X : ℝ) ^ 4) u).re| ≤ C := by
      have eq (a b : ℝ) : a / u - 2 * b = (a - 2 * u * b) / u := by field_simp
      rw [eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hd
    have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hh
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right hh hpos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hp hu.1)
  have hconst : IntegrableOn (fun _ : ℝ => C ^ 2 / (X : ℝ)) I := continuous_const.integrableOn_Icc
  have hi : IntegrableOn H I := by
    refine Integrable.mono' hconst hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with u hu
    exact hb u hu
  refine ⟨hi, ?_⟩
  refine (setIntegral_mono_on hi hconst measurableSet_Icc fun u hu =>
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hb u hu)).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : (X : ℝ) ≤ 2 * (X : ℝ)), smul_eq_mul]
  exact le_of_eq (by field_simp; ring)

end TriD062V2Proof
end

section
open MeasureTheory
noncomputable section
namespace TriD062V2Proof

theorem point_total (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ (X N : ℕ) (u : ℝ), 3 ≤ X → (X:ℝ) ≤ u → u ≤ (X:ℝ)^2+1 → 2*u ≤ N →
      let U := (X:ℝ)^4
      Summable (fun p => ‖pairC U p‖) ∧ |S U N u - 2*u*(F U u).re| ≤ C*u := by
  obtain ⟨C,hC,h⟩ := tot hRH
  refine ⟨C,hC,?_⟩
  intro X N u hX hu hu' hN U
  rw [(change_all U N u).2]
  exact h X N u hX hu hu' hN

theorem mean_total (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧
    ∀ X : ℕ, 3 ≤ X →
      let U := (X:ℝ)^4
      let H := fun u => (S U (6*X) u/u - 2*(F U u).re)^2/u
      let J := Set.Icc (X:ℝ) (2*(X:ℝ))
      Summable (fun p => ‖pairC U p‖) ∧ IntegrableOn H J ∧ (∫ u in J, H u) ≤ C := by
  obtain ⟨C,hC,h⟩ := point_total hRH
  refine ⟨C^2,by positivity,?_⟩
  intro X hX U H J
  have hX' : (3:ℝ) ≤ X := by exact_mod_cast hX
  have h' (u : ℝ) (hu : u ∈ J) : Summable (fun p => ‖pairC U p‖) ∧
      |S U (6*X) u - 2*u*(F U u).re| ≤ C*u := by
    apply h X (6*X) u hX hu.1
    · nlinarith [hu.2,sq_nonneg ((X:ℝ)-1)]
    · push_cast
      linarith [hu.2]
  have hs := (h' X ⟨le_rfl,by linarith⟩).1
  exact ⟨hs,final_norm C hC X hX (S_meas _ _) hs (fun u hu => (h' u hu).2)⟩

end TriD062V2Proof
end
end

open MeasureTheory

theorem Conjectures.TriangleLogSaving.D062V2 :
RiemannHypothesis →
∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
let D : ℝ → ℝ → ℝ → ℝ := fun u v w =>
  let I := Finset.Icc 1 (6*X)
  let A : ℝ → ℕ → ℝ := fun r n => (n:ℝ)*Real.exp (-r)
  let B : ℝ → ℕ → ℝ := fun r n =>
    if 2 ≤ A r n then ArithmeticFunction.vonMangoldt n else 0
  (∑ n ∈ I, ∑ m ∈ I, if A v n + A w m ≤ u then B v n * B w m else 0)
   - Real.exp w*(∑ n ∈ I, B v n * max 0 (u-A v n-2))
   - Real.exp v*(∑ m ∈ I, B w m * max 0 (u-A w m-2))
   + Real.exp (v+w)*(max 0 (u-4))^2/2
let J := Set.Icc (-1:ℝ) 1
let W : ℝ → ℝ → ℝ → ℝ := fun u v w =>
  P v*P w*Real.exp (-(v+w)/2)*D u v w
let S : ℝ → ℝ := fun u => ∫ v in J, ∫ w in J, W u v w
let ok : ℝ → Prop := fun u => (∀ v ∈ J, MeasureTheory.IntegrableOn (W u v) J) ∧
  MeasureTheory.IntegrableOn (fun v => ∫ w in J, W u v w) J
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let V : ℝ → ℝ → ℝ := fun y z => y+z
let c : ℝ → ℝ → ℂ := fun y z =>
  ((mult y * mult z:ℕ):ℂ)*(Real.exp (-(V y z)/U):ℂ)*
  Complex.Gamma (ρ y)*Complex.Gamma (ρ z)/Complex.Gamma (1+ρ y+ρ z)
let w : ℝ × ℝ → ℂ := fun p => if 0 < p.1 ∧ 0 < p.2 then c p.1 p.2 else 0
let F : ℝ → ℂ := fun u => ∑' p : ℝ × ℝ, w p * e (V p.1 p.2 * Real.log u)
let I := Set.Icc (X:ℝ) (2*(X:ℝ))
let H : ℝ → ℝ := fun u => (S u/u-2*(F u).re)^2/u
Summable (fun p => ‖w p‖) ∧
(∀ u ∈ I, ok u) ∧ MeasureTheory.IntegrableOn H I ∧
(∫ u in I, H u) ≤ C*(Real.log X)^(4-η) := by
  intro hRH
  obtain ⟨C,hC,h⟩ := TriD062V2Proof.mean_total hRH
  refine ⟨1/2,C,by norm_num,by norm_num,hC,?_⟩
  intro X hX U P D J W S ok e ρ mult V c w F I H
  obtain ⟨hs,hi,hb⟩ := h X hX
  refine ⟨hs,fun u _ => (TriD062V2Proof.change_all U (6*X) u).1,hi,?_⟩
  exact hb.trans (le_mul_of_one_le_right hC.le
    (Real.one_le_rpow (TriD062V2Local.log_ge_one hX) (by norm_num)))
