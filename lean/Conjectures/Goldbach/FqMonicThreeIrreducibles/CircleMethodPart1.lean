import Conjectures.Goldbach.FqMonicThreeIrreducibles.NumericCutoffPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.RayFrequenciesPart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

namespace FqMonicThree.RayApprox
open FqMonicThreeCutoff

def ascendingLower (t:ℕ) : ℚ :=
  (1-(t:ℚ)/((t:ℚ)-1)^2)*(1-1/(2*((t:ℚ)-1)^2))

theorem ascending_lower_le (q t:ℕ) (ht:3≤t) (hl:t≤q) :
    (ascendingLower t:ℝ)≤(singularLower q:ℝ) := by
  let x:ℝ:=q
  let y:ℝ:=t
  have htR:3≤y:=by dsimp [y];exact_mod_cast ht
  have hxy:y≤x:=by dsimp [x,y];exact_mod_cast hl
  have x1:0<x-1:=by linarith
  have y1:0<y-1:=by linarith
  have xp:0<(x-1)^2:=pow_pos x1 _
  have yp:0<(y-1)^2:=pow_pos y1 _
  have y4:4≤(y-1)^2:=by nlinarith [sq_nonneg (y-3)]
  have xy2:(y-1)^2≤(x-1)^2:=pow_le_pow_left₀ y1.le (by linarith) _
  have xin:1/(x-1)^2≤1:=(div_le_one xp).mpr (by linarith)
  have tf:x/(x-1)^2≤y/(y-1)^2:=by
    apply (div_le_div_iff₀ xp yp).mpr
    have H:0≤x*y-1:=by nlinarith [mul_nonneg (show 0≤x-1 by linarith) (show 0≤y by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) H]
  have hB:=one_add_mul_le_pow (a:=-(1/(x-1)^2)) (by linarith only [xin]) q
  change 1+x*(-(1/(x-1)^2)) ≤ (1+(-(1/(x-1)^2)))^q at hB
  rw [←sub_eq_add_neg,show 1+x*(-(1/(x-1)^2))=1-x/(x-1)^2 by ring] at hB
  have hfirst:1-y/(y-1)^2≤(1-1/(x-1)^2)^q := (sub_le_sub_left tf _).trans hB
  have lo:0≤1-y/(y-1)^2:=by
    apply sub_nonneg.mpr
    exact (div_le_one yp).mpr (by nlinarith [sq_nonneg (y-3)])
  have nd:x^3*(x-1)≤(x^2-1)^2:=by
    nlinarith only [mul_nonneg (show 0≤x-2 by linarith) (sq_nonneg x)]
  have xp2 : 0<x^2-1:=by nlinarith [sq_nonneg (x-3)]
  have den:0<2*(x^2-1)^2*(x-1):=mul_pos (mul_pos (by norm_num) (pow_pos xp2 _)) x1
  have h2:x^3/(2*(x^2-1)^2*(x-1))≤1/(2*(x-1)^2):=by
    apply (div_le_div_iff₀ den (mul_pos (by norm_num) xp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right nd (show 0≤2*(x-1) by linarith)]
  have hcmp:1/(2*(x-1)^2)≤1/(2*(y-1)^2):=
    one_div_le_one_div_of_le (mul_pos (by norm_num) yp) (mul_le_mul_of_nonneg_left xy2 (by norm_num))
  have hsecond:=sub_le_sub_left (h2.trans hcmp) 1
  have l2:0≤1-1/(2*(y-1)^2):=by
    apply sub_nonneg.mpr
    exact (div_le_one (mul_pos (by norm_num) yp)).mpr (by linarith)
  unfold ascendingLower singularLower
  push_cast
  exact mul_le_mul hfirst hsecond l2 (lo.trans hfirst)

private theorem base5 : singularLower 5 ≤ ascendingLower 6 := by decide +kernel
private theorem base7 : singularLower 7 ≤ ascendingLower 8 := by decide +kernel

theorem singular_lower_base (b q:ℕ) (hb:b=5 ∨ b=7) (hq:b≤q) :
    (singularLower b:ℝ)≤(singularLower q:ℝ) := by
  by_cases h:q=b
  · subst q;exact le_rfl
  rcases hb with rfl|rfl
  · exact (Rat.cast_le.mpr base5).trans (ascending_lower_le q 6 (by decide) (by omega))
  · exact (Rat.cast_le.mpr base7).trans (ascending_lower_le q 8 (by decide) (by omega))

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem inverse_half_pow (q n:ℕ) :
    (q:ℝ)^(-(n:ℝ)/2)=Real.sqrt (1/(q:ℝ)^n) := by
  rw [show -(n:ℝ)/2=(n:ℝ)*(-(1/(2:ℝ))) by ring,Real.rpow_natCast_mul (Nat.cast_nonneg q),
    Real.rpow_neg_eq_inv_rpow,←Real.sqrt_eq_rpow,one_div]

theorem true_power_error (q m:ℕ) (hm:0<m) :
    (3/2:ℝ)*m*(q:ℝ)^(-((m+1:ℕ)-(2:ℝ))/2)+3*(m+1:ℕ)*(q:ℝ)^(-(m:ℝ)/2) =
      powerError m q := by
  have H:((m+1:ℕ):ℝ)-2=((m-1:ℕ):ℝ):=by rw [Nat.cast_sub (by omega)];push_cast;ring
  rw [H,inverse_half_pow,inverse_half_pow,powerError,Nat.cast_add,Nat.cast_one]

theorem real_part_payment (v:ℝ) (M:ℂ) (e:ℝ) (h:‖(v:ℂ)-M‖≤e) : M.re-e≤v := by
  have hh:=Complex.re_le_norm (M-(v:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re,norm_sub_rev] at hh
  linarith

variable {K:Type*} [Field K] [Finite K]

theorem actual_euler_numeric (F:K[X]) (m:ℕ) (hq:5≤Nat.card K) :
    (singularLower (Nat.card K):ℝ)-omittedCentres m (Nat.card K) ≤
      finiteSingularTrunc F (centrePrimes K (m/2)) (m/2) := by
  let q:=Nat.card K
  have hqR:5≤(q:ℝ):=by exact_mod_cast hq
  have hpos:0<(q:ℝ):=by linarith
  have h:=fullTrunc_five F (m/2) hq
  refine le_trans (le_of_eq ?_) h
  change ((singularLower q:ℚ):ℝ)-omittedCentres m q=
    (1-1/((q:ℝ)-1)^2)^q*(1-(q:ℝ)^4/(2*((q:ℝ)^2-1)^2*(q:ℝ)*((q:ℝ)-1)))-
    (9/4)/((q:ℝ)^(m/2)*((q:ℝ)-1))
  unfold singularLower omittedCentres
  push_cast
  have hq2:(q:ℝ)^2-1≠0:=by nlinarith
  have hq1:(q:ℝ)-1≠0:=by linarith
  field_simp [hpos.ne',hq1,hq2,(pow_pos hpos (m/2)).ne']

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThree.TracePolynomial
open scoped BigOperators Classical

/-- The first two nonnegative terms of the real logarithmic power series. -/
theorem exp_quadratic_clip (x:ℝ) (hx:0≤x) (hx':x<1) : Real.exp (x+x^2/2)≤1/(1-x) := by
  have hh:=Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx).trans_lt hx')
  have hl:=sum_le_hasSum (Finset.range 2)
    (fun i _=>div_nonneg (pow_nonneg hx (i+1)) (by positivity)) hh
  have h:x+x^2/2≤ -Real.log (1-x):=by
    convert hl using 1;norm_num [Finset.sum_range_succ]
  calc
    _ ≤ Real.exp (-Real.log (1-x)) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_neg,Real.exp_log (sub_pos.mpr hx'),one_div]

variable {K:Type*} [Field K] [Finite K]

theorem prime_loss_second_order (S:Finset K[X]) (hs:PrimeList S) :
    let Q:ℝ:=Nat.card K
    let x:=Q/(Q-1)^2
    (∑p∈S,primeLoss (Nat.card K) p.natDegree) ≤ x+x^2/2 := by
  classical
  let Q:ℝ:=Nat.card K
  let x:=Q/(Q-1)^2
  let A:=S.filter (fun p=>p.natDegree=1)
  let B:=S.filter (fun p=>¬p.natDegree=1)
  have hQ:1<Q:=by dsimp [Q];exact_mod_cast Finite.one_lt_card (α:=K)
  have hc : A.card≤Nat.card K:=by simpa [A] using primeList_degree_mass S hs 1
  have hA:(∑p∈A,primeLoss (Nat.card K) p.natDegree)≤x := by
    have he:(∑p∈A,primeLoss (Nat.card K) p.natDegree)=A.card*primeLoss (Nat.card K) 1:=by
      calc
        _ = ∑_p∈A,primeLoss (Nat.card K) 1 := by
          refine Finset.sum_congr rfl fun p hp=>?_
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by simp [nsmul_eq_mul]
    rw [he]
    change (A.card:ℝ)*(1/(Q^1-1)^2)≤Q/(Q-1)^2
    rw [pow_one,←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change (A.card:ℝ)≤(Nat.card K:ℝ)
    exact_mod_cast hc
  have hb:PrimeList B:=fun p hp=>hs p (Finset.mem_filter.mp hp).1
  have hB:=primeLoss_ge_two_le B hb (fun p hp=>by
    have h1: p.natDegree≠1:=(Finset.mem_filter.mp hp).2
    have h2:0<p.natDegree:=(hb p hp).2.natDegree_pos
    omega)
  have hratio:Q*(Q-1)/(Q+1)^2≤1:=(div_le_one (sq_pos_of_pos (by linarith))).mpr (by nlinarith)
  have ht:Q^4/(2*(Q^2-1)^2*Q*(Q-1))≤x^2/2 := calc
    _ = (x^2/2)*(Q*(Q-1)/(Q+1)^2) := by
      dsimp [x]
      field_simp [show Q≠0 by linarith,show Q-1≠0 by linarith,
        show Q+1≠0 by linarith,show Q^2-1≠0 by nlinarith]; ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (show 0≤x^2/2 by positivity)
  rw [←Finset.sum_filter_add_sum_filter_not S (fun p=>p.natDegree=1)]
  exact add_le_add hA (hB.trans ht)

noncomputable def layerTotientWeight (q:ℕ) (B:Finset K[X]) : ℝ :=
  ∏p∈B,1/((q:ℝ)^p.natDegree-1)

/-- Exact per-degree positive density budget, for every genuine finite irreducible list, q ≥ 3. -/
theorem prime_layer_totient (S:Finset K[X]) (hs:PrimeList S) (k:ℕ) (hq:3≤Nat.card K) :
    (∑B∈primeLayer S k,layerTotientWeight (Nat.card K) B) ≤
      1/(1-(Nat.card K:ℝ)/((Nat.card K:ℝ)-1)^2) := by
  classical
  let T:=primeLayer S k
  let Q:ℝ:=Nat.card K
  let x:=Q/(Q-1)^2
  let s:=∑p∈S,primeLoss (Nat.card K) p.natDegree
  let w:=layerTotientWeight (K:=K) (Nat.card K)
  have hQ:3≤Q:=by dsimp [Q];exact_mod_cast hq
  have hpos:0<Q:=by linarith
  have hQQ:0<Q^k:=pow_pos hpos k
  have hcard:(T.card:ℝ)≤Q^k:=by dsimp [T,Q];exact_mod_cast primeLayer_card_le S hs k
  have hsq (B:Finset K[X]):w B^2=∏p∈B,primeLoss (Nat.card K) p.natDegree:=by
    simp [w,layerTotientWeight,primeLoss,Finset.prod_pow]
  have hmass:(∑B∈T,w B^2)≤Real.exp (2*s)/Q^k:=by
    simp_rw [hsq]
    exact lossLayer_bound S hs k
  have factors:=Finset.sum_mul_sq_le_sq_mul_sq T (fun _=>(1:ℝ)) w
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at factors
  have hbound:(∑B∈T,w B)^2≤Real.exp s^2:=calc
    _ ≤ (T.card:ℝ)*(∑B∈T,w B^2) := factors
    _ ≤ Q^k*(Real.exp (2*s)/Q^k) := mul_le_mul hcard hmass
      (Finset.sum_nonneg fun _ _=>sq_nonneg _) hQQ.le
    _ = _ := by rw [show 2*s=s+s by ring,Real.exp_add];field_simp
  have hx : 0≤x:=by dsimp [x];positivity
  have hx' : x<1:=by
    apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
    nlinarith [mul_nonneg (show 0≤Q-3 by linarith) (show 0≤Q-1 by linarith)]
  exact ((le_of_sq_le_sq hbound (Real.exp_pos s).le).trans
    (Real.exp_le_exp.mpr (prime_loss_second_order S hs))).trans (exp_quadratic_clip x hx hx')

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open scoped BigOperators Classical

/-- Updating the other two copies only on true centers.  z and E can be stratified
by modulus degree afterwards, so no frequency-count factor is lost in Cauchy. -/
theorem centre_second_payment {I:Type*} (s:Finset I) (t S B C:I→ℂ) (z E:I→ℝ) (p:ℝ)
    (ht:∀i∈s,‖t i‖=1) (hC:∀i∈s,‖C i‖≤z i) (hB:∀i∈s,‖B i‖≤z i)
    (hE:∀i∈s,‖S i-B i‖≤E i) (hS:(∑i∈s,‖S i‖^2)≤p) :
    ‖(∑i∈s,t i*C i*S i^2)-(∑i∈s,t i*C i*B i^2)‖ ≤
      Real.sqrt (p*(∑i∈s,z i^2*E i^2)) + ∑i∈s,z i^2*E i := by
  classical
  have per (i) (hi:i∈s):‖t i*C i*S i^2-t i*C i*B i^2‖ ≤ z i*E i*‖S i‖+z i^2*E i := by
    have hz:0≤z i:=(norm_nonneg _).trans (hC i hi)
    have he:0≤E i:=(norm_nonneg _).trans (hE i hi)
    rw [show t i*C i*S i^2-t i*C i*B i^2 = t i*C i*(S i-B i)*(S i+B i) by ring]
    simp only [norm_mul,ht i hi,one_mul]
    calc
      _ ≤ (z i*E i)*(‖S i‖+z i) :=
        mul_le_mul (mul_le_mul (hC i hi) (hE i hi) (norm_nonneg _) hz)
          ((norm_add_le _ _).trans (add_le_add le_rfl (hB i hi)))
          (norm_nonneg _) (mul_nonneg hz he)
      _ = _ := by ring
  have cs : (∑i∈s,z i*E i*‖S i‖) ≤ Real.sqrt (p*(∑i∈s,z i^2*E i^2)) := by
    have hh:=Real.sum_mul_le_sqrt_mul_sqrt s (fun i=>z i*E i) (fun i=>‖S i‖)
    simp only [mul_pow] at hh
    have hpos:0≤∑i∈s,z i^2*E i^2:=Finset.sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [←Real.sqrt_mul hpos,mul_comm (∑i∈s,z i^2*E i^2)] at hh
    exact hh.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hS hpos))
  rw [←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum per).trans (by
    rw [Finset.sum_add_distrib];exact add_le_add cs le_rfl))

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

/-- The actual high-arc energy is charged once, rather than twice as the full unrestricted mass. -/
theorem circle_partition_payment {I:Type*} [Fintype I] [DecidableEq I] (hi:Finset I)
    (t A S M : I→ℂ) (ht:∀i,‖t i‖=1) (lam ν p q:ℝ) (hlam:0≤lam) (hν:0≤ν)
    (hS:(∑i,‖S i‖^2)≤p) (hA:(∑i,‖A i‖^2)≤q)
    (hlo:∀i∈hiᶜ,‖A i-M i‖≤lam) (hhi:∀i∈hi,‖S i‖≤ν) :
    let X:=∑i∈hi,‖S i‖^2
    ‖(∑i,t i*A i*S i^2) - (∑i∈hiᶜ,t i*M i*S i^2)‖ ≤
      lam*(p-X)+ν*Real.sqrt (q*X) := by
  classical
  let X:=∑i∈hi,‖S i‖^2
  let Y:=∑i∈hi,‖A i‖^2
  dsimp only
  have hx:0≤X:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hy:Y≤q:=(Finset.sum_le_univ_sum_of_nonneg (fun i=>sq_nonneg (‖A i‖))).trans hA
  have hcomp:(∑i∈hiᶜ,‖S i‖^2)≤p-X:= by
    apply le_sub_iff_add_le.mpr
    exact (hi.sum_compl_add_sum (fun i=>‖S i‖^2)).le.trans hS
  have low:‖∑i∈hiᶜ,t i*(A i-M i)*S i^2‖ ≤ lam*(p-X) := calc
    _ ≤ ∑i∈hiᶜ,‖t i*(A i-M i)*S i^2‖ := norm_sum_le _ _
    _ ≤ ∑i∈hiᶜ,lam*‖S i‖^2 := by
      refine Finset.sum_le_sum fun i h=>?_
      rw [norm_mul,norm_mul,ht,one_mul,norm_pow]
      exact mul_le_mul_of_nonneg_right (hlo i h) (sq_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left hcomp hlam
  have cs:(∑i∈hi,‖A i‖*‖S i‖)≤Real.sqrt (q*X) := calc
    _ ≤ Real.sqrt Y * Real.sqrt X := Real.sum_mul_le_sqrt_mul_sqrt hi _ _
    _ = Real.sqrt (Y*X) := (Real.sqrt_mul (Finset.sum_nonneg fun _ _=>sq_nonneg _) _).symm
    _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hy hx)
  have high:‖∑i∈hi,t i*A i*S i^2‖≤ν*Real.sqrt (q*X) := calc
    _ ≤ ∑i∈hi,‖t i*A i*S i^2‖ := norm_sum_le _ _
    _ ≤ ∑i∈hi,ν*(‖A i‖*‖S i‖) := by
      refine Finset.sum_le_sum fun i h=>?_
      rw [norm_mul,norm_mul,ht,one_mul,norm_pow,show ‖A i‖*‖S i‖^2=‖S i‖*(‖A i‖*‖S i‖) by ring]
      exact mul_le_mul_of_nonneg_right (hhi i h) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left cs hν
  have he:(∑i,t i*A i*S i^2)-(∑i∈hiᶜ,t i*M i*S i^2)=
      (∑i∈hiᶜ,t i*(A i-M i)*S i^2)+(∑i∈hi,t i*A i*S i^2) := by
    rw [←hi.sum_compl_add_sum (fun i=>t i*A i*S i^2)]
    simp_rw [mul_sub,sub_mul,Finset.sum_sub_distrib]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add low high)

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Finite-field instance: the left side is the actual weighted polynomial representation count. -/
theorem real_circle_partition (m:ℕ) (hm:0<m) (F:K[X]) (hF:F.Monic) (hd:F.natDegree=m+1)
    (ψ:AddChar K ℂ) (hψ:ψ≠1) (hi:Finset (Fin m→K)) (M:(Fin m→K)→ℂ)
    (lam ν:ℝ) (hlam:0≤lam) (hν:0≤ν)
    (hlo:∀a∈hiᶜ,‖realSpectrum a ψ (some (F.coeff m-2))-M a‖≤lam)
    (hhi:∀a∈hi,‖realSpectrum a ψ none‖≤ν) :
    let X:=∑a∈hi,‖realSpectrum a ψ none‖^2
    ‖(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℂ)/(Nat.card K:ℂ)^(2*m)-
      (∑a∈hiᶜ,frequencyChar ψ a (-lowerCoeffs m F)*M a*(realSpectrum a ψ none)^2)‖ ≤
        lam*((m:ℝ)-X)+ν*Real.sqrt (((m:ℝ)+1)*X) := by
  rw [←flagged_coord_circle_eq_mass m F hF hd ψ hψ]
  exact circle_partition_payment hi _ _ _ _ (fun a=>by simp) _ _ _ _ hlam hν
    (full_coord_energy_le m hm ψ hψ) (flagged_coord_energy_le m (F.coeff m-2) ψ hψ) hlo hhi

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open scoped BigOperators Classical

theorem sum_by_radius {I:Type*} (C:Finset I) (d:I→ℕ) (D:ℕ) (w:I→ℝ) (u:ℕ→ℝ)
    (hd:∀i∈C,d i≤D) :
    (∑i∈C,w i*u (d i))=
      ∑k∈Finset.range (D+1),(∑i∈C.filter (fun x=>d x=k),w i)*u k := by
  classical
  calc
    _ = ∑i∈C,∑k∈Finset.range (D+1),if d i=k then w i*u k else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      symm
      rw [Finset.sum_eq_single (d i)]
      · simp
      · intro j _ h;exact ite_eq_right (Ne.symm h)
      · intro h;exact (h (Finset.mem_range.mpr (by have h':=hd i hi;omega))).elim
    _ = ∑k∈Finset.range (D+1),∑i∈C,if d i=k then w i*u k else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul,Finset.sum_filter]

theorem degree_moment_payment {I:Type*} (C:Finset I) (d:I→ℕ) (D:ℕ)
    (z:I→ℝ) (err:ℕ→ℝ) (Z:ℝ) (hd:∀i∈C,d i≤D)
    (hver:∀k≤D,(∑i∈C.filter (fun x=>d x=k),z i^2)≤Z)
    (herr:∀k≤D,0≤err k) :
    ((∑i∈C,z i^2*err (d i))≤Z*(∑k∈Finset.range (D+1),err k)) ∧
    ((∑i∈C,z i^2*err (d i)^2)≤Z*(∑k∈Finset.range (D+1),err k^2)) := by
  classical
  have h (u:ℕ→ℝ) (hu:∀k≤D,0≤u k):
      (∑i∈C,z i^2*u (d i))≤Z*(∑k∈Finset.range (D+1),u k) := by
    rw [sum_by_radius C d D (fun i=>z i^2) u hd,Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi=>?_
    have hit : i≤D:=by have hh:=Finset.mem_range.mp hi;omega
    exact mul_le_mul_of_nonneg_right (hver i hit) (hu i hit)
  exact ⟨h err herr,h (fun i=>err i^2) (fun _ _=>sq_nonneg _)⟩

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K]

noncomputable abbrev residueUnitsFintype (g:K[X]) (hg:g.Monic) : Fintype (AdjoinRoot g)ˣ :=
  letI : Finite (AdjoinRoot g) := Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  Fintype.ofFinite _

noncomputable abbrev tagFintype (m D:ℕ) (h:2*D≤m) : Fintype (CentreTag K D) :=
  Fintype.ofInjective _ (centreLabel_injective m D h)

noncomputable def tagMean {D:ℕ} (t:CentreTag K D) (ψ:AddChar K ℂ) : ℂ :=
  letI := residueUnitsFintype t.1.1 t.1.2.1
  finiteMean t.1.1 t.2.1 ψ

noncomputable def tagModel (m:ℕ) {D:ℕ} (t:CentreTag K D) (ψ:AddChar K ℂ) (c:Option K) : ℂ :=
  ψ (anchor m t.1.1 t.2.1 c)*tagMean t ψ

theorem tagModel_norm (m:ℕ) {D:ℕ} (t:CentreTag K D) (ψ:AddChar K ℂ) (c:Option K) :
    ‖tagModel m t ψ c‖=‖tagMean t ψ‖ := by simp [tagModel]

omit [Fintype K] in
theorem target_twist (m:ℕ) (a:Fin m→K) (ψ:AddChar K ℂ) (F:K[X]) :
    frequencyChar ψ a (-lowerCoeffs m F)=ψ (-(inputLinear a F)) := by
  rw [AddChar.map_neg_eq_inv,input_character,AddChar.map_neg_eq_inv]

theorem tag_model_product (m D:ℕ) (t:CentreTag K D) (ψ:AddChar K ℂ)
    (F:K[X]) (hF:F.Monic) (hd:F.natDegree=m+1) :
    frequencyChar ψ (centreLabel m D t) (-lowerCoeffs m F) *
      tagModel m t ψ (some (F.coeff m-2)) * (tagModel m t ψ none)^2 =
      ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F))) * (tagMean t ψ)^3 := by
  rw [target_twist]
  let B:=t.2.1
  have he:=center_phase_cancellation m t.1.1 B ψ F hF hd
  unfold tagModel
  rw [←he]
  dsimp only [centreLabel,B]
  ring

theorem tag_model_three [CharP K 3] (m D:ℕ) (t:CentreTag K D) (ψ:AddChar K ℂ)
    (F:K[X]) (hd:F.natDegree<m) :
    frequencyChar ψ (centreLabel m D t) (-lowerCoeffs m F) * (tagModel m t ψ none)^3 =
      ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F))) * (tagMean t ψ)^3 := by
  rw [target_twist,tagModel,mul_pow,←mul_assoc,centreLabel,center_phase_three _ _ _ _ _ hd]

noncomputable def rationalCentres (m D:ℕ) : Finset (Fin m→K) := by
  classical
  exact Finset.univ.filter fun a=>∃t:CentreTag K D,centreLabel m D t=a

theorem mem_rationalCentres (m D:ℕ) (a:Fin m→K) :
    a∈rationalCentres m D ↔ ∃t:CentreTag K D,centreLabel m D t=a := by
  classical
  simp [rationalCentres]

theorem centre_resum {m D:ℕ} (h:2*D≤m) [Fintype (CentreTag K D)]
    {T:Type*} [AddCommMonoid T] (f:(Fin m→K)→T) :
    (∑a∈rationalCentres m D,f a)=∑t:CentreTag K D,f (centreLabel m D t) := by
  classical
  have hc : rationalCentres (K:=K) m D = Finset.univ.image (centreLabel m D) := by
    ext a
    simp [mem_rationalCentres]
  rw [hc,Finset.sum_image (by
    intro a _ b _ hab
    exact centreLabel_injective m D h hab)]

end FqMonicThree.RayApprox

end

section

/-! Cross-lane glue: the degree-layer energy of the actual RayApprox labels. -/
namespace FqMonicThree.RayApprox
open Polynomial FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] [Fintype K]

private theorem univ_eq_for_inst {α : Type*} (i j : Fintype α) :
    @Finset.univ α i = @Finset.univ α j := congrArg (fun a : Fintype α => @Finset.univ α a) (Subsingleton.elim i j)

private theorem resFinite (g : K[X]) (hg:g.Monic) : Finite (AdjoinRoot g) :=
  Finite.of_equiv (Fin g.natDegree→K) (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm

/-- The pointwise high-degree saving on exactly the unit-mean appearing in RayTrueArcs. -/
theorem trueFiniteMean_high (g:K[X]) (hg:g.Monic) (B:ResidueForm g) (hB:PrimitiveForm g B)
    (ψ:AddChar K ℂ) (hψ:ψ≠1) [H:Fintype (AdjoinRoot g)ˣ] :
    ‖finiteMean g B ψ‖≤1/((Fintype.card K:ℝ)-1)^g.natDegree := by
  classical
  let := resFinite g hg
  have hp := (primitive_form_iff B ψ hψ).mp ((formNondeg_quotient g B).mpr hB)
  have hh := norm_primitive_poly_mean g hg (ψ.compAddMonoidHom B.toAddMonoidHom) hp
  have hI : H=Fintype.ofFinite (AdjoinRoot g)ˣ := Subsingleton.elim _ _
  subst H
  simpa [finiteMean,unitCharSum,←Nat.card_eq_fintype_card] using hh

/-- Degree filtered energy, reindexed in the actual all-primitive supplied Fintype, never a
cardinality approximation or a change of the chosen additive character. -/
theorem trueTag_energy_layer (D k:ℕ) (hk:k≤D) [H:Fintype (CentreTag K D)]
    (ψ:AddChar K ℂ) (hψ:ψ≠1) :
    (∑t∈Finset.univ.filter (fun t:CentreTag K D => t.1.1.natDegree=k), ‖tagMean t ψ‖^2) =
      ∑B∈primeLayer (centrePrimes K k) k,∏p∈B,1/((Nat.card K:ℝ)^p.natDegree-1) := by
  classical
  let M := {g:K[X] // g.Monic ∧ g.natDegree≤D}
  let T := fun g:M => {B:ResidueForm g.1 // PrimitiveForm g.1 B}
  let em : ↑(centreModuli K D)≃M := Equiv.subtypeEquivRight (fun g => mem_centreModuli_iff g D)
  let _ : Fintype M := Fintype.ofEquiv (↑(centreModuli K D)) em
  let _ (g:M) : Finite (AdjoinRoot g.1) := resFinite g.1 g.2.1
  let _ (g:M) : Finite (ResidueForm g.1) := Finite.of_injective (fun B:ResidueForm g.1 => (B:AdjoinRoot g.1→K)) DFunLike.coe_injective
  let _ (g:M) : Fintype (T g) := Fintype.ofFinite _
  have hh : H = (Sigma.instFintype (κ:=T) : Fintype (Sigma T)) := Subsingleton.elim _ _
  subst H
  have hper (g:M) : (∑ B:T g,‖tagMean (⟨g,B⟩:CentreTag K D) ψ‖^2) = denomSecondWeight g.1 := by
    have h := denomSecond_forms g.1 g.2.1 ψ hψ
    simp only [tagMean,finiteMean,unitCharSum,mul_one,
      AddChar.compAddMonoidHom_apply,LinearMap.toAddMonoidHom_coe, ←Nat.card_eq_fintype_card,
      denomSecondWeight,g.2.1,↓reduceDIte,PrimitiveForm,T] at h ⊢
    refine Eq.trans ?_ h
    apply Finset.sum_congr (univ_eq_for_inst _ _)
    intro B _
    congr 2
  rw [←actual_centre_energy_layer,Finset.sum_filter]
  calc
    _ = ∑g:M,∑B:T g,if g.1.natDegree=k then ‖tagMean (⟨g,B⟩:CentreTag K D) ψ‖^2 else 0 :=
      Fintype.sum_sigma (fun t:CentreTag K D => if t.1.1.natDegree=k then ‖tagMean t ψ‖^2 else 0)
    _ = ∑g:M,if g.1.natDegree=k then denomSecondWeight g.1 else 0 := by
      apply Finset.sum_congr rfl;intro g _;by_cases h:g.1.natDegree=k <;> simp [h,hper]
    _ = ∑g∈centreModuli K D,if g.natDegree=k then denomSecondWeight g else 0 := by
      let w:=fun g:K[X] => if g.natDegree=k then denomSecondWeight g else 0
      exact (Equiv.sum_comp em (fun a:M => w a.1)).symm.trans (Finset.sum_coe_sort (centreModuli K D) w)
    _ = _ := by
      rw [←Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext g;simp only [Finset.mem_filter,mem_centreModuli_iff,mem_monicDegreePolys_iff]
      constructor
      · rintro ⟨⟨hm,_⟩,hd⟩;exact ⟨hm,hd⟩
      · rintro ⟨hm,hd⟩;exact ⟨⟨hm,hd ▸ hk⟩,hd⟩
/-- The exact per-degree cap used by degree_moment_payment now holds for the real label set. -/
theorem trueTag_energy_bound (D k:ℕ) (hk:k≤D) [Fintype (CentreTag K D)]
    (ψ:AddChar K ℂ) (hψ:ψ≠1) (hq:3≤Nat.card K) :
    (∑t∈Finset.univ.filter (fun t:CentreTag K D => t.1.1.natDegree=k), ‖tagMean t ψ‖^2) ≤
      1/(1-(Nat.card K:ℝ)/((Nat.card K:ℝ)-1)^2) := by
  rw [trueTag_energy_layer D k hk ψ hψ]
  exact prime_layer_totient _ (centrePrimes_primeList k) k hq

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

def HasMixedRootBound (K:Type*) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (g:K[X]),g.Monic → ∀ (ℓ n:ℕ), 0<n → ∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ,χ≠1 →
   ‖mixedLambdaAt K g ℓ n χ‖≤((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^n)

def HasPrimitiveMeanBound (ψ:AddChar K ℂ) : Prop :=
  ∀ (g:K[X]) (hg:g.Monic) (B:ResidueForm g),PrimitiveForm g B →
    letI := residueUnitsFintype g hg
    ‖finiteMean g B ψ‖≤1/((Fintype.card K:ℝ)-1)^g.natDegree

noncomputable def bRadius (q m d ℓ k:ℕ) : ℝ :=
  ((d+ℓ-1:ℕ):ℝ)*Real.sqrt ((q:ℝ)^(d+ℓ-k)/(q:ℝ)^m)+2*d/(q:ℝ)^m

noncomputable def routedModel (m D:ℕ) (ψ:AddChar K ℂ) (c:Option K) (a:Fin m→K) : ℂ := by
  classical
  exact if h:∃t:CentreTag K D,centreLabel m D t=a then tagModel m (Classical.choose h) ψ c else 0

omit [DecidableEq K] in
theorem routed_at (m D:ℕ) (h:2*D≤m) (ψ:AddChar K ℂ) (c:Option K) (t:CentreTag K D) :
    routedModel m D ψ c (centreLabel m D t)=tagModel m t ψ c := by
  classical
  have hh : ∃s:CentreTag K D,centreLabel m D s=centreLabel m D t := ⟨t,rfl⟩
  rw [routedModel,dite_eq_left hh,centreLabel_injective m D h (Classical.choose_spec hh)]

omit [DecidableEq K] in
theorem routed_out (m D:ℕ) (ψ:AddChar K ℂ) (c:Option K) (a:Fin m→K)
    (ha:a∉rationalCentres m D) : routedModel m D ψ c a=0 := by
  classical
  rw [routedModel,dite_eq_right (fun h=>ha ((mem_rationalCentres _ _ _).mpr h))]

def FreeApprox {m:ℕ} (H D:ℕ) (a:Fin m→K) : Prop :=
  ∃g:K[X], g.Monic ∧ g.natDegree≤D ∧ Kills (inputLinear a) H g ∧
    ∃i<m,residual (inputLinear a) g (X^i)≠0

noncomputable def highArcs (m H D:ℕ) : Finset (Fin m→K) := by
  classical
  exact Finset.univ.filter fun a=>a∉rationalCentres m D ∧ ¬FreeApprox H D a

theorem high_mem (m H D:ℕ) (a:Fin m→K) :
    a∈highArcs m H D ↔ a∉rationalCentres m D ∧ ¬FreeApprox H D a := by
  classical
  simp [highArcs]

theorem high_nonempty_forces (m H D:ℕ) (a:Fin m→K) (hh:a∈highArcs m H D) : D<H := by
  obtain ⟨hc,hfree⟩:=(high_mem m H D a).mp hh
  rcases true_partition a H D with h | ⟨g,hg,hle,hk,_,hd⟩
  · exact (hc ((mem_rationalCentres _ _ _).mpr h)).elim
  by_contra! hn
  have hdg:g.natDegree≤D:=hle.trans hn
  exact hfree ⟨g,hg,hdg,hk,hd.resolve_left (Nat.not_lt.mpr hdg)⟩

theorem lower_arc_profile (m H D:ℕ) (hDm:2*D≤m) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (c:K) (hr:HasMixedRootBound K) (lam:ℝ)
    (h1:∀d≤D,bRadius (Fintype.card K) m d 1 0≤lam)
    (h2:∀d≤D,let ℓ:=actualLevel (m:=m) (some c) H d
      bRadius (Fintype.card K) m d ℓ (actualSaving (some c) ℓ)≤lam)
    (a:Fin m→K) (ha:a∉highArcs m H D) :
    ‖realSpectrum a ψ (some c)-routedModel m D ψ (some c) a‖≤lam := by
  classical
  by_cases hcen:a∈rationalCentres m D
  · obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp hcen
    rw [routed_at _ _ hDm]
    let _ := residueUnitsFintype t.1.1 t.1.2.1
    exact (center_budget t.1.1 t.1.2.1 m t.2.1 ψ (some c) (Nat.succ_pos m)
      (hr _ t.1.2.1 1 (m+1) (Nat.succ_pos m))).trans (h1 _ t.1.2.2)
  · by_contra! hbad
    have hf:FreeApprox H D a:=by
      by_contra hn
      exact ha ((high_mem _ _ _ _).mpr ⟨hcen,hn⟩)
    obtain ⟨g,hg,hd,hk,hf⟩:=hf
    let _ := residueUnitsFintype g hg
    have h:=free_spectrum_bound a ψ hψ (some c) H g hg hk hf (Nat.succ_pos m)
      (hr g hg _ (m+1) (Nat.succ_pos m))
    rw [routed_out _ _ _ _ _ hcen,sub_zero] at hbad
    exact (not_lt_of_ge (h.trans (h2 _ hd))) hbad

theorem high_arc_profile (m H D:ℕ) (hm:0<m) (ψ:AddChar K ℂ)
    (hr:HasMixedRootBound K) (hp:HasPrimitiveMeanBound ψ) (nu:ℝ)
    (hnu:∀d,D<d → d≤H → let ℓ:=m-(H+d)
      bRadius (Fintype.card K) m d ℓ (min 1 ℓ)+1/((Fintype.card K:ℝ)-1)^d≤nu)
    (a:Fin m→K) (ha:a∈highArcs m H D) : ‖realSpectrum a ψ none‖≤nu := by
  classical
  obtain ⟨hnc,hnf⟩:=(high_mem _ _ _ _).mp ha
  rcases true_partition a H D with ht | ⟨g,hg,hgH,hk,hp',ht⟩
  · exact (hnc ((mem_rationalCentres _ _ _).mpr ht)).elim
  · have hd:D<g.natDegree:=by
      by_contra! hle
      exact hnf ⟨g,hg,hle,hk,ht.resolve_left (Nat.not_lt.mpr hle)⟩
    let _ :=residueUnitsFintype g hg
    have h:=large_denom_spectrum hm a ψ H g hg hk (hr g hg _ m hm)
    exact (h.trans (add_le_add le_rfl (hp g hg _ hp'))).trans (hnu _ hd hgH)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def centreDegree (m D:ℕ) (a:Fin m→K) : ℕ := by
  classical
  exact if h:∃t:CentreTag K D,centreLabel m D t=a then (Classical.choose h).1.1.natDegree else 0

omit [DecidableEq K] [Fintype K] in
theorem centre_degree_at (m D:ℕ) (h:2*D≤m) (t:CentreTag K D) :
    centreDegree m D (centreLabel m D t)=t.1.1.natDegree := by
  classical
  have hh:∃s:CentreTag K D,centreLabel m D s=centreLabel m D t:=⟨t,rfl⟩
  rw [centreDegree,dite_eq_left hh,centreLabel_injective m D h (Classical.choose_spec hh)]

noncomputable def radialError (m D:ℕ) (a:Fin m→K) : ℝ :=
  bRadius (Fintype.card K) m (centreDegree m D a) 0 0

theorem actual_centre_error (m D:ℕ) (hm:0<m) (hDm:2*D≤m) (ψ:AddChar K ℂ)
    (hr:HasMixedRootBound K) (a:Fin m→K) (ha:a∈rationalCentres m D) :
    ‖realSpectrum a ψ none-routedModel m D ψ none a‖≤radialError m D a := by
  obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp ha
  rw [routed_at _ _ hDm,radialError,centre_degree_at _ _ hDm]
  let _ := residueUnitsFintype t.1.1 t.1.2.1
  exact center_budget _ t.1.2.1 m t.2.1 ψ none hm (hr _ t.1.2.1 0 m hm)

theorem routed_norm (m D:ℕ) (h:2*D≤m) (ψ:AddChar K ℂ) (c:Option K) (a:Fin m→K) :
    ‖routedModel m D ψ c a‖=‖routedModel m D ψ none a‖ := by
  classical
  by_cases he:a∈rationalCentres m D
  · obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp he
    rw [routed_at _ _ h,routed_at _ _ h,tagModel_norm,tagModel_norm]
  · rw [routed_out _ _ _ _ _ he,routed_out _ _ _ _ _ he]

noncomputable def centerIntegral (m D:ℕ) (ψ:AddChar K ℂ) (F:K[X]):ℂ :=
  ∑a∈rationalCentres m D,frequencyChar ψ a (-lowerCoeffs m F)*
    routedModel m D ψ (some (F.coeff m-2)) a*(routedModel m D ψ none a)^2

omit [DecidableEq K] in
theorem centerIntegral_tags (m D:ℕ) (h:2*D≤m) [Fintype (CentreTag K D)]
    (ψ:AddChar K ℂ) (F:K[X]) (hF:F.Monic) (hd:F.natDegree=m+1) :
    centerIntegral m D ψ F =
      ∑t:CentreTag K D,ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F)))*(tagMean t ψ)^3 := by
  unfold centerIntegral
  rw [centre_resum h]
  apply Finset.sum_congr rfl
  intro t _
  rw [routed_at _ _ h,routed_at _ _ h]
  exact tag_model_product m D t ψ F hF hd

/-- Direct circle estimate with no unspecified pointwise coefficients or unspecified frequency partition. -/
theorem actual_circle_error (m H D:ℕ) (hm:0<m) (hDm:2*D≤m) (F:K[X]) (hF:F.Monic)
    (hd:F.natDegree=m+1) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hr:HasMixedRootBound K) (hp:D<H → HasPrimitiveMeanBound ψ) (lam nu:ℝ) (hlam:0≤lam) (hnu:0≤nu)
    (h1:∀d≤D,bRadius (Fintype.card K) m d 1 0≤lam)
    (h2:∀d≤D,let ℓ:=actualLevel (m:=m) (some (F.coeff m-2)) H d
      bRadius (Fintype.card K) m d ℓ (actualSaving (some (F.coeff m-2)) ℓ)≤lam)
    (h3:∀d,D<d → d≤H → let ℓ:=m-(H+d)
      bRadius (Fintype.card K) m d ℓ (min 1 ℓ)+1/((Fintype.card K:ℝ)-1)^d≤nu) :
    let X:=∑a∈highArcs m H D,‖realSpectrum a ψ none‖^2
    let z:=fun a=>‖routedModel m D ψ none a‖
    let C:=rationalCentres m D
    ‖(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℂ)/(Nat.card K:ℂ)^(2*m)-
      centerIntegral m D ψ F‖ ≤
       (lam*((m:ℝ)-X)+nu*Real.sqrt (((m:ℝ)+1)*X))+
       (Real.sqrt ((m:ℝ)*(∑a∈C,z a^2*(radialError m D a)^2))+∑a∈C,z a^2*radialError m D a) := by
  classical
  let c:=F.coeff m-2
  let hi:=highArcs (K:=K) m H D
  let cen:=rationalCentres (K:=K) m D
  let S:=fun a:Fin m→K=>realSpectrum a ψ none
  let M:=routedModel m D ψ (some c)
  let B:=routedModel m D ψ none
  let t:=fun a:Fin m→K=>frequencyChar ψ a (-lowerCoeffs m F)
  have hsub:cen⊆hiᶜ:=by
    intro a ha
    exact Finset.mem_compl.mpr fun hh=>(high_mem _ _ _ _).mp hh |>.1 ha
  have repr:(∑a∈hiᶜ,t a*M a*S a^2)=(∑a∈cen,t a*M a*S a^2):=by
    symm
    apply Finset.sum_subset hsub
    intro a _ hal
    simp [M,routed_out _ _ _ _ _ hal]
  have hfirst:=real_circle_partition m hm F hF hd ψ hψ hi M lam nu hlam hnu
    (fun a ha=>lower_arc_profile m H D hDm ψ hψ c hr lam h1 h2 a (Finset.mem_compl.mp ha))
    (fun a ha=>high_arc_profile m H D hm ψ hr (hp (high_nonempty_forces _ _ _ a ha)) nu h3 a ha)
  change ‖_-(∑a∈hiᶜ,t a*M a*S a^2)‖≤_ at hfirst
  rw [repr] at hfirst
  have hsum:(∑a∈cen,‖S a‖^2)≤(m:ℝ):=
    (Finset.sum_le_univ_sum_of_nonneg (fun a=>sq_nonneg (‖S a‖))).trans (full_coord_energy_le m hm ψ hψ)
  have hsecond:=centre_second_payment cen t S B M (fun a=>‖B a‖) (radialError m D) (m:ℝ)
    (by intro i _;simp [t]) (fun i _=>(routed_norm m D hDm ψ (some c) i).le) (fun _ _=>le_rfl)
    (actual_centre_error m D hm hDm ψ hr) hsum
  have hc : centerIntegral m D ψ F=(∑i∈cen,t i*M i*B i^2):=by rfl
  rw [←hc] at hsecond
  refine le_trans ?_ (add_le_add hfirst hsecond)
  simpa only [dist_eq_norm,c] using dist_triangle
    ((flaggedTripleMass K F (m+1) m c:ℂ)/(Nat.card K:ℂ)^(2*m))
    (∑a∈cen,t a*M a*S a^2) (centerIntegral m D ψ F)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open FqMonicThree.Jet FqMonicThreeCutoff
open scoped BigOperators Classical

theorem fold_max_origin (L:List ℚ) (a:ℚ) : a≤L.foldl max a := by
  induction L generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem fold_max_mem {L:List ℚ} {z:ℚ} (hz:z∈L) (a:ℚ) : z≤L.foldl max a := by
  induction L generalizing a with
  | nil => simp at hz
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with h|h
    · subst z;exact (le_max_right a x).trans (fold_max_origin xs (max a x))
    · exact ih h (max a x)

theorem row_lambda_targets (r:Row) (d:ℕ) (hd:d≤r.central) :
    r.bound d 1 0 ≤ r.lambda ∧ r.bound d (r.lowTip d) (min 2 (r.lowTip d-1))≤r.lambda := by
  constructor
  all_goals
    apply fold_max_mem
    apply List.mem_flatMap.mpr
    exact ⟨d,List.mem_range.mpr (by omega),by simp⟩

theorem row_nu_target (r:Row) (d:ℕ) (hl:r.central<d) (hh:d≤r.approximation) :
    r.bound d (r.highTip d) (if 1≤r.highTip d then 1 else 0)+1/((r.q:ℚ)-1)^d≤r.nu := by
  apply fold_max_mem
  apply List.mem_map.mpr
  let i:=d-(r.central+1)
  have hi:r.central+1+i=d:=by dsimp [i];omega
  exact ⟨i,List.mem_range.mpr (by dsimp [i];omega),by simp only [hi]⟩

theorem row_dominates (r:Row) (hs:r.Sound) (q d ℓ k:ℕ) (hq:r.q≤q) (hk:k≤d+ℓ) (hd:d+ℓ≤r.m) :
    bRadius q r.m d ℓ k≤(r.bound d ℓ k:ℝ) := by
  simpa only [bRadius,Nat.cast_mul,Nat.cast_ofNat] using r.boundDominates hs q d ℓ k hq hk hd

theorem row_profiles {K:Type*} (r:Row) (hs:r.Sound) (q:ℕ) (hq:r.q≤q) (c:K) :
    (∀d≤r.central,bRadius q r.m d 1 0≤(r.lambda:ℝ)) ∧
    (∀d≤r.central,let ℓ:=actualLevel (m:=r.m) (some c) r.approximation d
      bRadius q r.m d ℓ (actualSaving (some c) ℓ)≤(r.lambda:ℝ)) ∧
    (∀d,r.central<d → d≤r.approximation →
      let ℓ:=r.m-(r.approximation+d)
      bRadius q r.m d ℓ (min 1 ℓ)+1/((q:ℝ)-1)^d≤(r.nu:ℝ)) := by
  rcases hs with ⟨hq0,hn,hD,hHD,hH,rest⟩
  have hS:r.Sound:=⟨hq0,hn,hD,hHD,hH,rest⟩
  have hm:0<r.m:=by unfold Row.m;omega
  have hpos:0<r.approximation:=by omega
  refine ⟨?_,?_,?_⟩
  · intro d hd
    exact (row_dominates r hS q d 1 0 hq (by omega) (by omega)).trans
      (Rat.cast_le.mpr (row_lambda_targets r d hd).1)
  · intro d hd
    have hl:actualLevel (m:=r.m) (some c) r.approximation d=r.lowTip d:=by
      unfold actualLevel Row.lowTip;simp only [flagNumber];omega
    dsimp only
    rw [hl]
    refine (row_dominates r hS q _ _ _ hq ?_ ?_).trans (Rat.cast_le.mpr (row_lambda_targets r d hd).2)
    · dsimp [actualSaving];omega
    · unfold Row.lowTip;omega
  · intro d hd hdi
    dsimp only
    let ℓ:=r.highTip d
    have he:r.m-(r.approximation+d)=ℓ:=by dsimp [ℓ,Row.highTip];omega
    have hk:(min 1 ℓ)=if 1≤ℓ then 1 else 0:=by split <;> omega
    rw [he]
    have hbd:=row_dominates r hS q d ℓ (min 1 ℓ) hq (by omega) (by dsimp [ℓ,Row.highTip];omega)
    have hqR:5≤(r.q:ℝ):=by exact_mod_cast hq0
    have hqq:(r.q:ℝ)≤(q:ℝ):=by exact_mod_cast hq
    have hdec:1/((q:ℝ)-1)^d≤1/((r.q:ℝ)-1)^d:=by
      exact one_div_le_one_div_of_le (pow_pos (by linarith) d)
        (pow_le_pow_left₀ (by linarith) (by linarith) d)
    have hf:((r.bound d ℓ (if 1≤ℓ then 1 else 0)+1/((r.q:ℚ)-1)^d:ℚ):ℝ)≤(r.nu:ℝ):=
      Rat.cast_le.mpr (row_nu_target r d hd hdi)
    push_cast at hf
    rw [hk] at hbd ⊢
    exact (add_le_add hbd hdec).trans hf

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem cubic_payment {I:Type*} [Fintype I] (S B t:I→ℂ) (eta:ℝ) (he:0≤eta)
    (ht:∀i,‖t i‖=1) (herr:∀i,‖S i-B i‖≤eta) :
    ‖(∑i,t i*(S i)^3)-(∑i,t i*(B i)^3)‖≤
      (3/2)*eta*((∑i,‖S i‖^2)+(∑i,‖B i‖^2)) := by
  classical
  have h (i):‖t i*(S i)^3-t i*(B i)^3‖≤(3/2)*eta*(‖S i‖^2+‖B i‖^2):=by
    rw [show t i*(S i)^3-t i*(B i)^3=t i*(S i-B i)*(S i^2+S i*B i+B i^2) by ring,
      norm_mul,norm_mul,ht,one_mul]
    have hsum:‖S i^2+S i*B i+B i^2‖≤‖S i‖^2+‖S i‖*‖B i‖+‖B i‖^2:=by
      calc
        _ ≤ ‖S i^2+S i*B i‖+‖B i^2‖ := norm_add_le _ _
        _ ≤ (‖S i^2‖+‖S i*B i‖)+‖B i^2‖:=add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by simp
    calc
      _ ≤ eta*((3/2)*(‖S i‖^2+‖B i‖^2)) := mul_le_mul (herr i)
        (hsum.trans (by nlinarith [sq_nonneg (‖S i‖-‖B i‖)])) (norm_nonneg _) he
      _ = _ := by ring
  rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>h i)).trans_eq ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable def equalIntegral (m D:ℕ) (ψ:AddChar K ℂ) (F:K[X]) : ℂ :=
  ∑a∈rationalCentres m D,frequencyChar ψ a (-lowerCoeffs m F)*(routedModel m D ψ none a)^3

omit [DecidableEq K] in
theorem equalIntegral_tags [CharP K 3] (m D:ℕ) (h:2*D≤m) [Fintype (CentreTag K D)]
    (ψ:AddChar K ℂ) (F:K[X]) (hd:F.natDegree<m) :
    equalIntegral m D ψ F =
      ∑t:CentreTag K D,ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F)))*(tagMean t ψ)^3 := by
  unfold equalIntegral
  rw [centre_resum h]
  apply Finset.sum_congr rfl
  intro t _
  rw [routed_at _ _ h]
  exact tag_model_three m D t ψ F hd

theorem equal_spectrum_profile (m D:ℕ) (hm:0<m) (hD:2*D≤m) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hr:HasMixedRootBound K) (eta:ℝ)
    (h0:∀d≤D,bRadius (Fintype.card K) m d 0 0≤eta)
    (hl:∀d≤D,let ℓ:=m-(D+d)
      bRadius (Fintype.card K) m d ℓ (min 1 ℓ)≤eta)
    (a:Fin m→K) : ‖realSpectrum a ψ none-routedModel m D ψ none a‖≤eta := by
  classical
  by_cases ht:a∈rationalCentres m D
  · obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp ht
    let _ := residueUnitsFintype t.1.1 t.1.2.1
    rw [routed_at _ _ hD]
    exact (center_budget _ t.1.2.1 m t.2.1 ψ none hm (hr _ t.1.2.1 0 m hm)).trans (h0 _ t.1.2.2)
  · rw [routed_out _ _ _ _ _ ht,sub_zero]
    rcases true_partition a D D with h|⟨g,hg,hgd,hk,_,hfree⟩
    · exact (ht ((mem_rationalCentres _ _ _).mpr h)).elim
    have hf:=hfree.resolve_left (Nat.not_lt.mpr hgd)
    let _ :=residueUnitsFintype g hg
    have hh:=free_spectrum_bound a ψ hψ none D g hg hk hf hm (hr _ hg _ m hm)
    simpa [actualLevel,flagNumber,actualSaving] using hh.trans (hl _ hgd)

theorem actual_equal_circle [CharP K 3] (m D:ℕ) (hm:0<m) (hD:2*D≤m) (F:K[X]) (hd:F.natDegree<m)
    (ψ:AddChar K ℂ) (hψ:ψ≠1) (hr:HasMixedRootBound K) (eta Z:ℝ) (he:0≤eta)
    (h0:∀d≤D,bRadius (Fintype.card K) m d 0 0≤eta)
    (hl:∀d≤D,let ℓ:=m-(D+d)
      bRadius (Fintype.card K) m d ℓ (min 1 ℓ)≤eta)
    (hZ:(∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤Z) :
    ‖(equalDegreeTripleMass K F m:ℂ)/(Nat.card K:ℂ)^(2*m)-equalIntegral m D ψ F‖ ≤
      (3/2)*eta*((m:ℝ)+Z) := by
  classical
  let S:=fun a:Fin m→K=>realSpectrum a ψ none
  let B:=routedModel m D ψ none
  let t:=fun a:Fin m→K=>frequencyChar ψ a (-lowerCoeffs m F)
  let C:=rationalCentres (K:=K) m D
  have drop (a:Fin m→K) (ha:a∉C): B a=0:=routed_out _ _ _ _ _ ha
  have hmodel:(∑a,t a*B a^3)=equalIntegral m D ψ F:=by
    symm;apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ h;change t i*B i^3=0;rw [drop i h];simp
  have hmass:(∑a,‖B a‖^2)≤Z:=by
    refine le_trans (le_of_eq ?_) hZ
    symm;apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ h;change ‖B i‖^2=0;rw [drop i h];simp
  have h:=cubic_payment S B t eta he (by intro i;simp [t])
    (equal_spectrum_profile m D hm hD ψ hψ hr eta h0 hl)
  rw [hmodel] at h
  rw [←equal_coord_circle_eq_mass m F hd ψ hψ]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (full_coord_energy_le m hm ψ hψ) hmass)
    (by positivity))

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open scoped BigOperators Classical

theorem fourth_scale_error (q k d ℓ s:ℕ) (hq:3≤q) (hd:d+ℓ≤2*k) :
    bRadius q (4*k) d ℓ s≤6*(k:ℝ)/(q:ℝ)^k := by
  have hqR:3≤(q:ℝ):=by exact_mod_cast hq
  have qp:0<(q:ℝ):=by linarith
  have scale:0<(q:ℝ)^k:=pow_pos qp k
  have sqscale:(q:ℝ)^(2*k)=((q:ℝ)^k)^2:=by rw [show 2*k=k*2 by omega,pow_mul]
  have four:(q:ℝ)^(4*k)=((q:ℝ)^k)^4:=by rw [show 4*k=k*4 by omega,pow_mul]
  have hratio:(q:ℝ)^(d+ℓ-s)/(q:ℝ)^(4*k)≤(1/(q:ℝ)^k)^2:=calc
    _ ≤ (q:ℝ)^(2*k)/(q:ℝ)^(4*k) := div_le_div_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by omega)) (pow_nonneg qp.le _)
    _ = _ := by rw [sqscale,four];field_simp
  have hsqrt:=Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_sq (by positivity : 0≤1/(q:ℝ)^k)] at hsqrt
  have hc:((d+ℓ-1:ℕ):ℝ)≤2*k:=by exact_mod_cast (by omega:d+ℓ-1≤2*k)
  have hd':2*(d:ℝ)≤4*k:=by exact_mod_cast (by omega:2*d≤4*k)
  have htail:2*(d:ℝ)/(q:ℝ)^(4*k)≤(4*(k:ℝ))/(q:ℝ)^k:=calc
    _ ≤ (4*(k:ℝ))/(q:ℝ)^(4*k) := div_le_div_of_nonneg_right hd' (pow_nonneg qp.le _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) scale
      (pow_le_pow_right₀ (by linarith) (by omega))
  unfold bRadius
  calc
    _ ≤ (2*(k:ℝ))*(1/(q:ℝ)^k)+(4*(k:ℝ))/(q:ℝ)^k := add_le_add
      (mul_le_mul hc hsqrt (Real.sqrt_nonneg _) (by positivity)) htail
    _ = _ := by ring

theorem third_order_growth (q j:ℕ) (hq:3≤q) :
    ((j+4:ℕ):ℝ)^3≤(q:ℝ)^(j+4) := by
  induction j with
  | zero =>
    have hh:=pow_le_pow_left₀ (by norm_num:0≤(3:ℝ)) (by exact_mod_cast hq:3≤(q:ℝ)) 4
    norm_num at hh ⊢
    linarith
  | succ j ih =>
    have h3:3≤(q:ℝ):=by exact_mod_cast hq
    have h : ((j+1+4:ℕ):ℝ)^3≤3*((j+4:ℕ):ℝ)^3 := by
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) j,sq_nonneg (j:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) j) 3]
    calc
      _ ≤ 3*((j+4:ℕ):ℝ)^3 := h
      _ ≤ (q:ℝ)*(q:ℝ)^(j+4) := mul_le_mul h3 ih (by positivity) (by linarith)
      _ = _ := (pow_succ' (q:ℝ) (j+4)).symm.trans (congrArg (fun u:ℕ=>(q:ℝ)^u) (by omega))

theorem three_harmonic_cap {q:ℕ} (hq:3≤q) : 1/(1-(q:ℝ)/((q:ℝ)-1)^2)≤4 := by
  have qR:3≤(q:ℝ):=by exact_mod_cast hq
  have hfrac:(q:ℝ)/((q:ℝ)-1)^2≤3/4:=(div_le_iff₀ (sq_pos_of_pos (by linarith))).mpr
    (by nlinarith only [mul_nonneg (show 0≤(q:ℝ)-3 by linarith) (show 0≤3*(q:ℝ)-1 by linarith)])
  apply (div_le_iff₀ (by linarith)).mpr
  linarith

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem constant_radial_pay {I:Type*} (C:Finset I) (z E:I→ℝ) (p eta:ℝ)
    (hp:0≤p) (he:0≤eta) (hZ:(∑i∈C,z i^2)≤p)
    (hE:∀i∈C,0≤E i ∧ E i≤eta) :
    Real.sqrt (p*(∑i∈C,z i^2*E i^2))+(∑i∈C,z i^2*E i)≤2*p*eta := by
  have ha:(∑i∈C,z i^2*E i^2)≤p*eta^2 := calc
    _ ≤ ∑i∈C,z i^2*eta^2 := Finset.sum_le_sum fun i h=>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hE i h).1 (hE i h).2 2) (sq_nonneg _)
    _ ≤ _ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hZ (sq_nonneg _)
  have hb:(∑i∈C,z i^2*E i)≤p*eta := calc
    _ ≤ ∑i∈C,z i^2*eta := Finset.sum_le_sum fun i h=>mul_le_mul_of_nonneg_left (hE i h).2 (sq_nonneg _)
    _ ≤ _ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hZ he
  have hc:Real.sqrt (p*(∑i∈C,z i^2*E i^2))≤p*eta:=calc
    _ ≤ Real.sqrt (p*(p*eta^2)):=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha hp)
    _ = _ := by rw [show p*(p*eta^2)=(p*eta)^2 by ring,Real.sqrt_sq (mul_nonneg hp he)]
  linarith

variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The entire large-degree nonsymmetric Fourier circle, with its actual numerical bulk payment. -/
theorem genuine_bulk_error (m:ℕ) (hm:22≤m) (hq:5≤Fintype.card K)
    (F:K[X]) (hf:F.Monic) (hd:F.natDegree=m+1) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hr:HasMixedRootBound K)
    (hZ:(∑a∈rationalCentres m (m/2),‖routedModel m (m/2) ψ none a‖^2)≤(m:ℝ)) :
    ‖(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℂ)/(Nat.card K:ℂ)^(2*m)-
        centerIntegral m (m/2) ψ F‖ ≤ bulkError m (Fintype.card K) := by
  classical
  let q:=Fintype.card K
  let D:=m/2
  let eta:=tailEta m q
  have hD:2*D≤m:=by dsimp [D];omega
  have he:0≤eta:=by dsimp [eta,tailEta];positivity
  have hb (d ℓ k) (hh:d+ℓ≤tailJ m): bRadius q m d ℓ k≤eta:=localErrorLeTailEta m q d ℓ k hm hq hh
  have hfirst (d) (hd:d≤D):bRadius q m d 1 0≤eta:=hb d 1 0 (by dsimp [D] at hd;unfold tailJ;omega)
  have hlow (d) (hd:d≤D):
    let ℓ:=actualLevel (m:=m) (some (F.coeff m-2)) D d
    bRadius q m d ℓ (actualSaving (some (F.coeff m-2)) ℓ)≤eta:=by
    apply hb
    simp only [actualLevel,flagNumber,D,tailJ] at *
    omega
  have h:=actual_circle_error m D D (by omega) hD F hf hd ψ hψ hr
    (fun hn=>(Nat.lt_irrefl _ hn).elim) eta 0 he le_rfl hfirst hlow (by intro d h1 h2;omega)
  let cen:=rationalCentres (K:=K) m D
  let z:=fun a:Fin m→K=>‖routedModel m D ψ none a‖
  have hrad (a:Fin m→K) (ha:a∈cen):0≤radialError m D a ∧ radialError m D a≤eta:=by
    constructor
    · unfold radialError bRadius;positivity
    · obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp ha
      rw [radialError,centre_degree_at _ _ hD]
      apply hb
      have hle:=t.1.2.2
      dsimp [D] at hle
      unfold tailJ
      omega
  have hc:=constant_radial_pay cen z (radialError m D) (m:ℝ) eta (Nat.cast_nonneg m) he hZ hrad
  let X:=∑a∈highArcs (K:=K) m D D,‖realSpectrum a ψ none‖^2
  have hx:0≤X:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hleft : eta*((m:ℝ)-X)≤eta*m:=mul_le_mul_of_nonneg_left (sub_le_self _ hx) he
  simp only [zero_mul,add_zero] at h
  have hbound:=h.trans (add_le_add hleft hc)
  rw [bulkErrorEq]
  exact hbound.trans (by dsimp only [eta] at *;nlinarith only [mul_nonneg (Nat.cast_nonneg m) he])

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K]

theorem degree_fibre_tags (m D k:ℕ) (h:2*D≤m) [Fintype (CentreTag K D)] (ψ:AddChar K ℂ) :
    (∑a∈(rationalCentres m D).filter (fun a=>centreDegree m D a=k),‖routedModel m D ψ none a‖^2)=
    ∑t∈Finset.univ.filter (fun t:CentreTag K D=>t.1.1.natDegree=k),‖tagMean t ψ‖^2 := by
  classical
  rw [Finset.sum_filter,centre_resum h,Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [centre_degree_at _ _ h,routed_at _ _ h,tagModel_norm]

theorem total_of_fibres (m D:ℕ) (h:2*D≤m) (ψ:AddChar K ℂ) (Z:ℝ)
    (hz:∀k≤D,(∑a∈(rationalCentres m D).filter (fun a=>centreDegree m D a=k),
      ‖routedModel m D ψ none a‖^2)≤Z) :
    (∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤((D+1:ℕ):ℝ)*Z := by
  classical
  have hd a (ha:a∈rationalCentres (K:=K) m D):centreDegree m D a≤D:=by
    obtain ⟨t,rfl⟩:=(mem_rationalCentres _ _ _).mp ha
    rw [centre_degree_at _ _ h];exact t.1.2.2
  have hh:=(degree_moment_payment (rationalCentres (K:=K) m D) (centreDegree m D) D
    (fun a=>‖routedModel m D ψ none a‖) (fun _=>(1:ℝ)) Z hd hz (fun _ _=>zero_le_one)).1
  simpa [mul_comm Z] using hh

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K]

abbrev ModulusTag (K:Type*) [Field K] (D:ℕ) := {g:K[X] //g.Monic ∧ g.natDegree≤D}
abbrev FormTag {K:Type*} [Field K] (g:K[X]) := {B:ResidueForm g //PrimitiveForm g B}

noncomputable def modulusTagsEquiv (D:ℕ) : ModulusTag K D ≃ ↑(centreModuli K D) where
  toFun g:=⟨g.1,(mem_centreModuli_iff g.1 D).mpr g.2⟩
  invFun g:=⟨g.1,(mem_centreModuli_iff g.1 D).mp g.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable abbrev modulusTagFintype (D:ℕ) : Fintype (ModulusTag K D) :=
  Fintype.ofEquiv _ (modulusTagsEquiv (K:=K) D).symm

noncomputable abbrev formTagFintype (g:K[X]) (hg:g.Monic) : Fintype (FormTag g) :=
  letI : Finite (AdjoinRoot g):=Finite.of_equiv (Fin g.natDegree→K)
    (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm
  letI : Finite (ResidueForm g):=Finite.of_injective (fun B:ResidueForm g=>(B:AdjoinRoot g→K)) DFunLike.coe_injective
  Fintype.ofFinite _

theorem centre_modulus_sum (D:ℕ) (ψ:AddChar K ℂ) (hψ:ψ≠1) (F:K[X]) (g:ModulusTag K D) :
    letI:=formTagFintype g.1 g.2.1
    (∑B:FormTag g.1, ψ (-(B.1 (AdjoinRoot.mk g.1 F))) *
      (tagMean (D:=D) ⟨g,B⟩ ψ)^3)=denomWeight F g.1 := by
  classical
  let _ : Finite (AdjoinRoot g.1):=Finite.of_equiv (Fin g.1.natDegree→K)
    (AdjoinRoot.powerBasisAux' g.2.1).equivFun.toEquiv.symm
  let _ := residueUnitsFintype g.1 g.2.1
  let _ := formTagFintype g.1 g.2.1
  rw [denomWeight,dite_eq_left g.2.1,←denomContrib_form_iff F g.1 g.2.1 ψ hψ]
  apply Finset.sum_congr rfl
  intro B _
  rw [mul_comm]
  congr 2
  simp [tagMean,finiteMean,unitCharSum,Nat.card_eq_fintype_card]

theorem tag_sum_euler (D:ℕ) (ψ:AddChar K ℂ) (hψ:ψ≠1) (F:K[X]) (Z:ℂ)
    (idZ:∀ [Fintype (CentreTag K D)],Z=∑t:CentreTag K D,ψ (-(t.2.1 (AdjoinRoot.mk t.1.1 F)))*(tagMean t ψ)^3) :
    Z=(finiteSingularTrunc F (centrePrimes K D) D:ℂ) := by
  classical
  let _:=modulusTagFintype (K:=K) D
  let inst (g:ModulusTag K D):Fintype (FormTag g.1):=formTagFintype g.1 g.2.1
  let _ : (g:ModulusTag K D)→Fintype (FormTag g.1):=inst
  rw [←all_centres_eq_finiteEuler,idZ]
  change (∑t:(g:ModulusTag K D) × FormTag g.1,_)=_
  rw [Fintype.sum_sigma]
  calc
    _ = ∑g:ModulusTag K D,denomWeight F g.1 := Finset.sum_congr rfl fun g _=>
      centre_modulus_sum D ψ hψ F g
    _ = ∑g:↑(centreModuli K D),denomWeight F g.1 :=
      (modulusTagsEquiv (K:=K) D).sum_comp fun g=>denomWeight F g.1
    _ = _ := Finset.sum_coe_sort _ _

theorem tagEuler_sum (m D:ℕ) (h:2*D≤m) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (F:K[X]) (hF:F.Monic) (hd:F.natDegree=m+1) :
    centerIntegral m D ψ F=(finiteSingularTrunc F (centrePrimes K D) D:ℂ) :=
  tag_sum_euler D ψ hψ F _ (fun {_}=>centerIntegral_tags m D h ψ F hF hd)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical

theorem row_power_pay (r:Row) (hs:r.Sound) (q:ℕ) (hq:r.q≤q) :
    FqMonicThreeCutoff.powerError r.m q≤(r.powerError:ℝ) := by
  have hn:=hs.2.1
  have hd:r.m-1=r.n-2:=by unfold Row.m;omega
  have he:r.m+1=r.n:=by unfold Row.m;omega
  have hnR:(r.m:ℝ)+1=(r.n:ℝ):=by exact_mod_cast he
  unfold FqMonicThreeCutoff.powerError Row.powerError
  push_cast
  rw [hd,hnR]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (r.upperHalfPowerForLargerBase hs q (r.n-2) hq) (by positivity))
    (mul_le_mul_of_nonneg_left (r.upperHalfPowerForLargerBase hs q r.m hq) (by positivity))

theorem row_tail_pay (r:Row) (hs:r.Sound) (q:ℕ) (hq:r.q≤q) :
    omittedCentres (2*r.central) q≤(r.tailError:ℝ) := by
  have hx:5≤(r.q:ℝ):=by exact_mod_cast hs.1
  have hxy:(r.q:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have hi:2*r.central/2=r.central:=by omega
  unfold omittedCentres Row.tailError
  push_cast
  rw [hi]
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith)
    (pow_pos (by linarith : 0<(r.q:ℝ)) r.central))
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hxy r.central)
    (by positivity) (by linarith)

theorem row_euler_pay {K:Type*} [Field K] [Fintype K] (r:Row) (hs:r.Sound)
    (F:K[X]) (hq:r.q≤Fintype.card K)
    (hb:(singularLower r.q:ℝ)≤(singularLower (Fintype.card K):ℝ)) :
    (singularLower r.q:ℝ)-(r.tailError:ℝ)≤finiteSingularTrunc F (centrePrimes K r.central) r.central := by
  have hi:2*r.central/2=r.central:=by omega
  have heq:Nat.card K=Fintype.card K:=Nat.card_eq_fintype_card
  have ef:=actual_euler_numeric F (2*r.central) (by rw [heq];exact hs.1.trans hq)
  rw [hi,heq] at ef
  exact (sub_le_sub hb (row_tail_pay r hs _ hq)).trans ef

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

omit [DecidableEq K] in
theorem equalEuler_sum (m D:ℕ) (hD:2*D≤m) (F:K[X]) (hd:F.natDegree<m)
    (ψ:AddChar K ℂ) (hψ:ψ≠1) :
    equalIntegral m D ψ F=(finiteSingularTrunc F (centrePrimes K D) D:ℂ) :=
  tag_sum_euler D ψ hψ F _ (fun {_}=>equalIntegral_tags m D hD ψ F hd)

theorem third_char_criterion (j:ℕ) (hq:3≤Fintype.card K) (F:K[X])
    (ψ:AddChar K ℂ) (hψ:ψ≠1) (hr:HasMixedRootBound K) :
    let k:=j+4
    let m:=4*k
    let D:=2*k
    F.natDegree<m →
    Real.exp (9/4)+163 < Real.exp (-(3/2))*(k:ℝ) →
    (∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤4*((D+1:ℕ):ℝ) →
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  let k:=j+4
  let m:=4*k
  let D:=2*k
  let q:=Fintype.card K
  change F.natDegree<m → _ → _ → _
  intro hd threshold hZ
  change Real.exp (9/4)+163 < Real.exp (-(3/2))*(k:ℝ) at threshold
  change (∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤4*((D+1:ℕ):ℝ) at hZ
  have qEq:Nat.card K=q:=Nat.card_eq_fintype_card
  have qR:3≤(q:ℝ):=by exact_mod_cast hq
  have hk4:4≤k:=by dsimp [k];omega
  have kR:4≤(k:ℝ):=by exact_mod_cast hk4
  have kpos:0<(k:ℝ):=by linarith
  have qpos:0<(q:ℝ):=by linarith
  have hm:0<m:=by dsimp [m];omega
  have hD:2*D≤m:=by dsimp [D,m];omega
  have growth:(k:ℝ)^3≤(q:ℝ)^k:=third_order_growth q j hq
  have grow1:(k:ℝ)≤(q:ℝ)^k:=by
    refine le_trans ?_ growth
    have h':(1:ℝ)≤k:=by linarith
    nlinarith only [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (mul_nonneg kpos.le
      (show 0≤(k:ℝ)+1 by linarith))]
  have q2 : (q:ℝ)^D=((q:ℝ)^k)^2:=by rw [show D=k*2 by dsimp [D];omega,pow_mul]
  have grow2 : (k:ℝ)^2≤(q:ℝ)^D:=by rw [q2];exact pow_le_pow_left₀ kpos.le grow1 2
  let eta:=6*(k:ℝ)/(q:ℝ)^k
  have heta:0≤eta:=by dsimp [eta];positivity
  have h0 (d) (hd:d≤D):bRadius q m d 0 0≤eta:=
    fourth_scale_error q k d 0 0 hq (by dsimp [D] at hd;omega)
  have h1 (d) (_hd:d≤D):
      let ℓ:=m-(D+d)
      bRadius q m d ℓ (min 1 ℓ)≤eta:=by
    exact fourth_scale_error q k d (m-(D+d)) _ hq (by
      change d≤2*k at _hd
      change d+(4*k-(2*k+d))≤2*k
      omega)
  let V:ℝ:=(equalDegreeTripleMass K F m:ℝ)/(q:ℝ)^(2*m)
  have eqV:(V:ℂ)=(equalDegreeTripleMass K F m:ℂ)/(Nat.card K:ℂ)^(2*m):=by simp [V,q]
  have hcircle:=actual_equal_circle m D hm hD F hd ψ hψ hr eta (4*((D+1:ℕ):ℝ)) heta h0 h1 hZ
  rw [←eqV] at hcircle
  have herr:‖(V:ℂ)-equalIntegral m D ψ F‖ ≤ 144/(k:ℝ):=by
    refine hcircle.trans ?_
    calc
      _ ≤ (3/2)*eta*(16*(k:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [m,D];push_cast;linarith
      _ = 144*(k:ℝ)^2/(q:ℝ)^k := by dsimp [eta];ring
      _ ≤ _ := (div_le_div_iff₀ (pow_pos qpos k) kpos).mpr (calc
        144*(k:ℝ)^2*(k:ℝ)=144*(k:ℝ)^3 := by ring
        _ ≤ 144*(q:ℝ)^k := mul_le_mul_of_nonneg_left growth (by norm_num))
  have hR:=real_part_payment _ _ _ herr
  rw [equalEuler_sum m D hD F hd ψ hψ,Complex.ofReal_re] at hR
  have hE:=fullTrunc_three F D (by simpa only [qEq] using hq:3≤Nat.card K)
  rw [qEq] at hE
  have htail: Real.exp (9/4)/((q:ℝ)^D*((q:ℝ)-1)) ≤ Real.exp (9/4)/(k:ℝ):=by
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le kpos
    calc
      (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith [mul_nonneg kpos.le (show 0≤(k:ℝ)-1 by linarith)]
      _ ≤ (q:ℝ)^D := grow2
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_pos qpos D).le (show 0≤(q:ℝ)-2 by linarith)]
  have hsum: Real.exp (9/4)/(k:ℝ) + 144/(k:ℝ)+18/(k:ℝ)<Real.exp (-(3/2)):=by
    rw [←add_div,←add_div]
    exact (div_lt_iff₀ kpos).mpr (by linarith)
  have hv:18/(k:ℝ)<V:=by linarith only [hE,hR,htail,hsum]
  apply three_irreducibles_of_equal_degree_cutoff F m hm (by simpa only [qEq] using hq)
  rw [qEq]
  have hp : (q:ℝ)^(-(m:ℝ)/2)=1/(q:ℝ)^D:=by
    have hh : -(m:ℝ)/2=-(D:ℝ):=by dsimp [m,D];push_cast;ring
    rw [hh,Real.rpow_neg qpos.le,Real.rpow_natCast,one_div]
  rw [hp]
  refine lt_of_le_of_lt ?_ hv
  have hs:(9/2:ℝ)*m*(1/(q:ℝ)^D)=18*(k:ℝ)/(q:ℝ)^D:=by dsimp [m];push_cast;ring
  rw [hs]
  apply (div_le_div_iff₀ (pow_pos qpos D) kpos).mpr
  calc
    18*(k:ℝ)*(k:ℝ) = 18*(k:ℝ)^2 := by ring
    _ ≤ 18*(q:ℝ)^D := mul_le_mul_of_nonneg_left grow2 (by norm_num)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

theorem tail_three_of_centre_mass (m:ℕ) (hm:22≤m) (hq:5≤Fintype.card K)
    (F:K[X]) (hf:F.Monic) (hd:F.natDegree=m+1) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hr:HasMixedRootBound K)
    (hZ:(∑a∈rationalCentres m (m/2),‖routedModel m (m/2) ψ none a‖^2)≤(m:ℝ)) :
    ∃g h k:K[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible k ∧ F=g+h+k := by
  let q:=Fintype.card K
  let V:ℝ:=(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℝ)/(q:ℝ)^(2*m)
  have hqN:Nat.card K=q:=Nat.card_eq_fintype_card
  have heq: (V:ℂ)=(flaggedTripleMass K F (m+1) m (F.coeff m-2):ℂ)/(Nat.card K:ℂ)^(2*m):=by
    simp [V,q]
  have herr:=genuine_bulk_error m hm hq F hf hd ψ hψ hr hZ
  rw [←heq] at herr
  have hR:=real_part_payment _ _ _ herr
  have hE:=actual_euler_numeric F m (by simpa only [hqN] using hq : 5≤Nat.card K)
  rw [hqN] at hE
  have hc:=tagEuler_sum m (m/2) (by omega) ψ hψ F hf hd
  rw [hc,Complex.ofReal_re] at hR
  have hMargin:=completeTailMargin m q hm hq
  have hpos : powerError m q<V:=by linarith only [hE,hR,hMargin]
  apply three_irreducibles_of_flagged_cutoff F m (by omega) (by rw [hqN];omega) (F.coeff m-2)
  rw [hqN,true_power_error q m (by omega)]
  exact hpos

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThreeCutoff FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K]

theorem genuine_degree_cap (m D k:ℕ) (h:2*D≤m) (hk:k≤D) (ψ:AddChar K ℂ) (hψ:ψ≠1)
    (hq:3≤Fintype.card K) :
    (∑a∈(rationalCentres m D).filter (fun a=>centreDegree m D a=k),‖routedModel m D ψ none a‖^2)≤
      1/(1-(Fintype.card K:ℝ)/((Fintype.card K:ℝ)-1)^2) := by
  classical
  let _ := tagFintype (K:=K) m D h
  rw [degree_fibre_tags m D k h ψ]
  simpa only [Nat.card_eq_fintype_card] using trueTag_energy_bound D k hk ψ hψ
    (by simpa only [Nat.card_eq_fintype_card] using hq)

theorem genuine_total_cap (m D:ℕ) (h:2*D≤m) (ψ:AddChar K ℂ) (hψ:ψ≠1) (hq:3≤Fintype.card K) :
    (∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤
      ((D+1:ℕ):ℝ)*(1/(1-(Fintype.card K:ℝ)/((Fintype.card K:ℝ)-1)^2)) :=
  total_of_fibres m D h ψ _ (fun k hk=>genuine_degree_cap m D k h hk ψ hψ hq)

theorem primitive_mean_bound (ψ:AddChar K ℂ) (hψ:ψ≠1) : HasPrimitiveMeanBound ψ := by
  intro g hg B hB
  let _ := residueUnitsFintype g hg
  exact trueFiniteMean_high g hg B hB ψ hψ

/-- Over every field of at least five elements, the actual mixed character root estimate
alone suffices at all degrees at least twenty-three. -/
theorem three_all_large (m:ℕ) (hm:22≤m) (hq:5≤Fintype.card K)
    (F:K[X]) (hf:F.Monic) (hd:F.natDegree=m+1) (hr:HasMixedRootBound K) :
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  classical
  obtain ⟨ψ,hψ⟩:=exists_nontrivial_baseChar K
  apply tail_three_of_centre_mass m hm hq F hf hd ψ hψ hr
  refine (genuine_total_cap m (m/2) (by omega) ψ hψ (by omega)).trans ?_
  simpa only [mul_one_div] using tailCentresMassBound m (Fintype.card K) hm hq

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]

/-- No restriction on the degree or leading coefficient of the target: use three copies of
one arbitrarily high common degree and the zero leading sum in characteristic three. -/
theorem three_in_char_three (hq:3≤Fintype.card K) (F:K[X]) (hr:HasMixedRootBound K) :
    ∃g h r:K[X],g.Monic ∧ h.Monic ∧ r.Monic ∧ Irreducible g ∧ Irreducible h ∧ Irreducible r ∧ F=g+h+r := by
  classical
  obtain ⟨ψ,hψ⟩:=exists_nontrivial_baseChar K
  let B:=Real.exp (9/4)+163
  let A:=Real.exp (-(3/2))
  have ha : 0<A:=Real.exp_pos _
  have hb : 0<B:=by dsimp [B];positivity
  obtain ⟨j,hj⟩:=exists_nat_gt ((F.natDegree:ℝ)+B/A)
  have hr1:(F.natDegree:ℝ)<j:=by linarith only [hj,div_pos hb ha]
  have hr2:B/A<(j:ℝ):=by linarith only [hj,Nat.cast_nonneg (α:=ℝ) F.natDegree]
  have hdeg:F.natDegree<j:=by exact_mod_cast hr1
  apply third_char_criterion j hq F ψ hψ hr
  · omega
  · change B < A*(↑(j+4:ℕ):ℝ)
    push_cast
    have hs: B < (j:ℝ)*A := (div_lt_iff₀ ha).mp hr2
    nlinarith only [hs,ha]
  · let k:=j+4
    let D:=2*k
    let m:=4*k
    change (∑a∈rationalCentres m D,‖routedModel m D ψ none a‖^2)≤4*((D+1:ℕ):ℝ)
    refine (genuine_total_cap m D (by dsimp [m,D];omega) ψ hψ hq).trans ?_
    simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left (three_harmonic_cap hq)
      (Nat.cast_nonneg (α:=ℝ) (D+1))

end FqMonicThree.RayApprox

end
