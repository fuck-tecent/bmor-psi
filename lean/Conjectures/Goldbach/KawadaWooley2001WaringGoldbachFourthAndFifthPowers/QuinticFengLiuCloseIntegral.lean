import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylCompletion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuCharacters
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeylDichotomy
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuHeight
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevUnitVaughan
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuBoxes
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticFengLiuBalancedInput
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticVaughanPrime
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimeArc
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMinorPointwise
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticAugmentedValues
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrimeWeylScales
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticWeightSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.Mertens
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrefixRanges
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMajorAssembly

section
namespace KawadaWooley.QuinticFengLiu
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

/-- The rational Weyl bound after restriction to multiples of d. The
reduced denominator r can lose at most d⁴ after the obvious factor d
is canceled, leaving a uniform bound in the original modulus dN. -/
theorem divisor_mode {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (d N r a : ℕ) (t : ℝ), 0<d → 0<r → r≤N → N≤r*d^4 → a.Coprime r →
      ‖∑ x∈Ioc 0 N,e (((a:ℝ)/r)*(x:ℝ)^5+t*x)‖≤C*((d:ℝ)*N)^(15/16+ε) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k:=5) (by decide) hε
  refine ⟨C*(3:ℝ)^(1/16:ℝ),by positivity,?_⟩
  intro d N r a t hd hr hrN hNr hc
  let p : ℝ[X] := monomial 5 ((a:ℝ)/r)+monomial 1 t
  have hdeg : p.natDegree≤5 := (natDegree_add_le ..).trans (max_le (natDegree_monomial_le _)
    ((natDegree_monomial_le _).trans (by decide)))
  have hcoeff : p.coeff 5=(a:ℝ)/r := by simp [p,coeff_monomial]
  have h := hw p hdeg (a:ℤ) r hr (by simpa) (by simp [hcoeff]) 0 N (hr.trans_le hrN)
  norm_num only [zero_add,Nat.cast_ofNat,Int.reduceSub,zpow_neg,zpow_ofNat,Nat.reducePow] at h
  have he x : p.eval (x:ℝ)=(a:ℝ)/r*(x:ℝ)^5+t*x := by simp [p,eval_monomial]
  simp_rw [he] at h
  have hr0 : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have hN0 : 0<(N:ℝ) := Nat.cast_pos.mpr (hr.trans_le hrN)
  have hd0 : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hd1 : 1≤(d:ℝ) := by exact_mod_cast hd
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast hr.trans_le hrN
  have hrN' : (r:ℝ)≤N := by exact_mod_cast hrN
  have hrpow : (r:ℝ)*(N:ℝ)^(-(5:ℝ)) ≤ (N:ℝ)⁻¹ := by
    rw [Real.rpow_neg hN0.le,show (N:ℝ)^(5:ℝ)=(N:ℝ)^5 from Real.rpow_natCast ..]
    rw [←div_eq_mul_inv,←one_div,div_le_div_iff₀ (pow_pos hN0 _) hN0]
    calc (r:ℝ)*N ≤ (N:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_right hrN' hN0.le]
         _ ≤ 1*(N:ℝ)^5 := by simpa using pow_le_pow_right₀ hN1 (by decide : 2≤5)
  have hinv : (N:ℝ)⁻¹≤(r:ℝ)⁻¹ := inv_anti₀ hr0 hrN'
  have hb : (r:ℝ)⁻¹+(N:ℝ)⁻¹+(r:ℝ)*(N:ℝ)^(-(5:ℝ))≤3*(r:ℝ)⁻¹ := by linarith
  have hdiv : (N:ℝ)/r≤(d:ℝ)^4 := by
    apply (div_le_iff₀ hr0).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hNr : N≤d^4*r)
  have hterm : ((N:ℝ)/r)^(1/16:ℝ) ≤ (d:ℝ)^(15/16+ε) := by
    apply (Real.rpow_le_rpow (by positivity) hdiv (by norm_num)).trans
    rw [←Real.rpow_natCast (d:ℝ) 4,←Real.rpow_mul hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num;linarith)
  apply h.trans
  calc _ ≤ C*(N:ℝ)^(1+ε)*(3*(r:ℝ)⁻¹)^(1/16:ℝ) := by gcongr
       _ = (C*(3:ℝ)^(1/16:ℝ))*((N:ℝ)^(15/16+ε)*((N:ℝ)/r)^(1/16:ℝ)) := by
         rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow hN0.le hr0.le,
           Real.inv_rpow hr0.le,div_eq_mul_inv]
         have hh : (N:ℝ)^(1+ε)=(N:ℝ)^(15/16+ε)*(N:ℝ)^(1/16:ℝ) := by
           rw [←Real.rpow_add hN0]
           congr 1
           ring
         rw [hh]
         ring
       _ ≤ (C*(3:ℝ)^(1/16:ℝ))*((N:ℝ)^(15/16+ε)*(d:ℝ)^(15/16+ε)) := by gcongr
       _ = _ := by rw [Real.mul_rpow hd0.le hN0.le];ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset ArithmeticFunction AnalyticNumberTheory.ExponentialSums
noncomputable section
open scoped Classical

private theorem coprime_sum {q : ℕ} (hq : 0<q) (n : ℕ) (z : ℂ) :
    (if n.Coprime q then z else 0) =
      ∑ d∈q.divisors,if d∣n then (moebius d:ℂ)*z else 0 := by
  let g := n.gcd q
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hq
  have hset : q.divisors.filter (fun d => d∣n)=g.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,hq.ne',hg.ne',ne_eq,not_false_eq_true,and_true]
    change d∣q ∧ d∣n ↔ d∣n.gcd q
    rw [Nat.dvd_gcd_iff,and_comm]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f g) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  rw [←sum_filter,hset,←sum_mul,←Int.cast_sum,h]
  change (if g=1 then z else 0)=_
  split_ifs <;> simp

/-- Exact conductor decomposition of the unit indicator in a complete natural
interval. The inner sums are ordinary quintic Weyl sums without unit weights. -/
theorem multiples_decomposition {q : ℕ} (hq : 0<q) (f : ℕ → ℂ) :
    (∑ n∈(Ioc 0 q).filter (fun n => n.Coprime q),f n) =
      ∑ d∈q.divisors,(moebius d:ℂ)*(∑ j∈Ioc 0 (q/d),f (d*j)) := by
  rw [sum_filter]
  simp_rw [coprime_sum hq]
  rw [sum_comm]
  apply sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hqD := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [←sum_filter,mul_sum]
  symm
  apply sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨hj0,hju⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd0 hj0,(Nat.mul_le_mul_left d hju).trans_eq hqD⟩,dvd_mul_right ..⟩
  · intro i hi j hj he
    exact Nat.eq_of_mul_eq_mul_left hd0 he
  · intro i hi
    obtain ⟨hI,j,rfl⟩ := mem_filter.mp hi
    refine ⟨j,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩
    · by_contra! he
      simp [show j=0 by omega] at hI
    · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using (mem_Ioc.mp hI).2)
  · exact fun _ _ => rfl

private theorem restricted_parameters {q d a : ℕ} (hq : 0<q) (hd : d∣q) (hc : a.Coprime q) :
    ∃ N g r u : ℕ, N=q/d ∧ 0<r ∧ r≤N ∧ N≤r*d^4 ∧
      (a*u).Coprime r ∧ d*N=q ∧ g*r=N ∧ g*u=d^4 := by
  have hd0 : 0<d := Nat.pos_of_dvd_of_pos hd hq
  let N := q/d
  have hdN : d*N=q := Nat.mul_div_cancel' hd
  have hN : 0<N := Nat.div_pos (Nat.le_of_dvd hq hd) hd0
  let g := (d^4).gcd N
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hN
  have hgN : g∣N := Nat.gcd_dvd_right ..
  have hgd : g∣d^4 := Nat.gcd_dvd_left ..
  let r := N/g
  let u := d^4/g
  have hgr : g*r=N := Nat.mul_div_cancel' hgN
  have hgu : g*u=d^4 := Nat.mul_div_cancel' hgd
  have hr : 0<r := Nat.div_pos (Nat.le_of_dvd hN hgN) hg
  have hrN : r≤N := Nat.div_le_self N g
  have hNr : N≤r*d^4 := hgr.symm.le.trans ((Nat.mul_comm g r).le.trans (Nat.mul_le_mul_left r (Nat.le_of_dvd (pow_pos hd0 _) hgd)))
  have hrNdiv : r∣N := ⟨g,((Nat.mul_comm r g).trans hgr).symm⟩
  have hNq : N∣q := ⟨d,((Nat.mul_comm N d).trans hdN).symm⟩
  have hrq : r∣q := hrNdiv.trans hNq
  have hcop : (a*u).Coprime r := (hc.coprime_dvd_right hrq).mul_left (Nat.coprime_div_gcd_div_gcd hg)
  exact ⟨N,g,r,u,rfl,hr,hrN,hNr,hcop,hdN,hgr,hgu⟩

private theorem phase_scale {P D G R N U A x t : ℝ} (hP : P≠0) (hR : R≠0)
    (hPD : D*N=P) (hGR : G*R=N) (hGU : G*U=D^4) :
    (A/P)*(D*x)^5+t*(D*x)=(A*U/R)*x^5+(t*D)*x := by
  have hrat : A/P*D^5=A*U/R := by
    apply (eq_div_iff hR).mpr
    calc _ = A/P*D*(G*U)*R := by rw [hGU];ring
         _ = (A/P*(D*(G*R)))*U := by ring
         _ = _ := by rw [hGR,hPD,div_mul_cancel₀ _ hP]
  rw [←hrat,mul_pow]
  ring

set_option maxHeartbeats 700000 in
private theorem restricted_term {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q d a : ℕ) (t : ℝ), 0<q → d∣q → a.Coprime q →
      ‖∑ x∈Ioc 0 (q/d),e (((a:ℝ)/q)*((d*x:ℕ):ℝ)^5+t*(d*x:ℕ))‖≤ C*(q:ℝ)^(15/16+ε) := by
  obtain ⟨C,hC,H⟩ := divisor_mode hε
  refine ⟨C,hC,?_⟩
  intro q d a t hq hd hc
  obtain ⟨N,g,r,u,hN,hr,hrN,hNr,hcop,hdN,hgr,hgu⟩ := restricted_parameters hq hd hc
  have h := H d N r (a*u) (t*d) (Nat.pos_of_dvd_of_pos hd hq) hr hrN hNr hcop
  have hdN' : (d:ℝ)*N=(q:ℝ) := by exact_mod_cast hdN
  have hgr' : (g:ℝ)*r=(N:ℝ) := by exact_mod_cast hgr
  have hgu' : (g:ℝ)*u=(d:ℝ)^4 := by exact_mod_cast hgu
  have he (x : ℕ) : (((a*u:ℕ):ℝ)/r)*(x:ℝ)^5+(t*d)*x=((a:ℝ)/q)*((d*x:ℕ):ℝ)^5+t*(d*x:ℕ) := by
    push_cast
    exact (phase_scale (Nat.cast_ne_zero.mpr hq.ne') (Nat.cast_ne_zero.mpr hr.ne') hdN' hgr' hgu').symm
  simp_rw [he] at h
  rw [hdN',hN] at h
  exact h

/-- Every Fourier mode of the unit-restricted quintic chirp has the Weyl
saving 1/16, uniformly in the linear twist and in the composite modulus. -/
theorem unit_linear_mode {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q a : ℕ) (t : ℝ), 0<q → a.Coprime q →
      ‖∑ x∈(Ioc 0 q).filter (fun x => x.Coprime q),e (((a:ℝ)/q)*(x:ℝ)^5+t*x)‖ ≤
        C*(q:ℝ)^(15/16+ε) := by
  have he : 0<ε/2 := by linarith
  obtain ⟨C,hC,H⟩ := restricted_term he
  obtain ⟨D,hD,hdiv⟩ := card_divisors_le_rpow he
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q a t hq hc
  rw [multiples_decomposition hq]
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  calc _ ≤ ∑ d∈q.divisors,C*(q:ℝ)^(15/16+ε/2) := by
              apply (norm_sum_le ..).trans
              apply sum_le_sum fun d hd => ?_
              rw [norm_mul]
              have hmu : ‖(moebius d:ℂ)‖≤1 := by
                rw [Complex.norm_intCast]
                exact_mod_cast (abs_moebius_le_one (n:=d))
              exact (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans
                (by simpa only [one_mul] using H q d a t hq (Nat.dvd_of_mem_divisors hd) hc)
       _ = (q.divisors.card:ℝ)*(C*(q:ℝ)^(15/16+ε/2)) := by simp
       _ ≤ (D*(q:ℝ)^(ε/2))*(C*(q:ℝ)^(15/16+ε/2)) := mul_le_mul_of_nonneg_right (hdiv q hq) (by positivity)
       _ = _ := by
         rw [show (D*(q:ℝ)^(ε/2))*(C*(q:ℝ)^(15/16+ε/2))=C*D*((q:ℝ)^(ε/2)*(q:ℝ)^(15/16+ε/2)) by ring,
           ←Real.rpow_add hr]
         congr 2
         ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset QuinticMonomial QuarticCompletion AnalyticNumberTheory.ExponentialSums
noncomputable section
open scoped Classical

def unitPhase {q : ℕ} [NeZero q] (a : ℕ) (x : ZMod q) : ℂ :=
  if IsUnit x then phase a x else 0

def unitCoeff {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) := ZMod.dft (unitPhase a) b

private theorem phase_integer {q : ℕ} [NeZero q] (a n : ℕ) :
    phase (q := q) a n = e ((a:ℝ)/q*(n:ℝ)^5) := by
  rw [phase,show (a:ZMod q)*(n:ZMod q)^5 = (((a:ℤ)*(n:ℤ)^5 : ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

private theorem sum_over_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ range q, f n := by
  symm
  apply sum_bij (s := range q) (fun (n : ℕ) _ => (n:ZMod q)) (fun _ _ => mem_univ _)
  · intro n hn m hm he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),ZMod.val_natCast_of_lt (mem_range.mp hm)] using congrArg ZMod.val he
  · exact fun z _ => ⟨z.val,mem_range.mpr z.val_lt,by simp⟩
  · exact fun _ _ => rfl

private theorem sum_over_interval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ Ioc 0 q, f n := by
  rw [sum_over_range]
  have hs := Finset.sum_range_succ (fun n : ℕ => f (n:ZMod q)) q
  rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le q)] at hs
  simp only [Nat.cast_zero, ZMod.natCast_self] at hs
  linear_combination -hs


theorem coef_as_mode {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) :
    unitCoeff a b=∑ n∈(Ioc 0 q).filter (fun n => n.Coprime q),
      e (((a:ℝ)/q)*(n:ℝ)^5+((-b).val:ℝ)/q*n) := by
  rw [unitCoeff,ZMod.dft_apply,sum_over_interval,sum_filter]
  apply sum_congr rfl fun n _ => ?_
  simp only [unitPhase,ZMod.isUnit_iff_coprime]
  by_cases hn : n.Coprime q
  · simp only [if_pos hn]
    rw [show -((n:ZMod q)*b) = (-b)*(n:ZMod q) by ring,
      linearPhase_integer,phase_integer,smul_eq_mul,e_add,mul_comm]
  · simp [hn]

theorem coef_zero {q : ℕ} [NeZero q] (a : ℕ) :
    unitCoeff a (0:ZMod q)=twisted (1:DirichletCharacter ℂ q) (a:ZMod q) := by
  simp only [unitCoeff,ZMod.dft_apply,mul_zero,neg_zero,AddChar.map_zero_eq_one,one_smul]
  unfold twisted
  simp only [MulChar.one_apply (Units.isUnit _),one_mul]
  change ∑ x : ZMod q,(if IsUnit x then phase a x else 0)=_
  rw [←sum_filter]
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
  · exact fun _ _ _ _ => Units.ext
  · intro x hx
    obtain ⟨u,hu⟩ := (mem_filter.mp hx).2
    exact ⟨u,mem_univ _,hu⟩
  · exact fun _ _ => rfl

theorem unit_completion {q : ℕ} [NeZero q] (a A L : ℕ) (β : ℝ) :
    (∑ n∈(Ioc A (A+L)).filter (fun n => n.Coprime q),e (((a:ℝ)/q+β)*(n:ℝ)^5))=
      (q:ℂ)⁻¹ * ∑ b : ZMod q, unitCoeff a b*twist A L β b := by
  have hinv (n : ℕ) : unitPhase (q:=q) a n =
      (q:ℂ)⁻¹ * ∑ b : ZMod q,e ((b.val:ℝ)/q*n)*unitCoeff a b := by
    have h := congrFun ((ZMod.dft (N:=q) (E:=ℂ)).symm_apply_apply (unitPhase a)) (n:ZMod q)
    simpa only [ZMod.invDFT_apply,smul_eq_mul,linearPhase_integer,unitCoeff] using h.symm
  have hsum (n : ℕ) : (if n.Coprime q then e (((a:ℝ)/q+β)*(n:ℝ)^5) else 0)=
      (q:ℂ)⁻¹ * ∑ b : ZMod q,unitCoeff a b*e (β*(n:ℝ)^5+(b.val:ℝ)/q*n) := by
    calc _ = unitPhase (q:=q) a n*e (β*(n:ℝ)^5) := by
               simp only [unitPhase,ZMod.isUnit_iff_coprime,phase_integer,add_mul,e_add,ite_mul,zero_mul]
         _ = _ := by
               rw [hinv,mul_assoc,sum_mul]
               apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
               refine sum_congr rfl fun b _ => ?_
               rw [e_add]
               ring
  rw [sum_filter]
  simp_rw [hsum]
  rw [←mul_sum,sum_comm]
  apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
  exact sum_congr rfl fun b _ => (mul_sum ..).symm

theorem completed_unit_error {q : ℕ} [NeZero q] (a A L : ℕ) {P β M : ℝ}
    (hP : 0 < P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *P^4*(q:ℝ) ≤ 1/160)
    (hM : ∀ b : ZMod q, b ≠ 0 → ‖unitCoeff a b‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖(∑ n ∈ (Ioc A (A+L)).filter (fun n => n.Coprime q), e (((a:ℝ)/q+β)*(n:ℝ)^5)) -
      (q:ℂ)⁻¹ * unitCoeff a (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5))‖ ≤
        4*M*(1+Real.log q) := by
  classical
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : Finset (ZMod q) := univ.erase 0
  let F := fun b : ZMod q => unitCoeff a b*twist A L β b
  have h0 : twist A L β (0:ZMod q) = (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)) := by simp [twist]
  have he := sum_erase_add (s := (univ : Finset (ZMod q))) F (mem_univ (0:ZMod q))
  change (∑ b ∈ S, F b) + F 0 = ∑ b, F b at he
  have he' : (∑ n ∈ (Ioc A (A+L)).filter (fun n => n.Coprime q), e (((a:ℝ)/q+β)*(n:ℝ)^5)) - (q:ℂ)⁻¹ * unitCoeff a (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^5)) =
      (q:ℂ)⁻¹ * ∑ b ∈ S, F b := by
    rw [unit_completion (q := q) a A L β]
    change (q:ℂ)⁻¹*(∑ b, F b)-_ = _
    rw [← he]
    dsimp only [F]
    rw [h0]
    ring
  rw [he', norm_mul]
  have hnorm : ‖(q:ℂ)⁻¹‖ = (q:ℝ)⁻¹ := by simp
  rw [hnorm]
  have hcoeff : (∑ b ∈ S, ‖F b‖) ≤ (2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [show ‖F b‖ = ‖unitCoeff a b‖*‖twist A L β b‖ by simp [F]]
    exact (mul_le_mul (hM b (mem_erase.mp hb).1) (twist_nonzero b (mem_erase.mp hb).1 hP hB hsmall)
      (norm_nonneg _) hM0).trans_eq (by ring)
  calc _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hcoeff) (by positivity)
       _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*(2*(1+Real.log q))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum_inv_dist (by positivity)) (by positivity)
       _ = _ := by field_simp; ring


end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset QuinticMonomial QuarticCompletion AnalyticNumberTheory.ExponentialSums
noncomputable section
open scoped Classical

/-- The long inner Type I interval at a rational center. The zero Fourier mode
has square-root cancellation on the units and the nonzero modes retain the
quintic Weyl saving. -/
theorem unit_major_interval {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a A L : ℕ) (P β : ℝ),
      a.Coprime q → 0<P → P≤(A:ℝ)+1 → ((A+L:ℕ):ℝ)≤2*P → |β| *P^4*q≤1/160 →
      ‖∑ n∈(Ioc A (A+L)).filter (fun n => n.Coprime q), e (((a:ℝ)/q+β)*(n:ℝ)^5)‖ ≤
        4*(q.divisors.card:ℝ)^5*P/(Real.sqrt q*(1+|β| *P^5))+
          C*(q:ℝ)^(15/16+ε)*(1+Real.log q) := by
  obtain ⟨C,hC,H⟩ := unit_linear_mode hε
  refine ⟨4*C,by positivity,?_⟩
  intro q _ a A L P β hc hp ha hb hs
  have hq := NeZero.pos q
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hr1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have herr := completed_unit_error a A L hp hb hs (fun b _ => by rw [coef_as_mode];exact H q a ((-b).val/q) hq hc)
    (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))
  rw [coef_zero] at herr
  have hres := residual_bound hp ha hb ((le_mul_of_one_le_right (by positivity) hr1).trans hs)
  have hcoef := twisted_gauss_divisor (1:DirichletCharacter ℂ q) (ZMod.unitOfCoprime a hc)
  rw [ZMod.coe_unitOfCoprime] at hcoef
  apply (norm_le_insert' _ _).trans (add_le_add _ (herr.trans_eq (by ring)))
  rw [norm_mul,norm_mul,show ‖(q:ℂ)⁻¹‖=(q:ℝ)⁻¹ by simp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hcoef (by positivity)) hres (norm_nonneg _) (by positivity)).trans_eq
  have hsqr : 0<Real.sqrt q := Real.sqrt_pos.mpr hr
  have hden : 0<1+|β| *P^5 := by positivity
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

/-- The interval for the actual multiplier m in Vaughan's unbalanced
Type I sum. Its near-rational contribution has the full original height
and scales as P/m. -/
theorem unbalanced_row {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (a m A L : ℕ) (P X β : ℝ),
      a.Coprime q → m.Coprime q → 0 < m → 0<X → (m:ℝ)*X=P →
      X≤(A:ℝ)+1 → ((A+L:ℕ):ℝ)≤2*X → |β| *P^4*m*q≤1/160 →
      ‖∑ n∈(Ioc A (A+L)).filter (fun n => n.Coprime q),e (((a:ℝ)/q+β)*((m*n:ℕ):ℝ)^5)‖ ≤
        (4*(q.divisors.card:ℝ)^5*P/(Real.sqrt q*(1+|β| *P^5)))/(m:ℝ)+
          C*(q:ℝ)^(15/16+ε)*(1+Real.log q) := by
  obtain ⟨C,hC,H⟩ := unit_major_interval hε
  refine ⟨C,hC,?_⟩
  intro q _ a m A L P X β hc hm hm0 hx he hA hB hs
  have hmR : 0<(m:ℝ) := Nat.cast_pos.mpr hm0
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hβ : |β*(m:ℝ)^5|=|β| *(m:ℝ)^5 := by rw [abs_mul,abs_of_nonneg (pow_nonneg hmR.le _)]
  have hsmall : |β*(m:ℝ)^5| *X^4*q≤1/160 := by
    rw [hβ]
    rw [←he] at hs
    convert hs using 1 <;> ring
  have h := H (a*m^5) A L X (β*(m:ℝ)^5) (hc.mul_left (hm.pow_left _)) hx hA hB hsmall
  have hh (n : ℕ) : (((a*m^5:ℕ):ℝ)/q+β*(m:ℝ)^5)*(n:ℝ)^5=((a:ℝ)/q+β)*((m*n:ℕ):ℝ)^5 := by
    push_cast
    ring
  simp_rw [hh] at h
  apply h.trans_eq
  congr 1
  rw [hβ,←he,mul_pow]
  field_simp

/-- After summing the nonzero Fourier remainder over m≤P^(1/16),
there is a strict power saving beyond P^(31/32). -/
theorem unbalanced_error_power {P q M : ℝ} (hP : 1≤P) (hq : 0≤q)
    (hH : q≤ P^(15/16:ℝ)) (hM : M≤P^(1/16:ℝ)) :
    M*q^(15/16+1/256:ℝ) ≤ P^(61/64:ℝ) := by
  have hp := zero_lt_one.trans_le hP
  calc _ ≤ P^(1/16:ℝ)*(P^(15/16:ℝ))^(15/16+1/256:ℝ) :=
             mul_le_mul hM (Real.rpow_le_rpow hq hH (by norm_num)) (Real.rpow_nonneg hq _) (Real.rpow_nonneg hp.le _)
       _ = P^((1/16:ℝ)+(15/16)*(15/16+1/256)) := by rw [←Real.rpow_mul hp.le,←Real.rpow_add hp]
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

/-- The short side of the unit-supported Vaughan bilinear form. -/
def shortRows (q A B T : ℕ) (u b : ℕ → ℝ) (α : ℝ) : ℂ :=
  ∑ m ∈ (Ioc 0 T).filter (fun m => m.Coprime q),
    (u m:ℂ) * ∑ n ∈ (Ioc (A/m) (B/m)).filter (fun n => n.Coprime q),
      (b n:ℂ)*e (α*((m*n:ℕ):ℝ)^5)

private theorem unit_abel {lo hi q : ℕ} {P E : ℝ} (z : ℕ → ℂ) (b : ℕ → ℝ)
    (hP : 1≤P) (hb : (hi:ℝ)≤2*P) (hE : 0≤E) (hw : b=(fun _=>1) ∨ b=(fun n : ℕ=>Real.log n))
    (h : ∀ t : ℕ, lo≤t → t≤hi → ‖∑ n ∈ (Ioc lo t).filter (fun n=>n.Coprime q),z n‖≤E) :
    ‖∑ n ∈ (Ioc lo hi).filter (fun n=>n.Coprime q),(b n:ℂ)*z n‖≤2*(1+Real.log (2*P))*E := by
  have hl := Real.log_nonneg (show 1≤2*P by linarith)
  by_cases hh : lo≤hi
  · rcases hw with rfl|rfl
    · simpa using (h hi hh le_rfl).trans (le_mul_of_one_le_left hE (by linarith : 1≤2*(1+Real.log (2*P))))
    · by_cases hh' : 1≤hi
      · let y := fun n : ℕ => if n.Coprime q then z n else 0
        have hy := Vaughan.log_inner_of_unweighted hh hh' y hE (fun t ht hhi => by
          simpa only [y,←sum_filter] using h t ht hhi)
        have he : (∑ n ∈ (Ioc lo hi).filter (fun n=>n.Coprime q),(Real.log n:ℂ)*z n) =
            ∑ n ∈ Ioc lo hi,(Real.log n:ℂ)*y n := by
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases hn : n.Coprime q <;> simp [y,hn]
        rw [he]
        exact hy.trans (mul_le_mul_of_nonneg_right (by linarith only [Real.log_le_log (Nat.cast_pos.mpr hh') hb]) hE)
      · have : hi=0 := by omega
        simp [this,show 0≤2*(1+Real.log (2*P))*E by positivity]
  · simp [Ioc_eq_empty_of_le (le_of_not_ge hh),show 0≤2*(1+Real.log (2*P))*E by positivity]

/-- Sum the rational approximation and the completed nonzero modes over the
short multiplier in Vaughan's identity. The only factor depending on the
rational denominator outside the height is an explicit divisor count. -/
theorem short_unit_vaughan :
    ∃ C : ℝ, 0<C ∧ ∀ {P α : ℝ} {q a T B : ℕ} [NeZero q] (u b : ℕ → ℝ),
      1≤P → 0<T → (T:ℝ)≤P^(1/16:ℝ)/1000 → ⌊P⌋₊≤B → (B:ℝ)≤2*P →
      a.Coprime q → height P q |α-(a:ℝ)/q|≤P^(15/16:ℝ) →
      (∀ m ∈ Ioc 0 T, |u m|≤1+Real.log (2*P)) → (b=(fun _=>1) ∨ b=(fun n : ℕ=>Real.log n)) →
      ‖shortRows q ⌊P⌋₊ B T u b α‖ ≤ C*(1+Real.log (2*P))^3*
        (P^(31/32:ℝ)+(q.divisors.card:ℝ)^5*P/Real.sqrt (height P q |α-(a:ℝ)/q|)) := by
  obtain ⟨C,hC,hr⟩ := unbalanced_row (show 0<(1/256:ℝ) by norm_num)
  refine ⟨2*(4+C),by positivity,?_⟩
  intro P α q a T B _ u b hP hT hTS hB hBP ha hH hu hb
  let β := α-(a:ℝ)/q
  let H := height P q |β|
  let D := (q.divisors.card:ℝ)^5
  let ℓ := 1+Real.log (2*P)
  let W := 4*D*P/(Real.sqrt q*(1+|β| *P^5))
  let R := C*(q:ℝ)^(15/16+1/256:ℝ)*(1+Real.log q)
  have hp := zero_lt_one.trans_le hP
  have hq := NeZero.pos q
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hqH : (q:ℝ)≤H := by dsimp [H,height]; nlinarith [mul_nonneg hqr.le (mul_nonneg (pow_nonneg hp.le 5) (abs_nonneg β))]
  have hqP := (hqH.trans hH).trans (Real.rpow_le_self_of_one_le hP (by norm_num : (15/16:ℝ)≤1))
  have htP : (T:ℝ)≤P := by linarith only [hTS,Real.rpow_le_self_of_one_le hP (by norm_num : (1/16:ℝ)≤1),hp]
  have hℓ : 1≤ℓ := by dsimp [ℓ]; linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hR : 0≤R := by dsimp [R]; positivity [Real.log_nonneg (by exact_mod_cast hq : (1:ℝ)≤q)]
  have hW : 0≤W := by dsimp [W,D]; positivity
  let S := (Ioc 0 T).filter (fun m=>m.Coprime q)
  have each (m : ℕ) (hm : m∈S) : ‖(u m:ℂ)*∑ n ∈ (Ioc (⌊P⌋₊/m) (B/m)).filter (fun n=>n.Coprime q),
      (b n:ℂ)*e (α*((m*n:ℕ):ℝ)^5)‖ ≤ 2*ℓ^2*(W/(m:ℝ)+R) := by
    have hmf := mem_filter.mp hm
    have hm0 := (mem_Ioc.mp hmf.1).1
    have hmr : 0<(m:ℝ) := Nat.cast_pos.mpr hm0
    have hmT : (m:ℝ)≤T := Nat.cast_le.mpr (mem_Ioc.mp hmf.1).2
    have hsmall : |β| *P^4*m*q≤1/160 := by
      have h := mul_le_mul (hmT.trans hTS) (show H≤P^(15/16:ℝ) from hH) (hqr.le.trans hqH) (by positivity)
      have he : P^(1/16:ℝ)/1000*P^(15/16:ℝ) = P/1000 := by
        rw [div_mul_eq_mul_div,←Real.rpow_add hp]; norm_num
      rw [he] at h
      dsimp [H,height] at h
      apply (le_of_mul_le_mul_left (a:=P) (by nlinarith [mul_nonneg hmr.le hqr.le] : P*(|β| *P^4*m*q)≤P*(1/160:ℝ)) hp)
    have hstart : P/(m:ℝ)≤(⌊P⌋₊/m:ℕ)+1 := by
      rw [←Nat.floor_div_natCast]; exact (Nat.lt_floor_add_one _).le
    have htop : ((B/m:ℕ):ℝ)≤2*(P/(m:ℝ)) := by
      apply (le_div_iff₀ hmr).mpr _ |>.trans_eq (show 2*P/(m:ℝ)=2*(P/m) by ring)
      exact (Nat.cast_le.mpr (Nat.div_mul_le_self B m) : ((B/m*m:ℕ):ℝ)≤B) |>.trans hBP |> fun k=> by simpa using k
    have htop' : ((B/m:ℕ):ℝ)≤2*P := (Nat.cast_le.mpr (Nat.div_le_self B m)).trans hBP
    have hsum := unit_abel (q:=q) (lo:=⌊P⌋₊/m) (fun n=>e (α*((m*n:ℕ):ℝ)^5)) b hP htop' (add_nonneg (div_nonneg hW hmr.le) hR) hb (fun t hlo hhi => by
      have ht := hr a m (⌊P⌋₊/m) (t-⌊P⌋₊/m) P (P/m) β ha hmf.2 hm0 (div_pos hp hmr) (by field_simp) hstart
        (by rw [Nat.add_sub_of_le hlo];exact (Nat.cast_le.mpr hhi).trans htop) hsmall
      rw [Nat.add_sub_of_le hlo,show (a:ℝ)/q+β=α by dsimp [β];ring] at ht
      exact ht)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (hu m hmf.1) hsum (norm_nonneg _) (by dsimp [ℓ] at hℓ;linarith)).trans_eq (by dsimp [ℓ];ring)
  have hhar : (∑ m∈Ioc 0 T,(m:ℝ)⁻¹)≤ℓ := by
    rw [show Ioc 0 T=Icc 1 T from rfl]
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hT) (show (T:ℝ)≤2*P by linarith)
    simpa [harmonic_eq_sum_Icc,ℓ] using (harmonic_le_one_add_log T).trans (add_le_add le_rfl hlog)
  have hsum : (∑ m∈S,(W/(m:ℝ)+R))≤W*ℓ+T*R := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _=> add_nonneg (div_nonneg hW (Nat.cast_nonneg _)) hR)).trans
    rw [sum_add_distrib]
    simp_rw [div_eq_mul_inv]
    rw [←mul_sum]
    simpa using add_le_add_right (mul_le_mul_of_nonneg_left hhar hW) ((T:ℝ)*R)
  have hWE : W≤4*(D*P/Real.sqrt H) := by
    have ht : 1≤1+|β| *P^5 := le_add_of_nonneg_right (by positivity)
    have hx := Real.sqrt_le_self_iff.mpr (Or.inr ht)
    have hroot : Real.sqrt H=Real.sqrt q*Real.sqrt (1+|β| *P^5) := by dsimp [H,height];rw [Real.sqrt_mul hqr.le,mul_comm (P^5)]
    dsimp only [W];rw [hroot]
    apply (div_le_div_of_nonneg_left (by dsimp [D];positivity) (by positivity) (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))).trans_eq
    ring
  have hRE : (T:ℝ)*R≤C*ℓ*P^(31/32:ℝ) := by
    have hpow := unbalanced_error_power hP hqr.le (hqH.trans hH) (le_trans hTS (by linarith only [Real.rpow_nonneg hp.le (1/16:ℝ)]))
    have hlog : 1+Real.log q≤ℓ := add_le_add le_rfl (Real.log_le_log hqr (show (q:ℝ)≤2*P by linarith))
    calc _ = C*((T:ℝ)*(q:ℝ)^(15/16+1/256:ℝ))*(1+Real.log q) := by dsimp [R];ring
         _ ≤ C*P^(31/32:ℝ)*ℓ := mul_le_mul (mul_le_mul_of_nonneg_left (hpow.trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num))) hC.le)
             hlog (by linarith only [Real.log_nonneg (by exact_mod_cast hq : (1:ℝ)≤q)]) (by positivity)
         _ = _ := by ring
  unfold shortRows
  apply (norm_sum_le _ _).trans ((sum_le_sum each).trans _)
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hWE (by linarith)) hRE) (by positivity)).trans
  change _≤2*(4+C)*ℓ^3*(P^(31/32:ℝ)+D*P/Real.sqrt H)
  have hn : 0≤D*P/Real.sqrt H := by dsimp [D];positivity
  nlinarith only [mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hℓ) 3)) hn,
    mul_nonneg (pow_nonneg (zero_le_one.trans hℓ) 3) (Real.rpow_nonneg hp.le (31/32:ℝ))]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Vaughan QuarticKumchev QuinticBilinear ArithmeticFunction AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

private def unitRow (q A B : ℕ) (u b : ℕ→ℝ) (α : ℝ) (m : ℕ) : ℂ :=
  if m.Coprime q then (u m:ℂ)*∑ n ∈ (Ioc (A/m) (B/m)).filter (fun n=>n.Coprime q),
    (b n:ℂ)*e (α*((m*n:ℕ):ℝ)^5) else 0

private theorem long_row {q A B T m : ℕ} {u b : ℕ→ℝ} (α : ℝ) (hm : 0 < m)
    (h : ∀ n : ℕ, A< m*n → m*n≤B → n≤T → u m=0 ∨ b n=0) :
    unitRow q A B u b α m = ∑ n∈Ioc T B, if A< m*n ∧ m*n≤B then
      unitWeight q u m*unitWeight q b n*e (α*((m:ℝ)*n)^5) else 0 := by
  unfold unitRow
  by_cases hc : m.Coprime q
  · rw [if_pos hc,mul_sum,sum_filter]
    let F (n : ℕ) := if A< m*n ∧ m*n≤B then unitWeight q u m*unitWeight q b n*e (α*((m:ℝ)*n)^5) else 0
    have sub : Ioc (A/m) (B/m) ⊆ Ioc 0 B :=
      Ioc_subset_Ioc (Nat.zero_le _) (Nat.div_le_self ..)
    have hbig : (∑ n∈Ioc (A/m) (B/m),if n.Coprime q then (u m:ℂ)*((b n:ℂ)*e (α*((m*n:ℕ):ℝ)^5)) else 0) =
        ∑ n∈Ioc 0 B,F n := by
      calc _ = ∑ n∈Ioc (A/m) (B/m),F n := by
             apply sum_congr rfl
             intro n hn
             have hx : A< m*n ∧ m*n≤B := by
               simpa only [mem_Ioc,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,Nat.mul_comm n m] using hn
             by_cases hn' : n.Coprime q
             · simp only [F,if_pos hx,unitWeight,if_pos hc,if_pos hn',Nat.cast_mul,mul_assoc]
             · simp only [F,if_pos hx,unitWeight,if_pos hc,if_neg hn',mul_zero,zero_mul]
           _ = _ := by
             apply sum_subset sub
             intro n hn hbad
             dsimp only [F]
             apply if_neg
             simpa only [mem_Ioc,Nat.div_lt_iff_lt_mul hm,Nat.le_div_iff_mul_le hm,Nat.mul_comm n m] using hbad
    apply hbig.trans
    symm
    apply sum_subset (Ioc_subset_Ioc (Nat.zero_le T) le_rfl)
    intro n hn hbad
    have hnT : n≤T := by
      have hnB := (mem_Ioc.mp hn).2
      exact le_of_not_gt (fun h'=>hbad (mem_Ioc.mpr ⟨h',hnB⟩))
    change F n=0
    by_cases hx : A< m*n ∧ m*n≤B
    · rcases h n hx.1 hx.2 hnT with hz|hz <;> by_cases hn' : n.Coprime q <;> simp [F,hx,unitWeight,hc,hn',hz]
    · exact if_neg hx
  · rw [if_neg hc]
    symm
    apply sum_eq_zero
    intro n _
    by_cases hx : A< m*n ∧ m*n≤B <;> simp [hx,unitWeight,hc]

private theorem unit_split {q A B T : ℕ} (u b : ℕ→ℝ) (α : ℝ) (hT : T≤B)
    (h : ∀ m∈Ioc T B,∀ n : ℕ,A< m*n → m*n≤B → n≤T → u m=0 ∨ b n=0) :
    unitBlock q A B u b (fun n => e (α*(n:ℝ)^5)) =
    shortRows q A B T u b α + QuinticBilinear.rectangle A B T B T B α (unitWeight q u) (unitWeight q b) := by
  have he : unitBlock q A B u b (fun n => e (α*(n:ℝ)^5)) = ∑ m∈Ioc 0 B,unitRow q A B u b α m := by
    unfold unitBlock unitRow
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    by_cases hm : m.Coprime q <;> simp only [hm,if_true,if_false,mul_sum,mul_assoc]
  rw [he,←Ioc_union_Ioc_eq_Ioc (Nat.zero_le T) hT,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  · unfold shortRows unitRow
    rw [sum_filter]
  · unfold QuinticBilinear.rectangle
    exact sum_congr rfl fun m hm=>long_row α ((Nat.zero_le T).trans_lt (mem_Ioc.mp hm).1) (h m hm)

private theorem zero_support {T m : ℕ} (hm : T*T < m) : lambdaZero T T m=0 := by
  rw [lambdaZero,ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro d hd
  have he := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases h : d.1≤T
  · have h' : ¬d.2≤T := fun hl => hm.not_ge (he ▸ Nat.mul_le_mul h hl)
    simp [smallLambda,truncation,h']
  · simp [smallMu_eq,h]

/-- Exact four-term Vaughan decomposition at the short-factor threshold T.
Every remaining long sum has both coordinates in (T,B]. -/
theorem unit_fifth_dissection {q A B T : ℕ} (α : ℝ) (hT : 1≤T) (hA : T≤A) (hB : A≤B) (hcube : T*T*T≤A) :
    (∑ n∈(Ioc A B).filter (fun n=>n.Coprime q),(vonMangoldt n:ℂ)*e (α*(n:ℝ)^5)) =
      shortRows q A B T (smallMu T) (fun n : ℕ=>Real.log n) α -
      (shortRows q A B T (lambdaZero T T) (fun _=>1) α +
       QuinticBilinear.rectangle A B T B T B α (unitWeight q (lambdaZero T T)) (unitWeight q (fun _=>1))) -
      QuinticBilinear.rectangle A B T B T B α (unitWeight q (lambdaOne T)) (unitWeight q vonMangoldt) := by
  let w (n : ℕ) := e (α*(n:ℝ)^5)
  have hs := unit_split (q:=q) (A:=A) (smallMu T) (fun n : ℕ=>Real.log n) α (hA.trans hB)
    (fun m hm _ _ _ _=>Or.inl (by simp [smallMu_eq,not_le_of_gt (mem_Ioc.mp hm).1]))
  have hz := unit_split (q:=q) (A:=A) (lambdaZero T T) (fun _=>1) α (hA.trans hB)
    (fun m _ n hmn _ hn => Or.inl (zero_support (lt_of_not_ge (fun hm=>hmn.not_ge ((Nat.mul_le_mul hm hn).trans hcube)))))
  let a' (m : ℕ) : ℝ := if T < m then lambdaOne T m else 0
  let b' (n : ℕ) : ℝ := if T<n then vonMangoldt n else 0
  have hd := unit_split (q:=q) (A:=A) a' b' α (hA.trans hB)
    (fun _ _ n _ _ hn=>Or.inr (by simp [b',not_lt_of_ge hn]))
  have hmu : QuinticBilinear.rectangle A B T B T B α (unitWeight q (smallMu T)) (unitWeight q (fun n : ℕ=>Real.log n)) =0 := by
    apply sum_eq_zero
    intro m hm
    have ht := not_le_of_gt (mem_Ioc.mp hm).1
    apply sum_eq_zero
    intro n _
    by_cases hx : A< m*n ∧ m*n≤B <;> simp [hx,unitWeight,smallMu_eq,ht]
  have hsmall : shortRows q A B T a' b' α=0 := by
    apply sum_eq_zero
    intro m hm
    have ht := not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hm).1).2
    simp [a',ht]
  have hlong : QuinticBilinear.rectangle A B T B T B α (unitWeight q a') (unitWeight q b') =
      QuinticBilinear.rectangle A B T B T B α (unitWeight q (lambdaOne T)) (unitWeight q vonMangoldt) := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    simp [unitWeight,a',b',(mem_Ioc.mp hm).1,(mem_Ioc.mp hn).1]
  rw [hmu,add_zero] at hs
  rw [hsmall,zero_add,hlong] at hd
  exact (unit_vaughan q T T A B hA hT w).trans (by rw [show w=(fun n : ℕ=>e (α*(n:ℝ)^5)) from rfl,hs,hz];rw [←hd])

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset Vaughan ArithmeticFunction QuinticBilinear AnalyticNumberTheory.ExponentialSums
open scoped Classical
noncomputable section

def renEnvelope (P H : ℝ) (q d j : ℕ) := (q.divisors.card:ℝ)^d*(1+Real.log (2*P))^j*weakRen P H

theorem envelope_mono {P H : ℝ} {q d D j J : ℕ} (hP : 1≤P) (hq : 0<q) (hH : 0≤H)
    (hd : d≤D) (hj : j≤J) : renEnvelope P H q d j ≤ renEnvelope P H q D J := by
  have ht : (1:ℝ)≤q.divisors.card := by exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hq.ne'⟩
  have hl : 1≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hw : 0≤weakRen P H := by unfold weakRen;positivity
  apply mul_le_mul_of_nonneg_right _ hw
  exact mul_le_mul (pow_le_pow_right₀ ht hd) (pow_le_pow_right₀ hl hj)
    (pow_nonneg (zero_le_one.trans hl) _) (by positivity)

/-- Uniform estimate for every initial sum of Λ on the units, deduced from the
two dyadic rectangles with the correct Vaughan coefficients. -/
theorem unit_ren_of_balanced {d j : ℕ} (hb : balancedInput d j) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ {α : ℝ} {r q B : ℕ}, 0≤α → 0<q → r.Coprime q →
      height P q |α-(r:ℝ)/q|≤P^(15/16:ℝ) → ⌊P⌋₊≤B → (B:ℝ)≤2*P →
      ‖∑ n∈(Ioc ⌊P⌋₊ B).filter (fun n=>n.Coprime q),(vonMangoldt n:ℂ)*e (α*(n:ℝ)^5)‖ ≤
       C*renEnvelope P (height P q |α-(r:ℝ)/q|) q (d+5) (j+3) := by
  obtain ⟨C,hC,hbal⟩ := hb
  obtain ⟨K,hK,hshort⟩ := short_unit_vaughan
  refine ⟨2*K+72*C,by positivity,?_⟩
  filter_upwards [hbal,vaughan_threshold,eventually_ge_atTop (256:ℝ)] with P hpbal hT hp'
  intro α r q B hα hq hr hheight hFB hB
  let H := height P q |α-(r:ℝ)/q|
  let τ := (q.divisors.card:ℝ)
  let ℓ := 1+Real.log (2*P)
  let Z := renEnvelope P H q (d+5) (j+3)
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hH : 0≤H := by dsimp [H,height];positivity
  have hℓ : 1≤ℓ := by dsimp [ℓ];linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hτ : 1≤τ := by dsimp [τ]; exact_mod_cast card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hq.ne'⟩
  have hW : 0≤weakRen P H := by unfold weakRen;positivity
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨T,hT,hTl,hTu,hTA,hcube⟩ := hT
  have htP : (T:ℝ)≤P := (Nat.cast_le.mpr hTA).trans (Nat.floor_le hp0.le)
  have hsmall (a b : ℕ→ℝ) (ha : ∀ m∈Ioc 0 T,|a m|≤ℓ) (hb' : b=(fun _=>1) ∨ b=(fun n : ℕ=>Real.log n)) :
      ‖shortRows q ⌊P⌋₊ B T a b α‖≤K*Z := by
    have h := hshort a b hp hT hTu hFB hB hr hheight ha hb'
    have hx : P^(31/32:ℝ)+τ^5*P/Real.sqrt H≤τ^5*weakRen P H := by
      have h1 : 1≤τ^5 := one_le_pow₀ hτ
      have h2 := le_mul_of_one_le_left (Real.rpow_nonneg hp0.le (31/32:ℝ)) h1
      have h3 := mul_nonneg (pow_nonneg (zero_le_one.trans hτ) 5) (Real.sqrt_nonneg (P*H))
      unfold weakRen
      rw [show τ^5*P/Real.sqrt H=τ^5*(P/Real.sqrt H) by ring]
      linarith only [h2,h3]
    apply h.trans
    change K*ℓ^3*_≤K*Z
    calc _ ≤ K*ℓ^3*(τ^5*weakRen P H) := mul_le_mul_of_nonneg_left hx (by positivity)
         _ = K*renEnvelope P H q 5 3 := by dsimp [renEnvelope,τ,ℓ];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_mono hp hq hH (by omega) (by omega)) hK.le
  have hmu := hsmall (smallMu T) (fun n : ℕ=>Real.log n) (fun m _ => by
    rw [smallMu_eq]
    split_ifs
    · exact (by exact_mod_cast abs_moebius_le_one (n:=m) : |(moebius m:ℝ)|≤1).trans hℓ
    · simpa using (zero_le_one.trans hℓ)) (Or.inr rfl)
  have hz := hsmall (lambdaZero T T) (fun _=>1) (fun m hm => by
    apply (lambdaZero_abs_le ..).trans
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (mem_Ioc.mp hm).1)
      (show (m:ℝ)≤2*P by linarith only [hp0,(Nat.cast_le (α:=ℝ)).mpr (mem_Ioc.mp hm).2,htP])
    dsimp [ℓ];linarith) (Or.inl rfl)
  have hlong (a b : ℕ→ℝ) (ha : a=lambdaZero T T ∨ a=lambdaOne T) (hb' : b=(fun _=>1) ∨ b=vonMangoldt) :
      ‖QuinticBilinear.rectangle ⌊P⌋₊ B T B T B α (unitWeight q a) (unitWeight q b)‖≤36*C*Z := by
    have henv : 0≤C*τ^d*ℓ^j*weakRen P H := by positivity
    have hsum := double_window (A:=⌊P⌋₊) (B:=B) α (unitWeight q a) (unitWeight q b) henv hT
      (fun M U Y V hM hMU hU hY hYV hV hxy=>by
        obtain ⟨hl,hu,hM1,hY1,hM2,hY2⟩ := box_scales hp hB hTl hM (hU.trans (min_le_right ..)) hY (hV.trans (min_le_right ..)) hxy
        have he := box_energy (q:=q) hp hB hMU hU hV ha hb'
        exact hpbal α r q B M U Y V _ _ hα hq hr hheight hFB hB hMU hU hYV hV hl hu hM1 hY1 hM2 hY2
          (fun _ _ hn=>unitWeight_support q a hn) (fun _ _ hn=>unitWeight_support q b hn) he.1 he.2)
    obtain ⟨hl,hn⟩ := dyadic_count_div_log hp' hFB hB
    have hF : 0<(⌊P⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hp)
    have hf := Real.log_le_log hF (show (⌊P⌋₊:ℝ)≤2*P by linarith only [Nat.floor_le hp0.le,hp0])
    have hN : ((Nat.log 2 B+1:ℕ):ℝ)≤6*ℓ := ((div_le_iff₀ (by linarith only [hl])).mp hn).trans (by dsimp [ℓ];linarith)
    apply hsum.trans
    calc _ ≤ (6*ℓ)^2*(C*τ^d*ℓ^j*weakRen P H) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2) henv
         _ = 36*C*renEnvelope P H q d (j+2) := by dsimp [renEnvelope,τ,ℓ];rw [pow_add];ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (envelope_mono hp hq hH (by omega) (by omega)) (by positivity)
  have h₁ := hlong (lambdaZero T T) (fun _=>1) (Or.inl rfl) (Or.inl rfl)
  have h₂ := hlong (lambdaOne T) vonMangoldt (Or.inr rfl) (Or.inr rfl)
  rw [unit_fifth_dissection α hT hTA hFB hcube]
  exact ((norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add hmu ((norm_add_le ..).trans (add_le_add hz h₁)))) h₂)).trans_eq (by ring)

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset ArithmeticFunction KawadaQuinticMoments AnalyticNumberTheory.ExponentialSums
noncomputable section
open scoped Classical

/-- Rational estimate for the actual unweighted fifth powers of dyadic primes.
Both the denominator exponent and the logarithmic exponent are fixed. -/
theorem prime_ren_of_balanced {d j : ℕ} (hb : balancedInput d j) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ {α : ℝ} {r q : ℕ}, 0≤α → 0<q → r.Coprime q →
      height P q |α-(r:ℝ)/q|≤P^(15/16:ℝ) →
      ‖fifth (primeDyadic P) α‖≤C*renEnvelope P (height P q |α-(r:ℝ)/q|) q (d+5) (j+3) := by
  obtain ⟨C,hC,hunit⟩ := unit_ren_of_balanced hb
  refine ⟨C+8,by positivity,?_⟩
  filter_upwards [hunit,eventually_ge_atTop (256:ℝ)] with P h hp'
  intro α r q hα hq hr hH
  let A := ⌊P⌋₊
  let B := ⌊2*P⌋₊
  let H := height P q |α-(r:ℝ)/q|
  let Z := renEnvelope P H q (d+5) (j+3)
  let w (n : ℕ) := e (α*(n:ℝ)^5)
  have hp : 1≤P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have hAB : A≤B := Nat.floor_mono (by linarith)
  have hB : (B:ℝ)≤2*P := Nat.floor_le (by linarith)
  have hA : 2≤A := Nat.le_floor (by push_cast;linarith)
  have hqH : (q:ℝ)≤H := by dsimp [H,height];nlinarith [mul_nonneg (Nat.cast_nonneg q) (mul_nonneg (pow_nonneg hp0.le 5) (abs_nonneg (α-(r:ℝ)/q)))]
  have hQA : q≤A := Nat.le_floor ((hqH.trans hH).trans (Real.rpow_le_self_of_one_le hp (by norm_num)))
  have hlog := (Vaughan.dyadic_count_div_log hp' hAB hB).1
  have hw (n : ℕ) : oscillation 4 α n=w n := by rw [Vaughan.oscillation_eq]
  have hprime : fifth (primeDyadic P) α=∑ n∈(Ioc A B).filter Nat.Prime,oscillation 4 α n := by
    unfold fifth AnalyticNumberTheory.AdditiveNumberTheory.genExpSum primeDyadic
    apply sum_congr rfl fun n _=>?_
    simp only [one_mul,Int.cast_pow,Int.cast_natCast,Vaughan.oscillation_eq,show 4+1=5 by rfl] <;> rfl
  let R := Real.sqrt B*Real.log B
  have hmass (t : ℕ) (ht : A≤t) (htB : t≤B) : ‖∑ n∈Ioc A t,(vonMangoldt n:ℂ)*oscillation 4 α n‖≤C*Z+2*R := by
    simp_rw [hw]
    let full := ∑ n∈Ioc A t,(vonMangoldt n:ℂ)*w n
    let unit := ∑ n∈(Ioc A t).filter (fun n=>n.Coprime q),(vonMangoldt n:ℂ)*w n
    have herr : ‖full-unit‖≤2*Real.sqrt B*Real.log B :=
      QuarticKumchev.nonunit_mangoldt_error q A t B hq hQA (by omega) htB w (fun n _=>(norm_e _).le)
    have hu : ‖unit‖≤C*Z := h hα hq hr hH ht ((Nat.cast_le.mpr htB).trans hB)
    exact (norm_le_insert' full unit).trans ((add_le_add hu herr).trans_eq (by dsimp [R];ring))
  have hH0 := (Nat.cast_nonneg q).trans hqH
  have hwr : P^(31/32:ℝ)≤weakRen P H := by unfold weakRen; linarith only [Real.sqrt_nonneg (P*H),div_nonneg hp0.le (Real.sqrt_nonneg H)]
  have hwr0 := (Real.rpow_nonneg hp0.le (31/32:ℝ)).trans hwr
  have hℓ : 1≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have htZ : (1+Real.log (2*P))*weakRen P H ≤ Z := by
    simpa only [Z,renEnvelope,pow_zero,pow_one,one_mul] using (envelope_mono hp hq hH0 (d:=0) (D:=d+5) (j:=1) (J:=j+3) (by omega) (by omega))
  have hZ0 : 0≤Z := (mul_nonneg (zero_le_one.trans hℓ) hwr0).trans htZ
  have hR0 : 0≤R := by dsimp [R];positivity [Real.log_nonneg (by exact_mod_cast (show 1≤B by omega) : (1:ℝ)≤B)]
  have hR : R≤2*Z := by
    have hs := Real.sqrt_le_sqrt hB
    have hh : Real.sqrt (2*P)≤2*weakRen P H := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_eq_rpow P]
      apply mul_le_mul (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) _ (by positivity) (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num)).trans hwr
    have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<B)) hB
    exact (mul_le_mul (hs.trans hh) (by linarith only [hl] : Real.log B≤1+Real.log (2*P))
      (Real.log_nonneg (by exact_mod_cast (show 1≤B by omega))) (by positivity)).trans
      ((by ring : 2*weakRen P H*(1+Real.log (2*P))=2*((1+Real.log (2*P))*weakRen P H)).le.trans
      (mul_le_mul_of_nonneg_left htZ (by norm_num)))
  rw [hprime]
  have hh := prime_weyl_of_mangoldt 4 A B hA hAB α (C*Z+2*R) hmass
  apply hh.trans
  apply (div_le_self (by positivity : 0≤C*Z+2*R+2*Real.sqrt B*Real.log B) hlog).trans
  change _≤(C+8)*Z
  dsimp [R] at hR ⊢
  linarith only [hR]

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter QuinticWeight QuinticRationalMean QuinticPruning AnalyticNumberTheory.AdditiveNumberTheory
noncomputable section

set_option maxRecDepth 65536 in
/-- Close rational arcs absorb any fixed logarithmic loss in Ren’s estimate. -/
theorem logarithmic_pruning (B k : ℕ) (hk : k=(B+1)*10000) {P x σ : ℝ} {a q : ℕ} (hP : 1 < P) (hlog : 1 ≤ Real.log P) (hσ : σ ≤ 1/200)
    (hx : x ∈ minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k))
    (hq : 0 < q) (hc : a.Coprime q) (hsmall : (q:ℝ) ≤ P^(10*saving)) (ha : (a:ℝ)/q ≤ 2) :
    (Real.log P)^B*Real.sqrt ((q:ℝ)^(2*σ)*w5 q/(1+P^5*|x-(a:ℝ)/q|)) ≤
      (5^3125:ℝ)^(1/5:ℝ)*(minorWeight P x)^(1/10:ℝ)/(Real.log P)^195 := by
  let t := Real.log P
  let u := P^5*|x-(a:ℝ)/q|
  let z := (q:ℝ)^(1/100:ℝ)*w5 q/(1+u)
  have hr := zero_lt_one.trans hP
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hden : 0 < 1+u := by linarith
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (w5_nonneg q)) hden.le
  let L := t^k
  have hL : 0<L := pow_pos (a:=t) (Real.log_pos hP) k
  change x ∈ minorArcsFixed L ((P^5)/L) at hx
  have hheight := QuarticPrimeMinor.fixed_minor_height (L:=L) (X:=P^5) (a:=a) (q:=q) hL (pow_pos hr _) hx hq hc
  have hd := height_decay (L:=L) (u:=u) (η:=1/100) (ν:=1/10)
    hL hu hq (by norm_num) (by norm_num) (by norm_num) hheight
  have hcover : z^3 ≤ minorWeight P x := by
    simpa only [z,u,minorWeight,Int.cast_natCast] using
      (rational_le_circle (η := (1/100:ℝ)) (X := P^5) (x := x) (a := (a:ℤ))
        (K := ⌊P^(10*saving)⌋₊) (by positivity) hq (Nat.le_floor hsmall)
        (by push_cast; linarith [show 0 ≤ (a:ℝ)/q by positivity]) (by simpa using ha))
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1
      (show 2*σ ≤ 1/100 by linarith)) (w5_nonneg q)) hden.le)) (pow_nonneg (Real.log_pos hP).le B)).trans
  have hbase : 1≤t^(B+1) := one_le_pow₀ hlog
  have hcut : (t^(B+1))^10000=L := by dsimp only [L];rw [←pow_mul,hk]
  have hh := intermediate_gain (t:=t^(B+1)) hbase hz hcover (by rw [hcut];exact hd)
  have hu₁ : t^B≤(t^(B+1))^5 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hlog (by omega)
  have hu₂ : t^195≤(t^(B+1))^195 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hlog (by omega)
  apply (mul_le_mul_of_nonneg_right hu₁ (Real.sqrt_nonneg _)).trans
  apply hh.trans
  have hW : 0 ≤ minorWeight P x := (pow_nonneg hz 3).trans hcover
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (zero_lt_one.trans_le hlog) _) hu₂

/-- Ren's inverse-square-root height is bounded by the same expression
used in the rational-weight logarithmic pruning, including the divisor loss. -/
theorem ren_height_to_weight {q : ℕ} (hq : 0<q) {u : ℝ} (hu : 0≤u) (σ : ℝ) :
    (q:ℝ)^σ/Real.sqrt ((q:ℝ)*(1+u)) ≤ Real.sqrt ((q:ℝ)^(2*σ)*w5 q/(1+u)) := by
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hd : 0<1+u := by linarith
  have hW : (q:ℝ)⁻¹≤w5 q := by
    rw [←Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)).trans (QuinticAugmented.weight_lower hq)
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (Real.rpow_nonneg hqR.le (2*σ))) hd.le
  apply LE.le.trans _ (Real.sqrt_le_sqrt hh)
  apply le_of_eq
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul hqR.le,Real.sqrt_mul (Real.rpow_nonneg hqR.le _),
    Real.sqrt_inv,Real.sqrt_eq_rpow ((q:ℝ)^(2*σ)),←Real.rpow_mul hqR.le]
  rw [show 2*σ*(1/2:ℝ)=σ by ring]
  ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter AnalyticNumberTheory.ExponentialSums
noncomputable section

theorem divisor_power_bound (d : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ q : ℕ,0<q → (q.divisors.card:ℝ)^d≤C*(q:ℝ)^ε := by
  let δ := ε/((d:ℝ)+1)
  have hδ : 0<δ := by dsimp [δ];positivity
  obtain ⟨C,hC,hq⟩ := card_divisors_le_rpow hδ
  refine ⟨C^d,pow_pos hC _,?_⟩
  intro q hq'
  have h1 : (1:ℝ)≤q := by exact_mod_cast hq'
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (hq q hq') d).trans
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg q)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC.le d)
  apply Real.rpow_le_rpow_of_exponent_le h1
  have hx : δ*((d:ℝ)+1)=ε := by dsimp [δ];field_simp
  nlinarith only [hx,hδ]

theorem log_shift {P : ℝ} (hP : 0<P) (hl : 1≤Real.log P) :
    1+Real.log (2*P)≤3*Real.log P := by
  rw [Real.log_mul (by norm_num) hP.ne']
  linarith only [Real.log_two_lt_d9,hl]

/-- In the power-saving ranges any fixed divisor and logarithm factors cost
P^ε. In the lower logarithmic range only the divisor is absorbed. -/
theorem ren_power_loss (d j : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ q : ℕ,0<q → (q:ℝ)≤P →
      (q.divisors.card:ℝ)^d*(1+Real.log (2*P))^j ≤ C*P^ε := by
  have he' : 0<ε/2 := by linarith
  obtain ⟨C,hC,hd⟩ := divisor_power_bound d he'
  have hl := (isLittleO_log_rpow_rpow_atTop (j:ℝ) he').bound (c:=1) (by norm_num)
  refine ⟨C*3^j,by positivity,?_⟩
  filter_upwards [hl,eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hlog hp hh
  intro q hq hqp
  have hp0 := zero_lt_one.trans_le hp
  have hℓ : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hlog' : (Real.log P)^j≤P^(ε/2) := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans hh) j),
      abs_of_nonneg (Real.rpow_nonneg hp0.le (ε/2)),one_mul] using hlog
  have hL := pow_le_pow_left₀ hℓ (log_shift hp0 hh) j
  rw [mul_pow] at hL
  apply (mul_le_mul (hd q hq) hL (pow_nonneg hℓ j) (by positivity)).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg q) hqp he'.le) hC.le)
    (mul_le_mul_of_nonneg_left hlog' (by positivity)) (by positivity) (by positivity)).trans_eq
  rw [show C*P^(ε/2)*(3^j*P^(ε/2))=C*3^j*(P^(ε/2)*P^(ε/2)) by ring,←Real.rpow_add hp0]
  congr 2
  ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Filter Finset QuinticPruning KawadaQuinticMoments AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

theorem denominator_le_height {P x : ℝ} {a q : ℕ} (hp : 0≤P) :
    (q:ℝ)≤height P q |x-(a:ℝ)/q| := by
  unfold height
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (by positivity))

/-- The same prime bound handles both moderate-height estimates needed at the
full and second scale, losing an arbitrary ε only in these power ranges. -/
theorem prime_power_height {d j : ℕ} (hb : balancedInput d j) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ {x : ℝ} {a q : ℕ},0≤x → 0<q → a.Coprime q →
      height P q |x-(a:ℝ)/q|≤P^(15/16:ℝ) →
      ‖fifth (primeDyadic P) x‖≤C*P^ε*weakRen P (height P q |x-(a:ℝ)/q|) := by
  obtain ⟨C,hC,hraw⟩ := prime_ren_of_balanced hb
  obtain ⟨K,hK,hpow⟩ := ren_power_loss (d+5) (j+3) he
  refine ⟨C*K,mul_pos hC hK,?_⟩
  filter_upwards [hraw,hpow,eventually_ge_atTop (1:ℝ)] with P hp hpow hP
  intro x a q hx hq ha hH
  have hqp := ((denominator_le_height (zero_le_one.trans hP)).trans hH).trans (Real.rpow_le_self_of_one_le hP (by norm_num))
  have hw : 0≤weakRen P (height P q |x-(a:ℝ)/q|) := by dsimp [weakRen,height];positivity
  apply (hp hx hq ha hH).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow q hq hqp) hw) hC.le).trans_eq (by ring)

/-- Away from all close rationals at the largest scale, both actual dyadic
prime blocks simultaneously have the power saving 1/64. -/
theorem prime_deep_pair {d j : ℕ} (hb : balancedInput d j) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,∀ {x : ℝ},0≤x →
      (∀ a q : ℕ,0<q → a.Coprime q → P^(15/16:ℝ)<height P q |x-(a:ℝ)/q|) →
      let Q := P^(33/40:ℝ)
      ‖fifth (primeDyadic P) x‖≤C*P^(63/64+ε) ∧
        ‖fifth (primeDyadic Q) x‖≤C*Q^(63/64+ε) := by
  obtain ⟨K,hK,h⟩ := prime_power_height hb he
  obtain ⟨C,hC,hdeep⟩ := QuinticPrimeWeyl.simultaneous_deep he hK.le
  refine ⟨C,hC,?_⟩
  have hQ := tendsto_rpow_atTop (show 0<(33/40:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1024:ℝ),hQ.eventually_ge_atTop 1024,hQ.eventually h] with P hP hQ hsmall
  intro x hx hfar
  apply hdeep hP hQ hx hfar
  intro a q hq ha _ _ H _ hhi
  exact hsmall hx hq ha (hhi.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hQ]) (by norm_num)))

/-- A moderate rational yields the stronger 1/32 saving without passing to
the second prime sum. -/
theorem prime_moderate {d j : ℕ} (hb : balancedInput d j) {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ P : ℝ in atTop,∀ {x : ℝ} {a q : ℕ},0≤x → 0<q → a.Coprime q →
      P^(1/16:ℝ)≤height P q |x-(a:ℝ)/q| → height P q |x-(a:ℝ)/q|≤P^(15/16:ℝ) →
      ‖fifth (primeDyadic P) x‖≤C*P^(31/32+ε) := by
  obtain ⟨C,hC,hw⟩ := prime_power_height hb he
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (1:ℝ)] with P h hP
  intro x a q hx hq ha hlo hhi
  exact (h hx hq ha hhi).trans ((mul_le_mul_of_nonneg_left (weak_moderate hP hlo hhi) (by positivity)).trans_eq
    (by rw [Real.rpow_add (zero_lt_one.trans_le hP)];ring))

/-- At low height the logarithm from the dyadic decomposition is paid by
enlarging the logarithmic major arcs. The resulting estimate is uniform in
the reduced fraction and sharp enough for the cubed rational-weight integral. -/
theorem prime_close {d j : ℕ} (hb : balancedInput d j) :
    let k := ((j+3)+1)*10000
    ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop,∀ {x : ℝ} {a q : ℕ},
      x∈minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k) →
      0<q → a.Coprime q → height P q |x-(a:ℝ)/q|≤P^(1/16:ℝ) →
      ‖fifth (primeDyadic P) x‖≤C*(P*(minorWeight P x)^(1/10:ℝ)/(Real.log P)^195) := by
  intro k
  let σ : ℝ := 1/200
  let A : ℝ := (5^3125:ℝ)^(1/5:ℝ)
  obtain ⟨C,hC,hraw⟩ := prime_ren_of_balanced hb
  obtain ⟨K,hK,ht⟩ := divisor_power_bound (d+5) (show 0<σ by dsimp [σ];norm_num)
  refine ⟨4*C*K*3^(j+3)*A,by dsimp [A];positivity,?_⟩
  filter_upwards [hraw,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P h hP hlog
  intro x a q hx hq ha hH
  have hp : 1<P := by linarith
  have hp0 := zero_lt_one.trans hp
  let H := height P q |x-(a:ℝ)/q|
  let u := P^5*|x-(a:ℝ)/q|
  have hqR : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hHq : (q:ℝ)≤H := denominator_le_height hp0.le
  have hu : 0≤u := by dsimp [u];positivity
  have hL : 1≤(Real.log P)^k := one_le_pow₀ hlog
  have hQ : 0<P^5/(Real.log P)^k := by positivity
  have hxx := QuarticPrimeMinor.fixed_minor_interval hL hQ hx
  have hx1 : x≤1 := hxx.2.trans (sub_le_self _ (one_div_nonneg.mpr hQ.le))
  have hsmall : (q:ℝ)≤P^(10*saving) := (hHq.trans hH).trans (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num [saving]))
  have ha2 : (a:ℝ)/q≤2 := by
    have h1 := (show H≤P^(1/16:ℝ) from hH).trans (Real.rpow_le_self_of_one_le hp.le (by norm_num))
    have h2 := le_mul_of_one_le_left (show 0≤1+u by positivity) hq1
    have h3 : 1≤P^4 := one_le_pow₀ hp.le
    have h4 : P≤P^5 := by nlinarith only [mul_le_mul_of_nonneg_left h3 hp0.le]
    have hd : |x-(a:ℝ)/q|≤1 := by
      apply (le_of_mul_le_mul_left (a:=P^5) _ (pow_pos hp0 5))
      dsimp [u] at h2
      change (q:ℝ)*(1+P^5*|x-(a:ℝ)/q|)≤P at h1
      linarith only [h1,h2,h4]
    linarith only [neg_le_abs (x-(a:ℝ)/q),hd,hx1]
  have hrate := h hxx.1.le hq ha (hH.trans (Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num)))
  have hclose := weak_small hp.le (hqR.trans_le hHq) hH
  have hlogw := logarithmic_pruning (j+3) k rfl hp hlog (σ:=σ) le_rfl hx hq ha hsmall ha2
  have hw := ren_height_to_weight hq hu σ
  have hs : 0≤weakRen P H := by dsimp [weakRen];positivity
  have hlog' : 0≤1+Real.log (2*P) := by linarith only [Real.log_nonneg (show 1≤2*P by linarith)]
  have hprod := mul_le_mul (ht q hq) (pow_le_pow_left₀ hlog' (log_shift hp0 hlog) (j+3)) (pow_nonneg hlog' _) (by positivity)
  rw [mul_pow] at hprod
  apply hrate.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hprod hclose hs (by positivity)) hC.le).trans
  change C*(K*(q:ℝ)^σ*(3^(j+3)*(Real.log P)^(j+3))*(4*(P/Real.sqrt H)))≤_
  calc _ = (4*C*K*3^(j+3)*P)*((Real.log P)^(j+3)*((q:ℝ)^σ/Real.sqrt H)) := by ring
       _ ≤ (4*C*K*3^(j+3)*P)*(A*(minorWeight P x)^(1/10:ℝ)/(Real.log P)^195) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         exact (mul_le_mul_of_nonneg_left hw (pow_nonneg (zero_le_one.trans hlog) _)).trans hlogw
       _ = _ := by ring

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticWeight
open Filter Finset
noncomputable section

def criticalWeight (q : ℕ) := (q:ℝ)*w5 q^6

private theorem critical_nonneg (q : ℕ) : 0≤criticalWeight q :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (w5_nonneg _) _)

private theorem prime_scale {p : ℕ} (hp : p.Prime) (k : ℕ) :
    w5 (p^(k+5))=(p:ℝ)⁻¹*w5 (p^k) := by
  have hpr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  cases k with
  | zero => simpa [←Real.rpow_neg_one] using w5_prime_power hp 0 5 (by decide) (by decide)
  | succ k =>
    let u := k/5
    let v := k % 5+1
    have h : k+1=5*u+v := by dsimp [u,v]; omega
    have hv : 1≤v := by dsimp [v];omega
    have hv' : v≤5 := by dsimp [v];omega
    rw [show k+1+5=5*(u+1)+v by omega,h,w5_prime_power hp _ _ hv hv',w5_prime_power hp _ _ hv hv']
    split_ifs <;> push_cast <;> rw [← Real.rpow_neg_one]
    · have he : -((u:ℝ)+1)-1/2=(-1)+(-(u:ℝ)-1/2) := by ring
      rw [he,Real.rpow_add hpr];ring
    · have he : -((u:ℝ)+1)-1=(-1)+(-(u:ℝ)-1) := by ring
      rw [he,Real.rpow_add hpr]

private theorem critical_scale {p : ℕ} (hp : p.Prime) (k : ℕ) :
    criticalWeight (p^(k+5))=(p:ℝ)⁻¹*criticalWeight (p^k) := by
  have hpr : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  unfold criticalWeight
  rw [prime_scale hp,Nat.cast_pow,Nat.cast_pow,pow_add]
  field_simp

private theorem prime_first {p : ℕ} (hp : p.Prime) :
    ∑ k∈range 5,criticalWeight (p^k) ≤ 1+15628/(p:ℝ)^2 := by
  have hp0 : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 1≤(p:ℝ) := by exact_mod_cast hp.one_le
  have weight (k : ℕ) (hk : 1≤k) (hk' : k≤5) :
      w5 (p^k) = if k=1 then 5*(p:ℝ)^(-(1/2):ℝ) else (p:ℝ)⁻¹ := by
    simpa [←Real.rpow_neg_one] using w5_prime_power hp 0 k hk hk'
  have hs : ((p:ℝ)^(-(1/2):ℝ))^6=((p:ℝ)^3)⁻¹ := by
    rw [←Real.rpow_mul_natCast hp0.le,show (-(1/2):ℝ)*((6:ℕ):ℝ)=-(3:ℝ) by norm_num,
      Real.rpow_neg hp0.le,←Real.rpow_natCast]
    norm_num
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,criticalWeight,pow_zero,w5_one,Nat.cast_one,
    one_pow,mul_one,zero_add,Nat.reduceAdd]
  rw [weight 1 (by decide) (by decide),weight 2 (by decide) (by decide),weight 3 (by decide) (by decide),
    weight 4 (by decide) (by decide)]
  simp only [ite_true,OfNat.ofNat_ne_one,ite_false,Nat.cast_pow,mul_pow,hs,pow_one]
  field_simp
  nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hp1),
    mul_nonneg (show 0≤(p:ℝ)+1 by positivity) (sub_nonneg.mpr hp1)]

private theorem critical_prime_sum {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖criticalWeight (p^k)‖) ∧
    (∑' k : ℕ,criticalWeight (p^k)) ≤ (1+15628/(p:ℝ)^2)/(1-(p:ℝ)⁻¹) := by
  have hp0 : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2 : 2≤(p:ℝ) := by exact_mod_cast hp.two_le
  have hlt : (p:ℝ)⁻¹<1 := (inv_lt_one₀ hp0).mpr (by linarith)
  have hs : Summable (fun k : ℕ => criticalWeight (p^k)) := by
    apply (summable_nat_add_iff 1).mp
    have hr : (2:ℝ)^(-(1/5):ℝ)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    apply ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) hr).mul_left
      (2*(5:ℝ)^(6:ℝ)*(p:ℝ)^(-(1:ℝ)))).of_nonneg_of_le (fun k => critical_nonneg _)
    intro k
    simpa only [criticalWeight,weightMoment,Real.rpow_one,show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      using prime_power_moment_geometric 1 6 (by norm_num) (by norm_num) (β:=1) (by norm_num)
        (by norm_num) (by norm_num) hp k
  refine ⟨hs.norm,?_⟩
  let T := ∑' k : ℕ,criticalWeight (p^k)
  have ht : T=(∑ k∈range 5,criticalWeight (p^k))+(p:ℝ)⁻¹*T := by
    have h := hs.sum_add_tsum_nat_add 5
    simpa only [critical_scale hp,tsum_mul_left,T] using h.symm
  apply (le_div_iff₀ (sub_pos.mpr hlt)).mpr
  change T*(1-(p:ℝ)⁻¹)≤_
  linarith only [ht,prime_first hp]

private theorem moment_partial (f : ℕ→ℝ) (hf : ∀ n,0≤f n) (h1 : f 1=1)
    (hm : ∀ {a b : ℕ},a.Coprime b → f (a*b)=f a*f b)
    (hl : ∀ {p : ℕ},p.Prime → Summable (fun k : ℕ => ‖f (p^k)‖)) (N : ℕ) :
    ∑ q∈Icc 1 N,f q ≤ ∏ p∈(N+1).primesBelow,∑' k : ℕ,f (p^k) := by
  classical
  obtain ⟨_,he⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum (f:=f) h1 hm hl (N+1)
  have hind := hasSum_subtype_iff_indicator.mp he
  have h0 : ∀ n : ℕ, 0≤((N+1).smoothNumbers.indicator f) n := Set.indicator_nonneg fun n _ => hf n
  calc
    _ = ∑ q∈Icc 1 N,(N+1).smoothNumbers.indicator f q := by
      refine sum_congr rfl fun q hq => ?_
      exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hq).1
        (Nat.lt_succ_of_le (mem_Icc.mp hq).2)) f).symm
    _ ≤ _ := (hind.summable.sum_le_tsum _ (fun n _ => h0 n)).trans_eq hind.tsum_eq

private theorem finite_unit_product (S : Finset ℕ) :
    ∏ p∈S,(1+15628/(p:ℝ)^2) ≤ Real.exp (∑' m : ℕ,15628/(m:ℝ)^2) := by
  have hs : Summable (fun m : ℕ => (15628:ℝ)/(m:ℝ)^2) := by
    simpa only [div_eq_mul_inv,one_mul] using
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (15628:ℝ))
  calc
    _ ≤ ∏ p∈S,Real.exp (15628/(p:ℝ)^2) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      linarith only [Real.add_one_le_exp (15628/(p:ℝ)^2)]
    _ ≤ _ := by
      rw [←Real.exp_sum]
      exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun _ _ => by positivity))

private theorem critical_euler (N : ℕ) :
    ∑ q∈Icc 1 N,criticalWeight q ≤
      Real.exp (∑' m : ℕ,15628/((m:ℝ)^2))*
        (∏ p ∈ (N+1).primesBelow,(1-(p:ℝ)⁻¹))⁻¹ := by
  have hm {a b : ℕ} (h : a.Coprime b) : criticalWeight (a*b)=criticalWeight a*criticalWeight b := by
    simp only [criticalWeight,w5_coprime h,Nat.cast_mul,mul_pow];ring
  have h1 : criticalWeight 1=1 := by simp only [criticalWeight,Nat.cast_one,w5_one,one_pow,mul_one]
  let S := (N+1).primesBelow
  have hpos (p : ℕ) (hp : p∈S) : 0<1-(p:ℝ)⁻¹ := by
    have hpr := Nat.prime_of_mem_primesBelow hp
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hpr.one_lt))
  apply (moment_partial criticalWeight critical_nonneg h1 (fun h => hm h) (fun hp => (critical_prime_sum hp).1) N).trans
  calc _ ≤ ∏ p∈S,((1+15628/(p:ℝ)^2)/(1-(p:ℝ)⁻¹)) :=
            prod_le_prod₀ (fun p _ => tsum_nonneg (fun k => critical_nonneg _))
              (fun p hp => (critical_prime_sum (Nat.prime_of_mem_primesBelow hp)).2)
       _ = (∏ p∈S,(1+15628/(p:ℝ)^2))*(∏ p∈S,(1-(p:ℝ)⁻¹))⁻¹ := by
            rw [prod_div_distrib,div_eq_mul_inv]
       _ ≤ _ := mul_le_mul_of_nonneg_right (finite_unit_product S) (inv_nonneg.mpr (prod_nonneg (fun p hp => (hpos p hp).le)))

/-- At the critical exponent six, the fifth powers contribute one harmonic factor. -/
theorem critical_weight_sum :
    ∃ D : ℝ,0<D ∧ ∀ᶠ N : ℕ in atTop, ∑ q∈Icc 1 N, criticalWeight q ≤ D*Real.log N := by
  obtain ⟨c,hc⟩ := Mertens.E₃.bound''.symm.isBigO.bound
  let g := Real.exp (-Real.eulerMascheroniConstant)
  let A := Real.exp (∑' m : ℕ,15628/(m:ℝ)^2)
  have hg : 0<g := Real.exp_pos _
  have hA : 0<A := Real.exp_pos _
  refine ⟨A*((|c|+1)/g),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,eventually_ge_atTop 2] with N h hN
  have hlog : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let V := ∏ p∈(N+1).primesBelow,(1-(p:ℝ)⁻¹)
  have hV : 0<V := prod_pos (fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
    (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt)))
  have hset : (N+1).primesBelow=(Ioc 0 N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨ht,hp⟩
      exact ⟨⟨hp.pos,by omega⟩,hp⟩
    · rintro ⟨⟨_,ht⟩,hp⟩
      exact ⟨by omega,hp⟩
  have he : g/Real.log N ≤ c*V := by
    simpa only [Real.norm_eq_abs,abs_of_pos (div_pos hg hlog),Nat.floor_natCast,one_div,←hset,
      abs_of_pos hV,g,V] using h
  have hu : V⁻¹ ≤ ((|c|+1)/g)*Real.log N := by
    apply (inv_le_iff_one_le_mul₀ hV).mpr
    have hh := (div_le_iff₀ hlog).mp he
    rw [show ((|c|+1)/g*Real.log N)*V=((|c|+1)*Real.log N*V)/g by ring]
    apply (le_div_iff₀ hg).mpr
    nlinarith only [hh,mul_le_mul_of_nonneg_right (le_abs_self c) (mul_nonneg hV.le hlog.le),
      mul_nonneg hV.le hlog.le]
  exact (critical_euler N).trans ((mul_le_mul_of_nonneg_left hu hA.le).trans_eq (mul_assoc ..).symm)


end
end KawadaWooley.QuinticWeight
end

section
namespace KawadaWooley.QuinticPrefix
open Finset Filter MeasureTheory QuinticWeight
open KawadaQuinticIntegral
noncomputable section

def ker (R c : ℝ) := QuarticFirstRepeated.ker (width R) c
def envelope (P : ℝ) (K : ℕ) (x : ℝ) :=
  ∑ q ∈ Icc 1 K, ∑ a ∈ range (2*q+1), w5 q^6 * ker P ((a:ℝ)/q) x

private theorem ker_cont (P c : ℝ) : Continuous (ker P c) :=
  (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).inv₀
    (fun _ => (by positivity : 0 < 1+(_ : ℝ)^2).ne')
theorem env_cont (P : ℝ) (K : ℕ) : Continuous (envelope P K) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (ker_cont _ _)
private theorem ker_nn (P c x : ℝ) : 0 ≤ ker P c x := by unfold ker QuarticFirstRepeated.ker; positivity
theorem env_nn (P : ℝ) (K : ℕ) (x : ℝ) : 0 ≤ envelope P K x :=
  sum_nonneg fun q _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (ker_nn ..)

theorem env_term {P x : ℝ} {q a K : ℕ} (hq : q ∈ Icc 1 K) (ha : a ≤ 2*q) :
    w5 q^6 * ker P ((a:ℝ)/q) x ≤ envelope P K x :=
  (single_le_sum (s := range (2*q+1)) (f := fun a : ℕ => w5 q^6*ker P ((a:ℝ)/q) x)
    (fun _ _ => mul_nonneg (by positivity) (ker_nn ..)) (mem_range.mpr (by omega : a < 2*q+1))).trans
    (single_le_sum (s := Icc 1 K) (f := fun q : ℕ => ∑ a ∈ range (2*q+1), w5 q^6*ker P ((a:ℝ)/q) x)
      (fun q _ => sum_nonneg fun _ _ => mul_nonneg (by positivity) (ker_nn ..)) hq)


theorem tested (R : ℝ) (K : ℕ) (f : ℝ→ℝ) (M : ℝ)
    (hc : Continuous f) (hM : 0≤ M) (h : ∀ c,(∫ x in (0:ℝ)..1,ker R c x*f x)≤ M) :
    (∫ x in (0:ℝ)..1,envelope R K x*f x) ≤ 3*(∑ q∈Icc 1 K,criticalWeight q)*M := by
  unfold envelope
  simp_rw [sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · calc
      _ ≤ ∑ q∈Icc 1 K,3*criticalWeight q*M := by
        refine sum_le_sum fun q hq => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [intervalIntegral.integral_const_mul]
          have he := sum_le_sum (s:=range (2*q+1)) (fun (a : ℕ) _ =>
            mul_le_mul_of_nonneg_left (h ((a:ℝ)/q)) (show 0≤ w5 q^6 by positivity))
          simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
          apply he.trans
          have hqr : 1≤(q:ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
          calc _ ≤ (3*(q:ℝ))*(w5 q^6*M) :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
               _ = _ := by unfold criticalWeight;ring
        · exact fun a _ => (((ker_cont _ _).mul hc).const_mul _).intervalIntegrable _ _
      _ = _ := by rw [←sum_mul,←mul_sum,mul_assoc]
  · exact fun q _ => (continuous_finsetSum _ fun a _ => ((ker_cont _ _).mul hc).const_mul _).intervalIntegrable _ _

def cutoff (R : ℝ) := ⌊R^(5/16:ℝ)⌋₊

theorem size_tendsto (j : ℕ) : Tendsto (fun P : ℝ => size P j) atTop atTop := by
  apply tendsto_rpow_atTop
  unfold rangeExponent
  split_ifs <;> positivity

theorem prefix_envelope (j : Fin 9) :
    ∃ D : ℝ,0< D ∧ ∀ᶠ P : ℝ in atTop,
      (∫ x in (0:ℝ)..1,envelope (size P j.val) (cutoff (size P j.val)) x*‖(pre P j.val).eval x‖^2) ≤
      D*Real.log P*(pre P j.val).count^2/P^5 := by
  obtain ⟨B,hB,hs⟩ := critical_weight_sum
  let C := (2*factor)^j.val
  have hC : 0< C := by dsimp [C,factor];positivity
  have ht := (tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/16)).comp (size_tendsto j.val)))
  refine ⟨3*B*Real.pi*C,by positivity,?_⟩
  filter_upwards [ht.eventually hs,ht.eventually_ge_atTop 1,fits j.val (by omega),eventually_ge_atTop (1:ℝ)]
    with P hsum hcut hfit hp
  let Q := size P j.val
  let S := pre P j.val
  let K := cutoff Q
  have hp0 := zero_lt_one.trans_le hp
  have hq := size_one hp j.val
  have hq0 := zero_lt_one.trans_le hq
  have hK0 : 0<(K:ℝ) := by exact_mod_cast (show 0< K from hcut)
  have hKQ : (K:ℝ) ≤ P := calc
    _ ≤ Q^(5/16:ℝ) := Nat.floor_le (Real.rpow_nonneg hq0.le _)
    _ ≤ Q := Real.rpow_le_self_of_one_le hq (by norm_num)
    _ ≤ P := Real.rpow_le_self_of_one_le hp (by fin_cases j <;> norm_num [rangeExponent])
  have hc : Continuous S.eval := continuous_finsetSum _ fun n _ =>
    AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (continuous_id.mul continuous_const)
  have hh := tested Q K (fun x => ‖S.eval x‖^2) (Real.pi*C*S.count^2/P^5) (hc.norm.pow 2)
    (by positivity) (integral_ker hp0 hq0 hfit)
  have hlog := Real.log_le_log hK0 hKQ
  apply hh.trans
  have hw : ∑ q∈Icc 1 K,criticalWeight q ≤ B*Real.log P :=
    hsum.trans (mul_le_mul_of_nonneg_left hlog hB.le)
  calc _ ≤ 3*(B*Real.log P)*(Real.pi*C*S.count^2/P^5) := by gcongr
       _ = _ := by ring

end
end KawadaWooley.QuinticPrefix
end

section
namespace KawadaWooley.QuinticAugmented
open AnalyticNumberTheory.AdditiveNumberTheory
open Finset Filter MeasureTheory QuinticWeight KawadaQuinticMoments KawadaQuinticIntegral
open QuinticPrefix hiding block
open QuinticPruning
noncomputable section

private def tail (P : ℝ) (j : Fin 9) := sizes P j.val (10-j.val)
private def F (P : ℝ) := full (integerRanges P 1) (integerRanges P)

private theorem phase_split (P x : ℝ) (j : Fin 9) :
    F P x = (pre P j.val).eval x*block (size P j.val) x*
      block (size P (j.val+1)) x*blocks P x (j.val+2) (8-j.val) := by
  have h : j.val+1+1+(8-j.val)=10 := by omega
  rw [F,full_blocks,←h,blocks_cat _ _ 0 (j.val+1+1),blocks_cat _ _ 0 (j.val+1),
    blocks_cat _ _ 0 j.val,←prefix_eval]
  simp [blocks,QuinticPrefix.block,block]

private theorem tail_split (P : ℝ) (j : Fin 9) :
    tail P j=size P j.val*size P (j.val+1)*sizes P (j.val+2) (8-j.val) := by
  have h : 1+1+(8-j.val)=10-j.val := by omega
  rw [tail,←h,sizes_cat _ _ (1+1),sizes_cat _ _ 1];simp [sizes,Nat.add_assoc]

private theorem major_bound {P x C E : ℝ} (j : Fin 9) (hP : 1≤ P) (hC : 0< C) (hE : 0< E)
    {a q : ℕ} (hq : 0< q) (ha : a≤2*q)
    (harc : (q:ℝ)*(1+|x-(a:ℝ)/q| *(size P j.val)^5)<(size P j.val)^(5/16:ℝ))
    (hbig : ‖block (size P j.val) x‖ ≤ C*w5 q*size P j.val/(1+|x-(a:ℝ)/q| *(size P j.val)^5))
    (hnext : ‖block (size P (j.val+1)) x‖ ≤ E*w5 q*size P (j.val+1)) :
    ‖block (size P j.val) x*F P x‖^2 ≤
      (2^8*C^2*E)^2*(tail P j*size P j.val)^2*
        (envelope (size P j.val) (cutoff (size P j.val)) x*‖(pre P j.val).eval x‖^2) := by
  let Q := size P j.val
  let R := size P (j.val+1)
  let t := |x-(a:ℝ)/q| *Q^5
  let S := sizes P (j.val+2) (8-j.val)
  let Z := ‖(pre P j.val).eval x‖
  have hQ := zero_lt_one.trans_le (size_one hP j.val)
  have hR := zero_lt_one.trans_le (size_one hP (j.val+1))
  have ht : 0≤ t := by dsimp [t,Q];positivity
  have hw := w5_nonneg q
  have hS : 0≤ S := sizes_nn hP _ _
  have hZ : 0≤ Z := norm_nonneg _
  have htr := (tail_trivial hP x (j.val+2) (8-j.val)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le 8 j.val)) hS)
  have hweak : ‖block Q x‖≤ C*w5 q*Q :=
    hbig.trans (div_le_self (by positivity) (le_add_of_nonneg_right ht))
  have hstrong : ‖block Q x*F P x‖ ≤ (2^8*C^2*E)*(tail P j*Q)*(w5 q^3/(1+t))*Z := by
    rw [phase_split P x j]
    simp only [norm_mul]
    calc _ ≤ (C*w5 q*Q/(1+t))*(Z*(C*w5 q*Q)*(E*w5 q*R)*(2^8*S)) := by
               gcongr
         _ = _ := by rw [tail_split];dsimp [Q,R,S];ring
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hle : (q:ℝ)≤ Q^(5/16:ℝ) :=
    (le_mul_of_one_le_right hqr.le (le_add_of_nonneg_right ht)).trans harc.le
  have henv := env_term (P:=Q) (x:=x) (hq:=mem_Icc.mpr ⟨hq,Nat.le_floor hle⟩) ha
  have hker : ((1+t)^2)⁻¹ ≤ QuinticPrefix.ker Q ((a:ℝ)/q) x := by
    unfold QuinticPrefix.ker QuarticFirstRepeated.ker
    rw [width_fourth hQ.le]
    apply inv_anti₀ (by positivity)
    have he : (Q^5*(x-(a:ℝ)/q))^2=t^2 := by dsimp [t]; rw [mul_pow,mul_pow,sq_abs];ring
    rw [he]; nlinarith only [ht]
  have he : (w5 q^3/(1+t))^2 ≤ envelope Q (cutoff Q) x := by
    apply le_trans _ henv
    rw [div_pow,←pow_mul,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hker (by positivity)
  calc _ ≤ ((2^8*C^2*E)*(tail P j*Q)*(w5 q^3/(1+t))*Z)^2 := pow_le_pow_left₀ (norm_nonneg _) hstrong 2
       _ = (2^8*C^2*E)^2*(tail P j*Q)^2*((w5 q^3/(1+t))^2*Z^2) := by ring
       _ ≤ _ := by gcongr

private theorem pointwise (j : Fin 9) :
    ∃ A B : ℝ,0< A ∧ 0< B ∧ ∀ᶠ P : ℝ in atTop, ∀ x∈Set.Icc (0:ℝ) 1,
      ‖block (size P j.val) x*F P x‖^2 ≤
        A*(size P j.val)^2*P^(-(1/36):ℝ)*‖F P x‖^2+
        B*(tail P j*size P j.val)^2*
          (envelope (size P j.val) (cutoff (size P j.val)) x*‖(pre P j.val).eval x‖^2) := by
  obtain ⟨C,hC,hd⟩ := dichotomy
  obtain ⟨E,hE,he⟩ := secondary
  refine ⟨C^2,(2^8*C^2*E)^2,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),(size_tendsto j.val).eventually_ge_atTop 25600] with P hp hQ x hx
  have hp0 := zero_lt_one.trans_le hp
  have hsize : rangeSize P (j.val+1)=size P j.val := by unfold size;rw [min_eq_left (by omega)]
  rcases hd hp j x hx with h | ⟨a,q,hq,hcop,ha,harc,hl⟩
  · rw [hsize] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hp0.le,
      show (-(1/72):ℝ)*((2:ℕ):ℝ)=-(1/36) by norm_num] at hh
    rw [norm_mul,mul_pow]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg (env_nn ..) (sq_nonneg _))))
  · rw [hsize] at harc hl
    obtain ⟨h₁,h₂⟩ := adjacent j hp
    have hh := he hQ (size_one hp _) h₁ h₂ hq hcop harc
    exact (major_bound j hp hC hE hq ha harc hl hh).trans (le_add_of_nonneg_left (by positivity))

private theorem index_bound (j : Fin 9) :
    ∃ A B : ℝ,0< A ∧ 0< B ∧ ∀ᶠ P : ℝ in atTop,
      moment (fun x => block (size P j.val) x*F P x) ≤
        A*(size P j.val)^2*P^(-(1/36):ℝ)*moment (F P)+
        B*Real.log P*(realMass P*size P j.val)^2/P^5 := by
  obtain ⟨A,B,hA,hB,hpt⟩ := pointwise j
  obtain ⟨D,hD,hmajor⟩ := prefix_envelope j
  refine ⟨A,B*D*(2^(j.val))^2,hA,by positivity,?_⟩
  filter_upwards [hpt,hmajor,eventually_ge_atTop (1:ℝ)] with P hpt hmajor hp
  let Q := size P j.val
  let T := tail P j
  let S := pre P j.val
  let H := envelope Q (cutoff Q)
  have hp0 := zero_lt_one.trans_le hp
  have hQ := zero_lt_one.trans_le (size_one hp j.val)
  have hT : 0≤ T := sizes_nn hp _ _
  have hS : 0≤ S.count := Nat.cast_nonneg _
  have hlog := Real.log_nonneg hp
  have hmass : S.count*T ≤ 2^j.val*realMass P := by
    have h := mul_le_mul_of_nonneg_right (prefix_count hp j.val) hT
    apply h.trans_eq
    rw [real_mass,show 10=j.val+(10-j.val) by omega,sizes_cat]
    dsimp only [T,tail];simp only [Nat.zero_add];ring
  have hn := pow_le_pow_left₀ (mul_nonneg hS hT) hmass 2
  have hf (A : Finset ℕ) : Continuous (fifth A) := by
    unfold fifth
    exact continuous_genExpSum _ _ _
  have cf : Continuous (F P) := by
    unfold F full KawadaQuinticMoments.box
    exact continuous_finsetProd _ (fun i _ => hf _)
  have cb : Continuous (block Q) := hf (QuarticRanges.dyadic Q)
  have cs : Continuous S.eval := continuous_finsetSum _ fun n _ =>
    AnalyticNumberTheory.AdditiveNumberTheory.continuous_e.comp (continuous_id.mul continuous_const)
  have h₁ : Continuous (fun x => A*Q^2*P^(-(1/36):ℝ)*‖F P x‖^2) := (cf.norm.pow 2).const_mul _
  have h₂ : Continuous (fun x => B*(T*Q)^2*(H x*‖S.eval x‖^2)) :=
    ((env_cont ..).mul (cs.norm.pow 2)).const_mul _
  have h := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (((cb.mul cf).norm.pow 2).intervalIntegrable 0 1) ((h₁.add h₂).intervalIntegrable 0 1) hpt
  simp only [Pi.add_apply,Pi.pow_apply,Pi.mul_apply] at h
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  apply h.trans
  apply add_le_add_right
  calc _ ≤ B*(T*Q)^2*(D*Real.log P*S.count^2/P^5) := mul_le_mul_of_nonneg_left hmajor (by positivity)
       _ = (B*D*Real.log P*Q^2/P^5)*(S.count*T)^2 := by ring
       _ ≤ (B*D*Real.log P*Q^2/P^5)*(2^j.val*realMass P)^2 := mul_le_mul_of_nonneg_left hn (by positivity)
       _ = _ := by dsimp [Q];ring

set_option maxHeartbeats 1200000 in
/-- All nine augmented fifth-power means in (6.9) follow from the single
ten-factor mean. The large-value arcs cost only one logarithm. -/
theorem all_of_first_enlarged {ε C : ℝ} (he : 5-1/36+ε ≤ massExponent) (hC : 0< C)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P)) ≤ C*P^ε*realMass P) :
    ∃ D : ℝ,0< D ∧ ∀ᶠ P : ℝ in atTop, ∀ j : Fin 9,
      moment (fun x => fifth (integerRanges P (j.val+1)) x*full (integerRanges P 1) (integerRanges P) x) ≤
      D/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (j.val+1))^2 := by
  classical
  choose A B hA hB h using index_bound
  let D := ∑ j : Fin 9,(A j*C+B j)
  have hn (j : Fin 9) : 0≤ A j*C+B j := (add_pos (mul_pos (hA j) hC) (hB j)).le
  have hD (j : Fin 9) : A j*C+B j ≤ D := single_le_sum (fun i _ => hn i) (mem_univ j)
  refine ⟨D,(add_pos (mul_pos (hA 0) hC) (hB 0)).trans_le (hD 0),?_⟩
  filter_upwards [Filter.eventually_all.mpr h,hfirst,eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with P h hfirst hp hlog j
  have hp0 := zero_lt_one.trans_le hp
  let Q := size P j.val
  let M := realMass P
  have hQ := zero_lt_one.trans_le (size_one hp j.val)
  have hM : 0≤ M := by dsimp only [M];rw [mass_eq_rpow hp0];exact Real.rpow_nonneg hp0.le _
  have hsize : size P j.val=rangeSize P (j.val+1) := by unfold size;rw [min_eq_left (by omega)]
  have hAj := hA j
  have hBj := hB j
  have hlog0 := zero_lt_one.trans_le hlog
  have hpow : P^(-(1/36):ℝ)*P^ε ≤ M/P^5 := by
    apply (le_div_iff₀ (pow_pos hp0 5)).mpr
    rw [←Real.rpow_add hp0,←Real.rpow_natCast P 5,←Real.rpow_add hp0]
    change _ ≤ realMass P
    rw [mass_eq_rpow hp0]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num;linarith only [he])
  have hmaj := h j
  have hl : Real.log P ≤ (Real.log P)^2 := by nlinarith only [mul_nonneg hlog0.le (sub_nonneg.mpr hlog)]
  have hl1 : 1 ≤ (Real.log P)^2 := one_le_pow₀ hlog
  have hsmall : A j*Q^2*P^(-(1/36):ℝ)*moment (F P) ≤ (A j*C)*(Q^2*M^2/P^5) := by
    apply (mul_le_mul_of_nonneg_left hfirst (by positivity : 0≤ A j*Q^2*P^(-(1/36):ℝ))).trans
    calc _ = (A j*C*Q^2*M)*(P^(-(1/36):ℝ)*P^ε) := by dsimp [M];ring
         _ ≤ (A j*C*Q^2*M)*(M/P^5) := mul_le_mul_of_nonneg_left hpow (by positivity)
         _ = _ := by ring
  have hfun : fifth (integerRanges P (j.val+1))=block Q := by
    change fifth (QuarticRanges.dyadic (rangeSize P (j.val+1)))=fifth (QuarticRanges.dyadic (size P j.val))
    rw [hsize]
  rw [hfun,←hsize]
  change moment (fun x => block Q x*F P x) ≤ D/P^5*(Real.log P)^2*M^2*Q^2
  apply hmaj.trans ((add_le_add_left hsmall _).trans ?_)
  calc _ ≤ A j*C*(Q^2*M^2/P^5)*(Real.log P)^2+B j*(Real.log P)^2*(M*Q)^2/P^5 := by
            apply add_le_add (le_mul_of_one_le_right (by positivity) hl1)
            gcongr
       _ = (A j*C+B j)*((Real.log P)^2*M^2*Q^2/P^5) := by ring
       _ ≤ D*((Real.log P)^2*M^2*Q^2/P^5) := mul_le_mul_of_nonneg_right (hD j) (by positivity)
       _ = _ := by ring


theorem all_of_first {ε C : ℝ} (he : 5-1/50+ε ≤ massExponent) (hC : 0< C)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P)) ≤ C*P^ε*realMass P) :
    ∃ D : ℝ,0< D ∧ ∀ᶠ P : ℝ in atTop, ∀ j : Fin 9,
      moment (fun x => fifth (integerRanges P (j.val+1)) x*full (integerRanges P 1) (integerRanges P) x) ≤
      D/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (j.val+1))^2 :=
  all_of_first_enlarged (by linarith only [he]) hC hfirst

end
end KawadaWooley.QuinticAugmented
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset Filter MeasureTheory KawadaQuinticMoments KawadaQuinticIntegral QuinticPruning
open QuinticRationalMean KawadaQuinticTail AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

def closeSet (P : ℝ) (k : ℕ) : Set ℝ :=
  minorArcsFixed ((Real.log P)^k) (P^5/(Real.log P)^k) ∩
    {x | ∃ a q : ℕ, 0<q ∧ a.Coprime q ∧ height P q |x-(a:ℝ)/q|≤P^(1/16:ℝ)}

theorem measurableSet_closeSet (P : ℝ) (k : ℕ) : MeasurableSet (closeSet P k) := by
  apply (measurableSet_minorArcsFixed _ _).inter
  rw [show {x : ℝ | ∃ a q : ℕ,0<q ∧ a.Coprime q ∧ height P q |x-(a:ℝ)/q|≤P^(1/16:ℝ)} =
      ⋃ a : ℕ, ⋃ q : ℕ, if 0<q ∧ a.Coprime q then
        {x : ℝ | height P q |x-(a:ℝ)/q|≤P^(1/16:ℝ)} else ∅ by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨a,q,hq,ha,hx⟩
      exact ⟨a,q,by simpa only [if_pos (show 0<q ∧ a.Coprime q from ⟨hq,ha⟩),Set.mem_setOf_eq] using hx⟩
    · rintro ⟨a,q,hx⟩
      split_ifs at hx with h
      · exact ⟨a,q,h.1,h.2,hx⟩
      · exact hx.elim]
  apply MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun q => ?_
  split_ifs
  · apply measurableSet_le _ measurable_const
    unfold height
    fun_prop
  · exact MeasurableSet.empty

def primeTen (P : ℝ) := full (primeRanges P 1) (primeRanges P)

theorem primeTen_sq (P x : ℝ) :
    (primeTen P x)^2=fifth (primeRanges P 1) x*fifth (primeRanges P 1) x*(box (tailRanges (primeRanges P)) x)^2 := by
  unfold primeTen full
  rw [box_cons];ring

theorem circle_norm (P : ℝ) (n : ℕ) (x : ℝ) :
    ‖KawadaQuinticRows.circleProduct P (primeDyadic P) n x‖=
    ‖fifth (primeDyadic P) x‖*‖primeTen P x‖^2 := by
  have h20 : box (KawadaQuinticRows.primeRanges P) x=(primeTen P x)^2 := by
    rw [primeTen_sq]
    unfold KawadaQuinticMoments.box KawadaQuinticRows.primeRanges tailRanges primeRanges scales
    simp only [Fin.prod_univ_succ,rangeIndex,Fin.val_zero,Fin.val_succ,Fin.prod_univ_zero]
    norm_num [Nat.min_def]
    ring
  simp only [KawadaQuinticRows.circleProduct,h20,norm_mul,norm_pow,norm_e,mul_one]

private theorem weight_on_circle :
    ∃ C : ℝ,0<C ∧ ∀ {P : ℝ},1≤P → ∀ {T : Set ℝ},T⊆Set.Icc 0 1 →
      (∫ x in T,minorWeight P x*‖fifth (primeRanges P 9) x‖^2)≤ C/P^5*(rangeSize P 9)^2 := by
  obtain ⟨D,hD,hd⟩ := circle_pruning (1/100) (by norm_num)
  let I := Finset.Icc (-2:ℤ) 2
  refine ⟨5*D,by positivity,?_⟩
  intro P hP T hT
  have hp := zero_lt_one.trans_le hP
  have hw := circleWeightCube_continuous (1/100) (pow_nonneg hp.le 5) ⌊P^(10*saving)⌋₊ I
  have hf : Continuous (fifth (primeRanges P 9)) := continuous_genExpSum _ _ _
  apply (setIntegral_mono_set ((hw.mul (hf.norm.pow 2)).integrableOn_Icc (a:=0) (b:=1))
    (.of_forall fun x=>mul_nonneg (circleWeightCube_nonneg _ (pow_nonneg hp.le 5) _ I _) (sq_nonneg _))
    (.of_forall hT)).trans
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hcut : (⌊P^(10*saving)⌋₊:ℝ)≤rangeSize P 9 :=
    (Nat.floor_le (Real.rpow_nonneg hp.le _)).trans (Real.rpow_le_rpow_of_exponent_le hP (by norm_num [saving,rangeExponent]))
  have h := hd P (rangeSize P 9) _ I hp hcut (by norm_num : (0:ℝ)≤1)
  have hI : I.card=5 := by decide
  rw [hI] at h
  exact h.trans_eq (by push_cast;ring)

/-- The close rational contribution to the actual twenty-one prime integral,
using the relaxed ten-factor integer mean and the local balanced estimate. -/
theorem close_integral {d j : ℕ} (hb : balancedInput d j) {C : ℝ} (hC : 0<C)
    (hfirst : ∀ᶠ P : ℝ in atTop,moment (full (integerRanges P 1) (integerRanges P))≤C*P^(1/125:ℝ)*realMass P) :
    let k := ((j+3)+1)*10000
    ∃ D : ℝ,0<D ∧ ∀ᶠ P : ℝ in atTop,∀ n : ℕ,
      (∫ x in closeSet P k,‖KawadaQuinticRows.circleProduct P (primeDyadic P) n x‖)≤
        D*KawadaQuinticTail.mainScale P/(Real.log P)^100 := by
  intro k
  obtain ⟨K,hK,hpt⟩ := prime_close hb
  obtain ⟨B,hB,hbox⟩ := QuinticAugmented.all_of_first_enlarged (by norm_num [mass_exponent_exact]) hC hfirst
  obtain ⟨D,hD,hweight⟩ := weight_on_circle
  let E := B+D
  have hE : 0≤E := by dsimp [E];positivity
  refine ⟨K*E,mul_pos hK (add_pos hB hD),?_⟩
  filter_upwards [hpt,hbox,eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with P hpt hm hP hl n
  let T := closeSet P k
  let V (x : ℝ) := ‖fifth (primeRanges P 1) x*fifth (primeRanges P 1) x*(box (tailRanges (primeRanges P)) x)^2‖
  let Z (x : ℝ) := (minorWeight P x)^(1/10:ℝ)
  let A := P/(Real.log P)^195
  have hp : 0<P := by linarith
  have hLg : 1≤(Real.log P)^k := one_le_pow₀ hl
  have hq : 0<P^5/(Real.log P)^k := by positivity
  have hT : T⊆Set.Icc 0 1 := fun _ hx => by
    have h := QuarticPrimeMinor.fixed_minor_interval hLg hq hx.1
    exact ⟨h.1.le,h.2.trans (sub_le_self _ (one_div_nonneg.mpr hq.le))⟩
  have hZ (x : ℝ) : 0≤ minorWeight P x := circleWeightCube_nonneg _ (pow_nonneg hp.le 5) _ _ _
  have hw := circleWeightCube_continuous (1/100) (pow_nonneg hp.le 5) ⌊P^(10*saving)⌋₊ (Icc (-2:ℤ) 2)
  have hf (X : Finset ℕ) : Continuous (fifth X) := continuous_genExpSum _ _ _
  have hcV : Continuous V := ((hf _).mul (hf _) |>.mul ((continuous_finsetProd _ fun _ _=>hf _).pow 2)).norm
  have hcZ : Continuous Z := hw.rpow_const (fun _=>Or.inr (by norm_num))
  have hcI : Continuous (fun x=>‖fifth (primeDyadic P) x‖*V x) := (hf _).norm.mul hcV
  have hsub (i : ℕ) : primeRanges P i⊆integerRanges P i := filter_subset _ _
  have hj (i : Fin 9) := (hm i).trans (show _≤E/P^5*(Real.log P)^2*(realMass P)^2*(rangeSize P (i.val+1))^2 by
    gcongr
    exact le_add_of_nonneg_right hD.le)
  have hwi := (hweight (by linarith : 1≤P) hT).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (show D≤E by dsimp [E];linarith) (pow_nonneg hp.le 5)) (sq_nonneg _))
  have hh := holder_range_bound hp hE hl (hsub 1) (fun i _ _=>hsub i) (by simpa using hT : T⊆Set.Icc 0 (0+1))
    hZ ((hw.mul ((hf _).norm.pow 2)).integrableOn_Icc.mono_set hT) hwi hj
  have hv (x : ℝ) : ‖primeTen P x‖^2=V x := by dsimp [V];rw [←primeTen_sq,norm_pow]
  simp only [circle_norm,hv]
  have hDom : (∫ x in T,‖fifth (primeDyadic P) x‖*V x)≤∫ x in T,(K*A)*(Z x*V x) := by
    apply setIntegral_mono_on (hcI.integrableOn_Icc.mono_set hT) (((hcZ.mul hcV).const_mul _).integrableOn_Icc.mono_set hT) ?_ ?_
    · exact measurableSet_closeSet P k
    · intro x hx
      obtain ⟨a,q,hqp,ha,hH⟩ := hx.2
      exact (mul_le_mul_of_nonneg_right (hpt hx.1 hqp ha hH) (norm_nonneg _)).trans_eq (by dsimp [Z,A];ring)
  apply hDom.trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hh (by dsimp [A];positivity)).trans
  exact (by dsimp [A];ring : (K*A)*(E/P^5*(Real.log P)^2*(realMass P)^2)=K*E*(P/(Real.log P)^195*((Real.log P)^2/P^5*(realMass P)^2))).le.trans
    ((mul_le_mul_of_nonneg_left (second_mean_budget hP hl) (mul_nonneg hK.le hE)).trans_eq (by ring))

end
end KawadaWooley.QuinticFengLiu
end
