import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinShortenedExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalPoleArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinInductionArithmetic
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityDiagonal
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtReflectedParityEndpoint
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainBarnesConvolution
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMainContourProjection
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorActualBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorParityBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingleConductorMainBound
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSmallConductorMainBudget.Scalar
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior.Series
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ResidualIdentification
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesKernel
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.BarnesAssembly
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ConductorDecomposition
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Orthogonality
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Delta
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerContinuation

open scoped Classical Topology Real
open Complex Real Set Filter MeasureTheory Finset Metric ArithmeticFunction Conjectures.Goldbach
open GouMainAnalytic GouMainParity GouParityRecovery GouReflectedKernel GouReciprocalKernel
 GouEulerKernel GouEulerStrip GouBarnesKernel GouWeightedDecay GouConductorProjection
namespace SplitCondAssembly
noncomputable section
private def snc (x:ℝ):ℝ :=
 if x=1 then 1 else Real.sin (π*(x - 1))/(π*(x - 1))
private def wR (x:ℝ):ℝ:=Real.exp (20*(1 - x))*(snc x)^2
private def wFn (x:ℝ):ℂ:=((wR x:ℝ):ℂ)
private def WF (s t:ℂ):ℂ :=
 Gamma (s+1/2)*Gamma (t+1/2) /
   Gamma (s+t+1)*mellin wFn (s+t+1)
private def ln (η y:ℝ):ℂ:=((1/2+η:ℝ):ℂ)+(y:ℂ)*I
private def HF (q:ℕ):ℝ:=30*Real.log (2*(q:ℝ))+60
private def dC (q:ℕ):ℂ :=
 (moebius q:ℂ) +
   if 2 ∣ q then (moebius (q/2):ℂ) else 0
private def PF (q:ℕ) (z:ℂ):ℂ :=
 ∑' n:ℕ,if n.Coprime q then ((vonMangoldt n:ℝ):ℂ)^2/(n:ℂ)^z else 0
private def prs (q:ℕ) [NeZero q] (s t:ℂ):ℂ :=
 ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive),
   χ (-1:ZMod q)*(deriv χ.LFunction s/χ.LFunction s) *
     (deriv (star χ).LFunction t/(star χ).LFunction t)
private def cf (q:ℕ) [NeZero q] (p:ℕ×ℕ):ℂ :=
 ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive),
   χ (-1:ZMod q)*χ (p.1:ZMod q)*(star χ) (p.2:ZMod q)
private def wt (N:ℕ) (p:ℕ×ℕ):ℝ :=
 Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N)) *
   (wFn (((p.1:ℝ)+(p.2:ℝ))/N)).re *
   vonMangoldt p.1*vonMangoldt p.2
private def Ar (p:ℕ) (z:ℂ):ℂ :=
 1 - ((1 - (p:ℂ)^(-z))/((p:ℂ) - 1))^2
private def Br (p:ℕ) (z:ℂ):ℂ :=
 (1 - (p:ℂ)^(-1+z))*(1 - (p:ℂ)^(-1 - z))/(1 - 1/(p:ℂ))^2
private def Er (q:ℕ) (z:ℂ):ℂ :=
 (∏ p ∈ q.primeFactors,Br p z) *
   (∏' p:ℕ,if Nat.Prime p ∧ ¬ p ∣ q then Ar p z else 1)
private def Gr (s t:ℂ):ℂ :=
 let z:=s+t - 1
 let R:=Gamma (s+1/2)*Gamma (t+1/2) /
   (Gamma s*Gamma t*(s+t))
 (π:ℂ)*R*(riemannZeta z*riemannZeta (1+z)/z) *
   ((Complex.sin ((π:ℂ)*s))⁻¹+(Complex.sin ((π:ℂ)*t))⁻¹) *
   mellin wFn (s+t+1)
private def Km (q:ℕ) (z:ℂ):ℂ :=
 ((q:ℂ)/(q.totient:ℂ))^2*riemannZeta z *
   (∏' p:ℕ,if p.Prime ∧ ¬ p ∣ q then
     (1 - 2/(p:ℂ)+(p:ℂ)^(-1 - z))/(1 - 1/(p:ℂ))^2 else 1) *
   (∏ p ∈ q.primeFactors,(1 - (p:ℂ)^(z - 1)))
private def C0:ℝ :=
 ∏' p:ℕ,if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ) - 1)^2 else 1
private def SSf (N:ℕ):ℝ :=
 2*C0*∏ p ∈ N.primeFactors.filter (fun p=>2 < p),((p:ℝ) - 1)/((p:ℝ) - 2)
private def Fr (u:ℝ):ℝ:=(π/8)*u^2*(wFn u).re
private def dCop (N h:ℕ):ℕ :=
 ∏ p ∈ N.primeFactors.filter (fun p=>¬ p ∣ h),p^(N.factorization p)
private def FB (q:ℕ) [NeZero q] (s t u v:ℂ):ℂ :=
 let invq:ℕ → ℂ → ℂ:=fun q z=>if z=1 then 0 else (Z q z)⁻¹
 let Bq:=fun (q:ℕ) (a b s t:ℂ) =>
   Z q (s+t)*invq q (a+t)*invq q (b+s)*GouEulerStrip.A q a b s t
 let signedR:=fun (q:ℕ) [NeZero q] (a b s t:ℂ) =>
   ∑ χ ∈ GouParityRecovery.prim q,χ (-1:ZMod q) *
     (χ.LFunction a*(star χ).LFunction b/(χ.LFunction s*(star χ).LFunction t))
 let a:=s+u
 let b:=t+v
 WF s t*(signedR q a b s t -
   ((Me q 0:ℂ) - (Me q 1:ℂ)) *
     Z q (a+b)*Bq q a b s t -
   signedH q a b*Z q (2 - a - b)*Bq q (1 - b) (1 - a) s t)
private lemma wFn_wt:wFn=GouSelectorTransform.weight:=by
 funext x
 have hs:snc x=Real.sinc (π*(x - 1)):=by
   by_cases hx:x=1
   · simp only [snc,hx,↓reduceIte,sub_self,mul_zero,Real.sinc_zero]
   · rw [snc,ite_eq_right hx,
       Real.sinc_of_ne_zero (mul_ne_zero pi_ne_zero (sub_ne_zero.mpr hx))]
 simp only [wFn,wR,GouSelectorTransform.weight,GouExactSelector.select,hs]
private lemma ln_re (η y:ℝ):(ln η y).re=1/2+η:=by
 simp only [ln,add_re,ofReal_re,mul_re,I_re,
   ofReal_im,I_im,mul_zero,mul_one,sub_zero,add_zero]
private lemma ln_im (η y:ℝ):(ln η y).im=y:=by
 simp only [ln,add_im,ofReal_im,mul_im,I_re,
   ofReal_re,I_im,mul_zero,mul_one,zero_add,add_zero]
private lemma cpow1 {N:ℕ} (hN:0 < N) (w:ℂ) :
   (N:ℂ)^w=(N:ℂ)*(N:ℂ)^(w - 1):=by
 conv_lhs=>rw [show w=1+(w - 1) by ring]
 rw [cpow_add _ _ (by exact_mod_cast hN.ne'),cpow_one]
private lemma dC_Me (q:ℕ) [NeZero q] :
   dC q=(Me q 0:ℂ) - (Me q 1:ℂ):=by
 rw [← GouDelta.delta_eq_parity,GouDelta.moebius_formula q (NeZero.pos q)]
 have h1:(q,1) ∈ q.divisorsAntidiagonal :=
   Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one q,NeZero.ne q⟩
 by_cases h2:2 ∣ q
 · have h2m:(q/2,2) ∈ q.divisorsAntidiagonal :=
     Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel h2,NeZero.ne q⟩
   have hne:(q,1)≠(q/2,2):=fun h=>by have:=congrArg Prod.snd h;norm_num at this
   have hsub:({(q,1),(q/2,2)}:Finset (ℕ×ℕ)) ⊆ q.divisorsAntidiagonal:=by
     intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
     rcases hx with rfl | rfl;exact h1;exact h2m
   rw [← sum_subset hsub]
   · rw [sum_pair hne]
     simp only [dC,h2,↓reduceIte,dvd_refl,Nat.totient_one,Nat.cast_one,mul_one,
       show (1:ℕ) ∣ 2 by decide,Nat.totient_two]
   · intro x hx hnot
     have hdvd:x.1*x.2=q:=(Nat.mem_divisorsAntidiagonal.mp hx).1
     by_cases hx2:x.2 ∣ 2
     · exfalso
       have hle:x.2 ≤ 2:=Nat.le_of_dvd (by decide) hx2
       have hpos:0 < x.2:=Nat.pos_of_dvd_of_pos hx2 (by decide)
       interval_cases hxv:x.2
       · exact hnot (Finset.mem_insert.mpr (Or.inl (Prod.ext (by omega) hxv)))
       · exact hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext (by omega) hxv))))
     · simp only [hx2,↓reduceIte,mul_zero]
 · have hsub:({(q,1)}:Finset (ℕ×ℕ)) ⊆ q.divisorsAntidiagonal:=by
     intro x hx;rw [Finset.mem_singleton.mp hx];exact h1
   rw [← sum_subset hsub]
   · simp only [sum_singleton,dC,h2,↓reduceIte,add_zero,
       show (1:ℕ) ∣ 2 by decide,Nat.totient_one,Nat.cast_one,mul_one]
   · intro x hx hnot
     have hdvd:x.1*x.2=q:=(Nat.mem_divisorsAntidiagonal.mp hx).1
     by_cases hx2:x.2 ∣ 2
     · exfalso
       have hle:x.2 ≤ 2:=Nat.le_of_dvd (by decide) hx2
       have hpos:0 < x.2:=Nat.pos_of_dvd_of_pos hx2 (by decide)
       interval_cases hxv:x.2
       · exact hnot (Finset.mem_singleton.mpr (Prod.ext (by omega) hxv))
       · exact h2 ⟨x.1,by omega⟩
     · simp only [hx2,↓reduceIte,mul_zero]
private lemma fe1Tot {q:ℕ} (hq:0 < q) :
   finiteEuler q 1=(q.totient:ℂ)/(q:ℂ):=by
 have hprod:∏ p ∈ q.primeFactors,(1 - (p:ℂ)^(-(1:ℂ))) =
     ∏ p ∈ q.primeFactors,(((p:ℂ) - 1)/(p:ℂ)):=by
   refine prod_congr rfl fun p hp=>?_
   have hp0:(p:ℂ)≠0:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
   rw [cpow_neg_one];field_simp [hp0]
 rw [finiteEuler,hprod,prod_div_distrib]
 have htotC:(q.totient:ℂ)*(∏ p ∈ q.primeFactors,(p:ℂ)) =
     (q:ℂ)*(∏ p ∈ q.primeFactors,((p:ℂ) - 1)):=by
   have h1:=congrArg (fun n:ℕ=>(n:ℂ)) (Nat.totient_mul_prod_primeFactors q)
   simp only [Nat.cast_mul,Nat.cast_prod] at h1
   rw [h1];congr 1
   refine prod_congr rfl fun p hp=>?_
   rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
 have hqC:(q:ℂ)≠0:=by exact_mod_cast hq.ne'
 have hpC:(∏ p ∈ q.primeFactors,(p:ℂ))≠0 :=
   prod_ne_zero_iff.mpr fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
 exact (div_eq_div_iff hpC hqC).mpr (by linear_combination -htotC)
private lemma Km_D {q:ℕ} (hq:0 < q) (z:ℂ):Km q z=D q z:=by
 have h1:(finiteEuler q 1)⁻¹=(q:ℂ)/(q.totient:ℂ):=by
   rw [fe1Tot hq,inv_div]
 have h2:finiteEuler q (1 - z) =
     ∏ p ∈ q.primeFactors,(1 - (p:ℂ)^(z - 1)):=by
   unfold finiteEuler
   refine prod_congr rfl fun p _=>by rw [show -(1 - z)=z - 1 by ring]
 unfold Km D FP F
 rw [h2,← h1]
 field_simp [finiteEuler_one_ne q]
private lemma SS_ppa (N h:ℕ) :
   let a:=fun d:ℕ =>
     if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors,(1:ℝ)/((p:ℝ) - 2) else 0
   (if Even h then 2*C0*∑ d ∈ (h/2).divisors,a d else 0)*Fr ((h:ℝ)/N) =
     if 0 < h ∧ Even h then SSf h*Fr ((h:ℝ)/N) else 0:=by
 intro a
 by_cases hh0:h=0
 · subst hh0
   simp only [Nat.cast_zero,zero_div,Fr,zero_pow (by decide:2≠0),mul_zero,zero_mul,
     lt_self_iff_false,false_and,↓reduceIte]
 · have hpos:0 < h:=Nat.pos_of_ne_zero hh0
   by_cases he:Even h
   · simp only [he,hpos,and_self,↓reduceIte]
     congr 1;unfold SSf;congr 1
     let S:=h.primeFactors.filter (fun p=>2 < p)
     have hprod:(∏ p ∈ S,((p:ℝ) - 1)/((p:ℝ) - 2)) =
         ∏ p ∈ S,(1+(1:ℝ)/((p:ℝ) - 2)):=by
       refine prod_congr rfl fun p hp=>?_
       have hp2:(2:ℝ) < (p:ℝ):=by exact_mod_cast (mem_filter.mp hp).2
       have hne:(p:ℝ) - 2≠0:=by linarith
       field_simp [hne];ring
     rw [hprod,prod_one_add,show (∑ d ∈ (h/2).divisors,a d) =
         ∑ d ∈ (h/2).divisors.filter (fun d=>Odd d ∧ Squarefree d),
           ∏ p ∈ d.primeFactors,(1:ℝ)/((p:ℝ) - 2) by rw [sum_filter]]
     symm
     refine Finset.sum_bij (fun t _=>∏ p ∈ t,p) ?_ ?_ ?_ ?_
     · intro t ht
       have htS:=mem_powerset.mp ht
       have hpr:∀ p ∈ t,p.Prime:=fun p hp=>Nat.prime_of_mem_primeFactors (mem_filter.mp (htS hp)).1
       have hgt2:∀ p ∈ t,2 < p:=fun p hp=>(mem_filter.mp (htS hp)).2
       have hsq:Squarefree (∏ p ∈ t,p):=by
         rw [Nat.squarefree_iff_prime_squarefree]
         intro p hp hdvd
         obtain ⟨q,hqt,hqp⟩:=hp.prime.exists_mem_finset_dvd (dvd_trans (dvd_mul_left p p) hdvd)
         have hpt:p ∈ t:=((Nat.prime_dvd_prime_iff_eq hp (hpr q hqt)).mp hqp) ▸ hqt
         rw [← mul_prod_erase t (fun x=>x) hpt] at hdvd
         obtain ⟨q',hqt',hqp'⟩:=hp.prime.exists_mem_finset_dvd ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd)
         exact (mem_erase.mp hqt').1 ((Nat.prime_dvd_prime_iff_eq hp (hpr q' (mem_of_mem_erase hqt'))).mp hqp').symm
       have hodd:Odd (∏ p ∈ t,p):=by
         rw [Nat.odd_iff]
         have hnot2:¬ 2 ∣ ∏ p ∈ t,p:=by
           intro h2d
           obtain ⟨q,hqt,h2q⟩:=Nat.prime_two.prime.exists_mem_finset_dvd h2d
           have:=(Nat.prime_dvd_prime_iff_eq Nat.prime_two (hpr q hqt)).mp h2q
           have:=hgt2 q hqt;omega
         omega
       have hdvdh:(∏ p ∈ t,p) ∣ h/2:=by
         have h2h:2*(h/2)=h:=by obtain ⟨k,rfl⟩:=he;omega
         have hd:(∏ p ∈ t,p) ∣ h :=
           (prod_dvd_prod_of_subset t h.primeFactors id fun p hp=>(mem_filter.mp (htS hp)).1).trans
             (Nat.prod_primeFactors_dvd h)
         rw [← h2h] at hd
         exact (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hd
       exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdh,by obtain ⟨k,rfl⟩:=he;omega⟩,hodd,hsq⟩
     · intro t₁ ht₁ t₂ ht₂ heq
       have hp₁:∀ p ∈ t₁,p.Prime:=fun p hp=>Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp ht₁ hp)).1
       have hp₂:∀ p ∈ t₂,p.Prime:=fun p hp=>Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp ht₂ hp)).1
       ext p;constructor <;> intro hp
       · obtain ⟨q,hq,hpq⟩:=(hp₁ p hp).prime.exists_mem_finset_dvd (heq ▸ dvd_prod_of_mem _ hp)
         rwa [(Nat.prime_dvd_prime_iff_eq (hp₁ p hp) (hp₂ q hq)).mp hpq]
       · obtain ⟨q,hq,hpq⟩:=(hp₂ p hp).prime.exists_mem_finset_dvd (heq.symm ▸ dvd_prod_of_mem _ hp)
         rwa [(Nat.prime_dvd_prime_iff_eq (hp₂ p hp) (hp₁ q hq)).mp hpq]
     · intro d hd
       obtain ⟨hddiv,hodd,hsq⟩:=mem_filter.mp hd
       obtain ⟨hddvd,_⟩:=Nat.mem_divisors.mp hddiv
       refine ⟨d.primeFactors,mem_powerset.mpr fun p hp=>?_,Nat.prod_primeFactors_of_squarefree hsq⟩
       have hpp:=Nat.prime_of_mem_primeFactors hp
       have hpd:=Nat.dvd_of_mem_primeFactors hp
       have hp2:p≠2:=by intro h2;subst h2;rw [Nat.odd_iff] at hodd;omega
       exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
         ⟨hpp,hpd.trans (hddvd.trans (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp he))),hh0⟩,
         by have:=hpp.two_le;omega⟩
     · intro t ht
       have hp:∀ p ∈ t,p.Prime:=fun p hp=>Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp ht hp)).1
       have hpf:(∏ p ∈ t,p).primeFactors=t:=by
         ext p;rw [Nat.mem_primeFactors];constructor
         · rintro ⟨hpp,hpd,_⟩
           obtain ⟨q,hqt,hpq⟩:=hpp.prime.exists_mem_finset_dvd hpd
           rwa [(Nat.prime_dvd_prime_iff_eq hpp (hp q hqt)).mp hpq]
         · intro hpt
           exact ⟨hp p hpt,dvd_prod_of_mem _ hpt,prod_ne_zero_iff.mpr fun q hq=>(hp q hq).ne_zero⟩
       rw [hpf]
   · simp only [he,and_false,↓reduceIte,zero_mul]
private lemma cf1 (p:ℕ×ℕ):cf 1 p=1:=by
 unfold cf
 have h1:(Finset.univ.filter (fun χ:DirichletCharacter ℂ 1=>χ.IsPrimitive))={1}:=by
   ext χ;simp only [mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
   have huniq:χ=1:=Subsingleton.elim χ 1
   subst huniq
   have hp:(1:DirichletCharacter ℂ 1).IsPrimitive :=
     Nat.dvd_one.mp (1:DirichletCharacter ℂ 1).conductor_dvd_level
   simp only [hp]
 rw [h1,sum_singleton,star_one]
 have hu (x:ZMod 1):(1:DirichletCharacter ℂ 1) x=1:=by rw [Subsingleton.elim x 1,map_one]
 rw [hu,hu,hu];ring
private lemma cf2 (p:ℕ×ℕ):cf 2 p=0:=by
 unfold cf
 have h2:(Finset.univ.filter (fun χ:DirichletCharacter ℂ 2=>χ.IsPrimitive))=∅:=by
   ext χ;simp only [mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
   intro hp
   have hcard:Fintype.card (DirichletCharacter ℂ 2)=1:=by
     rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
     decide
   have hsub:Subsingleton (DirichletCharacter ℂ 2):=Fintype.card_le_one_iff_subsingleton.mp hcard.le
   have hχ:χ=1:=@Subsingleton.elim _ hsub χ 1
   subst hχ
   have hc:=DirichletCharacter.conductor_one (R:=ℂ) (n:=2)
   have h21:(2:ℕ)=1:=hp.symm.trans hc
   omega
 rw [h2,Finset.sum_empty]
private lemma ln_cf (η:ℝ):Continuous (fun p:ℝ×ℝ=>ln η p.1) :=
 continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
private lemma ln_cs (η:ℝ):Continuous (fun p:ℝ×ℝ=>ln η p.2) :=
 continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
private lemma WF_cont {η:ℝ} (hη:0 < η) :
   Continuous (fun p:ℝ×ℝ=>WF (ln η p.1) (ln η p.2)):=by
 have h1:=ln_cf η
 have h2:=ln_cs η
 have hG1:Continuous (fun p:ℝ×ℝ=>Gamma (ln η p.1+1/2)) :=
   continuous_iff_continuousAt.mpr fun p=>(GouGammaUniform.gamma_continuousAt
     (by simp only [add_re,ln_re,Complex.div_ofNat_re,one_re];linarith)).comp
     (f:=fun p:ℝ×ℝ=>ln η p.1+1/2) (h1.add continuous_const).continuousAt
 have hG2:Continuous (fun p:ℝ×ℝ=>Gamma (ln η p.2+1/2)) :=
   continuous_iff_continuousAt.mpr fun p=>(GouGammaUniform.gamma_continuousAt
     (by simp only [add_re,ln_re,Complex.div_ofNat_re,one_re];linarith)).comp
     (f:=fun p:ℝ×ℝ=>ln η p.2+1/2) (h2.add continuous_const).continuousAt
 have hG3:Continuous (fun p:ℝ×ℝ=>Gamma (ln η p.1+ln η p.2+1)) :=
   continuous_iff_continuousAt.mpr fun p=>(GouGammaUniform.gamma_continuousAt
     (by simp only [add_re,ln_re,one_re];linarith)).comp
     (f:=fun p:ℝ×ℝ=>ln η p.1+ln η p.2+1) ((h1.add h2).add continuous_const).continuousAt
 have hG3ne:∀ p:ℝ×ℝ,Gamma (ln η p.1+ln η p.2+1)≠0:=fun p =>
   Gamma_ne_zero_of_re_pos (by simp only [add_re,ln_re,one_re];linarith)
 have hM:Continuous (fun p:ℝ×ℝ=>mellin wFn (ln η p.1+ln η p.2+1)):=by
   have heq:(fun p:ℝ×ℝ=>mellin wFn (ln η p.1+ln η p.2+1)) =
       fun p:ℝ×ℝ=>GouSelectorTransform.M (ln η p.1+ln η p.2):=by
     funext p;rw [wFn_wt,GouSelectorTransform.M,add_comm 1]
   rw [heq]
   exact continuous_iff_continuousAt.mpr fun p=>(GouSelectorTransform.M_analytic
     (by simp only [add_re,ln_re];linarith)).continuousAt.comp
     (f:=fun p:ℝ×ℝ=>ln η p.1+ln η p.2) (h1.add h2).continuousAt
 exact ((hG1.mul hG2).div hG3 hG3ne).mul hM
private lemma dirSqSum (q:ℕ) {η:ℝ} (hη:0 < η) {z:ℂ} (hz:z.re=1+2*η) :
   Summable (fun n:ℕ=>SqrtDirectExterior.term q z n):=by
 have hlt:-1 - η < -1:=by linarith
 have hg:Summable (fun n:ℕ=>(2/η^2)*((n+2:ℕ):ℝ)^(-1 - η)) :=
   ((summable_nat_add_iff 2).2 (summable_nat_rpow.mpr hlt)).mul_left (2/η^2)
 have hbd (n:ℕ):‖SqrtDirectExterior.term q z (n+2)‖ ≤
     (2/η^2)*((n+2:ℕ):ℝ)^(-1 - η):=by
   have hx:(1:ℝ) ≤ (n+2:ℕ):=by exact_mod_cast (by omega:1 ≤ n+2)
   have hx0:(0:ℝ) < (n+2:ℕ):=by linarith
   unfold SqrtDirectExterior.term
   split_ifs
   · have hnrm:‖((n+2:ℕ):ℂ)^z‖=((n+2:ℕ):ℝ)^(1+2*η):=by
       rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hx0,hz]
     rw [norm_div,norm_pow,norm_real,norm_eq_abs,
       abs_of_nonneg vonMangoldt_nonneg,hnrm]
     have hlog:(Real.log ((n+2:ℕ):ℝ))^2 ≤ 2*((n+2:ℕ):ℝ)^η/η^2:=by
       have hb:=pow_div_factorial_le_exp (η*Real.log ((n+2:ℕ):ℝ))
         (mul_nonneg hη.le (Real.log_nonneg hx)) 2
       rw [Nat.factorial_two,Nat.cast_ofNat,mul_pow] at hb
       rw [rpow_def_of_pos hx0,mul_comm (Real.log _) η,le_div_iff₀ (sq_pos_of_pos hη)]
       linarith
     have hsq:=(pow_le_pow_left₀ (vonMangoldt_nonneg (n:=n+2))
       vonMangoldt_le_log 2).trans hlog
     calc
       _ ≤ (2*((n+2:ℕ):ℝ)^η/η^2)/((n+2:ℕ):ℝ)^(1+2*η):=by gcongr
       _=(2/η^2)*(((n+2:ℕ):ℝ)^η/((n+2:ℕ):ℝ)^(1+2*η)):=by ring
       _=_:=by rw [← rpow_sub hx0,show η - (1+2*η)=-1 - η by ring]
   · rw [norm_zero];positivity
 exact (summable_nat_add_iff 2).1 (Summable.of_norm (Summable.of_nonneg_of_le
   (fun _=>norm_nonneg _) hbd hg))
private lemma PF_meas (q:ℕ) {η:ℝ} (hη:0 < η) :
   Measurable (fun p:ℝ×ℝ=>PF q (ln η p.1+ln η p.2)):=by
 have hsum_cont:Continuous (fun p:ℝ×ℝ=>ln η p.1+ln η p.2) :=
   (ln_cf η).add (ln_cs η)
 have hcont_term (n:ℕ) :
     Continuous (fun p:ℝ×ℝ=>SqrtDirectExterior.term q (ln η p.1+ln η p.2) n):=by
   by_cases hc:n.Coprime q
   · have heq:(fun p:ℝ×ℝ=>SqrtDirectExterior.term q (ln η p.1+ln η p.2) n) =
         fun p=>((vonMangoldt n:ℝ):ℂ)^2 /
           (n:ℂ)^(ln η p.1+ln η p.2) :=
       funext fun _=>by dsimp only [SqrtDirectExterior.term];rw [ite_eq_left hc]
     rw [heq]
     by_cases hn:n=0
     · subst hn;simp only [ArithmeticFunction.map_zero,ofReal_zero,
         zero_pow (by decide:2≠0),zero_div];exact continuous_const
     · have hnC:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
       have hslit:(n:ℂ) ∈ slitPlane:=Or.inl (by
         rw [natCast_re];exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
       exact continuous_const.div (continuous_const.cpow hsum_cont (fun _=>hslit))
         (fun _=>cpow_ne_zero_iff.mpr (Or.inl hnC))
   · have heq:(fun p:ℝ×ℝ=>SqrtDirectExterior.term q (ln η p.1+ln η p.2) n) =
         fun _=>(0:ℂ) :=
       funext fun _=>by dsimp only [SqrtDirectExterior.term];rw [ite_eq_right hc]
     rw [heq];exact continuous_const
 let u:ℕ → ℝ:=fun n=>if n < 2 then 0 else (2/η^2)*(n:ℝ)^(-1 - η)
 have hu_sum:Summable u:=by
   rw [← summable_nat_add_iff 2]
   have hg:Summable (fun n:ℕ=>(2/η^2)*((n+2:ℕ):ℝ)^(-1 - η)) :=
     ((summable_nat_add_iff 2).2 (summable_nat_rpow.mpr (by linarith:-1 - η < -1))).mul_left (2/η^2)
   exact hg.congr fun n=>by dsimp only [u];rw [ite_eq_right (by omega:¬ n+2 < 2)]
 have hbd (n:ℕ) (p:ℝ×ℝ):‖SqrtDirectExterior.term q (ln η p.1+ln η p.2) n‖ ≤ u n:=by
   by_cases hn:n < 2
   · dsimp only [u];rw [ite_eq_left hn]
     have hv0:vonMangoldt n=0:=by
       interval_cases n
       · exact ArithmeticFunction.map_zero
       · exact vonMangoldt_apply_one
     dsimp only [SqrtDirectExterior.term]
     split_ifs <;> simp only [hv0,ofReal_zero,zero_pow (by decide:2≠0),zero_div,norm_zero,le_rfl]
   · dsimp only [u];rw [ite_eq_right hn]
     have hx:(1:ℝ) ≤ (n:ℝ):=by exact_mod_cast (by omega:1 ≤ n)
     have hx0:(0:ℝ) < (n:ℝ):=by linarith
     dsimp only [SqrtDirectExterior.term]
     split_ifs
     · have hz:(ln η p.1+ln η p.2).re=1+2*η:=by simp only [add_re,ln_re];ring
       have hnrm:‖(n:ℂ)^(ln η p.1+ln η p.2)‖=(n:ℝ)^(1+2*η):=by
         rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hx0,hz]
       rw [norm_div,norm_pow,norm_real,norm_eq_abs,
         abs_of_nonneg vonMangoldt_nonneg,hnrm]
       have hlog:(Real.log (n:ℝ))^2 ≤ 2*(n:ℝ)^η/η^2:=by
         have hb:=pow_div_factorial_le_exp (η*Real.log (n:ℝ))
           (mul_nonneg hη.le (Real.log_nonneg hx)) 2
         rw [Nat.factorial_two,Nat.cast_ofNat,mul_pow] at hb
         rw [rpow_def_of_pos hx0,mul_comm (Real.log _) η,le_div_iff₀ (sq_pos_of_pos hη)]
         linarith
       have hsq:=(pow_le_pow_left₀ (vonMangoldt_nonneg (n:=n))
         vonMangoldt_le_log 2).trans hlog
       calc
         _ ≤ (2*(n:ℝ)^η/η^2)/(n:ℝ)^(1+2*η):=by gcongr
         _=(2/η^2)*((n:ℝ)^η/(n:ℝ)^(1+2*η)):=by ring
         _=_:=by rw [← rpow_sub hx0,show η - (1+2*η)=-1 - η by ring]
     · rw [norm_zero];positivity
 have hPFn:(fun p:ℝ×ℝ=>PF q (ln η p.1+ln η p.2)) =
     fun p=>∑' n:ℕ,SqrtDirectExterior.term q (ln η p.1+ln η p.2) n:=rfl
 rw [hPFn]
 exact (continuous_tsum hcont_term hu_sum hbd).measurable
private lemma WF_bd {η:ℝ} (hη:0 < η) (hη1:η ≤ 1/16) :
   ∃ C:ℝ,0 < C ∧ ∀ p:ℝ×ℝ,
     ‖WF (ln η p.1) (ln η p.2)‖ ≤ C*Real.exp (-(|p.1|+|p.2|)):=by
 obtain ⟨J,hJ,hD⟩:=GouExpEnvelope.pair_decay 2 (c:=5/4) (b:=1) (by norm_num)
 let A:=Real.exp 20*(20:ℝ)^(-2 - 2*η)
 have hA:0 < A:=by dsimp only [A];positivity
 refine ⟨16*A*J,by positivity,fun p=>?_⟩
 have h:=AlpogeRouteRatiosSqrtMellinEnvelope (ln η p.1) (ln η p.2)
   (by rw [ln_re];linarith) (by rw [ln_re];linarith)
   (by rw [ln_re];linarith) (by rw [ln_re];linarith)
 change ‖WF (ln η p.1) (ln η p.2)‖ ≤ _ at h
 have hr:-((ln η p.1+ln η p.2).re+1)=-2 - 2*η:=by
   simp only [add_re,ln_re];ring
 rw [hr,add_im,ln_im,ln_im] at h
 have hh (x:ℝ):Real.sqrt (1+|x|^2)*Real.sqrt (1+2*π*|x|) ≤ 4*(1+|x|)^2:=by
   have h1:Real.sqrt (1+|x|^2) ≤ 1+|x|:=by
     rw [sqrt_le_left (by positivity)];nlinarith [abs_nonneg x]
   have h2:Real.sqrt (1+2*π*|x|) ≤ 4*(1+|x|):=by
     rw [sqrt_le_left (by positivity)];nlinarith [pi_lt_four,abs_nonneg x]
   exact (mul_le_mul h1 h2 (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
 have hexp:Real.exp (-(π/2)*(|p.1|+|p.2|) +
     Real.arctan (π/10)*|p.1+p.2|) ≤ Real.exp (-(5/4)*(|p.1|+|p.2|)):=by
   apply Real.exp_le_exp.mpr
   have ha:0 ≤ Real.arctan (π/10):=arctan_nonneg.mpr (by positivity)
   have hθ:=arctan_le_self (show 0 ≤ π/10 by positivity)
   have hd:(5/4:ℝ) ≤ π/2 - Real.arctan (π/10):=by linarith [pi_gt_d2]
   nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le p.1 p.2)),
     mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2))]
 calc
   ‖WF (ln η p.1) (ln η p.2)‖
     ≤ A*(4*(1+|p.1|)^2)*(4*(1+|p.2|)^2)*Real.exp (-(5/4)*(|p.1|+|p.2|)) :=
       h.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hh p.1) hA.le) (hh p.2)
         (by positivity) (by positivity)) hexp (Real.exp_pos _).le (by positivity))
   _=16*A*((1+|p.1|)^2*(1+|p.2|)^2*Real.exp (-(5/4)*(|p.1|+|p.2|))):=by ring
   _ ≤ 16*A*(J*Real.exp (-(|p.1|+|p.2|))) :=
       mul_le_mul_of_nonneg_left (by simpa only [neg_one_mul] using hD p.1 p.2) (by positivity)
   _=16*A*J*Real.exp (-(|p.1|+|p.2|)):=by ring
private lemma dirParI (N q:ℕ) (hN:0 < N) {η:ℝ} (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
       dC q*PF q (ln η p.1+ln η p.2)):=by
 obtain ⟨CW,hCW,hW⟩:=WF_bd hη hη1
 have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
 have hpair:Integrable (fun p:ℝ×ℝ=>Real.exp (-(|p.1|+|p.2|))):=by
   simpa only [neg_one_mul] using GouExpEnvelope.pair_integrable (show (0:ℝ) < 1 by norm_num)
 have hmaj:Integrable (fun p:ℝ×ℝ =>
     ((N:ℝ)^(1+2*η)*CW*2*(2/η^3))*Real.exp (-(|p.1|+|p.2|))) :=
   hpair.const_mul _
 refine hmaj.mono' ?_ (Eventually.of_forall fun p=>?_)
 · have hpow:Continuous (fun p:ℝ×ℝ=>(N:ℂ)^(ln η p.1+ln η p.2)) :=
     continuous_const.cpow ((ln_cf η).add (ln_cs η)) (fun _=>Or.inl hNR)
   exact (((hpow.mul (WF_cont hη)).mul continuous_const).measurable.mul
     (PF_meas q hη)).aestronglyMeasurable
 · have hz:(ln η p.1+ln η p.2).re=1+2*η:=by simp only [add_re,ln_re];ring
   have hNn:‖(N:ℂ)^(ln η p.1+ln η p.2)‖=(N:ℝ)^(1+2*η):=by
     rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hNR,hz]
   have hP:‖PF q (ln η p.1+ln η p.2)‖ ≤ 2/η^3:=SqrtDirectExterior.series_bound hη q hz
   have hD:‖dC q‖ ≤ 2:=SqrtDirectExterior.delta_bound q
   rw [norm_mul,norm_mul,norm_mul,hNn]
   have hWp:=hW p
   calc
     (N:ℝ)^(1+2*η)*‖WF (ln η p.1) (ln η p.2)‖*‖dC q‖ *
         ‖PF q (ln η p.1+ln η p.2)‖
       ≤ (N:ℝ)^(1+2*η)*(CW*Real.exp (-(|p.1|+|p.2|)))*2*(2/η^3):=by gcongr
     _=_:=by ring
private lemma dirPar0I (q:ℕ) {η:ℝ} (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     WF (ln η p.1) (ln η p.2)*dC q*PF q (ln η p.1+ln η p.2)):=by
 refine (dirParI 1 q (by decide) hη hη1).congr (Eventually.of_forall fun p=>?_)
 simp only [Nat.cast_one,one_cpow,one_mul]
private def dFac (q p:ℕ) (z u v:ℂ):ℂ :=
 if p.Prime ∧ ¬ p ∣ q then
   (1 - (p:ℂ)^(-z - u) - (p:ℂ)^(-z - v)+(p:ℂ)^(-z))/(1 - (p:ℂ)^(-z - u - v))
 else 1
private def dDer (q p:ℕ) (z v:ℂ):ℂ :=
 if p.Prime ∧ ¬ p ∣ q then
   (p:ℂ)^(-z)*(Real.log (p:ℝ):ℂ)*(1 - (p:ℂ)^(-v))/(1 - (p:ℂ)^(-z - v))
 else 0
private lemma hdCpowSub (p:ℕ) (hp:0 < p) (a:ℂ) :
   HasDerivAt (fun u:ℂ=>(p:ℂ)^(a - u))
     ((p:ℂ)^a*(-((Real.log (p:ℝ):ℝ):ℂ))) 0:=by
 have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.ne'
 have hlog:Complex.log (p:ℂ)=((Real.log (p:ℝ):ℝ):ℂ):=by
   rw [← ofReal_natCast,ofReal_log (Nat.cast_nonneg p)]
 have h1:HasDerivAt (fun u:ℂ=>a - u) (-1) 0 :=
   (hasDerivAt_id (0:ℂ)).const_sub a
 have h2:=h1.const_cpow (Or.inl hp0)
 simpa only [sub_zero,hlog,mul_neg,mul_one] using h2
private lemma directFactor_sub_one (q p:ℕ) (z u v:ℂ) (hp:p.Prime ∧ ¬ p ∣ q)
   (hd:1 - (p:ℂ)^(-z - u - v)≠0) :
   dFac q p z u v - 1 =
     (p:ℂ)^(-z)*(1 - (p:ℂ)^(-u))*(1 - (p:ℂ)^(-v))/(1 - (p:ℂ)^(-z - u - v)):=by
 have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
 rw [dFac,if_pos hp,div_sub_one hd]
 congr 1
 have h1:(p:ℂ)^(-z - u)=(p:ℂ)^(-z)*(p:ℂ)^(-u):=by
   rw [show -z - u=-z+(-u) by ring,cpow_add _ _ hp0]
 have h2:(p:ℂ)^(-z - v)=(p:ℂ)^(-z)*(p:ℂ)^(-v):=by
   rw [show -z - v=-z+(-v) by ring,cpow_add _ _ hp0]
 have h3:(p:ℂ)^(-z - u - v)=(p:ℂ)^(-z)*(p:ℂ)^(-u)*(p:ℂ)^(-v):=by
   rw [show -z - u - v=-z+(-u)+(-v) by ring,cpow_add _ _ hp0,cpow_add _ _ hp0]
 rw [h1,h2,h3];ring
private lemma n1SubLe (p:ℕ) (hp:2 ≤ p) {r:ℝ} (hr:0 < r) {w:ℂ} (hw:‖w‖ ≤ r) :
   ‖1 - (p:ℂ)^(-w)‖ ≤ 2*(p:ℝ)^r:=by
 have hp1:(1:ℝ) ≤ (p:ℝ):=by exact_mod_cast (by omega:1 ≤ p)
 have hp0:(0:ℝ) < (p:ℝ):=by linarith
 have hwre:=abs_le.mp ((abs_re_le_norm w).trans hw)
 have h1:‖(p:ℂ)^(-w)‖ ≤ (p:ℝ)^r:=by
   rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp0,neg_re]
   exact rpow_le_rpow_of_exponent_le hp1 (by linarith)
 have h2:(1:ℝ) ≤ (p:ℝ)^r:=Real.one_le_rpow hp1 hr.le
 have:=norm_sub_le (1:ℂ) ((p:ℂ)^(-w))
 rw [norm_one] at this;linarith
private lemma n1SubGe (p:ℕ) (hp:2 ≤ p) {w:ℂ} (hw:w.re ≤ -1) :
   1/2 ≤ ‖1 - (p:ℂ)^w‖:=by
 have hp2:(2:ℝ) ≤ (p:ℝ):=by exact_mod_cast hp
 have hp0:(0:ℝ) < (p:ℝ):=by linarith
 have h1:‖(p:ℂ)^w‖ ≤ 1/2:=by
   rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp0]
   calc
     (p:ℝ)^w.re ≤ (p:ℝ)^(-1:ℝ):=rpow_le_rpow_of_exponent_le (by linarith) hw
     _=((p:ℝ))⁻¹:=rpow_neg_one (p:ℝ)
     _ ≤ (2:ℝ)⁻¹:=inv_anti₀ (by norm_num) hp2
     _=1/2:=by norm_num
 have:=norm_sub_norm_le (1:ℂ) ((p:ℂ)^w)
 rw [norm_one] at this;linarith
private lemma dFacSub1 (q p:ℕ) {η:ℝ} (hη:0 < η) {z u v:ℂ}
   (hz:z.re=1+2*η) (hu:‖u‖ ≤ η/4) (hv:‖v‖ ≤ η/4) :
   ‖dFac q p z u v - 1‖ ≤ 8*(p:ℝ)^(-1 - 3*η/2):=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · have hp0:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp.1.pos
   have hu_le:=abs_le.mp ((abs_re_le_norm u).trans hu)
   have hv_le:=abs_le.mp ((abs_re_le_norm v).trans hv)
   have hden:=n1SubGe p hp.1.two_le (w:=-z - u - v)
     (by simp only [sub_re,neg_re,hz];linarith)
   have hdne:1 - (p:ℂ)^(-z - u - v)≠0:=norm_pos_iff.mp (by linarith)
   rw [directFactor_sub_one q p z u v hp hdne,norm_div,norm_mul,norm_mul,
     div_le_iff₀ (by linarith:0 < ‖1 - (p:ℂ)^(-z - u - v)‖)]
   have hnz:‖(p:ℂ)^(-z)‖=(p:ℝ)^(-1 - 2*η):=by
     rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp0,neg_re,hz]
     congr 1;ring
   have hnu:=n1SubLe p hp.1.two_le (by positivity:0 < η/4) hu
   have hnv:=n1SubLe p hp.1.two_le (by positivity:0 < η/4) hv
   have hrpow:(p:ℝ)^(-1 - 2*η)*(p:ℝ)^(η/4)*(p:ℝ)^(η/4) =
       (p:ℝ)^(-1 - 3*η/2):=by
     rw [← rpow_add hp0,← rpow_add hp0];congr 1;ring
   have h4:‖(p:ℂ)^(-z)‖*‖1 - (p:ℂ)^(-u)‖*‖1 - (p:ℂ)^(-v)‖ ≤
       4*(p:ℝ)^(-1 - 3*η/2):=by
     rw [hnz]
     calc
       _ ≤ (p:ℝ)^(-1 - 2*η)*(2*(p:ℝ)^(η/4))*(2*(p:ℝ)^(η/4)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hnu (by positivity)) hnv (norm_nonneg _) (by positivity)
       _=4*(p:ℝ)^(-1 - 3*η/2):=by rw [← hrpow];ring
   have hp_nn:0 ≤ (p:ℝ)^(-1 - 3*η/2):=by positivity
   nlinarith
 · rw [dFac,if_neg hp,sub_self,norm_zero];positivity
private lemma dHasProd (q:ℕ) [NeZero q] {η:ℝ} (hη:0 < η)
   (s t u v:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η)
   (hu:‖u‖ < η/4) (hv:‖v‖ < η/4) :
   HasProd (fun p:ℕ=>dFac q p (s+t) u v)
     (Z q ((s+u)+(t+v))*B q (s+u) (t+v) s t):=by
 have hu_le:=abs_lt.mp ((abs_re_le_norm u).trans_lt hu)
 have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hv)
 have hz:1 < (s+t).re:=by simp only [add_re,hs,ht];linarith
 have hzu:1 < (s+u+t).re:=by simp only [add_re,hs,ht];linarith
 have hzv:1 < (t+v+s).re:=by simp only [add_re,hs,ht];linarith
 have hzuv:1 < (s+u+(t+v)).re:=by simp only [add_re,hs,ht];linarith
 have hZne {w:ℂ} (hw:1 < w.re):Z q w≠0 :=
   mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hw.le)
     (finiteEuler_ne (by linarith))
 have hZuv:=(euler_product q (NeZero.ne q) hzuv).inv₀ (inv_ne_zero (hZne hzuv))
 rw [inv_inv] at hZuv
 have hZz:=(euler_product q (NeZero.ne q) hz).inv₀ (inv_ne_zero (hZne hz))
 rw [inv_inv] at hZz
 have hA:Multipliable (fun p:ℕ=>GouEulerStrip.factor q p (s+u) (t+v) s t):=by
   have hn:Summable (fun p:ℕ=>‖GouEulerStrip.factor q p (s+u) (t+v) s t - 1‖) :=
     ((summable_nat_rpow.mpr (by norm_num:(-3/2:ℝ) < -1)).mul_left 64).of_nonneg_of_le
       (fun _=>norm_nonneg _) (fun p=>GouEulerStrip.factor_bound q p (s+u) (t+v) s t
         (by linarith) (by linarith) (by linarith))
   simpa only [add_sub_cancel] using Complex.multipliable_one_add_of_summable hn.of_norm
 have hprod:=(((hZuv.mul hZz).mul (euler_product q (NeZero.ne q) hzu)).mul
   (euler_product q (NeZero.ne q) hzv)).mul hA.hasProd
 have hinv_eq {w:ℂ} (hw:1 < w.re) :
     GouReciprocalKernel.invZetaQ q w=(Z q w)⁻¹:=by
   have hne:w≠1:=fun h=>by rw [h,one_re] at hw;linarith
   simp only [GouReciprocalKernel.invZetaQ,GouReciprocalKernel.invZeta,hne,↓reduceIte,
     Z,div_eq_mul_inv,mul_inv_rev,mul_comm]
 have hval:Z q (s+u+(t+v))*Z q (s+t) *
     (Z q (s+u+t))⁻¹*(Z q (t+v+s))⁻¹ *
     (∏' p:ℕ,GouEulerStrip.factor q p (s+u) (t+v) s t) =
     Z q (s+u+(t+v))*B q (s+u) (t+v) s t:=by
   unfold B GouEulerStrip.A
   rw [hinv_eq hzu,hinv_eq hzv];ring
 rw [hval] at hprod
 refine hprod.congr_fun fun p=>?_
 unfold dFac eulerFactor GouEulerStrip.factor
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [if_pos hp,if_pos hp,if_pos hp,if_pos hp,if_pos hp,if_pos hp]
   have h1:-(s+u+(t+v))=-(s+t) - u - v:=by ring
   have h2:-(s+u+t)=-(s+t) - u:=by ring
   have h3:-(t+v+s)=-(s+t) - v:=by ring
   have h4:-(s+u) - t=-(s+t) - u:=by ring
   have h5:-(t+v) - s=-(s+t) - v:=by ring
   have h6:-s - t=-(s+t):=by ring
   rw [h1,h2,h3,h4,h5,h6]
   have hd_z:=small_pow_ne_one p hp.1.two_le (-(s+t)) (by rw [neg_re];linarith)
   have hd_u:=small_pow_ne_one p hp.1.two_le (-(s+t) - u) (by rw [← h2,neg_re];linarith)
   have hd_v:=small_pow_ne_one p hp.1.two_le (-(s+t) - v) (by rw [← h3,neg_re];linarith)
   field_simp [hd_z,hd_u,hd_v]
 · rw [if_neg hp,if_neg hp,if_neg hp,if_neg hp,if_neg hp,if_neg hp]
   simp only [inv_one,mul_one]
private lemma dFacDiff (q p:ℕ) {η:ℝ} (hη:0 < η) {z v:ℂ}
   (hz:z.re=1+2*η) (hv:‖v‖ < η/4) :
   DifferentiableOn ℂ (fun u:ℂ=>dFac q p z u v) (ball 0 (η/4)):=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · have heq:(fun u:ℂ=>dFac q p z u v)=fun u =>
       (1 - (p:ℂ)^(-z - u) - (p:ℂ)^(-z - v)+(p:ℂ)^(-z))/(1 - (p:ℂ)^(-z - u - v)):=by
     funext u;exact if_pos hp
   rw [heq]
   have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
   have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hv)
   have h1:DifferentiableOn ℂ (fun u:ℂ=>(p:ℂ)^(-z - u)) (ball 0 (η/4)) :=
     ((differentiableOn_const (-z)).sub differentiableOn_id).const_cpow (Or.inl hp0)
   have h2:DifferentiableOn ℂ (fun u:ℂ=>(p:ℂ)^(-z - u - v)) (ball 0 (η/4)) :=
     (((differentiableOn_const (-z)).sub differentiableOn_id).sub_const v).const_cpow (Or.inl hp0)
   refine ((((differentiableOn_const (1:ℂ)).sub h1).sub_const _).add_const _).div
     ((differentiableOn_const (1:ℂ)).sub h2) fun u hu=>?_
   have hun:‖u‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hu
   have hu_le:=abs_lt.mp ((abs_re_le_norm u).trans_lt hun)
   exact small_pow_ne_one p hp.1.two_le (-z - u - v)
     (by simp only [sub_re,neg_re,hz];linarith)
 · rw [show (fun u:ℂ=>dFac q p z u v)=fun _=>(1:ℂ) by funext u;exact if_neg hp]
   exact differentiableOn_const 1
private lemma dFacDeriv (q p:ℕ) {η:ℝ} (hη:0 < η) {z v:ℂ}
   (hz:z.re=1+2*η) (hv:‖v‖ < η/4) :
   HasDerivAt (fun u:ℂ=>dFac q p z u v) (dDer q p z v) 0:=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [show (fun u:ℂ=>dFac q p z u v)=fun u =>
       (1 - (p:ℂ)^(-z - u) - (p:ℂ)^(-z - v)+(p:ℂ)^(-z)) /
         (1 - (p:ℂ)^((-z - v) - u)) by
     funext u;rw [dFac,if_pos hp,show (-z - v) - u=-z - u - v by ring],
     dDer,if_pos hp]
   have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
   have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hv)
   have hdne:1 - (p:ℂ)^(-z - v)≠0 :=
     small_pow_ne_one p hp.1.two_le (-z - v)
       (by simp only [sub_re,neg_re,hz];linarith)
   have hc1:=hdCpowSub p hp.1.pos (-z)
   have hc2:=hdCpowSub p hp.1.pos (-z - v)
   have hnum:HasDerivAt
       (fun u:ℂ=>1 - (p:ℂ)^(-z - u) - (p:ℂ)^(-z - v)+(p:ℂ)^(-z))
       (-((p:ℂ)^(-z)*(-((Real.log (p:ℝ):ℝ):ℂ)))) 0 :=
     (((hc1.const_sub (1:ℂ)).sub_const ((p:ℂ)^(-z - v))).add_const ((p:ℂ)^(-z)))
   have hden:HasDerivAt (fun u:ℂ=>1 - (p:ℂ)^((-z - v) - u))
       (-((p:ℂ)^(-z - v)*(-((Real.log (p:ℝ):ℝ):ℂ)))) 0 :=
     hc2.const_sub (1:ℂ)
   have hq:=hnum.div hden (by simpa only [sub_zero] using hdne)
   convert hq using 1
   simp only [sub_zero]
   have hzv_eq:(p:ℂ)^(-z - v)=(p:ℂ)^(-z)*(p:ℂ)^(-v):=by
     rw [show -z - v=-z+(-v) by ring,cpow_add _ _ hp0]
   set a:=(p:ℂ)^(-z)
   set b:=(p:ℂ)^(-v)
   set L:=((Real.log (p:ℝ):ℝ):ℂ)
   rw [hzv_eq] at hdne ⊢
   field_simp [hdne];ring
 · rw [show (fun u:ℂ=>dFac q p z u v)=fun _=>(1:ℂ) by funext u;exact if_neg hp,
     dDer,if_neg hp]
   exact hasDerivAt_const 0 1
private lemma dFac0 (q p:ℕ) {η:ℝ} (hη:0 < η) {z v:ℂ}
   (hz:z.re=1+2*η) (hv:‖v‖ < η/4) :
   dFac q p z 0 v=1:=by
 unfold dFac
 split_ifs with hp
 · simp only [sub_zero]
   have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hv)
   have hd:=small_pow_ne_one p hp.1.two_le (-z - v)
     (by simp only [sub_re,neg_re,hz];linarith)
   field_simp [hd];ring
 · rfl
set_option maxHeartbeats 800000 in
private lemma dDerivU (q:ℕ) [NeZero q] {η:ℝ} (hη:0 < η)
   (s t v:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) (hv:‖v‖ < η/4) :
   deriv (fun u:ℂ=>Z q ((s+u)+(t+v)) *
       B q (s+u) (t+v) s t) 0 =
     ∑' p:ℕ,dDer q p (s+t) v:=by
 have hz:(s+t).re=1+2*η:=by simp only [add_re,hs,ht];ring
 let U:=ball (0:ℂ) (η/4)
 have hU:IsOpen U:=isOpen_ball
 have h0U:(0:ℂ) ∈ U:=mem_ball_self (by positivity)
 have hsum_bd:Summable (fun p:ℕ=>8*(p:ℝ)^(-1 - 3*η/2)) :=
   (summable_nat_rpow.mpr (by linarith:-1 - 3*η/2 < -1)).mul_left 8
 have hprod_unif:HasProdLocallyUniformlyOn (fun p u=>dFac q p (s+t) u v)
     (fun u=>∏' p:ℕ,dFac q p (s+t) u v) U:=by
   apply hasProdLocallyUniformlyOn_of_forall_compact hU
   intro K hKU hK
   have hh:=hsum_bd.hasProdUniformlyOn_nat_one_add
     (f:=fun p u=>dFac q p (s+t) u v - 1) hK
     (Eventually.of_forall fun p u hu =>
       dFacSub1 q p hη hz
         ((by simpa only [U,mem_ball,dist_zero_right] using hKU hu:‖u‖ < η/4).le) hv.le)
     (fun p=>((dFacDiff q p hη hz hv).continuousOn.mono hKU).sub continuousOn_const)
   simpa only [add_sub_cancel] using hh
 have hval0:(∏' p:ℕ,dFac q p (s+t) 0 v)=1:=by
   simp only [dFac0 q _ hη hz hv,tprod_one]
 have htd:=Complex.logDeriv_tendsto hU h0U
   (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod_unif)
   (Eventually.of_forall fun S =>
     DifferentiableOn.fun_finsetProd fun p _=>dFacDiff q p hη hz hv)
   (by rw [hval0];exact one_ne_zero)
 have hld_fin (S:Finset ℕ) :
     logDeriv (fun u=>∏ p ∈ S,dFac q p (s+t) u v) 0 =
       ∑ p ∈ S,dDer q p (s+t) v:=by
   have hdiff:∀ p ∈ S,DifferentiableAt ℂ (fun u=>dFac q p (s+t) u v) 0 :=
     fun p _=>(dFacDeriv q p hη hz hv).differentiableAt
   have hne:∀ p ∈ S,dFac q p (s+t) 0 v≠0:=fun p _=>by
     rw [dFac0 q p hη hz hv];exact one_ne_zero
   have hpf:(fun u=>∏ p ∈ S,dFac q p (s+t) u v) =
       ∏ p ∈ S,(fun u=>dFac q p (s+t) u v) :=
     funext fun u=>(Finset.prod_apply u S (fun p u=>dFac q p (s+t) u v)).symm
   rw [hpf,logDeriv_prod (s:=S) (f:=fun p u=>dFac q p (s+t) u v) hne hdiff]
   refine sum_congr rfl fun p _=>?_
   rw [logDeriv_apply,dFac0 q p hη hz hv,div_one,
     (dFacDeriv q p hη hz hv).deriv]
 have hhasSum:HasSum (fun p:ℕ=>dDer q p (s+t) v)
     (deriv (fun u=>∏' p:ℕ,dFac q p (s+t) u v) 0):=by
   rw [HasSum]
   have hld0:logDeriv (fun u=>∏' p:ℕ,dFac q p (s+t) u v) 0 =
       deriv (fun u=>∏' p:ℕ,dFac q p (s+t) u v) 0:=by
     rw [logDeriv_apply,hval0,div_one]
   rw [← hld0]
   exact htd.congr hld_fin
 have heq_ev:(fun u=>Z q ((s+u)+(t+v)) *
       B q (s+u) (t+v) s t) =ᶠ[𝓝 0]
     (fun u=>∏' p:ℕ,dFac q p (s+t) u v):=by
   filter_upwards [hU.mem_nhds h0U] with u hu
   exact (dHasProd q hη s t u v hs ht
     (by simpa only [U,mem_ball,dist_zero_right] using hu) hv).tprod_eq.symm
 rw [heq_ev.deriv_eq,hhasSum.tsum_eq]
private lemma dDerDiff (q p:ℕ) {η:ℝ} (hη:0 < η) {z:ℂ} (hz:z.re=1+2*η) :
   DifferentiableOn ℂ (fun v:ℂ=>dDer q p z v) (ball 0 (η/4)):=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [show (fun v:ℂ=>dDer q p z v)=fun v =>
       (p:ℂ)^(-z)*(Real.log (p:ℝ):ℂ)*(1 - (p:ℂ)^(-v))/(1 - (p:ℂ)^(-z - v)) by
     funext v;exact if_pos hp]
   have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
   have hpow1:DifferentiableOn ℂ (fun v:ℂ=>(p:ℂ)^(-v)) (ball 0 (η/4)) :=
     differentiableOn_id.neg.const_cpow (Or.inl hp0)
   have hpow2:DifferentiableOn ℂ (fun v:ℂ=>(p:ℂ)^(-z - v)) (ball 0 (η/4)) :=
     ((differentiableOn_const (-z)).sub differentiableOn_id).const_cpow (Or.inl hp0)
   refine ((differentiableOn_const _).mul ((differentiableOn_const (1:ℂ)).sub hpow1)).div
     ((differentiableOn_const (1:ℂ)).sub hpow2) fun v hv=>?_
   have hvn:‖v‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hv
   have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hvn)
   exact small_pow_ne_one p hp.1.two_le (-z - v)
     (by simp only [sub_re,neg_re,hz];linarith)
 · rw [show (fun v:ℂ=>dDer q p z v)=fun _=>(0:ℂ) by funext v;exact if_neg hp]
   exact differentiableOn_const 0
private lemma dDerBd (q p:ℕ) {η:ℝ} (hη:0 < η) {z v:ℂ}
   (hz:z.re=1+2*η) (hv:v ∈ ball (0:ℂ) (η/4)) :
   ‖dDer q p z v‖ ≤ (8/η)*(p:ℝ)^(-1 - 5*η/4):=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [dDer,if_pos hp]
   have hp0:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp.1.pos
   have hp1:(1:ℝ) ≤ (p:ℝ):=by exact_mod_cast hp.1.one_le
   have hvn:‖v‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hv
   have hv_le:=abs_lt.mp ((abs_re_le_norm v).trans_lt hvn)
   have hden:=n1SubGe p hp.1.two_le (w:=-z - v)
     (by simp only [sub_re,neg_re,hz];linarith)
   have hnz:‖(p:ℂ)^(-z)‖=(p:ℝ)^(-1 - 2*η):=by
     rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp0,neg_re,hz]
     congr 1;ring
   have hnv:=n1SubLe p hp.1.two_le (by positivity:0 < η/4) hvn.le
   have hlog:=Real.log_le_rpow_div hp0.le (by positivity:0 < η/2)
   have hlogC:‖((Real.log (p:ℝ):ℝ):ℂ)‖=Real.log (p:ℝ):=by
     rw [norm_real,norm_eq_abs,abs_of_nonneg (Real.log_nonneg hp1)]
   rw [norm_div,norm_mul,norm_mul,hnz,hlogC,div_le_iff₀ (by linarith)]
   have hrpow:(p:ℝ)^(-1 - 2*η)*(p:ℝ)^(η/2)*(p:ℝ)^(η/4) =
       (p:ℝ)^(-1 - 5*η/4):=by
     rw [← rpow_add hp0,← rpow_add hp0];congr 1;ring
   have h4:(p:ℝ)^(-1 - 2*η)*Real.log (p:ℝ)*‖1 - (p:ℂ)^(-v)‖ ≤
       (4/η)*(p:ℝ)^(-1 - 5*η/4):=by
     calc
       _ ≤ (p:ℝ)^(-1 - 2*η)*((p:ℝ)^(η/2)/(η/2))*(2*(p:ℝ)^(η/4)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hnv (norm_nonneg _) (by positivity)
       _=(4/η)*((p:ℝ)^(-1 - 2*η)*(p:ℝ)^(η/2)*(p:ℝ)^(η/4)):=by
         field_simp [hη.ne'];ring
       _=(4/η)*(p:ℝ)^(-1 - 5*η/4):=by rw [hrpow]
   have hp_nn:0 ≤ (8/η)*(p:ℝ)^(-1 - 5*η/4):=by positivity
   calc
     (p:ℝ)^(-1 - 2*η)*Real.log (p:ℝ)*‖1 - (p:ℂ)^(-v)‖
       ≤ (4/η)*(p:ℝ)^(-1 - 5*η/4):=h4
     _=(8/η)*(p:ℝ)^(-1 - 5*η/4)*(1/2):=by ring
     _ ≤ (8/η)*(p:ℝ)^(-1 - 5*η/4)*‖1 - (p:ℂ)^(-z - v)‖ :=
         mul_le_mul_of_nonneg_left hden hp_nn
 · rw [dDer,if_neg hp,norm_zero];positivity
private lemma dDerDeriv (q p:ℕ) {η:ℝ} (hη:0 < η) {z:ℂ}
   (hz:z.re=1+2*η) :
   HasDerivAt (fun v:ℂ=>dDer q p z v)
     (if p.Prime ∧ ¬ p ∣ q then
       (p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ)^2/(1 - (p:ℂ)^(-z))
     else 0) 0:=by
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [show (fun v:ℂ=>dDer q p z v)=fun v =>
       (p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ)*(1 - (p:ℂ)^((0:ℂ) - v)) /
         (1 - (p:ℂ)^(-z - v)) by
     funext v;rw [dDer,if_pos hp,zero_sub],if_pos hp]
   have hdne:1 - (p:ℂ)^(-z)≠0 :=
     small_pow_ne_one p hp.1.two_le (-z) (by rw [neg_re,hz];linarith)
   have hc1:=hdCpowSub p hp.1.pos (0:ℂ)
   have hc2:=hdCpowSub p hp.1.pos (-z)
   have hnum:HasDerivAt
       (fun v:ℂ=>(p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ)*(1 - (p:ℂ)^((0:ℂ) - v)))
       ((p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ) *
         (-((p:ℂ)^(0:ℂ)*(-((Real.log (p:ℝ):ℝ):ℂ))))) 0 :=
     (hc1.const_sub (1:ℂ)).const_mul ((p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ))
   have hden:HasDerivAt (fun v:ℂ=>1 - (p:ℂ)^(-z - v))
       (-((p:ℂ)^(-z)*(-((Real.log (p:ℝ):ℝ):ℂ)))) 0 :=
     hc2.const_sub (1:ℂ)
   have hq:=hnum.div hden (by simpa only [sub_zero] using hdne)
   convert hq using 1
   simp only [sub_zero,cpow_zero,sub_self,mul_zero,zero_mul]
   set a:=(p:ℂ)^(-z)
   set L:=((Real.log (p:ℝ):ℝ):ℂ)
   field_simp [hdne]
 · rw [show (fun v:ℂ=>dDer q p z v)=fun _=>(0:ℂ) by funext v;exact if_neg hp,
     if_neg hp]
   exact hasDerivAt_const 0 0
private lemma pSer_PF (q:ℕ) {η:ℝ} (hη:0 < η) {z:ℂ} (hz:z.re=1+2*η) :
   (∑' p:ℕ,if p.Prime ∧ ¬ p ∣ q then
       (p:ℂ)^(-z)*((Real.log (p:ℝ):ℝ):ℂ)^2/(1 - (p:ℂ)^(-z)) else 0) =
     PF q z:=by
 let term:ℕ → ℂ:=SqrtDirectExterior.term q z
 have hsum_term:Summable term:=dirSqSum q hη hz
 let S:Set (ℕ×ℕ):={pk:ℕ×ℕ | pk.1.Prime}
 let φ:S → ℕ:=fun pk=>pk.1.1^(pk.1.2+1)
 have hφ_inj:Function.Injective φ:=by
   rintro ⟨⟨p₁,k₁⟩,h₁⟩ ⟨⟨p₂,k₂⟩,h₂⟩ heq
   dsimp only [φ] at heq
   have hp12:p₁=p₂:=(Nat.prime_dvd_prime_iff_eq h₁ h₂).mp
     (h₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (Nat.succ_ne_zero k₁)))
   subst hp12
   have hk12:k₁=k₂:=Nat.succ.inj (Nat.pow_right_injective h₁.two_le heq)
   subst hk12;rfl
 let f:ℕ×ℕ → ℂ:=fun pk=>if pk.1.Prime then term (pk.1^(pk.2+1)) else 0
 have hsum_sub:Summable (fun pk:S=>term (φ pk)):=hsum_term.comp_injective hφ_inj
 have hsum_f:Summable f:=by
   have h1:=(summable_subtype_iff_indicator (s:=S) (f:=fun pk:ℕ×ℕ=>term (pk.1^(pk.2+1)))).mp hsum_sub
   refine h1.congr fun pk=>?_
   simp only [indicator,S,mem_setOf_eq,f]
 have htsum_eq:∑' pk:ℕ×ℕ,f pk=∑' n:ℕ,term n:=by
   have h1:(∑' pk:ℕ×ℕ,f pk)=∑' pk:S,term (φ pk):=by
     have hf_ind:f=S.indicator (fun pk:ℕ×ℕ=>term (pk.1^(pk.2+1))):=by
       funext pk;simp only [indicator,S,mem_setOf_eq,f]
     rw [hf_ind]
     exact ((hasSum_subtype_iff_indicator (s:=S)
       (f:=fun pk:ℕ×ℕ=>term (pk.1^(pk.2+1)))).mp hsum_sub.hasSum).tsum_eq
   rw [h1]
   refine (tsum_eq_tsum_of_ne_zero_bij (i:=fun x:Function.support (fun pk:S=>term (φ pk))=>φ x.1)
     (f:=term) (g:=fun pk:S=>term (φ pk))
     (fun a b h=>Subtype.ext (hφ_inj h)) ?_ (fun _=>rfl)).symm
   intro n hn
   simp only [Function.mem_support,term,SqrtDirectExterior.term,ne_eq] at hn
   have hv:vonMangoldt n≠0:=by
     intro h0;apply hn
     split_ifs <;> simp only [h0,ofReal_zero,zero_pow (by decide:2≠0),zero_div]
   have hpp:IsPrimePow n:=by
     by_contra hnp;exact hv (by rw [vonMangoldt_apply,ite_eq_right hnp])
   rw [isPrimePow_nat_iff] at hpp
   obtain ⟨p,k,hp,hk,rfl⟩:=hpp
   have hmem:(⟨(p,k - 1),hp⟩:S) ∈ Function.support (fun pk:S=>term (φ pk)):=by
     simp only [Function.mem_support,φ,Nat.sub_add_cancel hk];exact hn
   exact ⟨⟨⟨(p,k - 1),hp⟩,hmem⟩,by dsimp only [φ];rw [Nat.sub_add_cancel hk]⟩
 rw [PF,show (fun n:ℕ=>if n.Coprime q then
     ((vonMangoldt n:ℝ):ℂ)^2/(n:ℂ)^z else 0)=term from rfl,
   ← htsum_eq,hsum_f.tsum_prod]
 refine tsum_congr fun p=>?_
 by_cases hp:p.Prime ∧ ¬ p ∣ q
 · rw [if_pos hp]
   have hpR:(0:ℝ) < (p:ℝ):=by exact_mod_cast hp.1.pos
   have hp2:(2:ℝ) ≤ (p:ℝ):=by exact_mod_cast hp.1.two_le
   have hnorm:‖(p:ℂ)^(-z)‖ < 1:=by
     rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hpR,neg_re,hz]
     calc
       (p:ℝ)^(-(1+2*η)) ≤ (p:ℝ)^(-1:ℝ) :=
         rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
       _=((p:ℝ))⁻¹:=rpow_neg_one (p:ℝ)
       _ < 1:=inv_lt_one_of_one_lt₀ (by linarith)
   have hterm_eq (k:ℕ):f (p,k) =
       (((Real.log (p:ℝ):ℝ):ℂ)^2*(p:ℂ)^(-z))*((p:ℂ)^(-z))^k:=by
     have hcop:(p^(k+1)).Coprime q:=(hp.1.coprime_iff_not_dvd.mpr hp.2).pow_left (k+1)
     dsimp only [f,term,SqrtDirectExterior.term]
     rw [if_pos hp.1,if_pos hcop,vonMangoldt_apply_pow (Nat.succ_ne_zero k),
       vonMangoldt_apply_prime hp.1]
     have hpow:(((p^(k+1):ℕ):ℂ)^z)⁻¹=((p:ℂ)^(-z))^(k+1):=by
       have hne1:((p^(k+1):ℕ):ℂ)≠0:=by exact_mod_cast pow_ne_zero _ hp.1.ne_zero
       have hne2:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
       rw [← cpow_neg,cpow_def_of_ne_zero hne1,cpow_def_of_ne_zero hne2,
         ← Complex.exp_nat_mul]
       congr 1
       have hlog1:Complex.log ((p^(k+1):ℕ):ℂ)=((Real.log ((p:ℝ)^(k+1)):ℝ):ℂ):=by
         rw [← ofReal_natCast,Nat.cast_pow,ofReal_log (pow_nonneg hpR.le _)]
       have hlog2:Complex.log (p:ℂ)=((Real.log (p:ℝ):ℝ):ℂ):=by
         rw [← ofReal_natCast,ofReal_log hpR.le]
       rw [hlog1,hlog2,Real.log_pow]
       push_cast;ring
     rw [div_eq_mul_inv,hpow,pow_succ'];ring
   simp_rw [hterm_eq]
   rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hnorm]
   ring
 · rw [if_neg hp]
   symm
   have hzero:(fun k:ℕ=>f (p,k))=fun _=>(0:ℂ):=by
     funext k;dsimp only [f,term,SqrtDirectExterior.term]
     by_cases hpr:p.Prime
     · rw [if_pos hpr,if_neg]
       intro hc
       have hnd:p ∣ q:=by tauto
       have hpc:=(Nat.coprime_pow_left_iff (Nat.succ_pos k) p q).mp hc
       exact hpr.ne_one (Nat.eq_one_of_dvd_one (hpc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hnd))
     · exact if_neg hpr
   rw [hzero,tsum_zero]
private lemma dMixDeriv (q:ℕ) [NeZero q] {η:ℝ} (hη:0 < η)
   (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
   HasDerivAt (fun v:ℂ=>deriv (fun u:ℂ =>
       Z q ((s+u)+(t+v))*B q (s+u) (t+v) s t) 0)
     (PF q (s+t)) 0:=by
 have hz:(s+t).re=1+2*η:=by simp only [add_re,hs,ht];ring
 let U:=ball (0:ℂ) (η/4)
 have hU:IsOpen U:=isOpen_ball
 have h0U:(0:ℂ) ∈ U:=mem_ball_self (by positivity)
 have hu:Summable (fun p:ℕ=>(8/η)*(p:ℝ)^(-1 - 5*η/4)) :=
   (summable_nat_rpow.mpr (by linarith:-1 - 5*η/4 < -1)).mul_left (8/η)
 have hdiff:=Complex.differentiableOn_tsum_of_summable_norm hu
   (fun p=>dDerDiff q p hη hz) hU (fun p v hv=>dDerBd q p hη hz hv)
 have hsum:=Complex.hasSum_deriv_of_summable_norm hu
   (fun p=>dDerDiff q p hη hz) hU (fun p v hv=>dDerBd q p hη hz hv) h0U
 have hhd:HasDerivAt (fun v:ℂ=>∑' p:ℕ,dDer q p (s+t) v) (PF q (s+t)) 0:=by
   rw [← pSer_PF q hη hz]
   have hdeq:(∑' p:ℕ,deriv (fun v:ℂ=>dDer q p (s+t) v) 0) =
       ∑' p:ℕ,if p.Prime ∧ ¬ p ∣ q then
         (p:ℂ)^(-(s+t))*((Real.log (p:ℝ):ℝ):ℂ)^2/(1 - (p:ℂ)^(-(s+t))) else 0 :=
     tsum_congr fun p=>(dDerDeriv q p hη hz).deriv
   rw [← hdeq,hsum.tsum_eq]
   exact (hdiff.differentiableAt (hU.mem_nhds h0U)).hasDerivAt
 refine hhd.congr_of_eventuallyEq ?_
 filter_upwards [hU.mem_nhds h0U] with v hv
 exact dDerivU q hη s t v hs ht (by simpa only [U,mem_ball,dist_zero_right] using hv)
set_option maxHeartbeats 800000 in
private lemma FB_mix (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:3 ≤ q)
   {η:ℝ} (hη:0 < η) (hη1:η ≤ 1/16) (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
   deriv (fun v:ℂ=>deriv (fun u:ℂ=>FB q s t u v) 0) 0 =
     WF s t*(prs q s t - dC q*PF q (s+t) -
       signedH q s t*kernel q s t):=by
 have hinvq_eq (w:ℂ):(if w=1 then (0:ℂ) else (Z q w)⁻¹) =
     GouReciprocalKernel.invZetaQ q w:=by
   by_cases hw:w=1
   · simp only [GouReciprocalKernel.invZetaQ,GouReciprocalKernel.invZeta,hw,↓reduceIte,zero_div]
   · simp only [GouReciprocalKernel.invZetaQ,GouReciprocalKernel.invZeta,hw,↓reduceIte,
       Z,div_eq_mul_inv,mul_inv_rev,mul_comm]
 have hpairs_eq:prs q s t=GouLogDerivative.logRatioSum q s t:=by
   unfold prs GouLogDerivative.logRatioSum GouParityRecovery.prim
   exact sum_congr rfl fun χ _=>by rw [MulChar.star_eq_inv]
 have hq1:1 < q:=by omega
 have hcomb:=(((GouLogDerivative.parity_mixed_hasDerivAt q hq1 s t).sub
   ((dMixDeriv q hη s t hs ht).const_mul (dC q))).sub
   (GouReflectedKernel.reflected_mixed_hasDerivAt q hη hη1 s t hs ht)).const_mul (WF s t)
 rw [← hpairs_eq] at hcomb
 have hev:(fun v:ℂ=>deriv (fun u:ℂ=>FB q s t u v) 0) =ᶠ[𝓝 0]
     (fun v:ℂ=>WF s t*(deriv (fun u:ℂ=>GouParityRecovery.parityRatio q (s+u) (t+v) s t) 0 -
       dC q*deriv (fun u:ℂ=>Z q ((s+u)+(t+v)) *
         B q (s+u) (t+v) s t) 0 -
       deriv (fun u:ℂ=>GouResidualIdentification.reflectedPiece q (s+u) (t+v) s t) 0)):=by
   filter_upwards [ball_mem_nhds (0:ℂ) (show 0 < η/4 by positivity)] with v hv
   have hvn:‖v‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hv
   have hF_eq:(fun u:ℂ=>FB q s t u v)=fun u:ℂ =>
       WF s t*(GouParityRecovery.parityRatio q (s+u) (t+v) s t -
         dC q*(Z q ((s+u)+(t+v)) *
           B q (s+u) (t+v) s t) -
         GouResidualIdentification.reflectedPiece q (s+u) (t+v) s t):=by
     funext u
     unfold FB GouResidualIdentification.reflectedPiece
     dsimp only
     have hsr:(∑ χ ∈ GouParityRecovery.prim q,χ (-1:ZMod q) *
         (χ.LFunction (s+u)*(star χ).LFunction (t+v)/(χ.LFunction s*(star χ).LFunction t))) =
         GouParityRecovery.parityRatio q (s+u) (t+v) s t:=by
       unfold GouParityRecovery.parityRatio
       exact sum_congr rfl fun χ _=>by rw [MulChar.star_eq_inv]
     have hB1:Z q (s+t)*(if s+u+t=1 then 0 else (Z q (s+u+t))⁻¹) *
         (if t+v+s=1 then 0 else (Z q (t+v+s))⁻¹)*GouEulerStrip.A q (s+u) (t+v) s t =
         B q (s+u) (t+v) s t:=by
       unfold B;rw [hinvq_eq,hinvq_eq]
     have hB2:Z q (s+t)*(if 1 - (t+v)+t=1 then 0 else (Z q (1 - (t+v)+t))⁻¹) *
         (if 1 - (s+u)+s=1 then 0 else (Z q (1 - (s+u)+s))⁻¹) *
         GouEulerStrip.A q (1 - (t+v)) (1 - (s+u)) s t =
         B q (1 - (t+v)) (1 - (s+u)) s t:=by
       unfold B;rw [hinvq_eq,hinvq_eq]
     rw [hsr,hB1,hB2,← dC_Me q];ring
   rw [hF_eq]
   have hd1:DifferentiableAt ℂ (fun u:ℂ=>GouParityRecovery.parityRatio q (s+u) (t+v) s t) 0 :=
     (GouLogDerivative.parity_curve_diff q hq1 (U:=Set.univ)
       ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v)) s t).differentiableAt
       univ_mem
   have hd2:DifferentiableAt ℂ (fun u:ℂ=>Z q ((s+u)+(t+v)) *
         B q (s+u) (t+v) s t) 0:=by
     have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn.le
     have hZ:DifferentiableOn ℂ (fun u:ℂ=>Z q ((s+u)+(t+v)))
         (ball 0 (η/4)):=by
       intro u hu
       have hun:‖u‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hu
       have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun.le
       have hne:(s+u)+(t+v)≠1:=fun h=>by
         have hre:=congrArg Complex.re h
         rw [add_re,one_re] at hre
         linarith [hsu.2.1.1,htv.2.1.1]
       exact ((differentiableAt_riemannZeta hne).mul (finiteEuler_diff q _)).comp_differentiableWithinAt u
         (((differentiableWithinAt_const s).add differentiableWithinAt_id).add_const (t+v))
     have hB:=B_curve_diff hGRH q (U:=ball (0:ℂ) (η/4)) isOpen_ball
       ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
       (c:=s) (d:=t)
       (fun u hu=>by
         have hun:‖u‖ < η/4:=by simpa only [mem_ball,dist_zero_right] using hu
         have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun.le
         change 3/4 ≤ ((s+u)+t).re
         rw [add_re,ht];linarith [hsu.2.1.1])
       (fun _ _=>by change 3/4 ≤ ((t+v)+s).re;rw [add_re,hs];linarith [htv.2.1.1])
       (by rw [add_re,hs,ht];linarith)
     exact (hZ.mul hB).differentiableAt (ball_mem_nhds _ (by positivity))
   have hd3:DifferentiableAt ℂ
       (fun u:ℂ=>GouResidualIdentification.reflectedPiece q (s+u) (t+v) s t) 0:=by
     refine (GouResidualIdentification.reflected_curve_diff hGRH q hη hη1
       (U:=ball (0:ℂ) (η/4)) isOpen_ball
       ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
       (fun u hu=>(GouDiskBounds.shift_geometry hη hη1 hs
         (by simpa only [mem_ball,dist_zero_right] using hu:‖u‖ < η/4).le).2.1)
       (fun _ _=>(GouDiskBounds.shift_geometry hη hη1 ht hvn.le).2.1) s t hs ht).differentiableAt
       (ball_mem_nhds _ (by positivity))
   exact (((hd1.hasDerivAt.sub (hd2.hasDerivAt.const_mul (dC q))).sub hd3.hasDerivAt).const_mul
     (WF s t)).deriv
 exact (hcomb.congr_of_eventuallyEq hev).deriv
set_option maxHeartbeats 800000 in
private lemma D_Er (q:ℕ) [NeZero q] {z:ℂ} (hz:0 < z.re) :
   D q z=riemannZeta z*riemannZeta (1+z)*Er q z:=by
 have hz1:1 < (1+z).re:=by simp only [add_re,one_re];linarith
 have hzeta_ne:riemannZeta (1+z)≠0:=riemannZeta_ne_zero_of_one_le_re hz1.le
 have hEp:=euler_product q (NeZero.ne q) hz1
 have hF_mult:Multipliable (fun p:ℕ=>F q p z):=by
   have hsum:Summable (fun p:ℕ=>‖F q p z - 1‖) :=
     (((summable_nat_rpow.mpr (by linarith:-1 - z.re < -1)).add
       (summable_nat_rpow.mpr (by norm_num:(-2:ℝ) < -1))).mul_left 4).of_nonneg_of_le
       (fun _=>norm_nonneg _) (fun p=>GouEulerContinuation.F_bound q p hz le_rfl)
   simpa only [add_sub_cancel] using Complex.multipliable_one_add_of_summable hsum.of_norm
 have hprod:=hF_mult.hasProd.mul hEp
 have hprod_eq:(fun p:ℕ=>F q p z*eulerFactor q p (1+z)) =
     (fun p:ℕ=>if Nat.Prime p ∧ ¬ p ∣ q then Ar p z else 1):=by
   funext p
   unfold F eulerFactor Ar
   by_cases hp:p.Prime ∧ ¬ p ∣ q
   · rw [if_pos hp,if_pos hp,if_pos hp]
     have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
     have hp1:(p:ℂ) - 1≠0:=fun h=>hp.1.ne_one (by exact_mod_cast sub_eq_zero.mp h)
     have hden:1 - 1/(p:ℂ)≠0:=by
       rw [show (1:ℂ) - 1/(p:ℂ)=((p:ℂ) - 1)/(p:ℂ) by field_simp [hp0]]
       exact div_ne_zero hp1 hp0
     have hpow:(p:ℂ)^(-(1+z))=(p:ℂ)⁻¹*(p:ℂ)^(-z):=by
       rw [show -(1+z)=-1+(-z) by ring,cpow_add _ _ hp0,cpow_neg_one]
     have hpow2:(p:ℂ)^(-1 - z)=(p:ℂ)⁻¹*(p:ℂ)^(-z):=by
       rw [show (-1:ℂ) - z=-1+(-z) by ring,cpow_add _ _ hp0,cpow_neg_one]
     set u:=(p:ℂ)^(-z)
     rw [hpow,hpow2]
     field_simp [hp0,hp1,hden];ring
   · rw [if_neg hp,if_neg hp,if_neg hp,mul_one]
 rw [hprod_eq] at hprod
 have hBprod:(∏ p ∈ q.primeFactors,Br p z) =
     finiteEuler q (1 - z)*finiteEuler q (1+z) /
       (finiteEuler q 1)^2:=by
   unfold Br finiteEuler
   rw [prod_div_distrib,← prod_mul_distrib,← Finset.prod_pow]
   refine congrArg₂ (·/·) ?_ ?_
   · exact prod_congr rfl fun p _=>by rw [show -(1 - z)=-1+z by ring,show -(1+z)=-1 - z by ring]
   · exact prod_congr rfl fun p _=>by rw [cpow_neg_one,one_div]
 have hfe1_ne:finiteEuler q (1+z)≠0 :=
   finiteEuler_ne (by linarith)
 have hfe0_ne:finiteEuler q 1≠0:=finiteEuler_one_ne q
 unfold Er D FP
 rw [hBprod,hprod.tprod_eq]
 unfold Z
 field_simp [hzeta_ne,hfe1_ne,hfe0_ne]
private lemma sinPiNe0 {s:ℂ} (h0:0 < s.re) (h1:s.re < 1) :
   Complex.sin ((π:ℂ)*s)≠0:=by
 intro hs
 obtain ⟨k,hk⟩:=Complex.sin_eq_zero_iff.mp hs
 have hr:=congrArg Complex.re hk
 simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
   intCast_re] at hr
 have hkeq:s.re=(k:ℝ):=by nlinarith [pi_pos]
 have hk0:(0:ℤ) < k:=by exact_mod_cast (by linarith:(0:ℝ) < (k:ℝ))
 have hk1:k < (1:ℤ):=by exact_mod_cast (by linarith:(k:ℝ) < 1)
 omega
private lemma W_dMain (q:ℕ) [NeZero q] {η:ℝ} (hη:0 < η) (hη1:η ≤ 1/16)
   (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
   WF s t*deltaMain q s t =
     dC q*(q:ℂ)^(-(s+t - 1))*Er q (s+t - 1)*Gr s t:=by
 let z:=s+t - 1
 have hs0:0 < s.re:=by linarith
 have hs1:s.re < 1:=by linarith
 have ht0:0 < t.re:=by linarith
 have ht1:t.re < 1:=by linarith
 have hz0:0 < z.re:=by dsimp only [z];simp only [sub_re,add_re,one_re];linarith
 have hst:1 < (s+t).re:=by simp only [add_re];linarith
 have hst2:(s+t).re < 2:=by simp only [add_re];linarith
 have hGs:Gamma s≠0:=Gamma_ne_zero_of_re_pos hs0
 have hGt:Gamma t≠0:=Gamma_ne_zero_of_re_pos ht0
 have hGz:Gamma z≠0:=Gamma_ne_zero_of_re_pos hz0
 have hπ:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 have hssin:=sinPiNe0 hs0 hs1
 have htsin:=sinPiNe0 ht0 ht1
 have hz_ne:z≠0:=fun h=>by rw [h,zero_re] at hz0;exact lt_irrefl 0 hz0
 have hst_ne:s+t≠0:=fun h=>by have:=congrArg Complex.re h;rw [zero_re] at this;linarith
 have hG1s:Gamma (1 - s)=(π:ℂ)/(Gamma s*Complex.sin ((π:ℂ)*s)):=by
   rw [eq_div_iff (mul_ne_zero hGs hssin)]
   calc
     Gamma (1 - s)*(Gamma s*Complex.sin ((π:ℂ)*s))
       = (Gamma s*Gamma (1 - s))*Complex.sin ((π:ℂ)*s):=by ring
     _=((π:ℂ)/Complex.sin ((π:ℂ)*s))*Complex.sin ((π:ℂ)*s):=by
         rw [Gamma_mul_Gamma_one_sub s]
     _=(π:ℂ):=div_mul_cancel₀ _ hssin
 have hG1t:Gamma (1 - t)=(π:ℂ)/(Gamma t*Complex.sin ((π:ℂ)*t)):=by
   rw [eq_div_iff (mul_ne_zero hGt htsin)]
   calc
     Gamma (1 - t)*(Gamma t*Complex.sin ((π:ℂ)*t))
       = (Gamma t*Gamma (1 - t))*Complex.sin ((π:ℂ)*t):=by ring
     _=((π:ℂ)/Complex.sin ((π:ℂ)*t))*Complex.sin ((π:ℂ)*t):=by
         rw [Gamma_mul_Gamma_one_sub t]
     _=(π:ℂ):=div_mul_cancel₀ _ htsin
 have hG_st1:Gamma (s+t+1)=(s+t)*z*Gamma z:=by
   rw [Gamma_add_one (s+t) hst_ne,show s+t=z+1 by dsimp only [z];ring,
     Gamma_add_one z hz_ne]
   dsimp only [z];ring
 have hsumX:sumX q s t =
     (q:ℂ)^(-z)*Gammaℂ (1 - t)*Gammaℂ (1 - s) *
       Complex.cos ((π:ℂ)*(s - t)/2):=by
   unfold sumX
   have h1t0:0 < (1 - t).re:=by simp only [sub_re,one_re];linarith
   have h1t1:(1 - t).re < 1:=by simp only [sub_re,one_re];linarith
   have h1s0:0 < (1 - s).re:=by simp only [sub_re,one_re];linarith
   have h1s1:(1 - s).re < 1:=by simp only [sub_re,one_re];linarith
   have h0:=GouMainParity.h_eq_reflected_X q 0 (1 - t) (1 - s) h1t0 h1t1 h1s0 h1s1
   have h1:=GouMainParity.h_eq_reflected_X q 1 (1 - t) (1 - s) h1t0 h1t1 h1s0 h1s1
   simp only [sub_sub_cancel] at h0 h1
   rw [← h0,← h1,GouParityRecovery.parity_numerator (1 - t) (1 - s) h1t0 h1s0]
   rw [show (1 - t)+(1 - s) - 1=-z by dsimp only [z];ring,show (1 - t) - (1 - s)=s - t by ring]
 have htrig:2*Complex.cos ((π:ℂ)*z/2)*Complex.cos ((π:ℂ)*(s - t)/2) =
     Complex.sin ((π:ℂ)*s)+Complex.sin ((π:ℂ)*t):=by
   have hc:Complex.cos ((π:ℂ)*z/2)=Complex.sin ((π:ℂ)*(s+t)/2):=by
     rw [show (π:ℂ)*z/2=(π:ℂ)*(s+t)/2 - (π:ℂ)/2 by dsimp only [z];ring,
       Complex.cos_sub,Complex.cos_pi_div_two,Complex.sin_pi_div_two];ring
   rw [hc,show (π:ℂ)*s=(π:ℂ)*(s+t)/2+(π:ℂ)*(s - t)/2 by ring,
     show (π:ℂ)*t=(π:ℂ)*(s+t)/2 - (π:ℂ)*(s - t)/2 by ring,
     Complex.sin_add,Complex.sin_sub];ring
 have hkey:Gammaℂ (1 - t)*Gammaℂ (1 - s)*Gammaℂ z *
     Complex.cos ((π:ℂ)*z/2)*Complex.cos ((π:ℂ)*(s - t)/2) =
     2*(π:ℂ)*Gamma z/(Gamma s*Gamma t) *
       ((Complex.sin ((π:ℂ)*s))⁻¹+(Complex.sin ((π:ℂ)*t))⁻¹):=by
   have h1:Gammaℂ (1 - t)*Gammaℂ (1 - s)*Gammaℂ z *
       Complex.cos ((π:ℂ)*z/2)*Complex.cos ((π:ℂ)*(s - t)/2) =
       ((Gammaℂ (1 - t)*Gammaℂ (1 - s)*Gammaℂ z) *
         (2*Complex.cos ((π:ℂ)*z/2)*Complex.cos ((π:ℂ)*(s - t)/2)))/2:=by ring
   rw [h1,GouArchimedeanKernel.gammaC_triple (1 - t) (1 - s) z (by dsimp only [z];ring),
     htrig,hG1s,hG1t]
   field_simp [hπ,hGs,hGt,hssin,htsin];ring
 unfold deltaMain
 rw [← dC_Me q,kernel_eq_Xi_D q (NeZero.ne q) s t hst hst2,
   D_Er q hz0,hsumX]
 unfold GouArchimedeanKernel.Xi WF Gr
 dsimp only
 rw [hG_st1]
 have hstep:Gamma (s+1/2)*Gamma (t+1/2)/((s+t)*z*Gamma z) *
     mellin wFn (s+t+1)*(dC q/2 *
     ((q:ℂ)^(-z)*Gammaℂ (1 - t)*Gammaℂ (1 - s) *
       Complex.cos ((π:ℂ)*(s - t)/2)) *
     (Gammaℂ z*Complex.cos ((π:ℂ)*z/2) *
       (riemannZeta z*riemannZeta (1+z)*Er q z))) =
     Gamma (s+1/2)*Gamma (t+1/2)/((s+t)*z*Gamma z) *
     mellin wFn (s+t+1)*(dC q/2*(q:ℂ)^(-z) *
       (riemannZeta z*riemannZeta (1+z)*Er q z)) *
     (Gammaℂ (1 - t)*Gammaℂ (1 - s)*Gammaℂ z *
       Complex.cos ((π:ℂ)*z/2)*Complex.cos ((π:ℂ)*(s - t)/2)):=by ring
 change Gamma (s+1/2)*Gamma (t+1/2)/((s+t)*z*Gamma z) *
     mellin wFn (s+t+1)*(dC q/2 *
     ((q:ℂ)^(-z)*Gammaℂ (1 - t)*Gammaℂ (1 - s) *
       Complex.cos ((π:ℂ)*(s - t)/2)) *
     (Gammaℂ z*Complex.cos ((π:ℂ)*z/2) *
       (riemannZeta z*riemannZeta (1+z)*Er q z))) =
     dC q*(q:ℂ)^(-z)*Er q z *
       ((π:ℂ)*(Gamma (s+1/2)*Gamma (t+1/2) /
         (Gamma s*Gamma t*(s+t))) *
         (riemannZeta z*riemannZeta (1+z)/z) *
         ((Complex.sin ((π:ℂ)*s))⁻¹+(Complex.sin ((π:ℂ)*t))⁻¹) *
         mellin wFn (s+t+1))
 rw [hstep,hkey]
 field_simp [hGz,hGs,hGt,hst_ne,hz_ne]
private lemma rCombI (N q:ℕ) (hN:0 < N) (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) (m₀ m₁:ℂ) :
   Integrable (fun p:ℝ×ℝ =>
     let s:=ln η p.1;let t:=ln η p.2
     (N:ℂ)^(s+t)*WF s t *
       (m₀*X q 0 s*X q 0 t +
         m₁*X q 1 s*X q 1 t) *
       kernel q s t):=by
 have htail:=(AlpogeRouteRatiosSqrtMellinReflectedTail q hq η 0 hη hη1 le_rfl m₀ m₁).1
 have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
 have hpow_cont:Continuous (fun p:ℝ×ℝ=>(N:ℂ)^(ln η p.1+ln η p.2)) :=
   continuous_const.cpow ((ln_cf η).add (ln_cs η)) (fun _=>Or.inl hNR)
 have hbase:Integrable (fun p:ℝ×ℝ =>
     WF (ln η p.1) (ln η p.2) *
       (m₀*X q 0 (ln η p.1)*X q 0 (ln η p.2) +
         m₁*X q 1 (ln η p.1)*X q 1 (ln η p.2)) *
       kernel q (ln η p.1) (ln η p.2)):=by
   refine htail.congr (Eventually.of_forall fun p=>?_)
   dsimp only
   have hfe:finiteEuler q 1=∏ r ∈ q.primeFactors,(1 - 1/(r:ℂ)):=by
     unfold finiteEuler
     exact prod_congr rfl fun r _=>by rw [cpow_neg_one,one_div]
   unfold kernel
   rw [hfe]
   rfl
 refine (hbase.norm.const_mul ((N:ℝ)^(1+2*η))).mono' ?_ (Eventually.of_forall fun p=>?_)
 · refine (hpow_cont.aestronglyMeasurable.mul hbase.aestronglyMeasurable).congr
     (Eventually.of_forall fun p=>?_)
   dsimp only [Pi.mul_apply];ring
 · have hNn:‖(N:ℂ)^(ln η p.1+ln η p.2)‖=(N:ℝ)^(1+2*η):=by
     rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hNR]
     congr 1;simp only [add_re,ln_re];ring
   have he:(N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
       (m₀*X q 0 (ln η p.1)*X q 0 (ln η p.2) +
         m₁*X q 1 (ln η p.1)*X q 1 (ln η p.2)) *
       kernel q (ln η p.1) (ln η p.2) =
       (N:ℂ)^(ln η p.1+ln η p.2) *
       (WF (ln η p.1) (ln η p.2) *
         (m₀*X q 0 (ln η p.1)*X q 0 (ln η p.2) +
           m₁*X q 1 (ln η p.1)*X q 1 (ln η p.2)) *
         kernel q (ln η p.1) (ln η p.2)):=by ring
   rw [he,norm_mul,hNn]
private lemma rMainI (N q:ℕ) [NeZero q] (hN:0 < N) (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
       (count q:ℂ)*core q (ln η p.1) (ln η p.2)) :=
 (rCombI N q hN hq hη hη1 ((count q:ℂ)/2)
   (-((count q:ℂ)/2))).congr
   (Eventually.of_forall fun _=>by unfold core;ring)
private lemma rParI (N q:ℕ) [NeZero q] (hN:0 < N) (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
       deltaMain q (ln η p.1) (ln η p.2)) :=
 (rCombI N q hN hq hη hη1 (dC q/2) (dC q/2)).congr
   (Eventually.of_forall fun _=>by
     unfold deltaMain sumX;rw [← dC_Me q];ring)
private lemma rParGI (N q:ℕ) (hN:0 < N) (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     let s:=ln η p.1;let t:=ln η p.2;let z:=s+t - 1
     (N:ℂ)^z*Gr s t*(dC q*(q:ℂ)^(-z)*Er q z)):=by
 letI:NeZero q:=⟨by omega⟩
 have hNC:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 refine ((rParI N q hN hq hη hη1).const_mul ((N:ℂ)⁻¹)).congr
   (Eventually.of_forall fun p=>?_)
 dsimp only
 rw [cpow1 hN,mul_assoc,mul_assoc,
   W_dMain q hη hη1 (ln η p.1) (ln η p.2) (ln_re _ _) (ln_re _ _)]
 field_simp [hNC]
private lemma rTot0I (q:ℕ) [NeZero q] (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) :
   Integrable (fun p:ℝ×ℝ =>
     WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
       kernel q (ln η p.1) (ln η p.2)) :=
 (rCombI 1 q (by decide) hq hη hη1
   (Me q 0:ℂ) (-(Me q 1:ℂ))).congr
   (Eventually.of_forall fun _=>by
     simp only [Nat.cast_one,one_cpow,one_mul];unfold signedH;ring)
private lemma rMainB (N q:ℕ) [NeZero q] (hN:2 ≤ N) (hq:3 ≤ q) {η:ℝ}
   (hη:0 < η) (hη1:η ≤ 1/16) :
   (∫ p:ℝ×ℝ,
     (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
       (count q:ℂ)*core q (ln η p.1) (ln η p.2)) /
     (((2*π)^2:ℝ):ℂ) =
   (N:ℂ)*((∫ y:ℝ,
     let z:=((2*η:ℝ):ℂ)+(y:ℂ)*I
     (count q:ℂ)*((N:ℂ)/q)^z*Km q z *
       ((π/8:ℝ):ℂ)*mellin wFn (z+2))/((2*π:ℝ):ℂ)):=by
 have hNpos:0 < N:=by omega
 have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hNpos
 have hqR:(0:ℝ) < (q:ℝ):=by exact_mod_cast (show 0 < q by omega)
 let F:ℝ×ℝ → ℂ:=fun p =>
   (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
     (count q:ℂ)*core q (ln η p.1) (ln η p.2)
 have hi:=GouBarnesAssembly.shear_preserving.integrable_comp_of_integrable
   (rMainI N q hNpos hq hη hη1)
 have he:=GouBarnesAssembly.shear_preserving.integral_comp GouBarnesAssembly.shear.measurableEmbedding F
 have hinner (y:ℝ) :
     (∫ u:ℝ,F (GouBarnesAssembly.shear (y,u)))/((2*π:ℝ):ℂ) =
       (N:ℂ)*((count q:ℂ) *
         ((N:ℂ)/q)^(((2*η:ℝ):ℂ)+(y:ℂ)*I) *
         Km q (((2*η:ℝ):ℂ)+(y:ℂ)*I) *
         ((π/8:ℝ):ℂ)*mellin wFn ((((2*η:ℝ):ℂ)+(y:ℂ)*I)+2)):=by
   let z:ℂ:=((2*η:ℝ):ℂ)+(y:ℂ)*I
   have hzre:z.re=2*η:=by
     simp only [z,add_re,ofReal_re,mul_re,I_re,
       ofReal_im,I_im,mul_zero,mul_one,sub_zero,add_zero]
   have hbarnes:=(AlpogeRouteRatiosSqrtMainBarnesConvolution z
     (by linarith) (by linarith)).2
   have hσ:(1+z.re)/2=1/2+η:=by rw [hzre];ring
   have hpt (u:ℝ) :
       F (GouBarnesAssembly.shear (y,u)) =
         ((N:ℂ)*(count q:ℂ)*((N:ℂ)/q)^z *
           Km q z*mellin wFn (z+2)) *
         (let su:=(((1+z.re)/2:ℝ):ℂ)+(u:ℂ)*I
          let tu:=1+z - su
          Gamma (su+1/2)*Gamma (tu+1/2) *
            Gamma (1 - su)*Gamma (1 - tu) /
            (Gamma (z+2)*Gamma (1 - z))):=by
     have hs_eq:ln η u=(((1+z.re)/2:ℝ):ℂ)+(u:ℂ)*I:=by
       unfold ln;rw [hσ]
     have ht_eq:ln η (-u+y)=1+z - ln η u:=by unfold ln;dsimp only [z];push_cast;ring
     have hst_eq:ln η u+ln η (-u+y)=1+z:=by rw [ht_eq];ring
     have hz_eq:ln η u+ln η (-u+y) - 1=z:=by rw [hst_eq];ring
     change (N:ℂ)^(ln η u+ln η (-u+y))*WF (ln η u) (ln η (-u+y)) *
       (count q:ℂ)*core q (ln η u) (ln η (-u+y))=_
     have hdiv:((N:ℂ)/(q:ℂ))^z=(N:ℂ)^z*(q:ℂ)^(-z):=by
       rw [← ofReal_natCast,← ofReal_natCast,
         div_cpow_ofReal_nonneg hNR.le hqR.le,cpow_neg,div_eq_mul_inv]
     rw [core_eq q hη hη1 _ _ (ln_re _ _) (ln_re _ _),
       hz_eq,hst_eq,← Km_D (show 0 < q by omega) z,
       cpow_add _ _ (by exact_mod_cast hNpos.ne'),cpow_one,hdiv]
     unfold WF;dsimp only
     rw [hst_eq,show (1:ℂ)+z+1=z+2 by ring,← hs_eq,← ht_eq];ring
   simp_rw [hpt]
   rw [integral_const_mul,mul_div_assoc,hbarnes];ring
 have hden:(((2*π)^2:ℝ):ℂ)=((2*π:ℝ):ℂ)*((2*π:ℝ):ℂ):=by
   push_cast;ring
 change (∫ p:ℝ×ℝ,F p)/(((2*π)^2:ℝ):ℂ)=_
 have he':∫ p:ℝ×ℝ,F (GouBarnesAssembly.shear p)=∫ p:ℝ×ℝ,F p:=he
 have hi':Integrable (fun p:ℝ×ℝ=>F (GouBarnesAssembly.shear p)) (volume.prod volume):=hi
 rw [← he']
 change (∫ p:ℝ×ℝ,F (GouBarnesAssembly.shear p) ∂(volume.prod volume)) /
     (((2*π)^2:ℝ):ℂ)=_
 rw [integral_prod _ hi',hden,← div_div,← integral_div]
 simp_rw [hinner]
 rw [integral_const_mul,mul_div_assoc]
private lemma dCop_dvd (N h:ℕ):dCop N h ∣ N:=by
 unfold dCop
 have hd:=prod_dvd_prod_of_subset (N.primeFactors.filter (fun p=>¬ p ∣ h)) N.primeFactors
   (fun p=>p^(N.factorization p)) (filter_subset _ _)
 by_cases hN:N=0
 · subst hN;exact dvd_zero _
 · rwa [← Nat.prod_primeFactors_pow_factorization hN] at hd
private lemma dCop_pos (N h:ℕ):0 < dCop N h :=
 prod_pos fun _ hp=>pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
private lemma dCop_cop (N h:ℕ) (hh:h≠0):(dCop N h).Coprime h :=
 Nat.coprime_prod_left_iff.mpr fun _ hp =>
   ((Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr
     (mem_filter.mp hp).2).pow_left _
private lemma dvd_dCop {N h q:ℕ} (hN:N≠0) (hq:q ∣ N) :
   q ∣ dCop N h ↔ q.Coprime h:=by
 have hq0:q≠0:=fun h0=>hN (Nat.eq_zero_of_zero_dvd (h0 ▸ hq))
 constructor
 · intro hqd
   by_cases hh:h=0
   · subst hh
     have hd1:dCop N 0=1:=by
       unfold dCop
       have hemp:N.primeFactors.filter (fun p=>¬ p ∣ 0)=∅:=by
         ext p;simp only [mem_filter,dvd_zero,not_true_eq_false,and_false,Finset.notMem_empty]
       rw [hemp,Finset.prod_empty]
     rw [hd1,Nat.dvd_one] at hqd;rw [hqd];exact Nat.coprime_one_left 0
   · exact (dCop_cop N h hh).coprime_dvd_left hqd
 · intro hcop
   conv_lhs=>rw [Nat.prod_primeFactors_pow_factorization hq0]
   unfold dCop
   have hsub:q.primeFactors ⊆ N.primeFactors.filter (fun p=>¬ p ∣ h):=fun p hp =>
     mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
       ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans hq,hN⟩,
       fun hph=>(Nat.prime_of_mem_primeFactors hp).ne_one
         (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hph))⟩
   exact (prod_dvd_prod_of_dvd (s:=q.primeFactors) (fun p=>p^(q.factorization p))
     (fun p=>p^(N.factorization p)) fun p _ =>
     Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hq0 hN).mpr hq p)).trans
     (prod_dvd_prod_of_subset _ _ (fun p=>p^(N.factorization p)) hsub)
private lemma sumDivCf (N:ℕ) (hN:2 ≤ N) (m n:ℕ) :
   (∑ q ∈ N.divisors,if hq:q=0 then 0 else @cf q ⟨hq⟩ (m,n)) =
     if dCop N (m*n) ∣ m+n then ((dCop N (m*n)).totient:ℂ) else 0:=by
 have hN0:N≠0:=by omega
 let d:=dCop N (m*n)
 have hd_pos:0 < d:=dCop_pos N (m*n)
 letI:NeZero d:=⟨hd_pos.ne'⟩
 have hsub:d.divisors ⊆ N.divisors:=Nat.divisors_subset_of_dvd hN0 (dCop_dvd N (m*n))
 rw [← sum_subset hsub fun q hq hnd=>by
   have hq0:q≠0:=(Nat.pos_of_mem_divisors hq).ne'
   rw [dif_neg hq0]
   letI:NeZero q:=⟨hq0⟩
   have hncop:¬ q.Coprime (m*n):=fun hc =>
     hnd (Nat.mem_divisors.mpr ⟨(dvd_dCop hN0 (Nat.dvd_of_mem_divisors hq)).mpr hc,hd_pos.ne'⟩)
   have hor:¬ m.Coprime q ∨ ¬ n.Coprime q:=by
     by_contra hall;push_neg at hall;exact hncop (hall.1.symm.mul_right hall.2.symm)
   refine sum_eq_zero fun χ _=>?_
   rcases hor with hm | hn
   · have hm0:χ (m:ZMod q)=0:=MulChar.map_nonunit χ (by simpa only [ZMod.isUnit_iff_coprime] using hm)
     rw [hm0,mul_zero,zero_mul]
   · have hn0:(star χ) (n:ZMod q)=0:=by
       rw [MulChar.star_eq_inv]
       exact MulChar.map_nonunit χ⁻¹ (by simpa only [ZMod.isUnit_iff_coprime] using hn)
     rw [hn0,mul_zero]]
 by_cases hmn0:m*n=0
 · have hd1:d=1:=by
     dsimp only [d];rw [hmn0];unfold dCop
     have hemp:N.primeFactors.filter (fun p=>¬ p ∣ 0)=∅:=by
       ext p;simp only [mem_filter,dvd_zero,not_true_eq_false,and_false,Finset.notMem_empty]
     rw [hemp,Finset.prod_empty]
   have hd1':dCop N (m*n)=1:=hd1
   simp only [hd1,hd1',Nat.divisors_one,sum_singleton,one_ne_zero,↓reduceDIte,
     cf1,one_dvd,↓reduceIte,Nat.totient_one,Nat.cast_one]
 · have hcop_mn:=dCop_cop N (m*n) hmn0
   have hm_cop:m.Coprime d:=(hcop_mn.coprime_mul_right_right).symm
   have hn_cop:n.Coprime d:=(hcop_mn.coprime_mul_left_right).symm
   let F:DirichletCharacter ℂ d → ℂ:=fun χ=>χ (-1:ZMod d)*χ (m:ZMod d)*χ⁻¹ (n:ZMod d)
   have hterm (q:ℕ) (hq:q ∈ d.divisors) :
       (if hq0:q=0 then 0 else @cf q ⟨hq0⟩ (m,n)) =
         GouConductorDecomposition.inducedSum d F q:=by
     have hqd:=Nat.dvd_of_mem_divisors hq
     have hq0:q≠0:=(Nat.pos_of_mem_divisors hq).ne'
     rw [dif_neg hq0,GouConductorDecomposition.inducedSum,dif_pos hqd]
     letI:NeZero q:=⟨hq0⟩
     refine sum_congr rfl fun ψ _=>?_
     dsimp only [F]
     rw [MulChar.star_eq_inv,GouDelta.level_neg_one d q hqd ψ]
     have hcm:(ψ.changeLevel hqd) (m:ZMod d)=ψ (m:ZMod q):=by
       simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hqd (a:=(m:ℤ))
         (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hm_cop))
     have hcn0:(ψ.changeLevel hqd) (n:ZMod d)=ψ (n:ZMod q):=by
       simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hqd (a:=(n:ℤ))
         (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hn_cop))
     have hcn:(ψ.changeLevel hqd)⁻¹ (n:ZMod d)=ψ⁻¹ (n:ZMod q):=by
       rw [MulChar.inv_apply_eq_inv',MulChar.inv_apply_eq_inv',hcn0]
     rw [hcm,hcn]
   rw [sum_congr rfl hterm,GouConductorDecomposition.sum_induced d F]
   have horth:=GouOrthogonality.parity_sum d m n
   dsimp only [F] at horth ⊢
   rw [horth]
   by_cases hdv:d ∣ m+n
   · rw [if_pos ⟨hn_cop,hdv⟩,if_pos hdv]
   · rw [if_neg (fun h=>hdv h.2),if_neg hdv]
private lemma wR_mul (N m n:ℕ) (hN:0 < N) (hdvd:N ∣ m+n) (hne:m+n≠N) :
   (wFn (((m:ℝ)+(n:ℝ))/N)).re*Real.sqrt ((m:ℝ)/N*((n:ℝ)/N))=0:=by
 obtain ⟨k,hk⟩:=hdvd
 by_cases hk0:k=0
 · rw [hk0,mul_zero] at hk
   have hm:m=0:=by omega
   rw [hm,Nat.cast_zero,zero_div,zero_mul,Real.sqrt_zero,mul_zero]
 · have hk1:k≠1:=fun h=>hne (by rw [h,mul_one] at hk;exact hk)
   have hdiv:((m:ℝ)+(n:ℝ))/(N:ℝ)=(k:ℝ):=by
     have hcast:(m:ℝ)+(n:ℝ)=(N:ℝ)*(k:ℝ):=by exact_mod_cast hk
     rw [hcast,mul_div_cancel_left₀ _ (by exact_mod_cast hN.ne')]
   have hsinc0:snc (k:ℝ)=0:=by
     rw [snc,ite_eq_right (by exact_mod_cast hk1:(k:ℝ)≠1),
       show π*((k:ℝ) - 1)=((k - 1:ℕ):ℝ)*π by
         rw [Nat.cast_sub (by omega:1 ≤ k),Nat.cast_one];ring,
       Real.sin_nat_mul_pi,zero_div]
   simp only [wFn,ofReal_re,wR,hdiv,hsinc0,zero_pow (by decide:2≠0),mul_zero,zero_mul]
private lemma grhRh (hGRH:GouRatioBounds.GRH) :
   ∀ s:ℂ,1/2 < s.re → s≠1 → riemannZeta s≠0:=by
 intro s hs _
 by_cases hle:1 ≤ s.re
 · exact riemannZeta_ne_zero_of_one_le_re hle
 · intro h0
   have hL0:(1:DirichletCharacter ℂ 1).LFunction s=0:=by
     rw [DirichletCharacter.LFunction_modOne_eq];exact h0
   linarith [hGRH 1 (1:DirichletCharacter ℂ 1) s (by linarith) (lt_of_not_ge hle) hL0]
private lemma sumT_re (hGRH:GouRatioBounds.GRH) (N:ℕ) (hN:4000000000000000000 ≤ N) :
   let T:=fun q:ℕ=>∑' p:ℕ×ℕ,
     (wt N p:ℂ)*(if hq:q=0 then 0 else @cf q ⟨hq⟩ p)
   let mass:=(∑ m ∈ Finset.range (N+1),
     (Real.sqrt (m:ℝ)*vonMangoldt m) *
     (Real.sqrt ((N - m:ℕ):ℝ)*vonMangoldt (N - m)))/(N:ℝ)^2
   ((∑ q ∈ N.divisors,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)).re ≤ mass+1/32:=by
 intro T mass
 have hNpos:0 < N:=by omega
 have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hNpos
 have hφR:(0:ℝ) < (N.totient:ℝ):=by exact_mod_cast (Nat.totient_pos.mpr hNpos)
 have hprin:=SqrtPrincipalEndpoint.conclusion (RhSchoenfeldPsi (grhRh hGRH)) N hN
 have hsumm_q (q:ℕ) (hq:q ∈ N.divisors) :
     Summable (fun p:ℕ×ℕ=>(wt N p:ℂ)*(if hq0:q=0 then 0 else @cf q ⟨hq0⟩ p)):=by
   have hq0:q≠0:=(Nat.pos_of_mem_divisors hq).ne'
   rw [show (fun p:ℕ×ℕ=>(wt N p:ℂ)*(if hq0':q=0 then 0 else @cf q ⟨hq0'⟩ p)) =
       fun p:ℕ×ℕ=>(wt N p:ℂ)*@cf q ⟨hq0⟩ p by funext p;rw [dif_neg hq0]]
   by_cases hq1:q=1
   · subst hq1;simp only [cf1,mul_one]
     exact Complex.summable_ofReal.mpr (hprin.1.congr fun p=>by
       unfold wt wFn wR snc;simp only [ofReal_re];ring)
   · by_cases hq2:q=2
     · subst hq2;simp only [cf2,mul_zero];exact summable_zero
     · letI:NeZero q:=⟨hq0⟩
       exact (AlpogeRouteRatiosSqrtPrimitiveMellinInversion
         hGRH N q (by omega) (by omega) (1/32) (by norm_num) (by norm_num)).2.1
 have hsum_eq:(∑ q ∈ N.divisors,T q) =
     ∑' p:ℕ×ℕ,(wt N p:ℂ) *
       (if dCop N (p.1*p.2) ∣ p.1+p.2 then ((dCop N (p.1*p.2)).totient:ℂ) else 0):=by
   dsimp only [T];rw [← Summable.tsum_finsetSum hsumm_q]
   exact tsum_congr fun p=>by rw [← mul_sum,sumDivCf N (by omega) p.1 p.2]
 let copTerm:ℕ×ℕ → ℝ:=fun p=>if (p.1*p.2).Coprime N ∧ p.1+p.2=N then wt N p else 0
 let excTerm:ℕ×ℕ → ℝ:=fun p =>
   if (p.1*p.2).Coprime N ∨ ¬ dCop N (p.1*p.2) ∣ p.1+p.2 then 0 else
     ((dCop N (p.1*p.2)).totient:ℝ)/(N.totient:ℝ) *
       Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*wR (((p.1:ℝ)+(p.2:ℝ))/N) *
       vonMangoldt p.1*vonMangoldt p.2
 have hpt_eq (p:ℕ×ℕ) :
     ((wt N p:ℂ) *
       (if dCop N (p.1*p.2) ∣ p.1+p.2 then ((dCop N (p.1*p.2)).totient:ℂ) else 0)) /
       (((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) =
     (((copTerm p+excTerm p)/(N:ℝ):ℝ):ℂ):=by
   have hsplit:(wt N p *
       (if dCop N (p.1*p.2) ∣ p.1+p.2 then ((dCop N (p.1*p.2)).totient:ℝ) else 0)) /
       ((N:ℝ)*(N.totient:ℝ))=(copTerm p+excTerm p)/(N:ℝ):=by
     by_cases hcop:(p.1*p.2).Coprime N
     · have hdN:dCop N (p.1*p.2)=N:=by
         unfold dCop
         have hfilt:N.primeFactors.filter (fun r=>¬ r ∣ p.1*p.2)=N.primeFactors :=
           filter_true_of_mem fun r hr hrd=>(Nat.prime_of_mem_primeFactors hr).ne_one
             (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrd (Nat.dvd_of_mem_primeFactors hr)))
         rw [hfilt,← Nat.prod_primeFactors_pow_factorization hNpos.ne']
       dsimp only [copTerm,excTerm]
       rw [hdN,if_pos (Or.inl hcop),add_zero]
       by_cases hsumN:p.1+p.2=N
       · rw [if_pos (hsumN ▸ dvd_refl N),if_pos ⟨hcop,hsumN⟩]
         field_simp [hNR.ne',hφR.ne']
       · by_cases hdvd:N ∣ p.1+p.2
         · rw [if_pos hdvd,if_neg (fun h=>hsumN h.2)]
           have hw0:=wR_mul N p.1 p.2 hNpos hdvd hsumN
           have hwt0:wt N p=0:=by
             unfold wt
             calc
               _=((wFn (((p.1:ℝ)+(p.2:ℝ))/N)).re*Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))) *
                     vonMangoldt p.1*vonMangoldt p.2:=by ring
               _=0:=by rw [hw0,zero_mul,zero_mul]
           rw [hwt0,zero_mul,zero_div,zero_div]
         · rw [if_neg hdvd,if_neg (fun h=>hsumN h.2),mul_zero,zero_div,zero_div]
     · dsimp only [copTerm,excTerm]
       by_cases hdvd:dCop N (p.1*p.2) ∣ p.1+p.2
       · rw [if_pos hdvd,if_neg (fun h=>hcop h.1),if_neg (by tauto),zero_add]
         unfold wt wFn;simp only [ofReal_re];field_simp [hNR.ne',hφR.ne']
       · rw [if_neg hdvd,if_neg (fun h=>hcop h.1),if_pos (Or.inr hdvd),add_zero,mul_zero,zero_div,zero_div]
   rw [← hsplit];push_cast
   split_ifs
   · rfl
   · simp only [ofReal_zero]
 have hind:=AlpogeRouteRatiosSqrtMellinInductionArithmetic N hN
 have hexc_sum:Summable excTerm:=hind.1
 have hcop_sum:Summable copTerm:=summable_of_ne_finset_zero (s:=Finset.HasAntidiagonal.antidiagonal N) fun p hp=>by
   have hne:p.1+p.2≠N:=by simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hp
   dsimp only [copTerm];rw [if_neg (fun h=>hne h.2)]
 have hdiv_eq:(∑ q ∈ N.divisors,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) =
     (((∑' p:ℕ×ℕ,copTerm p)/(N:ℝ)+(∑' p:ℕ×ℕ,excTerm p)/(N:ℝ):ℝ):ℂ):=by
   rw [hsum_eq,← tsum_div_const];simp_rw [hpt_eq]
   rw [← ofReal_tsum,tsum_div_const,hcop_sum.tsum_add hexc_sum,add_div]
 rw [hdiv_eq,ofReal_re]
 have hcop_le:(∑' p:ℕ×ℕ,copTerm p)/(N:ℝ) ≤ mass:=by
   rw [tsum_eq_sum (s:=Finset.HasAntidiagonal.antidiagonal N) fun p hp=>by
     have hne:p.1+p.2≠N:=by simpa only [Finset.HasAntidiagonal.mem_antidiagonal] using hp
     dsimp only [copTerm];rw [if_neg (fun h=>hne h.2)]]
   have hle_sum:(∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,copTerm p) ≤
       ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,wt N p:=sum_le_sum fun p _=>by
     dsimp only [copTerm];split_ifs
     · exact le_rfl
     · unfold wt wFn wR;simp only [ofReal_re]
       exact mul_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _)
         (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
         vonMangoldt_nonneg) vonMangoldt_nonneg
   have heq_mass:(∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,wt N p)/(N:ℝ)=mass:=by
     rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n=>wt N (m,n)) N]
     dsimp only [mass];rw [sum_div,sum_div]
     refine sum_congr rfl fun m hm=>?_
     have hmN:m ≤ N:=Nat.lt_succ_iff.mp (mem_range.mp hm)
     have harg:((m:ℝ)+((N - m:ℕ):ℝ))/(N:ℝ)=1:=by
       rw [← Nat.cast_add,Nat.add_sub_of_le hmN,div_self hNR.ne']
     have hw1:(wFn 1).re=1:=by
       unfold wFn wR snc
       simp only [ofReal_re,↓reduceIte,sub_self,mul_zero,Real.exp_zero,one_pow,mul_one]
     unfold wt
     rw [harg,hw1,mul_one,
       show (m:ℝ)/(N:ℝ)*(((N - m:ℕ):ℝ)/(N:ℝ)) =
         ((m:ℝ)*((N - m:ℕ):ℝ))/(N:ℝ)^2 by ring,
       Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hNR.le]
     field_simp [hNR.ne']
   exact (div_le_div_of_nonneg_right hle_sum hNR.le).trans_eq heq_mass
 have hexc_le:(∑' p:ℕ×ℕ,excTerm p)/(N:ℝ) ≤ 1/32:=hind.2
 linarith
private lemma poleErr {N:ℕ} (hN:4000000000000000000 ≤ N) :
   (20*Real.exp 20*(1+Real.log (N:ℝ)))/(N.totient:ℝ) ≤ 1/4096:=by
 have hN0:0 < N:=by omega
 have hφ:0 < (N.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hN0
 have hlog:0 ≤ Real.log (N:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
 have hs:16*(20*Real.exp 20*(1+Real.log (N:ℝ))) ≤
     27000000000000*(1+Real.log (N:ℝ)):=by nlinarith [SmallConductorMain.exp_bound]
 have hnorm:=SmallConductorMain.normalized (x:=(N:ℝ)) (t:=(N.totient:ℝ))
   (s:=16*(20*Real.exp 20*(1+Real.log (N:ℝ))))
   (by exact_mod_cast hN) hφ (SqrtPrincipalEndpoint.totient_bound hN0) hs
 have hmul:16*((20*Real.exp 20*(1+Real.log (N:ℝ)))/(N.totient:ℝ)) =
     (16*(20*Real.exp 20*(1+Real.log (N:ℝ))))/(N.totient:ℝ):=by ring
 linarith
private lemma prs_inv (q:ℕ) [NeZero q] (s t:ℂ) :
   prs q s t =
     ∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive),
       χ (-1:ZMod q)*(deriv χ.LFunction s/χ.LFunction s) *
         (deriv (χ⁻¹).LFunction t/(χ⁻¹).LFunction t) :=
 sum_congr rfl fun χ _=>by rw [MulChar.star_eq_inv]
set_option maxHeartbeats 600000 in
private lemma smActLe (N:ℕ) (hN:4000000000000000000 ≤ N) :
   let ηs:ℝ:=1/32
   let Q:=N.divisors.filter (fun q=>3 ≤ q ∧ q ≤ 12)
   (N:ℝ)^(2*ηs)/((N.totient:ℝ)*(2*π)^2) *
     (∑ q ∈ Q,if hq0:q=0 then 0 else
       ∫ p:ℝ×ℝ,‖WF (ln ηs p.1) (ln ηs p.2) *
         @prs q ⟨hq0⟩ (ln ηs p.1) (ln ηs p.2)‖) ≤ 1/128:=by
 have hact:(N:ℝ)^(2*(1/32:ℝ))/((N.totient:ℝ)*(2*π)^2) *
     (∑ q ∈ N.divisors.filter (fun q=>3 ≤ q ∧ q ≤ 12),if hq0:q=0 then 0 else
       letI:NeZero q:=⟨hq0⟩
       ∫ p:ℝ×ℝ,‖WF (ln (1/32) p.1) (ln (1/32) p.2) *
         (∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive),
           χ (-1:ZMod q)*(deriv χ.LFunction (ln (1/32) p.1)/χ.LFunction (ln (1/32) p.1)) *
             (deriv (χ⁻¹).LFunction (ln (1/32) p.2)/(χ⁻¹).LFunction (ln (1/32) p.2)))‖) ≤ 1/128 :=
   AlpogeRouteRatiosSqrtSmallConductorActualBudget N hN
 refine (le_of_eq ?_).trans hact
 refine congrArg (_*·) (sum_congr rfl fun q _=>?_)
 split_ifs with hq0
 · rfl
 · letI:NeZero q:=⟨hq0⟩
   refine integral_congr_ae (Eventually.of_forall fun p=>?_)
   exact congrArg (fun x=>‖WF (ln (1/32) p.1) (ln (1/32) p.2)*x‖)
     (prs_inv q (ln (1/32) p.1) (ln (1/32) p.2))
set_option maxHeartbeats 600000 in
private lemma melExtLe (η:ℝ) (hη0:0 < η) (hη1:η ≤ 1/16)
   (N:ℕ) (hN:4000000000000000000 ≤ N) :
   (N:ℝ)^(2*η)/(N.totient:ℝ) *
     (∑ q ∈ N.divisors.filter (fun q=>3 ≤ q),if hq0:q=0 then 0 else
       letI:NeZero q:=⟨hq0⟩
       ∫ p:ℝ×ℝ in {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|},
         ‖WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)‖ +
         ‖WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
           kernel q (ln η p.1) (ln η p.2)‖) ≤ (2:ℝ)^(-90:ℝ)/η^2:=by
 have hext1:(N:ℝ)^(2*η)/(N.totient:ℝ) *
     (∑ q ∈ N.divisors.filter (fun q=>3 ≤ q),if hq0:q=0 then 0 else
       letI:NeZero q:=⟨hq0⟩
       ∫ p:ℝ×ℝ in {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|},
         ‖WF (ln η p.1) (ln η p.2) *
           (∑ χ ∈ Finset.univ.filter (fun χ:DirichletCharacter ℂ q=>χ.IsPrimitive),
             χ (-1:ZMod q)*(deriv χ.LFunction (ln η p.1)/χ.LFunction (ln η p.1)) *
               (deriv (χ⁻¹).LFunction (ln η p.2)/(χ⁻¹).LFunction (ln η p.2)))‖ +
         ‖WF (ln η p.1) (ln η p.2) *
           (((Finset.univ.filter (fun χ:DirichletCharacter ℂ q =>
             χ.IsPrimitive ∧ χ (-1:ZMod q)=(-1:ℂ)^(0:ℕ))).card:ℂ) *
               X q 0 (ln η p.1)*X q 0 (ln η p.2) -
             ((Finset.univ.filter (fun χ:DirichletCharacter ℂ q =>
             χ.IsPrimitive ∧ χ (-1:ZMod q)=(-1:ℂ)^(1:ℕ))).card:ℂ) *
               X q 1 (ln η p.1)*X q 1 (ln η p.2)) *
           (Z q (2 - ln η p.1 - ln η p.2) *
             Z q (ln η p.1+ln η p.2) *
             GouEulerStrip.A q (1 - ln η p.2) (1 - ln η p.1) (ln η p.1) (ln η p.2) /
             (∏ r ∈ q.primeFactors,(1 - 1/(r:ℂ)))^2)‖) ≤ (2:ℝ)^(-90:ℝ)/η^2 :=
   AlpogeRouteRatiosSqrtMellinShortenedExterior η hη0 hη1 N hN
 refine (le_of_eq ?_).trans hext1
 refine congrArg (_*·) (sum_congr rfl fun q _=>?_)
 split_ifs with hq0
 · rfl
 · letI:NeZero q:=⟨hq0⟩
   have hmeas:MeasurableSet {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|} :=
     (measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable).union
       (measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable)
   refine setIntegral_congr_fun hmeas fun p _=>?_
   have hMe (e:ℕ):Me q e=(Finset.univ.filter (fun χ:DirichletCharacter ℂ q =>
       χ.IsPrimitive ∧ χ (-1:ZMod q)=(-1:ℂ)^e)).card:=by
     unfold Me P;rw [filter_filter]
   have hfe:finiteEuler q 1=∏ r ∈ q.primeFactors,(1 - 1/(r:ℂ)):=by
     unfold finiteEuler
     exact prod_congr rfl fun r _=>by rw [cpow_neg_one,one_div]
   refine congrArg₂ (·+·)
     (congrArg (fun x=>‖WF (ln η p.1) (ln η p.2)*x‖)
       (prs_inv q (ln η p.1) (ln η p.2))) ?_
   unfold signedH kernel
   rw [hMe 0,hMe 1,hfe]
end
end SplitCondAssembly
open SplitCondAssembly
set_option maxHeartbeats 800000 in

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtSplitConductorDeficitAssembly : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let raw := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * Zq q a b s t + Hq q a b * Zq q (1-b) (1-a) s t
    let box := fun (q : ℕ) (η : ℝ) (a b s t : ℂ) =>
      a.re = 1/2 ∧ b.re = 1/2 ∧ s.re = 1/2+η ∧ t.re = 1/2+η ∧
      max (max |a.im| |b.im|) (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))
    let M := fun (q : ℕ) [NeZero q] (a b s t V : ℂ) =>
      if a+b=1 then Filter.Tendsto (fun z : ℂ => raw q z b s t)
        (nhdsWithin a {a}ᶜ) (nhds V) else V = raw q a b s t
    let RC := fun (ω : ℝ) =>
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, box q η a b s t → ∃ V : ℂ,
          M q a b s t V ∧
          ‖(∑ χ ∈ prim q, DirichletCharacter.LFunction χ a * DirichletCharacter.LFunction (star χ) b /
              (DirichletCharacter.LFunction χ s * DirichletCharacter.LFunction (star χ) t)) - V‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + max (max |a.im| |b.im|) (max |s.im| |t.im|)) ^ B
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let R := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ.LFunction a * (star χ).LFunction b /
        (χ.LFunction s * (star χ).LFunction t)
    let E := fun (q : ℕ) [NeZero q] (a b s t : ℂ) => R q a b s t-regularMain q a b s t
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let C := fun (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        ‖deriv (fun v : ℂ => deriv (fun u : ℂ => F q (line η p.1) (line η p.2) u v) 0) 0‖
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    GRH → ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      (2 : ℝ)^(-90 : ℝ)/η^2 + (2 : ℝ)^(-90 : ℝ)/η^3 ≤ 1/64 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
      (N : ℝ)^(2*η)/(N.totient : ℝ) *
        (∑ q ∈ N.divisors.filter (fun q => 13 ≤ q),
          if hq : q = 0 then 0 else @C η q ⟨hq⟩) ≤ 3/32 →
      SS N*(Real.pi/8)-mass N ≤ 3/8) := by
 classical
 dsimp only
 intro hGRH η hη0 hη1 hη_ext N hN hEven hC_large
 have hNpos:0 < N:=by omega
 have hN2:2 ≤ N:=by omega
 have hNR:(0:ℝ) < (N:ℝ):=by exact_mod_cast hNpos
 have hφR:(0:ℝ) < (N.totient:ℝ):=by exact_mod_cast (Nat.totient_pos.mpr hNpos)
 have h2pi_pos:(0:ℝ) < 2*π:=by positivity
 have h2pi2_ge:(1:ℝ) ≤ (2*π)^2:=by nlinarith [pi_gt_three]
 have hden_pos:(0:ℝ) < (N:ℝ)*(N.totient:ℝ):=mul_pos hNR hφR
 have hφC:(N.totient:ℂ)≠0:=by exact_mod_cast hφR.ne'
 have h2piC:((2*π:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr h2pi_pos.ne'
 let Qa:=N.divisors.filter (fun q=>3 ≤ q)
 let Qs:=N.divisors.filter (fun q=>3 ≤ q ∧ q ≤ 12)
 let Ql:=N.divisors.filter (fun q=>13 ≤ q)
 have hQ_disj:Disjoint Qs Ql:=disjoint_left.mpr fun q h1 h2=>by
   have a:=(mem_filter.mp h1).2.2;have b:=(mem_filter.mp h2).2;omega
 have hQ_union:Qs ∪ Ql=Qa:=by
   ext q;simp only [Qs,Ql,Qa,Finset.mem_union,mem_filter]
   constructor
   · rintro (⟨h,h3,_⟩ | ⟨h,h13⟩);exact ⟨h,h3⟩;exact ⟨h,by omega⟩
   · rintro ⟨h,h3⟩;by_cases h12:q ≤ 12;exact Or.inl ⟨h,h3,h12⟩;exact Or.inr ⟨h,by omega⟩
 have hdiv_split (g:ℕ → ℂ) :
     (∑ q ∈ N.divisors,g q)=g 1+g 2+(∑ q ∈ Qs,g q)+(∑ q ∈ Ql,g q):=by
   have hdisj12:Disjoint ({1,2}:Finset ℕ) Qa:=disjoint_left.mpr fun q h1 h2=>by
     simp only [Finset.mem_insert,Finset.mem_singleton] at h1
     have h3:=(mem_filter.mp h2).2;omega
   have hunion12:({1,2}:Finset ℕ) ∪ Qa=N.divisors:=by
     ext q;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Qa,mem_filter]
     constructor
     · rintro ((rfl | rfl) | ⟨hq,_⟩)
       · exact Nat.one_mem_divisors.mpr hNpos.ne'
       · exact Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp hEven,hNpos.ne'⟩
       · exact hq
     · intro hq;have hqpos:=Nat.pos_of_mem_divisors hq
       by_cases h3:3 ≤ q;exact Or.inr ⟨hq,h3⟩;exact Or.inl (by omega)
   rw [← hunion12,sum_union hdisj12,sum_pair (by decide:(1:ℕ)≠2),
     ← hQ_union,sum_union hQ_disj];ring
 let T:ℕ → ℂ:=fun q=>∑' p:ℕ×ℕ,(wt N p:ℂ)*(if hq:q=0 then 0 else @cf q ⟨hq⟩ p)
 have hT_re:=sumT_re hGRH N hN
 have hT2:T 2=0:=by dsimp only [T];simp only [OfNat.ofNat_ne_zero,↓reduceDIte,cf2,mul_zero,tsum_zero]
 have hprin:=(SqrtPrincipalEndpoint.conclusion (RhSchoenfeldPsi (grhRh hGRH)) N hN).2
 have hpole:=(AlpogeRouteRatiosSqrtPrincipalPoleArithmetic N (by omega)).2
 let J:ℝ:=∫ u in Ioi (0:ℝ),Fr u
 have hJ_eq:(π/8)*(N:ℝ)^2*(∫ u in Ioi (0:ℝ),u^2*wR u)=(N:ℝ)^2*J:=by
   dsimp only [J,Fr,wFn];simp only [ofReal_re]
   rw [show (fun u:ℝ=>π/8*u^2*wR u)=fun u=>(π/8)*(u^2*wR u) by funext u;ring,
     integral_const_mul];ring
 have hT1_err:|(T 1/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)).re - ((N:ℝ)*J)/(N.totient:ℝ)| ≤ 1/8:=by
   have hT1:T 1=((∑' p:ℕ×ℕ,wt N p:ℝ):ℂ):=by
     dsimp only [T];simp only [one_ne_zero,↓reduceDIte,cf1,mul_one,ofReal_tsum]
   rw [hT1,← ofReal_div,ofReal_re]
   have hceq:(∑' p:ℕ×ℕ,wt N p)=∑' p:ℕ×ℕ,
       Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*vonMangoldt p.1 *
         vonMangoldt p.2*wR (((p.1:ℝ)+(p.2:ℝ))/N) :=
     tsum_congr fun p=>by unfold wt wFn;simp only [ofReal_re];ring
   rw [hceq,show (∑' p:ℕ×ℕ,Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N)) *
       vonMangoldt p.1*vonMangoldt p.2 *
       wR (((p.1:ℝ)+(p.2:ℝ))/N))/((N:ℝ)*(N.totient:ℝ)) - (N:ℝ)*J/(N.totient:ℝ) =
       ((∑' p:ℕ×ℕ,Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N))*vonMangoldt p.1 *
       vonMangoldt p.2*wR (((p.1:ℝ)+(p.2:ℝ))/N)) - (N:ℝ)^2*J) /
       ((N:ℝ)*(N.totient:ℝ)) by field_simp [hNR.ne',hφR.ne'],
     abs_div,abs_of_pos hden_pos,← hJ_eq]
   exact hprin
 let SS_sum:ℝ:=∑' h:ℕ,if 0 < h ∧ Even h then SSf h*Fr ((h:ℝ)/N) else 0
 have hpole_err:|SS_sum/(N.totient:ℝ) - ((N:ℝ)*J)/(N.totient:ℝ)| ≤ 1/4096:=by
   have hSS_eq:SS_sum=∑' h:ℕ,
       (if Even h then 2*C0*∑ d ∈ (h/2).divisors,
         (if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors,(1:ℝ)/((p:ℝ) - 2) else 0) else 0) *
       Fr ((h:ℝ)/N):=tsum_congr fun h=>(SS_ppa N h).symm
   have hF_eq (u:ℝ):Fr u=π/8*u^2*Real.exp (20*(1 - u))*(snc u)^2:=by
     unfold Fr wFn wR;simp only [ofReal_re];ring
   rw [← sub_div,abs_div,abs_of_pos hφR,hSS_eq]
   refine (div_le_div_of_nonneg_right ?_ hφR.le).trans (poleErr hN)
   dsimp only [J];simp_rw [hF_eq];exact hpole
 have hT_small_norm:‖(∑ q ∈ Qs,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)‖ ≤ 1/128:=by
   let ηs:ℝ:=1/32
   have hq_norm (q:ℕ) (hq:q ∈ Qs) :
       ‖T q‖ ≤ (N:ℝ)^(1+2*ηs)/(2*π)^2 *
         (if hq0:q=0 then 0 else
           ∫ p:ℝ×ℝ,‖WF (ln ηs p.1) (ln ηs p.2) *
             @prs q ⟨hq0⟩ (ln ηs p.1) (ln ηs p.2)‖):=by
     have hq0:q≠0:=(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'
     have hq3:3 ≤ q:=(mem_filter.mp hq).2.1
     letI:NeZero q:=⟨hq0⟩
     rw [dif_neg hq0]
     have hinv:=(AlpogeRouteRatiosSqrtPrimitiveMellinInversion
       hGRH N q hN2 hq3 ηs (by norm_num) (by norm_num)).2.2
     have hTq:T q=(∫ p:ℝ×ℝ,(N:ℂ)^(ln ηs p.1+ln ηs p.2) *
         WF (ln ηs p.1) (ln ηs p.2)*prs q (ln ηs p.1) (ln ηs p.2)) /
         (((2*π)^2:ℝ):ℂ):=by
       dsimp only [T]
       rw [show (fun p:ℕ×ℕ=>(wt N p:ℂ)*(if hq':q=0 then 0 else @cf q ⟨hq'⟩ p)) =
           fun p=>(wt N p:ℂ)*cf q p by funext p;rw [dif_neg hq0]]
       exact hinv.symm
     rw [hTq,norm_div,norm_real,norm_of_nonneg (by positivity)]
     refine (div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by positivity)).trans_eq ?_
     have hpt (p:ℝ×ℝ) :
         ‖(N:ℂ)^(ln ηs p.1+ln ηs p.2)*WF (ln ηs p.1) (ln ηs p.2) *
           prs q (ln ηs p.1) (ln ηs p.2)‖ =
         (N:ℝ)^(1+2*ηs)*‖WF (ln ηs p.1) (ln ηs p.2)*prs q (ln ηs p.1) (ln ηs p.2)‖:=by
       rw [mul_assoc,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hNR]
       congr 2;simp only [add_re,ln_re];ring
     simp_rw [hpt,integral_const_mul];ring
   rw [norm_div,norm_real,norm_of_nonneg hden_pos.le]
   have hpow_split:(N:ℝ)^(1+2*ηs)/((N:ℝ)*(N.totient:ℝ)*(2*π)^2) =
       (N:ℝ)^(2*ηs)/((N.totient:ℝ)*(2*π)^2):=by
     rw [rpow_add hNR,rpow_one];field_simp [hNR.ne',hφR.ne',h2pi_pos.ne']
   calc
     ‖∑ q ∈ Qs,T q‖/((N:ℝ)*(N.totient:ℝ))
       ≤ (∑ q ∈ Qs,‖T q‖)/((N:ℝ)*(N.totient:ℝ)) :=
         div_le_div_of_nonneg_right (norm_sum_le _ _) hden_pos.le
     _ ≤ (∑ q ∈ Qs,(N:ℝ)^(1+2*ηs)/(2*π)^2 *
           (if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,‖WF (ln ηs p.1) (ln ηs p.2) *
             @prs q ⟨hq0⟩ (ln ηs p.1) (ln ηs p.2)‖))/((N:ℝ)*(N.totient:ℝ)) :=
         div_le_div_of_nonneg_right (sum_le_sum hq_norm) hden_pos.le
     _=(N:ℝ)^(2*ηs)/((N.totient:ℝ)*(2*π)^2) *
           (∑ q ∈ Qs,if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,‖WF (ln ηs p.1) (ln ηs p.2) *
             @prs q ⟨hq0⟩ (ln ηs p.1) (ln ηs p.2)‖):=by
         rw [← mul_sum,mul_div_right_comm,div_div,mul_comm ((2*π)^2),hpow_split]
     _ ≤ 1/128:=smActLe N hN
 let zline:ℝ → ℂ:=fun y=>((2*η:ℝ):ℂ)+(y:ℂ)*I
 let mInt:ℕ → ℝ → ℂ:=fun q y =>
   (count q:ℂ)*((N:ℂ)/q)^(zline y)*Km q (zline y) *
     ((π/8:ℝ):ℂ)*mellin wFn (zline y+2)
 let ImL:ℂ :=
   (∫ y:ℝ,∑ q ∈ Ql,mInt q y)/(((N.totient:ℝ)*(2*π):ℝ):ℂ)
 let g_dir:Finset ℕ → ℝ×ℝ → ℂ:=fun S p =>
   (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
     (∑ q ∈ S,dC q*PF q (ln η p.1+ln η p.2))
 let IdL:ℂ :=
   (∫ p:ℝ×ℝ,g_dir Ql p)/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ)
 let g_refl:Finset ℕ → ℝ×ℝ → ℂ:=fun S p =>
   let s:=ln η p.1;let t:=ln η p.2;let z:=s+t - 1
   (N:ℂ)^z*Gr s t*(∑ q ∈ S,dC q*(q:ℂ)^(-z)*Er q z)
 let IfL:ℂ :=
   (∫ p:ℝ×ℝ,g_refl Ql p)/(((N.totient:ℝ)*(2*π)^2:ℝ):ℂ)
 let residFn:∀ (q:ℕ) [NeZero q],ℝ×ℝ → ℂ:=fun q _ p =>
   let s:=ln η p.1;let t:=ln η p.2
   (N:ℂ)^(s+t)*WF s t*(prs q s t - dC q*PF q (s+t) -
     signedH q s t*kernel q s t)
 let IrL:ℂ :=
   (∑ q ∈ Ql,if hq:q=0 then 0 else ∫ p:ℝ×ℝ,@residFn q ⟨hq⟩ p) /
     (((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ)
 have hmain_int_q (q:ℕ) (hq:q ∈ Qa):Integrable (mInt q):=by
   have hq3:=(mem_filter.mp hq).2
   have hqd:=Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
   have hs:Integrable (fun y:ℝ =>
       ((N:ℂ)/q)^(zline y)*Km q (zline y)*((π/8:ℝ):ℂ)*mellin wFn (zline y+2)) :=
     (AlpogeRouteRatiosSqrtSingleConductorMainBound
       N q (by omega) hqd hNpos (2*η) (by linarith) (by linarith)).1
   exact (hs.const_mul (count q:ℂ)).congr
     (Eventually.of_forall fun _=>by dsimp only [mInt];ring)
 have hT_large_decomp :
     (∑ q ∈ Ql,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) =
       IrL+IdL+ImL+IfL:=by
   have hq_split (q:ℕ) (hq:q ∈ Ql) :
       T q =
         (if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,@residFn q ⟨hq0⟩ p)/(((2*π)^2:ℝ):ℂ) +
         (∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           dC q*PF q (ln η p.1+ln η p.2))/(((2*π)^2:ℝ):ℂ) +
         (N:ℂ)*((∫ y:ℝ,mInt q y)/((2*π:ℝ):ℂ)) +
         (N:ℂ)*((∫ p:ℝ×ℝ,let s:=ln η p.1;let t:=ln η p.2;let z:=s+t - 1
           (N:ℂ)^z*Gr s t*(dC q*(q:ℂ)^(-z)*Er q z)) /
           (((2*π)^2:ℝ):ℂ)):=by
     have hq0:q≠0:=(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'
     have hq3:3 ≤ q:=by have:=(mem_filter.mp hq).2;omega
     letI:NeZero q:=⟨hq0⟩
     rw [dif_neg hq0]
     have hinv:=AlpogeRouteRatiosSqrtPrimitiveMellinInversion hGRH N q hN2 hq3 η hη0 hη1
     have hTq:T q=(∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2) *
         WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)) /
         (((2*π)^2:ℝ):ℂ):=by
       dsimp only [T]
       rw [show (fun p:ℕ×ℕ=>(wt N p:ℂ)*(if hq':q=0 then 0 else @cf q ⟨hq'⟩ p)) =
           fun p=>(wt N p:ℂ)*cf q p by funext p;rw [dif_neg hq0]]
       exact hinv.2.2.symm
     have hinv_int:Integrable (fun p:ℝ×ℝ =>
         (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           prs q (ln η p.1) (ln η p.2)):=hinv.1
     have hi_dir:=dirParI N q hNpos hη0 hη1
     have hi_main:=rMainI N q hNpos hq3 hη0 hη1
     have hi_rpar:=rParI N q hNpos hq3 hη0 hη1
     have hi_res:Integrable (residFn q) :=
       (((hinv_int.sub hi_dir).sub hi_main).sub hi_rpar).congr (Eventually.of_forall fun p=>by
         dsimp only [residFn,Pi.sub_apply];rw [parity_decomposition q (ln η p.1) (ln η p.2)];ring)
     have hadd_pt:(fun p:ℝ×ℝ=>(N:ℂ)^(ln η p.1+ln η p.2) *
         WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2))=fun p =>
         ((residFn q p+(N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           dC q*PF q (ln η p.1+ln η p.2)) +
           (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
             (count q:ℂ)*core q (ln η p.1) (ln η p.2)) +
           (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
             deltaMain q (ln η p.1) (ln η p.2):=by
       funext p;dsimp only [residFn]
       rw [parity_decomposition q (ln η p.1) (ln η p.2)];ring
     have hrpar_eq:(∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2) *
         WF (ln η p.1) (ln η p.2)*deltaMain q (ln η p.1) (ln η p.2)) =
         (N:ℂ)*(∫ p:ℝ×ℝ,let s:=ln η p.1;let t:=ln η p.2;let z:=s+t - 1
           (N:ℂ)^z*Gr s t*(dC q*(q:ℂ)^(-z)*Er q z)):=by
       rw [← integral_const_mul]
       refine integral_congr_ae (Eventually.of_forall fun p=>?_)
       dsimp only
       rw [cpow1 hNpos,mul_assoc,mul_assoc,
         W_dMain q hη0 hη1 (ln η p.1) (ln η p.2) (ln_re _ _) (ln_re _ _)];ring
     have hi12:Integrable (fun p:ℝ×ℝ=>residFn q p +
         (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           dC q*PF q (ln η p.1+ln η p.2)):=hi_res.add hi_dir
     have hi123:Integrable (fun p:ℝ×ℝ=>(residFn q p +
         (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           dC q*PF q (ln η p.1+ln η p.2)) +
         (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           (count q:ℂ)*core q (ln η p.1) (ln η p.2)) :=
       hi12.add hi_main
     rw [hTq,hadd_pt,integral_add hi123 hi_rpar,
       integral_add hi12 hi_main,integral_add hi_res hi_dir,add_div,add_div,add_div,
       rMainB N q hN2 hq3 hη0 hη1,hrpar_eq,mul_div_assoc]
   have hNC:(N:ℂ)≠0:=by exact_mod_cast hNpos.ne'
   rw [sum_congr rfl hq_split,sum_add_distrib,sum_add_distrib,
     sum_add_distrib,add_div,add_div,add_div]
   congr 1
   · congr 1
     · congr 1
       · rw [← sum_div,div_div];dsimp only [IrL];congr 1;push_cast;ring
       · rw [← sum_div,← integral_finsetSum _ (fun q _=>dirParI N q hNpos hη0 hη1),
           div_div]
         dsimp only [IdL,g_dir]
         congr 1
         · refine integral_congr_ae (Eventually.of_forall fun p=>?_)
           dsimp only;rw [mul_sum];exact sum_congr rfl fun _ _=>by ring
         · push_cast;ring
     · rw [← mul_sum,← sum_div,
         ← integral_finsetSum _ (fun q hq=>hmain_int_q q (hQ_union ▸ Finset.mem_union_right Qs hq))]
       dsimp only [ImL];push_cast
       field_simp [hNC,hφC,h2piC]
   · rw [← mul_sum,← sum_div,
       ← integral_finsetSum _ (fun q hq=>rParGI N q hNpos (by have:=(mem_filter.mp hq).2;omega) hη0 hη1)]
     dsimp only [IfL,g_refl]
     rw [show (∫ p:ℝ×ℝ,∑ q ∈ Ql,let s:=ln η p.1;let t:=ln η p.2;let z:=s+t - 1
         (N:ℂ)^z*Gr s t*(dC q*(q:ℂ)^(-z)*Er q z)) =
         ∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2 - 1)*Gr (ln η p.1) (ln η p.2) *
         (∑ q ∈ Ql,dC q*(q:ℂ)^(-(ln η p.1+ln η p.2 - 1)) *
           Er q (ln η p.1+ln η p.2 - 1)) from
       integral_congr_ae (Eventually.of_forall fun p=>(mul_sum _ _ _).symm)]
     push_cast;field_simp [hNC,hφC,h2piC]
 have hmain_proj:=AlpogeRouteRatiosSqrtMainContourProjection
   N hN2 hEven (2*η) (by linarith) (by linarith)
 have hmain_small:=AlpogeRouteRatiosSqrtSmallConductorMainBudget
   N hN (2*η) (by linarith) (by linarith)
 let ImS:ℂ:=(∫ y:ℝ,∑ q ∈ Qs,mInt q y)/(((N.totient:ℝ)*(2*π):ℝ):ℂ)
 let ImA:ℂ:=(∫ y:ℝ,∑ q ∈ Qa,mInt q y)/(((N.totient:ℝ)*(2*π):ℝ):ℂ)
 have hmain_split:ImA=ImS+ImL:=by
   dsimp only [ImA,ImS,ImL]
   rw [← add_div,← integral_add
     (integrable_finsetSum Qs fun q hq=>hmain_int_q q (hQ_union ▸ Finset.mem_union_left Ql hq))
     (integrable_finsetSum Ql fun q hq=>hmain_int_q q (hQ_union ▸ Finset.mem_union_right Qs hq))]
   congr 1;exact integral_congr_ae (Eventually.of_forall fun _=>by dsimp only;rw [← hQ_union,sum_union hQ_disj])
 have hmain_eq_SS:ImA+((SS_sum/(N.totient:ℝ):ℝ):ℂ)=((SSf N*(π/8):ℝ):ℂ):=by
   have hproj_div:=congrArg (fun z:ℂ=>z/(N.totient:ℂ)) hmain_proj.2.2
   dsimp only at hproj_div;rw [add_div] at hproj_div
   have hrhs:((((N.totient:ℝ)*SSf N*(π/8):ℝ):ℂ))/(N.totient:ℂ) =
       ((SSf N*(π/8):ℝ):ℂ):=by push_cast;field_simp [hφC]
   have hlhs1:((∫ y:ℝ,(∑ q ∈ Qa,(count q:ℂ)*((N:ℂ)/q)^(zline y)*Km q (zline y)) *
       ((π/8:ℝ):ℂ)*mellin wFn (zline y+2))/((2*π:ℝ):ℂ))/(N.totient:ℂ)=ImA:=by
     dsimp only [ImA]
     rw [show (fun y:ℝ=>(∑ q ∈ Qa,(count q:ℂ)*((N:ℂ)/q)^(zline y)*Km q (zline y)) *
         ((π/8:ℝ):ℂ)*mellin wFn (zline y+2))=fun y=>∑ q ∈ Qa,mInt q y by
       funext y;rw [sum_mul,sum_mul],div_div]
     congr 1;push_cast;ring
   have hSS_cast:((SS_sum:ℝ):ℂ) =
       ∑' h:ℕ,if 0 < h ∧ Even h then (SSf h:ℂ)*(Fr ((h:ℝ)/N):ℂ) else 0:=by
     dsimp only [SS_sum];rw [ofReal_tsum]
     refine tsum_congr fun h=>?_;split_ifs <;> simp only [ofReal_mul,ofReal_zero]
   rw [← hlhs1,← show ((SS_sum:ℝ):ℂ)/(N.totient:ℂ)=((SS_sum/(N.totient:ℝ):ℝ):ℂ) by push_cast;rfl,
     hSS_cast,← hrhs]
   exact hproj_div
 have hmain_small_norm:‖ImS‖ ≤ 1/256:=by
   dsimp only [ImS]
   rw [show (fun y:ℝ=>∑ q ∈ Qs,mInt q y)=fun y =>
       (∑ q ∈ Qs,(count q:ℂ)*((N:ℂ)/q)^(zline y)*Km q (zline y)) *
         ((π/8:ℝ):ℂ)*mellin wFn (zline y+2) by funext y;rw [sum_mul,sum_mul]]
   exact hmain_small.2
 have hdir_all:=AlpogeRouteRatiosSqrtDirectParityDiagonal N hN η hη0 hη1
 have hpar_small:=AlpogeRouteRatiosSqrtSmallConductorParityBudget N hN (2*η) (by linarith) (by linarith)
 have hrefl_all:=AlpogeRouteRatiosSqrtReflectedParityEndpoint N hN (2*η) (by linarith) (by linarith)
 have hline_half (x:ℝ):(((1+2*η)/2:ℝ):ℂ)+(x:ℂ)*I=ln η x:=by
   unfold ln;congr 2;ring
 have hI_dir_norm:‖IdL‖ ≤ 1/2^18+1/4096:=by
   have hi_S (S:Finset ℕ):Integrable (g_dir S) :=
     (integrable_finsetSum S fun q _=>dirParI N q hNpos hη0 hη1).congr
       (Eventually.of_forall fun p=>by dsimp only [g_dir];rw [mul_sum];exact sum_congr rfl fun _ _=>by ring)
   have hI_eq:IdL =
       (∫ p:ℝ×ℝ,g_dir Qa p)/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ) -
       (∫ p:ℝ×ℝ,g_dir Qs p)/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ):=by
     dsimp only [IdL]
     rw [show g_dir Ql=fun p=>g_dir Qa p - g_dir Qs p by
       funext p;dsimp only [g_dir];rw [← hQ_union,sum_union hQ_disj];ring,
       integral_sub (hi_S Qa) (hi_S Qs),sub_div]
   rw [hI_eq]
   refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
   · have hall:(∫ p:ℝ×ℝ,g_dir Qa p)/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ) =
         (∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           (∑ q ∈ Qa,(((moebius q:ℝ) +
             if 2 ∣ q then (moebius (q/2):ℝ) else 0:ℝ):ℂ) *
             PF q (ln η p.1+ln η p.2)))/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ):=by
       congr 1;refine integral_congr_ae (Eventually.of_forall fun p=>?_)
       dsimp only [g_dir];congr 1
       refine sum_congr rfl fun q _=>by congr 1;unfold dC;push_cast;split_ifs <;> simp
     have hdir_eq:(∫ p:ℝ×ℝ,(N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           (∑ q ∈ Qa,(((moebius q:ℝ) +
             if 2 ∣ q then (moebius (q/2):ℝ) else 0:ℝ):ℂ) *
             PF q (ln η p.1+ln η p.2)))/(((N:ℝ)*(N.totient:ℝ)*(2*π)^2:ℝ):ℂ)=_ :=
       hdir_all.2.1
     rw [hall,hdir_eq,norm_neg,norm_real,norm_of_nonneg hdir_all.2.2.1];exact hdir_all.2.2.2
   · have hsm:(∫ p:ℝ×ℝ,g_dir Qs p)=∫ p:ℝ×ℝ,
         let s:=(((1+2*η)/2:ℝ):ℂ)+(p.1:ℂ)*I
         let t:=(((1+2*η)/2:ℝ):ℂ)+(p.2:ℂ)*I
         (N:ℂ)^(s+t)*WF s t*(∑ q ∈ Qs,dC q*PF q (s+t)) :=
       integral_congr_ae (Eventually.of_forall fun _=>by dsimp only [g_dir];simp_rw [hline_half])
     rw [hsm];exact hpar_small.2.2.1
 have hI_refl_norm:‖IfL‖ ≤ 3/32+1/4096:=by
   have hi_S (S:Finset ℕ) (hS:∀ q ∈ S,3 ≤ q):Integrable (g_refl S) :=
     (integrable_finsetSum S fun q hq=>rParGI N q hNpos (hS q hq) hη0 hη1).congr
       (Eventually.of_forall fun _=>(mul_sum _ _ _).symm)
   have hI_eq:IfL =
       (∫ p:ℝ×ℝ,g_refl Qa p)/(((N.totient:ℝ)*(2*π)^2:ℝ):ℂ) -
       (∫ p:ℝ×ℝ,g_refl Qs p)/(((N.totient:ℝ)*(2*π)^2:ℝ):ℂ):=by
     dsimp only [IfL]
     rw [show g_refl Ql=fun p=>g_refl Qa p - g_refl Qs p by
       funext p;dsimp only [g_refl];rw [← hQ_union,sum_union hQ_disj];ring,
       integral_sub (hi_S Qa fun _ hq=>(mem_filter.mp hq).2)
         (hi_S Qs fun _ hq=>(mem_filter.mp hq).2.1),sub_div]
   rw [hI_eq]
   refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
   · rw [show (∫ p:ℝ×ℝ,g_refl Qa p)=∫ p:ℝ×ℝ,
         let s:=(((1+2*η)/2:ℝ):ℂ)+(p.1:ℂ)*I
         let t:=(((1+2*η)/2:ℝ):ℂ)+(p.2:ℂ)*I
         let z:=s+t - 1
         (N:ℂ)^z*(∑ q ∈ Qa,dC q*(q:ℂ)^(-z)*Er q z)*Gr s t from
       integral_congr_ae (Eventually.of_forall fun _=>by dsimp only [g_refl];simp_rw [hline_half];ring)]
     exact hrefl_all
   · rw [show (∫ p:ℝ×ℝ,g_refl Qs p)=∫ p:ℝ×ℝ,
         let s:=(((1+2*η)/2:ℝ):ℂ)+(p.1:ℂ)*I
         let t:=(((1+2*η)/2:ℝ):ℂ)+(p.2:ℂ)*I
         let z:=s+t - 1
         (N:ℂ)^z*Gr s t*(∑ q ∈ Qs,dC q*(q:ℂ)^(-z)*Er q z) from
       integral_congr_ae (Eventually.of_forall fun _=>by dsimp only [g_refl];simp_rw [hline_half])]
     exact hpar_small.2.2.2
 have hI_resid_norm:‖IrL‖ ≤ 3/32+1/64:=by
   have hext2:=AlpogeRouteRatiosSqrtDirectParityExterior η hη0 hη1 N hN
   let boxInt:ℕ → ℝ:=fun q=>if hq0:q=0 then 0 else
     letI:NeZero q:=⟨hq0⟩
     ∫ p:ℝ×ℝ in {p:ℝ×ℝ | |p.1| ≤ HF q ∧ |p.2| ≤ HF q},
       ‖deriv (fun v:ℂ=>deriv (fun u:ℂ=>FB q (ln η p.1) (ln η p.2) u v) 0) 0‖
   let ext1:ℕ → ℝ:=fun q=>if hq0:q=0 then 0 else
     letI:NeZero q:=⟨hq0⟩
     ∫ p:ℝ×ℝ in {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|},
       ‖WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)‖ +
       ‖WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
         kernel q (ln η p.1) (ln η p.2)‖
   let ext2:ℕ → ℝ:=fun q =>
     ∫ p:ℝ×ℝ in {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|},
       ‖WF (ln η p.1) (ln η p.2)*dC q*PF q (ln η p.1+ln η p.2)‖
   have hq_resid (q:ℕ) (hq:q ∈ Ql) :
       ‖if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,@residFn q ⟨hq0⟩ p‖ ≤
         (N:ℝ)^(1+2*η)*(boxInt q+ext1 q+ext2 q):=by
     have hq0:q≠0:=(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'
     have hq3:3 ≤ q:=by have:=(mem_filter.mp hq).2;omega
     letI:NeZero q:=⟨hq0⟩
     dsimp only [boxInt,ext1,ext2]
     rw [dif_neg hq0,dif_neg hq0,dif_neg hq0]
     let B:Set (ℝ×ℝ):={p:ℝ×ℝ | |p.1| ≤ HF q ∧ |p.2| ≤ HF q}
     have hBm:MeasurableSet B :=
       (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
         (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
     have hBc:Bᶜ={p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|}:=by
       ext p;simp only [B,mem_compl_iff,mem_setOf_eq,not_and_or,not_le]
     have hinv_int:Integrable (fun p:ℝ×ℝ =>
         (N:ℂ)^(ln η p.1+ln η p.2)*WF (ln η p.1) (ln η p.2) *
           prs q (ln η p.1) (ln η p.2)) :=
       (AlpogeRouteRatiosSqrtPrimitiveMellinInversion hGRH N q hN2 hq3 η hη0 hη1).1
     have hi_res:Integrable (residFn q) :=
       (((hinv_int.sub (dirParI N q hNpos hη0 hη1)).sub
         (rMainI N q hNpos hq3 hη0 hη1)).sub
         (rParI N q hNpos hq3 hη0 hη1)).congr (Eventually.of_forall fun p=>by
           dsimp only [residFn,Pi.sub_apply];rw [parity_decomposition q (ln η p.1) (ln η p.2)];ring)
     have hnorm_pt (p:ℝ×ℝ) :
         ‖residFn q p‖=(N:ℝ)^(1+2*η) *
           ‖WF (ln η p.1) (ln η p.2) *
             (prs q (ln η p.1) (ln η p.2) - dC q*PF q (ln η p.1+ln η p.2) -
               signedH q (ln η p.1) (ln η p.2) *
                 kernel q (ln η p.1) (ln η p.2))‖:=by
       dsimp only [residFn]
       rw [mul_assoc,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hNR]
       congr 2;simp only [add_re,ln_re];ring
     have hbox_eq:(∫ p:ℝ×ℝ in B,‖residFn q p‖) =
         (N:ℝ)^(1+2*η)*∫ p:ℝ×ℝ in B,
           ‖deriv (fun v:ℂ=>deriv (fun u:ℂ=>FB q (ln η p.1) (ln η p.2) u v) 0) 0‖:=by
       rw [← integral_const_mul]
       exact setIntegral_congr_fun hBm fun p _=>by
         rw [hnorm_pt p,FB_mix hGRH q hq3 hη0 hη1 (ln η p.1) (ln η p.2) (ln_re _ _) (ln_re _ _)]
     have hi_act_noN:Integrable (fun p:ℝ×ℝ =>
         ‖WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)‖) :=
       (hinv_int.norm.const_mul (((N:ℝ)^(1+2*η))⁻¹)).congr (Eventually.of_forall fun p=>by
         dsimp only
         rw [mul_assoc,norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hNR,
           show (ln η p.1+ln η p.2).re=1+2*η by simp only [add_re,ln_re];ring,
           inv_mul_cancel_left₀ (rpow_pos_of_pos hNR _).ne'])
     have hi_rtot:=(rTot0I q hq3 hη0 hη1).norm
     have hi_dir:=(dirPar0I q hη0 hη1).norm
     have hi_ar:Integrable (fun p:ℝ×ℝ =>
         ‖WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)‖ +
         ‖WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
           kernel q (ln η p.1) (ln η p.2)‖):=hi_act_noN.add hi_rtot
     have hext_le:(∫ p:ℝ×ℝ in Bᶜ,‖residFn q p‖) ≤
         (N:ℝ)^(1+2*η)*((∫ p:ℝ×ℝ in Bᶜ,
             ‖WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2)‖ +
             ‖WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
               kernel q (ln η p.1) (ln η p.2)‖) +
           ∫ p:ℝ×ℝ in Bᶜ,‖WF (ln η p.1) (ln η p.2)*dC q*PF q (ln η p.1+ln η p.2)‖):=by
       rw [← integral_add hi_ar.integrableOn hi_dir.integrableOn,← integral_const_mul]
       refine setIntegral_mono_on hi_res.norm.integrableOn
         ((hi_ar.add hi_dir).const_mul _).integrableOn hBm.compl fun p _=>?_
       rw [hnorm_pt p]
       refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hNR.le _)
       have htri:WF (ln η p.1) (ln η p.2) *
           (prs q (ln η p.1) (ln η p.2) - dC q*PF q (ln η p.1+ln η p.2) -
             signedH q (ln η p.1) (ln η p.2)*kernel q (ln η p.1) (ln η p.2)) =
           (WF (ln η p.1) (ln η p.2)*prs q (ln η p.1) (ln η p.2) -
             WF (ln η p.1) (ln η p.2)*signedH q (ln η p.1) (ln η p.2) *
               kernel q (ln η p.1) (ln η p.2)) -
             WF (ln η p.1) (ln η p.2)*dC q*PF q (ln η p.1+ln η p.2):=by ring
       rw [htri];exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     rw [← integral_add_compl hBm hi_res]
     have hnb1:=norm_integral_le_integral_norm (f:=residFn q) (μ:=volume.restrict B)
     have hnb2:=norm_integral_le_integral_norm (f:=residFn q) (μ:=volume.restrict Bᶜ)
     have htot:=(norm_add_le _ _).trans (add_le_add hnb1 hnb2)
     rw [hbox_eq] at htot
     refine htot.trans ((add_le_add le_rfl hext_le).trans_eq ?_)
     rw [hBc];dsimp only [B];ring
   have hden_r:0 < (N:ℝ)*(N.totient:ℝ)*(2*π)^2:=by positivity
   have hpow_div:(N:ℝ)^(1+2*η)/((N:ℝ)*(N.totient:ℝ)*(2*π)^2) =
       ((N:ℝ)^(2*η)/(N.totient:ℝ))/(2*π)^2:=by
     rw [rpow_add hNR,rpow_one];field_simp [hNR.ne',hφR.ne',h2pi_pos.ne']
   have hsub_large:Ql ⊆ Qa:=fun _ hq=>hQ_union ▸ Finset.mem_union_right Qs hq
   have hmeas_ext (q:ℕ):MeasurableSet {p:ℝ×ℝ | HF q < |p.1| ∨ HF q < |p.2|} :=
     (measurableSet_lt measurable_const (continuous_abs.comp continuous_fst).measurable).union
       (measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable)
   have hext1_large:(N:ℝ)^(2*η)/(N.totient:ℝ)*(∑ q ∈ Ql,ext1 q) ≤ (2:ℝ)^(-90:ℝ)/η^2 :=
     (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_large fun q _ _=>by
       dsimp only [ext1];split_ifs
       · exact le_rfl
       · exact setIntegral_nonneg (hmeas_ext q) fun _ _=>add_nonneg (norm_nonneg _) (norm_nonneg _))
       (by positivity)).trans (melExtLe η hη0 hη1 N hN)
   have hext2_large:(N:ℝ)^(2*η)/(N.totient:ℝ)*(∑ q ∈ Ql,ext2 q) ≤ (2:ℝ)^(-90:ℝ)/η^3 :=
     (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_large fun q _ _ =>
       setIntegral_nonneg (hmeas_ext q) fun _ _=>norm_nonneg _) (by positivity)).trans hext2
   have hsum_all:(N:ℝ)^(2*η)/(N.totient:ℝ)*(∑ q ∈ Ql,(boxInt q+ext1 q+ext2 q)) ≤
       3/32+1/64:=by
     rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
     have hbox_le:(N:ℝ)^(2*η)/(N.totient:ℝ)*(∑ q ∈ Ql,boxInt q) ≤ 3/32:=hC_large
     linarith
   dsimp only [IrL]
   rw [norm_div,norm_real,norm_of_nonneg hden_r.le]
   calc
     ‖∑ q ∈ Ql,if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,@residFn q ⟨hq0⟩ p‖ /
         ((N:ℝ)*(N.totient:ℝ)*(2*π)^2)
       ≤ (∑ q ∈ Ql,‖if hq0:q=0 then 0 else ∫ p:ℝ×ℝ,@residFn q ⟨hq0⟩ p‖) /
           ((N:ℝ)*(N.totient:ℝ)*(2*π)^2) :=
         div_le_div_of_nonneg_right (norm_sum_le _ _) hden_r.le
     _ ≤ (∑ q ∈ Ql,(N:ℝ)^(1+2*η)*(boxInt q+ext1 q+ext2 q)) /
           ((N:ℝ)*(N.totient:ℝ)*(2*π)^2) :=
         div_le_div_of_nonneg_right (sum_le_sum hq_resid) hden_r.le
     _=((N:ℝ)^(2*η)/(N.totient:ℝ)*(∑ q ∈ Ql,(boxInt q+ext1 q+ext2 q))) /
           (2*π)^2:=by
         rw [← mul_sum,mul_div_right_comm,hpow_div,div_mul_eq_mul_div]
     _ ≤ (3/32+1/64)/(2*π)^2:=div_le_div_of_nonneg_right hsum_all (by positivity)
     _ ≤ 3/32+1/64:=div_le_self (by norm_num) h2pi2_ge
 have htotal_eq :
     (∑ q ∈ N.divisors,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) =
       T 1/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) +
       (∑ q ∈ Qs,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ) +
       IrL+IdL+ImL+IfL:=by
   rw [hdiv_split T,hT2,add_zero,add_div,add_div,hT_large_decomp];ring
 have hmain_re:ImL.re+SS_sum/(N.totient:ℝ)=SSf N*(π/8) - ImS.re:=by
   have hre:=congrArg Complex.re hmain_eq_SS
   rw [hmain_split,add_re,add_re,ofReal_re,ofReal_re] at hre
   linarith
 have htot_re :
     ((∑ q ∈ N.divisors,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)).re =
       (T 1/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)).re +
       ((∑ q ∈ Qs,T q)/(((N:ℝ)*(N.totient:ℝ):ℝ):ℂ)).re +
       IrL.re+IdL.re+ImL.re+IfL.re:=by
   rw [htotal_eq];simp only [add_re]
 have h1:=(abs_le.mp hT1_err).1
 have h2:=(abs_le.mp hpole_err).2
 have h3:=(abs_le.mp ((abs_re_le_norm _).trans hT_small_norm)).1
 have h4:=(abs_le.mp ((abs_re_le_norm _).trans hmain_small_norm)).2
 have h5:=(abs_le.mp ((abs_re_le_norm _).trans hI_dir_norm)).1
 have h6:=(abs_le.mp ((abs_re_le_norm _).trans hI_refl_norm)).1
 have h7:=(abs_le.mp ((abs_re_le_norm _).trans hI_resid_norm)).1
 change SSf N*(π/8) -
     (∑ m ∈ Finset.range (N+1),
       (Real.sqrt (m:ℝ)*vonMangoldt m) *
       (Real.sqrt ((N - m:ℕ):ℝ)*vonMangoldt (N - m)))/(N:ℝ)^2 ≤ 3/8
 linarith
