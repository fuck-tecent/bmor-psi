import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part010PowerWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part033SignedProfileDerivative
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices

-- HeckeCongruenceSlice
section
open Matrix Real Finset
open scoped Classical
namespace YoungWu

abbrev HurwitzCyclicMatrix (p:ℕ):=HurwitzHeckeIntegralLayer (p^2) p

def hurwitzHeckeOffPair {p:ℕ} (A:HurwitzCyclicMatrix p):ℤ×ℤ:=(A.val 0 1,A.val 1 0)

def hurwitzHeckeSliceCondition (p q:ℕ) (z:ℤ×ℤ):Prop:=
  if q=p then (z.1=0 ∨ z.2=0) ∧ z≠(0,0) else (z.1:ZMod q)*z.2= -(p:ZMod q)^2

private theorem determinant {p:ℕ} (A:HurwitzCyclicMatrix p):
    A.val 0 0*A.val 1 1-A.val 0 1*A.val 1 0=(p:ℤ)^2:=by
  simpa only [Matrix.det_fin_two,Nat.cast_pow] using A.2.1

private theorem prime_not_div {p q:ℕ} (qp:0<q) (qu:q<2*p) (ne:q≠p):¬p∣q:=by
  rintro ⟨m,eq⟩
  by_cases mz:m=0
  · simp [mz] at eq;omega
  by_cases mo:m=1
  · simp [mo] at eq;exact ne eq
  have ge:2 ≤ m:=by omega
  nlinarith only [Nat.mul_le_mul_left p ge,eq,qu]

private theorem congr_dvd (p q:ℕ) (b c:ℤ):
    (b:ZMod q)*c= -(p:ZMod q)^2 ↔ (q:ℤ)∣(p:ℤ)^2+b*c:=by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast]
  constructor <;> intro h <;> linear_combination h

theorem hurwitz_hecke_slice_exists {p q:ℕ} [Fact p.Prime] (qp:0<q) (qu:q<2*p) (z:ℤ×ℤ)
    (bp:z.1.natAbs<p) (cp:z.2.natAbs<p):
    hurwitzHeckeSliceCondition p q z ↔ ∃ A:HurwitzCyclicMatrix p,A.val 1 1=(q:ℤ) ∧ hurwitzHeckeOffPair A=z:=by
  rcases z with ⟨b,c⟩
  constructor
  · intro h
    have dv:(q:ℤ)∣(p:ℤ)^2+b*c:=by
      by_cases eq:q=p
      · subst q
        have axes:(b=0 ∨ c=0) ∧ (b,c)≠(0,0):=by simpa [hurwitzHeckeSliceCondition] using h
        rw [mul_eq_zero.mpr axes.1,add_zero,pow_two];exact dvd_mul_right _ _
      · apply (congr_dvd _ _ _ _).mp;simpa [hurwitzHeckeSliceCondition,eq] using h
    let a:=((p:ℤ)^2+b*c)/q
    have ad:a*(q:ℤ)=(p:ℤ)^2+b*c:=Int.ediv_mul_cancel dv
    let B:HurwitzIntMatrix:=!![a,b;c,(q:ℤ)]
    have det:B.det=((p^2:ℕ):ℤ):=by rw [Matrix.det_fin_two_of,Nat.cast_pow];linarith
    have primitive:¬∀i j,(p:ℤ)∣B i j:=by
      intro all
      by_cases eq:q=p
      · subst q
        have n:(b,c)≠(0,0):=by
          have axes:(b=0 ∨ c=0) ∧ (b,c)≠(0,0):=by simpa [hurwitzHeckeSliceCondition] using h
          exact axes.2
        exact n (Prod.ext (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (all 0 1) (by simpa [B] using bp))
          (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (all 1 0) (by simpa [B] using cp)))
      · exact prime_not_div qp qu eq (Int.natCast_dvd_natCast.mp (all 1 1))
    exact ⟨⟨B,det,Or.inr primitive⟩,rfl,rfl⟩
  · rintro ⟨A,eq,bc⟩
    have eb:A.val 0 1=b:=congrArg Prod.fst bc
    have ec:A.val 1 0=c:=congrArg Prod.snd bc
    have d:=determinant A
    rw [eq,eb,ec] at d
    by_cases same:q=p
    · subst q
      have axes:=hurwitz_hecke_scalar_slice d bp cp
      have np:=A.2.2.resolve_left (Fact.out:p.Prime).ne_zero
      have zz:(b,c)≠(0,0):=by
        intro eq0
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq0
        apply np;intro i j;fin_cases i <;> fin_cases j
        · exact axes.1.symm ▸ dvd_refl (p:ℤ)
        · exact eb.symm ▸ dvd_zero (p:ℤ)
        · exact ec.symm ▸ dvd_zero (p:ℤ)
        · exact eq.symm ▸ dvd_refl (p:ℤ)
      simpa only [hurwitzHeckeSliceCondition,ite_true] using And.intro axes.2 zz
    · rw [hurwitzHeckeSliceCondition,ite_eq_right same,congr_dvd]
      exact ⟨A.val 0 0,by linear_combination -d⟩

theorem hurwitz_hecke_slice_unique {p q:ℕ} (qp:0<q) {A B:HurwitzCyclicMatrix p}
    (ad:A.val 1 1=q) (bd:B.val 1 1=q) (bc:hurwitzHeckeOffPair A=hurwitzHeckeOffPair B):A=B:=by
  have eb:A.val 0 1=B.val 0 1:=congrArg Prod.fst bc
  have ec:A.val 1 0=B.val 1 0:=congrArg Prod.snd bc
  have a:=determinant A;have b:=determinant B
  rw [ad,eb,ec] at a;rw [bd] at b
  have tl:=mul_right_cancel₀ (b:=(q:ℤ)) (by exact_mod_cast qp.ne') (show A.val 0 0*q=B.val 0 0*q by linarith only [a,b])
  apply Subtype.ext;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j
  exact tl
  exact eb
  exact ec
  exact ad.trans bd.symm

theorem hurwitz_hecke_slice_chart {p q:ℕ} [Fact p.Prime] (qp:0<q) (A:HurwitzCyclicMatrix p) (eq:A.val 1 1=q):
    hurwitzHeckeUnitMatrix (sq_pos_of_pos (Fact.out:p.Prime).pos) A=
    hurwitzMatrixChart ((A.val 1 0:ℝ)/p,(q:ℝ)/p) ((A.val 0 1:ℝ)/p):=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have qq:0<(q:ℝ):=Nat.cast_pos.mpr qp
  have sn:sqrt (((p^2:ℕ):ℝ))=(p:ℝ):=by rw [Nat.cast_pow,sqrt_sq pp.le]
  have ent (i j:Fin 2):(hurwitzHeckeUnitMatrix (sq_pos_of_pos (Fact.out:p.Prime).pos) A).val i j=(A.val i j:ℝ)/p:=by
    change (sqrt (((p^2:ℕ):ℝ)))⁻¹*(A.val i j:ℝ)=_
    rw [sn,div_eq_mul_inv,mul_comm]
  have dh:((A.val 0 0:ℝ)*(q:ℝ)-(A.val 0 1:ℝ)*(A.val 1 0:ℝ))=(p:ℝ)^2:=by
    have d:=determinant A;rw [eq] at d;exact_mod_cast d
  rw [hurwitz_matrix_chart_basic _ _ _ (div_pos qq pp).ne']
  apply Subtype.ext;apply Matrix.ext;intro i j
  rw [ent]
  fin_cases i <;> fin_cases j <;> dsimp [hurwitzHaarRowChart]
  · field_simp;linear_combination dh
  · change (A.val 1 1:ℝ)/p=q/p;rw [eq,Int.cast_natCast]

end YoungWu
end

-- HeckeCorrelationCompletion
section
open Real Matrix Finset MeasureTheory
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

noncomputable def hurwitzHeckeOffInterval (p:ℕ) (α:ℝ):Finset ℤ:=
  Icc ⌈-(4*α*p)⌉ ⌊4*α*p⌋

noncomputable def hurwitzHeckeOffBox (p:ℕ) (α β:ℝ):Finset (ℤ×ℤ):=
  hurwitzHeckeOffInterval p α ×ˢ hurwitzHeckeOffInterval p β

private theorem interval_mem (p:ℕ) (α:ℝ) (b:ℤ):
    b∈hurwitzHeckeOffInterval p α ↔ |(b:ℝ)|≤4*α*p:=by
  rw [hurwitzHeckeOffInterval,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

private theorem small_off {p:ℕ} [Fact p.Prime] {α:ℝ} (sm:α≤1/8) {b:ℤ}
    (hw:|(b:ℝ)|≤4*α*p):b.natAbs<p:=by
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have l: |(b:ℝ)|<(p:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_right sm pp.le,pp,hw]
  have e:(b.natAbs:ℝ)=|(b:ℝ)|:=by simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun x:ℤ=>(x:ℝ)) (Int.natCast_natAbs b)
  rw [←e] at l;exact_mod_cast l

noncomputable def hurwitzHeckeSliceWeight {M:Type*} (F:HurwitzRealSL→M) (p q:ℕ) (z:ℤ×ℤ):M:=
  F (hurwitzMatrixChart ((z.2:ℝ)/p,(q:ℝ)/p) ((z.1:ℝ)/p))

theorem hurwitz_hecke_cyclic_chart_sum {M:Type*} [AddCommMonoid M] (p:ℕ) [Fact p.Prime]
    {α β η:ℝ} (as_:α≤1/8) (bs:β≤1/8) (es:η≤1/8) (F:HurwitzRealSL→M)
    (supp:∀A:HurwitzCyclicMatrix p,F (hurwitzHeckeUnitMatrix (sq_pos_of_pos (Fact.out:p.Prime).pos) A)≠0 →
       A∈hurwitzHeckeCorrelationWindow (p^2) p α β η):
    (∑A∈hurwitzHeckeCorrelationWindow (p^2) p α β η,F (hurwitzHeckeUnitMatrix (sq_pos_of_pos (Fact.out:p.Prime).pos) A))=
      ∑q∈Ico 1 (2*p),∑z∈hurwitzHeckeOffBox p α β,
        if hurwitzHeckeSliceCondition p q z then hurwitzHeckeSliceWeight F p q z else 0:=by
  classical
  let Q:Finset ℕ:=Ico 1 (2*p)
  let S:=hurwitzHeckeOffBox p α β
  let W:=hurwitzHeckeCorrelationWindow (p^2) p α β η
  let U:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
  let idx (A:HurwitzCyclicMatrix p):ℕ×(ℤ×ℤ):=((A.val 1 1).toNat,hurwitzHeckeOffPair A)
  let V (y:ℕ×(ℤ×ℤ)):=if hurwitzHeckeSliceCondition p y.1 y.2 then hurwitzHeckeSliceWeight F p y.1 y.2 else 0
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have bound (A:HurwitzCyclicMatrix p) (h:A∈W):
       0<A.val 1 1 ∧ A.val 1 1<((2*p:ℕ):ℤ) ∧ hurwitzHeckeOffPair A∈S:=by
    have hw:=(hurwitz_hecke_window_mem A α β η).mp h
    simp only [Nat.cast_pow,sqrt_sq (Nat.cast_nonneg p)] at hw
    have d:=abs_le.mp hw.2.2.2
    have cap:=mul_le_mul_of_nonneg_right es pp.le
    have lo:0<(A.val 1 1:ℝ):=by nlinarith only [d.1,cap,pp]
    have hi:(A.val 1 1:ℝ)<2*(p:ℝ):=by nlinarith only [d.2,cap,pp]
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi,mem_product.mpr ⟨(interval_mem ..).mpr hw.2.1,(interval_mem ..).mpr hw.2.2.1⟩⟩
  have ij (A:HurwitzCyclicMatrix p) (h:A∈W):
      idx A∈Q×ˢS ∧ A.val 1 1=((idx A).1:ℤ):=by
    obtain ⟨lo,hi,off⟩:=bound A h
    have eq:Int.ofNat (A.val 1 1).toNat=A.val 1 1:=Int.toNat_of_nonneg lo.le
    exact ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨by dsimp [idx];omega,by dsimp [idx];omega⟩,off⟩,eq.symm⟩
  have phys (A:HurwitzCyclicMatrix p) (q:ℕ) (qp:0<q) (d:A.val 1 1=q):
      F (U A)=hurwitzHeckeSliceWeight F p q (hurwitzHeckeOffPair A):=
    congrArg F (hurwitz_hecke_slice_chart qp A d)
  have data (y:ℕ×(ℤ×ℤ)) (hy:y∈Q×ˢS):
      hurwitzHeckeSliceCondition p y.1 y.2 ↔ ∃A:HurwitzCyclicMatrix p,A.val 1 1=y.1 ∧ hurwitzHeckeOffPair A=y.2:=by
    have qm:=mem_Ico.mp (mem_product.mp hy).1
    have sm:=mem_product.mp (mem_product.mp hy).2
    exact hurwitz_hecke_slice_exists qm.1 qm.2 _ (small_off as_ ((interval_mem ..).mp sm.1)) (small_off bs ((interval_mem ..).mp sm.2))
  have reindex:(∑A∈W,F (U A))=∑y∈Q×ˢS,V y:=by
    apply sum_bij_ne_zero (fun A _ _=>idx A)
    · intro A h _;exact (ij A h).1
    · intro A ha _ B hb _ eq
      have f:=congrArg Prod.fst eq
      have d: A.val 1 1=((idx A).1:ℤ):=(ij A ha).2
      have d':B.val 1 1=((idx A).1:ℤ):=f.symm ▸ (ij B hb).2
      exact hurwitz_hecke_slice_unique (mem_Ico.mp (mem_product.mp (ij A ha).1).1).1 d d' (congrArg Prod.snd eq)
    · intro y hy nz
      have cond:hurwitzHeckeSliceCondition p y.1 y.2:=by by_contra no;exact nz (ite_eq_right no)
      obtain ⟨A,d,off⟩:=(data y hy).mp cond
      have match':idx A=y:=Prod.ext (by dsimp [idx];rw [d,Int.toNat_natCast]) off
      have eq:F (U A)=V y:=by rw [phys A y.1 (mem_Ico.mp (mem_product.mp hy).1).1 d,off];exact (ite_eq_left cond).symm
      exact ⟨A,supp A (eq.trans_ne nz),eq.trans_ne nz,match'⟩
    · intro A h _
      have m:=ij A h
      have cond:hurwitzHeckeSliceCondition p (idx A).1 (idx A).2:=(data _ m.1).mpr ⟨A,m.2,rfl⟩
      exact (phys A _ (mem_Ico.mp (mem_product.mp m.1).1).1 m.2).trans (ite_eq_left cond).symm
  exact reindex.trans (sum_product ..)

end YoungWu
end

-- HeckePhysicalCompletion
section
open Real Matrix Finset MeasureTheory
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit


noncomputable def hurwitzHeckeCompletedSlice (p q:ℕ) (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ):ℂ:=
  if eq:q=0 then 0 else
    letI : NeZero q:=⟨eq⟩
    if q=p then ∑z∈S, if (z.1=0 ∨ z.2=0) ∧ z≠(0,0) then w z else 0 else
      (∑r:ZMod q,∑s:ZMod q,hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S w) r s*
        estKloosterman r ((-(p:ZMod q)^2)*s))/(q:ℂ)^2

theorem hurwitz_hecke_slice_completion {p q:ℕ} [Fact p.Prime] (qp:0<q) (qu:q<2*p)
    (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ):
    (∑z∈S,if hurwitzHeckeSliceCondition p q z then w z else 0)=hurwitzHeckeCompletedSlice p q S w:=by
  let : NeZero q:=⟨qp.ne'⟩
  unfold hurwitzHeckeCompletedSlice
  rw [dite_eq_right qp.ne']
  by_cases e:q=p
  · simp [hurwitzHeckeSliceCondition,e]
  · rw [ite_eq_right e]
    have pu:IsUnit (p:ZMod q):=(ZMod.isUnit_iff_coprime ..).mpr ((Fact.out:p.Prime).coprime_iff_not_dvd.mpr (prime_not_div qp qu e))
    obtain ⟨u,hu⟩:IsUnit (-(p:ZMod q)^2):=(pu.pow 2).neg
    have out:=hurwitz_hecke_integer_completion u S w
    rw [hu] at out
    simp only [hurwitzHeckeSliceCondition,ite_eq_right e]
    apply (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr qp.ne'))).mpr
    exact (mul_comm ..).trans out

noncomputable def hurwitzHeckeCorrelationProfile (f:HurwitzRealSL→ℝ≥0∞) (g:HurwitzRealSL):ℂ:=
  ((∫⁻x,f (g*x)*f x ∂hurwitzProbabilityHaar).toReal:ℂ)

theorem hurwitz_hecke_physical_correlation_completion (p:ℕ) [Fact p.Prime] {α β η:ℝ}
    (a:α≤1/8) (b:β≤1/8) (e:η≤1/8) (ab:α*β≤η)
    {f:HurwitzRealSL→ℝ≥0∞} (supp:∀x,f x≠0→HurwitzHeckeEntryWindow α β η x):
    let C:=hurwitzHeckeCorrelationProfile f
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    (∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β η,C (A i))=
      ∑q∈Ico 1 (2*p),hurwitzHeckeCompletedSlice p q (hurwitzHeckeOffBox p α β) (hurwitzHeckeSliceWeight C p q):=by
  intro C A
  have cut (i:HurwitzCyclicMatrix p) (h:C (A i)≠0):i∈hurwitzHeckeCorrelationWindow (p^2) p α β η:=by
    apply (hurwitz_hecke_window_mem ..).mpr
    apply hurwitz_hecke_correlation_support _ i (by linarith : η≤1) ab supp hurwitzProbabilityHaar
    intro hz
    exact h (by change ((∫⁻x,f (A i*x)*f x ∂hurwitzProbabilityHaar).toReal:ℂ)=0;rw [hz];simp)
  have h:=hurwitz_hecke_cyclic_chart_sum p a b e C cut
  apply h.trans;apply sum_congr rfl;intro q hq
  exact hurwitz_hecke_slice_completion (mem_Ico.mp hq).1 (mem_Ico.mp hq).2 _ _

theorem hurwitz_hecke_exceptional_axis_sum {p:ℕ} [Fact p.Prime] {α β:ℝ} (a:0≤α) (b:0≤β)
    (w:ℤ×ℤ→ℂ):
    hurwitzHeckeCompletedSlice p p (hurwitzHeckeOffBox p α β) w=
      (∑x∈(hurwitzHeckeOffInterval p α).erase 0,w (x,0))+
      ∑y∈(hurwitzHeckeOffInterval p β).erase 0,w (0,y):=by
  classical
  let X:=hurwitzHeckeOffInterval p α
  let Y:=hurwitzHeckeOffInterval p β
  have zeroX:(0:ℤ)∈X:=by unfold X hurwitzHeckeOffInterval;rw [mem_Icc,Int.ceil_le,Int.le_floor];simp only [Int.cast_zero,neg_nonpos];constructor <;> positivity
  have zeroY:(0:ℤ)∈Y:=by unfold Y hurwitzHeckeOffInterval;rw [mem_Icc,Int.ceil_le,Int.le_floor];simp only [Int.cast_zero,neg_nonpos];constructor <;> positivity
  have pt (x y:ℤ):
      (if (x=0 ∨ y=0) ∧ (x,y)≠(0,0) then w (x,y) else 0)=
        (if y=0 ∧ x≠0 then w (x,0) else 0)+(if x=0 ∧ y≠0 then w (0,y) else 0):=by
    by_cases hx:x=0 <;> by_cases hy:y=0 <;> simp [hx,hy]
  simp only [hurwitzHeckeCompletedSlice,dite_eq_right (Fact.out:p.Prime).ne_zero,ite_true,hurwitzHeckeOffBox,sum_product,pt,sum_add_distrib]
  change (∑x∈X,∑y∈Y,if y=0 ∧ x≠0 then w (x,0) else 0)+(∑x∈X,∑y∈Y,if x=0 ∧ y≠0 then w (0,y) else 0)=_
  rw [sum_comm (s:=X) (t:=Y) (f:=fun x y=>if x=0 ∧ y≠0 then w (0,y) else 0)]
  have evalAxis (A B:Finset ℤ) (h0:0∈B) (v:ℤ→ℂ):
      (∑x∈A,∑y∈B,if y=0 ∧ x≠0 then v x else 0)=∑x∈A.erase 0,v x:=by
    rw [←filter_ne' A 0,sum_filter]
    apply sum_congr rfl;intro x _
    by_cases hx:x=0 <;> simp [hx,h0]
  rw [evalAxis X Y zeroY,evalAxis Y X zeroX]

end YoungWu
end

-- HeckeExceptionalCost
section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit

theorem hurwitz_hecke_axis_card (p:ℕ) {α:ℝ} (a:0≤α):
    ((hurwitzHeckeOffInterval p α).erase 0).card=2*⌊4*α*p⌋₊:=by
  let u:=4*α*(p:ℝ)
  have u0:0≤u:=by dsimp [u];positivity
  have z:0∈hurwitzHeckeOffInterval p α:=by
    unfold hurwitzHeckeOffInterval;rw [mem_Icc,Int.ceil_le,Int.le_floor];simpa using And.intro (neg_nonpos.mpr u0) u0
  rw [card_erase_of_mem z]
  change ((Icc ⌈-u⌉ ⌊u⌋).card)-1=2*⌊u⌋₊
  rw [Int.card_Icc,Int.ceil_neg,←Int.natCast_floor_eq_floor u0]
  omega

theorem hurwitz_hecke_autocorrelation_cap {f:HurwitzRealSL→ℝ≥0∞}
    (fm:Measurable f) (mass:(∫⁻x,f x ∂hurwitzProbabilityHaar)=1)
    {K:ℝ} (kp:0≤K) (h:∀x,f x≤ENNReal.ofReal K) (g:HurwitzRealSL):
    ‖hurwitzHeckeCorrelationProfile f g‖≤K:=by
  have bound:(∫⁻x,f (g*x)*f x ∂hurwitzProbabilityHaar)≤ENNReal.ofReal K:=calc
    _≤∫⁻x,ENNReal.ofReal K*f x ∂hurwitzProbabilityHaar:=lintegral_mono (fun x=>mul_le_mul_of_nonneg_right (h _) bot_le)
    _= _:=by rw [lintegral_const_mul _ fm,mass,mul_one]
  simpa only [hurwitzHeckeCorrelationProfile,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.toReal_ofReal kp] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound)

end YoungWu
end

-- HeckeAllModuli
section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace YoungWu
open scoped HurwitzOrbit


noncomputable def hurwitzHeckeAllModuliSlice (p q:ℕ) (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ):ℂ:=
  if h:q=0 then 0 else
    letI : NeZero q:=⟨h⟩
    (∑r:ZMod q,∑s:ZMod q,hurwitzHeckeDoubleDft (hurwitzHeckeResidueWeight S w) r s*
        estKloosterman r ((-(p:ZMod q)^2)*s))/(q:ℂ)^2

private theorem cast_zero {p:ℕ} (z:ℤ) (h:z.natAbs<p): (z:ZMod p)=0 ↔ z=0:=by
  constructor
  · intro e;exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e) (by simpa using h)
  · rintro rfl;push_cast;rfl

theorem hurwitz_hecke_singular_fourier {p:ℕ} [Fact p.Prime] (S:Finset (ℤ×ℤ)) (w:ℤ×ℤ→ℂ)
    (sm:∀z∈S,z.1.natAbs<p ∧ z.2.natAbs<p):
    hurwitzHeckeAllModuliSlice p p S w=
      ∑z∈S,if z.1≠0 ∧ z.2=0 then w z else 0:=by
  let pp:0<p:=(Fact.out:p.Prime).pos
  let W:=hurwitzHeckeResidueWeight (q:=p) S w
  have spec:=hurwitz_hecke_double_completion (0:ZMod p) W
  simp only [zero_mul] at spec
  have form:hurwitzHeckeAllModuliSlice p p S w=∑u:(ZMod p)ˣ,W u 0:=by
    unfold hurwitzHeckeAllModuliSlice;rw [dite_eq_right pp.ne']
    simp only [ZMod.natCast_self,zero_pow (by decide:2≠0),neg_zero,zero_mul]
    apply (div_eq_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr pp.ne'))).mpr
    exact spec.symm.trans (mul_comm ..)
  rw [form];dsimp only [W,hurwitzHeckeResidueWeight]
  rw [sum_comm];apply sum_congr rfl;intro z hz
  obtain ⟨b,c⟩:=sm z hz
  have yz: (z.2:ZMod p)=0 ↔ z.2=0:= cast_zero z.2 c
  have xz: (z.1:ZMod p)=0 ↔ z.1=0:= cast_zero z.1 b
  by_cases x:z.1=0
  · have cx:=xz.mpr x
    rw [ite_eq_right (fun h=>h.1 x)]
    apply sum_eq_zero;intro u _;apply ite_eq_right;intro h;exact u.ne_zero (h.1.symm.trans cx)
  by_cases y:z.2=0
  · let u: (ZMod p)ˣ:=Units.mk0 (z.1:ZMod p) (fun n=>x (xz.mp n))
    have eq:(u:ZMod p)=z.1:=rfl
    rw [ite_eq_left ⟨x,y⟩,sum_eq_single u]
    · exact ite_eq_left ⟨eq.symm,yz.mpr y⟩
    · intro v _ vu;apply ite_eq_right;intro h;exact vu (Units.ext (h.1.symm.trans eq.symm))
    · simp
  · simp [yz,y]

theorem hurwitz_hecke_global_modulus_completion {p:ℕ} [Fact p.Prime] {α β:ℝ}
    (a:0≤α) (b:0≤β) (as_:α≤1/8) (bs:β≤1/8) (w:ℕ→ℤ×ℤ→ℂ):
    let S:=hurwitzHeckeOffBox p α β
    (∑q∈Ico 1 (2*p),hurwitzHeckeCompletedSlice p q S (w q))=
      (∑q∈Ico 1 (2*p),hurwitzHeckeAllModuliSlice p q S (w q))+
      ∑y∈(hurwitzHeckeOffInterval p β).erase 0,w p (0,y):=by
  intro S
  let V:=∑y∈(hurwitzHeckeOffInterval p β).erase 0,w p (0,y)
  have sm:∀z∈S,z.1.natAbs<p ∧ z.2.natAbs<p:=by
    intro z hz;obtain ⟨x,y⟩:=mem_product.mp hz
    exact ⟨small_off as_ ((interval_mem ..).mp x),small_off bs ((interval_mem ..).mp y)⟩
  have cor (q:ℕ):hurwitzHeckeCompletedSlice p q S (w q)=hurwitzHeckeAllModuliSlice p q S (w q)+(if q=p then V else 0):=by
    by_cases e:q=p
    · subst q
      rw [hurwitz_hecke_exceptional_axis_sum a b,hurwitz_hecke_singular_fourier S _ sm,ite_eq_left rfl]
      congr 1
      let X:=hurwitzHeckeOffInterval p α
      let Y:=hurwitzHeckeOffInterval p β
      have zy:(0:ℤ)∈Y:=(interval_mem ..).mpr (by simp;positivity)
      rw [←filter_ne' X 0,sum_filter]
      change _=∑u∈X×ˢY,if u.1≠0 ∧ u.2=0 then w p u else 0
      rw [sum_product];apply sum_congr rfl;intro x _
      by_cases h:x=0 <;> simp [h,zy]
    · by_cases z:q=0
      · rw [ite_eq_right e,add_zero];simp [hurwitzHeckeCompletedSlice,hurwitzHeckeAllModuliSlice,z]
      · simp [hurwitzHeckeCompletedSlice,hurwitzHeckeAllModuliSlice,z,e]
  have qp: p∈Ico 1 (2*p):=mem_Ico.mpr ⟨(Fact.out:p.Prime).pos,by have t:=(Fact.out:p.Prime).pos;omega⟩
  simp_rw [cor,sum_add_distrib]
  simp [qp,V]

theorem hurwitz_hecke_physical_all_moduli (p:ℕ) [Fact p.Prime] {α β η:ℝ}
    (a0:0≤α) (b0:0≤β) (a:α≤1/8) (b:β≤1/8) (e:η≤1/8) (ab:α*β≤η)
    {f:HurwitzRealSL→ℝ≥0∞} (supp:∀x,f x≠0→HurwitzHeckeEntryWindow α β η x):
    let C:=hurwitzHeckeCorrelationProfile f
    let A:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    (∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β η,C (A i))=
      (∑q∈Ico 1 (2*p),hurwitzHeckeAllModuliSlice p q (hurwitzHeckeOffBox p α β) (hurwitzHeckeSliceWeight C p q))+
      ∑y∈(hurwitzHeckeOffInterval p β).erase 0,hurwitzHeckeSliceWeight C p p (0,y):=
  (hurwitz_hecke_physical_correlation_completion p a b e ab supp).trans
    (hurwitz_hecke_global_modulus_completion a0 b0 a b _)

end YoungWu
end

-- HaarBoundaryMass
section
open Real Matrix MeasureTheory Set Filter
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu
open private row_abs_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump

theorem hurwitz_primitive_haar_boundary {A B Z M:ℝ} (ap:0<A) (z0:0≤Z)
    (f:(ℝ×ℝ)→ℂ) (fm:Measurable f) (fb:∀z,‖f z‖≤Z)
    (sup:∀z,f z≠0→A≤z.1 ∧ z.1≤2*A ∧ |z.2|≤B)
    (Φ:SL(2,ℝ)→ℂ) (bd:∀g,‖Φ g‖≤M):
    ‖∫g in hurwitzFrameDomain,hurwitzPrimitiveSiegel f g*Φ g ∂hurwitzProbabilityHaar‖≤
       M*(6/π^2)*(∫d in Set.Ioi (0:ℝ),∫c:ℝ,‖f (d,c)‖):=by
  let μ:=hurwitzProbabilityHaar.restrict hurwitzFrameDomain
  let _ : IsProbabilityMeasure μ:=⟨by simpa [μ,Set.univ_inter] using hurwitz_probability_domain⟩
  let K:=max (max 1 (1/A)) (max (2*A) B)
  have k1:1≤K:=(le_max_left ..).trans (le_max_left ..)
  have kp:0<K:=zero_lt_one.trans_le k1
  have ia:1/A≤K:=(le_max_right ..).trans (le_max_left ..)
  have inv:1/K≤A:=(div_le_iff₀ kp).mpr (by simpa only [mul_comm A K] using (div_le_iff₀ ap).mp ia)
  have two:2*A≤K:=(le_max_left ..).trans (le_max_right ..)
  have up:B≤K:=(le_max_right ..).trans (le_max_right ..)
  let F:=fun x:ℝ×ℝ=>(‖f x‖:ℂ)
  let h:=fun g:SL(2,ℝ)=>∑'v:HurwitzPrimitiveVector,‖f (hurwitzModularRow g v.val)‖
  have re (g:SL(2,ℝ)):(h g:ℂ)=hurwitzPrimitiveSiegel F g:=Complex.ofReal_tsum _
  have h0 (g:SL(2,ℝ)):0≤h g:=tsum_nonneg (fun _=>norm_nonneg _)
  have Fm:Measurable F:=Complex.continuous_ofReal.measurable.comp fm.norm
  have Fn (x:ℝ×ℝ):‖F x‖≤Z:=by simpa only [F,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using fb x
  have support (x:ℝ×ℝ) (n:F x≠0):A≤x.1 ∧ x.1≤2*A ∧ |x.2|≤B:=sup x (fun e=>n (by simp [F,e]))
  have eq:=hurwitz_primitive_siegel_mean k1 F Fm Fn (fun x hx=>⟨⟨inv.trans (support x hx).1,(support x hx).2.1.trans two⟩,(support x hx).2.2.trans up⟩)
  simp_rw [←re,show ∀x,F x=(‖f x‖:ℂ) from fun _=>rfl,integral_complex_ofReal] at eq
  have mean:(∫g,h g ∂μ)=(6/π^2)*(∫d in Set.Ioi (0:ℝ),∫c:ℝ,‖f (d,c)‖):=by exact_mod_cast eq
  have me:Measurable h:=by
    have byre (g):h g=(hurwitzPrimitiveSiegel F g).re:=by rw [←re,Complex.ofReal_re]
    rw [funext byre];exact Complex.continuous_re.measurable.comp (hurwitz_primitive_siegel_measurable Fm)
  have hi:Integrable h μ:=by
    apply (integrable_const (((2*⌈4*A*B⌉₊+1:ℕ):ℝ)*Z)).mono' me.aestronglyMeasurable
    apply Eventually.of_forall;intro g
    have q:=hurwitz_primitive_siegel_norm ap z0 F Fn support g
    simpa only [←re,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 _)] using q
  have bound (g):‖hurwitzPrimitiveSiegel f g‖≤h g:=by
    apply norm_tsum_le_tsum_norm (row_abs_sum g f kp.le (fun x nz=>?_))
    have s:=sup x nz;rw [abs_of_pos (ap.trans_le s.1)];exact ⟨s.2.1.trans two,s.2.2.trans up⟩
  calc
    _≤∫g,M*h g ∂μ:=by
      apply norm_integral_le_of_norm_le (hi.const_mul _)
      exact Eventually.of_forall fun g=>by rw [norm_mul,mul_comm];exact mul_le_mul (bd g) (bound g) (norm_nonneg _) ((norm_nonneg (Φ g)).trans (bd g))
    _=_:=by rw [integral_const_mul,mean];ring

end YoungWu
end

-- CrossLongPeriod
section
open Real Finset
open scoped Classical
namespace YoungWu
open private basic_box from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

private theorem periodic_sum {p:ℕ} (pp:0<p) {F:ℕ→ℝ} (per:∀x,F (x+p)=F x)
    {M R:ℝ} (m0:0≤M) (r1:1≤R) (bd:∀t:ℕ,t≤p → |∑n∈Ioc 0 t,F n|≤M)
    (a b:ℕ) (br:(b:ℝ)≤R*p):|∑n∈Ioc a b,F n|≤4*R*M:=by
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have r0:=zero_le_one.trans r1
  have base (t:ℕ):|∑n∈Ioc 0 t,F n|≤(1+(t:ℝ)/p)*M:=by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases le_or_gt t p with h|h
      · exact (bd t h).trans (le_mul_of_one_le_left m0 (le_add_of_nonneg_right (by positivity)))
      have eq:(∑n∈Ioc 0 (t-p),F n)=∑n∈Ioc p t,F n:=by
        apply sum_bij (fun n _=>n+p)
        · intro n hn;simp only [mem_Ioc] at hn ⊢;omega
        · intro n _ k _ e;omega
        · intro n hn;refine ⟨n-p,?_,?_⟩ <;>simp only [mem_Ioc] at hn ⊢ <;>omega
        · intro n _;exact (per n).symm
      rw [←sum_Ioc_consecutive F (Nat.zero_le p) h.le,←eq]
      apply (abs_add_le ..).trans
      exact (add_le_add (bd p le_rfl) (ih (t-p) (by omega))).trans_eq
        (by rw [Nat.cast_sub h.le];field_simp;ring)
  have one {t:ℕ} (tb:t≤b):|∑n∈Ioc 0 t,F n|≤2*R*M:=by
    apply (base t).trans
    apply mul_le_mul_of_nonneg_right _ m0
    linarith only [r1,(div_le_iff₀ pr).mpr ((Nat.cast_le.mpr tb).trans br)]
  rcases le_total a b with ab|ba
  · rw [eq_sub_of_add_eq' (sum_Ioc_consecutive F (Nat.zero_le _) ab)]
    exact (abs_sub ..).trans ((add_le_add (one le_rfl) (one ab)).trans_eq (by ring))
  · rw [Ioc_eq_empty_of_le ba,sum_empty,abs_zero];positivity

private noncomputable def raw {p:ℕ} (c:ZMod p) (h l:ℕ):ℝ:=
  (if (h:ZMod p)*l=c then 1 else 0)-1/(p:ℝ)

private theorem raw_zero_col {p:ℕ} [Fact p.Prime] {c:ZMod p} (cn:c≠0) {N:ℕ} (np:N≤p):
    |∑l∈Ioc 0 N,raw c p l|≤1:=by
  have q:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:Nat.Prime p).pos
  simp only [raw,ZMod.natCast_self,zero_mul,ite_eq_right cn.symm,zero_sub,sum_const,
    nsmul_eq_mul,Nat.card_Ioc,tsub_zero]
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_neg,
    abs_of_nonneg (show 0≤1/(p:ℝ) by positivity),←mul_div_assoc,mul_one,div_le_one q]
  exact Nat.cast_le.mpr np

private theorem raw_comm {p:ℕ} (c:ZMod p) (a b:ℕ):raw c a b=raw c b a:=by
  unfold raw;rw [mul_comm (a:ZMod p)]

private theorem clip_first {p B E:ℕ} [Fact p.Prime] {c:ZMod p} (cn:c≠0)
    (bp:B≤p) (ep:E≤p):
    |(∑h∈Ioc 0 B,∑l∈Ioc 0 E,raw c h l)-
      (∑h∈Ioc 0 (min B (p-1)),∑l∈Ioc 0 E,raw c h l)|≤1:=by
  rcases bp.eq_or_lt with rfl|h
  · have pp:= (Fact.out:Nat.Prime B).pos
    rw [min_eq_right (Nat.sub_le ..)]
    have e:(∑h∈Ioc 0 B,∑l∈Ioc 0 E,raw c h l)=
        (∑h∈Ioc 0 (B-1),∑l∈Ioc 0 E,raw c h l)+∑l∈Ioc 0 E,raw c B l:=by
      simpa only [Nat.sub_add_cancel pp] using
        sum_Ioc_succ_top (f:=fun h:ℕ=>∑l∈Ioc 0 E,raw c h l) (Nat.zero_le (B-1))
    rw [e,add_sub_cancel_left];exact raw_zero_col cn ep
  · rw [min_eq_left (by omega:B≤p-1),sub_self,abs_zero];norm_num

private theorem raw_small {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (c:ZMod p),c≠0 → ∀B E:ℕ,B≤p → E≤p →
    |∑h∈Ioc 0 B,∑l∈Ioc 0 E,raw c h l|≤C*(p:ℝ)^(1/2+ε:ℝ):=by
  obtain ⟨C,c0,cap⟩:=basic_box ee
  refine ⟨C+3,by positivity,?_⟩
  intro p _ c cn B E bp ep
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  let b:=min B (p-1);let e:=min E (p-1)
  let S (i j:ℕ):=∑h∈Ioc 0 i,∑l∈Ioc 0 j,raw c h l
  have b1:b<p:=(min_le_right ..).trans_lt (by omega)
  have e1:e<p:=(min_le_right ..).trans_lt (by omega)
  have sc (i j:ℕ):S i j=S j i:=by
    unfold S;rw [sum_comm];exact sum_congr rfl (fun _ _=>sum_congr rfl (fun _ _=>raw_comm ..))
  have h1:|S B E-S b E|≤1:=clip_first cn bp ep
  have h2:|S b E-S b e|≤1:=by
    rw [sc b E,sc b e];exact clip_first cn ep b1.le
  let D:=∑h∈Ioc 0 b,∑l∈Ioc 0 e,hurwitzHyperbolaDiscrepancy p c h l
  have hd:|D|≤C*(p:ℝ)^(1/2+ε:ℝ):=cap p c cn 0 b 0 e b1 e1
  have d:|D-S b e|≤1:=by
    dsimp only [D,S];rw [←sum_sub_distrib]
    have eq (h l:ℕ):hurwitzHyperbolaDiscrepancy p c h l-raw c h l=1/(p:ℝ)^2:=by
      rw [hurwitzHyperbolaDiscrepancy,raw,hurwitzHyperbolaDensity,Nat.totient_prime (Fact.out:p.Prime),
          Nat.cast_sub pp,Nat.cast_one];field_simp;ring
    simp only [←sum_sub_distrib,eq,sum_const,nsmul_eq_mul,Nat.card_Ioc,tsub_zero]
    rw [abs_of_nonneg (by positivity),←mul_div_assoc,←mul_div_assoc,mul_one,div_le_one (by positivity),sq]
    exact mul_le_mul (Nat.cast_le.mpr b1.le) (Nat.cast_le.mpr e1.le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have p1:1≤(p:ℝ)^(1/2+ε:ℝ):=one_le_rpow (by exact_mod_cast pp) (by positivity)
  change |S B E|≤_
  rw [show S B E=(S B E-S b E)+(S b E-S b e)+(D-(D-S b e)) by ring]
  apply (abs_add_le ..).trans
  apply (add_le_add ((abs_add_le ..).trans (add_le_add h1 h2)) ((abs_sub ..).trans (add_le_add hd d))).trans
  linarith only [p1]

theorem hurwitz_cross_long_raw {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (c:ZMod p),c≠0 → ∀{R:ℝ},1≤R →
    ∀a b A B:ℕ,(b:ℝ)≤R*p → (B:ℝ)≤R*p →
    |∑h∈Ioc a b,∑l∈Ioc A B,raw c h l|≤C*(p:ℝ)^(1/2+ε:ℝ)*R^2:=by
  obtain ⟨C,c0,small⟩:=raw_small ee
  refine ⟨16*C,by positivity,?_⟩
  intro p _ c cn R r1 a b A B cap cap'
  have pp:0<p:=(Fact.out:p.Prime).pos
  have r0:=zero_le_one.trans r1
  let M:=C*(p:ℝ)^(1/2+ε:ℝ)
  have m0:0≤M:=by dsimp [M];positivity
  have mid (t:ℕ) (tp:t≤p):|∑h∈Ioc 0 t,∑l∈Ioc A B,raw c h l|≤4*R*M:=by
    rw [sum_comm]
    exact periodic_sum pp (fun l=>by simp [raw,ZMod.natCast_self]) m0 r1
      (fun u up=>by rw [sum_comm];exact small p c cn t u tp up) A B cap'
  apply (periodic_sum pp (F:=fun h=>∑l∈Ioc A B,raw c h l) (fun h=>by simp [raw,ZMod.natCast_self])
    (by positivity) r1 mid a b cap).trans_eq
  dsimp [M];ring

end YoungWu
end

-- CrossLongWeil
section
open Real Finset
open scoped Classical
namespace YoungWu



private theorem primitive {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (a:(ZMod p)ˣ) {k j:ℕ},0<k → k<p → 0<j → j<p →
      ∀{R:ℝ},1≤R → ∀x X A B:ℕ,(X:ℝ)≤R*p → (B:ℝ)≤R*p →
    ‖∑h∈(Ioc x X).filter (fun h=>h.Coprime k),∑l∈(Ioc A B).filter (fun l=>l.Coprime j),
      hurwitzUnequalKernel a k h j l‖≤C*(p:ℝ)^(3*ε)*R^2*sqrt p:=by
  obtain ⟨E,e0,U⟩:=hurwitz_cross_long_raw ep
  obtain ⟨Q,q0,tau⟩:=hurwitz_modular_log_budget ep
  refine ⟨Q^2*E,by positivity,?_⟩
  intro p _ a k j kp kl jp jl R r1 x X A B xr br
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  let c:ZMod p:=(a:ZMod p)*k*j
  have unit {d:ℕ} (dp:0<d) (dl:d<p):(d:ZMod p)≠0:=
    fun h=>Nat.not_dvd_of_pos_of_lt dp dl ((ZMod.natCast_eq_zero_iff ..).mp h)
  have cn:c≠0:=mul_ne_zero (mul_ne_zero a.ne_zero (unit kp kl)) (unit jp jl)
  have eq (h l:ℕ):hurwitzUnequalKernel a k h j l=(raw c h l:ℂ):=by
    simp only [hurwitzUnequalKernel,raw,c,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one,
      Complex.ofReal_natCast,apply_ite,Complex.ofReal_zero,one_div]
  simp_rw [eq]
  simp_rw [←Complex.ofReal_sum]
  rw [Complex.norm_real,Real.norm_eq_abs,hurwitz_primitive_rectangle_moebius kp jp]
  let M:=E*(p:ℝ)^(1/2+ε:ℝ)*R^2
  have m0:0≤M:=by dsimp [M];positivity
  have small {n d:ℕ} (lt:n<p) (hd:d∈n.divisors):(d:ZMod p)≠0:=unit (Nat.pos_of_mem_divisors hd)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans_lt lt)
  have block (d:ℕ) (hd:d∈k.divisors) (e:ℕ) (he:e∈j.divisors):
      |(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
         (∑i∈Ioc (x/d) (X/d),∑v∈Ioc (A/e) (B/e),raw c (d*i) (e*v))|≤M:=by
    have nz:=mul_ne_zero (small kl hd) (small jl he)
    let g:=c/((d:ZMod p)*(e:ZMod p))
    have ch (i v:ℕ):raw c (d*i) (e*v)=raw g i v:=by
      have h:((d*i:ℕ):ZMod p)*((e*v:ℕ):ZMod p)=c ↔ (i:ZMod p)*v=g:=by
        dsimp only [g];rw [eq_div_iff nz,Nat.cast_mul,Nat.cast_mul];ring_nf
      simp only [raw,h]
    simp_rw [ch]
    have b:=U p g (div_ne_zero cn nz) r1 (x/d) (X/d) (A/e) (B/e)
      ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans xr) ((Nat.cast_le.mpr (Nat.div_le_self ..)).trans br)
    have mu (u:ℕ):|(ArithmeticFunction.moebius u:ℝ)|≤1:=by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=u)
    rw [abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_mul (mu d) (mu e) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      b (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun d hd=>(abs_sum_le_sum_abs ..).trans (sum_le_sum (block d hd)))).trans
  simp only [sum_const,nsmul_eq_mul]
  rw [←mul_assoc]
  have w:=(tau pp).2
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (w k kp kl.le) (w j jp jl.le) (Nat.cast_nonneg _) (by positivity)) m0).trans_eq
  rw [Real.sqrt_eq_rpow,show (3:ℝ)*ε=ε+ε+ε by ring,rpow_add pr (ε+ε),rpow_add pr ε]
  dsimp only [M];rw [rpow_add pr];ring

noncomputable def hurwitzCrossLongTest {p:ℕ} [Fact p.Prime] (a:(ZMod p)ˣ) (k l h j:ℕ):ℂ:=
  if h.Coprime k ∧ j.Coprime l ∧ j<l then hurwitzUnequalKernel a k h j l else 0

noncomputable def hurwitzCrossLongBox {p:ℕ} [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ):ℂ:=
  ∑k∈Ioc a b,∑l∈Ioc A B,∑h∈Ioc x X,∑j∈Ioc y Y,hurwitzCrossLongTest c k l h j

private theorem by_short {p:ℕ} [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ):
    hurwitzCrossLongBox c a b A B x X y Y=
    ∑k∈Ioc a b,∑j∈Ioc y Y,∑h∈(Ioc x X).filter (fun h=>h.Coprime k),
      ∑l∈(Ioc (max A j) B).filter (fun l=>l.Coprime j),hurwitzUnequalKernel c k h j l:=by
  unfold hurwitzCrossLongBox
  apply sum_congr rfl;intro k _
  simp_rw [sum_comm (s:=Ioc x X) (t:=Ioc y Y)]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  have e:Ioc (max A j) B=(Ioc A B).filter (fun l=>j<l):=by
    ext l;simp only [mem_Ioc,mem_filter];omega
  rw [sum_comm,e]
  simp only [sum_filter,ite_sum_zero]
  apply sum_congr rfl;intro h _
  apply sum_congr rfl;intro l _
  simp only [hurwitzCrossLongTest,@Nat.coprime_comm l j];split_ifs <;>grind

theorem hurwitz_cross_long_weil {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ),
      b<p → Y<p → ∀{R:ℝ},1≤R → (X:ℝ)≤R*p → (B:ℝ)≤R*p →
      ‖hurwitzCrossLongBox c a b A B x X y Y‖≤C*(p:ℝ)^(3*ε)*R^2*sqrt p*b*Y:=by
  obtain ⟨C,c0,E⟩:=primitive ep
  refine ⟨C,c0,?_⟩
  intro p _ c a b A B x X y Y bp yp R r1 xr br
  rw [by_short]
  have f (k:ℕ) (hk:k∈Ioc a b) (j:ℕ) (hj:j∈Ioc y Y):=
    E p c (Nat.zero_lt_of_lt (mem_Ioc.mp hk).1) ((mem_Ioc.mp hk).2.trans_lt bp)
      (Nat.zero_lt_of_lt (mem_Ioc.mp hj).1) ((mem_Ioc.mp hj).2.trans_lt yp) r1 x X (max A j) B xr br
  apply (norm_sum_le ..).trans ((sum_le_sum (fun k hk=>(norm_sum_le ..).trans (sum_le_sum (f k hk)))).trans _)
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  calc
    _ ≤ (b:ℝ)*(Y*(C*(p:ℝ)^(3*ε)*R^2*sqrt p)):=by gcongr <;> exact Nat.sub_le ..
    _ = _:=by ring

end YoungWu
end

-- CrossLongHard
section
open Real Finset
open scoped Classical
namespace YoungWu

private noncomputable def sector {p:ℕ} [Fact p.Prime] (c:(ZMod p)ˣ)
    (a b A B x X:ℕ) (L:ℕ→ℕ) (Y:ℕ):ℂ:=
  ∑k∈Ioc a b,∑h∈(Ioc x X).filter (fun h=>h.Coprime k),∑l∈Ioc A B,
    ∑j∈(Ioc (L l) Y).filter (fun j=>j.Coprime l),hurwitzUnequalKernel c k h j l

private theorem cut {p:ℕ} [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ):
    hurwitzCrossLongBox c a b A B x X y Y=
      sector c a b A B x X (fun _=>y) (min Y B) -
      sector c a b A B x X (fun l=>max y (l-1)) (min Y B):=by
  unfold hurwitzCrossLongBox sector
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro k _
  rw [sum_comm]
  simp only [sum_filter,ite_sum_zero]
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro h _
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro l hl
  have lb:=(mem_Ioc.mp hl).2
  have e:Ioc y (min Y B)=(Ioc y Y).filter (fun j=>j≤B):=by
    ext j;simp only [mem_Ioc,mem_filter];omega
  have f:Ioc (max y (l-1)) (min Y B)=(Ioc y Y).filter (fun j=>j≤B ∧ l≤j):=by
    ext j;simp only [mem_Ioc,mem_filter];omega
  rw [e,f,sum_filter,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl;intro j hj
  simp only [hurwitzCrossLongTest]
  split_ifs <;> simp <;> grind

theorem hurwitz_cross_long_fourier {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ),
      b<p → B<p →
      ‖hurwitzCrossLongBox c a b A B x X y Y‖≤C*(p:ℝ)^(3*ε)*b*B:=by
  obtain ⟨C,c0,d⟩:=hurwitz_modular_directed_fourier ep
  obtain ⟨Q,q0,m⟩:=hurwitz_modular_log_budget ep
  refine ⟨4*C*Q^2,by positivity,?_⟩
  intro p _ c a b A B x X y Y bp Bp
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have log0:0≤log (p:ℝ):=log_nonneg (by exact_mod_cast pp)
  have lim (L:ℕ→ℕ):
      ‖sector c a b A B x X L (min Y B)‖ ≤ C*(p:ℝ)^ε*b*((B:ℝ)+B)*(Q*(p:ℝ)^ε)^2:=by
    apply (d p c (fun _=>x) X A B a b L (min Y B) Bp bp).trans
    gcongr
    · exact min_le_right ..
    · exact (m pp).1
  rw [cut]
  apply (norm_sub_le ..).trans ((add_le_add (lim _) (lim _)).trans_eq _)
  rw [show (3:ℝ)*ε=ε+ε+ε by ring,rpow_add pr (ε+ε),rpow_add pr ε]
  ring

theorem hurwitz_cross_long_hard {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0≤C ∧ ∀(p:ℕ) [Fact p.Prime] (c:(ZMod p)ˣ) (a b A B x X y Y:ℕ),
      b<p → Y<p → ∀{R:ℝ},1≤R → (X:ℝ)≤R*p → (B:ℝ)≤R*p → (Y:ℝ)*B≤R*p →
      ‖hurwitzCrossLongBox c a b A B x X y Y‖≤C*(p:ℝ)^(3*ε)*R^3*b*(p:ℝ)^(1/4:ℝ)*sqrt ((Y:ℝ)*B):=by
  obtain ⟨C,c0,w⟩:=hurwitz_cross_long_weil ep
  obtain ⟨D,d0,f⟩:=hurwitz_cross_long_fourier ep
  refine ⟨C+D,by positivity,?_⟩
  intro p _ c a b A B x X y Y bp yp R r1 xr br v
  have pp:0<p:=(Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have p1:1≤(p:ℝ):=by exact_mod_cast pp
  have r0:=zero_le_one.trans r1
  let E:=(C+D)*(p:ℝ)^(3*ε)*R^3*b
  have e0:0≤E:=by dsimp only [E];positivity
  have W:=w p c a b A B x X y Y bp yp r1 xr br
  have u:‖hurwitzCrossLongBox c a b A B x X y Y‖≤E*sqrt p*Y:=by
    apply W.trans
    dsimp only [E]
    rw [mul_right_comm _ (sqrt p) (b:ℝ)]
    gcongr
    · exact le_add_of_nonneg_right d0
    · norm_num
  have t:‖hurwitzCrossLongBox c a b A B x X y Y‖≤E*B:=by
    by_cases Bp:B<p
    · apply (f p c a b A B x X y Y bp Bp).trans
      dsimp only [E]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left c0) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ r1))
    · have pb:(p:ℝ)≤B:=Nat.cast_le.mpr (le_of_not_gt Bp)
      have yr:(Y:ℝ)≤R:=(mul_le_mul_iff_left₀ pr).mp
        ((mul_le_mul_of_nonneg_left pb (Nat.cast_nonneg _)).trans v)
      have sb:sqrt p≤(B:ℝ):=(Real.sqrt_le_iff.mpr ⟨pr.le,by rw [sq];exact le_mul_of_one_le_right pr.le p1⟩).trans pb
      apply W.trans
      calc
        _ ≤ (C+D)*(p:ℝ)^(3*ε)*R^2*B*b*R:=by gcongr;exact le_add_of_nonneg_right d0
        _ = _:=by dsimp only [E];ring
  have q:((p:ℝ)^(1/4:ℝ))^2=sqrt p:=by
    rw [←rpow_mul_natCast pr.le,Real.sqrt_eq_rpow];norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, mul_pow, mul_pow E, q, sq_sqrt (by positivity)]
  exact (mul_le_mul u t (norm_nonneg _) (by positivity)).trans_eq (by ring)

end YoungWu
end

-- OrbitGainInverse
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu
open private long_dft_invert from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part002EstermannDual
open private range_residue_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part014BandPowers
open private Fourier_endpoint from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
open private prefix_bound from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
open private matrix_sum from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part025OppositeIntervalTransform
open private short_root from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part036SwitchedPrimeBox
open private polylog_loss from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part031HeckeSphereLattices
open private physical_difference from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut

set_option maxHeartbeats 800000 in
private theorem orbit_inverse_length {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p K L : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ K → K < p →
      ∀ a : ZMod p, a ≠ 0 →
      ∀ γ : ℕ → ℂ, (∀ k ∈ Icc 1 K, ‖γ k‖ ≤ 1) →
      (∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖)^2 ≤
        C * (p : ℝ)^ε * ((L : ℝ)^2*K + L*(p+K*sqrt ((p : ℝ)*K))) := by
  obtain ⟨A,hA,short⟩ := reciprocal_interval_estimate hε
  obtain ⟨B,hB,raw⟩ := inverse_interval_square (show 0<ε/2 by linarith)
  let δ:=ε/2
  have hδ : 0<δ := by dsimp [δ];linarith
  let E:=6*(1+(2:ℝ)^δ/δ)
  have ep : 0<E := by dsimp [E];positivity
  refine ⟨A+(1+7*B*E),by positivity,?_⟩
  intro p K L _ hp hK hk a ha γ hγ
  rcases le_total L p with small|big
  · apply (short p K L hp hK hk small a ha γ hγ).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)
  have pp:0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have p1:1≤(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_le
  have k1:1≤(K:ℝ) := by exact_mod_cast hK
  have pl:(p:ℝ)≤L:=Nat.cast_le.mpr big
  have w:=one_le_rpow p1 hδ.le
  have w2:(p:ℝ)^δ*(p:ℝ)^δ=(p:ℝ)^ε:=by rw [←rpow_add pp];congr 1;dsimp [δ];ring
  have gp:sqrt ((p:ℝ)*K)≤(p:ℝ) := by
    apply sqrt_le_iff.mpr;refine ⟨pp.le,?_⟩
    rw [sq];exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk.le) pp.le
  have level:1+2*(3*(K:ℝ)*sqrt ((p:ℝ)*K))/p≤7*K := by
    have h : 2*(3*(K:ℝ)*sqrt ((p:ℝ)*K))/p≤6*K := by
      rw [div_le_iff₀ pp];nlinarith only [mul_le_mul_of_nonneg_left gp (Nat.cast_nonneg K)]
    linarith only [k1,h]
  have hg : log (2*(p:ℝ)) ≤ ((2:ℝ)^δ/δ)*(p:ℝ)^δ := by
    apply (Real.log_le_rpow_div (by positivity) hδ).trans_eq
    rw [Real.mul_rpow (by norm_num) pp.le];ring
  have chord : 6*((L:ℝ)+p*log (2*(p:ℝ))) ≤ E*L*(p:ℝ)^δ := by
    dsimp [E]
    have t:=mul_le_mul pl hg (log_nonneg (by linarith)) (Nat.cast_nonneg L)
    nlinarith only [t,le_mul_of_one_le_right (Nat.cast_nonneg L) w]
  have pos : 0≤6*((L:ℝ)+p*log (2*(p:ℝ))) := by
    have : 0≤log (2*(p:ℝ)) := log_nonneg (by linarith)
    positivity
  apply (raw p K L hp hK hk a ha γ hγ).trans
  calc
    _ ≤ (L:ℝ)*(K*L+(7*K*(B*(p:ℝ)^δ))*(E*L*(p:ℝ)^δ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
      exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right level (by positivity))
        chord pos (by positivity))
    _ = (L:ℝ)^2*K + 7*B*E*((p:ℝ)^δ*(p:ℝ)^δ)*((L:ℝ)^2*K) := by ring
    _ ≤ (1+7*B*E)*(p:ℝ)^ε*((L:ℝ)^2*K) := by
      rw [w2];nlinarith only [le_mul_of_one_le_left
        (show 0≤(L:ℝ)^2*K by positivity) (one_le_rpow p1 hε.le)]
    _ ≤ _ := by
      apply mul_le_mul _ (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)

set_option maxHeartbeats 800000 in
private theorem orbit_inverse_three {ε : ℝ} (he : 0<ε) :
    ∃ C D : ℝ,0<C ∧ 0<D ∧ ∀ (p K U H N : ℕ) [Fact p.Prime],3≤p →
    1≤K → K<p → 1≤N → U*H*N≤p^3 → ∀ a : ZMod p,a≠0 →
    ∀ (f g j γ : ℕ→ℂ),
      (∀ u∈Icc 1 U,∀ h∈Icc 1 H,‖f u*g h‖≤1) →
      (∀ n∈Icc 1 N,‖j n‖≤1) → (∀ k∈Icc 1 K,‖γ k‖≤1) →
    let L := U*H*N
    ‖∑ n∈Icc 1 N,∑ u∈Icc 1 U,∑ h∈Icc 1 H,
      (f u*g h)*(j n*inverseRow K a γ (u*h*n))‖≤
      (D*(p:ℝ)^ε)^2*Real.sqrt (C*(p:ℝ)^ε*((L:ℝ)^2*K+L*(p+K*Real.sqrt ((p:ℝ)*K)))) := by
  obtain ⟨C,c0,ib⟩ := orbit_inverse_length he
  obtain ⟨D,d0,tau⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (show 0<ε/3 by linarith)
  refine ⟨C,D,c0,d0,fun p K U H N _ hp k1 kp n1 lp a ha f g j γ fg j1 γb => ?_⟩
  intro L
  let X := D*(p:ℝ)^ε
  have xp : 0≤X := by dsimp only [X];positivity
  have tbound (n : ℕ) (n0 : 0<n) (np : n≤p^3) : (n.divisors.card:ℝ)≤X := by
    have h:(n:ℝ)≤(p:ℝ)^3:=by exact_mod_cast np
    apply (tau n n0.ne').trans
    apply mul_le_mul_of_nonneg_left _ d0.le
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) h (show 0≤ε/3 by linarith)).trans_eq
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg p)];push_cast;congr 1;ring
  let A:ℝ:=1
  have a0:0≤A:=by norm_num [A]
  let z := oppositeProductWeight U H (fun u h => f u*g h)
  let v := oppositeProductWeight (U*H) N (fun y n => z y*j n)
  have zb (y : ℕ) (hy : y∈Icc 1 (U*H)) : ‖z y‖≤X*A :=
    (opposite_product_weight_bound U H _ a0 fg y).trans (mul_le_mul_of_nonneg_right
      (tbound y (mem_Icc.mp hy).1 ((mem_Icc.mp hy).2.trans ((Nat.le_mul_of_pos_right _ n1).trans lp))) a0)
  have vb (i : ℕ) (hi : i∈range L) : ‖v (i+1)‖≤X^2*A := by
    have pw := opposite_product_weight_bound (U*H) N (fun y n => z y*j n) (mul_nonneg xp a0)
      (fun y hy n hn => by rw [norm_mul];simpa only [mul_one] using
        (mul_le_mul (zb y hy) (j1 n hn) (norm_nonneg _) (mul_nonneg xp a0))) (i+1)
    exact pw.trans ((mul_le_mul_of_nonneg_right (tbound (i+1) (Nat.succ_pos _) ((mem_range.mp hi).trans_le lp))
      (mul_nonneg xp a0)).trans_eq (by ring))
  let F (m : ℕ) := inverseRow K a γ m
  have rearr (n : ℕ) : (∑ u∈Icc 1 U,∑ h∈Icc 1 H,(f u*g h)*(j n*F (u*h*n)))=
      ∑ y∈Icc 1 (U*H),z y*(j n*F (y*n)) :=
    opposite_product_sum U H (fun u h => f u*g h) (fun y => j n*F (y*n))
  change ‖∑ n∈Icc 1 N,∑ u∈Icc 1 U,∑ h∈Icc 1 H,(f u*g h)*(j n*F (u*h*n))‖≤_
  simp_rw [rearr];rw [sum_comm];simp_rw [←mul_assoc]
  rw [opposite_product_sum (U*H) N (fun y n => z y*j n) F]
  change ‖∑ y∈Icc 1 L,v y*F y‖≤_
  have reindex : (∑ y∈Icc 1 L,v y*F y)=∑ i∈range L,v (i+1)*F (i+1) := by
    symm;apply sum_bij (fun i _ => i+1)
    · intro i hi;exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
    · intro i _ j _ h;omega
    · intro n hn;obtain ⟨lo,hi⟩ := mem_Icc.mp hn;exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro _ _;rfl
  rw [reindex]
  have row (i : ℕ) (hi : i∈range L) : ‖v (i+1)*F (i+1)‖ ≤ X^2*‖F (i+1)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((vb i hi).trans_eq (mul_one _)) (norm_nonneg _)
  apply ((norm_sum_le ..).trans (sum_le_sum row)).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have nonneg:0≤∑ i∈range L,‖F (i+1)‖:=sum_nonneg (fun _ _=>norm_nonneg _)
  rw [←Real.sqrt_sq nonneg]
  exact Real.sqrt_le_sqrt (ib p K L hp k1 kp a ha γ γb)

noncomputable def orbitInverseMask (D : ℕ) (v : ℕ) : ℂ :=
    if D<v then 1 else 0

noncomputable def orbitInverseWave {p : ℕ} [NeZero p] (D E m u : ℕ)
    (a r : ZMod p) : ℂ := ∑ v∈Ioc D E,ZMod.stdAddChar (a*(m:ZMod p)*(u:ZMod p)*(v:ZMod p)⁻¹*r)

private theorem orbit_inverse_wave {p : ℕ} [NeZero p] (D E m u n : ℕ) (a b : ZMod p) :
    orbitInverseWave D E m u a (b*(n:ZMod p)) =
      inverseRow E (a*b) (orbitInverseMask D) (m*u*n) := by
  have sub:Ioc D E⊆Icc 1 E := by
    intro v hv
    obtain ⟨l,h⟩:=mem_Ioc.mp hv
    exact mem_Icc.mpr ⟨by omega,h⟩
  rw [orbitInverseWave,inverseRow,←sum_subset sub (fun v hv h=>by
    have h' : ¬D<v := fun t=>h (mem_Ioc.mpr ⟨t,(mem_Icc.mp hv).2⟩)
    simp [orbitInverseMask,h'])]
  apply sum_congr rfl;intro v hv
  simp only [orbitInverseMask,(mem_Ioc.mp hv).1,ite_true,one_mul,←AddChar.map_nsmul_eq_pow]
  congr 1;rw [nsmul_eq_mul];push_cast;ring

set_option maxHeartbeats 600000 in
private theorem orbit_inverse_one_row {p : ℕ} [Fact p.Prime] (A B D E m u : ℕ) (ep:E<p)
    (a : (ZMod p)ˣ) :
    (p:ℂ)*hurwitzOppositePrimitiveRow a (Ioc A B) (Ioc D E) (fun _=>1) (fun _=>1) m u =
      (∑ r∈Ico 1 p,hurwitzIntervalDft p A B (r:ZMod p)*orbitInverseWave D E m u (a:ZMod p) (r:ZMod p))-
      ((p:ℂ)-1)⁻¹*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ) := by
  let c:ZMod p:=(a:ZMod p)*(m:ZMod p)*(u:ZMod p)
  let W:=oppositeResidueWeight (p:=p) (Ioc A B) (fun _=>1)
  have pp:0<p:=(Fact.out:p.Prime).pos
  have q : (p:ℂ)-1≠0:=by
    rw [sub_ne_zero]
    exact_mod_cast (Fact.out:p.Prime).ne_one
  have single (v : ℕ) (hv:v∈Ioc D E) :
      (p:ℂ)*(∑ h∈Ioc A B,if (h:ZMod p)*(v:ZMod p)=c then (1:ℂ)*1 else 0) =
        ∑ r:ZMod p,hurwitzIntervalDft p A B r*ZMod.stdAddChar (c*(v:ZMod p)⁻¹*r) := by
    have nz : (v:ZMod p)≠0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.zero_le D|>.trans_lt (mem_Ioc.mp hv).1)
        ((mem_Ioc.mp hv).2.trans_lt ep)
    change _=∑ r:ZMod p,ZMod.dft W r*ZMod.stdAddChar (c*(v:ZMod p)⁻¹*r)
    rw [long_dft_invert]
    simp only [W,oppositeResidueWeight,←div_eq_mul_inv,eq_div_iff nz,one_mul]
  have total :
      (p:ℂ)*(∑ h∈Ioc A B,∑ v∈Ioc D E,if (h:ZMod p)*(v:ZMod p)=c then (1:ℂ)*1 else 0)=
      ∑ r:ZMod p,hurwitzIntervalDft p A B r*orbitInverseWave D E m u (a:ZMod p) (r:ZMod p) := by
    rw [sum_comm,mul_sum]
    apply Eq.trans (sum_congr rfl single)
    rw [sum_comm]
    simp only [c,orbitInverseWave,mul_sum]
  rw [←range_residue_sum,Finset.sum_range_eq_add_Ico _ pp] at total
  have z:hurwitzIntervalDft p A B 0=((B-A:ℕ):ℂ) := by
    simp [hurwitz_interval_dft_value,MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.intervalFourier]
  have e:orbitInverseWave D E m u (a:ZMod p) 0=((E-D:ℕ):ℂ) := by simp [orbitInverseWave]
  simp only [Nat.cast_zero,z,e] at total
  rw [hurwitzOppositePrimitiveRow,mul_sub,total]
  simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
  field_simp; ring

theorem hurwitz_orbit_inverse_transform {p : ℕ} [Fact p.Prime] (M U A B D E : ℕ)
    (ep:E<p) (a : (ZMod p)ˣ) (f g : ℕ→ℂ) :
    (p:ℂ)*hurwitzOppositeIntervalCell a M U A B D E f g =
    (∑ r∈Ico 1 p,∑ m∈Icc 1 M,∑ u∈Icc 1 U,
       f m*g u*(hurwitzIntervalDft p A B r*orbitInverseWave D E m u (a:ZMod p) (r:ZMod p))) -
    ((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ) := by
  rw [sum_comm (s:=Ico 1 p) (t:=Icc 1 M)]
  simp_rw [sum_comm (s:=Ico 1 p) (t:=Icc 1 U)]
  have rank : ((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ) =
      ∑ m∈Icc 1 M,∑ u∈Icc 1 U, f m*g u*(((p:ℂ)-1)⁻¹*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ)) := by
    simp only [←mul_sum,←sum_mul];ring
  rw [rank]
  simp only [hurwitzOppositeIntervalCell,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
  rw [mul_left_comm (p:ℂ),orbit_inverse_one_row A B D E m u ep,mul_sub,mul_sum]

noncomputable def hurwitzOrbitInverseCost (P m u H V : ℝ) : ℝ :=
  m*u*sqrt V+sqrt (H*m*u*(1+V*sqrt (P*V)/P))

set_option maxHeartbeats 800000 in
private theorem orbit_inverse_budget {P H V m u R : ℝ} (pp:0<P) (hp:0≤H) (vp:0≤V)
    (mp:0≤ m) (up:0≤u) (rp:0<R) :
    min H (P/R)*sqrt ((m*u*R)^2*V+(m*u*R)*(P+V*sqrt (P*V))) ≤
      P*hurwitzOrbitInverseCost P m u H V := by
  let X:=min H (P/R)
  have xp:0≤X:=le_min hp (by positivity)
  obtain ⟨f,g⟩:=Fourier_endpoint pp hp rp
  have a: X*R ≤ P := f
  have b: X*sqrt R ≤ sqrt H*sqrt P := g
  have k:=mul_le_mul_of_nonneg_right a (show 0≤ m*u*sqrt V by positivity)
  have t:=mul_le_mul_of_nonneg_right b (sqrt_nonneg (m*u*(P+V*sqrt (P*V))))
  have id:sqrt H*sqrt P*sqrt (m*u*(P+V*sqrt (P*V)))=
      P*sqrt (H*m*u*(1+V*sqrt (P*V)/P)) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,sq_sqrt (by positivity : 0≤H),sq_sqrt pp.le,
      sq_sqrt (by positivity : 0≤ m*u*(P+V*sqrt (P*V))),
      sq_sqrt (by positivity : 0≤H*m*u*(1+V*sqrt (P*V)/P))]
    field_simp
  have root {x y:ℝ} (hx:0≤x) (hy:0≤y) : sqrt (x+y)≤ sqrt x+sqrt y := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt hx,sq_sqrt hy]
    linarith [show 0≤2*sqrt x*sqrt y by positivity]
  apply (mul_le_mul_of_nonneg_left (root (x:=(m*u*R)^2*V)
    (y:=m*u*R*(P+V*sqrt (P*V))) (by positivity) (by positivity)) xp).trans
  rw [mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤ m*u*R),
    show m*u*R*(P+V*sqrt (P*V))=R*(m*u*(P+V*sqrt (P*V))) by ring,
    Real.sqrt_mul rp.le,hurwitzOrbitInverseCost,mul_add P]
  rw [id] at t
  apply add_le_add
  · exact (show X*(m*u*R*sqrt V)=X*R*(m*u*sqrt V) by ring).le.trans k
  · exact (show X*(sqrt R*sqrt (m*u*(P+V*sqrt (P*V))))=X*sqrt R*sqrt (m*u*(P+V*sqrt (P*V))) by ring).le.trans t

set_option maxHeartbeats 900000 in
private theorem orbit_inverse_packet {η:ℝ} (et:0<η):
    ∃ C : ℝ,0<C ∧ ∀ (p M U A B D E:ℕ) [Fact p.Prime],3≤p→M<p→U<p→A<B→D<E→E<p→
    ∀ (a:(ZMod p)ˣ) (f g:ℕ→ℂ),(∀ m∈Icc 1 M,‖f m‖≤1)→(∀ u∈Icc 1 U,‖g u‖≤1)→
    ∀ b : Bool,∀ i:ℕ,
    let z:=fun r:ℕ=>hurwitzOppositeSign (p:=p) b*(r:ZMod p)
    ‖∑ r∈hurwitzOppositePacket p b i,∑ m∈Icc 1 M,∑ u∈Icc 1 U,
       f m*g u*(hurwitzIntervalDft p A B (z r)*orbitInverseWave D E m u (a:ZMod p) (z r))‖≤
       C*((p:ℝ)^η)^3*(p*hurwitzOrbitInverseCost p M U ((B-A:ℕ):ℝ) E) := by
  obtain ⟨C,G,cp,gp,inv⟩:=orbit_inverse_three et
  refine ⟨4*G^2*sqrt C,by positivity,?_⟩
  intro p M U A B D E _ p3 mp up ab de ep a f g hf hg b i z
  let R:=hurwitzOppositePacketCap p i
  let H:ℝ:=(B-A:ℕ)
  let L:=M*U*R
  let X:=min H ((p:ℝ)/R)
  let S:=hurwitzOppositePacket p b i
  let W:=fun r:ℕ=>hurwitzIntervalDft p A B (z r)
  let j:=fun r:ℕ=>if r∈S then W r/((4*X:ℝ):ℂ) else 0
  have pp:0<p := (Fact.out:p.Prime).pos
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr pp
  have p1:1≤(p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).one_le
  have rp:0<R:=lt_min pp (pow_pos (by decide) _)
  have rp':0<(R:ℝ):=Nat.cast_pos.mpr rp
  have hp:0<H:=Nat.cast_pos.mpr (Nat.sub_pos_of_lt ab)
  have xp:0<X:=lt_min hp (div_pos pr rp')
  have jp (r:ℕ) (_:r∈Icc 1 R): ‖j r‖≤1:=by
    dsimp only [j];split_ifs with t
    · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)]
      exact hurwitz_interval_dft_envelope _ _ t
    · simp
  have side (v:ℕ) (_:v∈Icc 1 E): ‖orbitInverseMask D v‖≤1:=by
    unfold orbitInverseMask;split <;> simp
  have sh (m:ℕ) (hm:m∈Icc 1 M) (u:ℕ) (hu:u∈Icc 1 U) : ‖f m*g u‖≤1:=by
    rw [norm_mul];simpa using mul_le_mul (hf m hm) (hg u hu) (norm_nonneg _) zero_le_one
  have cap:M*U*R≤p^3:=by
    rw [pow_succ,sq];exact Nat.mul_le_mul (Nat.mul_le_mul mp.le up.le) (min_le_left ..)
  have sign:(hurwitzOppositeSign (p:=p) b)≠0 := by cases b <;> simp [hurwitzOppositeSign]
  let T:=fun r:ℕ=>∑ m∈Icc 1 M,∑ u∈Icc 1 U,f m*g u*(j r*inverseRow E
    ((a:ZMod p)*hurwitzOppositeSign b) (orbitInverseMask D) (m*u*r))
  have t:=inv p E M U R p3 (by omega) ep rp cap _ (mul_ne_zero a.ne_zero sign)
    f g j (orbitInverseMask D) sh jp side
  have sum :
      (∑ r∈S,∑ m∈Icc 1 M,∑ u∈Icc 1 U,
       f m*g u*(W r*orbitInverseWave D E m u (a:ZMod p) (z r))) =
      ((4*X:ℝ):ℂ)*(∑ r∈Icc 1 R,T r) := by
    have sub:S⊆Icc 1 R:=fun _ h=>(hurwitz_opposite_packet_facts h).1
    rw [←sum_subset sub (fun r _ h=>by simp [T,j,h]),mul_sum]
    apply sum_congr rfl;intro r hr
    simp only [T,mul_sum]
    apply sum_congr rfl;intro m _;apply sum_congr rfl;intro u _
    rw [show z r=hurwitzOppositeSign b*(r:ZMod p) by rfl,orbit_inverse_wave]
    have lift : ((4*X:ℝ):ℂ)*j r=W r := by
      simp only [j,hr,ite_true]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show 4*X≠0 by positivity))
    rw [←lift];ring
  rw [sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left t (by positivity : 0≤4*X)).trans
  let Y:=(p:ℝ)^η
  have y1:1≤Y:=one_le_rpow p1 et.le
  have sy:sqrt Y≤Y:=by
    apply sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    rw [sq];exact le_mul_of_one_le_right (by linarith) y1
  let Z:=(L:ℝ)^2*E+L*(p+E*sqrt ((p:ℝ)*E))
  have z0:0≤Z:=by dsimp only [Z];positivity
  have r: X*sqrt Z ≤ (p:ℝ)*hurwitzOrbitInverseCost p M U H E:=by
    dsimp only [Z,L];push_cast
    exact orbit_inverse_budget pr hp.le (Nat.cast_nonneg E) (Nat.cast_nonneg M) (Nat.cast_nonneg U) rp'
  change 4*X*((G*Y)^2*sqrt (C*Y*Z)) ≤ _
  calc
    _ = 4*G^2*sqrt C*(Y^2*sqrt Y)*(X*sqrt Z) := by
      rw [sqrt_mul (by positivity : 0≤C*Y),sqrt_mul cp.le];ring
    _ ≤ 4*G^2*sqrt C*(Y^2*Y)*(p*hurwitzOrbitInverseCost p M U H E) := by
      apply mul_le_mul _ r (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sy (sq_nonneg _)) (by positivity)
    _ = _ := by rw [←pow_succ]

set_option maxHeartbeats 1000000 in

theorem hurwitz_orbit_inverse_interval {ε:ℝ} (et:0<ε):
    ∃ C : ℝ,0<C ∧ ∀ (p M U A B D E:ℕ) [Fact p.Prime],3≤p→M<p→U<p→A<B→B<p→D<E→E<p→
    ∀ (a:(ZMod p)ˣ) (f g:ℕ→ℂ),(∀ m∈Icc 1 M,‖f m‖≤1)→(∀ u∈Icc 1 U,‖g u‖≤1)→
    ‖hurwitzOppositeIntervalCell a M U A B D E f g‖≤
      C*(p:ℝ)^ε*hurwitzOrbitInverseCost p M U ((B-A:ℕ):ℝ) E := by
  let η:=ε/4
  have ht:0<η:=by dsimp [η];linarith
  obtain ⟨C,cp,shell⟩:=orbit_inverse_packet ht
  obtain ⟨G,gp,loss⟩:=hurwitz_fkm_log_budget ht
  refine ⟨2*C*G+1,by positivity,?_⟩
  intro p M U A B D E _ p3 mp up ab bp de ep a f g hf hg
  let H:ℝ:=(B-A:ℕ)
  let V:ℝ:=(E-D:ℕ)
  let J:ℝ:=(Nat.log 2 p+1:ℕ)
  let Q:=hurwitzOrbitInverseCost p M U H E
  let P:ℝ:=p
  let F := fun r:ZMod p => ∑ m∈Icc 1 M,∑ u∈Icc 1 U,
       f m*g u*(hurwitzIntervalDft p A B r*orbitInverseWave D E m u (a:ZMod p) (r:ZMod p))
  have p1:1≤P:=by dsimp only [P];exact_mod_cast (Fact.out:p.Prime).one_le
  have pp:=zero_lt_one.trans_le p1
  have q0:0≤Q:=by dsimp [Q,hurwitzOrbitInverseCost,H];positivity
  have budget: J≤G*P^η:=by
    have j1:1≤J:=by dsimp only [J];exact_mod_cast Nat.le_add_left 1 _
    have root:1≤ sqrt (3+2*log P):=by
      apply (le_sqrt (by norm_num) (by linarith [log_nonneg p1])).mpr;linarith [log_nonneg p1]
    exact (le_self_pow₀ j1 (by decide : (2:ℕ)≠0)).trans
      ((le_mul_of_one_le_right (sq_nonneg J) root).trans (loss (p:=p) (Fact.out:p.Prime).pos))
  have band: ‖∑ r∈Ico 1 p,F r‖≤2*C*G*P^ε*(P*Q) := by
    rw [hurwitz_opposite_packet_sum F]
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (fun b _=>(norm_sum_le ..).trans
      (sum_le_sum (fun i _=>shell p M U A B D E p3 mp up ab de ep a f g hf hg b i)))).trans
    simp only [sum_const,card_range,nsmul_eq_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat]
    change 2*(J*(C*(P^η)^3*(P*Q)))≤_
    calc
      _ ≤ 2*(G*P^η*(C*(P^η)^3*(P*Q))) := by gcongr
      _ = 2*C*G*(P^η)^4*(P*Q) := by ring
      _ = _ := by rw [←rpow_mul_natCast pp.le];push_cast;rw [show η*4=ε by dsimp [η];ring]
  have pr:1<P:=by dsimp only [P];exact_mod_cast (Fact.out:p.Prime).one_lt
  have rank : ‖((p:ℂ)-1)⁻¹*(∑ m∈Icc 1 M,f m)*(∑ u∈Icc 1 U,g u)*((B-A:ℕ):ℂ)*((E-D:ℕ):ℂ)‖ ≤
      P^ε*(P*Q) := by
    have z: ‖(p:ℂ)-1‖=P-1 := by
      rw [show (p:ℂ)-1=((P-1:ℝ):ℂ) by dsimp [P];push_cast;rfl,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (by linarith)]
    have hP:H≤P-1 := by
      rw [le_sub_iff_add_le];dsimp only [H,P]
      exact_mod_cast (show B-A+1≤p by omega)
    have vP:V≤P := Nat.cast_le.mpr ((Nat.sub_le ..).trans ep.le)
    have t:1≤ sqrt (E:ℝ) := by
      exact (le_sqrt (by norm_num) (Nat.cast_nonneg E)).mpr (by rw [one_pow];exact_mod_cast (show 1≤E by omega))
    have small:(M:ℝ)*U≤Q := by
      apply (le_mul_of_one_le_right (by positivity : 0≤(M:ℝ)*U) t).trans
      exact le_add_of_nonneg_right (by positivity)
    simp only [norm_mul,norm_inv,z,Complex.norm_natCast]
    calc
      _ ≤ (P-1)⁻¹*M*U*(P-1)*P := by
        have : 0<P-1 := by linarith
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (prefix_bound hf)
          (by positivity)) (prefix_bound hg) (norm_nonneg _) (by positivity)) hP
          (Nat.cast_nonneg _) (by positivity)) vP (Nat.cast_nonneg _) (by positivity)
      _ = P*((M:ℝ)*U) := by field_simp [show P-1≠0 by linarith]
      _ ≤ _ := (mul_le_mul_of_nonneg_left small pp.le).trans
        (le_mul_of_one_le_left (by positivity) (one_le_rpow p1 et.le))
  have eq:=congrArg norm (hurwitz_orbit_inverse_transform M U A B D E ep a f g)
  rw [norm_mul,Complex.norm_natCast] at eq
  apply le_of_mul_le_mul_left _ pp
  rw [eq]
  apply (norm_sub_le ..).trans
  exact (add_le_add band rank).trans_eq (by dsimp only [P,Q,H];ring)

set_option maxHeartbeats 800000 in

theorem hurwitz_orbit_inverse_block {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],3≤p → 0<d → 0<e → d≤H → e≤V → e≤U →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ (a : (ZMod p)ˣ) (s t : Bool),
    ‖hurwitzFkmDivisorBlock a s t H B V E K M L U d e‖*(sqrt ((H:ℝ)*M)*sqrt ((V:ℝ)*U)) ≤
      C*(1+log (p:ℝ))^2*(p:ℝ)^ε*hurwitzOrbitInverseCost p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e:ℕ):ℝ) := by
  obtain ⟨C,cp,win⟩:=hurwitz_reciprocity_gain_window
  obtain ⟨A,ap,box⟩:=hurwitz_orbit_inverse_interval ep
  refine ⟨36*C^2*A,by positivity,?_⟩
  intro p H B V E K M L U d e _ p3 dp e0 dh ev eu hb bh bp ve xv xp mk ul mp up a s t
  have pp:=(Fact.out:p.Prime).pos
  have hd : H/d≤B/d:=Nat.div_le_div_right hb
  have vv : V/e≤E/e:=Nat.div_le_div_right ve
  obtain ⟨hp,_,hcap⟩:=hurwitz_fkm_floor_bounds dp dh
  obtain ⟨vp,_,vcap⟩:=hurwitz_fkm_floor_bounds e0 ev
  let F:=hurwitzReciprocityGainWindow p d (K/d) s
  let G:=fun v u=>conj (hurwitzReciprocityGainWindow p e (L/e) t v u)
  let J:=sqrt (((H/d:ℕ):ℝ)*((d^2*(K/d+1):ℕ):ℝ))
  let R:=sqrt (((V/e:ℕ):ℝ)*((e^2*(L/e+1):ℕ):ℝ))
  let W:=C*(1+log (p:ℝ))
  let Q:=hurwitzOrbitInverseCost p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e:ℕ):ℝ)
  have jp : 0<J := by dsimp only [J];positivity
  have rp : 0<R := by dsimp only [R];positivity
  have qp : 0≤Q := by dsimp only [Q,hurwitzOrbitInverseCost];positivity
  have left : HurwitzReciprocityGainLipschitz (H/d) (B/d) (M/d) F (W/J) := win pp dp hp hd s
  have right : HurwitzReciprocityGainLipschitz (V/e) (E/e) (U/e) G (W/R) := (win pp e0 vp vv t).conj
  let c:=fun h v k u=>hurwitzFkmKernel a k h u v
  have eq : hurwitzFkmDivisorBlock a s t H B V E K M L U d e =
      ∑ h∈Ioc (H/d) (B/d),∑ v∈Ioc (V/e) (E/e),∑ k∈Icc 1 (M/d),∑ u∈Icc 1 (U/e),
        F h k*G v u*c h v k u := by
    simp only [hurwitzFkmDivisorBlock,hurwitzFkmBox,sum_product]
    apply sum_congr rfl;intro h _;apply sum_congr rfl;intro v _
    apply sum_congr rfl;intro k _;apply sum_congr rfl;intro u _
    simp only [F,G,c,hurwitzFkmKernel,hurwitzFkmBoxCoefficient,hurwitzFkmFirstArea,hurwitzFkmSecondArea,
      hurwitzReciprocityGainWindow]
    by_cases km: K/d<k <;> by_cases lu:L/e<u <;> simp [km,lu,mul_comm]
  have b:=hurwitz_reciprocity_gain_product_abel hp (hcap B bh) vp (vcap E xv) F G c left right
    (show 0≤A*(p:ℝ)^ε*Q by positivity) (fun i hi j hj f g hf hg=>?_ )
  · rw [eq]
    apply (mul_le_mul b (mul_le_mul (short_root dp dh mk) (short_root e0 ev ul) (by positivity)
      (by positivity)) (by positivity) (by positivity [left.positive,right.positive])).trans_eq
    change _*(2*J*(2*R))=_
    dsimp only [Q,W];field_simp;ring
  · change ‖∑ h∈Ioc (H/d) i,∑ v∈Ioc (V/e) j,hurwitzOppositeMatrix a (M/d) (U/e) f g h v‖ ≤ _
    rw [matrix_sum]
    have b:=box p (M/d) (U/e) _ i _ j p3 ((Nat.div_le_self ..).trans_lt mp)
      ((Nat.div_le_self ..).trans_lt up) (mem_Ioc.mp hi).1
      ((mem_Ioc.mp hi).2.trans_lt ((Nat.div_le_self ..).trans_lt bp)) (mem_Ioc.mp hj).1
      ((mem_Ioc.mp hj).2.trans_lt ((Nat.div_le_self ..).trans_lt xp)) a f g hf hg
    apply b.trans
    dsimp only [Q,hurwitzOrbitInverseCost]
    have ii:=(mem_Ioc.mp hi).2
    have jj:=(mem_Ioc.mp hj).2
    gcongr

set_option maxHeartbeats 1000000 in

private theorem orbit_inverse_shape {P H M V U d e h m v u D δ : ℝ}
    (p1 : 1≤P) (d1 : 1≤d) (e1 : 1≤e) (c1 : 1≤D)
    (hp : 0≤h) (mp : 0≤ m) (vp : 0≤ v) (up : 0≤u)
    (hd : h*d≤2*H) (md : m*d≤M) (ve : v*e≤2*V) (ue : u*e≤U)
    (first : M*U≤D*H*P^(-2*δ))
    (second : v≤D*P^(1-4*δ)) (cut:e≤D*P^δ) (third:P^(3*δ)≤V) :
    (d*e)*hurwitzOrbitInverseCost P m u h v ≤
      5*D*P^(-δ)*(sqrt (H*M)*sqrt (V*U)) := by
  have pp:=zero_lt_one.trans_le p1
  have dp:=zero_lt_one.trans_le d1
  have ep:=zero_lt_one.trans_le e1
  have cp:=zero_lt_one.trans_le c1
  have H0 : 0≤H := by linarith only [hd,mul_nonneg hp dp.le]
  have M0 : 0≤M := (mul_nonneg mp dp.le).trans md
  have V0 : 0≤V := by linarith only [ve,mul_nonneg vp ep.le]
  have U0 : 0≤U := (mul_nonneg up ep.le).trans ue
  let R:=D*P^(-δ)*(sqrt (H*M)*sqrt (V*U))
  have rp : 0≤R := by dsimp only [R];positivity
  have r2 : R^2=D^2*P^(-2*δ)*(H*M)*(V*U) := by
    dsimp only [R]
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),←rpow_mul_natCast pp.le]
    push_cast;rw [show -δ*2=-2*δ by ring];ring
  have rt : D*P^(-2*δ)*(H*M)*(V*U) ≤ R^2 := by
    rw [r2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by decide : (2:ℕ)≠0)) (by positivity))
      (by positivity)) (by positivity)
  have vd : v≤2*V := (le_mul_of_one_le_right vp e1).trans ve
  have cond : sqrt (P*v)/P ≤ D*P^(-2*δ) := by
    rw [div_le_iff₀ pp]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ P*(D^2*P^(1-4*δ)) :=
        mul_le_mul_of_nonneg_left (second.trans
          (mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by decide : (2:ℕ)≠0)) (by positivity))) pp.le
      _ = _ := by
        rw [mul_pow,mul_pow D,←rpow_mul_natCast pp.le];push_cast
        rw [show -2*δ*2=-4*δ by ring,show 1-4*δ=1+(-4*δ) by ring,rpow_add pp 1,rpow_one];ring
  have ecap : e≤D*P^(-2*δ)*V := by
    apply cut.trans
    calc
      _ = D*P^(-2*δ)*P^(3*δ) := by rw [mul_assoc,←rpow_add pp,show -2*δ+3*δ=δ by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left third (by positivity)
  have mu : m*d*(u*e)≤M*U:=mul_le_mul md ue (by positivity) M0
  have left : d*e*(m*u*sqrt v)≤2*R := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = (m*d*(u*e))*(m*d*(u*e))*v := by rw [mul_pow,mul_pow (m*u),sq_sqrt vp];ring
      _ ≤ (D*H*P^(-2*δ))*(M*U)*(2*V) :=
        mul_le_mul (mul_le_mul (mu.trans first) mu (by positivity) (by positivity)) vd
          vp (by positivity)
      _ = 2*(D*P^(-2*δ)*(H*M)*(V*U)) := by ring
      _ ≤ 2*R^2 := mul_le_mul_of_nonneg_left rt (by norm_num)
      _ ≤ _ := by rw [mul_pow];nlinarith [sq_nonneg R]
  have right : d*e*sqrt (h*m*u*(1+v*sqrt (P*v)/P))≤3*R := by
    apply le_of_sq_le_sq _ (by positivity)
    have ec:e+v*e*(sqrt (P*v)/P) ≤ 3*(D*P^(-2*δ)*V) := by
      apply (add_le_add ecap (mul_le_mul ve cond (by positivity) (by positivity))).trans_eq
      ring
    calc
      _ = (m*d*(u*e))*(h*d)*(e+v*e*(sqrt (P*v)/P)) := by
        rw [mul_pow,sq_sqrt (by positivity)];ring
      _ ≤ (M*U)*(2*H)*(3*(D*P^(-2*δ)*V)) := by
        exact mul_le_mul (mul_le_mul mu hd (by positivity) (by positivity)) ec (by positivity) (by positivity)
      _ = 6*(D*P^(-2*δ)*(H*M)*(V*U)) := by ring
      _ ≤ 6*R^2 := mul_le_mul_of_nonneg_left rt (by norm_num)
      _ ≤ _ := by rw [mul_pow];nlinarith [sq_nonneg R]
  rw [hurwitzOrbitInverseCost,mul_add]
  exact (add_le_add left right).trans_eq (by dsimp only [R];ring)

structure HurwitzOrbitInverseRegion (p H B V E M U : ℕ) (D δ:ℝ) : Prop where
  volume : (M:ℝ)*B*U*E≤(D*p)^2
  short : (M:ℝ)*U≤D*H*(p:ℝ)^(-2*δ)
  inverse : (E:ℝ)≤D*(p:ℝ)^(1-4*δ)
  lower : (p:ℝ)^(3*δ)≤V

private theorem orbit_inverse_volume {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U d e : ℕ) [Fact p.Prime],3≤p → 0<d → 0<e → d≤H → e≤V → d≤M → e≤U →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ {D δ : ℝ},1≤D → HurwitzOrbitInverseRegion p H B V E M U D δ → (e:ℝ)≤D*(p:ℝ)^δ →
    ∀ (a : (ZMod p)ˣ) (s t : Bool),
    (d:ℝ)*e*‖hurwitzFkmDivisorBlock a s t H B V E K M L U d e‖ ≤
      C*(1+log (p:ℝ))^2*D*(p:ℝ)^(-δ+ε) := by
  obtain ⟨C,cp,raw⟩:=hurwitz_orbit_inverse_block ep
  refine ⟨5*C,by positivity,?_⟩
  intro p H B V E K M L U d e _ p3 dp e0 dh ev dm eu hb bh bp ve xv xp mk ul mp up D δ c1 reg cut a s t
  have pp:=(Fact.out:p.Prime).pos
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  have dr : 1≤(d:ℝ) := by exact_mod_cast dp
  have er : 1≤(e:ℝ) := by exact_mod_cast e0
  have pr:=zero_lt_one.trans_le p1
  let Q:=hurwitzOrbitInverseCost p ((M/d:ℕ):ℝ) ((U/e:ℕ):ℝ)
        ((B/d-H/d:ℕ):ℝ) ((E/e:ℕ):ℝ)
  let Z:=sqrt ((H:ℝ)*M)*sqrt ((V:ℝ)*U)
  have zp : 0<Z := by dsimp only [Z];positivity [dp.trans_le dh,e0.trans_le ev,dp.trans_le dm,e0.trans_le eu]
  let Lg:=C*(1+log (p:ℝ))^2
  have lg0 : 0≤Lg := by dsimp only [Lg];positivity
  have b:=raw p H B V E K M L U d e p3 dp e0 dh ev eu hb bh bp ve xv xp mk ul mp up a s t
  have shape : ((d:ℝ)*e)*Q≤5*D*(p:ℝ)^(-δ)*Z := by
    apply orbit_inverse_shape p1 dr er c1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _ _ _ reg.short _ cut reg.lower
    · exact_mod_cast ((Nat.mul_le_mul_right d (Nat.sub_le (B/d) (H/d))).trans (Nat.div_mul_le_self B d)).trans bh
    · exact_mod_cast Nat.div_mul_le_self M d
    · exact_mod_cast (Nat.div_mul_le_self E e).trans xv
    · exact_mod_cast Nat.div_mul_le_self U e
    · exact (Nat.cast_le.mpr (Nat.div_le_self E e)).trans reg.inverse
  apply le_of_mul_le_mul_right _ zp
  rw [mul_assoc ((d:ℝ)*e)]
  apply (mul_le_mul_of_nonneg_left b (show 0≤(d:ℝ)*e by positivity)).trans
  calc
    _ = Lg*(p:ℝ)^ε*((d:ℝ)*e*Q) := by dsimp only [Lg,Q];ring
    _ ≤ Lg*(p:ℝ)^ε*(5*D*(p:ℝ)^(-δ)*Z) := mul_le_mul_of_nonneg_left shape (by positivity)
    _ = _ := by dsimp only [Lg];rw [rpow_add pr];ring

theorem hurwitz_orbit_inverse_primitive {ε : ℝ} (ep : 0<ε) : ∃ C : ℝ,0≤C ∧
    ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],3≤p → M≤H → U≤V →
    H≤B → B≤2*H → B<p → V≤E → E≤2*V → E<p → M≤2*(K+1) → U≤2*(L+1) → M<p → U<p →
    ∀ {D δ : ℝ},1≤D → 0≤δ → HurwitzOrbitInverseRegion p H B V E M U D δ →
    ∀ sg s t : Bool,‖hurwitzFkmPrimitiveCell (hurwitzFkmPhase p sg) s t H B V E K M L U‖≤
      C*D*(p:ℝ)^(-δ+ε) := by
  have ht : 0<ε/2 := by linarith
  obtain ⟨A,ap,early⟩:=orbit_inverse_volume ht
  obtain ⟨B',bp',late⟩:=hurwitz_fkm_divisor_block_tail ht
  obtain ⟨G,gp,logs⟩:=polylog_loss 4 ht
  refine ⟨(A+B')*G,by positivity,?_⟩
  intro p H B V E K M L U _ p3 mh uv hb bl bp ve el eu mk ul mp up D δ c1 d0 reg sg s t
  have p1 : 1≤(p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).one_le
  have p0:=zero_lt_one.trans_le p1
  let W:=D
  have wp:0<W:=zero_lt_one.trans_le c1
  have cap:=reg.volume
  let X:=W*(p:ℝ)^δ
  have wx : W≤X := le_mul_of_one_le_right wp.le (one_le_rpow p1 d0)
  let F:=hurwitzFkmDivisorBlock (hurwitzFkmPhase p sg) s t H B V E K M L U
  let R:=1+log (p:ℝ)
  have r1 : 1≤R := by dsimp only [R];linarith [log_nonneg p1]
  let Z:=(A+B')*R^2*D*(p:ℝ)^(-δ+ε/2)
  have z0 : 0≤Z := by dsimp only [Z];positivity
  have point (d : ℕ) (hd : d∈Icc 1 M) (e : ℕ) (he : e∈Icc 1 U) : (d:ℝ)*e*‖F d e‖≤Z := by
    have dp : 0<d:=(mem_Icc.mp hd).1
    have e0 : 0<e:=(mem_Icc.mp he).1
    have dm := (mem_Icc.mp hd).2
    have ee := (mem_Icc.mp he).2
    have de : 0<(d:ℝ)*e := by positivity [dp,e0]
    rcases lt_or_ge ((d:ℝ)*e) X with small|big
    · have dr : (1:ℝ)≤d := by exact_mod_cast dp
      have dx : (e:ℝ)≤X := (le_mul_of_one_le_left (Nat.cast_nonneg _) dr).trans small.le
      have g:=early p H B V E K M L U d e p3 dp e0 (dm.trans mh) (ee.trans uv) dm ee hb bl bp ve el eu
        mk ul mp up c1 reg dx (hurwitzFkmPhase p sg) s t
      apply g.trans
      dsimp only [Z,R];gcongr;exact le_add_of_nonneg_right bp'
    · have g:=late p H B V E K M L U d e dp e0 (Nat.mul_le_mul mh uv) wp (wx.trans big) cap sg s t
      apply (mul_le_mul_of_nonneg_left g de.le).trans
      calc
        _ = B'*W*(p:ℝ)^(ε/2)/((d:ℝ)*e) := by field_simp
        _ ≤ B'*W*(p:ℝ)^(ε/2)/X := div_le_div_of_nonneg_left (by positivity) (wp.trans_le wx) big
        _ = B'*(p:ℝ)^(-δ+ε/2) := by
          dsimp only [X,W];rw [rpow_add p0,rpow_neg p0.le];field_simp
        _ ≤ Z := by
          dsimp only [Z]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (le_add_of_nonneg_left ap).trans ((le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ r1 : 1≤R^2)).trans (le_mul_of_one_le_right (by positivity) c1))
  rw [hurwitz_fkm_primitive_reduction _ _ _ _ _ _ _ _ _ _ _ mp up]
  apply (hurwitz_reciprocity_gain_harmonic mp up F z0 point).trans
  calc
    _ = (A+B')*D*(p:ℝ)^(-δ+ε/2)*R^4 := by dsimp only [Z,R];ring
    _ ≤ (A+B')*D*(p:ℝ)^(-δ+ε/2)*(G*(p:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left (logs p1) (by positivity)
    _ = _ := by rw [show -δ+ε=(-δ+ε/2)+ε/2 by ring,rpow_add p0 (-δ+ε/2)];ring

private theorem orbit_inverse_density {p H B V E M U : ℕ} {D δ:ℝ}
    (reg:HurwitzOrbitInverseRegion p H B V E M U D δ) (p1:1≤(p:ℝ)) (cp:0<D) (du:δ≤1) :
    (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤D*(p:ℝ)^(1-δ)*p := by
  have b:1≤(p:ℝ)^(1-δ):=one_le_rpow p1 (by linarith)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
    sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
  rw [show (M:ℝ)*B*(U*E)=(M:ℝ)*B*U*E by ring]
  exact reg.volume.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right cp.le b) (by positivity)) 2)

structure HurwitzOrbitInverseCell (p H B V E K M L U : ℕ) (D δ : ℝ) : Prop where
  longLeft : 0<H ∧ H≤B ∧ B≤2*H ∧ B<p
  longRight : 0<V ∧ V≤E ∧ E≤2*V ∧ E<p
  shortLeft : M≤H ∧ M≤2*(K+1)
  shortRight : U≤V ∧ U≤2*(L+1)
  shape : HurwitzOrbitInverseRegion p H B V E M U D δ ∨
    HurwitzOrbitInverseRegion p V E H B U M D δ

set_option maxHeartbeats 800000 in

theorem hurwitz_orbit_inverse_physical {ε : ℝ} (ep : 0<ε) :
    ∃ C : ℝ,0≤C ∧ ∀ (p H B V E K M L U : ℕ) [Fact p.Prime],3≤p →
    ∀ {D δ : ℝ},1≤D → 0≤δ → δ≤1 → HurwitzOrbitInverseCell p H B V E K M L U D δ →
    ∀ s t : Bool,‖hurwitzReciprocityGainPhysical p H B V E K M L U s t‖≤C*D*(p:ℝ)^(-δ+ε) := by
  obtain ⟨A,ap,block⟩:=hurwitz_orbit_inverse_primitive ep
  obtain ⟨B',bp',diff⟩:=hurwitz_fkm_change_density ep
  obtain ⟨G,gp,finite⟩:=physical_difference
  refine ⟨A+B'+G,by positivity,?_⟩
  intro p H B V E K M L U _ p3 D δ c1 d0 du cell s t
  obtain ⟨⟨hp,hb,bh,bp⟩,⟨vp,ve,ev,xp⟩,⟨mh,mk⟩,⟨uv,ul⟩,reg⟩:=cell
  have mp:=mh.trans_lt (hb.trans_lt bp)
  have up:=uv.trans_lt (ve.trans_lt xp)
  have p1 : (1:ℝ)≤p := by exact_mod_cast (Fact.out:p.Prime).one_le
  have pr:=zero_lt_one.trans_le p1
  have cp:=zero_lt_one.trans_le c1
  let q:=hurwitzFkmPhase p (s.xor t)
  let F:=hurwitzFkmPrimitiveCell q s t H B V E K M L U
  let X:=∑ k∈Ioc K M,∑ u∈Ioc L U,hurwitzOppositeSignedWindow p k u H B V E s t
  have facts : ‖F‖≤A*D*(p:ℝ)^(-δ+ε) ∧
      (sqrt (M:ℝ)*sqrt (B:ℝ))*(sqrt (U:ℝ)*sqrt (E:ℝ))≤D*(p:ℝ)^(1-δ)*p := by
    rcases reg with h|h
    · exact ⟨block p H B V E K M L U p3 mh uv hb bh bp ve ev xp mk ul mp up c1 d0 h _ s t,
        orbit_inverse_density h p1 cp du⟩
    · have w:=hurwitz_fkm_primitive_swap q s t H B V E K M L U
      change F=_ at w
      rw [w,RCLike.norm_conj,mul_comm (sqrt (M:ℝ)*sqrt (B:ℝ))]
      exact ⟨block p V E H B L U K M p3 uv mh ve ev xp hb bh bp ul mk up mp c1 d0 h _ t s,
        orbit_inverse_density h p1 cp du⟩
  have err : ‖X-F‖≤B'*D*(p:ℝ)^(-δ+ε) := by
    apply (diff p H B V E K M L U bp up (by positivity) facts.2 s t).trans_eq
    rw [show -δ+ε=(1-δ)+(-1+ε) by ring,rpow_add pr (1-δ) (-1+ε)];ring
  have orig : ‖X‖≤(A+B')*D*(p:ℝ)^(-δ+ε) := by
    have a:=norm_add_le (X-F) F
    rw [sub_add_cancel] at a
    exact a.trans ((add_le_add err facts.1).trans_eq (by ring))
  let Y:=hurwitzReciprocityGainPhysical p H B V E K M L U s t
  have tr : ‖Y-X‖≤G*D*(p:ℝ)^(-δ+ε) := by
    apply (finite p H B V E K M L U bp mp xp up s t).trans
    exact mul_le_mul (le_mul_of_one_le_right gp c1) (rpow_le_rpow_of_exponent_le p1 (by linarith))
      (by positivity) (by positivity)
  have a:=norm_add_le (Y-X) X
  rw [sub_add_cancel] at a
  exact a.trans ((add_le_add tr orig).trans_eq (by ring))

set_option maxHeartbeats 1000000 in
private theorem orbit_inverse_cover_directed {p H B V E M U : ℕ} {W:ℝ} (p16:16≤p)
    (hb:H≤B) (bp:B<p) (ve:V≤E) (ev:E≤2*V) (ord:V≤H) (w1:1≤W)
    (cap:(M:ℝ)*B*U*E≤(W*p)^2) (axis:(M:ℝ)*U*(p:ℝ)^(6/7:ℝ)≤(H:ℝ)*V) :
    HurwitzOrbitInverseRegion p H B V E M U (2*W) (1/14) ∨
    HurwitzReciprocityGainRegion p H B V E M U (2*W) (1/14) := by
  have p1:1≤(p:ℝ):=by exact_mod_cast (show 1≤p by omega)
  have pp:=zero_lt_one.trans_le p1
  have wp:=zero_lt_one.trans_le w1
  have hp:(H:ℝ)≤p:=Nat.cast_le.mpr (hb.trans bp.le)
  have ep:(E:ℝ)≤2*V:=by exact_mod_cast ev
  have mul (x y:ℝ):(p:ℝ)^x*(p:ℝ)^y=(p:ℝ)^(x+y) := (rpow_add pp x y).symm
  have lower : (M:ℝ)*U≤(H:ℝ)*V*(p:ℝ)^(-(6/7:ℝ)) := by
    rw [rpow_neg pp.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr axis
  rcases lt_or_ge (V:ℝ) ((p:ℝ)^(3/14:ℝ)) with small|big
  · right;left
    have s : (M:ℝ)*U≤(p:ℝ)^(5/14:ℝ) := by
      apply lower.trans
      calc
        _ ≤ (p:ℝ)*(p:ℝ)^(3/14:ℝ)*(p:ℝ)^(-(6/7:ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hp small.le (by positivity) (by positivity)) (by positivity)
        _ = _ := by rw [mul_comm (p:ℝ) ((p:ℝ)^(3/14:ℝ)),←rpow_add_one pp.ne',mul];norm_num
    have t : 2≤(p:ℝ)^(2/7:ℝ) := by
      have k:(2:ℝ)^4≤(p:ℝ):=by rw [show (2:ℝ)^4=16 by norm_num];exact_mod_cast p16
      have j:=rpow_le_rpow (by positivity : 0≤(2:ℝ)^4) k (by norm_num : (0:ℝ)≤2/7)
      apply le_trans _ j
      rw [←rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      exact (rpow_one (2:ℝ)).symm.le.trans (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    calc
      _ = (M:ℝ)*U*B*E := by ring
      _ ≤ (p:ℝ)^(5/14:ℝ)*p*((p:ℝ)^(2/7:ℝ)*(p:ℝ)^(3/14:ℝ)) :=
        mul_le_mul (mul_le_mul s (Nat.cast_le.mpr bp.le) (by positivity) (by positivity))
          (ep.trans (mul_le_mul t small.le (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = _ := by
        rw [←rpow_add_one pp.ne',mul,mul,←rpow_mul_natCast pp.le];norm_num
  rcases le_total (V:ℝ) ((p:ℝ)^(5/7:ℝ)) with mid|large
  · left
    refine ⟨cap.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : W≤2*W) (by positivity)) 2),?_,?_,?_⟩
    · apply lower.trans
      calc
        _ ≤ (H:ℝ)*(p:ℝ)^(5/7:ℝ)*(p:ℝ)^(-(6/7:ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mid (by positivity)) (by positivity)
        _ = H*(p:ℝ)^(-2*(1/14:ℝ)) := by rw [mul_assoc,mul];norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) (by linarith : 1≤2*W)) (by positivity)
    · rw [show 1-4*(1/14:ℝ)=5/7 by norm_num]
      exact ep.trans (mul_le_mul (by linarith : 2≤2*W) mid (by positivity) (by positivity))
    · exact (show (p:ℝ)^(3*(1/14:ℝ))=(p:ℝ)^(3/14:ℝ) by norm_num).le.trans big
  right;right
  have vol:(M:ℝ)*U*((H:ℝ)*V)≤(W*p)^2 := by
    apply le_trans _ cap
    rw [show (M:ℝ)*B*U*E=(M:ℝ)*U*((B:ℝ)*E) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr hb)
      (Nat.cast_le.mpr ve) (by positivity) (by positivity)) (by positivity)
  have prod:(M:ℝ)*U≤W*(p:ℝ)^(4/7:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (show 0<(p:ℝ)^(6/7:ℝ) by positivity)
    calc
      _ = (M:ℝ)*U*((M:ℝ)*U*(p:ℝ)^(6/7:ℝ)) := by ring
      _ ≤ (W*p)^2 := (mul_le_mul_of_nonneg_left axis (by positivity)).trans vol
      _ = _ := by
        rw [mul_pow,mul_pow W ((p:ℝ)^(4/7:ℝ)),←rpow_mul_natCast pp.le,mul_assoc,mul]
        norm_num
  constructor
  · apply prod.trans
    calc
      _ = W*(p:ℝ)^(5/7:ℝ)*(p:ℝ)^(-2*(1/14:ℝ)) := by rw [mul_assoc,mul];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : W≤2*W) large
        (by positivity) (by positivity)) (by positivity)
  · apply cap.trans
    apply pow_le_pow_left₀ (by positivity) _ 2
    calc
      W*p = W*(p:ℝ)^(5/7:ℝ)*(p:ℝ)^(1/2-3*(1/14:ℝ)) := by rw [mul_assoc,mul];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : W≤2*W)
        (large.trans (Nat.cast_le.mpr ord)) (by positivity) (by positivity)) (by positivity)

theorem hurwitz_orbit_inverse_cover {ε:ℝ} (et:0<ε):
    ∃ C:ℝ,0≤C ∧ ∀ (p H B V E K M L U:ℕ) [Fact p.Prime],16≤p →
    0<H → H≤B → B≤2*H → B<p → 0<V → V≤E → E≤2*V → E<p →
    M≤H → M≤2*(K+1) → U≤V → U≤2*(L+1) →
    ∀ {W:ℝ},1≤W → (M:ℝ)*B*U*E≤(W*p)^2 →
    (M:ℝ)*U*(p:ℝ)^(6/7:ℝ)≤(H:ℝ)*V →
    ∀ s t:Bool,‖hurwitzReciprocityGainPhysical p H B V E K M L U s t‖ ≤
      C*W*(p:ℝ)^(-(1/14:ℝ)+ε) := by
  obtain ⟨A,ap,a⟩:=hurwitz_orbit_inverse_physical et
  obtain ⟨G,gp,g⟩:=hurwitz_reciprocity_gain_physical et
  refine ⟨2*(A+G),by positivity,?_⟩
  intro p H B V E K M L U _ p16 hp hb bh bp vp ve ev ep mh mk uv ul W w1 cap axis s t
  have wp:=zero_lt_one.trans_le w1
  have shape : HurwitzOrbitInverseCell p H B V E K M L U (2*W) (1/14) ∨
      HurwitzReciprocityGainPhysicalCell p H B V E K M L U (2*W) (1/14) := by
    have left:0<H ∧ H≤B ∧ B≤2*H ∧ B<p:=⟨hp,hb,bh,bp⟩
    have right:0<V ∧ V≤E ∧ E≤2*V ∧ E<p:=⟨vp,ve,ev,ep⟩
    rcases le_total V H with ord|ord
    · rcases orbit_inverse_cover_directed p16 hb bp ve ev ord w1 cap axis with h|h
      · exact .inl ⟨left,right,⟨mh,mk⟩,⟨uv,ul⟩,.inl h⟩
      · exact .inr ⟨left,right,⟨mh,mk⟩,⟨uv,ul⟩,.inl h⟩
    · rw [show (M:ℝ)*B*U*E=(U:ℝ)*E*M*B by ring] at cap
      rw [mul_comm (M:ℝ) (U:ℝ),mul_comm (H:ℝ) (V:ℝ)] at axis
      rcases orbit_inverse_cover_directed p16 ve ep hb bh ord w1 cap axis with h|h
      · exact .inl ⟨left,right,⟨mh,mk⟩,⟨uv,ul⟩,.inr h⟩
      · exact .inr ⟨left,right,⟨mh,mk⟩,⟨uv,ul⟩,.inr h⟩
  rcases shape with h|h
  · apply (a p H B V E K M L U (by omega) (by linarith : 1≤2*W) (by norm_num : (0:ℝ)≤1/14)
      (by norm_num) h s t).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg gp wp.le]
  · apply (g p H B V E K M L U (by linarith : 1≤2*W) (by norm_num : (0:ℝ)≤1/14)
      (by norm_num) h s t).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg ap wp.le]

end YoungWu
end
