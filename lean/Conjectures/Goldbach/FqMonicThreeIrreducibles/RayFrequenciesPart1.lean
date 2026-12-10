import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart2
import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart2
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

section

namespace FqMonicThree.RayApprox
open Polynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

def Kills (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) : Prop :=
  ∀j<H,L (g*X^j)=0

/-- H+1 coefficient variables, H equations. No positive H assumption, no Laurent division. -/
theorem monic_annihilator [Fintype K] (L : K[X] →ₗ[K] K) (H : ℕ) :
    ∃g:K[X],g.Monic ∧ g.natDegree≤H ∧ Kills L H g := by
  let V := Polynomial.degreeLT K (H+1)
  let : Fintype V := Fintype.ofEquiv (Fin (H+1)→K) (Polynomial.degreeLTEquiv K (H+1)).symm.toEquiv
  let f := fun (v : V) (j:Fin H) => L (v.1*X^(j:ℕ))
  have ht : Fintype.card (Fin H→K)<Fintype.card V := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv K (H+1)).toEquiv]
    simp only [Fintype.card_fun,Fintype.card_fin]
    exact pow_lt_pow_right₀ (Fintype.one_lt_card) (by omega)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f ht
  let u : V := x-y
  let p : K[X] := u.1
  have hp : p≠0 := by
    intro h
    exact hxy (Subtype.ext (sub_eq_zero.mp (show x.1-y.1=0 from h)))
  have hd : p.natDegree<H+1 := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp u.2)
  have hkill : Kills L H p := by
    intro j hj
    have hj' := congrFun he ⟨j,hj⟩
    change L ((x.1-y.1)*X^j)=0
    rw [sub_mul,map_sub,sub_eq_zero]
    exact hj'
  refine ⟨p*C p.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hp,?_,?_⟩
  · rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp))]
    omega
  · intro j hj
    have h : p * C p.leadingCoeff⁻¹ * X^j = p.leadingCoeff⁻¹ • (p*X^j) := by
      rw [← C_mul'];ring
    rw [h,map_smul,hkill j hj,smul_zero]

/-- Degree-minimal among *all* monic annihilators; tie-breaking on polynomials is unnecessary. -/
theorem minimal_annihilator [Fintype K] (L : K[X] →ₗ[K] K) (H : ℕ) :
    ∃g:K[X],g.Monic ∧ g.natDegree≤H ∧ Kills L H g ∧
       ∀r:K[X],r.Monic → Kills L H r → g.natDegree≤r.natDegree := by
  classical
  obtain ⟨g,hg,hd,hk⟩ := monic_annihilator L H
  let P := fun n:ℕ => ∃r:K[X],r.Monic ∧ r.natDegree=n ∧ Kills L H r
  have hex : ∃n,P n := ⟨g.natDegree,g,hg,rfl,hk⟩
  obtain ⟨r,hr,he,hrk⟩ := Nat.find_spec hex
  have hle := Nat.find_min' hex (show P g.natDegree from ⟨g,hg,rfl,hk⟩)
  refine ⟨r,hr,by omega,hrk,?_⟩
  intro q hq hqk
  rw [he]
  exact Nat.find_min' hex (show P q.natDegree from ⟨q,hq,rfl,hqk⟩)

theorem kill_small_multiple (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hk : Kills L H g)
    (Q : K[X]) (hQ : Q.natDegree<H) : L (g*Q)=0 := by
  calc
    _ = L (g*∑i∈Finset.range (Q.natDegree+1),C (Q.coeff i)*X^i) :=
      congrArg (fun p => L (g*p)) Q.as_sum_range_C_mul_X_pow
    _ = ∑i∈Finset.range (Q.natDegree+1),L (g*(C (Q.coeff i)*X^i)) := by rw [Finset.mul_sum,map_sum]
    _ = 0 := Finset.sum_eq_zero fun i hi => by
      have h : g*(C (Q.coeff i)*X^i) = (Q.coeff i) • (g*X^i) := by rw [←C_mul'];ring
      rw [h,map_smul,hk i (by have := Finset.mem_range.mp hi;omega),smul_zero]

noncomputable def residual (L : K[X] →ₗ[K] K) (g : K[X]) : K[X] →ₗ[K] K :=
  L - L.comp (Polynomial.modByMonicHom g)

theorem residual_eq_quotient (L : K[X] →ₗ[K] K) (g P : K[X]) :
    residual L g P = L (g*(P /ₘ g)) := by
  change L P-L (P %ₘ g)=_
  have h := congrArg L (Polynomial.modByMonic_add_div P g)
  rw [map_add] at h
  exact sub_eq_iff_eq_add.mpr (by rw [←h,add_comm])

/-- Strict cutoff i<H+deg g. At H=0 we only divide lower-degree polynomials, giving zero. -/
theorem residual_low (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hg : g.Monic) (hk : Kills L H g)
    (P : K[X]) (hP : P.natDegree<H+g.natDegree) : residual L g P=0 := by
  rw [residual_eq_quotient]
  by_cases h : H=0
  · subst H
    have hj : P.degree<g.degree := by
      rw [degree_eq_natDegree hg.ne_zero]
      exact P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using hP))
    rw [(divByMonic_eq_zero_iff hg).mpr hj,mul_zero,map_zero]
  · apply kill_small_multiple L H g hk
    rw [natDegree_divByMonic _ hg]
    omega

theorem primitive_residue (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hg : g.Monic) (hk : Kills L H g)
    (hmin : ∀r:K[X],r.Monic → Kills L H r → g.natDegree≤r.natDegree)
    (r : K[X]) (hr : r.Monic) (hlt : r.natDegree<g.natDegree) :
    ∃j<H, L ((r*X^j)%ₘg)≠0 := by
  by_contra! h
  have hc : Kills L H r := by
    intro j hj
    have hd : (r*X^j).natDegree<H+g.natDegree := by
      rw [natDegree_mul hr.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
      omega
    have hl := residual_low L H g hg hk (r*X^j) hd
    change L (r*X^j)-L ((r*X^j)%ₘg)=0 at hl
    exact (sub_eq_zero.mp hl).trans (h j hj)
  exact (Nat.not_le_of_gt hlt) (hmin r hr hc)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

theorem against_basis (L : K[X] →ₗ[K] K) (p : K[X]) :
    L p = ∑i∈Finset.range (p.natDegree+1), L (X^i)*p.coeff i := by
  calc
    _ = L (∑i∈Finset.range (p.natDegree+1),C (p.coeff i)*X^i) := congrArg L p.as_sum_range_C_mul_X_pow
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [C_mul',map_smul,smul_eq_mul,mul_comm]

noncomputable def highWeights (L : K[X] →ₗ[K] K) (g : K[X]) (n : ℕ) : ℕ→K :=
  fun i => residual L g (X^(n-i))

/-- σ ≥ n−H−deg g is the count of *free* top coefficients. At i=0 the fixed
leading coefficient of a monic is also present; it is not an extra free coordinate. -/
theorem residual_phase (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hg : g.Monic) (hk : Kills L H g)
    (n ℓ : ℕ) (hcut : n-(H+g.natDegree)≤ℓ) (hlen : ℓ≤n)
    (p:K[X]) (hn : p.natDegree=n) :
    residual L g p = phaseAt K ℓ (highWeights L g n) p.reverse := by
  let f := fun i => residual L g (X^i)*p.coeff i
  have he : residual L g p=∑i∈Finset.range (n+1),f i := by simpa only [hn,f] using against_basis (residual L g) p
  calc
    _ = ∑i∈Finset.range (n+1), f i := he
    _ = ∑j∈Finset.range (n+1),f (n-j) := by
      symm;simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (n+1)
    _ = ∑j∈Finset.range (ℓ+1),f (n-j) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hh
      have hj' := Finset.mem_range.mp hj
      have hh' : ℓ+1≤j := by simpa using hh
      have hdeg : (X^(n-j):K[X]).natDegree<H+g.natDegree := by rw [natDegree_X_pow];omega
      simp only [f,residual_low L H g hg hk _ hdeg,zero_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j≤n := by have := Finset.mem_range.mp hj;omega
      simp only [f,highWeights,coeff_reverse,hn,revAt_le hjn]

theorem split_leading_phase (L : K[X] →ₗ[K] K) (g : K[X]) (n ℓ : ℕ)
    (p:K[X]) (hm:p.Monic) :
    phaseAt K ℓ (highWeights L g n) p.reverse =
       residual L g (X^n) + ∑j∈Finset.range ℓ,
         highWeights L g n (j+1)*p.reverse.coeff (j+1) := by
  unfold phaseAt
  rw [Finset.sum_range_succ']
  simp only [coeff_zero_reverse,hm.leadingCoeff,highWeights,Nat.sub_zero,mul_one,add_comm]

noncomputable def residueTest (L : K[X] →ₗ[K] K) (g : K[X]) (hg:g.Monic) (ψ : AddChar K ℂ) :
    (AdjoinRoot g)ˣ → ℂ := fun u => ψ (L (AdjoinRoot.modByMonicHom hg u.1))

theorem residueTest_norm [Finite K] (L : K[X] →ₗ[K] K) (g : K[X]) (hg:g.Monic) (ψ : AddChar K ℂ)
    (u:(AdjoinRoot g)ˣ) : ‖residueTest L g hg ψ u‖=1 := by simp [residueTest]

theorem true_poly_phase (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hg : g.Monic) (hk : Kills L H g)
    (n ℓ : ℕ) (hcut : n-(H+g.natDegree)≤ℓ) (hlen : ℓ≤n)
    (p : GoodPolynomial K g) (hn : p.1.natDegree=n) (ψ : AddChar K ℂ) :
    ψ (L p.1) = residueTest L g hg ψ (residueUnit K p.1 g p.2.2) *
      ψ (phaseAt K ℓ (highWeights L g n) p.1.reverse) := by
  rw [residueTest,residueUnit_val,AdjoinRoot.modByMonicHom_mk,←ψ.map_add_eq_mul,←residual_phase L H g hg hk n ℓ hcut hlen p.1 hn]
  apply congrArg ψ
  change L p.1=L (Polynomial.modByMonic p.1 g)+(L p.1-L (Polynomial.modByMonic p.1 g))
  abel

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K]

/-- The true original frequency used by the additive Fourier circle. -/
noncomputable def inputLinear {m : ℕ} (a : Fin m→K) : K[X] →ₗ[K] K where
  toFun p := ∑i:Fin m,a i*p.coeff i
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' x p := by simp [Finset.mul_sum,mul_left_comm]

theorem input_character {m : ℕ} (a : Fin m→K) (ψ : AddChar K ℂ) (p:K[X]) :
    frequencyChar ψ a (lowerCoeffs m p)=ψ (inputLinear a p) := rfl

theorem prim_character (L : K[X] →ₗ[K] K) (H : ℕ) (g : K[X]) (hg:g.Monic) (hk:Kills L H g)
    (hmin : ∀r:K[X],r.Monic → Kills L H r → g.natDegree≤r.natDegree)
    (r:K[X]) (hr:r.Monic) (hlt:r.natDegree<g.natDegree) (ψ:AddChar K ℂ) (hψ:ψ≠1) :
    ∃s:K[X],ψ (L ((r*s)%ₘg))≠1 := by
  classical
  obtain ⟨j,_,hv⟩ := primitive_residue L H g hg hk hmin r hr hlt
  obtain ⟨y,hy⟩ := AddChar.ne_one_iff.mp hψ
  let b := y / L ((r*X^j)%ₘg)
  refine ⟨C b*X^j,?_⟩
  have hm : r*(C b*X^j)=b • (r*X^j) := by rw [←C_mul'];ring
  rw [hm,smul_modByMonic,map_smul,smul_eq_mul,show b*L ((r*X^j)%ₘg)=y from div_mul_cancel₀ _ hv]
  exact hy

noncomputable def realSpectrum [Finite K] {m : ℕ} (a : Fin m→K) (ψ : AddChar K ℂ)
    (c:Option K) : ℂ :=
  match c with
  | none => fullPrimeSpectrum m (frequencyChar ψ a)
  | some c => flaggedPrimeSpectrum m c (frequencyChar ψ a)

noncomputable def actualTest {m : ℕ} (a : Fin m→K) (ψ : AddChar K ℂ) (c:Option K)
    (p:K[X]) : ℂ := if matchCoeff K c p then ψ (inputLinear a p) else 0

theorem spectrum_as_true_sum [Fintype K] {m : ℕ} (a : Fin m→K) (ψ : AddChar K ℂ) (c:Option K) :
    realSpectrum a ψ c =
       (∑p∈monicDegreePolys K (m+flagNumber c),(polyMangoldt K p:ℂ)*actualTest a ψ c p)/
          (Fintype.card K:ℂ)^m := by
  cases c with
  | none =>
    simp [realSpectrum,fullPrimeSpectrum,coeffFourier,rawCoeffFourier,actualTest,matchCoeff,
      flagNumber,input_character,Nat.card_eq_fintype_card]
  | some c =>
    simp only [realSpectrum,flaggedPrimeSpectrum,coeffFourier,rawCoeffFourier,Finset.sum_filter,
      flagNumber,actualTest,matchCoeff,Option.some.injEq,forall_eq',input_character,
      mul_ite,mul_zero,Nat.card_eq_fintype_card]

theorem original_frequency_budget [Fintype K] [DecidableEq K] {m : ℕ}
    (a : Fin m→K) (ψ : AddChar K ℂ) (c : Option K) (H : ℕ) (g : K[X]) (hg:g.Monic)
    [Fintype (AdjoinRoot g)ˣ] (hkill:Kills (inputLinear a) H g) (ℓ k : ℕ)
    (hn : 0<m+flagNumber c) (hc : c=none ∨ 0<ℓ) (hk : LevelSaving c ℓ k)
    (cut : (m+flagNumber c)-(H+g.natDegree)≤ℓ) (hlen:ℓ≤m+flagNumber c)
    (hχ : ∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ,χ≠1 →
      ‖mixedLambdaAt K g ℓ (m+flagNumber c) χ‖ ≤
        ((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(m+flagNumber c))) :
    ‖realSpectrum a ψ c -
      (Fintype.card K:ℂ)^(flagNumber c) * mixedModelAt K g ℓ
        (highWeights (inputLinear a) g (m+flagNumber c)) ψ c (residueTest (inputLinear a) g hg ψ)‖ ≤
        ((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(g.natDegree+ℓ-k)/(Fintype.card K:ℝ)^m)
          +2*g.natDegree/(Fintype.card K:ℝ)^m := by
  rw [spectrum_as_true_sum]
  apply full_all_normalized K g hg ℓ k m _ ψ c hc hk hn _ (residueTest_norm _ _ _ _) _ _ _ hχ
  · intro p;unfold actualTest;split_ifs <;> simp
  · intro p hp
    unfold actualTest
    by_cases h : matchCoeff K c p.1
    · simp only [h,ite_true]
      exact true_poly_phase _ H g hg hkill _ ℓ cut hlen p ((mem_goodDegree_iff K g _ p).mp hp) ψ
    · simp [h]

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

variable {K : Type*} [Field K]

noncomputable def middleTranslate (ℓ j : ℕ) (hj : 0<j) (t:K) : unitsAt K ℓ :=
  zeroUnitAt K ℓ ⟨classAt K ℓ (C t*X^j),by
    change evalAtZero K ℓ (classAt K ℓ (C t*X^j))=0
    rw [evalAtZero_mk,coeff_mul_X_pow']
    simp [hj.ne']⟩

theorem middleTranslate_val (ℓ j : ℕ) (hj : 0<j) (t:K) :
    ((middleTranslate ℓ j hj t).1 : TruncAt K ℓ) = classAt K ℓ (lastJetPoly K j t) := by
  unfold middleTranslate
  rw [zeroUnitAt_val]
  change 1 + classAt K ℓ (C t*X^j) = classAt K ℓ (1+C t*X^j)
  rw [map_add,map_one]

theorem highest_phase (ℓ j : ℕ) (hj : j≤ℓ) (w:ℕ→K) (hhigh : ∀ i : ℕ, (j < i) → (i ≤ ℓ) → w i=0)
    (p:K[X]) (h0:p.coeff 0=1) (t:K) :
    phaseAt K ℓ w (p*lastJetPoly K j t)=phaseAt K ℓ w p+w j*t := by
  simp only [phaseAt,mul_lastJet_coeff,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [h0]
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with h|h
    · simp [not_le.mpr h]
    · simp [hhigh i h (by have := Finset.mem_range.mp hi;omega)]
  · intro he;exact (he (Finset.mem_range.mpr (by omega))).elim

theorem anyTest_highest (ℓ j : ℕ) (jpos : 0<j) (hj : j≤ℓ) (w:ℕ→K)
    (hhigh : ∀ i : ℕ, (j < i) → (i ≤ ℓ) → w i=0) (ψ : AddChar K ℂ) (c:Option K) (hc : c=none ∨ 1<j)
    (x : unitsAt K ℓ) (t:K) :
    anyTest K ℓ w ψ c (x*middleTranslate ℓ j jpos t)=anyTest K ℓ w ψ c x * ψ (w j*t) := by
  let p := repAt K ℓ (x.1:TruncAt K ℓ)
  have hp : classAt K ℓ p=(x.1:TruncAt K ℓ) := class_repAt K ℓ _
  have hp' : classAt K ℓ (p*lastJetPoly K j t)=((x*middleTranslate ℓ j jpos t).1:TruncAt K ℓ) := by
    rw [map_mul,hp,←middleTranslate_val ℓ j jpos t];rfl
  have he : allowedFlag K c (p*lastJetPoly K j t) ↔ allowedFlag K c p := by
    rcases hc with rfl|h
    · simp [allowedFlag]
    · simp only [allowedFlag,mul_lastJet_coeff,not_le.mpr h,ite_false,add_zero]
  rw [anyTest_of_class K ℓ (by omega) w ψ c _ _ hp',anyTest_of_class K ℓ (by omega) w ψ c _ _ hp]
  simp only [he]
  by_cases hc' : allowedFlag K c p
  · simp [hc',highest_phase ℓ j hj w hhigh p (rep_constAt K ℓ x) t,ψ.map_add_eq_mul]
  · simp [hc']

theorem zero_free_mean [Fintype K] (ℓ j : ℕ) (jpos : 0<j) (hj : j≤ℓ) (w:ℕ→K)
    (hw : w j≠0) (hhigh : ∀ i : ℕ, (j < i) → (i ≤ ℓ) → w i=0) (ψ : AddChar K ℂ) (hψ:ψ≠1)
    (c:Option K) (hc : c=none ∨ 1<j) :
    ∑x:unitsAt K ℓ,anyTest K ℓ w ψ c x = 0 := by
  classical
  obtain ⟨y,hy⟩ := AddChar.ne_one_iff.mp hψ
  let t := y/w j
  let V := fun x:unitsAt K ℓ => anyTest K ℓ w ψ c x
  have h : (∑x:unitsAt K ℓ,V x)*ψ y=∑x:unitsAt K ℓ,V x := by
    have e := Equiv.sum_comp (Equiv.mulRight (middleTranslate ℓ j jpos t)) V
    change (∑x:unitsAt K ℓ,anyTest K ℓ w ψ c (x*middleTranslate ℓ j jpos t))=_ at e
    simp_rw [anyTest_highest ℓ j jpos hj w hhigh ψ c hc] at e
    rw [← Finset.sum_mul,show w j*t=y by dsimp [t];field_simp] at e
    exact e
  change ∑x:unitsAt K ℓ,V x=0
  by_contra hne
  exact hy (mul_left_cancel₀ hne (by simpa only [mul_one] using h : (∑x,V x)*ψ y=(∑x,V x)*1))

theorem choose_highest {m : ℕ} (L : K[X] →ₗ[K] K) (H ℓ : ℕ) (c:Option K)
    (g:K[X]) (hg:g.Monic) (hk:Kills L H g) (hcut : m+flagNumber c-(H+g.natDegree)≤ℓ)
    (hne : ∃i<m,residual L g (X^i)≠0) :
    ∃j, flagNumber c<j ∧ j≤ℓ ∧ highWeights L g (m+flagNumber c) j≠0 ∧
      ∀ i : ℕ, (j < i) → (i ≤ ℓ) → highWeights L g (m+flagNumber c) i=0 := by
  classical
  let n := m+flagNumber c
  let w := highWeights L g n
  let S := (Finset.range (ℓ+1)).filter (fun j => w j≠0)
  obtain ⟨i,hi,hval⟩ := hne
  have hin : i≤n := by dsimp [n];omega
  have hgi : H+g.natDegree ≤ i := by
    by_contra! hlt
    apply hval
    apply residual_low L H g hg hk
    simpa only [natDegree_X_pow] using hlt
  have ht : n-i∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [n];omega),
    by dsimp [w,highWeights];rw [Nat.sub_sub_self hin];exact hval⟩
  let j := S.max' ⟨_,ht⟩
  have hj := Finset.mem_filter.mp (S.max'_mem ⟨_,ht⟩)
  have hlow : n-i≤j := S.le_max' _ ht
  refine ⟨j,by dsimp [n] at hlow;omega,by have := Finset.mem_range.mp hj.1;omega,hj.2,?_⟩
  intro i' hh hle
  by_contra h
  have hm : i'∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  exact (Nat.not_le_of_gt hh) (S.le_max' _ hm)

theorem noncentre_model_zero [Fintype K] {m : ℕ} (L : K[X] →ₗ[K] K) (H ℓ : ℕ) (c:Option K)
    (g:K[X]) (hg:g.Monic) [Fintype (AdjoinRoot g)ˣ] (hk:Kills L H g)
    (hcut : m+flagNumber c-(H+g.natDegree)≤ℓ) (hne : ∃i<m,residual L g (X^i)≠0)
    (ψ : AddChar K ℂ) (hψ:ψ≠1) (v : (AdjoinRoot g)ˣ→ℂ) :
    mixedModelAt K g ℓ (highWeights L g (m+flagNumber c)) ψ c v=0 := by
  obtain ⟨j,hj,hjl,hn,hh⟩ := choose_highest L H ℓ c g hg hk hcut hne
  have hflag : c=none ∨ 1<j := by cases c with
    | none => exact Or.inl rfl
    | some x => exact Or.inr (by simpa only [flagNumber] using hj)
  have hm := zero_free_mean ℓ j (by omega) hjl _ hn hh ψ hψ c hflag
  simp only [mixedModelAt,Fintype.sum_prod_type,← Finset.mul_sum,hm,mul_zero,Finset.sum_const_zero,
    zero_div]

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K]

abbrev ResidueForm (g:K[X]) := AdjoinRoot g →ₗ[K] K

/-- Nondegeneracy on every nonzero principal ideal in the finite residue ring. -/
def PrimitiveForm (g : K[X]) (B : ResidueForm g) : Prop :=
  ∀r:K[X],AdjoinRoot.mk g r≠0 → ∃s:K[X], B (AdjoinRoot.mk g (r*s))≠0

noncomputable def inducedForm (L:K[X] →ₗ[K] K) (g:K[X]) (hg:g.Monic) : ResidueForm g :=
  L.comp (AdjoinRoot.modByMonicHom hg)

theorem mk_rem (g p : K[X]) (hg:g.Monic) :
    AdjoinRoot.mk g (Polynomial.modByMonic p g)=AdjoinRoot.mk g p := by
  rw [←AdjoinRoot.modByMonicHom_mk hg,AdjoinRoot.mk_leftInverse]

theorem minimal_primitive (L:K[X] →ₗ[K] K) (H:ℕ) (g:K[X]) (hg:g.Monic) (hk:Kills L H g)
    (hmin : ∀r:K[X],r.Monic → Kills L H r → g.natDegree≤r.natDegree) :
    PrimitiveForm g (inducedForm L g hg) := by
  intro r hnr
  let z := Polynomial.modByMonic r g
  have hz : z≠0 := fun e => hnr (by rw [←mk_rem g r hg,show Polynomial.modByMonic r g=0 from e,map_zero])
  have hd : z.natDegree<g.natDegree := natDegree_lt_natDegree hz (degree_modByMonic_lt r hg)
  let b := z.leadingCoeff⁻¹
  have hb : b≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hz)
  have hmon : (z*C b).Monic := monic_mul_leadingCoeff_inv hz
  have hdeg : (z*C b).natDegree<g.natDegree := by rw [natDegree_mul_C hb];exact hd
  obtain ⟨j,hj,hj'⟩ := primitive_residue L H g hg hk hmin (z*C b) hmon hdeg
  refine ⟨C b*X^j,?_⟩
  have he : AdjoinRoot.mk g (r*(C b*X^j))=AdjoinRoot.mk g ((z*C b)*X^j) := by
    simp only [map_mul,z,mk_rem g r hg,mul_assoc]
  rw [he]
  change L (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g ((z*C b)*X^j)))≠0
  rw [AdjoinRoot.modByMonicHom_mk]
  exact hj'

noncomputable def pull (g:K[X]) (B:ResidueForm g) : K[X] →ₗ[K] K :=
  B.comp (AdjoinRoot.mkₐ g).toLinearMap

noncomputable def label (m:ℕ) (g:K[X]) (B:ResidueForm g) : Fin m→K :=
  fun i => B (AdjoinRoot.mk g (X^(i:ℕ)))

theorem same_labels_low {g h:K[X]} (B:ResidueForm g) (C:ResidueForm h) (m:ℕ)
    (he:label m g B=label m h C) (p:K[X]) (hp:p.natDegree<m) :
    B (AdjoinRoot.mk g p)=C (AdjoinRoot.mk h p) := by
  change pull g B p=pull h C p
  rw [against_basis (pull g B),against_basis (pull h C)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm : i<m := by have := Finset.mem_range.mp hi;omega
  exact congrArg (·*p.coeff i) (congrFun he ⟨i,hm⟩)

theorem denominator_dvd {g h:K[X]} (hg:g.Monic) (hh:h.Monic) (B:ResidueForm g) (C:ResidueForm h)
    (hB:PrimitiveForm g B) (m:ℕ) (hlen:g.natDegree+h.natDegree≤m) (he:label m g B=label m h C) :
    g∣h := by
  by_contra hnd
  obtain ⟨s,hs⟩ := hB h (AdjoinRoot.mk_eq_zero.not.mpr hnd)
  let z := Polynomial.modByMonic s g
  have he' : AdjoinRoot.mk g (h*s)=AdjoinRoot.mk g (h*z) := by simp [z,mk_rem g s hg]
  rw [he'] at hs
  by_cases hz:z=0
  · exact hs (by rw [hz,mul_zero,map_zero,map_zero])
  · have hd : z.natDegree<g.natDegree := natDegree_lt_natDegree hz (degree_modByMonic_lt s hg)
    have hdeg : (h*z).natDegree<m := by rw [natDegree_mul hh.ne_zero hz];omega
    have hc := same_labels_low B C m he (h*z) hdeg
    rw [map_mul (AdjoinRoot.mk h),AdjoinRoot.mk_self,zero_mul,map_zero] at hc
    exact hs hc

/-- Canonical center tags: the modulus itself and its primitive residue linear functional. -/
abbrev CentreTag (K:Type*) [Field K] (D:ℕ) :=
  (g : {p:K[X] // p.Monic ∧ p.natDegree≤D}) × {B:AdjoinRoot g.1 →ₗ[K] K // PrimitiveForm g.1 B}

noncomputable def centreLabel (m D:ℕ) (x:CentreTag K D) : Fin m→K := label m x.1.1 x.2.1

theorem centreLabel_injective (m D:ℕ) (hmd:2*D≤m) : Function.Injective (centreLabel (K:=K) m D) := by
  rintro ⟨⟨g,hg,hdg⟩,⟨B,hB⟩⟩ ⟨⟨h,hh,hdh⟩,⟨C,hC⟩⟩ he
  change label m g B=label m h C at he
  have hgh := denominator_dvd hg hh B C hB m (by omega) he
  have hhg := denominator_dvd hh hg C B hC m (by omega) he.symm
  have eq : g=h := Polynomial.eq_of_monic_of_associated hg hh (associated_of_dvd_dvd hgh hhg)
  subst h
  have eqF : B=C := by
    apply LinearMap.ext
    intro x
    let z:=AdjoinRoot.modByMonicHom hg x
    have hz : AdjoinRoot.mk g z=x := AdjoinRoot.mk_leftInverse hg x
    by_cases h0:z=0
    · have hx : x=0 := by rw [←hz,h0,map_zero]
      simp [hx]
    · have hd : z.natDegree<g.natDegree := natDegree_lt_natDegree h0 (by
        change (AdjoinRoot.modByMonicHom hg x).degree<g.degree
        rw [←hz,AdjoinRoot.modByMonicHom_mk]
        exact degree_modByMonic_lt z hg)
      rw [←hz]
      exact same_labels_low B C m he z (by omega)
  subst C
  rfl

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K]

def actualLevel {m:ℕ} (c:Option K) (H d:ℕ) : ℕ := max (flagNumber c) (m+flagNumber c-(H+d))

def actualSaving (c:Option K) (ℓ:ℕ) : ℕ :=
  match c with
  | none => min 1 ℓ
  | some _ => min 2 (ℓ-1)

omit [Field K] in
theorem actual_saving (c:Option K) (ℓ:ℕ) : LevelSaving c ℓ (actualSaving c ℓ) := by
  cases c with
  | none =>
    by_cases h:ℓ=0
    · exact Or.inl (by simp [actualSaving,h])
    · exact Or.inr (Or.inl ⟨by change min 1 ℓ=1;omega,by omega,Or.inl rfl⟩)
  | some x =>
    by_cases h:ℓ≤1
    · exact Or.inl (by change min 2 (ℓ-1)=0;omega)
    by_cases h':ℓ=2
    · exact Or.inr (Or.inl ⟨by subst ℓ;rfl,by omega,Or.inr (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by change min 2 (ℓ-1)=2;omega,by omega,⟨x,rfl⟩⟩)

variable [Fintype K] [DecidableEq K]

/-- A genuine zero-model, with optimal one- or two-layer saving depending on the first-coefficient flag. -/
theorem free_spectrum_bound {m:ℕ} (a:Fin m→K) (ψ:AddChar K ℂ) (hψ:ψ≠1) (c:Option K)
    (H:ℕ) (g:K[X]) (hg:g.Monic) [Fintype (AdjoinRoot g)ˣ]
    (hk:Kills (inputLinear a) H g) (hf:∃i<m,residual (inputLinear a) g (X^i)≠0)
    (hn:0<m+flagNumber c) :
    let ℓ:=actualLevel (m:=m) c H g.natDegree
    let k:=actualSaving c ℓ
    (∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ,χ≠1 →
      ‖mixedLambdaAt K g ℓ (m+flagNumber c) χ‖ ≤
      ((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(m+flagNumber c))) →
    ‖realSpectrum a ψ c‖ ≤ ((g.natDegree+ℓ-1:ℕ):ℝ)*
        Real.sqrt ((Fintype.card K:ℝ)^(g.natDegree+ℓ-k)/(Fintype.card K:ℝ)^m)
        +2*g.natDegree/(Fintype.card K:ℝ)^m := by
  dsimp only
  let ℓ:=actualLevel (m:=m) c H g.natDegree
  intro hχ
  have hc : c=none ∨ 0<ℓ := by cases c <;> simp [ℓ,actualLevel,flagNumber]
  have cut : m+flagNumber c-(H+g.natDegree)≤ℓ := le_max_right _ _
  have len : ℓ≤m+flagNumber c := max_le (by omega) (Nat.sub_le _ _)
  have h:=original_frequency_budget a ψ c H g hg hk ℓ (actualSaving c ℓ) hn hc
    (actual_saving c ℓ) cut len hχ
  rw [noncentre_model_zero (inputLinear a) H ℓ c g hg hk cut hf ψ hψ,mul_zero,sub_zero] at h
  exact h

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K]

noncomputable def drift (m:ℕ) (g:K[X]) (B:ResidueForm g) : K[X] →ₗ[K] K :=
  inputLinear (label m g B)-pull g B

theorem drift_low (m:ℕ) (g:K[X]) (B:ResidueForm g) (i:ℕ) (hi:i<m) :
    drift m g B (X^i)=0 := by
  change (∑j:Fin m, label m g B j*((X:K[X])^i).coeff j)-_=0
  rw [Finset.sum_eq_single (⟨i,hi⟩:Fin m)]
  · simp [label,pull]
  · intro j _ hj
    have hn : (j:ℕ)≠i := fun he=>hj (Fin.ext he)
    simp [Polynomial.coeff_X_pow,hn]
  · simp

theorem drift_top (m:ℕ) (L:K[X] →ₗ[K] K) (hl:∀i<m,L (X^i)=0) (p:K[X]) (hm:p.Monic) (hd:p.natDegree=m) :
    L p=L (X^m) := by
  rw [against_basis L p,hd,Finset.sum_range_succ]
  have hzero : (∑i∈Finset.range m,L (X^i)*p.coeff i)=0 :=
    Finset.sum_eq_zero fun i hi=>by rw [hl i (Finset.mem_range.mp hi),zero_mul]
  rw [hzero,zero_add,←hd,coeff_natDegree,hm.leadingCoeff,mul_one]

theorem drift_two (m:ℕ) (L:K[X] →ₗ[K] K) (hl:∀i<m,L (X^i)=0) (p:K[X]) (hm:p.Monic) (hd:p.natDegree=m+1) :
    L p=L (X^(m+1))+p.coeff m*L (X^m) := by
  rw [against_basis L p,hd,Finset.sum_range_succ,Finset.sum_range_succ]
  have hzero : (∑i∈Finset.range m,L (X^i)*p.coeff i)=0 :=
    Finset.sum_eq_zero fun i hi=>by rw [hl i (Finset.mem_range.mp hi),zero_mul]
  have hp : p.coeff (m+1)=1 := by rw [←hd,coeff_natDegree,hm.leadingCoeff]
  rw [hzero,hp];ring

noncomputable def anchor (m:ℕ) (g:K[X]) (B:ResidueForm g) : Option K → K
  | none => drift m g B (X^m)
  | some c => drift m g B (X^(m+1))+c*drift m g B (X^m)

theorem drift_at_flag (m:ℕ) (g:K[X]) (B:ResidueForm g) (c:Option K) (p:K[X])
    (hm:p.Monic) (hd:p.natDegree=m+flagNumber c) (hc:matchCoeff K c p) :
    drift m g B p=anchor m g B c := by
  cases c with
  | none => exact drift_top m _ (drift_low m g B) p hm hd
  | some c =>
    have hnext : p.nextCoeff=c := hc c rfl
    change p.natDegree=m+1 at hd
    rw [nextCoeff_of_natDegree_pos (by omega),hd,Nat.add_sub_cancel] at hnext
    simpa only [anchor,hnext] using drift_two m _ (drift_low m g B) p hm hd

theorem characteristic_three_drift (m:ℕ) (g:K[X]) (B:ResidueForm g) (ψ:AddChar K ℂ)
    [CharP K 3] : ψ (anchor m g B none)^3=1 := by
  let a := anchor m g B none
  have h : a+a+a=0 := by
    have hz : (3:K)=0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
    linear_combination a * hz
  change ψ a^3=1
  calc
    _ = ψ (a+a+a) := by rw [ψ.map_add_eq_mul,ψ.map_add_eq_mul]; ring
    _ = _ := by rw [h,ψ.map_zero_eq_one]

/-- In degree pattern (m+1,m,m) the three constants cancel exactly with the target,
not just up to a unit scalar, before the center sum is compared to its Euler factors. -/
theorem center_phase_cancellation (m:ℕ) (g:K[X]) (B:ResidueForm g) (ψ:AddChar K ℂ)
    (F:K[X]) (hF:F.Monic) (hd:F.natDegree=m+1) :
    ψ (-(inputLinear (label m g B) F)) * ψ (anchor m g B (some (F.coeff m-2))) *
      ψ (anchor m g B none)^2 = ψ (-(B (AdjoinRoot.mk g F))) := by
  let L:=inputLinear (label m g B)
  let a:=drift m g B (X^m)
  let b:=drift m g B (X^(m+1))
  have h := drift_two m (drift m g B) (drift_low m g B) F hF hd
  change L F-B (AdjoinRoot.mk g F)=b+F.coeff m*a at h
  change ψ (-(L F))*ψ (b+(F.coeff m-2)*a)*(ψ a)^2=_
  rw [pow_two,←ψ.map_add_eq_mul,←ψ.map_add_eq_mul,←ψ.map_add_eq_mul]
  apply congrArg ψ
  linear_combination -h

/-- No degree m coefficient is present in a characteristic-three lower target. -/
theorem drift_short (m:ℕ) (g:K[X]) (B:ResidueForm g) (F:K[X]) (hd:F.natDegree<m) :
    drift m g B F=0 := by
  rw [against_basis]
  apply Finset.sum_eq_zero
  intro i hi
  rw [drift_low m g B i (by have hh:=Finset.mem_range.mp hi;omega),zero_mul]

theorem center_phase_three [CharP K 3] (m:ℕ) (g:K[X]) (B:ResidueForm g)
    (ψ:AddChar K ℂ) (F:K[X]) (hd:F.natDegree<m) :
    ψ (-(inputLinear (label m g B) F)) * ψ (anchor m g B none)^3 =
      ψ (-(B (AdjoinRoot.mk g F))) := by
  have he:=drift_short m g B F hd
  change inputLinear (label m g B) F-B (AdjoinRoot.mk g F)=0 at he
  rw [characteristic_three_drift,mul_one,sub_eq_zero.mp he]

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K]

theorem inputLinear_basis {m:ℕ} (a:Fin m→K) (i:Fin m) :
    inputLinear a (X^(i:ℕ))=a i := by
  unfold inputLinear
  change (∑j:Fin m,a j*((X:K[X])^(i:ℕ)).coeff (j:ℕ))=a i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : (j:ℕ)≠(i:ℕ) := fun he=>hj (Fin.ext he)
    simp [Polynomial.coeff_X_pow,hne]
  · simp

theorem tagged_iff_vanish_low {m D:ℕ} (a:Fin m→K) (H:ℕ)
    (g:K[X]) (hg:g.Monic) (hgD:g.natDegree≤D) (hk:Kills (inputLinear a) H g)
    (hmin: ∀r:K[X],r.Monic → Kills (inputLinear a) H r → g.natDegree≤r.natDegree) :
    (∀i<m,residual (inputLinear a) g (X^i)=0) ↔
      centreLabel m D ⟨⟨g,hg,hgD⟩,⟨inducedForm (inputLinear a) g hg,
        minimal_primitive _ H g hg hk hmin⟩⟩ = a := by
  constructor
  · intro hall
    funext i
    have h := hall i i.isLt
    change inputLinear a (X^(i:ℕ))-inputLinear a ((X^(i:ℕ))%ₘg)=0 at h
    change inputLinear a (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (X^(i:ℕ))))=a i
    rw [AdjoinRoot.modByMonicHom_mk,←sub_eq_zero.mp h,inputLinear_basis]
  · intro h i hi
    have hx := congrFun h ⟨i,hi⟩
    change inputLinear a (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (X^i)))=a ⟨i,hi⟩ at hx
    rw [AdjoinRoot.modByMonicHom_mk] at hx
    change inputLinear a (X^i)-inputLinear a ((X^i)%ₘg)=0
    rw [hx];exact sub_eq_zero.mpr (inputLinear_basis a ⟨i,hi⟩)

theorem true_partition [Fintype K] {m:ℕ} (a:Fin m→K) (H D:ℕ) :
    (∃t:CentreTag K D,centreLabel m D t=a) ∨
     (∃g:K[X],∃hg:g.Monic,g.natDegree≤H ∧ Kills (inputLinear a) H g ∧
       PrimitiveForm g (inducedForm (inputLinear a) g hg) ∧
       (D<g.natDegree ∨ ∃i<m,residual (inputLinear a) g (X^i)≠0)) := by
  classical
  by_cases h : ∃t:CentreTag K D,centreLabel m D t=a
  · exact Or.inl h
  obtain ⟨g,hg,hH,hk,hmin⟩ := minimal_annihilator (inputLinear a) H
  refine Or.inr ⟨g,hg,hH,hk,minimal_primitive _ H g hg hk hmin,?_⟩
  by_cases hd : g.natDegree≤D
  · right
    by_contra! hx
    have he := (tagged_iff_vanish_low a H g hg hd hk hmin).mp hx
    exact h ⟨_,he⟩
  · exact Or.inl (Nat.lt_of_not_ge hd)

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- At the central flagged level ℓ=1 there is exactly one principal unit with first coefficient c.
At the unflagged central level ℓ=0 the whole unit group itself has one element. -/
theorem central_gate_mass (ψ:AddChar K ℂ) (c:Option K) :
    ∑u:unitsAt K (flagNumber c),anyTest K (flagNumber c) (fun _=>0) ψ c u=1 := by
  classical
  have hs (ℓ:ℕ) : Fintype.card (unitsAt K ℓ)=Fintype.card K^ℓ := by
    simpa only [Nat.card_eq_fintype_card] using cardinalAt K ℓ
  cases c with
  | none =>
    simp [flagNumber,anyTest,allowedFlag,phaseAt]
    change Fintype.card (unitsAt K 0)=1
    rw [hs,pow_zero]
  | some c =>
    have hm := countPositiveFirst K 0 c
    have h1 : (Finset.univ.filter (fun u:unitsAt K 1 =>
      (repAt K 1 (u.1:TruncAt K 1)).coeff 1=c)).card=1 := by
      rw [hs] at hm
      simp only [Nat.zero_add,pow_one] at hm
      exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (by simpa only [one_mul] using hm)
    simp only [flagNumber,anyTest,allowedFlag,Option.some.injEq,forall_eq',phaseAt,zero_mul,
      Finset.sum_const_zero,ψ.map_zero_eq_one,Finset.sum_boole]
    exact_mod_cast h1

noncomputable def finiteMean (g:K[X]) [Fintype (AdjoinRoot g)ˣ] (B:ResidueForm g) (ψ:AddChar K ℂ) : ℂ :=
  (∑ u:(AdjoinRoot g)ˣ, ψ (B u.1))/(Fintype.card (AdjoinRoot g)ˣ:ℂ)

theorem center_factor (g:K[X]) [Fintype (AdjoinRoot g)ˣ] (B:ResidueForm g) (ψ:AddChar K ℂ)
    (c:Option K) (z:ℂ) :
    (Fintype.card K:ℂ)^(flagNumber c)*mixedModelAt K g (flagNumber c) (fun _=>0) ψ c
      (fun u=>z*ψ (B u.1))=z*finiteMean g B ψ := by
  have hs : Fintype.card (unitsAt K (flagNumber c))=(Fintype.card K)^(flagNumber c) := by
    simpa only [Nat.card_eq_fintype_card] using cardinalAt K (flagNumber c)
  simp only [mixedModelAt,Fintype.sum_prod_type,← Finset.mul_sum,central_gate_mass, mul_one,
    Fintype.card_prod,hs,Nat.cast_mul,Nat.cast_pow,finiteMean]
  have hq : (Fintype.card K:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG : (Fintype.card (AdjoinRoot g)ˣ:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The approximation at the actual center label, with its unremoved monic-phase correction.
The scalar is explicit and cancels in the ternary circle identity. -/
theorem center_budget (g:K[X]) (hg:g.Monic) [Fintype (AdjoinRoot g)ˣ]
    (m:ℕ) (B:ResidueForm g) (ψ:AddChar K ℂ) (c:Option K) (hn:0<m+flagNumber c)
    (ha:∀χ:((AdjoinRoot g)ˣ × unitsAt K (flagNumber c))→*ℂˣ, χ≠1 →
      ‖mixedLambdaAt K g (flagNumber c) (m+flagNumber c) χ‖ ≤
       ((g.natDegree+flagNumber c-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(m+flagNumber c))) :
    ‖realSpectrum (label m g B) ψ c-ψ (anchor m g B c)*finiteMean g B ψ‖≤
      ((g.natDegree+flagNumber c-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^(g.natDegree+flagNumber c)/(Fintype.card K:ℝ)^m)
       +2*g.natDegree/(Fintype.card K:ℝ)^m := by
  let a:=label m g B
  let W:=actualTest a ψ c
  let v:=fun u:(AdjoinRoot g)ˣ=>ψ (anchor m g B c)*ψ (B u.1)
  have hv (u):‖v u‖=1 := by simp [v]
  have hW (p):‖W p‖≤1 := by unfold W actualTest;split_ifs <;> simp
  have hc : c=none ∨ 0<flagNumber c := by cases c <;> simp [flagNumber]
  have hm (p:GoodPolynomial K g) (hp:p∈goodDegree K g (m+flagNumber c)) :
      W p.1=v (residueUnit K p.1 g p.2.2) *
        if matchCoeff K c p.1 then ψ (phaseAt K (flagNumber c) (fun _=>0) p.1.reverse) else 0 := by
    unfold W actualTest
    by_cases hh:matchCoeff K c p.1
    · simp only [hh,ite_true,phaseAt,zero_mul,Finset.sum_const_zero,ψ.map_zero_eq_one,mul_one,v,residueUnit_val,←ψ.map_add_eq_mul]
      apply congrArg ψ
      have hd:=drift_at_flag m g B c p.1 p.2.1 ((mem_goodDegree_iff K g _ p).mp hp) hh
      change inputLinear a p.1-B (AdjoinRoot.mk g p.1)=_ at hd
      exact sub_eq_iff_eq_add.mp hd
    · simp [hh]
  have h := full_all_normalized K g hg (flagNumber c) 0 m (fun _=>0) ψ c hc (Or.inl rfl) hn
    v hv W hW hm ha
  simp only [Nat.sub_zero] at h
  rw [spectrum_as_true_sum,← center_factor g B ψ c (ψ (anchor m g B c))]
  exact h

end FqMonicThree.RayApprox

end

section

namespace FqMonicThree.RayApprox
open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
theorem top_mean_norm (ℓ:ℕ) (w:ℕ→K) (ψ:AddChar K ℂ) :
    ‖(∑x:unitsAt K ℓ,anyTest K ℓ w ψ none x)/(Fintype.card (unitsAt K ℓ):ℂ)‖≤1 := by
  rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast Fintype.card_pos)]
  calc
    _ ≤ ∑x:unitsAt K ℓ,‖anyTest K ℓ w ψ none x‖ := norm_sum_le _ _
    _ = _ := by simp [anyTest,allowedFlag]

omit [DecidableEq K] in
theorem high_model_norm (L:K[X] →ₗ[K] K) (g:K[X]) (hg:g.Monic) [Fintype (AdjoinRoot g)ˣ]
    (ℓ:ℕ) (w:ℕ→K) (ψ:AddChar K ℂ) :
    ‖mixedModelAt K g ℓ w ψ none (residueTest L g hg ψ)‖ ≤ ‖finiteMean g (inducedForm L g hg) ψ‖ := by
  have h : mixedModelAt K g ℓ w ψ none (residueTest L g hg ψ)=
      finiteMean g (inducedForm L g hg) ψ*
       ((∑x:unitsAt K ℓ,anyTest K ℓ w ψ none x)/(Fintype.card (unitsAt K ℓ):ℂ)) := by
    simp only [mixedModelAt,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,finiteMean,
      Fintype.card_prod,Nat.cast_mul,residueTest,inducedForm,LinearMap.comp_apply]
    ring
  rw [h,norm_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (top_mean_norm ℓ w ψ)
    (norm_nonneg (finiteMean g (inducedForm L g hg) ψ))

/-- No false zero for a high modulus: the finite Ramanujan mean is explicitly retained. -/
theorem large_denom_spectrum {m:ℕ} (hm:0<m) (a:Fin m→K) (ψ:AddChar K ℂ)
    (H:ℕ) (g:K[X]) (hg:g.Monic) [Fintype (AdjoinRoot g)ˣ] (hk:Kills (inputLinear a) H g) :
    let ℓ:=m-(H+g.natDegree)
    let k:=min 1 ℓ
    (∀χ:((AdjoinRoot g)ˣ × unitsAt K ℓ)→*ℂˣ, χ≠1 →
      ‖mixedLambdaAt K g ℓ m χ‖ ≤ ((g.natDegree+ℓ-1:ℕ):ℝ)*Real.sqrt ((Fintype.card K:ℝ)^m)) →
    ‖realSpectrum a ψ none‖ ≤ (((g.natDegree+ℓ-1:ℕ):ℝ)*
        Real.sqrt ((Fintype.card K:ℝ)^(g.natDegree+ℓ-k)/(Fintype.card K:ℝ)^m)
        +2*g.natDegree/(Fintype.card K:ℝ)^m) + ‖finiteMean g (inducedForm (inputLinear a) g hg) ψ‖ := by
  let ℓ:=m-(H+g.natDegree)
  dsimp only
  intro hχ
  have h:=original_frequency_budget a ψ none H g hg hk ℓ (min 1 ℓ) hm (Or.inl rfl)
    (actual_saving (none:Option K) ℓ) (le_refl _) (Nat.sub_le m _) hχ
  simp only [flagNumber,Nat.add_zero,pow_zero,one_mul] at h
  have ht:= high_model_norm (inputLinear a) g hg ℓ (highWeights (inputLinear a) g m) ψ
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h ht)

end FqMonicThree.RayApprox

end
