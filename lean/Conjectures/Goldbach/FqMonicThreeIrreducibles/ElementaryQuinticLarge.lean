import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Field.ZMod

 
namespace FqLowLarge.TraceHelpers

open Polynomial Module IntermediateField
open scoped BigOperators

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

 
theorem relativeDegree_eq_div (x : L) :
    finrank K⟮x⟯ L = finrank K L / (minpoly K x).natDegree := by
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have h := Module.finrank_mul_finrank K K⟮x⟯ L
  rw [IntermediateField.adjoin.finrank hx] at h
  rw [← h, Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]

 
theorem nextCoeff_minpolyPow (x : L) :
    ((minpoly K x) ^ (finrank K L / (minpoly K x).natDegree)).nextCoeff =
      -Algebra.trace K L x := by
  rw [(minpoly.monic (IsIntegral.of_finite K x)).nextCoeff_pow,
    trace_eq_finrank_mul_minpoly_nextCoeff K x, relativeDegree_eq_div K L x,
    nsmul_eq_mul, mul_neg, neg_neg]

 
theorem nextCoeff_minpoly_of_fullDegree (x : L) (hx : (minpoly K x).natDegree = finrank K L) :
    (minpoly K x).coeff (finrank K L - 1) = -Algebra.trace K L x := by
  have hpos := minpoly.natDegree_pos (IsIntegral.of_finite K x)
  have h := nextCoeff_minpolyPow K L x
  rw [← hx, Nat.div_self hpos, pow_one, Polynomial.nextCoeff_of_natDegree_pos hpos, hx] at h
  exact h

 
theorem natCard_minpoly_fiber [Normal K L] [Algebra.IsSeparable K L] (x : L) :
    Nat.card {y : L // minpoly K y = minpoly K x} = (minpoly K x).natDegree := by
  classical
  have hx : IsIntegral K x := IsIntegral.of_finite K x
  have hs : {y : L | minpoly K y = minpoly K x} = (minpoly K x).rootSet L := by
    ext y
    change minpoly K y = minpoly K x ↔ y ∈ (minpoly K x).rootSet L
    rw [eq_comm, minpoly.eq_iff_aeval_minpoly_eq_zero hx, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx)]
  change Nat.card (↑{y : L | minpoly K y = minpoly K x}) = _
  rw [hs, Nat.card_eq_fintype_card]
  exact Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K x)
    ((inferInstance : Normal K L).splits x)

 
theorem natCard_trace_fiber [Algebra.IsSeparable K L] (t : K) :
    Nat.card {x : L // Algebra.trace K L x = t} = Nat.card K ^ (finrank K L - 1) := by
  classical
  let f := Algebra.trace K L
  obtain ⟨v, hv⟩ := Algebra.trace_surjective K L t
  change f v = t at hv
  let e : {x : L // f x = t} ≃ f.ker := {
    toFun := fun x => ⟨x.val - v, by rw [LinearMap.mem_ker, map_sub, x.property, hv, sub_self]⟩
    invFun := fun u => ⟨u.val + v, by rw [map_add, LinearMap.mem_ker.mp u.property, hv, zero_add]⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel x.val v)
    right_inv := fun u => Subtype.ext (add_sub_cancel_right u.val v) }
  have hr : f.range = ⊤ := LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)
  have hd := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at hd
  have hk : finrank K f.ker = finrank K L - 1 := by omega
  change Nat.card {x : L // f x = t} = _
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := K), hk]

end FqLowLarge.TraceHelpers

open Polynomial Module

namespace FqLowLarge

private theorem diagonal_has_isotropic {K : Type*} [Field K] [Fintype K]
    (ho : Fintype.card K % 2 = 1) {m : ℕ} (hm : 3 ≤ m) (w : Fin m → Kˣ) :
    ∃ v : Fin m → K, v ≠ 0 ∧ QuadraticMap.weightedSumSquares K w v = 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m = d + 3 := ⟨m-3,by omega⟩
  subst m
  let i : Fin (d+3) := 0
  let j : Fin (d+3) := (0 : Fin (d+2)).succ
  let l : Fin (d+3) := (0 : Fin (d+1)).succ.succ
  obtain ⟨a,b,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_C_mul_X_pow 2 (w i).ne_zero)
    (f := (C (w i : K)*X^2 : K[X]))
    (g := (C (w j : K)*X^2-C (-(w l : K)) : K[X]))
    (by rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 (w j).ne_zero]; decide),degree_C_mul_X_pow 2 (w j).ne_zero]; rfl) ho
  let v : Fin (d+3) → K := Fin.cons a (Fin.cons b (Fin.cons 1 (fun _ => 0)))
  refine ⟨v,?_,?_⟩
  · intro hv
    have hl := congrFun hv l
    apply one_ne_zero (α:=K)
    change v ((0 : Fin (d+1)).succ.succ) = 0 at hl
    simpa only [v, Fin.cons_succ, Fin.cons_zero] using hl
  · simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,sub_neg_eq_add] at h
    simpa [QuadraticMap.weightedSumSquares_apply,v,i,j,l,Fin.sum_univ_succ,
      Units.smul_def, pow_two,add_assoc] using h

 
theorem regular_has_isotropic {K V : Type*} [Field K] [Fintype K] [Invertible (2:K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
    (ho : Fintype.card K % 2 = 1) (hm : 3 ≤ finrank K V) (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hr : B.SeparatingLeft) :
    ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
  have hb : (QuadraticMap.associated (R:=K) B.toQuadraticMap).SeparatingLeft := by
    simpa only [QuadraticMap.associated_left_inverse K hs] using hr
  obtain ⟨w,⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' B.toQuadraticMap hb
  obtain ⟨v,hv,hQ⟩ := diagonal_has_isotropic ho hm w
  refine ⟨e.symm v,fun h0 => hv (by rw [← e.apply_symm_apply v,h0,map_zero]),?_⟩
  exact (e.symm.map_app v).trans hQ

 
theorem regular_quadratic_fiber_lower {K V : Type*} [Field K] [Fintype K] [Invertible (2:K)]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
    (ho : Fintype.card K % 2 = 1) (hm : 3 ≤ finrank K V) (B : LinearMap.BilinForm K V)
    (hs : ∀ x y, B x y = B y x) (hr : B.SeparatingLeft) (t : K) :
    (Nat.card K-1)*Nat.card K^(finrank K V-2) ≤ Nat.card {x : V // B x x = t} := by
  classical
  obtain ⟨v,hv,hvv⟩ := regular_has_isotropic ho hm B hs hr
  let l := B v
  have hl : l ≠ 0 := fun hz => hv (hr v fun z => by change l z = 0; rw [hz]; rfl)
  obtain ⟨u,hu⟩ := LinearMap.surjective hl 1
  let X (s : Kˣ × l.ker) : V := s.2.val+(s.1 : K) • u
  have hX (s : Kˣ × l.ker) : l (X s) = (s.1 : K) := by
    simp [X,map_add,map_smul,LinearMap.mem_ker.mp s.2.property,hu]
  let h (s : Kˣ × l.ker) : K := (t-B (X s) (X s))/(2*(s.1 : K))
  let Y (s : Kˣ × l.ker) : V := X s+h s • v
  have hy (s : Kˣ × l.ker) : B (Y s) (Y s) = t := by
    have a : B v (X s) = (s.1:K) := hX s
    have b : B (X s) v = (s.1:K) := (hs _ _).trans a
    simp only [Y,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hvv,a,b,mul_zero,add_zero]
    have hh : h s * (2*(s.1:K))=t-B (X s) (X s) :=
      (div_mul_cancel₀ _ (mul_ne_zero (Invertible.ne_zero (2:K)) s.1.ne_zero))
    linear_combination hh
  let F : (Kˣ × l.ker) → ({x : V // B x x=t} × K) := fun s => (⟨Y s,hy s⟩,h s)
  have hi : Function.Injective F := by
    intro s s' eq
    have hh : h s = h s' := congrArg Prod.snd eq
    have hY : Y s = Y s' := congrArg (fun p => (p.1 : V)) eq
    have xx : X s = X s' := by
      dsimp [Y] at hY
      rw [hh] at hY
      exact add_right_cancel hY
    have e₁ : (s.1 : K)=(s'.1:K) := by rw [← hX,← hX,xx]
    apply Prod.ext (Units.ext e₁)
    apply Subtype.ext
    dsimp [X] at xx
    rw [e₁] at xx
    exact add_right_cancel xx
  have hc := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,Module.natCard_eq_pow_finrank (K:=K) (V:=l.ker)] at hc
  have hker : finrank K l.ker = (finrank K V-2)+1 := by
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    omega
  rw [hker,pow_succ, ← mul_assoc] at hc
  exact (Nat.le_of_mul_le_mul_right hc (Nat.card_pos (α:=K)))

end FqLowLarge

open Polynomial

namespace FqLowLarge

 
theorem conic_off_axis {K : Type*} [Field K] [Fintype K]
    (ho : Fintype.card K % 2 = 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {t : K} (ht : t ≠ 0) : ∃ u v : K, v ≠ 0 ∧ 3*u^2+v^2=t := by
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic
    (degree_C_mul_X_pow 2 h3) (degree_X_pow_sub_C (by decide : 0 < 2) t) ho
  have he : 3*u^2 + v^2 = t := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub] at huv
    linear_combination huv
  by_cases hv : v = 0
  · subst v
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at he
    have hu : u ≠ 0 := by rintro rfl; simp_all
    refine ⟨u / 2, (3*u) / 2, div_ne_zero (mul_ne_zero h3 hu) h2, ?_⟩
    rw [← he]
    field_simp
    ring
  · exact ⟨u,v,hv,he⟩

 
theorem noninjective_monic_cubic {K : Type*} [Field K] [Fintype K]
    (ho : Fintype.card K % 2 = 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (A B : K) (hAB : 3 * B ≠ A ^ 2) :
    ¬Function.Injective (fun x : K => x^3+A*x^2+B*x) := by
  have h4 : (4 : K) ≠ 0 := by simpa only [show (4:K)=2*2 by ring] using mul_ne_zero h2 h2
  have ht : 4 * (A^2 / 3 - B) ≠ 0 := mul_ne_zero h4 (by
    intro h
    apply hAB
    have ha := (div_eq_iff h3).mp (sub_eq_zero.mp h)
    linear_combination -ha)
  obtain ⟨u,v,hv,huv⟩ := conic_off_axis ho h2 h3 ht
  let x := (u+v)/2-A/3
  let y := (u-v)/2-A/3
  have hxy : x-y=v := by dsimp [x,y]; field_simp; ring
  have hf : x^2+x*y+y^2+A*(x+y)+B = 0 := by
    dsimp [x,y]
    field_simp at huv ⊢
    linear_combination 3 * huv
  intro hi
  have heq : x = y := hi (by
    change x^3+A*x^2+B*x=y^3+A*y^2+B*y
    linear_combination (x - y) * hf)
  exact hv (by simpa [heq] using hxy.symm)

 
theorem cubic_plus_linear {K : Type*} [Field K] [Fintype K]
    (ho : Fintype.card K % 2 = 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (A B D : K) (hAB : 3*(B-1) ≠ A^2) :
    ∃ g h : K[X], g.Monic ∧ h.Monic ∧ Irreducible g ∧ Irreducible h ∧
      g.natDegree=3 ∧ h.natDegree=1 ∧ X^3+C A*X^2+C B*X+C D = g+h := by
  classical
  have hn := noninjective_monic_cubic ho h2 h3 A (B-1) hAB
  have ns : ¬Function.Surjective (fun x : K => x^3+A*x^2+(B-1)*x) :=
    fun hs => hn (Finite.injective_iff_surjective.mpr hs)
  obtain ⟨b, hb⟩ : ∃ b : K, ∀ x, x^3+A*x^2+(B-1)*x ≠ b := by
    simpa [Function.Surjective] using ns
  let g : K[X] := X^3+C A*X^2+C (B-1)*X-C b
  have hg : g.natDegree = 3 := by dsimp [g]; compute_degree!
  refine ⟨g,X+C (D+b),?_,monic_X_add_C _,?_,irreducible_of_degree_eq_one
    (degree_X_add_C _),hg,natDegree_X_add_C _,?_⟩
  · dsimp [g]; monicity!
  · refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [hg]; decide
    · intro x hx
      apply hb x
      apply sub_eq_zero.mp
      simpa [g,IsRoot] using hx
  · dsimp [g]; simp only [map_sub,map_add,map_one]; ring

end FqLowLarge

open Module Algebra

namespace FqLowLarge

 
theorem two_trace_fiber_lower {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Finite L] [FiniteDimensional K L] [Invertible (2:K)]
    (ho : Fintype.card K % 2 = 1) (hd : 4 ≤ finrank K L)
    (hdK : (finrank K L : K) ≠ 0) (T S : K) :
    (Nat.card K - 1)*Nat.card K^(finrank K L-3) ≤
      Nat.card {x : L // Algebra.trace K L x = T ∧ Algebra.trace K L (x^2) = S} := by
  classical
  let f := Algebra.trace K L
  let W := f.ker
  let B := (Algebra.traceForm K L).restrict W
  let d : K := finrank K L
  have hd0 : d ≠ 0 := hdK
  have ha (c : K) : f (algebraMap K L c) = d*c := by
    simp [d,f,nsmul_eq_mul]
  have hone : f (1:L) = d := by simpa only [map_one,mul_one] using ha 1
  have hf : f ≠ 0 := fun hz => hd0 (by rw [←hone,hz]; rfl)
  have wdim : finrank K W + 1=finrank K L := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have tr_mul (x:L) (c:K) : f (x*algebraMap K L c)=c*f x := by
    rw [mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul]
  have hsym (x y:W) : B x y=B y x := by
    change f (x.val*y.val)=f (y.val*x.val)
    rw [mul_comm]
  have hreg : B.SeparatingLeft := by
    intro x hor
    apply Subtype.ext
    change x.val=0
    by_contra hx
    let v := x.val⁻¹
    let c := f v / d
    have hc : d*c=f v := by dsimp [c]; field_simp
    have hw : v - algebraMap K L c ∈ W := by
      change f (v - algebraMap K L c)=0
      rw [map_sub,ha,hc,sub_self]
    have hh := hor ⟨_,hw⟩
    change f (x.val*(v-algebraMap K L c))=0 at hh
    have hx0 : f x.val=0 := LinearMap.mem_ker.mp x.property
    rw [mul_sub,map_sub,tr_mul,hx0,mul_zero,sub_zero] at hh
    have hv : x.val*v=1 := mul_inv_cancel₀ hx
    exact hd0 (by rwa [hv,hone] at hh)
  let c := T/d
  have hc : d*c=T := by dsimp [c]; field_simp
  let A := {x : W // B x x=S-d*c^2}
  let G (x:A) : L := x.val.val+algebraMap K L c
  have hg (x:A) : f (G x)=T ∧ f ((G x)^2)=S := by
    have h0 : f x.val.val=0 := LinearMap.mem_ker.mp x.val.property
    have hs : f (x.val.val*x.val.val)=S-d*c^2 := x.property
    constructor
    · simp [G,map_add,h0,ha,hc]
    · have ee : (G x)^2 = x.val.val*x.val.val+
        (x.val.val*algebraMap K L c+x.val.val*algebraMap K L c)+algebraMap K L (c^2) := by
          dsimp [G]; rw [map_pow]; ring
      rw [ee,map_add,map_add,map_add,tr_mul,ha,h0,hs]
      ring
  let F : A → {x : L // f x=T ∧ f (x^2)=S} := fun z => ⟨G z,hg z⟩
  have inj : Function.Injective F := by
    intro u v eq
    have eq' : G u=G v := congrArg Subtype.val eq
    exact Subtype.ext (Subtype.ext (add_right_cancel eq'))
  have hlo := regular_quadratic_fiber_lower ho (by omega : 3 ≤ finrank K W) B hsym hreg (S-d*c^2)
  have hc' : finrank K W-2=finrank K L-3 := by omega
  rw [hc'] at hlo
  exact hlo.trans (Nat.card_le_card_of_injective F inj)

end FqLowLarge

open Module Polynomial IntermediateField
open scoped BigOperators

namespace FqLowLarge

private theorem esymm_two_newton {R : Type*} [CommRing R] (s : Multiset R) :
    2*s.esymm 2=s.sum^2-(s.map fun a => a^2).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.esymm_of_card_lt (by simp : (0:Multiset R).card<2)]; simp
  | cons a s ih =>
    have e : (a ::ₘ s).esymm 2=s.esymm 2+a*s.sum := by
      simp only [Multiset.esymm, Multiset.powersetCard_cons,Multiset.map_add,Multiset.sum_add,
        Multiset.powersetCard_one,Multiset.map_map]
      congr 1
      simpa [Function.comp_def,Multiset.prod_cons] using
        (Multiset.sum_map_mul_left (s:=s) (f:=fun i => i) (a:=a))
    rw [e,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    linear_combination ih

 
theorem subtrace_minpoly_full {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L)
    (hx : (minpoly K x).natDegree = finrank K L) (hn : 2 ≤ finrank K L) :
    2*(minpoly K x).coeff (finrank K L-2)=
      (Algebra.trace K L x)^2-Algebra.trace K L (x^2) := by
  classical
  let E := AlgebraicClosure K
  let φ (σ : L →ₐ[K] E) : E := σ x
  let s : Multiset E := Finset.univ.val.map φ
  let P := (minpoly K x).map (algebraMap K E)
  have hI := IsIntegral.of_finite K x
  have htop : K⟮x⟯ = ⊤ := by
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    rw [FqLowLarge.TraceHelpers.relativeDegree_eq_div,hx,Nat.div_self (by omega)]
  have hi : Function.Injective φ := fun _ _ eq =>
    AlgHom.ext_of_adjoin_eq_top
      ((IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hI.isAlgebraic).mp htop)
      (fun _ hx => hx ▸ eq)
  have pm : P.Monic := (minpoly.monic hI).map _
  have hp : P.natDegree=finrank K L := by
    simpa [P,Polynomial.natDegree_map] using hx
  have hr : s=P.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Finset.univ.nodup.map hi)).mpr
      intro y hy
      obtain ⟨σ,_,rfl⟩ := Multiset.mem_map.mp hy
      apply (Polynomial.mem_roots pm.ne_zero).mpr
      change Polynomial.eval (σ x) ((minpoly K x).map (algebraMap K E))=0
      rw [Polynomial.eval_map_algebraMap,Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
    · rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots,hp]
      simp [s,AlgHom.card]
  have t1 : algebraMap K E (Algebra.trace K L x)=s.sum := by
    rw [trace_eq_sum_embeddings E]
    exact Finset.sum_eq_multiset_sum _ _
  have t2 : algebraMap K E (Algebra.trace K L (x^2))=(s.map fun b => b^2).sum := by
    rw [trace_eq_sum_embeddings E,Finset.sum_eq_multiset_sum]
    simp [s,φ,Multiset.map_map]
  have vv := Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P)
    (k:=finrank K L-2) (by omega)
  rw [hp,show finrank K L-(finrank K L-2)=2 by omega,pm.leadingCoeff,←hr] at vv
  have hcoef : algebraMap K E ((minpoly K x).coeff (finrank K L-2))=s.esymm 2 := by
    simpa [P] using vv
  apply (algebraMap K E).injective
  rw [map_mul,map_ofNat,map_sub,map_pow,hcoef,t1,t2,esymm_two_newton]

end FqLowLarge

open Polynomial

namespace FqLowLarge

private theorem quintic_form {K : Type*} [Field K] (f : K[X]) (hm : f.Monic)
    (hn : f.natDegree = 5) :
    f = X^5+C (f.coeff 4)*X^4+C (f.coeff 3)*X^3+C (f.coeff 2)*X^2+
      C (f.coeff 1)*X+C (f.coeff 0) := by
  have h5 : f.coeff 5=1 := hn ▸ hm.coeff_natDegree
  calc
    f = _ := f.as_sum_range_C_mul_X_pow
    _ = _ := by rw [hn]; simp [Finset.sum_range_succ,h5]; ring

 
theorem quintic_of_two_coeff_mass {K : Type*} [Field K] [Fintype K]
    (ho : Fintype.card K % 2 = 1) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (f : K[X]) (hf : f.Monic) (hn : f.natDegree=5) (G : Finset K[X])
    (hG : ∀ g ∈ G, g.Monic ∧ Irreducible g ∧ g.natDegree=5 ∧
      g.coeff 4=f.coeff 4 ∧ g.coeff 3=f.coeff 3-1)
    (hcard : Fintype.card K ^ 2 < G.card) :
    ∃ g h k : K[X], g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  classical
  let A (g : G) := f.coeff 2 - g.val.coeff 2
  let B (g : G) := f.coeff 1 - g.val.coeff 1
  let D (g : G) := f.coeff 0 - g.val.coeff 0
  let R (g : G) := (X^3+C (A g)*X^2+C (B g)*X+C (D g) : K[X])
  have he (g : G) : f=g.val+R g := by
    obtain ⟨mg,_,ng,h4,h3g⟩ := hG g.val g.property
    have pg := quintic_form g.val mg ng
    rw [h4,h3g,map_sub,map_one] at pg
    dsimp [R,A,B,D]
    simp only [map_sub]
    linear_combination quintic_form f hf hn - pg
  have ex : ∃ g : G, 3*(B g-1) ≠ A g^2 := by
    by_contra! hall
    let J (g : G) : K × K := (A g,D g)
    have hi : Function.Injective J := by
      intro u v huv
      have ha : A u=A v := congrArg Prod.fst huv
      have hd : D u=D v := congrArg Prod.snd huv
      have hl : 3*(B u-1)=3*(B v-1) := by rw [hall u,hall v,ha]
      have hb := mul_left_cancel₀ h3 hl
      have hb' : B u=B v := sub_left_inj.mp hb
      have hr : R u=R v := by dsimp [R]; rw [ha,hb',hd]
      have ee := (he u).symm.trans (he v)
      rw [hr] at ee
      exact Subtype.ext (add_right_cancel ee)
    have hc := Fintype.card_le_of_injective J hi
    exact (not_lt_of_ge (by simpa [pow_two] using hc)) hcard
  obtain ⟨g,hg⟩ := ex
  obtain ⟨h,k,hm,km,hi,ki,_,_,eq⟩ := cubic_plus_linear ho h2 h3 (A g) (B g) (D g) hg
  exact ⟨g,h,k,(hG g g.property).1,hm,km,(hG g g.property).2.1,hi,ki,
    (he g).trans (by dsimp [R]; rw [eq,add_assoc])⟩

end FqLowLarge

open Module Polynomial IntermediateField

namespace FqLowLarge

 
theorem prime_degree_two_coeff_mass {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype K] [Finite L] [FiniteDimensional K L] [IsGalois K L] [Invertible (2:K)]
    (ho : Fintype.card K % 2 = 1) (n:ℕ) (hd : finrank K L=n)
    (hp : n.Prime) (hn : 4≤n) (hnK : (n:K)≠0) (a b:K) :
    ∃ G : Finset K[X], (∀ g∈G, g.Monic ∧ Irreducible g ∧ g.natDegree=n ∧
      g.coeff (n-1)=a ∧ g.coeff (n-2)=b) ∧
      (Nat.card K-1)*Nat.card K^(n-3) ≤ n*G.card+1 := by
  classical
  let := Fintype.ofFinite L
  let T := -a
  let S := T^2-2*b
  let D : Finset L := Finset.univ.filter fun x => Algebra.trace K L x=T ∧ Algebra.trace K L (x^2)=S
  let W := D.filter fun x => (minpoly K x).natDegree=n
  let G := W.image (minpoly K)
  have both {x:L} (h:x∈D) : Algebra.trace K L x=T ∧ Algebra.trace K L (x^2)=S :=
    (Finset.mem_filter.mp h).2
  have mass : (Nat.card K-1)*Nat.card K^(n-3) ≤ D.card := by
    have h := two_trace_fiber_lower (L:=L) ho (by omega) (by rwa [hd]) T S
    rw [hd,Nat.card_eq_fintype_card (α:={x:L // _}),Fintype.card_subtype] at h
    exact h
  have hsubset : D ⊆ insert (algebraMap K L (T/n)) W := by
    intro x hx
    by_cases hfull : (minpoly K x).natDegree=n
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,hfull⟩)
    · have ih := IsIntegral.of_finite K x
      have dd : (minpoly K x).natDegree ∣ n := by
        refine ⟨finrank K⟮x⟯ L,?_⟩
        rw [←IntermediateField.adjoin.finrank ih,Module.finrank_mul_finrank,hd]
      have d1 := ((Nat.dvd_prime hp).mp dd).resolve_right hfull
      have hbot : x∈(⊥:IntermediateField K L) := IntermediateField.finrank_adjoin_simple_eq_one_iff.mp
        ((IntermediateField.adjoin.finrank ih).trans d1)
      obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp hbot
      apply Finset.mem_insert.mpr; left
      have tr := (both hx).1
      rw [←hy,Algebra.trace_algebraMap,hd,nsmul_eq_mul] at tr
      rw [←hy]
      congr 1
      apply (eq_div_iff hnK).mpr
      rwa [mul_comm]
  have hD : D.card ≤ W.card+1 := (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)
  have hfib : W.card ≤ n*G.card := by
    apply Finset.card_le_mul_card_image
    intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    let U := W.filter fun y => minpoly K y = minpoly K x
    have inj : Function.Injective (fun y : U =>
        (⟨(y:L),(Finset.mem_filter.mp y.property).2⟩ : {z:L // minpoly K z=minpoly K x})) :=
      fun _ _ e => Subtype.ext (congrArg (fun w : {z:L // minpoly K z=minpoly K x} => w.val) e)
    have hc := Nat.card_le_card_of_injective _ inj
    rw [FqLowLarge.TraceHelpers.natCard_minpoly_fiber, Nat.card_eq_fintype_card,
      Fintype.card_coe,(Finset.mem_filter.mp hx).2] at hc
    exact hc
  refine ⟨G,?_,mass.trans (hD.trans (Nat.add_le_add_right hfib _))⟩
  intro g hg
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨xD,dx⟩ := Finset.mem_filter.mp hx
  obtain ⟨xt,xs⟩ := both xD
  have he := dx.trans hd.symm
  have i := IsIntegral.of_finite K x
  refine ⟨minpoly.monic i,minpoly.irreducible i,dx,?_,?_⟩
  · simpa only [hd,xt,T,neg_neg] using FqLowLarge.TraceHelpers.nextCoeff_minpoly_of_fullDegree K L x he
  · have cc := subtrace_minpoly_full x he (by omega)
    rw [hd,xt,xs] at cc
    apply mul_left_cancel₀ (Invertible.ne_zero (2:K))
    dsimp [S] at cc
    linear_combination cc

end FqLowLarge

open Polynomial Module

namespace FqLowLarge

private theorem enough_quintics (q r : ℕ) (hq:7≤q) (hm : (q-1)*q^2 ≤ 5*r+1) : q^2<r := by
  by_contra! hh
  have x : 6*q^2 ≤ (q-1)*q^2 := Nat.mul_le_mul_right _ (by omega)
  have y : 5*r ≤ 5*q^2 := Nat.mul_le_mul_left 5 hh
  have zz : 1<q^2 := lt_of_lt_of_le (by decide : 1<7^2) (Nat.pow_le_pow_left hq 2)
  omega

 
set_option maxHeartbeats 400000 in
theorem quintic_all_prime_fields_ge_seven (q:ℕ) [Fact q.Prime] (hq : 7≤q)
    (f : Polynomial (ZMod q)) (hf : f.Monic) (hn : f.natDegree=5) :
    ∃ g h k : Polynomial (ZMod q), g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  classical
  have nonzero (m:ℕ) (hm:0<m) (hmq:m<q) : (m:ZMod q) ≠ 0 := by
    intro eq
    exact (not_le_of_gt hmq) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m q).mp eq))
  have h2 : (2:ZMod q)≠0 := nonzero 2 (by decide) (by omega)
  have h3 : (3:ZMod q)≠0 := nonzero 3 (by decide) (by omega)
  have h5 : (5:ZMod q)≠0 := nonzero 5 (by decide) (by omega)
  let : Invertible (2:ZMod q) := invertibleOfNonzero h2
  have ho : Fintype.card (ZMod q) % 2=1 := by
    rw [ZMod.card]
    exact Nat.odd_iff.mp ((Fact.out : Nat.Prime q).odd_of_ne_two (by omega))
  let L := GaloisField q 5
  have hdim : finrank (ZMod q) L=5 := GaloisField.finrank q (by decide : 5 ≠ 0)
  let _ : IsGalois (ZMod q) L := inferInstanceAs (IsGalois (ZMod q) (GaloisField q 5))
  obtain ⟨G,hG,hm⟩ := prime_degree_two_coeff_mass (K:=ZMod q) (L:=L) ho 5 hdim (by decide) (by decide)
    h5 (f.coeff 4) (f.coeff 3-1)
  apply quintic_of_two_coeff_mass ho h2 h3 f hf hn G hG
  rw [ZMod.card]
  rw [Nat.card_eq_fintype_card,ZMod.card] at hm
  change (q-1)*q^2 ≤ 5*G.card+1 at hm
  exact enough_quintics q G.card hq hm

end FqLowLarge
