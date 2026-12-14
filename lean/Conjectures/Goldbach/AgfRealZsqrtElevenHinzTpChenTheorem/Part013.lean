import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part000
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part013.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzFiniteConductor
open scoped Classical


theorem finite_surjective_units {R S : Type*} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hsur : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  classical
  intro u
  obtain ⟨x,hx⟩ := hsur (u:S)
  obtain ⟨m,n,hmn,he⟩ := (Set.finite_univ : (Set.univ : Set R).Finite).exists_lt_map_eq_of_forall_mem
    (f:=fun n : ℕ=>x^n) (fun _=>Set.mem_univ _)
  let k:=n-m
  have hk : 1≤k := by dsimp [k]; omega
  let t:=x^k
  let e:=t^(m+1)
  have ht : x^m*t=x^m := by dsimp [t,k]; rw [←pow_add,Nat.add_sub_of_le hmn.le]; exact he.symm
  have hj : m≤k*(m+1) := by nlinarith [Nat.mul_le_mul_right (m+1) hk]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hj
  have her : e=x^m*x^l := by dsimp [e,t]; rw [←pow_mul,hl,pow_add]
  have het : e*t=e := by rw [her,show x^m*x^l*t=(x^m*t)*x^l by ring,ht]
  have htp (j:ℕ) : e*t^j=e := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,←mul_assoc,ih,het]
  have hei : e*e=e := htp (m+1)
  have feT : f t=1 := by
    have hh:=congrArg f ht
    simp only [map_mul,map_pow,hx] at hh
    apply ((u.isUnit.pow m).mul_left_cancel)
    simpa only [mul_one] using hh
  have fe : f e=1 := by dsimp [e]; rw [map_pow,feT,one_pow]
  let y:=x^(k-1)
  have hxy : x*y=t := by dsimp [y,t]; rw [←pow_succ']; congr 1; omega
  have hz : e*(1-e)=0 := by rw [mul_sub,mul_one,hei,sub_self]
  have hc : (1-e)*(1-e)=1-e := by linear_combination hei
  have huv : (x*e+(1-e))*(y*e+(1-e))=1 := by
    calc
      _ = (x*y)*(e*e)+(x+y)*(e*(1-e))+(1-e)*(1-e) := by ring
      _ = 1 := by rw [hxy,hei,hz,hc,mul_zero,add_zero,mul_comm t,het]; ring
  let v : Rˣ := ⟨x*e+(1-e),y*e+(1-e),huv,(mul_comm _ _).trans huv⟩
  refine ⟨v,Units.ext ?_⟩
  change f (x*e+(1-e)) = (u:S)
  simp only [map_add,map_mul,map_sub,map_one,fe,hx,mul_one,sub_self,add_zero]

variable {R : Type*} [CommRing R]

noncomputable def ur {q d : Ideal R} (h : q≤d) : (R ⧸ q)ˣ →* (R ⧸ d)ˣ :=
  Units.map (Ideal.Quotient.factor h).toMonoidHom

theorem ur_surj {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d) : Function.Surjective (ur h) :=
  finite_surjective_units _ (Ideal.Quotient.factor_surjective h)

noncomputable def Induces {q d : Ideal R} (h : q≤d)
    (χ : MulChar (R ⧸ q) ℂ) (ψ : MulChar (R ⧸ d) ℂ) : Prop :=
  ψ.toUnitHom.comp (ur h)=χ.toUnitHom

theorem factors_of_ker {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d) (χ : MulChar (R ⧸ q) ℂ)
    (hk : (ur h).ker ≤ χ.toUnitHom.ker) : ∃ ψ : MulChar (R ⧸ d) ℂ, Induces h χ ψ := by
  let E:=MonoidHom.liftOfSurjective _ (ur_surj h) ⟨_,hk⟩
  have he : E.comp (ur h)=χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨MulChar.ofUnitHom E,?_⟩
  unfold Induces
  simpa only [MulChar.toUnitHom_eq,MulChar.ofUnitHom_eq,Equiv.apply_symm_apply] using he

theorem ur_trans {q d e : Ideal R} (h : q≤d) (h' : d≤e) :
    (ur h').comp (ur h)=ur (h.trans h') := by
  ext u
  change Ideal.Quotient.factor h' (Ideal.Quotient.factor h (u:R ⧸ q)) =
    Ideal.Quotient.factor (h.trans h') (u:R ⧸ q)
  exact Ideal.Quotient.factor_comp_apply h h' _

theorem induces_trans {q d e : Ideal R} (h : q≤d) (h' : d≤e)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} {ρ : MulChar (R ⧸ e) ℂ}
    (hχ : Induces h χ ψ) (hψ : Induces h' ψ ρ) : Induces (h.trans h') χ ρ := by
  unfold Induces at *
  rw [←ur_trans h h',←MonoidHom.comp_assoc,hψ,hχ]


theorem induced_unique {q d : Ideal R} (h : q≤d)
    {χ χ' : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ}
    (ha : Induces h χ ψ) (hb : Induces h χ' ψ) : χ=χ' :=
  MulChar.equivToUnitHom.injective (ha.symm.trans hb)
theorem induces_self {q : Ideal R} (χ : MulChar (R ⧸ q) ℂ) : Induces (le_refl q) χ χ := by
  unfold Induces ur
  rw [Ideal.Quotient.factor_eq]
  rfl


theorem descend {d : Ideal R} [Finite (R ⧸ d)] (ψ : MulChar (R ⧸ d) ℂ)
    (hp : ¬GoldenGauss.PrimitiveOnCongruenceKernels ψ) :
    ∃ (e : Ideal R) (h : d≤e) (ρ : MulChar (R ⧸ e) ℂ),
      Induces h ψ ρ ∧ Nat.card (R ⧸ e)<Nat.card (R ⧸ d) := by
  unfold GoldenGauss.PrimitiveOnCongruenceKernels at hp
  push_neg at hp
  obtain ⟨J,hJ,htrivial⟩ := hp
  let e:=J.comap (Ideal.Quotient.mk d)
  have hde : d≤e := by
    intro a ha
    change Ideal.Quotient.mk d a∈J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J.zero_mem
  have hmem (v : R ⧸ d) : v∈J ↔ Ideal.Quotient.factor hde v=0 := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective v
    change a∈e ↔ _
    rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨ρ,hρ⟩ := factors_of_ker hde ψ (by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    apply Units.ext
    change ψ (u : R ⧸ d) = 1
    apply htrivial u
    apply (hmem _).mpr
    rw [map_sub,map_one]
    have h : Ideal.Quotient.factor hde (u:R ⧸ d)=1 :=
      congrArg (fun v:(R⧸e)ˣ=>(v:R⧸e)) hu
    rw [h,sub_self])
  have hs := Ideal.Quotient.factor_surjective hde
  let : Finite (R ⧸ e) := Finite.of_surjective _ hs
  let : Fintype (R ⧸ d) := Fintype.ofFinite _
  let : Fintype (R ⧸ e) := Fintype.ofFinite _
  refine ⟨e,hde,ρ,hρ,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ hs
  intro hinj
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  exact hv0 (hinj (((hmem v).mp hv).trans (map_zero _).symm))


theorem exists_primitive_inducing (q : Ideal R) [Finite (R ⧸ q)] (χ : MulChar (R ⧸ q) ℂ) :
    ∃ (d : Ideal R) (h : q≤d) (ψ : MulChar (R ⧸ d) ℂ),
      Induces h χ ψ ∧ GoldenGauss.PrimitiveOnCongruenceKernels ψ := by
  classical
  let P (n : ℕ) := ∃ (d : Ideal R) (h : q≤d) (ψ : MulChar (R ⧸ d) ℂ),
      Induces h χ ψ ∧ Nat.card (R ⧸ d)=n
  have hP : ∃ n,P n := ⟨_,q,le_refl q,χ,induces_self χ,rfl⟩
  obtain ⟨d,h,ψ,hχ,heq⟩ := Nat.find_spec hP
  refine ⟨d,h,ψ,hχ,?_⟩
  by_contra hnp
  let : Finite (R ⧸ d) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
  obtain ⟨e,hde,ρ,hρ,hsmall⟩ := descend ψ hnp
  have hmin:= Nat.find_min' hP (show P (Nat.card (R ⧸ e)) from
    ⟨e,h.trans hde,ρ,induces_trans h hde hχ hρ,rfl⟩)
  omega


theorem induces_apply_unit {q d : Ideal R} (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ)
    (n : R) (hn : IsUnit (Ideal.Quotient.mk q n)) :
    χ (Ideal.Quotient.mk q n)=ψ (Ideal.Quotient.mk d n) := by
  obtain ⟨u,hu⟩ := hn
  have hh := congrArg (fun f : (R ⧸ q)ˣ →* ℂˣ=>(f u:ℂ)) hc
  change ψ (Ideal.Quotient.factor h (u:R ⧸ q))=χ (u:R ⧸ q) at hh
  rw [hu,Ideal.Quotient.factor_mk] at hh
  exact hh.symm
end Zsqrt3Chen.HinzFiniteConductor

end
