import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.IsBounded
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M0
namespace Erdos1162

open Subgroup
open scoped commutatorElement

class IsCenterless (G : Type*) [Group G] : Prop where

  center_eq_bot : center G = ⊥

variable {G H : Type*} [Group G] [Group H]

theorem isCenterless_iff : IsCenterless G ↔ ∀ a : G, (∀ b : G, Commute a b) → a = 1 := by
  refine ⟨fun h a ha => ?_, fun h => ⟨(eq_bot_iff_forall _).mpr fun a ha => h a fun b => ?_⟩⟩
  · exact (eq_bot_iff_forall _).mp h.center_eq_bot a (mem_center_iff.mpr fun b => (ha b).eq.symm)
  · exact (mem_center_iff.mp ha b).symm

theorem IsCenterless.eq_one_of_forall_commute [IsCenterless G] {a : G}
    (h : ∀ b : G, Commute a b) : a = 1 :=
  isCenterless_iff.mp ‹_› a h

theorem IsCenterless.exists_not_commute [IsCenterless G] {a : G} (ha : a ≠ 1) :
    ∃ b : G, ¬Commute a b := by
  by_contra! h
  exact ha (IsCenterless.eq_one_of_forall_commute h)

theorem IsCenterless.of_mulEquiv [IsCenterless H] (e : G ≃* H) : IsCenterless G :=
  ⟨by rw [← map_center_eq e.symm, IsCenterless.center_eq_bot, Subgroup.map_bot]⟩

theorem isCenterless_iff_not_isMulCommutative [IsSimpleGroup G] :
    IsCenterless G ↔ ¬IsMulCommutative G := by
  rw [← center_eq_top_iff]
  refine ⟨fun h htop => bot_ne_top (h.center_eq_bot.symm.trans htop), fun h => ?_⟩
  exact ⟨(Normal.eq_bot_or_eq_top (center G)).resolve_right h⟩

private theorem eq_top_of_ker_le_of_map_eq_top {f : G →* H} {K : Subgroup G} (hK : f.ker ≤ K)
    (h : K.map f = ⊤) : K = ⊤ := by
  have e := comap_map_eq f K
  rw [h, comap_top, sup_of_le_left hK] at e
  exact e.symm

section Pi

variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]

theorem mem_iff_of_normal_pi [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (N : Subgroup (∀ i, T i)) [N.Normal] (g : ∀ i, T i) :
    g ∈ N ↔ ∀ i, (∀ h ∈ N, h i = 1) → g i = 1 := by
  classical
  refine ⟨fun hg i hi => hi g hg, fun hg => pi_mem_of_mulSingle_mem g fun i => ?_⟩
  by_cases hi : ∀ h ∈ N, h i = 1
  · rw [hg i hi, Pi.mulSingle_one]
    exact one_mem N
  push Not at hi
  obtain ⟨h, hN, hhi⟩ := hi
  obtain ⟨c, hc⟩ := IsCenterless.exists_not_commute hhi

  have hcomm : Pi.mulSingle i ⁅h i, c⁆ ∈ N := by
    have e : Pi.mulSingle i ⁅h i, c⁆ = ⁅h, Pi.mulSingle i c⁆ := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [commutatorElement_def]
      · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]
    rw [e, commutatorElement_def, mul_assoc, mul_assoc]
    refine mul_mem hN ?_
    rw [← mul_assoc]
    exact Normal.conj_mem _ (inv_mem hN) _

  have hS : N.comap (MonoidHom.mulSingle T i) ≠ ⊥ := by
    intro hS
    apply hc
    rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot, ← hS]
    exact hcomm
  have hS' := (Normal.eq_bot_or_eq_top (N.comap (MonoidHom.mulSingle T i))).resolve_left hS
  exact (hS' ▸ mem_top (g i) : g i ∈ N.comap (MonoidHom.mulSingle T i))

theorem eq_pi_of_normal_pi [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, IsCenterless (T i)]
    (N : Subgroup (∀ i, T i)) [N.Normal] :
    N = Subgroup.pi {i | ∀ h ∈ N, h i = 1} fun _ => ⊥ := by
  ext g
  rw [mem_iff_of_normal_pi N g, Subgroup.mem_pi]
  simp only [Set.mem_ofPred_eq, Subgroup.mem_bot]

theorem pi_mk'_surjective {Γ : Type*} [Group Γ] [Finite ι] {K : ι → Subgroup Γ}
    (hK : Function.Injective K) [∀ i, (K i).Normal] [∀ i, IsSimpleGroup (Γ ⧸ K i)]
    [∀ i, IsCenterless (Γ ⧸ K i)] :
    Function.Surjective (MonoidHom.pi fun i => QuotientGroup.mk' (K i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι

  suffices h : ∀ (s : Finset ι) (r : ∀ i, Γ ⧸ K i), ∃ a : Γ, ∀ i ∈ s, (a : Γ ⧸ K i) = r i by
    intro r
    obtain ⟨a, ha⟩ := h Finset.univ r
    exact ⟨a, funext fun i => ha i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun r => ⟨1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert l s hl ih =>
    intro r

    let φ : Γ →* ∀ i : s, Γ ⧸ K i := MonoidHom.pi fun i => QuotientGroup.mk' (K i)
    have hφ : Function.Surjective φ := by
      intro r'
      obtain ⟨a, ha⟩ := ih fun i => if hi : i ∈ s then r' ⟨i, hi⟩ else 1
      exact ⟨a, funext fun i => (ha i i.2).trans (dite_eq_left i.2)⟩
    have hker (c : Γ) : c ∈ φ.ker ↔ ∀ i ∈ s, c ∈ K i := by
      simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, φ, MonoidHom.pi_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subtype.forall]
    have hnt (i : ι) : K i ≠ ⊤ := QuotientGroup.nontrivial_iff.mp inferInstance
    obtain ⟨a, ha⟩ := ih r
    have : (φ.ker.map (QuotientGroup.mk' (K l))).Normal :=
      φ.normal_ker.map _ (QuotientGroup.mk'_surjective _)
    rcases Normal.eq_bot_or_eq_top (φ.ker.map (QuotientGroup.mk' (K l))) with hC | hC
    · 

      exfalso
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hC
      have : ((K l).map φ).Normal := Normal.map inferInstance φ hφ
      obtain ⟨i, hi⟩ : ∃ i : s, ∀ h ∈ (K l).map φ, h i = 1 := by
        by_contra! hall
        apply hnt l
        refine eq_top_of_ker_le_of_map_eq_top hC (eq_top_iff.mpr fun g _ => ?_)
        refine (mem_iff_of_normal_pi _ g).mpr fun i hi => ?_
        obtain ⟨h, hh, hhi⟩ := hall i
        exact absurd (hi h hh) hhi
      have hli : K l ≤ K i := fun y hy =>
        (QuotientGroup.eq_one_iff y).mp (hi (φ y) (mem_map_of_mem φ hy))
      have : ((K i).map (QuotientGroup.mk' (K l))).Normal :=
        Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
      rcases Normal.eq_bot_or_eq_top ((K i).map (QuotientGroup.mk' (K l))) with hi' | hi'
      · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hi'
        exact hl (hK (le_antisymm hi' hli) ▸ i.2)
      · refine hnt i (eq_top_of_ker_le_of_map_eq_top ?_ hi')
        rwa [QuotientGroup.ker_mk']
    · 
      obtain ⟨c, hc, hca⟩ : (a : Γ ⧸ K l)⁻¹ * r l ∈ φ.ker.map (QuotientGroup.mk' (K l)) :=
        hC ▸ mem_top _
      refine ⟨a * c, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [QuotientGroup.mk_mul, show (c : Γ ⧸ K i) = (a : Γ ⧸ K i)⁻¹ * r i from hca,
          mul_inv_cancel_left]
      · rw [QuotientGroup.mk_mul, ha i hi, (QuotientGroup.eq_one_iff c).mpr ((hker c).mp hc i hi),
          mul_one]

end Pi

end Erdos1162
end M0

section M1
namespace Erdos1162

open Equiv

abbrev OrbitFibre {G : Type*} [Group G] (J : Subgroup G) (L : Type*) [Group L] :=
  {S : Subgroup (G × L) // S.map (MonoidHom.fst G L) = J ∧ S.map (MonoidHom.snd G L) = ⊤}

namespace OrbitFibre

variable {G L : Type*} [Group G] [Group L] {J : Subgroup G} {q : ℕ}

private def simultaneous (S : Fin q → OrbitFibre J L) : Subgroup (G × (Fin q → L)) where
  carrier := {p | p.1 ∈ J ∧ ∀ i, (p.1, p.2 i) ∈ (S i).val}
  one_mem' := ⟨J.one_mem, fun i => (S i).val.one_mem⟩
  mul_mem' h k := ⟨J.mul_mem h.1 k.1, fun i => (S i).val.mul_mem (h.2 i) (k.2 i)⟩
  inv_mem' h := ⟨J.inv_mem h.1, fun i => (S i).val.inv_mem (h.2 i)⟩

private theorem exists_lift (S : OrbitFibre J L) {g : G} (h : g ∈ J) :
    ∃ l : L, (g,l) ∈ S.val := by
  rw [← S.property.1] at h
  obtain ⟨⟨g,l⟩, h, rfl⟩ := h
  exact ⟨l,h⟩

private theorem map_exterior (S : Fin q → OrbitFibre J L) :
    (simultaneous S).map (MonoidHom.fst ..) = J := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.1
  · intro h
    choose l hl using fun i => exists_lift (S i) h
    exact ⟨(g,l), ⟨h,hl⟩, rfl⟩

private theorem p1_recover (S : Fin q → OrbitFibre J L) (i : Fin q) (g : G) (l : L) :
    (g,l) ∈ (S i).val ↔ ∃ t : Fin q → L, (g,t) ∈ simultaneous S ∧ t i = l := by
  constructor
  · intro h
    have hg : g ∈ J := (S i).property.1 ▸
      (show g ∈ (S i).val.map (MonoidHom.fst G L) from ⟨(g,l),h,rfl⟩)
    choose t ht using fun j => exists_lift (S j) hg
    refine ⟨Function.update t i l, ⟨hg, ?_⟩, Function.update_self ..⟩
    intro j
    by_cases he : j = i
    · subst j
      simpa using h
    · simpa [Function.update_of_ne he] using ht j
  · rintro ⟨t, ht, rfl⟩
    exact ht.2 i

private theorem simultaneous_injective :
    Function.Injective (fun x : Σ J : Subgroup G, Fin q → OrbitFibre J L => simultaneous x.2) := by
  rintro ⟨J,S⟩ ⟨J',T⟩ h
  have hJ := congrArg (Subgroup.map (MonoidHom.fst ..)) h
  change (simultaneous S).map _ = (simultaneous T).map _ at hJ
  rw [map_exterior, map_exterior] at hJ
  subst J'
  congr 1
  funext i
  apply Subtype.ext
  ext ⟨g,l⟩
  rw [p1_recover S, p1_recover T]
  exact Eq.to_iff (congrArg (fun K : Subgroup (G × (Fin q → L)) =>
    ∃ t : Fin q → L, (g,t) ∈ K ∧ t i = l) h)

end OrbitFibre

theorem orbitFibre_moment_le (b v q : ℕ) (L : Subgroup (Perm (Fin v))) :
    ∑ J : Subgroup (Perm (Fin b)), (Nat.card (OrbitFibre J L)) ^ q ≤
      Nat.card (Subgroup (Perm (Fin (b+q*v)))) := by
  classical
  let G := Perm (Fin b)
  let B := Σ _ : Fin q, Fin v
  let localAction : (Fin q → L) →* Perm B :=
    (Perm.sigmaCongrRightHom (fun _ : Fin q => Fin v)).comp
      { toFun := fun x i => (x i).val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hi : Function.Injective localAction := by
    intro x y h
    have he := Perm.sigmaCongrRightHom_injective h
    exact funext fun i => Subtype.ext (congrFun he i)
  let action : G × (Fin q → L) →* Perm (Fin b ⊕ B) :=
    (Perm.sumCongrHom (Fin b) B).comp ((MonoidHom.id G).prodMap localAction)
  have ha : Function.Injective action :=
    Perm.sumCongrHom_injective.comp (Function.Injective.prodMap (fun _ _ h => h) hi)
  let labels : (Fin b ⊕ B) ≃ Fin (b+q*v) := Fintype.equivFinOfCardEq (by simp [B])
  let encode (x : Σ J : Subgroup G, Fin q → OrbitFibre J L) :=
    labels.permCongrHom.mapSubgroup ((OrbitFibre.simultaneous x.2).map action)
  have he : Function.Injective encode :=
    labels.permCongrHom.mapSubgroup.injective.comp ((Subgroup.map_injective ha).comp
      OrbitFibre.simultaneous_injective)
  simpa only [Nat.card_sigma, Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective encode he

abbrev OrbitQuotientMap (J L : Type*) [Group J] [Group L] :=
  Σ N : {N : Subgroup L // N.Normal}, letI := N.property
    {f : J →* (L ⧸ N.val) // Function.Surjective f}

def quotientFibre {G L : Type*} [Group G] [Group L] {J : Subgroup G}
    (N : Subgroup L) [N.Normal] (f : J →* L ⧸ N) (hf : Function.Surjective f) :
    OrbitFibre J L := by
  let S : Subgroup (G × L) :=
    { carrier := {p | ∃ hg : p.1 ∈ J, f ⟨p.1,hg⟩ = QuotientGroup.mk' N p.2}
      one_mem' := ⟨J.one_mem, by change f 1 = _; simp⟩
      mul_mem' := by
        rintro ⟨g,l⟩ ⟨g',l'⟩ ⟨hg,h⟩ ⟨hg',h'⟩
        refine ⟨J.mul_mem hg hg', ?_⟩
        change f (⟨g,hg⟩ * ⟨g',hg'⟩) = QuotientGroup.mk' N (l*l')
        rw [map_mul, map_mul, h, h']
      inv_mem' := by
        rintro ⟨g,l⟩ ⟨hg,h⟩
        refine ⟨J.inv_mem hg, ?_⟩
        change f (⟨g,hg⟩ : J)⁻¹ = QuotientGroup.mk' N l⁻¹
        rw [map_inv, map_inv, h] }
  refine ⟨S, ?_, ?_⟩
  · ext g
    constructor
    · rintro ⟨⟨g,l⟩,⟨hg,_⟩,rfl⟩
      exact hg
    · intro hg
      obtain ⟨l,hl⟩ := QuotientGroup.mk'_surjective N (f ⟨g,hg⟩)
      exact ⟨(g,l),⟨hg,hl.symm⟩,rfl⟩
  · apply top_unique
    intro l _
    obtain ⟨g,hg⟩ := hf (QuotientGroup.mk' N l)
    exact ⟨(g.val,l),⟨g.property,hg⟩,rfl⟩

theorem mem_quotientFibre {G L : Type*} [Group G] [Group L] {J : Subgroup G}
    (N : Subgroup L) [N.Normal] (f : J →* L ⧸ N) (hf : Function.Surjective f) (g : J) (l : L) :
    (g.val,l) ∈ (quotientFibre N f hf).val ↔ f g = QuotientGroup.mk' N l :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨g.property,h⟩⟩

noncomputable def quotientFibreEmbedding {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    OrbitQuotientMap J L ↪ OrbitFibre J L where
  toFun := fun ⟨N,f⟩ => @quotientFibre G L _ _ J N.val N.property f.val f.property
  inj' := by
    rintro ⟨⟨N,hN⟩,⟨f,hf⟩⟩ ⟨⟨M,hM⟩,⟨g,hg⟩⟩ he
    let _ := hN
    let _ := hM
    change quotientFibre N f hf = quotientFibre M g hg at he
    have hNM : N = M := by
      ext l
      have h := congrArg (fun S : OrbitFibre J L => ((1 : J).val,l) ∈ S.val) he
      simpa only [mem_quotientFibre, map_one, eq_comm (a := (1 : L ⧸ N)),
        eq_comm (a := (1 : L ⧸ M)), QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] using h.to_iff
    subst M
    have hfg : f = g := by
      ext j
      obtain ⟨l,hl⟩ := QuotientGroup.mk'_surjective N (f j)
      have h := (mem_quotientFibre N f hf j l).mpr hl.symm
      rw [he] at h
      exact hl.symm.trans ((mem_quotientFibre N g hg j l).mp h).symm
    subst g
    rfl

noncomputable def orbitQuotientMapEquivFibre {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    OrbitQuotientMap J L ≃ OrbitFibre J L := by
  apply Equiv.ofBijective (quotientFibreEmbedding J)
  refine ⟨(quotientFibreEmbedding J).injective, ?_⟩
  intro S
  have hs : Function.Surjective (Prod.snd ∘ S.val.subtype) := by
    intro l
    have hl : l ∈ S.val.map (MonoidHom.snd G L) := by rw [S.property.2]; exact Subgroup.mem_top l
    obtain ⟨p,hp,rfl⟩ := hl
    exact ⟨⟨p,hp⟩,rfl⟩
  let N := S.val.goursatSnd
  let _ : N.Normal := Subgroup.normal_goursatSnd hs
  have lifts (j : J) : ∃ l : L, (j.val,l) ∈ S.val := by
    have hj : j.val ∈ S.val.map (MonoidHom.fst G L) := S.property.1.symm ▸ j.property
    obtain ⟨⟨g,l⟩,hg,he⟩ := hj
    change g = j.val at he
    exact ⟨l,he ▸ hg⟩
  choose lift hlift using lifts
  have coset (j : J) (x y : L) (hx : (j.val,x) ∈ S.val) :
      (j.val,y) ∈ S.val ↔ QuotientGroup.mk' N y = QuotientGroup.mk' N x := by
    change _ ↔ (y : L ⧸ N) = x
    rw [QuotientGroup.eq_iff_div_mem, Subgroup.mem_goursatSnd]
    constructor
    · intro hy
      simpa [Prod.div_def] using S.val.div_mem hy hx
    · intro h
      simpa [Prod.mul_def] using S.val.mul_mem h hx
  let f : J →* L ⧸ N :=
    { toFun := fun j => QuotientGroup.mk' N (lift j)
      map_one' := by
        have h := (coset 1 (lift 1) 1 (hlift 1)).mp S.val.one_mem
        simpa using h.symm
      map_mul' := fun j k => by
        rw [← map_mul]
        exact ((coset (j*k) _ _ (hlift (j*k))).mp (S.val.mul_mem (hlift j) (hlift k))).symm }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨l,rfl⟩ := QuotientGroup.mk'_surjective N z
    obtain ⟨⟨⟨g,l⟩,hp⟩,rfl⟩ := hs l
    have hg : g ∈ J := S.property.1 ▸ (show g ∈ S.val.map (MonoidHom.fst ..) from ⟨(g,l),hp,rfl⟩)
    exact ⟨⟨g,hg⟩, ((coset _ _ _ (hlift ⟨g,hg⟩)).mp hp).symm⟩
  refine ⟨⟨⟨N,inferInstance⟩,⟨f,hf⟩⟩, Subtype.ext ?_⟩
  ext ⟨g,l⟩
  change (∃ hg : g ∈ J, f ⟨g,hg⟩ = QuotientGroup.mk' N l) ↔ _
  constructor
  · rintro ⟨hg,h⟩
    exact (coset _ _ _ (hlift ⟨g,hg⟩)).mpr h.symm
  · intro h
    have hg : g ∈ J := S.property.1 ▸ (show g ∈ S.val.map (MonoidHom.fst ..) from ⟨(g,l),h,rfl⟩)
    exact ⟨hg, ((coset _ _ _ (hlift ⟨g,hg⟩)).mp h).symm⟩

theorem card_orbitQuotientMap_eq_fibre {G L : Type*} [Group G] [Group L] (J : Subgroup G) :
    Nat.card (OrbitQuotientMap J L) = Nat.card (OrbitFibre J L) :=
  Nat.card_congr (orbitQuotientMapEquivFibre J)

theorem orbitQuotientMapEquivFibre_goursatSnd {G L : Type*} [Group G] [Group L]
    {J : Subgroup G} (x : OrbitQuotientMap J L) :
    (orbitQuotientMapEquivFibre J x).val.goursatSnd = x.1.val := by
  obtain ⟨⟨N,hN⟩,⟨f,hf⟩⟩ := x
  let := hN
  change (quotientFibre N f hf).val.goursatSnd = N
  ext l
  rw [Subgroup.mem_goursatSnd]
  change (((1 : J).val,l) ∈ (quotientFibre N f hf).val) ↔ _
  rw [mem_quotientFibre,map_one,eq_comm,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]

theorem orbitQuotientMap_tail_le (b v q t : ℕ) (L : Subgroup (Perm (Fin v))) :
    t^q * (∑ J : Subgroup (Perm (Fin b)), if t ≤ Nat.card (OrbitQuotientMap J L) then
      Nat.card (OrbitQuotientMap J L) else 0) ≤ Nat.card (Subgroup (Perm (Fin (b+(q+1)*v)))) := by
  classical
  rw [Finset.mul_sum]
  apply le_trans _ (orbitFibre_moment_le b v (q+1) L)
  apply Finset.sum_le_sum
  intro J _
  let z := Nat.card (OrbitQuotientMap J L)
  change t^q * (if t ≤ z then z else 0) ≤ _
  split_ifs with ht
  · have hz : z ≤ Nat.card (OrbitFibre J L) :=
      Nat.card_le_card_of_injective (quotientFibreEmbedding (L := L) J) (quotientFibreEmbedding J).injective
    calc
      t^q * z ≤ z^q * z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
      _ = z^(q+1) := (pow_succ z q).symm
      _ ≤ _ := Nat.pow_le_pow_left hz _
  · simp

end Erdos1162
end M1

section M2
open Function

universe u v

namespace Erdos1162

variable {J : Type u} {Q : Type v} [Group J] [Group Q]

def kernelClass (φ : {f : J →* Q // Surjective f}) : Set {f : J →* Q // Surjective f} :=
  {ψ | ψ.1.ker = φ.1.ker}

@[simp]
theorem mem_kernelClass {φ ψ : {f : J →* Q // Surjective f}} :
    ψ ∈ kernelClass φ ↔ ψ.1.ker = φ.1.ker :=
  Iff.rfl

noncomputable def mulAutEquivKernelClass (φ : {f : J →* Q // Surjective f}) :
    MulAut Q ≃ kernelClass φ := by
  refine Equiv.ofBijective
    (fun α => ⟨⟨α.toMonoidHom.comp φ.1, α.surjective.comp φ.2⟩, by
      ext j
      simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, comp_apply,
        MulEquiv.map_eq_one_iff]⟩)
    ⟨fun α β h => ?_, fun ψ => ?_⟩
  · 
    ext q
    obtain ⟨j, rfl⟩ := φ.2 q
    exact DFunLike.congr_fun (congrArg (fun ψ : kernelClass φ => ψ.1.1) h) j
  · 
    obtain ⟨⟨ψ, hψ⟩, hker⟩ := ψ
    let α : MulAut Q :=
      ((QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm.trans
        (QuotientGroup.quotientMulEquivOfEq hker.symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)
    refine ⟨α, Subtype.ext (Subtype.ext (MonoidHom.ext fun j => ?_))⟩
    have hj : (QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm (φ.1 j) =
        (j : J ⧸ φ.1.ker) :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    change QuotientGroup.quotientKerEquivOfSurjective ψ hψ
      (QuotientGroup.quotientMulEquivOfEq hker.symm
        ((QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2).symm (φ.1 j))) = ψ j
    rw [hj]
    rfl

@[simp]
theorem mulAutEquivKernelClass_apply (φ : {f : J →* Q // Surjective f}) (α : MulAut Q) :
    (mulAutEquivKernelClass φ α).1.1 = α.toMonoidHom.comp φ.1 :=
  rfl

theorem lift_mk_kernelClass (φ : {f : J →* Q // Surjective f}) :
    Cardinal.mk (kernelClass φ) = Cardinal.lift.{u} (Cardinal.mk (MulAut Q)) :=
  (Cardinal.mk_congr ((mulAutEquivKernelClass φ).symm.trans Equiv.ulift.symm)).trans
    (Cardinal.mk_uLift _)

theorem card_kernelClass (φ : {f : J →* Q // Surjective f}) :
    Nat.card (kernelClass φ) = Nat.card (MulAut Q) :=
  (Nat.card_congr (mulAutEquivKernelClass φ)).symm

private theorem exists_injective_prod_mulAut {Λ : Type*}
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    ∃ c : {f : J →* Q // Surjective f} → Λ × MulAut Q, Injective c := by

  let rep (l : Set.range label) : {f : J →* Q // Surjective f} := l.2.choose
  have hmem (φ : {f : J →* Q // Surjective f}) : φ ∈ kernelClass (rep ⟨label φ, φ, rfl⟩) :=
    hlabel φ _ (Exists.choose_spec (⟨φ, rfl⟩ : ∃ ψ, label ψ = label φ)).symm
  let α (φ : {f : J →* Q // Surjective f}) : MulAut Q :=
    (mulAutEquivKernelClass (rep ⟨label φ, φ, rfl⟩)).symm ⟨φ, hmem φ⟩
  have hα (φ : {f : J →* Q // Surjective f}) :
      (α φ).toMonoidHom.comp (rep ⟨label φ, φ, rfl⟩).1 = φ.1 :=
    congrArg (fun ψ : kernelClass _ => ψ.1.1)
      ((mulAutEquivKernelClass (rep ⟨label φ, φ, rfl⟩)).apply_symm_apply ⟨φ, hmem φ⟩)
  refine ⟨fun φ => (label φ, α φ), fun φ ψ h => Subtype.ext ?_⟩
  have hrep : rep ⟨label φ, φ, rfl⟩ = rep ⟨label ψ, ψ, rfl⟩ :=
    congrArg rep (Subtype.ext (congrArg Prod.fst h))
  have hαψ : α φ = α ψ := congrArg Prod.snd h
  calc
    φ.1 = (α φ).toMonoidHom.comp (rep ⟨label φ, φ, rfl⟩).1 := (hα φ).symm
    _ = (α ψ).toMonoidHom.comp (rep ⟨label ψ, ψ, rfl⟩).1 := by rw [hαψ, hrep]
    _ = ψ.1 := hα ψ

theorem finite_surjective_of_label [Finite Q] {Λ : Type*} [Finite Λ]
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    Finite {f : J →* Q // Surjective f} := by
  obtain ⟨c, hc⟩ := exists_injective_prod_mulAut label hlabel
  exact Finite.of_injective c hc

theorem card_surjective_le_card_mul_card_mulAut [Finite Q] {Λ : Type*} [Finite Λ]
    (label : {f : J →* Q // Surjective f} → Λ)
    (hlabel : ∀ φ ψ, label φ = label ψ → φ.1.ker = ψ.1.ker) :
    Nat.card {f : J →* Q // Surjective f} ≤ Nat.card Λ * Nat.card (MulAut Q) := by
  obtain ⟨c, hc⟩ := exists_injective_prod_mulAut label hlabel
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective c hc

end Erdos1162
end M2

section M4
namespace Erdos1162

private theorem exists_sup_zpowers_eq_of_rank_le {G : Type*} [Group G] [Finite G] {d : ℕ}
    (U : Subgroup G) (hU : Group.rank U ≤ d + 1) :
    ∃ H : Subgroup G, H ≤ U ∧ Group.rank H ≤ d ∧ ∃ x ∈ U, H ⊔ Subgroup.zpowers x = U := by
  classical
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec U
  let t : Finset G := s.map ⟨U.subtype, U.subtype_injective⟩
  have ht : Subgroup.closure (t : Set G) = U := by
    rw [Finset.coe_map]
    change Subgroup.closure (U.subtype '' (s : Set U)) = U
    rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, U.range_subtype]
  have htCard : t.card = Group.rank U := (Finset.card_map _).trans hs
  rcases t.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · refine ⟨U, le_rfl, ?_, 1, U.one_mem, by rw [Subgroup.zpowers_one_eq_bot, sup_bot_eq]⟩
    rw [← htCard, he, Finset.card_empty]
    exact Nat.zero_le d
  · refine ⟨Subgroup.closure ((t.erase x : Finset G) : Set G), ?_, ?_, x, ?_, ?_⟩
    · exact ht ▸ Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.erase_subset x t))
    · apply (Subgroup.rank_closure_finset_le_card _).trans
      rw [Finset.card_erase_of_mem hx, htCard]
      omega
    · exact ht ▸ Subgroup.subset_closure hx
    · rw [Subgroup.zpowers_eq_closure, ← Subgroup.closure_union, Finset.coe_erase,
        Set.sdiff_union_self, Set.union_singleton, Set.insert_eq_of_mem (Finset.mem_coe.mpr hx), ht]

private theorem eq_bot_of_rank_eq_zero {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : Group.rank H = 0) : H = ⊥ :=
  have : Subsingleton H := Group.rank_eq_zero_iff.mp h
  H.eq_bot_of_subsingleton

theorem exists_closure_range_eq_of_rank_le {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    {d : ℕ} (h : Group.rank H ≤ d) :
    ∃ x : Fin d → G, Subgroup.closure (Set.range x) = H ∧ ∀ i, x i ∈ H := by
  suffices hx : ∃ x : Fin d → G, Subgroup.closure (Set.range x) = H by
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, hx, fun i => hx ▸ Subgroup.subset_closure (Set.mem_range_self i)⟩
  induction d generalizing H with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Set.range_eq_empty, Subgroup.closure_empty, eq_bot_of_rank_eq_zero (Nat.le_zero.mp h)]
  | succ d ih =>
    obtain ⟨H', -, hH', x, -, hx⟩ := exists_sup_zpowers_eq_of_rank_le H h
    obtain ⟨y, hy⟩ := ih hH'
    refine ⟨Fin.snoc y x, ?_⟩
    rw [Fin.range_snoc, Set.insert_eq, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hy,
      sup_comm, hx]

theorem card_subgroup_le_rank_le_le_pow {G : Type*} [Group G] [Finite G] (K : Subgroup G)
    (d : ℕ) : Nat.card {H : Subgroup G // H ≤ K ∧ Group.rank H ≤ d} ≤ Nat.card K ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, Finite.card_le_one_iff_subsingleton]
    constructor
    rintro ⟨H, -, hH⟩ ⟨H', -, hH'⟩
    exact Subtype.ext ((eq_bot_of_rank_eq_zero (Nat.le_zero.mp hH)).trans
      (eq_bot_of_rank_eq_zero (Nat.le_zero.mp hH')).symm)
  | succ d ih =>
    let A := {H : Subgroup G // H ≤ K ∧ Group.rank H ≤ d}
    let join (p : A × K) : Subgroup G := p.1.val ⊔ Subgroup.zpowers p.2.val
    have hjoin (U : {H : Subgroup G // H ≤ K ∧ Group.rank H ≤ d + 1}) : ∃ p, join p = U.val := by
      obtain ⟨H, hHU, hH, x, hxU, hx⟩ := exists_sup_zpowers_eq_of_rank_le U.val U.property.2
      exact ⟨(⟨H, hHU.trans U.property.1, hH⟩, ⟨x, U.property.1 hxU⟩), hx⟩
    choose split hsplit using hjoin
    have hinj : Function.Injective split :=
      fun U V h => Subtype.ext ((hsplit U).symm.trans ((congrArg join h).trans (hsplit V)))
    calc
      _ ≤ Nat.card (A × K) := Nat.card_le_card_of_injective split hinj
      _ ≤ Nat.card K ^ d * Nat.card K := by
        rw [Nat.card_prod]
        exact Nat.mul_le_mul_right _ ih
      _ = Nat.card K ^ (d + 1) := (pow_succ _ d).symm

theorem card_subgroup_rank_le_le_pow (G : Type*) [Group G] [Finite G] (d : ℕ) :
    Nat.card {H : Subgroup G // Group.rank H ≤ d} ≤ Nat.card G ^ d := by
  have he : {H : Subgroup G // Group.rank H ≤ d} ≃ {H : Subgroup G // H ≤ ⊤ ∧ Group.rank H ≤ d} :=
    Equiv.subtypeEquivRight fun H => (and_iff_right le_top).symm
  rw [Nat.card_congr he, ← Subgroup.card_top (G := G)]
  exact card_subgroup_le_rank_le_le_pow ⊤ d

end Erdos1162
end M4

section M7
namespace Erdos1162

theorem card_permutation_sylow_le_two_pow (n p : ℕ) [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin n))) : Nat.card P ≤ 2 ^ n := by
  rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
  have hp' := hp.out.two_le
  have hbase : p ≤ 2 ^ (p - 1) := by
    have : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
    omega
  have hexp := Nat.factorization_factorial_le_div_pred hp.out n
  calc
    _ ≤ (2 ^ (p - 1)) ^ (n.factorial.factorization p) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (n.factorial.factorization p * (p - 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le (by omega)).mp hexp)

theorem card_permutation_sylows_le_factorial (n p : ℕ) [Fact p.Prime] :
    Nat.card (Sylow p (Equiv.Perm (Fin n))) ≤ n.factorial := by
  let P : Sylow p (Equiv.Perm (Fin n)) := Classical.choice inferInstance
  have h := (Subgroup.normalizer (P : Set (Equiv.Perm (Fin n)))).card_quotient_dvd_card
  rw [Nat.card_perm, Nat.card_fin, ← P.card_eq_card_quotient_normalizer] at h
  exact Nat.le_of_dvd n.factorial_pos h

theorem prime_eq_minFac_of_transitive_pgroup {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin n))) (htrans : MulAction.IsPretransitive H (Fin n))
    (hgroup : IsPGroup p H) : p = n.minFac := by
  have : Fact p.Prime := ⟨hp⟩
  let x : Fin n := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := hgroup.card_orbit x
  rw [MulAction.orbit_eq_univ, Nat.card_univ, Nat.card_fin] at hk
  have hkpos : k ≠ 0 := by rintro rfl; simp at hk; omega
  rw [hk, hp.pow_minFac hkpos]

end Erdos1162
end M7

section M8
open Filter

namespace Erdos1162

def HasSubquadraticExponent (c : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (c n : ℝ) ≤ B * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)

theorem hasSubquadraticExponent_of_eventually_le {c : ℕ → ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (c n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)) :
    HasSubquadraticExponent c := by
  intro ε hε
  let ratio (n : ℕ) : ℝ := (c n : ℝ) / (2 : ℝ) ^ (ε * (n : ℝ) ^ 2)
  have hbounded : IsBoundedUnder (· ≤ ·) atTop ratio :=
    isBoundedUnder_of_eventually_le ((h ε hε).mono fun n hn => (div_le_one (by positivity)).mpr hn)
  obtain ⟨B, hB⟩ := hbounded.bddAbove_range
  refine ⟨max B 0, le_max_right B 0, fun n => ?_⟩
  have hpos : 0 < (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := by positivity
  calc
    (c n : ℝ) = ratio n * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) := (div_mul_cancel₀ _ hpos.ne').symm
    _ ≤ max B 0 * (2 : ℝ) ^ (ε * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) hpos.le

end Erdos1162
end M8

section M9
namespace Erdos1162

theorem two_pow_length_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    2 ^ l.length ≤ l.prod :=
  List.pow_length_le_prod l 2 hl

theorem primeFactors_length_le_log {w : ℕ} (hw : w ≠ 0) :
    w.primeFactorsList.length ≤ Nat.log 2 w := by
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) hw).2
  have h := two_pow_length_le_prod_of_two_le w.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rwa [Nat.prod_primeFactorsList hw] at h

private theorem sq_mul_succ_le_four_pow (m : ℕ) : m ^ 2 * (m + 1) ≤ 4 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | _ | k
    · decide
    · decide
    · rw [pow_succ]
      have hstep : (k + 3) ^ 2 * (k + 4) ≤ (k + 2) ^ 2 * (k + 3) * 4 := by
        nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      exact hstep.trans (Nat.mul_le_mul_right 4 ih)

theorem primeFactors_length_lt_tracey_ceiling {w : ℕ} (hw : 2 ≤ w) :
    w.primeFactorsList.length < ⌈(w : ℝ) / Real.sqrt (Real.logb 2 w)⌉₊ := by
  let m := Nat.log 2 w
  have hw₀ : w ≠ 0 := by omega
  have hl : w.primeFactorsList.length ≤ m := primeFactors_length_le_log hw₀
  have hm : 0 < m := by
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) hw₀).2 (by simpa using hw)
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 < Real.logb 2 w := Real.logb_pos (by norm_num) (by exact_mod_cast hw)
  have hnext : Real.logb 2 w < (m : ℝ) + 1 := by
    dsimp only [m]
    rw [← Real.natFloor_logb_natCast 2 w]
    exact Nat.lt_floor_add_one _
  have hpow : m ^ 2 * (m + 1) ≤ w ^ 2 := by
    calc
      _ ≤ 4 ^ m := sq_mul_succ_le_four_pow _
      _ = (2 ^ m) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ w ^ 2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hw₀) _
  have hpow' : (m : ℝ) ^ 2 * (m + 1) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hpow
  apply lt_of_le_of_lt hl (Nat.lt_ceil.mpr ?_)
  apply (lt_div_iff₀ (Real.sqrt_pos.2 hlog)).2
  have hsq : ((m : ℝ) * Real.sqrt (Real.logb 2 w))^2 < (w : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt hlog.le]
    exact (mul_lt_mul_of_pos_left hnext (sq_pos_of_pos hmreal)).trans_le hpow'
  nlinarith only [hsq, show 0 ≤ (w : ℝ) by positivity,
    show 0 ≤ (m : ℝ) * Real.sqrt (Real.logb 2 w) by positivity]

open Filter in

theorem eventually_logb_mul_le_tracey (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ) * Real.logb 2 n ≤ (n : ℝ) / Real.sqrt (Real.logb 2 n) := by
  have h := ((Real.isLittleO_pow_logb_id_atTop (b := 2) (n := 2)).const_mul_left (k : ℝ)
    |>.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).eventuallyLE
  filter_upwards [h, eventually_ge_atTop 2] with n hkn hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn'
  have hkn' : (k : ℝ) * Real.logb 2 n ^ 2 ≤ n := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (k : ℝ) * Real.logb 2 n ^ 2), abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)] using hkn
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by linarith))).2
  calc
    _ ≤ (k : ℝ) * Real.logb 2 n * Real.logb 2 n :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by linarith, le_self_pow₀ hlog (by decide)⟩)
        (mul_nonneg (Nat.cast_nonneg k) (by linarith))
    _ = _ := by rw [mul_assoc, ← sq]
    _ ≤ _ := hkn'

end Erdos1162
end M9

section M10
open Filter
open scoped Topology

namespace Erdos1162

noncomputable def transitiveGeneratorCeiling (n : ℕ) : ℕ :=
  ⌈(n : ℝ) / Real.sqrt (Real.logb 2 n)⌉₊

theorem transitiveGeneratorCeiling_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (transitiveGeneratorCeiling n : ℝ) ≤ ε * n := by
  have hs := Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hs.eventually_ge_atTop (1 / (ε / 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (ε / 2))] with n hn hsizen
  change 1 / (ε / 2) ≤ Real.sqrt (Real.logb 2 n) at hn
  have hden : 0 < Real.sqrt (Real.logb 2 n) := (by positivity : 0 < 1 / (ε / 2)).trans_le hn
  have htwo := (div_le_iff₀ hhalf).mp hn
  have hsize := (div_le_iff₀ hhalf).mp hsizen
  have hquot : (n : ℝ) / Real.sqrt (Real.logb 2 n) ≤ (ε / 2) * n := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact le_trans (Nat.ceil_lt_add_one (by positivity)).le (by linarith)

theorem transitiveSylowBudget_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n.factorial * 2 ^ (n * transitiveGeneratorCeiling n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (ε * (n : ℝ)^2) := by
  have hsmall := tendsto_natCast_atTop_atTop (R := ℝ) <|
    (Real.isLittleO_logb_id_atTop (b := 2)).bound (half_pos hε)
  filter_upwards [hsmall, transitiveGeneratorCeiling_eventually_le (ε/2) (half_pos hε),
    eventually_ge_atTop (1 : ℕ)] with n hlog hd hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog' : Real.logb 2 n ≤ (ε / 2) * n := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg hn'.le] using hlog
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  push_cast
  calc
    _ ≤ ((n : ℝ) ^ n) * 2 ^ (n * transitiveGeneratorCeiling n) :=
      mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = (2 : ℝ) ^ (Real.logb 2 n * n + n * (transitiveGeneratorCeiling n : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn', Real.rpow_natCast]
      rw [← Nat.cast_mul, Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      nlinarith only [mul_le_mul_of_nonneg_right hlog' hn'.le,
        mul_le_mul_of_nonneg_right hd hn'.le]

end Erdos1162
end M10

section M19
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem quotient_has_fixing_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (s : Set (Fin w))
    (hmatch : ∀ g : U, ∃ m : M, ∀ x ∈ s, m • x = g • x) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let K := fixingSubgroup U s
  let X := SubMulAction.ofFixingSubgroup U s
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := hmatch g
    have hmem : m.val⁻¹ * g ∈ K := by
      apply (mem_fixingSubgroup_iff U).2
      intro x hx
      rw [mul_smul, ← hm x hx]
      exact inv_smul_smul m.val x
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  let f := MulAction.toPermHom K X
  have hf : Function.Injective f := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · exact ((mem_fixingSubgroup_iff U).1 g.property x hx).trans
        (((mem_fixingSubgroup_iff U).1 h.property x hx).symm)
    · exact congrArg Subtype.val (Equiv.congr_fun he ⟨x, hx⟩)
  have hc : Nat.card X = w - s.ncard := by
    change Nat.card (sᶜ : Set (Fin w)) = w - s.ncard
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin]
  let e := Finite.equivFinOfCardEq hc
  let i := e.permCongrHom.toMonoidHom.comp f
  have hi : Function.Injective i := e.permCongrHom.injective.comp hf
  let E := MonoidHom.ofInjective hi
  exact ⟨i.range, (q.comp K.subtype).comp E.symm.toMonoidHom,
    hq.comp E.symm.surjective⟩

theorem quotient_has_pair_fixing_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    {x y : Fin w} (hxy : x ≠ y)
    (hpair : ∀ g : U, ∃ m : M, m • x = g • x ∧ m • y = g • y) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  have h := quotient_has_fixing_comparator U M {x, y} (fun g => by
    obtain ⟨m, hm₁, hm₂⟩ := hpair g
    refine ⟨m, ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hm₁
    · exact (Set.mem_singleton_iff.1 hz) ▸ hm₂)
  rw [show ({x, y} : Set (Fin w)).ncard = 2 from Set.ncard_pair hxy] at h
  exact h

theorem quotient_has_two_transitive_comparator {w : ℕ} (hw : 2 ≤ w)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hM : IsMultiplyPretransitive M (Fin w) 2) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let x : Fin w := ⟨0, by omega⟩
  let y : Fin w := ⟨1, by omega⟩
  have hxy : x ≠ y := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact quotient_has_pair_fixing_comparator U M hxy fun g =>
    is_two_pretransitive_iff.mp hM hxy (fun h => hxy (g.val.injective h))

private theorem quotient_has_complement_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (K : Subgroup U) (s : Set (Fin w))
    (hstable : ∀ g : K, (g.val : U) • s = s)
    (hq : Function.Surjective ((QuotientGroup.mk' M).comp K.subtype))
    (hkill : ∀ g : K, (∀ x ∉ s, (g.val : U) • x = x) → g.val ∈ M) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let X : SubMulAction K (Fin w) :=
    { carrier := sᶜ
      smul_mem' := fun g x hx => by
        change (g.val : U) • x ∉ s
        intro he
        rw [← hstable g] at he
        obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 he
        exact hx (((MulAction.injective g.val) hyx) ▸ hy) }
  let q := QuotientGroup.mk' M
  let f := MulAction.toPermHom K X
  have hc : Nat.card X = w - s.ncard := by
    change Nat.card (sᶜ : Set (Fin w)) = w - s.ncard
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_fin]
  let e := Finite.equivFinOfCardEq hc
  let i := e.permCongrHom.toMonoidHom.comp f
  have hi : i.ker ≤ (q.comp K.subtype).ker := by
    intro g hg
    change i g = 1 at hg
    change q g.val = 1
    apply (QuotientGroup.eq_one_iff g.val).2
    apply hkill g
    intro x hx
    have hf : f g = 1 := e.permCongrHom.injective
      (hg.trans (map_one e.permCongrHom).symm)
    exact congrArg Subtype.val (Equiv.congr_fun hf ⟨x, hx⟩)
  let E := QuotientGroup.quotientKerEquivRange i
  let l := QuotientGroup.lift i.ker (q.comp K.subtype) hi
  have hl : Function.Surjective l := by
    intro t
    obtain ⟨g, rfl⟩ := hq t
    exact ⟨QuotientGroup.mk' i.ker g, QuotientGroup.lift_mk' i.ker hi g⟩
  exact ⟨i.range, l.comp E.symm.toMonoidHom, hl.comp E.symm.surjective⟩

theorem quotient_has_setwise_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (s : Set (Fin w))
    (hmatch : ∀ g : U, ∃ m : M, (m.val : U) • s = g • s)
    (hkill : ∀ g : U, (∀ x ∉ s, g • x = x) → g ∈ M) :
    ∃ (C : Subgroup (Perm (Fin (w - s.ncard)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  let K := stabilizer U s
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := hmatch g
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • s = s
      rw [mul_smul, ← hm, inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  exact quotient_has_complement_comparator U M K s (fun g => g.property) hq
    (fun g => hkill g.val)

private theorem mem_normal_of_fixes_pair_complement {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) (hP : IsPreprimitive U (Fin w))
    (hU : U ≠ ⊤) {x y : Fin w} (hxy : x ≠ y) (g : U)
    (hfix : ∀ z ∉ ({x, y} : Set (Fin w)), g • z = z) : g ∈ M := by
  classical
  by_cases hg : g = 1
  · exact hg.symm ▸ M.one_mem
  have hgone : g.val ≠ 1 := fun he => hg (Subtype.ext he)
  have hs : g.val.support ⊆ ({x, y} : Finset (Fin w)) := by
    intro z hz
    by_contra! hz'
    exact (Perm.mem_support.1 hz) (hfix z (by simpa using hz'))
  have hle : g.val.support.card ≤ 2 := by
    simpa [hxy] using Finset.card_le_card hs
  have hge : 2 ≤ g.val.support.card := Perm.two_le_card_support_of_ne_one hgone
  have hswap := Perm.card_support_eq_two.1 (le_antisymm hle hge)
  exact False.elim (hU (Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hP
    g.val hswap g.property))

theorem quotient_has_unordered_pair_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hP : IsPreprimitive U (Fin w)) (hU : U ≠ ⊤)
    {x y : Fin w} (hxy : x ≠ y)
    (hpair : ∀ g : U, ∃ m : M, (m.val : U) • ({x, y} : Set (Fin w)) = g • {x, y}) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  have h := quotient_has_setwise_comparator U M {x, y} hpair
    (mem_normal_of_fixes_pair_complement U M hP hU hxy)
  rw [show ({x, y} : Set (Fin w)).ncard = 2 from Set.ncard_pair hxy] at h
  exact h

theorem quotient_has_small_suborbit_comparator {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    [IsPretransitive M (Fin w)] (hP : IsPreprimitive U (Fin w))
    (hU : ¬ alternatingGroup (Fin w) ≤ U) (x : Fin w) (s : Set (Fin w))
    (hxs : x ∉ s) (hsmall : s.ncard ≤ 3)
    (hstable : ∀ g : stabilizer U x, (g.val : U) • s = s) :
    ∃ (C : Subgroup (Perm (Fin (w - (s.ncard + 1))))) (p : C →* U ⧸ M),
      Function.Surjective p := by
  classical
  let K := stabilizer U x
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective (q.comp K.subtype) := by
    intro t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M t
    obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M x (g • x)
    change (m.val : U) • x = g • x at hm
    have hmem : m.val⁻¹ * g ∈ K := by
      change (m.val⁻¹ * g) • x = x
      rw [mul_smul, ← hm, inv_smul_smul]
    refine ⟨⟨m.val⁻¹ * g, hmem⟩, ?_⟩
    have hmq : q m.val = 1 := (QuotientGroup.eq_one_iff m.val).2 m.property
    change q (m.val⁻¹ * g) = q g
    rw [map_mul, map_inv, hmq, inv_one, one_mul]
  have hfix (g : K) : (g.val : U) • x = x := g.property
  have hg (g : K) : (g.val : U) • insert x s = insert x s := by
    rw [Set.smul_set_insert, hfix, hstable]
  have hkill (g : K) (h : ∀ y ∉ insert x s, (g.val : U) • y = y) : g.val ∈ M := by
    by_cases hgone : g.val.val = 1
    · rw [show g.val = 1 from Subtype.ext hgone]
      exact M.one_mem
    have hs : (g.val.val.support : Set (Fin w)) ⊆ s := by
      intro y hy
      by_contra! hy'
      apply Perm.mem_support.1 hy
      change (g.val : U) • y = y
      by_cases hyx : y = x
      · simpa only [hyx] using hfix g
      · exact h y (by simpa only [Set.mem_insert_iff, not_or] using And.intro hyx hy')
    have hle : g.val.val.support.card ≤ 3 := by
      simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard hs).trans hsmall
    have hge := Perm.two_le_card_support_of_ne_one hgone
    rcases (show g.val.val.support.card = 2 ∨ g.val.val.support.card = 3 by omega) with h₂ | h₃
    · have htop := Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hP g.val.val
        (Perm.card_support_eq_two.1 h₂) g.val.property
      exact False.elim (hU (htop ▸ le_top))
    · exact False.elim (hU (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hP
        (card_support_eq_three_iff.1 h₃) g.val.property))
  have h := quotient_has_complement_comparator U M K (insert x s) hg hq hkill
  rw [Set.ncard_insert_of_notMem hxs] at h
  exact h

end Erdos1162
end M19

section M21
open Filter

open PowerSeries

namespace Erdos1162

noncomputable def fraction (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} : ℝ) /
    Nat.card (Subgroup (Equiv.Perm (Fin n)))

noncomputable def gaussianOrderCenter (n : ℕ) (r : ℝ) : ℝ :=
  3 * ((n / 2 : ℕ) : ℝ) / 4 + r ^ 2 / 24 - r / 8

noncomputable def subgroupCountBenchmark (n : ℕ) : ℝ :=
  let R := n / 2
  let ε := n % 2
  n.factorial * (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) *
    coeff R ((1 + C (1 / 6 : ℝ) * X) ^ ε *
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 + C (1 / 384 : ℝ) * X ^ 4))

def SubgroupCountingAsymptotic : Prop :=
  Tendsto (fun n => (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n)
    atTop (nhds 1)

end Erdos1162
end M21

section M23
namespace Erdos1162

variable {ι : Type*} (m d : ι → ℕ)

abbrev OrbitPositions := (i : ι) × Fin (m i) × Fin (d i)

variable (N : ∀ i, Subgroup (Equiv.Perm (Fin (d i))))

abbrev OrbitBlockChanges :=
  ∀ i, Equiv.Perm (Fin (m i)) × (Fin (m i) → N i)

def reindexBlocks (c : OrbitBlockChanges m d N) : Equiv.Perm (OrbitPositions m d) :=
  Equiv.sigmaCongrRight fun i => (c i).1.prodShear fun j => (c i).2 j

def orbitLayoutSymmetries : Subgroup (Equiv.Perm (OrbitPositions m d)) where
  carrier := Set.range (reindexBlocks m d N)
  one_mem' := ⟨fun _ => (1, fun _ => 1), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => ((c i).1 * (b i).1, fun j => (c i).2 ((b i).1 j) * (b i).2 j), ?_⟩
    exact Equiv.ext fun ⟨_, _, _⟩ => rfl
  inv_mem' := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun i => ((c i).1⁻¹, fun j => ((c i).2 ((c i).1.symm j))⁻¹), ?_⟩
    exact Equiv.ext fun ⟨_, _, _⟩ => rfl

private theorem reindexBlocks_injective (hd : ∀ i, 0 < d i) :
    Function.Injective (reindexBlocks m d N) := by
  intro c b he
  have h (i : ι) (j : Fin (m i)) (x : Fin (d i)) :
      ((c i).1 j, ((c i).2 j : Equiv.Perm _) x) =
        ((b i).1 j, ((b i).2 j : Equiv.Perm _) x) := by
    have hpoint := DFunLike.congr_fun he (⟨i, j, x⟩ : OrbitPositions m d)
    change Sigma.mk i _ = Sigma.mk i _ at hpoint
    exact eq_of_heq (Sigma.mk.inj_iff.mp hpoint).2
  funext i
  apply Prod.ext
  · exact Equiv.ext fun j => congrArg Prod.fst (h i j ⟨0, hd i⟩)
  · funext j
    exact Subtype.ext (Equiv.ext fun x => congrArg Prod.snd (h i j x))

abbrev OrbitLayout := Equiv.Perm (OrbitPositions m d) ⧸ orbitLayoutSymmetries m d N

theorem card_orbitLayout_mul [Fintype ι] (hd : ∀ i, 0 < d i) :
    Nat.card (OrbitLayout m d N) * (∏ i, (m i).factorial * Nat.card (N i) ^ m i) =
      (∑ i, m i * d i).factorial := by
  have hcard : Nat.card (orbitLayoutSymmetries m d N) =
      ∏ i, (m i).factorial * Nat.card (N i) ^ m i := by
    change Nat.card (Set.range (reindexBlocks m d N)) = _
    rw [Nat.card_range_of_injective (reindexBlocks_injective m d N hd)]
    simp only [OrbitBlockChanges, Nat.card_pi, Nat.card_prod, Nat.card_perm, Nat.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Subgroup.card_eq_card_quotient_mul_card_subgroup, Nat.card_perm]
  simp only [OrbitPositions, Nat.card_sigma, Nat.card_prod, Nat.card_fin]

def pointCharts (p : Equiv.Perm (OrbitPositions m d)) (i : ι) :
    Set (Fin (d i) → OrbitPositions m d) :=
  Set.range (fun t : Fin (m i) × N i => fun x => p ⟨i, t.1, (t.2 : Equiv.Perm _) x⟩)

private theorem pointCharts_mul {p q : Equiv.Perm (OrbitPositions m d)}
    (hq : q ∈ orbitLayoutSymmetries m d N) (i : ι) :
    pointCharts m d N (p * q) i ⊆ pointCharts m d N p i := by
  obtain ⟨c, rfl⟩ := hq
  rintro _ ⟨⟨j, a⟩, rfl⟩
  exact ⟨⟨(c i).1 j, (c i).2 j * a⟩, rfl⟩

theorem pointCharts_eq_of_layout_eq {p q : Equiv.Perm (OrbitPositions m d)}
    (h : (p : OrbitLayout m d N) = q) : pointCharts m d N p = pointCharts m d N q := by
  funext i
  apply Set.Subset.antisymm
  · simpa only [mul_inv_cancel_left] using
      pointCharts_mul m d N (p := q) (QuotientGroup.eq.mp h.symm) i
  · simpa only [mul_inv_cancel_left] using
      pointCharts_mul m d N (p := p) (QuotientGroup.eq.mp h) i

theorem layout_eq_of_pointCharts_eq (hd : ∀ i, 0 < d i)
    {p q : Equiv.Perm (OrbitPositions m d)} (h : pointCharts m d N p = pointCharts m d N q) :
    (p : OrbitLayout m d N) = q := by
  have hchart (i : ι) (j : Fin (m i)) :
      ∃ c : Fin (m i) × N i, ∀ x : Fin (d i),
        p ⟨i, c.1, (c.2 : Equiv.Perm _) x⟩ = q ⟨i, j, x⟩ := by
    have hmem : (fun x => q ⟨i, j, x⟩) ∈ pointCharts m d N q i := ⟨⟨j, 1⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, congrFun hc⟩
  choose c hc using hchart
  have hinj (i : ι) : Function.Injective (fun j => (c i j).1) := by
    intro j k hjk
    change (c i j).1 = (c i k).1 at hjk
    let x : Fin (d i) := ⟨0, hd i⟩
    let y := ((c i k).2 : Equiv.Perm _).symm (((c i j).2 : Equiv.Perm _) x)
    have hpoint : q ⟨i, j, x⟩ = q ⟨i, k, y⟩ := by
      rw [← hc, ← hc, hjk]
      simp [y]
    have hpair : (j, x) = (k, y) := eq_of_heq (Sigma.mk.inj_iff.mp (q.injective hpoint)).2
    exact congrArg Prod.fst hpair
  let b (i : ι) : Equiv.Perm (Fin (m i)) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (hinj i))
  apply QuotientGroup.eq.mpr
  refine ⟨fun i => (b i, fun j => (c i j).2), ?_⟩
  apply Equiv.ext
  rintro ⟨i, j, x⟩
  exact p.eq_symm_apply.mpr (hc i j x)

end Erdos1162
end M23

section M24
namespace Erdos1162

theorem mem_normalizer_iff_map_conj {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_conj_image_eq.trans
    (SetLike.ext'_iff (p := H.map (MulAut.conj g).toMonoidHom) (q := H)).symm

end Erdos1162
end M24

section M27
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

noncomputable def pairMeasure (r : ℝ≥0) : Measure (ℕ × ℕ) :=
  (poissonMeasure (r ^ 2 / 8)).prod
    (poissonMeasure (r ^ 2 / 24))

instance (r : ℝ≥0) : IsProbabilityMeasure (pairMeasure r) := by
  unfold pairMeasure
  infer_instance

noncomputable def lightMeasure (r : ℝ≥0) : Measure ((ℕ × ℕ) × ℕ) :=
  (pairMeasure r).prod (poissonMeasure (r / 2))

instance (r : ℝ≥0) : IsProbabilityMeasure (lightMeasure r) := by
  unfold lightMeasure
  infer_instance

def lightDegree (s : ℕ) (p : (ℕ × ℕ) × ℕ) : ℕ := p.2 + 2 * (p.1.1 + p.1.2) + s

noncomputable def profileMeasure (r : ℝ≥0) : Measure (((ℕ × ℕ) × ℕ) × ℕ) :=
  (lightMeasure r).prod (poissonMeasure (r ^ 4 / 384))

instance (r : ℝ≥0) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure
  infer_instance

noncomputable def profileFraction (r : ℝ≥0) (R s : ℕ) (u : Set (((ℕ × ℕ) × ℕ) × ℕ)) : ℝ :=
  (profileMeasure r).real {p | p ∈ u ∧ lightDegree s p.1 + 4 * p.2 = R} /
    (profileMeasure r).real {p | lightDegree s p.1 + 4 * p.2 = R}

noncomputable def pairFluctuation (r : ℝ≥0) (p : ℕ × ℕ) : ℝ :=
  ((p.1 : ℝ) - p.2 - (r : ℝ) ^ 2 / 12) / ((r : ℝ) / Real.sqrt 6)

end Erdos1162
end M27

section M30
open PowerSeries

namespace Erdos1162

private theorem constantCoeff_exp_subst {p : PowerSeries ℝ} (hp : constantCoeff p = 0) :
    constantCoeff ((exp ℝ).subst p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (HasSubst.of_constantCoeff_zero' hp),
    finsum_eq_single _ 0]
  · simp
  · intro k hk
    rw [coeff_zero_eq_constantCoeff, map_pow, hp, zero_pow hk, smul_zero]

private theorem eq_of_logarithmic_derivative {f g a : PowerSeries ℝ}
    (hf : PowerSeries.derivative (R := ℝ) f = f * a) (hg : PowerSeries.derivative (R := ℝ) g = g * a)
    (h₀ : constantCoeff f = constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
    | succ k =>
      have hc : coeff k (f * a) = coeff k (g * a) := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        have he : i + j = k := Finset.mem_antidiagonal.mp hij
        rw [ih i (by omega)]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at hc
      exact mul_right_cancel₀ (by positivity) hc

theorem exp_subst_add {p q : PowerSeries ℝ}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    (exp ℝ).subst (p + q) = (exp ℝ).subst p * (exp ℝ).subst q := by
  have hpq : constantCoeff (p + q) = 0 := by simp [hp, hq]
  apply eq_of_logarithmic_derivative (a := PowerSeries.derivative (R := ℝ) (p + q))
  · rw [@derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hpq), derivative_exp]
  · rw [Derivation.leibniz, @derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hp),
      @derivative_subst ℝ _ _ _ (HasSubst.of_constantCoeff_zero' hq), derivative_exp, map_add]
    simp only [smul_eq_mul]
    ring
  · simp [constantCoeff_exp_subst, hp, hq, hpq]

theorem expand_rescale_exp (k : ℕ) (hk : k ≠ 0) (a : ℝ) :
    expand k hk (rescale a (exp ℝ)) = (exp ℝ).subst (C a * X ^ k) := by
  rw [rescale_eq_subst, expand_apply,
    subst_comp_subst_apply (HasSubst.smul_X' a) (HasSubst.X_pow hk),
    subst_smul (HasSubst.X_pow hk), subst_X (HasSubst.X_pow hk)]
  rw [smul_eq_C_mul]

theorem profile_exponential_product :
    expand 2 (by decide) (rescale (1 / 8) (exp ℝ)) *
        expand 2 (by decide) (rescale (1 / 24) (exp ℝ)) *
        expand 1 (by decide) (rescale (1 / 2) (exp ℝ)) *
        expand 4 (by decide) (rescale (1 / 384) (exp ℝ)) =
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 +
        C (1 / 384 : ℝ) * X ^ 4) := by
  rw [expand_rescale_exp 2 (by decide) (1 / 8),
      expand_rescale_exp 2 (by decide) (1 / 24),
      expand_rescale_exp 1 (by decide) (1 / 2),
      expand_rescale_exp 4 (by decide) (1 / 384), pow_one]
  have h1 : constantCoeff (C (1 / 8 : ℝ) * X ^ 2) = 0 := by simp
  have h2 : constantCoeff (C (1 / 24 : ℝ) * X ^ 2) = 0 := by simp
  have h3 : constantCoeff (C (1 / 2 : ℝ) * X) = 0 := by simp
  have h4 : constantCoeff (C (1 / 384 : ℝ) * X ^ 4) = 0 := by simp
  have h12 : constantCoeff (C (1 / 8 : ℝ) * X ^ 2 + C (1 / 24 : ℝ) * X ^ 2) = 0 := by
    rw [map_add, h1, h2, add_zero]
  have h123 : constantCoeff (C (1 / 8 : ℝ) * X ^ 2 + C (1 / 24 : ℝ) * X ^ 2 + C (1 / 2 : ℝ) * X) = 0 := by
    rw [map_add, h12, h3, add_zero]
  rw [← exp_subst_add h1 h2, ← exp_subst_add h12 h3, ← exp_subst_add h123 h4]
  have harg : C (1 / 8 : ℝ) * X ^ 2 + C (1 / 24 : ℝ) * X ^ 2 + C (1 / 2 : ℝ) * X + C (1 / 384 : ℝ) * X ^ 4 =
      C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 + C (1 / 384 : ℝ) * X ^ 4 := by
    have hsum : C (1 / 8 : ℝ) * X ^ 2 + C (1 / 24 : ℝ) * X ^ 2 = C (1 / 6 : ℝ) * X ^ 2 := by
      rw [← add_mul, ← map_add, show (1 / 8 : ℝ) + 1 / 24 = 1 / 6 by norm_num]
    rw [hsum, add_comm (C (1 / 6 : ℝ) * X ^ 2) (C (1 / 2 : ℝ) * X)]
  exact congrArg (fun p => (exp ℝ).subst p) harg

end Erdos1162
end M30

section M33
namespace Erdos1162

noncomputable def binaryRankCount (R k : ℕ) : ℕ :=
  Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) S = k}

private abbrev RankSpace (R k : ℕ) :=
  {S : Submodule (ZMod 2) (Fin R → ZMod 2) // Module.finrank (ZMod 2) S = k}

private abbrev Frame (k : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  {v : Fin k → V // LinearIndependent (ZMod 2) v}

private def forgetSpace {R k : ℕ} (p : (S : RankSpace R k) × Frame k S.1) :
    Frame k (Fin R → ZMod 2) :=
  ⟨p.1.1.subtype ∘ p.2.1, p.2.2.map' _ (by simp)⟩

private theorem span_forgetSpace {R k : ℕ} (p : (S : RankSpace R k) × Frame k S.1) :
    Submodule.span (ZMod 2) (Set.range (forgetSpace p).1) = p.1.1 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (p.2.1 i).2
  · simpa [p.1.2] using finrank_span_eq_card (forgetSpace p).2

private theorem forgetSpace_bijective (R k : ℕ) :
    Function.Bijective (forgetSpace (R := R) (k := k)) := by
  constructor
  · rintro ⟨S, v⟩ ⟨T, w⟩ he
    have hST : S = T := Subtype.ext <|
      (span_forgetSpace ⟨S, v⟩).symm.trans <|
        (congrArg (fun (f : Frame k (Fin R → ZMod 2)) =>
          Submodule.span (ZMod 2) (Set.range f.1)) he).trans (span_forgetSpace ⟨T, w⟩)
    subst T
    have hvw : v = w := by
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val he) i)
    cases hvw
    rfl
  · intro f
    let S : RankSpace R k := ⟨Submodule.span (ZMod 2) (Set.range f.1),
      by simpa using finrank_span_eq_card f.2⟩
    let v : Fin k → S.1 := fun i => ⟨f.1 i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨⟨S, v, LinearIndependent.of_comp S.1.subtype f.2⟩, rfl⟩

theorem binaryRankCount_frames (R k : ℕ) (hk : k ≤ R) :
    binaryRankCount R k * (∏ i : Fin k, (2 ^ k - 2 ^ i.val)) =
      ∏ i : Fin k, (2 ^ R - 2 ^ i.val) := by
  classical
  let : Finite (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Finite.of_injective (fun S => (S : Set (Fin R → ZMod 2))) SetLike.coe_injective
  let := Fintype.ofFinite (RankSpace R k)
  have h (S : RankSpace R k) :
      Nat.card (Frame k S.1) = ∏ i : Fin k, (2 ^ k - 2 ^ i.val) := by
    simpa [S.2] using card_linearIndependent (K := ZMod 2) (V := S.1) (k := k) S.2.ge
  have hf := Nat.card_congr (Equiv.ofBijective _ (forgetSpace_bijective R k))
  rw [Nat.card_sigma] at hf
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hf
  apply hf.trans
  simpa using card_linearIndependent (K := ZMod 2) (V := Fin R → ZMod 2)
    (k := k) (by simpa using hk)

private theorem adjacent_of_frame_products (R k u v : ℕ) (hk : k < R)
    (hu : u * (∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)) = ∏ i : Fin k, (2 ^ R - 2 ^ i.val : ℕ))
    (hv : v * (∏ i : Fin (k + 1), (2 ^ (k + 1) - 2 ^ i.val : ℕ)) =
      ∏ i : Fin (k + 1), (2 ^ R - 2 ^ i.val : ℕ)) :
    v * (2 ^ (k + 1) - 1) = u * (2 ^ (R - k) - 1) := by
  let d := ∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)
  have hd : 0 < d := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  have h₁ : (∏ i : Fin (k + 1), (2 ^ (k + 1) - 2 ^ i.val : ℕ)) =
      (2 ^ (k + 1) - 1) * (2 ^ k * d) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ 2 k, pow_succ 2 (_ : Fin k).val]
    simpa [d, mul_comm, Finset.prod_mul_distrib, Nat.mul_sub] using
      (show (2 ^ k * 2 - 1) * (∏ i : Fin k, ((2 ^ k - 2 ^ i.val) * 2 : ℕ)) =
        (2 ^ k * 2 - 1) * ((∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ)) * 2 ^ k) by
        rw [Finset.prod_mul_distrib]; simp)
  have h₂ : (∏ i : Fin (k + 1), (2 ^ R - 2 ^ i.val : ℕ)) =
      (u * d) * (2 ^ k * (2 ^ (R - k) - 1)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [← hu]
    change u * d * (2 ^ R - 2 ^ k) = _
    congr 1
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hk.le]
  have hp : 0 < 2 ^ k * d := Nat.mul_pos (by positivity) hd
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [h₁, h₂] at hv
  calc
    v * (2 ^ (k + 1) - 1) * (2 ^ k * d) = v * ((2 ^ (k + 1) - 1) * (2 ^ k * d)) := by ac_rfl
    _ = (u * d) * (2 ^ k * (2 ^ (R - k) - 1)) := hv
    _ = u * (2 ^ (R - k) - 1) * (2 ^ k * d) := by ac_rfl

theorem binaryRankCount_succ (R k : ℕ) (hk : k < R) :
    binaryRankCount R (k + 1) * (2 ^ (k + 1) - 1) =
      binaryRankCount R k * (2 ^ (R - k) - 1) :=
  adjacent_of_frame_products R k _ _ hk (binaryRankCount_frames R k hk.le)
    (binaryRankCount_frames R (k + 1) hk)

theorem card_binarySubspace_rank_event (R : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) // P (Module.finrank (ZMod 2) S)} =
      ∑ k ∈ (Finset.range (R + 1)).filter P, binaryRankCount R k := by
  classical
  let : Finite (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Finite.of_injective (fun S => (S : Set (Fin R → ZMod 2))) SetLike.coe_injective
  let := Fintype.ofFinite (Submodule (ZMod 2) (Fin R → ZMod 2))
  let rank := fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => Module.finrank (ZMod 2) S
  have hrank (S) : rank S < R + 1 := Nat.lt_succ_of_le (by simpa [rank] using S.finrank_le)
  have hevent (S) : rank S ∈ (Finset.range (R + 1)).filter P ↔ P (rank S) := by
    simp [hrank S]
  simpa only [binaryRankCount, Nat.card_eq_fintype_card, Fintype.card_subtype, hevent]
    using (Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      ((Finset.range (R + 1)).filter P) rank).symm

end Erdos1162
end M33

section M43
namespace Erdos1162

variable {ι Ω : Type*} {τ : ι → Type*}

def labelledPermHom (label : Sigma τ ≃ Ω) : (∀ i, Equiv.Perm (τ i)) →* Equiv.Perm Ω :=
  label.permCongrHom.toMonoidHom.comp (Equiv.Perm.sigmaCongrRightHom τ)

theorem labelledPermHom_injective (label : Sigma τ ≃ Ω) :
    Function.Injective (labelledPermHom label) :=
  label.permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

@[simp] theorem labelledPermHom_apply_block (label : Sigma τ ≃ Ω)
    (g : ∀ i, Equiv.Perm (τ i)) (i : ι) (x : τ i) :
    labelledPermHom label g (label ⟨i, x⟩) = label ⟨i, g i x⟩ := by
  change label ((Equiv.sigmaCongrRight g) (label.symm (label ⟨i, x⟩))) = _
  rw [label.symm_apply_apply]
  rfl

theorem mem_orbit_labelledBlock_iff (label : Sigma τ ≃ Ω)
    (H : Subgroup (∀ i, Equiv.Perm (τ i)))
    (htrans : ∀ i (x y : τ i), ∃ g : H, (g.1 i) x = y) (x y : Ω) :
    y ∈ MulAction.orbit (H.map (labelledPermHom label)) x ↔ (label.symm x).1 = (label.symm y).1 := by
  obtain ⟨⟨i, a⟩, rfl⟩ := label.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := label.surjective y
  rw [label.symm_apply_apply, label.symm_apply_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, g, hg, rfl⟩, h⟩
    change labelledPermHom label g (label ⟨i, a⟩) = label ⟨j, b⟩ at h
    rw [labelledPermHom_apply_block] at h
    have hij := congrArg (fun z : Sigma τ => z.1) (label.injective h)
    exact hij
  · intro h
    change i = j at h
    subst j
    obtain ⟨g, hg⟩ := htrans i a b
    refine ⟨⟨_, g.1, g.2, rfl⟩, ?_⟩
    change labelledPermHom label g.1 (label ⟨i, a⟩) = label ⟨i, b⟩
    rw [labelledPermHom_apply_block, hg]

variable {G B : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (B i)]

def blockMap (q : ∀ i, G i →* B i) : (∀ i, G i) →* ∀ i, B i where
  toFun g i := q i (g i)
  map_one' := funext fun i => (q i).map_one
  map_mul' g h := funext fun i => (q i).map_mul (g i) (h i)

theorem full_projection_comap_piMap (q : ∀ i, G i →* B i) (hq : ∀ i, Function.Surjective (q i))
    (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    Function.Surjective (fun g : U.comap (blockMap q) => g.1 i) := by
  classical
  intro x
  obtain ⟨u, hu⟩ := hfull (q i x)
  obtain ⟨g, hg⟩ : ∃ g : ∀ j, G j, Pi.map (fun j => ⇑(q j)) g = u.1 :=
    Function.Surjective.piMap hq u.1
  have h : blockMap q (Function.update g i x) = u.1 := by
    funext j
    by_cases hj : j = i
    · subst j
      change q i (Function.update g i x i) = _
      simpa using hu.symm
    · change q j (Function.update g i x j) = _
      rw [Function.update_of_ne hj]
      exact congrFun hg j
  exact ⟨⟨Function.update g i x, show blockMap q _ ∈ U by rw [h]; exact u.2⟩,
    by change Function.update g i x i = x; rw [Function.update_self]⟩

variable (P : ∀ i, Subgroup (Equiv.Perm (τ i)))

def realizeBlockLift (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i) (U : Subgroup (∀ i, B i)) :
    Subgroup (Equiv.Perm Ω) :=
  (U.comap (blockMap q)).map
    ((labelledPermHom label).comp (blockMap fun i => (P i).subtype))

private theorem blockSubtype_injective :
    Function.Injective (blockMap fun i => (P i).subtype) :=
  Function.Injective.piMap fun i => (P i).subtype_injective

theorem realizeBlockLift_injective (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) :
    Function.Injective (realizeBlockLift P label q) := by
  intro U V h
  apply Subgroup.comap_injective (f := blockMap q) (Function.Surjective.piMap hq)
  exact Subgroup.map_injective (f := (labelledPermHom label).comp (blockMap fun i => (P i).subtype))
    ((labelledPermHom_injective label).comp (blockSubtype_injective P)) h

theorem card_realizeBlockLift (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (U : Subgroup (∀ i, B i)) :
    Nat.card (realizeBlockLift P label q U) = Nat.card (U.comap (blockMap q)) :=
  Subgroup.card_map_of_injective ((labelledPermHom_injective label).comp (blockSubtype_injective P))

theorem mem_orbit_realizeBlockLift_iff (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) (U : Subgroup (∀ i, B i))
    (hfull : ∀ i, Function.Surjective (fun u : U => u.1 i))
    (htrans : ∀ i (a b : τ i), ∃ g : P i, g.1 a = b) (x y : Ω) :
    y ∈ MulAction.orbit (realizeBlockLift P label q U) x ↔ (label.symm x).1 = (label.symm y).1 := by
  unfold realizeBlockLift
  rw [← Subgroup.map_map]
  apply mem_orbit_labelledBlock_iff
  intro i a b
  obtain ⟨g, hg⟩ := htrans i a b
  obtain ⟨h, hh⟩ := full_projection_comap_piMap q hq U i (hfull i) g
  refine ⟨⟨_, h.1, h.2, rfl⟩, ?_⟩
  change (h.1 i).1 a = b
  change h.1 i = g at hh
  rw [hh, hg]

end Erdos1162
end M43

section M54
namespace Erdos1162

abbrev ProjectionWitness {ι : Type*} (d : ι → ℕ) :=
  Σ i, {f : Module.Dual (ZMod 2) (Fin (d i) → ZMod 2) // f ≠ 0}

private instance (k : ℕ) : Finite (Module.Dual (ZMod 2) (Fin k → ZMod 2)) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

instance {ι : Type*} [Finite ι] (d : ι → ℕ) : Finite (ProjectionWitness d) := by
  unfold ProjectionWitness
  infer_instance

theorem projectionWitness_card_le {ι : Type*} [Finite ι] (d : ι → ℕ) (hd : ∀ i, d i ≤ 4) :
    Nat.card (ProjectionWitness d) ≤ 16 * Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  unfold ProjectionWitness
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : ι, 16 := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ Nat.card (Module.Dual (ZMod 2) (Fin (d i) → ZMod 2)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = 2 ^ d i := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq]
          simp
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (hd i)
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

variable {ι V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {d : ι → ℕ}

def projectionFunctional (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (w : ProjectionWitness d) : Module.Dual (ZMod 2) V :=
  w.2.1.comp (p w.1)

theorem projectionFunctional_ne_zero (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hsurj : ∀ i, Function.Surjective (p i)) (w : ProjectionWitness d) :
    projectionFunctional p w ≠ 0 := by
  intro h
  apply w.2.2
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hsurj w.1 y
  exact LinearMap.congr_fun h x

theorem projection_failure_iff (p : ∀ i, V →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (S : Submodule (ZMod 2) V) :
    (∃ i, S.map (p i) ≠ ⊤) ↔ ∃ w : ProjectionWitness d,
      S ≤ LinearMap.ker (projectionFunctional p w) := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hi.lt_top inferInstance
    refine ⟨⟨i, f, hf⟩, LinearMap.le_ker_iff_map.mpr ?_⟩
    simpa [projectionFunctional, Submodule.map_comp] using hmap
  · rintro ⟨⟨i, f, hf⟩, h⟩
    refine ⟨i, fun hi => hf ?_⟩
    have hmap : (S.map (p i)).map f = ⊥ := by
      simpa [projectionFunctional, Submodule.map_comp] using LinearMap.le_ker_iff_map.mp h
    rw [hi] at hmap
    exact LinearMap.ker_eq_top.mp (top_le_iff.mp (LinearMap.le_ker_iff_map.mpr hmap))

end Erdos1162
end M54

section M62
open Equiv Equiv.Perm

namespace Erdos1162

def kleinBlock : Subgroup (Perm (Fin 4)) :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype

theorem normalizer_kleinBlock : Subgroup.normalizer (kleinBlock : Set (Perm (Fin 4))) = ⊤ := by
  let := alternatingGroup.characteristic_kleinFour (α := Fin 4) (by simp)
  exact Subgroup.normalizer_eq_top (H := (alternatingGroup.kleinFour (Fin 4)).map
    (alternatingGroup (Fin 4)).subtype)

theorem mem_kleinBlock_of_double_swap {x y z t : Fin 4} (h : [x, y, z, t].Nodup) :
    swap x y * swap z t ∈ kleinBlock := by
  let g := swap x y * swap z t
  have hc : g.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup h
  have hA : g ∈ alternatingGroup (Fin 4) := by
    simp [mem_alternatingGroup, sign_of_cycleType, hc, ← Units.val_inj]
  exact ⟨⟨g, hA⟩, Subgroup.subset_closure hc, rfl⟩

theorem kleinBlock_transitive (x y : Fin 4) : ∃ g : kleinBlock, g.val x = y := by
  have hzero (z : Fin 4) : ∃ g : kleinBlock, g.val 0 = z := by
    fin_cases z
    · exact ⟨1, rfl⟩
    · exact ⟨⟨swap 0 1 * swap 2 3, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
    · exact ⟨⟨swap 0 2 * swap 1 3, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
    · exact ⟨⟨swap 0 3 * swap 1 2, mem_kleinBlock_of_double_swap (by decide)⟩, by decide⟩
  obtain ⟨a, ha⟩ := hzero x
  obtain ⟨b, hb⟩ := hzero y
  refine ⟨b * a⁻¹, ?_⟩
  change b.val (a.val.symm x) = y
  rwa [← ha, a.val.symm_apply_apply]

noncomputable def kleinBlockBinaryEquiv :
    kleinBlock ≃* Multiplicative (Fin 2 → ZMod 2) := by
  let K := alternatingGroup.kleinFour (Fin 4)
  let A := alternatingGroup (Fin 4)
  letI : IsKleinFour K := alternatingGroup.kleinFour_isKleinFour (by simp)
  let e : K ≃* Multiplicative (ZMod 2 × ZMod 2) := Classical.choice IsKleinFour.nonempty_mulEquiv
  exact ((K.equivMapOfInjective A.subtype A.subtype_injective).symm.trans e).trans
    (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).symm.toAddEquiv)

theorem card_kleinBlock : Nat.card kleinBlock = 4 := by
  rw [Nat.card_congr kleinBlockBinaryEquiv.toEquiv]
  change Nat.card (Fin 2 → ZMod 2) = 4
  simp

theorem kleinBlock_regular (x : Fin 4) : Function.Bijective (fun g : kleinBlock => g.val x) := by
  classical
  let := Fintype.ofFinite kleinBlock
  apply (Fintype.bijective_iff_surjective_and_card _).2
  exact ⟨kleinBlock_transitive x, by rw [← Nat.card_eq_fintype_card, Fintype.card_fin, card_kleinBlock]⟩

noncomputable def kleinBlockQuotient : kleinBlock →* Multiplicative (Fin 2 → ZMod 2) :=
  kleinBlockBinaryEquiv.toMonoidHom

theorem kleinBlockQuotient_surjective : Function.Surjective kleinBlockQuotient :=
  kleinBlockBinaryEquiv.surjective

theorem card_ker_kleinBlockQuotient : Nat.card kleinBlockQuotient.ker = 1 := by
  rw [kleinBlockQuotient.ker_eq_bot_iff.mpr kleinBlockBinaryEquiv.injective]
  simp

end Erdos1162
end M62

section M63
open Equiv

namespace Erdos1162

abbrev symmetricBlock (n : ℕ) : Subgroup (Perm (Fin n)) := ⊤

theorem symmetricBlock_transitive (n : ℕ) (x y : Fin n) :
    ∃ g : symmetricBlock n, g.val x = y :=
  ⟨⟨swap x y, trivial⟩, swap_apply_left _ _⟩

theorem symmetricBlock_normalizer (n : ℕ) :
    Subgroup.normalizer (symmetricBlock n : Set (Perm (Fin n))) = ⊤ :=
  Subgroup.normalizer_eq_top _

def signBit : ℤˣ →* Multiplicative (Fin 1 → ZMod 2) where
  toFun u := Multiplicative.ofAdd (fun _ => if u = 1 then 0 else 1)
  map_one' := by rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private theorem signBit_surjective : Function.Surjective signBit := by
  intro v
  have hv : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hv (v.toAdd 0) with h | h
  · refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    exact h.symm
  · refine ⟨-1, ?_⟩
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i
    exact h.symm

def symmetricBlockSign (n : ℕ) : symmetricBlock n →* Multiplicative (Fin 1 → ZMod 2) :=
  signBit.comp (Equiv.Perm.sign.comp (symmetricBlock n).subtype)

theorem symmetricBlockSign_surjective (n : ℕ) [Nontrivial (Fin n)] :
    Function.Surjective (symmetricBlockSign n) := by
  have h : Function.Surjective (symmetricBlock n).subtype := fun g => ⟨⟨g, trivial⟩, rfl⟩
  exact signBit_surjective.comp ((Equiv.Perm.sign_surjective (Fin n)).comp h)

private theorem symmetricBlockSign_card (n : ℕ) [Nontrivial (Fin n)] :
    2 * Nat.card (symmetricBlockSign n).ker = n.factorial := by
  have h := (symmetricBlockSign n).ker.index_mul_card
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (symmetricBlockSign_surjective n),
    Subgroup.card_top] at h
  change Nat.card (Fin 1 → ZMod 2) * _ = Nat.card (⊤ : Subgroup (Perm (Fin n))) at h
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin, Nat.card_fun, Nat.card_fin] at h
  simpa using h

theorem cyclicBlockSign_card_ker : Nat.card (symmetricBlockSign 2).ker = 1 := by
  have h := symmetricBlockSign_card 2
  change 2 * _ = 2 at h
  omega

theorem threeBlockSign_card_ker : Nat.card (symmetricBlockSign 3).ker = 3 := by
  have h := symmetricBlockSign_card 3
  change 2 * _ = 6 at h
  omega

def fixedBlockQuotient : symmetricBlock 1 →* Multiplicative (Fin 0 → ZMod 2) := 1

theorem fixedBlockQuotient_surjective : Function.Surjective fixedBlockQuotient :=
  fun _ => ⟨1, Subsingleton.elim _ _⟩

theorem fixedBlockQuotient_card_ker : Nat.card fixedBlockQuotient.ker = 1 := by
  exact Nat.card_unique

end Erdos1162
end M63

section M72
open MulAction
open scoped Pointwise

namespace Erdos1162

variable (A : Type*) {Ω : Type*} [Group A] [MulAction A Ω]

abbrev blockSystem (B : Set Ω) : Set (Set Ω) :=
  orbit A B

def blockSystem.baseBlock (B : Set Ω) : blockSystem A B :=
  ⟨B, mem_orbit_self B⟩

open Classical in

noncomputable def blockContaining (B : Set Ω) (ω : Ω) : blockSystem A B :=
  if h : ∃ a : A, ω ∈ a • B then ⟨h.choose • B, mem_orbit B h.choose⟩
  else blockSystem.baseBlock A B

instance blockSystem.nonempty (B : Set Ω) : Nonempty (blockSystem A B) :=
  ⟨blockSystem.baseBlock A B⟩

instance blockSystem.finite [Finite A] (B : Set Ω) : Finite (blockSystem A B) :=
  Finite.Set.finite_range _

theorem isPretransitive_blockSystem (B : Set Ω) : IsPretransitive A (blockSystem A B) :=
  inferInstance

variable {A}

@[simp]
theorem blockSystem.coe_baseBlock (B : Set Ω) : (blockSystem.baseBlock A B : Set Ω) = B :=
  rfl

@[simp]
theorem blockSystem.stabilizer_baseBlock (B : Set Ω) :
    stabilizer A (blockSystem.baseBlock A B) = stabilizer A B := by
  ext a
  simp only [mem_stabilizer_iff, Subtype.ext_iff, orbit.coe_smul, blockSystem.coe_baseBlock]

variable {B : Set Ω}

theorem isBlock_of_mem_blockSystem (hB : IsBlock A B) {Δ : Set Ω} (hΔ : Δ ∈ blockSystem A B) :
    IsBlock A Δ := by
  obtain ⟨a, rfl⟩ := hΔ
  exact hB.translate a

theorem isBlockSystem_blockSystem [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty) :
    IsBlockSystem A (blockSystem A B) :=
  hB.isBlockSystem hne

theorem blockContaining_eq_of_mem (hB : IsBlock A B) {ω : Ω} {Δ : blockSystem A B}
    (hω : ω ∈ (Δ : Set Ω)) : blockContaining A B ω = Δ := by
  obtain ⟨_, a, rfl⟩ := Δ
  have h : ∃ a : A, ω ∈ a • B := ⟨a, hω⟩
  rw [blockContaining, dite_eq_left h]
  exact Subtype.ext (hB.smul_eq_smul_of_nonempty ⟨ω, h.choose_spec, hω⟩)

theorem mem_blockContaining [IsPretransitive A Ω] (hne : B.Nonempty) (ω : Ω) :
    ω ∈ (blockContaining A B ω : Set Ω) := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨a, rfl⟩ := exists_smul_eq A b ω
  have h : ∃ a' : A, a • b ∈ a' • B := ⟨a, Set.smul_mem_smul_set hb⟩
  rw [blockContaining, dite_eq_left h]
  exact h.choose_spec

theorem blockContaining_eq_iff [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty)
    {ω : Ω} {Δ : blockSystem A B} : blockContaining A B ω = Δ ↔ ω ∈ (Δ : Set Ω) :=
  ⟨fun h => h ▸ mem_blockContaining hne ω, blockContaining_eq_of_mem hB⟩

theorem blockContaining_smul [IsPretransitive A Ω] (hB : IsBlock A B) (hne : B.Nonempty) (a : A)
    (ω : Ω) : blockContaining A B (a • ω) = a • blockContaining A B ω :=
  blockContaining_eq_of_mem hB (by
    rw [orbit.coe_smul]
    exact Set.smul_mem_smul_set (mem_blockContaining hne ω))

theorem blockContaining_surjective (hB : IsBlock A B) (hne : B.Nonempty) :
    Function.Surjective (blockContaining A B) := by
  rintro ⟨_, a, rfl⟩
  obtain ⟨b, hb⟩ := hne
  exact ⟨a • b, blockContaining_eq_of_mem hB (Set.smul_mem_smul_set hb)⟩

theorem blockContaining_eq_baseBlock_iff [IsPretransitive A Ω] (hB : IsBlock A B)
    (hne : B.Nonempty) {ω : Ω} : blockContaining A B ω = blockSystem.baseBlock A B ↔ ω ∈ B :=
  blockContaining_eq_iff hB hne

theorem preimage_blockContaining_baseBlock [IsPretransitive A Ω] (hB : IsBlock A B)
    (hne : B.Nonempty) : blockContaining A B ⁻¹' {blockSystem.baseBlock A B} = B :=
  Set.ext fun _ => blockContaining_eq_baseBlock_iff hB hne

theorem isPretransitive_stabilizer_of_isBlock [IsPretransitive A Ω] (hB : IsBlock A B) :
    IsPretransitive (stabilizer A B) B where
  exists_smul_eq ω ω' := by
    have h : (ω' : Ω) ∈ orbit (stabilizer A B) (ω : Ω) := by
      rw [hB.orbit_stabilizer_eq ω.2]
      exact ω'.2
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩

@[simp]
theorem coe_block_stabilizerOrderIso_apply [IsPretransitive A Ω] (ω₀ : Ω)
    (B : {B : Set Ω // ω₀ ∈ B ∧ IsBlock A B}) :
    (block_stabilizerOrderIso A ω₀ B : Subgroup A) = stabilizer A (B : Set Ω) :=
  rfl

@[simp]
theorem coe_block_stabilizerOrderIso_symm_apply [IsPretransitive A Ω] (ω₀ : Ω)
    (H : Set.Ici (stabilizer A ω₀)) :
    ((block_stabilizerOrderIso A ω₀).symm H : Set Ω) = orbit (H : Subgroup A) ω₀ :=
  rfl

theorem card_block_eq_relIndex [IsPretransitive A Ω] (hB : IsBlock A B) {ω : Ω} (hω : ω ∈ B) :
    Nat.card B = (stabilizer A ω).relIndex (stabilizer A B) :=
  hB.ncard_block_eq_relIndex hω

theorem card_blockSystem (B : Set Ω) : Nat.card (blockSystem A B) = (stabilizer A B).index :=
  (index_stabilizer A B).symm

theorem card_orbit_eq_relIndex (H : Subgroup A) (ω : Ω) :
    Nat.card (orbit H ω) = (stabilizer A ω).relIndex H := by
  have key : (stabilizer A ω).subgroupOf H = stabilizer H ω := by
    ext
    rfl
  rw [Subgroup.relIndex, key, index_stabilizer, Nat.card_coe_set_eq]

end Erdos1162
end M72

section M73
namespace Erdos1162

open MulAction

variable (G Y : Type*) [Group G] [MulAction G Y]

def inducedGroup : Subgroup (Equiv.Perm Y) :=
  (toPermHom G Y).range

def toInducedGroup : G →* inducedGroup G Y :=
  (toPermHom G Y).rangeRestrict

variable {G Y}

@[simp]
theorem coe_toInducedGroup_apply (g : G) (y : Y) :
    (toInducedGroup G Y g : Equiv.Perm Y) y = g • y :=
  rfl

@[simp]
theorem toInducedGroup_smul (g : G) (y : Y) : toInducedGroup G Y g • y = g • y :=
  rfl

theorem toInducedGroup_surjective : Function.Surjective (toInducedGroup G Y) :=
  (toPermHom G Y).rangeRestrict_surjective

theorem faithfulSMul_inducedGroup : FaithfulSMul (inducedGroup G Y) Y :=
  inferInstance

instance isPretransitive_inducedGroup [IsPretransitive G Y] :
    IsPretransitive (inducedGroup G Y) Y where
  exists_smul_eq y z := by
    obtain ⟨g, rfl⟩ := exists_smul_eq G y z
    exact ⟨toInducedGroup G Y g, rfl⟩

theorem isPreprimitive_inducedGroup_iff :
    IsPreprimitive (inducedGroup G Y) Y ↔ IsPreprimitive G Y :=
  (isPreprimitive_congr (f := (⟨id, fun _ _ => rfl⟩ : Y →ₑ[toInducedGroup G Y] Y))
    toInducedGroup_surjective Function.bijective_id).symm

end Erdos1162
end M73

section M75
namespace Erdos1162

abbrev WreathProduct (B Q I : Type*) [Group B] [Group Q] [MulAction Q I] :=
  (I → B) ⋊[mulAutArrow] Q

namespace WreathProduct

variable {B Q I : Type*} [Group B] [Group Q] [MulAction Q I]

theorem ext {w v : WreathProduct B Q I} (hleft : ∀ j, w.left j = v.left j)
    (hright : w.right = v.right) : w = v :=
  SemidirectProduct.ext (funext hleft) hright

@[simp]
theorem one_left_apply (j : I) : (1 : WreathProduct B Q I).left j = 1 :=
  rfl

@[simp]
theorem mul_left_apply (w v : WreathProduct B Q I) (j : I) :
    (w * v).left j = w.left j * v.left (w.right⁻¹ • j) :=
  rfl

@[simp]
theorem inv_left_apply (w : WreathProduct B Q I) (j : I) :
    w⁻¹.left j = (w.left (w.right • j))⁻¹ := by
  show (w.left (w.right⁻¹⁻¹ • j))⁻¹ = _
  rw [inv_inv]

def blockProjection : WreathProduct B Q I →* Q :=
  SemidirectProduct.rightHom

@[simp]
theorem blockProjection_apply (w : WreathProduct B Q I) : blockProjection w = w.right :=
  rfl

theorem blockProjection_comp_inr :
    (blockProjection : WreathProduct B Q I →* Q).comp SemidirectProduct.inr = MonoidHom.id Q :=
  SemidirectProduct.rightHom_comp_inr

variable (B Q I) in

def baseGroup : Subgroup (WreathProduct B Q I) :=
  MonoidHom.range (SemidirectProduct.inl : (I → B) →* WreathProduct B Q I)

theorem ker_blockProjection :
    (blockProjection : WreathProduct B Q I →* Q).ker = baseGroup B Q I :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

theorem mem_baseGroup {w : WreathProduct B Q I} : w ∈ baseGroup B Q I ↔ w.right = 1 := by
  rw [← ker_blockProjection]
  exact MonoidHom.mem_ker

instance finite [Finite B] [Finite Q] [Finite I] : Finite (WreathProduct B Q I) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

theorem card [Finite I] :
    Nat.card (WreathProduct B Q I) = Nat.card B ^ Nat.card I * Nat.card Q := by
  rw [SemidirectProduct.card, Nat.card_fun]

theorem conj_eq_inl (w : WreathProduct B Q I) {x : WreathProduct B Q I} (hx : x.right = 1) :
    w * x * w⁻¹ =
      SemidirectProduct.inl fun j => w.left j * x.left (w.right⁻¹ • j) * (w.left j)⁻¹ := by
  refine ext (fun j => ?_) ?_
  · simp only [mul_left_apply, inv_left_apply, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, hx, mul_one, smul_inv_smul]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl, hx, mul_one, mul_inv_cancel]

theorem conj_left_smul (w : WreathProduct B Q I) {x : WreathProduct B Q I} (hx : x.right = 1)
    (i : I) :
    (w * x * w⁻¹).left (w.right • i) =
      w.left (w.right • i) * x.left i * (w.left (w.right • i))⁻¹ := by
  simp only [conj_eq_inl w hx, SemidirectProduct.left_inl, inv_smul_smul]

theorem conj_left_of_smul_eq (w : WreathProduct B Q I) {x : WreathProduct B Q I}
    (hx : x.right = 1) {i : I} (hi : w.right • i = i) :
    (w * x * w⁻¹).left i = w.left i * x.left i * (w.left i)⁻¹ := by
  simpa only [hi] using conj_left_smul w hx i

end WreathProduct

end Erdos1162
end M75

section M80
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

theorem exists_smul_derangement {G I : Type*} [Group G] [Finite G] [Finite I]
    [MulAction G I] [IsPretransitive G I] (hI : 2 ≤ Nat.card I) :
    ∃ g : G, ∀ i : I, g • i ≠ i := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype I := Fintype.ofFinite I
  let : Nonempty I := Finite.card_pos_iff.mp (by omega : 0 < Nat.card I)
  let O := orbitRel.Quotient G I
  let : Unique O := ((pretransitive_iff_unique_quotient_of_nonempty G I).mp inferInstance).some
  let F (g : G) := fixedBy I g
  let : ∀ g : G, Fintype (F g) := fun _ => Fintype.ofFinite _
  by_contra! h
  have hn (g : G) : 1 ≤ Fintype.card (F g) :=
    Fintype.card_pos_iff.mpr (let ⟨i,hi⟩ := h g; ⟨⟨i,hi⟩⟩)
  let e : F 1 ≃ I := {
    toFun := Subtype.val
    invFun i := ⟨i,one_smul G i⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have h1 : 1 < Fintype.card (F 1) := by
    rw [Fintype.card_congr e,Fintype.card_eq_nat_card]
    omega
  have hs := Finset.sum_lt_sum (s := Finset.univ) (f := fun _ : G => 1)
    (g := fun g => Fintype.card (F g)) (fun g _ => hn g) ⟨1,Finset.mem_univ _,h1⟩
  have hb := sum_card_fixedBy_eq_card_orbits_mul_card_group G I
  change (∑ g : G, Fintype.card (F g)) = Fintype.card O * Fintype.card G at hb
  rw [hb, Fintype.card_unique,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hs
  exact (lt_irrefl _ hs).elim

theorem derangement_cycle_cover {I : Type*} [Fintype I]
    (σ : Perm I) (hσ : ∀ i, σ i ≠ i) :
    ∃ seeds : Fin (Nat.card I/2) → I, ∀ i, ∃ j : Fin (Nat.card I/2), ∃ n : ℕ, (σ^n) (seeds j) = i := by
  classical
  let C := σ.cycleFactorsFinset
  have hC : Fintype.card C ≤ Nat.card I/2 := by
    have h := Multiset.card_nsmul_le_sum (s := σ.cycleType) (a := 2)
      (fun _ hn => Perm.two_le_of_mem_cycleType hn)
    rw [nsmul_eq_mul] at h
    have hh := σ.sum_cycleType_le
    have hc : σ.cycleType.card = Fintype.card C := by
      rw [Perm.cycleType_def,Multiset.card_map,Fintype.card_coe]
      rfl
    rw [hc] at h
    change Fintype.card C * 2 ≤ σ.cycleType.sum at h

    rw [Fintype.card_eq_nat_card] at hh
    omega
  have seed_exists (c : C) : ∃ i, i ∈ (c.val : Perm I).support :=
    (Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  let seed (c : C) : I := (seed_exists c).choose
  have hcover (i : I) : ∃ c : C, ∃ n : ℕ, (σ^n) (seed c) = i := by
    let c : C := ⟨σ.cycleOf i,Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (hσ i))⟩
    have hmem := (seed_exists c).choose_spec
    change seed c ∈ (σ.cycleOf i).support at hmem
    have hsame : σ.SameCycle i (seed c) := (Perm.mem_support_cycleOf_iff.mp hmem).1
    obtain ⟨n,_,_,hn⟩ := hsame.symm.exists_pow_eq σ
    exact ⟨c,n,hn⟩
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun j => False.elim (Nat.not_lt_zero j.val (by simpa [Nat.card_of_isEmpty] using j.isLt)),fun i => isEmptyElim i⟩
  | inr h =>
    let e := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hC)
    let seeds := Function.extend e seed (fun _ => Classical.choice h)
    refine ⟨seeds,fun i => ?_⟩
    obtain ⟨c,n,hn⟩ := hcover i
    exact ⟨e c,n,by simpa only [seeds,e.injective.extend_apply] using hn⟩

theorem exists_cycle_cover_of_pretransitive {Q I : Type*} [Group Q] [Finite Q] [Finite I]
    [MulAction Q I] [IsPretransitive Q I] (hI : 2 ≤ Nat.card I) :
    ∃ q : Q, ∃ r : ℕ, r ≤ Nat.card I / 2 ∧ ∃ seeds : Fin r → I,
      ∀ i : I, ∃ j : Fin r, ∃ n : ℕ, q^n • seeds j = i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨q,hq⟩ := exists_smul_derangement (G := Q) hI
  let σ := MulAction.toPermHom Q I q
  obtain ⟨seeds,hcover⟩ := derangement_cycle_cover σ hq
  refine ⟨q,Nat.card I/2,le_rfl,seeds,fun i => ?_⟩
  obtain ⟨j,n,hn⟩ := hcover i
  refine ⟨j,n,?_⟩
  change (MulAction.toPermHom Q I (q^n)) (seeds j) = i
  rw [map_pow]
  exact hn

end Erdos1162
end M80

section M81
namespace Erdos1162

private theorem prime_le_two_power_slope {p : ℕ} (hp : 2 ≤ p) : p^9 ≤ 2^(5*p) := by
  have hsquare (q : ℕ) (hq : 4 ≤ q) : q^2 ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      calc
        _ ≤ 2*q^2 := by nlinarith
        _ ≤ 2*2^q := Nat.mul_le_mul_left 2 ih
        _ = _ := (pow_succ' 2 q).symm
  by_cases h4 : 4 ≤ p
  · calc
      _ = (p^2)^4*p := by rw [← pow_mul]; ring
      _ ≤ (2^p)^4*2^p := Nat.mul_le_mul (Nat.pow_le_pow_left (hsquare p h4) 4) p.lt_two_pow_self.le
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  · interval_cases p <;> decide

theorem prime_character_logb_slope_le {p : ℕ} (hp : 2 ≤ p) : Real.logb 2 p/p ≤ 5/9 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow : (p:ℝ)^9 ≤ (2:ℝ)^(5*p:ℕ) := by exact_mod_cast prime_le_two_power_slope hp
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (p:ℝ)^9) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  apply (div_le_iff₀ hpos).mpr
  push_cast at h
  linarith

theorem prime_character_power_le_of_logb_slope (p b t : ℕ) (hp : 1 ≤ p)
    (a : ℝ) (ha : 0 ≤ a) (hslope : Real.logb 2 p/p ≤ a) :
    (p:ℝ)^((b/p)*t:ℕ) ≤ (2:ℝ)^((a*t)*b) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hmul : (p:ℝ)*((b/p:ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.mul_div_le b p)
  calc
    _ = ((2:ℝ)^(Real.logb 2 p))^((b/p)*t:ℕ) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hpR]
    _ = (2:ℝ)^(Real.logb 2 p * ((b/p*t:ℕ):ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := (div_le_iff₀ hpR).mp hslope
      push_cast
      calc
        _ = (Real.logb 2 p * ((b/p:ℕ):ℝ))*t := by ring
        _ ≤ ((a*p)*((b/p:ℕ):ℝ))*t := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = (a*((p:ℝ)*((b/p:ℕ):ℝ)))*t := by ring
        _ ≤ (a*b)*t := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmul ha) (Nat.cast_nonneg _)
        _ = _ := by ring

theorem large_odd_affine_degree_dimension_budget {r p d : ℕ} (hr : 32 ≤ r) (hodd : Odd r)
    (hp : p.Prime) (hd : r = p^d) : 9*d+9 ≤ r := by
  have hdpos : 0 < d := by
    by_contra hn
    rw [show d=0 by omega,pow_zero] at hd
    omega
  have hp2 : p ≠ 2 := by
    intro he
    apply Nat.not_even_iff_odd.mpr hodd
    rw [hd,he]
    exact even_two.pow_of_ne_zero hdpos.ne'
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h4 : 4 ≤ d
  · have hbound (k : ℕ) (hk : 4 ≤ k) : 9*k+9 ≤ 3^k := by
      induction k,hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ']
        exact (show 9*(k+1)+9 ≤ 3*(9*k+9) by omega).trans (Nat.mul_le_mul_left 3 ih)
    exact (hbound d h4).trans (hd ▸ Nat.pow_le_pow_left hp3 d)
  · by_cases h3 : d = 3
    · subst d
      have hne : p ≠ 3 := by intro he; norm_num [he] at hd; omega
      have hp4 : 4 ≤ p := by omega
      calc
        _ ≤ 4^3 := by decide
        _ ≤ p^3 := Nat.pow_le_pow_left hp4 _
        _ = r := hd.symm
    · omega

theorem large_odd_affine_block_margin {w r s d : ℕ} (hr : 9*d+9 ≤ r)
    (hodd : Odd r) (hs : 2 ≤ s) (hw : r*s = w) :
    (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4 - (((5/9:ℝ)*d+1/2)*s) -
      ((((r-1)/2)*s:ℕ):ℝ)/8 := by
  have hr' : (9:ℝ)*d+9 ≤ r := by exact_mod_cast hr
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hw' : (r:ℝ)*s = w := by exact_mod_cast hw
  have hv : 2*((r-1)/2) = r-1 := by obtain ⟨m,hm⟩ := hodd; omega
  have hv' : (2:ℝ)*(((r-1)/2:ℕ):ℝ) = (r:ℝ)-1 := by
    have h : (2:ℝ)*(((r-1)/2:ℕ):ℝ) = ((r-1:ℕ):ℝ) := by exact_mod_cast hv
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at h
  have hb : (w:ℝ) ≤ 2*((w/2:ℕ):ℝ)+1 := by exact_mod_cast (show w ≤ 2*(w/2)+1 by omega)
  push_cast
  nlinarith only [hs',hw',hb,mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg s),
    congrArg (fun x : ℝ => x*s) hv',mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (Nat.cast_nonneg s)]

end Erdos1162
end M81

section M83
namespace Erdos1162

theorem isNilpotent_of_ker_le_frattini {E L : Type*} [Group E] [Finite E] [Group L]
    [Group.IsNilpotent L] (g : E →* L) (hg : Function.Surjective g)
    (hker : g.ker ≤ frattini E) : Group.IsNilpotent E := by
  have : Finite L := Finite.of_surjective g hg
  refine (Group.isNilpotent_of_finite_tfae (G := E)).out 3 1 rfl rfl |>.mp fun M hM => ?_
  have hkM : g.ker ≤ M := hker.trans (frattini_le_coatom hM)
  have hcoatom : IsCoatom (M.map g) := by
    refine ⟨fun h => hM.1 ?_, fun X hX => ?_⟩
    · rw [← Subgroup.comap_map_eq_self hkM, h, Subgroup.comap_top]
    · have hle : M ≤ X.comap g := Subgroup.map_le_iff_le_comap.mp hX.le
      have hne : M ≠ X.comap g := by
        intro h
        apply hX.ne
        rw [h, Subgroup.map_comap_eq_self_of_surjective hg]
      rw [← Subgroup.map_comap_eq_self_of_surjective hg X, hM.2 _ (lt_of_le_of_ne hle hne),
        Subgroup.map_top_of_surjective g hg]
  have hnormal : (M.map g).Normal :=
    (Group.isNilpotent_of_finite_tfae (G := L)).out 1 3 rfl rfl |>.mp inferInstance _ hcoatom
  rw [← Subgroup.comap_map_eq_self hkM]
  exact hnormal.comap g

theorem exists_nilpotent_lift {G Q : Type*} [Group G] [Group Q] [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (S : Subgroup Q) [Group.IsNilpotent S] :
    ∃ T : Subgroup G, Group.IsNilpotent T ∧ T.map π = S := by

  suffices h : ∀ U : Subgroup G, U.map π = S → ∃ T ≤ U, Group.IsNilpotent T ∧ T.map π = S by
    obtain ⟨T, -, hT⟩ := h (S.comap π) (Subgroup.map_comap_eq_self_of_surjective hπ S)
    exact ⟨T, hT⟩
  intro U
  refine WellFoundedLT.induction
    (motive := fun U : Subgroup G => U.map π = S → ∃ T ≤ U, Group.IsNilpotent T ∧ T.map π = S)
    U fun U ih hU => ?_
  by_cases hmin : ∃ U' < U, U'.map π = S
  · obtain ⟨U', hlt, hU'⟩ := hmin
    obtain ⟨T, hTU', hT⟩ := ih U' hlt hU'
    exact ⟨T, hTU'.trans hlt.le, hT⟩
  refine ⟨U, le_rfl, ?_, hU⟩
  have hmem (u : U) : π u ∈ S := by
    rw [← hU]
    exact Subgroup.mem_map_of_mem π u.2
  let ψ : U →* S := (π.comp U.subtype).codRestrict S hmem
  have hψ : Function.Surjective ψ := by
    intro s
    have hs : (s : Q) ∈ U.map π := by
      rw [hU]
      exact s.2
    obtain ⟨g, hg, hgs⟩ := hs
    exact ⟨⟨g, hg⟩, Subtype.ext hgs⟩

  refine isNilpotent_of_ker_le_frattini ψ hψ (le_iInf₂ fun M hM => ?_)
  have hM : IsCoatom M := hM
  by_contra hkM
  have hsup : M ⊔ ψ.ker = ⊤ := hM.2 _ (left_lt_sup.mpr hkM)
  apply hmin
  refine ⟨M.map U.subtype, lt_of_le_of_ne (Subgroup.map_subtype_le M) fun h => hM.1 ?_, ?_⟩
  · refine eq_top_iff.mpr fun u _ => ?_
    have hu : (u : G) ∈ M.map U.subtype := by
      rw [h]
      exact u.2
    obtain ⟨m, hm, hmu⟩ := hu
    have hmu' : m = u := Subtype.ext hmu
    exact hmu' ▸ hm
  · refine le_antisymm ((Subgroup.map_mono (Subgroup.map_subtype_le M)).trans_eq hU)
      fun s hs => ?_
    obtain ⟨u, hus⟩ := hψ ⟨s, hs⟩
    have hu : u ∈ M ⊔ ψ.ker := by
      rw [hsup]
      exact Subgroup.mem_top u
    obtain ⟨m, hm, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    have hs' := congrArg Subtype.val hus
    rw [map_mul, (MonoidHom.mem_ker).mp hk, mul_one] at hs'
    exact ⟨U.subtype m, ⟨m, hm, rfl⟩, hs'⟩

end Erdos1162
end M83

section M84
open Equiv MulAction

namespace Erdos1162

variable {X : Type*}

theorem mem_orbit_zpowers_iff {c : Perm X} {x y : X} :
    y ∈ orbit (Subgroup.zpowers c) x ↔ ∃ n : ℤ, (c ^ n) x = y := by
  rw [mem_orbit_iff, Subgroup.exists_zpowers]
  rfl

structure CyclicBlockCoordinates (U : Subgroup (Perm X)) (p : ℕ) (I : Type*) where

  coordinateEquiv : I × ZMod p ≃ X

  exists_apply_coordinateEquiv : ∀ u ∈ U, ∃ σ : I → I, ∃ d : I → ZMod p,
    ∀ i a, u (coordinateEquiv (i, a)) = coordinateEquiv (σ i, a + d i)

namespace CyclicBlockCoordinates

variable {U : Subgroup (Perm X)} {p : ℕ} {I : Type*} (C : CyclicBlockCoordinates U p I)

def cyclicSymmetry : Perm X :=
  (C.coordinateEquiv.symm.trans ((Equiv.refl I).prodCongr (Equiv.addRight 1))).trans
    C.coordinateEquiv

def basePoint (i : I) : X :=
  C.coordinateEquiv (i, 0)

theorem coordinateEquiv_mk_zero (i : I) : C.coordinateEquiv (i, 0) = C.basePoint i :=
  rfl

theorem coordinateEquiv_symm_basePoint (i : I) : C.coordinateEquiv.symm (C.basePoint i) = (i, 0) :=
  C.coordinateEquiv.symm_apply_apply (i, 0)

theorem cyclicSymmetry_coordinateEquiv (i : I) (a : ZMod p) :
    C.cyclicSymmetry (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + 1) := by
  simp [cyclicSymmetry]

theorem zpow_cyclicSymmetry_coordinateEquiv (n : ℤ) (i : I) (a : ZMod p) :
    (C.cyclicSymmetry ^ n) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Perm.mul_apply, cyclicSymmetry_coordinateEquiv, ih]
    congr 2
    push_cast
    ring
  | pred n ih =>
    have h : C.cyclicSymmetry⁻¹ (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a - 1) := by
      rw [Perm.inv_eq_iff_eq, cyclicSymmetry_coordinateEquiv, sub_add_cancel]
    rw [zpow_sub_one, Perm.mul_apply, h, ih]
    congr 2
    push_cast
    ring

theorem coordinateEquiv_intCast (i : I) (n : ℤ) :
    C.coordinateEquiv (i, (n : ZMod p)) = (C.cyclicSymmetry ^ n) (C.basePoint i) := by
  rw [basePoint, zpow_cyclicSymmetry_coordinateEquiv, zero_add]

private theorem symm_apply_coordinateEquiv_eq (u : U) (i : I) (a : ZMod p) :
    C.coordinateEquiv.symm ((u : Perm X) (C.coordinateEquiv (i, a))) =
      ((C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1,
        a + (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).2) := by
  obtain ⟨σ, d, h⟩ := C.exists_apply_coordinateEquiv u u.2
  simp only [basePoint, h, zero_add, Equiv.symm_apply_apply]

private theorem symm_apply_mul_basePoint (u v : U) (i : I) :
    C.coordinateEquiv.symm (((u * v : U) : Perm X) (C.basePoint i)) =
      ((C.coordinateEquiv.symm ((u : Perm X)
          (C.basePoint (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1))).1,
        (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).2 +
          (C.coordinateEquiv.symm ((u : Perm X)
            (C.basePoint (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1))).2) := by
  rw [← C.symm_apply_coordinateEquiv_eq u
      (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).1
      (C.coordinateEquiv.symm ((v : Perm X) (C.basePoint i))).2,
    Prod.mk.eta, Equiv.apply_symm_apply, Subgroup.coe_mul, Perm.mul_apply]

def blockPerm : U →* Perm I where
  toFun u :=
    { toFun := fun i => (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1
      invFun := fun i => (C.coordinateEquiv.symm (((u⁻¹ : U) : Perm X) (C.basePoint i))).1
      left_inv := fun i => by
        have h := congrArg Prod.fst (C.symm_apply_mul_basePoint u⁻¹ u i)
        rw [inv_mul_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint] at h
        exact h.symm
      right_inv := fun i => by
        have h := congrArg Prod.fst (C.symm_apply_mul_basePoint u u⁻¹ i)
        rw [mul_inv_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint] at h
        exact h.symm }
  map_one' := Equiv.ext fun i => by
    show (C.coordinateEquiv.symm (((1 : U) : Perm X) (C.basePoint i))).1 = i
    rw [Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint]
  map_mul' u v := Equiv.ext fun i => by
    exact (congrArg Prod.fst (C.symm_apply_mul_basePoint u v i) :)

def displacement (u : U) (i : I) : ZMod p :=
  (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).2

theorem blockPerm_apply (u : U) (i : I) :
    C.blockPerm u i = (C.coordinateEquiv.symm ((u : Perm X) (C.basePoint i))).1 :=
  rfl

theorem apply_coordinateEquiv (u : U) (i : I) (a : ZMod p) :
    (u : Perm X) (C.coordinateEquiv (i, a)) =
      C.coordinateEquiv (C.blockPerm u i, a + C.displacement u i) :=
  C.coordinateEquiv.symm_apply_eq.mp (C.symm_apply_coordinateEquiv_eq u i a)

theorem apply_basePoint (u : U) (i : I) :
    (u : Perm X) (C.basePoint i) = C.coordinateEquiv (C.blockPerm u i, C.displacement u i) := by
  rw [basePoint, apply_coordinateEquiv, zero_add]

theorem apply_zpow_cyclicSymmetry_basePoint (u : U) (i : I) (n : ℤ) :
    (u : Perm X) ((C.cyclicSymmetry ^ n) (C.basePoint i)) =
      (C.cyclicSymmetry ^ (n + ((C.displacement u i).cast : ℤ)))
        (C.basePoint (C.blockPerm u i)) := by
  rw [← C.coordinateEquiv_intCast i n, apply_coordinateEquiv,
    ← C.coordinateEquiv_intCast (C.blockPerm u i), Int.cast_add, ZMod.intCast_zmod_cast]

theorem apply_coordinateEquiv_eq_iff {u : U} {i j : I} {a b : ZMod p} :
    (u : Perm X) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (j, b) ↔
      C.blockPerm u i = j ∧ a + C.displacement u i = b := by
  rw [apply_coordinateEquiv, C.coordinateEquiv.injective.eq_iff, Prod.mk.injEq]

theorem coordinateEquiv_symm_apply (u : U) (x : X) :
    C.coordinateEquiv.symm ((u : Perm X) x) =
      (C.blockPerm u (C.coordinateEquiv.symm x).1,
        (C.coordinateEquiv.symm x).2 + C.displacement u (C.coordinateEquiv.symm x).1) := by
  rw [Equiv.symm_apply_eq, ← apply_coordinateEquiv, Prod.mk.eta, Equiv.apply_symm_apply]

theorem cyclicSymmetry_mem_centralizer :
    C.cyclicSymmetry ∈ Subgroup.centralizer (U : Set (Perm X)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  have h : ∀ i a, u (C.coordinateEquiv (i, a)) =
      C.coordinateEquiv (C.blockPerm ⟨u, hu⟩ i, a + C.displacement ⟨u, hu⟩ i) :=
    C.apply_coordinateEquiv ⟨u, hu⟩
  rw [Perm.mul_apply, Perm.mul_apply, cyclicSymmetry_coordinateEquiv, h, h,
    cyclicSymmetry_coordinateEquiv, add_right_comm]

theorem cyclicSymmetry_pow_eq_one : C.cyclicSymmetry ^ p = 1 := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [← zpow_natCast, zpow_cyclicSymmetry_coordinateEquiv, Int.cast_natCast, ZMod.natCast_self, add_zero, Perm.one_apply]

theorem zpow_cyclicSymmetry_apply_ne {n : ℤ} (hn : (n : ZMod p) ≠ 0) (x : X) :
    (C.cyclicSymmetry ^ n) x ≠ x := by
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [zpow_cyclicSymmetry_coordinateEquiv, Ne, C.coordinateEquiv.injective.eq_iff, Prod.mk.injEq]
  simpa using hn

def block (i : I) : Set X :=
  orbit (Subgroup.zpowers C.cyclicSymmetry) (C.basePoint i)

theorem mem_block_iff {x : X} {i : I} : x ∈ C.block i ↔ (C.coordinateEquiv.symm x).1 = i := by
  rw [block, mem_orbit_zpowers_iff]
  constructor
  · rintro ⟨n, rfl⟩
    rw [← coordinateEquiv_intCast, Equiv.symm_apply_apply]
  · rintro rfl
    refine ⟨(C.coordinateEquiv.symm x).2.cast, ?_⟩
    rw [← coordinateEquiv_intCast, ZMod.intCast_zmod_cast, Prod.mk.eta, Equiv.apply_symm_apply]

theorem coordinateEquiv_mem_block (i : I) (a : ZMod p) : C.coordinateEquiv (i, a) ∈ C.block i := by
  rw [mem_block_iff, Equiv.symm_apply_apply]

theorem block_injective : Function.Injective C.block := by
  intro i j h
  have hi := C.coordinateEquiv_mem_block i 0
  rwa [h, mem_block_iff, Equiv.symm_apply_apply] at hi

theorem bijective_mk_basePoint :
    Function.Bijective fun i =>
      (Quotient.mk'' (C.basePoint i) :
        orbitRel.Quotient (Subgroup.zpowers C.cyclicSymmetry) X) := by
  constructor
  · intro i j h
    have h' : C.basePoint i ∈ C.block j := Quotient.eq''.mp h
    rwa [mem_block_iff, coordinateEquiv_symm_basePoint] at h'
  · intro q
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    exact ⟨(C.coordinateEquiv.symm x).1,
      Quotient.eq''.mpr (mem_orbit_symm.mp ((C.mem_block_iff).mpr rfl))⟩

theorem image_block (u : U) (i : I) : (u : Perm X) '' C.block i = C.block (C.blockPerm u i) := by
  ext y
  rw [Set.mem_image, mem_block_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_block_iff] at hx
    rw [coordinateEquiv_symm_apply, hx]
  · intro hy
    refine ⟨(u : Perm X).symm y, ?_, Equiv.apply_symm_apply _ _⟩
    rw [mem_block_iff]
    apply (C.blockPerm u).injective
    have h := congrArg Prod.fst (C.coordinateEquiv_symm_apply u ((u : Perm X).symm y))
    rw [Equiv.apply_symm_apply] at h
    rw [← hy, h]

include C in

theorem card_eq : Nat.card X = p * Nat.card I := by
  rw [← Nat.card_congr C.coordinateEquiv, Nat.card_prod, Nat.card_zmod, mul_comm]

include C in

theorem finite_index [Finite X] : Finite I :=
  have : Finite (I × ZMod p) := Finite.of_equiv X C.coordinateEquiv.symm
  Finite.of_injective (fun i => (i, (0 : ZMod p))) fun _ _ h => (Prod.mk.inj h).1

include C in

theorem isEmpty_index_of_modulus_eq_zero [Finite X] (hp : p = 0) : IsEmpty I := by
  subst hp
  by_contra h
  rw [not_isEmpty_iff] at h
  exact (Finite.of_equiv X C.coordinateEquiv.symm).false

include C in

theorem isEmpty_of_modulus_eq_zero [Finite X] (hp : p = 0) : IsEmpty X :=
  have := C.isEmpty_index_of_modulus_eq_zero hp
  C.coordinateEquiv.symm.isEmpty

theorem displacement_mul (u v : U) (i : I) :
    C.displacement (u * v) i = C.displacement v i + C.displacement u (C.blockPerm v i) := by
  exact congrArg Prod.snd (C.symm_apply_mul_basePoint u v i)

theorem displacement_one : C.displacement 1 = 0 := by
  funext i
  show (C.coordinateEquiv.symm (((1 : U) : Perm X) (C.basePoint i))).2 = 0
  rw [Subgroup.coe_one, Perm.one_apply, coordinateEquiv_symm_basePoint]

theorem displacement_inv (u : U) (i : I) :
    C.displacement u⁻¹ i = -C.displacement u ((C.blockPerm u)⁻¹ i) := by

  have h : (u : Perm X) (C.coordinateEquiv ((C.blockPerm u)⁻¹ i, C.displacement u⁻¹ i)) =
      C.coordinateEquiv (i, 0) := by
    rw [← map_inv C.blockPerm u, ← C.apply_basePoint u⁻¹ i, ← Perm.mul_apply, ← Subgroup.coe_mul,
      mul_inv_cancel, Subgroup.coe_one, Perm.one_apply, coordinateEquiv_mk_zero]
  exact eq_neg_of_add_eq_zero_left (C.apply_coordinateEquiv_eq_iff.mp h).2

abbrev blockKernel : Subgroup U :=
  C.blockPerm.ker

theorem mem_blockKernel {u : U} : u ∈ C.blockKernel ↔ ∀ i, C.blockPerm u i = i := by
  rw [MonoidHom.mem_ker, Perm.ext_iff]
  rfl

theorem mem_blockKernel_iff_image_block {u : U} :
    u ∈ C.blockKernel ↔ ∀ i, (u : Perm X) '' C.block i = C.block i := by
  simp only [mem_blockKernel, image_block, C.block_injective.eq_iff]

theorem apply_coordinateEquiv_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) (i : I)
    (a : ZMod p) :
    (k : Perm X) (C.coordinateEquiv (i, a)) = C.coordinateEquiv (i, a + C.displacement k i) := by
  rw [apply_coordinateEquiv, C.mem_blockKernel.mp hk]

theorem displacement_mul_of_mem_blockKernel (u : U) {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement (u * k) = C.displacement u + C.displacement k := by
  funext i
  rw [displacement_mul, C.mem_blockKernel.mp hk, Pi.add_apply, add_comm]

theorem displacement_inv_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement k⁻¹ = -C.displacement k := by
  funext i
  rw [displacement_inv, MonoidHom.mem_ker.mp hk, inv_one, Perm.one_apply, Pi.neg_apply]

def displacementVector : C.blockKernel →* Multiplicative (I → ZMod p) where
  toFun k := Multiplicative.ofAdd (C.displacement k)
  map_one' := by
    simp only [Subgroup.coe_one, displacement_one, ofAdd_zero]
  map_mul' k l := by
    simp only [Subgroup.coe_mul, C.displacement_mul_of_mem_blockKernel _ l.2, ofAdd_add]

theorem displacementVector_apply (k : C.blockKernel) :
    C.displacementVector k = Multiplicative.ofAdd (C.displacement k) :=
  rfl

theorem displacementVector_injective : Function.Injective C.displacementVector := by
  intro k l h
  rw [displacementVector_apply, displacementVector_apply] at h
  have h' : C.displacement k = C.displacement l := Multiplicative.ofAdd.injective h
  apply Subtype.ext
  apply Subtype.ext
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := C.coordinateEquiv.surjective x
  rw [C.apply_coordinateEquiv_of_mem_blockKernel k.2,
    C.apply_coordinateEquiv_of_mem_blockKernel l.2, h']

instance blockKernel_isMulCommutative : IsMulCommutative C.blockKernel :=
  ⟨⟨fun k l => C.displacementVector_injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

theorem pow_eq_one_of_mem_blockKernel {k : U} (hk : k ∈ C.blockKernel) : k ^ p = 1 := by
  have h : (⟨k, hk⟩ : C.blockKernel) ^ p = 1 := by
    apply C.displacementVector_injective
    rw [map_pow, map_one, displacementVector_apply, ← ofAdd_nsmul, ← ofAdd_zero]
    congr 1
    funext i
    simp
  simpa using congrArg Subtype.val h

theorem card_blockKernel_le [NeZero p] [Finite I] : Nat.card C.blockKernel ≤ p ^ Nat.card I := by
  have h := Nat.card_le_card_of_injective _ C.displacementVector_injective
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod] at h

def displacementSubmodule (H : Subgroup U) (hH : H ≤ C.blockKernel) :
    Submodule (ZMod p) (I → ZMod p) :=
  AddSubgroup.toZModSubmodule p
    { carrier := C.displacement '' H
      toAddSubmonoid.add_mem' := by
        rintro _ _ ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
        exact ⟨k * l, H.mul_mem hk hl, C.displacement_mul_of_mem_blockKernel k (hH hl)⟩
      zero_mem' := ⟨1, H.one_mem, C.displacement_one⟩
      neg_mem' := by
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨k⁻¹, H.inv_mem hk, C.displacement_inv_of_mem_blockKernel (hH hk)⟩ }

theorem coe_displacementSubmodule (H : Subgroup U) (hH : H ≤ C.blockKernel) :
    (C.displacementSubmodule H hH : Set (I → ZMod p)) = C.displacement '' H :=
  rfl

theorem mem_displacementSubmodule {H : Subgroup U} {hH : H ≤ C.blockKernel} {v : I → ZMod p} :
    v ∈ C.displacementSubmodule H hH ↔ ∃ k ∈ H, C.displacement k = v :=
  Iff.rfl

theorem displacement_conj (u : U) {k : U} (hk : k ∈ C.blockKernel) (i : I) :
    C.displacement (u * k * u⁻¹) i = C.displacement k ((C.blockPerm u)⁻¹ i) := by
  rw [displacement_mul, C.displacement_mul_of_mem_blockKernel _ hk, Pi.add_apply,
    displacement_inv, map_inv C.blockPerm u, neg_add_cancel_left]

theorem displacement_conj_eq_comp (u : U) {k : U} (hk : k ∈ C.blockKernel) :
    C.displacement (u * k * u⁻¹) = C.displacement k ∘ ⇑(C.blockPerm u)⁻¹ :=
  funext (C.displacement_conj u hk)

theorem comp_inv_mem_displacementSubmodule {H : Subgroup U} (hH : H ≤ C.blockKernel) [H.Normal]
    {σ : Perm I} (hσ : σ ∈ C.blockPerm.range) {v : I → ZMod p}
    (hv : v ∈ C.displacementSubmodule H hH) : v ∘ ⇑σ⁻¹ ∈ C.displacementSubmodule H hH := by
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
  obtain ⟨k, hk, rfl⟩ := C.mem_displacementSubmodule.mp hv
  exact C.mem_displacementSubmodule.mpr
    ⟨u * k * u⁻¹, ‹H.Normal›.conj_mem k hk u, C.displacement_conj_eq_comp u (hH hk)⟩

theorem isPretransitive_range_blockPerm_iff :
    IsPretransitive C.blockPerm.range I ↔ ∀ i j, ∃ u : U, C.blockPerm u i = j := by
  constructor
  · intro h i j
    obtain ⟨⟨σ, hσ⟩, hij⟩ := h.exists_smul_eq i j
    obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hσ
    exact ⟨u, hij⟩
  · intro h
    refine ⟨fun i j => ?_⟩
    obtain ⟨u, hu⟩ := h i j
    exact ⟨⟨C.blockPerm u, MonoidHom.mem_range.mpr ⟨u, rfl⟩⟩, hu⟩

theorem isPretransitive_range_blockPerm (hU : IsPretransitive U X) :
    IsPretransitive C.blockPerm.range I := by
  rw [isPretransitive_range_blockPerm_iff]
  intro i j
  obtain ⟨u, hu⟩ := hU.exists_smul_eq (C.basePoint i) (C.basePoint j)
  have h : (u : Perm X) (C.coordinateEquiv (i, 0)) = C.coordinateEquiv (j, 0) := hu
  exact ⟨u, (C.apply_coordinateEquiv_eq_iff.mp h).1⟩

end CyclicBlockCoordinates

end Erdos1162
end M84
