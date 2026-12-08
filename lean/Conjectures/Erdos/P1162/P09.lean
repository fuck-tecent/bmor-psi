import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M6
open Equiv

namespace Erdos1162

def InducesLocalAction {n v : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin v ↪ Fin n) (L : Subgroup (Perm (Fin v))) : Prop :=
  (∀ g ∈ H, ∃ l : L, ∀ i, g (u i) = u (l.val i)) ∧
  ∀ l : L, ∃ g ∈ H, ∀ i, g (u i) = u (l.val i)

noncomputable def supportChart {b v : ℕ} (u : Fin v ↪ Fin (b + v)) :
    Fin v ⊕ Fin b ≃ Fin (b + v) := by
  classical
  let inside := Equiv.ofInjective u u.injective
  let outside : ↥((Set.range u)ᶜ : Set (Fin (b + v))) ≃ Fin b := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_compl_set, Fintype.card_congr inside.symm]
    simp)
  exact (Equiv.sumCongr inside outside.symm).trans (Equiv.Set.sumCompl (Set.range u))

theorem supportChart_inl {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (i : Fin v) :
    supportChart u (.inl i) = u i := rfl

noncomputable def supportAction {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) : Perm (Fin b) × L →* Perm (Fin (b + v)) :=
  (supportChart u).permCongrHom.toMonoidHom.comp <|
    (Perm.sumCongrHom (Fin v) (Fin b)).comp <|
      (L.subtype.prodMap (MonoidHom.id _)).comp MulEquiv.prodComm.toMonoidHom

theorem supportAction_injective {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) : Function.Injective (supportAction u L) :=
  (supportChart u).permCongrHom.injective.comp <| Perm.sumCongrHom_injective.comp <|
    (Function.Injective.prodMap Subtype.val_injective (fun _ _ h => h)).comp MulEquiv.prodComm.injective

theorem supportAction_apply {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (x : Perm (Fin b) × L) (i : Fin v) : supportAction u L x (u i) = u (x.2.val i) := by
  rw [← supportChart_inl u i, ← supportChart_inl u (x.2.val i)]
  change supportChart u ((Equiv.sumCongr x.2.val x.1) ((supportChart u).symm (supportChart u (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem supportAction_apply_exterior {b v : ℕ} (u : Fin v ↪ Fin (b+v)) (L : Subgroup (Perm (Fin v)))
    (x : Perm (Fin b) × L) (j : Fin b) :
    supportAction u L x (supportChart u (.inr j)) = supportChart u (.inr (x.1 j)) := by
  change supportChart u ((Equiv.sumCongr x.2.val x.1) ((supportChart u).symm (supportChart u (.inr j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def localKernel {n v : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin v ↪ Fin n) (U : Subgroup (Perm (Fin v))) : Subgroup U :=
  H.comap ((Perm.viaEmbeddingHom u).comp U.subtype)

private theorem supportAction_one_exterior {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (l : L) :
    supportAction u L (1,l) = Perm.viaEmbeddingHom u l.val := by
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (supportChart u).surjective i
  cases x with
  | inl j =>
    rw [supportChart_inl,supportAction_apply,Perm.viaEmbeddingHom_apply,Perm.viaEmbedding_apply]
  | inr j =>
    rw [supportAction_apply_exterior,Perm.one_apply,Perm.viaEmbeddingHom_apply,
      Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨k,hk⟩
    rw [← supportChart_inl u k] at hk
    exact nomatch ((supportChart u).injective hk)

theorem exists_supportAction {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (g : Perm (Fin (b + v))) (l : L) (hg : ∀ i, g (u i) = u (l.val i)) :
    ∃ k : Perm (Fin b), supportAction u L (k, l) = g := by
  let s := supportChart u
  let p := s.permCongrHom.symm g
  have hin (i : Fin v) : p (.inl i) = .inl (l.val i) := by
    apply s.injective
    change s (s.symm (g (s (.inl i)))) = s (.inl (l.val i))
    rw [Equiv.apply_symm_apply]
    exact hg i
  have hp : p ∈ (Perm.sumCongrHom (Fin v) (Fin b)).range :=
    Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (by rintro _ ⟨i, rfl⟩; exact ⟨_, (hin i).symm⟩)
  obtain ⟨⟨a, k⟩, he⟩ := hp
  have ha : a = l.val := by
    apply Equiv.ext
    intro i
    apply Sum.inl.inj (β := Fin b)
    exact (congrArg (fun f : Perm (Fin v ⊕ Fin b) => f (.inl i)) he).trans (hin i)
  subst a
  exact ⟨k, (congrArg s.permCongrHom he).trans (s.permCongrHom.apply_symm_apply _)⟩

noncomputable def inducedLocalActionEquiv {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v))) :
    (Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) ≃ {H // InducesLocalAction H u L} := by
  classical
  let f := supportAction u L
  let extend (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
      {H // InducesLocalAction H u L} := by
    refine ⟨x.2.val.map f, ?_, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact ⟨y.2, supportAction_apply u L y⟩
    · intro l
      have hl : l ∈ x.2.val.map (MonoidHom.snd ..) := by rw [x.2.property.2]; exact Subgroup.mem_top l
      obtain ⟨y, hy, rfl⟩ := hl
      exact ⟨f y, ⟨y, hy, rfl⟩, supportAction_apply u L y⟩
  have hi : Function.Injective extend := by
    rintro ⟨J, S⟩ ⟨J', T⟩ he
    have hST : S.val = T.val := Subgroup.map_injective (supportAction_injective u L) (congrArg Subtype.val he)
    have hJ := S.property.1.symm.trans ((congrArg (Subgroup.map (MonoidHom.fst ..)) hST).trans T.property.1)
    subst J'
    exact congrArg (Sigma.mk J) (Subtype.ext hST)
  have hs : Function.Surjective extend := by
    rintro ⟨H, hH⟩
    let S := H.comap f
    have htop : S.map (MonoidHom.snd ..) = ⊤ := by
      apply top_unique
      intro l _
      obtain ⟨g, hg, h⟩ := hH.2 l
      obtain ⟨k, hk⟩ := exists_supportAction u L g l h
      exact ⟨(k, l), (show f (k, l) ∈ H from hk ▸ hg), rfl⟩
    refine ⟨⟨S.map (MonoidHom.fst ..), S, rfl, htop⟩, Subtype.ext ?_⟩
    apply Subgroup.map_comap_eq_self
    intro g hg
    obtain ⟨l, h⟩ := hH.1 g hg
    obtain ⟨k, hk⟩ := exists_supportAction u L g l h
    exact ⟨(k, l), hk⟩
  exact Equiv.ofBijective extend ⟨hi,hs⟩

theorem inducedLocalActionEquiv_apply_subgroup {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
    (inducedLocalActionEquiv u L x).val = x.2.val.map (supportAction u L) := rfl

theorem inducedLocalActionEquiv_localKernel {b v : ℕ} (u : Fin v ↪ Fin (b+v))
    (L : Subgroup (Perm (Fin v))) (x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L) :
    localKernel (inducedLocalActionEquiv u L x).val u L = x.2.val.goursatSnd := by
  ext l
  change Perm.viaEmbeddingHom u l.val ∈ (inducedLocalActionEquiv u L x).val ↔ _
  rw [inducedLocalActionEquiv_apply_subgroup, ← supportAction_one_exterior u L l, Subgroup.mem_goursatSnd]
  constructor
  · rintro ⟨p,hp,he⟩
    exact (supportAction_injective u L he) ▸ hp
  · intro h
    exact ⟨(1,l),h,rfl⟩

noncomputable def inducedExterior {b v : ℕ} (u : Fin v ↪ Fin (b + v))
    (L : Subgroup (Perm (Fin v))) (H : {H // InducesLocalAction H u L}) : Subgroup (Perm (Fin b)) :=
  ((inducedLocalActionEquiv u L).symm H).1

theorem card_inducesLocalAction_over {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : {H // InducesLocalAction H u L} // P (inducedExterior u L H)} =
      ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
        Nat.card (OrbitQuotientMap J.val L) := by
  classical
  let e := inducedLocalActionEquiv u L
  let pack : (Σ J : {J : Subgroup (Perm (Fin b)) // P J}, OrbitFibre J.val L) ≃
      {x : Σ J : Subgroup (Perm (Fin b)), OrbitFibre J L // P x.1} :=
    ⟨fun x => ⟨⟨x.1.val,x.2⟩,x.1.property⟩,fun x => ⟨⟨x.val.1,x.property⟩,x.val.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  let E := pack.trans (e.subtypeEquiv (q := fun H => P (inducedExterior u L H)) (fun x => by
    simp only [inducedExterior, e, Equiv.symm_apply_apply]))
  let : Fintype {J : Subgroup (Perm (Fin b)) // P J} := Fintype.ofFinite _
  rw [← Nat.card_congr E, Nat.card_sigma]
  exact Finset.sum_congr rfl fun J _ => (card_orbitQuotientMap_eq_fibre (L := L) J.val).symm

theorem card_inducesLocalAction {b v : ℕ} (u : Fin v ↪ Fin (b + v)) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H // InducesLocalAction H u L} =
      ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L) := by
  classical
  rw [← Nat.card_congr (inducedLocalActionEquiv u L), Nat.card_sigma]
  exact Finset.sum_congr rfl fun J _ => (card_orbitQuotientMap_eq_fibre (L := L) J).symm

theorem card_subgroups_with_local_action_le_sum (b v : ℕ) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L} ≤
      (b+v).descFactorial v * ∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L) := by
  classical
  let mark (H : {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L}) :
      Σ u : Fin v ↪ Fin (b + v), {H // InducesLocalAction H u L} :=
    ⟨H.property.choose, H.val, H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ u : Fin v ↪ Fin (b + v), {H // InducesLocalAction H u L} => x.2.val) h)
  apply (Nat.card_le_card_of_injective mark hi).trans
  simp only [Nat.card_sigma, card_inducesLocalAction, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

theorem card_subgroups_with_local_action_over_le_sum (b v : ℕ) (L : Subgroup (Perm (Fin v)))
    (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H : Subgroup (Perm (Fin (b+v))) // ∃ u, ∃ hu : InducesLocalAction H u L,
      P (inducedExterior u L ⟨H,hu⟩)} ≤
        (b+v).descFactorial v * ∑ J ∈ @Finset.univ {J : Subgroup (Perm (Fin b)) // P J} (Fintype.ofFinite _),
          Nat.card (OrbitQuotientMap J.val L) := by
  classical
  let mark (H : {H : Subgroup (Perm (Fin (b+v))) // ∃ u, ∃ hu : InducesLocalAction H u L,
      P (inducedExterior u L ⟨H,hu⟩)}) :
      Σ u : Fin v ↪ Fin (b+v), {H : {H // InducesLocalAction H u L} // P (inducedExterior u L H)} :=
    ⟨H.property.choose,⟨H.val,H.property.choose_spec.choose⟩,H.property.choose_spec.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he => Subtype.ext
    (congrArg (fun x : Σ u : Fin v ↪ Fin (b+v), {H : {H // InducesLocalAction H u L} //
      P (inducedExterior u L H)} => x.2.val.val) he)
  apply (Nat.card_le_card_of_injective mark hi).trans
  simp only [Nat.card_sigma,card_inducesLocalAction_over,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]

theorem card_subgroups_with_local_action_le (b v t : ℕ) (L : Subgroup (Perm (Fin v))) :
    Nat.card {H : Subgroup (Perm (Fin (b + v))) // ∃ u, InducesLocalAction H u L} ≤
      (b + v).descFactorial v *
        (t * Nat.card (Subgroup (Perm (Fin b))) + largeOrbitFibreCount b v L t) := by
  classical
  apply (card_subgroups_with_local_action_le_sum b v L).trans
  apply Nat.mul_le_mul_left
  have hsum : t * Nat.card (Subgroup (Perm (Fin b))) = ∑ _ : Subgroup (Perm (Fin b)), t := by
    simp [Nat.card_eq_fintype_card, mul_comm]
  rw [largeOrbitFibreCount, hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro J _
  split_ifs <;> omega

end Erdos1162
end M6

section M17
namespace Erdos1162

open Subgroup
open scoped IsMulCommutative

theorem exists_prime_forall_pow_eq_one_of_minimal {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N) :
    ∃ p, p.Prime ∧ p ∣ Nat.card N ∧ ∀ a ∈ N, a ^ p = 1 := by
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd ((one_lt_card_iff_ne_bot N).mpr hN).ne'
  refine ⟨p, hp, hpN, ?_⟩

  let P : Subgroup G :=
    { carrier := {a | a ∈ N ∧ a ^ p = 1}
      mul_mem' := fun {a b} ha hb => by
        have hc : Commute a b := congrArg Subtype.val (mul_comm (⟨a, ha.1⟩ : N) ⟨b, hb.1⟩)
        exact ⟨mul_mem ha.1 hb.1, by rw [hc.mul_pow, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨one_mem N, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hP : P.Normal := ⟨fun a ha g =>
    ⟨Normal.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩

  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hpN
  have hPbot : P ≠ ⊥ := by
    intro h
    have hxP : (x : G) ∈ P :=
      ⟨x.2, by rw [← SubmonoidClass.coe_pow, ← hx, pow_orderOf_eq_one, OneMemClass.coe_one]⟩
    rw [h, mem_bot, OneMemClass.coe_eq_one] at hxP
    rw [hxP, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hPN := (hmin P hP fun a ha => ha.1).resolve_left hPbot
  exact fun a ha => (hPN ▸ ha : a ∈ P).2

theorem isPerfect_of_minimal {G : Type*} [Group G] (E : Subgroup G) [E.Normal]
    (hE : ¬IsMulCommutative E) (hmin : ∀ K : Subgroup G, K.Normal → K ≤ E → K = ⊥ ∨ K = E) :
    Group.IsPerfect E := by
  rw [isPerfect_iff]
  refine (hmin ⁅E, E⁆ inferInstance (commutator_le_self E)).resolve_left fun h => hE ?_
  rwa [← le_centralizer_iff_isMulCommutative, ← commutator_eq_bot_iff_le_centralizer]

theorem nonempty_directPowerDecomposition_of_minimal {G : Type*} [Group G] [Finite G]
    (E : Subgroup G) [E.Normal] (hE : ¬IsMulCommutative E)
    (hmin : ∀ K : Subgroup G, K.Normal → K ≤ E → K = ⊥ ∨ K = E) :
    Nonempty (DirectPowerDecomposition E) := by
  have hperf : Group.IsPerfect E := isPerfect_of_minimal E hE hmin
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hE ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩

  obtain ⟨M, ⟨hMn, hMtop⟩, hMmax⟩ := (wellFounded_gt (α := Subgroup E)).has_min
    {K | K.Normal ∧ K ≠ ⊤} ⟨⊥, inferInstance, bot_ne_top⟩
  have : Nontrivial (E ⧸ M) := QuotientGroup.nontrivial_iff.mpr hMtop
  have : IsSimpleGroup (E ⧸ M) := by
    refine ⟨fun H _ => ?_⟩
    rw [← map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) H]
    by_cases htop : H.comap (QuotientGroup.mk' M) = ⊤
    · exact Or.inr (by rw [htop, map_top_of_surjective _ (QuotientGroup.mk'_surjective M)])
    · left
      have hle := QuotientGroup.le_comap_mk' M H
      rw [(hle.lt_or_eq.resolve_left fun hlt => hMmax _ ⟨inferInstance, htop⟩ hlt).symm,
        QuotientGroup.map_mk'_self]

  have : IsCenterless (E ⧸ M) := by
    rw [isCenterless_iff_not_isMulCommutative, Normal.quotient_commutative_iff_commutator_le,
      Group.IsPerfect.commutator_eq_top]
    exact fun h => hMtop (top_le_iff.mp h)

  let 𝒦 : Set (Subgroup E) := Set.range fun ψ : MulAut E => M.comap (ψ : E →* E)
  let e : 𝒦 ≃ Fin (Nat.card 𝒦) := Finite.equivFin 𝒦
  choose φ hφ using fun j => Set.mem_range.mp (e.symm j).2
  have hK : Function.Injective fun j => M.comap (φ j : E →* E) := fun i j hij =>
    e.symm.injective (Subtype.ext ((hφ i).symm.trans (hij.trans (hφ j))))

  let c (j : Fin (Nat.card 𝒦)) : E ⧸ M.comap (φ j : E →* E) ≃* E ⧸ M :=
    QuotientGroup.congr _ _ (φ j) (map_comap_eq_self_of_surjective (φ j).surjective M)
  have : ∀ j, IsSimpleGroup (E ⧸ M.comap (φ j : E →* E)) := fun j => (c j).isSimpleGroup
  have : ∀ j, IsCenterless (E ⧸ M.comap (φ j : E →* E)) := fun j => IsCenterless.of_mulEquiv (c j)

  let C : Subgroup E := ⨅ ψ : MulAut E, M.comap (ψ : E →* E)
  have hmemC (x : E) : x ∈ C ↔ ∀ ψ : MulAut E, ψ x ∈ M := mem_iInf
  have hCn : (C.map E.subtype).Normal := ⟨fun y hy g => by
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨MulAut.conjNormal g x, (hmemC _).mpr fun ψ => ?_, MulAut.conjNormal_apply g x⟩
    exact (hmemC x).mp hx (ψ * MulAut.conjNormal g)⟩
  have hC : C = ⊥ := by
    rcases hmin _ hCn (map_subtype_le C) with h | h
    · exact (map_eq_bot_iff_of_injective _ E.subtype_injective).mp h
    · refine absurd (eq_top_iff.mpr fun x _ => ?_) hMtop
      have hxC : x ∈ C := by
        rw [map_injective E.subtype_injective (h.trans (E.range_subtype.symm.trans
          (MonoidHom.range_eq_map _)))]
        exact mem_top x
      exact (hmemC x).mp hxC 1

  have hinj : Function.Injective
      (MonoidHom.pi fun j => QuotientGroup.mk' (M.comap (φ j : E →* E))) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hxC : x ∈ C := by
      refine (hmemC x).mpr fun ψ => ?_
      obtain ⟨j, hj⟩ : ∃ j, M.comap (φ j : E →* E) = M.comap (ψ : E →* E) :=
        ⟨e ⟨_, ψ, rfl⟩, by rw [hφ, Equiv.symm_apply_apply]⟩
      change x ∈ M.comap (ψ : E →* E)
      rw [← hj, ← QuotientGroup.eq_one_iff]
      exact congrFun hx j
    rwa [hC, mem_bot] at hxC
  have : Nonempty 𝒦 := ⟨⟨M, 1, Subgroup.ext fun _ => Iff.rfl⟩⟩
  exact ⟨{
    n := Nat.card 𝒦
    n_pos := Nat.card_pos
    T := E ⧸ M
    equiv := (MulEquiv.ofBijective _ ⟨hinj, pi_mk'_surjective hK⟩).trans
      (MulEquiv.piCongrRight c) }⟩

end Erdos1162
end M17

section M29
open scoped NNReal

namespace Erdos1162

def profileMultiplicity (ε : Bool) (p : OrbitProfile) : Fin 6 → ℕ :=
  ![p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2.toNat, ε.toNat - p.2.toNat]

abbrev ProfileLayout (ε : Bool) (p : OrbitProfile) :=
  OrbitLayout (profileMultiplicity ε p) profileOrbitDegree profileOrbitNormalizer

abbrev LabelledConfiguration (R : ℕ) (ε : Bool) :=
  Σ p : ↥(profileFiber R ε), ProfileLayout ε p.val × Submodule (ZMod 2) (Fin R → ZMod 2)

instance (R : ℕ) (ε : Bool) : Nonempty (LabelledConfiguration R ε) := by
  let p : OrbitProfile := ((((0, 0), R), 0), false)
  have hp : p ∈ profileFiber R ε := by simp [p, profileRank, lightDegree]
  exact ⟨⟨⟨p, hp⟩, QuotientGroup.mk (1 : Equiv.Perm (OrbitPositions (profileMultiplicity ε p) profileOrbitDegree)), ⊥⟩⟩

theorem card_profileLayout {R : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    (Nat.card (ProfileLayout ε p) : ℝ) = (2 * R + ε.toNat).factorial * profileWeight p := by
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  have hd (i : Fin 6) : 0 < profileOrbitDegree i := by fin_cases i <;> decide
  have hc := card_orbitLayout_mul (profileMultiplicity ε p) profileOrbitDegree profileOrbitNormalizer hd
  have hsize : (∑ i, profileMultiplicity ε p i * profileOrbitDegree i) = 2 * R + ε.toNat := by
    rcases p with ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
    cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitDegree,
      profileRank, lightDegree] <;> omega
  rw [hsize] at hc
  simp_rw [card_profileOrbitNormalizer] at hc
  rcases p with ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
  cases ε <;> cases s <;> simp_all only [Bool.false_eq_true, imp_false, not_true_eq_false,
    Bool.toNat_false, Bool.toNat_true, profileMultiplicity, Fin.prod_univ_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Nat.sub_self, Nat.sub_zero, Nat.factorial_zero,
    Nat.factorial_one, pow_zero, pow_one, mul_one, one_mul]
  all_goals
    rw [← hc]
    simp [profileWeight, orbitWeight]
    field_simp
    rfl

private theorem uniformFraction_labelled {I U : Type*} [Fintype I] [Finite U] [Nonempty U]
    {L : I → Type*} [∀ i, Finite (L i)] {c : ℝ} (hc : c ≠ 0)
    (w : I → ℝ) (hw : ∀ i, (Nat.card (L i) : ℝ) = c * w i) (P : I → U → Prop) :
    uniformFraction (fun x : Σ i, L i × U => P x.1 x.2.2) =
      (∑ i, w i * uniformFraction (P i)) / ∑ i, w i := by
  classical
  let e : {x : Σ i, L i × U // P x.1 x.2.2} ≃ Σ i, L i × {u // P i u} :=
    ⟨fun x => ⟨x.val.1, x.val.2.1, x.val.2.2, x.property⟩,
     fun ⟨i, l, u⟩ => ⟨⟨i, l, u.1⟩, u.2⟩, fun _ => rfl, fun _ => rfl⟩
  unfold uniformFraction
  rw [Nat.card_congr e, Nat.card_sigma, Nat.card_sigma]
  simp only [Nat.card_prod, Nat.cast_sum, Nat.cast_mul, hw]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div, ← Finset.sum_mul]
  field_simp [hc, show (Nat.card U : ℝ) ≠ 0 by exact_mod_cast Nat.card_pos.ne']

theorem labelledConfiguration_probability (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ)
    (P : OrbitProfile → Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) :
    uniformFraction (fun x : LabelledConfiguration R ε => P x.1.val x.2.2) =
      (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p * uniformFraction (P p)) /
        (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p) := by
  classical
  rw [profile_conditional_expectation r hr]
  rw [← Finset.sum_coe_sort (profileFiber R ε) (fun p => profileWeight p * uniformFraction (P p)),
    ← Finset.sum_coe_sort (profileFiber R ε) profileWeight]
  exact uniformFraction_labelled
    (L := fun p : ↥(profileFiber R ε) => ProfileLayout ε p.val)
    (c := ((2 * R + ε.toNat).factorial : ℝ)) (by positivity)
    (fun p => profileWeight p.val) (fun p => card_profileLayout p.property) (fun p => P p.val)

theorem labelledConfiguration_probability_le (ε : Bool) (R : ℕ)
    (P : (p : ↥(profileFiber R ε)) → ProfileLayout ε p.val →
      Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) {δ : ℝ}
    (hP : ∀ p l, uniformFraction (P p l) ≤ δ) :
    uniformFraction (fun x : LabelledConfiguration R ε => P x.1 x.2.1 x.2.2) ≤ δ := by
  classical
  let U := Submodule (ZMod 2) (Fin R → ZMod 2)
  let L := fun p : ↥(profileFiber R ε) => ProfileLayout ε p.val
  let (p : ↥(profileFiber R ε)) : Fintype (L p) := Fintype.ofFinite _
  have hU : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hC : (0 : ℝ) < Nat.card (LabelledConfiguration R ε) := by exact_mod_cast Nat.card_pos
  let e : {x : LabelledConfiguration R ε // P x.1 x.2.1 x.2.2} ≃
      Σ p, Σ l : L p, {u : U // P p l u} :=
    ⟨fun x => ⟨x.val.1, x.val.2.1, x.val.2.2, x.property⟩,
     fun ⟨p, l, u⟩ => ⟨⟨p, l, u.1⟩, u.2⟩, fun _ => rfl, fun _ => rfl⟩
  change (_ / (Nat.card (LabelledConfiguration R ε) : ℝ)) ≤ δ
  apply (div_le_iff₀ hC).mpr
  rw [Nat.card_congr e, Nat.card_sigma]
  change _ ≤ δ * (Nat.card (Σ p, L p × U) : ℝ)
  rw [Nat.card_sigma, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Nat.card_sigma, Nat.cast_sum, Nat.card_prod, Nat.cast_mul]
  calc
    _ ≤ ∑ l : L p, δ * Nat.card U := Finset.sum_le_sum fun l _ => (div_le_iff₀ hU).mp (hP p l)
    _ = _ := by simp [← Nat.card_eq_fintype_card]; ring

end Erdos1162
end M29

section M31
open PowerSeries Finset

namespace Erdos1162

noncomputable def orbitSeries (j d : ℕ) (hj : j ≠ 0) : PowerSeries ℝ :=
  expand j hj (rescale (1 / (d : ℝ)) (exp ℝ))

private noncomputable def truncatedOrbitSeries (j d R : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ range (R + 1), monomial (j * k) (orbitWeight d k)

private theorem coeff_truncatedOrbitSeries {n R : ℕ} (hn : n ≤ R) (j d : ℕ) (hj : j ≠ 0) :
    coeff n (truncatedOrbitSeries j d R) = coeff n (orbitSeries j d hj) := by
  rw [truncatedOrbitSeries, map_sum, orbitSeries, coeff_expand]
  simp only [coeff_monomial]
  by_cases h : j ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos (dvd_mul_right j k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hj),
      coeff_rescale, coeff_exp]
    have hk : k ≤ R := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj)).trans hn
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · simp [orbitWeight, div_eq_mul_inv]
    · intro u _ hne
      rw [if_neg (by intro h; exact hne ((Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj) h).symm))]
  · rw [if_neg h]
    apply sum_eq_zero
    intro u _
    exact if_neg (fun he => h ⟨u, he⟩)

private def agreeThrough (R : ℕ) (f g : PowerSeries ℝ) : Prop :=
  ∀ n ≤ R, coeff n f = coeff n g

private theorem agreeThrough_mul {R : ℕ} {f f' g g' : PowerSeries ℝ}
    (hf : agreeThrough R f f') (hg : agreeThrough R g g') :
    agreeThrough R (f * g) (f' * g') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro p hp
  have hp' := mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private def markers (ε : Bool) : Finset Bool := if ε then {false, true} else {false}

private def profileBox (R : ℕ) (ε : Bool) : Finset OrbitProfile :=
  let box := range (R+1)
  ((((box ×ˢ box) ×ˢ box) ×ˢ box) ×ˢ markers ε)

private theorem profileFiber_eq_filter (R : ℕ) (ε : Bool) :
    profileFiber R ε = (profileBox R ε).filter (fun p => profileRank p = R) := by
  ext ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩
  cases ε <;> cases s <;>
    simp [profileBox, markers, profileRank, lightDegree] <;> omega

private theorem sum_monomial_product {α β : Type*} (s : Finset α) (t : Finset β)
    (j : α → ℕ) (k : β → ℕ) (f : α → ℝ) (g : β → ℝ) :
    (∑ x ∈ s, monomial (j x) (f x)) * (∑ y ∈ t, monomial (k y) (g y)) =
      ∑ p ∈ s ×ˢ t, monomial (j p.1 + k p.2) (f p.1 * g p.2) := by
  rw [sum_product]
  simp_rw [sum_mul, mul_sum, monomial_mul_monomial]

private theorem markerSeries_eq (ε : Bool) :
    (1 + C (1 / 6 : ℝ) * X)^ε.toNat =
      ∑ s ∈ markers ε, monomial s.toNat ((1 / 6 : ℝ)^s.toNat) := by
  have h : C (1 / 6 : ℝ) * X = monomial 1 (1 / 6 : ℝ) := by
    rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial]
    simp
  rw [h]
  cases ε <;> simp [markers]

private theorem truncProduct_eq (R : ℕ) (ε : Bool) :
    truncatedOrbitSeries 2 8 R * truncatedOrbitSeries 2 24 R *
        truncatedOrbitSeries 1 2 R * truncatedOrbitSeries 4 384 R *
        (1 + C (1 / 6 : ℝ) * X)^ε.toNat =
      ∑ p ∈ profileBox R ε, monomial (profileRank p) (profileWeight p) := by
  rw [markerSeries_eq]
  unfold truncatedOrbitSeries
  rw [sum_monomial_product, sum_monomial_product, sum_monomial_product, sum_monomial_product]
  apply sum_congr rfl
  rintro ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩ _
  dsimp [profileRank, profileWeight, lightDegree]
  congr 2
  omega

theorem coeff_profile_series_product (R : ℕ) (ε : Bool) :
    coeff R (orbitSeries 2 8 (by decide) * orbitSeries 2 24 (by decide) *
      orbitSeries 1 2 (by decide) * orbitSeries 4 384 (by decide) *
      (1 + C (1 / 6 : ℝ) * X)^ε.toNat) =
    ∑ p ∈ profileFiber R ε, profileWeight p := by
  have h (j d : ℕ) (hj : j ≠ 0) :
      agreeThrough R (truncatedOrbitSeries j d R) (orbitSeries j d hj) :=
    fun _ hn => coeff_truncatedOrbitSeries hn j d hj
  have hmarker : agreeThrough R ((1 + C (1 / 6 : ℝ) * X)^ε.toNat)
      ((1 + C (1 / 6 : ℝ) * X)^ε.toNat) := fun _ _ => rfl
  rw [← agreeThrough_mul (agreeThrough_mul (agreeThrough_mul
    (agreeThrough_mul (h 2 8 (by decide)) (h 2 24 (by decide))) (h 1 2 (by decide)))
    (h 4 384 (by decide))) hmarker R le_rfl, truncProduct_eq, map_sum, profileFiber_eq_filter,
    sum_filter]
  simp only [coeff_monomial, eq_comm]

theorem coeff_profile_series (R : ℕ) (ε : Bool) :
    coeff R ((1 + C (1 / 6 : ℝ) * X)^ε.toNat *
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
        C (1 / 384 : ℝ) * X^4)) = ∑ p ∈ profileFiber R ε, profileWeight p := by
  rw [mul_comm, ← profile_exponential_product]
  exact coeff_profile_series_product R ε

def criticalCoefficient (R : ℕ) : ℚ :=
  ∑ a ∈ range (R + 1), ∑ c ∈ range (R + 1), ∑ e ∈ range (R + 1),
    if a + 2 * c + 4 * e = R then
      1 / ((2 : ℚ)^a * a.factorial * (6 : ℚ)^c * c.factorial * (384 : ℚ)^e * e.factorial)
    else 0

theorem coeff_profile_series_unmarked (R : ℕ) :
    coeff R ((exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
      C (1 / 384 : ℝ) * X^4)) = (criticalCoefficient R : ℝ) := by
  have heq : orbitSeries 1 2 (by decide) * orbitSeries 2 6 (by decide) *
      orbitSeries 4 384 (by decide) =
      (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X^2 +
        C (1 / 384 : ℝ) * X^4) := by
    simp (disch := simp) only [orbitSeries, expand_rescale_exp, Nat.cast_ofNat, pow_one,
      exp_subst_add]
  have h (j d : ℕ) (hj : j ≠ 0) :
      agreeThrough R (truncatedOrbitSeries j d R) (orbitSeries j d hj) :=
    fun _ hn => coeff_truncatedOrbitSeries hn j d hj
  rw [← heq, ← agreeThrough_mul (agreeThrough_mul (h 1 2 (by decide)) (h 2 6 (by decide)))
    (h 4 384 (by decide)) R le_rfl]
  unfold truncatedOrbitSeries
  rw [sum_monomial_product, sum_monomial_product, map_sum, criticalCoefficient]
  simp only [sum_product, coeff_monomial, one_mul]
  push_cast
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro e _
  by_cases he : a + 2*c + 4*e = R
  · simp only [he, if_true]
    simp [orbitWeight, div_eq_mul_inv, mul_comm, mul_left_comm]
  · simp [he, ne_comm.mp he]

end Erdos1162
end M31

section M36
open scoped BigOperators

namespace Erdos1162

private def addPairOrbits (h : ℕ) (p : OrbitProfile) : OrbitProfile :=
  (((p.1.1.1,p.1.1.2 + (h + p.2.toNat)),p.1.2),false)

private theorem addPairOrbits_mem {R h : ℕ} {ε ε' : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) : addPairOrbits h p ∈ profileFiber (R+h) ε' := by
  have hr := (mem_profileFiber.mp hp).2
  unfold profileRank lightDegree at hr
  apply mem_profileFiber.mpr
  refine ⟨by simp [addPairOrbits],?_⟩
  simp only [addPairOrbits,profileRank,lightDegree,Bool.toNat_false]
  omega

private theorem orbitWeight_two_le_shifted (a d N : ℕ) (ha : a+d ≤ N) :
    orbitWeight 2 a ≤ (2*((N:ℝ)+1))^d * orbitWeight 2 (a+d) := by
  have hfac : ((a+1).ascFactorial d : ℝ) ≤ ((N:ℝ)+1)^d := by
    exact_mod_cast (Nat.ascFactorial_le_pow_add a d).trans
      (Nat.pow_le_pow_left (ha.trans (Nat.le_succ N)) d)
  have hcancel : orbitWeight 2 a =
      ((2:ℝ)^d * (a+1).ascFactorial d) * orbitWeight 2 (a+d) := by
    unfold orbitWeight
    simp only [Nat.cast_ofNat,one_div,inv_pow,pow_add]
    rw [← Nat.factorial_mul_ascFactorial a d,Nat.cast_mul]
    field_simp
  rw [hcancel,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by positivity))
    (by unfold orbitWeight; positivity)

private theorem profileWeight_le_addPairOrbits {R h : ℕ} {ε : Bool} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    profileWeight p ≤ (2*((R+h:ℕ):ℝ)+2)^(h+1) * profileWeight (addPairOrbits h p) := by
  let A : ℝ := orbitWeight 8 p.1.1.1.1 * orbitWeight 24 p.1.1.1.2
  let B : ℝ := orbitWeight 384 p.1.2
  let a := p.1.1.2
  let d := h+p.2.toNat
  let N := R+h
  let X : ℝ := 2*((N:ℝ)+1)
  have ha : a+d ≤ N := by
    have hr := (mem_profileFiber.mp hp).2
    unfold profileRank lightDegree at hr
    dsimp only [a,d,N]
    omega
  have hd : d ≤ h+1 := by cases hs : p.2 <;> simp [d,hs]
  have hA : 0 ≤ A := by unfold A orbitWeight; positivity
  have hB : 0 ≤ B := by unfold B orbitWeight; positivity
  have hX : 1 ≤ X := by dsimp [X]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hsmall := orbitWeight_two_le_shifted a d N ha
  have hweight : orbitWeight 2 a ≤ X^(h+1) * orbitWeight 2 (a+d) :=
    hsmall.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX hd)
      (by unfold orbitWeight; positivity))
  have hm : (1/6:ℝ)^p.2.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hXeq : 2*((R+h:ℕ):ℝ)+2 = X := by dsimp [X,N]; ring
  rw [hXeq]
  change A*orbitWeight 2 a*B*(1/6:ℝ)^p.2.toNat ≤
    X^(h+1)*(A*orbitWeight 2 (a+d)*B*(1/6:ℝ)^0)
  calc
    _ ≤ A*orbitWeight 2 a*B := mul_le_of_le_one_right (by unfold orbitWeight; positivity) hm
    _ ≤ A*(X^(h+1)*orbitWeight 2 (a+d))*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight hA) hB
    _ = _ := by simp only [pow_zero,mul_one]; ring

theorem profileWeight_sum_le_shifted (R h : ℕ) (ε ε' : Bool) :
    ∑ p ∈ profileFiber R ε, profileWeight p ≤
      (2*(2*((R+h:ℕ):ℝ)+2)^(h+1)) * ∑ p ∈ profileFiber (R+h) ε', profileWeight p := by
  classical
  let D : ℝ := (2*((R+h:ℕ):ℝ)+2)^(h+1)
  let T := profileFiber (R+h) ε'
  have hslice (s : Bool) :
      ∑ p ∈ (profileFiber R ε).filter (fun p => p.2 = s), profileWeight p ≤
        D*∑ p ∈ T, profileWeight p := by
    let F := (profileFiber R ε).filter (fun p => p.2 = s)
    let f := addPairOrbits h
    have hi : Set.InjOn f F := by
      intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have he' : p.1.2 = q.1.2 := by
        have hh := congrArg (fun t : OrbitProfile => t.1.2) he
        exact hh
      have hb : p.1.1.1 = q.1.1.1 := by
        have hh := congrArg (fun t : OrbitProfile => t.1.1.1) he
        exact hh
      have ha : p.1.1.2 = q.1.1.2 := by
        apply Nat.add_right_cancel (m := h+s.toNat)
        simpa only [f,addPairOrbits,hp',hq'] using congrArg (fun t : OrbitProfile => t.1.1.2) he
      exact Prod.ext (Prod.ext (Prod.ext hb ha) he') (hp'.trans hq'.symm)
    have hsub : F.image f ⊆ T := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact addPairOrbits_mem (Finset.mem_filter.mp hp).1
    calc
      _ ≤ ∑ p ∈ F, D*profileWeight (f p) :=
        Finset.sum_le_sum fun p hp => profileWeight_le_addPairOrbits (Finset.mem_filter.mp hp).1
      _ = D*∑ p ∈ F.image f, profileWeight p := by
        rw [Finset.mul_sum,Finset.sum_image hi]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (profileWeight_pos p).le))
        (by dsimp [D]; positivity)
  have hf : (profileFiber R ε).filter (fun p => ¬p.2 = false) =
      (profileFiber R ε).filter (fun p => p.2 = true) := by
    ext p
    cases p.2 <;> simp
  rw [← Finset.sum_filter_add_sum_filter_not (s := profileFiber R ε)
    (p := fun p : OrbitProfile => p.2 = false),hf]
  exact (add_le_add (hslice false) (hslice true)).trans_eq (by dsimp [D,T]; ring)

end Erdos1162
end M36

section M40
open Filter

namespace Erdos1162

theorem eventual_card_lower_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] [∀ n, Finite (A n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * Nat.card (C n) ≤ (Nat.card (A n) : ℝ) := by
  classical
  filter_upwards [hbad.eventually_lt_const hδ] with n hn
  have hc : (Nat.card (C n) : ℝ) > 0 := by exact_mod_cast Nat.card_pos
  have hparts : (Nat.card {x // valid n x} : ℝ) + Nat.card {x // ¬ valid n x} = Nat.card (C n) := by
    exact_mod_cast (Nat.card_sum (α := {x // valid n x}) (β := {x // ¬ valid n x})).symm.trans
      (Nat.card_congr (Equiv.sumCompl (valid n)))
  have he : (Nat.card {x // valid n x} : ℝ) ≤ Nat.card (A n) := by
    exact_mod_cast Nat.card_le_card_of_injective (e n) (e n).injective
  have hsmall := (div_lt_iff₀ hc).mp hn
  linarith

theorem event_card_lower_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)] [∀ n, Finite (A n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (P : (n : ℕ) → C n → Prop) (Q : (n : ℕ) → A n → Prop)
    (hPQ : ∀ n (x : {x // valid n x}), P n x.val → Q n (e n x))
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    {L : ℝ} (hP : Tendsto (fun n => uniformFraction (P n)) atTop (nhds L))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (L - δ) * Nat.card (C n) ≤ (Nat.card {y // Q n y} : ℝ) := by
  classical
  have hlim := hP.sub hbad
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt (sub_lt_self L hδ)] with n hn
  let f (x : {x // P n x}) : {y // Q n y} ⊕ {x // ¬ valid n x} :=
    if h : valid n x.val then Sum.inl ⟨e n ⟨x.val, h⟩, hPQ n _ x.property⟩
    else Sum.inr ⟨x.val, h⟩
  have hf : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    split_ifs at h with hx hy hy
    · exact Subtype.ext (congrArg (fun z : {x // valid n x} => z.val) ((e n).injective
        (congrArg Subtype.val (Sum.inl.inj h))))
    · exact Subtype.ext (congrArg (fun z : {x // ¬ valid n x} => z.val) (Sum.inr.inj h))
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum] at hc
  have hc' : (Nat.card {x // P n x} : ℝ) ≤
      Nat.card {y // Q n y} + Nat.card {x // ¬ valid n x} := by exact_mod_cast hc
  change L - δ < (_ : ℝ) / Nat.card (C n) - _ / Nat.card (C n) at hn
  rw [← sub_div] at hn
  have hpos : (0 : ℝ) < Nat.card (C n) := by exact_mod_cast Nat.card_pos
  linarith [(lt_div_iff₀ hpos).mp hn]

theorem image_event_limit_of_partial_embedding {C A : ℕ → Type*}
    [∀ n, Finite (C n)] [∀ n, Nonempty (C n)]
    (valid : (n : ℕ) → C n → Prop) (e : ∀ n, {x // valid n x} ↪ A n)
    (P : (n : ℕ) → C n → Prop) (Q : (n : ℕ) → A n → Prop)
    (hPQ : ∀ n (x : {x // valid n x}), P n x.val ↔ Q n (e n x))
    (hbad : Tendsto (fun n => uniformFraction (fun x => ¬ valid n x)) atTop (nhds 0))
    {L : ℝ} (hP : Tendsto (fun n => uniformFraction (P n)) atTop (nhds L)) :
    Tendsto (fun n => uniformFraction (fun y : Set.range (e n) => Q n y.val)) atTop (nhds L) := by
  let f (n : ℕ) := uniformFraction (P n)
  let g (n : ℕ) := uniformFraction (fun y : Set.range (e n) => Q n y.val)
  have hdiff : Tendsto (fun n => f n - g n) atTop (nhds 0) := by
    apply squeeze_zero_norm _ hbad
    intro n
    let b := Equiv.ofInjective (e n) (e n).injective
    have hrestrict : g n = uniformFraction (fun x : {x // valid n x} => P n x.val) := by
      unfold g uniformFraction
      rw [Nat.card_congr b, Nat.card_congr (b.subtypeEquiv (q := fun y => Q n y.val) (hPQ n))]
    rw [Real.norm_eq_abs, hrestrict]
    exact uniformFraction_restriction_bound (P n) (valid n)
  change Tendsto g atTop (nhds L)
  simpa [sub_sub_cancel, sub_zero, f] using hP.sub hdiff

end Erdos1162
end M40

section M41
namespace Erdos1162

def profileOrbitRank : Fin 6 → ℕ := ![2, 2, 1, 4, 1, 0]

def profileOrbitKernelCard : Fin 6 → ℕ := ![2, 1, 1, 2, 3, 1]

structure BinaryOrbitBlock (d k c : ℕ) (N : Subgroup (Equiv.Perm (Fin d))) where
  group : Subgroup (Equiv.Perm (Fin d))
  quotient : group →* Multiplicative (Fin k → ZMod 2)
  quotient_surjective : Function.Surjective quotient
  card_ker : Nat.card quotient.ker = c
  transitive : ∀ x y : Fin d, ∃ g : group, g.1 x = y
  normalizer_eq : Subgroup.normalizer (group : Set _) = N

end Erdos1162
end M41

section M51
namespace Erdos1162

variable {ι κ Ω : Type*} {τ : ι → Type*} {τ' : κ → Type*}

theorem isOrbitChart_realizeBlockLift {B : ι → Type*} [∀ i, Group (B i)]
    (P : ∀ i, Subgroup (Equiv.Perm (τ i))) (e : Sigma τ ≃ Ω)
    (q : ∀ i, P i →* B i) (hq : ∀ i, Function.Surjective (q i))
    (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    IsOrbitChart (realizeBlockLift P e q U) (P i) (fun x => e ⟨i, x⟩) where
  injective := fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective he)).2
  restrict := by
    rintro ⟨_, g, _, rfl⟩
    exact ⟨g i, fun x => labelledPermHom_apply_block e _ i x⟩
  lift := by
    intro h
    obtain ⟨g, hg⟩ := full_projection_comap_piMap q hq U i hfull h
    change g.1 i = h at hg
    refine ⟨⟨_, g.1, g.2, rfl⟩, fun x => ?_⟩
    change labelledPermHom e (blockMap (fun i => (P i).subtype) g.1) (e ⟨i, x⟩) = _
    rw [labelledPermHom_apply_block]
    change e ⟨i, (g.1 i).1 x⟩ = e ⟨i, h.1 x⟩
    rw [hg]

variable [∀ i, Nonempty (τ i)]

private noncomputable def matchingBlock (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω) (i : ι) : κ :=
  (e'.symm (e ⟨i, Classical.choice (inferInstance : Nonempty (τ i))⟩)).1

private theorem exists_matchingBlock_equiv (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω)
    (H : Subgroup (Equiv.Perm Ω)) (P : ∀ i, Subgroup (Equiv.Perm (τ i)))
    (P' : ∀ j, Subgroup (Equiv.Perm (τ' j)))
    (he : ∀ i, IsOrbitChart H (P i) (fun x => e ⟨i, x⟩))
    (he' : ∀ j, IsOrbitChart H (P' j) (fun y => e' ⟨j, y⟩))
    (ht : ∀ i (x y : τ i), ∃ g : P i, g.1 x = y)
    (ht' : ∀ j (x y : τ' j), ∃ g : P' j, g.1 x = y) (i : ι) :
    ∃ c : τ i ≃ τ' (matchingBlock e e' i),
      (∀ x, e ⟨i, x⟩ = e' ⟨matchingBlock e e' i, c x⟩) ∧
      (P i).map c.permCongrHom.toMonoidHom = P' (matchingBlock e e' i) := by
  apply (he i).exists_equiv (he' _) (ht i) (ht' _)
  let x := Classical.choice (inferInstance : Nonempty (τ i))
  exact ⟨x, (e'.symm (e ⟨i, x⟩)).2, (e'.apply_symm_apply _).symm⟩

variable [∀ j, Nonempty (τ' j)]

theorem orbit_layout_recovery (e : Sigma τ ≃ Ω) (e' : Sigma τ' ≃ Ω)
    (H : Subgroup (Equiv.Perm Ω)) (P : ∀ i, Subgroup (Equiv.Perm (τ i)))
    (P' : ∀ j, Subgroup (Equiv.Perm (τ' j)))
    (he : ∀ i, IsOrbitChart H (P i) (fun x => e ⟨i, x⟩))
    (he' : ∀ j, IsOrbitChart H (P' j) (fun y => e' ⟨j, y⟩))
    (ht : ∀ i (x y : τ i), ∃ g : P i, g.1 x = y)
    (ht' : ∀ j (x y : τ' j), ∃ g : P' j, g.1 x = y) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ c : τ i ≃ τ' (σ i),
      (∀ x, e ⟨i, x⟩ = e' ⟨σ i, c x⟩) ∧ (P i).map c.permCongrHom.toMonoidHom = P' (σ i) := by
  classical
  choose c hc hcgroup using exists_matchingBlock_equiv e e' H P P' he he' ht ht'
  choose d hd _ using exists_matchingBlock_equiv e' e H P' P he' he ht' ht
  let σ : ι ≃ κ :=
    { toFun := matchingBlock e e'
      invFun := matchingBlock e' e
      left_inv := by
        intro i
        let x := Classical.choice (inferInstance : Nonempty (τ i))
        exact (congrArg Sigma.fst (e.injective ((hc i x).trans (hd _ _)))).symm
      right_inv := by
        intro j
        let y := Classical.choice (inferInstance : Nonempty (τ' j))
        exact (congrArg Sigma.fst (e'.injective ((hd j y).trans (hc _ _)))).symm }
  exact ⟨σ, fun i => ⟨c i, hc i, hcgroup i⟩⟩

end Erdos1162
end M51

section M56
namespace Erdos1162

private abbrev BinarySubspace (R : ℕ) := Submodule (ZMod 2) (Fin R → ZMod 2)

private theorem highRank_kernel_card_le (R q : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hg : g ≠ 0) :
    Nat.card {S : BinarySubspace R // S ≤ LinearMap.ker g ∧ q ≤ Module.finrank (ZMod 2) S} *
      2 ^ q ≤ Nat.card (BinarySubspace R) := by
  classical
  let rank (S : BinarySubspace R) := Module.finrank (ZMod 2) S
  let B := Finset.univ.filter (fun S : BinarySubspace R => S ≤ LinearMap.ker g)
  let T := (Finset.range (R + 1)).filter (fun i => q ≤ i)
  have hrank (S : BinarySubspace R) : rank S < R + 1 :=
    Nat.lt_succ_of_le (by simpa [rank] using S.finrank_le)
  have he : Nat.card {S : BinarySubspace R // S ≤ LinearMap.ker g ∧ q ≤ rank S} =
      ∑ k ∈ T, Nat.card {S : BinarySubspace R // rank S = k ∧ S ≤ LinearMap.ker g} := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, B, T, Finset.filter_filter,
      and_comm, hrank] using (Finset.sum_card_fiberwise_eq_card_filter B T rank).symm
  rw [he, Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ T, binaryRankCount R k := by
      apply Finset.sum_le_sum
      intro k hk
      have hq : q ≤ k := (Finset.mem_filter.mp hk).2
      apply le_trans _ (rankCount_in_ker_le R k g hg)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
    _ = Nat.card {S : BinarySubspace R // q ≤ rank S} :=
      (card_binarySubspace_rank_event R (fun k => q ≤ k)).symm
    _ ≤ _ := Finite.card_subtype_le _

theorem uniformFraction_kernel_le (R : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hg : g ≠ 0) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => S ≤ LinearMap.ker g) ≤
      5 * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  let q := R / 4
  let rank (S : BinarySubspace R) := Module.finrank (ZMod 2) S
  let Bad := {S : BinarySubspace R | S ≤ LinearMap.ker g}
  let Tail := {S : BinarySubspace R | (q : ℝ) ≤ |(rank S : ℝ) - R / 2|}
  let High := {S : BinarySubspace R | S ≤ LinearMap.ker g ∧ q ≤ rank S}
  have hs : Bad ⊆ Tail ∪ High := by
    intro S hS
    by_cases hk : q ≤ rank S
    · exact Or.inr ⟨hS, hk⟩
    · left
      change (q : ℝ) ≤ |(rank S : ℝ) - R / 2|
      apply le_abs.mpr (Or.inr ?_)
      have hq : 4 * q ≤ R := by dsimp [q]; omega
      have h₁ : 4 * (q : ℝ) ≤ R := by exact_mod_cast hq
      have h₂ : (rank S : ℝ) < q := by exact_mod_cast (Nat.lt_of_not_ge hk)
      linarith
  have hcount : Bad.ncard ≤ Tail.ncard + High.ncard :=
    (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  have hpos : 0 < (Nat.card (BinarySubspace R) : ℝ) := by exact_mod_cast Nat.card_pos
  have hhigh : (High.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ (1 / 2 : ℝ) ^ q := by
    rw [div_pow, one_pow, div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast highRank_kernel_card_le R q g hg
  have hlow : (Tail.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ 4 * (1 / 2 : ℝ) ^ q :=
    subspaceDimension_tail_le R q
  change (Bad.ncard : ℝ) / Nat.card (BinarySubspace R) ≤ _
  have hcount' : (Bad.ncard : ℝ) ≤ Tail.ncard + High.ncard := by exact_mod_cast hcount
  have h := div_le_div_of_nonneg_right hcount' hpos.le
  rw [add_div] at h
  change _ ≤ 5 * (1 / 2 : ℝ) ^ q
  linarith

theorem uniformFraction_projection_failure_le (R : ℕ) {ι : Type*} [Finite ι]
    {d : ι → ℕ} (hd : ∀ i, d i ≤ 4)
    (p : ∀ i, (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (d i) → ZMod 2))
    (hp : ∀ i, Function.Surjective (p i)) :
    uniformFraction (fun S : Submodule (ZMod 2) (Fin R → ZMod 2) => ∃ i, S.map (p i) ≠ ⊤) ≤
      80 * (Nat.card ι : ℝ) * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  let := Fintype.ofFinite (ProjectionWitness d)
  let B (w : ProjectionWitness d) :=
    {S : BinarySubspace R | S ≤ LinearMap.ker (projectionFunctional p w)}
  have he : {S : BinarySubspace R | ∃ i, S.map (p i) ≠ ⊤} = ⋃ w, B w := by
    ext S
    simpa [B] using projection_failure_iff p S
  change (({S : BinarySubspace R | ∃ i, S.map (p i) ≠ ⊤}).ncard : ℝ) / _ ≤ _
  rw [he]
  have h := Set.ncard_iUnion_le_of_fintype B
  have hcard : (((⋃ w, B w).ncard : ℕ) : ℝ) ≤ ∑ w, ((B w).ncard : ℝ) := by exact_mod_cast h
  calc
    _ ≤ (∑ w, ((B w).ncard : ℝ)) / Nat.card (BinarySubspace R) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ w, (B w).ncard / (Nat.card (BinarySubspace R) : ℝ) := Finset.sum_div ..
    _ ≤ ∑ _ : ProjectionWitness d, 5 * (1 / 2 : ℝ) ^ (R / 4) := by
      apply Finset.sum_le_sum
      intro w _
      exact uniformFraction_kernel_le R (projectionFunctional p w) (projectionFunctional_ne_zero p hp w)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      have hcast : (Nat.card (ProjectionWitness d) : ℝ) ≤ 16 * (Nat.card ι : ℝ) := by
        exact_mod_cast projectionWitness_card_le d hd
      calc
        _ ≤ (16 * (Nat.card ι : ℝ)) * (5 * (1 / 2 : ℝ) ^ (R / 4)) :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = _ := by ring

open Filter Topology

theorem tendsto_rank_mul_half_pow_quarter :
    Tendsto (fun R : ℕ => (R : ℝ) * (1 / 2 : ℝ) ^ (R / 4)) atTop (𝓝 0) := by
  have hquarter : Tendsto (fun R : ℕ => R / 4) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨4 * b, fun R hR => by omega⟩
  have h₁ := (tendsto_self_mul_const_pow_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hquarter
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp hquarter
  have h := (h₁.const_mul 4).add (h₂.const_mul 3)
  simp only [mul_zero, add_zero, Function.comp_apply] at h
  apply squeeze_zero (fun R => by positivity) _ h
  intro R
  have hR : (R : ℝ) ≤ 4 * ((R / 4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show R ≤ 4 * (R / 4) + 3 by omega)
  have hb := mul_le_mul_of_nonneg_right hR (show 0 ≤ (1 / 2 : ℝ) ^ (R / 4) by positivity)
  linarith

end Erdos1162
end M56

section M58
namespace Erdos1162

def dihedralBlock : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.centralizer {squareFlip}

private instance (g : Equiv.Perm (Fin 4)) : Decidable (g ∈ dihedralBlock) :=
  decidable_of_iff (g * squareFlip = squareFlip * g) Subgroup.mem_centralizer_singleton_iff.symm

private instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private instance : Fintype dihedralBlock :=
  inferInstanceAs (Fintype {g : Equiv.Perm (Fin 4) // g ∈ dihedralBlock})

def dihedralPairBits (g : Equiv.Perm (Fin 4)) : Multiplicative (Fin 2 → ZMod 2) :=
  Multiplicative.ofAdd ![((g 0).val / 2 : ℕ), (g 0).val + (g 2).val]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralPairBits_mul : ∀ g h : dihedralBlock,
    dihedralPairBits (g.1 * h.1) = dihedralPairBits g.1 * dihedralPairBits h.1 := by
  decide +kernel

def dihedralBlockQuotient : dihedralBlock →* Multiplicative (Fin 2 → ZMod 2) where
  toFun g := dihedralPairBits g.1
  map_one' := by decide +kernel
  map_mul' := dihedralPairBits_mul

set_option maxRecDepth 4000 in
theorem dihedralBlockQuotient_surjective : Function.Surjective dihedralBlockQuotient := by
  change ∀ x : Fin 2 → ZMod 2, ∃ g : dihedralBlock, dihedralPairBits g.1 = Multiplicative.ofAdd x
  decide +kernel

set_option maxRecDepth 4000 in
theorem dihedralBlock_transitive : ∀ x y : Fin 4, ∃ g : dihedralBlock, g.1 x = y := by
  decide +kernel

theorem dihedralBlockQuotient_card_ker : Nat.card dihedralBlockQuotient.ker = 2 := by
  have h := dihedralBlockQuotient.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr dihedralBlockQuotient_surjective] at h
  have hcard := card_profileOrbitNormalizer (0 : Fin 6)
  change Nat.card dihedralBlock = 8 at hcard
  rw [hcard] at h
  have ht : Nat.card (⊤ : Subgroup (Multiplicative (Fin 2 → ZMod 2))) = 4 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv]
    change Nat.card (Fin 2 → ZMod 2) = 4
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rw [ht] at h
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem dihedralBlock_normalizer : Subgroup.normalizer (dihedralBlock : Set _) = dihedralBlock := by
  ext g
  rw [Subgroup.mem_normalizer_iff]
  revert g
  change ∀ g : Equiv.Perm (Fin 4), (∀ h : Equiv.Perm (Fin 4), h ∈ dihedralBlock ↔
    g * h * g⁻¹ ∈ dihedralBlock) ↔ g ∈ dihedralBlock
  decide +kernel

end Erdos1162
end M58

section M59
namespace Erdos1162.ExtraspecialBlock

abbrev Bit := ZMod 2
abbrev Plane := Bit × Bit
abbrev Point := Plane × Bit
abbrev Q := Plane × Plane

def dot (v x : Plane) : Bit := v.1 * x.1 + v.2 * x.2

def perm (q : Q) (w : Bit) : Equiv.Perm Point where
  toFun p := (p.1 + q.1, p.2 + dot q.2 p.1 + w)
  invFun p := (p.1 - q.1, p.2 - dot q.2 (p.1 - q.1) - w)
  left_inv p := by
    apply Prod.ext <;> dsimp <;> (try simp)
    abel
  right_inv p := by
    apply Prod.ext <;> dsimp <;> (try simp)
    abel

theorem perm_apply (q : Q) (w : Bit) (p : Point) :
    perm q w p = (p.1 + q.1, p.2 + (q.2.1 * p.1.1 + q.2.2 * p.1.2) + w) := rfl

@[simp] theorem perm_zero : perm 0 0 = 1 := by
  ext p <;> simp [perm_apply]

theorem perm_mul (a b : Q) (w z : Bit) :
    perm a w * perm b z = perm (a + b) (w + z + dot a.2 b.1) := by
  ext p <;> simp [Equiv.Perm.mul_apply, perm_apply, dot] <;> ring

private theorem parameters_eq {a b : Q} {w z : Bit} (he : perm a w = perm b z) :
    a = b ∧ w = z := by
  have h₀ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (0 : Point)
  have h₁ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (((1, 0), 0) : Point)
  have h₂ := DFunLike.congr_fun (f := perm a w) (g := perm b z) he (((0, 1), 0) : Point)
  simp [perm_apply] at h₀ h₁ h₂
  exact ⟨Prod.ext h₀.1 (Prod.ext (add_right_cancel (h₀.2 ▸ h₁.2))
    (add_right_cancel (h₀.2 ▸ h₂.2))), h₀.2⟩

def block : Subgroup (Equiv.Perm Point) where
  carrier := {g | ∃ q w, perm q w = g}
  one_mem' := ⟨0, 0, perm_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, w, rfl⟩ ⟨b, z, rfl⟩
    exact ⟨_, _, (perm_mul a b w z).symm⟩
  inv_mem' := by
    rintro _ ⟨a, w, rfl⟩
    refine ⟨-a, -w - dot a.2 (-a).1, ?_⟩
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [perm_mul, add_neg_cancel, show w + (-w - dot a.2 (-a).1) + dot a.2 (-a).1 = 0
      by abel, perm_zero]

theorem mem_block_iff {g : Equiv.Perm Point} :
    g ∈ block ↔ ∃ q w, perm q w = g := Iff.rfl

def element (q : Q) (w : Bit) : block := ⟨perm q w, q, w, rfl⟩

theorem element_mul (a b : Q) (w z : Bit) :
    element a w * element b z = element (a + b) (w + z + dot a.2 b.1) :=
  Subtype.ext (perm_mul _ _ _ _)

noncomputable def coordinates : (Q × Bit) ≃ block := Equiv.ofBijective
  (fun p => element p.1 p.2) ⟨by
    rintro ⟨a,w⟩ ⟨b,z⟩ h
    obtain ⟨rfl,rfl⟩ := parameters_eq (congrArg Subtype.val h)
    rfl, by
    rintro ⟨g,a,w,rfl⟩
    exact ⟨(a,w), rfl⟩⟩

@[simp] theorem coordinates_element (a : Q) (w : Bit) :
    coordinates.symm (element a w) = (a, w) := coordinates.symm_apply_apply (a, w)

theorem card_block : Nat.card block = 32 := by
  rw [← Nat.card_congr coordinates, Nat.card_eq_fintype_card]
  decide

def flip : Equiv.Perm Point := perm 0 1

theorem flip_apply (p : Point) : flip p = (p.1, p.2 + 1) := by simp [flip, perm_apply]

theorem flip_mem : flip ∈ block := ⟨0, 1, rfl⟩

theorem flip_ne_one : flip ≠ 1 := by
  intro h
  exact one_ne_zero ((parameters_eq (h.trans perm_zero.symm)).2)

theorem flip_commute_of_mem {g : Equiv.Perm Point} (hg : g ∈ block) : Commute flip g := by
  obtain ⟨a, w, rfl⟩ := hg
  simp [Commute, SemiconjBy, flip, perm_mul, dot, add_comm]

theorem central_eq_one_or_flip {g : Equiv.Perm Point} (hg : g ∈ block)
    (hc : ∀ h ∈ block, Commute g h) : g = 1 ∨ g = flip := by
  obtain ⟨a, w, rfl⟩ := hg
  have hcentral : ∀ b : Q, dot a.2 b.1 = dot b.2 a.1 := by
    intro b
    have h := (hc (perm b 0) ⟨b, 0, rfl⟩).eq
    rw [perm_mul, perm_mul] at h
    simpa using (parameters_eq h).2
  have htest : ∀ x : Q, (∀ b : Q, dot x.2 b.1 = dot b.2 x.1) ↔ x = 0 := by decide
  obtain rfl := (htest a).1 hcentral
  have hw : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
  rcases hw w with rfl | rfl
  · exact Or.inl perm_zero
  · exact Or.inr rfl

def vector (a : Q) : Fin 4 → Bit := ![a.1.1, a.1.2, a.2.1, a.2.2]

theorem vector_surjective : Function.Surjective vector := by
  intro v
  use ((v 0, v 1), (v 2, v 3))
  funext i
  fin_cases i <;> rfl

noncomputable def quotient : block →* Multiplicative (Fin 4 → Bit) where
  toFun g := Multiplicative.ofAdd (vector (coordinates.symm g).1)
  map_one' := by
    have h1 : (1 : block) = element 0 0 := Subtype.ext perm_zero.symm
    rw [h1, coordinates_element]
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl
  map_mul' g h := by
    obtain ⟨⟨a, w⟩, rfl⟩ := coordinates.surjective g
    obtain ⟨⟨b, z⟩, rfl⟩ := coordinates.surjective h
    change Multiplicative.ofAdd (vector (coordinates.symm (element a w * element b z)).1) =
      Multiplicative.ofAdd (vector (coordinates.symm (element a w)).1) *
        Multiplicative.ofAdd (vector (coordinates.symm (element b z)).1)
    rw [element_mul, coordinates_element, coordinates_element, coordinates_element]
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> rfl

@[simp] theorem quotient_element (a : Q) (w : Bit) :
    quotient (element a w) = Multiplicative.ofAdd (vector a) := by
  change Multiplicative.ofAdd (vector (coordinates.symm (element a w)).1) = _
  rw [coordinates_element]

theorem quotient_surjective : Function.Surjective quotient := by
  intro v
  obtain ⟨a, ha⟩ := vector_surjective v.toAdd
  exact ⟨element a 0, (quotient_element a 0).trans (congrArg Multiplicative.ofAdd ha)⟩

theorem quotient_ker_eq_center : quotient.ker = Subgroup.center block := by
  ext g
  obtain ⟨⟨a,w⟩, rfl⟩ := coordinates.surjective g
  change element a w ∈ quotient.ker ↔ _
  rw [MonoidHom.mem_ker, quotient_element, Subgroup.mem_center_iff]
  constructor
  · intro h
    have hvec : vector a = 0 := congrArg Multiplicative.toAdd h
    have ha : a = 0 := Prod.ext (Prod.ext (congrFun hvec 0) (congrFun hvec 1))
      (Prod.ext (congrFun hvec 2) (congrFun hvec 3))
    subst a
    rintro ⟨g,b,z,rfl⟩
    apply Subtype.ext
    change perm b z * perm 0 w = perm 0 w * perm b z
    simp [perm_mul, dot, add_comm]
  · intro h
    have hc : ∀ g ∈ block, Commute (perm a w) g := by
      intro g hg
      exact (congrArg Subtype.val (h ⟨g, hg⟩)).symm
    rcases central_eq_one_or_flip (element a w).2 hc with hone | hflip
    · obtain rfl := (parameters_eq (hone.trans perm_zero.symm)).1
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl
    · obtain rfl := (parameters_eq hflip).1
      apply Multiplicative.toAdd.injective
      funext i
      fin_cases i <;> rfl

theorem block_transitive (x y : Point) : ∃ g : block, g.1 x = y := by
  refine ⟨element (y.1 - x.1, 0) (y.2 - x.2), ?_⟩
  change perm _ _ _ = _
  simp [perm_apply]

def label : Point ≃ Fin 8 :=
  ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

theorem label_flip : label.permCongrHom flip = octetFlip := by
  ext i
  fin_cases i <;> decide

def finBlock : Subgroup (Equiv.Perm (Fin 8)) := block.map label.permCongrHom.toMonoidHom

def relabel : block ≃* finBlock := label.permCongrHom.subgroupMap block

noncomputable def finQuotient : finBlock →* Multiplicative (Fin 4 → Bit) :=
  quotient.comp relabel.symm.toMonoidHom

theorem finQuotient_surjective : Function.Surjective finQuotient :=
  quotient_surjective.comp relabel.symm.surjective

theorem card_finQuotient_ker : Nat.card finQuotient.ker = 2 := by
  have hcard := finQuotient.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr finQuotient_surjective,
    Subgroup.card_top, ← Nat.card_congr relabel.toEquiv, card_block] at hcard
  have hdim : Nat.card (Multiplicative (Fin 4 → Bit)) = 16 := by
    change Nat.card (Fin 4 → Bit) = _
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hdim] at hcard
  omega

theorem finBlock_transitive (x y : Fin 8) : ∃ g : finBlock, g.1 x = y := by
  obtain ⟨g, h⟩ := block_transitive (label.symm x) (label.symm y)
  exact ⟨relabel g, (congrArg label h).trans (label.apply_symm_apply y)⟩

end Erdos1162.ExtraspecialBlock
end M59

section M78
open MulAction
open scoped Pointwise

namespace Erdos1162

structure Transversal (A : Type*) {X : Type*} [Group A] [MulAction A X] (x₀ : X) where

  toFun : X → A

  apply_smul : ∀ x, toFun x • x₀ = x

  apply_base : toFun x₀ = 1

namespace Transversal

variable {A X : Type*} [Group A] [MulAction A X] {x₀ : X}

instance instCoeFun : CoeFun (Transversal A x₀) fun _ => X → A :=
  ⟨toFun⟩

@[simp] theorem apply_smul_eq (t : Transversal A x₀) (x : X) : t x • x₀ = x := t.apply_smul x
@[simp] theorem apply_base_eq (t : Transversal A x₀) : t x₀ = 1 := t.apply_base

instance nonempty [IsPretransitive A X] : Nonempty (Transversal A x₀) := by
  classical
  refine ⟨⟨fun x => if x = x₀ then 1 else (exists_smul_eq A x₀ x).choose, fun x => ?_,
    ite_eq_left rfl⟩⟩
  by_cases h : x = x₀
  · rw [ite_eq_left h, one_smul, h]
  · rw [ite_eq_right h]
    exact (exists_smul_eq A x₀ x).choose_spec

end Transversal

namespace LabelledBlockSystem

variable {A Ω X : Type*} [Group A] [MulAction A Ω] [MulAction A X]
  (S : LabelledBlockSystem A Ω X) (g : Transversal A S.baseLabel)

def pointEquiv : S.baseBlock × X ≃ Ω where
  toFun p := g p.2 • (p.1 : Ω)
  invFun ω := (⟨(g (S.blockMap ω))⁻¹ • ω, by
    rw [S.mem_baseBlock_iff, map_smul, inv_smul_eq_iff, g.apply_smul]⟩, S.blockMap ω)
  left_inv := by
    rintro ⟨⟨ω, hω⟩, x⟩
    have hx : S.blockMap (g x • ω) = x := by
      rw [map_smul, S.mem_baseBlock_iff.mp hω, g.apply_smul]
    refine Prod.ext (Subtype.ext ?_) hx
    simp only [hx, inv_smul_smul]
  right_inv ω := smul_inv_smul _ ω

@[simp]
theorem pointEquiv_eq_smul (p : S.baseBlock × X) : S.pointEquiv g p = g p.2 • (p.1 : Ω) :=
  rfl

theorem pointEquiv_apply_baseLabel (ω : S.baseBlock) : S.pointEquiv g (ω, S.baseLabel) = ω := by
  simp

@[simp]
theorem blockMap_pointEquiv (p : S.baseBlock × X) : S.blockMap (S.pointEquiv g p) = p.2 := by
  rw [pointEquiv_eq_smul, map_smul, S.mem_baseBlock_iff.mp p.1.2, g.apply_smul]

@[simp]
theorem coe_pointEquiv_symm_apply_fst (ω : Ω) :
    (((S.pointEquiv g).symm ω).1 : Ω) = (g (S.blockMap ω))⁻¹ • ω :=
  rfl

@[simp]
theorem pointEquiv_symm_apply_snd (ω : Ω) : ((S.pointEquiv g).symm ω).2 = S.blockMap ω :=
  rfl

theorem card_baseBlock_mul_card [IsPretransitive A X] :
    Nat.card S.baseBlock * Nat.card X = Nat.card Ω := by
  obtain ⟨g⟩ : Nonempty (Transversal A S.baseLabel) := inferInstance
  rw [← Nat.card_prod, Nat.card_congr (S.pointEquiv g)]

theorem inv_mul_mul_mem_stabilizer_baseBlock (a : A) (x : X) :
    (g x)⁻¹ * a * g (a⁻¹ • x) ∈ stabilizer A S.baseBlock :=
  S.mem_stabilizer_baseBlock_of_smul_eq (by
    rw [mul_smul, mul_smul, g.apply_smul, smul_inv_smul, inv_smul_eq_iff, g.apply_smul])

theorem inv_mul_mul_mem_stabilizer_baseBlock_of_smul_eq {a : A} {x : X} (hax : a • x = x) :
    (g x)⁻¹ * a * g x ∈ stabilizer A S.baseBlock :=
  S.mem_stabilizer_baseBlock_of_smul_eq (by
    rw [mul_smul, mul_smul, g.apply_smul, hax, inv_smul_eq_iff, g.apply_smul])

def imprimitiveEmbedding : A →* WreathProduct (inducedGroup (stabilizer A S.baseBlock) S.baseBlock)
    (inducedGroup A X) X where
  toFun a := ⟨fun x => toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock g a x⟩,
    toInducedGroup A X a⟩
  map_one' := by
    refine WreathProduct.ext (fun x => ?_) (map_one _)
    rw [WreathProduct.one_left_apply, ← map_one (toInducedGroup _ _)]
    ext
    simp
  map_mul' a b := by
    refine WreathProduct.ext (fun x => ?_) (map_mul _ a b)
    rw [WreathProduct.mul_left_apply, ← map_mul]
    ext
    simp [mul_assoc, mul_smul, ← map_inv]

@[simp]
theorem imprimitiveEmbedding_right (a : A) :
    (S.imprimitiveEmbedding g a).right = toInducedGroup A X a :=
  rfl

theorem blockProjection_comp_imprimitiveEmbedding :
    WreathProduct.blockProjection.comp (S.imprimitiveEmbedding g) = toInducedGroup A X :=
  rfl

theorem imprimitiveEmbedding_left_apply (a : A) (x : X) :
    (S.imprimitiveEmbedding g a).left x =
      toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock g a x⟩ :=
  rfl

theorem pointEquiv_imprimitiveEmbedding_smul (a : A) (p : S.baseBlock × X) :
    S.pointEquiv g (S.imprimitiveEmbedding g a • p) = a • S.pointEquiv g p := by
  obtain ⟨ω, x⟩ := p
  simp [imprimitiveEmbedding_left_apply, mul_smul]

theorem eq_imprimitiveEmbedding [Nonempty Ω] {a : A}
    {w : WreathProduct (inducedGroup (stabilizer A S.baseBlock) S.baseBlock) (inducedGroup A X) X}
    (hw : ∀ p, S.pointEquiv g (w • p) = a • S.pointEquiv g p) : w = S.imprimitiveEmbedding g a := by
  have : Nonempty S.baseBlock := ⟨((S.pointEquiv g).symm (Classical.arbitrary Ω)).1⟩
  refine FaithfulSMul.eq_of_smul_eq_smul fun p => (S.pointEquiv g).injective ?_
  rw [hw, pointEquiv_imprimitiveEmbedding_smul]

theorem imprimitiveEmbedding_left_of_smul_eq {a : A} {x : X} (hax : a • x = x) :
    (S.imprimitiveEmbedding g a).left x =
      toInducedGroup _ _ ⟨_, S.inv_mul_mul_mem_stabilizer_baseBlock_of_smul_eq g hax⟩ := by
  have h : a⁻¹ • x = x := by rw [inv_smul_eq_iff, hax]
  rw [imprimitiveEmbedding_left_apply]
  congr 1
  ext
  simp only [h]

theorem imprimitiveEmbedding_left_baseLabel {a : A} (ha : a • S.baseLabel = S.baseLabel) :
    (S.imprimitiveEmbedding g a).left S.baseLabel =
      toInducedGroup _ _ ⟨a, S.mem_stabilizer_baseBlock_of_smul_eq ha⟩ := by
  rw [S.imprimitiveEmbedding_left_of_smul_eq g ha]
  congr 1
  ext
  simp

theorem surjectiveOnBlockStabilizers_imprimitiveEmbedding :
    WreathProduct.SurjectiveOnBlockStabilizers (S.imprimitiveEmbedding g) := by
  intro x ℓ
  obtain ⟨s, rfl⟩ := toInducedGroup_surjective ℓ
  rcases S.baseBlock.eq_empty_or_nonempty with h | ⟨ω, hω⟩
  · have : IsEmpty S.baseBlock := Set.isEmpty_coe_sort.mpr h
    exact ⟨⟨1, by simp⟩, Subsingleton.elim _ _⟩
  · have hs : (s : A) • S.baseLabel = S.baseLabel := by
      have hsω := Set.smul_mem_smul_set (a := (s : A)) hω
      rw [mem_stabilizer_iff.mp s.2, S.mem_baseBlock_iff] at hsω
      rw [S.mem_baseBlock_iff] at hω
      rw [← hω, ← map_smul, hsω, hω]
    have hax : (g x * s * (g x)⁻¹) • x = x := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff.mpr (g.apply_smul x).symm, hs, g.apply_smul]
    refine ⟨⟨g x * s * (g x)⁻¹, hax⟩, ?_⟩
    rw [WreathProduct.blockCoordinate_apply, S.imprimitiveEmbedding_left_of_smul_eq g hax]
    congr 1
    ext
    simp [mul_assoc]

theorem imprimitiveEmbedding_injective [FaithfulSMul A Ω] :
    Function.Injective (S.imprimitiveEmbedding g) := by
  intro a a' h
  refine FaithfulSMul.eq_of_smul_eq_smul fun ω : Ω => ?_
  obtain ⟨p, rfl⟩ := (S.pointEquiv g).surjective ω
  rw [← pointEquiv_imprimitiveEmbedding_smul, h, pointEquiv_imprimitiveEmbedding_smul]

end LabelledBlockSystem

variable {A Ω : Type*} [Group A] [MulAction A Ω] [IsPretransitive A Ω] {B : Set Ω}

theorem card_mul_card_blockSystem (hB : IsBlock A B) (hne : B.Nonempty) :
    Nat.card B * Nat.card (blockSystem A B) = Nat.card Ω :=
  (canonicalLabelling hB hne).card_baseBlock_mul_card

end Erdos1162
end M78

section M86
open Equiv MulAction

namespace Erdos1162

variable {X : Type*}

private theorem zpow_eq_zpow_of_intCast_eq {p : ℕ} {c : Perm X} (hcp : c ^ p = 1) {m n : ℤ}
    (h : (m : ZMod p) = n) : c ^ m = c ^ n := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n p).mp h
  rw [sub_eq_iff_eq_add'.mp hk, zpow_add, zpow_mul, zpow_natCast, hcp, one_zpow, mul_one]

theorem bijective_zpow_cast_apply {p : ℕ} {I : Type*} {c : Perm X} {t : I → X}
    (hcp : c ^ p = 1) (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
    (ht : Function.Bijective fun i =>
      (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X)) :
    Function.Bijective fun y : I × ZMod p => (c ^ (y.2.cast : ℤ)) (t y.1) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    dsimp only at h

    have hij : i = j := ht.1 (Quotient.eq''.mpr (mem_orbit_zpowers_iff.mpr
      ⟨-(a.cast : ℤ) + b.cast, by rw [zpow_add, Perm.mul_apply, ← h, ← Perm.mul_apply,
        ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩))
    rw [hij] at h

    have hab : ((b.cast - a.cast : ℤ) : ZMod p) = 0 := by
      by_contra hne
      apply hfree _ hne ((c ^ (a.cast : ℤ)) (t j))
      rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel, h]
    rw [Int.cast_sub, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, sub_eq_zero] at hab
    rw [hij, hab]
  · intro x
    obtain ⟨i, hi⟩ := ht.2 (Quotient.mk'' x)
    obtain ⟨n, hn⟩ := mem_orbit_zpowers_iff.mp (Quotient.eq''.mp hi)
    refine ⟨(i, ((-n : ℤ) : ZMod p)), ?_⟩
    dsimp only
    rw [zpow_eq_zpow_of_intCast_eq hcp (ZMod.intCast_zmod_cast ((-n : ℤ) : ZMod p)), ← hn,
      ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]

namespace CyclicBlockCoordinates

variable {U : Subgroup (Perm X)} {p : ℕ} {I : Type*}

noncomputable def ofCyclicSymmetry (c : Perm X) (t : I → X)
    (hc : c ∈ Subgroup.centralizer (U : Set (Perm X))) (hcp : c ^ p = 1)
    (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
    (ht : Function.Bijective fun i =>
      (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X)) :
    CyclicBlockCoordinates U p I where
  coordinateEquiv := Equiv.ofBijective _ (bijective_zpow_cast_apply hcp hfree ht)
  exists_apply_coordinateEquiv u hu := by
    let e := Equiv.ofBijective _ (bijective_zpow_cast_apply hcp hfree ht)
    refine ⟨fun i => (e.symm (u (t i))).1, fun i => (e.symm (u (t i))).2, fun i a => ?_⟩
    obtain ⟨⟨j, b⟩, hjb⟩ : ∃ y, e.symm (u (t i)) = y := ⟨_, rfl⟩
    have hti : u (t i) = (c ^ (b.cast : ℤ)) (t j) := e.symm_apply_eq.mp hjb
    show u ((c ^ (a.cast : ℤ)) (t i)) =
      (c ^ ((a + (e.symm (u (t i))).2).cast : ℤ)) (t (e.symm (u (t i))).1)
    have hcomm : Commute u c := Subgroup.mem_centralizer_iff.mp hc u hu
    rw [hjb, ← Perm.mul_apply, (hcomm.zpow_right _).eq, Perm.mul_apply, hti, ← Perm.mul_apply,
      ← zpow_add]
    congr 1
    apply zpow_eq_zpow_of_intCast_eq hcp
    rw [Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]

section ofCyclicSymmetry

variable (c : Perm X) (t : I → X) (hc : c ∈ Subgroup.centralizer (U : Set (Perm X)))
  (hcp : c ^ p = 1) (hfree : ∀ n : ℤ, (n : ZMod p) ≠ 0 → ∀ x, (c ^ n) x ≠ x)
  (ht : Function.Bijective fun i =>
    (Quotient.mk'' (t i) : orbitRel.Quotient (Subgroup.zpowers c) X))

theorem ofCyclicSymmetry_coordinateEquiv (i : I) (a : ZMod p) :
    (ofCyclicSymmetry c t hc hcp hfree ht).coordinateEquiv (i, a) = (c ^ (a.cast : ℤ)) (t i) :=
  rfl

theorem ofCyclicSymmetry_cyclicSymmetry :
    (ofCyclicSymmetry c t hc hcp hfree ht).cyclicSymmetry = c := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := (ofCyclicSymmetry c t hc hcp hfree ht).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, ofCyclicSymmetry_coordinateEquiv,
    ofCyclicSymmetry_coordinateEquiv, ← Perm.mul_apply, ← zpow_one_add]
  congr 1
  apply zpow_eq_zpow_of_intCast_eq hcp
  rw [Int.cast_add, Int.cast_one, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, add_comm]

theorem ofCyclicSymmetry_basePoint : (ofCyclicSymmetry c t hc hcp hfree ht).basePoint = t := by
  funext i
  show (c ^ ((0 : ZMod p).cast : ℤ)) (t i) = t i
  rw [ZMod.cast_zero, zpow_zero, Perm.one_apply]

end ofCyclicSymmetry

end CyclicBlockCoordinates

variable {U : Subgroup (Perm X)}

theorem eq_one_of_mem_centralizer_of_apply_eq (hU : IsPretransitive U X) {c : Perm X}
    (hc : c ∈ Subgroup.centralizer (U : Set (Perm X))) {x : X} (hx : c x = x) : c = 1 := by
  ext y
  obtain ⟨u, rfl⟩ := hU.exists_smul_eq x y
  show c ((u : Perm X) x) = (u : Perm X) x
  rw [← Perm.mul_apply, ← Subgroup.mem_centralizer_iff.mp hc u u.2, Perm.mul_apply, hx]

private theorem coe_mem_centralizer_of_mem_center {z : U} (hz : z ∈ Subgroup.center U) :
    (z : Perm X) ∈ Subgroup.centralizer (U : Set (Perm X)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨u, hu⟩)

theorem zpow_eq_one_of_mem_center_of_apply_eq (hU : IsPretransitive U X) {z : U}
    (hz : z ∈ Subgroup.center U) (m : ℤ) {x : X} (hx : ((z : Perm X) ^ m) x = x) :
    z ^ m = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_zpow, Subgroup.coe_one]
  exact eq_one_of_mem_centralizer_of_apply_eq hU
    (Subgroup.zpow_mem _ (coe_mem_centralizer_of_mem_center hz) m) hx

theorem apply_ne_of_mem_center (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U)
    (hz1 : z ≠ 1) (x : X) : (z : Perm X) x ≠ x := fun hx =>
  hz1 (Subtype.ext (eq_one_of_mem_centralizer_of_apply_eq hU
    (coe_mem_centralizer_of_mem_center hz) hx))

namespace CyclicBlockCoordinates

variable {p : ℕ}

noncomputable def ofCenter (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U)
    (hzp : orderOf z = p) (t : orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X → X)
    (ht : ∀ q, Quotient.mk'' (t q) = q) :
    CyclicBlockCoordinates U p (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) :=
  ofCyclicSymmetry (z : Perm X) t (by exact coe_mem_centralizer_of_mem_center hz)
    (by rw [← hzp, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one _)
    (by
      intro n hn x hx
      apply hn
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hzp, orderOf_dvd_iff_zpow_eq_one]
      exact zpow_eq_one_of_mem_center_of_apply_eq hU hz n hx)
    (by
      refine ⟨fun q q' h => ?_, fun q => ⟨q, ht q⟩⟩
      simpa only [ht] using h)

section ofCenter

variable (hU : IsPretransitive U X) {z : U} (hz : z ∈ Subgroup.center U) (hzp : orderOf z = p)
  (t : orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X → X)
  (ht : ∀ q, Quotient.mk'' (t q) = q)

theorem ofCenter_cyclicSymmetry : (ofCenter hU hz hzp t ht).cyclicSymmetry = (z : Perm X) :=
  ofCyclicSymmetry_cyclicSymmetry ..

theorem ofCenter_basePoint : (ofCenter hU hz hzp t ht).basePoint = t :=
  ofCyclicSymmetry_basePoint ..

theorem ofCenter_coordinateEquiv_symm_fst (x : X) :
    ((ofCenter hU hz hzp t ht).coordinateEquiv.symm x).1 = Quotient.mk'' x := by
  obtain ⟨⟨q, a⟩, rfl⟩ := (ofCenter hU hz hzp t ht).coordinateEquiv.surjective x
  rw [Equiv.symm_apply_apply]
  show q = Quotient.mk'' (((z : Perm X) ^ (a.cast : ℤ)) (t q))
  exact (ht q).symm.trans
    (Quotient.eq''.mpr (mem_orbit_symm.mp (mem_orbit_zpowers_iff.mpr ⟨_, rfl⟩)))

theorem ofCenter_blockPerm_mk (u : U) (x : X) :
    (ofCenter hU hz hzp t ht).blockPerm u (Quotient.mk'' x) = Quotient.mk'' ((u : Perm X) x) := by
  rw [← ofCenter_coordinateEquiv_symm_fst hU hz hzp t ht x,
    ← ofCenter_coordinateEquiv_symm_fst hU hz hzp t ht ((u : Perm X) x),
    coordinateEquiv_symm_apply]

end ofCenter

end CyclicBlockCoordinates

variable {p : ℕ}

theorem exists_central_orderOf_eq_of_isPGroup [Fact p.Prime] [Finite X] (hX : 1 < Nat.card X)
    (hU : IsPretransitive U X) (hUp : IsPGroup p U) :
    ∃ z ∈ Subgroup.center U, orderOf z = p := by

  have : Nontrivial U := by
    by_contra hU1
    rw [not_nontrivial_iff_subsingleton] at hU1
    refine hX.not_ge (Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => ?_⟩)
    obtain ⟨u, rfl⟩ := hU.exists_smul_eq x y
    rw [Subsingleton.elim u 1, one_smul]

  obtain ⟨g, hg, hg1⟩ := (Subgroup.nontrivial_iff_exists_ne_one _).mp hUp.center_nontrivial
  obtain ⟨_ | m, hm⟩ := IsPGroup.iff_orderOf.mp hUp g
  · exact absurd (orderOf_eq_one_iff.mp (by rw [hm, pow_zero])) hg1

  have hp : p.Prime := Fact.out
  refine ⟨g ^ p ^ m, Subgroup.pow_mem _ hg _, ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero m hp.ne_zero) (by rw [hm]; exact pow_dvd_pow p m.le_succ),
    hm, pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos m)]

theorem exists_cyclicBlockCoordinates_of_isPGroup [Fact p.Prime] [Finite X]
    (hX : 1 < Nat.card X) (hU : IsPretransitive U X) (hUp : IsPGroup p U) (J : Type*)
    (hJ : Nat.card J = Nat.card X / p) :
    ∃ C : CyclicBlockCoordinates U p J,
      IsPretransitive C.blockPerm.range J ∧ IsPGroup p C.blockPerm.range := by
  obtain ⟨z, hz, hzp⟩ := exists_central_orderOf_eq_of_isPGroup hX hU hUp
  let C₀ := CyclicBlockCoordinates.ofCenter hU hz hzp Quotient.out Quotient.out_eq'
  have := Finite.one_lt_card_iff_nontrivial.mp hX
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have : Nonempty (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) := ⟨Quotient.mk'' x⟩
  have hcard : Nat.card (orbitRel.Quotient (Subgroup.zpowers (z : Perm X)) X) = Nat.card J := by
    rw [hJ, C₀.card_eq, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  have : Finite J := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact Nat.card_pos.ne')
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  refine ⟨C₀.reindex e, ?_, ?_⟩
  · rw [CyclicBlockCoordinates.isPretransitive_reindex_iff]
    exact C₀.isPretransitive_range_blockPerm hU
  · exact hUp.of_surjective _ (C₀.reindex e).blockPerm.rangeRestrict_surjective

end Erdos1162
end M86

section M93
namespace Erdos1162

open MulAction Subgroup

variable {A B Y : Type*} [Group A] [Group B] [MulAction (A × B) Y]

variable (A B) in

noncomputable def cosetPairMap (y : Y) :
    orbit (A × B) y →
      (A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)) ×
        (B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B)) :=
  fun z => (orbitEquivQuotientStabilizer (A × B) y z).liftOn'
    (fun g => ((g.1 : A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)),
      (g.2 : B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B))))
    fun g g' hg => by
      rw [QuotientGroup.leftRel_apply] at hg
      exact Prod.ext (QuotientGroup.eq.mpr ⟨g⁻¹ * g', hg, rfl⟩)
        (QuotientGroup.eq.mpr ⟨g⁻¹ * g', hg, rfl⟩)

@[simp]
theorem cosetPairMap_mk_smul (y : Y) (g : A × B) :
    cosetPairMap A B y ⟨g • y, mem_orbit y g⟩ = ((g.1 : A ⧸ _), (g.2 : B ⧸ _)) := by
  have hg : orbitEquivQuotientStabilizer (A × B) y ⟨g • y, mem_orbit y g⟩ = g :=
    (Equiv.eq_symm_apply _).mp (Subtype.ext rfl)
  simp only [cosetPairMap, hg]
  rfl

theorem cosetPairMap_smul (y : Y) (g : A × B) (z : orbit (A × B) y) :
    cosetPairMap A B y (g • z) =
      (g.1 • (cosetPairMap A B y z).1, g.2 • (cosetPairMap A B y z).2) := by

  have hsymm : ∀ q : (A × B) ⧸ stabilizer (A × B) y,
      (orbitEquivQuotientStabilizer (A × B) y).symm (g • q) =
        g • (orbitEquivQuotientStabilizer (A × B) y).symm q := fun q =>
    QuotientGroup.induction_on q fun k => Subtype.ext (mul_smul g k y)
  have hz : orbitEquivQuotientStabilizer (A × B) y (g • z) =
      g • orbitEquivQuotientStabilizer (A × B) y z := by
    rw [← Equiv.eq_symm_apply, hsymm, Equiv.symm_apply_apply]

  simp only [cosetPairMap]
  rw [hz]
  generalize orbitEquivQuotientStabilizer (A × B) y z = q
  exact QuotientGroup.induction_on q fun k => rfl

theorem stabilizer_eq_prod_of_coprime (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    stabilizer (A × B) y =
      ((stabilizer (A × B) y).map (MonoidHom.fst A B)).prod
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)) :=
  (prod_map_fst_map_snd_eq_of_coprime h _).symm

theorem cosetPairMap_bijective (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    Function.Bijective (cosetPairMap A B y) := by
  constructor
  · rintro ⟨_, g, rfl⟩ ⟨_, g', rfl⟩ hgg'
    rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul] at hgg'
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hgg'
    rw [QuotientGroup.eq] at h₁ h₂

    have hmem : g⁻¹ * g' ∈ stabilizer (A × B) y := by
      rw [stabilizer_eq_prod_of_coprime h y]
      exact mem_prod.mpr ⟨h₁, h₂⟩
    rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hmem
    exact Subtype.ext hmem.symm
  · rintro ⟨qa, qb⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective qa
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
    exact ⟨⟨(a, b) • y, mem_orbit y (a, b)⟩, cosetPairMap_mk_smul y (a, b)⟩

theorem card_orbit_eq_index_mul_index_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    (y : Y) :
    Nat.card (orbit (A × B) y) =
      ((stabilizer (A × B) y).map (MonoidHom.fst A B)).index *
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)).index := by
  rw [Nat.card_congr (Equiv.ofBijective _ (cosetPairMap_bijective h y)), Nat.card_prod]
  rfl

theorem index_mul_index_eq_card_of_coprime [IsPretransitive (A × B) Y]
    (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    ((stabilizer (A × B) y).map (MonoidHom.fst A B)).index *
        ((stabilizer (A × B) y).map (MonoidHom.snd A B)).index = Nat.card Y := by
  rw [← card_orbit_eq_index_mul_index_of_coprime h y, orbit_eq_univ, Nat.card_univ]

theorem faithfulSMul_quotient_map_fst_of_coprime [IsPretransitive (A × B) Y]
    [FaithfulSMul (A × B) Y] (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    FaithfulSMul A (A ⧸ (stabilizer (A × B) y).map (MonoidHom.fst A B)) := by
  refine ⟨fun {c₁ c₂} hc => ?_⟩

  have hY : ∀ z : Y, ((c₁, 1) : A × B) • z = ((c₂, 1) : A × B) • z := by
    intro z
    obtain ⟨g, rfl⟩ := exists_smul_eq (A × B) y z
    have he : cosetPairMap A B y ⟨((c₁, 1) * g) • y, mem_orbit y _⟩ =
        cosetPairMap A B y ⟨((c₂, 1) * g) • y, mem_orbit y _⟩ := by
      rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul]
      exact Prod.ext (hc (g.1 : A ⧸ _)) rfl
    rw [← mul_smul, ← mul_smul]
    exact congrArg Subtype.val ((cosetPairMap_bijective h y).1 he)
  exact congrArg Prod.fst (eq_of_smul_eq_smul hY)

theorem faithfulSMul_quotient_map_snd_of_coprime [IsPretransitive (A × B) Y]
    [FaithfulSMul (A × B) Y] (h : (Nat.card A).Coprime (Nat.card B)) (y : Y) :
    FaithfulSMul B (B ⧸ (stabilizer (A × B) y).map (MonoidHom.snd A B)) := by
  refine ⟨fun {c₁ c₂} hc => ?_⟩

  have hY : ∀ z : Y, ((1, c₁) : A × B) • z = ((1, c₂) : A × B) • z := by
    intro z
    obtain ⟨g, rfl⟩ := exists_smul_eq (A × B) y z
    have he : cosetPairMap A B y ⟨((1, c₁) * g) • y, mem_orbit y _⟩ =
        cosetPairMap A B y ⟨((1, c₂) * g) • y, mem_orbit y _⟩ := by
      rw [cosetPairMap_mk_smul, cosetPairMap_mk_smul]
      exact Prod.ext rfl (hc (g.2 : B ⧸ _))
    rw [← mul_smul, ← mul_smul]
    exact congrArg Subtype.val ((cosetPairMap_bijective h y).1 he)
  exact congrArg Prod.snd (eq_of_smul_eq_smul hY)

end Erdos1162
end M93

section M118
namespace Erdos1162

theorem card_subgroups_surjecting_le_kernel_power {G Q : Type*} [Group G] [Finite G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {k d : ℕ} (gen : Fin k → Q)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Nat.card {U : Subgroup G // U.map f = ⊤ ∧ Group.rank U ≤ d} ≤ Nat.card f.ker^(k+d) := by
  classical
  let X := {U : Subgroup G // U.map f = ⊤ ∧ Group.rank U ≤ d}
  choose l hl using fun i => hf (gen i)
  have lift (U : X) (i : Fin k) : ∃ x ∈ U.val, f x = gen i := by
    have h : gen i ∈ U.val.map f := by rw [U.property.1]; exact Subgroup.mem_top _
    exact h
  choose b hb hfb using lift
  let B (U : X) := Subgroup.closure (Set.range (b U))
  have hB (U : X) : B U ≤ U.val :=
    (Subgroup.closure_le _).mpr (fun _ ⟨i,hi⟩ => hi ▸ hb U i)
  have himage (U : X) : (B U).map f = ⊤ := by
    change (Subgroup.closure (Set.range (b U))).map f = ⊤
    rw [MonoidHom.map_closure, ← Set.range_comp']
    have he : (fun i => f (b U i)) = gen := funext (hfb U)
    rw [he,hgen]
  choose a ha using fun U : X =>
    (exists_closure_range_eq_of_rank_le (H := U.val) U.property.2).imp fun _ h => h.1
  have haU (U : X) (i : Fin d) : a U i ∈ U.val :=
    ha U ▸ Subgroup.subset_closure ⟨i,rfl⟩
  have lift₂ (U : X) (i : Fin d) : ∃ x ∈ B U, f x = f (a U i) := by
    have h : f (a U i) ∈ (B U).map f := by rw [himage]; exact Subgroup.mem_top _
    exact h
  choose c hc hfc using lift₂
  let code (U : X) : (Fin k → f.ker) × (Fin d → f.ker) :=
    (fun i => ⟨b U i * (l i)⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hfb,hl,mul_inv_cancel]⟩,
      fun i => ⟨a U i * (c U i)⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hfc,mul_inv_cancel]⟩)
  let recover (xs : (Fin k → f.ker) × (Fin d → f.ker)) :=
    Subgroup.closure (Set.range (fun i => (xs.1 i).val * l i) ∪ Set.range (fun i => (xs.2 i).val))
  have hrecover (U : X) : recover (code U) = U.val := by
    have hfirst (i : Fin k) : b U i * (l i)⁻¹ * l i = b U i := by simp [mul_assoc]
    change Subgroup.closure (Set.range (fun i => b U i * (l i)⁻¹ * l i) ∪
      Set.range (fun i => a U i * (c U i)⁻¹)) = U.val
    simp only [hfirst]
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact hb U i
      · exact U.val.mul_mem (haU U i) (U.val.inv_mem (hB U (hc U i)))
    · rw [← ha U]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      have hl' : a U i * (c U i)⁻¹ ∈ Subgroup.closure
          (Set.range (b U) ∪ Set.range (fun j => a U j * (c U j)⁻¹)) :=
        Subgroup.subset_closure (Or.inr ⟨i,rfl⟩)
      have hr : c U i ∈ Subgroup.closure
          (Set.range (b U) ∪ Set.range (fun j => a U j * (c U j)⁻¹)) :=
        Subgroup.closure_mono Set.subset_union_left (hc U i)
      change a U i ∈ Subgroup.closure
        (Set.range (b U) ∪ Set.range (fun j => a U j * (c U j)⁻¹))
      simpa only [mul_assoc,inv_mul_cancel,mul_one] using Subgroup.mul_mem _ hl' hr
  have hi : Function.Injective code := fun U V h =>
    Subtype.ext ((hrecover U).symm.trans ((congrArg recover h).trans (hrecover V)))
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,pow_add] using Nat.card_le_card_of_injective code hi

namespace WreathProduct

variable {D Q I : Type*} [Group D] [Group Q] [MulAction Q I]

def rightHom : WreathProduct D Q I →* Q where
  toFun a := a.right
  map_one' := rfl
  map_mul' _ _ := rfl

theorem card_subgroups_surjecting_right_le_base_power [Finite D] [Finite Q] [Finite I]
    {k d : ℕ} (hRank : Group.rank Q ≤ k) :
    Nat.card {U : Subgroup (WreathProduct D Q I) //
      U.map rightHom = ⊤ ∧ Group.rank U ≤ d} ≤ Nat.card D^(Nat.card I*(k+d)) := by
  let W := WreathProduct D Q I
  let f : W →* Q := rightHom
  have hf : Function.Surjective f := fun q => ⟨⟨1,q⟩,rfl⟩
  obtain ⟨gen,hgen,-⟩ := exists_closure_range_eq_of_rank_le (H := (⊤ : Subgroup Q)) (d := k) (by
    simpa only [Group.rank_congr (Subgroup.topEquiv (G := Q))] using hRank)
  let e : f.ker ≃ (I → D) :=
    ⟨fun a => a.val.left, fun a => ⟨⟨a,1⟩,rfl⟩, fun a =>
      Subtype.ext (SemidirectProduct.ext rfl
        ((MonoidHom.mem_ker.mp a.property).symm)), fun _ => rfl⟩
  have hc : Nat.card f.ker = (Nat.card D)^(Nat.card I) := (Nat.card_congr e).trans Nat.card_fun
  simpa only [hc,pow_mul] using card_subgroups_surjecting_le_kernel_power (d := d) f hf gen hgen

end WreathProduct

end Erdos1162
end M118

noncomputable section M123
namespace Erdos1162

open Polynomial

def IsSeeds {I : Type*} {r : ℕ} (σ : Equiv.Perm I) (s : Fin r → I) : Prop :=
  ∀ i, ∃ j, ∃ n : ℕ, (σ ^ n) (s j) = i

theorem isSeeds_toPerm_iff {Q I : Type*} [Group Q] [MulAction Q I] {r : ℕ} (q : Q)
    (s : Fin r → I) :
    IsSeeds (MulAction.toPerm q) s ↔ ∀ i, ∃ j, ∃ n : ℕ, q ^ n • s j = i := by
  have hpow (n : ℕ) (x : I) : (MulAction.toPerm q ^ n) x = q ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, MulAction.toPerm_apply, pow_succ',
        mul_smul]
  simp only [IsSeeds, hpow]

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

private theorem exists_pow_apply_eq_smul (ρ : Representation k G V) (g : G) {I : Type*}
    {b : I → V} {σ : Equiv.Perm I} {a : I → k} (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, ρ g (b i) = a i • b (σ i)) (n : ℕ) (i : I) :
    ∃ c : k, c ≠ 0 ∧ (ρ g ^ n) (b i) = c • b ((σ ^ n) i) := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨a ((σ ^ n) i) * c, mul_ne_zero (ha _) hc, ?_⟩
    rw [pow_succ', Module.End.mul_apply, h, map_smul, hb, smul_smul, mul_comm c, pow_succ',
      Equiv.Perm.mul_apply]

theorem SubrepresentationsGeneratedByAtMost.of_isSeeds (ρ : Representation k G V) (g : G)
    {I : Type*} {b : I → V} (hspan : Submodule.span k (Set.range b) = ⊤) {σ : Equiv.Perm I}
    {a : I → k} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, ρ g (b i) = a i • b (σ i)) {r : ℕ}
    {s : Fin r → I} (hs : IsSeeds σ s) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  refine SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top ρ g
    (s := fun j => Module.AEval'.of (ρ g) (b (s j))) ?_
  set N := Submodule.span k[X] (Set.range fun j => Module.AEval'.of (ρ g) (b (s j)))

  have hmem (i : I) : Module.AEval'.of (ρ g) (b i) ∈ N := by
    obtain ⟨j, n, rfl⟩ := hs i
    obtain ⟨c, hc, h⟩ := exists_pow_apply_eq_smul ρ g ha hb n (s j)
    have hX : (X ^ n : k[X]) • Module.AEval'.of (ρ g) (b (s j)) ∈ N :=
      N.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Module.AEval'.X_pow_smul_of, Module.End.smul_def, h, map_smul] at hX
    have hc' := N.smul_of_tower_mem c⁻¹ hX
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hc'

  have hle : Submodule.span k (Set.range b) ≤
      (N.restrictScalars k).comap (Module.AEval'.of (ρ g)).toLinearMap :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  rw [hspan] at hle
  refine top_unique fun v _ => ?_
  have hv := hle (Submodule.mem_top (x := (Module.AEval'.of (ρ g)).symm v))
  simpa using hv

end Erdos1162
end M123

section M124
namespace Erdos1162

open WreathProduct

variable {G D Q I k V : Type*} [Group G] [Group D] [Group Q] [MulAction Q I]
  [Field k] [AddCommGroup V] [Module k V]

def wreathCoordinateRepresentation (ρ : G →* WreathProduct D Q I)
    (ℓ : Representation k D V) : Representation k G (I → V) where
  toFun a := LinearMap.pi (fun i =>
    (ℓ ((ρ a).left i)).comp (LinearMap.proj ((ρ a).right⁻¹ • i)))
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    change ℓ ((ρ 1).left i) (v ((ρ 1).right⁻¹ • i)) = v i
    simp only [map_one, SemidirectProduct.one_left, Pi.one_apply, SemidirectProduct.one_right,
      inv_one, one_smul]
    rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    funext i
    change ℓ ((ρ (a*b)).left i) (v ((ρ (a*b)).right⁻¹ • i)) =
      ℓ ((ρ a).left i) (ℓ ((ρ b).left ((ρ a).right⁻¹ • i))
        (v ((ρ b).right⁻¹ • ((ρ a).right⁻¹ • i))))
    simp only [map_mul, mul_left_apply, SemidirectProduct.mul_right, mul_inv_rev, mul_smul]
    rfl

@[simp] theorem wreathCoordinateRepresentation_apply
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (a : G) (v : I → V) (i : I) :
    wreathCoordinateRepresentation ρ ℓ a v i = ℓ ((ρ a).left i) (v ((ρ a).right⁻¹ • i)) := rfl

theorem wreathCoordinateRepresentation_single [DecidableEq I]
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (a : G) (i : I) (v : V) :
    wreathCoordinateRepresentation ρ ℓ a (Pi.single i v) =
      Pi.single ((ρ a).right • i) (ℓ ((ρ a).left ((ρ a).right • i)) v) := by
  funext j
  rw [wreathCoordinateRepresentation_apply]
  by_cases hj : j = (ρ a).right • i
  · rw [hj, inv_smul_smul, Pi.single_eq_same, Pi.single_eq_same]
  · have hne : (ρ a).right⁻¹ • j ≠ i := by
      intro he
      apply hj
      rw [← he, smul_inv_smul]
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj, map_zero]

noncomputable def wreathCoordinateDualEquiv [Fintype I] [DecidableEq I]
    (ρ : G →* WreathProduct D Q I) (ℓ : Representation k D V) :
    (wreathCoordinateRepresentation ρ ℓ).dual.Equiv (wreathCoordinateRepresentation ρ ℓ.dual) := by
  refine Representation.Equiv.mk (LinearMap.lsum k (fun _ : I => V) k).symm ?_
  intro g
  apply LinearMap.ext
  intro f
  funext i
  apply LinearMap.ext
  intro v
  change f (wreathCoordinateRepresentation ρ ℓ g⁻¹ (Pi.single i v)) =
    f (Pi.single ((ρ g).right⁻¹ • i) (ℓ (((ρ g).left i)⁻¹) v))
  rw [wreathCoordinateRepresentation_single]
  simp only [map_inv, SemidirectProduct.inv_right, inv_left_apply, smul_inv_smul]

def wreathTopHom (ρ : G →* WreathProduct D Q I) : G →* Q where
  toFun a := (ρ a).right
  map_one' := by simp
  map_mul' a b := by simp

end Erdos1162
end M124

section M155
open Equiv MulAction

namespace Erdos1162.BinaryPermutationGeneration

private theorem sub_one_isNilpotent_of_fourth {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (T : Module.End (ZMod 2) V) (hT : T^4 = 1) : IsNilpotent (T-1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · let : Subsingleton V := hV
    exact ⟨1,Subsingleton.elim _ _⟩
  · let : Nontrivial V := hV
    let : CharP (Module.End (ZMod 2) V) 2 :=
      charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective (ZMod 2) (Module.End (ZMod 2) V)) 2
    refine ⟨4,?_⟩
    change (T-1)^(2^2) = 0
    rw [sub_pow_char_pow_of_commute 2 2 (Commute.one_right T),show (2:ℕ)^2 = 4 by decide,
      hT,one_pow,sub_self]

theorem generated_le_quarter_of_semiregular_four {G I : Type*} [Group G] [Finite I]
    [MulAction G I] (g : G) (hfour : ∀ i : I, g^4 • i = i)
    (hfree : ∀ i : I, g^2 • i ≠ i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Generated G M (Nat.card I / 4) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let T : Module.End (ZMod 2) M := (shift g).restrict (fun v hv => hM g v hv)
  have hpow (n : ℕ) (v : M) (i : I) : ((T^n) v).val i = v.val ((g^n)⁻¹ • i) := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply]
      change ((T^n) v).val (g⁻¹ • i) = _
      rw [ih,pow_succ',mul_inv_rev,mul_smul]
  have hT : T^4 = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    rw [hpow]
    change v.val ((g^4)⁻¹ • i) = v.val i
    rw [← hfour ((g^4)⁻¹ • i),smul_inv_smul]
  let D := T-1
  let n := Module.finrank (ZMod 2) D.ker
  obtain ⟨a,ha⟩ := exists_span_nilpotent_iterates D (sub_one_isNilpotent_of_fourth T hT)
  let W := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val)
  have hW : W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact hM u _ (a i).property
  have hstableW (v : I → ZMod 2) (hv : v ∈ W) : shift g v ∈ W := by
    change v ∈ W.comap (shift g)
    refine (Submodule.map_le_iff_le_comap.mp ?_) hv
    change (Submodule.span (ZMod 2)
      (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val)).map (shift g) ≤ W
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨u,i⟩,rfl⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(g*u,i),?_⟩
    funext j
    simp only [shift_apply,mul_inv_rev,mul_smul]
  have htop : (⊤ : Submodule (ZMod 2) M) ≤ W.comap M.subtype := by
    rw [← ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    change ((D^j) (a i)).val ∈ W
    induction j with
    | zero =>
      rw [pow_zero,Module.End.one_apply]
      exact Submodule.subset_span ⟨(1,i),by funext j; simp⟩
    | succ j ih =>
      rw [pow_succ',Module.End.mul_apply]
      change shift g ((D^j) (a i)).val - ((D^j) (a i)).val ∈ W
      exact W.sub_mem (hstableW _ ih) ih
  have hgen : Generated G M n := by
    refine ⟨a,le_antisymm hW ?_⟩
    intro v hv
    exact htop (show (⟨v,hv⟩ : M) ∈ (⊤ : Submodule (ZMod 2) M) from trivial)
  let f : D.ker →ₗ[ZMod 2] I → ZMod 2 := M.subtype.comp D.ker.subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hmap : Function.Injective f.rangeRestrict := fun a b h =>
    hf (show f a = f b from congrArg (fun v : f.range => v.val) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective hmap
  let P := MulAction.toPermHom G I g
  have hp4 : P^4 = 1 := by
    change (MulAction.toPermHom G I g)^4 = 1
    rw [← map_pow]
    exact Equiv.ext hfour
  have hp2 (i : I) : (P^2) i ≠ i := by
    change ((MulAction.toPermHom G I g)^2) i ≠ i
    rw [← map_pow]
    exact hfree i
  have hfix (v : I → ZMod 2) (hv : v ∈ f.range) (i : I) : v (P i) = v i := by
    obtain ⟨w,rfl⟩ := hv
    have hw := w.property
    change T w.val - w.val = 0 at hw
    have he := congrArg (fun z : M => z.val (g • i)) (sub_eq_zero.mp hw)
    change w.val.val (g⁻¹ • (g • i)) = w.val.val (g • i) at he
    change w.val.val (g • i) = w.val.val i
    simpa only [inv_smul_smul] using he.symm
  exact Generated.mono hM
    (hdim.trans (finrank_le_div_four_of_semiregular_fixed P hp4 hp2 f.range hfix)) hgen

end Erdos1162.BinaryPermutationGeneration
end M155

section M156
namespace Erdos1162.BinaryTwoOrbitGeneration

open BinaryPermutationGeneration

variable {G I A B : Type*} [Group G] [MulAction G I]
  [MulAction G A] [MulAction G B]

def restrict {J K : Type*} (e : J ↪ K) : (K → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) e

theorem restrict_shift (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (g : G) (v : I → ZMod 2) :
    restrict e (shift g v) = shift g (restrict e v) := by
  funext a
  change v (g⁻¹ • e a) = v (e (g⁻¹ • a))
  rw [he]

theorem stable_map (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Stable G (M.map (restrict e)) := by
  intro g v hv
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
  exact Submodule.mem_map.mpr ⟨shift g w,hM g w hw,restrict_shift e he g w⟩

theorem stable_inf_ker (e : A ↪ I) (he : ∀ (g : G) a, e (g • a) = g • e a)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) :
    Stable G (M ⊓ LinearMap.ker (restrict e)) := by
  intro g v hv
  refine ⟨hM g v hv.1,LinearMap.mem_ker.mpr ?_⟩
  rw [restrict_shift e he,LinearMap.mem_ker.mp hv.2,map_zero]

theorem restrict_jointly_injective (eA : A ↪ I) (eB : B ↪ I)
    (hcover : ∀ i : I, i ∈ Set.range eA ∨ i ∈ Set.range eB)
    {v w : I → ZMod 2} (hA : restrict eA v = restrict eA w)
    (hB : restrict eB v = restrict eB w) : v = w := by
  funext i
  rcases hcover i with ⟨a,rfl⟩ | ⟨b,rfl⟩
  · exact congrFun hA a
  · exact congrFun hB b

private theorem span_le_map (e : A ↪ I)
    (he : ∀ (g : G) a, e (g • a) = g • e a)
    (S : Submodule (ZMod 2) (I → ZMod 2)) {d : ℕ}
    (u : Fin d → I → ZMod 2) (v : Fin d → A → ZMod 2)
    (hproj : ∀ j, restrict e (u j) = v j) (hS : ∀ (g : G) j, shift g (u j) ∈ S) :
    Submodule.span (ZMod 2) (Set.range fun gi : G × Fin d => shift gi.1 (v gi.2))
      ≤ S.map (restrict e) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨g,j⟩,rfl⟩
  exact Submodule.mem_map.mpr ⟨shift g (u j),hS g j,(restrict_shift e he g (u j)).trans
    (congrArg (shift g) (hproj j))⟩

theorem glue (eA : A ↪ I) (eB : B ↪ I)
    (hA : ∀ (g : G) a, eA (g • a) = g • eA a)
    (hB : ∀ (g : G) b, eB (g • b) = g • eB b)
    (hcover : ∀ i : I, i ∈ Set.range eA ∨ i ∈ Set.range eB)
    (M : Submodule (ZMod 2) (I → ZMod 2)) (hM : Stable G M) {a b : ℕ}
    (ha : Generated G (M.map (restrict eA)) a)
    (hb : Generated G ((M ⊓ LinearMap.ker (restrict eA)).map (restrict eB)) b) :
    Generated G M (a+b) := by
  classical
  let K := M ⊓ LinearMap.ker (restrict eA)
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have hL (j : Fin a) : ∃ x : M, restrict eA x.val = (u j).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (u j).property
    exact ⟨⟨x,hx⟩,he⟩
  have hR (j : Fin b) : ∃ x : K, restrict eB x.val = (v j).val := by
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp (v j).property
    exact ⟨⟨x,hx⟩,he⟩
  choose left hleft using hL
  choose right hright using hR
  let lifts : Fin (a+b) → M := Fin.addCases left fun j => ⟨(right j).val,(right j).property.1⟩
  let S := Submodule.span (ZMod 2) (Set.range fun gi : G × Fin (a+b) =>
    shift gi.1 (lifts gi.2).val)
  have hSM : S ≤ M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g,j⟩,rfl⟩
    exact hM g _ (lifts j).property
  have hsl (g : G) (j : Fin a) : shift g (left j).val ∈ S := by
    have hm : shift g (lifts (Fin.castAdd b j)).val ∈ S :=
      Submodule.subset_span ⟨(g,Fin.castAdd b j),rfl⟩
    simpa only [lifts,Fin.addCases_left] using hm
  have hsr (g : G) (j : Fin b) : shift g (right j).val ∈ S := by
    have hm : shift g (lifts (Fin.natAdd a j)).val ∈ S :=
      Submodule.subset_span ⟨(g,Fin.natAdd a j),rfl⟩
    simpa only [lifts,Fin.addCases_right] using hm
  have hAmap : M.map (restrict eA) ≤ S.map (restrict eA) := by
    exact hu.ge.trans (span_le_map eA hA S (fun j => (left j).val) (fun j => (u j).val) hleft hsl)
  have hBmap : K.map (restrict eB) ≤ (S ⊓ LinearMap.ker (restrict eA)).map (restrict eB) := by
    apply hv.ge.trans
    apply span_le_map eB hB _ (fun j => (right j).val) (fun j => (v j).val) hright
    intro g j
    refine ⟨hsr g j,LinearMap.mem_ker.mpr ?_⟩
    rw [restrict_shift eA hA,LinearMap.mem_ker.mp (right j).property.2,map_zero]
  refine ⟨lifts,le_antisymm hSM ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Submodule.mem_map.mp (hAmap (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have hk : x-y ∈ K :=
    ⟨M.sub_mem hx (hSM hy),LinearMap.mem_ker.mpr (by rw [map_sub,hxy,sub_self])⟩
  obtain ⟨z,hz,hzB⟩ := Submodule.mem_map.mp (hBmap (Submodule.mem_map.mpr ⟨x-y,hk,rfl⟩))
  have hzA := (LinearMap.mem_ker.mp hz.2).trans (LinearMap.mem_ker.mp hk.2).symm
  have hzxy := restrict_jointly_injective eA eB hcover hzA hzB
  have hd : x-y ∈ S := hzxy ▸ hz.1
  simpa only [sub_add_cancel] using S.add_mem hd hy

end Erdos1162.BinaryTwoOrbitGeneration
end M156

section M161
namespace Erdos1162.TreeSylowEight

abbrev Mask := BitVec 128

def maskHas (m : Mask) (g : Element) : Bool := m.getLsbD g.val.val

def maskRow (m : Mask) : Finset Element := Finset.univ.filter (fun g => maskHas m g)

@[simp] theorem mem_maskRow {m : Mask} {g : Element} : g ∈ maskRow m ↔ maskHas m g := by
  simp [maskRow]

def popcountAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if n.testBit k then 1 else 0) + popcountAux n k

def maskCard (m : Mask) : ℕ := popcountAux m.toNat 128

private theorem popcountAux_eq_card (m : Mask) (k : ℕ) (hk : k ≤ 128) :
    popcountAux m.toNat k = ((Finset.range k).filter (fun i => m.toNat.testBit i)).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [popcountAux, ih (Nat.le_of_succ_le hk), Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
    · simp

theorem maskCard_eq (m : Mask) : maskCard m = (maskRow m).card := by
  rw [maskCard, popcountAux_eq_card m 128 le_rfl, maskRow]
  refine Finset.card_bij (fun i hi => ⟨⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩⟩) ?_ ?_ ?_
  · intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩
  · intro i₁ _ i₂ _ he
    exact congrArg (fun e : Element => e.val.val) he
  · intro g hg
    exact ⟨g.val.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr g.val.isLt, (Finset.mem_filter.mp hg).2⟩, rfl⟩

def singletonMask (x : Element) : Mask := BitVec.twoPow 128 x.val.val

@[simp] theorem maskHas_singleton (x y : Element) : maskHas (singletonMask x) y ↔ x = y := by
  have h := x.val.isLt
  simp only [maskHas,singletonMask,BitVec.getLsbD_twoPow,Bool.and_eq_true,decide_eq_true_eq,h,true_and]
  exact ⟨fun he => elementLabel.injective (Fin.ext he),fun he => congrArg (fun g : Element => g.val.val) he⟩

def translatedList (g : Element) (m : Mask) : List Element → Mask
  | [] => 0
  | x :: xs => (if maskHas m x then singletonMask (g*x) else 0) ||| translatedList g m xs

theorem maskHas_translatedList (g : Element) (m : Mask) (xs : List Element) (y : Element) :
    maskHas (translatedList g m xs) y ↔ ∃ x ∈ xs, maskHas m x ∧ g*x = y := by
  induction xs with
  | nil => simp [translatedList,maskHas]
  | cons a xs ih =>
    have hb (u v : Mask) : maskHas (u ||| v) y ↔ maskHas u y ∨ maskHas v y := by
      simp [maskHas,Bool.or_eq_true]
    rw [translatedList,hb,ih]
    by_cases ha : maskHas m a
    · simp only [ha,ite_true,maskHas_singleton,List.mem_cons,exists_eq_or_imp,true_and]
    · simp only [ha,ite_false,show maskHas 0 y = false by simp [maskHas],Bool.false_eq_true,
        false_or,List.mem_cons,exists_eq_or_imp,false_and]

def translated (g : Element) (m : Mask) : Mask :=
  translatedList g m ((List.finRange 128).map Element.mk)

theorem maskHas_translated (g : Element) (m : Mask) (y : Element) :
    maskHas (translated g m) y ↔ maskHas m (g⁻¹*y) := by
  rw [translated,maskHas_translatedList]
  constructor
  · rintro ⟨x,_,hx,he⟩
    simpa only [← he,inv_mul_cancel_left] using hx
  · intro h
    exact ⟨g⁻¹*y,List.mem_map.mpr ⟨(g⁻¹*y).val,List.mem_finRange _,rfl⟩,h,by simp⟩

def closesAt (children : List Mask) (m : Mask) : Prop :=
  ∀ g : Element, maskHas m g = false → maskHas m (g*g) = true →
    (∀ x : Element, maskHas m x = true → maskHas m (g*x*g⁻¹) = true) →
    m ||| translated g m ∈ children

instance (children : List Mask) (m : Mask) : Decidable (closesAt children m) := by
  unfold closesAt
  infer_instance

theorem mask_complete_of_local (masks : List Mask) (base : (1 : Mask) ∈ masks)
    (checks : ∀ m ∈ masks, (∃ H : Subgroup Element, maskRow m = IndexTwoCensus.members H) →
      closesAt masks m) (N : Subgroup Element) :
    ∃ m ∈ masks, IndexTwoCensus.members N = maskRow m := by
  classical
  let rows := masks.toFinset.image maskRow
  have hbase : maskRow 1 = {1} := by decide +kernel
  have hbase' : ({1} : Finset Element) ∈ rows :=
    hbase ▸ Finset.mem_image.mpr ⟨1,List.mem_toFinset.mpr base,rfl⟩
  have hlocal (H : Subgroup Element) (hrow : IndexTwoCensus.members H ∈ rows) (g : Element)
      (hg0 : g ∉ IndexTwoCensus.members H) (hg2 : g*g ∈ IndexTwoCensus.members H)
      (hconj : ∀ n ∈ IndexTwoCensus.members H, g*n*g⁻¹ ∈ IndexTwoCensus.members H) :
      IndexTwoCensus.members H ∪ (IndexTwoCensus.members H).image (fun n => g*n) ∈ rows := by
    obtain ⟨m,hm,heqm⟩ := Finset.mem_image.mp hrow
    rw [← heqm] at hg0 hg2 hconj ⊢
    have hg0' : maskHas m g = false := Bool.eq_false_iff.mpr fun h => hg0 (mem_maskRow.mpr h)
    have hchild := checks m (List.mem_toFinset.mp hm) ⟨H,heqm⟩ g hg0' (mem_maskRow.mp hg2)
      (fun x hx => mem_maskRow.mp (hconj x (mem_maskRow.mpr hx)))
    have heq : maskRow (m ||| translated g m) = maskRow m ∪ (maskRow m).image (fun n => g*n) := by
      ext x
      have hb : maskHas (m ||| translated g m) x ↔ maskHas m x ∨ maskHas (translated g m) x := by
        simp [maskHas,Bool.or_eq_true]
      simp only [mem_maskRow,hb,maskHas_translated,Finset.mem_union,Finset.mem_image]
      apply or_congr_right
      exact ⟨fun h => ⟨g⁻¹*x,h,by simp⟩,
        fun ⟨y,hy,hh⟩ => by simpa only [← hh,inv_mul_cancel_left] using hy⟩
    rw [← heq]
    exact Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr hchild,rfl⟩
  obtain ⟨m,hm,he⟩ := Finset.mem_image.mp (IndexTwoCensus.complete_of_local element_isPGroup rows hbase' hlocal N)
  exact ⟨m,List.mem_toFinset.mp hm,he.symm⟩

theorem mask_complete (masks : List Mask) (base : (1 : Mask) ∈ masks)
    (checks : ∀ m ∈ masks, closesAt masks m) (N : Subgroup Element) :
    ∃ m ∈ masks, IndexTwoCensus.members N = maskRow m :=
  mask_complete_of_local masks base (fun m hm _ => checks m hm) N

end Erdos1162.TreeSylowEight
end M161

section M163
namespace Erdos1162

theorem normalGen_le_of_relativeBurnside_relIndex {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (N : Subgroup G) [N.Normal] {k : ℕ}
    (hindex : (Subgroup.normalClosure (relativeBurnsideDefects N)).relIndex N ≤ 2^k) :
    normalGenerationNumber N ≤ k := by
  classical
  let D := Subgroup.normalClosure (relativeBurnsideDefects N)
  let E := D.subgroupOf N
  let Q := N ⧸ E
  let f : N →* Q := QuotientGroup.mk' E
  have hQ : Nat.card Q ≤ 2^k := hindex
  have hr : Group.rank (⊤ : Subgroup Q) ≤ k := by
    rw [Group.rank_congr Subgroup.topEquiv]
    exact (rank_le_natLog_card Q).trans
      ((Nat.log_mono_right hQ).trans_eq (Nat.log_pow (by decide) k))
  obtain ⟨y,hy,-⟩ := exists_closure_range_eq_of_rank_le (H := (⊤ : Subgroup Q)) hr
  choose x hx using fun i => QuotientGroup.mk'_surjective E (y i)
  apply normalGen_le_of_relativeBurnside_tuple hG x
  let S := Set.range (fun i => (x i : G)) ∪ relativeBurnsideDefects N
  let J := Subgroup.normalClosure S
  have hJN : J ≤ N := Subgroup.normalClosure_le_normal
    (Set.union_subset (Set.range_subset_iff.mpr (fun i => (x i).property))
      (relativeBurnsideDefects_subset N))
  have hDJ : D ≤ J := Subgroup.normalClosure_mono Set.subset_union_right
  have hmap : (J.subgroupOf N).map f = ⊤ := by
    apply top_unique
    rw [← hy]
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨i,rfl⟩
    exact ⟨x i,Subgroup.subset_normalClosure (Or.inl ⟨i,rfl⟩),hx i⟩
  have hker : f.ker ≤ J.subgroupOf N := by
    dsimp only [f]
    rw [QuotientGroup.ker_mk']
    exact fun z hz => hDJ hz
  have hJtop : J.subgroupOf N = ⊤ := by
    rw [← Subgroup.comap_map_eq_self hker,hmap,Subgroup.comap_top]
  apply le_antisymm hJN
  intro z hz
  have hmem : (⟨z,hz⟩ : N) ∈ J.subgroupOf N := hJtop.symm ▸ Subgroup.mem_top _
  exact hmem

end Erdos1162
end M163
