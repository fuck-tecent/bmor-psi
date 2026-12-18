import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Deklan Webster. All rights reserved.
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Copyright (c) 2026 David R. MacIver. All rights reserved.
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.

Adapted from Topology by Example, DRMacIver/topology-by-example, revision
876cd3a371541e68bfd49dc624e1744d39abf647, under lean/TopologyByExample.
Deklan Webster, OpenProblems/Solutions/TbeOp0067 and its four components.
Lucas Wiman and David R. MacIver, Theorems/DowkerAlephTwo and Spaces/OmegaOne.
The constructions use the ordinal traces and walks of Carvalho and Rodrigues,
arXiv:2612.09821. Adaptations for this submission include specializing to
decreasing closed sets, proving the interval product criterion directly,
porting the ordinal and topological arguments to 4.36.0 and combining the files.

Statement adapted from The Formal Conjectures Authors, Apache-2.0,
Open Problems in Topology II, Chapter 27, Problem 489.
-/

namespace TopologyByExample

open Set Topology Filter

private def Shrink (X : Type) [TopologicalSpace X] : Prop :=
  ∀ F : ℕ → Set X, (∀ n, IsClosed (F n)) → Antitone F → (⋂ n, F n) = ∅ →
    ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (∀ n, F n ⊆ U n) ∧ (⋂ n, U n) = ∅

private def SeparableWitness : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    (NormalSpace X ∧ T1Space X ∧ ¬ Shrink X) ∧ TopologicalSpace.SeparableSpace X

private theorem closedShrink {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedEmbedding f) (hy : Shrink Y) : Shrink X := by
  intro F hc ha hn
  have he : (⋂ n, f '' F n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨x, _, rfl⟩ := mem_iInter.mp hy 0
    have hx : x ∈ ⋂ n, F n := mem_iInter.mpr fun n =>
      (hf.injective.mem_set_image.mp (mem_iInter.mp hy n))
    rw [hn] at hx
    exact hx
  obtain ⟨U,ho,hsub,hU⟩ := hy (fun n => f '' F n)
    (fun n => hf.isClosedMap _ (hc n)) (fun _ _ h => image_mono (ha h)) he
  exact ⟨fun n => f ⁻¹' U n, fun n => (ho n).preimage hf.continuous,
    fun n => image_subset_iff.mp (hsub n), by rw [← preimage_iInter, hU, preimage_empty]⟩

private theorem shrinkOfNormal {X : Type} [TopologicalSpace X]
    [NormalSpace (X × unitInterval)] : Shrink X := by
  intro F hc ha hn
  obtain ⟨t, ht, hpos, lim⟩ := exists_seq_strictAnti_tendsto' (show (0 : unitInterval) < 1 by exact zero_lt_one)
  let S : Set (X × unitInterval) := {p | ∃ n, p.1 ∈ F n ∧ p.2 = t n}
  let B : Set (X × unitInterval) := Prod.snd ⁻¹' {0}
  have sep : Disjoint (closure S) B := by
    refine disjoint_left.mpr ?_
    rintro ⟨x,s⟩ hs (hz : s = 0)
    subst s
    obtain ⟨n, hx⟩ := not_forall.mp (fun h => (show x ∉ ⋂ n, F n by rw [hn]; exact notMem_empty _)
      (mem_iInter.mpr h))
    obtain ⟨p, ⟨h1,h2⟩, i, hp, hi⟩ := mem_closure_iff.mp hs
      ((F n)ᶜ ×ˢ Iio (t n)) ((hc n).isOpen_compl.prod isOpen_Iio) ⟨hx,(hpos n).1⟩
    have hlt : t i < t n := hi ▸ (show p.2 < t n from h2)
    have hni : n < i := lt_of_not_ge fun h => hlt.not_ge (ht.antitone h)
    exact h1 (ha hni.le hp)
  obtain ⟨U, V, ho, hv, hS, hB, dis⟩ := normal_separation isClosed_closure
    (isClosed_singleton.preimage continuous_snd) sep
  refine ⟨fun n => (fun x => (x,t n)) ⁻¹' U,
    fun n => ho.preimage (continuous_id.prodMk continuous_const),
    fun n x hx => hS (subset_closure (show (x,t n) ∈ S from ⟨n,hx,rfl⟩)), ?_⟩
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have hl : Tendsto (fun n => (x,t n)) atTop (𝓝 (x,0)) := tendsto_const_nhds.prodMk_nhds lim
  obtain ⟨n, hn⟩ := (hl.eventually (hv.eventually_mem (hB (show (x,0) ∈ B from rfl)))).exists
  exact disjoint_left.mp dis (mem_iInter.mp hx n) hn

end TopologyByExample

-- Order facts for the countable ordinals
noncomputable section

open Filter Set Topology TopologicalSpace Order
open scoped Ordinal

namespace TopologyByExample

def OmegaOne : Type := (ω₁ : Ordinal.{0}).ToType

namespace OmegaOne

noncomputable instance : LinearOrder OmegaOne :=
  inferInstanceAs (LinearOrder (ω₁ : Ordinal.{0}).ToType)

instance : WellFoundedLT OmegaOne :=
  inferInstanceAs (WellFoundedLT (ω₁ : Ordinal.{0}).ToType)

noncomputable def mk : Set.Iio (ω₁ : Ordinal.{0}) ≃o OmegaOne :=
  Ordinal.ToType.mk

noncomputable def toOrd (x : OmegaOne) : Ordinal.{0} :=
  (mk.symm x : Ordinal.{0})

theorem toOrd_lt_omega_one (x : OmegaOne) : toOrd x < ω₁ :=
  (mk.symm x).property

theorem toOrd_mk (o : Set.Iio (ω₁ : Ordinal.{0})) : toOrd (mk o) = o := by
  simp [toOrd]

theorem mk_toOrd (x : OmegaOne) : mk ⟨toOrd x, toOrd_lt_omega_one x⟩ = x :=
  mk.apply_symm_apply x

theorem toOrd_strictMono : StrictMono toOrd := fun _ _ h ↦ mk.symm.strictMono h

theorem toOrd_lt_toOrd {x y : OmegaOne} : toOrd x < toOrd y ↔ x < y :=
  toOrd_strictMono.lt_iff_lt

theorem toOrd_le_toOrd {x y : OmegaOne} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  toOrd_strictMono.le_iff_le

theorem toOrd_injective : Function.Injective toOrd :=
  toOrd_strictMono.injective

noncomputable instance : OrderBot OmegaOne where
  bot := mk ⟨0, Ordinal.omega_pos 1⟩
  bot_le x := mk.le_symm_apply.1 (show (0 : Ordinal) ≤ toOrd x from zero_le)

noncomputable instance : ConditionallyCompleteLinearOrderBot OmegaOne :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot OmegaOne

noncomputable instance : SuccOrder OmegaOne :=
  SuccOrder.ofLinearWellFoundedLT OmegaOne

noncomputable instance : TopologicalSpace OmegaOne :=
  Preorder.topology OmegaOne

instance : OrderTopology OmegaOne :=
  ⟨rfl⟩

instance instUncountable : Uncountable OmegaOne := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change Cardinal.aleph0 < Cardinal.mk (ω₁ : Ordinal.{0}).ToType
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

theorem countable_Iio (a : OmegaOne) : (Iio a).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one (toOrd_lt_omega_one a)).preimage
    toOrd_injective).mono fun _ hx ↦ toOrd_lt_toOrd.2 hx

theorem countable_Iic (a : OmegaOne) : (Iic a).Countable := by
  rw [← insert_Iio]
  exact (countable_Iio a).insert a

theorem bddAbove_of_countable {s : Set OmegaOne} (hs : s.Countable) : BddAbove s := by
  have := hs.to_subtype
  have ho : ⨆ x : s, toOrd x < ω₁ := Ordinal.iSup_lt_omega_one fun x ↦ toOrd_lt_omega_one x
  exact ⟨mk ⟨_, ho⟩, fun x hx ↦ mk.symm_apply_le.1 <|
    Ordinal.le_iSup (fun x : s ↦ toOrd x) ⟨x, hx⟩⟩

instance instNoMaxOrder : NoMaxOrder OmegaOne :=
  ⟨fun a ↦ by
    by_contra! h
    exact not_countable_univ ((countable_Iic a).mono fun b _ ↦ h b)⟩

end OmegaOne
end TopologyByExample

end

-- DowkerAlephTwo / Ordinals
noncomputable section

open Set Cardinal Order

namespace TopologyByExample.DowkerAlephTwo

abbrev Omega2 : Type := (succ ℵ₁ : Cardinal.{0}).ord.ToType

abbrev Omega1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType

theorem isRegular_succ_aleph_one : (succ ℵ₁ : Cardinal.{0}).IsRegular :=
  isRegular_succ (aleph0_le_aleph 1)

instance : Nonempty Omega2 := Cardinal.nonempty_ord_toType isRegular_succ_aleph_one.ne_zero

theorem cof_omega2 : Order.cof Omega2 = succ ℵ₁ :=
  (Ordinal.cof_toType _).trans isRegular_succ_aleph_one.cof_ord

theorem mk_omega2 : #Omega2 = succ ℵ₁ := by simp [Omega2]

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp [Omega1]

instance : IsRegularCardinalOrder Omega2 where
  type_lt_le_ord_cof := by rw [cof_omega2, Ordinal.type_toType]

theorem aleph0_lt_cof_omega2 : ℵ₀ < Order.cof Omega2 := by
  rw [cof_omega2]
  exact aleph0_lt_aleph_one.trans (lt_succ _)

instance : NoMaxOrder Omega2 where
  exists_gt a := by
    by_contra! h
    have hc : Order.cof Omega2 = 1 := Order.cof_eq_one_iff.mpr ⟨a, h⟩
    exact (aleph0_lt_cof_omega2.trans_le (by rw [hc]; exact one_le_aleph0)).false

theorem mk_Iio_le (b : Omega2) : #(Iio b) ≤ ℵ₁ := by
  have h := Cardinal.mk_Iio_lt b (by rw [mk_omega2, Ordinal.type_toType])
  rw [mk_omega2] at h
  exact lt_succ_iff.mp h

theorem countable_Iio_omega1 (c : Omega1) : (Iio c).Countable := by
  have h := Cardinal.mk_Iio_lt c (by rw [mk_omega1, Ordinal.type_toType])
  rw [mk_omega1] at h
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)

theorem exists_gt_of_countable {S : Set Omega2} (hS : S.Countable) : ∃ b, ∀ s ∈ S, s < b := by
  by_contra h
  have hcof : IsCofinal S := by
    intro x
    by_contra hx
    push Not at hx
    exact h ⟨x, hx⟩
  have h1 := Order.cof_le hcof
  have h2 : #S ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr hS
  exact (aleph0_lt_cof_omega2.trans_le (h1.trans h2)).false

theorem not_countable_of_unbounded {S : Set Omega2} (hS : ∀ θ, ∃ s ∈ S, θ < s) :
    ¬ S.Countable := fun hc ↦ by
  obtain ⟨b, hb⟩ := exists_gt_of_countable hc
  obtain ⟨s, hs, hbs⟩ := hS b
  exact (hb s hs).asymm hbs

def E : Set Omega2 := {x | Order.cof (Iio x) = ℵ₁}

theorem exists_bound_of_mem_E {δ : Omega2} (hδ : δ ∈ E) {S : Set Omega2} (hS : S.Countable)
    (hSδ : ∀ s ∈ S, s < δ) : ∃ γ < δ, ∀ s ∈ S, s < γ := by
  by_contra h
  push Not at h
  let T : Set (Iio δ) := Subtype.val ⁻¹' S
  have hT : IsCofinal T := by
    intro x
    obtain ⟨s, hs, hxs⟩ := h x.val x.property
    exact ⟨⟨s, hSδ s hs⟩, hs, hxs⟩
  have h1 := Order.cof_le hT
  have h2 : #T ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr (hS.preimage Subtype.val_injective)
  have hE : Order.cof (Iio δ) = ℵ₁ := hδ
  rw [hE] at h1
  exact (aleph0_lt_aleph_one.trans_le (h1.trans h2)).false

theorem exists_lt_of_mem_E {δ : Omega2} (hδ : δ ∈ E) : ∃ γ, γ < δ := by
  have hE : Order.cof (Iio δ) = ℵ₁ := hδ
  have : Nonempty (Iio δ) := Order.cof_ne_zero_iff.mp (by rw [hE]; exact aleph_pos 1 |>.ne')
  obtain ⟨⟨γ, hγ⟩⟩ := this
  exact ⟨γ, hγ⟩

theorem exists_countable_cofinal_of_not_mem_E {β : Omega2} (hβ : β ∉ E) :
    ∃ S : Set Omega2, S.Countable ∧ (∀ s ∈ S, s < β) ∧ ∀ γ < β, ∃ s ∈ S, γ ≤ s := by
  obtain ⟨T, hT, hTc⟩ := Order.exists_cof_eq (Iio β)
  have hle : Order.cof (Iio β) ≤ ℵ₁ := (Order.cof_le_cardinalMk (α := Iio β)).trans (mk_Iio_le β)
  have hlt : Order.cof (Iio β) < ℵ₁ := lt_of_le_of_ne hle hβ
  refine ⟨Subtype.val '' T, ?_, ?_, ?_⟩
  · exact (le_aleph0_iff_set_countable.mp (hTc ▸ lt_aleph_one_iff.mp hlt)).image _
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · intro γ hγ
    obtain ⟨y, hy, hle⟩ := hT ⟨γ, hγ⟩
    exact ⟨y, ⟨y, hy, rfl⟩, hle⟩

open Ordinal in

theorem isStationary_E : IsStationary E := by
  classical
  intro C hC
  have ht : (ℵ₁ : Cardinal.{0}).ord < typeLT Omega2 := by
    rw [Ordinal.type_toType]
    exact ord_strictMono (lt_succ _)
  let x : Omega2 := Ordinal.enum (α := Omega2) (· < ·) ⟨(ℵ₁ : Cardinal.{0}).ord, ht⟩
  have hx : Order.cof (Iio x) = ℵ₁ := by
    rw [Order.cof_Iio, Ordinal.typein_enum, isRegular_aleph_one.cof_ord]
  let f := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf := hC.isNormal_enum
  have hn : Nonempty (Iio x) := by
    by_contra! he
    have : IsEmpty (Iio x) := he
    have hzero : Order.cof (Iio x) = 0 := by simp
    exact (aleph_pos 1).ne' (by rw [← hx, hzero])
  have hsup : IsLUB (Iio x) x := by
    refine ⟨fun a ha ↦ ha.le, fun a ha ↦ le_of_not_gt fun hax ↦ ?_⟩
    have top : IsTop (⟨a, hax⟩ : Iio x) := fun z ↦ ha z.property
    have hc : Order.cof (Iio x) = 1 := Order.cof_eq_one_iff.mpr ⟨_, top⟩
    exact (one_lt_aleph0.trans aleph0_lt_aleph_one).ne' (by rw [← hx, hc])
  let g : Iio x → Iio (f x) := fun z ↦ ⟨f z, hf.strictMono z.property⟩
  have hg : StrictMono g := fun _ _ h ↦ hf.strictMono h
  have hcof : IsCofinal (range g) := by
    intro z
    obtain ⟨_, ⟨a, ha, rfl⟩, hz, _⟩ :=
      (hf.leftOrdContinuous (Set.nonempty_coe_sort.mp hn) hsup).exists_between z.property
    exact ⟨g ⟨a, ha⟩, mem_range_self _, hz.le⟩
  exact ⟨f x, (Order.cof_congr_of_strictMono hg hcof).symm.trans hx,
    (Order.enum C hC.isCofinal x).property⟩

theorem exists_cofinal_fiber {h : Omega2 → Omega2} (hh : ∀ x ∈ E, h x < x) :
    ∃ a, ∀ θ, ∃ η ∈ E, h η = a ∧ θ < η := by
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton aleph0_lt_cof_omega2.ne'
    isStationary_E hh
  refine ⟨a, fun θ ↦ ?_⟩
  obtain ⟨θ', hθ'⟩ := exists_gt θ
  obtain ⟨η, ⟨hηE, hηa⟩, hle⟩ := ha.isCofinal θ'
  exact ⟨η, hηE, hηa, hθ'.trans_le hle⟩

def code (η : Omega2) : Iio η ↪ Omega1 :=
  ((Cardinal.le_def _ _).mp ((mk_Iio_le η).trans_eq mk_omega1.symm)).some

def nxt (ξ η : Omega2) : Omega2 :=
  if h : ξ < η then
    (Function.argminOn (code η) {y : Iio η | ξ ≤ y.val} ⟨⟨ξ, h⟩, show ξ ≤ ξ from le_rfl⟩ :
      Iio η).val
  else η

theorem nxt_spec {ξ η : Omega2} (h : ξ < η) :
    ∃ hy : nxt ξ η < η, ξ ≤ nxt ξ η ∧
      ∀ y (hy' : y < η), ξ ≤ y → code η ⟨nxt ξ η, hy⟩ ≤ code η ⟨y, hy'⟩ := by
  have hne : ({y : Iio η | ξ ≤ y.val} : Set (Iio η)).Nonempty := ⟨⟨ξ, h⟩, show ξ ≤ ξ from le_rfl⟩
  set m := Function.argminOn (code η) {y : Iio η | ξ ≤ y.val} hne with hm
  have hval : nxt ξ η = m.val := by simp only [nxt, h, ↓reduceDIte, hm]
  have hmem : ξ ≤ m.val := Function.argminOn_mem (code η) _ hne
  refine ⟨hval ▸ m.property, hval ▸ hmem, fun y hy' hξy ↦ ?_⟩
  have hc : code η ⟨nxt ξ η, hval ▸ m.property⟩ = code η m := by
    congr 1
    exact Subtype.ext hval
  rw [hc]
  exact not_lt.mp (Function.not_lt_argminOn (code η) {y : Iio η | ξ ≤ y.val}
    (a := ⟨y, hy'⟩) hξy)

theorem nxt_lt {ξ η : Omega2} (h : ξ < η) : nxt ξ η < η := (nxt_spec h).1

theorem le_nxt {ξ η : Omega2} (h : ξ < η) : ξ ≤ nxt ξ η := (nxt_spec h).2.1

theorem nxt_eq_of {ξ η y₀ : Omega2} (h : ξ < η) (hy₀ : y₀ < η) (hξy₀ : ξ ≤ y₀)
    (hmin : ∀ y (hy : y < η), ξ ≤ y → code η ⟨y₀, hy₀⟩ ≤ code η ⟨y, hy⟩) :
    nxt ξ η = y₀ := by
  obtain ⟨hy, hξ, hmin'⟩ := nxt_spec h
  have h1 := hmin' y₀ hy₀ hξy₀
  have h2 := hmin (nxt ξ η) hy hξ
  have := (code η).injective (le_antisymm h1 h2)
  exact congrArg Subtype.val this

theorem nxt_stable {δ η : Omega2} (hδ : δ ∈ E) (hδη : δ < η) :
    ∃ γ < δ, ∀ ξ, γ < ξ → ξ ≤ δ → nxt ξ η = nxt δ η := by
  obtain ⟨hy0, hδy0, hmin⟩ := nxt_spec hδη
  set y₀ := nxt δ η with hy₀def
  let S : Set Omega2 := {y | ∃ hy : y < η, code η ⟨y, hy⟩ < code η ⟨y₀, hy0⟩}
  have hSc : S.Countable := by
    have hsub : S ⊆ Subtype.val '' (code η ⁻¹' Iio (code η ⟨y₀, hy0⟩)) := by
      rintro y ⟨hy, hc⟩
      exact ⟨⟨y, hy⟩, hc, rfl⟩
    exact (((countable_Iio_omega1 _).preimage (code η).injective).image _).mono hsub
  have hSδ : ∀ s ∈ S, s < δ := by
    rintro s ⟨hs, hc⟩
    by_contra hle
    push Not at hle
    exact absurd (hmin s hs hle) (not_le.mpr hc)
  obtain ⟨γ, hγδ, hγ⟩ := exists_bound_of_mem_E hδ hSc hSδ
  refine ⟨γ, hγδ, fun ξ hγξ hξδ ↦ ?_⟩
  refine nxt_eq_of (hξδ.trans_lt hδη) hy0 (hξδ.trans hδy0) fun y hy hξy ↦ ?_
  by_contra hlt
  push Not at hlt
  exact absurd ((hγ y ⟨hy, hlt⟩).trans hγξ) (not_lt.mpr hξy)

def rho2 (ξ : Omega2) : Omega2 → ℕ :=
  wellFounded_lt.fix fun η IH ↦ if h : ξ < η then 1 + IH (nxt ξ η) (nxt_lt h) else 0

theorem rho2_eq (ξ η : Omega2) :
    rho2 ξ η = if ξ < η then 1 + rho2 ξ (nxt ξ η) else 0 := by
  rw [rho2, WellFounded.fix_eq]
  split_ifs <;> rfl

theorem rho2_of_lt {ξ η : Omega2} (h : ξ < η) : rho2 ξ η = 1 + rho2 ξ (nxt ξ η) := by
  rw [rho2_eq]
  split_ifs
  rfl

theorem rho2_of_le {ξ η : Omega2} (h : η ≤ ξ) : rho2 ξ η = 0 := by
  rw [rho2_eq]
  split_ifs with h'
  · exact absurd h' (not_lt.mpr h)
  · rfl

theorem rho2_self (ξ : Omega2) : rho2 ξ ξ = 0 := rho2_of_le le_rfl

theorem one_le_rho2 {ξ η : Omega2} (h : ξ < η) : 1 ≤ rho2 ξ η := by
  rw [rho2_of_lt h]
  omega

theorem rho2_add {δ : Omega2} (hδ : δ ∈ E) (η : Omega2) (hδη : δ ≤ η) :
    ∃ γ < δ, ∀ ξ, γ < ξ → ξ ≤ δ → rho2 ξ η = rho2 δ η + rho2 ξ δ := by
  induction η using WellFoundedLT.induction with
  | _ η IH =>
  rcases hδη.lt_or_eq with hlt | rfl
  · obtain ⟨γ₁, hγ₁, hst⟩ := nxt_stable hδ hlt
    obtain ⟨γ₀, hγ₀, hIH⟩ := IH (nxt δ η) (nxt_lt hlt) (le_nxt hlt)
    refine ⟨max γ₀ γ₁, max_lt hγ₀ hγ₁, fun ξ hξ hξδ ↦ ?_⟩
    rcases hξδ.lt_or_eq with hξδ' | rfl
    · rw [rho2_of_lt (hξδ'.trans hlt), rho2_of_lt hlt,
        hst ξ (lt_of_le_of_lt (le_max_right _ _) hξ) hξδ,
        hIH ξ (lt_of_le_of_lt (le_max_left _ _) hξ) hξδ]
      omega
    · simp [rho2_self]
  · obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hδ
    exact ⟨γ, hγ, fun ξ _ _ ↦ by simp [rho2_self]⟩

end TopologyByExample.DowkerAlephTwo

end

-- DowkerAlephTwo / Topology
noncomputable section

open Set Topology Filter

namespace TopologyByExample.DowkerAlephTwo

structure Pt where

  o : Omega2

  z : ℤ

theorem Pt.ext {p q : Pt} (a : p.o = q.o) (b : p.z = q.z) : p = q := by
  cases p
  cases q
  simp_all

instance : TopologicalSpace Pt where
  IsOpen U := ∀ p ∈ U, p.o ∈ E →
    ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∈ U
  isOpen_univ _ _ hp := by
    obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hp
    exact ⟨γ, hγ, fun _ _ _ ↦ mem_univ _⟩
  isOpen_inter U V hU hV p hp hE := by
    obtain ⟨γ₁, h₁, hU'⟩ := hU p hp.1 hE
    obtain ⟨γ₂, h₂, hV'⟩ := hV p hp.2 hE
    exact ⟨max γ₁ γ₂, max_lt h₁ h₂, fun ξ hξ hξp ↦
      ⟨hU' ξ (lt_of_le_of_lt (le_max_left _ _) hξ) hξp,
        hV' ξ (lt_of_le_of_lt (le_max_right _ _) hξ) hξp⟩⟩
  isOpen_sUnion S hS p hp hE := by
    obtain ⟨U, hUS, hpU⟩ := mem_sUnion.mp hp
    obtain ⟨γ, hγ, hU⟩ := hS U hUS p hpU hE
    exact ⟨γ, hγ, fun ξ h1 h2 ↦ mem_sUnion.mpr ⟨U, hUS, hU ξ h1 h2⟩⟩

theorem isOpen_iff {U : Set Pt} : IsOpen U ↔ ∀ p ∈ U, p.o ∈ E →
    ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∈ U := Iff.rfl

theorem IsClosed.exists_avoid {F : Set Pt} (hF : IsClosed F) {p : Pt} (hp : p ∉ F)
    (hE : p.o ∈ E) : ∃ γ < p.o, ∀ ξ, γ < ξ → ξ < p.o → (⟨ξ, p.z + rho2 ξ p.o⟩ : Pt) ∉ F :=
  isOpen_iff.mp hF.isOpen_compl p hp hE

def G (δ : Omega2) (j : ℤ) (γ : Omega2) : Set Pt :=
  {p | p = ⟨δ, j⟩ ∨ (γ < p.o ∧ p.o < δ ∧ p.z = j + rho2 p.o δ)}

theorem mem_G_self (δ : Omega2) (j : ℤ) (γ : Omega2) : (⟨δ, j⟩ : Pt) ∈ G δ j γ := Or.inl rfl

theorem isOpen_G (δ : Omega2) (j : ℤ) {γ : Omega2} (hγ : γ < δ) :
    IsOpen (G δ j γ) := by
  rintro p (rfl | ⟨hγp, hpδ, hpz⟩) hE
  · exact ⟨γ, hγ, fun ξ h1 h2 ↦ Or.inr ⟨h1, h2, rfl⟩⟩
  · obtain ⟨θ, hθ, hadd⟩ := rho2_add hE δ hpδ.le
    refine ⟨max γ θ, max_lt hγp hθ, fun ξ h1 h2 ↦ Or.inr ⟨?_, h2.trans hpδ, ?_⟩⟩
    · exact lt_of_le_of_lt (le_max_left _ _) h1
    · simp only [hpz, hadd ξ (lt_of_le_of_lt (le_max_right _ _) h1) h2.le]
      push_cast
      ring

theorem isClosed_singleton_pt (q : Pt) : IsClosed ({q} : Set Pt) := by
  rw [← isOpen_compl_iff]
  intro p hp hE
  rcases lt_or_ge q.o p.o with h | h
  · refine ⟨q.o, h, fun ξ h1 _ he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    exact h1.ne (congrArg Pt.o he).symm
  · obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
    refine ⟨γ, hγ, fun ξ _ h2 he ↦ ?_⟩
    rw [mem_singleton_iff] at he
    exact (h2.trans_le h).ne (congrArg Pt.o he)

instance : T1Space Pt := ⟨isClosed_singleton_pt⟩

theorem isOpen_singleton_of_not_mem {p : Pt} (hp : p.o ∉ E) : IsOpen ({p} : Set Pt) := by
  rintro q rfl hE
  exact absurd hE hp

theorem isClosed_G (δ : Omega2) (j : ℤ) {γ : Omega2} (hγ : γ < δ) :
    IsClosed (G δ j γ) := by
  rw [← isOpen_compl_iff]
  intro p hp hE
  rcases lt_or_ge δ p.o with h | h
  · refine ⟨δ, h, fun ξ h1 _ hG ↦ ?_⟩
    rcases hG with he | ⟨_, h3, _⟩
    · exact h1.ne (congrArg Pt.o he).symm
    · exact h1.asymm h3
  rcases le_or_gt p.o γ with h' | h'
  · obtain ⟨γ', hγ'⟩ := exists_lt_of_mem_E hE
    refine ⟨γ', hγ', fun ξ _ h2 hG ↦ ?_⟩
    rcases hG with he | ⟨h3, _, _⟩
    · have : ξ = δ := congrArg Pt.o he
      exact absurd (h2.trans_le (h'.trans hγ.le)) (by rw [this]; exact lt_irrefl _)
    · exact absurd (h3.trans (h2.trans_le h')) (lt_irrefl _)
  · obtain ⟨θ, hθ, hadd⟩ := rho2_add hE δ h
    refine ⟨max γ θ, max_lt h' hθ, fun ξ h1 h2 hG ↦ hp ?_⟩
    rcases hG with he | ⟨_, _, h5⟩
    · have : ξ = δ := congrArg Pt.o he
      exact absurd (h2.trans_le h) (by rw [this]; exact lt_irrefl _)
    · have hz : p.z = j + rho2 p.o δ := by
        simp only [hadd ξ (lt_of_le_of_lt (le_max_right _ _) h1) h2.le] at h5
        push_cast at h5
        linarith
      rcases h.lt_or_eq with hlt | heq
      · exact Or.inr ⟨h', hlt, hz⟩
      · left
        exact Pt.ext heq (by simp [hz, heq, rho2_self])

instance : RegularSpace Pt := by
  refine .of_exists_mem_nhds_isClosed_subset fun p s hs ↦ ?_
  obtain ⟨U, hUs, hU, hpU⟩ := mem_nhds_iff.mp hs
  by_cases hE : p.o ∈ E
  · obtain ⟨γ, hγ, hsub⟩ := hU p hpU hE
    refine ⟨G p.o p.z γ, (isOpen_G p.o p.z hγ).mem_nhds (mem_G_self _ _ _),
      isClosed_G p.o p.z hγ, fun q hq ↦ hUs ?_⟩
    rcases hq with rfl | ⟨h1, h2, h3⟩
    · exact hpU
    · have := hsub q.o h1 h2
      rwa [← h3] at this
  · exact ⟨{p}, (isOpen_singleton_of_not_mem hE).mem_nhds rfl, isClosed_singleton_pt p,
      singleton_subset_iff.mpr (hUs hpU)⟩

def Le (β : Omega2) : Set Pt := {p | p.o ≤ β}

theorem mem_Le {p : Pt} {β : Omega2} : p ∈ Le β ↔ p.o ≤ β := Iff.rfl

theorem isOpen_gt (β : Omega2) : IsOpen {p : Pt | β < p.o} := fun _ hp _ ↦
  ⟨β, hp, fun _ h1 _ ↦ h1⟩

theorem isClopen_le (β : Omega2) : IsClopen (Le β) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff]
    convert isOpen_gt β using 1
    ext p
    simp [Le]
  · intro p hp hE
    obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
    exact ⟨γ, hγ, fun _ _ h2 ↦ (h2.trans_le hp).le⟩

theorem isOpen_z_ge (n : ℤ) : IsOpen {p : Pt | n ≤ p.z} := by
  intro p hp hE
  obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hE
  refine ⟨γ, hγ, fun ξ _ _ ↦ ?_⟩
  change n ≤ p.z + rho2 ξ p.o
  have : n ≤ p.z := hp
  omega

theorem isLindelof_le (β : Omega2) : IsLindelof (Le β) := by
  induction β using WellFoundedLT.induction with
  | _ β IH =>
  by_cases hβ : β ∈ E
  · refine isLindelof_of_countable_subcover fun {ι} U hU hcov ↦ ?_
    have hex : ∀ z : ℤ, ∃ i, (⟨β, z⟩ : Pt) ∈ U i :=
      fun z ↦ mem_iUnion.mp (hcov (mem_Le.mpr (le_refl β)))
    choose i hi using hex
    have hex' : ∀ z : ℤ, ∃ γ < β, ∀ ξ, γ < ξ → ξ < β → (⟨ξ, z + rho2 ξ β⟩ : Pt) ∈ U (i z) :=
      fun z ↦ hU (i z) _ (hi z) hβ
    choose g hg hgU using hex'
    obtain ⟨γ, hγβ, hγ⟩ := exists_bound_of_mem_E hβ (countable_range g)
      (by rintro _ ⟨z, rfl⟩; exact hg z)
    obtain ⟨t, htc, ht⟩ := (IH γ hγβ).elim_countable_subcover U hU
      (fun p hp ↦ hcov (mem_Le.mpr ((mem_Le.mp hp).trans hγβ.le)))
    refine ⟨t ∪ range i, htc.union (countable_range i), fun p hp ↦ ?_⟩
    have hp' : p.o ≤ β := mem_Le.mp hp
    rcases le_or_gt p.o γ with h1 | h1
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.mp (ht (mem_Le.mpr h1))
      exact mem_iUnion₂.mpr ⟨k, Or.inl hk, hpk⟩
    rcases hp'.lt_or_eq with h2 | h2
    · refine mem_iUnion₂.mpr ⟨i (p.z - rho2 p.o β), Or.inr ⟨_, rfl⟩, ?_⟩
      have := hgU (p.z - rho2 p.o β) p.o ((hγ _ ⟨_, rfl⟩).trans h1) h2
      convert this using 1
      apply Pt.ext <;> simp
    · refine mem_iUnion₂.mpr ⟨i p.z, Or.inr ⟨_, rfl⟩, ?_⟩
      have := hi p.z
      rw [← h2] at this
      exact this
  · obtain ⟨S, hSc, hSβ, hScof⟩ := exists_countable_cofinal_of_not_mem_E hβ
    have heq : Le β = range (fun z : ℤ ↦ (⟨β, z⟩ : Pt)) ∪ ⋃ s ∈ S, Le s := by
      ext p
      simp only [Le, mem_ofPred_eq, mem_union, mem_range, mem_iUnion, exists_prop]
      constructor
      · intro hp
        rcases hp.lt_or_eq with h | h
        · obtain ⟨s, hs, hps⟩ := hScof p.o h
          exact Or.inr ⟨s, hs, hps⟩
        · exact Or.inl ⟨p.z, by apply Pt.ext <;> simp [h]⟩
      · rintro (⟨z, rfl⟩ | ⟨s, hs, hps⟩)
        · exact le_rfl
        · exact hps.trans (hSβ s hs).le
    rw [heq]
    exact (countable_range _).isLindelof.union
      (hSc.isLindelof_biUnion fun s hs ↦ IH s (hSβ s hs))

theorem hasSeparatingCover_of_isLindelof {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {s t : Set X} (hs : IsLindelof s) (ht : IsClosed t) (hst : Disjoint s t) :
    HasSeparatingCover s t := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [eq_empty_of_isEmpty s]
    exact hasSeparatingCovers_iff_separatedNhds.mpr (SeparatedNhds.empty_left t) |>.1
  have (a : X) : ∃ n : Set X, IsOpen n ∧ Disjoint (closure n) t ∧ (a ∈ s → a ∈ n) := by
    by_cases ains : a ∈ s
    · obtain ⟨n, nna, ncl, nsubkc⟩ :=
        ((regularSpace_tfae X).out 1 4 :).mp ‹RegularSpace X› a tᶜ <|
          ht.compl_mem_nhds (disjoint_left.mp hst ains)
      exact ⟨interior n, isOpen_interior,
        disjoint_left.mpr fun ⦃_⦄ ain ↦
          nsubkc <| (IsClosed.closure_subset_iff ncl).mpr interior_subset ain,
        fun _ ↦ mem_interior_iff_mem_nhds.mpr nna⟩
    · exact ⟨∅, isOpen_empty, SeparatedNhds.empty_left t |>.disjoint_closure_left,
        fun h ↦ absurd h ains⟩
  choose u u_open u_dis u_nhds using this
  obtain ⟨f, f_cov⟩ := hs.indexed_countable_subcover
    u u_open (fun a ainh ↦ mem_iUnion.mpr ⟨a, u_nhds a ainh⟩)
  exact ⟨u ∘ f, f_cov, fun n ↦ ⟨u_open (f n), u_dis (f n)⟩⟩

theorem separatedNhds_of_bounded {A B : Set Pt} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {β : Omega2} (hAβ : A ⊆ Le β) : SeparatedNhds A B := by
  have hL := isLindelof_le β
  have hAL : IsLindelof A := hL.of_isClosed_subset hA hAβ
  have hBL : IsLindelof (B ∩ Le β) := hL.of_isClosed_subset (hB.inter (isClopen_le β).1)
    inter_subset_right
  have hAB' : Disjoint A (B ∩ Le β) := hAB.mono_right inter_subset_left
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := hasSeparatingCovers_iff_separatedNhds.mp
    ⟨hasSeparatingCover_of_isLindelof hAL (hB.inter (isClopen_le β).1) hAB',
      hasSeparatingCover_of_isLindelof hBL hA hAB'.symm⟩
  refine ⟨U ∩ Le β, V ∪ (Le β)ᶜ, hU.inter (isClopen_le β).2,
    hV.union (isClopen_le β).1.isOpen_compl, subset_inter hAU hAβ, ?_, ?_⟩
  · intro p hp
    by_cases hpL : p ∈ Le β
    · exact Or.inl (hBV ⟨hp, hpL⟩)
    · exact Or.inr hpL
  · rw [disjoint_iff_inter_eq_empty]
    ext p
    simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hpU, hpL⟩, hpV | hpL'⟩
    · exact disjoint_left.mp hUV hpU hpV
    · exact hpL' hpL

end TopologyByExample.DowkerAlephTwo

end

-- DowkerAlephTwo / Combinatorics
noncomputable section

open Set Function

namespace TopologyByExample.DowkerAlephTwo

def Big (A : Set Pt) : Prop := ∀ θ : Omega2, ∃ p ∈ A, θ < p.o

theorem exists_subset_Le_of_not_big {A : Set Pt} (h : ¬ Big A) : ∃ β, A ⊆ Le β := by
  simp only [Big, not_forall, not_exists, not_and, not_lt] at h
  obtain ⟨β, hβ⟩ := h
  exact ⟨β, fun p hp ↦ hβ p hp⟩

theorem big_univ : Big (univ : Set Pt) := fun θ ↦ by
  obtain ⟨η, hη⟩ := exists_gt θ
  exact ⟨⟨η, 0⟩, mem_univ _, hη⟩

theorem exists_absorbing {ι : Type} [Countable ι] (F : ι → Set Pt) (hF : ∀ i, IsClosed (F i)) :
    ∃ γ : Omega2, ∃ E' ⊆ E, (∀ θ, ∃ η ∈ E', θ < η) ∧
      ∀ i, ∀ η ∈ E', ∀ ξ, γ ≤ ξ → ξ < η → ∀ j : ℤ,
        (⟨ξ, j⟩ : Pt) ∈ F i → (⟨η, j - rho2 ξ η⟩ : Pt) ∈ F i := by
  classical
  have hc : ∀ η, η ∈ E → ∀ (i : ι) (k : ℤ), ∃ γ < η, (⟨η, k⟩ : Pt) ∉ F i →
      ∀ ξ, γ < ξ → ξ < η → (⟨ξ, k + rho2 ξ η⟩ : Pt) ∉ F i := by
    intro η hη i k
    by_cases hk : (⟨η, k⟩ : Pt) ∈ F i
    · obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hη
      exact ⟨γ, hγ, fun h ↦ absurd hk h⟩
    · obtain ⟨γ, hγ, h⟩ := IsClosed.exists_avoid (hF i) hk hη
      exact ⟨γ, hγ, fun _ ↦ h⟩
  choose c hclt hc using hc
  have hb : ∀ η (hη : η ∈ E), ∃ γ < η, ∀ i k, c η hη i k < γ := by
    intro η hη
    obtain ⟨γ, hγ, h⟩ := exists_bound_of_mem_E hη
      (countable_range fun q : ι × ℤ ↦ c η hη q.1 q.2)
      (by rintro _ ⟨q, rfl⟩; exact hclt η hη q.1 q.2)
    exact ⟨γ, hγ, fun i k ↦ h _ ⟨(i, k), rfl⟩⟩
  choose b hblt hb using hb
  let h : Omega2 → Omega2 := fun η ↦ if hη : η ∈ E then b η hη else η
  have hreg : ∀ x ∈ E, h x < x := fun x hx ↦ by
    simp only [h, hx, ↓reduceDIte]
    exact hblt x hx
  obtain ⟨a, ha⟩ := exists_cofinal_fiber hreg
  refine ⟨a, {η | η ∈ E ∧ h η = a}, fun η hη ↦ hη.1, fun θ ↦ ?_, ?_⟩
  · obtain ⟨η, hηE, hηa, hθη⟩ := ha θ
    exact ⟨η, ⟨hηE, hηa⟩, hθη⟩
  · rintro i η ⟨hηE, hηa⟩ ξ haξ hξη j hj
    by_contra hnot
    have hba : b η hηE = a := by
      simp only [h, hηE, ↓reduceDIte] at hηa
      exact hηa
    have := hc η hηE i (j - rho2 ξ η) hnot ξ
      (lt_of_lt_of_le (hb η hηE i _) (hba ▸ haξ)) hξη
    simp only [sub_add_cancel] at this
    exact this hj

theorem exists_triple {E' : Set Omega2} (hE' : ∀ θ, ∃ η ∈ E', θ < η) :
    ∃ d : ℕ, ∀ θ, ∃ α ∈ E', ∃ β ∈ E', ∃ γ ∈ E', θ < α ∧ α < β ∧ β < γ ∧
      rho2 α β = rho2 α γ ∧ rho2 β γ = d := by
  by_contra hcon
  push Not at hcon
  choose θ hθ using hcon
  obtain ⟨θs, hθs⟩ := exists_gt_of_countable (countable_range θ)
  obtain ⟨a, haE, ha⟩ := hE' θs
  let S : Set Omega2 := {y | y ∈ E' ∧ a < y}
  have hSunb : ∀ x, ∃ s ∈ S, x < s := fun x ↦ by
    obtain ⟨y, hyE, hy⟩ := hE' (max x a)
    exact ⟨y, ⟨hyE, lt_of_le_of_lt (le_max_right _ _) hy⟩,
      lt_of_le_of_lt (le_max_left _ _) hy⟩
  have hninj : ¬ Function.Injective (fun y : S ↦ rho2 a y.val) := fun hinj ↦
    not_countable_of_unbounded hSunb (Set.countable_coe_iff.mp hinj.countable)
  simp only [Function.Injective, not_forall] at hninj
  obtain ⟨y₁, y₂, hrho, hne⟩ := hninj
  have hne' : y₁.val ≠ y₂.val := fun h ↦ hne (Subtype.ext h)
  have key : ∀ u v : S, u.val < v.val → rho2 a u.val = rho2 a v.val → False := by
    intro u v huv hr
    exact hθ (rho2 u.val v.val) a haE u.val u.property.1 v.val v.property.1
      ((hθs _ ⟨_, rfl⟩).trans ha) u.property.2 huv hr rfl
  rcases lt_or_gt_of_ne hne' with h | h
  · exact key y₁ y₂ h hrho
  · exact key y₂ y₁ h hrho.symm

theorem not_forall_disjoint_family :
    ¬ ∀ n : ℕ, ∃ F : Fin n → Set Pt, (∀ i, IsClosed (F i)) ∧ (∀ i, Big (F i)) ∧
      Pairwise (Disjoint on F) := by
  intro hall
  choose Fam hcl hbig hdisj using hall
  obtain ⟨γ, E', -, hE'unb, habs⟩ :=
    exists_absorbing (fun q : Σ n, Fin n ↦ Fam q.1 q.2) (fun q ↦ hcl q.1 q.2)
  obtain ⟨d, hd⟩ := exists_triple hE'unb
  have hd1 : 1 ≤ d := by
    obtain ⟨_, _, β, _, γ', _, _, _, hβγ, _, hρ⟩ := hd γ
    rw [← hρ]
    exact one_le_rho2 hβγ
  let F := Fam (d + 1)
  have habsF : ∀ u, ∀ η ∈ E', ∀ ξ, γ ≤ ξ → ξ < η → ∀ j : ℤ,
      (⟨ξ, j⟩ : Pt) ∈ F u → (⟨η, j - rho2 ξ η⟩ : Pt) ∈ F u :=
    fun u ↦ habs ⟨d + 1, u⟩

  have key : ∀ u v, u ≠ v → ∀ m : ℕ, ∀ η ∈ E', γ ≤ η → ∀ h k : ℤ,
      (⟨η, h⟩ : Pt) ∈ F u → (⟨η, k⟩ : Pt) ∈ F v → h - k = m * d → False := by
    intro u v huv m
    induction m with
    | zero =>
      intro η _ _ h k hh hk hhk
      have : h = k := by simp at hhk; linarith
      subst this
      exact disjoint_left.mp (hdisj (d + 1) huv) hh hk
    | succ m IH =>
      intro η _ hγη h k hh hk hhk
      obtain ⟨α, hαE, β, hβE, γ', hγ'E, hηα, hαβ, hβγ', hρ, hρd⟩ := hd η
      have hγα : γ ≤ α := hγη.trans hηα.le
      have hγβ : γ ≤ β := hγα.trans hαβ.le
      have h1 := habsF u α hαE η hγη hηα h hh
      have h2 := habsF u β hβE α hγα hαβ _ h1
      have h3 := habsF u γ' hγ'E β hγβ hβγ' _ h2
      have k1 := habsF v α hαE η hγη hηα k hk
      have k2 := habsF v γ' hγ'E α hγα (hαβ.trans hβγ') _ k1
      refine IH γ' hγ'E (hγβ.trans hβγ'.le) _ _ h3 k2 ?_
      rw [hρ, hρd]
      push_cast at hhk ⊢
      linarith

  have hpt : ∀ u, ∃ p ∈ F u, γ < p.o := fun u ↦ hbig (d + 1) u γ
  choose pt hptF hptγ using hpt
  obtain ⟨b, hb⟩ := exists_gt_of_countable (Set.finite_range fun u ↦ (pt u).o).countable
  obtain ⟨η₀, hη₀E, hbη₀⟩ := hE'unb b
  have hlt : ∀ u, (pt u).o < η₀ := fun u ↦ (hb _ ⟨u, rfl⟩).trans hbη₀
  let x : Fin (d + 1) → ℤ := fun u ↦ (pt u).z - rho2 (pt u).o η₀
  have hx : ∀ u, (⟨η₀, x u⟩ : Pt) ∈ F u := fun u ↦
    habsF u η₀ hη₀E (pt u).o (hptγ u).le (hlt u) (pt u).z (by simpa using hptF u)
  have hγη₀ : γ ≤ η₀ := ((hptγ 0).trans (hlt 0)).le

  have hdpos : (0 : ℤ) < d := by exact_mod_cast hd1
  let r : Fin (d + 1) → Fin d := fun u ↦
    ⟨(x u % (d : ℤ)).toNat, by
      have h0 := Int.emod_nonneg (x u) hdpos.ne'
      have h1 := Int.emod_lt_of_pos (x u) hdpos
      omega⟩
  obtain ⟨u, v, huv, hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  have hmod : x u % (d : ℤ) = x v % (d : ℤ) := by
    have h0 := Int.emod_nonneg (x u) hdpos.ne'
    have h0' := Int.emod_nonneg (x v) hdpos.ne'
    have := congrArg Fin.val hr
    simp only [r] at this
    omega
  obtain ⟨m, hm⟩ : (d : ℤ) ∣ x u - x v :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
  rcases le_or_gt 0 m with hm0 | hm0
  · exact key u v huv m.toNat η₀ hη₀E hγη₀ (x u) (x v) (hx u) (hx v)
      (by rw [hm, Int.toNat_of_nonneg hm0]; ring)
  · exact key v u huv.symm (-m).toNat η₀ hη₀E hγη₀ (x v) (x u) (hx v) (hx u)
      (by rw [Int.toNat_of_nonneg (by omega)]; linarith)

theorem exists_core : ∃ Y : Set Pt, IsClosed Y ∧ Big Y ∧
    ∀ H K : Set Pt, IsClosed H → IsClosed K → H ⊆ Y → K ⊆ Y → Disjoint H K →
      Big H → Big K → False := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ F : Fin n → Set Pt, (∀ i, IsClosed (F i)) ∧
    (∀ i, Big (F i)) ∧ Pairwise (Disjoint on F)
  have hex : ∃ m, ¬ P m := by
    by_contra h
    push Not at h
    exact not_forall_disjoint_family h
  have hP0 : P 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hP1 : P 1 := ⟨fun _ ↦ univ, fun _ ↦ isClosed_univ, fun _ ↦ big_univ,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, ¬ P m ∧ ∀ k < m, P k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk ↦ not_not.mp (Nat.find_min hex hk)⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
    · exact hm (h0 ▸ hP0)
    · exact hm (h1 ▸ hP1)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hPn : P n := hmin n (by omega)
  obtain ⟨F, hFc, hFb, hFd⟩ := hPn
  have hn : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨F i₀, hFc i₀, hFb i₀, fun H K hH hK hHY hKY hHK hHb hKb ↦ hm ?_⟩
  let F' : Fin n → Set Pt := fun j ↦ if j = i₀ then K else F j
  have hF'sub : ∀ j, F' j ⊆ F j := fun j ↦ by
    by_cases hj : j = i₀
    · simp only [F', hj, ↓reduceIte]
      exact hKY
    · simp only [F', hj, ↓reduceIte]
      exact subset_rfl
  have hHF' : ∀ j, Disjoint H (F' j) := fun j ↦ by
    by_cases hj : j = i₀
    · simp only [F', hj, ↓reduceIte]
      exact hHK
    · exact ((hFd (Ne.symm hj)).mono_left hHY).mono_right (hF'sub j)
  refine ⟨Fin.cons H F', ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hH (fun j ↦ ?_) i
    simp only [Fin.cons_succ, F']
    split_ifs
    · exact hK
    · exact hFc j
  · intro i
    refine Fin.cases hHb (fun j ↦ ?_) i
    simp only [Fin.cons_succ, F']
    split_ifs
    · exact hKb
    · exact hFb j
  · intro a c hac
    induction a using Fin.cases with
    | zero =>
      induction c using Fin.cases with
      | zero => exact absurd rfl hac
      | succ j => simpa [Function.onFun] using hHF' j
    | succ i =>
      induction c using Fin.cases with
      | zero => simpa [Function.onFun] using (hHF' i).symm
      | succ j =>
        have hij : i ≠ j := fun h ↦ hac (by rw [h])
        simp only [Function.onFun, Fin.cons_succ]
        exact ((hFd hij).mono_left (hF'sub i)).mono_right (hF'sub j)

theorem big_inter_z_lt {Y : Set Pt} (hY : IsClosed Y) (hbig : Big Y) (n : ℤ) :
    Big (Y ∩ {p | p.z < n}) := by
  obtain ⟨γ, E', -, hE'unb, habs⟩ := exists_absorbing (fun _ : Unit ↦ Y) (fun _ ↦ hY)
  obtain ⟨p₀, hp₀Y, hp₀γ⟩ := hbig γ
  have step : ∀ p ∈ Y, γ ≤ p.o → ∀ θ, ∃ q ∈ Y, γ ≤ q.o ∧ θ < q.o ∧ q.z + 1 ≤ p.z := by
    intro p hpY hγp θ
    obtain ⟨η, hηE, hη⟩ := hE'unb (max p.o θ)
    have hpη : p.o < η := lt_of_le_of_lt (le_max_left _ _) hη
    refine ⟨⟨η, p.z - rho2 p.o η⟩, habs () η hηE p.o hγp hpη p.z (by simpa using hpY),
      hγp.trans hpη.le, lt_of_le_of_lt (le_max_right _ _) hη, ?_⟩
    have := one_le_rho2 hpη
    change p.z - (rho2 p.o η : ℤ) + 1 ≤ p.z
    omega
  have claim : ∀ r : ℕ, ∀ θ, ∃ q ∈ Y, γ ≤ q.o ∧ θ < q.o ∧ q.z + r ≤ p₀.z := by
    intro r
    induction r with
    | zero =>
      intro θ
      obtain ⟨q, hqY, hγq, hθq, hq⟩ := step p₀ hp₀Y hp₀γ.le θ
      exact ⟨q, hqY, hγq, hθq, by push_cast; omega⟩
    | succ r IH =>
      intro θ
      obtain ⟨q, hqY, hγq, _, hq⟩ := IH θ
      obtain ⟨q', hq'Y, hγq', hθq', hq'⟩ := step q hqY hγq θ
      exact ⟨q', hq'Y, hγq', hθq', by push_cast; omega⟩
  intro θ
  obtain ⟨q, hqY, -, hθq, hq⟩ := claim (p₀.z - n + 1).toNat θ
  refine ⟨q, ⟨hqY, ?_⟩, hθq⟩
  change q.z < n
  omega

end TopologyByExample.DowkerAlephTwo

end

-- DowkerAlephTwo / closed core
noncomputable section

open Set Cardinal

namespace TopologyByExample.DowkerAlephTwo

def core : Set Pt := exists_core.choose

theorem isClosed_core : IsClosed core := exists_core.choose_spec.1

theorem big_core : Big core := exists_core.choose_spec.2.1

theorem core_spec {H K : Set Pt} (hH : IsClosed H) (hK : IsClosed K) (hHY : H ⊆ core)
    (hKY : K ⊆ core) (hHK : Disjoint H K) (hHb : Big H) (hKb : Big K) : False :=
  exists_core.choose_spec.2.2 H K hH hK hHY hKY hHK hHb hKb

theorem isClosed_image_core {A : Set core} (hA : IsClosed A) :
    IsClosed (Subtype.val '' A) :=
  isClosed_core.isClosedMap_subtype_val A hA

theorem isClosed_z_lt (c : ℤ) : IsClosed {p : Pt | p.z < c} := by
  have h := (isOpen_z_ge c).isClosed_compl
  convert h using 1
  ext p
  simp

theorem noShrinkCore : ¬ Shrink core := by
  intro hcm
  let F : ℕ → Set core := fun n ↦ {y | y.val.z < -(n : ℤ)}
  have hFc : ∀ n, IsClosed (F n) := fun n ↦
    (isClosed_z_lt (-(n : ℤ))).preimage continuous_subtype_val
  have hFm : Antitone F := fun n m hnm y hy ↦ by
    change y.val.z < -(n : ℤ)
    have : y.val.z < -(m : ℤ) := hy
    have : (n : ℤ) ≤ m := by exact_mod_cast hnm
    omega
  have hF : ⋂ n, F n = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    refine ⟨y.val.z.natAbs, ?_⟩
    change ¬ y.val.z < -(y.val.z.natAbs : ℤ)
    omega
  obtain ⟨G, hGo, hFG, hG⟩ := hcm F hFc hFm hF
  have hbig : ∀ n, Big (Subtype.val '' F n) := fun n θ ↦ by
    obtain ⟨p, ⟨hpY, hpz⟩, hθp⟩ := big_inter_z_lt isClosed_core big_core (-(n : ℤ)) θ
    exact ⟨p, ⟨⟨p, hpY⟩, hpz, rfl⟩, hθp⟩
  have hbd : ∀ n, ∃ β, Subtype.val '' (G n)ᶜ ⊆ Le β := fun n ↦ by
    by_contra hcon
    have hb : Big (Subtype.val '' (G n)ᶜ) := by
      by_contra hnb
      exact hcon (exists_subset_Le_of_not_big hnb)
    refine core_spec (isClosed_image_core (hGo n).isClosed_compl)
      (isClosed_image_core (hFc n)) (Subtype.coe_image_subset _ _)
      (Subtype.coe_image_subset _ _) ?_ hb (hbig n)
    exact (disjoint_image_iff Subtype.val_injective).mpr
      (disjoint_compl_left.mono_right (hFG n))
  choose β hβ using hbd
  obtain ⟨b, hb⟩ := exists_gt_of_countable (countable_range β)
  obtain ⟨p, hpY, hbp⟩ := big_core b
  have hnot : (⟨p, hpY⟩ : core) ∉ ⋂ n, G n := by
    rw [hG]
    exact notMem_empty _
  simp only [mem_iInter, not_forall] at hnot
  obtain ⟨n, hn⟩ := hnot
  have hle := mem_Le.mp (hβ n ⟨⟨p, hpY⟩, hn, rfl⟩)
  exact absurd (lt_of_le_of_lt hle (hb _ ⟨n, rfl⟩)) (not_lt.mpr hbp.le)
def ptEquiv : Pt ≃ Omega2 × ℤ where
  toFun p := (p.o, p.z)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem mk_pt : #Pt = ℵ_ 2 := by
  rw [Cardinal.mk_congr ptEquiv, mk_prod, lift_id, lift_id, mk_omega2, mk_int]
  have h0 : ℵ₀ ≤ Order.succ (ℵ_ 1 : Cardinal.{0}) := (aleph0_le_aleph 1).trans (Order.le_succ _)
  rw [Cardinal.mul_eq_left h0 h0 aleph0_ne_zero, succ_aleph, one_add_one_eq_two]
end TopologyByExample.DowkerAlephTwo

end

-- TbeOp0067 / Extension
noncomputable section

open Set Topology TopologicalSpace Function
open Cardinal hiding univ

namespace TopologyByExample.SeparableDowker

variable {X ι : Type}

theorem countableSubsets_le (h : #X ≤ 𝔠) : #{s : Set X // s.Countable} ≤ 𝔠 := by
  calc
    _ ≤ #{s : Set X // #s ≤ ℵ₀} :=
      mk_subtype_le_of_subset fun _ hs ↦ le_aleph0_iff_set_countable.mpr hs
    _ ≤ max #X ℵ₀ ^ ℵ₀ := mk_bounded_set_le X ℵ₀
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right (max_le h aleph0_le_continuum)
    _ = 𝔠 := continuum_power_aleph0

private abbrev Code := Finset ℕ × Finset (Finset ℕ) × ℕ

open Classical in
private def trace (s : Set ℕ) (t : Finset ℕ) := t.filter fun n ↦ n ∈ s

private def reads (s : Set ℕ) (c : Code) : Prop := trace s c.1 ∈ c.2.1

private theorem realize (e : ι ↪ Set ℕ) (s : Finset ι) (p : ι → Prop) (n : ℕ) :
    ∃ c : Code, n ≤ c.2.2 ∧ ∀ i ∈ s, reads (e i) c ↔ p i := by
  classical
  have hsep (i j : ι) : ∃ k, (k ∈ e i ↔ k ∈ e j) → i = j := by
    by_contra! h
    exact (h 0).2 (e.injective (Set.ext fun k ↦ (h k).1))
  choose k hk using hsep
  let t := (s ×ˢ s).image (fun ij ↦ k ij.1 ij.2)
  let f := fun i ↦ trace (e i) t
  refine ⟨(t, (s.filter p).image f, n), le_rfl, fun i hi ↦ ?_⟩
  change f i ∈ (s.filter p).image f ↔ p i
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    obtain ⟨hjs, hp⟩ := Finset.mem_filter.mp hj
    have hkt : k j i ∈ t := Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hjs, hi⟩, rfl⟩
    have hji := hk j i (by
      have := Finset.ext_iff.mp he (k j i)
      simpa [f, trace, hkt] using this)
    exact hji ▸ hp
  · exact fun hp ↦ Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hp⟩, rfl⟩

variable (U : ι → Set X) (e : ι ↪ Set ℕ)

private def Extension (_U : ι → Set X) (_e : ι ↪ Set ℕ) := X ⊕ Code

private def old (x : X) : Extension U e := Sum.inl x
private def fresh (c : Code) : Extension U e := Sum.inr c

variable [TopologicalSpace X]

private instance : TopologicalSpace (Extension U e) where
  IsOpen A := IsOpen (old U e ⁻¹' A) ∧ ∀ x, old U e x ∈ A →
    ∃ (s : Finset ι) (n : ℕ), ∀ c : Code, n ≤ c.2.2 →
      (∀ i ∈ s, reads (e i) c ↔ x ∈ U i) → fresh U e c ∈ A
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨∅, 0, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter A B hA hB := by
    classical
    refine ⟨hA.1.inter hB.1, fun x hx ↦ ?_⟩
    obtain ⟨s, n, hs⟩ := hA.2 x hx.1
    obtain ⟨t, m, ht⟩ := hB.2 x hx.2
    exact ⟨s ∪ t, max n m, fun c hc h ↦
      ⟨hs c (le_trans (le_max_left _ _) hc) fun i hi ↦ h i (Finset.mem_union_left _ hi),
        ht c (le_trans (le_max_right _ _) hc) fun i hi ↦ h i (Finset.mem_union_right _ hi)⟩⟩
  isOpen_sUnion D hD := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun A hA ↦ (hD A hA).1
    obtain ⟨A, hA, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨s, n, hs⟩ := (hD A hA).2 x hxA
    exact ⟨s, n, fun c hc h ↦ mem_sUnion.mpr ⟨A, hA, hs c hc h⟩⟩

private theorem old_closed : IsClosedEmbedding (old U e) := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨⟨fun _ h ↦ h.1⟩, Sum.inl_injective, fun A hA ↦ ?_⟩
  refine isOpen_compl_iff.mp ⟨?_, fun _ _ ↦ ⟨∅, 0, fun c _ _ ↦ ?_⟩⟩
  · rw [preimage_compl, preimage_image_eq _ (show Injective (old U e) from Sum.inl_injective)]
    exact hA.isOpen_compl
  · rintro ⟨_, _, h⟩
    cases h

private instance [T1Space X] : T1Space (Extension U e) where
  t1 z := by
    cases z with
    | inl x =>
      change IsClosed ({old U e x} : Set (Extension U e))
      simpa only [image_singleton] using
        (old_closed U e).isClosedMap _ (isClosed_singleton (x := x))
    | inr c =>
      refine isOpen_compl_iff.mp ⟨?_, fun _ _ ↦ ⟨∅, c.2.2 + 1, fun d hd _ h ↦ ?_⟩⟩
      · convert isOpen_univ using 1
        ext x
        exact iff_of_true (fun h ↦ by cases h) trivial
      · have he : d = c := Sum.inr.inj h
        exact Nat.not_succ_le_self _ (he ▸ hd)

private instance : SeparableSpace (Extension U e) := by
  refine ⟨range (fresh U e), countable_range _, dense_iff_inter_open.mpr ?_⟩
  rintro A hA ⟨z, hz⟩
  cases z with
  | inr c => exact ⟨_, hz, c, rfl⟩
  | inl x =>
    obtain ⟨s, n, hs⟩ := hA.2 x hz
    obtain ⟨c, hn, hc⟩ := realize e s (fun i ↦ x ∈ U i) n
    exact ⟨_, hs c hn hc, c, rfl⟩

private def cut (i : ι) : Set (Extension U e) :=
  {z | Sum.elim (fun x ↦ x ∈ U i) (reads (e i)) z}

private theorem cut_clopen (i : ι) (hi : IsClopen (U i)) : IsClopen (cut U e i) := by
  classical
  refine ⟨isOpen_compl_iff.mp ⟨hi.isClosed.isOpen_compl, fun x hx ↦
    ⟨{i}, 0, fun c _ hc h ↦ hx ((hc i (Finset.mem_singleton_self _)).mp h)⟩⟩,
    hi.isOpen, fun x hx ↦
      ⟨{i}, 0, fun c _ hc ↦ (hc i (Finset.mem_singleton_self _)).mpr hx⟩⟩

private theorem isolated (A : Set (Extension U e)) :
    IsOpen (A ∩ (range (old U e))ᶜ) := by
  have h x : old U e x ∉ A ∩ (range (old U e))ᶜ := fun hx ↦ hx.2 ⟨x, rfl⟩
  exact ⟨by rw [show old U e ⁻¹' (A ∩ (range (old U e))ᶜ) = ∅ from
    eq_empty_iff_forall_notMem.mpr h]; exact isOpen_empty, fun x hx ↦ (h x hx).elim⟩

private theorem separate {A B : Set (Extension U e)} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (i : ι) (hi : IsClopen (U i)) (ha : old U e ⁻¹' A ⊆ U i)
    (hb : Disjoint (U i) (old U e ⁻¹' B)) : SeparatedNhds A B := by
  let Q := cut U e i
  let D := (range (old U e))ᶜ
  have hQ : IsClopen Q := cut_clopen U e i hi
  refine ⟨(Q \ B) ∪ (A ∩ D), (Qᶜ \ A) ∪ (B ∩ D),
    (hQ.isOpen.sdiff hB).union (isolated U e A),
    (hQ.compl.isOpen.sdiff hA).union (isolated U e B), ?_, ?_, ?_⟩
  · intro z hz
    by_cases h : z ∈ range (old U e)
    · obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨ha hz, disjoint_left.mp hd hz⟩
    exact Or.inr ⟨hz, h⟩
  · intro z hz
    by_cases h : z ∈ range (old U e)
    · obtain ⟨x, rfl⟩ := h
      exact Or.inl ⟨disjoint_right.mp hb hz, disjoint_right.mp hd hz⟩
    exact Or.inr ⟨hz, h⟩
  · exact disjoint_left.mpr fun _ h k ↦ h.elim
      (fun a ↦ k.elim (fun b ↦ b.1 a.1) (fun b ↦ a.2 b.1))
      (fun a ↦ k.elim (fun b ↦ b.2 a.1) (fun b ↦ disjoint_left.mp hd a.1 b.1))

theorem of_separators [T1Space X] (hX : ¬ Shrink X) (hι : #ι ≤ 𝔠)
    (hU : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ i, IsClopen (U i) ∧ ((A ⊆ U i ∧ Disjoint (U i) B) ∨ (B ⊆ U i ∧ Disjoint (U i) A))) :
    SeparableWitness := by
  have he : Nonempty (ι ↪ Set ℕ) := by
    change #ι ≤ #(Set ℕ)
    rwa [mk_set, mk_nat, two_power_aleph0]
  obtain ⟨e⟩ := he
  refine ⟨Extension U e, inferInstance, ⟨⟨?_⟩, inferInstance, fun h ↦
    hX (closedShrink (old_closed U e) h)⟩, inferInstance⟩
  intro A B hA hB hd
  have hc := (old_closed U e).continuous
  obtain ⟨i, hi, h | h⟩ := hU _ _ (hA.preimage hc) (hB.preimage hc) (hd.preimage _)
  · exact separate U e hA hB hd i hi h.1 h.2
  · exact (separate U e hB hA hd.symm i hi h.1 h.2).symm

end TopologyByExample.SeparableDowker

end

-- TbeOp0067 / Splitting
noncomputable section

open Set Function
open Cardinal hiding univ

namespace TopologyByExample.SeparableDowker.Trace

private theorem transversal {ι : Type} [Countable ι] (S : ι → Set OmegaOne)
    (hS : ∀ i, (S i).Infinite) : ∃ f : ι → OmegaOne, Injective f ∧ ∀ i, f i ∈ S i := by
  obtain ⟨r, hr⟩ := exists_injective_nat ι
  have pick (i : ι) (prev : ∀ j, r j < r i → OmegaOne) :
      ∃ x ∈ S i, ∀ j (h : r j < r i), x ≠ prev j h := by
    have : Finite {j // r j < r i} := ((finite_Iio (r i)).preimage hr.injOn).to_subtype
    obtain ⟨x, hx, hn⟩ := (hS i).exists_notMem_finite
      (finite_range (fun j : {j // r j < r i} ↦ prev j.val j.property))
    exact ⟨x, hx, fun j h e ↦ hn ⟨⟨j, h⟩, e.symm⟩⟩
  choose step hstep hd using pick
  let f := (measure r).wf.fix (C := fun _ ↦ OmegaOne) step
  have hf (i) : f i = step i (fun j _ ↦ f j) := WellFounded.fix_eq _ _ _
  have hne {i j} (h : r j < r i) : f i ≠ f j := by
    rw [hf i]
    exact hd i _ j h
  refine ⟨f, fun i j h ↦ hr ?_, fun i ↦ ?_⟩
  · exact le_antisymm (le_of_not_gt fun H ↦ hne H h) (le_of_not_gt fun H ↦ hne H h.symm)
  · rw [hf]
    exact hstep _ _

private theorem split_tests {T : Set (Set OmegaOne)} (hT : T.Countable) (δ : OmegaOne) :
    ∃ A ⊆ Iio δ, ∀ S ∈ T, S ⊆ Iio δ → S.Infinite →
      (S ∩ A).Infinite ∧ (S \ A).Infinite := by
  let I := {S : Set OmegaOne // S ∈ T ∧ S ⊆ Iio δ ∧ S.Infinite}
  have : Countable I := (hT.mono (show {S | S ∈ T ∧ S ⊆ Iio δ ∧ S.Infinite} ⊆ T
    from fun _ h ↦ h.1)).to_subtype
  obtain ⟨f, hf, hm⟩ := transversal (fun t : I × Bool × ℕ ↦ t.1.val) fun t ↦ t.1.property.2.2
  let A : Set OmegaOne := {x | ∃ i n, f (i, true, n) = x}
  refine ⟨A, ?_, fun S hS hs hi ↦ ?_⟩
  · rintro _ ⟨i, n, rfl⟩
    exact i.property.2.1 (hm (i, true, n))
  · let i : I := ⟨S, hS, hs, hi⟩
    have hinf (b : Bool) : (range fun n ↦ f (i, b, n)).Infinite :=
      infinite_range_of_injective fun _ _ e ↦ congrArg (fun t ↦ t.2.2) (hf e)
    constructor
    · refine (hinf true).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨hm (i, true, n), i, n, rfl⟩
    · refine (hinf false).mono ?_
      rintro _ ⟨n, rfl⟩
      refine ⟨hm (i, false, n), ?_⟩
      rintro ⟨j, k, e⟩
      cases hf e

private structure Stage (δ : OmegaOne) where
  tests : Set (Set OmegaOne)
  small : tests.Countable
  cut : Set OmegaOne
  below : cut ⊆ Iio δ
  split : ∀ S ∈ tests, S ⊆ Iio δ → S.Infinite →
    (S ∩ cut).Infinite ∧ (S \ cut).Infinite

private def pieces {δ : OmegaOne} (s : Stage δ) : Set (Set OmegaOne) :=
  ((fun S ↦ S ∩ s.cut) '' s.tests) ∪ ((fun S ↦ S \ s.cut) '' s.tests)

private theorem pieces_countable {δ : OmegaOne} (s : Stage δ) : (pieces s).Countable :=
  (s.small.image _).union (s.small.image _)

variable (B : OmegaOne → Set OmegaOne)

private def step (δ : OmegaOne) (prev : ∀ η, η < δ → Stage η) : Stage δ := by
  let T : Set (Set OmegaOne) := B '' Iio δ ∪ ⋃ η, ⋃ h : η < δ, pieces (prev η h)
  have h := OmegaOne.countable_Iio δ
  have ht : T.Countable := (h.image B).union (h.biUnion fun η hη ↦ pieces_countable (prev η hη))
  exact ⟨T, ht, (split_tests ht δ).choose, (split_tests ht δ).choose_spec.1,
    (split_tests ht δ).choose_spec.2⟩

private def stage : ∀ δ, Stage δ := wellFounded_lt.fix (step B)

private theorem tests_eq (δ : OmegaOne) :
    (stage B δ).tests = B '' Iio δ ∪ ⋃ η < δ, pieces (stage B η) := by
  unfold stage
  rw [WellFounded.fix_eq]
  rfl

private def cut (δ : OmegaOne) : Set OmegaOne := (stage B δ).cut

private theorem survives {δ i : OmegaOne} (hi : i < δ) (hb : B i ⊆ Iio δ) (hinf : (B i).Infinite)
    (F : Finset OmegaOne) (hf : ∀ η ∈ F, δ < η) :
    ∃ S ⊆ B i ∩ cut B δ, S.Infinite ∧ (∀ η ∈ F, Disjoint S (cut B η)) ∧
      ∀ ζ, δ < ζ → (∀ η ∈ F, η < ζ) → S ∈ (stage B ζ).tests := by
  induction F using Finset.induction_on_max with
  | empty =>
    have ht : B i ∈ (stage B δ).tests := by
      rw [tests_eq]
      exact Or.inl (mem_image_of_mem B hi)
    refine ⟨_, Subset.rfl, ((stage B δ).split _ ht hb hinf).1, by simp, fun ζ hζ _ ↦ ?_⟩
    rw [tests_eq]
    exact Or.inr (mem_iUnion₂.mpr ⟨δ, hζ, Or.inl ⟨B i, ht, rfl⟩⟩)
  | insert η F hmax ih =>
    have hη := hf η (Finset.mem_insert_self _ _)
    obtain ⟨S, hs, hsi, hd, ht⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have htest := ht η hη hmax
    have hsub : S ⊆ Iio η := fun _ hx ↦ lt_trans (hb (hs hx).1) hη
    refine ⟨S \ cut B η, sdiff_subset.trans hs,
      ((stage B η).split _ htest hsub hsi).2, ?_, fun ζ _ hζ ↦ ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact disjoint_sdiff_left
      · exact (hd j hj).mono_left sdiff_subset
    · rw [tests_eq]
      exact Or.inr (mem_iUnion₂.mpr ⟨η, hζ η (Finset.mem_insert_self _ _),
        Or.inr ⟨S, htest, rfl⟩⟩)

private theorem close_under (T : OmegaOne → Set OmegaOne) (ht : ∀ θ, (T θ).Countable) (b : OmegaOne) :
    ∃ δ, b < δ ∧ ∀ θ < δ, T θ ⊆ Iio δ := by
  have hnext (a : OmegaOne) : ∃ u, a < u ∧ ∀ θ ≤ a, T θ ⊆ Iio u := by
    obtain ⟨v, hv⟩ := OmegaOne.bddAbove_of_countable
      ((OmegaOne.countable_Iic a).biUnion fun θ _ ↦ ht θ)
    obtain ⟨u, hu⟩ := exists_gt (max a v)
    exact ⟨u, (le_max_left _ _).trans_lt hu, fun θ hθ _ hx ↦
      (hv (mem_iUnion₂.mpr ⟨θ, hθ, hx⟩)).trans_lt ((le_max_right _ _).trans_lt hu)⟩
  choose next hlt hstep using hnext
  let t (n : ℕ) : OmegaOne := Nat.rec b (fun _ a ↦ next a) n
  have hbound := OmegaOne.bddAbove_of_countable (countable_range t)
  refine ⟨⨆ n, t n, (hlt b).trans_le (le_ciSup hbound 1), fun θ hθ x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hθ
  exact lt_of_lt_of_le (hstep (t n) θ hn.le hx) (le_ciSup hbound (n + 1))

theorem mk_omega : #OmegaOne = ℵ₁ := by
  change #(Ordinal.omega (1 : Ordinal.{0})).ToType = ℵ₁
  rw [mk_toType, Ordinal.card_omega]

private theorem enumerate (h : continuum.{0} = ℵ₁) :
    ∃ B : OmegaOne → Set OmegaOne, (∀ i, (B i).Countable) ∧ ∀ S : Set OmegaOne, S.Countable → ∃ i, B i = S := by
  have he : Nonempty ({S : Set OmegaOne // S.Countable} ↪ OmegaOne) := by
    change #{S : Set OmegaOne // S.Countable} ≤ #OmegaOne
    exact (countableSubsets_le (mk_omega.le.trans aleph_one_le_continuum)).trans_eq
      (h.trans mk_omega.symm)
  obtain ⟨e⟩ := he
  have : Nonempty {S : Set OmegaOne // S.Countable} := ⟨∅, countable_empty⟩
  exact ⟨fun i ↦ (invFun e i).val, fun i ↦ (invFun e i).property, fun S hS ↦
    ⟨e ⟨S, hS⟩, congrArg Subtype.val (leftInverse_invFun e.injective ⟨S, hS⟩)⟩⟩

private theorem test_above (hen : ∀ S : Set OmegaOne, S.Countable → ∃ i, B i = S)
    {U : Set OmegaOne} (hU : ¬BddAbove U) (θ : OmegaOne) :
    ∃ i, B i ⊆ U ∩ Ioi θ ∧ (B i).Infinite := by
  have hi : (U ∩ Ioi θ).Infinite := by
    intro hf
    obtain ⟨b, hb⟩ := hf.bddAbove
    obtain ⟨x, hx, h⟩ := not_bddAbove_iff.mp hU (max b θ)
    exact (not_le.mpr ((le_max_left _ _).trans_lt h))
      (hb ⟨hx, (le_max_right _ _).trans_lt h⟩)
  let f := hi.natEmbedding _
  obtain ⟨i, h⟩ := hen _ (countable_range (fun n ↦ (f n).val))
  refine ⟨i, ?_⟩
  rw [h]
  exact ⟨range_subset_iff.mpr fun n ↦ (f n).property,
    infinite_range_of_injective (Subtype.val_injective.comp f.injective)⟩

def Hits (A : OmegaOne → Set OmegaOne) (δ : OmegaOne) (U : Set OmegaOne) : Prop :=
  ∀ θ < δ, ∀ F : Finset OmegaOne, (∀ η ∈ F, δ < η) →
    ∃ ξ ∈ U, θ < ξ ∧ ξ ∈ A δ ∧ ∀ η ∈ F, ξ ∉ A η

private theorem hits_of_closed {U : Set OmegaOne} (i : OmegaOne → OmegaOne)
    (hs : ∀ θ, B (i θ) ⊆ U ∩ Ioi θ) (hi : ∀ θ, (B (i θ)).Infinite)
    {δ : OmegaOne} (hc : ∀ θ < δ, insert (i θ) (B (i θ)) ⊆ Iio δ) : Hits (cut B) δ U := by
  intro θ hθ F hF
  have hh := hc θ hθ
  obtain ⟨S, hsub, hinf, hd, _⟩ := survives B (show i θ < δ from hh (mem_insert _ _))
    (fun x hx ↦ hh (mem_insert_of_mem _ hx)) (hi θ) F hF
  obtain ⟨x, hx⟩ := hinf.nonempty
  obtain ⟨hB, hA⟩ := hsub hx
  exact ⟨x, (hs θ hB).1, (hs θ hB).2, hA, fun η hη ↦ disjoint_left.mp (hd η hη) hx⟩

structure TraceData where

  A : OmegaOne → Set OmegaOne

  below : ∀ δ, A δ ⊆ Iio δ

  hits : ∀ U V : Set OmegaOne, ¬BddAbove U → ¬BddAbove V → ∀ b, ∃ δ,
    b < δ ∧ Hits A δ U ∧ Hits A δ V

theorem exists_system (h : continuum.{0} = ℵ₁) : Nonempty TraceData := by
  obtain ⟨B, hc, he⟩ := enumerate h
  refine ⟨cut B, fun δ ↦ (stage B δ).below, fun U V hU hV b ↦ ?_⟩
  choose i hi hi' using test_above B he hU
  choose j hj hj' using test_above B he hV
  obtain ⟨δ, hδ, ht⟩ := close_under (fun θ ↦
    insert (i θ) (B (i θ)) ∪ insert (j θ) (B (j θ)))
    (fun _ ↦ ((hc _).insert _).union ((hc _).insert _)) b
  exact ⟨δ, hδ, hits_of_closed B i hi hi' (fun θ hθ ↦ subset_union_left.trans (ht θ hθ)),
    hits_of_closed B j hj hj' (fun θ hθ ↦ subset_union_right.trans (ht θ hθ))⟩

end TopologyByExample.SeparableDowker.Trace

end

-- TbeOp0067 / Layers
noncomputable section

open Set Function
open Cardinal hiding univ

namespace TopologyByExample.SeparableDowker.Trace

variable {s : TraceData} {δ η : OmegaOne} {P Q : OmegaOne → Prop}

def Near (s : TraceData) (δ : OmegaOne) (P : OmegaOne → Prop) : Prop :=
  ⊥ < δ → ∃ θ < δ, ∃ F : Finset OmegaOne, (∀ η ∈ F, δ < η) ∧
    ∀ ξ, θ < ξ → ξ ∈ s.A δ → (∀ η ∈ F, ξ ∉ s.A η) → P ξ

theorem Near.mono (hp : Near s δ P) (h : ∀ ξ, P ξ → Q ξ) : Near s δ Q := by
  intro hd
  obtain ⟨θ, hθ, F, hf, hP⟩ := hp hd
  exact ⟨θ, hθ, F, hf, fun ξ hx ha hF ↦ h ξ (hP ξ hx ha hF)⟩

theorem Near.and (hp : Near s δ P) (hq : Near s δ Q) :
    Near s δ (fun ξ ↦ P ξ ∧ Q ξ) := by
  intro hd
  obtain ⟨θ, hθ, F, hf, hP⟩ := hp hd
  obtain ⟨θ', hθ', F', hf', hQ⟩ := hq hd
  refine ⟨max θ θ', max_lt hθ hθ', F ∪ F', fun η hη ↦ ?_, fun ξ hx ha hF ↦ ?_⟩
  · exact (Finset.mem_union.mp hη).elim (hf η) (hf' η)
  · exact ⟨hP ξ ((le_max_left _ _).trans_lt hx) ha fun η hη ↦ hF η (Finset.mem_union_left _ hη),
      hQ ξ ((le_max_right _ _).trans_lt hx) ha fun η hη ↦ hF η (Finset.mem_union_right _ hη)⟩

theorem near_mem (s : TraceData) (δ : OmegaOne) : Near s δ (fun ξ ↦ ξ ∈ s.A δ) :=
  fun hd ↦ ⟨⊥, hd, ∅, by simp, fun _ _ h _ ↦ h⟩

private theorem near_gt (s : TraceData) (h : η < δ) : Near s δ (fun ξ ↦ η < ξ) :=
  fun _ ↦ ⟨η, h, ∅, by simp, fun _ h _ _ ↦ h⟩

private theorem near_avoid (s : TraceData) (h : η ≠ δ) : Near s δ (fun ξ ↦ ξ ∉ s.A η) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (near_gt s h).mono fun _ hx ha ↦ hx.asymm (s.below η ha)
  · exact fun hd ↦ ⟨⊥, hd, {η}, by simpa using h,
      fun _ _ _ hF ↦ hF η (Finset.mem_singleton_self _)⟩

private theorem near_avoid_finite {T : Set OmegaOne} (ht : T.Finite) (hd : δ ∉ T) (s : TraceData) :
    Near s δ (fun ξ ↦ ∀ η ∈ T, ξ ∉ s.A η) := by
  induction T, ht using Set.Finite.induction_on with
  | empty => exact (near_mem s δ).mono fun _ _ _ h ↦ (notMem_empty _ h).elim
  | @insert η T _ _ ih =>
    have hne : η ≠ δ := fun h ↦ hd (h ▸ mem_insert η T)
    have hT : δ ∉ T := fun h ↦ hd (mem_insert_of_mem _ h)
    refine ((near_avoid s hne).and (ih hT)).mono ?_
    intro ξ hx i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · exact hx.1
    · exact hx.2 i hi

structure Point (_s : TraceData) where

  o : OmegaOne

  n : ℕ

instance : TopologicalSpace (Point s) where
  IsOpen U := ∀ δ n, (⟨δ, n + 1⟩ : Point s) ∈ U → Near s δ fun ξ ↦ (⟨ξ, n⟩ : Point s) ∈ U
  isOpen_univ δ _ _ := (near_mem s δ).mono fun _ _ ↦ trivial
  isOpen_inter _ _ hU hV δ n h := (hU δ n h.1).and (hV δ n h.2)
  isOpen_sUnion S hS δ n h := by
    obtain ⟨U, hU, hu⟩ := mem_sUnion.mp h
    exact (hS U hU δ n hu).mono fun _ hx ↦ mem_sUnion.mpr ⟨U, hU, hx⟩

instance : T1Space (Point s) where
  t1 p := by
    apply isOpen_compl_iff.mp
    intro δ n _
    by_cases h : p.o < δ
    · exact (near_gt s h).mono fun ξ hx he ↦ hx.ne (congrArg Point.o (mem_singleton_iff.mp he)).symm
    · exact (near_mem s δ).mono fun ξ hx he ↦
        h ((congrArg Point.o (mem_singleton_iff.mp he)) ▸ s.below δ hx)

private def level (F : Set (Point s)) (n : ℕ) : Set OmegaOne := {ξ | (⟨ξ, n⟩ : Point s) ∈ F}

variable {F G : Set (Point s)} {n : ℕ}

private theorem mem_of_hits (hF : IsClosed F) (hd : ⊥ < δ)
    (hh : Hits s.A δ (level F n)) : (⟨δ, n + 1⟩ : Point s) ∈ F := by
  by_contra hn
  obtain ⟨θ, hθ, T, ht, hp⟩ := hF.isOpen_compl δ n hn hd
  obtain ⟨ξ, hξ, h, ha, hT⟩ := hh θ hθ T ht
  exact hp ξ h ha hT hξ

private theorem higher (hF : IsClosed F) (hn : ¬BddAbove (level F n)) {m : ℕ} (h : n ≤ m) :
    ¬BddAbove (level F m) := by
  induction m, h using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    apply not_bddAbove_iff.mpr
    intro b
    obtain ⟨δ, hd, hh, _⟩ := s.hits _ _ ih ih b
    exact ⟨δ, mem_of_hits hF (bot_le.trans_lt hd) hh, hd⟩

private theorem unbounded_level (h : ¬ F.Countable) : ∃ n, ¬BddAbove (level F n) := by
  by_contra! hf
  apply h
  have hc (n : ℕ) : (level F n).Countable := by
    obtain ⟨β, hβ⟩ := hf n
    exact (OmegaOne.countable_Iic β).mono fun _ hx ↦ hβ hx
  refine (countable_iUnion fun n ↦ (hc n).image (fun ξ ↦ (⟨ξ, n⟩ : Point s))).mono ?_
  rintro ⟨ξ, n⟩ hξ
  exact mem_iUnion.mpr ⟨n, ξ, hξ, rfl⟩

theorem countable_or (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G) :
    F.Countable ∨ G.Countable := by
  by_contra! h
  obtain ⟨m, hm⟩ := unbounded_level h.1
  obtain ⟨n, hn⟩ := unbounded_level h.2
  obtain ⟨δ, hδ, hf, hg⟩ := s.hits _ _ (higher hF hm (le_max_left m n))
    (higher hG hn (le_max_right m n)) ⊥
  exact disjoint_left.mp hd (mem_of_hits hF hδ hf) (mem_of_hits hG hδ hg)

private theorem uncountable_tail (s : TraceData) (n : ℕ) :
    ¬ {p : Point s | n < p.n}.Countable := by
  intro h
  have hc := h.image Point.o
  apply (not_countable_univ (α := OmegaOne))
  apply hc.mono
  intro ξ _
  exact ⟨⟨ξ, n + 1⟩, Nat.lt_succ_self _, rfl⟩

theorem noShrinkTrace (s : TraceData) : ¬Shrink (Point s) := by
  intro h
  let T (n : ℕ) := {p : Point s | n < p.n}
  have ht (n) : IsClosed (T n) := by
    apply isOpen_compl_iff.mp
    intro δ m h
    exact (near_mem s δ).mono fun _ _ hm ↦ h (Nat.lt_succ_of_lt hm)
  have hm : Antitone T := fun _ _ h _ h' ↦ lt_of_le_of_lt h h'
  have he : ⋂ n, T n = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦
    (lt_irrefl p.n) (mem_iInter.mp hp p.n)
  obtain ⟨U, hu, hs, he'⟩ := h T ht hm he
  have hc (n) : (U n)ᶜ.Countable :=
    (countable_or (ht n) (hu n).isClosed_compl (disjoint_compl_right.mono_left (hs n))).resolve_left
      (uncountable_tail s n)
  have hall := countable_iUnion hc
  rw [← compl_iInter, he', compl_empty] at hall
  exact uncountable_tail s 0 (hall.mono (subset_univ _))

private theorem children (s : TraceData) (β : OmegaOne) :
    ∃ R : OmegaOne → OmegaOne → Prop, (∀ δ ≤ β, Near s δ (R δ)) ∧
      (∀ {δ ξ}, R δ ξ → ξ < δ) ∧ (∀ {δ η ξ}, R δ ξ → R η ξ → δ = η) := by
  obtain ⟨r, hr⟩ := countable_iff_exists_injOn.mp (OmegaOne.countable_Iic β)
  let T (δ : OmegaOne) := {η | η ≤ β ∧ r η < r δ}
  let R (δ ξ : OmegaOne) := δ ≤ β ∧ ξ ∈ s.A δ ∧ ∀ η ∈ T δ, ξ ∉ s.A η
  refine ⟨R, fun δ hδ ↦ ?_, fun {_ _} h ↦ s.below _ h.2.1, ?_⟩
  · have ht : (T δ).Finite := by
      refine Set.Finite.of_finite_image (s := T δ) (f := r) ?_ (hr.mono (fun _ h ↦ h.1))
      exact (finite_Iio (r δ)).subset (image_subset_iff.mpr fun _ h ↦ h.2)
    have hd : δ ∉ T δ := fun h ↦ (lt_irrefl _) h.2
    exact ((near_mem s δ).and (near_avoid_finite ht hd s)).mono fun _ h ↦ ⟨hδ, h⟩
  · intro δ η ξ h k
    rcases lt_trichotomy (r δ) (r η) with hl | he | hg
    · exact (k.2.2 δ ⟨h.1, hl⟩ h.2.1).elim
    · exact hr h.1 k.1 he
    · exact (h.2.2 η ⟨k.1, hg⟩ k.2.1).elim

private inductive Paint (F G : Set (Point s)) (R : OmegaOne → OmegaOne → Prop) : Point s → Prop where
  | seed {p} : p ∈ F → Paint F G R p
  | descend {δ ξ n} : R δ ξ → Paint F G R ⟨δ, n + 1⟩ → (⟨ξ, n⟩ : Point s) ∉ G →
      Paint F G R ⟨ξ, n⟩

theorem countable_separator (hF : IsClosed F) (hG : IsClosed G) (hd : Disjoint F G)
    (hc : F.Countable) :
    ∃ C : Set (Point s), C.Countable ∧ IsClopen C ∧ F ⊆ C ∧ Disjoint C G := by
  obtain ⟨β, hb⟩ := OmegaOne.bddAbove_of_countable (hc.image Point.o)
  obtain ⟨R, hR, hlt, hu⟩ := children s β
  let C : Set (Point s) := {p | Paint F G R p}
  have hbound (p) (hp : Paint F G R p) : p.o ≤ β := by
    induction hp with
    | seed h => exact hb (mem_image_of_mem Point.o h)
    | descend h _ _ ih => exact (hlt h).le.trans ih
  have hCG : Disjoint C G := by
    refine disjoint_left.mpr fun p hp ↦ ?_
    cases hp with
    | seed h => exact disjoint_left.mp hd h
    | descend _ _ h => exact h
  refine ⟨C, ?_, ⟨isOpen_compl_iff.mp ?_, ?_⟩, fun _ h ↦ Paint.seed h, hCG⟩
  · have hprod := (OmegaOne.countable_Iic β).prod (countable_univ (α := ℕ))
    apply (hprod.image (fun p ↦ (⟨p.1, p.2⟩ : Point s))).mono
    intro p hp
    exact ⟨(p.o, p.n), ⟨hbound p hp, trivial⟩, rfl⟩
  · intro δ n hp
    rcases le_or_gt δ β with hδ | hδ
    · have hn : (⟨δ, n + 1⟩ : Point s) ∉ F := fun h ↦ hp (Paint.seed h)
      refine ((hR δ hδ).and (hF.isOpen_compl δ n hn)).mono ?_
      intro ξ hx h
      cases h with
      | seed h => exact hx.2 h
      | descend he h _ =>
        obtain rfl := hu hx.1 he
        exact hp h
    · exact (near_gt s hδ).mono fun _ hξ h ↦ hξ.not_ge (hbound _ h)
  · intro δ n hp
    have hn := disjoint_left.mp hCG hp
    exact ((hR δ (hbound _ hp)).and (hG.isOpen_compl δ n hn)).mono fun _ hx ↦
      Paint.descend hx.1 hp hx.2

private theorem mk_point_le (s : TraceData) : #(Point s) ≤ 𝔠 := by
  calc
    _ ≤ #(OmegaOne × ℕ) := mk_le_of_injective (f := fun p ↦ (p.o, p.n)) (by
      rintro ⟨_, _⟩ ⟨_, _⟩ h
      simpa using h)
    _ ≤ 𝔠 := by
      rw [mk_prod, lift_id, lift_id, mk_omega, mk_nat]
      exact (mul_le_mul' aleph_one_le_continuum aleph0_le_continuum).trans_eq continuum_mul_self

theorem of_system (s : TraceData) :
    SeparableWitness := by
  apply of_separators (fun i : {C : Set (Point s) // C.Countable} ↦ i.val)
    (noShrinkTrace s) (countableSubsets_le (mk_point_le s))
  intro F G hF hG hd
  rcases countable_or hF hG hd with h | h
  · obtain ⟨C, hc, ho, hs⟩ := countable_separator hF hG hd h
    exact ⟨⟨C, hc⟩, ho, Or.inl hs⟩
  · obtain ⟨C, hc, ho, hs⟩ := countable_separator hG hF hd.symm h
    exact ⟨⟨C, hc⟩, ho, Or.inr hs⟩

theorem of_ch (h : continuum.{0} = ℵ₁) :
    SeparableWitness :=
  of_system (exists_system h).some

end TopologyByExample.SeparableDowker.Trace

end

-- TbeOp0067 / Walk
noncomputable section

open Set
open Cardinal hiding univ

namespace TopologyByExample.SeparableDowker

open DowkerAlephTwo

private abbrev Index := Option (Pt × Omega2)

private def basic : Index → Set Pt
  | none => ∅
  | some (p, γ) => if γ < p.o then G p.o p.z γ else {p}

private theorem exists_basic {A B : Set Pt} (hB : IsClosed B) (hd : Disjoint A B)
    (p : Pt) : ∃ i, IsClopen (basic i) ∧ Disjoint (basic i) B ∧ (p ∈ A → p ∈ basic i) := by
  by_cases hp : p ∈ A
  · have hpB := disjoint_left.mp hd hp
    by_cases hE : p.o ∈ E
    · obtain ⟨γ, hγ, h⟩ := IsClosed.exists_avoid hB hpB hE
      refine ⟨some (p, γ), ?_⟩
      rw [basic, ite_eq_left hγ]
      refine ⟨⟨isClosed_G _ _ hγ, isOpen_G _ _ hγ⟩, disjoint_left.mpr ?_, fun _ ↦ Or.inl rfl⟩
      rintro ⟨ξ, k⟩ (he | ⟨h₁, h₂, hk⟩)
      · exact he.symm ▸ hpB
      · change k = _ at hk
        rw [hk]
        exact h ξ h₁ h₂
    · refine ⟨some (p, p.o), ?_⟩
      rw [basic, ite_eq_right (lt_irrefl _)]
      exact ⟨⟨isClosed_singleton, isOpen_singleton_of_not_mem hE⟩,
        disjoint_singleton_left.mpr hpB, fun _ ↦ rfl⟩
  · exact ⟨none, isClopen_empty, disjoint_bot_left, fun h ↦ (hp h).elim⟩

private theorem clopen_union (U : ℕ → Set Pt) (hU : ∀ n, IsClopen (U n)) :
    IsClopen (⋃ n, U n) := by
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_iUnion fun n ↦ (hU n).isOpen⟩
  intro p hp hE
  choose γ hγ h using fun n ↦ IsClosed.exists_avoid (hU n).isClosed
    (show p ∉ U n from fun H ↦ hp (mem_iUnion.mpr ⟨n, H⟩)) hE
  obtain ⟨b, hb, hbγ⟩ := exists_bound_of_mem_E hE (countable_range γ)
    (forall_mem_range.mpr hγ)
  refine ⟨b, hb, fun ξ hξ hξp hmem ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact h n ξ ((hbγ _ ⟨n, rfl⟩).trans hξ) hξp hn

private def separator (f : ℕ → Index) : Set core :=
  Subtype.val ⁻¹' ⋃ n, basic (f n)

private theorem bounded_separator {A B : Set core} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hb : ¬ Big (Subtype.val '' A)) :
    ∃ f, IsClopen (separator f) ∧ A ⊆ separator f ∧ Disjoint (separator f) B := by
  obtain ⟨β, hβ⟩ := exists_subset_Le_of_not_big hb
  have hL := (isLindelof_le β).of_isClosed_subset (isClosed_image_core hA) hβ
  have hd' : Disjoint (Subtype.val '' A) (Subtype.val '' B) :=
    (disjoint_image_iff Subtype.val_injective).mpr hd
  choose i hi hiB hiA using exists_basic (isClosed_image_core hB) hd'
  have : Nonempty Pt := ⟨⟨β, 0⟩⟩
  obtain ⟨g, hg⟩ := hL.indexed_countable_subcover (fun p ↦ basic (i p))
    (fun p ↦ (hi p).isOpen) fun p hp ↦ mem_iUnion.mpr ⟨p, hiA p hp⟩
  exact ⟨i ∘ g, (clopen_union _ fun n ↦ hi (g n)).preimage continuous_subtype_val,
    image_subset_iff.mp hg, disjoint_image_right.mp (disjoint_iUnion_left.mpr fun n ↦ hiB (g n))⟩

private theorem mk_sequences (h : ℵ_ 2 ≤ continuum.{0}) : #(ℕ → Index) ≤ 𝔠 := by
  have hI : #Index ≤ 𝔠 := by
    rw [show Index = Option (Pt × Omega2) by rfl, mk_option, mk_prod, lift_id, lift_id, mk_pt,
      mk_omega2, succ_aleph, one_add_one_eq_two]
    exact (add_le_add ((mul_le_mul' h h).trans_eq continuum_mul_self) le_rfl).trans_eq
      (Cardinal.add_eq_left aleph0_le_continuum (one_le_aleph0.trans aleph0_le_continuum))
  rw [mk_arrow, lift_id, mk_nat, lift_aleph0]
  exact (power_le_power_right hI).trans_eq continuum_power_aleph0

theorem of_aleph_two_le (h : ℵ_ 2 ≤ continuum.{0}) :
    SeparableWitness := by
  apply of_separators separator noShrinkCore (mk_sequences h)
  intro A B hA hB hd
  by_cases ha : Big (Subtype.val '' A)
  · have hb : ¬ Big (Subtype.val '' B) :=
      core_spec (isClosed_image_core hA) (isClosed_image_core hB) (Subtype.coe_image_subset _ _)
        (Subtype.coe_image_subset _ _) ((disjoint_image_iff Subtype.val_injective).mpr hd) ha
    obtain ⟨f, hf, hs⟩ := bounded_separator hB hA hd.symm hb
    exact ⟨f, hf, Or.inr hs⟩
  · obtain ⟨f, hf, hs⟩ := bounded_separator hA hB hd ha
    exact ⟨f, hf, Or.inl hs⟩

end TopologyByExample.SeparableDowker

end

-- Continuum dichotomy
noncomputable section

open Cardinal

namespace TopologyByExample.SeparableDowker

theorem proved : SeparableWitness := by
  rcases lt_or_eq_of_le aleph_one_le_continuum.{0} with h | h
  · apply of_aleph_two_le
    simpa only [succ_aleph, one_add_one_eq_two] using Order.succ_le_of_lt h
  · exact Trace.of_ch h.symm

end TopologyByExample.SeparableDowker

end

theorem Conjectures.BookProblems.BookProblem489 : (by
  classical
  exact
    ∃ (X : Type) (_ : TopologicalSpace X), (T4Space (X) ∧ ¬ NormalSpace ((X) × unitInterval)) ∧ TopologicalSpace.SeparableSpace X) := by
  obtain ⟨X, topX, ⟨normal, sep, fail⟩, dense⟩ := TopologyByExample.SeparableDowker.proved
  exact ⟨X, topX, ⟨@T4Space.mk X topX sep normal, fun _ => fail TopologyByExample.shrinkOfNormal⟩, dense⟩
