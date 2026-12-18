import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052ClassFormulasPart000
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052
universe u
open Subgroup
section CoprimeSemidirect

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isComplement'_of_normal_inf_sup {X : Type*} [Group X]
    (P H : Subgroup X) [hP : P.Normal] (hinf : P ⊓ H = ⊥) (hsup : P ⊔ H = ⊤) :
    IsComplement' P H := by
  rw [Subgroup.isComplement'_def]
  constructor
  · rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
    change p₁.1 * h₁.1 = p₂.1 * h₂.1 at heq
    have hmem : p₂.1⁻¹ * p₁.1 = h₂.1 * h₁.1⁻¹ := by
      calc p₂.1⁻¹ * p₁.1 = p₂.1⁻¹ * (p₁.1 * h₁.1) * h₁.1⁻¹ := by group
        _ = p₂.1⁻¹ * (p₂.1 * h₂.1) * h₁.1⁻¹ := by rw [heq]
        _ = h₂.1 * h₁.1⁻¹ := by group
    have hboth : p₂.1⁻¹ * p₁.1 ∈ P ⊓ H :=
      ⟨P.mul_mem (P.inv_mem p₂.2) p₁.2, hmem ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
    rw [hinf, Subgroup.mem_bot] at hboth
    have hp : p₁ = p₂ := Subtype.ext (by
      calc p₁.1 = p₂.1 * (p₂.1⁻¹ * p₁.1) := by group
        _ = p₂.1 * 1 := by rw [hboth]
        _ = p₂.1 := mul_one _)
    have hh : h₁ = h₂ := Subtype.ext (by
      have h1 : h₂.1 * h₁.1⁻¹ = 1 := hmem.symm.trans hboth
      calc h₁.1 = (h₂.1 * h₁.1⁻¹)⁻¹ * h₂.1 := by group
        _ = 1⁻¹ * h₂.1 := by rw [h1]
        _ = h₂.1 := by group)
    exact Prod.ext hp hh
  · intro x
    have hx : x ∈ (P ⊔ H : Subgroup X) := hsup.symm ▸ Subgroup.mem_top x
    rw [← SetLike.mem_coe, Subgroup.normal_mul P H] at hx
    obtain ⟨p, hp, h, hh, rfl⟩ := hx
    exact ⟨(⟨p, hp⟩, ⟨h, hh⟩), rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem cyclic_complements_conjugate {G : Type u} [Group G] [Finite G]
    (N C₁ C₂ : Subgroup G) [hN : N.Normal]
    (h1 : IsComplement' N C₁) (h2 : IsComplement' N C₂)
    [hcyc : IsCyclic C₁] (hcop : Nat.Coprime (Nat.card N) (Nat.card C₁)) :
    ∃ n ∈ N, C₂ = C₁.map (MulAut.conj n).toMonoidHom := by
  induction hn : Nat.card C₁ using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    have hcard_eq : Nat.card C₂ = Nat.card C₁ := by
      rw [← h1.symm.index_eq_card, ← h2.symm.index_eq_card]
    by_cases hm1 : m ≤ 1
    · have hc1 : Nat.card C₁ = 1 := by
        have hpos : 0 < Nat.card C₁ := Nat.card_pos
        omega
      have hbot1 : C₁ = ⊥ := Subgroup.card_eq_one.mp hc1
      have hbot2 : C₂ = ⊥ := Subgroup.card_eq_one.mp (hcard_eq.trans hc1)
      refine ⟨1, N.one_mem, ?_⟩
      rw [hbot1, hbot2, Subgroup.map_bot]
    · have hm_gt : 1 < m := by omega
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have : Fact p.Prime := ⟨hp⟩
      
      have e12 : C₁ ≃* C₂ := h1.symm.QuotientMulEquiv.symm.trans h2.symm.QuotientMulEquiv
      have hcyc2 : IsCyclic C₂ := isCyclic_of_surjective e12.toMonoidHom e12.surjective
      have hC1_comm : ∀ a b : C₁, a * b = b * a := fun a b => mul_comm' a b
      have hC2_comm : ∀ a b : C₂, a * b = b * a := fun a b => mul_comm' a b
      
      obtain ⟨P₁⟩ := Sylow.nonempty (p := p) (G := C₁)
      obtain ⟨P₂⟩ := Sylow.nonempty (p := p) (G := C₂)
      let S₁ : Subgroup G := (P₁ : Subgroup C₁).map C₁.subtype
      let S₂ : Subgroup G := (P₂ : Subgroup C₂).map C₂.subtype
      have hndvd_N : ¬ p ∣ Nat.card N := fun h =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h (hn.symm ▸ hp_dvd))
      have hG_card : Nat.card G = Nat.card N * Nat.card C₁ := by
        rw [← h1.symm.index_eq_card, Subgroup.card_mul_index]
      have hS1_idx : ¬ p ∣ S₁.index := by
        have hcard_S1 : Nat.card S₁ = Nat.card P₁ :=
          Subgroup.card_map_of_injective C₁.subtype_injective
        have hlag_G := Subgroup.card_mul_index S₁
        have hlag_C1 := Subgroup.card_mul_index (P₁ : Subgroup C₁)
        have hidx_eq : S₁.index = Nat.card N * (P₁ : Subgroup C₁).index := by
          have hpos : 0 < Nat.card P₁ := Nat.card_pos
          apply Nat.eq_of_mul_eq_mul_left hpos
          calc Nat.card P₁ * S₁.index = Nat.card S₁ * S₁.index := by rw [hcard_S1]
            _ = Nat.card G := hlag_G
            _ = Nat.card N * Nat.card C₁ := hG_card
            _ = Nat.card N * (Nat.card P₁ * (P₁ : Subgroup C₁).index) := by rw [hlag_C1]
            _ = Nat.card P₁ * (Nat.card N * (P₁ : Subgroup C₁).index) := by ring
        rw [hidx_eq]
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with hN_dvd | hP1_dvd
        · exact hndvd_N hN_dvd
        · exact P₁.not_dvd_index hP1_dvd
      have hS2_idx : ¬ p ∣ S₂.index := by
        have hcard_S2 : Nat.card S₂ = Nat.card P₂ :=
          Subgroup.card_map_of_injective C₂.subtype_injective
        have hlag_G := Subgroup.card_mul_index S₂
        have hlag_C2 := Subgroup.card_mul_index (P₂ : Subgroup C₂)
        have hidx_eq : S₂.index = Nat.card N * (P₂ : Subgroup C₂).index := by
          have hpos : 0 < Nat.card P₂ := Nat.card_pos
          apply Nat.eq_of_mul_eq_mul_left hpos
          calc Nat.card P₂ * S₂.index = Nat.card S₂ * S₂.index := by rw [hcard_S2]
            _ = Nat.card G := hlag_G
            _ = Nat.card N * Nat.card C₂ := by rw [hG_card, hcard_eq]
            _ = Nat.card N * (Nat.card P₂ * (P₂ : Subgroup C₂).index) := by rw [hlag_C2]
            _ = Nat.card P₂ * (Nat.card N * (P₂ : Subgroup C₂).index) := by ring
        rw [hidx_eq]
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with hN_dvd | hP2_dvd
        · exact hndvd_N hN_dvd
        · exact P₂.not_dvd_index hP2_dvd
      let Syl₁ : Sylow p G := (P₁.isPGroup.map C₁.subtype).toSylow hS1_idx
      let Syl₂ : Sylow p G := (P₂.isPGroup.map C₂.subtype).toSylow hS2_idx
      
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Syl₁ Syl₂
      obtain ⟨⟨n₁, c₁⟩, hnc⟩ := (Subgroup.isComplement'_def.mp h1).2 g
      have hg_eq : n₁.1 * c₁.1 = g := hnc
      have hS2_eq : S₂ = S₁.map (MulAut.conj n₁.1).toMonoidHom := by
        have h1_smul : ((g • Syl₁ : Sylow p G) : Subgroup G) = S₂ := by
          rw [hg]; exact IsPGroup.toSylow_coe _ _
        have h2_smul : ((g • Syl₁ : Sylow p G) : Subgroup G) = S₁.map (MulAut.conj g).toMonoidHom := by
          rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def, IsPGroup.toSylow_coe]
          rfl
        have hc1_norm : S₁.map (MulAut.conj c₁.1).toMonoidHom = S₁ := by
          ext x
          simp only [Subgroup.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨z, hz, rfl⟩ := hy
            have hcomm : (MulAut.conj c₁.1).toMonoidHom z.1 = z.1 := by
              have hc : c₁.1 * z.1 = z.1 * c₁.1 := congrArg Subtype.val (hC1_comm c₁ z)
              change c₁.1 * z.1 * c₁.1⁻¹ = z.1
              calc c₁.1 * z.1 * c₁.1⁻¹ = z.1 * c₁.1 * c₁.1⁻¹ := by rw [hc]
                _ = z.1 := by group
            change (MulAut.conj c₁.1).toMonoidHom z.1 ∈ S₁
            rw [hcomm]; exact ⟨z, hz, rfl⟩
          · intro hx
            obtain ⟨z, hz, rfl⟩ := hx
            refine ⟨z.1, ⟨z, hz, rfl⟩, ?_⟩
            have hc : c₁.1 * z.1 = z.1 * c₁.1 := congrArg Subtype.val (hC1_comm c₁ z)
            change c₁.1 * z.1 * c₁.1⁻¹ = z.1
            calc c₁.1 * z.1 * c₁.1⁻¹ = z.1 * c₁.1 * c₁.1⁻¹ := by rw [hc]
              _ = z.1 := by group
        have hconj_comp : (MulAut.conj (n₁.1 * c₁.1)).toMonoidHom =
            (MulAut.conj n₁.1).toMonoidHom.comp (MulAut.conj c₁.1).toMonoidHom := by
          ext x; simp [MulAut.conj_apply, mul_assoc]
        rw [← h1_smul, h2_smul, ← hg_eq, hconj_comp, ← Subgroup.map_map, hc1_norm]
      
      let C₁' : Subgroup G := C₁.map (MulAut.conj n₁.1).toMonoidHom
      have hS2_le_C1' : S₂ ≤ C₁' := by
        rw [hS2_eq]
        exact Subgroup.map_mono (Subgroup.map_subtype_le _)
      have hS2_le_C2 : S₂ ≤ C₂ := Subgroup.map_subtype_le _
      have h1' : IsComplement' N C₁' := by
        have hN_map : N.map (MulAut.conj n₁.1).toMonoidHom = N := by
          ext x
          simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hN.conj_mem y hy n₁.1,
            fun hx => ⟨n₁.1⁻¹ * x * n₁.1, by simpa using hN.conj_mem x hx n₁.1⁻¹, by group⟩⟩
        have hinf : N ⊓ C₁' = ⊥ := by
          rw [eq_bot_iff]
          rintro x ⟨hxN, a, haC, rfl⟩
          have haN : a ∈ N := by
            have h1 := hN.conj_mem _ hxN n₁.1⁻¹
            change n₁.1⁻¹ * (n₁.1 * a * n₁.1⁻¹) * (n₁.1⁻¹)⁻¹ ∈ N at h1
            rwa [show n₁.1⁻¹ * (n₁.1 * a * n₁.1⁻¹) * (n₁.1⁻¹)⁻¹ = a by group] at h1
          have habot : a ∈ N ⊓ C₁ := ⟨haN, haC⟩
          rw [h1.disjoint.eq_bot, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        have hsup : N ⊔ C₁' = ⊤ := by
          rw [← hN_map, ← Subgroup.map_sup, h1.sup_eq_top,
            Subgroup.map_top_of_surjective _ (MulAut.conj n₁.1).surjective]
        exact isComplement'_of_normal_inf_sup N C₁' hinf hsup
      
      let M : Subgroup G := Subgroup.normalizer S₂
      have hC1'_le_M : C₁' ≤ M := by
        rintro x ⟨a, ha, rfl⟩
        rw [Subgroup.mem_normalizer_iff]
        intro s
        let ax := (MulAut.conj n₁.1).toMonoidHom a
        have hcomm : ∀ y ∈ C₁', ax * y * ax⁻¹ = y := by
          rintro y ⟨b, hb, rfl⟩
          have hc : a * b = b * a := congrArg Subtype.val (hC1_comm ⟨a, ha⟩ ⟨b, hb⟩)
          change (n₁.1 * a * n₁.1⁻¹) * (n₁.1 * b * n₁.1⁻¹) * (n₁.1 * a * n₁.1⁻¹)⁻¹ = n₁.1 * b * n₁.1⁻¹
          calc n₁.1 * a * n₁.1⁻¹ * (n₁.1 * b * n₁.1⁻¹) * (n₁.1 * a * n₁.1⁻¹)⁻¹
              = n₁.1 * (a * b) * a⁻¹ * n₁.1⁻¹ := by group
            _ = n₁.1 * (b * a) * a⁻¹ * n₁.1⁻¹ := by rw [hc]
            _ = n₁.1 * b * n₁.1⁻¹ := by group
        change s ∈ S₂ ↔ ax * s * ax⁻¹ ∈ S₂
        constructor
        · intro hs; rw [hcomm s (hS2_le_C1' hs)]; exact hs
        · intro hs
          have h2 := hcomm (ax * s * ax⁻¹) (hS2_le_C1' hs)
          have h3 : ax * s * ax⁻¹ = s := by
            have h4 := congrArg (fun z => ax⁻¹ * z * ax) h2
            simpa [mul_assoc] using h4
          rwa [h3] at hs
      have hC2_le_M : C₂ ≤ M := by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro s
        have hcomm : ∀ y ∈ C₂, x * y * x⁻¹ = y := by
          intro y hy
          have hc : x * y = y * x := congrArg Subtype.val (hC2_comm ⟨x, hx⟩ ⟨y, hy⟩)
          calc x * y * x⁻¹ = y * x * x⁻¹ := by rw [hc]
            _ = y := by group
        constructor
        · intro hs; rw [hcomm s (hS2_le_C2 hs)]; exact hs
        · intro hs
          have h2 := hcomm (x * s * x⁻¹) (hS2_le_C2 hs)
          have h3 : x * s * x⁻¹ = s := by
            have h4 := congrArg (fun z => x⁻¹ * z * x) h2
            simpa [mul_assoc] using h4
          rwa [h3] at hs
      
      let S₂' : Subgroup M := S₂.subgroupOf M
      have : S₂'.Normal := Subgroup.normal_in_normalizer
      let π : M →* M ⧸ S₂' := QuotientGroup.mk' S₂'
      let N_M : Subgroup M := N.subgroupOf M
      have : N_M.Normal := Subgroup.normal_subgroupOf
      let N' : Subgroup (M ⧸ S₂') := N_M.map π
      have : N'.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective S₂')
      let C₁'' : Subgroup (M ⧸ S₂') := (C₁'.subgroupOf M).map π
      let C₂'' : Subgroup (M ⧸ S₂') := (C₂.subgroupOf M).map π
      
      have hinf_M1 : N_M ⊓ C₁'.subgroupOf M = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hxM⟩ ⟨hxN, hxC⟩
        have hxbot : x ∈ N ⊓ C₁' := ⟨hxN, hxC⟩
        rw [h1'.disjoint.eq_bot, Subgroup.mem_bot] at hxbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hxbot)
      have hsup_M1 : N_M ⊔ C₁'.subgroupOf M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hxM⟩ _
        obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.isComplement'_def.mp h1').2 x
        have hab' : a.1 * b.1 = x := hab
        have haM : a.1 ∈ M := by
          have : a.1 = x * b.1⁻¹ := by rw [← hab']; group
          rw [this]; exact M.mul_mem hxM (M.inv_mem (hC1'_le_M b.2))
        have hmul : (⟨x, hxM⟩ : M) = ⟨a.1, haM⟩ * ⟨b.1, hC1'_le_M b.2⟩ := Subtype.ext hab'.symm
        rw [hmul]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
      have hinf_M2 : N_M ⊓ C₂.subgroupOf M = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hxM⟩ ⟨hxN, hxC⟩
        have hxbot : x ∈ N ⊓ C₂ := ⟨hxN, hxC⟩
        rw [h2.disjoint.eq_bot, Subgroup.mem_bot] at hxbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hxbot)
      have hsup_M2 : N_M ⊔ C₂.subgroupOf M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hxM⟩ _
        obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.isComplement'_def.mp h2).2 x
        have hab' : a.1 * b.1 = x := hab
        have haM : a.1 ∈ M := by
          have : a.1 = x * b.1⁻¹ := by rw [← hab']; group
          rw [this]; exact M.mul_mem hxM (M.inv_mem (hC2_le_M b.2))
        have hmul : (⟨x, hxM⟩ : M) = ⟨a.1, haM⟩ * ⟨b.1, hC2_le_M b.2⟩ := Subtype.ext hab'.symm
        rw [hmul]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
      
      have hcomp1'' : IsComplement' N' C₁'' := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro q ⟨⟨a, haN, rfl⟩, ⟨b, hbC, hba⟩⟩
          have hmem : b⁻¹ * a ∈ S₂' := QuotientGroup.eq.mp hba
          have haC : a ∈ C₁'.subgroupOf M := by
            have h1 : a = b * (b⁻¹ * a) := by group
            rw [h1]
            exact (C₁'.subgroupOf M).mul_mem hbC (hS2_le_C1' hmem)
          have habot : a ∈ N_M ⊓ C₁'.subgroupOf M := ⟨haN, haC⟩
          rw [hinf_M1, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        · rw [← Subgroup.map_sup, hsup_M1,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective S₂')]
      have hcomp2'' : IsComplement' N' C₂'' := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro q ⟨⟨a, haN, rfl⟩, ⟨b, hbC, hba⟩⟩
          have hmem : b⁻¹ * a ∈ S₂' := QuotientGroup.eq.mp hba
          have haC : a ∈ C₂.subgroupOf M := by
            have h1 : a = b * (b⁻¹ * a) := by group
            rw [h1]
            exact (C₂.subgroupOf M).mul_mem hbC (hS2_le_C2 hmem)
          have habot : a ∈ N_M ⊓ C₂.subgroupOf M := ⟨haN, haC⟩
          rw [hinf_M2, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        · rw [← Subgroup.map_sup, hsup_M2,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective S₂')]
      
      have hC1'_equiv : C₁ ≃* C₁'.subgroupOf M :=
        { toFun := fun c => ⟨⟨MulAut.conj n₁.1 c.1, hC1'_le_M ⟨c.1, c.2, rfl⟩⟩, ⟨c.1, c.2, rfl⟩⟩
          invFun := fun c => ⟨(MulAut.conj n₁.1).symm c.1.1, by
            obtain ⟨a, ha, hae⟩ := c.2
            have hae' : (MulAut.conj n₁.1) a = c.1.1 := hae
            have : (MulAut.conj n₁.1).symm c.1.1 = a := by rw [← hae']; simp [MulAut.conj_apply]; group
            rwa [this]⟩
          left_inv := fun c => by ext; simp [MulAut.conj_apply]; group
          right_inv := fun c => by ext; simp [MulAut.conj_apply]; group
          map_mul' := fun a b => by ext; simp }
      have hC1''_cyc : IsCyclic C₁'' := by
        let f : C₁ →* C₁'' :=
          { toFun := fun c => ⟨π (hC1'_equiv c), ⟨hC1'_equiv c, (hC1'_equiv c).2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩
          refine ⟨hC1'_equiv.symm ⟨x, hx⟩, ?_⟩
          ext; simp [f]
        exact isCyclic_of_surjective f hf_surj
      have hS2_gt1 : 1 < Nat.card S₂ := by
        have hcard_S2 : Nat.card S₂ = Nat.card P₂ :=
          Subgroup.card_map_of_injective C₂.subtype_injective
        rw [hcard_S2]
        have hp_dvd_C2 : p ∣ Nat.card C₂ := by rw [hcard_eq, hn]; exact hp_dvd
        have hne_bot : (P₂ : Subgroup C₂) ≠ ⊥ := P₂.ne_bot_of_dvd_card hp_dvd_C2
        exact one_lt_card_iff_ne_bot.mpr hne_bot
      have hC1''_lt : Nat.card C₁'' < m := by

        let f : C₁'.subgroupOf M →* C₁'' :=
          { toFun := fun c => ⟨π c.1, ⟨c.1, c.2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hker_card : Nat.card f.ker = Nat.card S₂ := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨x, _⟩, hxker⟩ => ⟨x.1, by
                have h1 : π x = 1 := congrArg Subtype.val hxker
                exact (QuotientGroup.eq_one_iff x).mp h1⟩
              invFun := fun ⟨s, hs⟩ => ⟨⟨⟨s, hC1'_le_M (hS2_le_C1' hs)⟩, hS2_le_C1' hs⟩, by
                ext; exact (QuotientGroup.eq_one_iff _).mpr hs⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hfirst : Nat.card (C₁'.subgroupOf M ⧸ f.ker) = Nat.card C₁'' :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        have hlag := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, hfirst, hker_card, ← Nat.card_congr hC1'_equiv.toEquiv, hn] at hlag
        have hpos : 0 < Nat.card C₁'' := Nat.card_pos
        nlinarith
      have hN'_dvd : Nat.card N' ∣ Nat.card N := by
        have h1 : Nat.card N' ∣ Nat.card N_M := by
          let f : N_M →* N' :=
            { toFun := fun a => ⟨π a.1, ⟨a.1, a.2, rfl⟩⟩
              map_one' := by ext; simp
              map_mul' := fun a b => by ext; simp }
          have hfs : Function.Surjective f := by
            rintro ⟨q, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfs).toEquiv
          rw [← hcard, ← Subgroup.index_eq_card]
          exact Subgroup.index_dvd_card f.ker
        have h2 : Nat.card N_M ∣ Nat.card N := by
          have hcard_eq_inf : Nat.card N_M = Nat.card ((M.subgroupOf N) : Subgroup N) := by
            apply Nat.card_congr
            exact
              { toFun := fun ⟨⟨x, hxM⟩, hxN⟩ => ⟨⟨x, hxN⟩, hxM⟩
                invFun := fun ⟨⟨x, hxN⟩, hxM⟩ => ⟨⟨x, hxM⟩, hxN⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hcard_eq_inf]
          exact Subgroup.card_subgroup_dvd_card _
        exact dvd_trans h1 h2
      have hC1''_dvd : Nat.card C₁'' ∣ Nat.card C₁ := by
        let f : C₁ →* C₁'' :=
          { toFun := fun c => ⟨π (hC1'_equiv c), ⟨hC1'_equiv c, (hC1'_equiv c).2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hfs : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩
          exact ⟨hC1'_equiv.symm ⟨x, hx⟩, by ext; simp [f]⟩
        have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfs).toEquiv
        rw [← hcard, ← Subgroup.index_eq_card]
        exact Subgroup.index_dvd_card f.ker
      have hcop'' : Nat.Coprime (Nat.card N') (Nat.card C₁'') :=
        (hcop.coprime_dvd_left hN'_dvd).coprime_dvd_right hC1''_dvd
      
      obtain ⟨q, hqN', hconj''⟩ := ih (Nat.card C₁'') hC1''_lt N' C₁'' C₂'' hcomp1'' hcomp2'' hcop'' rfl
      obtain ⟨n₂, hn₂N, rfl⟩ := hqN'
      refine ⟨n₂.1 * n₁.1, N.mul_mem hn₂N n₁.2, ?_⟩
      have hconj_comp2 : (MulAut.conj (n₂.1 * n₁.1)).toMonoidHom =
          (MulAut.conj n₂.1).toMonoidHom.comp (MulAut.conj n₁.1).toMonoidHom := by
        ext y; simp [MulAut.conj_apply, mul_assoc]
      ext x
      rw [hconj_comp2, ← Subgroup.map_map]
      change x ∈ C₂ ↔ x ∈ C₁'.map (MulAut.conj n₂.1).toMonoidHom
      constructor
      · intro hxC2
        have hxM : x ∈ M := hC2_le_M hxC2
        have hqC2 : π ⟨x, hxM⟩ ∈ C₂'' := ⟨⟨x, hxM⟩, hxC2, rfl⟩
        rw [hconj''] at hqC2
        obtain ⟨y', hy'C1'', hy'eq⟩ := hqC2
        obtain ⟨y, hyC1', rfl⟩ := hy'C1''
        have hmem_S2 : (n₂ * y * n₂⁻¹)⁻¹ * ⟨x, hxM⟩ ∈ S₂' := by
          apply QuotientGroup.eq.mp
          change π (n₂ * y * n₂⁻¹) = π ⟨x, hxM⟩
          rw [map_mul, map_mul, map_inv]
          exact hy'eq
        have hprod : x = n₂.1 * (y.1 * (n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1)) * n₂.1⁻¹ := by
          group
        
        have hs_in_S2 : (n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x ∈ S₂ := hmem_S2
        have hconj_s : n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1 ∈ S₂ := by
          have hn2_inv : n₂.1⁻¹ ∈ M := M.inv_mem n₂.2
          have := (Subgroup.mem_normalizer_iff.mp hn2_inv ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x)).mp hs_in_S2
          simpa using this
        refine ⟨y.1 * (n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1),
          C₁'.mul_mem hyC1' (hS2_le_C1' hconj_s), ?_⟩
        exact hprod.symm
      · rintro ⟨y, hyC1', rfl⟩
        have hyM : y ∈ M := hC1'_le_M hyC1'
        have hqC1 : π (n₂ * ⟨y, hyM⟩ * n₂⁻¹) ∈ C₂'' := by
          rw [hconj'']
          exact ⟨π ⟨y, hyM⟩, ⟨⟨y, hyM⟩, hyC1', rfl⟩, by simp [MulAut.conj_apply]⟩
        obtain ⟨z, hzC2, hz_eq⟩ := hqC1
        have hmem_S2 : z⁻¹ * (n₂ * ⟨y, hyM⟩ * n₂⁻¹) ∈ S₂' := QuotientGroup.eq.mp hz_eq
        have heq_x : (MulAut.conj n₂.1).toMonoidHom y = z.1 * (z.1⁻¹ * (n₂.1 * y * n₂.1⁻¹)) := by
          change n₂.1 * y * n₂.1⁻¹ = _; group
        rw [heq_x]
        exact C₂.mul_mem hzC2 (hS2_le_C2 hmem_S2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def centralizerIn {X : Type*} [Group X] (P : Subgroup X) (u v : X) : Subgroup X :=
  P ⊓ Subgroup.centralizer ({u, v} : Set X)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def commPairFinset (H : Type*) [Group H] [Finite H] : Finset (H × H) :=
  letI := Fintype.ofFinite H
  letI := Classical.decEq H
  Finset.univ.filter (fun p : H × H => p.1 * p.2 = p.2 * p.1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma mem_commPairFinset {H : Type*} [Group H] [Finite H] (p : H × H) :
    p ∈ commPairFinset H ↔ p.1 * p.2 = p.2 * p.1 := by
  unfold commPairFinset
  simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_commPairFinset {H : Type*} [Group H] [Finite H] :
    (commPairFinset H).card = Nat.card H * classNum H := by
  rw [← commPairs_eq_card_mul_classNum]
  unfold commPairs
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨p, (mem_commPairFinset p).mp hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, (mem_commPairFinset p).mpr hp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def conjAction {X : Type*} [Group X] (P : Subgroup X) [P.Normal] (H : Subgroup X) :
    H →* MulAut P where
  toFun h := cf_conjAutNormal P h.1
  map_one' := conjAutNormal_one P
  map_mul' a b := conjAutNormal_mul P a.1 b.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_semidirect_classNum {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] (hcomp : IsComplement' P H)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H)) :
    Nat.card H * classNum X =
      ∑ p ∈ commPairFinset H, classNum (centralizerIn P p.1.1 p.2.1) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype P := Fintype.ofFinite P
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (X ⧸ P) := Fintype.ofFinite (X ⧸ P)
  
  have hfiber_uv : ∀ u v : H, u.1 * v.1 = v.1 * u.1 →
      fiberCommCount P (QuotientGroup.mk u.1) (QuotientGroup.mk v.1) =
        Nat.card P * classNum (centralizerIn P u.1 v.1) := by
    intro u v huv
    
    set m := Nat.card P
    set k := orderOf u.1
    have hk_dvd_H : k ∣ Nat.card H := by
      rw [show k = orderOf u from (Subgroup.orderOf_mk u.1 u.2).symm]
      exact orderOf_dvd_natCard u
    have hmk_cop : Nat.Coprime m k := hcop.coprime_dvd_right hk_dvd_H
    let a : ℤ := Nat.gcdA m k
    let b : ℤ := Nat.gcdB m k
    have hbez : (m : ℤ) * a + (k : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab m k
      rw [hmk_cop.gcd_eq_one] at h
      exact h.symm

    have hxk_in_P : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 → x ^ k ∈ P := by
      intro x hx
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hx, ← QuotientGroup.mk_pow,
        pow_orderOf_eq_one, QuotientGroup.mk_one]
    have hxmk_one : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 →
        x ^ (m * k) = 1 := by
      intro x hx
      have hp_mem : x ^ k ∈ P := hxk_in_P x hx
      rw [mul_comm, pow_mul]
      have h1 : (⟨x ^ k, hp_mem⟩ : P) ^ m = 1 := by
        have : Fintype P := Fintype.ofFinite P
        rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      exact congrArg Subtype.val h1
    
    let ConjU := { w : X // ∃ p : P, p.1 * u.1 * p.1⁻¹ = w }
    let L : Subgroup X := P ⊓ Subgroup.centralizer ({u.1} : Set X)
    have hConjU_card : Nat.card ConjU * Nat.card L = Nat.card P := by
      let actP : MulAction P X :=
        { smul := fun p x => p.1 * x * p.1⁻¹
          one_smul := fun x => by change 1 * x * 1⁻¹ = x; group
          mul_smul := fun p q x => by change (p.1 * q.1) * x * (p.1 * q.1)⁻¹ =
            p.1 * (q.1 * x * q.1⁻¹) * p.1⁻¹; group }
      have : Fintype (@MulAction.orbit P X actP.toSMul u.1) := Fintype.ofFinite _
      have : Fintype (@MulAction.stabilizer P X _ actP u.1) := Fintype.ofFinite _
      have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group P X _ actP u.1 _ _ _
      have h1 : Nat.card ConjU = Fintype.card (@MulAction.orbit P X actP.toSMul u.1) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.refl _)
      have h2 : Nat.card L = Fintype.card (@MulAction.stabilizer P X _ actP u.1) := by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨x, hxP, hxC⟩ => ⟨⟨x, hxP⟩, by
              change x * u.1 * x⁻¹ = u.1
              have hcomm : u.1 * x = x * u.1 :=
                Subgroup.mem_centralizer_iff.mp hxC u.1 (Set.mem_singleton _)
              rw [← hcomm]; group⟩
            invFun := fun ⟨⟨x, hxP⟩, hxS⟩ => ⟨x, hxP, by
              show x ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro z hz
              rw [Set.mem_singleton_iff.mp hz]
              have h1 : x * u.1 * x⁻¹ = u.1 := hxS
              calc u.1 * x = (x * u.1 * x⁻¹) * x := by rw [h1]
                _ = x * u.1 := by group⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2, Nat.card_eq_fintype_card]
      exact hst
    
    have hxH_mem : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 →
        ∃ p : P, p.1 * u.1 * p.1⁻¹ = x ^ ((m : ℤ) * a) := by
      intro x hx
      let w := x ^ ((m : ℤ) * a)
      have hw_mk : (QuotientGroup.mk w : X ⧸ P) = QuotientGroup.mk u.1 := by
        change QuotientGroup.mk (x ^ ((m : ℤ) * a)) = QuotientGroup.mk u.1
        rw [QuotientGroup.mk_zpow, hx, ← QuotientGroup.mk_zpow]
        have h1 : (m : ℤ) * a = 1 - (k : ℤ) * b := by omega
        rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
          inv_one, mul_one]
      have hw_pow : w ^ k = 1 := by
        change (x ^ ((m : ℤ) * a)) ^ k = 1
        rw [← zpow_natCast, ← zpow_mul]
        have h1 : (m : ℤ) * a * (k : ℤ) = ((m * k : ℕ) : ℤ) * a := by push_cast; ring
        rw [h1, zpow_mul, zpow_natCast, hxmk_one x hx, one_zpow]
      have hw_ord : orderOf w = k := by
        apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hw_pow)
        
        have hmk_ord : orderOf (QuotientGroup.mk w : X ⧸ P) = k := by
          rw [hw_mk]
          have hinj : Function.Injective (fun h : H => (QuotientGroup.mk h.1 : X ⧸ P)) :=
            hcomp.symm.QuotientMulEquiv.symm.injective
          have h1 : orderOf ((QuotientGroup.mk' P).comp H.subtype u) = orderOf u :=
            orderOf_injective _ hinj u
          rw [Subgroup.orderOf_mk] at h1
          exact h1
        rw [← hmk_ord]
        exact orderOf_map_dvd (QuotientGroup.mk' P) w
      
      let M : Subgroup X := P ⊔ Subgroup.zpowers u.1
      have hw_in_M : w ∈ M := by
        have hmem : u.1⁻¹ * w ∈ P := QuotientGroup.eq.mp hw_mk.symm
        have h1 : w = u.1 * (u.1⁻¹ * w) := by group
        rw [h1]
        exact M.mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1))
          (Subgroup.mem_sup_left hmem)
      let P_M : Subgroup M := P.subgroupOf M
      have : P_M.Normal := Subgroup.normal_subgroupOf
      let C₁ : Subgroup M := (Subgroup.zpowers u.1).subgroupOf M
      let C₂ : Subgroup M := (Subgroup.zpowers w).subgroupOf M
      have hP_M_card : Nat.card P_M = m := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
            invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hC1_card : Nat.card C₁ = k := by
        have : Nat.card C₁ = Nat.card (Subgroup.zpowers u.1) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_right hz⟩, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [this, Nat.card_zpowers]
      have hC2_card : Nat.card C₂ = k := by
        have : Nat.card C₂ = Nat.card (Subgroup.zpowers w) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.zpowers_le.mpr hw_in_M hz⟩, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [this, Nat.card_zpowers, hw_ord]
      have hC1_cyc : IsCyclic C₁ := by
        refine ⟨⟨⟨⟨u.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)⟩,
          Subgroup.mem_zpowers u.1⟩, fun ⟨⟨z, _⟩, hz⟩ => ?_⟩⟩
        obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact ⟨t, Subtype.ext (Subtype.ext rfl)⟩
      have hcomp1 : IsComplement' P_M C₁ := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro ⟨z, _⟩ ⟨hzP, hzU⟩
          have hzH : z ∈ H := (Subgroup.zpowers_le.mpr u.2) hzU
          have hzbot : z ∈ P ⊓ H := ⟨hzP, hzH⟩
          rw [hcomp.disjoint.eq_bot, Subgroup.mem_bot] at hzbot
          exact Subgroup.mem_bot.mpr (Subtype.ext hzbot)
        · rw [eq_top_iff]
          rintro ⟨z, hzM⟩ _
          have hzM' : z ∈ (P ⊔ Subgroup.zpowers u.1 : Subgroup X) := hzM
          rw [← SetLike.mem_coe, Subgroup.normal_mul P (Subgroup.zpowers u.1)] at hzM'
          obtain ⟨p, hp, q, hq, rfl⟩ := hzM'
          have : (⟨p * q, _⟩ : M) = ⟨p, Subgroup.mem_sup_left hp⟩ * ⟨q, Subgroup.mem_sup_right hq⟩ := rfl
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hq)
      have hcomp2 : IsComplement' P_M C₂ := by
        have hMcard : Nat.card M = m * k := by
          rw [← hcomp1.card_mul_card, hP_M_card, hC1_card]
        apply Subgroup.isComplement'_of_coprime
        · rw [hP_M_card, hC2_card, hMcard]
        · rw [hP_M_card, hC2_card]; exact hmk_cop
      have hcop_M : Nat.Coprime (Nat.card P_M) (Nat.card C₁) := by
        rw [hP_M_card, hC1_card]; exact hmk_cop
      obtain ⟨⟨p, hpM⟩, hp, hconj⟩ := cyclic_complements_conjugate P_M C₁ C₂ hcomp1 hcomp2 hcop_M
      
      have hpu_in_C2 : (⟨p * u.1 * p⁻¹, M.mul_mem (M.mul_mem (Subgroup.mem_sup_left hp)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1))) (M.inv_mem (Subgroup.mem_sup_left hp))⟩ : M) ∈ C₂ := by
        rw [hconj]
        exact ⟨⟨u.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)⟩, Subgroup.mem_zpowers u.1,
          Subtype.ext rfl⟩
      have hdiff_in_P : w⁻¹ * (p * u.1 * p⁻¹) ∈ P := by
        apply QuotientGroup.eq.mp
        rw [hw_mk, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          (QuotientGroup.eq_one_iff p).mpr hp]
        group
      have hdiff_in_C2 : (⟨w⁻¹ * (p * u.1 * p⁻¹), M.mul_mem (M.inv_mem hw_in_M)
          (M.mul_mem (M.mul_mem (Subgroup.mem_sup_left hp)
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)))
            (M.inv_mem (Subgroup.mem_sup_left hp)))⟩ : M) ∈ P_M ⊓ C₂ :=
        ⟨hdiff_in_P, C₂.mul_mem (C₂.inv_mem (show (⟨w, hw_in_M⟩ : M) ∈ C₂ from Subgroup.mem_zpowers w)) hpu_in_C2⟩
      rw [hcomp2.disjoint.eq_bot, Subgroup.mem_bot] at hdiff_in_C2
      have hval : w⁻¹ * (p * u.1 * p⁻¹) = 1 := congrArg (fun z : M => z.1) hdiff_in_C2
      exact ⟨⟨p, hp⟩, by calc p * u.1 * p⁻¹ = w * (w⁻¹ * (p * u.1 * p⁻¹)) := by group
        _ = w * 1 := by rw [hval]
        _ = w := mul_one w⟩
    
    let Fib := { q : X × X // (QuotientGroup.mk q.1 : X ⧸ P) = QuotientGroup.mk u.1 ∧
      (QuotientGroup.mk q.2 : X ⧸ P) = QuotientGroup.mk v.1 ∧ q.1 * q.2 = q.2 * q.1 }
    let projW : Fib → ConjU := fun q => ⟨q.1.1 ^ ((m : ℤ) * a), hxH_mem q.1.1 q.2.1⟩

    have hfib_u : Fintype.card { q : Fib // (projW q).1 = u.1 } =
        Nat.card L * classNum (centralizerIn P u.1 v.1) := by

      have hv_norm_L : ∀ z : X, z ∈ L → v.1 * z * v.1⁻¹ ∈ L := by
        rintro z ⟨hzP, hzC⟩
        refine ⟨hP.conj_mem z hzP v.1, ?_⟩
        show v.1 * z * v.1⁻¹ ∈ Subgroup.centralizer {u.1}
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        have hzu : u.1 * z = z * u.1 := Subgroup.mem_centralizer_iff.mp hzC u.1 (Set.mem_singleton _)
        calc u.1 * (v.1 * z * v.1⁻¹) = (u.1 * v.1) * z * v.1⁻¹ := by group
          _ = (v.1 * u.1) * z * v.1⁻¹ := by rw [huv]
          _ = v.1 * (u.1 * z) * v.1⁻¹ := by group
          _ = v.1 * (z * u.1) * v.1⁻¹ := by rw [hzu]
          _ = v.1 * z * (u.1 * v.1⁻¹) := by group
          _ = v.1 * z * (v.1⁻¹ * u.1) := by
            have h1 : u.1 * v.1⁻¹ = v.1⁻¹ * u.1 := by
              calc u.1 * v.1⁻¹ = v.1⁻¹ * (v.1 * u.1) * v.1⁻¹ := by group
                _ = v.1⁻¹ * (u.1 * v.1) * v.1⁻¹ := by rw [← huv]
                _ = v.1⁻¹ * u.1 := by group
            rw [h1]
          _ = v.1 * z * v.1⁻¹ * u.1 := by group
      
      let LV : Subgroup X := L ⊔ Subgroup.zpowers v.1
      let L_sub : Subgroup LV := L.subgroupOf LV
      have hL_norm : L_sub.Normal := by
        constructor
        rintro ⟨a, haLV⟩ haL ⟨g, hgLV⟩
        change g * a * g⁻¹ ∈ L
        have hLV_le : LV ≤ Subgroup.normalizer L := by
          apply sup_le Subgroup.le_normalizer
          rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
          intro z
          constructor
          · exact hv_norm_L z
          · intro h1
            have hv_pow : ∀ n : ℕ, ∀ w ∈ L, v.1 ^ n * w * (v.1 ^ n)⁻¹ ∈ L := by
              intro n
              induction n with
              | zero => intro w hw; simpa using hw
              | succ n ih =>
                intro w hw
                rw [pow_succ']
                have := hv_norm_L _ (ih w hw)
                simpa [mul_assoc] using this
            have hord : 0 < orderOf v.1 := orderOf_pos v.1
            have h2 := hv_pow (orderOf v.1 - 1) (v.1 * z * v.1⁻¹) h1
            have h3 : v.1 ^ (orderOf v.1 - 1) * (v.1 * z * v.1⁻¹) * (v.1 ^ (orderOf v.1 - 1))⁻¹ = z := by
              have hpow1 : v.1 ^ (orderOf v.1 - 1) * v.1 = 1 := by
                rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
              calc v.1 ^ (orderOf v.1 - 1) * (v.1 * z * v.1⁻¹) * (v.1 ^ (orderOf v.1 - 1))⁻¹
                  = (v.1 ^ (orderOf v.1 - 1) * v.1) * z * (v.1 ^ (orderOf v.1 - 1) * v.1)⁻¹ := by group
                _ = 1 * z * 1⁻¹ := by rw [hpow1]
                _ = z := by group
            rwa [h3] at h2
        exact (Subgroup.mem_normalizer_iff.mp (hLV_le hgLV) a).mp haL
      let v_LV : LV := ⟨v.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers v.1)⟩
      
      have heq_fib : { q : Fib // (projW q).1 = u.1 } ≃
          { p : LV × LV // (QuotientGroup.mk p.1 : LV ⧸ L_sub) = QuotientGroup.mk v_LV ∧
            (QuotientGroup.mk p.2 : LV ⧸ L_sub) = 1 ∧ p.1 * p.2 = p.2 * p.1 } :=
        { toFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hproj⟩ =>
            
            let y := x₁ ^ ((k : ℤ) * b)
            have hx1_eq : y * u.1 = x₁ := by
              have h1 : x₁ ^ ((k : ℤ) * b) * x₁ ^ ((m : ℤ) * a) = x₁ := by
                rw [← zpow_add, add_comm, hbez, zpow_one]
              rw [← hproj]; exact h1
            have hyP : y ∈ P := by
              have h1 : x₁ ^ k ∈ P := hxk_in_P x₁ hx1
              change x₁ ^ ((k : ℤ) * b) ∈ P
              rw [zpow_mul, zpow_natCast]
              exact P.zpow_mem h1 b
            have hy_comm_u : u.1 * y = y * u.1 := by
              rw [← hproj]
              change x₁ ^ ((m : ℤ) * a) * x₁ ^ ((k : ℤ) * b) =
                x₁ ^ ((k : ℤ) * b) * x₁ ^ ((m : ℤ) * a)
              rw [← zpow_add, ← zpow_add, add_comm]
            have hyL : y ∈ L := ⟨hyP, by
              show y ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hy_comm_u⟩
            have hx2_comm_u : u.1 * x₂ = x₂ * u.1 := by
              rw [← hproj]
              have hc : Commute x₁ x₂ := hcomm
              exact (hc.zpow_left ((m : ℤ) * a)).eq
            have hzP : x₂ * v.1⁻¹ ∈ P := by
              have h1 : v.1⁻¹ * x₂ ∈ P := QuotientGroup.eq.mp hx2.symm
              simpa [mul_assoc] using hP.conj_mem _ h1 v.1
            have hz_comm_u : u.1 * (x₂ * v.1⁻¹) = (x₂ * v.1⁻¹) * u.1 := by
              calc u.1 * (x₂ * v.1⁻¹) = (u.1 * x₂) * v.1⁻¹ := by group
                _ = (x₂ * u.1) * v.1⁻¹ := by rw [hx2_comm_u]
                _ = x₂ * v.1⁻¹ * (v.1 * u.1) * v.1⁻¹ := by group
                _ = x₂ * v.1⁻¹ * (u.1 * v.1) * v.1⁻¹ := by rw [← huv]
                _ = x₂ * v.1⁻¹ * u.1 := by group
            have hzL : x₂ * v.1⁻¹ ∈ L := ⟨hzP, by
              show x₂ * v.1⁻¹ ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hz_comm_u⟩
            have hx2_LV : x₂ ∈ LV := by
              have : x₂ = (x₂ * v.1⁻¹) * v.1 := by group
              rw [this]
              exact LV.mul_mem (Subgroup.mem_sup_left hzL)
                (Subgroup.mem_sup_right (Subgroup.mem_zpowers v.1))
            have hy_comm_x2 : x₂ * y = y * x₂ := by
              have hc : Commute x₁ x₂ := hcomm
              exact (hc.zpow_left ((k : ℤ) * b)).symm.eq
            ⟨(⟨x₂, hx2_LV⟩, ⟨y, Subgroup.mem_sup_left hyL⟩), by
              apply QuotientGroup.eq.mpr
              change x₂⁻¹ * v.1 ∈ L
              have h1 : x₂⁻¹ * v.1 = (v.1⁻¹ * (x₂ * v.1⁻¹) * v.1)⁻¹ := by group
              rw [h1]
              apply L.inv_mem
              have hconj := hL_norm.conj_mem ⟨x₂ * v.1⁻¹, Subgroup.mem_sup_left hzL⟩ hzL v_LV⁻¹
              change v.1⁻¹ * (x₂ * v.1⁻¹) * (v.1⁻¹)⁻¹ ∈ L at hconj
              rwa [inv_inv] at hconj,
              (QuotientGroup.eq_one_iff _).mpr hyL,
              Subtype.ext hy_comm_x2⟩
          invFun := fun ⟨⟨x₂, y⟩, hx2_q, hy_q, hcomm_yx⟩ =>
            have hyL : y.1 ∈ L := (QuotientGroup.eq_one_iff y).mp hy_q
            have hyP : y.1 ∈ P := hyL.1
            have hy_comm_u : u.1 * y.1 = y.1 * u.1 :=
              Subgroup.mem_centralizer_iff.mp hyL.2 u.1 (Set.mem_singleton _)
            have hvx2_L : v.1⁻¹ * x₂.1 ∈ L := by
              have h1 : v_LV⁻¹ * x₂ ∈ L_sub := QuotientGroup.eq.mp hx2_q.symm
              exact h1
            have hx2_comm_u : u.1 * x₂.1 = x₂.1 * u.1 := by
              have h1 : u.1 * (v.1⁻¹ * x₂.1) = (v.1⁻¹ * x₂.1) * u.1 :=
                Subgroup.mem_centralizer_iff.mp hvx2_L.2 u.1 (Set.mem_singleton _)
              calc u.1 * x₂.1 = u.1 * v.1 * (v.1⁻¹ * x₂.1) := by group
                _ = v.1 * u.1 * (v.1⁻¹ * x₂.1) := by rw [huv]
                _ = v.1 * (u.1 * (v.1⁻¹ * x₂.1)) := by group
                _ = v.1 * ((v.1⁻¹ * x₂.1) * u.1) := by rw [h1]
                _ = x₂.1 * u.1 := by group
            ⟨⟨(y.1 * u.1, x₂.1), by
                rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y.1).mpr hyP, one_mul],
                QuotientGroup.eq.mpr hvx2_L.1 |>.symm, by
                have hcy : x₂.1 * y.1 = y.1 * x₂.1 := congrArg Subtype.val hcomm_yx
                calc y.1 * u.1 * x₂.1 = y.1 * (u.1 * x₂.1) := by group
                  _ = y.1 * (x₂.1 * u.1) := by rw [hx2_comm_u]
                  _ = (y.1 * x₂.1) * u.1 := by group
                  _ = (x₂.1 * y.1) * u.1 := by rw [← hcy]
                  _ = x₂.1 * (y.1 * u.1) := by group⟩, by
              change (y.1 * u.1) ^ ((m : ℤ) * a) = u.1
              have hc : Commute y.1 u.1 := hy_comm_u.symm
              rw [hc.mul_zpow, zpow_mul, zpow_natCast]
              have hym : y.1 ^ m = 1 := by
                have : Fintype P := Fintype.ofFinite P
                have h1 : (⟨y.1, hyP⟩ : P) ^ m = 1 := by
                  rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
                  exact pow_card_eq_one
                exact congrArg Subtype.val h1
              rw [hym, one_zpow, one_mul]
              have h1 : (m : ℤ) * a = 1 - (k : ℤ) * b := by omega
              rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
                one_zpow, inv_one, mul_one]⟩
          left_inv := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hproj⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · change x₁ ^ ((k : ℤ) * b) * u.1 = x₁
              rw [← hproj, ← zpow_add, add_comm, hbez, zpow_one]
            · rfl
          right_inv := fun ⟨⟨x₂, y⟩, hx2_q, hy_q, hcomm_yx⟩ => by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · apply Subtype.ext
              have hyL : y.1 ∈ L := (QuotientGroup.eq_one_iff y).mp hy_q
              have hy_comm_u : u.1 * y.1 = y.1 * u.1 :=
                Subgroup.mem_centralizer_iff.mp hyL.2 u.1 (Set.mem_singleton _)
              change (y.1 * u.1) ^ ((k : ℤ) * b) = y.1
              have hc : Commute y.1 u.1 := hy_comm_u.symm
              rw [hc.mul_zpow, zpow_mul u.1 (k : ℤ) b, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
              have h1 : (k : ℤ) * b = 1 - (m : ℤ) * a := by omega
              have hym : y.1 ^ m = 1 := by
                have : Fintype P := Fintype.ofFinite P
                have h2 : (⟨y.1, hyL.1⟩ : P) ^ m = 1 := by
                  rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
                  exact pow_card_eq_one
                exact congrArg Subtype.val h2
              rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hym, one_zpow, inv_one, mul_one] }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr heq_fib]
      change fiberCommCount L_sub (QuotientGroup.mk v_LV) 1 = _
      rw [fiberCommCount_one_right L_sub (QuotientGroup.mk v_LV)]
      have hL_card : Nat.card L_sub = Nat.card L := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
            invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hL_card]
      congr 1
      
      let Cv : Subgroup LV := Subgroup.zpowers v_LV
      have hCv_cyc : IsCyclic Cv := isCyclic_zpowers v_LV
      have hCv_dvd_H : Nat.card Cv ∣ Nat.card H := by
        rw [Nat.card_zpowers]
        have hord_eq : orderOf v_LV = orderOf v := by
          rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        rw [hord_eq]
        exact orderOf_dvd_natCard v
      have hL_dvd_P : Nat.card L_sub ∣ Nat.card P := by
        rw [hL_card]
        have hcard_eq : Nat.card L = Nat.card (L.subgroupOf P) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨z, hz⟩ => ⟨⟨z, hz.1⟩, hz⟩
              invFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_eq]
        exact Subgroup.card_subgroup_dvd_card _
      have hcop_Cv : Nat.Coprime (Nat.card Cv) (Nat.card L_sub) :=
        (hcop.symm.coprime_dvd_left hCv_dvd_H).coprime_dvd_right hL_dvd_P
      let φv : Cv →* MulAut L_sub :=
        { toFun := fun c => cf_conjAutNormal L_sub c.1
          map_one' := conjAutNormal_one L_sub
          map_mul' := fun x y => conjAutNormal_mul L_sub x.1 y.1 }
      have hfix_bij : Nat.card { c : ConjClasses L_sub // conjClassAct L_sub (QuotientGroup.mk v_LV) c = c } =
          Nat.card { cl : ConjClasses L_sub // ∀ c : Cv, ConjClasses.map (φv c).toMonoidHom cl = cl } := by
        apply Nat.card_congr
        refine
          { toFun := fun ⟨cl, hcl⟩ => ⟨cl, fun ⟨c, hc⟩ => ?_⟩
            invFun := fun ⟨cl, hcl⟩ => ⟨cl, hcl ⟨v_LV, Subgroup.mem_zpowers v_LV⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
        have h1 : conjClassAct L_sub (QuotientGroup.mk v_LV) cl = cl := hcl
        have hinv : conjClassAct L_sub (QuotientGroup.mk v_LV)⁻¹ cl = cl := by
          have := congrArg (conjClassAct L_sub (QuotientGroup.mk v_LV)⁻¹) h1
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
          exact this.symm
        change conjClassAct L_sub (QuotientGroup.mk (v_LV ^ t)) cl = cl
        rw [QuotientGroup.mk_zpow]
        clear hc
        induction t with
        | zero => rw [zpow_zero, conjClassAct_one]
        | succ n ih => rw [zpow_add_one, conjClassAct_mul, h1, ih]
        | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hinv, ih]
      rw [hfix_bij, coprime_fixed_classes_eq_classNum_fixedSubgroup hcop_Cv φv]
      apply classNum_congr
      exact
        { toFun := fun ⟨⟨⟨z, _⟩, hzL⟩, hzfix⟩ => ⟨z, hzL.1, by
            show z ∈ Subgroup.centralizer {u.1, v.1}
            rw [Subgroup.mem_centralizer_iff]
            intro t ht
            rcases ht with rfl | rfl
            · exact Subgroup.mem_centralizer_iff.mp hzL.2 u.1 (Set.mem_singleton _)
            · have h1 := congrArg (fun a : L_sub => a.1.1) (hzfix ⟨v_LV, Subgroup.mem_zpowers v_LV⟩)
              change v.1 * z * v.1⁻¹ = z at h1
              calc v.1 * z = (v.1 * z * v.1⁻¹) * v.1 := by group
                _ = z * v.1 := by rw [h1]⟩
          invFun := fun ⟨z, hzP, hzC⟩ =>
            have hzu : u.1 * z = z * u.1 := Subgroup.mem_centralizer_iff.mp hzC u.1 (Or.inl rfl)
            have hzv : v.1 * z = z * v.1 := Subgroup.mem_centralizer_iff.mp hzC v.1 (Or.inr rfl)
            have hzL : z ∈ L := ⟨hzP, by
              show z ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hzu⟩
            ⟨⟨⟨z, Subgroup.mem_sup_left hzL⟩, hzL⟩, fun ⟨c, hc⟩ => by
              obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
              apply Subtype.ext; apply Subtype.ext
              change v.1 ^ t * z * (v.1 ^ t)⁻¹ = z
              have hcomm_t : Commute (v.1 ^ t) z := (show Commute v.1 z from hzv).zpow_left t
              rw [hcomm_t.eq]; group⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    
    have hfib_w : ∀ w : ConjU,
        Fintype.card { q : Fib // projW q = w } = Fintype.card { q : Fib // (projW q).1 = u.1 } := by
      intro w
      obtain ⟨p, hp⟩ := w.2
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hpw⟩ =>
            ⟨⟨(p.1⁻¹ * x₁ * p.1, p.1⁻¹ * x₂ * p.1), by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx1],
                by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx2],
                by calc p.1⁻¹ * x₁ * p.1 * (p.1⁻¹ * x₂ * p.1) = p.1⁻¹ * (x₁ * x₂) * p.1 := by group
                  _ = p.1⁻¹ * (x₂ * x₁) * p.1 := by rw [hcomm]
                  _ = p.1⁻¹ * x₂ * p.1 * (p.1⁻¹ * x₁ * p.1) := by group⟩, by
              change (p.1⁻¹ * x₁ * p.1) ^ ((m : ℤ) * a) = u.1
              have h1 : (p.1⁻¹ * x₁ * p.1) ^ ((m : ℤ) * a) =
                  p.1⁻¹ * x₁ ^ ((m : ℤ) * a) * p.1 := by
                have := (map_zpow (MulAut.conj p.1⁻¹) x₁ ((m : ℤ) * a)).symm
                simpa [MulAut.conj_apply] using this
              have hpw' : x₁ ^ ((m : ℤ) * a) = w.1 := congrArg Subtype.val hpw
              rw [h1, hpw', ← hp]
              group⟩
          invFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hpu⟩ =>
            ⟨⟨(p.1 * x₁ * p.1⁻¹, p.1 * x₂ * p.1⁻¹), by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx1],
                by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx2],
                by calc p.1 * x₁ * p.1⁻¹ * (p.1 * x₂ * p.1⁻¹) = p.1 * (x₁ * x₂) * p.1⁻¹ := by group
                  _ = p.1 * (x₂ * x₁) * p.1⁻¹ := by rw [hcomm]
                  _ = p.1 * x₂ * p.1⁻¹ * (p.1 * x₁ * p.1⁻¹) := by group⟩, by
              apply Subtype.ext
              change (p.1 * x₁ * p.1⁻¹) ^ ((m : ℤ) * a) = w.1
              have h1 : (p.1 * x₁ * p.1⁻¹) ^ ((m : ℤ) * a) =
                  p.1 * x₁ ^ ((m : ℤ) * a) * p.1⁻¹ := by
                have := (map_zpow (MulAut.conj p.1) x₁ ((m : ℤ) * a)).symm
                simp only [MulAut.conj_apply] at this
                exact this
              have hpu' : x₁ ^ ((m : ℤ) * a) = u.1 := hpu
              rw [h1, hpu', hp]⟩
          left_inv := fun ⟨⟨⟨x₁, x₂⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> group
          right_inv := fun ⟨⟨⟨x₁, x₂⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> group }
    
    unfold fiberCommCount
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card Fib
        = ∑ w : ConjU, Fintype.card { q : Fib // projW q = w } := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv projW).symm
      _ = ∑ _w : ConjU, Fintype.card { q : Fib // (projW q).1 = u.1 } :=
          Finset.sum_congr rfl (fun w _ => hfib_w w)
      _ = Nat.card ConjU * (Nat.card L * classNum (centralizerIn P u.1 v.1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfib_u, ← Nat.card_eq_fintype_card]
      _ = (Nat.card ConjU * Nat.card L) * classNum (centralizerIn P u.1 v.1) := by ring
      _ = Nat.card P * classNum (centralizerIn P u.1 v.1) := by rw [hConjU_card]
  
  have hzero_noncomm : ∀ u v : H, u.1 * v.1 ≠ v.1 * u.1 →
      fiberCommCount P (QuotientGroup.mk u.1) (QuotientGroup.mk v.1) = 0 := by
    intro u v hne
    unfold fiberCommCount
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩ => hne ?_⟩
    have hq : (QuotientGroup.mk (u.1 * v.1) : X ⧸ P) = QuotientGroup.mk (v.1 * u.1) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hx1, ← hx2,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]
    have hinj := hcomp.symm.QuotientMulEquiv.symm.injective
    have heq : u * v = v * u := hinj hq
    exact congrArg Subtype.val heq
  
  have htotal : commPairs X = ∑ p : H × H,
      fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) := by
    let φ : { p : X × X // p.1 * p.2 = p.2 * p.1 } → (X ⧸ P) × (X ⧸ P) :=
      fun p => (QuotientGroup.mk p.1.1, QuotientGroup.mk p.1.2)
    have h1 : commPairs X = ∑ q : (X ⧸ P) × (X ⧸ P), fiberCommCount P q.1 q.2 := by
      unfold commPairs fiberCommCount
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
          = ∑ q : (X ⧸ P) × (X ⧸ P), Fintype.card { p // φ p = q } := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
        _ = ∑ q : (X ⧸ P) × (X ⧸ P), Nat.card { p : X × X // QuotientGroup.mk p.1 = q.1 ∧
            QuotientGroup.mk p.2 = q.2 ∧ p.1 * p.2 = p.2 * p.1 } := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Nat.card_eq_fintype_card]
            apply Fintype.card_congr
            exact
              { toFun := fun ⟨⟨p, hp⟩, hφ⟩ =>
                  ⟨p, congrArg Prod.fst hφ, congrArg Prod.snd hφ, hp⟩
                invFun := fun ⟨p, h1, h2, hp⟩ => ⟨⟨p, hp⟩, Prod.ext h1 h2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
    rw [h1]
    let eH : H ≃ (X ⧸ P) := hcomp.symm.QuotientMulEquiv.symm.toEquiv
    exact (Fintype.sum_equiv (Equiv.prodCongr eH eH) _ _ (fun _ => rfl)).symm
  have hsum_comm : ∑ p : H × H, fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) =
      Nat.card P * ∑ p ∈ commPairFinset H, classNum (centralizerIn P p.1.1 p.2.1) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : H × H => p.1 * p.2 = p.2 * p.1)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : H × H => ¬ p.1 * p.2 = p.2 * p.1),
        fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hne : p.1 * p.2 ≠ p.2 * p.1 := (Finset.mem_filter.mp hp).2
      exact hzero_noncomm p.1 p.2 (fun h => hne (Subtype.ext h))
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun p : H × H => p.1 * p.2 = p.2 * p.1) = commPairFinset H := by
      ext p; simp [mem_commPairFinset]
    rw [hfilt]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    exact hfiber_uv p.1 p.2 (congrArg Subtype.val ((mem_commPairFinset p).mp hp))
  rw [hsum_comm, commPairs_eq_card_mul_classNum, ← hcomp.card_mul_card, mul_assoc] at htotal
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) htotal

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_semidirect_prime_image {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] (hcomp : IsComplement' P H)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    {r : ℕ} (hr : r.Prime) (hidx : (conjAction P H).ker.index = r) :
    let K := (conjAction P H).ker
    let f := classNum (P ⊓ Subgroup.centralizer (H : Set X) : Subgroup X)
    f ≤ classNum P ∧
    r ∣ classNum P - f ∧
    r * classNum X = r * f * classNum H + (classNum P - f) * classNum K ∧
    classNum X = f * classNum H + (classNum P - f) / r * classNum K := by
  classical
  intro K f
  have : Fact r.Prime := ⟨hr⟩
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  have hQcard : Nat.card (H ⧸ K) = r := by rwa [← Subgroup.index_eq_card]
  have hQcyc : IsCyclic (H ⧸ K) := isCyclic_of_prime_card hQcard
  
  let ψ : (H ⧸ K) →* MulAut P := QuotientGroup.lift K (conjAction P H) (fun _ h => h)
  have hcopQ : Nat.Coprime (Nat.card (H ⧸ K)) (Nat.card P) :=
    (hcop.symm.coprime_dvd_left (Subgroup.card_quotient_dvd_card K))
  have hf_eq_fixed : f = Nat.card { cl : ConjClasses P //
      ∀ q : H ⧸ K, ConjClasses.map (ψ q).toMonoidHom cl = cl } := by
    rw [coprime_fixed_classes_eq_classNum_fixedSubgroup hcopQ ψ]
    apply classNum_congr
    exact
      { toFun := fun ⟨z, hzP, hzC⟩ => ⟨⟨z, hzP⟩, fun q => by
          obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
          ext
          change h.1 * z * h.1⁻¹ = z
          have h1 := Subgroup.mem_centralizer_iff.mp hzC h.1 h.2
          rw [h1]; group⟩
        invFun := fun ⟨⟨z, hzP⟩, hzfix⟩ => ⟨z, hzP, by
          show z ∈ Subgroup.centralizer (H : Set X)
          rw [Subgroup.mem_centralizer_iff]
          intro h hh
          have h1 := congrArg Subtype.val (hzfix (QuotientGroup.mk ⟨h, hh⟩))
          change h * z * h⁻¹ = z at h1
          calc h * z = (h * z * h⁻¹) * h := by group
            _ = z * h := by rw [h1]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  have hf_le : f ≤ classNum P := by
    rw [hf_eq_fixed]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hr_dvd : r ∣ classNum P - f := by
    have hQ_pgroup : IsPGroup r (H ⧸ K) := IsPGroup.of_card (by rw [hQcard, pow_one])
    let : MulAction (H ⧸ K) (ConjClasses P) :=
      { smul := fun q cl => ConjClasses.map (ψ q).toMonoidHom cl
        one_smul := fun cl => by
          obtain ⟨y, rfl⟩ := conjClasses_surj cl
          change ConjClasses.map (ψ 1).toMonoidHom (ConjClasses.mk y) = ConjClasses.mk y
          rw [conjClasses_map_mk, map_one]; rfl
        mul_smul := fun a b cl => by
          obtain ⟨y, rfl⟩ := conjClasses_surj cl
          change ConjClasses.map (ψ (a * b)).toMonoidHom (ConjClasses.mk y) =
            ConjClasses.map (ψ a).toMonoidHom (ConjClasses.map (ψ b).toMonoidHom (ConjClasses.mk y))
          rw [conjClasses_map_mk, conjClasses_map_mk, conjClasses_map_mk, map_mul]; rfl }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints (ConjClasses P)
    have hfix : Nat.card (MulAction.fixedPoints (H ⧸ K) (ConjClasses P)) = f := by
      rw [hf_eq_fixed]; rfl
    rw [hfix] at hmod
    exact (Nat.modEq_iff_dvd' hf_le).mp hmod.symm
  
  have hcent_in_K : ∀ p : H × H, p.1 ∈ K ∧ p.2 ∈ K →
      classNum (centralizerIn P p.1.1 p.2.1) = classNum P := by
    rintro ⟨u, v⟩ ⟨huK, hvK⟩
    apply classNum_congr
    have heq : centralizerIn P u.1 v.1 = P := by
      apply le_antisymm inf_le_left
      intro z hz
      refine ⟨hz, ?_⟩
      show z ∈ Subgroup.centralizer {u.1, v.1}
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      rcases ht with rfl | rfl
      · have h1 : u.1 * z * u.1⁻¹ = z :=
          congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) huK
        calc u.1 * z = (u.1 * z * u.1⁻¹) * u.1 := by group
          _ = z * u.1 := by rw [h1]
      · have h1 : v.1 * z * v.1⁻¹ = z :=
          congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hvK
        calc v.1 * z = (v.1 * z * v.1⁻¹) * v.1 := by group
          _ = z * v.1 := by rw [h1]
    exact MulEquiv.subgroupCongr heq
  have hcent_not_K : ∀ p : H × H, ¬ (p.1 ∈ K ∧ p.2 ∈ K) →
      classNum (centralizerIn P p.1.1 p.2.1) = f := by
    rintro ⟨u, v⟩ hnot
    
    have hw_gen : ∃ w : H, (w = u ∨ w = v) ∧ w ∉ K := by
      by_cases hu : u ∈ K
      · exact ⟨v, Or.inr rfl, fun hv => hnot ⟨hu, hv⟩⟩
      · exact ⟨u, Or.inl rfl, hu⟩
    obtain ⟨w, hw_uv, hwK⟩ := hw_gen
    have hq_gen : Subgroup.zpowers (QuotientGroup.mk w : H ⧸ K) = ⊤ := by
      have hne1 : (QuotientGroup.mk w : H ⧸ K) ≠ 1 := fun h =>
        hwK ((QuotientGroup.eq_one_iff w).mp h)
      have hord_dvd : orderOf (QuotientGroup.mk w : H ⧸ K) ∣ r := by
        rw [← hQcard]; exact orderOf_dvd_natCard _
      have hord_eq : orderOf (QuotientGroup.mk w : H ⧸ K) = r :=
        (hr.eq_one_or_self_of_dvd _ hord_dvd).resolve_left (fun h => hne1 (orderOf_eq_one_iff.mp h))
      exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_eq, hQcard])
    apply classNum_congr
    apply MulEquiv.subgroupCongr
    apply le_antisymm
    · rintro z ⟨hzP, hzC⟩
      refine ⟨hzP, ?_⟩
      show z ∈ Subgroup.centralizer (H : Set X)
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have hw_comm : w.1 * z * w.1⁻¹ = z := by
        have hc : w.1 * z = z * w.1 := by
          rcases hw_uv with hwu | hwv
          · rw [hwu]; exact Subgroup.mem_centralizer_iff.mp hzC u.1 (Or.inl rfl)
          · rw [hwv]; exact Subgroup.mem_centralizer_iff.mp hzC v.1 (Or.inr rfl)
        rw [hc]; group
      have hmem : (QuotientGroup.mk ⟨h, hh⟩ : H ⧸ K) ∈ Subgroup.zpowers (QuotientGroup.mk w : H ⧸ K) :=
        hq_gen.symm ▸ Subgroup.mem_top _
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hk_mem : (w ^ t)⁻¹ * ⟨h, hh⟩ ∈ K := by
        apply QuotientGroup.eq.mp
        rw [QuotientGroup.mk_zpow]; exact ht
      have hk_fix : conjAction P H ((w ^ t)⁻¹ * ⟨h, hh⟩) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        rw [hk_mem]; rfl
      have hwt_fix : conjAction P H (w ^ t) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        have hw_fix : conjAction P H w ⟨z, hzP⟩ = ⟨z, hzP⟩ := Subtype.ext hw_comm
        have hwinv : (conjAction P H w)⁻¹ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
          have := congrArg (fun a : P => (conjAction P H w)⁻¹ a) hw_fix
          simpa using this.symm
        rw [map_zpow]
        clear ht hk_mem hk_fix
        induction t with
        | zero => simp
        | succ n ih => rw [zpow_add_one, MulAut.mul_apply, hw_fix, ih]
        | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, hwinv, ih]
      have hh_eq : (⟨h, hh⟩ : H) = w ^ t * ((w ^ t)⁻¹ * ⟨h, hh⟩) := by group
      have hh_fix : conjAction P H ⟨h, hh⟩ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        rw [hh_eq, map_mul, MulAut.mul_apply, hk_fix, hwt_fix]
      have hval : h * z * h⁻¹ = z := congrArg Subtype.val hh_fix
      calc h * z = (h * z * h⁻¹) * h := by group
        _ = z * h := by rw [hval]
    · rintro z ⟨hzP, hzC⟩
      refine ⟨hzP, ?_⟩
      show z ∈ Subgroup.centralizer {u.1, v.1}
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      rcases ht with rfl | rfl
      · exact Subgroup.mem_centralizer_iff.mp hzC u.1 u.2
      · exact Subgroup.mem_centralizer_iff.mp hzC v.1 v.2
  
  have hK_pairs : ((commPairFinset H).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card =
      Nat.card K * classNum K := by
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun z : K × K => z.1.1) h) (congrArg (fun z : K × K => z.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  have hK_le_H : Nat.card K * classNum K ≤ Nat.card H * classNum H := by
    rw [← hK_pairs, ← card_commPairFinset]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_add_sum_filter_not (commPairFinset H) (fun p => p.1 ∈ K ∧ p.2 ∈ K)] at h5
  have hsum1 : ∑ p ∈ (commPairFinset H).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K),
      classNum (centralizerIn P p.1.1 p.2.1) = (Nat.card K * classNum K) * classNum P := by
    rw [Finset.sum_congr rfl (fun p hp => hcent_in_K p (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul, hK_pairs]
  have hsum2 : ∑ p ∈ (commPairFinset H).filter (fun p => ¬ (p.1 ∈ K ∧ p.2 ∈ K)),
      classNum (centralizerIn P p.1.1 p.2.1) =
      (Nat.card H * classNum H - Nat.card K * classNum K) * f := by
    rw [Finset.sum_congr rfl (fun p hp => hcent_not_K p (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hadd := Finset.card_filter_add_card_filter_not (s := commPairFinset H)
      (p := fun p => p.1 ∈ K ∧ p.2 ∈ K)
    rw [hK_pairs, card_commPairFinset] at hadd
    omega
  rw [hsum1, hsum2] at h5
  have hH_eq : Nat.card H = r * Nat.card K := by
    rw [← hidx, mul_comm, Subgroup.card_mul_index]
  have hmul_eq : Nat.card K * (r * classNum X) =
      Nat.card K * (r * f * classNum H + (classNum P - f) * classNum K) := by
    zify [hf_le, hK_le_H] at h5 ⊢
    rw [hH_eq] at h5
    push_cast at h5 ⊢
    linarith
  have heq_r : r * classNum X = r * f * classNum H + (classNum P - f) * classNum K :=
    Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K)) hmul_eq
  have heq_div : classNum X = f * classNum H + (classNum P - f) / r * classNum K := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [heq_r, mul_add, ← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hr_dvd]
  exact ⟨hf_le, hr_dvd, heq_r, heq_div⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_semidirect_single_free {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] [hPcomm : IsMulCommutative P]
    (hcomp : IsComplement' P H) (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    (hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) :
    let A := (conjAction P H).ker
    let d := A.index
    d ∣ Nat.gcd (Nat.card H) (Nat.card P - 1) ∧
    classNum X = classNum H + (Nat.card P - 1) / d * classNum A := by
  classical
  intro A d
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  
  have hd_dvd_H : d ∣ Nat.card H := Subgroup.index_dvd_card A
  have hd_dvd_P1 : d ∣ Nat.card P - 1 := by
    let Q := H ⧸ A
    let ψ : Q →* MulAut P := QuotientGroup.lift A (conjAction P H) (fun _ h => h)
    let P' := { z : P // z ≠ 1 }
    have hP'_card : Nat.card P' = Nat.card P - 1 := by
      have : Fintype P := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card { x : P // x = 1 } = 1 := Fintype.card_unique
      omega
    let : MulAction Q P' :=
      { smul := fun q ⟨z, hz⟩ => ⟨ψ q z, fun h1 => hz (by
          have h2 : ψ q z = ψ q 1 := h1.trans (map_one _).symm
          exact (ψ q).injective h2)⟩
        one_smul := fun ⟨z, _⟩ => Subtype.ext (by change ψ 1 z = z; rw [map_one]; rfl)
        mul_smul := fun a b ⟨z, _⟩ => Subtype.ext (by change ψ (a * b) z = ψ a (ψ b z); rw [map_mul]; rfl) }
    have hQ_free : ∀ (z : P') (q : Q), q • z = z → q = 1 := by
      intro z q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      by_contra hne
      have hhA : h ∉ A := fun hm => hne ((QuotientGroup.eq_one_iff h).mpr hm)
      have hfix : h.1 * z.1.1 * h.1⁻¹ = z.1.1 := congrArg (fun a : P' => a.1.1) hq
      exact z.2 (hfree h hhA z.1 hfix)
    have : Fintype P' := Fintype.ofFinite P'
    have : Fintype Q := Fintype.ofFinite Q
    rw [← hP'_card, show d = Nat.card Q from Subgroup.index_eq_card A,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : P' → MulAction.orbitRel.Quotient Q P' := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient Q P',
        Fintype.card { s : P' // qmap s = ω } = Fintype.card Q := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer Q (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hQ_free _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card P' =
        ∑ ω : MulAction.orbitRel.Quotient Q P', Fintype.card { s : P' // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  
  have hterm : ∀ p : H × H,
      classNum (centralizerIn P p.1.1 p.2.1) =
        1 + if p.1 ∈ A ∧ p.2 ∈ A then Nat.card P - 1 else 0 := by
    intro p
    split_ifs with hA
    · have heq : centralizerIn P p.1.1 p.2.1 = P := by
        apply le_antisymm inf_le_left
        intro z hz
        refine ⟨hz, ?_⟩
        show z ∈ Subgroup.centralizer {p.1.1, p.2.1}
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        rcases ht with rfl | rfl
        · have h1 : p.1.1 * z * p.1.1⁻¹ = z :=
            congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hA.1
          calc p.1.1 * z = (p.1.1 * z * p.1.1⁻¹) * p.1.1 := by group
            _ = z * p.1.1 := by rw [h1]
        · have h1 : p.2.1 * z * p.2.1⁻¹ = z :=
            congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hA.2
          calc p.2.1 * z = (p.2.1 * z * p.2.1⁻¹) * p.2.1 := by group
            _ = z * p.2.1 := by rw [h1]
      rw [classNum_congr (MulEquiv.subgroupCongr heq), cf_classNum_eq_card_of_comm P]
      have hpos : 1 ≤ Nat.card P := Nat.card_pos
      omega
    · have heq : centralizerIn P p.1.1 p.2.1 = ⊥ := by
        rw [eq_bot_iff]
        rintro z ⟨hzP, hzC⟩
        have hz1 : (⟨z, hzP⟩ : P) = 1 := by
          by_cases h1 : p.1 ∈ A
          · have h2 : p.2 ∉ A := fun hm => hA ⟨h1, hm⟩
            have hc : p.2.1 * z = z * p.2.1 := Subgroup.mem_centralizer_iff.mp hzC p.2.1 (Or.inr rfl)
            exact hfree p.2 h2 ⟨z, hzP⟩ (by rw [hc]; group)
          · have hc : p.1.1 * z = z * p.1.1 := Subgroup.mem_centralizer_iff.mp hzC p.1.1 (Or.inl rfl)
            exact hfree p.1 h1 ⟨z, hzP⟩ (by rw [hc]; group)
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
      rw [add_zero, classNum_congr (MulEquiv.subgroupCongr heq), cf_classNum_eq_card_of_comm,
        Subgroup.card_bot]
  have hA_pairs : ((commPairFinset H).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card =
      Nat.card A * classNum A := by
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun z : A × A => z.1.1) h) (congrArg (fun z : A × A => z.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  simp_rw [hterm] at h5
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, card_commPairFinset,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hA_pairs] at h5
  have hH_eq : Nat.card H = Nat.card A * d := (Subgroup.card_mul_index A).symm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨Nat.dvd_gcd hd_dvd_H hd_dvd_P1, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [h5, mul_add]
  congr 1
  calc Nat.card A * classNum A * (Nat.card P - 1)
      = Nat.card A * classNum A * (d * ((Nat.card P - 1) / d)) := by
        rw [Nat.mul_div_cancel' hd_dvd_P1]
    _ = (Nat.card A * d) * ((Nat.card P - 1) / d * classNum A) := by ring
    _ = Nat.card H * ((Nat.card P - 1) / d * classNum A) := by rw [← hH_eq]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_semidirect_double_free {X : Type*} [Group X] [Finite X]
    (P P₁ P₂ H : Subgroup X) [hP : P.Normal] [hP1 : P₁.Normal] [hP2 : P₂.Normal]
    [hPcomm : IsMulCommutative P]
    (hcomp : IsComplement' P H) (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    (hinf : P₁ ⊓ P₂ = ⊥) (hsup : P₁ ⊔ P₂ = P)
    (hfree1 : ∀ h : H, h ∉ (conjAction P₁ H).ker → ∀ z : P₁, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1)
    (hfree2 : ∀ h : H, h ∉ (conjAction P₂ H).ker → ∀ z : P₂, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) :
    let A := (conjAction P₁ H).ker
    let B := (conjAction P₂ H).ker
    let C := A ⊓ B
    let d := A.index
    let e := B.index
    let z := C.index
    let x := Nat.card P₁
    let y := Nat.card P₂
    d ∣ Nat.gcd (Nat.card H) (x - 1) ∧
    e ∣ Nat.gcd (Nat.card H) (y - 1) ∧
    d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd (Nat.card H) (d * e) ∧
    (IsCyclic (H ⧸ B) → IsCyclic (A ⧸ (C.subgroupOf A)) ∧
      Nat.card (A ⧸ (C.subgroupOf A)) = z / d) ∧
    (IsCyclic (H ⧸ A) → IsCyclic (B ⧸ (C.subgroupOf B)) ∧
      Nat.card (B ⧸ (C.subgroupOf B)) = z / e) ∧
    classNum X = classNum H + (x - 1) / d * classNum A + (y - 1) / e * classNum B +
      (x - 1) * (y - 1) / z * classNum C := by
  classical
  intro A B C d e z x y
  have hP1_le : P₁ ≤ P := hsup ▸ le_sup_left
  have hP2_le : P₂ ≤ P := hsup ▸ le_sup_right
  
  have hdvd_free : ∀ (Q : Subgroup X) [Q.Normal],
      (∀ h : H, h ∉ (conjAction Q H).ker → ∀ w : Q, h.1 * w.1 * h.1⁻¹ = w.1 → w = 1) →
      (conjAction Q H).ker.index ∣ Nat.card Q - 1 := by
    intro Q _ hfreeQ
    let KQ := (conjAction Q H).ker
    let QQ := H ⧸ KQ
    let ψ : QQ →* MulAut Q := QuotientGroup.lift KQ (conjAction Q H) (fun _ h => h)
    let Q' := { w : Q // w ≠ 1 }
    have hQ'_card : Nat.card Q' = Nat.card Q - 1 := by
      have : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card { x : Q // x = 1 } = 1 := Fintype.card_unique
      omega
    let : MulAction QQ Q' :=
      { smul := fun q ⟨w, hw⟩ => ⟨ψ q w, fun h1 => hw ((ψ q).injective (h1.trans (map_one _).symm))⟩
        one_smul := fun ⟨w, _⟩ => Subtype.ext (by change ψ 1 w = w; rw [map_one]; rfl)
        mul_smul := fun a b ⟨w, _⟩ => Subtype.ext (by change ψ (a * b) w = ψ a (ψ b w); rw [map_mul]; rfl) }
    have hQQ_free : ∀ (w : Q') (q : QQ), q • w = w → q = 1 := by
      intro w q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      by_contra hne
      have hhK : h ∉ KQ := fun hm => hne ((QuotientGroup.eq_one_iff h).mpr hm)
      exact w.2 (hfreeQ h hhK w.1 (congrArg (fun a : Q' => a.1.1) hq))
    have : Fintype Q' := Fintype.ofFinite Q'
    have : Fintype QQ := Fintype.ofFinite QQ
    rw [← hQ'_card, Subgroup.index_eq_card KQ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : Q' → MulAction.orbitRel.Quotient QQ Q' := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient QQ Q',
        Fintype.card { s : Q' // qmap s = ω } = Fintype.card QQ := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group QQ (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer QQ (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hQQ_free _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card Q' =
        ∑ ω : MulAction.orbitRel.Quotient QQ Q', Fintype.card { s : Q' // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  have hd_dvd_x1 : d ∣ x - 1 := hdvd_free P₁ hfree1
  have he_dvd_y1 : e ∣ y - 1 := hdvd_free P₂ hfree2
  have hd_dvd_H : d ∣ Nat.card H := Subgroup.index_dvd_card A
  have he_dvd_H : e ∣ Nat.card H := Subgroup.index_dvd_card B
  have hz_dvd_H : z ∣ Nat.card H := Subgroup.index_dvd_card C
  have hd_dvd_z : d ∣ z := Subgroup.index_dvd_of_le inf_le_left
  have he_dvd_z : e ∣ z := Subgroup.index_dvd_of_le inf_le_right
  
  have hz_dvd_de : z ∣ d * e := by
    let emb : H →* (H ⧸ A) × (H ⧸ B) :=
      (QuotientGroup.mk' A).prod (QuotientGroup.mk' B)
    have hker : emb.ker = C := by
      ext h
      simp [emb, C, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
    have hcard_range : Nat.card emb.range = z := by
      have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange emb).toEquiv
      rw [hker, ← Subgroup.index_eq_card] at h1
      exact h1.symm
    rw [← hcard_range]
    have h2 : Nat.card emb.range ∣ Nat.card ((H ⧸ A) × (H ⧸ B)) :=
      Subgroup.card_subgroup_dvd_card _
    rwa [Nat.card_prod, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at h2
  
  have hAC : IsCyclic (H ⧸ B) → IsCyclic (A ⧸ (C.subgroupOf A)) ∧
      Nat.card (A ⧸ (C.subgroupOf A)) = z / d := by
    intro hcycB
    let f : A →* H ⧸ B := (QuotientGroup.mk' B).comp A.subtype
    have hker : f.ker = C.subgroupOf A := by
      ext ⟨a, ha⟩
      simp [f, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hquot : A ⧸ (C.subgroupOf A) ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker).symm.trans (QuotientGroup.quotientKerEquivRange f)
    have hcyc_AC : IsCyclic (A ⧸ (C.subgroupOf A)) := by
      have : IsCyclic f.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    have hcard_AC : Nat.card (A ⧸ (C.subgroupOf A)) = z / d := by
      have hlagC := Subgroup.card_mul_index C
      have hlagA := Subgroup.card_mul_index A
      have hlagAC := Subgroup.card_mul_index (C.subgroupOf A)
      have hCcard : Nat.card (C.subgroupOf A) = Nat.card C := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨a, _⟩, haC⟩ => ⟨a, haC⟩
            invFun := fun ⟨a, haC⟩ => ⟨⟨a, haC.1⟩, haC⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Subgroup.index_eq_card, hCcard] at hlagAC
      have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hC_pos : 0 < Nat.card C := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [Nat.mul_div_cancel' hd_dvd_z]
      apply Nat.eq_of_mul_eq_mul_left hC_pos
      calc Nat.card C * (d * Nat.card (A ⧸ (C.subgroupOf A)))
          = d * (Nat.card C * Nat.card (A ⧸ (C.subgroupOf A))) := by ring
        _ = d * Nat.card A := by rw [hlagAC]
        _ = Nat.card H := by rw [mul_comm]; exact hlagA
        _ = Nat.card C * z := hlagC.symm
    exact ⟨hcyc_AC, hcard_AC⟩
  have hBC : IsCyclic (H ⧸ A) → IsCyclic (B ⧸ (C.subgroupOf B)) ∧
      Nat.card (B ⧸ (C.subgroupOf B)) = z / e := by
    intro hcycA
    let f : B →* H ⧸ A := (QuotientGroup.mk' A).comp B.subtype
    have hker : f.ker = C.subgroupOf B := by
      ext ⟨b, hb⟩
      simp [f, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hquot : B ⧸ (C.subgroupOf B) ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker).symm.trans (QuotientGroup.quotientKerEquivRange f)
    have hcyc_BC : IsCyclic (B ⧸ (C.subgroupOf B)) := by
      have : IsCyclic f.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    have hcard_BC : Nat.card (B ⧸ (C.subgroupOf B)) = z / e := by
      have hlagC := Subgroup.card_mul_index C
      have hlagB := Subgroup.card_mul_index B
      have hlagBC := Subgroup.card_mul_index (C.subgroupOf B)
      have hCcard : Nat.card (C.subgroupOf B) = Nat.card C := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨b, _⟩, hbC⟩ => ⟨b, hbC⟩
            invFun := fun ⟨b, hbC⟩ => ⟨⟨b, hbC.2⟩, hbC⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Subgroup.index_eq_card, hCcard] at hlagBC
      have he_pos : 0 < e := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hC_pos : 0 < Nat.card C := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left he_pos
      rw [Nat.mul_div_cancel' he_dvd_z]
      apply Nat.eq_of_mul_eq_mul_left hC_pos
      calc Nat.card C * (e * Nat.card (B ⧸ (C.subgroupOf B)))
          = e * (Nat.card C * Nat.card (B ⧸ (C.subgroupOf B))) := by ring
        _ = e * Nat.card B := by rw [hlagBC]
        _ = Nat.card H := by rw [mul_comm]; exact hlagB
        _ = Nat.card C * z := hlagC.symm
    exact ⟨hcyc_BC, hcard_BC⟩
  
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  
  have hsplit : ∀ p : H × H,
      classNum (centralizerIn P p.1.1 p.2.1) =
        (1 + if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) *
        (1 + if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) := by
    intro p
    
    have hcomm_cent : IsMulCommutative (centralizerIn P p.1.1 p.2.1) :=
      ⟨⟨fun a b => Subtype.ext (congrArg (fun z : P => z.1) (mul_comm' (⟨a.1, a.2.1⟩ : P) ⟨b.1, b.2.1⟩))⟩⟩
    rw [cf_classNum_eq_card_of_comm]
    
    have hmul_bij : Function.Bijective (fun q : P₁ × P₂ => (⟨q.1.1 * q.2.1,
        P.mul_mem (hP1_le q.1.2) (hP2_le q.2.2)⟩ : P)) := by
      constructor
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
        have hval : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val heq
        have hmem : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
          calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
            _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hval]
            _ = b₂.1 * b₁.1⁻¹ := by group
        have hboth : a₂.1⁻¹ * a₁.1 ∈ P₁ ⊓ P₂ :=
          ⟨P₁.mul_mem (P₁.inv_mem a₂.2) a₁.2, hmem ▸ P₂.mul_mem b₂.2 (P₂.inv_mem b₁.2)⟩
        rw [hinf, Subgroup.mem_bot] at hboth
        exact Prod.ext
          (Subtype.ext (by calc a₁.1 = a₂.1 * (a₂.1⁻¹ * a₁.1) := by group
            _ = a₂.1 * 1 := by rw [hboth]
            _ = a₂.1 := mul_one _))
          (Subtype.ext (by
            have h1 : b₂.1 * b₁.1⁻¹ = 1 := hmem.symm.trans hboth
            calc b₁.1 = (b₂.1 * b₁.1⁻¹)⁻¹ * b₂.1 := by group
              _ = 1⁻¹ * b₂.1 := by rw [h1]
              _ = b₂.1 := by group))
      · rintro ⟨z, hzP⟩
        have hz : z ∈ (P₁ ⊔ P₂ : Subgroup X) := hsup.symm ▸ hzP
        rw [← SetLike.mem_coe, Subgroup.normal_mul P₁ P₂] at hz
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    let eP := Equiv.ofBijective _ hmul_bij
    have hcard_prod : Nat.card (centralizerIn P p.1.1 p.2.1) =
        Nat.card (centralizerIn P₁ p.1.1 p.2.1) * Nat.card (centralizerIn P₂ p.1.1 p.2.1) := by
      rw [← Nat.card_prod]
      apply Nat.card_congr
      refine
        { toFun := fun ⟨z, hzP, hzC⟩ =>
            let ab := eP.symm ⟨z, hzP⟩
            have hab : ab.1.1 * ab.2.1 = z := congrArg Subtype.val (eP.apply_symm_apply ⟨z, hzP⟩)
            have hcomm_ab : ∀ t : X, t * z = z * t →
                t * ab.1.1 = ab.1.1 * t ∧ t * ab.2.1 = ab.2.1 * t := by
              intro t htz
              have h1 : (t * ab.1.1 * t⁻¹) * (t * ab.2.1 * t⁻¹) = ab.1.1 * ab.2.1 := by
                calc (t * ab.1.1 * t⁻¹) * (t * ab.2.1 * t⁻¹) = t * (ab.1.1 * ab.2.1) * t⁻¹ := by group
                  _ = t * z * t⁻¹ := by rw [hab]
                  _ = z * t * t⁻¹ := by rw [htz]
                  _ = ab.1.1 * ab.2.1 := by rw [hab]; group
              have hinj := hmul_bij.1 (a₁ := (⟨t * ab.1.1 * t⁻¹, hP1.conj_mem _ ab.1.2 t⟩,
                ⟨t * ab.2.1 * t⁻¹, hP2.conj_mem _ ab.2.2 t⟩)) (a₂ := ab) (Subtype.ext h1)
              have ha1 : t * ab.1.1 * t⁻¹ = ab.1.1 := congrArg (fun q : P₁ × P₂ => q.1.1) hinj
              have hb1 : t * ab.2.1 * t⁻¹ = ab.2.1 := congrArg (fun q : P₁ × P₂ => q.2.1) hinj
              exact ⟨by calc t * ab.1.1 = (t * ab.1.1 * t⁻¹) * t := by group
                _ = ab.1.1 * t := by rw [ha1],
                by calc t * ab.2.1 = (t * ab.2.1 * t⁻¹) * t := by group
                _ = ab.2.1 * t := by rw [hb1]⟩
            (⟨ab.1.1, ab.1.2, by
              show ab.1.1 ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; exact (hcomm_ab t (Subgroup.mem_centralizer_iff.mp hzC t ht)).1⟩,
             ⟨ab.2.1, ab.2.2, by
              show ab.2.1 ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; exact (hcomm_ab t (Subgroup.mem_centralizer_iff.mp hzC t ht)).2⟩)
          invFun := fun ⟨⟨a, ha1, haC⟩, ⟨b, hb2, hbC⟩⟩ =>
            ⟨a * b, P.mul_mem (hP1_le ha1) (hP2_le hb2), by
              show a * b ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht
              have hta := Subgroup.mem_centralizer_iff.mp haC t ht
              have htb := Subgroup.mem_centralizer_iff.mp hbC t ht
              calc t * (a * b) = (t * a) * b := by group
                _ = (a * t) * b := by rw [hta]
                _ = a * (t * b) := by group
                _ = a * (b * t) := by rw [htb]
                _ = a * b * t := by group⟩
          left_inv := fun ⟨z, hzP, hzC⟩ => by
            apply Subtype.ext
            dsimp only
            exact congrArg Subtype.val (eP.apply_symm_apply ⟨z, hzP⟩)
          right_inv := fun ⟨⟨a, ha1, _⟩, ⟨b, hb2, _⟩⟩ => by
            have h1 : eP.symm (eP (⟨a, ha1⟩, ⟨b, hb2⟩)) = (⟨a, ha1⟩, ⟨b, hb2⟩) :=
              eP.symm_apply_apply _
            exact Prod.ext (Subtype.ext (congrArg (fun q : P₁ × P₂ => q.1.1) h1))
              (Subtype.ext (congrArg (fun q : P₁ × P₂ => q.2.1) h1)) }
    rw [hcard_prod]
    have hcard_factor : ∀ (Q : Subgroup X) [Q.Normal],
        (∀ h : H, h ∉ (conjAction Q H).ker → ∀ w : Q, h.1 * w.1 * h.1⁻¹ = w.1 → w = 1) →
        Nat.card (centralizerIn Q p.1.1 p.2.1) =
          1 + if p.1 ∈ (conjAction Q H).ker ∧ p.2 ∈ (conjAction Q H).ker then Nat.card Q - 1 else 0 := by
      intro Q _ hfreeQ
      split_ifs with hK
      · have heq : centralizerIn Q p.1.1 p.2.1 = Q := by
          apply le_antisymm inf_le_left
          intro w hw
          refine ⟨hw, ?_⟩
          show w ∈ Subgroup.centralizer {p.1.1, p.2.1}
          rw [Subgroup.mem_centralizer_iff]
          intro t ht
          rcases ht with rfl | rfl
          · have h1 : p.1.1 * w * p.1.1⁻¹ = w :=
              congrArg (fun f : MulAut Q => (f ⟨w, hw⟩).1) hK.1
            calc p.1.1 * w = (p.1.1 * w * p.1.1⁻¹) * p.1.1 := by group
              _ = w * p.1.1 := by rw [h1]
          · have h1 : p.2.1 * w * p.2.1⁻¹ = w :=
              congrArg (fun f : MulAut Q => (f ⟨w, hw⟩).1) hK.2
            calc p.2.1 * w = (p.2.1 * w * p.2.1⁻¹) * p.2.1 := by group
              _ = w * p.2.1 := by rw [h1]
        rw [heq]
        have hpos : 1 ≤ Nat.card Q := Nat.card_pos
        omega
      · have heq : centralizerIn Q p.1.1 p.2.1 = ⊥ := by
          rw [eq_bot_iff]
          rintro w ⟨hwQ, hwC⟩
          have hw1 : (⟨w, hwQ⟩ : Q) = 1 := by
            by_cases h1 : p.1 ∈ (conjAction Q H).ker
            · have h2 : p.2 ∉ (conjAction Q H).ker := fun hm => hK ⟨h1, hm⟩
              have hc := Subgroup.mem_centralizer_iff.mp hwC p.2.1 (Or.inr rfl)
              exact hfreeQ p.2 h2 ⟨w, hwQ⟩ (by rw [hc]; group)
            · have hc := Subgroup.mem_centralizer_iff.mp hwC p.1.1 (Or.inl rfl)
              exact hfreeQ p.1 h1 ⟨w, hwQ⟩ (by rw [hc]; group)
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val hw1)
        rw [add_zero, heq, Subgroup.card_bot]
    rw [hcard_factor P₁ hfree1, hcard_factor P₂ hfree2]
  
  have hS_pairs : ∀ S : Subgroup H,
      ((commPairFinset H).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card =
        Nat.card S * classNum S := by
    intro S
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun q : S × S => q.1.1) h) (congrArg (fun q : S × S => q.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  
  have hexpand : ∀ p : H × H,
      (1 + if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) *
      (1 + if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) =
      1 + (if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) +
        (if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) +
        (if p.1 ∈ C ∧ p.2 ∈ C then (x - 1) * (y - 1) else 0) := by
    intro p
    by_cases hA : p.1 ∈ A ∧ p.2 ∈ A <;> by_cases hB : p.1 ∈ B ∧ p.2 ∈ B
    · have hC : p.1 ∈ C ∧ p.2 ∈ C := ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
      simp [hA, hB, hC]; ring
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hB ⟨h.1.2, h.2.2⟩
      simp [hA, hB, hC]
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hA ⟨h.1.1, h.2.1⟩
      simp [hA, hB, hC]
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hA ⟨h.1.1, h.2.1⟩
      simp [hA, hB, hC]
  have hSA : (∑ p ∈ commPairFinset H, if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) =
      Nat.card A * classNum A * (x - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs A
  have hSB : (∑ p ∈ commPairFinset H, if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) =
      Nat.card B * classNum B * (y - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs B
  have hSC : (∑ p ∈ commPairFinset H, if p.1 ∈ C ∧ p.2 ∈ C then (x - 1) * (y - 1) else 0) =
      Nat.card C * classNum C * ((x - 1) * (y - 1)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs C
  simp_rw [hsplit, hexpand] at h5
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one, card_commPairFinset, hSA, hSB, hSC] at h5
  have hz_dvd_xy : z ∣ (x - 1) * (y - 1) :=
    dvd_trans hz_dvd_de (Nat.mul_dvd_mul hd_dvd_x1 he_dvd_y1)
  have hH_A : Nat.card H = Nat.card A * d := (Subgroup.card_mul_index A).symm
  have hH_B : Nat.card H = Nat.card B * e := (Subgroup.card_mul_index B).symm
  have hH_C : Nat.card H = Nat.card C * z := (Subgroup.card_mul_index C).symm
  refine ⟨Nat.dvd_gcd hd_dvd_H hd_dvd_x1, Nat.dvd_gcd he_dvd_H he_dvd_y1,
    hd_dvd_z, he_dvd_z, Nat.dvd_gcd hz_dvd_H hz_dvd_de, hAC, hBC, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [h5, mul_add, mul_add, mul_add]
  have h1 : Nat.card A * classNum A * (x - 1) = Nat.card H * ((x - 1) / d * classNum A) := by
    calc Nat.card A * classNum A * (x - 1)
        = Nat.card A * classNum A * (d * ((x - 1) / d)) := by rw [Nat.mul_div_cancel' hd_dvd_x1]
      _ = (Nat.card A * d) * ((x - 1) / d * classNum A) := by ring
      _ = Nat.card H * ((x - 1) / d * classNum A) := by rw [← hH_A]
  have h2 : Nat.card B * classNum B * (y - 1) = Nat.card H * ((y - 1) / e * classNum B) := by
    calc Nat.card B * classNum B * (y - 1)
        = Nat.card B * classNum B * (e * ((y - 1) / e)) := by rw [Nat.mul_div_cancel' he_dvd_y1]
      _ = (Nat.card B * e) * ((y - 1) / e * classNum B) := by ring
      _ = Nat.card H * ((y - 1) / e * classNum B) := by rw [← hH_B]
  have h3 : Nat.card C * classNum C * ((x - 1) * (y - 1)) =
      Nat.card H * ((x - 1) * (y - 1) / z * classNum C) := by
    calc Nat.card C * classNum C * ((x - 1) * (y - 1))
        = Nat.card C * classNum C * (z * ((x - 1) * (y - 1) / z)) := by
          rw [Nat.mul_div_cancel' hz_dvd_xy]
      _ = (Nat.card C * z) * ((x - 1) * (y - 1) / z * classNum C) := by ring
      _ = Nat.card H * ((x - 1) * (y - 1) / z * classNum C) := by rw [← hH_C]
  rw [← h1, ← h2, ← h3]

end CoprimeSemidirect


end Kourovka2052
end
