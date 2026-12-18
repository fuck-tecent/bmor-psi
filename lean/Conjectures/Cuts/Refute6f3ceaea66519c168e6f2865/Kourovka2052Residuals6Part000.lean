import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Section1
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052CharTheory
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052ClassFormulas
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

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
open Subgroup
section OpAndHelpers

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def largestNormalPGroup (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  ⨅ P : Sylow p X, (P : Subgroup X)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_le_sylow {X : Type*} [Group X] {p : ℕ} (P : Sylow p X) :
    largestNormalPGroup p X ≤ (P : Subgroup X) :=
  iInf_le (fun Q : Sylow p X => (Q : Subgroup X)) P

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_isPGroup {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime) :
    IsPGroup p (largestNormalPGroup p X) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p X))
  exact P.isPGroup.to_le (largestNormalPGroup_le_sylow P)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
instance largestNormalPGroup_normal {X : Type*} [Group X] {p : ℕ} :
    (largestNormalPGroup p X).Normal := by
  constructor
  intro x hx g
  rw [largestNormalPGroup, Subgroup.mem_iInf] at hx ⊢
  intro P
  have hmem : x ∈ (g⁻¹ • P : Sylow p X) := hx (g⁻¹ • P)
  change x ∈ ((g⁻¹ • P : Sylow p X) : Subgroup X) at hmem
  rw [Sylow.smul_def] at hmem
  rcases hmem with ⟨y, hy, hgy⟩
  have hgy' : g⁻¹ * y * g = x := by simpa [MulAut.conj_apply, inv_inv] using hgy
  have heq : g * x * g⁻¹ = y := by rw [← hgy']; group
  rw [heq]
  exact hy

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma le_largestNormalPGroup {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    {N : Subgroup X} (hN : N.Normal) (hNp : IsPGroup p N) :
    N ≤ largestNormalPGroup p X := by
  have : Fact p.Prime := ⟨hp⟩
  rw [largestNormalPGroup, le_iInf_iff]
  intro P
  obtain ⟨Q, hNQ⟩ := hNp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq X Q P
  intro x hx
  have h1 : g⁻¹ * x * g ∈ N := by
    have := hN.conj_mem x hx g⁻¹
    simpa [inv_inv] using this
  have h2 : g⁻¹ * x * g ∈ (Q : Subgroup X) := hNQ h1
  change x ∈ ((g • Q : Sylow p X) : Subgroup X)
  rw [Sylow.smul_def]
  refine ⟨g⁻¹ * x * g, h2, ?_⟩
  simp [MulAut.conj_apply, mul_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_eq_bot_iff {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime) :
    largestNormalPGroup p X = ⊥ ↔
      ∀ N : Subgroup X, N.Normal → IsPGroup p N → N = ⊥ := by
  constructor
  · intro hbot N hN hNp
    exact le_bot_iff.mp ((le_largestNormalPGroup hp hN hNp).trans hbot.le)
  · intro hall
    exact hall (largestNormalPGroup p X) inferInstance (largestNormalPGroup_isPGroup hp)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_eq_self_of_normal_sylow {X : Type*} [Group X] [Finite X] {p : ℕ}
    (hp : p.Prime) (P : Sylow p X) (hP : (P : Subgroup X).Normal) :
    largestNormalPGroup p X = (P : Subgroup X) :=
  le_antisymm (largestNormalPGroup_le_sylow P) (le_largestNormalPGroup hp hP P.isPGroup)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_quotient_eq_bot {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime) :
    largestNormalPGroup p (X ⧸ largestNormalPGroup p X) = ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  set O := largestNormalPGroup p X
  set K := largestNormalPGroup p (X ⧸ O)
  let M : Subgroup X := K.comap (QuotientGroup.mk' O)
  have hMnorm : M.Normal := inferInstance
  have hMcard : Nat.card M = Nat.card O * Nat.card K := by
    have hker : (QuotientGroup.mk' O).ker ≤ M := by
      intro x hx
      change QuotientGroup.mk' O x ∈ K
      rw [MonoidHom.mem_ker.mp hx]
      exact K.one_mem
    have hmap : M.map (QuotientGroup.mk' O) = K :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O) K
    have hO_eq : (QuotientGroup.mk' O).ker = O := QuotientGroup.ker_mk' O
    let f : M →* K :=
      { toFun := fun x => ⟨QuotientGroup.mk' O x.1, x.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective O y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker_card : Nat.card f.ker = Nat.card O := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by
            have h1 : QuotientGroup.mk' O x = 1 := congrArg Subtype.val hx
            exact (QuotientGroup.eq_one_iff x).mp h1⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hker (by rwa [hO_eq])⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hquot : Nat.card (M ⧸ f.ker) = Nat.card K :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hlag := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_eq_card, hker_card, hquot] at hlag
    exact hlag.symm
  have hOp : IsPGroup p O := largestNormalPGroup_isPGroup hp
  have hKp : IsPGroup p K := largestNormalPGroup_isPGroup hp
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hOp
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hKp
  have hMp : IsPGroup p M := IsPGroup.of_card (by rw [hMcard, ha, hb, ← pow_add])
  have hMle : M ≤ O := le_largestNormalPGroup hp hMnorm hMp
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective O y
  have hxM : x ∈ M := hy
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (hMle hxM))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma inf_eq_bot_of_coprime_card {X : Type*} [Group X] [Finite X]
    {A B : Subgroup X} (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    A ⊓ B = ⊥ := by
  have hA : Nat.card (A ⊓ B : Subgroup X) ∣ Nat.card A := Subgroup.card_dvd_of_le inf_le_left
  have hB : Nat.card (A ⊓ B : Subgroup X) ∣ Nat.card B := Subgroup.card_dvd_of_le inf_le_right
  have h1 : Nat.card (A ⊓ B : Subgroup X) = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hA hB)
  exact Subgroup.card_eq_one.mp h1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isComplement'_of_coprime_card_mul {X : Type*} [Group X] [Finite X]
    (A B : Subgroup X) [A.Normal]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B))
    (hmul : Nat.card A * Nat.card B = Nat.card X) :
    IsComplement' A B := by
  have hinf : A ⊓ B = ⊥ := inf_eq_bot_of_coprime_card hcop
  have hinj : Function.Injective (fun p : A × B => p.1.1 * p.2.1) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    dsimp only at heq
    have h1 : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
      calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
        _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
        _ = b₂ * b₁⁻¹ := by group
    have hmem : a₂⁻¹ * a₁ ∈ (A ⊓ B : Subgroup X) :=
      ⟨A.mul_mem (A.inv_mem ha₂) ha₁, h1 ▸ B.mul_mem hb₂ (B.inv_mem hb₁)⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have ha : a₁ = a₂ := (eq_of_inv_mul_eq_one hmem).symm
    rw [hmem] at h1
    have hb : b₁ = b₂ := (eq_of_mul_inv_eq_one h1.symm).symm
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hsurj : Function.Surjective (fun p : A × B => p.1.1 * p.2.1) := by
    have : Fintype (A × B) := Fintype.ofFinite _
    have : Fintype X := Fintype.ofFinite _
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hmul]⟩).2
  have hsup : A ⊔ B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ := hsurj x
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  exact isComplement'_of_normal_inf_sup A B hinf hsup

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma commute_of_normal_disjoint {X : Type*} [Group X]
    {A B : Subgroup X} (hA : A.Normal) (hB : B.Normal) (hinf : A ⊓ B = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  have hcA : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have h1 : b * a⁻¹ * b⁻¹ ∈ A := hA.conj_mem a⁻¹ (A.inv_mem ha) b
    simpa [mul_assoc] using A.mul_mem ha h1
  have hcB : a * b * a⁻¹ * b⁻¹ ∈ B := by
    have h1 : a * b * a⁻¹ ∈ B := hB.conj_mem b hb a
    exact B.mul_mem h1 (B.inv_mem hb)
  have hbot : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp (hinf ▸ ⟨hcA, hcB⟩)
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [hbot, one_mul]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma normal_of_central_complement {W : Type*} [Group W] [Finite W]
    {Z S : Subgroup W} (hZ : Z ≤ Subgroup.center W)
    (hinf : Z ⊓ S = ⊥) (hmul : Nat.card Z * Nat.card S = Nat.card W) :
    S.Normal := by
  have hinj : Function.Injective (fun p : Z × S => p.1.1 * p.2.1) := by
    rintro ⟨⟨z₁, hz₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨z₂, hz₂⟩, ⟨s₂, hs₂⟩⟩ heq
    dsimp only at heq
    have h1 : z₂⁻¹ * z₁ = s₂ * s₁⁻¹ := by
      calc z₂⁻¹ * z₁ = z₂⁻¹ * (z₁ * s₁) * s₁⁻¹ := by group
        _ = z₂⁻¹ * (z₂ * s₂) * s₁⁻¹ := by rw [heq]
        _ = s₂ * s₁⁻¹ := by group
    have hmem : z₂⁻¹ * z₁ ∈ (Z ⊓ S : Subgroup W) :=
      ⟨Z.mul_mem (Z.inv_mem hz₂) hz₁, h1 ▸ S.mul_mem hs₂ (S.inv_mem hs₁)⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    have hz : z₁ = z₂ := (eq_of_inv_mul_eq_one hmem).symm
    rw [hmem] at h1
    have hs : s₁ = s₂ := (eq_of_mul_inv_eq_one h1.symm).symm
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hs)
  have hsurj : Function.Surjective (fun p : Z × S => p.1.1 * p.2.1) := by
    have : Fintype (Z × S) := Fintype.ofFinite _
    have : Fintype W := Fintype.ofFinite _
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hmul]⟩).2
  constructor
  intro s hs w
  obtain ⟨⟨⟨z, hz⟩, ⟨t, ht⟩⟩, rfl⟩ := hsurj w
  dsimp only
  have hzc : ∀ u : W, u * z = z * u := Subgroup.mem_center_iff.mp (hZ hz)
  have hconj : (z * t) * s * (z * t)⁻¹ = t * s * t⁻¹ := by
    calc (z * t) * s * (z * t)⁻¹ = z * (t * s * t⁻¹) * z⁻¹ := by group
      _ = (t * s * t⁻¹) * z * z⁻¹ := by rw [← hzc (t * s * t⁻¹)]
      _ = t * s * t⁻¹ := by group
  rw [hconj]
  exact S.mul_mem (S.mul_mem ht hs) (S.inv_mem ht)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma sylow_map_normal_of_normal {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    {W : Subgroup X} [hW : W.Normal] (S : Sylow p W) (hS : (S : Subgroup W).Normal) :
    ((S : Subgroup W).map W.subtype).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  intro x hx g
  rcases hx with ⟨⟨w, hw⟩, hwS, rfl⟩
  have hgw : g * w * g⁻¹ ∈ W := hW.conj_mem w hw g
  let φ : MulAut W := cf_conjAutNormal W g
  have hmap_p : IsPGroup p ((S : Subgroup W).map φ.toMonoidHom) := S.isPGroup.map φ.toMonoidHom
  obtain ⟨S', hS'le⟩ := hmap_p.exists_le_sylow
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq W S S'
  have hS'_le_S : (S' : Subgroup W) ≤ (S : Subgroup W) := by
    rw [← hu]
    intro y hy
    change y ∈ ((u • S : Sylow p W) : Subgroup W) at hy
    rw [Sylow.smul_def] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact hS.conj_mem z hz u
  have hmem : φ ⟨w, hw⟩ ∈ (S : Subgroup W) := hS'_le_S (hS'le ⟨⟨w, hw⟩, hwS, rfl⟩)
  exact ⟨⟨g * w * g⁻¹, hgw⟩, hmem, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def supEquivProdOfNormalDisjoint {X : Type*} [Group X]
    (A B : Subgroup X) [hA : A.Normal] [hB : B.Normal] (hinf : A ⊓ B = ⊥) :
    ((A ⊔ B : Subgroup X)) ≃* A × B := by
  have hcomm := commute_of_normal_disjoint hA hB hinf
  let mulHom : A × B →* (A ⊔ B : Subgroup X) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1,
        Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p q => Subtype.ext <| by
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        have h := hcomm q.1.1 q.1.2 p.2.1 p.2.2
        calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [h]
          _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group }
  have hbij : Function.Bijective mulHom := by
    constructor
    · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
      have hval : a₁ * b₁ = a₂ * b₂ := congrArg Subtype.val heq
      have h1 : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
        calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
          _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [hval]
          _ = b₂ * b₁⁻¹ := by group
      have hmem : a₂⁻¹ * a₁ ∈ (A ⊓ B : Subgroup X) :=
        ⟨A.mul_mem (A.inv_mem ha₂) ha₁, h1 ▸ B.mul_mem hb₂ (B.inv_mem hb₁)⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have ha : a₁ = a₂ := (eq_of_inv_mul_eq_one hmem).symm
      rw [hmem] at h1
      have hb : b₁ = b₂ := (eq_of_mul_inv_eq_one h1.symm).symm
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · 
      let M : Subgroup X :=
        { carrier := { x : X | ∃ a ∈ A, ∃ b ∈ B, x = a * b }
          one_mem' := ⟨1, A.one_mem, 1, B.one_mem, (mul_one 1).symm⟩
          mul_mem' := by
            rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
            refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
            have h := hcomm a₂ ha₂ b₁ hb₁
            calc (a₁ * b₁) * (a₂ * b₂) = a₁ * (b₁ * a₂) * b₂ := by group
              _ = a₁ * (a₂ * b₁) * b₂ := by rw [h]
              _ = (a₁ * a₂) * (b₁ * b₂) := by group
          inv_mem' := by
            rintro _ ⟨a, ha, b, hb, rfl⟩
            refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
            have h := hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)
            calc (a * b)⁻¹ = b⁻¹ * a⁻¹ := mul_inv_rev a b
              _ = a⁻¹ * b⁻¹ := h.symm }
      have hsup_le : A ⊔ B ≤ M := sup_le
        (fun a ha => ⟨a, ha, 1, B.one_mem, (mul_one a).symm⟩)
        (fun b hb => ⟨1, A.one_mem, b, hb, (one_mul b).symm⟩)
      rintro ⟨x, hx⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hsup_le hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  exact (MulEquiv.ofBijective mulHom hbij).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_mulAut_dvd_prime_sub_one {A : Type*} [Group A] [Finite A] {p : ℕ}
    (hp : p.Prime) (hA : Nat.card A = p) :
    Nat.card (MulAut A) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic A := isCyclic_of_prime_card hA
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord : orderOf g = p := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hA]
  have hex : ∀ f : MulAut A, ∃ n : ℕ, n < p ∧ f g = g ^ n := fun f => by
    have hmem : f g ∈ Subgroup.zpowers g := hg.symm ▸ Subgroup.mem_top _
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    refine ⟨(m % (p : ℤ)).toNat, ?_, ?_⟩
    · have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hp.pos)
      have hnn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp.ne_zero)
      omega
    · rw [← hm, ← zpow_natCast,
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hp.ne_zero))]
      rw [zpow_eq_zpow_iff_modEq, hord]
      exact (Int.mod_modEq m p).symm
  let idx (f : MulAut A) : ℕ := Classical.choose (hex f)
  have hidx (f : MulAut A) : idx f < p ∧ f g = g ^ idx f := Classical.choose_spec (hex f)
  let φ : MulAut A →* (ZMod p)ˣ :=
    { toFun := fun f =>
        Units.mk0 ((idx f : ℕ) : ZMod p) (by
          intro hk0
          have h0 : idx f = 0 :=
            Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hk0) (hidx f).1
          have hfg1 : f g = 1 := by rw [(hidx f).2, h0, pow_zero]
          have hg1 : g = 1 := f.injective (by simpa using hfg1)
          rw [hg1, orderOf_one] at hord
          exact hp.ne_one hord.symm)
      map_one' := by
        apply Units.ext
        change ((idx 1 : ℕ) : ZMod p) = 1
        have h1 : g ^ 1 = g ^ idx 1 := by simpa using (hidx 1).2
        have hmod : 1 ≡ idx 1 [MOD p] := by rw [← hord]; exact pow_inj_mod.mp h1
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
      map_mul' := fun f₁ f₂ => by
        apply Units.ext
        change ((idx (f₁ * f₂) : ℕ) : ZMod p) = ((idx f₁ : ℕ) : ZMod p) * ((idx f₂ : ℕ) : ZMod p)
        have hpow : g ^ idx (f₁ * f₂) = g ^ (idx f₁ * idx f₂) := by
          rw [← (hidx (f₁ * f₂)).2, MulAut.mul_apply, (hidx f₂).2, map_pow, (hidx f₁).2, ← pow_mul]
        have hmod : idx (f₁ * f₂) ≡ idx f₁ * idx f₂ [MOD p] := by
          rw [← hord]; exact pow_inj_mod.mp hpow
        rw [← Nat.cast_mul]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod }
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ heq
    have hval : ((idx f₁ : ℕ) : ZMod p) = ((idx f₂ : ℕ) : ZMod p) := congrArg Units.val heq
    have hmod : idx f₁ ≡ idx f₂ [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hval
    have hfg : f₁ g = f₂ g := by
      rw [(hidx f₁).2, (hidx f₂).2]
      exact pow_inj_mod.mpr (hord ▸ hmod)
    ext x
    have hx : x ∈ Subgroup.zpowers g := hg.symm ▸ Subgroup.mem_top x
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp only [map_zpow, hfg]
  have hdvd : Nat.card (MulAut A) ∣ Nat.card (ZMod p)ˣ := by
    have hcard_range : Nat.card φ.range = Nat.card (MulAut A) :=
      Nat.card_congr (MulEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm.toEquiv
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hZcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rwa [hZcard] at hdvd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma sylow_normal_of_unique_modEq_one {X : Type*} [Group X] [Finite X] {p : ℕ}
    (hp : p.Prime) (P : Sylow p X)
    (huniq : ∀ d : ℕ, d ∣ (P : Subgroup X).index → d ≡ 1 [MOD p] → d = 1) :
    (P : Subgroup X).Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : Nat.card (Sylow p X) = 1 :=
    huniq _ P.card_dvd_index (card_sylow_modEq_one p X)
  have : Subsingleton (Sylow p X) := (Nat.card_eq_one_iff_unique.mp h1).1
  exact P.normal_of_subsingleton

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isCyclic_of_card_15 {Q : Type*} [Group Q] [Finite Q] (hcard : Nat.card Q = 15) :
    IsCyclic Q := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P3⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  obtain ⟨P5⟩ := (inferInstance : Nonempty (Sylow 5 Q))
  have hfac15 : (15 : ℕ).factorization 3 = 1 ∧ (15 : ℕ).factorization 5 = 1 := by
    have h3 : Nat.Prime 3 := by decide
    have h5 : Nat.Prime 5 := by decide
    have hmul : (15 : ℕ) = 3 * 5 := by norm_num
    constructor
    · rw [hmul, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        h3.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
    · rw [hmul, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3), h5.factorization_self]
  have hP3card : Nat.card P3 = 3 := by
    rw [P3.card_eq_multiplicity, hcard, hfac15.1, pow_one]
  have hP5card : Nat.card P5 = 5 := by
    rw [P5.card_eq_multiplicity, hcard, hfac15.2, pow_one]
  have hP3idx : (P3 : Subgroup Q).index = 5 := by
    have h := (P3 : Subgroup Q).card_mul_index
    rw [hP3card, hcard] at h; omega
  have hP5idx : (P5 : Subgroup Q).index = 3 := by
    have h := (P5 : Subgroup Q).card_mul_index
    rw [hP5card, hcard] at h; omega
  have hP3norm : (P3 : Subgroup Q).Normal :=
    sylow_normal_of_unique_modEq_one (by decide) P3 (fun d hd hmod => by
      rw [hP3idx] at hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with rfl | rfl
      · rfl
      · exfalso; exact absurd hmod (by decide))
  have hP5norm : (P5 : Subgroup Q).Normal :=
    sylow_normal_of_unique_modEq_one (by decide) P5 (fun d hd hmod => by
      rw [hP5idx] at hd
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with rfl | rfl
      · rfl
      · exfalso; exact absurd hmod (by decide))
  have hinf : (P3 : Subgroup Q) ⊓ (P5 : Subgroup Q) = ⊥ :=
    inf_eq_bot_of_coprime_card (by rw [hP3card, hP5card]; decide)
  have hcomm := commute_of_normal_disjoint hP3norm hP5norm hinf
  have : IsCyclic P3 := isCyclic_of_prime_card hP3card
  have : IsCyclic P5 := isCyclic_of_prime_card hP5card
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic P3)
  obtain ⟨b, hb⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic P5)
  have horda : orderOf (a : Q) = 3 := by
    rw [← Subgroup.orderOf_mk a.1 a.2, ← Nat.card_zpowers, ha, Subgroup.card_top, hP3card]
  have hordb : orderOf (b : Q) = 5 := by
    rw [← Subgroup.orderOf_mk b.1 b.2, ← Nat.card_zpowers, hb, Subgroup.card_top, hP5card]
  have hab_comm : Commute (a : Q) (b : Q) := hcomm a.1 a.2 b.1 b.2
  have hordab : orderOf ((a : Q) * (b : Q)) = 15 := by
    rw [hab_comm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [horda, hordb]; decide),
      horda, hordb]
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨(a : Q) * (b : Q), ?_⟩
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hordab, hcard]

end OpAndHelpers

section CentralizerAndGL

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem centralizer_le_O_p_of_O_q_eq_bot {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (hord : ∀ q : ℕ, q.Prime → q ∣ Nat.card X → q = r ∨ q = s)
    (hOs : largestNormalPGroup s X = ⊥) :
    Subgroup.centralizer (largestNormalPGroup r X : Set X) ≤ largestNormalPGroup r X := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  set U : Subgroup X := largestNormalPGroup r X
  set C : Subgroup X := Subgroup.centralizer (U : Set X)
  have hCnorm : C.Normal := by
    constructor
    intro c hc g
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro u hu
    have hu' : g⁻¹ * u * g ∈ U := by
      simpa [inv_inv] using (largestNormalPGroup_normal (X := X) (p := r)).conj_mem u hu g⁻¹
    have h1 := hc (g⁻¹ * u * g) hu'
    calc u * (g * c * g⁻¹) = g * ((g⁻¹ * u * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * u * g)) * g⁻¹ := by rw [h1]
      _ = g * c * g⁻¹ * u := by group
  by_contra hnotle
  set Z : Subgroup X := C ⊓ U
  have hZnorm : Z.Normal := Subgroup.normal_inf_normal C U
  have hZ_lt_C : Z < C := lt_of_le_of_ne inf_le_left (fun h => hnotle (inf_eq_left.mp h))

  let Q := X ⧸ Z
  let π := QuotientGroup.mk' Z
  set Cbar : Subgroup Q := C.map π
  have hCbar_norm : Cbar.Normal := Subgroup.Normal.map hCnorm π (QuotientGroup.mk'_surjective Z)
  have hCbar_ne : Cbar ≠ ⊥ := by
    intro hbot
    apply hZ_lt_C.ne
    apply le_antisymm hZ_lt_C.le
    intro c hc
    have hmem : π c ∈ (⊥ : Subgroup Q) := hbot ▸ ⟨c, hc, rfl⟩
    exact (QuotientGroup.eq_one_iff c).mp (Subgroup.mem_bot.mp hmem)
  have hex : ∃ m : ℕ, 1 < m ∧ ∃ M : Subgroup Q, M.Normal ∧ M ≤ Cbar ∧ Nat.card M = m :=
    ⟨Nat.card Cbar, one_lt_card_iff_ne_bot.mpr hCbar_ne, Cbar, hCbar_norm, le_rfl, rfl⟩
  let m := Nat.find hex
  obtain ⟨hm_gt, Mbar, hMbar_norm, hMbar_le, hMbar_card⟩ := Nat.find_spec hex
  have hMbar_ne : Mbar ≠ ⊥ := one_lt_card_iff_ne_bot.mp (hMbar_card.symm ▸ hm_gt)
  have hMbar_min : ∀ K : Subgroup Q, K.Normal → K < Mbar → K = ⊥ := by
    intro K hKnorm hKlt
    by_contra hKne
    have hKgt : 1 < Nat.card K := one_lt_card_iff_ne_bot.mpr hKne
    have hKcard_lt : Nat.card K < m := by
      change Nat.card K < Nat.find hex
      rw [← hMbar_card]
      have hne_top : K.subgroupOf Mbar ≠ ⊤ := by
        intro htop
        apply hKlt.ne
        refine le_antisymm hKlt.le fun a ha => ?_
        have hmem : (⟨a, ha⟩ : Mbar) ∈ K.subgroupOf Mbar := htop.symm ▸ Subgroup.mem_top (⟨a, ha⟩ : Mbar)
        exact hmem
      have hidx_gt : 1 < (K.subgroupOf Mbar).index := Subgroup.one_lt_index_of_ne_top hne_top
      have hcard_eq : Nat.card (K.subgroupOf Mbar) = Nat.card K :=
        Nat.card_congr
          { toFun := fun ⟨⟨a, _⟩, ha⟩ => ⟨a, ha⟩
            invFun := fun ⟨a, ha⟩ => ⟨⟨a, hKlt.le ha⟩, ha⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_mul_index (K.subgroupOf Mbar)
      rw [hcard_eq] at hlag
      nlinarith
    exact Nat.find_min hex hKcard_lt ⟨hKgt, K, hKnorm, hKlt.le.trans hMbar_le, rfl⟩
  
  have hMbar_comm : IsMulCommutative Mbar := by
    let D : Subgroup Q := (commutator Mbar).map Mbar.subtype
    have hDnorm : D.Normal := by
      have hchar : (commutator Mbar).Characteristic := Subgroup.derivedSeries_characteristic Mbar 1
      constructor
      intro d hd g
      rcases hd with ⟨⟨x, hx⟩, hxD, rfl⟩
      let φ : MulAut Mbar := cf_conjAutNormal Mbar g
      have hmem : φ ⟨x, hx⟩ ∈ commutator Mbar := by
        have hmap := (Subgroup.characteristic_iff_map_eq.mp hchar) φ
        rw [← hmap]
        exact ⟨⟨x, hx⟩, hxD, rfl⟩
      exact ⟨φ ⟨x, hx⟩, hmem, rfl⟩
    have hDle : D ≤ Mbar := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hDne : D ≠ Mbar := by
      intro heq
      have htop : commutator Mbar = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hxD : x.1 ∈ D := heq.symm ▸ x.2
        rcases hxD with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
      have hsolv : Group.IsSolvable Mbar := inferInstance
      have hder : ∀ k : ℕ, Subgroup.derivedSeries Mbar k = ⊤ := by
        intro k
        induction k with
        | zero => exact Subgroup.derivedSeries_zero Mbar
        | succ k ih =>
          rw [Subgroup.derivedSeries_succ, ih]
          exact htop
      obtain ⟨k, hk⟩ := hsolv
      have htop_bot : (⊤ : Subgroup Mbar) = ⊥ := (hder k).symm.trans hk
      apply hMbar_ne
      rw [eq_bot_iff]
      intro x hx
      have hmem : (⟨x, hx⟩ : Mbar) ∈ (⊥ : Subgroup Mbar) := htop_bot ▸ Subgroup.mem_top _
      have h1 : (⟨x, hx⟩ : Mbar) = 1 := Subgroup.mem_bot.mp hmem
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
    have hDbot : D = ⊥ := hMbar_min D hDnorm (lt_of_le_of_ne hDle hDne)
    refine ⟨⟨fun a b => ?_⟩⟩
    have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ commutator Mbar := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨a, b, rfl⟩
    have h1 : (a * b * a⁻¹ * b⁻¹).1 ∈ D := ⟨a * b * a⁻¹ * b⁻¹, hcomm_mem, rfl⟩
    rw [hDbot, Subgroup.mem_bot] at h1
    have h2 : a * b * a⁻¹ * b⁻¹ = 1 := Subtype.ext h1
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [h2, one_mul]

  obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card Mbar ≠ 1)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨Sq⟩ := (inferInstance : Nonempty (Sylow q Mbar))
  have hSq_norm_M : (Sq : Subgroup Mbar).Normal := by
    constructor
    intro a ha b
    have := hMbar_comm.is_comm.comm b a
    simpa [this] using ha
  have hSq_map_norm : ((Sq : Subgroup Mbar).map Mbar.subtype).Normal :=
    sylow_map_normal_of_normal hq Sq hSq_norm_M
  have hSq_card : 1 < Nat.card ((Sq : Subgroup Mbar).map Mbar.subtype) := by
    have heq : Nat.card ((Sq : Subgroup Mbar).map Mbar.subtype) = Nat.card Sq :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ Mbar.subtype Subtype.val_injective).symm.toEquiv
    rw [heq, Sq.card_eq_multiplicity]
    have hpos : 0 < (Nat.card Mbar).factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq Nat.card_pos.ne' hq_dvd
    exact Nat.one_lt_pow hpos.ne' hq.one_lt
  have hSq_le : (Sq : Subgroup Mbar).map Mbar.subtype ≤ Mbar := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hSq_eq : (Sq : Subgroup Mbar).map Mbar.subtype = Mbar := by
    by_contra hne_M
    have hbot := hMbar_min _ hSq_map_norm (lt_of_le_of_ne hSq_le hne_M)
    rw [hbot, Subgroup.card_bot] at hSq_card
    omega
  have hMbar_pgroup : IsPGroup q Mbar := by
    have heq1 : Nat.card ((Sq : Subgroup Mbar).map Mbar.subtype) = Nat.card Mbar := by rw [hSq_eq]
    have heq2 : Nat.card ((Sq : Subgroup Mbar).map Mbar.subtype) = Nat.card Sq :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ Mbar.subtype Subtype.val_injective).symm.toEquiv
    exact IsPGroup.of_card ((heq1.symm.trans heq2).trans Sq.card_eq_multiplicity)
  
  set W : Subgroup X := Mbar.comap π
  have hWnorm : W.Normal := inferInstance
  have hZ_le_W : Z ≤ W := by
    intro z hz
    change π z ∈ Mbar
    rw [show π z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
    exact Mbar.one_mem
  have hW_le_C : W ≤ C := by
    intro w hw
    have hmem : π w ∈ Cbar := hMbar_le hw
    rcases hmem with ⟨c, hcC, hcw⟩
    have hzc : c⁻¹ * w ∈ Z := QuotientGroup.eq.mp hcw
    have hw_eq : w = c * (c⁻¹ * w) := by group
    rw [hw_eq]
    exact C.mul_mem hcC hzc.1
  have hWcard : Nat.card W = Nat.card Z * Nat.card Mbar := by
    let f : W →* Mbar :=
      { toFun := fun w => ⟨π w.1, w.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hker_card : Nat.card f.ker = Nat.card Z := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hx)⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hZ_le_W hx⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hquot : Nat.card (W ⧸ f.ker) = Nat.card Mbar :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hlag := Subgroup.card_mul_index f.ker
    rw [Subgroup.index_eq_card, hker_card, hquot] at hlag
    exact hlag.symm
  have hq_dvd_X : q ∣ Nat.card X :=
    hq_dvd.trans ((Subgroup.card_subgroup_dvd_card Mbar).trans (Subgroup.card_quotient_dvd_card Z))
  rcases hord q hq hq_dvd_X with hqr | hqs
  · 
    rw [hqr] at hMbar_pgroup
    have hZp : IsPGroup r Z := (largestNormalPGroup_isPGroup hr).to_le inf_le_right
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hZp
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hMbar_pgroup
    have hWp : IsPGroup r W := IsPGroup.of_card (by rw [hWcard, ha, hb, ← pow_add])
    have hWleU : W ≤ U := le_largestNormalPGroup hr hWnorm hWp
    have hWleZ : W ≤ Z := fun w hw => ⟨hW_le_C hw, hWleU hw⟩
    have hcard_le : Nat.card W ≤ Nat.card Z :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hWleZ) (Subgroup.inclusion_injective hWleZ)
    rw [hWcard] at hcard_le
    have hZpos : 0 < Nat.card Z := Nat.card_pos
    have hM1 : Nat.card Mbar ≤ 1 := by nlinarith
    omega
  · 
    
    rw [hqs] at hMbar_pgroup
    set Zw : Subgroup W := Z.subgroupOf W
    have hZw_cent : Zw ≤ Subgroup.center W := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro w
      apply Subtype.ext
      exact (Subgroup.mem_centralizer_iff.mp (hW_le_C w.2) z.1 hz.2).symm
    have hZw_card : Nat.card Zw = Nat.card Z :=
      Nat.card_congr
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hZ_le_W hx⟩, hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hZp : IsPGroup r Z := (largestNormalPGroup_isPGroup hr).to_le inf_le_right
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hZp
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hMbar_pgroup
    obtain ⟨Sw⟩ := (inferInstance : Nonempty (Sylow s W))
    have hSw_card : Nat.card Sw = Nat.card Mbar := by
      rw [Sw.card_eq_multiplicity, hWcard, ha, hb, Nat.factorization_mul (pow_ne_zero a hr.ne_zero)
        (pow_ne_zero b hs.ne_zero), Finsupp.add_apply, hr.factorization_pow, hs.factorization_pow,
        Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
    have hcop_ZS : Nat.Coprime (Nat.card Zw) (Nat.card Sw) := by
      rw [hZw_card, hSw_card, ha, hb]
      exact ((Nat.coprime_primes hr hs).mpr hne).pow a b
    have hinf_ZS : Zw ⊓ (Sw : Subgroup W) = ⊥ := inf_eq_bot_of_coprime_card hcop_ZS
    have hmul_ZS : Nat.card Zw * Nat.card Sw = Nat.card W := by
      rw [hZw_card, hSw_card, hWcard]
    have hSw_norm : (Sw : Subgroup W).Normal :=
      normal_of_central_complement hZw_cent hinf_ZS hmul_ZS
    have hmap_norm : ((Sw : Subgroup W).map W.subtype).Normal :=
      sylow_map_normal_of_normal hs Sw hSw_norm
    have hmap_card : Nat.card ((Sw : Subgroup W).map W.subtype) = Nat.card Mbar := by
      rw [← hSw_card]
      exact Nat.card_congr (Subgroup.equivMapOfInjective _ W.subtype Subtype.val_injective).symm.toEquiv
    have hmap_pgroup : IsPGroup s ((Sw : Subgroup W).map W.subtype) :=
      IsPGroup.of_card (hmap_card.trans hb)
    have hmap_bot : ((Sw : Subgroup W).map W.subtype) = ⊥ :=
      (largestNormalPGroup_eq_bot_iff hs).mp hOs _ hmap_norm hmap_pgroup
    rw [hmap_bot, Subgroup.card_bot] at hmap_card
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem conjAction_injective_of_O_q_eq_bot {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (hord : ∀ q : ℕ, q.Prime → q ∣ Nat.card X → q = r ∨ q = s)
    (hOs : largestNormalPGroup s X = ⊥)
    (S : Subgroup X) (hSp : IsPGroup s S) :
    Function.Injective (conjAction (largestNormalPGroup r X) S) := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro ⟨x, hxS⟩ hker
  have hcent : x ∈ Subgroup.centralizer (largestNormalPGroup r X : Set X) := by
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    have h1 : cf_conjAutNormal (largestNormalPGroup r X) x ⟨u, hu⟩ = ⟨u, hu⟩ := by
      have := congrArg (fun f : MulAut (largestNormalPGroup r X) => f ⟨u, hu⟩) hker
      simpa [conjAction] using this
    have h2 : x * u * x⁻¹ = u := congrArg Subtype.val h1
    calc u * x = (x * u * x⁻¹) * x := by rw [h2]
      _ = x * u := by group
  have hxU : x ∈ largestNormalPGroup r X :=
    centralizer_le_O_p_of_O_q_eq_bot hr hs hne hord hOs hcent
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (largestNormalPGroup_isPGroup (X := X) hr)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hSp
  have hinf : largestNormalPGroup r X ⊓ S = ⊥ :=
    inf_eq_bot_of_coprime_card (by rw [ha, hb]; exact ((Nat.coprime_primes hr hs).mpr hne).pow a b)
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hinf ▸ ⟨hxU, hxS⟩)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem exists_injective_hom_GL_of_faithful_isPGroup
    {Q R : Type*} [Group Q] [Finite Q] [Group R] [Finite R]
    {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (hneq : r ≠ p)
    (hQcard : Nat.card Q = p ^ m) (hR : IsPGroup r R)
    (ρ : R →* MulAut Q) (hρ : Function.Injective ρ) :
    ∃ j ≤ m, ∃ emb : R →* Matrix.GeneralLinearGroup (Fin j) (ZMod p),
      Function.Injective emb := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hQ : IsPGroup p Q := IsPGroup.of_card hQcard
  obtain ⟨hcomm, hpow⟩ := frattini_quotient_comm_and_pow_eq_one hp hQ
  let : CommGroup (Q ⧸ frattini Q) := commGroupOfIsMulCommutative hcomm
  let : Module (ZMod p) (Additive (Q ⧸ frattini Q)) := zmodModuleOfExpPrime hp hpow
  let ψ : R →* MulAut (Q ⧸ frattini Q) := (autToFrattiniQuot Q).comp ρ
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hker : ρ x ∈ (autToFrattiniQuot Q).ker := hx
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (isPGroup_ker_autToFrattiniQuot hp hQ) ⟨ρ x, hker⟩
    obtain ⟨l, hl⟩ := IsPGroup.iff_orderOf.mp hR x
    rw [Subgroup.orderOf_mk, orderOf_injective ρ hρ x, hl] at hk
    have hl0 : l = 0 := by
      by_contra hne
      have hdvd : r ∣ p ^ k := hk ▸ dvd_pow_self r hne
      exact hneq ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd))
    rw [hl0, pow_zero] at hl
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hl)
  let V := Additive (Q ⧸ frattini Q)
  have : Finite V := inferInstanceAs (Finite (Q ⧸ frattini Q))
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let j := Module.finrank (ZMod p) V
  let b : Module.Basis (Fin j) (ZMod p) V := Module.finBasis (ZMod p) V
  have hVcard : Nat.card (Q ⧸ frattini Q) = p ^ j := by
    have h1 : Nat.card V = Nat.card (Fin j → ZMod p) := Nat.card_congr b.equivFun.toEquiv
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
    exact h1
  have hjm : j ≤ m := by
    have hdvd : Nat.card (Q ⧸ frattini Q) ∣ Nat.card Q := Subgroup.card_quotient_dvd_card (frattini Q)
    rw [hVcard, hQcard] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  let toLinEquiv : MulAut (Q ⧸ frattini Q) →* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun φ =>
        { toFun := fun v => Additive.ofMul (φ v.toMul)
          invFun := fun v => Additive.ofMul (φ.symm v.toMul)
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := fun u v => by
            change Additive.ofMul (φ (u.toMul * v.toMul)) =
              Additive.ofMul (φ u.toMul * φ v.toMul)
            rw [map_mul]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hsmul : ∀ (a : ZMod p) (w : V), a • w = a.val • w := fun _ _ => rfl
            rw [hsmul, hsmul]
            change Additive.ofMul (φ (Additive.toMul (c.val • v))) =
              c.val • Additive.ofMul (φ (Additive.toMul v))
            rw [toMul_nsmul, map_pow]
            rfl }
      map_one' := by ext v; rfl
      map_mul' := fun φ ψ => by ext v; rfl }
  let toGL : MulAut (Q ⧸ frattini Q) →* Matrix.GeneralLinearGroup (Fin j) (ZMod p) :=
    (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toMonoidHom.comp toLinEquiv)
  have htoGL_inj : Function.Injective toGL := by
    refine ((Matrix.GeneralLinearGroup.toLin' b).symm.injective.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.injective.comp ?_))
    intro φ₁ φ₂ h
    ext x
    exact LinearEquiv.congr_fun h (Additive.ofMul x)
  exact ⟨j, hjm, toGL.comp ψ, htoGL_inj.comp hψ_inj⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def matBlockEmbed {R : Type*} [Semiring R] {j n : ℕ} (hjn : j ≤ n) :
    Matrix (Fin j) (Fin j) R →* Matrix (Fin n) (Fin n) R where
  toFun A := Matrix.of fun a b =>
    if ha : a.1 < j then
      if hb : b.1 < j then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
    else if a = b then 1 else 0
  map_one' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.one_apply]
    by_cases ha : a.1 < j
    · by_cases hb : b.1 < j
      · simp only [ha, hb, ↓reduceDIte, Fin.ext_iff]
      · simp only [ha, hb, ↓reduceDIte]
        have hne : a ≠ b := fun h => hb (h ▸ ha)
        simp [hne]
    · simp only [ha, ↓reduceDIte]
  map_mul' A B := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases ha : a.1 < j
    · by_cases hb : b.1 < j
      · simp only [ha, hb, ↓reduceDIte]
        have hsum : ∑ c : Fin n,
            (if hc : c.1 < j then A ⟨a.1, ha⟩ ⟨c.1, hc⟩ else 0) *
            (if hc : c.1 < j then B ⟨c.1, hc⟩ ⟨b.1, hb⟩ else if c = b then 1 else 0) =
            ∑ c : Fin j, A ⟨a.1, ha⟩ c * B c ⟨b.1, hb⟩ := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun c : Fin n => c.1 < j)))]
          · refine Finset.sum_bij (fun c hc => ⟨c.1, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_ ?_
            · intro c _; exact Finset.mem_univ _
            · intro c₁ _ c₂ _ h
              exact Fin.ext (congrArg (fun x : Fin j => x.val) h)
            · intro c _
              exact ⟨⟨c.1, lt_of_lt_of_le c.2 hjn⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩
            · intro c hc
              have hc' : c.1 < j := (Finset.mem_filter.mp hc).2
              simp [hc']
          · intro c _ hc
            have hnot : ¬ c.1 < j := by simpa using hc
            simp [hnot]
        exact hsum.symm
      · simp only [ha, hb, ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c.1 < j
        · simp [hc]
        · simp [hc]
    · simp only [ha, ↓reduceDIte]
      have hterm : ∀ c : Fin n,
          (if a = c then (1 : R) else 0) *
          (if hc : c.1 < j then if hb : b.1 < j then B ⟨c.1, hc⟩ ⟨b.1, hb⟩ else 0
           else if c = b then 1 else 0) =
          if a = c then (if a = b then 1 else 0) else 0 := by
        intro c
        by_cases hac : a = c
        · subst hac
          simp [ha]
        · simp [hac]
      simp_rw [hterm]
      simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def glBlockEmbed {R : Type*} [CommRing R] {j n : ℕ} (hjn : j ≤ n) :
    Matrix.GeneralLinearGroup (Fin j) R →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun A :=
    ⟨matBlockEmbed hjn A.val, matBlockEmbed hjn A.inv,
      by rw [← map_mul, A.val_inv, map_one],
      by rw [← map_mul, A.inv_val, map_one]⟩
  map_one' := Units.ext (map_one _)
  map_mul' A B := Units.ext (map_mul _ _ _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma glBlockEmbed_injective {R : Type*} [CommRing R] {j n : ℕ} (hjn : j ≤ n) :
    Function.Injective (glBlockEmbed (R := R) hjn) := by
  intro A B h
  apply Units.ext
  ext a b
  have hval := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin n) R =>
      M.val ⟨a.1, lt_of_lt_of_le a.2 hjn⟩ ⟨b.1, lt_of_lt_of_le b.2 hjn⟩) h
  simpa [glBlockEmbed, matBlockEmbed, a.2, b.2] using hval

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem isCyclic_of_card_121_of_inj_GL7_ZMod3 {S : Type*} [Group S] [Finite S]
    (hS : Nat.card S = 121)
    (emb : S →* Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) (hemb : Function.Injective emb) :
    IsCyclic S := by
  classical
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  
  let F := GaloisField 3 5
  have hF_card : Nat.card F = 3 ^ 5 := GaloisField.card 3 5 (by norm_num)
  have : Module.Finite (ZMod 3) F := Module.Finite.of_finite
  let bF := Module.finBasis (ZMod 3) F
  have hrank : Module.finrank (ZMod 3) F = 5 := by
    have h1 : Nat.card F = Nat.card (Fin (Module.finrank (ZMod 3) F) → ZMod 3) :=
      Nat.card_congr bF.equivFun.toEquiv
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, hF_card] at h1
    exact Nat.pow_right_injective (by norm_num : 1 < 3) h1.symm
  let b5 : Module.Basis (Fin 5) (ZMod 3) F := bF.reindex (finCongr hrank)
  have : Fintype F := Fintype.ofFinite F
  have hFx_card : Nat.card Fˣ = 242 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hF_card]
    norm_num
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
  have hord_g : orderOf g = 242 := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top, hFx_card]
  let ζ : Fˣ := g ^ 2
  have hord_ζ : orderOf ζ = 121 := by
    rw [show ζ = g ^ 2 from rfl, orderOf_pow, hord_g]
    decide
  let mulLin : Fˣ →* (F ≃ₗ[ZMod 3] F) :=
    { toFun := fun u =>
        { toFun := fun x => (u : F) * x
          invFun := fun x => ((u⁻¹ : Fˣ) : F) * x
          left_inv := fun x => by simp
          right_inv := fun x => by simp
          map_add' := fun x y => mul_add _ _ _
          map_smul' := fun c x => by
            simp only [RingHom.id_apply, Algebra.smul_def]
            ring }
      map_one' := by ext x; simp
      map_mul' := fun u v => by ext x; simp [mul_assoc] }
  let toGL5 : Fˣ →* Matrix.GeneralLinearGroup (Fin 5) (ZMod 3) :=
    (Matrix.GeneralLinearGroup.toLin' b5).symm.toMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) F).symm.toMonoidHom.comp mulLin)
  have htoGL5_inj : Function.Injective toGL5 := by
    refine ((Matrix.GeneralLinearGroup.toLin' b5).symm.injective.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) F).symm.injective.comp ?_))
    intro u v h
    apply Units.ext
    have h1 := LinearEquiv.congr_fun h (1 : F)
    simpa [mulLin] using h1
  let u7 : Matrix.GeneralLinearGroup (Fin 7) (ZMod 3) :=
    glBlockEmbed (by decide : 5 ≤ 7) (toGL5 ζ)
  have hord_u7 : orderOf u7 = 121 := by
    rw [show u7 = glBlockEmbed (by decide : 5 ≤ 7) (toGL5 ζ) from rfl,
      orderOf_injective _ (glBlockEmbed_injective (by decide : 5 ≤ 7)),
      orderOf_injective _ htoGL5_inj, hord_ζ]
  
  have hGL_card : Nat.card (Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) =
      ∏ k : Fin 7, (3 ^ 7 - 3 ^ (k : ℕ)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3) 7]
    simp [ZMod.card]
  have hGL_fac11 : (Nat.card (Matrix.GeneralLinearGroup (Fin 7) (ZMod 3))).factorization 11 = 2 := by
    rw [hGL_card, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_succ]
    have hmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 →
        (a * b).factorization 11 = a.factorization 11 + b.factorization 11 := fun a b ha hb => by
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    repeat (rw [hmul _ _ (by norm_num) (by norm_num)])
    have h2 : (3 ^ 7 - 3 ^ 2 : ℕ).factorization 11 = 2 := by
      have h2eq : (3 ^ 7 - 3 ^ 2 : ℕ) = 11 ^ 2 * 18 := by norm_num
      rw [h2eq, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by decide : Nat.Prime 11).factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 18)]
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 0)),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 1)),
      h2,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 3)),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 4)),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 5)),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ (3 ^ 7 - 3 ^ 6))]
  
  let C : Subgroup (Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) := Subgroup.zpowers u7
  have hC_card : Nat.card C = 11 ^ 2 := by rw [Nat.card_zpowers, hord_u7]; norm_num
  have hC_syl : IsPGroup 11 C := IsPGroup.of_card hC_card
  obtain ⟨P1, hC_le⟩ := hC_syl.exists_le_sylow
  have hP1_card : Nat.card P1 = 11 ^ 2 := by rw [P1.card_eq_multiplicity, hGL_fac11]
  have hC_eq_P1 : C = (P1 : Subgroup _) := by
    apply Subgroup.eq_of_le_of_card_ge hC_le
    rw [hC_card, hP1_card]
  have hR_card : Nat.card emb.range = 11 ^ 2 := by
    have heq := Nat.card_congr (MulEquiv.ofBijective emb.rangeRestrict
      ⟨fun a b h => hemb (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩).symm.toEquiv
    rw [heq, hS]; norm_num
  have hR_syl : IsPGroup 11 emb.range := IsPGroup.of_card hR_card
  obtain ⟨P2, hR_le⟩ := hR_syl.exists_le_sylow
  have hP2_card : Nat.card P2 = 11 ^ 2 := by rw [P2.card_eq_multiplicity, hGL_fac11]
  have hR_eq_P2 : emb.range = (P2 : Subgroup _) := by
    apply Subgroup.eq_of_le_of_card_ge hR_le
    rw [hR_card, hP2_card]
  
  obtain ⟨g', hg'⟩ := MulAction.exists_smul_eq (Matrix.GeneralLinearGroup (Fin 7) (ZMod 3)) P1 P2
  let e1 : S ≃* emb.range := MulEquiv.ofBijective emb.rangeRestrict
    ⟨fun a b h => hemb (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩
  let e2 : (P1 : Subgroup _) ≃* (P2 : Subgroup _) :=
    { toFun := fun x => ⟨g' * x.1 * g'⁻¹, by
        rw [← hg', Sylow.smul_def]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨g'⁻¹ * y.1 * g', by
        have hy : y.1 ∈ ((g' • P1 : Sylow 11 _) : Subgroup _) := hg' ▸ y.2
        rw [Sylow.smul_def] at hy
        rcases hy with ⟨x, hx, hx_eq⟩
        have hx_eq' : g' * x * g'⁻¹ = y.1 := by simpa [MulAut.conj_apply] using hx_eq
        have heq : g'⁻¹ * y.1 * g' = x := by rw [← hx_eq']; group
        rw [heq]
        exact hx⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by
        change g' * (a.1 * b.1) * g'⁻¹ = (g' * a.1 * g'⁻¹) * (g' * b.1 * g'⁻¹)
        group) }
  let eC : C ≃* (P1 : Subgroup _) := MulEquiv.subgroupCongr hC_eq_P1
  let eR : emb.range ≃* (P2 : Subgroup _) := MulEquiv.subgroupCongr hR_eq_P2
  let eTotal : C ≃* S := (eC.trans e2).trans (eR.symm.trans e1.symm)
  have : IsCyclic C := isCyclic_zpowers u7
  exact isCyclic_of_surjective eTotal.toMonoidHom eTotal.surjective

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sylow_normal_of_cyclic_other_sylow {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hndvd : ¬ p ∣ q - 1)
    (hord : ∀ r : ℕ, r.Prime → r ∣ Nat.card X → r = p ∨ r = q)
    (Q : Sylow q X) [hQcyc : IsCyclic Q] (P : Sylow p X) :
    (P : Subgroup X).Normal := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    by_contra hPnot
    have hnt : Nontrivial X := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hPnot ⟨fun a ha g => by rwa [Subsingleton.elim (g * a * g⁻¹) a]⟩
    obtain ⟨r, A, hr, hAnorm, hAne, hAcomm, hAexp⟩ := exists_elemAbelian_normal_subgroup (X := X)
    have hr_dvd_A : r ∣ Nat.card A := by
      have ⟨a, ha⟩ : ∃ a : A, a ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hAne
        rw [eq_bot_iff]
        intro x hx
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val (hall ⟨x, hx⟩))
      have hord_a : orderOf a = r := by
        have hdvd := orderOf_dvd_of_pow_eq_one (hAexp a)
        rcases (Nat.dvd_prime hr).mp hdvd with h1 | hr_eq
        · exact absurd (orderOf_eq_one_iff.mp h1) ha
        · exact hr_eq
      exact hord_a ▸ orderOf_dvd_natCard a
    have hr_dvd_X : r ∣ Nat.card X := hr_dvd_A.trans (Subgroup.card_subgroup_dvd_card A)
    let π := QuotientGroup.mk' A
    have hQbar_p : IsPGroup q ((Q : Subgroup X).map π) := Q.isPGroup.map π
    
    have hQbar_card : Nat.card ((Q : Subgroup X).map π) =
        q ^ (Nat.card (X ⧸ A)).factorization q := by
      have hA_card_mul : Nat.card X = Nat.card A * Nat.card (X ⧸ A) := by
        rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
      have hinf_card : Nat.card ((Q : Subgroup X) ⊓ A : Subgroup X) =
          q ^ (Nat.card A).factorization q := by
        rcases hord r hr hr_dvd_X with hrp | hrq
        · 
          rw [hrp] at hAexp
          have hAp : IsPGroup p A := by
            rw [isPGroup_iff_pow_pow_eq_one]
            exact fun a => ⟨1, by simpa using hAexp a⟩
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAp
          obtain ⟨l, hl⟩ := IsPGroup.iff_card.mp Q.isPGroup
          have hinf_bot : (Q : Subgroup X) ⊓ A = ⊥ :=
            inf_eq_bot_of_coprime_card (by rw [hl, hk]; exact ((Nat.coprime_primes hq hp).mpr hne.symm).pow l k)
          rw [hinf_bot, Subgroup.card_bot, hk, hp.factorization_pow, Finsupp.single_eq_of_ne hne.symm, pow_zero]
        · 
          rw [hrq] at hAexp
          have hAq : IsPGroup q A := by
            rw [isPGroup_iff_pow_pow_eq_one]
            exact fun a => ⟨1, by simpa using hAexp a⟩
          have hAleQ : A ≤ (Q : Subgroup X) :=
            (le_largestNormalPGroup hq hAnorm hAq).trans (largestNormalPGroup_le_sylow Q)
          rw [inf_eq_right.mpr hAleQ]
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAq
          rw [hk, hq.factorization_pow, Finsupp.single_eq_same]
      have hmap_mul : Nat.card ((Q : Subgroup X).map π) * Nat.card ((Q : Subgroup X) ⊓ A : Subgroup X) =
          Nat.card Q := by
        let f : Q →* ((Q : Subgroup X).map π) :=
          { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
        have hf_surj : Function.Surjective f := by
          rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hker : Nat.card f.ker = Nat.card ((Q : Subgroup X) ⊓ A : Subgroup X) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨x, hxQ⟩, hxker⟩ => ⟨x, hxQ, (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hxker)⟩
              invFun := fun ⟨x, hxQ, hxA⟩ => ⟨⟨x, hxQ⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hxA)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hquot := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        have hlag := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, hker, hquot, mul_comm] at hlag
        exact hlag
      rw [Q.card_eq_multiplicity, hA_card_mul,
        Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
        pow_add, hinf_card, mul_comm (q ^ _)] at hmap_mul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos _) hmap_mul
    obtain ⟨Qbar, hQbar_le⟩ := hQbar_p.exists_le_sylow
    have hQbar_eq : ((Q : Subgroup X).map π) = (Qbar : Subgroup (X ⧸ A)) := by
      apply Subgroup.eq_of_le_of_card_ge hQbar_le
      rw [hQbar_card, Qbar.card_eq_multiplicity]
    have hQbar_cyc : IsCyclic Qbar := by
      let f : Q →* Qbar :=
        { toFun := fun x => ⟨π x.1, hQbar_eq ▸ ⟨x.1, x.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        have hy' : y ∈ (Q : Subgroup X).map π := hQbar_eq.symm ▸ hy
        rcases hy' with ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact isCyclic_of_surjective f hf_surj
    
    have hPbar_p : IsPGroup p ((P : Subgroup X).map π) := P.isPGroup.map π
    obtain ⟨Pbar, hPbar_le⟩ := hPbar_p.exists_le_sylow
    have hXbar_lt : Nat.card (X ⧸ A) < n := by
      rw [← hn, ← Subgroup.index_eq_card]
      have hlag := Subgroup.card_mul_index A
      have hAgt : 1 < Nat.card A := one_lt_card_iff_ne_bot.mpr hAne
      have hipos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      nlinarith
    have hXbar_ord : ∀ r' : ℕ, r'.Prime → r' ∣ Nat.card (X ⧸ A) → r' = p ∨ r' = q :=
      fun r' hr' hdvd => hord r' hr' (hdvd.trans (Subgroup.card_quotient_dvd_card A))
    have hPbar_norm : (Pbar : Subgroup (X ⧸ A)).Normal :=
      ih (Nat.card (X ⧸ A)) hXbar_lt hXbar_ord Qbar Pbar rfl
    
    rcases hord r hr hr_dvd_X with hrp | hrq
    · 
      rw [hrp] at hAexp
      have hAp : IsPGroup p A := by
        rw [isPGroup_iff_pow_pow_eq_one]
        exact fun a => ⟨1, by simpa using hAexp a⟩
      have hAleP : A ≤ (P : Subgroup X) :=
        (le_largestNormalPGroup hp hAnorm hAp).trans (largestNormalPGroup_le_sylow P)
      have hPbar_card : Nat.card ((P : Subgroup X).map π) = p ^ (Nat.card (X ⧸ A)).factorization p := by
        have hA_card_mul : Nat.card X = Nat.card A * Nat.card (X ⧸ A) := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
        have hmap_mul : Nat.card ((P : Subgroup X).map π) * Nat.card A = Nat.card P := by
          let f : P →* ((P : Subgroup X).map π) :=
            { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
          have hf_surj : Function.Surjective f := by
            rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hker : Nat.card f.ker = Nat.card A := by
            apply Nat.card_congr
            exact
              { toFun := fun ⟨⟨x, _⟩, hxker⟩ => ⟨x, (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hxker)⟩
                invFun := fun ⟨x, hxA⟩ => ⟨⟨x, hAleP hxA⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hxA)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hquot := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
          have hlag := Subgroup.card_mul_index f.ker
          rw [Subgroup.index_eq_card, hker, hquot, mul_comm] at hlag
          exact hlag
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAp
        rw [P.card_eq_multiplicity, hA_card_mul,
          Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
          pow_add, hk, hp.factorization_pow, Finsupp.single_eq_same, mul_comm (p ^ k)] at hmap_mul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmap_mul
      have hPbar_eq : ((P : Subgroup X).map π) = (Pbar : Subgroup (X ⧸ A)) :=
        Subgroup.eq_of_le_of_card_ge hPbar_le (by rw [hPbar_card, Pbar.card_eq_multiplicity])
      have hcomap : ((Pbar : Subgroup (X ⧸ A)).comap π) = (P : Subgroup X) := by
        rw [← hPbar_eq]
        ext x
        simp only [Subgroup.mem_comap, Subgroup.mem_map]
        constructor
        · rintro ⟨y, hyP, hyx⟩
          have hxy : y⁻¹ * x ∈ A := QuotientGroup.eq.mp hyx
          have : x = y * (y⁻¹ * x) := by group
          rw [this]
          exact P.mul_mem hyP (hAleP hxy)
        · intro hxP; exact ⟨x, hxP, rfl⟩
      exact hPnot (hcomap ▸ (inferInstance : ((Pbar : Subgroup (X ⧸ A)).comap π).Normal))
    · 

      rw [hrq] at hAexp
      have hAq : IsPGroup q A := by
        rw [isPGroup_iff_pow_pow_eq_one]
        exact fun a => ⟨1, by simpa using hAexp a⟩
      have hAleQ : A ≤ (Q : Subgroup X) :=
        (le_largestNormalPGroup hq hAnorm hAq).trans (largestNormalPGroup_le_sylow Q)
      have hA_cyc : IsCyclic A := by
        let ι : A →* Q := Subgroup.inclusion hAleQ
        have hι : Function.Injective ι := Subgroup.inclusion_injective hAleQ
        have : IsCyclic ι.range := inferInstance
        let e : ι.range ≃* A := (MulEquiv.ofBijective ι.rangeRestrict
          ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩).symm
        exact isCyclic_of_surjective e.toMonoidHom e.surjective
      obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hA_cyc
      have ha_ne1 : a ≠ 1 := by
        intro h1
        apply hAne
        rw [eq_bot_iff]
        intro x hx
        have hmem : (⟨x, hx⟩ : A) ∈ Subgroup.zpowers (1 : A) := h1 ▸ ha.symm ▸ Subgroup.mem_top _
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        simp only [one_zpow] at hk
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val hk.symm)
      have hA_card : Nat.card A = q := by
        have hord_a : orderOf a = q := by
          rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one (hAexp a)) with h1 | hq'
          · exact absurd (orderOf_eq_one_iff.mp h1) ha_ne1
          · exact hq'
        rw [← Subgroup.card_top, ← ha, Nat.card_zpowers, hord_a]
      
      have hP_cent_A : ∀ x ∈ (P : Subgroup X), ∀ y ∈ A, x * y = y * x := by
        let ρ : P →* MulAut A := conjAction A (P : Subgroup X)
        have htriv : ρ = 1 := by
          refine MonoidHom.ext fun x => ?_
          have hord_dvd1 : orderOf (ρ x) ∣ Nat.card P := by
            have h1 : orderOf (ρ x) ∣ orderOf x := orderOf_map_dvd ρ x
            exact h1.trans (orderOf_dvd_natCard x)
          have hord_dvd2 : orderOf (ρ x) ∣ q - 1 :=
            (orderOf_dvd_natCard (ρ x)).trans (card_mulAut_dvd_prime_sub_one hq hA_card)
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
          rw [hk] at hord_dvd1
          have hcop : Nat.Coprime (p ^ k) (q - 1) :=
            ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
          have hord1 : orderOf (ρ x) = 1 :=
            Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)
          exact orderOf_eq_one_iff.mp hord1
        intro x hx y hy
        have h1 : cf_conjAutNormal A x ⟨y, hy⟩ = ⟨y, hy⟩ := by
          have := congrArg (fun f : P →* MulAut A => f ⟨x, hx⟩ ⟨y, hy⟩) htriv
          simpa [ρ, conjAction] using this
        have h2 : x * y * x⁻¹ = y := congrArg Subtype.val h1
        calc x * y = (x * y * x⁻¹) * x := by group
          _ = y * x := by rw [h2]
      
      have hinf_PA : (P : Subgroup X) ⊓ A = ⊥ :=
        inf_eq_bot_of_coprime_card (by
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
          rw [hk, hA_card]; exact ((Nat.coprime_primes hp hq).mpr hne).pow_left k)
      have hPbar_card : Nat.card ((P : Subgroup X).map π) = Nat.card P := by
        let f : P →* ((P : Subgroup X).map π) :=
          { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
        have hf_bij : Function.Bijective f := by
          constructor
          · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
            have h1 : x₁⁻¹ * x₂ ∈ A := QuotientGroup.eq.mp (congrArg Subtype.val h)
            have h2 : x₁⁻¹ * x₂ ∈ (P : Subgroup X) ⊓ A := ⟨P.mul_mem (P.inv_mem hx₁) hx₂, h1⟩
            rw [hinf_PA, Subgroup.mem_bot] at h2
            exact Subtype.ext (eq_of_inv_mul_eq_one h2)
          · rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        exact (Nat.card_congr (MulEquiv.ofBijective f hf_bij).toEquiv).symm
      have hPbar_card2 : Nat.card Pbar = Nat.card P := by
        rw [Pbar.card_eq_multiplicity, P.card_eq_multiplicity]
        have hA_card_mul : Nat.card X = Nat.card A * Nat.card (X ⧸ A) := by
          rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
        rw [hA_card_mul, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
          Finsupp.add_apply, hA_card, hq.factorization, Finsupp.single_eq_of_ne hne, zero_add]
      have hPbar_eq : ((P : Subgroup X).map π) = (Pbar : Subgroup (X ⧸ A)) :=
        Subgroup.eq_of_le_of_card_ge hPbar_le (by rw [hPbar_card, hPbar_card2])
      
      set H : Subgroup X := (Pbar : Subgroup (X ⧸ A)).comap π
      have hHnorm : H.Normal := inferInstance
      have hAleH : A ≤ H := by
        intro a ha
        change π a ∈ Pbar
        rw [show π a = 1 from (QuotientGroup.eq_one_iff a).mpr ha]
        exact Pbar.one_mem
      have hPleH : (P : Subgroup X) ≤ H := by
        intro x hx
        change π x ∈ (Pbar : Subgroup (X ⧸ A))
        rw [← hPbar_eq]
        exact ⟨x, hx, rfl⟩
      have hH_card : Nat.card H = Nat.card A * Nat.card P := by
        let f : H →* Pbar :=
          { toFun := fun x => ⟨π x.1, x.2⟩
            map_one' := Subtype.ext (map_one _)
            map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
        have hf_surj : Function.Surjective f := by
          rintro ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A y
          exact ⟨⟨x, hy⟩, rfl⟩
        have hker : Nat.card f.ker = Nat.card A := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hx)⟩
              invFun := fun ⟨x, hx⟩ => ⟨⟨x, hAleH hx⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hquot := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        have hlag := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, hker, hquot, hPbar_card2] at hlag
        exact hlag.symm
      set Ah : Subgroup H := A.subgroupOf H
      set Ph : Subgroup H := (P : Subgroup X).subgroupOf H
      have hAh_card : Nat.card Ah = Nat.card A :=
        Nat.card_congr
          { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨⟨x, hAleH hx⟩, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hPh_card : Nat.card Ph = Nat.card P :=
        Nat.card_congr
          { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨⟨x, hPleH hx⟩, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hinf_h : Ah ⊓ Ph = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, _⟩ ⟨hxA, hxP⟩
        exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hinf_PA ▸ ⟨hxP, hxA⟩)))
      have hAh_cent : Ah ≤ Subgroup.center H := by
        intro a ha
        rw [Subgroup.mem_center_iff]
        intro h
        
        have hh_mem : π h.1 ∈ (P : Subgroup X).map π := hPbar_eq.symm ▸ h.2
        rcases hh_mem with ⟨x, hxP, hxh⟩
        have hax : x⁻¹ * h.1 ∈ A := QuotientGroup.eq.mp hxh
        have hh_eq : h.1 = x * (x⁻¹ * h.1) := by group
        apply Subtype.ext
        change h.1 * a.1 = a.1 * h.1
        rw [hh_eq]
        have h1 : x * a.1 = a.1 * x := hP_cent_A x hxP a.1 ha
        have h2 : (x⁻¹ * h.1) * a.1 = a.1 * (x⁻¹ * h.1) :=
          congrArg Subtype.val (hAcomm.is_comm.comm ⟨x⁻¹ * h.1, hax⟩ ⟨a.1, ha⟩)
        calc x * (x⁻¹ * h.1) * a.1 = x * ((x⁻¹ * h.1) * a.1) := by group
          _ = x * (a.1 * (x⁻¹ * h.1)) := by rw [h2]
          _ = (x * a.1) * (x⁻¹ * h.1) := by group
          _ = (a.1 * x) * (x⁻¹ * h.1) := by rw [h1]
          _ = a.1 * (x * (x⁻¹ * h.1)) := by group
      have hPh_norm : Ph.Normal :=
        normal_of_central_complement hAh_cent hinf_h (by rw [hAh_card, hPh_card, hH_card])
      have hPh_p : IsPGroup p Ph := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
        exact IsPGroup.of_card (hPh_card.trans hk)
      obtain ⟨Psyl, hPh_le⟩ := hPh_p.exists_le_sylow
      have hPsyl_card : Nat.card Psyl = Nat.card P := by
        rw [Psyl.card_eq_multiplicity, hH_card,
          Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
          hA_card, hq.factorization, Finsupp.single_eq_of_ne hne, zero_add]
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
        rw [hk, hp.factorization_pow, Finsupp.single_eq_same]
      have hPh_eq_Psyl : Ph = (Psyl : Subgroup H) :=
        Subgroup.eq_of_le_of_card_ge hPh_le (by rw [hPh_card, hPsyl_card])
      have hmap_norm := sylow_map_normal_of_normal hp Psyl (hPh_eq_Psyl ▸ hPh_norm)
      have hmap_eq : ((Psyl : Subgroup H).map H.subtype) = (P : Subgroup X) := by
        rw [← hPh_eq_Psyl]
        ext x
        simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨y, _, hyP, rfl⟩; exact hyP
        · intro hxP; exact ⟨x, hPleH hxP, hxP, rfl⟩
      exact hPnot (hmap_eq ▸ hmap_norm)

end CentralizerAndGL

section ResidualHelpers

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma r6_card_mul_card_quotient {X : Type*} [Group X] [Finite X] (N : Subgroup X) [N.Normal] :
    Nat.card N * Nat.card (X ⧸ N) = Nat.card X := by
  rw [← Subgroup.index_eq_card]
  exact Subgroup.card_mul_index N

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma r6_quotient_lift_ker_injective {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Function.Injective (QuotientGroup.lift f.ker f (fun _ h => h)) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg : g ∈ f.ker := hq
  exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma r6_commutator_le_ker_of_comm {G Q : Type*} [Group G] [Group Q] [hQ : IsMulCommutative Q]
    (f : G →* Q) : commutator G ≤ f.ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  show f (a * b * a⁻¹ * b⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hQ.is_comm.comm (f a) (f b)]
  group

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma largestNormalPGroup_map_normal_of_normal {X : Type*} [Group X] [Finite X] {p : ℕ}
    (hp : p.Prime) {W : Subgroup X} [hW : W.Normal] :
    ((largestNormalPGroup p W).map W.subtype).Normal := by
  constructor
  intro x hx g
  rcases hx with ⟨⟨w, hw⟩, hwO, rfl⟩
  have hgw : g * w * g⁻¹ ∈ W := hW.conj_mem w hw g
  let φ : MulAut W := cf_conjAutNormal W g
  have hmap_norm : ((largestNormalPGroup p W).map φ.toMonoidHom).Normal :=
    Subgroup.Normal.map (largestNormalPGroup_normal (X := W) (p := p)) φ.toMonoidHom φ.surjective
  have hmap_p : IsPGroup p ((largestNormalPGroup p W).map φ.toMonoidHom) :=
    (largestNormalPGroup_isPGroup hp).map φ.toMonoidHom
  have hle : (largestNormalPGroup p W).map φ.toMonoidHom ≤ largestNormalPGroup p W :=
    le_largestNormalPGroup hp hmap_norm hmap_p
  exact ⟨⟨g * w * g⁻¹, hgw⟩, hle ⟨⟨w, hw⟩, hwO, rfl⟩, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def r6_prodMulEquivOfCentralComplement {X : Type*} [Group X] [Finite X]
    (A B : Subgroup X) [hA : A.Normal] (hcomp : IsComplement' A B)
    (hcomm : ∀ b : B, ∀ a : A, b.1 * a.1 = a.1 * b.1) : X ≃* A × B := by
  have hinf : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxA, hxB⟩
    have heq : (⟨x, hxA⟩ : A).1 * (1 : B).1 = (1 : A).1 * (⟨x, hxB⟩ : B).1 := by simp
    have hpair : ((⟨x, hxA⟩ : A), (1 : B)) = ((1 : A), (⟨x, hxB⟩ : B)) := hcomp.1 heq
    exact Subgroup.mem_bot.mpr (congrArg (fun p : A × B => p.1.1) hpair)
  have hBnorm : B.Normal := by
    constructor
    intro b hb g
    obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, rfl⟩ := hcomp.2 g
    dsimp only
    have hc : (t * b * t⁻¹) * a = a * (t * b * t⁻¹) :=
      hcomm ⟨t * b * t⁻¹, B.mul_mem (B.mul_mem ht hb) (B.inv_mem ht)⟩ ⟨a, ha⟩
    have hconj : (a * t) * b * (a * t)⁻¹ = t * b * t⁻¹ := by
      calc (a * t) * b * (a * t)⁻¹ = a * (t * b * t⁻¹) * a⁻¹ := by group
        _ = (t * b * t⁻¹) * a * a⁻¹ := by rw [← hc]
        _ = t * b * t⁻¹ := by group
    rw [hconj]
    exact B.mul_mem (B.mul_mem ht hb) (B.inv_mem ht)
  have hsup : A ⊔ B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩ := hcomp.2 x
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  exact (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hsup.symm)).trans
    (supEquivProdOfNormalDisjoint A B hinf)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def fixedByAut_equiv_inf_centralizer {X : Type*} [Group X]
    (P H : Subgroup X) [P.Normal]
    (q₀ : H ⧸ (conjAction P H).ker) (hq₀ : Subgroup.zpowers q₀ = ⊤) :
    ((P ⊓ Subgroup.centralizer (H : Set X) : Subgroup X)) ≃*
      fixedByAut (QuotientGroup.lift (conjAction P H).ker (conjAction P H) (fun _ h => h) q₀) := by
  let ψ := conjAction P H
  let K := ψ.ker
  let ψ' : (H ⧸ K) →* MulAut P := QuotientGroup.lift K ψ (fun _ h => h)
  let φ : MulAut P := ψ' q₀
  exact
    { toFun := fun ⟨z, hzP, hzC⟩ => ⟨⟨z, hzP⟩, by
        change ψ' q₀ ⟨z, hzP⟩ = ⟨z, hzP⟩
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q₀
        ext
        change h.1 * z * h.1⁻¹ = z
        have h1 := Subgroup.mem_centralizer_iff.mp hzC h.1 h.2
        rw [h1]; group⟩
      invFun := fun ⟨⟨z, hzP⟩, hzfix⟩ => ⟨z, hzP, by
        show z ∈ Subgroup.centralizer (H : Set X)
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        have hmem : (QuotientGroup.mk ⟨h, hh⟩ : H ⧸ K) ∈ Subgroup.zpowers q₀ :=
          hq₀.symm ▸ Subgroup.mem_top _
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hφ_zpow : (φ ^ m) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
          have hzfix' : φ ⟨z, hzP⟩ = ⟨z, hzP⟩ := hzfix
          have hinv : φ⁻¹ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
            have h1 := congrArg (fun w => φ⁻¹ w) hzfix'
            simpa using h1.symm
          have hnat : ∀ (ψ₀ : MulAut P), ψ₀ ⟨z, hzP⟩ = ⟨z, hzP⟩ →
              ∀ k : ℕ, (ψ₀ ^ k) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
            intro ψ₀ hfix0 k
            induction k with
            | zero => rfl
            | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hfix0]
          cases m with
          | ofNat k => exact hnat φ hzfix' k
          | negSucc k =>
            rw [zpow_negSucc, ← inv_pow]
            exact hnat φ⁻¹ hinv (k + 1)
        have hψh : ψ ⟨h, hh⟩ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
          change ψ' (QuotientGroup.mk ⟨h, hh⟩) ⟨z, hzP⟩ = ⟨z, hzP⟩
          rw [← hm, map_zpow]
          exact hφ_zpow
        have h1 := congrArg Subtype.val hψh
        change h * z * h⁻¹ = z at h1
        calc h * z = (h * z * h⁻¹) * h := by group
          _ = z * h := by rw [h1]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma aut_order_prime_props {P H : Type*} [Group P] [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) (ψ : H →* MulAut P)
    (hQ : Nat.card (H ⧸ ψ.ker) = p) :
    ∃ q₀ : H ⧸ ψ.ker, Subgroup.zpowers q₀ = ⊤ ∧
      let φ := QuotientGroup.lift ψ.ker ψ (fun _ h => h) q₀
      φ ^ p = 1 ∧ φ ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hQcyc : IsCyclic (H ⧸ ψ.ker) := isCyclic_of_prime_card hQ
  obtain ⟨q₀, hq₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQcyc
  refine ⟨q₀, hq₀, ?_, ?_⟩
  · let ψ' := QuotientGroup.lift ψ.ker ψ (fun _ h => h)
    show ψ' q₀ ^ p = 1
    rw [← map_pow]
    have : Fintype (H ⧸ ψ.ker) := Fintype.ofFinite _
    have hqp : q₀ ^ p = 1 := by rw [← hQ, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [hqp, map_one]
  · intro h1
    have hq1 : q₀ = 1 := r6_quotient_lift_ker_injective ψ (h1.trans (map_one _).symm)
    rw [hq1, Subgroup.zpowers_one_eq_bot] at hq₀
    have hcard1 : Nat.card (H ⧸ ψ.ker) = 1 := by rw [← Subgroup.card_top, ← hq₀, Subgroup.card_bot]
    exact hp.ne_one (hQ.symm.trans hcard1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma le_of_normal_sylow {X : Type*} [Group X] [Finite X] {p : ℕ} (hp : p.Prime)
    (P : Sylow p X) (hP : (P : Subgroup X).Normal) {K : Subgroup X} (hKp : IsPGroup p K) :
    K ≤ (P : Subgroup X) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hKQ⟩ := hKp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P Q
  intro x hx
  have hxQ : x ∈ ((g • P : Sylow p X) : Subgroup X) := hg ▸ hKQ hx
  rw [Sylow.smul_def] at hxQ
  rcases hxQ with ⟨y, hy, rfl⟩
  exact hP.conj_mem y hy g

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_comap_mk' {X : Type*} [Group X] [Finite X] (N : Subgroup X) [N.Normal]
    (K : Subgroup (X ⧸ N)) :
    Nat.card (K.comap (QuotientGroup.mk' N)) = Nat.card N * Nat.card K := by
  set M := K.comap (QuotientGroup.mk' N)
  have hNle : N ≤ M := fun x hx => by
    change QuotientGroup.mk' N x ∈ K
    rw [show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K.one_mem
  let f : M →* K :=
    { toFun := fun x => ⟨QuotientGroup.mk' N x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hker : Nat.card f.ker = Nat.card N :=
    Nat.card_congr
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, (QuotientGroup.eq_one_iff x).mp (congrArg Subtype.val hx)⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hNle hx⟩, Subtype.ext ((QuotientGroup.eq_one_iff x).mpr hx)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hquot : Nat.card (M ⧸ f.ker) = Nat.card K :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
  have hlag := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_eq_card, hker, hquot] at hlag
  exact hlag.symm

end ResidualHelpers

section Order264627

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem exclude_order_264627 (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hcard : Nat.card G = 264627) (hk : classNum G = 2483) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hord264627 : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = 3 ∨ q = 11 := by
    intro q hq hqd
    rw [hcard, show (264627 : ℕ) = 3 ^ 7 * 11 ^ 2 by norm_num] at hqd
    rcases hq.dvd_mul.mp hqd with h3 | h11
    · left; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)
    · right; exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h11)
  have hfac3 : (264627 : ℕ).factorization 3 = 7 := by
    rw [show (264627 : ℕ) = 3 ^ 7 * 11 ^ 2 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
      (by decide : Nat.Prime 11).factorization_pow, Finsupp.single_eq_of_ne (by decide), add_zero]
  have hfac11 : (264627 : ℕ).factorization 11 = 2 := by
    rw [show (264627 : ℕ) = 3 ^ 7 * 11 ^ 2 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_of_ne (by decide),
      (by decide : Nat.Prime 11).factorization_pow, Finsupp.single_eq_same, zero_add]
  obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 11 G))
  obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have hS_card : Nat.card S = 11 ^ 2 := by rw [S.card_eq_multiplicity, hcard, hfac11]
  have hS121 : Nat.card S = 121 := by rw [hS_card]; norm_num
  have hT_card : Nat.card T = 3 ^ 7 := by rw [T.card_eq_multiplicity, hcard, hfac3]
  have hT2187 : Nat.card T = 2187 := by rw [hT_card]; norm_num
  have hS_comm : IsMulCommutative S :=
    isMulCommutative_of_card_eq_prime_sq (by decide : Nat.Prime 11) hS_card
  have hkS : classNum S = 121 := by
    rw [classNum_eq_card_of_comm (fun a b => hS_comm.is_comm.comm a b), hS121]
  have hcop_ST : Nat.Coprime (Nat.card (S : Subgroup G)) (Nat.card (T : Subgroup G)) := by
    rw [hS121, hT2187]; decide
  have hcop_Gk : Nat.Coprime (Nat.card G) (classNum G) := by rw [hcard, hk]; decide
  by_cases hSnorm : (S : Subgroup G).Normal
  · 
    have : (S : Subgroup G).Normal := hSnorm
    have hcomp : IsComplement' (S : Subgroup G) (T : Subgroup G) :=
      isComplement'_of_coprime_card_mul (S : Subgroup G) (T : Subgroup G) hcop_ST
        (by rw [hS121, hT2187, hcard])
    let ψ := conjAction (S : Subgroup G) (T : Subgroup G)
    let K := ψ.ker
    by_cases hKtop : K = ⊤
    · 
      have hcomm : ∀ t : (T : Subgroup G), ∀ s : (S : Subgroup G), t.1 * s.1 = s.1 * t.1 := by
        intro t s
        have htK : ψ t = 1 := by change t ∈ K; rw [hKtop]; exact Subgroup.mem_top t
        have h1 : t.1 * s.1 * t.1⁻¹ = s.1 := congrArg (fun f : MulAut S => (f s).1) htK
        calc t.1 * s.1 = (t.1 * s.1 * t.1⁻¹) * t.1 := by group
          _ = s.1 * t.1 := by rw [h1]
      have hprod := classNum_congr (r6_prodMulEquivOfCentralComplement (S : Subgroup G) (T : Subgroup G) hcomp hcomm)
      rw [classNum_prod, hk, hkS] at hprod
      omega
    · 
      let ψ' : (T ⧸ K) →* MulAut S := QuotientGroup.lift K ψ (fun _ h => h)
      have hψ'_inj : Function.Injective ψ' := r6_quotient_lift_ker_injective ψ
      have hQ_dvd : Nat.card (T ⧸ K) ∣ 2187 := hT2187 ▸ Subgroup.card_quotient_dvd_card K
      have hQ_gt1 : 1 < Nat.card (T ⧸ K) := by
        rw [← Subgroup.index_eq_card]; exact Subgroup.one_lt_index_of_ne_top hKtop
      have hQ_pg : IsPGroup 3 (T ⧸ K) := by
        have hdvd37 : Nat.card (T ⧸ K) ∣ 3 ^ 7 := by simpa using hQ_dvd
        exact IsPGroup.of_card_dvd_pow hdvd37
      obtain ⟨_, _, _, _, hQ_dvd_prod⟩ :=
        card_dvd_prod_prime_pow_sub_one_of_faithful_isPGroup
          (by decide : Nat.Prime 11) (by decide : Nat.Prime 3) (by decide : 3 ≠ 11)
          hS_card hQ_pg ψ' hψ'_inj
      have hprod_val : ∏ i ∈ Finset.Icc 1 2, (11 ^ i - 1) = 1200 := by decide
      rw [hprod_val] at hQ_dvd_prod
      have hQ_dvd3 : Nat.card (T ⧸ K) ∣ 3 := by
        have hg : Nat.gcd 2187 1200 = 3 := by decide
        have h1 := Nat.dvd_gcd hQ_dvd hQ_dvd_prod
        rwa [hg] at h1
      have hQ_card : Nat.card (T ⧸ K) = 3 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hQ_dvd3 with h1 | h3
        · omega
        · exact h3
      have hK_idx : K.index = 3 := by rwa [Subgroup.index_eq_card]
      have hK_card : Nat.card K = 729 := by
        have h := r6_card_mul_card_quotient K; rw [hQ_card, hT2187] at h; omega
      
      obtain ⟨q₀, hq₀, hφ3, hφ_ne⟩ := aut_order_prime_props (by decide : Nat.Prime 3) ψ hQ_card
      let φ := QuotientGroup.lift K ψ (fun _ h => h) q₀
      have hfix_dvd : Nat.card (fixedByAut φ) ∣ 11 ^ 2 := hS_card ▸ card_fixedByAut_dvd φ
      have hfix_lt : Nat.card (fixedByAut φ) < 121 := hS121 ▸ card_fixedByAut_lt_of_ne_one φ hφ_ne
      have hfix_mod : Nat.card (fixedByAut φ) ≡ 121 [MOD 3] :=
        hS121 ▸ card_fixedByAut_modEq (by decide : Nat.Prime 3) φ hφ3
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hfix_dvd
      have hj0 : j = 0 := by
        have hmod' : 11 ^ j % 3 = 121 % 3 := by rw [← hj_eq]; exact hfix_mod
        interval_cases j <;> simp_all
      have hfix_card : Nat.card (fixedByAut φ) = 1 := by rw [hj_eq, hj0, pow_zero]
      have hfix_sub : Subsingleton (fixedByAut φ) := (Nat.card_eq_one_iff_unique.mp hfix_card).1
      have hfix_class : classNum (fixedByAut φ) = 1 := by
        rw [classNum_eq_card_of_comm (fun a b => Subsingleton.elim _ _), hfix_card]
      have hf1 : classNum ((S : Subgroup G) ⊓ Subgroup.centralizer ((T : Subgroup G) : Set G) : Subgroup G) = 1 := by
        rw [classNum_congr (fixedByAut_equiv_inf_centralizer (S : Subgroup G) (T : Subgroup G) q₀ hq₀),
          hfix_class]
      
      obtain ⟨_, _, h6, _⟩ :=
        coprime_semidirect_prime_image (S : Subgroup G) (T : Subgroup G) hcomp hcop_ST
          (by decide : Nat.Prime 3) hK_idx
      rw [hf1, hk, hkS] at h6
      change 3 * 2483 = 3 * 1 * classNum (T : Subgroup G) + (121 - 1) * classNum K at h6
      
      obtain ⟨f4, _, h4_eq, _, hf4_le, _, _, _⟩ :=
        prime_index_classNum K (by decide : Nat.Prime 3) hQ_card
      
      have h16 : 16 ∣ 729 - classNum K := by
        rw [← hK_card]
        exact sixteen_dvd_card_sub_classNum (by rw [hK_card]; decide)
      omega
  · 
    
    have hO11_bot : largestNormalPGroup 11 G = ⊥ := by
      set O := largestNormalPGroup 11 G
      have hO_le_S : O ≤ (S : Subgroup G) := largestNormalPGroup_le_sylow S
      have hO_dvd : Nat.card O ∣ 11 ^ 2 := hS_card ▸ Subgroup.card_dvd_of_le hO_le_S
      obtain ⟨e, he_le, he_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hO_dvd
      interval_cases e
      · exact Subgroup.card_eq_one.mp (by simpa using he_eq)
      · 
        exfalso
        have hO11 : Nat.card O = 11 := by simpa using he_eq
        have hO_cent : O ≤ Subgroup.center G := by
          let ρ : (⊤ : Subgroup G) →* MulAut O := conjAction O ⊤
          have htriv : ρ = 1 := by
            refine MonoidHom.ext fun g => ?_
            have hd1 : orderOf (ρ g) ∣ 264627 := by
              have h1 := (orderOf_map_dvd ρ g).trans (orderOf_dvd_natCard g)
              rwa [Subgroup.card_top, hcard] at h1
            have hd2 : orderOf (ρ g) ∣ 10 :=
              (orderOf_dvd_natCard (ρ g)).trans (card_mulAut_dvd_prime_sub_one (by decide) hO11)
            have hcop : Nat.Coprime 264627 10 := by decide
            exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
          intro x hx
          rw [Subgroup.mem_center_iff]
          intro g
          have h1 : cf_conjAutNormal O g ⟨x, hx⟩ = ⟨x, hx⟩ := by
            have := congrArg (fun f : (⊤ : Subgroup G) →* MulAut O => f ⟨g, Subgroup.mem_top g⟩ ⟨x, hx⟩) htriv
            simpa [ρ, conjAction] using this
          have h2 : g * x * g⁻¹ = x := congrArg Subtype.val h1
          calc g * x = (g * x * g⁻¹) * g := by group
            _ = x * g := by rw [h2]
        
        let π := QuotientGroup.mk' O
        have hQ_card : Nat.card (G ⧸ O) = 24057 := by
          have h := r6_card_mul_card_quotient O; rw [hO11, hcard] at h; omega
        have hQ_fac3 : (24057 : ℕ).factorization 3 = 7 := by
          rw [show (24057 : ℕ) = 3 ^ 7 * 11 by norm_num,
            Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
            (by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 11)]
        obtain ⟨Tbar⟩ := (inferInstance : Nonempty (Sylow 3 (G ⧸ O)))
        have hTbar_card : Nat.card Tbar = 2187 := by
          rw [Tbar.card_eq_multiplicity, hQ_card, hQ_fac3]; norm_num
        have hTbar_idx : (Tbar : Subgroup (G ⧸ O)).index = 11 := by
          have h := (Tbar : Subgroup (G ⧸ O)).card_mul_index
          rw [hTbar_card, hQ_card] at h; omega
        have hTbar_norm : (Tbar : Subgroup (G ⧸ O)).Normal :=
          sylow_normal_of_unique_modEq_one (by decide) Tbar fun d hd hmod => by
            rw [hTbar_idx] at hd
            rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd with rfl | rfl
            · rfl
            · exfalso; exact absurd hmod (by decide)
        
        set H : Subgroup G := (Tbar : Subgroup (G ⧸ O)).comap π
        have hHnorm : H.Normal := inferInstance
        have hOleH : O ≤ H := fun x hx => by
          change π x ∈ (Tbar : Subgroup (G ⧸ O))
          rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]; exact Tbar.one_mem
        have hTleH : (T : Subgroup G) ≤ H := by
          have hTmap_le : (T : Subgroup G).map π ≤ (Tbar : Subgroup (G ⧸ O)) :=
            le_of_normal_sylow (by decide) Tbar hTbar_norm (T.isPGroup.map π)
          intro t ht; exact hTmap_le ⟨t, ht, rfl⟩
        have hH_card : Nat.card H = 24057 := by
          rw [card_comap_mk' O (Tbar : Subgroup (G ⧸ O)), hO11, hTbar_card]
        set Oh : Subgroup H := O.subgroupOf H
        set Th : Subgroup H := (T : Subgroup G).subgroupOf H
        have hOh_card : Nat.card Oh = 11 :=
          (Nat.card_congr
            { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨⟨x, hOleH hx⟩, hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).trans hO11
        have hTh_card : Nat.card Th = 2187 :=
          (Nat.card_congr
            { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨⟨x, hTleH hx⟩, hx⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }).trans hT2187
        have hOh_cent : Oh ≤ Subgroup.center H := by
          intro a ha
          rw [Subgroup.mem_center_iff]
          intro h
          apply Subtype.ext
          exact Subgroup.mem_center_iff.mp (hO_cent ha) h.1
        have hinf_OT : O ⊓ (T : Subgroup G) = ⊥ :=
          inf_eq_bot_of_coprime_card (by rw [hO11, hT2187]; decide)
        have hinf_h : Oh ⊓ Th = ⊥ := by
          rw [eq_bot_iff]
          rintro ⟨x, _⟩ ⟨hxO, hxT⟩
          exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hinf_OT ▸ ⟨hxO, hxT⟩)))
        have hTh_norm : Th.Normal :=
          normal_of_central_complement hOh_cent hinf_h (by rw [hOh_card, hTh_card, hH_card])
        have hTh_p : IsPGroup 3 Th := IsPGroup.of_card (show Nat.card Th = 3 ^ 7 by rw [hTh_card]; norm_num)
        obtain ⟨Tsyl, hTh_le⟩ := hTh_p.exists_le_sylow
        have hTsyl_card : Nat.card Tsyl = 2187 := by
          rw [Tsyl.card_eq_multiplicity, hH_card, hQ_fac3]; norm_num
        have hTh_eq : Th = (Tsyl : Subgroup H) :=
          Subgroup.eq_of_le_of_card_ge hTh_le (by rw [hTh_card, hTsyl_card])
        have hTmap_norm := sylow_map_normal_of_normal (by decide) Tsyl (hTh_eq ▸ hTh_norm)
        have hTmap_eq : ((Tsyl : Subgroup H).map H.subtype) = (T : Subgroup G) := by
          rw [← hTh_eq]
          ext x
          simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
          constructor
          · rintro ⟨y, _, hyT, rfl⟩; exact hyT
          · intro hxT; exact ⟨x, hTleH hxT, hxT, rfl⟩
        have hTnorm : (T : Subgroup G).Normal := hTmap_eq ▸ hTmap_norm
        have hQT_card : Nat.card (G ⧸ (T : Subgroup G)) = 11 ^ 2 := by
          have h := r6_card_mul_card_quotient (T : Subgroup G)
          rw [hT2187, hcard] at h; omega
        have hQT_comm : IsMulCommutative (G ⧸ (T : Subgroup G)) :=
          isMulCommutative_of_card_eq_prime_sq (by decide : Nat.Prime 11) hQT_card
        have hcomm_le_T : commutator G ≤ (T : Subgroup G) := by
          have h1 := r6_commutator_le_ker_of_comm (QuotientGroup.mk' (T : Subgroup G))
          rwa [QuotientGroup.ker_mk'] at h1
        have hdisj : O ⊓ commutator G = ⊥ := by
          rw [eq_bot_iff]
          intro y ⟨hyO, hyC⟩
          exact hinf_OT ▸ ⟨hyO, hcomm_le_T hyC⟩
        have hObot : O = ⊥ :=
          eq_bot_of_central_disjoint_commutator_of_coprime O hO_cent hdisj hcop_Gk
        rw [hObot, Subgroup.card_bot] at hO11
        omega
      · 
        exfalso
        have hOeqS : O = (S : Subgroup G) :=
          Subgroup.eq_of_le_of_card_ge hO_le_S (by rw [he_eq, hS_card])
        exact hSnorm (hOeqS ▸ largestNormalPGroup_normal)
    
    have hact_inj : Function.Injective (conjAction (largestNormalPGroup 3 G) (S : Subgroup G)) :=
      conjAction_injective_of_O_q_eq_bot (by decide) (by decide) (by decide) hord264627 hO11_bot
        (S : Subgroup G) S.isPGroup
    have hO3_le_T : largestNormalPGroup 3 G ≤ (T : Subgroup G) := largestNormalPGroup_le_sylow T
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
      (hT_card ▸ Subgroup.card_dvd_of_le hO3_le_T)
    obtain ⟨j, hj_le, emb', hemb'⟩ :=
      exists_injective_hom_GL_of_faithful_isPGroup (by decide : Nat.Prime 3) (by decide : Nat.Prime 11)
        (by decide : 11 ≠ 3) hm_eq S.isPGroup (conjAction (largestNormalPGroup 3 G) (S : Subgroup G)) hact_inj
    have hj7 : j ≤ 7 := hj_le.trans hm_le
    let emb : S →* Matrix.GeneralLinearGroup (Fin 7) (ZMod 3) := (glBlockEmbed hj7).comp emb'
    have hemb : Function.Injective emb := (glBlockEmbed_injective hj7).comp hemb'
    have hS_cyc : IsCyclic S := isCyclic_of_card_121_of_inj_GL7_ZMod3 hS121 emb hemb
    
    have hTnorm : (T : Subgroup G).Normal :=
      sylow_normal_of_cyclic_other_sylow (by decide : Nat.Prime 3) (by decide : Nat.Prime 11)
        (by decide : 3 ≠ 11) (by decide : ¬ 3 ∣ 11 - 1) hord264627 S T
    
    have hcomp : IsComplement' (T : Subgroup G) (S : Subgroup G) :=
      isComplement'_of_coprime_card_mul (T : Subgroup G) (S : Subgroup G) hcop_ST.symm
        (by rw [hT2187, hS121, hcard])
    let ψ := conjAction (T : Subgroup G) (S : Subgroup G)
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      let K' : Subgroup G := ψ.ker.map (S : Subgroup G).subtype
      have hK'_le_S : K' ≤ (S : Subgroup G) := by rintro _ ⟨y, _, rfl⟩; exact y.2
      have hinf_TS : (T : Subgroup G) ⊓ (S : Subgroup G) = ⊥ :=
        inf_eq_bot_of_coprime_card hcop_ST.symm
      have hK'_cent : K' ≤ Subgroup.center G := by
        intro k hk
        rcases hk with ⟨⟨k, hkS⟩, hkker, rfl⟩
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨⟨⟨t, ht⟩, ⟨s, hs⟩⟩, rfl⟩ := hcomp.2 g
        dsimp only
        have hkt : k * t = t * k := by
          have h1 : cf_conjAutNormal (T : Subgroup G) k ⟨t, ht⟩ = ⟨t, ht⟩ := by
            have := congrArg (fun f : MulAut T => f ⟨t, ht⟩) hkker
            simpa [ψ, conjAction] using this
          have h2 : k * t * k⁻¹ = t := congrArg Subtype.val h1
          calc k * t = (k * t * k⁻¹) * k := by group
            _ = t * k := by rw [h2]
        have hks : s * k = k * s :=
          congrArg Subtype.val (hS_comm.is_comm.comm ⟨s, hs⟩ ⟨k, hkS⟩)
        calc t * s * k = t * (s * k) := by group
          _ = t * (k * s) := by rw [hks]
          _ = (t * k) * s := by group
          _ = (k * t) * s := by rw [hkt]
          _ = k * (t * s) := by group
      have hQT_card : Nat.card (G ⧸ (T : Subgroup G)) = 11 ^ 2 := by
        have h := r6_card_mul_card_quotient (T : Subgroup G)
        rw [hT2187, hcard] at h; omega
      have hQT_comm : IsMulCommutative (G ⧸ (T : Subgroup G)) :=
        isMulCommutative_of_card_eq_prime_sq (by decide : Nat.Prime 11) hQT_card
      have hcomm_le_T : commutator G ≤ (T : Subgroup G) := by
        have h1 := r6_commutator_le_ker_of_comm (QuotientGroup.mk' (T : Subgroup G))
        rwa [QuotientGroup.ker_mk'] at h1
      have hdisj : K' ⊓ commutator G = ⊥ := by
        rw [eq_bot_iff]
        intro y ⟨hyK, hyC⟩
        exact hinf_TS ▸ ⟨hcomm_le_T hyC, hK'_le_S hyK⟩
      have hK'_bot : K' = ⊥ :=
        eq_bot_of_central_disjoint_commutator_of_coprime K' hK'_cent hdisj hcop_Gk
      have hx1 : x.1 = 1 := Subgroup.mem_bot.mp (hK'_bot ▸ ⟨x, hx, rfl⟩)
      exact Subgroup.mem_bot.mpr (Subtype.ext hx1)
    
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hS_cyc
    have hord_g : orderOf g = 121 := by
      rw [← Nat.card_zpowers, hg, Subgroup.card_top, hS121]
    let s₁₁ : S := g ^ 11
    have hord_s11 : orderOf s₁₁ = 11 := by
      rw [show s₁₁ = g ^ 11 from rfl, orderOf_pow, hord_g]; decide
    let φ : MulAut T := ψ s₁₁
    have hφ11 : φ ^ 11 = 1 := by
      have hs11_pow : s₁₁ ^ 11 = 1 := by
        have h1 := pow_orderOf_eq_one s₁₁
        rwa [hord_s11] at h1
      rw [← map_pow, hs11_pow, map_one]
    have hφ_ne : φ ≠ 1 := by
      intro h1
      have hs1 : s₁₁ = 1 := hψ_inj (h1.trans (map_one ψ).symm)
      rw [hs1, orderOf_one] at hord_s11; omega
    have hfix_dvd : Nat.card (fixedByAut φ) ∣ 3 ^ 7 := hT_card ▸ card_fixedByAut_dvd φ
    have hfix_lt : Nat.card (fixedByAut φ) < 2187 := hT2187 ▸ card_fixedByAut_lt_of_ne_one φ hφ_ne
    have hfix_mod : Nat.card (fixedByAut φ) ≡ 2187 [MOD 11] :=
      hT2187 ▸ card_fixedByAut_modEq (by decide : Nat.Prime 11) φ hφ11
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hfix_dvd
    have hj2 : j = 2 := by
      have hmod' : 3 ^ j % 11 = 2187 % 11 := by rw [← hj_eq]; exact hfix_mod
      interval_cases j <;> simp_all
    have hfix_card : Nat.card (fixedByAut φ) = 9 := by rw [hj_eq, hj2]; norm_num
    
    have hs11_mem : ∀ x : S, x ≠ 1 → s₁₁ ∈ Subgroup.zpowers x := by
      intro x hx
      have hmem : x ∈ Subgroup.zpowers g := hg.symm ▸ Subgroup.mem_top x
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
      by_cases h11 : (11 : ℤ) ∣ k
      · obtain ⟨m, rfl⟩ := h11
        have hm_ndvd : ¬ (11 : ℤ) ∣ m := by
          intro ⟨r, hr⟩
          apply hx
          rw [hr, show (11 : ℤ) * (11 * r) = ((121 : ℕ) : ℤ) * r by ring, zpow_mul,
            zpow_natCast, ← hord_g, pow_orderOf_eq_one, one_zpow]
        have hcop : Nat.Coprime m.natAbs 11 :=
          ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
            (fun h => hm_ndvd (Int.ofNat_dvd_left.mpr h))).symm
        have hg11 : g ^ ((11 : ℕ) : ℤ) = s₁₁ := zpow_natCast g 11
        have hord_x : orderOf (g ^ ((11 : ℤ) * m)) = 11 := by
          rw [zpow_mul, show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, hg11, orderOf_zpow, hord_s11,
            hcop.symm.gcd_eq_one, Nat.div_one]
        have hle : Subgroup.zpowers (g ^ ((11 : ℤ) * m)) ≤ Subgroup.zpowers s₁₁ := by
          rw [Subgroup.zpowers_le]
          exact Subgroup.mem_zpowers_iff.mpr ⟨m, by
            rw [zpow_mul, show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl, hg11]⟩
        have heq : Subgroup.zpowers (g ^ ((11 : ℤ) * m)) = Subgroup.zpowers s₁₁ :=
          Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_x, hord_s11])
        rw [heq]; exact Subgroup.mem_zpowers s₁₁
      · have hcop : Nat.Coprime k.natAbs 121 := by
          have h11' : ¬ 11 ∣ k.natAbs := fun h => h11 (Int.ofNat_dvd_left.mpr h)
          exact show Nat.Coprime k.natAbs (11 ^ 2) from
            (((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h11').pow_left 2).symm
        have hord_x : orderOf (g ^ k) = 121 := by
          rw [orderOf_zpow, hord_g, hcop.symm.gcd_eq_one, Nat.div_one]
        have htop : Subgroup.zpowers (g ^ k) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_x, hS121])
        rw [htop]; exact Subgroup.mem_top s₁₁
    
    have hcent_le9 : ∀ u v : S, (u, v) ≠ (1, 1) →
        classNum (centralizerIn (T : Subgroup G) u.1 v.1) ≤ 9 := by
      intro u v huv
      have hor : u ≠ 1 ∨ v ≠ 1 := by
        by_contra hall; push Not at hall; exact huv (Prod.ext hall.1 hall.2)
      have hle_fix : ∀ x ∈ centralizerIn (T : Subgroup G) u.1 v.1,
          ∃ hxT : x ∈ (T : Subgroup G), (⟨x, hxT⟩ : T) ∈ fixedByAut φ := by
        intro x hx
        have hxT : x ∈ (T : Subgroup G) := hx.1
        refine ⟨hxT, ?_⟩
        have hcomm_one : ∀ w : S, w ≠ 1 → w.1 * x = x * w.1 →
            s₁₁.1 * x * s₁₁.1⁻¹ = x := by
          intro w hw hwx
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hs11_mem w hw)
          have hwx' : (w.1 : G) * x = x * w.1 := hwx
          have hw_inv : w.1⁻¹ * x = x * w.1⁻¹ := by
            calc w.1⁻¹ * x = w.1⁻¹ * (x * w.1) * w.1⁻¹ := by group
              _ = w.1⁻¹ * (w.1 * x) * w.1⁻¹ := by rw [← hwx']
              _ = x * w.1⁻¹ := by group
          have hpow : ∀ (a : G), a * x = x * a → ∀ n : ℕ, a ^ n * x = x * a ^ n := by
            intro a ha n
            induction n with
            | zero => simp
            | succ n ih =>
              calc a ^ (n + 1) * x = a * (a ^ n * x) := by rw [pow_succ', mul_assoc]
                _ = a * (x * a ^ n) := by rw [ih]
                _ = (a * x) * a ^ n := by rw [← mul_assoc]
                _ = (x * a) * a ^ n := by rw [ha]
                _ = x * a ^ (n + 1) := by rw [mul_assoc, ← pow_succ']
          have hzpow : w.1 ^ m * x = x * w.1 ^ m := by
            cases m with
            | ofNat n => simpa using hpow w.1 hwx' n
            | negSucc n =>
              rw [zpow_negSucc, ← inv_pow]
              exact hpow w.1⁻¹ hw_inv (n + 1)
          have hs_eq : s₁₁.1 = w.1 ^ m := by
            have := congrArg Subtype.val hm
            simpa using this.symm
          rw [hs_eq]
          calc w.1 ^ m * x * (w.1 ^ m)⁻¹ = (x * w.1 ^ m) * (w.1 ^ m)⁻¹ := by rw [hzpow]
            _ = x := by group
        ext
        change s₁₁.1 * x * s₁₁.1⁻¹ = x
        rcases hor with hu | hv
        · exact hcomm_one u hu (Subgroup.mem_centralizer_iff.mp hx.2 u.1 (Set.mem_insert _ _))
        · exact hcomm_one v hv (Subgroup.mem_centralizer_iff.mp hx.2 v.1 (Set.mem_insert_of_mem _ rfl))
      calc classNum (centralizerIn (T : Subgroup G) u.1 v.1)
          ≤ Nat.card (centralizerIn (T : Subgroup G) u.1 v.1) := classNum_le_card _
        _ ≤ Nat.card (fixedByAut φ) := by
          refine Nat.card_le_card_of_injective
            (fun y => ⟨⟨y.1, (hle_fix y.1 y.2).1⟩, (hle_fix y.1 y.2).2⟩) ?_
          intro a b h
          exact Subtype.ext (congrArg (fun z : fixedByAut φ => z.1.1) h)
        _ = 9 := hfix_card
    
    have : Fintype S := Fintype.ofFinite S
    have h5 := coprime_semidirect_classNum (T : Subgroup G) (S : Subgroup G) hcomp hcop_ST.symm
    have hcomm_univ : commPairFinset S = Finset.univ := by
      ext p; simp [mem_commPairFinset, hS_comm.is_comm.comm]
    rw [hS121, hk, hcomm_univ] at h5
    have hT_eq : centralizerIn (T : Subgroup G) (1 : G) (1 : G) = (T : Subgroup G) := by
      ext x; simp [centralizerIn, Subgroup.mem_centralizer_iff]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1, 1) : S × S))] at h5
    dsimp only at h5
    have hfirst : classNum (centralizerIn (T : Subgroup G) (1 : S).1 (1 : S).1) ≤ 2187 := by
      show classNum (centralizerIn (T : Subgroup G) (1 : G) (1 : G)) ≤ 2187
      rw [hT_eq]
      exact hT2187 ▸ classNum_le_card T
    have hrest : ∑ p ∈ (Finset.univ : Finset (S × S)).erase (1, 1),
        classNum (centralizerIn (T : Subgroup G) p.1.1 p.2.1) ≤
        ((Finset.univ : Finset (S × S)).erase (1, 1)).card * 9 := by
      calc ∑ p ∈ (Finset.univ : Finset (S × S)).erase (1, 1),
            classNum (centralizerIn (T : Subgroup G) p.1.1 p.2.1)
          ≤ ∑ _p ∈ (Finset.univ : Finset (S × S)).erase (1, 1), 9 :=
            Finset.sum_le_sum fun p hp => hcent_le9 p.1 p.2 (Finset.ne_of_mem_erase hp)
        _ = ((Finset.univ : Finset (S × S)).erase (1, 1)).card * 9 := by
            rw [Finset.sum_const, smul_eq_mul]
    have herase_card : ((Finset.univ : Finset (S × S)).erase (1, 1)).card = 121 * 121 - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
        ← Nat.card_eq_fintype_card, hS121]
    rw [herase_card] at hrest
    omega

end Order264627


end Kourovka2052
end
