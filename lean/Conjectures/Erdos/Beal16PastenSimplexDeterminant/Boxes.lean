import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabEstimates

/- SPDX-License-Identifier: Apache-2.0
Adapted from shuxuanxu, Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness
(SlabEstimates, 19f5d0f17), based on laoshucike 8300ef3e and
Miyamoto-Renya/ABC-RESEARCH 799aa19f. Adaptations for OurGoldbachProofs
Manuscript 16: variable boxes, dyadic selection, signed heights and sharp constants. -/

namespace Pasten16
open Mahler1933RadicalAux Nat Finset BigOperators Matrix

lemma chooseFiber
    {s J M_ρ Q₀ A : ℕ}
    (bins : Fin s → ℕ) (hm : ∀ k, 1 ≤ bins k) (hJ : 1 ≤ J) (hMρ : 1 ≤ M_ρ) (hMρ_lt : M_ρ < Q₀)
    (α : Fin s → ℕ) (hα_cop : ∀ k : Fin s, Nat.Coprime (α k) Q₀)
    (e_vec : Fin s → ℤ) (_hA : 1 ≤ A) :
    let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
    let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
    let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
    ∃ (H_set : Finset ℕ) (ρ_of : ℕ → ℕ),
      H_set.Nonempty ∧
      (∀ j ∈ H_set, 1 ≤ j ∧ j ≤ J) ∧
      (∀ j ∈ H_set, 1 ≤ ρ_of j ∧ ρ_of j ≤ M_ρ) ∧
      (J : ℝ) * (M_ρ : ℝ) ≤ (Q₀ : ℝ) * ((∏ k, bins k : ℕ) : ℝ) * (H_set.card : ℝ) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set, ∀ k : Fin s,
        |((f_vec j₁ k : ℝ) - (j₁ : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
          ((f_vec j₂ k : ℝ) - (j₂ : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (bins k : ℝ)) ∧
      (∀ j₁ ∈ H_set, ∀ j₂ ∈ H_set,
        (Q₀ : ℤ) ∣ ((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
          ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ)) := by
  classical
  intro f_vec num_j den_j
  have hQ0_ge2 : 2 ≤ Q₀ := by omega
  have : NeZero Q₀ := ⟨by omega⟩
  have hnum_cop : ∀ j : ℕ, Nat.Coprime (num_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  have hden_cop : ∀ j : ℕ, Nat.Coprime (den_j j) Q₀ := fun j =>
    Nat.Coprime.prod_left fun k _ => (hα_cop k).pow_left _
  let p_rem : ℕ → Fin s → ℝ := fun j k => (f_vec j k : ℝ) - (j : ℝ) * (e_vec k : ℝ) / (A : ℝ)
  have hp_rem_bd : ∀ j k, -(1 / 2 : ℝ) ≤ p_rem j k ∧ p_rem j k ≤ 1 / 2 := by
    intro j k
    dsimp only [p_rem, f_vec]
    have h1 := Int.floor_le ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    have h2 := Int.lt_floor_add_one ((j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2)
    constructor <;> linarith
  let resMod : ℕ → ℕ → ZMod Q₀ := fun j ρ =>
    (ρ : ZMod Q₀) * (num_j j : ZMod Q₀) * ((ZMod.unitOfCoprime (den_j j) (hden_cop j))⁻¹ : Units (ZMod Q₀))
  let classFn : ℕ × ℕ → ZMod Q₀ × ((k : Fin s) → Fin (bins k)) := fun jp =>
    (resMod jp.1 jp.2, fun k => boxCoord130 (bins k) (hm k) (p_rem jp.1 k))
  let Pairs : Finset (ℕ × ℕ) := Finset.Icc 1 J ×ˢ Finset.Icc 1 M_ρ
  let Classes : Finset (ZMod Q₀ × ((k : Fin s) → Fin (bins k))) := Finset.univ
  have hClasses_ne : Classes.Nonempty := by
    refine ⟨(0, fun k => ⟨0, hm k⟩), Finset.mem_univ _⟩
  have hClasses_card : Classes.card = Q₀ * ∏ k, bins k := by
    simp only [Classes, Finset.card_univ, Fintype.card_prod, ZMod.card,
      Fintype.card_pi, Fintype.card_fin]
  have hPairs_card : Pairs.card = J * M_ρ := by
    simp [Pairs, Nat.card_Icc]
  obtain ⟨cl₀, _, hcl₀_max⟩ :=
    Classes.exists_max_image (fun cl => (Pairs.filter (fun jp => classFn jp = cl)).card) hClasses_ne
  set Fiber := Pairs.filter (fun jp => classFn jp = cl₀)
  have hsum_fibers : Pairs.card ≤ Classes.card * Fiber.card := by
    have hpart : Pairs.card = ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext jp; simp [Classes]
      · intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro jp h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ cl ∈ Classes, (Pairs.filter (fun jp => classFn jp = cl)).card
        ≤ ∑ _cl ∈ Classes, Fiber.card := Finset.sum_le_sum fun cl hcl => hcl₀_max cl hcl
      _ = Classes.card * Fiber.card := by rw [Finset.sum_const, smul_eq_mul]
  have hFiber_ne : Fiber.Nonempty := by
    have hpos : 0 < Classes.card * Fiber.card :=
      lt_of_lt_of_le (by rw [hPairs_card]; exact Nat.mul_pos hJ hMρ) hsum_fibers
    exact Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  have hinj_fst : Set.InjOn Prod.fst (Fiber : Set (ℕ × ℕ)) := by
    intro jp₁ h₁ jp₂ h₂ hj_eq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₁) with ⟨hp₁_mem, hcl₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h₂) with ⟨hp₂_mem, hcl₂⟩
    have hres_eq : resMod jp₁.1 jp₁.2 = resMod jp₂.1 jp₂.2 :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    rw [← hj_eq] at hres_eq
    dsimp only [resMod] at hres_eq
    let u_den := ZMod.unitOfCoprime (den_j jp₁.1) (hden_cop jp₁.1)
    let u_num := ZMod.unitOfCoprime (num_j jp₁.1) (hnum_cop jp₁.1)
    have hmul_den :
        (jp₁.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (num_j jp₁.1 : ZMod Q₀) * ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u_den : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u_den : ZMod Q₀)) hres_eq
    have hu_den_inv : ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u_den : ZMod Q₀) = 1 :=
      Units.inv_mul u_den
    rw [mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one,
        mul_assoc _ ((u_den⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) _, hu_den_inv, mul_one] at hmul_den
    have hnum_coe : (num_j jp₁.1 : ZMod Q₀) = (u_num : ZMod Q₀) := by simp [u_num]
    rw [hnum_coe] at hmul_den
    have hmul_num :
        (jp₁.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) =
        (jp₂.2 : ZMod Q₀) * (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀)) hmul_den
    have hu_num_inv : (u_num : ZMod Q₀) * ((u_num⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) = 1 :=
      Units.mul_inv u_num
    rw [mul_assoc, hu_num_inv, mul_one, mul_assoc, hu_num_inv, mul_one] at hmul_num
    have hρ₁_lt : jp₁.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁_mem).2).2; omega
    have hρ₂_lt : jp₂.2 < Q₀ := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂_mem).2).2; omega
    have hval := congrArg ZMod.val hmul_num
    rw [ZMod.val_natCast_of_lt hρ₁_lt, ZMod.val_natCast_of_lt hρ₂_lt] at hval
    exact Prod.ext hj_eq hval
  let H_set : Finset ℕ := Fiber.image Prod.fst
  have hH_card : H_set.card = Fiber.card := Finset.card_image_of_injOn hinj_fst
  have hH_ne : H_set.Nonempty := hFiber_ne.image Prod.fst
  have hchoose_ρ : ∀ j : ℕ, j ∈ H_set → ∃ ρ : ℕ, (j, ρ) ∈ Fiber := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨j', ρ⟩, hmem, rfl⟩
    exact ⟨ρ, hmem⟩
  let ρ_of : ℕ → ℕ := fun j => if hj : j ∈ H_set then (hchoose_ρ j hj).choose else 1
  have hρ_mem : ∀ j ∈ H_set, (j, ρ_of j) ∈ Fiber := by
    intro j hj; dsimp only [ρ_of]; rw [dite_eq_left hj]; exact (hchoose_ρ j hj).choose_spec
  refine ⟨H_set, ρ_of, hH_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
  · intro j hj
    have hp := (Finset.mem_filter.mp (hρ_mem j hj)).1
    exact Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
  · rw [hH_card]
    have hnat_le : J * M_ρ ≤ (Q₀ * ∏ k, bins k) * Fiber.card := by
      rw [← hPairs_card, ← hClasses_card]
      exact hsum_fibers
    exact_mod_cast hnat_le
  · intro j₁ hj₁ j₂ hj₂ k
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hbox_eq : boxCoord130 (bins k) (hm k) (p_rem j₁ k) = boxCoord130 (bins k) (hm k) (p_rem j₂ k) :=
      congrFun (congrArg Prod.snd (hcl₁.trans hcl₂.symm)) k
    exact boxCoord130_close (hm k) (hp_rem_bd j₁ k) (hp_rem_bd j₂ k) hbox_eq
  · intro j₁ hj₁ j₂ hj₂
    have hcl₁ := (Finset.mem_filter.mp (hρ_mem j₁ hj₁)).2
    have hcl₂ := (Finset.mem_filter.mp (hρ_mem j₂ hj₂)).2
    have hres_eq : resMod j₁ (ρ_of j₁) = resMod j₂ (ρ_of j₂) :=
      congrArg Prod.fst (hcl₁.trans hcl₂.symm)
    dsimp only [resMod] at hres_eq
    let u₁ := ZMod.unitOfCoprime (den_j j₁) (hden_cop j₁)
    let u₂ := ZMod.unitOfCoprime (den_j j₂) (hden_cop j₂)
    have hmul : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) :=
      congrArg (fun z : ZMod Q₀ => z * (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)) hres_eq
    have hu₁ : ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀) = 1 := Units.inv_mul u₁
    have hu₂ : ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀) = 1 := Units.inv_mul u₂
    have hlhs : (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
      have hcoe₂ : (u₂ : ZMod Q₀) = (den_j j₂ : ZMod Q₀) := by simp [u₂]
      calc (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * ((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) *
              (((u₁⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₁ : ZMod Q₀)) * (u₂ : ZMod Q₀) := by ring
        _ = (ρ_of j₁ : ZMod Q₀) * (num_j j₁ : ZMod Q₀) * (den_j j₂ : ZMod Q₀) := by
            rw [hu₁, mul_one, hcoe₂]
    have hrhs : (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
          (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀) =
        (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
      have hcoe₁ : (u₁ : ZMod Q₀) = (den_j j₁ : ZMod Q₀) := by simp [u₁]
      calc (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * ((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) *
            (u₁ : ZMod Q₀) * (u₂ : ZMod Q₀)
          = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) *
              (((u₂⁻¹ : Units (ZMod Q₀)) : ZMod Q₀) * (u₂ : ZMod Q₀)) * (u₁ : ZMod Q₀) := by ring
        _ = (ρ_of j₂ : ZMod Q₀) * (num_j j₂ : ZMod Q₀) * (den_j j₁ : ZMod Q₀) := by
            rw [hu₂, mul_one, hcoe₁]
    rw [hlhs, hrhs] at hmul
    have hz_sub : ((((ρ_of j₁ * num_j j₁ * den_j j₂ : ℕ) : ℤ) -
        ((ρ_of j₂ * num_j j₂ * den_j j₁ : ℕ) : ℤ) : ℤ) : ZMod Q₀) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz_sub

end Pasten16
