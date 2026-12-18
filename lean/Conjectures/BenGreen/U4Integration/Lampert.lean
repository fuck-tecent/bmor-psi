import Mathlib

namespace U4Int

open scoped BigOperators Classical
open Finset

/-! ### Section 1: Basic Character, Complex, and `ZMod p` Helpers -/

noncomputable def eChar (p : ℕ) [NeZero p] (z : ZMod p) : ℂ :=
  (ZMod.stdAddChar z : ℂ)

lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  simp [eChar]

lemma eChar_add (p : ℕ) [NeZero p] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  simp [eChar, AddChar.map_add_eq_mul]

lemma eChar_neg (p : ℕ) [NeZero p] (a : ZMod p) :
    eChar p (-a) = (eChar p a)⁻¹ := by
  simp [eChar, AddChar.map_neg_eq_inv]

lemma star_eChar (p : ℕ) [NeZero p] (a : ZMod p) :
    star (eChar p a) = eChar p (-a) := by
  simp only [eChar, ZMod.stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
    ← AddChar.map_neg_eq_inv]

lemma eChar_sub (p : ℕ) [NeZero p] (a b : ZMod p) :
    eChar p (a - b) = eChar p a * star (eChar p b) := by
  rw [star_eChar, ← eChar_add, sub_eq_add_neg]

lemma norm_eChar (p : ℕ) [NeZero p] (a : ZMod p) : ‖eChar p a‖ = 1 := by
  simp [eChar, ZMod.stdAddChar_apply]

lemma eChar_eq_one_iff (p : ℕ) [NeZero p] (z : ZMod p) :
    eChar p z = 1 ↔ z = 0 := by
  constructor
  · intro h
    have h0 : ZMod.stdAddChar (N := p) z = ZMod.stdAddChar (0 : ZMod p) := by
      simpa [eChar] using h
    exact ZMod.injective_stdAddChar h0
  · intro h
    rw [h, eChar_zero]

lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_sum_C {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    star (∑ i ∈ s, g i) = ∑ i ∈ s, star (g i) := by
  simp only [Complex.star_def]
  exact map_sum (starRingEnd ℂ) g s

lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs; rfl

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd
  omega

lemma three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hd
  omega

lemma four_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (4 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod hp
  have h4 : (4 : ZMod p) = (2 : ZMod p) * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

lemma six_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (6 : ZMod p) ≠ 0 := by
  have h2 := two_ne_zero_zmod hp
  have h3 := three_ne_zero_zmod hp
  have h6 : (6 : ZMod p) = (2 : ZMod p) * 3 := by norm_num
  rw [h6]
  exact mul_ne_zero h2 h3

lemma finiteDimensional_of_fintype (p : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] :
    FiniteDimensional (ZMod p) G :=
  Module.finite_def.mpr ⟨(Finset.univ : Finset G),
    Submodule.eq_top_iff'.mpr (fun x => Submodule.subset_span (by simp))⟩

lemma sum_eChar_linear_eq {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (ℓ : G →ₗ[ZMod p] ZMod p) :
    ∑ x : G, eChar p (ℓ x) = if ℓ = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases h0 : ℓ = 0
  · rw [ite_true_of h0, h0]
    simp [eChar_zero]
  · rw [ite_false_of h0]
    have hex : ∃ v : G, ℓ v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply h0
      ext v
      exact hall v
    rcases hex with ⟨v, hv⟩
    have hshift : ∑ x : G, eChar p (ℓ x) = ∑ x : G, eChar p (ℓ (x + v)) := by
      symm
      exact Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
    have hmul : ∑ x : G, eChar p (ℓ (x + v)) = eChar p (ℓ v) * ∑ x : G, eChar p (ℓ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_add, eChar_add, mul_comm]
    have h1 : (1 - eChar p (ℓ v)) * ∑ x : G, eChar p (ℓ x) = 0 := by
      calc (1 - eChar p (ℓ v)) * ∑ x : G, eChar p (ℓ x)
          = (∑ x : G, eChar p (ℓ x)) - eChar p (ℓ v) * (∑ x : G, eChar p (ℓ x)) := by ring
        _ = 0 := by rw [← hmul, ← hshift, sub_self]
    have hne : (1 : ℂ) - eChar p (ℓ v) ≠ 0 := by
      intro hsub
      have heq : eChar p (ℓ v) = 1 := (sub_eq_zero.mp hsub).symm
      exact hv ((eChar_eq_one_iff p (ℓ v)).mp heq)
    exact (mul_eq_zero.mp h1).resolve_left hne

lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := g)
  simpa [nsmul_eq_mul] using h

lemma bilinear_bias_bound {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (B : G →ₗ[ZMod p] (G →ₗ[ZMod p] ZMod p))
    (g h : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (hh : ∀ x, ‖h x‖ ≤ 1) :
    ‖((Fintype.card G : ℂ)⁻¹) ^ 2 *
        ∑ y₁ : G, ∑ y₂ : G, g y₁ * h y₂ * eChar p (B y₁ y₂)‖ ^ 2 ≤
      (Fintype.card (LinearMap.ker B) : ℝ) / (Fintype.card G : ℝ) := by
  have hGpos_nat : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hGpos_nat
  set cG : ℝ := (Fintype.card G : ℝ) with hcG
  have hswap :
      ∑ y₁ : G, ∑ y₂ : G, g y₁ * h y₂ * eChar p (B y₁ y₂) =
        ∑ y₂ : G, h y₂ * ∑ y₁ : G, g y₁ * eChar p (B y₁ y₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y₂ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y₁ _ => by ring)
  have htri :
      ‖((Fintype.card G : ℂ)⁻¹) ^ 2 *
          ∑ y₁ : G, ∑ y₂ : G, g y₁ * h y₂ * eChar p (B y₁ y₂)‖ ≤
        cG⁻¹ * ∑ y₂ : G, cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := by
    rw [hswap, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc (cG⁻¹) ^ 2 * ‖∑ y₂ : G, h y₂ * ∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖
        ≤ (cG⁻¹) ^ 2 * ∑ y₂ : G, ‖h y₂ * ∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (cG⁻¹) ^ 2 * ∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := by
          gcongr with y₂ _
          rw [norm_mul]
          calc ‖h y₂‖ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖
              ≤ 1 * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := by gcongr; exact hh y₂
            _ = ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := one_mul _
      _ = cG⁻¹ * ∑ y₂ : G, cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ := by
          rw [← Finset.mul_sum]; ring
  have hcs :
      (cG⁻¹ * ∑ y₂ : G, cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2 ≤
        cG⁻¹ * ∑ y₂ : G, (cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2 := by
    have hq := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset G)
      (fun y₂ => cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖)
    have hcard : ((Finset.univ : Finset G).card : ℝ) = cG := by simp [hcG]
    rw [hcard] at hq
    rw [mul_pow]
    calc (cG⁻¹) ^ 2 * (∑ y₂ : G, cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2
        ≤ (cG⁻¹) ^ 2 * (cG * ∑ y₂ : G, (cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2) := by
          gcongr
      _ = cG⁻¹ * ∑ y₂ : G, (cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2 := by
          field_simp [hGpos.ne']
  have hl2_eq :
      ((∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ : G, ∑ y₁' : G, g y₁ * star (g y₁') *
          (if B (y₁ - y₁') = 0 then (Fintype.card G : ℂ) else 0) := by
    push_cast
    have hterm : ∀ y₂ : G,
        (‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ : ℂ) ^ 2 =
          ∑ y₁ : G, ∑ y₁' : G, g y₁ * star (g y₁') * eChar p (B (y₁ - y₁') y₂) := by
      intro y₂
      rw [← Complex.ofReal_pow, ← mul_star_eq_norm_sq, star_sum_C, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y₁' _ => ?_)
      rw [star_mul', star_eChar, map_sub, LinearMap.sub_apply, eChar_sub, star_eChar]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y₁' _ => ?_)
    rw [← Finset.mul_sum, sum_eChar_linear_eq]
  have hl2_le :
      ∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ ^ 2 ≤
        cG ^ 2 * (Fintype.card (LinearMap.ker B) : ℝ) := by
    have hre :
        ∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ ^ 2 =
          ‖((∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [hre, hl2_eq]
    calc ‖∑ y₁ : G, ∑ y₁' : G, g y₁ * star (g y₁') *
            (if B (y₁ - y₁') = 0 then (Fintype.card G : ℂ) else 0)‖
        ≤ ∑ y₁ : G, ∑ y₁' : G, ‖g y₁ * star (g y₁') *
            (if B (y₁ - y₁') = 0 then (Fintype.card G : ℂ) else 0)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ y₁ : G, ∑ y₁' : G, (if y₁ - y₁' ∈ LinearMap.ker B then cG else 0) := by
          refine Finset.sum_le_sum (fun y₁ _ => Finset.sum_le_sum (fun y₁' _ => ?_))
          rw [norm_mul, norm_mul, norm_star]
          by_cases hker : y₁ - y₁' ∈ LinearMap.ker B
          · have hB0 : B (y₁ - y₁') = 0 := hker
            rw [ite_true_of hB0, ite_true_of hker, Complex.norm_natCast]
            have h1 : ‖g y₁‖ * ‖g y₁'‖ ≤ 1 := by
              calc ‖g y₁‖ * ‖g y₁'‖ ≤ 1 * 1 :=
                    mul_le_mul (hg y₁) (hg y₁') (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            nlinarith [hGpos]
          · have hB0 : B (y₁ - y₁') ≠ 0 := hker
            rw [ite_false_of hB0, ite_false_of hker, norm_zero, mul_zero]
      _ = ∑ y₁ : G, ∑ d : G, (if d ∈ LinearMap.ker B then cG else 0) := by
          refine Finset.sum_congr rfl (fun y₁ _ => ?_)
          exact Fintype.sum_equiv (Equiv.subLeft y₁) _ _ (fun _ => rfl)
      _ = ∑ _y₁ : G, (Fintype.card (LinearMap.ker B) : ℝ) * cG := by
          refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          exact_mod_cast (Fintype.card_subtype (fun d : G => d ∈ LinearMap.ker B)).symm
      _ = cG ^ 2 * (Fintype.card (LinearMap.ker B) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change cG * ((Fintype.card (LinearMap.ker B) : ℝ) * cG) =
            cG ^ 2 * (Fintype.card (LinearMap.ker B) : ℝ)
          ring
  have hsq1 :
      ‖((Fintype.card G : ℂ)⁻¹) ^ 2 *
          ∑ y₁ : G, ∑ y₂ : G, g y₁ * h y₂ * eChar p (B y₁ y₂)‖ ^ 2 ≤
        (cG⁻¹ * ∑ y₂ : G, cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc ‖((Fintype.card G : ℂ)⁻¹) ^ 2 *
          ∑ y₁ : G, ∑ y₂ : G, g y₁ * h y₂ * eChar p (B y₁ y₂)‖ ^ 2
      ≤ cG⁻¹ * ∑ y₂ : G, (cG⁻¹ * ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖) ^ 2 := hsq1.trans hcs
    _ = (cG⁻¹) ^ 3 * ∑ y₂ : G, ‖∑ y₁ : G, g y₁ * eChar p (B y₁ y₂)‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]; ring
    _ ≤ (cG⁻¹) ^ 3 * (cG ^ 2 * (Fintype.card (LinearMap.ker B) : ℝ)) := by gcongr
    _ = (Fintype.card (LinearMap.ker B) : ℝ) / cG := by
        field_simp [hGpos.ne']

/-! ### Section 2: Finite-Dimensional Rank & Codimension Helpers over `ZMod p` -/

lemma card_eq_pow_finrank_zmod (p : ℕ) [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Module (ZMod p) G] [Fintype G] :
    Fintype.card G = p ^ Module.finrank (ZMod p) G := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := G)
  rwa [ZMod.card] at h

noncomputable def rkB {p : ℕ} [Fact p.Prime]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B : V₁ →ₗ[ZMod p] (V₂ →ₗ[ZMod p] ZMod p)) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range B)

lemma rkB_flip {p : ℕ} [Fact p.Prime]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂]
    (B : V₁ →ₗ[ZMod p] (V₂ →ₗ[ZMod p] ZMod p)) :
    rkB B.flip = rkB B := by
  have hcoann : (LinearMap.range B).dualCoannihilator = LinearMap.ker B.flip := by
    ext w
    rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
    constructor
    · intro h
      ext x
      exact h (B x) (LinearMap.mem_range_self B x)
    · intro h φ hφ
      rcases LinearMap.mem_range.mp hφ with ⟨x, rfl⟩
      have hx := LinearMap.ext_iff.mp h x
      simpa [LinearMap.flip_apply] using hx
  have h1 : Module.finrank (ZMod p) (LinearMap.range B) +
      Module.finrank (ZMod p) (LinearMap.range B).dualCoannihilator =
      Module.finrank (ZMod p) V₂ :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range B)
  rw [hcoann] at h1
  have h2 : Module.finrank (ZMod p) (LinearMap.range B.flip) +
      Module.finrank (ZMod p) (LinearMap.ker B.flip) =
      Module.finrank (ZMod p) V₂ :=
    LinearMap.finrank_range_add_finrank_ker B.flip
  unfold rkB
  omega

lemma finrank_range_add_le {K : Type*} [DivisionRing K]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (L₁ L₂ : V₁ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (L₁ + L₂)) ≤
      Module.finrank K (LinearMap.range L₁) + Module.finrank K (LinearMap.range L₂) := by
  have hsub : LinearMap.range (L₁ + L₂) ≤ LinearMap.range L₁ ⊔ LinearMap.range L₂ := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem_sup (LinearMap.mem_range_self L₁ x) (LinearMap.mem_range_self L₂ x)
  have hle := Submodule.finrank_mono hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L₁) (LinearMap.range L₂)
  omega

lemma finrank_range_neg {K : Type*} [DivisionRing K]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (L : V₁ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (-L)) = Module.finrank K (LinearMap.range L) := by
  have h : LinearMap.range (-L) = LinearMap.range L := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
  rw [h]

lemma finrank_range_sub_le {K : Type*} [DivisionRing K]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (L₁ L₂ : V₁ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (L₁ - L₂)) ≤
      Module.finrank K (LinearMap.range L₁) + Module.finrank K (LinearMap.range L₂) := by
  rw [sub_eq_add_neg]
  calc Module.finrank K (LinearMap.range (L₁ + -L₂))
      ≤ Module.finrank K (LinearMap.range L₁) + Module.finrank K (LinearMap.range (-L₂)) :=
        finrank_range_add_le L₁ (-L₂)
    _ = Module.finrank K (LinearMap.range L₁) + Module.finrank K (LinearMap.range L₂) := by
        rw [finrank_range_neg]

lemma card_ker_mul_pow_rkB {p : ℕ} [Fact p.Prime]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [Fintype V₂]
    (B : V₁ →ₗ[ZMod p] (V₂ →ₗ[ZMod p] ZMod p)) :
    Fintype.card (LinearMap.ker B) * p ^ rkB B = Fintype.card V₁ := by
  have : FiniteDimensional (ZMod p) V₁ := finiteDimensional_of_fintype p V₁
  rw [card_eq_pow_finrank_zmod p (LinearMap.ker B), card_eq_pow_finrank_zmod p V₁, ← pow_add]
  congr 1
  unfold rkB
  have h := LinearMap.finrank_range_add_finrank_ker B
  omega

noncomputable def codim {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G]
    (S : Submodule (ZMod p) G) : ℕ :=
  Module.finrank (ZMod p) G - Module.finrank (ZMod p) S

lemma finrank_add_codim {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [FiniteDimensional (ZMod p) G]
    (S : Submodule (ZMod p) G) :
    Module.finrank (ZMod p) S + codim S = Module.finrank (ZMod p) G := by
  have hle : Module.finrank (ZMod p) S ≤ Module.finrank (ZMod p) G := Submodule.finrank_le S
  unfold codim
  omega

lemma card_mul_pow_codim {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (S : Submodule (ZMod p) G) :
    Fintype.card S * p ^ codim S = Fintype.card G := by
  have : FiniteDimensional (ZMod p) G := finiteDimensional_of_fintype p G
  rw [card_eq_pow_finrank_zmod p S, card_eq_pow_finrank_zmod p G, ← pow_add, finrank_add_codim]

lemma codim_inf_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [FiniteDimensional (ZMod p) G]
    (S T : Submodule (ZMod p) G) :
    codim (S ⊓ T) ≤ codim S + codim T := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S T
  have h2 := Submodule.finrank_le (S ⊔ T)
  have h3 := Submodule.finrank_le S
  have h4 := Submodule.finrank_le T
  have h5 := Submodule.finrank_le (S ⊓ T)
  unfold codim
  omega

lemma card_proper_submodule_le {p : ℕ} [Fact p.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
    (S : Submodule (ZMod p) G) (hS : S ≠ ⊤) :
    p * Fintype.card S ≤ Fintype.card G := by
  have : FiniteDimensional (ZMod p) G := finiteDimensional_of_fintype p G
  have hlt : Module.finrank (ZMod p) S < Module.finrank (ZMod p) G := by
    by_contra hge
    push Not at hge
    have heq : Module.finrank (ZMod p) S = Module.finrank (ZMod p) G :=
      le_antisymm (Submodule.finrank_le S) hge
    exact hS (Submodule.eq_top_of_finrank_eq heq)
  rw [card_eq_pow_finrank_zmod p S, card_eq_pow_finrank_zmod p G, ← pow_succ']
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlt

/-! ### Section 3: Schur-Complement Rank-Halving Lemma & Lampert's Theorem -/

private lemma finrank_range_comp_equiv_left {K : Type*} [DivisionRing K]
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    (e : V₂ ≃ₗ[K] V₃) (L : V₁ →ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (e.toLinearMap ∘ₗ L)) =
      Module.finrank K (LinearMap.range L) := by
  rw [LinearMap.range_comp]
  exact LinearEquiv.finrank_map_eq e (LinearMap.range L)

private lemma finrank_range_comp_equiv_right {K : Type*} [DivisionRing K]
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
    (L : V₂ →ₗ[K] V₃) (e : V₁ ≃ₗ[K] V₂) :
    Module.finrank K (LinearMap.range (L ∘ₗ e.toLinearMap)) =
      Module.finrank K (LinearMap.range L) := by
  have h : LinearMap.range (L ∘ₗ e.toLinearMap) = LinearMap.range L := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [h]

private lemma finrank_range_prodMap {K : Type*} [DivisionRing K]
    {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    [AddCommGroup W₁] [Module K W₁] [FiniteDimensional K W₁]
    [AddCommGroup W₂] [Module K W₂] [FiniteDimensional K W₂]
    (f : V₁ →ₗ[K] W₁) (g : V₂ →ₗ[K] W₂) :
    Module.finrank K (LinearMap.range (f.prodMap g)) =
      Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.range g) := by
  have h : LinearMap.range (f.prodMap g) = (LinearMap.range f).prod (LinearMap.range g) := by
    ext ⟨w₁, w₂⟩
    simp only [LinearMap.mem_range, Submodule.mem_prod, Prod.exists, LinearMap.prodMap_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, hx, hy⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, hx, hy⟩
  rw [h]
  let e : ((LinearMap.range f).prod (LinearMap.range g)) ≃ₗ[K]
      (LinearMap.range f × LinearMap.range g) :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod]

private noncomputable def restrictB {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (B : V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p))
    (V' W' : Submodule (ZMod p) V) :
    V' →ₗ[ZMod p] (W' →ₗ[ZMod p] ZMod p) :=
  (LinearMap.lcomp (ZMod p) (ZMod p) W'.subtype) ∘ₗ B ∘ₗ V'.subtype

private lemma restrictB_apply {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (B : V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p))
    (V' W' : Submodule (ZMod p) V) (v : V') (w : W') :
    restrictB B V' W' v w = B v.1 w.1 := rfl

private lemma rank_halving_lemma {p : ℕ} [Fact p.Prime]
    {V' W' : Type*}
    [AddCommGroup V'] [Module (ZMod p) V'] [FiniteDimensional (ZMod p) V']
    [AddCommGroup W'] [Module (ZMod p) W'] [FiniteDimensional (ZMod p) W']
    (L₀ L : V' →ₗ[ZMod p] (W' →ₗ[ZMod p] ZMod p)) :
    2 * rkB ((LinearMap.lcomp (ZMod p) (ZMod p) (LinearMap.ker L₀.flip).subtype) ∘ₗ L ∘ₗ
          (LinearMap.ker L₀).subtype) + rkB L₀ ≤
      rkB L + rkB (L + L₀) := by
  set V₀ : Submodule (ZMod p) V' := LinearMap.ker L₀
  set W₀ : Submodule (ZMod p) W' := LinearMap.ker L₀.flip
  set L_res : V₀ →ₗ[ZMod p] (W₀ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) W₀.subtype) ∘ₗ L ∘ₗ V₀.subtype
  obtain ⟨V₁, hV₁⟩ := Submodule.exists_isCompl V₀
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl W₀
  obtain ⟨V₀₁, hV₀₁⟩ := Submodule.exists_isCompl (LinearMap.ker L_res)
  obtain ⟨W₀₁, hW₀₁⟩ := Submodule.exists_isCompl (LinearMap.ker L_res.flip)
  let incl : (V₀₁ × V₁) →ₗ[ZMod p] V' :=
    (V₀.subtype ∘ₗ V₀₁.subtype).coprod V₁.subtype
  let dualProj : (W' →ₗ[ZMod p] ZMod p) →ₗ[ZMod p]
      ((W₀₁ →ₗ[ZMod p] ZMod p) × (W₁ →ₗ[ZMod p] ZMod p)) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype)).prod
      (LinearMap.lcomp (ZMod p) (ZMod p) W₁.subtype)
  have hproj_le : ∀ M : V' →ₗ[ZMod p] (W' →ₗ[ZMod p] ZMod p),
      Module.finrank (ZMod p) (LinearMap.range (dualProj ∘ₗ M ∘ₗ incl)) ≤ rkB M := by
    intro M
    have h1 : LinearMap.range (dualProj ∘ₗ M ∘ₗ incl) ≤ (LinearMap.range M).map dualProj := by
      rintro y ⟨xy, rfl⟩
      exact ⟨M (incl xy), LinearMap.mem_range_self M _, rfl⟩
    calc Module.finrank (ZMod p) (LinearMap.range (dualProj ∘ₗ M ∘ₗ incl))
        ≤ Module.finrank (ZMod p) ((LinearMap.range M).map dualProj) := Submodule.finrank_mono h1
      _ ≤ Module.finrank (ZMod p) (LinearMap.range M) := Submodule.finrank_map_le dualProj _
  let A : V₀₁ →ₗ[ZMod p] (W₀₁ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) W₀₁.subtype) ∘ₗ L_res ∘ₗ V₀₁.subtype
  let C₁ : V₁ →ₗ[ZMod p] (W₀₁ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype)) ∘ₗ L ∘ₗ V₁.subtype
  let B₁ : V₀₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) W₁.subtype) ∘ₗ L ∘ₗ (V₀.subtype ∘ₗ V₀₁.subtype)
  let E : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) W₁.subtype) ∘ₗ L ∘ₗ V₁.subtype
  let D' : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] ZMod p) :=
    (LinearMap.lcomp (ZMod p) (ZMod p) W₁.subtype) ∘ₗ L₀ ∘ₗ V₁.subtype
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hLx0 : L_res x.1 = 0 := by
      ext w
      have hmem : w ∈ LinearMap.ker L_res.flip ⊔ W₀₁ := by rw [hW₀₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [map_add]
      have h1 : L_res x.1 w₁ = 0 := by
        have hfl : L_res.flip w₁ = 0 := hw₁
        have hflx := LinearMap.ext_iff.mp hfl x.1
        simpa [LinearMap.flip_apply] using hflx
      have h2 : L_res x.1 w₂ = 0 := by
        have hxw := LinearMap.ext_iff.mp hx ⟨w₂, hw₂⟩
        simpa [A] using hxw
      rw [h1, h2, add_zero, LinearMap.zero_apply]
    have hxmem : x.1 ∈ LinearMap.ker L_res ⊓ V₀₁ := ⟨hLx0, x.2⟩
    rw [hV₀₁.inf_eq_bot] at hxmem
    exact Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hxmem)
  have hV₀₁_dim : Module.finrank (ZMod p) V₀₁ = rkB L_res := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L_res) V₀₁
    rw [hV₀₁.sup_eq_top, hV₀₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L_res
    unfold rkB; omega
  have hW₀₁_dim : Module.finrank (ZMod p) W₀₁ = rkB L_res := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L_res.flip) W₀₁
    rw [hW₀₁.sup_eq_top, hW₀₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L_res.flip
    have h3 := rkB_flip L_res
    unfold rkB at h3 ⊢; omega
  have hA_dim : Module.finrank (ZMod p) V₀₁ =
      Module.finrank (ZMod p) (W₀₁ →ₗ[ZMod p] ZMod p) := by
    rw [hV₀₁_dim, ← hW₀₁_dim]
    exact (Subspace.dual_finrank_eq (K := ZMod p) (V := W₀₁)).symm
  have hA_bij : Function.Bijective A :=
    ⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hA_dim).mp hA_inj⟩
  let A_equiv : V₀₁ ≃ₗ[ZMod p] (W₀₁ →ₗ[ZMod p] ZMod p) := LinearEquiv.ofBijective A hA_bij
  have hD'_inj : Function.Injective D' := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hLy0 : L₀ y.1 = 0 := by
      ext w
      have hmem : w ∈ W₀ ⊔ W₁ := by rw [hW₁.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rw [map_add]
      have h1 : L₀ y.1 w₁ = 0 := by
        have hfl : L₀.flip w₁ = 0 := hw₁
        have hfly := LinearMap.ext_iff.mp hfl y.1
        simpa [LinearMap.flip_apply] using hfly
      have h2 : L₀ y.1 w₂ = 0 := by
        have hyw := LinearMap.ext_iff.mp hy ⟨w₂, hw₂⟩
        simpa [D'] using hyw
      rw [h1, h2, add_zero, LinearMap.zero_apply]
    have hymem : y.1 ∈ V₀ ⊓ V₁ := ⟨hLy0, y.2⟩
    rw [hV₁.inf_eq_bot] at hymem
    exact Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hymem)
  have hD'_rk : Module.finrank (ZMod p) (LinearMap.range D') = rkB L₀ := by
    rw [LinearMap.finrank_range_of_inj hD'_inj]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V₀ V₁
    rw [hV₁.sup_eq_top, hV₁.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    change Module.finrank (ZMod p) V' =
      Module.finrank (ZMod p) (LinearMap.ker L₀) + Module.finrank (ZMod p) V₁ at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker L₀
    unfold rkB; omega
  let φ : (V₀₁ × V₁) ≃ₗ[ZMod p] (V₀₁ × V₁) :=
    { toFun := fun xy => (xy.1 - A_equiv.symm (C₁ xy.2), xy.2)
      map_add' := fun a b => by ext <;> simp [sub_eq_add_neg]; abel
      map_smul' := fun r a => by ext <;> simp [smul_sub]
      invFun := fun xy => (xy.1 + A_equiv.symm (C₁ xy.2), xy.2)
      left_inv := fun xy => by ext <;> simp
      right_inv := fun xy => by ext <;> simp }
  let ψ : ((W₀₁ →ₗ[ZMod p] ZMod p) × (W₁ →ₗ[ZMod p] ZMod p)) ≃ₗ[ZMod p]
      ((W₀₁ →ₗ[ZMod p] ZMod p) × (W₁ →ₗ[ZMod p] ZMod p)) :=
    { toFun := fun uv => (uv.1, uv.2 - B₁ (A_equiv.symm uv.1))
      map_add' := fun a b => by ext <;> simp [sub_eq_add_neg]; abel
      map_smul' := fun r a => by ext <;> simp [smul_sub]
      invFun := fun uv => (uv.1, uv.2 + B₁ (A_equiv.symm uv.1))
      left_inv := fun uv => by ext <;> simp
      right_inv := fun uv => by ext <;> simp }
  let S_schur : V₁ →ₗ[ZMod p] (W₁ →ₗ[ZMod p] ZMod p) :=
    E - B₁ ∘ₗ A_equiv.symm.toLinearMap ∘ₗ C₁
  have hfstL : ∀ (x : V₀₁) (y : V₁),
      (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
        (L ((x - A_equiv.symm (C₁ y)).1.1 + y.1)) = A x := by
    intro x y
    ext w
    have hAC : A (A_equiv.symm (C₁ y)) = C₁ y := A_equiv.apply_symm_apply (C₁ y)
    have hACw : L (A_equiv.symm (C₁ y)).1.1 w.1.1 = L y.1 w.1.1 := by
      simpa [A, C₁, L_res] using LinearMap.ext_iff.mp hAC w
    simp [A, L_res, map_sub, map_add, hACw]
  have hcomp1 :
      ψ.toLinearMap ∘ₗ (dualProj ∘ₗ L ∘ₗ incl) ∘ₗ φ.toLinearMap =
        A.prodMap S_schur := by
    refine LinearMap.ext (fun ⟨x, y⟩ => ?_)
    refine Prod.ext ?_ ?_
    · change (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
        (L ((x - A_equiv.symm (C₁ y)).1.1 + y.1)) = A x
      exact hfstL x y
    · ext w
      have h1 : (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
          (L ((x - A_equiv.symm (C₁ y)).1.1 + y.1)) = A x := hfstL x y
      change L ((x - A_equiv.symm (C₁ y)).1.1 + y.1) w.1 -
          B₁ (A_equiv.symm ((LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
            (L ((x - A_equiv.symm (C₁ y)).1.1 + y.1)))) w =
          S_schur y w
      rw [h1]
      have hAx : A_equiv.symm (A x) = x := A_equiv.symm_apply_apply x
      rw [hAx]
      simp [S_schur, E, B₁, map_sub, map_add]
      ring
  have hL0_zero_left : ∀ (u : V₀₁), L₀ u.1.1 = 0 := fun u => u.1.2
  have hL0_zero_right : ∀ (v : V') (w : W₀₁), L₀ v w.1.1 = 0 := by
    intro v w
    have hfl : L₀.flip w.1.1 = 0 := w.1.2
    have hflv : (L₀.flip w.1.1) v = 0 := by rw [hfl]; rfl
    exact hflv
  have hfstL2 : ∀ (x : V₀₁) (y : V₁),
      (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
        ((L + L₀) ((x - A_equiv.symm (C₁ y)).1.1 + y.1)) = A x := by
    intro x y
    ext w
    have h1 := LinearMap.ext_iff.mp (hfstL x y) w
    simpa [LinearMap.add_apply, hL0_zero_right] using h1
  have hcomp2 :
      ψ.toLinearMap ∘ₗ (dualProj ∘ₗ (L + L₀) ∘ₗ incl) ∘ₗ φ.toLinearMap =
        A.prodMap (S_schur + D') := by
    refine LinearMap.ext (fun ⟨x, y⟩ => ?_)
    refine Prod.ext ?_ ?_
    · change (LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
        ((L + L₀) ((x - A_equiv.symm (C₁ y)).1.1 + y.1)) = A x
      exact hfstL2 x y
    · ext w
      have h1 := hfstL2 x y
      change (L + L₀) ((x - A_equiv.symm (C₁ y)).1.1 + y.1) w.1 -
          B₁ (A_equiv.symm ((LinearMap.lcomp (ZMod p) (ZMod p) (W₀.subtype ∘ₗ W₀₁.subtype))
            ((L + L₀) ((x - A_equiv.symm (C₁ y)).1.1 + y.1)))) w =
          (S_schur + D') y w
      rw [h1]
      have hAx : A_equiv.symm (A x) = x := A_equiv.symm_apply_apply x
      rw [hAx]
      have hL0x : L₀ (x - A_equiv.symm (C₁ y)).1.1 = 0 := hL0_zero_left _
      have hL0xw : L₀ (x - A_equiv.symm (C₁ y)).1.1 w.1 = 0 := by rw [hL0x]; rfl
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, hL0xw, zero_add]
      simp [S_schur, E, B₁, D', map_sub]
      ring
  have hArk : Module.finrank (ZMod p) (LinearMap.range A) = rkB L_res := by
    rw [LinearMap.finrank_range_of_inj hA_inj, hV₀₁_dim]
  have hbound1 : rkB L_res + Module.finrank (ZMod p) (LinearMap.range S_schur) ≤ rkB L := by
    calc rkB L_res + Module.finrank (ZMod p) (LinearMap.range S_schur)
        = Module.finrank (ZMod p) (LinearMap.range (A.prodMap S_schur)) := by
          rw [finrank_range_prodMap, hArk]
      _ = Module.finrank (ZMod p) (LinearMap.range (dualProj ∘ₗ L ∘ₗ incl)) := by
          rw [← hcomp1, finrank_range_comp_equiv_left, finrank_range_comp_equiv_right]
      _ ≤ rkB L := hproj_le L
  have hbound2 : rkB L_res + Module.finrank (ZMod p) (LinearMap.range (S_schur + D')) ≤
      rkB (L + L₀) := by
    calc rkB L_res + Module.finrank (ZMod p) (LinearMap.range (S_schur + D'))
        = Module.finrank (ZMod p) (LinearMap.range (A.prodMap (S_schur + D'))) := by
          rw [finrank_range_prodMap, hArk]
      _ = Module.finrank (ZMod p) (LinearMap.range (dualProj ∘ₗ (L + L₀) ∘ₗ incl)) := by
          rw [← hcomp2, finrank_range_comp_equiv_left, finrank_range_comp_equiv_right]
      _ ≤ rkB (L + L₀) := hproj_le (L + L₀)
  have hsub : rkB L₀ ≤ Module.finrank (ZMod p) (LinearMap.range (S_schur + D')) +
      Module.finrank (ZMod p) (LinearMap.range S_schur) := by
    have hDeq : D' = (S_schur + D') - S_schur := by ext y w; simp
    calc rkB L₀ = Module.finrank (ZMod p) (LinearMap.range D') := hD'_rk.symm
      _ = Module.finrank (ZMod p) (LinearMap.range ((S_schur + D') - S_schur)) := by rw [← hDeq]
      _ ≤ Module.finrank (ZMod p) (LinearMap.range (S_schur + D')) +
            Module.finrank (ZMod p) (LinearMap.range S_schur) :=
          finrank_range_sub_le (S_schur + D') S_schur
  omega

private lemma card_filter_add_card_filter_not_univ {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter (fun x => ¬ P x)).card = Fintype.card α := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) P
  simpa using h

private lemma lampert_low_rk_der {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (f : V →ₗ[ZMod p] (V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p)))
    (U' : Submodule (ZMod p) V) :
    ∀ (t : ℕ) (V' W' : Submodule (ZMod p) V),
      (if t = 0 then
        Fintype.card U' < p * (Finset.univ.filter (fun u : U' => restrictB (f u.1) V' W' = 0)).card
      else
        (Finset.univ.filter (fun u : U' => t < rkB (restrictB (f u.1) V' W'))).card * (2 * p * t) <
          (p - 1) * Fintype.card U') →
      ∃ V₁ W₁ : Submodule (ZMod p) V,
        V₁ ≤ V' ∧ W₁ ≤ W' ∧
        codim V₁ ≤ codim V' + 2 * t ∧
        codim W₁ ≤ codim W' + 2 * t ∧
        ∀ u ∈ U', ∀ v ∈ V₁, ∀ w ∈ W₁, f u v w = 0 := by
  have : FiniteDimensional (ZMod p) V := finiteDimensional_of_fintype p V
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro V' W' hhyp
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_true_of rfl] at hhyp
      let gU : U' →ₗ[ZMod p] (V' →ₗ[ZMod p] (W' →ₗ[ZMod p] ZMod p)) :=
        { toFun := fun u => restrictB (f u.1) V' W'
          map_add' := fun u₁ u₂ => by ext v w; simp [restrictB_apply]
          map_smul' := fun r u => by ext v w; simp [restrictB_apply] }
      have hKcard : Fintype.card (LinearMap.ker gU) =
          (Finset.univ.filter (fun u : U' => restrictB (f u.1) V' W' = 0)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext u; simp [gU, LinearMap.mem_ker]
      have hKtop : LinearMap.ker gU = ⊤ := by
        by_contra hne
        have hle := card_proper_submodule_le (LinearMap.ker gU) hne
        rw [hKcard] at hle
        omega
      refine ⟨V', W', le_rfl, le_rfl, by simp, by simp, ?_⟩
      intro u hu v hv w hw
      have hmem : (⟨u, hu⟩ : U') ∈ LinearMap.ker gU := by rw [hKtop]; trivial
      have h0 : restrictB (f u) V' W' = 0 := hmem
      have hvw := LinearMap.ext_iff.mp (LinearMap.ext_iff.mp h0 ⟨v, hv⟩) ⟨w, hw⟩
      simpa [restrictB_apply] using hvw
    · rw [ite_false_of ht0] at hhyp
      have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      set bad : Finset U' := Finset.univ.filter (fun u : U' => t < rkB (restrictB (f u.1) V' W'))
      set A : Finset U' := Finset.univ.filter (fun u : U' => rkB (restrictB (f u.1) V' W') ≤ t)
      have hA_bad : A.card + bad.card = Fintype.card U' := by
        have h := card_filter_add_card_filter_not_univ
          (fun u : U' => rkB (restrictB (f u.1) V' W') ≤ t)
        simpa [A, bad, not_le] using h
      by_cases hall0 : ∀ u ∈ A, rkB (restrictB (f u.1) V' W') = 0
      · have hsub : A ⊆ Finset.univ.filter (fun u : U' => restrictB (f u.1) V' W' = 0) := by
          intro u hu
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hrk0 : Module.finrank (ZMod p) (LinearMap.range (restrictB (f u.1) V' W')) = 0 :=
            hall0 u hu
          have hbot : LinearMap.range (restrictB (f u.1) V' W') = ⊥ :=
            Submodule.finrank_eq_zero.mp hrk0
          ext v w
          have hmem : restrictB (f u.1) V' W' v ∈ LinearMap.range (restrictB (f u.1) V' W') :=
            LinearMap.mem_range_self _ v
          rw [hbot] at hmem
          have h0 := (Submodule.mem_bot (ZMod p)).mp hmem
          simp [h0]
        have hA_le := Finset.card_le_card hsub
        have hbase : Fintype.card U' <
            p * (Finset.univ.filter (fun u : U' => restrictB (f u.1) V' W' = 0)).card := by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have hbad_le : bad.card * (2 * p) ≤ bad.card * (2 * p * t) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ htpos)
          have hbad_lt : bad.card * (2 * p) < (p - 1) * Fintype.card U' :=
            lt_of_le_of_lt hbad_le hhyp
          have h2p : 2 * (p * A.card) = (Fintype.card U' - bad.card) * (2 * p) := by
            have : A.card = Fintype.card U' - bad.card := by omega
            rw [this]; ring
          have h3 : (p + 1) * Fintype.card U' < 2 * (p * A.card) := by
            have h4 : (p - 1) * Fintype.card U' + (p + 1) * Fintype.card U' =
                Fintype.card U' * (2 * p) := by
              have : (p - 1) + (p + 1) = 2 * p := by omega
              calc (p - 1) * Fintype.card U' + (p + 1) * Fintype.card U'
                  = ((p - 1) + (p + 1)) * Fintype.card U' := by ring
                _ = 2 * p * Fintype.card U' := by rw [this]
                _ = Fintype.card U' * (2 * p) := by ring
            have h5 : bad.card * (2 * p) + (Fintype.card U' - bad.card) * (2 * p) =
                Fintype.card U' * (2 * p) := by
              rw [← add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          have h4 : 2 * Fintype.card U' < 2 * (p * A.card) := by
            have : 2 * Fintype.card U' ≤ (p + 1) * Fintype.card U' :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          have h5 : Fintype.card U' < p * A.card := by omega
          exact lt_of_lt_of_le h5 (Nat.mul_le_mul_left p hA_le)
        obtain ⟨V₁, W₁, hV₁, hW₁, hcV, hcW, hzero⟩ := ih 0 htpos V' W' (by simpa using hbase)
        exact ⟨V₁, W₁, hV₁, hW₁, by omega, by omega, hzero⟩
      · push Not at hall0
        rcases hall0 with ⟨u_ne, hu_ne, hr_ne⟩
        obtain ⟨u₀, hu₀A, hu₀max⟩ := Finset.exists_max_image A
          (fun u : U' => rkB (restrictB (f u.1) V' W')) ⟨u_ne, hu_ne⟩
        set L₀ := restrictB (f u₀.1) V' W'
        set r₀ := rkB L₀
        have hr₀_pos : 0 < r₀ := by
          have := hu₀max u_ne hu_ne
          omega
        have hr₀_le_t : r₀ ≤ t := (Finset.mem_filter.mp hu₀A).2
        set V₀ : Submodule (ZMod p) V := (LinearMap.ker L₀).map V'.subtype
        set W₀ : Submodule (ZMod p) V := (LinearMap.ker L₀.flip).map W'.subtype
        have hV₀_le : V₀ ≤ V' := Submodule.map_subtype_le V' _
        have hW₀_le : W₀ ≤ W' := Submodule.map_subtype_le W' _
        have hV₀_finrank : Module.finrank (ZMod p) V₀ = Module.finrank (ZMod p) (LinearMap.ker L₀) :=
          LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective V'.subtype (Submodule.injective_subtype V') _).symm
        have hW₀_finrank : Module.finrank (ZMod p) W₀ = Module.finrank (ZMod p) (LinearMap.ker L₀.flip) :=
          LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective W'.subtype (Submodule.injective_subtype W') _).symm
        have hV₀_codim : codim V₀ = codim V' + r₀ := by
          have h1 := LinearMap.finrank_range_add_finrank_ker L₀
          have h2 := Submodule.finrank_le V'
          have h3 := Submodule.finrank_le V₀
          unfold codim r₀ rkB at *
          omega
        have hW₀_codim : codim W₀ = codim W' + r₀ := by
          have h1 := LinearMap.finrank_range_add_finrank_ker L₀.flip
          have h2 := rkB_flip L₀
          have h3 := Submodule.finrank_le W'
          have h4 := Submodule.finrank_le W₀
          unfold codim r₀ rkB at *
          omega
        have hres_rk : ∀ u : U',
            rkB (restrictB (f u.1) V₀ W₀) =
              rkB ((LinearMap.lcomp (ZMod p) (ZMod p) (LinearMap.ker L₀.flip).subtype) ∘ₗ
                (restrictB (f u.1) V' W') ∘ₗ (LinearMap.ker L₀).subtype) := by
          intro u
          let eV : LinearMap.ker L₀ ≃ₗ[ZMod p] V₀ :=
            (LinearEquiv.ofInjective (V'.subtype ∘ₗ (LinearMap.ker L₀).subtype)
              ((Submodule.injective_subtype V').comp (Submodule.injective_subtype _))).trans
              (LinearEquiv.ofEq _ _ (by ext x; simp [V₀, LinearMap.mem_range, Submodule.mem_map]))
          let eW : LinearMap.ker L₀.flip ≃ₗ[ZMod p] W₀ :=
            (LinearEquiv.ofInjective (W'.subtype ∘ₗ (LinearMap.ker L₀.flip).subtype)
              ((Submodule.injective_subtype W').comp (Submodule.injective_subtype _))).trans
              (LinearEquiv.ofEq _ _ (by ext x; simp [W₀, LinearMap.mem_range, Submodule.mem_map]))
          let eWdual : (W₀ →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (LinearMap.ker L₀.flip →ₗ[ZMod p] ZMod p) :=
            LinearEquiv.congrLeft (ZMod p) (ZMod p) eW.symm
          have hcomp :
              eWdual.toLinearMap ∘ₗ (restrictB (f u.1) V₀ W₀) ∘ₗ eV.toLinearMap =
                (LinearMap.lcomp (ZMod p) (ZMod p) (LinearMap.ker L₀.flip).subtype) ∘ₗ
                  (restrictB (f u.1) V' W') ∘ₗ (LinearMap.ker L₀).subtype := by
            ext v w
            simp [eWdual, eV, eW, restrictB_apply]
          unfold rkB
          rw [← hcomp, finrank_range_comp_equiv_left, finrank_range_comp_equiv_right]
        set A' : Finset U' := A.filter (fun u : U' => u + u₀ ∈ A)
        have hA'_rk : ∀ u ∈ A', rkB (restrictB (f u.1) V₀ W₀) ≤ r₀ / 2 := by
          intro u hu
          have huA : u ∈ A := (Finset.mem_filter.mp hu).1
          have huu₀A : u + u₀ ∈ A := (Finset.mem_filter.mp hu).2
          have hru : rkB (restrictB (f u.1) V' W') ≤ r₀ := hu₀max u huA
          have hruu₀ : rkB (restrictB (f u.1) V' W' + L₀) ≤ r₀ := by
            have heq : restrictB (f u.1) V' W' + L₀ = restrictB (f (u + u₀).1) V' W' := by
              ext v w; simp [L₀, restrictB_apply]
            rw [heq]
            exact hu₀max (u + u₀) huu₀A
          have hhalf := rank_halving_lemma L₀ (restrictB (f u.1) V' W')
          rw [← hres_rk u] at hhalf
          change 2 * rkB (restrictB (f u.1) V₀ W₀) + r₀ ≤
            rkB (restrictB (f u.1) V' W') + rkB (restrictB (f u.1) V' W' + L₀) at hhalf
          omega
        have hcompl_le : Fintype.card U' - A'.card ≤ 2 * bad.card := by
          have hsub : (Finset.univ.filter (fun u : U' => u ∉ A')) ⊆
              bad ∪ bad.image (fun u : U' => u - u₀) := by
            intro u hu
            rw [Finset.mem_filter] at hu
            rw [Finset.mem_union]
            by_cases huA : u ∈ A
            · right
              have hnot : u + u₀ ∉ A := fun h => hu.2 (Finset.mem_filter.mpr ⟨huA, h⟩)
              have hbad : u + u₀ ∈ bad := by
                simp only [bad, A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot ⊢
                exact hnot
              exact Finset.mem_image.mpr ⟨u + u₀, hbad, add_sub_cancel_right u u₀⟩
            · left
              simp only [bad, A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at huA ⊢
              exact huA
          have hcard1 : (Finset.univ.filter (fun u : U' => u ∉ A')).card =
              Fintype.card U' - A'.card := by
            have h := card_filter_add_card_filter_not_univ (fun u : U' => u ∈ A')
            have hfilt : (Finset.univ.filter (fun u : U' => u ∈ A')).card = A'.card := by
              congr 1; ext u; simp
            rw [hfilt] at h
            omega
          rw [← hcard1]
          calc (Finset.univ.filter (fun u : U' => u ∉ A')).card
              ≤ (bad ∪ bad.image (fun u : U' => u - u₀)).card := Finset.card_le_card hsub
            _ ≤ bad.card + (bad.image (fun u : U' => u - u₀)).card := Finset.card_union_le _ _
            _ ≤ bad.card + bad.card := Nat.add_le_add_left Finset.card_image_le _
            _ = 2 * bad.card := by ring
        set t' : ℕ := r₀ / 2
        have ht'_lt : t' < t := by omega
        have hih_hyp :
            (if t' = 0 then
              Fintype.card U' <
                p * (Finset.univ.filter (fun u : U' => restrictB (f u.1) V₀ W₀ = 0)).card
            else
              (Finset.univ.filter (fun u : U' => t' < rkB (restrictB (f u.1) V₀ W₀))).card *
                  (2 * p * t') <
                (p - 1) * Fintype.card U') := by
          by_cases ht'0 : t' = 0
          · rw [ite_true_of ht'0]
            have hA'_zero : A' ⊆ Finset.univ.filter (fun u : U' => restrictB (f u.1) V₀ W₀ = 0) := by
              intro u hu
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hrk0 : rkB (restrictB (f u.1) V₀ W₀) = 0 := by
                have := hA'_rk u hu; omega
              have hbot : LinearMap.range (restrictB (f u.1) V₀ W₀) = ⊥ :=
                Submodule.finrank_eq_zero.mp hrk0
              ext v w
              have hmem : restrictB (f u.1) V₀ W₀ v ∈ LinearMap.range (restrictB (f u.1) V₀ W₀) :=
                LinearMap.mem_range_self _ v
              rw [hbot] at hmem
              have h0 := (Submodule.mem_bot (ZMod p)).mp hmem
              simp [h0]
            have hA'_le := Finset.card_le_card hA'_zero
            have hbad_lt : bad.card * (2 * p) < (p - 1) * Fintype.card U' :=
              lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ htpos)) hhyp
            have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
            have hA'_card_le : A'.card ≤ Fintype.card U' := Finset.card_le_univ _
            have h1 : (Fintype.card U' - A'.card) * p ≤ (2 * bad.card) * p :=
              Nat.mul_le_mul_right p hcompl_le
            have h2 : (2 * bad.card) * p = bad.card * (2 * p) := by ring
            have h3 : (Fintype.card U' - A'.card) * p < (p - 1) * Fintype.card U' :=
              lt_of_le_of_lt (h2 ▸ h1) hbad_lt
            have h4 : (Fintype.card U' - A'.card) * p + A'.card * p = Fintype.card U' * p := by
              rw [← add_mul, Nat.sub_add_cancel hA'_card_le]
            have h5 : (p - 1) * Fintype.card U' + Fintype.card U' = Fintype.card U' * p := by
              have : (p - 1) + 1 = p := Nat.sub_add_cancel hp1
              calc (p - 1) * Fintype.card U' + Fintype.card U'
                  = ((p - 1) + 1) * Fintype.card U' := by ring
                _ = p * Fintype.card U' := by rw [this]
                _ = Fintype.card U' * p := by ring
            have h6 : Fintype.card U' < p * A'.card := by
              have : A'.card * p = p * A'.card := mul_comm _ _
              omega
            exact lt_of_lt_of_le h6 (Nat.mul_le_mul_left p hA'_le)
          · rw [ite_false_of ht'0]
            have hbad'_sub :
                (Finset.univ.filter (fun u : U' => t' < rkB (restrictB (f u.1) V₀ W₀))) ⊆
                  (Finset.univ.filter (fun u : U' => u ∉ A')) := by
              intro u hu
              rw [Finset.mem_filter] at hu ⊢
              refine ⟨Finset.mem_univ _, fun huA' => ?_⟩
              have := hA'_rk u huA'
              omega
            have hbad'_le :
                (Finset.univ.filter (fun u : U' => t' < rkB (restrictB (f u.1) V₀ W₀))).card ≤
                  2 * bad.card := by
              calc (Finset.univ.filter (fun u : U' => t' < rkB (restrictB (f u.1) V₀ W₀))).card
                  ≤ (Finset.univ.filter (fun u : U' => u ∉ A')).card :=
                    Finset.card_le_card hbad'_sub
                _ = Fintype.card U' - A'.card := by
                    have h := card_filter_add_card_filter_not_univ (fun u : U' => u ∈ A')
                    have hfilt : (Finset.univ.filter (fun u : U' => u ∈ A')).card = A'.card := by
                      congr 1; ext u; simp
                    rw [hfilt] at h
                    omega
                _ ≤ 2 * bad.card := hcompl_le
            have h2t' : 2 * t' ≤ t := by omega
            calc (Finset.univ.filter (fun u : U' => t' < rkB (restrictB (f u.1) V₀ W₀))).card *
                    (2 * p * t')
                ≤ (2 * bad.card) * (2 * p * t') := Nat.mul_le_mul_right _ hbad'_le
              _ = bad.card * (2 * p * (2 * t')) := by ring
              _ ≤ bad.card * (2 * p * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2t')
              _ < (p - 1) * Fintype.card U' := hhyp
        obtain ⟨V₁, W₁, hV₁_le, hW₁_le, hV₁_cod, hW₁_cod, hzero⟩ :=
          ih t' ht'_lt V₀ W₀ hih_hyp
        refine ⟨V₁, W₁, hV₁_le.trans hV₀_le, hW₁_le.trans hW₀_le, ?_, ?_, hzero⟩
        · omega
        · omega

private lemma two_mul_add_one_lt_pow {p : ℕ} (hp : 5 ≤ p) (k : ℕ) :
    2 * k + 1 < p ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    calc 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      _ < p ^ (k + 1) + 2 := by omega
      _ ≤ p ^ (k + 1) + 4 * p ^ (k + 1) := by omega
      _ = 5 * p ^ (k + 1) := by ring
      _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hp
      _ = p ^ (k + 2) := by ring

lemma lampert_subspace {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (f : V →ₗ[ZMod p] (V →ₗ[ZMod p] (V →ₗ[ZMod p] ZMod p)))
    {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1)
    (hZ : J ^ 2 ≤
      ((Finset.univ.filter (fun uv : V × V => ∀ w : V, f uv.1 uv.2 w = 0)).card : ℝ) /
        ((Fintype.card V : ℝ) ^ 2)) :
    ∃ X : Submodule (ZMod p) V,
      (∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, f u v w = 0) ∧
      (p : ℝ) ^ codim X * J ^ 70 ≤ 1 := by
  have : FiniteDimensional (ZMod p) V := finiteDimensional_of_fintype p V
  by_cases hf0 : f = 0
  · refine ⟨⊤, fun u _ v _ w _ => by simp [hf0], ?_⟩
    have hcod : codim (⊤ : Submodule (ZMod p) V) = 0 := by
      unfold codim; rw [finrank_top, Nat.sub_self]
    rw [hcod, pow_zero, one_mul]
    exact pow_le_one₀ hJ0.le hJ1
  · set N : ℕ := Fintype.card V
    have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨0⟩
    have hNrpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set Z : Finset (V × V) := Finset.univ.filter (fun uv : V × V => ∀ w : V, f uv.1 uv.2 w = 0)
    have hZ0mem : ((0 : V), (0 : V)) ∈ Z := by simp [Z]
    have hZpos : 0 < Z.card := Finset.card_pos.mpr ⟨(0, 0), hZ0mem⟩
    have hZrpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZpos
    have hfib_u_card : ∀ u : V,
        (Z.filter (fun uv => uv.1 = u)).card = Fintype.card (LinearMap.ker (f u)) := by
      intro u
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun uv _ => uv.2) ?_ ?_ ?_
      · intro uv huv
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rw [LinearMap.mem_ker]; ext w; rw [← huv.2]; exact huv.1 w
      · intro uv₁ huv₁ uv₂ huv₂ h2
        simp only [Finset.mem_filter] at huv₁ huv₂
        exact Prod.ext (huv₁.2.trans huv₂.2.symm) h2
      · intro v hv
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨fun w => by have hfv : f u v = 0 := hv; simp [hfv], trivial⟩
    have hfib_v_card : ∀ v : V,
        (Z.filter (fun uv => uv.2 = v)).card = Fintype.card (LinearMap.ker (f.flip v)) := by
      intro v
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
      · intro uv huv
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        rw [LinearMap.mem_ker]; ext w; rw [← huv.2]; exact huv.1 w
      · intro uv₁ huv₁ uv₂ huv₂ h1
        simp only [Finset.mem_filter] at huv₁ huv₂
        exact Prod.ext h1 (huv₁.2.trans huv₂.2.symm)
      · intro u hu
        refine ⟨(u, v), ?_, rfl⟩
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨fun w => ?_, trivial⟩
        have hfu : f.flip v u = 0 := hu
        have hfuw := LinearMap.ext_iff.mp hfu w
        simpa [LinearMap.flip_apply] using hfuw
    have hZ_upper : p * Z.card ≤ 2 * N ^ 2 := by
      have hK0_ne : LinearMap.ker f ≠ ⊤ := by
        intro htop
        apply hf0
        ext u v w
        have hu : u ∈ LinearMap.ker f := by rw [htop]; trivial
        have hfu : f u = 0 := hu
        simp [hfu]
      have hK0_le : p * Fintype.card (LinearMap.ker f) ≤ N :=
        card_proper_submodule_le (LinearMap.ker f) hK0_ne
      have hZ_sum : Z.card = ∑ u : V, Fintype.card (LinearMap.ker (f u)) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := Z) (t := (Finset.univ : Finset V))
          (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        exact Finset.sum_congr rfl (fun u _ => hfib_u_card u)
      rw [hZ_sum, Finset.mul_sum]
      calc ∑ u : V, p * Fintype.card (LinearMap.ker (f u))
          ≤ ∑ u : V, (if u ∈ LinearMap.ker f then p * N else N) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            by_cases hu : u ∈ LinearMap.ker f
            · rw [ite_true_of hu]
              exact Nat.mul_le_mul_left p (Fintype.card_subtype_le _)
            · rw [ite_false_of hu]
              have hne : LinearMap.ker (f u) ≠ ⊤ := by
                intro htop
                apply hu
                rw [LinearMap.mem_ker]
                ext v w
                have hv : v ∈ LinearMap.ker (f u) := by rw [htop]; trivial
                have hfv : f u v = 0 := hv
                simp [hfv]
              exact card_proper_submodule_le (LinearMap.ker (f u)) hne
        _ ≤ ∑ u : V, (if u ∈ LinearMap.ker f then p * N else 0) + ∑ _u : V, N := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum (fun u _ => ?_)
            by_cases hu : u ∈ LinearMap.ker f
            · rw [ite_true_of hu, ite_true_of hu]; omega
            · rw [ite_false_of hu, ite_false_of hu]; omega
        _ = Fintype.card (LinearMap.ker f) * (p * N) + N * N := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 2
            exact (Fintype.card_subtype (fun u : V => u ∈ LinearMap.ker f)).symm
        _ = (p * Fintype.card (LinearMap.ker f)) * N + N * N := by ring
        _ ≤ N * N + N * N := Nat.add_le_add_right (Nat.mul_le_mul_right N hK0_le) _
        _ = 2 * N ^ 2 := by ring
    set M : ℝ := (N : ℝ) ^ 2 / (Z.card : ℝ)
    have hMpos : 0 < M := div_pos (pow_pos hNrpos 2) hZrpos
    have hMJ2 : M * J ^ 2 ≤ 1 := by
      have h1 : J ^ 2 * (N : ℝ) ^ 2 ≤ (Z.card : ℝ) := by
        rwa [le_div_iff₀ (pow_pos hNrpos 2)] at hZ
      calc M * J ^ 2 = (J ^ 2 * (N : ℝ) ^ 2) / (Z.card : ℝ) := by unfold M; ring
        _ ≤ (Z.card : ℝ) / (Z.card : ℝ) := by gcongr
        _ = 1 := div_self hZrpos.ne'
    have hZ_upper_r : (p : ℝ) * (Z.card : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hZ_upper
    have hp_le_2M : (p : ℝ) ≤ 2 * M := by
      unfold M
      rw [← mul_div_assoc, le_div_iff₀ hZrpos]
      linarith
    have hM_gt_one : 1 < M := by linarith
    have hpJ4 : (p : ℝ) * J ^ 4 < 1 := by
      have hpJ2 : (p : ℝ) * J ^ 2 ≤ 2 := by
        calc (p : ℝ) * J ^ 2 ≤ (2 * M) * J ^ 2 := by gcongr
          _ = 2 * (M * J ^ 2) := by ring
          _ ≤ 2 * 1 := by gcongr
          _ = 2 := mul_one 2
      have h1 : ((p : ℝ) * J ^ 2) ^ 2 ≤ 4 := by
        have hnn : 0 ≤ (p : ℝ) * J ^ 2 := mul_nonneg hp_pos.le (sq_nonneg J)
        nlinarith
      have h2 : (p : ℝ) * ((p : ℝ) * J ^ 4) < (p : ℝ) * 1 := by
        calc (p : ℝ) * ((p : ℝ) * J ^ 4) = ((p : ℝ) * J ^ 2) ^ 2 := by ring
          _ ≤ 4 := h1
          _ < 5 := by norm_num
          _ ≤ (p : ℝ) := hp5
          _ = (p : ℝ) * 1 := (mul_one _).symm
      exact lt_of_mul_lt_mul_left h2 hp_pos.le
    have hsum_u : ∑ uv ∈ Z, (p : ℝ) ^ rkB (f uv.1) = (N : ℝ) ^ 2 := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Z) (t := (Finset.univ : Finset V))
        (g := Prod.fst) (fun _ _ => Finset.mem_univ _) (f := fun uv => (p : ℝ) ^ rkB (f uv.1))
      rw [← hfib]
      have hinner : ∀ u : V,
          ∑ uv ∈ Z.filter (fun uv => uv.1 = u), (p : ℝ) ^ rkB (f uv.1) = (N : ℝ) := by
        intro u
        have hcongr : ∑ uv ∈ Z.filter (fun uv => uv.1 = u), (p : ℝ) ^ rkB (f uv.1) =
            ∑ _uv ∈ Z.filter (fun uv => uv.1 = u), (p : ℝ) ^ rkB (f u) :=
          Finset.sum_congr rfl (fun uv huv => by rw [(Finset.mem_filter.mp huv).2])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_u_card u]
        exact_mod_cast card_ker_mul_pow_rkB (f u)
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2; ring
    have hex_v0 : ∃ v₀ : V,
        (Fintype.card (LinearMap.ker (f.flip v₀)) : ℝ) * (p : ℝ) ^ rkB (f.flip v₀) +
          ∑ u : LinearMap.ker (f.flip v₀), (p : ℝ) ^ rkB (f u.1) ≤
        2 * M * (Fintype.card (LinearMap.ker (f.flip v₀)) : ℝ) := by
      by_contra hno
      push Not at hno
      have hlt : ∑ v : V, 2 * M * (Fintype.card (LinearMap.ker (f.flip v)) : ℝ) <
          ∑ v : V, ((Fintype.card (LinearMap.ker (f.flip v)) : ℝ) * (p : ℝ) ^ rkB (f.flip v) +
            ∑ u : LinearMap.ker (f.flip v), (p : ℝ) ^ rkB (f u.1)) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ (fun v _ => hno v)
      have hZ_sum_v : ∑ v : V, (Fintype.card (LinearMap.ker (f.flip v)) : ℝ) = (Z.card : ℝ) := by
        have hfib := Finset.card_eq_sum_card_fiberwise (s := Z) (t := (Finset.univ : Finset V))
          (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
        have hnat : Z.card = ∑ v : V, Fintype.card (LinearMap.ker (f.flip v)) := by
          rw [hfib]
          exact Finset.sum_congr rfl (fun v _ => hfib_v_card v)
        exact_mod_cast hnat.symm
      have hlhs : ∑ v : V, 2 * M * (Fintype.card (LinearMap.ker (f.flip v)) : ℝ) =
          2 * (N : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, hZ_sum_v]
        unfold M; field_simp [hZrpos.ne']
      have hrhs1 : ∑ v : V, (Fintype.card (LinearMap.ker (f.flip v)) : ℝ) *
          (p : ℝ) ^ rkB (f.flip v) = (N : ℝ) ^ 2 := by
        have : ∀ v : V, (Fintype.card (LinearMap.ker (f.flip v)) : ℝ) *
            (p : ℝ) ^ rkB (f.flip v) = (N : ℝ) := fun v => by
          exact_mod_cast card_ker_mul_pow_rkB (f.flip v)
        simp_rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2; ring
      have hrhs2 : ∑ v : V, ∑ u : LinearMap.ker (f.flip v), (p : ℝ) ^ rkB (f u.1) =
          (N : ℝ) ^ 2 := by
        rw [← hsum_u]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Z) (t := (Finset.univ : Finset V))
          (g := Prod.snd) (fun _ _ => Finset.mem_univ _) (f := fun uv => (p : ℝ) ^ rkB (f uv.1))
        rw [← hfib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        refine Finset.sum_bij (fun (u : LinearMap.ker (f.flip v)) _ => (u.1, v)) ?_ ?_ ?_ ?_
        · intro u _
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun w => ?_, trivial⟩
          have hfu : f.flip v u.1 = 0 := u.2
          have hfuw : (f.flip v u.1) w = 0 := by rw [hfu]; rfl
          exact hfuw
        · intro u₁ _ u₂ _ h
          exact Subtype.ext (congr_arg Prod.fst h)
        · intro uv huv
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at huv
          refine ⟨⟨uv.1, ?_⟩, Finset.mem_univ _, Prod.ext rfl huv.2.symm⟩
          rw [LinearMap.mem_ker]; ext w; rw [← huv.2]; exact huv.1 w
        · intro _ _; rfl
      rw [hlhs, Finset.sum_add_distrib, hrhs1, hrhs2] at hlt
      linarith
    rcases hex_v0 with ⟨v₀, hv₀⟩
    set U' : Submodule (ZMod p) V := LinearMap.ker (f.flip v₀)
    have hU'pos : (0 : ℝ) < (Fintype.card U' : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hU'_codim : codim U' = rkB (f.flip v₀) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (f.flip v₀)
      have h2 := Submodule.finrank_le U'
      unfold codim U' rkB at *; omega
    have hU'_pow_le : (p : ℝ) ^ codim U' ≤ 2 * M := by
      rw [hU'_codim]
      have hnonneg : (0 : ℝ) ≤ ∑ u : U', (p : ℝ) ^ rkB (f u.1) :=
        Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      have h1 : (Fintype.card U' : ℝ) * (p : ℝ) ^ rkB (f.flip v₀) ≤
          2 * M * (Fintype.card U' : ℝ) := by linarith
      nlinarith
    have hU'_sum_le : ∑ u : U', (p : ℝ) ^ rkB (f u.1) ≤ 2 * M * (Fintype.card U' : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ (Fintype.card U' : ℝ) * (p : ℝ) ^ rkB (f.flip v₀) :=
        mul_nonneg hU'pos.le (pow_nonneg (Nat.cast_nonneg p) _)
      linarith
    have hex_k : ∃ k : ℕ, M ≤ (p : ℝ) ^ k := by
      obtain ⟨k, hk⟩ := exists_nat_gt M
      refine ⟨k, le_trans hk.le ?_⟩
      have h2le : (2 : ℝ) ≤ (p : ℝ) := by linarith
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      exact le_trans hk_le (pow_le_pow_left₀ (by norm_num) h2le k)
    set k : ℕ := Nat.find hex_k
    have hk_spec : M ≤ (p : ℝ) ^ k := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      rw [hk_eq0, pow_zero] at hk_spec
      linarith
    have hk_min : (p : ℝ) ^ (k - 1) < M := by
      have hnot := Nat.find_min hex_k (show k - 1 < k by omega)
      linarith
    have hpk_lt : (p : ℝ) ^ k < (p : ℝ) * M := by
      have hpow : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow]
      exact mul_lt_mul_of_pos_left hk_min hp_pos
    set t : ℕ := 2 * k + 1
    have ht_ne0 : t ≠ 0 := by omega
    have hrk_top : ∀ u : U', rkB (restrictB (f u.1) ⊤ ⊤) = rkB (f u.1) := by
      intro u
      let eV : (⊤ : Submodule (ZMod p) V) ≃ₗ[ZMod p] V := Submodule.topEquiv
      let eWdual : (V →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] ((⊤ : Submodule (ZMod p) V) →ₗ[ZMod p] ZMod p) :=
        LinearEquiv.congrLeft (ZMod p) (ZMod p) eV.symm
      have hcomp : restrictB (f u.1) ⊤ ⊤ = eWdual.toLinearMap ∘ₗ (f u.1) ∘ₗ eV.toLinearMap := by
        ext v w; simp [eWdual, eV, restrictB_apply]
      unfold rkB
      rw [hcomp, finrank_range_comp_equiv_left, finrank_range_comp_equiv_right]
    have hlampert_hyp :
        (Finset.univ.filter (fun u : U' => t < rkB (restrictB (f u.1) ⊤ ⊤))).card * (2 * p * t) <
          (p - 1) * Fintype.card U' := by
      set bad := Finset.univ.filter (fun u : U' => t < rkB (restrictB (f u.1) ⊤ ⊤))
      have hmarkov : (bad.card : ℝ) * (p : ℝ) ^ (t + 1) ≤ 2 * M * (Fintype.card U' : ℝ) := by
        calc (bad.card : ℝ) * (p : ℝ) ^ (t + 1)
            = ∑ _u ∈ bad, (p : ℝ) ^ (t + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ bad, (p : ℝ) ^ rkB (f u.1) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              have hlt : t < rkB (f u.1) := by
                rw [← hrk_top u]; exact (Finset.mem_filter.mp hu).2
              exact pow_le_pow_right₀ (by linarith) hlt
          _ ≤ ∑ u : U', (p : ℝ) ^ rkB (f u.1) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => pow_nonneg (Nat.cast_nonneg p) _)
          _ ≤ 2 * M * (Fintype.card U' : ℝ) := hU'_sum_le
      have h4tM : 4 * (t : ℝ) * M < ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ t := by
        have h4le : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
          have : 4 ≤ p - 1 := by omega
          exact_mod_cast this
        have htlt : (t : ℝ) < (p : ℝ) ^ (k + 1) := by
          exact_mod_cast two_mul_add_one_lt_pow hp k
        have hpow_eq : (p : ℝ) ^ (k + 1) * (p : ℝ) ^ k = (p : ℝ) ^ t := by
          rw [← pow_add]; congr 1; omega
        have hp1pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by linarith
        have hpkpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
        calc 4 * (t : ℝ) * M
            ≤ ((p - 1 : ℕ) : ℝ) * (t : ℝ) * M := by gcongr
          _ ≤ ((p - 1 : ℕ) : ℝ) * (t : ℝ) * (p : ℝ) ^ k := by gcongr
          _ < ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (k + 1) * (p : ℝ) ^ k :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htlt hp1pos) hpkpos
          _ = ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ t := by rw [mul_assoc, hpow_eq]
      have hreal : ((bad.card * (2 * p * t) : ℕ) : ℝ) < (((p - 1) * Fintype.card U' : ℕ) : ℝ) := by
        have hpt1_pos : (0 : ℝ) < (p : ℝ) ^ (t + 1) := pow_pos hp_pos _
        have hmul : ((bad.card * (2 * p * t) : ℕ) : ℝ) * (p : ℝ) ^ (t + 1) <
            (((p - 1) * Fintype.card U' : ℕ) : ℝ) * (p : ℝ) ^ (t + 1) := by
          push_cast
          calc (bad.card : ℝ) * (2 * (p : ℝ) * (t : ℝ)) * (p : ℝ) ^ (t + 1)
              = (2 * (p : ℝ) * (t : ℝ)) * ((bad.card : ℝ) * (p : ℝ) ^ (t + 1)) := by ring
            _ ≤ (2 * (p : ℝ) * (t : ℝ)) * (2 * M * (Fintype.card U' : ℝ)) := by gcongr
            _ = (4 * (t : ℝ) * M) * ((p : ℝ) * (Fintype.card U' : ℝ)) := by ring
            _ < (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ t) * ((p : ℝ) * (Fintype.card U' : ℝ)) :=
                mul_lt_mul_of_pos_right h4tM (mul_pos hp_pos hU'pos)
            _ = ((p - 1 : ℕ) : ℝ) * (Fintype.card U' : ℝ) * (p : ℝ) ^ (t + 1) := by
                rw [pow_succ]; ring
        exact lt_of_mul_lt_mul_right hmul hpt1_pos.le
      exact_mod_cast hreal
    obtain ⟨V₁, W₁, _, _, hV₁_cod, hW₁_cod, hzero⟩ :=
      lampert_low_rk_der f U' t ⊤ ⊤ (by rw [ite_false_of ht_ne0]; exact hlampert_hyp)
    have hcod_top : codim (⊤ : Submodule (ZMod p) V) = 0 := by
      unfold codim; rw [finrank_top, Nat.sub_self]
    rw [hcod_top, zero_add] at hV₁_cod hW₁_cod
    set X : Submodule (ZMod p) V := U' ⊓ V₁ ⊓ W₁
    refine ⟨X, fun u hu v hv w hw => hzero u hu.1.1 v hv.1.2 w hw.2, ?_⟩
    have hX_codim : codim X ≤ codim U' + 4 * t := by
      have h1 := codim_inf_le (U' ⊓ V₁) W₁
      have h2 := codim_inf_le U' V₁
      change codim (U' ⊓ V₁ ⊓ W₁) ≤ codim U' + 4 * t
      omega
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have h2_le_p : (2 : ℝ) ≤ (p : ℝ) := by linarith
    have hpX_le : (p : ℝ) ^ codim X ≤ (p : ℝ) ^ 13 * M ^ 9 := by
      calc (p : ℝ) ^ codim X
          ≤ (p : ℝ) ^ (codim U' + 4 * t) := pow_le_pow_right₀ hp1 hX_codim
        _ = (p : ℝ) ^ codim U' * (p : ℝ) ^ (4 * t) := pow_add _ _ _
        _ ≤ (2 * M) * (p : ℝ) ^ (4 * t) := by gcongr
        _ = 2 * M * (p : ℝ) ^ 4 * ((p : ℝ) ^ k) ^ 8 := by
            have ht_eq : 4 * t = 4 + 8 * k := by omega
            rw [ht_eq, pow_add, pow_mul]; ring
        _ ≤ 2 * M * (p : ℝ) ^ 4 * ((p : ℝ) * M) ^ 8 := by
            have hpow8 : ((p : ℝ) ^ k) ^ 8 ≤ ((p : ℝ) * M) ^ 8 :=
              pow_le_pow_left₀ (pow_nonneg hp_pos.le k) hpk_lt.le 8
            have hcoef : 0 ≤ 2 * M * (p : ℝ) ^ 4 := by positivity
            exact mul_le_mul_of_nonneg_left hpow8 hcoef
        _ = 2 * (p : ℝ) ^ 12 * M ^ 9 := by ring
        _ ≤ (p : ℝ) * (p : ℝ) ^ 12 * M ^ 9 := by
            have hcoef : 0 ≤ (p : ℝ) ^ 12 * M ^ 9 := by positivity
            nlinarith
        _ = (p : ℝ) ^ 13 * M ^ 9 := by ring
    have hp13 : ((p : ℝ) * J ^ 4) ^ 13 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hp_pos.le (pow_nonneg hJ0.le 4)) hpJ4.le
    have hM9 : (M * J ^ 2) ^ 9 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hMpos.le (pow_nonneg hJ0.le 2)) hMJ2
    have hM9_nn : 0 ≤ (M * J ^ 2) ^ 9 := pow_nonneg (mul_nonneg hMpos.le (pow_nonneg hJ0.le 2)) 9
    calc (p : ℝ) ^ codim X * J ^ 70
        ≤ ((p : ℝ) ^ 13 * M ^ 9) * J ^ 70 := mul_le_mul_of_nonneg_right hpX_le (pow_nonneg hJ0.le 70)
      _ = ((p : ℝ) * J ^ 4) ^ 13 * (M * J ^ 2) ^ 9 := by ring
      _ ≤ 1 * 1 := mul_le_mul hp13 hM9 hM9_nn zero_le_one
      _ = 1 := one_mul 1

end U4Int
