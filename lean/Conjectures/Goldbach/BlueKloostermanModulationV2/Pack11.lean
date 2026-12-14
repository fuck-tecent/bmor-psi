import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 11 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
Third-party copyright notices of the segments in this file:
  Copyright (c) 2026 The PaperLib contributors. All rights reserved.
-/

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Defs.lean (this project)
section
namespace BlueMod

open Finset

noncomputable def S (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

noncomputable def Jd (J : ℝ) : Finset ℕ := Finset.Ioc ⌊J⌋₊ ⌊2 * J⌋₊

noncomputable def phase (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

noncomputable def inner (ω : ℝ → ℂ) (R m : ℕ) (H τ : ℝ) (s : ℤ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range ⌈(5/2 : ℝ) * H⌉₊,
    if (i+1).Coprime R then
      ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H)) *
        S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
    else 0

noncomputable def LHS (ω : ℝ → ℂ) (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ) : ℝ :=
  ‖∑ j ∈ Jd J, γ j * inner ω R m H τ s j‖

noncomputable def Anorm (J : ℝ) (γ : ℕ → ℂ) : ℝ := Real.sqrt (∑ j ∈ Jd J, ‖γ j‖ ^ 2)

noncomputable def shape (κ ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) : ℝ :=
  let C : ℝ := H * Real.sqrt R
  let g : ℝ := Nat.gcd R m
  let M : ℝ := (m : ℝ) * J
  let T : ℝ := C / (Real.sqrt (max (m : ℝ) ((R : ℝ)^2 / g)) * Real.sqrt (max J (R : ℝ)))
  let A : ℝ := Anorm J γ
  (1 + |τ|) ^ (7 : ℕ) * ((R : ℝ) * m * J * C) ^ ε * (1 + T) ^ κ *
    (C^2 * A / (C + Real.sqrt M)) * Real.sqrt (1 + M / C^2 + Real.sqrt (g * m) / (R : ℝ)) *
      Real.sqrt (1 + M / C^2 + J / (R : ℝ))

def Admissible (R m : ℕ) (H J : ℝ) (s : ℤ) : Prop :=
  0 < R ∧ 0 < m ∧ 1 ≤ H ∧ 1/2 ≤ J ∧ (s = 1 ∨ s = -1)

def GoodWeight (ω : ℝ → ℂ) : Prop :=
  (∀ j : ℕ, ContDiff ℝ j ω) ∧ Function.support ω ⊆ Set.Icc (1/2 : ℝ) (5/2)

abbrev Region := ℕ → ℕ → ℝ → ℝ → ℝ → Prop

def RegionBound (P : Region) (κ : ℝ) : Prop :=
  ∀ ω : ℝ → ℂ, GoodWeight ω → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), Admissible R m H J s → P R m H J τ →
      LHS ω R m H J τ s γ ≤ K * shape κ ε R m H J τ γ

def Target (κ : ℝ) : Prop := RegionBound (fun _ _ _ _ _ => True) κ

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Cover.lean (this project)
section
namespace BlueMod

theorem shape_nonneg (κ ε : ℝ) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ) (hR : 0 < R) (hH : 1 ≤ H)
    (hJ : 1/2 ≤ J) : 0 ≤ shape κ ε R m H J τ γ := by
  have hJ0 : 0 ≤ J := by linarith
  have hH0 : 0 ≤ H := by linarith
  simp only [shape, Anorm]
  positivity

theorem RegionBound.or {P Q : Region} {κ : ℝ} (hP : RegionBound P κ) (hQ : RegionBound Q κ) :
    RegionBound (fun R m H J τ => P R m H J τ ∨ Q R m H J τ) κ := by
  intro ω hω ε hε
  obtain ⟨K₁, hK₁, h₁⟩ := hP ω hω ε hε
  obtain ⟨K₂, hK₂, h₂⟩ := hQ ω hω ε hε
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro R m H J τ s γ hA hPQ
  have hs : 0 ≤ shape κ ε R m H J τ γ := shape_nonneg κ ε R m H J τ γ hA.1 hA.2.2.1 hA.2.2.2.1
  rcases hPQ with h | h
  · exact (h₁ R m H J τ s γ hA h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
  · exact (h₂ R m H J τ s γ hA h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)

theorem RegionBound.mono {P Q : Region} {κ : ℝ} (hP : RegionBound P κ)
    (hQP : ∀ R m H J τ, Q R m H J τ → P R m H J τ) : RegionBound Q κ := by
  intro ω hω ε hε
  obtain ⟨K, hK, h⟩ := hP ω hω ε hε
  exact ⟨K, hK, fun R m H J τ s γ hA hQ => h R m H J τ s γ hA (hQP _ _ _ _ _ hQ)⟩

theorem RegionBound.split {P : Region} (D : Region) {κ : ℝ}
    (h₁ : RegionBound (fun R m H J τ => P R m H J τ ∧ D R m H J τ) κ)
    (h₂ : RegionBound (fun R m H J τ => P R m H J τ ∧ ¬ D R m H J τ) κ) : RegionBound P κ := by
  refine (RegionBound.or h₁ h₂).mono ?_
  intro R m H J τ hP
  by_cases hD : D R m H J τ
  · exact Or.inl ⟨hP, hD⟩
  · exact Or.inr ⟨hP, hD⟩

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/Regions.lean (this project)
section
namespace BlueMod

def RegW : Region := fun R m H J _ => H * J ≤ R ∨ H ^ 3 ≤ m
def RegLS : Region := fun R m H J _ => H ^ 2 ≤ R ∨ H ^ 2 ≤ J ∨ H ^ 4 ≤ m * J
def RegTau : Region := fun _ _ H _ τ => H ≤ (1 + |τ|) ^ (7 : ℕ)

def RegHard : Region := fun R m H J τ => ¬ RegW R m H J τ ∧ ¬ RegLS R m H J τ ∧ ¬ RegTau R m H J τ
def RegST2 : Region := fun R m H J τ => RegHard R m H J τ ∧ (m : ℝ) * J ≤ H ^ 2 * R
def RegST4 : Region := fun R m H J τ => RegHard R m H J τ ∧ H ^ 2 * R < (m : ℝ) * J

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/ShapeLowerProof.lean (this project)
section
namespace BlueMod

private lemma pka0159b_shape_lower_core (c s A E P K u v Mx : ℝ) (hc : 0 < c) (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hE : 0 ≤ E) (hP : 0 ≤ P) (hK : 1 ≤ K) (hu1 : 1 ≤ u) (hus : s ≤ c * u) (hv : Mx ≤ c * v)
    (hMx : 0 ≤ Mx) :
    1/2 * Mx * A * E * P ≤ P * E * K * (c ^ 2 * A / (c + s)) * u * v := by
  have hcs : 0 < c + s := by linarith
  have hcu : c ≤ c * u := by nlinarith
  have h2 : c + s ≤ 2 * (c * u) := by linarith
  have hcv : 0 ≤ c * v := le_trans hMx hv
  have h1 : Mx * (c + s) ≤ 2 * (c * u) * (c * v) := by
    calc Mx * (c + s) ≤ (c * v) * (c + s) := mul_le_mul_of_nonneg_right hv hcs.le
      _ ≤ (c * v) * (2 * (c * u)) := mul_le_mul_of_nonneg_left h2 hcv
      _ = 2 * (c * u) * (c * v) := by ring
  have hQ : Mx / 2 ≤ c ^ 2 / (c + s) * u * v := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hcs]
    nlinarith [h1]
  have hQ0 : 0 ≤ c ^ 2 / (c + s) * u * v := le_trans (by linarith) hQ
  have hPEA : 0 ≤ P * E * A := by positivity
  calc 1/2 * Mx * A * E * P = (P * E * A) * (Mx / 2) := by ring
    _ ≤ (P * E * A) * (c ^ 2 / (c + s) * u * v) := mul_le_mul_of_nonneg_left hQ hPEA
    _ ≤ (P * E * A) * (c ^ 2 / (c + s) * u * v) * K := by
        nlinarith [mul_nonneg hPEA hQ0]
    _ = P * E * K * (c ^ 2 * A / (c + s)) * u * v := by ring

theorem shape_lower' (κ ε : ℝ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ)
    (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1/2 ≤ J) :
    (1/2 : ℝ) * max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J))) * Anorm J γ *
        ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * (1 + |τ|) ^ (7 : ℕ)
      ≤ shape κ ε R m H J τ γ := by
  have hJ0 : 0 ≤ J := by linarith
  have hH0 : 0 < H := by linarith
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hsR : 1 ≤ Real.sqrt R := by
    rw [Real.le_sqrt (by norm_num) hR0.le]; simpa using hRr
  have hc : 0 < H * Real.sqrt R := by positivity
  have hM0 : 0 ≤ (m : ℝ) * J := by positivity
  have hsM : Real.sqrt ((m : ℝ) * J) ^ 2 = (m : ℝ) * J := Real.sq_sqrt hM0
  have hcsq : (H * Real.sqrt R) ^ 2 ≠ 0 := by positivity

  have hgen : ∀ t : ℝ, 0 ≤ t →
      1 ≤ Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + t) ∧
      Real.sqrt ((m : ℝ) * J) ≤ H * Real.sqrt R * Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + t) := by
    intro t ht
    have hq : 0 ≤ (m : ℝ) * J / (H * Real.sqrt R) ^ 2 := by positivity
    have hy : 0 ≤ 1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + t := by positivity
    refine ⟨?_, ?_⟩
    · rw [Real.le_sqrt (by norm_num) hy]; linarith
    · rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hy, mul_add, mul_add, mul_div_cancel₀ _ hcsq]
      nlinarith [sq_nonneg (H * Real.sqrt R), mul_nonneg (sq_nonneg (H * Real.sqrt R)) ht]
  simp only [shape]
  have hJR : 0 ≤ J / (R : ℝ) := by positivity
  obtain ⟨hv1, hvs⟩ := hgen (J / (R : ℝ)) hJR
  obtain ⟨hu1, hus⟩ := hgen (Real.sqrt (((Nat.gcd R m : ℕ) : ℝ) * m) / (R : ℝ)) (by positivity)
  apply pka0159b_shape_lower_core (hc := hc) (hu1 := hu1) (hus := hus)
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · positivity
  · positivity
  · apply Real.one_le_rpow _ hκ
    have : 0 ≤ H * Real.sqrt R / (Real.sqrt (max (m : ℝ) ((R : ℝ) ^ 2 / ((Nat.gcd R m : ℕ) : ℝ))) *
        Real.sqrt (max J (R : ℝ))) := by positivity
    linarith
  · refine max_le ?_ (max_le ?_ hvs)
    · nlinarith
    ·
      have hy : 0 ≤ 1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / (R : ℝ) := by positivity
      have hq : 0 ≤ (m : ℝ) * J / (H * Real.sqrt R) ^ 2 := by positivity
      have key : Real.sqrt J ≤ Real.sqrt R *
          Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / (R : ℝ)) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hy, Real.sq_sqrt hR0.le, mul_add, mul_add,
          mul_div_cancel₀ _ hR0.ne']
        nlinarith [mul_nonneg hR0.le hq]
      calc H * Real.sqrt J ≤ H * (Real.sqrt R *
            Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / (R : ℝ))) :=
            mul_le_mul_of_nonneg_left key hH0.le
        _ = _ := by ring
  · positivity

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/ShapeLower.lean (this project)
section
namespace BlueMod

theorem shape_lower (κ ε : ℝ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (R m : ℕ) (H J τ : ℝ) (γ : ℕ → ℂ)
    (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1/2 ≤ J) :
    (1/2 : ℝ) * max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J))) * Anorm J γ *
        ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε * (1 + |τ|) ^ (7 : ℕ)
      ≤ shape κ ε R m H J τ γ :=
  shape_lower' κ ε hκ hε R m H J τ γ hR hm hH hJ

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/LeafWeil.lean (this project)
section
namespace BlueMod

namespace LeafWeilAux

open Finset

private lemma pk36e4b9_succ_le_mul_pow {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) * a ^ e := by
  have ht : 0 < a - 1 := by linarith
  have h1 : 1 + (e : ℝ) * (a - 1) ≤ a ^ e := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) e
    simpa [add_sub_cancel] using this
  have hC1 : 1 ≤ max 1 (1 / (a - 1)) := le_max_left _ _
  have hCt : 1 ≤ max 1 (1 / (a - 1)) * (a - 1) :=
    (div_le_iff₀ ht).mp (le_max_right _ _)
  have he : (e : ℝ) ≤ max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
    have := mul_le_mul_of_nonneg_right hCt (Nat.cast_nonneg e)
    linarith
  calc (e + 1 : ℝ) ≤ max 1 (1 / (a - 1)) + max 1 (1 / (a - 1)) * (a - 1) * (e : ℝ) := by
        linarith
    _ = max 1 (1 / (a - 1)) * (1 + (e : ℝ) * (a - 1)) := by ring
    _ ≤ max 1 (1 / (a - 1)) * a ^ e :=
        mul_le_mul_of_nonneg_left h1 (le_trans zero_le_one hC1)

private lemma pk36e4b9_succ_le_two_pow (e : ℕ) : (e + 1 : ℝ) ≤ (2 : ℝ) ^ e := by
  calc (e + 1 : ℝ) = 1 + (e : ℝ) * 1 := by ring
    _ ≤ (1 + 1 : ℝ) ^ e := one_add_mul_le_pow (by norm_num) e
    _ = (2 : ℝ) ^ e := by norm_num

theorem divisor_bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  intro ε hε
  classical
  have ha : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hC0ex : ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ e : ℕ, (e + 1 : ℝ) ≤ C0 * ((2 : ℝ) ^ ε) ^ e :=
    ⟨max 1 (1 / ((2 : ℝ) ^ ε - 1)), le_max_left _ _, fun e => pk36e4b9_succ_le_mul_pow ha e⟩
  obtain ⟨C0, hC0, hC0e⟩ := hC0ex
  set P : ℕ := ⌈(2 : ℝ) ^ (ε⁻¹)⌉₊
  refine ⟨C0 ^ P, pow_pos (lt_of_lt_of_le zero_lt_one hC0) P, ?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.divisors_zero, Real.zero_rpow hε.ne']
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn
  have hper : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp2) hε.le
    by_cases h : (p : ℝ) ^ ε < 2
    · simp only [h, ↓reduceIte]
      have h1 := hC0e (n.factorization p)
      have h2 : ((2 : ℝ) ^ ε) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (le_trans zero_le_one ha.le) hpa _
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one hC0))
    · simp only [h, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ^ n.factorization p ≤ ((p : ℝ) ^ ε) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_not_gt h) _
      simpa using (pk36e4b9_succ_le_two_pow (n.factorization p)).trans h2
  have h1 : (n.divisors.card : ℝ) ≤
      ∏ p ∈ n.primeFactors,
        ((if (p : ℝ) ^ ε < 2 then C0 else 1) * ((p : ℝ) ^ ε) ^ n.factorization p) := by
    rw [hcard]
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _) hper
  have h2 : ∏ p ∈ n.primeFactors, (if (p : ℝ) ^ ε < 2 then C0 else 1) ≤ C0 ^ P := by
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_right₀ hC0 ?_
    have hsub : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.range P := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      have hlt : (p : ℝ) < (2 : ℝ) ^ (ε⁻¹) :=
        (Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg p) (by norm_num : (0 : ℝ) ≤ 2) hε).mpr hp.2
      exact Nat.lt_ceil.mpr hlt
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range P))
  have h3 : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p = (n : ℝ) ^ ε := by
    have hcongr : ∀ p ∈ n.primeFactors,
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p hp
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [← Real.rpow_natCast ((p : ℝ) ^ ε) (n.factorization p),
        ← Real.rpow_mul hp0 ε (n.factorization p : ℝ),
        ← Real.rpow_natCast (p : ℝ) (n.factorization p),
        ← Real.rpow_mul hp0 (n.factorization p : ℝ) ε, mul_comm]
    rw [Finset.prod_congr rfl hcongr, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    have hnprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      exact_mod_cast Nat.prod_factorization_pow_eq_self hn
    rw [hnprod]
  rw [Finset.prod_mul_distrib, h3] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right h2 ?_)
  exact Real.rpow_nonneg (Nat.cast_nonneg n) ε

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  have : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem norm_S_le (c : ℕ) [NeZero c] (m : ℕ) (b : ZMod c) :
    ‖S c (m : ZMod c) b‖ ≤
      ((Nat.divisors c).card : ℝ) * (Real.sqrt (Nat.gcd m c) * Real.sqrt c) := by
  have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)
  have W := Conjectures.SieveParity.KloostermanGeneralWeilBound c m b.val hc
  simp only at W
  rw [dite_cond_eq_false (eq_false (NeZero.ne c))] at W
  have hS : S c (m : ZMod c) b =
      ∑ x : (ZMod c)ˣ,
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
          (((m * (x : ZMod c).val + b.val * ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℂ) /
            (c : ℂ))) := by
    unfold S
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcast :
        ((m : ZMod c) * (x : ZMod c) + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)) =
          (((m * (x : ZMod c).val + b.val * ((x⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℕ) : ℤ) :
            ZMod c) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]
  rw [hS]
  refine W.trans ?_
  have hg : Nat.gcd (Nat.gcd m b.val) c ≤ Nat.gcd m c :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _))
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  gcongr

theorem sum_sqrt_gcd_le (m N : ℕ) (hm : 0 < m) :
    ∑ i ∈ Finset.range N, Real.sqrt (Nat.gcd m (i+1)) ≤ ((Nat.divisors m).card : ℝ) * N := by
  classical
  have step1 : ∀ i ∈ Finset.range N, Real.sqrt (Nat.gcd m (i+1)) ≤
      ∑ d ∈ Nat.divisors m, (if d ∣ i + 1 then Real.sqrt d else 0) := by
    intro i _
    have hmem : Nat.gcd m (i+1) ∈ Nat.divisors m :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hm.ne'⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ i + 1 then Real.sqrt d else 0)
      (fun d _ => by positivity) hmem
    simpa [Nat.gcd_dvd_right] using this
  refine (Finset.sum_le_sum step1).trans ?_
  rw [Finset.sum_comm]
  have step2 : ∀ d ∈ Nat.divisors m,
      ∑ i ∈ Finset.range N, (if d ∣ i + 1 then Real.sqrt d else 0) ≤ (N : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

    have hcount : ((Finset.range N).filter (fun i => d ∣ i + 1)).card ≤ N / d := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div N d]
      refine Finset.card_le_card_of_injOn (fun i => i + 1) ?_ ?_
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq]
        exact ⟨⟨by omega, by omega⟩, hi.2⟩
      · intro a _ b _ h
        simpa using h
    have hcR : (((Finset.range N).filter (fun i => d ∣ i + 1)).card : ℝ) ≤ (N : ℝ) / d := by
      refine (Nat.cast_le.mpr hcount).trans ?_
      exact Nat.cast_div_le
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hsq : Real.sqrt d ≤ d := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      calc Real.sqrt d ≤ Real.sqrt d * Real.sqrt d :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr h1)
        _ = d := Real.mul_self_sqrt hdpos.le
    calc (((Finset.range N).filter (fun i => d ∣ i + 1)).card : ℝ) * Real.sqrt d
        ≤ ((N : ℝ) / d) * d := by
          apply mul_le_mul hcR hsq (Real.sqrt_nonneg _) (by positivity)
      _ = N := by field_simp
  calc ∑ d ∈ Nat.divisors m, ∑ i ∈ Finset.range N, (if d ∣ i + 1 then Real.sqrt d else 0)
      ≤ ∑ d ∈ Nat.divisors m, (N : ℝ) := Finset.sum_le_sum step2
    _ = ((Nat.divisors m).card : ℝ) * N := by rw [Finset.sum_const, nsmul_eq_mul]

end LeafWeilAux

open LeafWeilAux

theorem leaf_weil' (κ : ℝ) (hκ : 0 ≤ κ) : RegionBound RegW κ := by
  intro ω hω ε hε

  have hcont : Continuous ω := (hω.1 0).continuous
  have hcs : HasCompactSupport ω :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hω.2
  obtain ⟨B0, hB0⟩ := hcont.bounded_above_of_compact_support hcs
  set B : ℝ := max B0 0 with hBdef
  have hB : ∀ x, ‖ω x‖ ≤ B := fun x => (hB0 x).trans (le_max_left _ _)
  have hBnn : 0 ≤ B := le_max_right _ _
  obtain ⟨D, hD, hDiv⟩ := divisor_bound ε hε
  refine ⟨32 * B * D * D * 8 ^ ε + 1, by positivity, ?_⟩
  intro R m H J τ s γ hA hW
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hH0 : (0 : ℝ) < H := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  set C : ℝ := H * Real.sqrt R with hCdef
  set P : ℝ := ((R : ℝ) * m * J * C) ^ ε with hPdef
  set N : ℕ := ⌈(5/2 : ℝ) * H⌉₊ with hNdef
  have hNle : (N : ℝ) ≤ 4 * H := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (5/2) * H by positivity)
    linarith
  have hsqrtR : 1 ≤ Real.sqrt (R : ℝ) := Real.one_le_sqrt.mpr hR1

  have hpow : (N : ℝ) ^ ε * (m : ℝ) ^ ε ≤ 8 ^ ε * P := by
    have hbase : (4 * H) * m ≤ 8 * ((R : ℝ) * m * J * C) := by
      have h1 : (m : ℝ) * H * J ≤ ((R : ℝ) * Real.sqrt R) * (m * H * J) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hR1 hsqrtR)
      have h2 : (m : ℝ) * H * (1/2) ≤ m * H * J := mul_le_mul_of_nonneg_left hJ (by positivity)
      have h3 : (R : ℝ) * m * J * C = ((R : ℝ) * Real.sqrt R) * (m * H * J) := by
        rw [hCdef]; ring
      rw [h3]; nlinarith
    calc (N : ℝ) ^ ε * (m : ℝ) ^ ε = ((N : ℝ) * m) ^ ε :=
          (Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)).symm
      _ ≤ (8 * ((R : ℝ) * m * J * C)) ^ ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          nlinarith
      _ = 8 ^ ε * P := Real.mul_rpow (by norm_num) (by positivity)

  have hinner : ∀ j : ℕ, ‖inner ω R m H τ s j‖ ≤ B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) := by
    intro j
    unfold inner
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range N,
        ‖(if (i+1).Coprime R then
          ω ((i+1 : ℕ) / H) * phase (τ * ((i+1 : ℕ) / H)) *
            S (i+1) (m : ZMod (i+1)) ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
          else 0)‖ ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * Real.sqrt (Nat.gcd m (i+1)) := by
      intro i hi
      have hiN : ((i + 1 : ℕ) : ℝ) ≤ N := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      split_ifs
      · rw [norm_mul, norm_mul, norm_phase, mul_one]
        have hS := norm_S_le (i+1) m
          ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)
        have htau : ((Nat.divisors (i+1)).card : ℝ) ≤ D * (N : ℝ) ^ ε :=
          (hDiv (i+1)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hiN hε.le) hD.le)
        have hsq : Real.sqrt ((i+1 : ℕ) : ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt hiN
        calc ‖ω ((i+1 : ℕ) / H)‖ * ‖S (i+1) (m : ZMod (i+1))
              ((s : ZMod (i+1)) * (j : ZMod (i+1)) * (R : ZMod (i+1))⁻¹)‖
            ≤ B * (((Nat.divisors (i+1)).card : ℝ) *
                (Real.sqrt (Nat.gcd m (i+1)) * Real.sqrt ((i+1 : ℕ) : ℝ))) :=
              mul_le_mul (hB _) hS (norm_nonneg _) hBnn
          _ ≤ B * ((D * (N : ℝ) ^ ε) * (Real.sqrt (Nat.gcd m (i+1)) * Real.sqrt N)) := by
              gcongr
          _ = B * (D * (N : ℝ) ^ ε) * Real.sqrt N * Real.sqrt (Nat.gcd m (i+1)) := by ring
      · rw [norm_zero]; positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum := sum_sqrt_gcd_le m N hm
    have htaum := hDiv m
    have hsqN : Real.sqrt N ≤ 2 * Real.sqrt H := by
      calc Real.sqrt N ≤ Real.sqrt (4 * H) := Real.sqrt_le_sqrt hNle
        _ = 2 * Real.sqrt H := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    calc B * (D * (N : ℝ) ^ ε) * Real.sqrt N * ∑ i ∈ Finset.range N, Real.sqrt (Nat.gcd m (i+1))
        ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * (((Nat.divisors m).card : ℝ) * N) := by
          gcongr
      _ ≤ B * (D * (N : ℝ) ^ ε) * Real.sqrt N * ((D * (m : ℝ) ^ ε) * N) := by
          gcongr
      _ = B * D * D * ((N : ℝ) ^ ε * (m : ℝ) ^ ε) * (Real.sqrt N * N) := by ring
      _ ≤ B * D * D * (8 ^ ε * P) * ((2 * Real.sqrt H) * (4 * H)) := by
          gcongr
      _ = B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) := by ring

  have hcardJ : ((Jd J).card : ℝ) ≤ 4 * J := by
    unfold Jd
    rw [Nat.card_Ioc]
    have hfl : ⌊J⌋₊ ≤ ⌊2 * J⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub hfl]
    have h1 : (⌊2 * J⌋₊ : ℝ) ≤ 2 * J := Nat.floor_le (by linarith)
    have h2 : J < (⌊J⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one J
    linarith
  have hCS : ∑ j ∈ Jd J, ‖γ j‖ ≤ 2 * Real.sqrt J * Anorm J γ := by
    have h := sq_sum_le_card_mul_sum_sq (s := Jd J) (f := fun j => ‖γ j‖)
    have h' : ∑ j ∈ Jd J, ‖γ j‖ ≤ Real.sqrt (((Jd J).card : ℝ) * ∑ j ∈ Jd J, ‖γ j‖ ^ 2) :=
      (le_abs_self _).trans (Real.abs_le_sqrt h)
    refine h'.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Anorm]
    gcongr
    calc Real.sqrt ((Jd J).card : ℝ) ≤ Real.sqrt (4 * J) := Real.sqrt_le_sqrt hcardJ
      _ = 2 * Real.sqrt J := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]

  set Mx : ℝ := max (H * Real.sqrt R) (max (H * Real.sqrt J) (Real.sqrt ((m : ℝ) * J))) with hMx
  have hreg : H * Real.sqrt H * Real.sqrt J ≤ Mx := by
    rcases hW with h | h
    · have : H * Real.sqrt H * Real.sqrt J ≤ H * Real.sqrt R := by
        rw [mul_assoc, ← Real.sqrt_mul hH0.le]
        gcongr
      exact this.trans (le_max_left _ _)
    · have : H * Real.sqrt H * Real.sqrt J ≤ Real.sqrt ((m : ℝ) * J) := by
        have hsq : (H * Real.sqrt H * Real.sqrt J) ^ 2 = H ^ 3 * J := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hH0.le, Real.sq_sqrt hJ0.le]; ring
        have h3 : H ^ 3 * J ≤ (m : ℝ) * J := mul_le_mul_of_nonneg_right h hJ0.le
        calc H * Real.sqrt H * Real.sqrt J = Real.sqrt ((H * Real.sqrt H * Real.sqrt J) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((m : ℝ) * J) := Real.sqrt_le_sqrt (hsq ▸ h3)
      exact this.trans ((le_max_right _ _).trans' (le_max_right _ _))
  have hlow := shape_lower κ ε hκ hε.le R m H J τ γ hR hm hH hJ
  have hτ : (1 : ℝ) ≤ (1 + |τ|) ^ (7 : ℕ) := one_le_pow₀ (by linarith [abs_nonneg τ])
  have hPnn : 0 ≤ P := by positivity
  have hAnn : 0 ≤ Anorm J γ := Real.sqrt_nonneg _
  have hMxnn : 0 ≤ Mx := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hshape_lb : (1/2 : ℝ) * Mx * Anorm J γ * P ≤ shape κ ε R m H J τ γ := by
    refine le_trans ?_ hlow
    have : 0 ≤ (1/2 : ℝ) * Mx * Anorm J γ * P := by positivity
    calc (1/2 : ℝ) * Mx * Anorm J γ * P = (1/2 : ℝ) * Mx * Anorm J γ * P * 1 := by ring
      _ ≤ (1/2 : ℝ) * Mx * Anorm J γ * P * (1 + |τ|) ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_left hτ this
  have hshape_nn : 0 ≤ shape κ ε R m H J τ γ :=
    le_trans (by positivity) hshape_lb

  set I : ℝ := B * D * D * (8 ^ ε * P) * (8 * (H * Real.sqrt H)) with hIdef
  have hInn : 0 ≤ I := by positivity
  have hL : LHS ω R m H J τ s γ ≤ I * ∑ j ∈ Jd J, ‖γ j‖ := by
    unfold LHS
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, mul_comm I]
    exact mul_le_mul_of_nonneg_left (hinner j) (norm_nonneg _)
  calc LHS ω R m H J τ s γ ≤ I * ∑ j ∈ Jd J, ‖γ j‖ := hL
    _ ≤ I * (2 * Real.sqrt J * Anorm J γ) := mul_le_mul_of_nonneg_left hCS hInn
    _ = (16 * B * D * D * 8 ^ ε) * ((H * Real.sqrt H * Real.sqrt J) * Anorm J γ * P) := by
        rw [hIdef]; ring
    _ ≤ (16 * B * D * D * 8 ^ ε) * (Mx * Anorm J γ * P) := by
        gcongr
    _ = (32 * B * D * D * 8 ^ ε) * ((1/2 : ℝ) * Mx * Anorm J γ * P) := by ring
    _ ≤ (32 * B * D * D * 8 ^ ε) * shape κ ε R m H J τ γ :=
        mul_le_mul_of_nonneg_left hshape_lb (by positivity)
    _ ≤ (32 * B * D * D * 8 ^ ε + 1) * shape κ ε R m H J τ γ := by
        nlinarith

end BlueMod
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainDefs.lean (this project)
section
namespace BlueMod.FI

open MeasureTheory Set
open scoped ContDiff

noncomputable def klR (R m : ℕ) (n : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else @S c ⟨h⟩ (m : ZMod c) ((n : ZMod c) * (R : ZMod c)⁻¹)

noncomputable def xarg (R m j c : ℕ) : ℝ :=
  4 * Real.pi * Real.sqrt ((m : ℝ) * j) / (c * Real.sqrt R)

noncomputable def geoJ (s : ℤ) (R m j : ℕ) (φ : ℝ → ℂ) : ℂ :=
  ∑' c : ℕ, if c ≠ 0 ∧ c.Coprime R then
    klR R m (s * j) c * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) * φ (xarg R m j c) else 0

noncomputable def geo (s : ℤ) (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∑ j ∈ I, b j * geoJ s R m j φ

noncomputable def x0 (R m : ℕ) (H J : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt ((m : ℝ) * J) / (H * Real.sqrt R)

noncomputable def twist (γ : ℕ → ℂ) (J t : ℝ) (j : ℕ) : ℂ :=
  γ j * ((((j : ℝ) / J : ℝ) : ℂ) ^ (-(t : ℂ) * Complex.I / 2))

def jSet (I : Finset ℕ) : Finset ℤ := I.map Nat.castEmbedding

def jCoef (b : ℕ → ℂ) (n : ℤ) : ℂ := b n.toNat

noncomputable def euler : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, φ => φ
  | a + 1, φ => fun x => (x : ℂ) * deriv (euler a φ) x

def TestClass (x0 c1 N : ℝ) (φ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Set.Icc (x0 / c1) (c1 * x0) ∧
    ∀ a : ℕ, a ≤ 6 → ∀ x : ℝ, ‖euler a φ x‖ ≤ N

noncomputable def dil (lam : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / lam : ℝ) : ℂ) * φ (x / lam)

noncomputable def tpar (r : ℝ) : ℝ := Real.sqrt (r - 1 / 4)

noncomputable def thpar (r : ℝ) : ℝ := Real.sqrt (1 / 4 - r)

noncomputable def kerK (r x : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh v)) *
    (Real.cosh (2 * thpar r * v) * Real.cos (2 * tpar r * v))

noncomputable def multOpp (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  2 * ∫ x in Ioi (0 : ℝ), ((kerK r x / x : ℝ) : ℂ) * φ x

noncomputable def multHol (φ : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.besselJ ((k - 1 : ℕ) : ℂ) (x : ℂ) / (x : ℂ) * φ x

noncomputable def multSame0 (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  let ν : ℂ := 2 * ((thpar r : ℂ) + (tpar r : ℂ) * Complex.I)
  2 * ∫ x in Ioi (0 : ℝ), (Complex.besselJ ν (x : ℂ) - Complex.besselJ (-ν) (x : ℂ)) /
      Complex.sin (Real.pi * ν) / (x : ℂ) * φ x

noncomputable def multSame (φ : ℝ → ℂ) (r : ℝ) : ℂ :=
  if r = 1 / 4 then Filter.limUnder (nhdsWithin (1 / 4 : ℝ) {1 / 4}ᶜ) (multSame0 φ) else multSame0 φ r

noncomputable def wdec (x0 y : ℝ) : ℝ := (x0 / max x0 y) ^ 3

noncomputable def rho (x0 r : ℝ) : ℝ := 1 / Real.cosh (Real.pi * tpar r) * wdec x0 (tpar r)

structure SpecModel where
  μ : ℕ → Finset ℤ → (ℤ → ℂ) → ℝ → Measure ℝ
  finite : ∀ R I a U, IsFiniteMeasure (μ R I a U)
  hol : ℕ → Finset ℤ → (ℤ → ℂ) → ℕ → ℝ
  hol_nonneg : ∀ R I a k, 0 ≤ hol R I a k

noncomputable def massM (Mo : SpecModel) (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U x0 : ℝ) : ℝ :=
  ∫ r, rho x0 r ∂(Mo.μ R I a U)

noncomputable def massH (Mo : SpecModel) (R : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (Kh : ℕ) (x0 : ℝ) : ℝ :=
  ∑ k ∈ Finset.range Kh, wdec x0 k * Mo.hol R I a k

def one : ℤ → ℂ := fun _ => 1

def KuzOppCS (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (ρ : ℝ → ℝ) (B ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → ContDiff ℝ ∞ φ →
    (∃ l u : ℝ, 0 < l ∧ Function.support φ ⊆ Set.Icc l u) →
    Measurable ρ → (∀ r, 0 ≤ ρ r) → (∀ r, ρ r ≤ 1) → 0 ≤ B →
    (∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multOpp (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R {-(m : ℤ)} one U) ≤ ΛM) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV) →
    ‖geo (-1) R m I b φ‖ ≤ K * B * Real.sqrt ΛM * Real.sqrt ΛV

def KuzSameCS (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (ρ : ℝ → ℝ) (w : ℕ → ℝ)
      (B BH ΛM ΛV ΛMh ΛVh : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → ContDiff ℝ ∞ φ →
    (∃ l u : ℝ, 0 < l ∧ Function.support φ ⊆ Set.Icc l u) →
    Measurable ρ → (∀ r, 0 ≤ ρ r) → (∀ r, ρ r ≤ 1) → (∀ k, 0 ≤ w k) → (∀ k, w k ≤ 1) →
    0 ≤ B → 0 ≤ BH →
    (∀ lam : ℝ, 1 ≤ lam → ∀ r : ℝ, 3 / 16 ≤ r → ‖multSame (dil lam φ) r‖ ≤ B * lam ^ 6 * ρ r) →
    (∀ k : ℕ, 2 ≤ k → ‖multHol φ k‖ ≤ BH * w k) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R {(m : ℤ)} one U) ≤ ΛM) →
    (∀ U : ℝ, ∫ r, ρ r ∂(Mo.μ R (jSet I) (jCoef b) U) ≤ ΛV) →
    (∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, w k * Mo.hol R {(m : ℤ)} one k ≤ ΛMh) →
    (∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, w k * Mo.hol R (jSet I) (jCoef b) k ≤ ΛVh) →
    ‖geo 1 R m I b φ‖ ≤ K * (B * Real.sqrt ΛM * Real.sqrt ΛV + BH * Real.sqrt ΛMh * Real.sqrt ΛVh)

def OppPost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 1 ≤ y0 → TestClass y0 4 N φ →
    (∀ U : ℝ, massM Mo R {-(m : ℤ)} one U y0 ≤ ΛM) →
    (∀ U : ℝ, massM Mo R (jSet I) (jCoef b) U y0 ≤ ΛV) →
    ‖geo (-1) R m I b φ‖ ≤ K * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV

def SamePost (Mo : SpecModel) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (I : Finset ℕ) (b : ℕ → ℂ) (φ : ℝ → ℂ) (y0 N ΛM ΛV : ℝ),
    0 < R → 0 < m → (∀ j ∈ I, 0 < j) → 1 ≤ y0 → TestClass y0 4 N φ →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R {(m : ℤ)} one U y0 + massH Mo R {(m : ℤ)} one Kh y0 ≤ ΛM) →
    (∀ (U : ℝ) (Kh : ℕ), massM Mo R (jSet I) (jCoef b) U y0 + massH Mo R (jSet I) (jCoef b) Kh y0 ≤ ΛV) →
    ‖geo 1 R m I b φ‖ ≤ K * N / y0 * Real.sqrt ΛM * Real.sqrt ΛV

def SieveSum (Mo : SpecModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (P T U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → 1 ≤ T → (∀ n ∈ I, n ≠ 0 ∧ (n.natAbs : ℝ) ≤ 2 * P) →
    ∫ r in Set.Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂(Mo.μ R I a U) ≤
      K * (T ^ 2 + P / R) * ((R : ℝ) * (P + 1) * T) ^ ε * ∑ n ∈ I, ‖a n‖ ^ 2

def SieveSumHol (Mo : SpecModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (P T : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → 1 ≤ T → (∀ n ∈ I, 0 < n ∧ (n : ℝ) ≤ 2 * P) →
    ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Mo.hol R I a k ≤
      K * (T ^ 2 + P / R) * ((R : ℝ) * (P + 1) * T) ^ ε * ∑ n ∈ I, ‖a n‖ ^ 2

def MassFixed (Mo : SpecModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (n : ℤ) (T U : ℝ), 0 < R → n ≠ 0 → 1 ≤ T →
    ∫ r in Set.Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂(Mo.μ R {n} one U) ≤
      K * (T ^ 2 + Real.sqrt ((Nat.gcd R n.natAbs : ℝ) * n.natAbs) / R) *
        ((R : ℝ) * n.natAbs * T) ^ ε

def MassFixedHol (Mo : SpecModel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ (R m : ℕ) (T : ℝ), 0 < R → 0 < m → 1 ≤ T →
    ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Mo.hol R {(m : ℤ)} one k ≤
      K * (T ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) * ((R : ℝ) * m * T) ^ ε

end BlueMod.FI
end

-- Source: Erdos287/TauCetiPort/Smooth/FrequencyEnvelope.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.TauCetiPort.Smooth

noncomputable section

theorem summable_frequencyEnvelope (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℤ => (1 + (n.natAbs : ℝ)) ^ k *
      Real.exp (-b * (n.natAbs : ℝ))) := by
  have hn : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ k * Real.exp (-b * (n : ℝ))) := by
    apply (summable_nat_add_iff 1).1
    have ht := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hb)
    apply (Summable.mul_left ((2 : ℝ) ^ k) ht).of_nonneg_of_le
    · intro n
      positivity
    · intro n
      simp only [Nat.cast_add, Nat.cast_one]
      have hp : (1 + ((n : ℝ) + 1)) ^ k ≤ (2 * ((n : ℝ) + 1)) ^ k := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        _ ≤ (2 * ((n : ℝ) + 1)) ^ k * Real.exp (-b * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
        _ = _ := by rw [mul_pow]; ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa using hn
  · simpa using hn

end

end Erdos287.TauCetiPort.Smooth
end
end

-- Source: Erdos287/KuznetsovRadial/SameSignSonineBeta.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
seal Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin
section

namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set

theorem integral_pow_one_sub_pow_complex (j k : ℕ) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ j * (1 - (t : ℂ)) ^ k) =
      (j.factorial : ℂ) * (k.factorial : ℂ) / ((j + k + 1).factorial : ℂ) := by
  have hj : 0 < Complex.re ((j : ℂ) + 1) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hk : 0 < Complex.re ((k : ℂ) + 1) := by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  have hh := Complex.Gamma_mul_Gamma_eq_betaIntegral hj hk
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (j : ℂ) + 1 + ((k : ℂ) + 1) = ((j + k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hh
  have he : Complex.betaIntegral ((j : ℂ) + 1) ((k : ℂ) + 1) =
      ∫ t : ℝ in 0..1, (t : ℂ) ^ j * (1 - (t : ℂ)) ^ k := by
    simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast]
  rw [he] at hh
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero (j + k + 1))).mpr
    (by simpa only [mul_comm] using hh.symm)

end

end Erdos287.KuznetsovRadial
end
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/PL_BesselInt.lean (this project)
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors

Adapted from google-deepmind/formal-papers (Apache-2.0),
PaperLib/Analysis/SpecialFunctions/Bessel.lean; modified
(Mathlib-only: the TauCeti helpers `hasSum_regularizedHGFun`, `regularizedHGFunCoeff_zero_singleton`
and `integral_cexp_intCast_mul_mul_I` are re-proved locally; non-`module` Syntax; namespace
`BlueMod.FI.PLBessel`; the series bound `norm_besselJ_natCast_le` is new).
Header reproduced with characters removed that this platform's file guard forbids.
-/
section
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Nat Topology Real

namespace BlueMod.FI.PLBessel

lemma regularizedHGFunCoeff_zero_singleton (u : ℂ) (j : ℕ) :
    regularizedHGFunCoeff 0 {u} j = 1 / ((j.factorial : ℂ) * Gamma (u + j)) := by
  simp [regularizedHGFunCoeff]

lemma hasSum_regularizedHGFun_zero (b : Multiset ℂ) (z : ℂ) :
    HasSum (fun j : ℕ => regularizedHGFunCoeff 0 b j * z ^ j) (regularizedHGFun 0 b z) := by
  have hs : Summable fun j : ℕ => z ^ j * regularizedHGFunCoeff 0 b j :=
    summable_pow_mul_regularizedHGFunCoeff_zero z
  have h1 : regularizedHGFun 0 b z = ∑' j : ℕ, regularizedHGFunCoeff 0 b j * z ^ j := by
    have e := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) (regularizedHGFunCoeff 0 b) z
    simp only [smul_eq_mul] at e
    exact e
  rw [h1]
  have hs' : Summable fun j : ℕ => regularizedHGFunCoeff 0 b j * z ^ j :=
    hs.congr fun j => mul_comm _ _
  exact hs'.hasSum

lemma integral_cexp_intCast_mul_mul_I (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, exp ((m : ℂ) * θ * I)) =
      if m = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      ite_true]
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
    have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
    have e : (fun θ : ℝ => exp ((m : ℂ) * θ * I)) = fun θ : ℝ => exp (((m : ℂ) * I) * θ) := by
      funext θ; ring_nf
    rw [e, integral_exp_mul_complex hc]
    have h2 : exp (((m : ℂ) * I) * (Real.pi : ℂ)) = exp (((m : ℂ) * I) * ((-Real.pi : ℝ) : ℂ)) := by
      have hper := exp_int_mul_two_pi_mul_I m
      have : ((m : ℂ) * I) * (Real.pi : ℂ) =
          ((m : ℂ) * I) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, hper, mul_one]
    rw [h2, sub_self, zero_div]

theorem hasSum_besselJ_natCast (n : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => (-1 : ℂ) ^ j * (z / 2) ^ (2 * j + n) /
      (j.factorial * (j + n).factorial)) (besselJ n z) := by
  have h := (hasSum_regularizedHGFun_zero {(n : ℂ) + 1} (-(z / 2) ^ 2)).mul_left ((z / 2) ^ n)
  have e : besselJ (n : ℂ) z = (z / 2) ^ n *
      regularizedHGFun 0 {(n : ℂ) + 1} (-(z / 2) ^ 2) := by
    rw [besselJ_def]; simp only [cpow_natCast]
  rw [e]
  refine h.congr_fun fun j => ?_
  rw [regularizedHGFunCoeff_zero_singleton]
  have hgam : Gamma ((n : ℂ) + 1 + j) = ((j + n).factorial : ℂ) := by
    rw [show (n : ℂ) + 1 + j = ((j + n : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
  rw [hgam, show (-(z / 2) ^ 2) ^ j = (-1 : ℂ) ^ j * ((z / 2) ^ 2) ^ j by
    rw [show -(z / 2) ^ 2 = (-1 : ℂ) * (z / 2) ^ 2 by ring, mul_pow]]
  rw [show 2 * j + n = n + 2 * j by ring, pow_add, pow_mul]
  field_simp

private lemma pke73f7d_laurent_term_eq (z : ℂ) {t : ℂ} (ht : t ≠ 0) (k j : ℕ) :
    ((z * t / 2) ^ k / k.factorial) * ((-z / (2 * t)) ^ j / j.factorial) =
      ((-1 : ℂ) ^ j * (z / 2) ^ (k + j) / (k.factorial * j.factorial)) * t ^ ((k : ℤ) - j) := by
  have hpow : (z * t / 2) ^ k * (-z / (2 * t)) ^ j =
      (-1 : ℂ) ^ j * (z / 2) ^ (k + j) * t ^ ((k : ℤ) - j) := by
    rw [show z * t / 2 = (z / 2) * t by ring,
      show -z / (2 * t) = (-1 : ℂ) * (z / 2) * t⁻¹ by field_simp [ht],
      mul_pow, mul_pow, mul_pow, inv_pow, zpow_sub₀ ht, zpow_natCast, zpow_natCast, pow_add,
      div_eq_mul_inv]
    ring
  rw [div_mul_div_comm, hpow, mul_div_right_comm]

theorem hasSum_besselJ_mul_zpow (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℤ => besselJ n z * t ^ n) (exp (z / 2 * (t - t⁻¹))) := by
  let a : ℕ → ℂ := fun k => (z * t / 2) ^ k / k.factorial
  let b : ℕ → ℂ := fun j => (-z / (2 * t)) ^ j / j.factorial
  have ha : HasSum a (exp (z * t / 2)) := by
    simpa [a, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * t / 2)
  have hb : HasSum b (exp (-z / (2 * t))) := by
    simpa [b, exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-z / (2 * t))
  have ha_norm : Summable fun k => ‖a k‖ :=
    (Real.summable_pow_div_factorial ‖z * t / 2‖).congr fun k => by simp [a, norm_pow]
  have hb_norm : Summable fun j => ‖b j‖ :=
    (Real.summable_pow_div_factorial ‖-z / (2 * t)‖).congr fun j => by simp [b, norm_pow]
  have hprod : HasSum (fun p : ℕ × ℕ => a p.1 * b p.2) (exp (z / 2 * (t - t⁻¹))) := by
    convert ha.mul hb (summable_mul_of_summable_norm ha_norm hb_norm) using 1
    rw [← Complex.exp_add]; congr 1; field_simp [ht]; ring
  let fib : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - p.2
  have hsigma := ((Equiv.sigmaFiberEquiv fib).hasSum_iff.mpr hprod)
  refine hsigma.sigma fun n => ?_
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg n
  rcases hm with rfl | rfl
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = (m : ℤ)} :=
      { toFun := fun j => ⟨(j + m, j), by dsimp [fib]; omega⟩
        invFun := fun p => p.1.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ => Subtype.ext <| Prod.ext
          (by have hk : (k : ℤ) - j = m := hkj; dsimp; omega) rfl }
    rw [← e.hasSum_iff]
    refine ((hasSum_besselJ_natCast m z).mul_right (t ^ (m : ℤ))).congr_fun fun j => ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [pke73f7d_laurent_term_eq z ht, show j + m + j = 2 * j + m by omega,
      show ((j + m : ℕ) : ℤ) - j = m by omega, mul_comm ((j + m).factorial : ℂ)]
  · let e : ℕ ≃ {p : ℕ × ℕ // fib p = -(m : ℤ)} :=
      { toFun := fun j => ⟨(j, j + m), by dsimp [fib]; omega⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨k, j⟩, hkj⟩ => Subtype.ext <| Prod.ext rfl
          (by have hk : (k : ℤ) - j = -m := hkj; dsimp; omega) }
    rw [← e.hasSum_iff, Int.cast_neg, besselJ_neg_int]
    refine (((hasSum_besselJ_natCast m z).mul_left ((-1 : ℂ) ^ (m : ℤ))).mul_right
      (t ^ (-(m : ℤ)))).congr_fun fun j => ?_
    simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply]
    dsimp [e, a, b]
    rw [pke73f7d_laurent_term_eq z ht]
    have hsign : (-1 : ℂ) ^ (m : ℤ) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (j + m) := by
      rw [zpow_natCast, ← pow_add, add_comm]
    rw [show j + (j + m) = 2 * j + m by omega, show (j : ℤ) - (j + m : ℕ) = -(m : ℤ) by omega,
      ← mul_div_assoc, ← mul_assoc ((-1 : ℂ) ^ (m : ℤ)), hsign]

theorem hasSum_jacobiAnger (z : ℂ) (θ : ℝ) :
    HasSum (fun n : ℤ => besselJ n z * exp (I * n * θ)) (exp (I * z * Real.sin θ)) := by
  have h := hasSum_besselJ_mul_zpow z (Complex.exp_ne_zero (I * θ))
  have hexp : z / 2 * (exp (I * θ) - (exp (I * θ))⁻¹) = I * z * Real.sin θ := by
    rw [← Complex.exp_neg, ofReal_sin, Complex.sin, show -(I * (θ : ℂ)) = -(θ : ℂ) * I by ring,
      show I * (θ : ℂ) = (θ : ℂ) * I by ring, show -(θ : ℂ) * I = -((θ : ℂ) * I) by ring]
    linear_combination z * (exp ((θ : ℂ) * I) - exp (-((θ : ℂ) * I))) / 2 * I_sq
  rw [hexp] at h
  refine h.congr_fun fun n => ?_
  rw [← exp_int_mul]; congr 2; ring

theorem summable_norm_besselJ_int (z : ℂ) :
    Summable fun n : ℤ => ‖besselJ n z‖ := by
  have hnat : Summable fun m : ℕ => ‖besselJ (m : ℂ) z‖ := by
    set C : ℝ := Real.exp ((‖z‖ / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      ((Real.summable_pow_div_factorial (‖z‖ / 2)).mul_left C)
    have hterm_le (j : ℕ) :
        ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + m) / (j.factorial * (j + m).factorial)‖ ≤
          (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
      have hfac : (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left m j))
      calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * (j + m).factorial)
          ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ m / ((j.factorial : ℝ) * m.factorial) := by gcongr
        _ = (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial) := by ring
    have hsum_dom : HasSum (fun j : ℕ =>
        (((‖z‖ / 2) ^ 2) ^ j / j.factorial) * ((‖z‖ / 2) ^ m / m.factorial))
        (C * ((‖z‖ / 2) ^ m / m.factorial)) := by
      have hexp : HasSum (fun j : ℕ => ((‖z‖ / 2) ^ 2) ^ j / j.factorial) C := by
        simpa [C, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((‖z‖ / 2) ^ 2)
      exact hexp.mul_right _
    have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    rw [← (hasSum_besselJ_natCast m z).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub_sum).trans
      ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans hsum_dom.tsum_eq.le)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m => ?_⟩
  rw [Int.cast_neg, besselJ_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    Int.cast_natCast]

theorem besselJ_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJ n z = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ)) := by
  have hdom : HasSum (fun m : ℤ => ∫ θ in (-Real.pi)..Real.pi,
        besselJ m z * exp (((m - n : ℤ) : ℂ) * θ * I))
      (∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => ‖besselJ m z‖) (fun m => by fun_prop)
      (fun m => ae_of_all _ fun θ _ => ?_)
      (ae_of_all _ fun _ _ => summable_norm_besselJ_int z)
      intervalIntegrable_const (ae_of_all _ fun θ _ => ?_)
    · rw [norm_mul, show ((m - n : ℤ) : ℂ) * θ * I = (((m - n : ℤ) * θ : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
    · convert (hasSum_jacobiAnger z θ).mul_right (exp (-I * n * θ)) using 1
      · ext m; symm; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      · rw [← Complex.exp_add]; congr 1; ring
  have heval (m : ℤ) : (∫ θ in (-Real.pi)..Real.pi,
      besselJ m z * exp (((m - n : ℤ) : ℂ) * θ * I)) =
      if m = n then 2 * (Real.pi : ℂ) * besselJ n z else 0 := by
    rw [intervalIntegral.integral_const_mul, integral_cexp_intCast_mul_mul_I]
    by_cases hmn : m = n
    · subst hmn; simp; ring
    · simp [hmn, sub_ne_zero.mpr hmn]
  simp_rw [heval] at hdom
  have hsingle := (hasSum_ite_eq n (2 * (Real.pi : ℂ) * besselJ n z)).unique hdom
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← hsingle, inv_mul_cancel_left₀ hpi]

theorem norm_besselJ_natCast_le (n : ℕ) (z : ℂ) :
    ‖besselJ (n : ℂ) z‖ ≤ (‖z‖ / 2) ^ n / n.factorial * Real.exp ((‖z‖ / 2) ^ 2 / (n + 1)) := by
  set q : ℝ := (‖z‖ / 2) ^ 2 / (n + 1)
  have hq : 0 ≤ q := by positivity
  have hterm_le (j : ℕ) :
      ‖(-1 : ℂ) ^ j * (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial)‖ ≤
        (q ^ j / j.factorial) * ((‖z‖ / 2) ^ n / n.factorial) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
      Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast, pow_add, pow_mul]
    have hfac : ((n.factorial : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ j ≤ ((j + n).factorial : ℝ) := by
      have := Nat.factorial_mul_pow_le_factorial (m := n) (n := j)
      rw [show n + j = j + n by ring] at this
      exact_mod_cast this
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) < (j.factorial : ℝ) * ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ j) := by positivity
    calc ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ n / ((j.factorial : ℝ) * (j + n).factorial)
        ≤ ((‖z‖ / 2) ^ 2) ^ j * (‖z‖ / 2) ^ n / ((j.factorial : ℝ) * ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ j)) := by
          apply div_le_div_of_nonneg_left (by positivity) hpos
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          push_cast at hfac
          exact hfac
      _ = (q ^ j / j.factorial) * ((‖z‖ / 2) ^ n / n.factorial) := by
          simp only [q, div_pow]
          field_simp
  have hsum_dom : HasSum (fun j : ℕ => (q ^ j / j.factorial) * ((‖z‖ / 2) ^ n / n.factorial))
      (Real.exp q * ((‖z‖ / 2) ^ n / n.factorial)) := by
    have hexp : HasSum (fun j : ℕ => q ^ j / j.factorial) (Real.exp q) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp q
    exact hexp.mul_right _
  have hsub_sum := hsum_dom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  rw [← (hasSum_besselJ_natCast n z).tsum_eq]
  refine (norm_tsum_le_tsum_norm hsub_sum).trans
    ((Summable.tsum_le_tsum hterm_le hsub_sum hsum_dom.summable).trans ?_)
  rw [hsum_dom.tsum_eq, mul_comm]

end BlueMod.FI.PLBessel
end
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseDefs.lean (this project)
section
namespace BlueMod.FI

noncomputable section

open MeasureTheory Set Filter
open Erdos287.BesselTransform (holomorphicTransform sameSignTransform sameSignKernel)
open scoped Topology ContDiff

structure SlabTest where

  f : ℝ → ℂ

  a : ℝ

  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  smooth : ContDiff ℝ ∞ f
  supp : ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b

def neumannTerm (f : ℝ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * (n : ℂ)) * holomorphicTransform f n * Complex.besselJ (n : ℂ) z

def neumannPart (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, neumannTerm f (2 * k + 1) z

def searsWeight (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((t * Real.tanh (Real.pi * t) : ℝ) : ℂ) * sameSignTransform f (t : ℂ)

def searsPart (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (4 / Real.pi ^ 2 : ℂ) * ∫ t : ℝ in Ioi 0, searsWeight f t * sameSignKernel (t : ℂ) x

def SlabInversion : Prop :=
  ∀ φ : SlabTest, ∀ x : ℝ, 0 < x → φ.f x = neumannPart φ.f x + searsPart φ.f x

end

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/InverseNeumann.lean (this project)
section
namespace BlueMod.FI

noncomputable section

open MeasureTheory Set Filter Erdos287.BesselSeries
open Erdos287.BesselTransform (holomorphicTransform)
open scoped Topology ContDiff

theorem norm_besselJ_nat_le (n : ℕ) (z : ℂ) :
    ‖Complex.besselJ (n : ℂ) z‖ ≤
      (‖z‖ / 2) ^ n / (n.factorial : ℝ) * Real.exp (‖z‖ ^ 2 / 3) := by
  have hν : -(1 / 4 : ℝ) ≤ (n : ℂ).re := by
    simp only [Complex.natCast_re]
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hν' : -(1 / 2 : ℝ) ≤ (n : ℂ).re := by linarith
  let w := -(z / 2) ^ 2
  have hw : 4 * ‖w‖ / 3 = ‖z‖ ^ 2 / 3 := by
    simp only [w, norm_neg, norm_pow, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    ring
  have hcoeff (j : ℕ) : ‖term w (n : ℂ) j‖ ≤ (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ) := by
    have hh := norm_term_le_factorial hν w j
    rw [hw] at hh
    apply hh.trans
    have hj : (1 : ℝ) ≤ j.factorial := by
      exact_mod_cast (show 1 ≤ j.factorial by have hh := Nat.factorial_pos j; omega)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hsum : ‖∑' j : ℕ, term w (n : ℂ) j‖ ≤ Real.exp (‖z‖ ^ 2 / 3) := by
    apply (norm_tsum_le_tsum_norm (summable_norm_term_all hν' w)).trans
    have hh := (summable_norm_term_all hν' w).tsum_le_tsum hcoeff
      (Real.summable_pow_div_factorial (‖z‖ ^ 2 / 3))
    have he : (∑' j : ℕ, (‖z‖ ^ 2 / 3) ^ j / (j.factorial : ℝ)) = Real.exp (‖z‖ ^ 2 / 3) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (‖z‖ ^ 2 / 3)).tsum_eq
    exact hh.trans_eq he
  rw [Complex.besselJ, regularized_eq_tsum hν', Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
    norm_mul, norm_pow, norm_div, norm_div, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity)) (by positivity)).trans_eq
  ring

namespace SlabTest

variable (φ : SlabTest)

lemma b_pos : 0 < φ.b := φ.ha.trans_le φ.hab

lemma f_eq_zero_of_lt {x : ℝ} (hx : x < φ.a) : φ.f x = 0 := by
  by_contra h
  exact absurd (φ.supp x h).1 (not_le.mpr hx)

lemma f_eq_zero_of_gt {x : ℝ} (hx : φ.b < x) : φ.f x = 0 := by
  by_contra h
  exact absurd (φ.supp x h).2 (not_le.mpr hx)

theorem integrableOn_div : IntegrableOn (fun x : ℝ => φ.f x / (x : ℂ)) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => φ.f x / (x : ℂ)) (Icc φ.a φ.b) := by
    apply φ.smooth.continuous.continuousOn.div Complex.continuous_ofReal.continuousOn
    intro x hx
    exact Complex.ofReal_ne_zero.mpr (φ.ha.trans_le hx.1).ne'
  apply (hc.integrableOn_Icc).of_forall_sdiff_eq_zero measurableSet_Ioi
  intro x hx
  have hx' : x ∉ Icc φ.a φ.b := hx.2
  have hz : φ.f x = 0 := by
    by_contra h
    exact hx' (φ.supp x h)
  simp only [hz, zero_div]

def mass : ℝ := ∫ x : ℝ in Ioi 0, ‖φ.f x / (x : ℂ)‖

lemma mass_nonneg : 0 ≤ φ.mass := setIntegral_nonneg measurableSet_Ioi (fun _ _ => norm_nonneg _)

theorem norm_holomorphicTransform_le (n : ℕ) :
    ‖holomorphicTransform φ.f n‖ ≤
      (φ.b / 2) ^ n / (n.factorial : ℝ) * Real.exp (φ.b ^ 2 / 3) * φ.mass := by
  set c : ℝ := (φ.b / 2) ^ n / (n.factorial : ℝ) * Real.exp (φ.b ^ 2 / 3) with hc_def
  have hc : 0 ≤ c := by
    have := φ.b_pos
    positivity
  unfold holomorphicTransform
  calc
    _ ≤ ∫ x : ℝ in Ioi 0, c * ‖φ.f x / (x : ℂ)‖ := by
      apply norm_integral_le_of_norm_le (φ.integrableOn_div.norm.const_mul c)
      apply Filter.Eventually.of_forall
      intro x
      by_cases hz : φ.f x = 0
      · simp only [hz, zero_div, mul_zero, norm_zero, le_refl]
      · obtain ⟨hax, hxb⟩ := φ.supp x hz
        have hx0 : 0 < x := φ.ha.trans_le hax
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hJ := norm_besselJ_nat_le n (x : ℂ)
        have hxn : ‖(x : ℂ)‖ = x := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        rw [hxn] at hJ
        apply hJ.trans
        rw [hc_def]
        have hb0 := φ.b_pos
        gcongr
    _ = c * φ.mass := by rw [integral_const_mul]; rfl
    _ = _ := by rw [hc_def]

theorem norm_neumannTerm_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖neumannTerm φ.f n z‖ ≤
      (2 * Real.exp (φ.b ^ 2 / 3) * φ.mass * Real.exp (R ^ 2 / 3)) * (φ.b * R) ^ n / (n.factorial : ℝ) := by
  have hb := φ.b_pos
  have hm := φ.mass_nonneg
  have hJ : ‖Complex.besselJ (n : ℂ) z‖ ≤ (R / 2) ^ n / (n.factorial : ℝ) * Real.exp (R ^ 2 / 3) := by
    apply (norm_besselJ_nat_le n z).trans
    have hz0 := norm_nonneg z
    gcongr
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hf1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast (show 1 ≤ n.factorial by have hh := Nat.factorial_pos n; omega)
  have hfpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [neumannTerm, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
  norm_num only [show ‖(2 : ℂ)‖ = 2 by norm_num]
  set Eb := Real.exp (φ.b ^ 2 / 3)
  set ER := Real.exp (R ^ 2 / 3)
  have hEb : 0 ≤ Eb := (Real.exp_pos _).le
  have hER : 0 ≤ ER := (Real.exp_pos _).le
  calc
    _ ≤ (2 * (2 : ℝ) ^ n) * ((φ.b / 2) ^ n / (n.factorial : ℝ) * Eb * φ.mass) *
        ((R / 2) ^ n / (n.factorial : ℝ) * ER) := by
      gcongr
      exact φ.norm_holomorphicTransform_le n
    _ = (2 * Eb * φ.mass * ER) * (φ.b * R) ^ n / (n.factorial : ℝ) *
        (1 / ((2 : ℝ) ^ n * (n.factorial : ℝ))) := by
      rw [div_pow, div_pow, mul_pow]
      field_simp
    _ ≤ (2 * Eb * φ.mass * ER) * (φ.b * R) ^ n / (n.factorial : ℝ) * 1 := by
      gcongr
      rw [div_le_one (by positivity)]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    _ = _ := by ring

end SlabTest

end

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainArith.lean (this project)
section
namespace BlueMod.FI

private lemma pkf331d1_one_le_sqrt_natCast {R : ℕ} (hR : 0 < R) : 1 ≤ Real.sqrt (R : ℝ) := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [Real.le_sqrt (by norm_num) (by linarith)]
  simpa using hRr

lemma st4_facts {R m : ℕ} {H J τ : ℝ} {s : ℤ} (hA : Admissible R m H J s) (hP : RegST4 R m H J τ) :
    1 ≤ H * Real.sqrt R ∧ H * Real.sqrt R < Real.sqrt ((m : ℝ) * J) ∧ 4 * Real.pi < x0 R m H J ∧
      1 < (R : ℝ) * m * J * (H * Real.sqrt R) := by
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA
  have hP' : (¬ RegW R m H J τ ∧ ¬ RegLS R m H J τ ∧ ¬ RegTau R m H J τ) ∧
      H ^ 2 * R < (m : ℝ) * J := hP
  obtain ⟨⟨hW, -, -⟩, hlt⟩ := hP'
  have hW' : ¬ (H * J ≤ (R : ℝ) ∨ H ^ 3 ≤ (m : ℝ)) := hW
  have hRJ : (R : ℝ) < H * J := by
    by_contra h
    exact hW' (Or.inl (not_lt.mp h))
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsR : 1 ≤ Real.sqrt (R : ℝ) := pkf331d1_one_le_sqrt_natCast hR
  have hC1 : 1 ≤ H * Real.sqrt R := one_le_mul_of_one_le_of_one_le hH hsR
  have hC0 : 0 < H * Real.sqrt R := by linarith
  have hCsq : (H * Real.sqrt R) ^ 2 = H ^ 2 * R := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hCM : H * Real.sqrt R < Real.sqrt ((m : ℝ) * J) := by
    rw [Real.lt_sqrt hC0.le, hCsq]; exact hlt
  refine ⟨hC1, hCM, ?_, ?_⟩
  · show 4 * Real.pi < 4 * Real.pi * Real.sqrt ((m : ℝ) * J) / (H * Real.sqrt R)
    rw [lt_div_iff₀ hC0]
    have h4 : 0 < 4 * Real.pi := by positivity
    have := mul_lt_mul_of_pos_left hCM h4
    linarith
  · have hHJ : 1 < H * J := by linarith
    have h1 : 1 ≤ (R : ℝ) * m * Real.sqrt R :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hRr hmr) hsR
    calc (1 : ℝ) < H * J := hHJ
      _ ≤ ((R : ℝ) * m * Real.sqrt R) * (H * J) := le_mul_of_one_le_left (by linarith) h1
      _ = (R : ℝ) * m * J * (H * Real.sqrt R) := by ring

private lemma pkf331d1_sqrt_x0_sq_add_le (C M p t : ℝ) (hC : 0 < C) (hM : 0 ≤ M) (hp0 : 0 ≤ p)
    (hp : 1 ≤ 16 * p ^ 2) (ht : 0 ≤ t) :
    Real.sqrt ((4 * p * Real.sqrt M / C) ^ 2 + t) ≤ 4 * p * Real.sqrt (1 + M / C ^ 2 + t) := by
  have hq : 0 ≤ M / C ^ 2 := by positivity
  have hy : 0 ≤ 1 + M / C ^ 2 + t := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hx : (4 * p * Real.sqrt M / C) ^ 2 = 16 * p ^ 2 * (M / C ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hM]; ring
  rw [hx, mul_pow, Real.sq_sqrt hy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) ht]

private lemma pkf331d1_st4_core (c s p x A E P K u v U V : ℝ) (hc : 0 < c) (hcs : c < s) (hp : 0 < p)
    (hx : x = 4 * p * s / c)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hP : 0 ≤ P) (hK : 1 ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hV0 : 0 ≤ V) (hU : U ≤ 4 * p * u) (hV : V ≤ 4 * p * v) :
    c / x * U * V * A * P * E ≤ 8 * p * (P * E * K * (c ^ 2 * A / (c + s)) * u * v) := by
  have hs : 0 < s := hc.trans hcs
  have hs0 : s ≠ 0 := hs.ne'
  have hp0 : p ≠ 0 := hp.ne'
  have hcx : c / x = c ^ 2 / (4 * p * s) := by
    rw [hx, div_div_eq_mul_div]; ring
  have hPEA : 0 ≤ P * E * A := by positivity
  have hUV : U * V ≤ (4 * p * u) * (4 * p * v) := mul_le_mul hU hV hV0 (by positivity)
  have hw : c ^ 2 / (2 * s) ≤ c ^ 2 / (c + s) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hcx0 : 0 ≤ c ^ 2 / (4 * p * s) := by positivity
  have huv : 0 ≤ u * v * (8 * p) := by positivity
  calc c / x * U * V * A * P * E = (P * E * A) * (c ^ 2 / (4 * p * s)) * (U * V) := by
        rw [hcx]; ring
    _ ≤ (P * E * A) * (c ^ 2 / (4 * p * s)) * ((4 * p * u) * (4 * p * v)) :=
        mul_le_mul_of_nonneg_left hUV (mul_nonneg hPEA hcx0)
    _ = (P * E * A) * (c ^ 2 / (2 * s)) * (u * v * (8 * p)) := by
        field_simp; ring
    _ ≤ (P * E * A) * (c ^ 2 / (c + s)) * (u * v * (8 * p)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hPEA) huv
    _ ≤ (P * E * A) * (c ^ 2 / (c + s)) * (u * v * (8 * p)) * K := by
        have h0 : 0 ≤ (P * E * A) * (c ^ 2 / (c + s)) * (u * v * (8 * p)) := by
          have : 0 ≤ c ^ 2 / (c + s) := by positivity
          positivity
        nlinarith
    _ = 8 * p * (P * E * K * (c ^ 2 * A / (c + s)) * u * v) := by ring

lemma shape_lower_st4 {R m : ℕ} {H J τ ε : ℝ} {s : ℤ} (γ : ℕ → ℂ) (hA : Admissible R m H J s)
    (hP : RegST4 R m H J τ) (hε : 0 ≤ ε) :
    (H * Real.sqrt R) / x0 R m H J *
        Real.sqrt (x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) *
        Real.sqrt (x0 R m H J ^ 2 + J / R) * Anorm J γ * (1 + |τ|) ^ (7 : ℕ) *
        ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ ε ≤
      8 * Real.pi * shape (1 / 2) ε R m H J τ γ := by
  obtain ⟨hC1, hCM, -, -⟩ := st4_facts hA hP
  obtain ⟨hR, hm, hH, hJ, -⟩ := hA
  have hJ0 : 0 ≤ J := by linarith
  have hH0 : 0 < H := by linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hC0 : 0 < H * Real.sqrt R := by linarith
  have hM0 : 0 ≤ (m : ℝ) * J := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp16 : 1 ≤ 16 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have ha : 0 ≤ Real.sqrt ((Nat.gcd R m : ℝ) * m) / R := by positivity
  have hb : 0 ≤ J / (R : ℝ) := by positivity
  have hU : Real.sqrt (x0 R m H J ^ 2 + Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) ≤
      4 * Real.pi * Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 +
        Real.sqrt ((Nat.gcd R m : ℝ) * m) / R) :=
    pkf331d1_sqrt_x0_sq_add_le (H * Real.sqrt R) ((m : ℝ) * J) Real.pi _ hC0 hM0 hpi.le hp16 ha
  have hV : Real.sqrt (x0 R m H J ^ 2 + J / R) ≤
      4 * Real.pi * Real.sqrt (1 + (m : ℝ) * J / (H * Real.sqrt R) ^ 2 + J / R) :=
    pkf331d1_sqrt_x0_sq_add_le (H * Real.sqrt R) ((m : ℝ) * J) Real.pi _ hC0 hM0 hpi.le hp16 hb
  simp only [shape]
  apply pkf331d1_st4_core (hc := hC0) (hcs := hCM) (hp := hpi) (x := x0 R m H J) (hx := rfl)
    (hU := hU) (hV := hV)
  all_goals first
    | exact Real.sqrt_nonneg _
    | positivity
    | (refine Real.one_le_rpow ?_ (by norm_num); exact le_add_of_nonneg_right (by positivity))

private lemma pkf331d1_eps_core (r mm J C p x : ℝ) (hr : 1 ≤ r) (hm : 1 ≤ mm) (hJ : 1 / 2 ≤ J) (hC : 1 ≤ C)
    (hp2 : p ^ 2 ≤ 10) (hx2 : x ^ 2 = 16 * p ^ 2 * (mm * J) / C ^ 2) :
    (r * mm * x) * (r * (J + 1) * x) ≤ 2000 * (r * mm * J * C) ^ 4 := by
  have hC0 : 0 < C ^ 2 := by positivity
  have hJ0 : 0 < J := by linarith
  have hrm : 1 ≤ r * mm := one_le_mul_of_one_le_of_one_le hr hm
  have hy : 1 / 2 ≤ r * mm * J := by nlinarith
  have hy2 : 1 / 4 ≤ (r * mm * J) ^ 2 := by nlinarith
  have hL : (r * mm * x) * (r * (J + 1) * x) = r ^ 2 * mm * (J + 1) * (16 * p ^ 2 * (mm * J)) / C ^ 2 := by
    rw [mul_div_assoc, ← hx2]; ring
  rw [hL, div_le_iff₀ hC0]
  have hJJ : J * (J + 1) ≤ 3 * J ^ 2 := by nlinarith
  have hL2 : r ^ 2 * mm * (J + 1) * (16 * p ^ 2 * (mm * J)) ≤ 480 * (r * mm * J) ^ 2 := by
    have he : r ^ 2 * mm * (J + 1) * (16 * p ^ 2 * (mm * J)) =
        16 * p ^ 2 * (r * mm) ^ 2 * (J * (J + 1)) := by ring
    rw [he]
    calc 16 * p ^ 2 * (r * mm) ^ 2 * (J * (J + 1)) ≤ 16 * 10 * (r * mm) ^ 2 * (3 * J ^ 2) := by
          gcongr
      _ = 480 * (r * mm * J) ^ 2 := by ring
  have hC6 : 1 ≤ C ^ 6 := one_le_pow₀ hC
  have hR2 : 480 * (r * mm * J) ^ 2 ≤ 2000 * (r * mm * J) ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg (r * mm * J)) (by linarith : (0 : ℝ) ≤ 2000 * (r * mm * J) ^ 2 - 480)]
  have hR3 : 2000 * (r * mm * J) ^ 4 ≤ 2000 * (r * mm * J * C) ^ 4 * C ^ 2 := by
    have he : 2000 * (r * mm * J * C) ^ 4 * C ^ 2 = 2000 * ((r * mm * J) ^ 4 * C ^ 6) := by ring
    rw [he]
    have : 0 ≤ (r * mm * J) ^ 4 := by positivity
    nlinarith
  linarith

lemma eps_book {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 1 ≤ H) (hJ : 1 / 2 ≤ J) :
    ((R : ℝ) * m * x0 R m H J) * ((R : ℝ) * (J + 1) * x0 R m H J) ≤
      2000 * ((R : ℝ) * m * J * (H * Real.sqrt R)) ^ 4 := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC1 : 1 ≤ H * Real.sqrt R := one_le_mul_of_one_le_of_one_le hH (pkf331d1_one_le_sqrt_natCast hR)
  have hJ0 : 0 ≤ J := by linarith
  have hM0 : 0 ≤ (m : ℝ) * J := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi' : Real.pi < 63 / 20 := lt_of_lt_of_le Real.pi_lt_d2 (by norm_num)
  have hp2 : Real.pi ^ 2 ≤ 10 := by nlinarith
  have hx2 : x0 R m H J ^ 2 = 16 * Real.pi ^ 2 * ((m : ℝ) * J) / (H * Real.sqrt R) ^ 2 := by
    show (4 * Real.pi * Real.sqrt ((m : ℝ) * J) / (H * Real.sqrt R)) ^ 2 = _
    rw [div_pow, mul_pow, Real.sq_sqrt hM0]; ring
  exact pkf331d1_eps_core (R : ℝ) m J (H * Real.sqrt R) Real.pi (x0 R m H J) hRr hmr hJ hC1 hp2 hx2

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainDyadicProof.lean (this project)
section
namespace BlueMod.FI
open MeasureTheory Set

lemma dy_exists {y0 : ℝ} (hy0 : 1 ≤ y0) (t : ℝ) :
    ∃ i : ℕ, t ≤ 2 ^ i * y0 ∧ wdec y0 t ≤ 8 * (1 / 8 : ℝ) ^ i := by
  have hy0' : 0 < y0 := by linarith
  have key : ∀ m : ℕ, t ≤ 2 ^ m * y0 →
      ∃ i : ℕ, t ≤ 2 ^ i * y0 ∧ wdec y0 t ≤ 8 * (1 / 8 : ℝ) ^ i := by
    intro m
    induction m with
    | zero =>
      intro ht
      refine ⟨0, ht, ?_⟩
      have hmax : 0 < max y0 t := lt_max_of_lt_left hy0'
      have h1 : y0 / max y0 t ≤ 1 := (div_le_one₀ hmax).mpr (le_max_left _ _)
      have h0 : 0 ≤ y0 / max y0 t := div_nonneg hy0'.le hmax.le
      have : wdec y0 t ≤ 1 := pow_le_one₀ h0 h1
      norm_num
      linarith
    | succ m ih =>
      intro ht
      by_cases h : t ≤ 2 ^ m * y0
      · exact ih h
      · rw [not_le] at h
        refine ⟨m + 1, ht, ?_⟩
        have hpos : 0 < (2 : ℝ) ^ m * y0 := by positivity
        have hmax : (2 : ℝ) ^ m * y0 ≤ max y0 t := le_max_of_le_right h.le
        have h1 : y0 / max y0 t ≤ y0 / (2 ^ m * y0) := div_le_div_of_nonneg_left hy0'.le hpos hmax
        have h0 : 0 ≤ y0 / max y0 t := div_nonneg hy0'.le (hpos.le.trans hmax)
        have h2 : y0 / (2 ^ m * y0) = (1 / 2 : ℝ) ^ m := by
          rw [one_div_pow]
          field_simp
        have e : ((1 / 2 : ℝ) ^ m) ^ 3 = (1 / 8 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc wdec y0 t = (y0 / max y0 t) ^ 3 := rfl
          _ ≤ ((1 / 2 : ℝ) ^ m) ^ 3 := by rw [← h2]; exact pow_le_pow_left₀ h0 h1 3
          _ = 8 * (1 / 8 : ℝ) ^ (m + 1) := by rw [e, pow_succ]; ring
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  refine key m ?_
  have : (2 : ℝ) ^ m ≤ 2 ^ m * y0 := le_mul_of_one_le_right (by positivity) hy0
  linarith

lemma dy_point {y0 : ℝ} (hy0 : 1 ≤ y0) (t v : ℝ) (hv : 0 ≤ v) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hgv : ∀ i : ℕ, t ≤ 2 ^ i * y0 → v ≤ g i) (n : ℕ) :
    v * wdec y0 t ≤ ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * g i + 8 * (1 / 8 : ℝ) ^ n * v := by
  obtain ⟨j, hj1, hj2⟩ := dy_exists hy0 t
  have hS : 0 ≤ ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * g i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hg i)
  have h1 : v * wdec y0 t ≤ 8 * (1 / 8 : ℝ) ^ j * v := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hj2 hv
  have h4 : 0 ≤ 8 * (1 / 8 : ℝ) ^ n * v := mul_nonneg (by positivity) hv
  by_cases hjn : j < n
  · have h2 : 8 * (1 / 8 : ℝ) ^ j * v ≤ 8 * (1 / 8 : ℝ) ^ j * g j :=
      mul_le_mul_of_nonneg_left (hgv j hj1) (by positivity)
    have h3 : 8 * (1 / 8 : ℝ) ^ j * g j ≤ ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * g i :=
      Finset.single_le_sum (f := fun i => 8 * (1 / 8 : ℝ) ^ i * g i)
        (fun i _ => mul_nonneg (by positivity) (hg i)) (Finset.mem_range.mpr hjn)
    linarith
  · rw [not_lt] at hjn
    have h2 : (1 / 8 : ℝ) ^ j ≤ (1 / 8) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjn
    have h3 : 8 * (1 / 8 : ℝ) ^ j * v ≤ 8 * (1 / 8 : ℝ) ^ n * v := by
      apply mul_le_mul_of_nonneg_right _ hv; linarith
    linarith

lemma dy_block {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (_hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L) (i : ℕ) :
    (1 / 8 : ℝ) ^ i * (K * ((2 ^ i * y0) ^ 2 + Q) * (L * (2 ^ i * y0)) ^ ε) ≤
      (3 / 4 : ℝ) ^ i * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε) := by
  have hy0' : 0 < y0 := by linarith
  have hL0 : 0 < L := by linarith
  have hLy : 0 ≤ L * y0 := by positivity
  have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have hA : (2 ^ i * y0) ^ 2 + Q ≤ 4 ^ i * (y0 ^ 2 + Q) := by
    have : (2 ^ i * y0 : ℝ) ^ 2 = 4 ^ i * y0 ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]; norm_num
    rw [this]; nlinarith
  have h2e : (2 : ℝ) ^ ε ≤ 3 / 2 := by
    calc (2 : ℝ) ^ ε ≤ 2 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε2
      _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
      _ ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hX : 0 ≤ (L * y0) ^ ε := Real.rpow_nonneg hLy ε
  have hB : (L * (2 ^ i * y0)) ^ ε ≤ (3 / 2 : ℝ) ^ i * (L * y0) ^ ε := by
    rw [show L * (2 ^ i * y0) = 2 ^ i * (L * y0) by ring,
      Real.mul_rpow (by positivity) hLy, ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ hX
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) ε) h2e i
  have hB0 : 0 ≤ (L * (2 ^ i * y0)) ^ ε := Real.rpow_nonneg (by positivity) ε
  calc (1 / 8 : ℝ) ^ i * (K * ((2 ^ i * y0) ^ 2 + Q) * (L * (2 ^ i * y0)) ^ ε)
      ≤ (1 / 8 : ℝ) ^ i * (K * (4 ^ i * (y0 ^ 2 + Q)) * ((3 / 2 : ℝ) ^ i * (L * y0) ^ ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left hA hK) hB hB0 (by positivity)
    _ = ((1 / 8 : ℝ) ^ i * 4 ^ i * (3 / 2 : ℝ) ^ i) * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε) := by ring
    _ = (3 / 4 : ℝ) ^ i * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε) := by
        rw [← mul_pow, ← mul_pow]; norm_num

lemma dy_geom (n : ℕ) : ∑ i ∈ Finset.range n, (3 / 4 : ℝ) ^ i ≤ 4 := by
  have e : ∀ m : ℕ, ∑ i ∈ Finset.range m, (3 / 4 : ℝ) ^ i = 4 - 4 * (3 / 4) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [e]
  have : 0 ≤ (3 / 4 : ℝ) ^ n := by positivity
  linarith

lemma dy_sum {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L) (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ i : ℕ, a i ≤ K * ((2 ^ i * y0) ^ 2 + Q) * (L * (2 ^ i * y0)) ^ ε) :
    ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * a i ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε := by
  have hy0' : 0 < y0 := by linarith
  have hL0 : 0 < L := by linarith
  have hX : 0 ≤ K * (y0 ^ 2 + Q) * (L * y0) ^ ε := by
    have : 0 ≤ (L * y0) ^ ε := Real.rpow_nonneg (by positivity) ε
    positivity
  calc ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * a i
      ≤ ∑ i ∈ Finset.range n, 8 * ((3 / 4 : ℝ) ^ i * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε)) := by
        apply Finset.sum_le_sum
        intro i _
        have h2 := dy_block hy0 hQ hK hε hε2 hL i
        have h8 : 0 ≤ (1 / 8 : ℝ) ^ i := by positivity
        have h1 := mul_le_mul_of_nonneg_left (ha i) h8
        calc 8 * (1 / 8 : ℝ) ^ i * a i = 8 * ((1 / 8 : ℝ) ^ i * a i) := by ring
          _ ≤ _ := by linarith
    _ = 8 * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε) * ∑ i ∈ Finset.range n, (3 / 4 : ℝ) ^ i := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ 8 * (K * (y0 ^ 2 + Q) * (L * y0) ^ ε) * 4 :=
        mul_le_mul_of_nonneg_left (dy_geom n) (by positivity)
    _ = 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε := by ring

lemma dy_tail {a B C : ℝ} (h : ∀ n : ℕ, a ≤ B + 8 * (1 / 8 : ℝ) ^ n * C) : a ≤ B := by
  have ht : Filter.Tendsto (fun n : ℕ => B + 8 * (1 / 8 : ℝ) ^ n * C) Filter.atTop
      (nhds (B + 8 * 0 * C)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).mul tendsto_const_nhds)
  rw [mul_zero, zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht h

theorem dyadic_maass' (μ : Measure ℝ) [IsFiniteMeasure μ] {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L)
    (h : ∀ T : ℝ, 1 ≤ T →
      ∫ r in Set.Iic (1 / 4 + T ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂μ ≤ K * (T ^ 2 + Q) * (L * T) ^ ε) :
    ∫ r, rho y0 r ∂μ ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε := by
  have hy0' : 0 < y0 := by linarith
  have hs0 : ∀ r : ℝ, 0 ≤ 1 / Real.cosh (Real.pi * tpar r) := fun r =>
    div_nonneg zero_le_one (Real.cosh_pos _).le
  have hs1 : ∀ r : ℝ, 1 / Real.cosh (Real.pi * tpar r) ≤ 1 := fun r =>
    (div_le_one₀ (Real.cosh_pos _)).mpr (Real.one_le_cosh _)
  have hs_meas : Measurable (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) := by
    unfold tpar; fun_prop
  have hs_int : Integrable (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hs_meas.aestronglyMeasurable
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hs0 r)]; exact hs1 r)
  have hmem : ∀ (r : ℝ) (i : ℕ), tpar r ≤ 2 ^ i * y0 → r ∈ Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2) := by
    intro r i hr
    have hr' : Real.sqrt (r - 1 / 4) ≤ 2 ^ i * y0 := hr
    have := (Real.sqrt_le_iff.mp hr').2
    rw [Set.mem_Iic]
    linarith
  apply dy_tail (C := ∫ r, 1 / Real.cosh (Real.pi * tpar r) ∂μ)
  intro n
  have hint_i : ∀ i ∈ Finset.range n, Integrable (fun r => 8 * (1 / 8 : ℝ) ^ i *
      (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r) μ := fun i _ =>
    (hs_int.indicator measurableSet_Iic).const_mul _
  have hsum_int : Integrable (fun r => ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
      (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r) μ :=
    integrable_finsetSum _ hint_i
  have htail_int : Integrable
      (fun r => 8 * (1 / 8 : ℝ) ^ n * (1 / Real.cosh (Real.pi * tpar r))) μ :=
    hs_int.const_mul _
  have hpt : ∀ r, rho y0 r ≤ ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
      (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r +
      8 * (1 / 8 : ℝ) ^ n * (1 / Real.cosh (Real.pi * tpar r)) := by
    intro r
    exact dy_point hy0 (tpar r) _ (hs0 r) (fun i => (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r)
      (fun i => Set.indicator_nonneg (fun x _ => hs0 x) r)
      (fun i hi => (Set.indicator_of_mem (hmem r i hi)
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r))).ge) n
  have hrho0 : ∀ r, 0 ≤ rho y0 r := by
    intro r
    have : 0 ≤ wdec y0 (tpar r) :=
      pow_nonneg (div_nonneg hy0'.le (hy0'.le.trans (le_max_left _ _))) 3
    exact mul_nonneg (hs0 r) this
  have hI : ∫ r, rho y0 r ∂μ ≤ ∫ r, (∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
      (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r +
      8 * (1 / 8 : ℝ) ^ n * (1 / Real.cosh (Real.pi * tpar r))) ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ hrho0) (hsum_int.add htail_int) (ae_of_all _ hpt)
  have heq : ∫ r, (∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
      (Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2)).indicator
        (fun r : ℝ => 1 / Real.cosh (Real.pi * tpar r)) r +
      8 * (1 / 8 : ℝ) ^ n * (1 / Real.cosh (Real.pi * tpar r))) ∂μ =
      ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        ∫ r in Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂μ +
      8 * (1 / 8 : ℝ) ^ n * ∫ r, 1 / Real.cosh (Real.pi * tpar r) ∂μ := by
    rw [integral_add hsum_int htail_int, integral_finsetSum _ hint_i, integral_const_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_indicator measurableSet_Iic]
  have hsum : ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        ∫ r in Set.Iic (1 / 4 + (2 ^ i * y0) ^ 2), 1 / Real.cosh (Real.pi * tpar r) ∂μ ≤
      32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε :=
    dy_sum hy0 hQ hK hε hε2 hL n _ (fun i => h _ (by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith))
  rw [heq] at hI
  linarith

theorem dyadic_hol' (hl : ℕ → ℝ) (hhl : ∀ k, 0 ≤ hl k) {y0 Q K ε L : ℝ} (hy0 : 1 ≤ y0) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hL : 1 ≤ L)
    (h : ∀ T : ℝ, 1 ≤ T → ∑ k ∈ Finset.range (⌊T⌋₊ + 1), hl k ≤ K * (T ^ 2 + Q) * (L * T) ^ ε) :
    ∀ Kh : ℕ, ∑ k ∈ Finset.range Kh, wdec y0 k * hl k ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε := by
  intro Kh
  apply dy_tail (C := ∑ k ∈ Finset.range Kh, hl k)
  intro n
  have hpt : ∀ k ∈ Finset.range Kh, wdec y0 k * hl k ≤
      ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * (if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) +
        8 * (1 / 8 : ℝ) ^ n * hl k := by
    intro k _
    rw [mul_comm]
    refine dy_point hy0 (k : ℝ) (hl k) (hhl k)
      (fun i => if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) (fun i => ?_) (fun i hi => ?_) n
    · split_ifs
      · exact hhl k
      · exact le_rfl
    · simp [hi]
  have hblk : ∀ i : ℕ, ∑ k ∈ Finset.range Kh, (if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) ≤
      ∑ k ∈ Finset.range (⌊2 ^ i * y0⌋₊ + 1), hl k := by
    intro i
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_floor hk.2)
    · intro k _ _
      exact hhl k
  have hswap : ∑ k ∈ Finset.range Kh, (∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        (if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) + 8 * (1 / 8 : ℝ) ^ n * hl k) =
      ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        ∑ k ∈ Finset.range Kh, (if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) +
      8 * (1 / 8 : ℝ) ^ n * ∑ k ∈ Finset.range Kh, hl k := by
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hS : ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        ∑ k ∈ Finset.range (⌊2 ^ i * y0⌋₊ + 1), hl k ≤ 32 * K * (y0 ^ 2 + Q) * (L * y0) ^ ε :=
    dy_sum hy0 hQ hK hε hε2 hL n _ (fun i => h _ (by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      nlinarith))
  have hmid : ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i *
        ∑ k ∈ Finset.range Kh, (if (k : ℝ) ≤ 2 ^ i * y0 then hl k else 0) ≤
      ∑ i ∈ Finset.range n, 8 * (1 / 8 : ℝ) ^ i * ∑ k ∈ Finset.range (⌊2 ^ i * y0⌋₊ + 1), hl k :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hblk i) (by positivity)
  have h1 := Finset.sum_le_sum hpt
  rw [hswap] at h1
  linarith

end BlueMod.FI
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveDefs.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

noncomputable def l2 (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

noncomputable def degB (L : ℕ) : ℝ := L * (1 + Real.log L)

noncomputable def sechW (r : ℝ) : ℝ := 1 / Real.cosh (Real.pi * tpar r)

def MaassIdx (P : ℝ) (I : Finset ℤ) : Prop := ∀ n ∈ I, n ≠ 0 ∧ (n.natAbs : ℝ) ≤ 2 * P

def HolIdx (P : ℝ) (I : Finset ℤ) : Prop := ∀ n ∈ I, 0 < n ∧ (n : ℝ) ≤ 2 * P

def HolPerWeight (Mo : SpecModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (P : ℝ) (k : ℕ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → HolIdx P I → Mo.hol R I a k ≤ C * ((k : ℝ) + 1) * (1 + P / R) * l2 I a

def HolLevelRaise (Mo : SpecModel) : Prop :=
  ∀ (R L : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (k : ℕ), 0 < R → 0 < L →
    Mo.hol R I a k ≤ degB L * Mo.hol (R * L) I a k

def HolCoherent (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C K₀ : ℝ, 0 < C ∧ ∀ (M : ℕ) (P : ℝ) (K : ℕ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < M → 0 < P → K₀ ≤ K → (P + 1) ^ δ ≤ K → 8 * Real.pi * P ≤ M * (K : ℝ) ^ (2 - δ) → HolIdx P I →
    ∑ k ∈ Finset.Ico K (2 * K), Mo.hol M I a k ≤ C * (K : ℝ) ^ 2 * ((P + 1) * K) ^ δ * l2 I a

def MaassProduct (Mo : SpecModel) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (P T U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → 1 ≤ T → MaassIdx P I →
    ∫ r in Iic (1 / 4 + T ^ 2), sechW r ∂(Mo.μ R I a U) ≤ C * (1 + T) ^ 2 * (1 + P / R) * l2 I a

def MaassLevelRaise (Mo : SpecModel) : Prop :=
  ∀ (R L : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) (U : ℝ), 0 < R → 0 < L →
    Mo.μ R I a U ≤ ENNReal.ofReal (degB L) • Mo.μ (R * L) I a U

def MaassClean (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C T₀ : ℝ, 0 < C ∧ ∀ (M : ℕ) (P T U : ℝ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < M → 0 < P → T₀ ≤ T → (P + 1) ^ δ ≤ T → 8 * Real.pi * P ≤ M * T ^ (2 - δ) → MaassIdx P I →
    ∫ r in Ioc (1 / 4 + T ^ 2) (1 / 4 + (2 * T) ^ 2), sechW r ∂(Mo.μ M I a U) ≤
      C * T ^ 2 * ((P + 1) * T) ^ δ * l2 I a

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveHol.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set BlueMod.FI

def HolBlock (Mo : SpecModel) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (P : ℝ) (K : ℕ) (I : Finset ℤ) (a : ℤ → ℂ),
    0 < R → 0 < P → 1 ≤ K → HolIdx P I →
    ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R I a k ≤
      C * ((K : ℝ) ^ 2 + P / R) * ((P + 1) * K) ^ δ * l2 I a

lemma l2_nonneg (I : Finset ℤ) (a : ℤ → ℂ) : 0 ≤ l2 I a :=
  Finset.sum_nonneg (fun _ _ => by positivity)

lemma exists_level (x : ℝ) (hx : 0 ≤ x) : ∃ L : ℕ, 1 ≤ L ∧ x ≤ L ∧ (L : ℝ) ≤ 1 + x := by
  refine ⟨max ⌈x⌉₊ 1, le_max_right _ _, ?_, ?_⟩
  · calc x ≤ ⌈x⌉₊ := Nat.le_ceil x
      _ ≤ _ := by exact_mod_cast le_max_left _ _
  · rcases le_total ⌈x⌉₊ 1 with h | h
    · rw [max_eq_right h]; push_cast; linarith
    · rw [max_eq_left h]; have := Nat.ceil_lt_add_one (R := ℝ) hx; linarith

lemma one_add_log_le {L : ℕ} {y δ : ℝ} (hL : 1 ≤ L) (hLy : (L : ℝ) ≤ y) (hδ : 0 < δ) :
    1 + Real.log L ≤ (1 + 1 / δ) * y ^ δ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hy1 : 1 ≤ y := hL1.trans hLy
  have h1 : Real.log L ≤ (L : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have h2 : (L : ℝ) ^ δ ≤ y ^ δ := Real.rpow_le_rpow (by positivity) hLy hδ.le
  have h3 : 1 ≤ y ^ δ := Real.one_le_rpow hy1 hδ.le
  have h4 : (L : ℝ) ^ δ / δ ≤ y ^ δ / δ := div_le_div_of_nonneg_right h2 hδ.le
  calc 1 + Real.log L ≤ y ^ δ + y ^ δ / δ := by linarith
    _ = (1 + 1 / δ) * y ^ δ := by ring

lemma degB_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ degB L := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have : 0 ≤ Real.log L := Real.log_nonneg hL1
  unfold degB; positivity

lemma rpow_mul_rpow_two_sub {K δ : ℝ} (hK : 0 < K) : K ^ δ * K ^ (2 - δ) = K ^ 2 := by
  rw [← Real.rpow_add hK, show δ + (2 - δ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

set_option maxHeartbeats 800000 in
theorem holBlock_of_parts (Mo : SpecModel) (hW : HolPerWeight Mo) (hR : HolLevelRaise Mo)
    (hC : HolCoherent Mo) : HolBlock Mo := by
  intro δ hδ
  set δ' : ℝ := min δ 1 / 2 with hδ'def
  have hm0 : 0 < min δ 1 := lt_min hδ one_pos
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by have := min_le_right δ 1; rw [hδ'def]; linarith
  have hδ'δ : 2 * δ' ≤ δ := by have := min_le_left δ 1; rw [hδ'def]; linarith
  obtain ⟨C₀, hC₀, hW'⟩ := hW
  obtain ⟨C₁, K₀, hC₁, hC'⟩ := hC δ' hδ'0
  set m : ℝ := max (K₀ ^ 2) 1 with hmdef
  have hm1 : 1 ≤ m := le_max_right _ _
  refine ⟨2 * C₀ * m + C₁ * (1 + 1 / δ') * 26 * 26, by positivity, ?_⟩
  intro R P K I a hR0 hP hK hI
  have hl2 := l2_nonneg I a
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hPK1 : 1 ≤ (P + 1) * (K : ℝ) := one_le_mul_of_one_le_of_one_le hP1 hKr
  set B : ℝ := ((P + 1) * K) ^ δ with hBdef
  have hB1 : 1 ≤ B := Real.one_le_rpow hPK1 hδ.le
  have hPR : 0 ≤ P / R := by positivity
  set Q : ℝ := (K : ℝ) ^ 2 + P / R with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hpos : ∀ k, 0 ≤ Mo.hol R I a k := fun k => Mo.hol_nonneg R I a k

  by_cases h : K₀ ≤ K ∧ (P + 1) ^ δ' ≤ K
  ·
    obtain ⟨hK₀, hKP⟩ := h
    have hK2d : 1 ≤ (K : ℝ) ^ (2 - δ') := Real.one_le_rpow hKr (by linarith)
    set x : ℝ := 8 * Real.pi * P / (R * (K : ℝ) ^ (2 - δ')) with hxdef
    have hden : 0 < (R : ℝ) * (K : ℝ) ^ (2 - δ') := by positivity
    have hx0 : 0 ≤ x := by positivity
    obtain ⟨L, hL1, hxL, hLx⟩ := exists_level x hx0
    have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hclean : 8 * Real.pi * P ≤ ((R * L : ℕ) : ℝ) * (K : ℝ) ^ (2 - δ') := by
      have : 8 * Real.pi * P = x * (R * (K : ℝ) ^ (2 - δ')) := by
        rw [hxdef]; field_simp
      push_cast
      calc 8 * Real.pi * P = x * (R * (K : ℝ) ^ (2 - δ')) := this
        _ ≤ (L : ℝ) * (R * (K : ℝ) ^ (2 - δ')) := mul_le_mul_of_nonneg_right hxL hden.le
        _ = (R : ℝ) * L * (K : ℝ) ^ (2 - δ') := by ring
    have hcoh := hC' (R * L) P K I a (Nat.mul_pos hR0 (by omega)) hP hK₀ hKP hclean hI
    have hraise : ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R I a k ≤
        degB L * ∑ k ∈ Finset.Ico K (2 * K), Mo.hol (R * L) I a k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => hR R L I a k hR0 (by omega))

    have hxle : x ≤ 8 * Real.pi * P := by
      rw [hxdef, div_le_iff₀ hden]
      have : 1 ≤ (R : ℝ) * (K : ℝ) ^ (2 - δ') := one_le_mul_of_one_le_of_one_le hRr hK2d
      have h8 : 0 ≤ 8 * Real.pi * P := by positivity
      calc 8 * Real.pi * P = 8 * Real.pi * P * 1 := by ring
        _ ≤ 8 * Real.pi * P * ((R : ℝ) * (K : ℝ) ^ (2 - δ')) := mul_le_mul_of_nonneg_left this h8
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hLy : (L : ℝ) ≤ 26 * (P + 1) := by
      have h8P : 8 * Real.pi * P ≤ 26 * P := by
        have : 8 * Real.pi ≤ 26 := by linarith
        have := mul_le_mul_of_nonneg_right this hP.le
        linarith
      linarith
    have hlog := one_add_log_le hL1 hLy hδ'0
    have h26 : (26 * (P + 1)) ^ δ' ≤ 26 * (P + 1) ^ δ' := by
      rw [Real.mul_rpow (by norm_num) (by linarith)]
      have : (26 : ℝ) ^ δ' ≤ 26 := by
        calc (26 : ℝ) ^ δ' ≤ 26 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 26 := Real.rpow_one 26
      have : 0 ≤ (P + 1) ^ δ' := by positivity
      exact mul_le_mul_of_nonneg_right ‹(26 : ℝ) ^ δ' ≤ 26› this

    have hKd1 : 1 ≤ (K : ℝ) ^ δ' := Real.one_le_rpow hKr hδ'0.le
    have hLK : (L : ℝ) * (K : ℝ) ^ 2 ≤ 26 * (K : ℝ) ^ δ' * Q := by
      have hsplit := rpow_mul_rpow_two_sub (δ := δ') hKpos
      have hxK : x * (K : ℝ) ^ 2 = 8 * Real.pi * P * (K : ℝ) ^ δ' / R := by
        rw [hxdef, ← hsplit]; field_simp
      have h1 : (L : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 + 8 * Real.pi * P * (K : ℝ) ^ δ' / R := by
        have := mul_le_mul_of_nonneg_right hLx (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
        rw [add_mul, one_mul, hxK] at this; exact this
      have h2 : 8 * Real.pi * P * (K : ℝ) ^ δ' / R ≤ 26 * (K : ℝ) ^ δ' * (P / R) := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        have h0 : 0 ≤ P * (K : ℝ) ^ δ' := by positivity
        have h8 : 8 * Real.pi ≤ 26 := by linarith
        calc 8 * Real.pi * P * (K : ℝ) ^ δ' = (8 * Real.pi) * (P * (K : ℝ) ^ δ') := by ring
          _ ≤ 26 * (P * (K : ℝ) ^ δ') := mul_le_mul_of_nonneg_right h8 h0
          _ = 26 * (K : ℝ) ^ δ' * P := by ring
      have h3 : (K : ℝ) ^ 2 ≤ 26 * (K : ℝ) ^ δ' * (K : ℝ) ^ 2 :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      rw [hQdef]
      calc (L : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 + 8 * Real.pi * P * (K : ℝ) ^ δ' / R := h1
        _ ≤ 26 * (K : ℝ) ^ δ' * (K : ℝ) ^ 2 + 26 * (K : ℝ) ^ δ' * (P / R) := add_le_add h3 h2
        _ = 26 * (K : ℝ) ^ δ' * ((K : ℝ) ^ 2 + P / R) := by ring

    have hslack : (P + 1) ^ δ' * (K : ℝ) ^ δ' * ((P + 1) * K) ^ δ' ≤ B := by
      have hx : 0 < (P + 1) * (K : ℝ) := by positivity
      rw [← Real.mul_rpow (by linarith) hKpos.le, ← Real.rpow_add hx]
      rw [hBdef]
      exact Real.rpow_le_rpow_of_exponent_le hPK1 (by linarith)
    have hdeg : degB L * (K : ℝ) ^ 2 ≤ (1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * (K : ℝ) ^ δ' * Q) := by
      unfold degB
      have hl0 : 0 ≤ 1 + Real.log L := by have := Real.log_nonneg hLr; linarith
      calc (L : ℝ) * (1 + Real.log L) * (K : ℝ) ^ 2 = (1 + Real.log L) * ((L : ℝ) * (K : ℝ) ^ 2) := by ring
        _ ≤ ((1 + 1 / δ') * (26 * (P + 1)) ^ δ') * (26 * (K : ℝ) ^ δ' * Q) :=
            mul_le_mul hlog hLK (by positivity) (by positivity)
        _ ≤ ((1 + 1 / δ') * (26 * (P + 1) ^ δ')) * (26 * (K : ℝ) ^ δ' * Q) := by
            gcongr
        _ = (1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * (K : ℝ) ^ δ' * Q) := by ring
    have hdeg0 := degB_nonneg hL1
    have hfin : degB L * (C₁ * (K : ℝ) ^ 2 * ((P + 1) * K) ^ δ' * l2 I a) ≤
        C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := by
      have e1 : degB L * (C₁ * (K : ℝ) ^ 2 * ((P + 1) * K) ^ δ' * l2 I a) =
          C₁ * l2 I a * ((P + 1) * K) ^ δ' * (degB L * (K : ℝ) ^ 2) := by ring
      rw [e1]
      have hA : 0 ≤ C₁ * l2 I a * ((P + 1) * K) ^ δ' := by positivity
      calc C₁ * l2 I a * ((P + 1) * K) ^ δ' * (degB L * (K : ℝ) ^ 2)
          ≤ C₁ * l2 I a * ((P + 1) * K) ^ δ' *
              ((1 + 1 / δ') * 26 * (P + 1) ^ δ' * (26 * (K : ℝ) ^ δ' * Q)) :=
            mul_le_mul_of_nonneg_left hdeg hA
        _ = C₁ * (1 + 1 / δ') * 26 * 26 * Q * l2 I a *
              ((P + 1) ^ δ' * (K : ℝ) ^ δ' * ((P + 1) * K) ^ δ') := by ring
        _ ≤ C₁ * (1 + 1 / δ') * 26 * 26 * Q * l2 I a * B :=
            mul_le_mul_of_nonneg_left hslack (by positivity)
        _ = C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := by ring
    calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R I a k
        ≤ degB L * ∑ k ∈ Finset.Ico K (2 * K), Mo.hol (R * L) I a k := hraise
      _ ≤ degB L * (C₁ * (K : ℝ) ^ 2 * ((P + 1) * K) ^ δ' * l2 I a) :=
          mul_le_mul_of_nonneg_left hcoh hdeg0
      _ ≤ C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := hfin
      _ ≤ (2 * C₀ * m + C₁ * (1 + 1 / δ') * 26 * 26) * Q * B * l2 I a := by
          have : 0 ≤ 2 * C₀ * m * Q * B * l2 I a := by positivity
          have e : (2 * C₀ * m + C₁ * (1 + 1 / δ') * 26 * 26) * Q * B * l2 I a =
              2 * C₀ * m * Q * B * l2 I a + C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := by ring
          rw [e]; linarith
  ·
    have hsmall : (K : ℝ) ^ 2 ≤ m * B := by
      have hPd : (P + 1) ^ (2 * δ') ≤ B := by
        calc (P + 1) ^ (2 * δ') ≤ (P + 1) ^ δ := Real.rpow_le_rpow_of_exponent_le hP1 hδ'δ
          _ ≤ ((P + 1) * K) ^ δ := by
              apply Real.rpow_le_rpow (by linarith) _ hδ.le
              exact le_mul_of_one_le_right (by linarith) hKr
      have hPd1 : 1 ≤ (P + 1) ^ (2 * δ') := Real.one_le_rpow hP1 (by linarith)
      have hmB : m ≤ m * B := le_mul_of_one_le_right (by linarith) hB1
      have hBmB : B ≤ m * B := le_mul_of_one_le_left (by linarith) hm1
      rcases not_and_or.mp h with h1 | h1
      · push Not at h1
        have hK2 : (K : ℝ) ^ 2 ≤ K₀ ^ 2 := pow_le_pow_left₀ (by positivity) h1.le 2
        have hmK : K₀ ^ 2 ≤ m := le_max_left _ _
        linarith
      · push Not at h1
        have hK2 : (K : ℝ) ^ 2 ≤ (P + 1) ^ (2 * δ') := by
          rw [show 2 * δ' = δ' + δ' by ring, Real.rpow_add (by linarith), ← sq]
          exact pow_le_pow_left₀ (by positivity) h1.le 2
        linarith
    have hterm : ∀ k ∈ Finset.Ico K (2 * K),
        Mo.hol R I a k ≤ C₀ * (2 * (K : ℝ)) * (1 + P / R) * l2 I a := by
      intro k hk
      have hk2 : k + 1 ≤ 2 * K := by rw [Finset.mem_Ico] at hk; omega
      have hk2r : (k : ℝ) + 1 ≤ 2 * (K : ℝ) := by exact_mod_cast hk2
      refine (hW' R P k I a hR0 hP hI).trans ?_
      have h0 : 0 ≤ C₀ * (1 + P / R) * l2 I a := by positivity
      calc C₀ * ((k : ℝ) + 1) * (1 + P / R) * l2 I a = (C₀ * (1 + P / R) * l2 I a) * ((k : ℝ) + 1) := by
            ring
        _ ≤ (C₀ * (1 + P / R) * l2 I a) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hk2r h0
        _ = C₀ * (2 * (K : ℝ)) * (1 + P / R) * l2 I a := by ring
    calc ∑ k ∈ Finset.Ico K (2 * K), Mo.hol R I a k
        ≤ ∑ k ∈ Finset.Ico K (2 * K), C₀ * (2 * (K : ℝ)) * (1 + P / R) * l2 I a :=
          Finset.sum_le_sum hterm
      _ = 2 * C₀ * l2 I a * ((K : ℝ) ^ 2 + (K : ℝ) ^ 2 * (P / R)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          rw [show 2 * K - K = K by omega]; ring
      _ ≤ 2 * C₀ * l2 I a * (m * B * Q) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hQdef]
          have h1 : (K : ℝ) ^ 2 ≤ m * B * (K : ℝ) ^ 2 :=
            le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hm1 hB1)
          have h2 : (K : ℝ) ^ 2 * (P / R) ≤ m * B * (P / R) := mul_le_mul_of_nonneg_right hsmall hPR
          calc (K : ℝ) ^ 2 + (K : ℝ) ^ 2 * (P / R) ≤ m * B * (K : ℝ) ^ 2 + m * B * (P / R) :=
                (add_le_add) h1 h2
            _ = m * B * ((K : ℝ) ^ 2 + P / R) := by ring
      _ ≤ (2 * C₀ * m + C₁ * (1 + 1 / δ') * 26 * 26) * Q * B * l2 I a := by
          have : 0 ≤ C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := by positivity
          have e : (2 * C₀ * m + C₁ * (1 + 1 / δ') * 26 * 26) * Q * B * l2 I a =
              2 * C₀ * l2 I a * (m * B * Q) + C₁ * (1 + 1 / δ') * 26 * 26 * Q * B * l2 I a := by ring
          rw [e]; linarith

lemma sum_range_two_pow (f : ℕ → ℝ) (J : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (J + 1)), f k =
      f 0 + ∑ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), f k := by
  induction J with
  | zero => simp [Finset.sum_range_succ]
  | succ J ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih,
      ← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (by omega) :
        2 ^ (J + 1) ≤ 2 ^ (J + 1 + 1))]
    congr 2
    rw [pow_succ 2 (J + 1), mul_comm]

lemma geom_four_le (n : ℕ) : ∑ j ∈ Finset.range n, (4 : ℝ) ^ j ≤ 4 ^ n / 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

lemma final_arith {C₀ Cb δ T E S PR l : ℝ} (hC₀ : 0 < C₀) (hCb : 0 < Cb) (hδ : 0 < δ) (hT : 1 ≤ T)
    (hPR : 0 ≤ PR) (hl : 0 ≤ l) (hE1 : 1 ≤ E) (hTd : 1 ≤ T ^ δ) (hS1 : 1 ≤ S) (hET : E * T ^ δ ≤ S) :
    C₀ * (1 + PR) * l + Cb * E * l * (2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * PR) ≤
      (C₀ + Cb * (2 + 2 / δ)) * (T ^ 2 + PR) * S * l := by
  have hd : 0 ≤ 2 / δ := by positivity
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hES : E ≤ S := (le_mul_of_one_le_right (by linarith) hTd).trans hET
  have hQ1 : 1 + PR ≤ (T ^ 2 + PR) * S :=
    (by linarith : 1 + PR ≤ T ^ 2 + PR).trans (le_mul_of_one_le_right (by positivity) hS1)
  have t1 : C₀ * (1 + PR) * l ≤ C₀ * ((T ^ 2 + PR) * S) * l := by gcongr
  have t2 : Cb * E * l * (2 * T ^ 2) ≤ Cb * S * l * (2 * T ^ 2) := by gcongr
  have t3 : Cb * E * l * ((1 + 2 / δ) * T ^ δ * PR) ≤ Cb * l * ((1 + 2 / δ) * PR) * S := by
    have e : Cb * E * l * ((1 + 2 / δ) * T ^ δ * PR) = Cb * l * ((1 + 2 / δ) * PR) * (E * T ^ δ) := by
      ring
    rw [e]; gcongr
  have t4 : Cb * S * l * (2 * T ^ 2) + Cb * l * ((1 + 2 / δ) * PR) * S ≤
      Cb * (2 + 2 / δ) * (T ^ 2 + PR) * S * l := by
    have hS0 : 0 ≤ S := by linarith
    have h0 : 0 ≤ Cb * S * l := by positivity
    have e : Cb * (2 + 2 / δ) * (T ^ 2 + PR) * S * l =
        Cb * S * l * (2 * T ^ 2) + Cb * l * ((1 + 2 / δ) * PR) * S +
          Cb * S * l * (2 / δ * T ^ 2 + PR) := by ring
    rw [e]
    have : 0 ≤ Cb * S * l * (2 / δ * T ^ 2 + PR) := by positivity
    linarith
  have e2 : Cb * E * l * (2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * PR) =
      Cb * E * l * (2 * T ^ 2) + Cb * E * l * ((1 + 2 / δ) * T ^ δ * PR) := by ring
  have e3 : (C₀ + Cb * (2 + 2 / δ)) * (T ^ 2 + PR) * S * l =
      C₀ * ((T ^ 2 + PR) * S) * l + Cb * (2 + 2 / δ) * (T ^ 2 + PR) * S * l := by ring
  rw [e2, e3]
  linarith

set_option maxHeartbeats 800000 in
theorem sieveSumHol_of_block (Mo : SpecModel) (hW : HolPerWeight Mo) (hB : HolBlock Mo) :
    SieveSumHol Mo := by
  intro ε hε
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨C₀, hC₀, hW'⟩ := hW
  obtain ⟨Cb, hCb, hB'⟩ := hB δ hδ
  refine ⟨C₀ + Cb * (2 + 2 / δ), by positivity, ?_⟩
  intro R P T I a hR0 hP hT hI
  have hI' : HolIdx P I := hI
  have hl2 := l2_nonneg I a
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hP1 : (1 : ℝ) ≤ P + 1 := by linarith
  have hPR : 0 ≤ P / R := by positivity
  set N := ⌊T⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT)
  have hNT : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  set J := Nat.log 2 N with hJdef
  have hNlt : N < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hJN : 2 ^ J ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hJT : (2 : ℝ) ^ J ≤ T := by
    calc (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
      _ ≤ N := by exact_mod_cast hJN
      _ ≤ T := hNT
  have hpos : ∀ k, 0 ≤ Mo.hol R I a k := fun k => Mo.hol_nonneg R I a k
  set E : ℝ := ((P + 1) * T) ^ δ with hEdef
  have hPT1 : 1 ≤ (P + 1) * T := one_le_mul_of_one_le_of_one_le hP1 hT
  have hE1 : 1 ≤ E := Real.one_le_rpow hPT1 hδ.le

  have hblock : ∀ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Mo.hol R I a k ≤
      Cb * E * l2 I a * ((4 : ℝ) ^ j + P / R) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := hB' R P (2 ^ j) I a hR0 hP Nat.one_le_two_pow hI'
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
    rw [hcast] at h
    have h2j : (2 : ℝ) ^ j ≤ T :=
      (pow_le_pow_right₀ (by norm_num) hjJ).trans hJT
    have hEj : ((P + 1) * (2 : ℝ) ^ j) ^ δ ≤ E := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact mul_le_mul_of_nonneg_left h2j (by linarith)
    have h4 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at h
    refine h.trans ?_
    have : 0 ≤ Cb * ((4 : ℝ) ^ j + P / R) := by positivity
    calc Cb * ((4 : ℝ) ^ j + P / R) * ((P + 1) * (2 : ℝ) ^ j) ^ δ * l2 I a
        ≤ Cb * ((4 : ℝ) ^ j + P / R) * E * l2 I a := by gcongr
      _ = Cb * E * l2 I a * ((4 : ℝ) ^ j + P / R) := by ring

  have hJcount : ((J : ℝ) + 1) ≤ (1 + 2 / δ) * T ^ δ := by
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h1 : (J : ℝ) * Real.log 2 ≤ T ^ δ / δ := by
      have := Real.log_le_rpow_div (x := (2 : ℝ) ^ J) (by positivity) hδ
      rw [Real.log_pow] at this
      refine this.trans ?_
      apply div_le_div_of_nonneg_right _ hδ.le
      exact Real.rpow_le_rpow (by positivity) hJT hδ.le
    have hT1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
    have hJ0 : (0 : ℝ) ≤ J := by positivity
    have h2 : (J : ℝ) ≤ 2 * (T ^ δ / δ) := by
      have : (J : ℝ) * (1 / 2) ≤ (J : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2.le hJ0
      linarith
    have : 2 * (T ^ δ / δ) = 2 / δ * T ^ δ := by ring
    have h3 : (1 : ℝ) ≤ 1 * T ^ δ := by linarith
    linarith
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((4 : ℝ) ^ j + P / R) ≤
      2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * (P / R) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := geom_four_le (J + 1)
    have h2 : (4 : ℝ) ^ (J + 1) / 3 ≤ 2 * T ^ 2 := by
      have : (4 : ℝ) ^ (J + 1) = 4 * ((2 : ℝ) ^ J) ^ 2 := by
        rw [pow_succ, ← pow_mul, mul_comm J 2, pow_mul]; norm_num; ring
      rw [this]
      have : ((2 : ℝ) ^ J) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hJT 2
      have : (0 : ℝ) ≤ T ^ 2 := by positivity
      linarith
    have h3 : ((J + 1 : ℕ) : ℝ) * (P / R) ≤ (1 + 2 / δ) * T ^ δ * (P / R) := by
      push_cast; exact mul_le_mul_of_nonneg_right hJcount hPR
    linarith

  have hTd1 : 1 ≤ T ^ δ := Real.one_le_rpow hT hδ.le
  have hfinal_slack : E * T ^ δ ≤ ((R : ℝ) * (P + 1) * T) ^ ε := by
    have hT0 : (0 : ℝ) ≤ T := by linarith
    calc E * T ^ δ ≤ E * ((P + 1) * T) ^ δ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow hT0 _ hδ.le
          exact le_mul_of_one_le_left hT0 hP1
      _ = ((P + 1) * T) ^ ε := by
          rw [hEdef, ← Real.rpow_add (by positivity)]; congr 1; rw [hδdef]; ring
      _ ≤ ((R : ℝ) * (P + 1) * T) ^ ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          rw [mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hRr
  have hS1 : 1 ≤ ((R : ℝ) * (P + 1) * T) ^ ε := by
    have : 1 ≤ (R : ℝ) * (P + 1) * T := by
      have := one_le_mul_of_one_le_of_one_le hRr hP1
      exact one_le_mul_of_one_le_of_one_le this hT
    exact Real.one_le_rpow this hε.le
  set S : ℝ := ((R : ℝ) * (P + 1) * T) ^ ε with hSdef
  calc ∑ k ∈ Finset.range (⌊T⌋₊ + 1), Mo.hol R I a k
      ≤ ∑ k ∈ Finset.range (2 ^ (J + 1)), Mo.hol R I a k :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (show ⌊T⌋₊ + 1 ≤ 2 ^ (J + 1) by omega))
          (fun _ _ _ => hpos _)
    _ = Mo.hol R I a 0 + ∑ j ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Mo.hol R I a k := sum_range_two_pow _ J
    _ ≤ C₀ * ((0 : ℕ) + 1 : ℝ) * (1 + P / R) * l2 I a +
          ∑ j ∈ Finset.range (J + 1), Cb * E * l2 I a * ((4 : ℝ) ^ j + P / R) :=
        (add_le_add) (hW' R P 0 I a hR0 hP hI') (Finset.sum_le_sum hblock)
    _ = C₀ * (1 + P / R) * l2 I a +
          Cb * E * l2 I a * ∑ j ∈ Finset.range (J + 1), ((4 : ℝ) ^ j + P / R) := by
        rw [← Finset.mul_sum]; push_cast; ring
    _ ≤ C₀ * (1 + P / R) * l2 I a +
          Cb * E * l2 I a * (2 * T ^ 2 + (1 + 2 / δ) * T ^ δ * (P / R)) := by
        gcongr
    _ ≤ (C₀ + Cb * (2 + 2 / δ)) * (T ^ 2 + P / R) * S * l2 I a :=
        final_arith hC₀ hCb hδ hT hPR hl2 hE1 hTd1 hS1 hfinal_slack

theorem sieveSumHol_of_parts (Mo : SpecModel) (hW : HolPerWeight Mo) (hR : HolLevelRaise Mo)
    (hC : HolCoherent Mo) : SieveSumHol Mo :=
  sieveSumHol_of_block Mo hW (holBlock_of_parts Mo hW hR hC)

end BlueMod.FI.Sieve
end

