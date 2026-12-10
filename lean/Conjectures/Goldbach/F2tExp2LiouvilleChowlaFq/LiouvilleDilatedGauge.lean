import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part27a3ALocalPhaseAnd3StepFq

/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Char2Chowla.Part28b1DilatedLocalEngine for arbitrary finite fields of characteristic two.
-/

namespace LiouvilleDilatedGauge

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a3A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Quadratic remainder term `(α Y^2 + α^2 z Y + α^3 z^2) / D^2` in characteristic 2. -/
noncomputable def dilQuadTerm {E : Type*} [Field E] (D α z Y : E) : E :=
  (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) / D ^ 2

/-- In any field of characteristic 2, `(Y + α z)^3 / (D^2 z) = Y^3 / (D^2 z) + dilQuadTerm D α z Y`. -/
theorem char2_cube_expand_div {E : Type*} [Field E] [CharP E 2]
    (D α z Y : E) (hz : z ≠ 0) :
    (Y + α * z) ^ 3 / (D ^ 2 * z) = Y ^ 3 / (D ^ 2 * z) + dilQuadTerm D α z Y := by
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hcub : (Y + α * z) ^ 3 = Y ^ 3 + z * (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) := by
    linear_combination (Y ^ 2 * (α * z) + Y * (α * z) ^ 2) * h2
  unfold dilQuadTerm
  rw [hcub, add_div]
  congr 1
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hz, hD]

/-- In any commutative ring of characteristic 2, the 3-step Boolean-cube sum of any bilinear form
`z * y` vanishes identically. -/
theorem sum_bits3_bilinear_eq_zero {E : Type*} [CommRing E] [CharP E 2]
    (z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun ε => (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ε => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p =>
      (z₀ + (if p.1 then z₁ else 0) + (if p.2.1 then z₂ else 0) + (if p.2.2 then z₃ else 0)) *
      (y₀ + (if p.1 then y₁ else 0) + (if p.2.1 then y₂ else 0) + (if p.2.2 then y₃ else 0)))
      _ (fun ⟨_, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hexp :
      ((z₀ + z₁ + z₂ + z₃) * (y₀ + y₁ + y₂ + y₃) + (z₀ + z₁ + z₂) * (y₀ + y₁ + y₂) +
        ((z₀ + z₁ + z₃) * (y₀ + y₁ + y₃) + (z₀ + z₁) * (y₀ + y₁)) +
        ((z₀ + z₂ + z₃) * (y₀ + y₂ + y₃) + (z₀ + z₂) * (y₀ + y₂) +
          ((z₀ + z₃) * (y₀ + y₃) + z₀ * y₀))) =
      2 * (4 * z₀ * y₀ + 2 * z₀ * y₁ + 2 * z₀ * y₂ + 2 * z₀ * y₃ +
        2 * z₁ * y₀ + 2 * z₁ * y₁ + z₁ * y₂ + z₁ * y₃ +
        2 * z₂ * y₀ + z₂ * y₁ + 2 * z₂ * y₂ + z₂ * y₃ +
        2 * z₃ * y₀ + z₃ * y₁ + z₃ * y₂ + 2 * z₃ * y₃) := by ring
  rw [hexp, h2, zero_mul]

/-- 3-step Boolean-cube sum of `dilQuadTerm D α z Y` vanishes identically in char 2. -/
theorem sum_bits3_dilQuadTerm_eq_zero {E : Type*} [Field E] [CharP E 2]
    (D α z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      dilQuadTerm D α
        (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0))
        (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  unfold dilQuadTerm
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have h1 : (∑ ε : Fin 3 → Bool, α * (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero y₀ y₁ y₂ y₃ y₀ y₁ y₂ y₃, mul_zero]
  have h2 : (∑ ε : Fin 3 → Bool, α ^ 2 *
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_bits3_bilinear_eq_zero z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃, mul_zero]
  have h3 : (∑ ε : Fin 3 → Bool, α ^ 3 * (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero z₀ z₁ z₂ z₃ z₀ z₁ z₂ z₃, mul_zero]
  simp only [Finset.sum_add_distrib, h1, h2, h3, add_zero, zero_mul]

/-- Local `dLocal` scaling law: if `P ∣ M_i`, then `dLocal P (d_i * M_i) = etaLocal P d_i * dLocal P M_i`. -/
theorem dLocal_mul_of_dvd {P d_i M_i : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (hPM : P ∣ M_i) :
    dLocalK P (d_i * M_i) =
      etaLocalK P d_i * dLocalK P M_i := by
  have hsq : (dLocalK P (d_i * M_i)) ^ 2 =
      (etaLocalK P d_i * dLocalK P M_i) ^ 2 := by
    rw [mul_pow, etaLocalK_sq]
    unfold dLocalK
    rw [← map_pow, ← map_pow, ← derivative_eq_split1K_sq, ← derivative_eq_split1K_sq,
      Polynomial.derivative_mul, map_add, map_mul, map_mul]
    have hM0 : AdjoinRoot.mk P M_i = 0 := AdjoinRoot.mk_eq_zero.mpr hPM
    rw [hM0, mul_zero, zero_add]
  have h0 : (dLocalK P (d_i * M_i) +
      etaLocalK P d_i * dLocalK P M_i) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact (add_eq_zero_iff_eq_K).mp (eq_zero_of_pow_eq_zero h0)

/-- `split1` of a product `A * B` in `K[X]`. -/
theorem split1_mul_K (A B : K[X]) :
    split1K (A * B) =
      split0K A * split1K B +
      split1K A * split0K B := by
  have hA := frobenius_split_exists_K A
  have hB := frobenius_split_exists_K B
  have heq : (split0K (A * B)) ^ 2 + Polynomial.X * (split1K (A * B)) ^ 2 =
      (split0K A * split0K B +
        Polynomial.X * (split1K A * split1K B)) ^ 2 +
      Polynomial.X * (split0K A * split1K B +
        split1K A * split0K B) ^ 2 := by
    rw [← frobenius_split_exists_K (A * B), CharTwo.add_sq, CharTwo.add_sq]
    conv_lhs => rw [hA, hB]
    ring
  exact (frobenius_split_unique_K heq).2

/-- Quadratic gauge phase (typeclass-explicit form) for `(P, M_v, d_i, u_i)` at `x`. -/
noncomputable def dilQuadPhaseAux (P M_v d_i u_i : K[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : K[X] × K[X]) : ZMod 2 :=
  let D := dLocalK P M_v
  let δ := etaLocalK P d_i
  let α := AdjoinRoot.mk P (split1K d_i) / δ
  let z := poleCoordK P x + etaLocalK P u_i
  let Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i) +
    sigmaRootK P * D
  trEF2 P (dilQuadTerm D α z Y)

/-- The quadratic gauge sign for every finite field of characteristic two. -/
noncomputable def dilQuadSign (P M_v d_i u_i : K[X]) (x : K[X] × K[X]) : ℤ :=
  if hIrr : Irreducible P then
    letI : Fact (Irreducible P) := ⟨hIrr⟩
    letI : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    letI : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    Char2Chowla.Part1.signZ2 (dilQuadPhaseAux P M_v d_i u_i x)
  else 1

theorem abs_dilQuadSign (P M_v d_i u_i : K[X]) (x : K[X] × K[X]) :
    |dilQuadSign P M_v d_i u_i x| = 1 := by
  unfold dilQuadSign; split_ifs
  · exact abs_signZ2_K _
  · simp

/-- Any 3 shifts `δ₁, δ₂, δ₃` annihilate `dilQuadSign P M_v d_i u_i` identically to `1`. -/
theorem deltaList_three_dilQuadSign_eq_one (P M_v d_i u_i : K[X])
    (δ₁ δ₂ δ₃ x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (dilQuadSign P M_v d_i u_i) x = 1 := by
  rw [deltaList_eq_prod_bits]
  unfold dilQuadSign
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    rw [prod_signZ2_K]
    unfold dilQuadPhaseAux
    rw [← map_sum (trEF2 P)]
    have hshift : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        bitShiftSum [δ₁, δ₂, δ₃] ε =
          (if ε 0 then δ₁ else 0) + (if ε 1 then δ₂ else 0) + (if ε 2 then δ₃ else 0) := fun ε => by
      unfold bitShiftSum; change (∑ i : Fin 3, if ε i then [δ₁, δ₂, δ₃][i] else 0) = _
      rw [Fin.sum_univ_three]; rfl
    have hsum0 : (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        dilQuadTerm (dLocalK P M_v)
          (AdjoinRoot.mk P (split1K d_i) / etaLocalK P d_i)
          (poleCoordK P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + etaLocalK P u_i)
          (AdjoinRoot.mk P (x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 +
            AdjoinRoot.mk P (split1K u_i) +
            sigmaRootK P * dLocalK P M_v)) = 0 := by
      change (∑ ε : Fin 3 → Bool, _) = 0
      have hterm : ∀ ε : Fin 3 → Bool,
          dilQuadTerm (dLocalK P M_v)
            (AdjoinRoot.mk P (split1K d_i) / etaLocalK P d_i)
            (poleCoordK P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + etaLocalK P u_i)
            (AdjoinRoot.mk P (x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 +
              AdjoinRoot.mk P (split1K u_i) +
              sigmaRootK P * dLocalK P M_v) =
          dilQuadTerm (dLocalK P M_v)
            (AdjoinRoot.mk P (split1K d_i) / etaLocalK P d_i)
            ((poleCoordK P x + etaLocalK P u_i) +
              (if ε 0 then poleCoordK P δ₁ else 0) + (if ε 1 then poleCoordK P δ₂ else 0) +
              (if ε 2 then poleCoordK P δ₃ else 0))
            ((AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i) +
              sigmaRootK P * dLocalK P M_v) +
              (if ε 0 then AdjoinRoot.mk P δ₁.2 else 0) + (if ε 1 then AdjoinRoot.mk P δ₂.2 else 0) +
              (if ε 2 then AdjoinRoot.mk P δ₃.2 else 0)) := fun ε => by
        rw [hshift ε]
        have hp_ite : ∀ (b : Bool) (d : K[X] × K[X]),
            poleCoordK P (if b then d else 0) = if b then poleCoordK P d else 0 := fun b d => by
          cases b <;> simp [poleCoordK]
        have hs_ite : ∀ (b : Bool) (d : K[X] × K[X]),
            AdjoinRoot.mk P (if b then d else (0 : K[X] × K[X])).2 =
              if b then AdjoinRoot.mk P d.2 else 0 := fun b d => by cases b <;> simp
        congr 1
        · rw [poleCoordK_add, poleCoordK_add, poleCoordK_add, hp_ite, hp_ite, hp_ite]; ring
        · simp only [Prod.snd_add, map_add, hs_ite]; ring
      simp_rw [hterm]
      exact sum_bits3_dilQuadTerm_eq_zero _ _ _ _ _ _ _ _ _ _
    rw [hsum0, map_zero, Char2Chowla.Part1.signZ2_zero]
  · simp

/-- Single-factor dilated local character `chiMultiPK M_i {0} P (splitPairK ((frobNormMapK x + u_i) /ₘ d_i))`. -/
noncomputable def chiDilSingleP (M_i d_i u_i P : K[X])
    (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M_i {0} P (splitPairK ((frobNormMapK x + u_i) /ₘ d_i))

/-- **Quadratic-Dilation Gauge Invariance Theorem (Single Factor)**:
for irreducible `P ∤ d_i` with `P ∣ M_i`, whenever `d_i` is monic and `d_i ∣ frobNormMapK x + u_i`:
`chiDilSingleP M_i d_i u_i P x = chiMultiPK (d_i * M_i) {u_i} P x * dilQuadSign P (d_i * M_i) d_i u_i x`. -/
theorem chiDilSingleP_eq_undilated_mul_quad {P M_i d_i u_i : K[X]}
    (hIrr : Irreducible P) (hdm : d_i.Monic) (hPnd : ¬ (P ∣ d_i)) (hPM : P ∣ M_i)
    {x : K[X] × K[X]} (hdvd : d_i ∣ frobNormMapK x + u_i) :
    chiDilSingleP M_i d_i u_i P x =
      chiMultiPK (d_i * M_i) {u_i} P x * dilQuadSign P (d_i * M_i) d_i u_i x := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set A_i := (frobNormMapK x + u_i) /ₘ d_i
  have hmul_eq : d_i * A_i = frobNormMapK x + u_i := by
    have hdiv := Polynomial.modByMonic_add_div (frobNormMapK x + u_i) d_i
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdvd, zero_add] at hdiv
  set δ := etaLocalK P d_i
  have hδ0 : δ ≠ 0 := fun h0 => hPnd (AdjoinRoot.mk_eq_zero.mp (by
    dsimp only [δ] at h0
    rw [← etaLocalK_sq P d_i, h0, zero_pow (by decide)]))
  have hpc_Ai : poleCoordK P (splitPairK A_i) = (poleCoordK P x + etaLocalK P u_i) / δ := by
    rw [eq_div_iff hδ0]
    have hsq : (poleCoordK P (splitPairK A_i) * δ) ^ 2 = (poleCoordK P x + etaLocalK P u_i) ^ 2 := by
      rw [mul_pow, poleCoordK_sq, frobNormMapK_splitPairK, etaLocalK_sq,
        CharTwo.add_sq, poleCoordK_sq, etaLocalK_sq, ← map_mul, ← map_add, mul_comm, hmul_eq]
    have h0 : (poleCoordK P (splitPairK A_i) * δ + (poleCoordK P x + etaLocalK P u_i)) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
    exact (add_eq_zero_iff_eq_K).mp (eq_zero_of_pow_eq_zero h0)
  have hpole_iff : poleCoordK P (splitPairK A_i) ∈ poleSetK P {0} ↔ poleCoordK P x ∈ poleSetK P {u_i} := by
    simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton, hpc_Ai]
    have heta0 : etaLocalK P 0 = 0 := by simp [etaLocalK]
    rw [heta0, div_eq_zero_iff, or_iff_left hδ0, add_eq_zero_iff_eq_K]
  unfold chiDilSingleP chiMultiPK dilQuadSign
  rw [dite_eq_left hIrr, dite_eq_left hIrr, dite_eq_left hIrr]
  unfold chiMultiPKaux
  by_cases hp : poleCoordK P x ∈ poleSetK P {u_i}
  · rw [ite_eq_left (hpole_iff.mpr hp), ite_eq_left hp, zero_mul]
  · rw [ite_eq_right (fun h => hp (hpole_iff.mp h)), ite_eq_right hp, Finset.sum_singleton, Finset.sum_singleton,
      ← Char2Chowla.Part1.signZ2_add]
    congr 1
    have hz0 : poleCoordK P x + etaLocalK P u_i ≠ 0 := fun h0 =>
      hp (by simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton]; exact (add_eq_zero_iff_eq_K).mp h0)
    have hDM : dLocalK P (d_i * M_i) = δ * dLocalK P M_i :=
      dLocal_mul_of_dvd hPM
    have hsp1 : split0K d_i * split1K A_i +
        split1K d_i * split0K A_i = x.2 + split1K u_i := by
      rw [← split1_mul_K, hmul_eq]
      have h1 := congrArg Prod.snd (splitPairK_add (frobNormMapK x) u_i)
      rw [splitPairK_frobNormMapK] at h1; exact h1
    have hbi : AdjoinRoot.mk P (split1K A_i) =
        (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i)) / δ +
        (AdjoinRoot.mk P (split1K d_i) / δ ^ 2) * (poleCoordK P x + etaLocalK P u_i) := by
      have h1 : AdjoinRoot.mk P (split0K d_i) * AdjoinRoot.mk P (split1K A_i) +
          AdjoinRoot.mk P (split1K d_i) * AdjoinRoot.mk P (split0K A_i) =
          AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i) := by
        simpa only [map_add, map_mul] using congrArg (AdjoinRoot.mk P) hsp1
      have h2e : (2 : AdjoinRoot P) = 0 := by simpa using CharP.cast_eq_zero (AdjoinRoot P) 2
      have hai : AdjoinRoot.mk P (split0K A_i) =
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K A_i) +
          (poleCoordK P x + etaLocalK P u_i) / δ := by
        have h2 : AdjoinRoot.mk P (split0K A_i) +
            (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K A_i) =
            (poleCoordK P x + etaLocalK P u_i) / δ := hpc_Ai
        linear_combination h2 - (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K A_i) * h2e
      have hδeq : δ = AdjoinRoot.mk P (split0K d_i) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K d_i) := rfl
      have hlin : δ * AdjoinRoot.mk P (split1K A_i) =
          AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i) +
          AdjoinRoot.mk P (split1K d_i) * ((poleCoordK P x + etaLocalK P u_i) / δ) := by
        rw [hai] at h1
        linear_combination h1 + hδeq * AdjoinRoot.mk P (split1K A_i) -
          AdjoinRoot.mk P (split1K d_i) * ((poleCoordK P x + etaLocalK P u_i) / δ) * h2e
      have hlin2 : δ ^ 2 * AdjoinRoot.mk P (split1K A_i) =
          δ * (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i)) +
          AdjoinRoot.mk P (split1K d_i) * (poleCoordK P x + etaLocalK P u_i) := by
        calc δ ^ 2 * AdjoinRoot.mk P (split1K A_i)
            = δ * (δ * AdjoinRoot.mk P (split1K A_i)) := by ring
          _ = δ * (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i)) +
              AdjoinRoot.mk P (split1K d_i) * (δ * ((poleCoordK P x + etaLocalK P u_i) / δ)) := by
              rw [hlin]; ring
          _ = _ := by rw [mul_div_cancel₀ _ hδ0]
      field_simp [hδ0]; linear_combination hlin2
    unfold localPhiSimpleK dilQuadPhaseAux
    rw [← map_add (trEF2 P)]
    congr 1
    set D := dLocalK P (d_i * M_i)
    set z := poleCoordK P x + etaLocalK P u_i
    set Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K u_i) + sigmaRootK P * D
    set α := AdjoinRoot.mk P (split1K d_i) / δ
    have hsp00 : split0K (0 : K[X]) = 0 := by simp
    have hsp10 : split1K (0 : K[X]) = 0 := by simp
    have hnum_eq : AdjoinRoot.mk P ((splitPairK A_i).2 + split1K 0) +
        sigmaRootK P * dLocalK P M_i = (Y + α * z) / δ := by
      change AdjoinRoot.mk P (split1K A_i + split1K 0) + _ = _
      rw [hsp10, add_zero, hbi, show dLocalK P M_i = D / δ from by rw [hDM, mul_div_cancel_left₀ _ hδ0]]
      dsimp only [Y, α, z]; field_simp [hδ0]; ring
    have hden_eq : (dLocalK P M_i) ^ 2 *
        (AdjoinRoot.mk P ((splitPairK A_i).1 + split0K 0) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P ((splitPairK A_i).2 + split1K 0)) =
        D ^ 2 * z / δ ^ 3 := by
      rw [hsp00, hsp10, add_zero, add_zero]
      have hpc' : AdjoinRoot.mk P (splitPairK A_i).1 + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (splitPairK A_i).2 = z / δ := hpc_Ai
      rw [hpc', show dLocalK P M_i = D / δ from by rw [hDM, mul_div_cancel_left₀ _ hδ0]]
      field_simp [hδ0]
    have hrhs_eq : (AdjoinRoot.mk P (x.2 + split1K u_i) + sigmaRootK P * D) ^ 3 /
        (D ^ 2 * (AdjoinRoot.mk P (x.1 + split0K u_i) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (x.2 + split1K u_i))) =
        Y ^ 3 / (D ^ 2 * z) := by
      have h1 : AdjoinRoot.mk P (x.2 + split1K u_i) + sigmaRootK P * D = Y := by
        dsimp only [Y]; rw [map_add]
      have h2 : AdjoinRoot.mk P (x.1 + split0K u_i) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (x.2 + split1K u_i) = z := by
        dsimp only [z]; unfold poleCoordK etaLocalK; simp only [map_add]; ring
      rw [h1, h2]
    rw [hnum_eq, hden_eq, hrhs_eq, ← char2_cube_expand_div D α z Y hz0]
    field_simp [hδ0]

end LiouvilleDilatedGauge
