import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part9

section

-- B22PrimeDenseNonzeroProof.B22PrimeCarryFourier

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

theorem valMinAbs_in_shifted_window {M m c d : ℕ} [NeZero M]
    (hm : m < M) (hc : d ≤ c) (hc' : c + d < M) (hd : 2 * d < M) :
    |(((m : ZMod M) - (c : ZMod M)).valMinAbs)| ≤ (d : ℤ) ↔
      c - d ≤ m ∧ m ≤ c + d := by
  let z : ZMod M := (m : ZMod M) - (c : ZMod M)
  change |z.valMinAbs| ≤ (d : ℤ) ↔ _
  constructor
  · intro h
    obtain ⟨hL, hU⟩ := abs_le.mp h
    let j : ℤ := (c : ℤ) + z.valMinAbs
    have hj0 : 0 ≤ j := by dsimp [j]; omega
    have hjM : j < (M : ℤ) := by dsimp [j]; omega
    have hjNat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
    have hjCast : (j : ZMod M) = (m : ZMod M) := by
      simp only [j, Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs, z]
      abel
    have hNatCast : (j.toNat : ZMod M) = (m : ZMod M) := by
      rw [← Int.cast_natCast, hjNat, hjCast]
    have hjLt : j.toNat < M := by omega
    have he : j.toNat = m := by
      have hh := congrArg ZMod.val hNatCast
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hjLt, Nat.mod_eq_of_lt hm] using hh
    have hReal : j = (m : ℤ) := hjNat.symm.trans (by exact_mod_cast he)
    dsimp [j] at hReal
    omega
  · rintro ⟨hL, hU⟩
    have hZ : z.valMinAbs = (m : ℤ) - (c : ℤ) := by
      refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
      · simp [z]
      · exact ⟨by omega, by omega⟩
    rw [hZ, abs_le]
    omega

private theorem norm_stdAddChar_eq_one_carry {M : ℕ} [NeZero M] (x : ZMod M) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

set_option maxHeartbeats 1400000 in
/-- The exact carry gate factors into fixed left and right additive phases.
The same logarithmic coefficient envelope works for either carry value. -/
theorem b22PrimeCarry_fourier_cut {p : ℕ} [NeZero p] (hp : p % 2 = 1) (c : ℕ) (hc : c < 2) :
    ∃ β : ZMod (2 * p + 1) → ℂ,
      (∑ k : ZMod (2 * p + 1), ‖β k‖) ≤ 3 + Real.log (2 * p + 1 : ℕ) ∧
      ∀ u v : ZMod p,
        (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
          ∑ k : ZMod (2 * p + 1), β k *
            ZMod.stdAddChar (k * (u.val : ZMod (2 * p + 1))) *
            ZMod.stdAddChar (k * (v.val : ZMod (2 * p + 1))) := by
  let M := 2 * p + 1
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  let d := p / 2
  let C := c * p + d
  let δ (k : ZMod M) : ℂ := if k = 0 then 1 else 0
  let f : ZMod M → ℂ := centeredShortCut (d : ℤ)
  let β (k : ZMod M) : ℂ :=
    δ k - normalizedDFT f k * ZMod.stdAddChar (-(k * (C : ZMod M)))
  have hp0 : 0 < p := NeZero.pos p
  have hd : 2 * (d : ℤ) < (M : ℤ) := by dsimp [d, M]; omega
  have hC : d ≤ C := by dsimp [C]; omega
  have hC' : C + d < M := by
    have h : c = 0 ∨ c = 1 := by omega
    rcases h with rfl | rfl <;> simp only [C, d, M, zero_mul, zero_add, one_mul] <;> omega
  refine ⟨β, ?_, ?_⟩
  · have hD (k : ZMod M) : ‖β k‖ ≤ ‖δ k‖ + centeredCutEnvelope k := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_stdAddChar_eq_one_carry, mul_one]
      exact add_le_add le_rfl (normalizedDFT_centeredShortCut_le hd k)
    have hδ : (∑ k : ZMod M, ‖δ k‖) = 1 := by
      rw [sum_eq_single (0 : ZMod M)]
      · simp [δ]
      · intro k _ hk
        simp [δ, hk]
      · exact fun hn => (hn (mem_univ _)).elim
    calc
      _ ≤ ∑ k : ZMod M, (‖δ k‖ + centeredCutEnvelope k) := sum_le_sum (fun k _ => hD k)
      _ ≤ _ := by
        rw [sum_add_distrib, hδ]
        have h := centeredCutEnvelope_sum_le (N := M) (by dsimp [M]; omega) (by dsimp [M]; omega)
        change _ ≤ 3 + Real.log (M : ℝ)
        linarith only [h]
  · intro u v
    let m := u.val + v.val
    have hm : m < M := by
      have hu := ZMod.val_lt u
      have hv := ZMod.val_lt v
      dsimp [m, M]
      omega
    have hQuot : b22PrimeCarry u v = c ↔ c * p ≤ m ∧ m < (c + 1) * p := by
      change m / p = c ↔ _
      rw [← Nat.le_div_iff_mul_le hp0, ← Nat.div_lt_iff_lt_mul hp0]
      omega
    have hBounds : c * p ≤ m ∧ m < (c + 1) * p ↔ C - d ≤ m ∧ m ≤ C + d := by
      rw [Nat.add_mul, one_mul]
      dsimp [C, d]
      omega
    have hWindow : b22PrimeCarry u v = c ↔
        |(((m : ZMod M) - (C : ZMod M)).valMinAbs)| ≤ (d : ℤ) :=
      hQuot.trans (hBounds.trans (valMinAbs_in_shifted_window hm hC hC' (by dsimp [d, M]; omega)).symm)
    have hGate : (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
        1 - f ((m : ZMod M) - (C : ZMod M)) := by
      by_cases h : b22PrimeCarry u v = c
      · simp [h, f, centeredShortCut, not_lt_of_ge (hWindow.mp h)]
      · have q : (d : ℤ) < |(((m : ZMod M) - (C : ZMod M)).valMinAbs)| := lt_of_not_ge (fun h' => h (hWindow.mpr h'))
        simp [h, f, centeredShortCut, q]
    have hOne :
        (∑ k : ZMod M, δ k * ZMod.stdAddChar (k * (u.val : ZMod M)) *
          ZMod.stdAddChar (k * (v.val : ZMod M))) = 1 := by
      rw [sum_eq_single (0 : ZMod M)]
      · simp [δ]
      · intro k _ hk
        simp [δ, hk]
      · exact fun hn => (hn (mem_univ _)).elim
    change _ = ∑ k : ZMod M, β k * ZMod.stdAddChar (k * (u.val : ZMod M)) *
      ZMod.stdAddChar (k * (v.val : ZMod M))
    let X (k : ZMod M) := ZMod.stdAddChar (k * (u.val : ZMod M))
    let Y (k : ZMod M) := ZMod.stdAddChar (k * (v.val : ZMod M))
    let Z (k : ZMod M) := ZMod.stdAddChar (-(k * (C : ZMod M)))
    have hProduct (k : ZMod M) : ZMod.stdAddChar (k * (m : ZMod M)) = X k * Y k := by
      simp only [m, Nat.cast_add, mul_add, AddChar.map_add_eq_mul, X, Y]
    have hDFT : f ((m : ZMod M) - (C : ZMod M)) =
        ∑ k : ZMod M, normalizedDFT f k * (X k * Y k) * Z k := by
      simpa only [hProduct, Z] using normalizedDFT_sub f (m : ZMod M) (C : ZMod M)
    calc
      _ = 1 - f ((m : ZMod M) - (C : ZMod M)) := hGate
      _ = (∑ k : ZMod M, δ k * X k * Y k) -
          (∑ k : ZMod M, normalizedDFT f k * (X k * Y k) * Z k) := by
        rw [show (∑ k : ZMod M, δ k * X k * Y k) = 1 from hOne, ← hDFT]
      _ = _ := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        change δ k * X k * Y k - normalizedDFT f k * (X k * Y k) * Z k =
          (δ k - normalizedDFT f k * Z k) * X k * Y k
        rw [sub_mul, sub_mul]
        congr 1
        ac_rfl

/-- The fixed Fourier coefficients of the carry give the same expansion for all inputs. -/
theorem b22PrimeCarry_convolution_eq_jacobi_of_gate {p : ℕ} [Fact p.Prime]
    (c : ℕ) (β : ZMod (2 * p + 1) → ℂ)
    (hEq : ∀ u v : ZMod p,
      (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
        ∑ k : ZMod (2 * p + 1), β k *
          ZMod.stdAddChar (k * (u.val : ZMod (2 * p + 1))) *
          ZMod.stdAddChar (k * (v.val : ZMod (2 * p + 1))))
    (U V H : ZMod p → ℂ)
    (hU : U 0 = 0) (hV : V 0 = 0) (hH : H 0 = 0) :
  (∑ x : ZMod p, ∑ y : ZMod p,
    if b22PrimeCarry x y = c then H (x + y) * U x * V y else 0) =
  ∑ k : ZMod (2 * p + 1), β k *
    ∑ ν : DirichletCharacter ℂ p,
      jacobiProductRow
        (primeNormalizedCharCoeff (fun x =>
          U x * ZMod.stdAddChar (k * (x.val : ZMod (2 * p + 1)))))
        (primeNormalizedCharCoeff (fun y =>
          V y * ZMod.stdAddChar (k * (y.val : ZMod (2 * p + 1))))) ν *
          ∑ z : ZMod p, H z * ν z := by
  let M := 2 * p + 1
  let U' (k : ZMod M) (x : ZMod p) := U x * ZMod.stdAddChar (k * (x.val : ZMod M))
  let V' (k : ZMod M) (y : ZMod p) := V y * ZMod.stdAddChar (k * (y.val : ZMod M))
  have hPoint (x y : ZMod p) :
      (if b22PrimeCarry x y = c then H (x + y) * U x * V y else 0) =
        ∑ k : ZMod M, β k * (H (x + y) * U' k x * V' k y) := by
    calc
      _ = (if b22PrimeCarry x y = c then (1 : ℂ) else 0) * (H (x + y) * U x * V y) := by
        by_cases h : b22PrimeCarry x y = c <;> simp [h]
      _ = _ := by
        rw [hEq x y, sum_mul]
        exact sum_congr rfl fun k _ => by dsimp only [U', V']; ring
  have hJacobi (k : ZMod M) :
      (∑ x : ZMod p, ∑ y : ZMod p, H (x + y) * U' k x * V' k y) =
        ∑ ν : DirichletCharacter ℂ p,
          jacobiProductRow (primeNormalizedCharCoeff (U' k)) (primeNormalizedCharCoeff (V' k)) ν *
            ∑ z : ZMod p, H z * ν z := by
    have hU' : U' k 0 = 0 := by simp [U', hU]
    have hV' : V' k 0 = 0 := by simp [V', hV]
    rw [← sum_mulChar_expansions_eq_jacobiProductRows
      (primeNormalizedCharCoeff (U' k)) (primeNormalizedCharCoeff (V' k)) H hH]
    simp_rw [sum_primeNormalizedCharCoeff_eq (U' k) hU', sum_primeNormalizedCharCoeff_eq (V' k) hV']
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ k : ZMod M, β k * (H (x + y) * U' k x * V' k y) := by
      simp_rw [hPoint]
    _ = ∑ k : ZMod M, β k * (∑ x : ZMod p, ∑ y : ZMod p, H (x + y) * U' k x * V' k y) := by
      simp_rw [sum_comm (s := (univ : Finset (ZMod p))) (t := (univ : Finset (ZMod M)))]
      simp only [mul_sum]
    _ = _ := by simp_rw [hJacobi]; rfl

/-- The exact carry-weighted sheet is a bounded-mass sum of separate
left and right phases, followed by the original Jacobi product expansion. -/
theorem b22PrimeCarry_convolution_eq_jacobi {p : ℕ} [Fact p.Prime]
    (hp : p % 2 = 1) (c : ℕ) (hc : c < 2) (U V H : ZMod p → ℂ)
    (hU : U 0 = 0) (hV : V 0 = 0) (hH : H 0 = 0) :
    ∃ β : ZMod (2 * p + 1) → ℂ,
      (∑ k : ZMod (2 * p + 1), ‖β k‖) ≤ 3 + Real.log (2 * p + 1 : ℕ) ∧
      (∑ x : ZMod p, ∑ y : ZMod p,
        if b22PrimeCarry x y = c then H (x + y) * U x * V y else 0) =
      ∑ k : ZMod (2 * p + 1), β k *
        ∑ ν : DirichletCharacter ℂ p,
          jacobiProductRow
            (primeNormalizedCharCoeff (fun x =>
              U x * ZMod.stdAddChar (k * (x.val : ZMod (2 * p + 1)))))
            (primeNormalizedCharCoeff (fun y =>
              V y * ZMod.stdAddChar (k * (y.val : ZMod (2 * p + 1))))) ν *
              ∑ z : ZMod p, H z * ν z := by
  obtain ⟨β, hβ, hEq⟩ := b22PrimeCarry_fourier_cut hp c hc
  exact ⟨β, hβ, b22PrimeCarry_convolution_eq_jacobi_of_gate c β hEq U V H hU hV hH⟩

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeNonzeroJacobiExpansion

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

abbrev B22RatioFrequency (n : ℕ) := ZMod (shortRatioModulus (edgeTwo n))

abbrev B22CarryFrequency (p : ℕ) := ZMod (2 * p + 1)

def b22RatioLeftPhase (n : ℕ) (k : B22RatioFrequency n) (a : ℕ) : ℂ :=
  ZMod.stdAddChar (k * (shortLogLabel (edgeTwo n) a : B22RatioFrequency n))

def b22RatioRightPhase (n : ℕ) (k : B22RatioFrequency n) (a : ℕ) : ℂ :=
  ZMod.stdAddChar (-(k * (shortLogLabel (edgeTwo n) a : B22RatioFrequency n)))

def b22CarryPhase {p : ℕ} (ℓ : B22CarryFrequency p) (u : ZMod p) : ℂ :=
  ZMod.stdAddChar (ℓ * (u.val : B22CarryFrequency p))

theorem b22PrimeVaughanInput_mul_phase {n p i d : ℕ} (P : ℕ → Prop)
    (z : ℕ → ℂ) (v w : ZMod p → ℂ) (u : ZMod p) :
    b22PrimeVaughanInput n p i d P z v u * w u =
      b22PrimeVaughanInput n p i d P z (fun t => v t * w t) u := by
  unfold b22PrimeVaughanInput
  dsimp only
  split_ifs
  · ring
  · exact zero_mul _

def b22PrimeInteriorLeftCoeff (p : ℕ) [Fact p.Prime] (d i : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
    DirichletCharacter ℂ p → ℂ :=
  primeNormalizedCharCoeff (b22PrimeVaughanInput (2 * p) p i d
    (b22InteriorPhysicalLower (2 * p)) (b22RatioLeftPhase (2 * p) k) (b22CarryPhase ℓ))

def b22PrimeInteriorRightCoeff (p : ℕ) [Fact p.Prime] (d j : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
    DirichletCharacter ℂ p → ℂ :=
  primeNormalizedCharCoeff (b22PrimeVaughanInput (2 * p) p j d
    (b22InteriorPhysicalLower (2 * p)) (b22RatioRightPhase (2 * p) k) (b22CarryPhase ℓ))

def b22PrimeInteriorKernelCoeff (p t : ℕ) [Fact p.Prime]
    (ν : DirichletCharacter ℂ p) : ℂ :=
  ∑ z : ZMod p, b22PrimeInteriorSheetKernel p t z * ν z

def b22PrimeInteriorJacobiBlock (p : ℕ) [Fact p.Prime] (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) : ℂ :=
  ∑ ν : DirichletCharacter ℂ p,
    jacobiProductRow (b22PrimeInteriorLeftCoeff p d i k ℓ)
      (b22PrimeInteriorRightCoeff p d j k ℓ) ν * b22PrimeInteriorKernelCoeff p (i + j + c) ν

/-- The exact coefficients and indices common to all parts of the Jacobi partition. -/
def b22PrimeJacobiBlockSum (p : ℕ) (β : B22RatioFrequency (2 * p) → ℂ)
    (γ : ℕ → B22CarryFrequency p → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → B22RatioFrequency (2 * p) → B22CarryFrequency p → ℂ) : ℂ :=
  ∑ k : B22RatioFrequency (2 * p), β k * ∑ d ∈ Icc 1 (2 * p),
    b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff (2 * p)) d *
      ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2,
        ∑ ℓ : B22CarryFrequency p, γ c ℓ * F d i j c k ℓ

/-- The original nonzero block at twice an odd prime, with both signed
Vaughan inputs and the integer arc kernel, equals the weighted Jacobi sum.
The two coefficient families still have their exact pointwise gate identities. -/
theorem b22PrimeTargetIndependentNonzero_eq_jacobi {p : ℕ} [Fact p.Prime]
    (hp : p % 2 = 1)
    (hShortMin : 2 ≤ edgeOne (2 * p)) (hShortMax : edgeTwo (2 * p) < p)
    (hMin : 2 ≤ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊)
    (hMax : ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ < p) :
    ∃ (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ),
      (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ) ∧
      (∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)) ∧
      (∀ a ∈ atoms (2 * p) .second, ∀ b ∈ atoms (2 * p) .second,
        (if ¬balancedShorts (2 * p) a b then (1 : ℂ) else 0) =
          ∑ k, β k * b22RatioLeftPhase (2 * p) k a.short * b22RatioRightPhase (2 * p) k b.short) ∧
      (∀ c ∈ range 2, ∀ u v : ZMod p,
        (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
          ∑ ℓ, γ c ℓ * b22CarryPhase ℓ u * b22CarryPhase ℓ v) ∧
      b22PrimeTargetIndependentNonzero (2 * p) =
        b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorJacobiBlock p) := by
  have hp0 := (Fact.out : p.Prime).pos
  have hn : 1 ≤ 2 * p := by omega
  obtain ⟨β, hβ, hb, hCut⟩ := b22SeparatedPhysicalCut_factor_with_gate
    (2 * p) (b22CommonDivisorCutoff (2 * p)) hn
  let γ (c : ℕ) : B22CarryFrequency p → ℂ :=
    if h : c < 2 then Classical.choose (b22PrimeCarry_fourier_cut hp c h) else fun _ => 0
  have hγ (c : ℕ) (hc : c < 2) :=
    Classical.choose_spec (b22PrimeCarry_fourier_cut hp c hc)
  have hGate (c : ℕ) (hc : c ∈ range 2) (u v : ZMod p) :
      (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
        ∑ ℓ, γ c ℓ * b22CarryPhase ℓ u * b22CarryPhase ℓ v := by
    simpa only [γ, dite_eq_left (mem_range.mp hc), b22CarryPhase] using (hγ c (mem_range.mp hc)).2 u v
  refine ⟨β, γ, hβ, ?_, hb, hGate, ?_⟩
  · intro c hc
    simpa only [γ, dite_eq_left (mem_range.mp hc)] using (hγ c (mem_range.mp hc)).1
  unfold b22PrimeTargetIndependentNonzero b22PrimeTargetIndependentNonzeroCut
  rw [hCut]
  unfold b22PrimeJacobiBlockSum
  refine sum_congr rfl fun k _ => congrArg (fun x => β k * x) ?_
  refine sum_congr rfl fun d _ =>
    congrArg (fun x => b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff (2 * p)) d * x) ?_
  rw [b22PrimeIndependentDivisibilityBlock_eq_sheets hShortMin hShortMax hMin hMax]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun c hc => ?_
  let P := b22InteriorPhysicalLower (2 * p)
  let U := b22PrimeVaughanInput (2 * p) p i d P (b22RatioLeftPhase (2 * p) k) (fun _ => 1)
  let V := b22PrimeVaughanInput (2 * p) p j d P (b22RatioRightPhase (2 * p) k) (fun _ => 1)
  let H := b22PrimeInteriorSheetKernel p (i + j + c)
  have hU : U 0 = 0 := b22PrimeVaughanInput_zero ..
  have hV : V 0 = 0 := b22PrimeVaughanInput_zero ..
  have hH : H 0 = 0 := b22PrimeInteriorSheetKernel_zero ..
  have hCarry := b22PrimeCarry_convolution_eq_jacobi_of_gate c (γ c) (hGate c hc) U V H hU hV hH
  have hL (ℓ : B22CarryFrequency p) :
      (fun x : ZMod p => U x * b22CarryPhase ℓ x) =
        b22PrimeVaughanInput (2 * p) p i d P (b22RatioLeftPhase (2 * p) k) (b22CarryPhase ℓ) := by
    funext u
    simpa only [U, one_mul] using b22PrimeVaughanInput_mul_phase (n := 2 * p) (i := i) (d := d)
      P (b22RatioLeftPhase (2 * p) k) (fun _ => 1) (b22CarryPhase ℓ) u
  have hR (ℓ : B22CarryFrequency p) :
      (fun x : ZMod p => V x * b22CarryPhase ℓ x) =
        b22PrimeVaughanInput (2 * p) p j d P (b22RatioRightPhase (2 * p) k) (b22CarryPhase ℓ) := by
    funext v
    simpa only [V, one_mul] using b22PrimeVaughanInput_mul_phase (n := 2 * p) (i := j) (d := d)
      P (b22RatioRightPhase (2 * p) k) (fun _ => 1) (b22CarryPhase ℓ) v
  change (∑ u : ZMod p, ∑ v : ZMod p,
    if b22PrimeCarry u v = c then H (u + v) * U u * V v else 0) = _
  change _ = ∑ ℓ, γ c ℓ * ∑ ν : DirichletCharacter ℂ p,
    jacobiProductRow (b22PrimeInteriorLeftCoeff p d i k ℓ)
      (b22PrimeInteriorRightCoeff p d j k ℓ) ν * ∑ z : ZMod p, H z * ν z
  rw [hCarry]
  refine sum_congr rfl fun ℓ _ => ?_
  change γ c ℓ * (∑ ν : DirichletCharacter ℂ p,
    jacobiProductRow (primeNormalizedCharCoeff (fun u => U u * b22CarryPhase ℓ u))
      (primeNormalizedCharCoeff (fun v => V v * b22CarryPhase ℓ v)) ν * ∑ z : ZMod p, H z * ν z) = _
  rw [hL, hR]
  rfl

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrincipalJacobiTerm

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem sum_primePrincipal_transform {p : ℕ} [Fact p.Prime]
    (U : ZMod p → ℂ) (hZero : U 0 = 0) :
    (∑ t : ZMod p, U t * (1 : DirichletCharacter ℂ p) t) = ∑ t : ZMod p, U t := by
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · simp [ht, hZero]
  · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ht), mul_one]

/-- The simultaneous principal pair uses the ordinary signed mass of
each input on a prime-field sheet. -/
theorem primeJacobi_bothPrincipal_eq_signed_masses {p : ℕ} [Fact p.Prime]
    (U V H : ZMod p → ℂ) (hU : U 0 = 0) (hV : V 0 = 0) (hH : H 0 = 0) :
    primeNormalizedCharCoeff U 1 * primeNormalizedCharCoeff V 1 *
      jacobiSum (1 : DirichletCharacter ℂ p) 1 * (∑ t : ZMod p, H t * (1 : DirichletCharacter ℂ p) t) =
        (((p : ℂ) - 2) / (((p - 1 : ℕ) : ℂ) ^ 2)) *
          (∑ t : ZMod p, U t) * (∑ t : ZMod p, V t) * (∑ t : ZMod p, H t) := by
  simp only [primeNormalizedCharCoeff, inv_one, sum_primePrincipal_transform U hU,
    sum_primePrincipal_transform V hV, sum_primePrincipal_transform H hH, jacobiSum_one_one, ZMod.card]
  ring

/-- An exact representation of a finite two-variable gate by products
of phases can be summed back before estimating principal terms. -/
theorem sum_principalPhaseProducts_eq_original_gate {α β κ : Type*}
    (X : Finset α) (Y : Finset β) (I : Finset κ) (A : α → ℂ) (B : β → ℂ)
    (u : κ → α → ℂ) (v : κ → β → ℂ) (b : κ → ℂ) (P : α → β → Prop)
    (hGate : ∀ x ∈ X, ∀ y ∈ Y,
      (∑ k ∈ I, b k * u k x * v k y) = if P x y then 1 else 0) :
    (∑ k ∈ I, b k * (∑ x ∈ X, A x * u k x) * (∑ y ∈ Y, B y * v k y)) =
      ∑ x ∈ X, ∑ y ∈ Y, if P x y then A x * B y else 0 := by
  have hProduct (k : κ) :
      b k * (∑ x ∈ X, A x * u k x) * (∑ y ∈ Y, B y * v k y) =
        ∑ x ∈ X, ∑ y ∈ Y, (A x * B y) * (b k * u k x * v k y) := by
    calc
      _ = ∑ x ∈ X, (b k * (A x * u k x)) * (∑ y ∈ Y, B y * v k y) := by
        rw [← sum_mul, ← mul_sum]
      _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
  simp_rw [hProduct]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum, hGate x hx y hy]
  by_cases h : P x y <;> simp [h]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22JacobiPrincipalPartition

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]

/-- The part of a product row in which both input characters are nonprincipal. -/
def jacobiNonprincipalProductRow (A B : MulChar F ℂ → ℂ) (ν : MulChar F ℂ) : ℂ :=
  ∑ χ ∈ ((univ : Finset (MulChar F ℂ)).erase 1).erase ν,
    A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)

theorem jacobiProductRow_eq_nonprincipal_add_two {ν : MulChar F ℂ} (hν : ν ≠ 1)
    (A B : MulChar F ℂ → ℂ) :
    jacobiProductRow A B ν = jacobiNonprincipalProductRow A B ν +
      A 1 * B ν * jacobiSum 1 ν + A ν * B 1 * jacobiSum ν 1 := by
  let f (χ : MulChar F ℂ) := A χ * B (ν * χ⁻¹) * jacobiSum χ (ν * χ⁻¹)
  let S := (univ : Finset (MulChar F ℂ)).erase 1
  have hMem : ν ∈ S := mem_erase.mpr ⟨hν, mem_univ _⟩
  have h1 : f 1 = A 1 * B ν * jacobiSum 1 ν := by simp [f]
  have hv : f ν = A ν * B 1 * jacobiSum ν 1 := by simp [f]
  unfold jacobiProductRow jacobiNonprincipalProductRow
  change (∑ χ : MulChar F ℂ, f χ) = (∑ χ ∈ S.erase ν, f χ) + _ + _
  rw [← sum_erase_add univ f (mem_univ 1), ← sum_erase_add S f hMem, h1, hv]
  ring

theorem jacobiProductRow_one_eq_principal_add_inverse
    (A B : MulChar F ℂ → ℂ) :
    jacobiProductRow A B 1 =
      A 1 * B 1 * jacobiSum (1 : MulChar F ℂ) 1 +
        ∑ χ ∈ (univ : Finset (MulChar F ℂ)).erase 1, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹ := by
  unfold jacobiProductRow
  simp only [one_mul]
  rw [← sum_erase_add univ (fun χ => A χ * B χ⁻¹ * jacobiSum χ χ⁻¹) (mem_univ 1)]
  simp [add_comm]

/-- The complete product expansion keeps the two-principal term, the
two one-principal terms, the nonprincipal inverse row, and the dense rows. -/
theorem sum_jacobiProductRows_partition (A B M : MulChar F ℂ → ℂ) :
    (∑ ν : MulChar F ℂ, jacobiProductRow A B ν * M ν) =
      A 1 * B 1 * jacobiSum (1 : MulChar F ℂ) 1 * M 1 +
        (∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, A 1 * B ν * jacobiSum 1 ν * M ν) +
        (∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, B 1 * A ν * jacobiSum 1 ν * M ν) +
        ((∑ χ ∈ (univ : Finset (MulChar F ℂ)).erase 1, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹) * M 1) +
        (∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, jacobiNonprincipalProductRow A B ν * M ν) := by
  let S := (univ : Finset (MulChar F ℂ)).erase 1
  have hSum : (∑ ν ∈ S, jacobiProductRow A B ν * M ν) =
      (∑ ν ∈ S, jacobiNonprincipalProductRow A B ν * M ν) +
      (∑ ν ∈ S, A 1 * B ν * jacobiSum 1 ν * M ν) +
      (∑ ν ∈ S, B 1 * A ν * jacobiSum 1 ν * M ν) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ν hν => ?_
    rw [jacobiProductRow_eq_nonprincipal_add_two (mem_erase.mp hν).1, jacobiSum_comm ν 1]
    ring
  rw [← sum_erase_add univ (fun ν => jacobiProductRow A B ν * M ν) (mem_univ 1)]
  change (∑ ν ∈ S, jacobiProductRow A B ν * M ν) + jacobiProductRow A B 1 * M 1 = _
  rw [hSum, jacobiProductRow_one_eq_principal_add_inverse]
  ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22JacobiSparseAndPrincipal

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def nonprincipalCoefficient {F : Type*} [CommMonoid F] (A : MulChar F ℂ → ℂ)
    (χ : MulChar F ℂ) : ℂ :=
  if χ = 1 then 0 else A χ

theorem jacobiNonprincipalProductRow_eq_filtered {p : ℕ} [Fact p.Prime]
    (A B : DirichletCharacter ℂ p → ℂ) (ν : DirichletCharacter ℂ p) :
    jacobiNonprincipalProductRow A B ν =
      jacobiProductRow (nonprincipalCoefficient A) (nonprincipalCoefficient B) ν := by
  unfold jacobiNonprincipalProductRow jacobiProductRow
  rw [show ((univ : Finset (DirichletCharacter ℂ p)).erase 1).erase ν =
      univ.filter (fun χ => χ ≠ 1 ∧ ν * χ⁻¹ ≠ 1) by
    ext χ
    have hEq : ν * χ⁻¹ = 1 ↔ ν = χ := mul_inv_eq_one
    simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
    tauto]
  rw [sum_filter]
  refine sum_congr rfl fun χ _ => ?_
  by_cases hχ : χ = 1 <;> by_cases hψ : ν * χ⁻¹ = 1 <;>
    simp [nonprincipalCoefficient, hχ, hψ]

/-- A sparse set of products remains sparse after excluding both principal input
characters. The estimate uses the original two full energies. -/
theorem norm_sum_jacobiNonprincipalProductRows_sq_le {p : ℕ} [Fact p.Prime]
    (A B M : DirichletCharacter ℂ p → ℂ) (S : Finset (DirichletCharacter ℂ p))
    (hS : 1 ∉ S) :
    ‖∑ ν ∈ S, jacobiNonprincipalProductRow A B ν * M ν‖ ^ 2 ≤
      (S.card : ℝ) * (p : ℝ) * (∑ χ, ‖A χ‖ ^ 2) * (∑ ψ, ‖B ψ‖ ^ 2) *
        ∑ ν ∈ S, ‖M ν‖ ^ 2 := by
  have hEnergy (W : DirichletCharacter ℂ p → ℂ) :
      (∑ χ, ‖nonprincipalCoefficient W χ‖ ^ 2) ≤ ∑ χ, ‖W χ‖ ^ 2 := by
    refine sum_le_sum fun χ _ => ?_
    by_cases h : χ = 1 <;> simp [nonprincipalCoefficient, h]
  simp_rw [jacobiNonprincipalProductRow_eq_filtered]
  refine (norm_sum_jacobiProductRows_sq_le (nonprincipalCoefficient A)
    (nonprincipalCoefficient B) M S hS).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_assoc ((S.card : ℝ) * (p : ℝ)), mul_assoc ((S.card : ℝ) * (p : ℝ))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hEnergy A) (hEnergy B) (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

/-- One principal input on either side and the nonprincipal inverse pairs. -/
def jacobiSinglePrincipalAndInverse {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]
    (A B M : MulChar F ℂ → ℂ) : ℂ :=
  (∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, A 1 * B ν * jacobiSum 1 ν * M ν) +
    (∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, B 1 * A ν * jacobiSum 1 ν * M ν) +
    ((∑ χ ∈ (univ : Finset (MulChar F ℂ)).erase 1, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹) * M 1)

theorem sum_jacobiProductRows_eq_principal_add_inverse_add_nonprincipal
    {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)] (A B M : MulChar F ℂ → ℂ) :
    (∑ ν : MulChar F ℂ, jacobiProductRow A B ν * M ν) =
      A 1 * B 1 * jacobiSum (1 : MulChar F ℂ) 1 * M 1 +
      jacobiSinglePrincipalAndInverse A B M +
      ∑ ν ∈ (univ : Finset (MulChar F ℂ)).erase 1, jacobiNonprincipalProductRow A B ν * M ν := by
  rw [sum_jacobiProductRows_partition]
  unfold jacobiSinglePrincipalAndInverse
  ring

/-- Each of the three exceptional terms has the square-root energy budget
without a Gauss-sum factor. -/
theorem norm_jacobiSinglePrincipalAndInverse_le
    {F : Type*} [Field F] [Fintype F] [Fintype (MulChar F ℂ)]
    (A B M : MulChar F ℂ → ℂ) :
    ‖jacobiSinglePrincipalAndInverse A B M‖ ≤
      3 * Real.sqrt ((∑ χ, ‖A χ‖ ^ 2) * (∑ χ, ‖B χ‖ ^ 2) * ∑ χ, ‖M χ‖ ^ 2) := by
  let S := (univ : Finset (MulChar F ℂ)).erase 1
  let E (W : MulChar F ℂ → ℂ) := ∑ χ, ‖W χ‖ ^ 2
  let R := E A * E B * E M
  have hNot : 1 ∉ S := by simp [S]
  have hE (W : MulChar F ℂ → ℂ) : 0 ≤ E W := sum_nonneg fun _ _ => sq_nonneg _
  have hOne (W : MulChar F ℂ → ℂ) : ‖W 1‖ ^ 2 ≤ E W :=
    single_le_sum (fun χ _ => sq_nonneg ‖W χ‖) (mem_univ (1 : MulChar F ℂ))
  have hErased (W : MulChar F ℂ → ℂ) : (∑ χ ∈ S, ‖W χ‖ ^ 2) ≤ E W :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun χ _ _ => sq_nonneg ‖W χ‖)
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (hE A) (hE B)) (hE M)
  have hSqToRoot {x : ℝ} (hx : 0 ≤ x) (hSq : x ^ 2 ≤ R) : x ≤ Real.sqrt R := by
    simpa only [Real.sqrt_sq hx] using Real.sqrt_le_sqrt hSq
  let L := ∑ ν ∈ S, A 1 * B ν * jacobiSum 1 ν * M ν
  let Q := ∑ ν ∈ S, B 1 * A ν * jacobiSum 1 ν * M ν
  let V := ∑ χ ∈ S, A χ * B χ⁻¹ * jacobiSum χ χ⁻¹
  have hL : ‖L‖ ≤ Real.sqrt R := by
    apply hSqToRoot (norm_nonneg _)
    refine (norm_sum_jacobiOneRow_sq_le (A 1) B M S hNot).trans ?_
    exact mul_le_mul
      (mul_le_mul (hOne A) (hErased B) (sum_nonneg fun _ _ => sq_nonneg _) (hE A))
      (hErased M) (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (hE A) (hE B))
  have hQ : ‖Q‖ ≤ Real.sqrt R := by
    apply hSqToRoot (norm_nonneg _)
    refine (norm_sum_jacobiOneRow_sq_le (B 1) A M S hNot).trans ?_
    change _ ≤ E A * E B * E M
    rw [mul_comm (E A) (E B)]
    exact mul_le_mul
      (mul_le_mul (hOne B) (hErased A) (sum_nonneg fun _ _ => sq_nonneg _) (hE B))
      (hErased M) (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (hE B) (hE A))
  have hV : ‖V * M 1‖ ≤ Real.sqrt R := by
    apply hSqToRoot (norm_nonneg _)
    rw [norm_mul, mul_pow]
    exact mul_le_mul (norm_sum_jacobiInverseRow_sq_le A B S hNot)
      (hOne M) (sq_nonneg _) (mul_nonneg (hE A) (hE B))
  change ‖L + Q + V * M 1‖ ≤ 3 * Real.sqrt R
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeJacobiEnergyBounds

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22VaughanEnergyBudget (n d : ℕ) : ℝ :=
  ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * logBudget n ^ 257

def b22PrimeInteriorKernelBudget (n : ℕ) : ℝ :=
  2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ)

private theorem b22VaughanEnergyBudget_nonneg (n d : ℕ) : 0 ≤ b22VaughanEnergyBudget n d := by
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  unfold b22VaughanEnergyBudget
  positivity

theorem b22PrimeInteriorKernelBudget_nonneg (n : ℕ) : 0 ≤ b22PrimeInteriorKernelBudget n := by
  unfold b22PrimeInteriorKernelBudget b22NormalizedArcWidth
  positivity

private theorem norm_primeJacobi_phase_eq_one {M : ℕ} [NeZero M] (x : ZMod M) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

private theorem b22PrimeVaughanCoeff_energy_le {n p i d : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hd : 0 < d)
    (P : ℕ → Prop) (z : ℕ → ℂ) (v : ZMod p → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ 1) :
    (∑ χ : DirichletCharacter ℂ p, ‖primeNormalizedCharCoeff (b22PrimeVaughanInput n p i d P z v) χ‖ ^ 2) ≤
      b22VaughanEnergyBudget n d / ((p - 1 : ℕ) : ℝ) := by
  rw [primeNormalizedCharCoeff_energy _ (b22PrimeVaughanInput_zero n p i d P z v)]
  exact div_le_div_of_nonneg_right (b22PrimeVaughanInput_energy_le (i := i) hn hd P z v hz hv) (by positivity)

private theorem b22PrimeInterior_coeffEnergies_le {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : 0 < d)
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) (i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
    (∑ χ, ‖b22PrimeInteriorLeftCoeff p d i k ℓ χ‖ ^ 2) ≤
        b22VaughanEnergyBudget (2 * p) d / ((p - 1 : ℕ) : ℝ) ∧
    (∑ χ, ‖b22PrimeInteriorRightCoeff p d j k ℓ χ‖ ^ 2) ≤
        b22VaughanEnergyBudget (2 * p) d / ((p - 1 : ℕ) : ℝ) ∧
    (∑ ν, ‖b22PrimeInteriorKernelCoeff p (i + j + c) ν‖ ^ 2) ≤
        ((p - 1 : ℕ) : ℝ) * b22PrimeInteriorKernelBudget (2 * p) := by
  have hp := (Fact.out : p.Prime).two_le
  have hn : 1 ≤ 2 * p := by omega
  have hv (u : ZMod p) : ‖b22CarryPhase ℓ u‖ ≤ 1 := by
    unfold b22CarryPhase
    rw [norm_primeJacobi_phase_eq_one]
  refine ⟨?_, ?_, ?_⟩
  · exact b22PrimeVaughanCoeff_energy_le hn hd _ _ _ (fun a => by
      unfold b22RatioLeftPhase
      rw [norm_primeJacobi_phase_eq_one]) hv
  · exact b22PrimeVaughanCoeff_energy_le hn hd _ _ _ (fun a => by
      unfold b22RatioRightPhase
      rw [norm_primeJacobi_phase_eq_one]) hv
  · unfold b22PrimeInteriorKernelCoeff
    rw [primeCharTransform_energy _ (b22PrimeInteriorSheetKernel_zero p (i + j + c))]
    exact mul_le_mul_of_nonneg_left (norm_b22PrimeSheetKernel_sq_le hn hArc _ _) (by positivity)

/-- The mixed principal and inverse rows in the exact twice-prime block
are controlled by the original Vaughan and nonzero-kernel energies. -/
theorem norm_b22PrimeJacobiSinglePrincipalAndInverse_le {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0 < d) (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) (i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
    ‖jacobiSinglePrincipalAndInverse (b22PrimeInteriorLeftCoeff p d i k ℓ)
      (b22PrimeInteriorRightCoeff p d j k ℓ) (b22PrimeInteriorKernelCoeff p (i + j + c))‖ ≤
      3 * (b22VaughanEnergyBudget (2 * p) d *
        Real.sqrt (b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ))) := by
  let W := b22VaughanEnergyBudget (2 * p) d
  let E := b22PrimeInteriorKernelBudget (2 * p)
  let Q := ((p - 1 : ℕ) : ℝ)
  have hp := (Fact.out : p.Prime).two_le
  have hQ : 0 < Q := by dsimp only [Q]; exact_mod_cast (show 0 < p - 1 by omega)
  have hW : 0 ≤ W := b22VaughanEnergyBudget_nonneg ..
  obtain ⟨hA, hB, hM⟩ := b22PrimeInterior_coeffEnergies_le hd hArc i j c k ℓ
  have hEnergy := mul_le_mul
    (mul_le_mul hA hB (sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg hW hQ.le)) hM
    (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (div_nonneg hW hQ.le) (div_nonneg hW hQ.le))
  refine (norm_jacobiSinglePrincipalAndInverse_le _ _ _).trans ?_
  calc
    _ ≤ 3 * Real.sqrt (W / Q * (W / Q) * (Q * E)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) (by norm_num)
    _ = _ := by
      rw [show W / Q * (W / Q) * (Q * E) = W ^ 2 * (E / Q) by field_simp [hQ.ne'],
        Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW]

/-- The same original energies control any selected set of nonprincipal
products after removing a principal input on either side. -/
theorem norm_b22PrimeJacobiNonprincipalProducts_le {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0 < d) (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) (i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p)
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖∑ ν ∈ S, jacobiNonprincipalProductRow (b22PrimeInteriorLeftCoeff p d i k ℓ)
        (b22PrimeInteriorRightCoeff p d j k ℓ) ν * b22PrimeInteriorKernelCoeff p (i + j + c) ν‖ ≤
      b22VaughanEnergyBudget (2 * p) d * Real.sqrt
        ((S.card : ℝ) * (p : ℝ) * b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ)) := by
  let A := b22PrimeInteriorLeftCoeff p d i k ℓ
  let B := b22PrimeInteriorRightCoeff p d j k ℓ
  let M := b22PrimeInteriorKernelCoeff p (i + j + c)
  let W := b22VaughanEnergyBudget (2 * p) d
  let E := b22PrimeInteriorKernelBudget (2 * p)
  let Q := ((p - 1 : ℕ) : ℝ)
  let R := (S.card : ℝ) * (p : ℝ)
  have hp := (Fact.out : p.Prime).two_le
  have hQ : 0 < Q := by dsimp only [Q]; exact_mod_cast (show 0 < p - 1 by omega)
  have hW : 0 ≤ W := b22VaughanEnergyBudget_nonneg ..
  obtain ⟨hA, hB, hM⟩ := b22PrimeInterior_coeffEnergies_le hd hArc i j c k ℓ
  have hM' : (∑ ν ∈ S, ‖M ν‖ ^ 2) ≤ Q * E :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun ν _ _ => sq_nonneg ‖M ν‖)).trans hM
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hWQ := div_nonneg hW hQ.le
  have h :=
    (norm_sum_jacobiNonprincipalProductRows_sq_le A B M S hS).trans
      (mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hA hR) hB (sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg hR hWQ)) hM' (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (mul_nonneg hR hWQ) hWQ))
  refine (show ‖∑ ν ∈ S, jacobiNonprincipalProductRow A B ν * M ν‖ ≤
    Real.sqrt (R * (W / Q) * (W / Q) * (Q * E)) from
    by simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h).trans ?_
  rw [show R * (W / Q) * (W / Q) * (Q * E) = W ^ 2 * (R * E / Q) by field_simp [hQ.ne'],
    Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW]

theorem sum_norm_b22SmallDivisor_mul_energyBudget_le (n Z : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ Icc 1 n, ‖b22SmallCommonDivisorCoefficient Z d‖ * b22VaughanEnergyBudget n d) ≤
      2 * (n : ℝ) * logBudget n ^ 769 := by
  let L := logBudget n
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hMoment : (∑ d ∈ Icc 1 n, (natDivisorCount d : ℝ) ^ 9 / d) ≤ L ^ 512 := by
    have hLog : 1 + Real.log (n : ℝ) ≤ L := by
      unfold L logBudget
      have h := Real.log_le_log (x := (n : ℝ)) (y := (n : ℝ) + 2)
        (by exact_mod_cast (show 0 < n by omega)) (by linarith)
      linarith only [h]
    have hPos : 0 ≤ 1 + Real.log (n : ℝ) := by
      exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hn))
    exact (weightedDivisorMoment_le n 9).trans (pow_le_pow_left₀ hPos hLog (2 ^ 9))
  calc
    _ ≤ ∑ d ∈ Icc 1 n, (2 * (n : ℝ) * L ^ 257) * ((natDivisorCount d : ℝ) ^ 9 / d) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hT : (1 : ℝ) ≤ d.divisors.card := by
        exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd0.ne'⟩⟩
      calc
        _ ≤ (2 * (d.divisors.card : ℝ)) * b22VaughanEnergyBudget n d :=
          mul_le_mul_of_nonneg_right ((norm_b22SmallCommonDivisorCoefficient_le Z d).trans
            (by linarith)) (b22VaughanEnergyBudget_nonneg n d)
        _ = _ := by unfold b22VaughanEnergyBudget natDivisorCount; dsimp only [L]; ring
    _ ≤ (2 * (n : ℝ) * L ^ 257) * L ^ 512 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hMoment (by positivity)
    _ = _ := by dsimp only [L]; ring

alias b22PrimeInterior_coeffEnergies := b22PrimeInterior_coeffEnergies_le

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeJacobiBoundAggregation

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- A uniform bound for each block can be summed over the original divisor
coefficients and both finite Fourier expansions. -/
theorem norm_b22PrimeJacobiBlockSum_le {p : ℕ} (hp : 0 < p)
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → B22RatioFrequency (2 * p) → B22CarryFrequency p → ℂ) {B C K : ℝ}
    (hβ : (∑ k, ‖β k‖) ≤ B) (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ C)
    (hK : 0 ≤ K) (hF : ∀ d ∈ Icc 1 (2 * p), ∀ i j c k ℓ, ‖F d i j c k ℓ‖ ≤
      K * b22VaughanEnergyBudget (2 * p) d) :
    ‖b22PrimeJacobiBlockSum p β γ F‖ ≤ 16 * B * C * K * (2 * p : ℕ) * logBudget (2 * p) ^ 769 := by
  let n := 2 * p
  let Z := b22CommonDivisorCutoff n
  let W := b22VaughanEnergyBudget n
  let a (d : ℕ) := b22SmallCommonDivisorCoefficient Z d
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hC : 0 ≤ C := (sum_nonneg fun _ _ => norm_nonneg _).trans (hγ 0 (by simp))
  have hW (d : ℕ) : 0 ≤ W d := by dsimp [W, b22VaughanEnergyBudget]; positivity
  have hPhase (d : ℕ) (hd : d ∈ Icc 1 n) (i j c : ℕ) (hc : c ∈ range 2) (k : B22RatioFrequency n) :
      ‖∑ ℓ, γ c ℓ * F d i j c k ℓ‖ ≤ C * (K * W d) := by
    calc
      _ ≤ ∑ ℓ, ‖γ c ℓ * F d i j c k ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ, ‖γ c ℓ‖ * (K * W d) := by
        exact sum_le_sum fun ℓ _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hF d hd i j c k ℓ) (norm_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hγ c hc) (mul_nonneg hK (hW d))
  have hSheets (d : ℕ) (hd : d ∈ Icc 1 n) (k : B22RatioFrequency n) :
      ‖∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2, ∑ ℓ, γ c ℓ * F d i j c k ℓ‖ ≤
        (8 * C * K) * W d := by
    calc
      _ ≤ ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2, C * (K * W d) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun c hc => hPhase d hd i j c hc k)
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  let R := (8 * C * K) * (2 * (n : ℝ) * logBudget n ^ 769)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hDiv (k : B22RatioFrequency n) :
      ‖∑ d ∈ Icc 1 n, a d *
        ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2, ∑ ℓ, γ c ℓ * F d i j c k ℓ‖ ≤ R := by
    calc
      _ ≤ ∑ d ∈ Icc 1 n, (8 * C * K) * (‖a d‖ * W d) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
        rw [norm_mul]
        calc
          _ ≤ ‖a d‖ * ((8 * C * K) * W d) := mul_le_mul_of_nonneg_left (hSheets d hd k) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_norm_b22SmallDivisor_mul_energyBudget_le n Z hn) (by positivity)
  unfold b22PrimeJacobiBlockSum
  calc
    _ ≤ ∑ k, ‖β k‖ * R := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hDiv k) (norm_nonneg _)
    _ ≤ B * R := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hβ hR
    _ = _ := by dsimp only [R, n]; ring

def b22PrimeInteriorSinglePrincipalAndInverseBlock (p : ℕ) [Fact p.Prime] (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) : ℂ :=
  jacobiSinglePrincipalAndInverse (b22PrimeInteriorLeftCoeff p d i k ℓ)
    (b22PrimeInteriorRightCoeff p d j k ℓ) (b22PrimeInteriorKernelCoeff p (i + j + c))

def b22PrimeInteriorNonprincipalProductsBlock (p : ℕ) [Fact p.Prime]
    (S : Finset (DirichletCharacter ℂ p)) (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) : ℂ :=
  ∑ ν ∈ S, jacobiNonprincipalProductRow (b22PrimeInteriorLeftCoeff p d i k ℓ)
    (b22PrimeInteriorRightCoeff p d j k ℓ) ν * b22PrimeInteriorKernelCoeff p (i + j + c) ν

private theorem b22CarryCost_le_logBudget (p : ℕ) : 3 + Real.log (2 * p + 1 : ℕ) ≤ 3 * logBudget (2 * p) := by
  have h := Real.log_le_log (x := ((2 * p + 1 : ℕ) : ℝ)) (y := ((2 * p : ℕ) : ℝ) + 2)
    (by positivity) (by push_cast; linarith)
  have hL := one_le_logBudget (2 * p)
  unfold logBudget at hL ⊢
  linarith

theorem norm_b22PrimeJacobiBlockSum_singlePrincipalAndInverse_le {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hβ : (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ))
    (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ))
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) :
    ‖b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorSinglePrincipalAndInverseBlock p)‖ ≤
      5904 * (2 * p : ℕ) * logBudget (2 * p) ^ 771 *
        Real.sqrt (b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ)) := by
  let X := Real.sqrt (b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ))
  have hp := (Fact.out : p.Prime).pos
  have hn : 1 ≤ 2 * p := by omega
  have hK : 0 ≤ 3 * X := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hF (d : ℕ) (hd : d ∈ Icc 1 (2 * p)) (i j c : ℕ)
      (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
      ‖b22PrimeInteriorSinglePrincipalAndInverseBlock p d i j c k ℓ‖ ≤
        (3 * X) * b22VaughanEnergyBudget (2 * p) d := by
    refine (norm_b22PrimeJacobiSinglePrincipalAndInverse_le (mem_Icc.mp hd).1 hArc i j c k ℓ).trans_eq ?_
    change 3 * (b22VaughanEnergyBudget (2 * p) d * X) = _
    ring
  calc
    _ ≤ 16 * (41 * logBudget (2 * p)) * (3 * logBudget (2 * p)) * (3 * X) *
        (2 * p : ℕ) * logBudget (2 * p) ^ 769 :=
      norm_b22PrimeJacobiBlockSum_le hp β γ _ (hβ.trans (b22RatioCost_le_logBudget hn))
        (fun c hc => (hγ c hc).trans (b22CarryCost_le_logBudget p)) hK hF
    _ = _ := by change _ = 5904 * (2 * p : ℕ) * logBudget (2 * p) ^ 771 * X; ring

theorem norm_b22PrimeJacobiBlockSum_nonprincipalProducts_le {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hβ : (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ))
    (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ))
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p S)‖ ≤
      1968 * (2 * p : ℕ) * logBudget (2 * p) ^ 771 *
        Real.sqrt ((S.card : ℝ) * (p : ℝ) * b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ)) := by
  let X := Real.sqrt ((S.card : ℝ) * (p : ℝ) * b22PrimeInteriorKernelBudget (2 * p) / ((p - 1 : ℕ) : ℝ))
  have hp := (Fact.out : p.Prime).pos
  have hn : 1 ≤ 2 * p := by omega
  have hF (d : ℕ) (hd : d ∈ Icc 1 (2 * p)) (i j c : ℕ)
      (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
      ‖b22PrimeInteriorNonprincipalProductsBlock p S d i j c k ℓ‖ ≤
        X * b22VaughanEnergyBudget (2 * p) d := by
    simpa only [b22PrimeInteriorNonprincipalProductsBlock, X, mul_comm X] using
      norm_b22PrimeJacobiNonprincipalProducts_le (mem_Icc.mp hd).1 hArc i j c k ℓ S hS
  calc
    _ ≤ 16 * (41 * logBudget (2 * p)) * (3 * logBudget (2 * p)) * X *
        (2 * p : ℕ) * logBudget (2 * p) ^ 769 :=
      norm_b22PrimeJacobiBlockSum_le hp β γ _ (hβ.trans (b22RatioCost_le_logBudget hn))
        (fun c hc => (hγ c hc).trans (b22CarryCost_le_logBudget p)) (Real.sqrt_nonneg _) hF
    _ = _ := by change _ = 1968 * (2 * p : ℕ) * logBudget (2 * p) ^ 771 * X; ring

alias b22CarryFourierCost_le_logBudget := b22CarryCost_le_logBudget

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeJacobiBlockPartition

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22PrimeInteriorBothPrincipalBlock (p : ℕ) [Fact p.Prime] (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) : ℂ :=
  b22PrimeInteriorLeftCoeff p d i k ℓ 1 * b22PrimeInteriorRightCoeff p d j k ℓ 1 *
    jacobiSum (1 : DirichletCharacter ℂ p) 1 * b22PrimeInteriorKernelCoeff p (i + j + c) 1

theorem b22PrimeInteriorJacobiBlock_partition (p : ℕ) [Fact p.Prime] (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p)
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    b22PrimeInteriorJacobiBlock p d i j c k ℓ =
      b22PrimeInteriorBothPrincipalBlock p d i j c k ℓ +
      b22PrimeInteriorSinglePrincipalAndInverseBlock p d i j c k ℓ +
      b22PrimeInteriorNonprincipalProductsBlock p S d i j c k ℓ +
      b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S) d i j c k ℓ := by
  let A := b22PrimeInteriorLeftCoeff p d i k ℓ
  let B := b22PrimeInteriorRightCoeff p d j k ℓ
  let M := b22PrimeInteriorKernelCoeff p (i + j + c)
  let T := (univ : Finset (DirichletCharacter ℂ p)).erase 1
  let f (ν : DirichletCharacter ℂ p) := jacobiNonprincipalProductRow A B ν * M ν
  have hSub : S ⊆ T := fun ν hν =>
    mem_erase.mpr ⟨fun h => hS (h ▸ hν), mem_univ _⟩
  have hSum : (∑ ν ∈ T, f ν) = (∑ ν ∈ S, f ν) + ∑ ν ∈ T \ S, f ν := by
    rw [← sum_sdiff (f := f) hSub, add_comm]
  calc
    _ = A 1 * B 1 * jacobiSum (1 : DirichletCharacter ℂ p) 1 * M 1 +
        jacobiSinglePrincipalAndInverse A B M + ∑ ν ∈ T, f ν := by
      have hErase : @Finset.erase (MulChar (ZMod p) ℂ)
          (fun a b => FunLike.toDecidableEq a b) univ 1 = T := by
        ext ν
        simp only [T, mem_erase, mem_univ, and_true]
      simpa only [f, hErase, b22PrimeInteriorJacobiBlock, A, B, M] using
        sum_jacobiProductRows_eq_principal_add_inverse_add_nonprincipal (F := ZMod p) A B M
    _ = _ := by rw [hSum, ← add_assoc]; rfl

theorem b22PrimeJacobiBlockSum_add (p : ℕ) (β : B22RatioFrequency (2 * p) → ℂ)
    (γ : ℕ → B22CarryFrequency p → ℂ)
    (F G : ℕ → ℕ → ℕ → ℕ → B22RatioFrequency (2 * p) → B22CarryFrequency p → ℂ) :
    b22PrimeJacobiBlockSum p β γ (fun d i j c k ℓ => F d i j c k ℓ + G d i j c k ℓ) =
      b22PrimeJacobiBlockSum p β γ F + b22PrimeJacobiBlockSum p β γ G := by
  simp only [b22PrimeJacobiBlockSum, mul_add, sum_add_distrib]

/-- The three estimated families and the remaining product classes use the
same coefficients as the original Jacobi expansion. -/
theorem b22PrimeJacobiBlockSum_partition (p : ℕ) [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorJacobiBlock p) =
      b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorBothPrincipalBlock p) +
      b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorSinglePrincipalAndInverseBlock p) +
      b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p S) +
      b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S)) := by
  simp only [← b22PrimeJacobiBlockSum_add]
  have hF : b22PrimeInteriorJacobiBlock p = fun d i j c k ℓ =>
      b22PrimeInteriorBothPrincipalBlock p d i j c k ℓ +
      b22PrimeInteriorSinglePrincipalAndInverseBlock p d i j c k ℓ +
      b22PrimeInteriorNonprincipalProductsBlock p S d i j c k ℓ +
      b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S) d i j c k ℓ := by
    funext d i j c k ℓ
    exact b22PrimeInteriorJacobiBlock_partition p d i j c k ℓ S hS
  rw [hF]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimePrincipalGateMass

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The original signed weight of an atom with the one-sided sheet and
divisibility conditions. -/
def b22PrimeAtomSheetWeight (p d i : ℕ) (a : Atom) : ℂ :=
  if (i * p < a.physical ∧ a.physical < (i + 1) * p) ∧
      d ∣ a.physical ∧ b22InteriorPhysicalLower (2 * p) a.physical then
    (a.weight (b22GoodVaughanRest (2 * p) a.short) : ℂ)
  else 0

def b22PrimePrincipalGateMass (p d i j c : ℕ) : ℂ :=
  ∑ a ∈ atoms (2 * p) .second, ∑ b ∈ atoms (2 * p) .second,
    if ¬balancedShorts (2 * p) a b ∧ b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c then
      b22PrimeAtomSheetWeight p d i a * b22PrimeAtomSheetWeight p d j b
    else 0

theorem sum_b22PrimeVaughanInput_eq_atomSheetWeights {p : ℕ} [Fact p.Prime] (i d : ℕ)
    (z : ℕ → ℂ) (v : ZMod p → ℂ) :
    (∑ u : ZMod p, b22PrimeVaughanInput (2 * p) p i d (b22InteriorPhysicalLower (2 * p)) z v u) =
      ∑ a ∈ atoms (2 * p) .second, b22PrimeAtomSheetWeight p d i a * z a.short * v (a.physical : ZMod p) := by
  rw [sum_b22PrimeVaughanInput_eq_atoms]
  exact sum_congr rfl fun a _ => by
    unfold b22PrimeAtomSheetWeight
    split_ifs <;> simp

def b22PrimePrincipalKernelFactor (p t : ℕ) [NeZero p] : ℂ :=
  (((p : ℂ) - 2) / (((p - 1 : ℕ) : ℂ) ^ 2)) * ∑ z : ZMod p, b22PrimeInteriorSheetKernel p t z

theorem b22PrimeInteriorBothPrincipalBlock_eq_atomSheetWeights {p : ℕ} [Fact p.Prime] (d i j c : ℕ)
    (k : B22RatioFrequency (2 * p)) (ℓ : B22CarryFrequency p) :
    b22PrimeInteriorBothPrincipalBlock p d i j c k ℓ =
      b22PrimePrincipalKernelFactor p (i + j + c) *
        (∑ a ∈ atoms (2 * p) .second, b22PrimeAtomSheetWeight p d i a * b22RatioLeftPhase (2 * p) k a.short *
          b22CarryPhase ℓ (a.physical : ZMod p)) *
        (∑ b ∈ atoms (2 * p) .second, b22PrimeAtomSheetWeight p d j b * b22RatioRightPhase (2 * p) k b.short *
          b22CarryPhase ℓ (b.physical : ZMod p)) := by
  unfold b22PrimeInteriorBothPrincipalBlock b22PrimeInteriorLeftCoeff b22PrimeInteriorRightCoeff
    b22PrimeInteriorKernelCoeff
  rw [primeJacobi_bothPrincipal_eq_signed_masses _ _ _ (b22PrimeVaughanInput_zero ..)
    (b22PrimeVaughanInput_zero ..) (b22PrimeInteriorSheetKernel_zero ..),
    sum_b22PrimeVaughanInput_eq_atomSheetWeights, sum_b22PrimeVaughanInput_eq_atomSheetWeights]
  unfold b22PrimePrincipalKernelFactor
  ring

/-- Returning both Fourier gates before taking absolute values leaves the
signed atomic mass with the true short comparison and carry. -/
theorem sum_b22BothPrincipalPhases_eq_gateMass {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : B22CarryFrequency p → ℂ) (d i j c : ℕ)
    (hShort : ∀ a ∈ atoms (2 * p) .second, ∀ b ∈ atoms (2 * p) .second,
      (if ¬balancedShorts (2 * p) a b then (1 : ℂ) else 0) =
        ∑ k, β k * b22RatioLeftPhase (2 * p) k a.short * b22RatioRightPhase (2 * p) k b.short)
    (hCarry : ∀ u v : ZMod p,
      (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
        ∑ ℓ, γ ℓ * b22CarryPhase ℓ u * b22CarryPhase ℓ v) :
    (∑ k, ∑ ℓ, β k * γ ℓ * b22PrimeInteriorBothPrincipalBlock p d i j c k ℓ) =
      b22PrimePrincipalKernelFactor p (i + j + c) * b22PrimePrincipalGateMass p d i j c := by
  let T := atoms (2 * p) .second
  let A := b22PrimeAtomSheetWeight p d i
  let B := b22PrimeAtomSheetWeight p d j
  let L (k : B22RatioFrequency (2 * p)) (a : Atom) := b22RatioLeftPhase (2 * p) k a.short
  let R (k : B22RatioFrequency (2 * p)) (b : Atom) := b22RatioRightPhase (2 * p) k b.short
  let C (ℓ : B22CarryFrequency p) (a : Atom) := b22CarryPhase ℓ (a.physical : ZMod p)
  let P (a b : Atom) := b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c
  let D := b22PrimePrincipalKernelFactor p (i + j + c)
  have hCarryMass (k : B22RatioFrequency (2 * p)) :
      (∑ ℓ, γ ℓ * (∑ a ∈ T, A a * L k a * C ℓ a) * (∑ b ∈ T, B b * R k b * C ℓ b)) =
        ∑ a ∈ T, ∑ b ∈ T, if P a b then (A a * L k a) * (B b * R k b) else 0 := by
    refine (sum_principalPhaseProducts_eq_original_gate T T univ (fun a => A a * L k a) (fun b => B b * R k b)
      C C γ P (by
        intro a _ b _
        by_cases h : P a b
        · rw [ite_eq_left h]
          have hc : b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c := h
          simpa only [C, ite_eq_left hc] using (hCarry (a.physical : ZMod p) (b.physical : ZMod p)).symm
        · rw [ite_eq_right h]
          have hc : b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) ≠ c := h
          simpa only [C, ite_eq_right hc] using (hCarry (a.physical : ZMod p) (b.physical : ZMod p)).symm)).trans ?_
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases h : P a b
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  calc
    _ = D * ∑ k, β k * (∑ ℓ, γ ℓ * (∑ a ∈ T, A a * L k a * C ℓ a) *
        (∑ b ∈ T, B b * R k b * C ℓ b)) := by
      rw [Finset.mul_sum (s := (univ : Finset (B22RatioFrequency (2 * p))))]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum (s := (univ : Finset (B22CarryFrequency p))),
        Finset.mul_sum (s := (univ : Finset (B22CarryFrequency p)))]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [b22PrimeInteriorBothPrincipalBlock_eq_atomSheetWeights]
      change β k * γ ℓ * (D * (∑ a ∈ T, A a * L k a * C ℓ a) * (∑ b ∈ T, B b * R k b * C ℓ b)) = _
      ring
    _ = _ := by
      apply congrArg (fun x => D * x)
      simp_rw [hCarryMass]
      simp only [Finset.mul_sum (s := T)]
      rw [sum_comm (s := (univ : Finset (B22RatioFrequency (2 * p)))) (t := T)]
      refine sum_congr rfl fun a ha => ?_
      rw [sum_comm (s := (univ : Finset (B22RatioFrequency (2 * p)))) (t := T)]
      refine sum_congr rfl fun b hb => ?_
      by_cases hP : P a b
      · calc
          _ = (A a * B b) * ∑ k, β k * L k a * R k b := by
            rw [mul_sum]
            refine sum_congr rfl fun k _ => ?_
            rw [ite_eq_left hP]
            ring
          _ = _ := by
            rw [← hShort a ha b hb]
            change (A a * B b) * (if ¬balancedShorts (2 * p) a b then 1 else 0) =
              if ¬balancedShorts (2 * p) a b ∧ P a b then A a * B b else 0
            by_cases h : balancedShorts (2 * p) a b <;> simp [h, hP]
      · change (∑ k, β k * (if P a b then _ else 0)) =
          if ¬balancedShorts (2 * p) a b ∧ P a b then A a * B b else 0
        simp [hP]

theorem b22PrimeJacobiBlockSum_bothPrincipal_eq_gateMass {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hShort : ∀ a ∈ atoms (2 * p) .second, ∀ b ∈ atoms (2 * p) .second,
      (if ¬balancedShorts (2 * p) a b then (1 : ℂ) else 0) =
        ∑ k, β k * b22RatioLeftPhase (2 * p) k a.short * b22RatioRightPhase (2 * p) k b.short)
    (hCarry : ∀ c ∈ range 2, ∀ u v : ZMod p,
      (if b22PrimeCarry u v = c then (1 : ℂ) else 0) =
        ∑ ℓ, γ c ℓ * b22CarryPhase ℓ u * b22CarryPhase ℓ v) :
    b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorBothPrincipalBlock p) =
      ∑ d ∈ Icc 1 (2 * p), b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff (2 * p)) d *
        ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2,
          b22PrimePrincipalKernelFactor p (i + j + c) * b22PrimePrincipalGateMass p d i j c := by
  let F := b22PrimeInteriorBothPrincipalBlock p
  let D := Icc 1 (2 * p)
  let I := range 2
  let U : Finset (B22RatioFrequency (2 * p)) := univ
  let a (d : ℕ) := b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff (2 * p)) d
  calc
    _ = ∑ k ∈ U, ∑ d ∈ D, ∑ i ∈ I, ∑ j ∈ I, ∑ c ∈ I, ∑ ℓ, β k * (a d * (γ c ℓ * F d i j c k ℓ)) := by
      simp only [b22PrimeJacobiBlockSum, U, D, I, F, a, mul_sum]
    _ = ∑ d ∈ D, ∑ i ∈ I, ∑ j ∈ I, ∑ c ∈ I, ∑ k ∈ U, ∑ ℓ, β k * (a d * (γ c ℓ * F d i j c k ℓ)) := by
      rw [sum_comm (s := U) (t := D)]
      simp_rw [sum_comm (s := U) (t := I)]
    _ = _ := by
      simp only [mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun c hc => ?_
      rw [← sum_b22BothPrincipalPhases_eq_gateMass β (γ c) d i j c hShort (hCarry c hc)]
      simp only [mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun ℓ _ => ?_
      ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanMoebiusRows

open Finset
open scoped ArithmeticFunction.Moebius

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The original signed Vaughan coefficient on one physical interval and
one divisibility row, for a fixed short factor. -/
def b22VaughanPhysicalIntervalSum (n a d lo hi : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ (Icc 1 (hi / a)).filter (fun k => lo < a * k ∧ d ∣ a * k),
    b22VaughanRest n a k

theorem dvd_mul_iff_div_nat_gcd_dvd {d t s : ℕ} (hd : 0 < d) :
    d ∣ t * s ↔ d / d.gcd t ∣ s := by
  let g := d.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hd
  have hde : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d t)
  have hRed : d ∣ g * s ↔ d ∣ t * s := dvd_gcd_mul_iff_dvd_mul
  change d ∣ t * s ↔ d / g ∣ s
  rw [← hRed]
  constructor
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [hde]
  · intro h
    have h' := Nat.mul_dvd_mul_left g h
    rwa [hde] at h'

/-- Each genuine signed inner factor is on a natural interval and on
multiples of the modulus left after cancelling the fixed factors. -/
theorem b22VaughanPhysicalIntervalSum_eq_mu_intervals (n a d lo hi : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    b22VaughanPhysicalIntervalSum n a d lo hi =
      ∑ r ∈ Icc 1 (hi / a), b22VaughanLambdaFactor (b22SecondaryCutoff n a) r *
        ∑ h ∈ Icc 1 (hi / a / r),
          ∑ s ∈ (Ioc (max (b22SecondaryCutoff n a) (lo / (a * r * h)))
                      (hi / (a * r * h))).filter
                  (fun s => d / d.gcd (a * r * h) ∣ s),
            mu s := by
  classical
  let V := b22SecondaryCutoff n a
  let B := b22VaughanLambdaFactor V
  let G := b22VaughanMuFactor V
  let M := hi / a
  let gate (k : ℕ) := lo < a * k ∧ d ∣ a * k
  let f (r u : ℕ) := if gate (r * u) then B r * G u else 0
  have hExpand (k : ℕ) :
      (if gate k then b22VaughanRest n a k else 0) =
        ∑ r ∈ k.divisors, f r (k / r) := by
    have hRest : b22VaughanRest n a k = ∑ r ∈ k.divisors, B r * G (k / r) := by
      unfold b22VaughanRest
      rw [vaughanRest_eq_twoFactors, mul_comm, ArithmeticFunction.mul_apply]
      exact Nat.sum_divisorsAntidiagonal (fun r u => B r * G u)
    by_cases hk : gate k
    · rw [ite_eq_left hk, hRest]
      refine sum_congr rfl fun r hr => ?_
      dsimp only [f]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1, ite_eq_left hk]
    · rw [ite_eq_right hk]
      symm
      refine sum_eq_zero fun r hr => ?_
      dsimp only [f]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hr).1, ite_eq_right hk]
  have hRows (r : ℕ) (hr : r ∈ Icc 1 M) :
      (∑ u ∈ Icc 1 (M / r), f r u) =
        B r * ∑ h ∈ Icc 1 (M / r),
          ∑ s ∈ (Ioc (max V (lo / (a * r * h))) (hi / (a * r * h))).filter
            (fun s => d / d.gcd (a * r * h) ∣ s), mu s := by
    let g (h s : ℕ) := if gate (r * (h * s)) ∧ V < s then mu s else 0
    have hExpand' (u : ℕ) : f r u = B r * ∑ h ∈ u.divisors, g h (u / h) := by
      dsimp only [f, G]
      rw [b22VaughanMuFactor_apply,
        (Nat.sum_divisorsAntidiagonal g).symm.trans (Nat.sum_divisorsAntidiagonal' g)]
      by_cases hu : gate (r * u)
      · rw [ite_eq_left hu]
        simp only [mul_sum]
        refine sum_congr rfl fun h hh => ?_
        dsimp only [g]
        rw [Nat.div_mul_cancel (Nat.mem_divisors.mp hh).1]
        by_cases hs : V < h <;> simp [hu, hs]
      · rw [ite_eq_right hu]
        have hz : (∑ h ∈ u.divisors, g (u / h) h) = 0 := by
          refine sum_eq_zero fun h hh => ?_
          dsimp only [g]
          rw [Nat.div_mul_cancel (Nat.mem_divisors.mp hh).1]
          simp [hu]
        rw [hz, mul_zero]
    simp_rw [hExpand']
    rw [← mul_sum, sum_divisorSplits_eq (M / r) g]
    congr 1
    refine sum_congr rfl fun h hh => ?_
    dsimp only [g]
    rw [← sum_filter]
    congr 1
    ext s
    have ht : 0 < a * r * h :=
      Nat.mul_pos (Nat.mul_pos ha (mem_Icc.mp hr).1) (mem_Icc.mp hh).1
    have hlt : lo / (a * r * h) < s ↔ lo < a * (r * (h * s)) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm s (a * r * h), ← Nat.mul_assoc] using
        (Nat.div_lt_iff_lt_mul (x := lo) (y := s) ht)
    have hD : d / d.gcd (a * r * h) ∣ s ↔ d ∣ a * (r * (h * s)) :=
      (dvd_mul_iff_div_nat_gcd_dvd (t := a * r * h) (s := s) hd).symm.trans
        (by rw [Nat.mul_assoc, Nat.mul_assoc])
    have hHi : M / r / h = hi / (a * r * h) := by
      simp only [M, Nat.div_div_eq_div_mul]
    simp only [mem_filter, mem_Icc, mem_Ioc, max_lt_iff, hHi, hlt, hD, gate]
    constructor
    · tauto
    · intro hmem
      have hPos : 1 ≤ s := Nat.zero_le V |>.trans_lt hmem.1.1.1
      tauto
  unfold b22VaughanPhysicalIntervalSum
  change (∑ k ∈ (Icc 1 M).filter gate, b22VaughanRest n a k) = _
  calc
    _ = ∑ k ∈ Icc 1 M, ∑ r ∈ k.divisors, f r (k / r) := by
      rw [sum_filter]
      exact sum_congr rfl fun k _ => hExpand k
    _ = ∑ r ∈ Icc 1 M, ∑ u ∈ Icc 1 (M / r), f r u := sum_divisorSplits_eq M f
    _ = _ := sum_congr rfl hRows

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RestrictedMoebius

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The indicator of positive integers whose prime factors divide the modulus. -/
def b22SmoothDivisorIndicator (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m ≠ 0 ∧ m.primeFactors ⊆ d.primeFactors then 1 else 0, by simp⟩

/-- The original Möbius weight on integers coprime to the modulus. -/
def b22CoprimeMoebius (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m.Coprime d then mu m else 0, by simp [mu]⟩

private theorem smoothDivisorIndicator_multiplicative (d : ℕ) :
    (b22SmoothDivisorIndicator d).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [b22SmoothDivisorIndicator], ?_⟩
  intro a b ha hb _
  classical
  by_cases h₁ : a.primeFactors ⊆ d.primeFactors <;>
    by_cases h₂ : b.primeFactors ⊆ d.primeFactors <;>
      simp [b22SmoothDivisorIndicator, ha, hb, Nat.primeFactors_mul ha hb, Finset.union_subset_iff, h₁, h₂]

private theorem coprimeMoebius_multiplicative (d : ℕ) : (b22CoprimeMoebius d).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [b22CoprimeMoebius, mu], ?_⟩
  intro a b _ _ hab
  classical
  have hmu : mu (a * b) = mu a * mu b := by
    exact (ArithmeticFunction.isMultiplicative_moebius.intCast (R := ℝ)).map_mul_of_coprime hab
  change (if (a * b).Coprime d then mu (a * b) else 0) =
    (if a.Coprime d then mu a else 0) * (if b.Coprime d then mu b else 0)
  by_cases h₁ : a.Coprime d
  · by_cases h₂ : b.Coprime d
    · have habd := Nat.coprime_mul_iff_left.mpr ⟨h₁, h₂⟩
      simpa only [ite_eq_left habd, ite_eq_left h₁, ite_eq_left h₂] using hmu
    · have habd : ¬ (a * b).Coprime d := fun hd => h₂ (Nat.coprime_mul_iff_left.mp hd).2
      simp only [ite_eq_right habd, ite_eq_right h₂, mul_zero]
  · have habd : ¬ (a * b).Coprime d := fun hd => h₁ (Nat.coprime_mul_iff_left.mp hd).1
    simp only [ite_eq_right habd, ite_eq_right h₁, zero_mul]

/-- Removing the primes of a modulus from the Möbius weight is exactly
convolution with the smooth indicator for those primes. -/
theorem b22CoprimeMoebius_eq_convolution {d : ℕ} (hd : d ≠ 0) :
    b22CoprimeMoebius d = b22SmoothDivisorIndicator d * (μ : ArithmeticFunction ℝ) := by
  let S := b22SmoothDivisorIndicator d
  let M : ArithmeticFunction ℝ := μ
  have hS := smoothDivisorIndicator_multiplicative d
  have hM : M.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.intCast
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (coprimeMoebius_multiplicative d) _ (hS.mul hM)).mpr
  intro p k hp
  by_cases hk : k = 0
  · simp [hk, b22CoprimeMoebius, mu, hS.map_one, M]
  have hpow : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hpd : p ∣ d
  · have hnot : ¬ (p ^ k).Coprime d := by
      intro hc
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (dvd_pow_self _ hk) hpd)
    have hSall (r : ℕ) (hr : r ∈ (p ^ k).divisors) :
        S r = (ζ : ArithmeticFunction ℝ) r := by
      obtain ⟨hrdvd, _⟩ := Nat.mem_divisors.mp hr
      have hr0 : r ≠ 0 := by
        intro h
        rw [h, zero_dvd_iff] at hrdvd
        exact hpow hrdvd
      have hsub : r.primeFactors ⊆ d.primeFactors := by
        apply (Nat.primeFactors_mono hrdvd hpow).trans
        rw [Nat.primeFactors_prime_pow hk hp, singleton_subset_iff]
        exact hp.mem_primeFactors hpd hd
      simp [S, b22SmoothDivisorIndicator, hr0, hsub]
    have hCompare : (S * M) (p ^ k) = ((ζ : ArithmeticFunction ℝ) * M) (p ^ k) := by
      simp only [ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun r hr => ?_
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hr).1
      rw [hSall r.1 (Nat.mem_divisors.mpr ⟨⟨r.2, hmul.symm⟩, hpow⟩)]
    change _ = (S * M) (p ^ k)
    rw [hCompare]
    change _ = ((ζ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) (p ^ k)
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius,
      ArithmeticFunction.one_apply_ne ((one_lt_pow₀ hp.one_lt hk).ne')]
    simp [b22CoprimeMoebius, hnot]
  · have hc : (p ^ k).Coprime d := ((hp.coprime_iff_not_dvd.mpr hpd).pow_left k)
    have hSone (r : ℕ) (hr : r ∈ (p ^ k).divisors) :
        S r = (1 : ArithmeticFunction ℝ) r := by
      by_cases hr1 : r = 1
      · rw [hr1, ArithmeticFunction.one_one]
        exact hS.map_one
      · obtain ⟨hrdvd, _⟩ := Nat.mem_divisors.mp hr
        have hr0 : r ≠ 0 := by
          intro h
          rw [h, zero_dvd_iff] at hrdvd
          exact hpow hrdvd
        have hnsub : ¬ r.primeFactors ⊆ d.primeFactors := by
          intro hs
          obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr1
          have hqm := Nat.primeFactors_mono hrdvd hpow (hq.mem_primeFactors hqr hr0)
          rw [Nat.primeFactors_prime_pow hk hp, mem_singleton] at hqm
          subst q
          exact hpd (Nat.dvd_of_mem_primeFactors (hs (hq.mem_primeFactors hqr hr0)))
        simp [S, b22SmoothDivisorIndicator, hr1, hnsub]
    have hCompare : (S * M) (p ^ k) = ((1 : ArithmeticFunction ℝ) * M) (p ^ k) := by
      simp only [ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun r hr => ?_
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hr).1
      rw [hSone r.1 (Nat.mem_divisors.mpr ⟨⟨r.2, hmul.symm⟩, hpow⟩)]
    change _ = (S * M) (p ^ k)
    rw [hCompare, one_mul]
    simp [b22CoprimeMoebius, hc, M, mu]

/-- The signed factor at a multiple of the modulus is the original Möbius
factor on coprime cofactors. Non-squarefree moduli give zero on both sides. -/
theorem mu_mul_eq_coprimeMoebius (d m : ℕ) :
    mu (d * m) = mu d * b22CoprimeMoebius d m := by
  by_cases h : m.Coprime d
  · have hm : mu (d * m) = mu d * mu m := by
      exact (ArithmeticFunction.isMultiplicative_moebius.intCast (R := ℝ)).map_mul_of_coprime h.symm
    change mu (d * m) = mu d * (if m.Coprime d then mu m else 0)
    rwa [ite_eq_left h]
  · have hzero : ¬ Squarefree (d * m) := fun hs => h (Nat.coprime_of_squarefree_mul hs).symm
    simp [b22CoprimeMoebius, h, mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hzero]

/-- The Möbius part of the genuine Vaughan weight on a finite initial. -/
def b22MoebiusPrefix (N : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 N, mu r

/-- The exact initial identity used before imposing the logarithmic size bound. -/
theorem sum_b22CoprimeMoebius_eq_smooth_prefix {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    (∑ m ∈ Icc 1 N, b22CoprimeMoebius d m) =
      ∑ r ∈ Icc 1 N, b22SmoothDivisorIndicator d r * b22MoebiusPrefix (N / r) := by
  rw [b22CoprimeMoebius_eq_convolution hd]
  let f (r s : ℕ) := b22SmoothDivisorIndicator d r * mu s
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ r ∈ m.divisors, f r (m / r) := by
      refine sum_congr rfl fun m _ => ?_
      rw [ArithmeticFunction.mul_apply]
      exact Nat.sum_divisorsAntidiagonal f
    _ = ∑ r ∈ Icc 1 N, ∑ s ∈ Icc 1 (N / r), f r s := sum_divisorSplits_eq N f
    _ = _ := sum_congr rfl fun r _ => by simp [f, b22MoebiusPrefix, mul_sum]

private theorem Icc_filter_dvd_eq_image (a N : ℕ) (ha : 0 < a) :
    (Icc 1 N).filter (fun t => a ∣ t) = (Icc 1 (N / a)).image (fun j => a * j) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨ht', j, rfl⟩ := mem_filter.mp ht
    obtain ⟨htPos, htN⟩ := mem_Icc.mp ht'
    have hj : 1 ≤ j := by
      by_contra h
      have hzero : j = 0 := by omega
      simp [hzero] at htPos
    exact mem_image.mpr ⟨j, mem_Icc.mpr
      ⟨hj, (Nat.le_div_iff_mul_le ha).2 (by simpa [mul_comm] using htN)⟩, rfl⟩
  · intro ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    obtain ⟨hjPos, hjN⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hjPos,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha).1 hjN⟩, dvd_mul_right _ _⟩

/-- A initial on multiples retains the original Möbius sign and coprime restriction. -/
theorem sum_mu_multiples_prefix_eq {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (∑ r ∈ (Icc 1 N).filter (fun r => d ∣ r), mu r) =
      mu d * ∑ v ∈ Icc 1 (N / d), b22CoprimeMoebius d v := by
  classical
  rw [Icc_filter_dvd_eq_image d N hd, sum_image, mul_sum]
  · exact sum_congr rfl fun v _ => mu_mul_eq_coprimeMoebius d v
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hd h

/-- The restricted physical interval is a difference of two genuine signed prefixes. -/
theorem sum_mu_multiples_interval_eq {d lo hi : ℕ} (hd : 0 < d) (hlohi : lo ≤ hi) :
    (∑ r ∈ (Ioc lo hi).filter (fun r => d ∣ r), mu r) =
      mu d * ((∑ v ∈ Icc 1 (hi / d), b22CoprimeMoebius d v) -
        ∑ v ∈ Icc 1 (lo / d), b22CoprimeMoebius d v) := by
  classical
  let A := (Icc 1 lo).filter (fun r => d ∣ r)
  let B := (Ioc lo hi).filter (fun r => d ∣ r)
  have hUnion : A ∪ B = (Icc 1 hi).filter (fun r => d ∣ r) := by
    ext t
    simp only [A, B, mem_union, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · intro h
      rcases h with ⟨⟨ht1, ht2⟩, hdvd⟩ | ⟨⟨ht1, ht2⟩, hdvd⟩
      · exact ⟨⟨ht1, ht2.trans hlohi⟩, hdvd⟩
      · exact ⟨⟨by omega, ht2⟩, hdvd⟩
    · rintro ⟨⟨ht1, ht2⟩, hdvd⟩
      by_cases ht : t ≤ lo
      · exact Or.inl ⟨⟨ht1, ht⟩, hdvd⟩
      · exact Or.inr ⟨⟨lt_of_not_ge ht, ht2⟩, hdvd⟩
  have hDisj : Disjoint A B := by
    apply disjoint_left.mpr
    intro t htA htB
    exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp htA).1).2) (mem_Ioc.mp (mem_filter.mp htB).1).1
  have heq : (∑ r ∈ A, mu r) + (∑ r ∈ B, mu r) =
      ∑ r ∈ (Icc 1 hi).filter (fun r => d ∣ r), mu r := by
    rw [← sum_union hDisj, hUnion]
  change (∑ r ∈ (Icc 1 lo).filter (fun r => d ∣ r), mu r) +
    (∑ r ∈ (Ioc lo hi).filter (fun r => d ∣ r), mu r) = _ at heq
  rw [sum_mu_multiples_prefix_eq hd lo, sum_mu_multiples_prefix_eq hd hi] at heq
  linarith only [heq, mul_sub (mu d) (∑ v ∈ Icc 1 (hi / d), b22CoprimeMoebius d v)
    (∑ v ∈ Icc 1 (lo / d), b22CoprimeMoebius d v)]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SmoothDivisorMoment

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Positive integers with primes from the fixed modulus, up to a cutoff. -/
def b22SmoothDivisors (d N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun r => r.primeFactors ⊆ d.primeFactors

/-- The convergent universal sum used for the square part. -/
def b22SquarePartMass : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ (-(3 / 2) : ℝ)

theorem b22SquarePartMass_nonneg : 0 ≤ b22SquarePartMass :=
  tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- A squarefree part supported on the primes of a modulus divides it. -/
theorem squarefree_dvd_of_primeFactors_subset {a d : ℕ}
    (ha : Squarefree a) (hsub : a.primeFactors ⊆ d.primeFactors) : a ∣ d := by
  rw [← Nat.prod_primeFactors_of_squarefree ha]
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd d)

/-- A finite Rankin moment for the smooth divisor set. Factoring each
integer into a square and a squarefree part avoids a uniform Euler-product
estimate. -/
theorem sum_smoothDivisors_neg_three_quarters_le {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    (∑ u ∈ b22SmoothDivisors d N, (u : ℝ) ^ (-(3 / 4) : ℝ)) ≤
      (d : ℝ) * b22SquarePartMass := by
  classical
  let S := d.divisors ×ˢ Icc 1 N
  let f (z : ℕ × ℕ) := z.2 ^ 2 * z.1
  let w (r : ℕ) := (r : ℝ) ^ (-(3 / 4) : ℝ)
  have hW (r : ℕ) : 0 ≤ w r := Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hSub : b22SmoothDivisors d N ⊆ S.image f := by
    intro u hu
    have hu' : u ∈ Icc 1 N ∧ u.primeFactors ⊆ d.primeFactors := mem_filter.mp hu
    obtain ⟨huPos, huN⟩ := mem_Icc.mp hu'.1
    obtain ⟨a, b, ha, hb, heq, hs⟩ := Nat.sq_mul_squarefree_of_pos huPos
    have hadu : a ∣ u := ⟨b ^ 2, heq.symm.trans (Nat.mul_comm _ _)⟩
    have had := squarefree_dvd_of_primeFactors_subset hs
      ((Nat.primeFactors_mono hadu (Nat.ne_of_gt huPos)).trans hu'.2)
    have hbN : b ≤ N := by
      have hbp : b ≤ b ^ 2 := by nlinarith
      have hmul : b ^ 2 ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha
      exact hbp.trans (hmul.trans (heq.trans_le huN))
    exact mem_image.mpr ⟨(a, b), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨had, hd⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩, heq⟩
  have hPair (z : ℕ × ℕ) (hz : z ∈ S) :
      w (f z) ≤ (z.2 : ℝ) ^ (-(3 / 2) : ℝ) := by
    have ha : 1 ≤ z.1 := Nat.pos_of_mem_divisors (mem_product.mp hz).1
    have hA : (1 : ℝ) ≤ z.1 := by exact_mod_cast ha
    have hA' : (z.1 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hA (by norm_num : (-(3 / 4) : ℝ) ≤ 0)
      simpa only [Real.one_rpow] using h
    have hp : ((z.2 : ℝ) ^ 2) ^ (-(3 / 4) : ℝ) =
        (z.2 : ℝ) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg z.2)]
      norm_num
    calc
      _ = (z.2 : ℝ) ^ (-(3 / 2) : ℝ) * (z.1 : ℝ) ^ (-(3 / 4) : ℝ) := by
        dsimp only [f, w]
        push_cast
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), hp]
      _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) hA'
  have hMass : (∑ b ∈ Icc 1 N, (b : ℝ) ^ (-(3 / 2) : ℝ)) ≤ b22SquarePartMass :=
    (Real.summable_nat_rpow.mpr (by norm_num)).sum_le_tsum _ fun _ _ =>
      Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCard : (d.divisors.card : ℝ) ≤ d := by
    exact_mod_cast Nat.card_divisors_le_self d
  calc
    _ ≤ ∑ u ∈ S.image f, w u := sum_le_sum_of_subset_of_nonneg hSub (fun r _ _ => hW r)
    _ ≤ ∑ z ∈ S, w (f z) := sum_image_le_of_nonneg (fun r _ => hW r)
    _ ≤ ∑ z ∈ S, (z.2 : ℝ) ^ (-(3 / 2) : ℝ) := sum_le_sum hPair
    _ = (d.divisors.card : ℝ) * (∑ b ∈ Icc 1 N, (b : ℝ) ^ (-(3 / 2) : ℝ)) := by
      simp [S, sum_product, sum_const, nsmul_eq_mul]
    _ ≤ (d.divisors.card : ℝ) * b22SquarePartMass :=
      mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard b22SquarePartMass_nonneg

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MoebiusIntervalBound

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The coprime Möbius initial on the quotient variable. -/
def b22CoprimeMoebiusPrefix (d N : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 N, b22CoprimeMoebius d r

private theorem abs_mu_le_one (r : ℕ) : |mu r| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)

private theorem abs_coprimeMoebius_le_one (d r : ℕ) : |b22CoprimeMoebius d r| ≤ 1 := by
  classical
  change |if r.Coprime d then mu r else 0| ≤ (1 : ℝ)
  split_ifs
  · exact abs_mu_le_one r
  · norm_num

private theorem abs_sum_Icc_one_le_length (f : ℕ → ℝ) (N : ℕ)
    (h : ∀ r, |f r| ≤ 1) : |∑ r ∈ Icc 1 N, f r| ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ r ∈ Icc 1 N, |f r| := by
      simpa only [Real.norm_eq_abs] using (norm_sum_le (Icc 1 N) f)
    _ ≤ ∑ _ ∈ Icc 1 N, (1 : ℝ) := sum_le_sum fun r _ => h r
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

theorem abs_b22MoebiusPrefix_le (N : ℕ) : |b22MoebiusPrefix N| ≤ (N : ℝ) :=
  abs_sum_Icc_one_le_length mu N abs_mu_le_one

theorem abs_b22CoprimeMoebiusPrefix_le (d N : ℕ) :
    |b22CoprimeMoebiusPrefix d N| ≤ (N : ℝ) :=
  abs_sum_Icc_one_le_length (b22CoprimeMoebius d) N (abs_coprimeMoebius_le_one d)

/-- The supported convolution is a sum of ordinary signed prefixes. -/
theorem b22CoprimeMoebiusPrefix_eq_smooth {d : ℕ} (hd : d ≠ 0) (N : ℕ) :
    b22CoprimeMoebiusPrefix d N =
      ∑ r ∈ b22SmoothDivisors d N, b22MoebiusPrefix (N / r) := by
  classical
  unfold b22CoprimeMoebiusPrefix
  rw [sum_b22CoprimeMoebius_eq_smooth_prefix hd, b22SmoothDivisors, sum_filter]
  refine sum_congr rfl fun r hr => ?_
  have hr0 : r ≠ 0 := (Nat.pos_of_ne_zero (by
    intro h
    simpa [h] using (mem_Icc.mp hr).1)).ne'
  by_cases h : r.primeFactors ⊆ d.primeFactors <;>
    simp [b22SmoothDivisorIndicator, hr0, h]

/-- Split the supported convolution at a given threshold. The small divisors
use signed Möbius cancellation and the large divisors use the Rankin moment. -/
theorem abs_b22CoprimeMoebiusPrefix_le_of_threshold {d N R : ℕ} {ε : ℝ}
    (hd : d ≠ 0) (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hSmall : ∀ r ∈ Icc 1 N, r ≤ R →
      |b22MoebiusPrefix (N / r)| ≤ ε * ((N / r : ℕ) : ℝ)) :
    |b22CoprimeMoebiusPrefix d N| ≤
      (d : ℝ) * b22SquarePartMass * (N : ℝ) * (ε + (R : ℝ) ^ (-(1 / 4) : ℝ)) := by
  classical
  let W (r : ℕ) := (r : ℝ) ^ (-(3 / 4) : ℝ)
  let E := ε + (R : ℝ) ^ (-(1 / 4) : ℝ)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hR)
  have hE : 0 ≤ E := add_nonneg hε (Real.rpow_nonneg hR0.le _)
  have hEach (r : ℕ) (hr : r ∈ b22SmoothDivisors d N) :
      |b22MoebiusPrefix (N / r)| ≤ ((N : ℝ) * E) * W r := by
    have hr' : r ∈ Icc 1 N := (mem_filter.mp hr).1
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr').1
    have hr0 : 0 < (r : ℝ) := zero_lt_one.trans_le hr1
    have hDiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) * (r : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]
      apply (le_div_iff₀ hr0).mpr
      exact_mod_cast Nat.div_mul_le_self N r
    by_cases hs : r ≤ R
    · have hW : (r : ℝ) ^ (-1 : ℝ) ≤ W r :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      calc
        _ ≤ ε * ((N / r : ℕ) : ℝ) := hSmall r hr' hs
        _ ≤ ε * ((N : ℝ) * W r) :=
          mul_le_mul_of_nonneg_left
            (hDiv.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))) hε
        _ ≤ E * ((N : ℝ) * W r) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg hR0.le _))
            (by dsimp [W]; positivity)
        _ = _ := by ring
    · have hRl : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_not_ge hs)
      have hW : (r : ℝ) ^ (-1 : ℝ) ≤ (R : ℝ) ^ (-(1 / 4) : ℝ) * W r := by
        calc
          _ = (r : ℝ) ^ (-(1 / 4) : ℝ) * W r := by
            dsimp only [W]
            rw [← Real.rpow_add hr0]
            norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hR0 hRl (by norm_num))
            (Real.rpow_nonneg hr0.le _)
      calc
        _ ≤ ((N / r : ℕ) : ℝ) := abs_b22MoebiusPrefix_le _
        _ ≤ (N : ℝ) * ((R : ℝ) ^ (-(1 / 4) : ℝ) * W r) :=
          hDiv.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
        _ = ((N : ℝ) * (R : ℝ) ^ (-(1 / 4) : ℝ)) * W r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε) (Nat.cast_nonneg _))
          (Real.rpow_nonneg hr0.le _)
  rw [b22CoprimeMoebiusPrefix_eq_smooth hd]
  calc
    _ ≤ ∑ r ∈ b22SmoothDivisors d N, |b22MoebiusPrefix (N / r)| := by
      simpa only [Real.norm_eq_abs] using
        norm_sum_le (b22SmoothDivisors d N) (fun r => b22MoebiusPrefix (N / r))
    _ ≤ ∑ r ∈ b22SmoothDivisors d N, ((N : ℝ) * E) * W r := sum_le_sum hEach
    _ = ((N : ℝ) * E) * ∑ r ∈ b22SmoothDivisors d N, W r := by rw [mul_sum]
    _ ≤ ((N : ℝ) * E) * ((d : ℝ) * b22SquarePartMass) :=
      mul_le_mul_of_nonneg_left (sum_smoothDivisors_neg_three_quarters_le hd N)
        (mul_nonneg (Nat.cast_nonneg _) hE)
    _ = _ := by dsimp [E]; ring

/-- With one common physical cutoff, the bound holds for every smaller
initial, using a trivial bound when the initial falls below the split. -/
theorem abs_b22CoprimeMoebiusPrefix_le_uniform {d N R X : ℕ} {ε : ℝ}
    (hd : d ≠ 0) (hR : 1 ≤ R) (hNX : N ≤ X) (hε : 0 ≤ ε)
    (hMoebius : ∀ t ∈ Icc R X, |b22MoebiusPrefix t| ≤ ε * (t : ℝ)) :
    |b22CoprimeMoebiusPrefix d N| ≤
      (R : ℝ) ^ 2 + (d : ℝ) * b22SquarePartMass * (X : ℝ) * (ε + (R : ℝ) ^ (-(1 / 4) : ℝ)) := by
  have hE : 0 ≤ ε + (R : ℝ) ^ (-(1 / 4) : ℝ) :=
    (add_nonneg) hε (Real.rpow_nonneg (Nat.cast_nonneg R) _)
  by_cases hN : R ^ 2 ≤ N
  · have hSmall (r : ℕ) (hr : r ∈ Icc 1 N) (hrR : r ≤ R) :=
      hMoebius (N / r) (mem_Icc.mpr
        ⟨(Nat.le_div_iff_mul_le (mem_Icc.mp hr).1).2
          ((Nat.mul_le_mul_left R hrR).trans (by simpa only [pow_two] using hN)),
          (Nat.div_le_self _ _).trans hNX⟩)
    calc
      _ ≤ (d : ℝ) * b22SquarePartMass * (N : ℝ) * (ε + (R : ℝ) ^ (-(1 / 4) : ℝ)) :=
        abs_b22CoprimeMoebiusPrefix_le_of_threshold hd hR hε hSmall
      _ ≤ (d : ℝ) * b22SquarePartMass * (X : ℝ) * (ε + (R : ℝ) ^ (-(1 / 4) : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hNX)
            (mul_nonneg (Nat.cast_nonneg _) b22SquarePartMass_nonneg)) hE
      _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
  · calc
      _ ≤ (N : ℝ) := abs_b22CoprimeMoebiusPrefix_le d N
      _ ≤ (R : ℝ) ^ 2 := by exact_mod_cast (le_of_not_ge hN)
      _ ≤ _ := le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) b22SquarePartMass_nonneg)
          (Nat.cast_nonneg _)) hE)

/-- Both endpoints retain the same bound for the signed sum on physical multiples. -/
theorem abs_sum_mu_multiples_interval_le {d lo hi R X : ℕ} {ε : ℝ}
    (hd : 0 < d) (hR : 1 ≤ R) (hlh : lo ≤ hi) (hhX : hi ≤ X) (hε : 0 ≤ ε)
    (hMoebius : ∀ t ∈ Icc R X, |b22MoebiusPrefix t| ≤ ε * (t : ℝ)) :
    |∑ r ∈ (Ioc lo hi).filter (fun r => d ∣ r), mu r| ≤
      2 * ((R : ℝ) ^ 2 + (d : ℝ) * b22SquarePartMass * (X : ℝ) * (ε + (R : ℝ) ^ (-(1 / 4) : ℝ))) := by
  rw [sum_mu_multiples_interval_eq hd hlh, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_mu_le_one d)).trans ?_
  change |b22CoprimeMoebiusPrefix d (hi / d) - b22CoprimeMoebiusPrefix d (lo / d)| ≤ _
  refine (abs_sub _ _).trans ?_
  have H := abs_b22CoprimeMoebiusPrefix_le_uniform hd.ne' hR
    ((Nat.div_le_self hi d).trans hhX) hε hMoebius
  have F := abs_b22CoprimeMoebiusPrefix_le_uniform hd.ne' hR
    ((Nat.div_le_self lo d).trans (hlh.trans hhX)) hε hMoebius
  rw [two_mul]
  exact add_le_add H F

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MoebiusLogSaving

open Filter Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- Ordinary signed Möbius summation with any fixed logarithmic saving. -/
def B22UnweightedMoebiusLogBound : Prop :=
  ∀ K : ℕ, ∀ᶠ t : ℕ in atTop, |b22MoebiusPrefix t| ≤ (t : ℝ) / Real.log (t : ℝ) ^ K

theorem eventually_logBudget_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, logBudget n ^ k ≤ (n : ℝ) ^ δ := by
  let p := δ / ((k : ℝ) + 1)
  have hp : 0 < p := div_pos hδ (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_logBudget_le_power hp] with n hn h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : p * (k : ℝ) ≤ δ := by
    calc
      _ ≤ p * ((k : ℝ) + 1) := by gcongr; linarith
      _ = δ := by dsimp [p]; field_simp
  calc
    _ ≤ ((n : ℝ) ^ p) ^ k :=
      pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n)) h k
    _ = (n : ℝ) ^ (p * (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hp'

/-- Even with a moving physical interval and a polylogarithmic divisor,
ordinary Möbius cancellation transfers to the sum on actual multiples. -/
theorem eventually_abs_sum_mu_multiples_interval_le
    (hμ : B22UnweightedMoebiusLogBound) (T A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {d lo hi X : ℕ},
      0 < d → (d : ℝ) ≤ logBudget n ^ T → lo ≤ hi → hi ≤ X → X ≤ n →
      (n : ℝ) ^ (1 / 16 : ℝ) ≤ X →
      |∑ s ∈ (Ioc lo hi).filter (fun s => d ∣ s), mu s| ≤ C * (X : ℝ) / logBudget n ^ A := by
  let R (n : ℕ) := ⌊(n : ℝ) ^ (1 / 128 : ℝ)⌋₊
  let K := T + A
  let C := 2 * (1 + b22SquarePartMass * ((1024 : ℝ) ^ K + 2))
  have hC : 0 < C := by
    have hMass := b22SquarePartMass_nonneg
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hμ K)
  have hR : Tendsto R atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 128 : ℝ))).comp tendsto_natCast_atTop_atTop)
  have hLogR : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (R n : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hR)).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hR.eventually (eventually_ge_atTop (max 1 N)), hLogR,
    eventually_logBudget_pow_le_rpow K (by norm_num : 0 < (1 / 512 : ℝ)),
    eventually_logBudget_pow_le_rpow A (by norm_num : 0 < (1 / 512 : ℝ))]
    with n hn hRn hLogn hLK hLA
  intro d lo hi X hd hdL hlo hhi hXn hX
  let L := logBudget n
  let P := (n : ℝ) ^ (1 / 128 : ℝ)
  let ε := (1024 : ℝ) ^ K / L ^ K
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hL0 : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hLk : 0 < L ^ K := pow_pos hL0 _
  have hLa : 0 < L ^ A := pow_pos hL0 _
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hR1 : 1 ≤ R n := (le_max_left _ _).trans hRn
  have hRR1 : (1 : ℝ) ≤ R n := by exact_mod_cast hR1
  have hRR0 : (0 : ℝ) < R n := zero_lt_one.trans_le hRR1
  have hLe : (R n : ℝ) ≤ P := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hP : P ≤ 2 * (R n : ℝ) := (Nat.lt_floor_add_one P).le.trans (by change (R n : ℝ) + 1 ≤ _; linarith)
  have hP0 : 0 < P := Real.rpow_pos_of_pos hn0 _
  have hLog : L ≤ 4 * Real.log (n : ℝ) := by
    have hLogTwo := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hn2
    have hUpper : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [hn2])
        (show 0 ≤ (n : ℝ) + 1 by positivity)]
    have hLogSquare := Real.log_le_log (show (0 : ℝ) < (n : ℝ) + 2 by positivity) hUpper
    rw [Real.log_pow] at hLogSquare
    norm_num at hLogSquare
    dsimp [L, logBudget]
    linarith only [hLogSquare, hLogTwo, Real.log_two_gt_d9]
  have hPrefix (t : ℕ) (ht : t ∈ Icc (R n) X) :
      |b22MoebiusPrefix t| ≤ ε * (t : ℝ) := by
    have htR : (R n : ℝ) ≤ t := by exact_mod_cast (mem_Icc.mp ht).1
    have ht0 : (0 : ℝ) < t := hRR0.trans_le htR
    have hlt : 1 ≤ Real.log (t : ℝ) := hLogn.trans (Real.log_le_log hRR0 htR)
    have hP' : P ≤ 2 * (t : ℝ) := hP.trans (mul_le_mul_of_nonneg_left htR (by norm_num))
    have hLt := Real.log_le_log hP0 hP'
    dsimp only [P] at hLt
    rw [Real.log_rpow hn0, Real.log_mul (by norm_num) ht0.ne'] at hLt
    have hLogt : L ≤ 1024 * Real.log (t : ℝ) := by
      linarith only [hLog, hlt, hLt, Real.log_two_lt_d9]
    have hLog0 : 0 < Real.log (t : ℝ) := zero_lt_one.trans_le hlt
    have hPow : L ^ K ≤ (1024 : ℝ) ^ K * Real.log (t : ℝ) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hL0.le hLogt K
    have hD : 1 / Real.log (t : ℝ) ^ K ≤ ε := by
      apply (div_le_iff₀ (pow_pos hLog0 K)).2
      dsimp [ε]
      rw [div_mul_eq_mul_div, le_div_iff₀ hLk, one_mul]
      exact hPow
    refine (hN t ((le_max_right _ _).trans (hRn.trans (mem_Icc.mp ht).1))).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hD) ht0.le
  have hRa : (R n : ℝ) ^ 2 * L ^ A ≤ (X : ℝ) := by
    have hPower : (R n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 64 : ℝ) := by
      have hr := pow_le_pow_left₀ (Nat.cast_nonneg _) hLe 2
      rw [← Real.rpow_two P, ← Real.rpow_mul hn0.le] at hr
      convert hr using 2
      norm_num
    calc
      _ ≤ (n : ℝ) ^ (1 / 64 : ℝ) * (n : ℝ) ^ (1 / 512 : ℝ) :=
        mul_le_mul hPower hLA hLa.le (by positivity)
      _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add hn0]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ _ := hX
  have hDLA : (d : ℝ) * L ^ A ≤ L ^ K := by
    rw [show K = T + A by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hdL hLa.le
  have hSmall : (d : ℝ) * ε * L ^ A ≤ (1024 : ℝ) ^ K := calc
    _ = ((d : ℝ) * L ^ A) * ε := by ring
    _ ≤ L ^ K * ε := mul_le_mul_of_nonneg_right hDLA hε
    _ = _ := by dsimp [ε]; field_simp
  have hTail : (d : ℝ) * (R n : ℝ) ^ (-(1 / 4) : ℝ) * L ^ A ≤ 2 := by
    have hCross : (n : ℝ) ^ (1 / 512 : ℝ) ≤ 2 * (R n : ℝ) ^ (1 / 4 : ℝ) := calc
      _ = P ^ (1 / 4 : ℝ) := by
        dsimp [P]
        rw [← Real.rpow_mul hn0.le]
        norm_num
      _ ≤ (2 * (R n : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hP0.le hP (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num) hRR0.le]
        exact mul_le_mul_of_nonneg_right
          (by
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
              (show (1 : ℝ) ≤ 2 by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)) (by positivity)
    rw [Real.rpow_neg hRR0.le]
    calc
      _ = ((d : ℝ) * L ^ A) / (R n : ℝ) ^ (1 / 4 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 / 512 : ℝ) / (R n : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (hDLA.trans hLK) (by positivity)
      _ ≤ 2 := (div_le_iff₀ (Real.rpow_pos_of_pos hRR0 _)).2 hCross
  have hFinite := abs_sum_mu_multiples_interval_le hd hR1 hlo hhi hε hPrefix
  refine hFinite.trans ((le_div_iff₀ hLa).2 ?_)
  have hMass : 0 ≤ b22SquarePartMass * (X : ℝ) :=
    mul_nonneg b22SquarePartMass_nonneg (Nat.cast_nonneg _)
  have hTotal := mul_le_mul_of_nonneg_left (add_le_add hSmall hTail) hMass
  dsimp only [C]
  linarith only [hRa, hTotal, show
    2 * ((R n : ℝ) ^ 2 + (d : ℝ) * b22SquarePartMass * (X : ℝ) *
      (ε + (R n : ℝ) ^ (-(1 / 4) : ℝ))) * L ^ A =
    2 * ((R n : ℝ) ^ 2 * L ^ A +
      b22SquarePartMass * (X : ℝ) *
        ((d : ℝ) * ε * L ^ A + (d : ℝ) * (R n : ℝ) ^ (-(1 / 4) : ℝ) * L ^ A)) by ring,
    show 2 * (1 + b22SquarePartMass * ((1024 : ℝ) ^ K + 2)) * (X : ℝ) =
      2 * ((X : ℝ) + b22SquarePartMass * (X : ℝ) * ((1024 : ℝ) ^ K + 2)) by ring]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanIntervalBound

open Filter Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)
open DyadicMixedB4TailScale (log_le_logBudget)

/-- Signed Möbius cancellation in every permitted progression transfers to
the original Vaughan weight at each short factor. -/
theorem abs_b22VaughanPhysicalIntervalSum_le {n a d lo hi : ℕ} {η : ℝ}
    (hn : 1 ≤ n) (ha : 0 < a) (haCap : a ≤ edgeTwo n) (hd : 0 < d) (hhi : hi ≤ n)
    (hη : 0 ≤ η)
    (hμ : ∀ {e u X : ℕ}, 0 < e → e ≤ d → u ≤ X → X ≤ n →
      (n : ℝ) ^ (1 / 16 : ℝ) ≤ X →
      |∑ s ∈ (Ioc u X).filter (fun s => e ∣ s), mu s| ≤ η * (X : ℝ)) :
    |b22VaughanPhysicalIntervalSum n a d lo hi| ≤
      η * ((n : ℝ) / a) * logBudget n ^ 3 := by
  let V := b22SecondaryCutoff n a
  let M := hi / a
  let L := logBudget n
  let B := η * ((n : ℝ) / a)
  let row (r h : ℕ) :=
    ∑ s ∈ (Ioc (max V (lo / (a * r * h))) (hi / (a * r * h))).filter
      (fun s => d / d.gcd (a * r * h) ∣ s), mu s
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hMn : M ≤ n := (Nat.div_le_self _ _).trans hhi
  have hHarmonic (v : ℕ) (hv : v ≤ n) : (∑ j ∈ Icc 1 v, (j : ℝ)⁻¹) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hv) fun j _ _ =>
      inv_nonneg.mpr (Nat.cast_nonneg j)).trans (harmonic_bound_logBudget n hn)
  have hRow (r h : ℕ) (hr : r ∈ Icc 1 M) (hh : h ∈ Icc 1 (M / r)) :
      |row r h| ≤ B * (r : ℝ)⁻¹ * (h : ℝ)⁻¹ := by
    let v := a * r * h
    let X := hi / v
    let u := max V (lo / v)
    let e := d / d.gcd v
    have hr0 : 0 < r := (mem_Icc.mp hr).1
    have hh0 : 0 < h := (mem_Icc.mp hh).1
    have hv : 0 < v := Nat.mul_pos (Nat.mul_pos ha hr0) hh0
    change |∑ s ∈ (Ioc u X).filter (fun s => e ∣ s), mu s| ≤ _
    by_cases hx : u < X
    · have hg0 := Nat.gcd_pos_of_pos_left v hd
      have he0 : 0 < e := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d v)) hg0
      have hed : e ≤ d := Nat.div_le_self _ _
      have hXn : X ≤ n := (Nat.div_le_self _ _).trans hhi
      have hVX : cutoff n < X := (b22SecondaryCutoff_ge_cutoff hn ha haCap).trans_lt
        ((le_max_left _ _).trans_lt hx)
      have hX : (n : ℝ) ^ (1 / 16 : ℝ) ≤ X := by
        have hf := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 16 : ℝ))
        have hf' : (cutoff n : ℝ) + 1 ≤ X := by exact_mod_cast hVX
        exact hf.le.trans hf'
      have hv0 : (0 : ℝ) < v := by exact_mod_cast hv
      have hDiv : (X : ℝ) ≤ (n : ℝ) / v := (le_div_iff₀ hv0).2 (by
        exact_mod_cast (Nat.div_mul_le_self hi v).trans hhi)
      calc
        _ ≤ η * (X : ℝ) := hμ he0 hed hx.le hXn hX
        _ ≤ η * ((n : ℝ) / v) := mul_le_mul_of_nonneg_left hDiv hη
        _ = _ := by
          have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
          have hr0' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
          have hh0' : (h : ℝ) ≠ 0 := by exact_mod_cast hh0.ne'
          simp only [v, B, Nat.cast_mul]
          field_simp
    · have he : Ioc u X = ∅ := eq_empty_iff_forall_notMem.2 (fun j hj =>
        hx ((mem_Ioc.mp hj).1.trans_le (mem_Ioc.mp hj).2))
      rw [he, filter_empty, sum_empty, abs_zero]
      exact mul_nonneg (mul_nonneg hB (inv_nonneg.mpr (Nat.cast_nonneg r)))
        (inv_nonneg.mpr (Nat.cast_nonneg h))
  have hInner (r : ℕ) (hr : r ∈ Icc 1 M) :
      |∑ h ∈ Icc 1 (M / r), row r h| ≤ B * (r : ℝ)⁻¹ * L := calc
    _ ≤ ∑ h ∈ Icc 1 (M / r), |row r h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Icc 1 (M / r), B * (r : ℝ)⁻¹ * (h : ℝ)⁻¹ :=
      sum_le_sum (fun h hh => hRow r h hr hh)
    _ = B * (r : ℝ)⁻¹ * (∑ h ∈ Icc 1 (M / r), (h : ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hHarmonic _ ((Nat.div_le_self _ _).trans hMn))
      (mul_nonneg hB (inv_nonneg.mpr (Nat.cast_nonneg r)))
  have hOuter (r : ℕ) (hr : r ∈ Icc 1 M) :
      |b22VaughanLambdaFactor V r * ∑ h ∈ Icc 1 (M / r), row r h| ≤
        (B * L ^ 2) * (r : ℝ)⁻¹ := by
    have hLambda : |b22VaughanLambdaFactor V r| ≤ L := by
      rw [← Real.norm_eq_abs]
      exact (norm_b22VaughanLambdaFactor_le_log V r).trans
        (log_le_logBudget (mem_Icc.mp hr).1 ((mem_Icc.mp hr).2.trans hMn))
    rw [abs_mul]
    calc
      _ ≤ L * (B * (r : ℝ)⁻¹ * L) :=
        mul_le_mul hLambda (hInner r hr) (abs_nonneg _) hL
      _ = _ := by ring
  rw [b22VaughanPhysicalIntervalSum_eq_mu_intervals _ _ _ _ _ ha hd]
  change |∑ r ∈ Icc 1 M, b22VaughanLambdaFactor V r * ∑ h ∈ Icc 1 (M / r), row r h| ≤ B * L ^ 3
  calc
    _ ≤ ∑ r ∈ Icc 1 M, |b22VaughanLambdaFactor V r * ∑ h ∈ Icc 1 (M / r), row r h| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Icc 1 M, (B * L ^ 2) * (r : ℝ)⁻¹ := sum_le_sum hOuter
    _ = (B * L ^ 2) * ∑ r ∈ Icc 1 M, (r : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ (B * L ^ 2) * L := mul_le_mul_of_nonneg_left (hHarmonic M hMn) (by positivity)
    _ = _ := by ring

/-- For one genuine short factor, the original signed long weight saves any
fixed logarithmic power in all physical intervals and small divisibility rows. -/
theorem eventually_abs_b22VaughanPhysicalIntervalSum_le
    (hμ : B22UnweightedMoebiusLogBound) (T A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {a d lo hi : ℕ},
      0 < a → a ≤ edgeTwo n → 0 < d → (d : ℝ) ≤ logBudget n ^ T → hi ≤ n →
      |b22VaughanPhysicalIntervalSum n a d lo hi| ≤
        C * ((n : ℝ) / a) / logBudget n ^ A := by
  obtain ⟨C, hC, hMuRows⟩ := eventually_abs_sum_mu_multiples_interval_le hμ T (A + 3)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hMuRows] with n hn hRows
  intro a d lo hi ha haCap hd hdL hhi
  let L := logBudget n
  let η := C / L ^ (A + 3)
  have hL0 : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hFinite := abs_b22VaughanPhysicalIntervalSum_le (lo := lo) hn ha haCap hd hhi hη
    (fun {e u X} he hed hu hXn hX => by
      have heL : (e : ℝ) ≤ L ^ T := (show (e : ℝ) ≤ d by exact_mod_cast hed).trans hdL
      have h := hRows he heL hu le_rfl hXn hX
      simpa only [η, div_mul_eq_mul_div] using h)
  refine hFinite.trans_eq ?_
  change C / L ^ (A + 3) * ((n : ℝ) / a) * L ^ 3 = C * ((n : ℝ) / a) / L ^ A
  rw [pow_add]
  field_simp [hL0.ne']

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanShortIntervalBound

open Filter Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- The original short Möbius weights summed over any allowed subset of
short coordinates, retaining the signed Vaughan long weight in each row. -/
def b22VaughanShortPhysicalIntervalSum (n d lo hi : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, mobiusWeight n a * b22VaughanPhysicalIntervalSum n a d lo hi

private theorem abs_mobiusWeight_le_natDivisorCount (n a : ℕ) :
    |mobiusWeight n a| ≤ (natDivisorCount a : ℝ) := by
  rw [mobiusWeight, natDivisorCount]
  calc
    _ ≤ ∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff n), |-mu d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ a.divisors.filter (fun d => d ≤ cutoff n), (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_neg, mu]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _

/-- Arbitrary short-factor selection costs at most the weighted divisor
moment. Both original signed weights remain inside the physical interval sum. -/
theorem eventually_abs_b22VaughanShortPhysicalIntervalSum_le
    (hμ : B22UnweightedMoebiusLogBound) (T A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {d lo hi : ℕ} {S : Finset ℕ},
      S ⊆ Icc 1 (edgeTwo n) → 0 < d → (d : ℝ) ≤ logBudget n ^ T → hi ≤ n →
      |b22VaughanShortPhysicalIntervalSum n d lo hi S| ≤
        C * (n : ℝ) / logBudget n ^ A := by
  obtain ⟨C, hC, hRows⟩ := eventually_abs_b22VaughanPhysicalIntervalSum_le hμ T (A + 2)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRows] with n hn hN
  intro d lo hi S hS hd hdL hhi
  let L := logBudget n
  let W := C * (n : ℝ) / L ^ (A + 2)
  have hL0 : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hMoment : (∑ a ∈ S, (natDivisorCount a : ℝ) / a) ≤ L ^ 2 := by
    have hSub : S ⊆ Icc 1 n := hS.trans (Icc_subset_Icc_right (b22EdgeTwo_le_self hn))
    refine (sum_le_sum_of_subset_of_nonneg hSub (fun a _ _ => by positivity)).trans ?_
    have h := weightedDivisorMoment_le n 1
    simp only [pow_one, show 2 ^ 1 = 2 by decide] at h
    have hCompare : 1 + Real.log (n : ℝ) ≤ L := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
      have hh := Real.log_le_log hn0 (show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
      dsimp [L, logBudget]
      linarith
    exact h.trans (pow_le_pow_left₀ (by positivity) hCompare 2)
  have hTerm (a : ℕ) (ha : a ∈ S) :
      |mobiusWeight n a * b22VaughanPhysicalIntervalSum n a d lo hi| ≤
        W * ((natDivisorCount a : ℝ) / a) := by
    obtain ⟨ha0, haN⟩ := mem_Icc.mp (hS ha)
    rw [abs_mul]
    calc
      _ ≤ (natDivisorCount a : ℝ) * (C * ((n : ℝ) / a) / L ^ (A + 2)) :=
        mul_le_mul (abs_mobiusWeight_le_natDivisorCount n a)
          (hN ha0 haN hd hdL hhi) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by dsimp [W]; ring
  unfold b22VaughanShortPhysicalIntervalSum
  calc
    _ ≤ ∑ a ∈ S, |mobiusWeight n a * b22VaughanPhysicalIntervalSum n a d lo hi| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ S, W * ((natDivisorCount a : ℝ) / a) := sum_le_sum hTerm
    _ = W * ∑ a ∈ S, (natDivisorCount a : ℝ) / a := by rw [mul_sum]
    _ ≤ W * L ^ 2 := mul_le_mul_of_nonneg_left hMoment hW
    _ = _ := by
      change C * (n : ℝ) / L ^ (A + 2) * L ^ 2 = C * (n : ℝ) / L ^ A
      rw [pow_add]
      field_simp [hL0.ne']

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanIntervalAtoms

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Group the actual atoms when their short coordinate is selected by an arbitrary set. -/
def b22VaughanSelectedCoefficient (n : ℕ) (u : ℕ → ℕ → ℝ) (S : Finset ℕ) (m : ℕ) : ℂ :=
  b22PhysicalQuotientCoefficient n 1
    (b22AtomPhaseWeight u (fun a => if a ∈ S then 1 else 0)) m

theorem b22VaughanSelectedCoefficient_eq_sum {n m : ℕ} (hm : m ≤ n)
    (u : ℕ → ℕ → ℝ) (S : Finset ℕ) :
    b22VaughanSelectedCoefficient n u S m =
      ((∑ a ∈ (shortDivisors n .second m).filter (fun a => a ∈ S),
          mobiusWeight n a * u a (m / a)) : ℝ) := by
  unfold b22VaughanSelectedCoefficient b22PhysicalQuotientCoefficient
  simp only [one_mul, sum_filter, atoms, sum_sigma, Atom.physical]
  rw [sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_of_le hm))]
  · simp only [ite_true, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    change (∑ d ∈ a.divisors, if d ≤ cutoff n then
      ((-mu d * u a (m / a) : ℝ) : ℂ) * (if a ∈ S then 1 else 0) else 0) =
      ((if a ∈ S then mobiusWeight n a * u a (m / a) else 0 : ℝ) : ℂ)
    by_cases h : a ∈ S
    · simp only [h, ite_true, mul_one]
      rw [← sum_filter, mobiusWeight, sum_mul, Complex.ofReal_sum]
    · simp [h]
  · intro k _ hkm
    exact sum_eq_zero fun a _ => sum_eq_zero fun d _ => by simp [hkm]

private theorem b22VaughanRest_eq_zero_of_long_le_cutoff {n a k : ℕ} (hn : 1 ≤ n)
    (ha : 0 < a) (haN : a ≤ edgeTwo n) (hk : k ≤ cutoff n) :
    b22VaughanRest n a k = 0 := by
  rw [b22VaughanRest_eq_sum_divisor_marks]
  refine sum_eq_zero fun r hr => ?_
  obtain ⟨hd, hk0⟩ := Nat.mem_divisors.mp hr
  exact b22VaughanMarkedRest_eq_zero_of_cutoff
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hd).trans
      (hk.trans (b22SecondaryCutoff_ge_cutoff hn ha haN)))

theorem b22VaughanSelectedCoefficient_raw_eq_sum {n m : ℕ} (hn : 1 ≤ n)
    (hm0 : 0 < m) (hm : m ≤ n) {S : Finset ℕ} (hS : S ⊆ Ioc (edgeOne n) (edgeTwo n)) :
    b22VaughanSelectedCoefficient n (b22VaughanRest n) S m =
      ((∑ a ∈ S.filter (fun a => a ∣ m), mobiusWeight n a * b22VaughanRest n a (m / a)) : ℝ) := by
  rw [b22VaughanSelectedCoefficient_eq_sum hm]
  congr 1
  refine sum_subset (fun a h => ?_) (fun a h ha => ?_)
  · obtain ⟨ha, hS'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hS', (Nat.mem_divisors.mp (mem_filter.mp ha).1).1⟩
  · obtain ⟨haS, had⟩ := mem_filter.mp h
    obtain ⟨haL, haU⟩ := mem_Ioc.mp (hS haS)
    have hmissing : m / a ≤ cutoff n := by
      by_contra! hc
      exact ha (mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨had, hm0.ne'⟩, haL, haU, hc⟩, haS⟩)
    rw [b22VaughanRest_eq_zero_of_long_le_cutoff hn ((Nat.zero_le _).trans_lt haL) haU hmissing,
      mul_zero]

theorem b22VaughanSelectedCoefficient_good_eq_ite {n m : ℕ} (hm : m ≤ n) (S : Finset ℕ) :
    b22VaughanSelectedCoefficient n (b22GoodVaughanRest n) S m =
      if b22GoodPhysical n m then b22VaughanSelectedCoefficient n (b22VaughanRest n) S m else 0 := by
  rw [b22VaughanSelectedCoefficient_eq_sum hm, b22VaughanSelectedCoefficient_eq_sum hm]
  push_cast
  by_cases hg : b22GoodPhysical n m
  · rw [ite_eq_left hg]
    refine sum_congr rfl fun a ha => ?_
    have hD := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    simp [b22GoodVaughanRest, b22RestrictPhysical, Nat.mul_div_cancel' hD, hg]
  · rw [ite_eq_right hg]
    refine sum_eq_zero fun a ha => ?_
    have hD := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    simp [b22GoodVaughanRest, b22RestrictPhysical, Nat.mul_div_cancel' hD, hg]

/-- The same signed sum read on physical multiples or on the original short
and long coordinates. The Vaughan weight eliminates the excluded small cofactor. -/
theorem sum_b22VaughanSelectedCoefficient_raw_interval {n d lo hi : ℕ}
    (hn : 1 ≤ n) (hhi : hi ≤ n) {S : Finset ℕ} (hS : S ⊆ Ioc (edgeOne n) (edgeTwo n)) :
    (∑ m ∈ (Ioc lo hi).filter (fun m => d ∣ m),
      b22VaughanSelectedCoefficient n (b22VaughanRest n) S m) =
      (b22VaughanShortPhysicalIntervalSum n d lo hi S : ℂ) := by
  let I := (Ioc lo hi).filter (fun m => d ∣ m)
  let g (a m : ℕ) := (mobiusWeight n a * b22VaughanRest n a (m / a) : ℝ)
  change (∑ m ∈ I, b22VaughanSelectedCoefficient n (b22VaughanRest n) S m) = _
  have hRaw :
      (∑ m ∈ I, b22VaughanSelectedCoefficient n (b22VaughanRest n) S m) =
      ∑ m ∈ I, ∑ a ∈ S, if a ∣ m then (g a m : ℂ) else 0 := by
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hmL, hmU⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    rw [b22VaughanSelectedCoefficient_raw_eq_sum hn ((Nat.zero_le _).trans_lt hmL)
      (hmU.trans hhi) hS, Complex.ofReal_sum, sum_filter]
  rw [hRaw, sum_comm]
  unfold b22VaughanShortPhysicalIntervalSum
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha0 : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hS ha)).1
  let K := (Icc 1 (hi / a)).filter (fun k => lo < a * k ∧ d ∣ a * k)
  have hImage : I.filter (fun m => a ∣ m) = K.image (fun k => a * k) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hmI, hD⟩ := mem_filter.mp hm
      obtain ⟨hmI, hdm⟩ := mem_filter.mp hmI
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hmI
      have hm0 := (Nat.zero_le _).trans_lt hl
      refine mem_image.mpr ⟨m / a, mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hm0 hD) ha0, Nat.div_le_div_right hu⟩, ?_⟩,
        Nat.mul_div_cancel' hD⟩
      rw [Nat.mul_div_cancel' hD]
      exact ⟨hl, hdm⟩
    · intro hm
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
      obtain ⟨hkK, hl, hd'⟩ := mem_filter.mp hk
      have hU : a * k ≤ hi := by
        simpa only [mul_comm] using (Nat.le_div_iff_mul_le ha0).mp (mem_Icc.mp hkK).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hU⟩, hd'⟩, dvd_mul_right _ _⟩
  have hInj : Set.InjOn (fun k : ℕ => a * k) (K : Set ℕ) := fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left ha0 h
  rw [← sum_filter, hImage, sum_image hInj, b22VaughanPhysicalIntervalSum]
  change (∑ k ∈ K, (g a (a * k) : ℂ)) =
    ((mobiusWeight n a * ∑ k ∈ K, b22VaughanRest n a k : ℝ) : ℂ)
  rw [mul_sum, Complex.ofReal_sum]
  exact sum_congr rfl fun k _ => by simp only [g, Nat.mul_div_cancel_left _ ha0]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanGoodIntervalBound

open Filter Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- The signed total of the original coefficients on one physical progression. -/
def b22VaughanSelectedInterval (n d lo hi : ℕ) (u : ℕ → ℕ → ℝ) (S : Finset ℕ) : ℂ :=
  ∑ m ∈ (Ioc lo hi).filter (fun m => d ∣ m), b22VaughanSelectedCoefficient n u S m

private theorem norm_b22VaughanSelectedCoefficient_raw_le {n m : ℕ} {D : ℝ}
    (hm : m ≤ n) (hD : 1 ≤ D) (hDiv : ∀ j ≤ n, (j.divisors.card : ℝ) ≤ D)
    (S : Finset ℕ) :
    ‖b22VaughanSelectedCoefficient n (b22VaughanRest n) S m‖ ≤ D ^ 4 * logBudget n := by
  let C := D ^ 2 * logBudget n
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_logBudget n))
  refine (norm_b22PhysicalQuotientCoefficient_le (r := 1)
    (by simpa only [one_mul] using hDiv m hm) hC ?_).trans_eq ?_
  · exact fun a ha => norm_b22AtomPhaseWeight_le ha hC
      (fun b hb => norm_b22VaughanRest_le (b22Atom_long_le hb) hD hDiv)
      (fun j => by by_cases h : j ∈ S <;> simp [h])
  · dsimp only [C]
    ring

private theorem b22BadPhysical_card_le_divisorPower {n : ℕ} {D : ℝ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (hDiv : (n.divisors.card : ℝ) ≤ D) :
    ((b22BadPhysicalSet n).card : ℝ) ≤ 4 * D ^ 2 * (n : ℝ) ^ (47 / 48 : ℝ) := by
  let Y := b22PhysicalCutoff n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans_le hn
  have hY : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast b22PhysicalCutoff_pos hn
  have hFrac : (Y : ℝ)⁻¹ ≤ 2 * (n : ℝ) ^ (-(1 / 48) : ℝ) := by
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hY).2 (b22PhysicalCutoff_rpow_le_two_mul hn)
  have hD2 : D + 1 ≤ 2 * D ^ 2 := by nlinarith only [hD, sq_nonneg (D - 1)]
  have hD3 : (n.divisors.card : ℝ) + 1 ≤ 2 * D ^ 2 := by linarith only [hDiv, hD2]
  refine (b22BadPhysicalSet_card_le hn).trans ?_
  change (n : ℝ) * ((n.divisors.card : ℝ) + 1) / (Y : ℝ) ≤ _
  rw [div_eq_mul_inv]
  calc
    _ ≤ (n : ℝ) * (2 * D ^ 2) * (2 * (n : ℝ) ^ (-(1 / 48) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD3 hn0.le)
        hFrac (inv_nonneg.mpr hY.le) (by positivity)
    _ = 4 * D ^ 2 * ((n : ℝ) ^ (-(1 / 48) : ℝ) * n) := by ring
    _ = _ := by
      rw [← Real.rpow_add_one hn0.ne', show -(1 / 48 : ℝ) + 1 = 47 / 48 by norm_num]

theorem norm_b22VaughanSelectedInterval_good_sub_raw_le {n d lo hi : ℕ} {D : ℝ}
    (hn : 1 ≤ n) (hhi : hi ≤ n) (hD : 1 ≤ D) (hDiv : ∀ j ≤ n, (j.divisors.card : ℝ) ≤ D)
    (S : Finset ℕ) :
    ‖b22VaughanSelectedInterval n d lo hi (b22GoodVaughanRest n) S -
      b22VaughanSelectedInterval n d lo hi (b22VaughanRest n) S‖ ≤
      4 * D ^ 6 * logBudget n * (n : ℝ) ^ (47 / 48 : ℝ) := by
  let I := (Ioc lo hi).filter (fun m => d ∣ m)
  let U (m : ℕ) := b22VaughanSelectedCoefficient n (b22VaughanRest n) S m
  let V (m : ℕ) := b22VaughanSelectedCoefficient n (b22GoodVaughanRest n) S m
  let B := I.filter (fun m => ¬b22GoodPhysical n m)
  let W := D ^ 4 * logBudget n
  have hW : 0 ≤ W := mul_nonneg (by positivity) (zero_le_one.trans (one_le_logBudget n))
  have hmI (m : ℕ) (hm : m ∈ I) : m ∈ Icc 1 n := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega, hu.trans hhi⟩
  have hSub : B ⊆ b22BadPhysicalSet n := fun m hm => mem_filter.mpr
    ⟨hmI m (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have hSplit : (∑ m ∈ I, V m) - (∑ m ∈ I, U m) = -∑ m ∈ B, U m := by
    have hFiltered : (∑ m ∈ B, -U m) =
        ∑ m ∈ I, if ¬b22GoodPhysical n m then -U m else 0 := by
      exact sum_filter (s := I) (p := fun m => ¬b22GoodPhysical n m) (f := fun m => -U m)
    rw [← sum_sub_distrib, ← sum_neg_distrib, hFiltered]
    refine sum_congr rfl fun m hm => ?_
    rw [show V m = if b22GoodPhysical n m then U m else 0 from
      b22VaughanSelectedCoefficient_good_eq_ite (mem_Icc.mp (hmI m hm)).2 S]
    by_cases hg : b22GoodPhysical n m <;> simp [hg]
  unfold b22VaughanSelectedInterval
  change ‖(∑ m ∈ I, V m) - (∑ m ∈ I, U m)‖ ≤ _
  rw [hSplit, norm_neg]
  calc
    _ ≤ ∑ m ∈ B, ‖U m‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ B, W := sum_le_sum fun m hm =>
      norm_b22VaughanSelectedCoefficient_raw_le (mem_Icc.mp (hmI m (mem_filter.mp hm).1)).2 hD hDiv S
    _ = (B.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((b22BadPhysicalSet n).card : ℝ) * W := mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card hSub) hW
    _ ≤ (4 * D ^ 2 * (n : ℝ) ^ (47 / 48 : ℝ)) * W :=
      mul_le_mul_of_nonneg_right (b22BadPhysical_card_le_divisorPower hn hD (hDiv n le_rfl)) hW
    _ = _ := by dsimp only [W]; ring

/-- The uniform one-sided saving also holds on the exact good physical
support used in the original Jacobi sheets. -/
theorem eventually_norm_b22VaughanSelectedInterval_good_le
    (hμ : B22UnweightedMoebiusLogBound) (T A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ {d lo hi : ℕ} {S : Finset ℕ},
      S ⊆ Ioc (edgeOne n) (edgeTwo n) → 0 < d → (d : ℝ) ≤ logBudget n ^ T → hi ≤ n →
      ‖b22VaughanSelectedInterval n d lo hi (b22GoodVaughanRest n) S‖ ≤ C * (n : ℝ) / logBudget n ^ A := by
  obtain ⟨C, hC, hRaw⟩ := eventually_abs_b22VaughanShortPhysicalIntervalSum_le hμ T A
  obtain ⟨B, hB, hDiv⟩ := divisor_envelope_of_pos (show (0 : ℝ) < 1 / 1152 by norm_num)
  refine ⟨C + 4 * B ^ 6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRaw,
    eventually_logBudget_pow_le_rpow (A + 1) (by norm_num : 0 < (1 / 192 : ℝ))]
    with n hn hR hLog
  intro d lo hi S hS hd hdT hhi
  let L := logBudget n
  let D := B * (n : ℝ) ^ (1 / 1152 : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hD : 1 ≤ D := hB.trans (le_mul_of_one_le_right (zero_le_one.trans hB)
    (Real.one_le_rpow hn1 (by norm_num)))
  have hL0 : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hD6 : D ^ (6 : ℕ) = B ^ (6 : ℕ) * (n : ℝ) ^ (1 / 192 : ℝ) := by
    dsimp only [D]
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    norm_num
  have hErr : ‖b22VaughanSelectedInterval n d lo hi (b22GoodVaughanRest n) S -
      b22VaughanSelectedInterval n d lo hi (b22VaughanRest n) S‖ ≤
      4 * B ^ 6 * (n : ℝ) / L ^ A := by
    refine (norm_b22VaughanSelectedInterval_good_sub_raw_le hn hhi hD
      (fun j hj => hDiv n j hn hj) S).trans ((le_div_iff₀ (pow_pos hL0 _)).2 ?_)
    change 4 * D ^ 6 * L * (n : ℝ) ^ (47 / 48 : ℝ) * L ^ A ≤ _
    calc
      _ = (4 * B ^ 6 * ((n : ℝ) ^ (47 / 48 : ℝ) * (n : ℝ) ^ (1 / 192 : ℝ))) * L ^ (A + 1) := by
        rw [hD6, pow_succ]
        ring
      _ ≤ (4 * B ^ 6 * ((n : ℝ) ^ (47 / 48 : ℝ) * (n : ℝ) ^ (1 / 192 : ℝ))) *
        (n : ℝ) ^ (1 / 192 : ℝ) := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = 4 * B ^ 6 * (n : ℝ) ^ (95 / 96 : ℝ) := by
        rw [mul_assoc (4 * B ^ 6), ← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 2
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_le hn1 (show (95 / 96 : ℝ) ≤ 1 by norm_num)))
        (by positivity)
  have hRawBound : ‖b22VaughanSelectedInterval n d lo hi (b22VaughanRest n) S‖ ≤ C * (n : ℝ) / L ^ A := by
    have hShort : S ⊆ Icc 1 (edgeTwo n) := fun a ha =>
      let h := mem_Ioc.mp (hS ha)
      mem_Icc.mpr ⟨by omega, h.2⟩
    rw [b22VaughanSelectedInterval, sum_b22VaughanSelectedCoefficient_raw_interval hn hhi hS,
      Complex.norm_real, Real.norm_eq_abs]
    exact hR hShort hd hdT hhi
  calc
    _ = ‖(b22VaughanSelectedInterval n d lo hi (b22GoodVaughanRest n) S -
        b22VaughanSelectedInterval n d lo hi (b22VaughanRest n) S) +
        b22VaughanSelectedInterval n d lo hi (b22VaughanRest n) S‖ := by rw [sub_add_cancel]
    _ ≤ 4 * B ^ 6 * (n : ℝ) / L ^ A + C * (n : ℝ) / L ^ A :=
      (norm_add_le _ _).trans (add_le_add hErr hRawBound)
    _ = _ := by change _ = (C + 4 * B ^ 6) * (n : ℝ) / L ^ A; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimePrincipalSelectedInterval

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

theorem b22VaughanSelectedInterval_eq_atoms (n d lo hi : ℕ) (u : ℕ → ℕ → ℝ) (S : Finset ℕ) :
    b22VaughanSelectedInterval n d lo hi u S =
      ∑ a ∈ atoms n .second, if a.physical ∈ Ioc lo hi ∧ d ∣ a.physical ∧ a.short ∈ S then
        (a.weight (u a.short) : ℂ) else 0 := by
  let T := atoms n .second
  let X := (Ioc lo hi).filter (fun x => d ∣ x)
  let W (a : Atom) := (a.weight (u a.short) : ℂ)
  calc
    _ = ∑ x ∈ X, ∑ a ∈ T, if a.physical = x then W a * (if a.short ∈ S then 1 else 0) else 0 := by
      unfold b22VaughanSelectedInterval
      refine sum_congr rfl fun x _ => ?_
      simp only [b22VaughanSelectedCoefficient, b22PhysicalQuotientCoefficient, one_mul, sum_filter,
        b22AtomPhaseWeight, T, W]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases hX : a.physical ∈ X
      · rw [sum_eq_single_of_mem a.physical hX]
        · have h := mem_filter.mp hX
          by_cases hS : a.short ∈ S <;> simp [h.1, h.2, hS, W]
        · intro x _ hx
          simp [Ne.symm hx]
      · have hN : ¬(a.physical ∈ Ioc lo hi ∧ d ∣ a.physical ∧ a.short ∈ S) := fun h =>
          hX (mem_filter.mpr ⟨h.1, h.2.1⟩)
        rw [ite_eq_right hN]
        refine sum_eq_zero fun x hx => ?_
        exact ite_eq_right (fun he : a.physical = x => hX (he.symm ▸ hx))

def b22PrincipalShortIndices (n : ℕ) (b : Atom) : Finset ℕ :=
  (Ioc (edgeOne n) (edgeTwo n)).filter fun a =>
    ¬((max a b.short : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min a b.short : ℝ))

theorem b22PrincipalShortIndices_subset (n : ℕ) (b : Atom) :
    b22PrincipalShortIndices n b ⊆ Ioc (edgeOne n) (edgeTwo n) := filter_subset _ _

theorem b22PrimePrincipalLeftMass_eq_selectedInterval {p : ℕ} [Fact p.Prime] (d i c : ℕ) (b : Atom) :
    (∑ a ∈ atoms (2 * p) .second,
      if ¬balancedShorts (2 * p) a b ∧ b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c then
        b22PrimeAtomSheetWeight p d i a else 0) =
    b22VaughanSelectedInterval (2 * p) d (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).1
      (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).2 (b22GoodVaughanRest (2 * p))
      (b22PrincipalShortIndices (2 * p) b) := by
  rw [b22VaughanSelectedInterval_eq_atoms]
  refine sum_congr rfl fun a ha => ?_
  have hShortLo : edgeOne (2 * p) < a.short :=
    (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
  have hShortHi := b22Atom_short_le_edgeTwo ha
  have hShort : a.short ∈ b22PrincipalShortIndices (2 * p) b ↔ ¬balancedShorts (2 * p) a b := by
    simp only [b22PrincipalShortIndices, mem_filter, mem_Ioc, hShortLo, hShortHi, true_and, balancedShorts]
  have hWin := mem_b22PrimeFixedCarryWindow_iff i c (b.physical : ZMod p) a.physical
  have hPhys := b22Atom_physical_mem_Icc ha
  let Q := ¬balancedShorts (2 * p) a b ∧ b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c
  let R := (i * p < a.physical ∧ a.physical < (i + 1) * p) ∧
    d ∣ a.physical ∧ b22InteriorPhysicalLower (2 * p) a.physical
  let S := a.physical ∈ Ioc (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).1
    (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).2 ∧
      d ∣ a.physical ∧ a.short ∈ b22PrincipalShortIndices (2 * p) b
  let W : ℂ := (a.weight (b22GoodVaughanRest (2 * p) a.short) : ℂ)
  change (if Q then (if R then W else 0) else 0) = if S then W else 0
  have hGate : Q ∧ R ↔ S := by
    dsimp only [Q, R, S]
    rw [hWin, hShort]
    tauto
  by_cases hQ : Q <;> by_cases hR : R <;> simp [hQ, hR, ← hGate]

/-- Fixing the right atom leaves exactly one of the signed Vaughan
intervals with a selected short-factor set. -/
theorem b22PrimePrincipalGateMass_eq_selectedIntervals {p : ℕ} [Fact p.Prime] (d i j c : ℕ) :
    b22PrimePrincipalGateMass p d i j c =
      ∑ b ∈ atoms (2 * p) .second, b22PrimeAtomSheetWeight p d j b *
        b22VaughanSelectedInterval (2 * p) d (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).1
          (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).2 (b22GoodVaughanRest (2 * p))
          (b22PrincipalShortIndices (2 * p) b) := by
  rw [b22PrimePrincipalGateMass, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← b22PrimePrincipalLeftMass_eq_selectedInterval, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : ¬balancedShorts (2 * p) a b ∧ b22PrimeCarry (a.physical : ZMod p) (b.physical : ZMod p) = c
  · rw [ite_eq_left h, ite_eq_left h]
    exact mul_comm _ _
  · simp only [ite_eq_right h, mul_zero]

end

end B22PrimeDenseNonzeroProof

end
