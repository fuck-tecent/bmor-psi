import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Group.Ultra
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P034
import Conjectures.QuantumProblems.SicAllDimensions.P040
import Conjectures.QuantumProblems.SicAllDimensions.P042

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private def fiveTermWordBadPoint (bs : List ℤ) (τ y y' : ℝ)
    (q : FiveTermIndex (letterWord bs) × (Fin 4 × (ℤ × ℤ))) : ℝ :=
  let s := ((q.1 : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
    (letterWord bs 1 0 : ℝ)
  let z := (q.2.2.1 : ℝ) + (q.2.2.2 : ℝ) * τ
  if q.2.1 = 0 then s + z else
    if q.2.1 = 1 then s + z - y else
      if q.2.1 = 2 then s + z - y' else
        s + fiveTermLatticeArgument (letterWord bs) τ ((q.1 : ℕ) : ℤ) q.2.2.1
private def fiveTermWordCrossingAvoids (bs : List ℤ) (τ y y' x : ℝ) : Prop :=
  ∀ m : FiveTermIndex (letterWord bs),
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) ≠ (n : ℝ) + (k : ℝ) * τ) ∧
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) + y ≠ (n : ℝ) + (k : ℝ) * τ) ∧
    (∀ n k : ℤ, x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) + y' ≠ (n : ℝ) + (k : ℝ) * τ) ∧
    (∀ k : ℤ, x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
      (letterWord bs 1 0 : ℝ) ≠
        fiveTermLatticeArgument (letterWord bs) τ ((m : ℕ) : ℤ) k)
private theorem fiveTermWordCrossingAvoids_of_not_mem (bs : List ℤ) (τ y y' x : ℝ)
    (hx : x ∉ Set.range (fiveTermWordBadPoint bs τ y y')) :
    fiveTermWordCrossingAvoids bs τ y y' x := by
  intro m
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k h
    apply hx
    refine ⟨(m, (0, (n, k))), ?_⟩
    dsimp [fiveTermWordBadPoint]
    linarith
  · intro n k h
    apply hx
    refine ⟨(m, (1, (n, k))), ?_⟩
    dsimp [fiveTermWordBadPoint]
    linarith
  · intro n k h
    apply hx
    refine ⟨(m, (2, (n, k))), ?_⟩
    dsimp [fiveTermWordBadPoint]
    linarith
  · intro k h
    apply hx
    refine ⟨(m, (3, (k, 0))), ?_⟩
    dsimp [fiveTermWordBadPoint]
    linarith
private theorem exists_fiveTermWord_avoiding_between (bs : List ℤ) (τ y y' a b : ℝ)
    (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ fiveTermWordCrossingAvoids bs τ y y' x ∧
      fiveTermWordCrossingAvoids bs τ y y'
        (x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ)) := by
  have hne : (Set.Ioo a b).Nonempty := ⟨(a + b) / 2, by constructor <;> linarith⟩
  let bad := Set.range (fiveTermWordBadPoint bs τ y y')
  let bad' := Set.range (fun q => fiveTermWordBadPoint bs τ y y' q -
    (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ))
  have hcount : (bad ∪ bad').Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨x, hxBad, hxI⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo hne
  have hxBad₁ : x ∉ bad := fun h => hxBad (Set.mem_union_left _ h)
  have hxBad₂ : x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ) ∉ bad := by
    intro ⟨q, hq⟩
    apply hxBad (Set.mem_union_right _ _)
    refine ⟨q, ?_⟩
    dsimp [bad']
    linarith
  exact ⟨x, hxI.1, hxI.2,
    fiveTermWordCrossingAvoids_of_not_mem bs τ y y' x hxBad₁,
    fiveTermWordCrossingAvoids_of_not_mem bs τ y y' _ hxBad₂⟩
private theorem fiveTermWordCrossingAvoids_regular (bs : List ℤ) (τ y y' x : ℝ)
    (havoid : fiveTermWordCrossingAvoids bs τ y y' x) :
    (∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ))) ∧
    (∀ m : FiveTermIndex (letterWord bs),
      IsRegularPeriodLatticeCrossing τ y'
        (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ))) := by
  constructor
  · intro m
    obtain ⟨hbase, hshift, _, hpole⟩ := havoid m
    refine ⟨⟨?_, ?_⟩, hpole⟩
    · rintro ⟨n, k, h⟩
      apply hbase n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
    · rintro ⟨n, k, h⟩
      apply hshift n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
  · intro m
    obtain ⟨hbase, _, hshift, _⟩ := havoid m
    refine ⟨?_, ?_⟩
    · rintro ⟨n, k, h⟩
      apply hbase n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
    · rintro ⟨n, k, h⟩
      apply hshift n k
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast] using h
private theorem fiveTermWord_crossed_beta_ne_grid {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (v₁ v₂ j : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂) :
    -((v₁ : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (letterWord bs 1 0 : ℝ) + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) ≠
      (j : ℝ) / (letterWord bs 1 0 : ℝ) := by
  let ε : ℝ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let c : ℝ := letterWord bs 1 0
  let N : ℝ := finiteDilogOrder (letterWord bs)
  let S : ℤ := fiveTermLatticeIndex (letterWord bs) v₁ v₂
  have hc : c ≠ 0 := by dsimp [c]; exact_mod_cast h.fixedPoint.lowerLeft_pos.ne'
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast (finiteDilogOrder_pos h.fixedPoint).ne'
  have hirrε : Irrational (ε - 1) := by
    have hc0 : (letterWord bs 1 0 : ℤ) ≠ 0 := h.fixedPoint.lowerLeft_pos.ne'
    have hi := (h.fixedPoint.irrational.intCast_mul hc0).intCast_add
      (letterWord bs 1 1 - 1)
    convert hi using 1
    dsimp [ε, fltDenominator]
    push_cast
    ring
  intro hj
  rw [fiveTermLatticeArgument_beta_eq h.fixedPoint] at hj
  have hmul := (div_eq_div_iff (mul_ne_zero hc hN) hc).1 hj
  have hEq : (ε - 1) * (S : ℝ) =
      ((j * (finiteDilogOrder (letterWord bs) : ℤ) : ℤ) : ℝ) := by
    have hcancel : c * ((ε - 1) * (S : ℝ)) = c * ((j : ℝ) * N) := by
      nlinarith [hmul]
    have hcancel' := mul_left_cancel₀ hc hcancel
    simpa only [N, Int.cast_mul, Int.cast_natCast] using hcancel'
  exact (hirrε.mul_intCast (by omega : S ≠ 0)).ne_int _ hEq
private theorem fiveTermWord_crossed_beta_data {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs)) :
    let ε := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let c : ℝ := letterWord bs 1 0
    let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    0 < β ∧ β ≤ (ε - 1) / c ∧ ∀ j : ℤ, β ≠ (j : ℝ) / c := by
  let ε : ℝ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let c : ℝ := letterWord bs 1 0
  let N : ℝ := finiteDilogOrder (letterWord bs)
  let S : ℤ := fiveTermLatticeIndex (letterWord bs) v₁ v₂
  let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
  let β := -((v₁ : ℝ) * ε / c + y)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast h.fixedPoint.lowerLeft_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast finiteDilogOrder_pos h.fixedPoint
  have hε : 0 < ε - 1 := sub_pos.mpr h.fixedPoint.one_lt_fltDenominator
  have hS : 0 < (S : ℝ) := by exact_mod_cast hv.1
  have hSle : (S : ℝ) ≤ N := by
    dsimp [S, N]
    exact_mod_cast hv.2
  have hβ : β = (ε - 1) * (S : ℝ) / (c * N) := fiveTermLatticeArgument_beta_eq h.fixedPoint v₁ v₂
  change 0 < β ∧ β ≤ (ε - 1) / c ∧ ∀ j : ℤ, β ≠ (j : ℝ) / c
  refine ⟨?_, ?_, ?_⟩
  · rw [hβ]
    exact div_pos (mul_pos hε hS) (mul_pos hc hN)
  · rw [hβ]
    apply (div_le_div_iff₀ (mul_pos hc hN) hc).2
    nlinarith [mul_nonneg (mul_nonneg hε.le hc.le) (sub_nonneg.mpr hSle)]
  · intro j
    exact fiveTermWord_crossed_beta_ne_grid h v₁ v₂ j hv.1
private theorem exists_fiveTermWord_crossed_line {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (v₁ v₂ : ℤ)
    (hv : 1 ≤ fiveTermLatticeIndex (letterWord bs) v₁ v₂ ∧
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ ≤ finiteDilogOrder (letterWord bs)) :
    let ε := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let c : ℝ := letterWord bs 1 0
    let N : ℝ := finiteDilogOrder (letterWord bs)
    let δ := (ε - 1) / c
    let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
    let β := -((v₁ : ℝ) * ε / c + y)
    ∃ (x : ℝ) (F : Finset ℤ),
      β < x ∧ x < β + δ / N ∧ x < ε / c ∧
      (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) ∧
      (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) ∧
      (∀ m : FiveTermIndex (letterWord bs),
        IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
          (x - ((m : ℕ) : ℝ) * ε / c)) ∧
      (∀ m : FiveTermIndex (letterWord bs),
        IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
          (x + δ - ((m : ℕ) : ℝ) * ε / c)) := by
  let ε : ℝ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let c : ℝ := letterWord bs 1 0
  let N : ℝ := finiteDilogOrder (letterWord bs)
  let δ : ℝ := (ε - 1) / c
  let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
  let y' := fiveTermShiftedParameter (letterWord bs) τ y
  let β := -((v₁ : ℝ) * ε / c + y)
  have hc : 0 < c := by dsimp [c]; exact_mod_cast h.fixedPoint.lowerLeft_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast finiteDilogOrder_pos h.fixedPoint
  have hε : 0 < ε - 1 := sub_pos.mpr h.fixedPoint.one_lt_fltDenominator
  obtain ⟨_, hβle, hβgrid⟩ := fiveTermWord_crossed_beta_data h v₁ v₂ hv
  have hβeps : β < ε / c := by
    have hδlt : δ < ε / c := by
      dsimp [δ]
      apply (div_lt_div_iff₀ hc hc).2
      nlinarith [hc]
    exact lt_of_le_of_lt hβle hδlt
  have hβnext : β < (⌈c * β⌉ : ℝ) / c := by
    have hceil : c * β ≤ (⌈c * β⌉ : ℝ) := Int.le_ceil _
    have hne : c * β ≠ (⌈c * β⌉ : ℝ) := by
      intro heq
      apply hβgrid ⌈c * β⌉
      apply (eq_div_iff hc.ne').2
      nlinarith [heq]
    exact (lt_div_iff₀ hc).2 (by nlinarith [lt_of_le_of_ne hceil hne])
  have hδN : 0 < δ / N := div_pos (div_pos hε hc) hN
  let b := min (β + δ / N) (min (ε / c) ((⌈c * β⌉ : ℝ) / c))
  have hβb : β < b := lt_min (by linarith) (lt_min hβeps hβnext)
  obtain ⟨x, hβx, hxb, havoid, havoidRight⟩ :=
    exists_fiveTermWord_avoiding_between bs τ y y' β b hβb
  let F : Finset ℤ := Finset.Ico 0 ⌈c * β⌉
  have hF : ∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β := by
    intro j
    change j ∈ Finset.Ico 0 ⌈c * β⌉ ↔ 0 ≤ j ∧ (j : ℝ) / c < β
    rw [Finset.mem_Ico, Int.lt_ceil]
    constructor
    · rintro ⟨hj0, hj⟩
      exact ⟨hj0, (div_lt_iff₀ hc).2 (by nlinarith [hj])⟩
    · rintro ⟨hj0, hj⟩
      exact ⟨hj0, (div_lt_iff₀ hc).1 hj |>.trans_eq (mul_comm β c)⟩
  have hstable : ∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β) := by
    intro j _
    constructor
    · intro hjx
      have hjcx : (j : ℝ) < x * c := (div_lt_iff₀ hc).1 hjx
      have hxceil : x * c < (⌈c * β⌉ : ℝ) := (lt_div_iff₀ hc).1
        (lt_of_lt_of_le hxb ((min_le_right _ _).trans (min_le_right _ _)))
      have hjceil : j < ⌈c * β⌉ := by exact_mod_cast lt_trans hjcx hxceil
      exact (div_lt_iff₀ hc).2 ((Int.lt_ceil.1 hjceil).trans_eq (mul_comm c β))
    · intro hjβ
      exact lt_trans hjβ hβx
  have hreg := (fiveTermWordCrossingAvoids_regular bs τ y y' x havoid).1
  have hregRight := (fiveTermWordCrossingAvoids_regular bs τ y y' (x + δ) havoidRight).1
  change ∃ (x : ℝ) (F : Finset ℤ), β < x ∧ x < β + δ / N ∧ x < ε / c ∧
    (∀ j : ℤ, j ∈ F ↔ 0 ≤ j ∧ (j : ℝ) / c < β) ∧
    (∀ j : ℤ, 0 ≤ j → ((j : ℝ) / c < x ↔ (j : ℝ) / c < β)) ∧
    (∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * ε / c)) ∧
    (∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x + δ - ((m : ℕ) : ℝ) * ε / c))
  exact ⟨x, F, hβx, lt_of_lt_of_le hxb (min_le_left _ _),
    lt_of_lt_of_le hxb ((min_le_right _ _).trans (min_le_left _ _)),
    hF, hstable, hreg, by simpa [δ, ε, c] using hregRight⟩
private theorem exists_fiveTermWord_regular_radius {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (y b : ℝ) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < b ∧
      IsRegularPeriodLatticeCrossing τ y r ∧ IsRegularPeriodLatticeCrossing τ y (-r) := by
  let bad := Set.range (fiveTermWordBadPoint bs τ y y)
  let badNeg := Set.range (fun q => -fiveTermWordBadPoint bs τ y y q)
  have hcount : (bad ∪ badNeg).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hne : (Set.Ioo (0 : ℝ) b).Nonempty := ⟨b / 2, by constructor <;> linarith⟩
  obtain ⟨r, hrBad, hrI⟩ := (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo hne
  have hrPlus : r ∉ bad := fun h => hrBad (Set.mem_union_left _ h)
  have hrMinus : -r ∉ bad := by
    intro ⟨q, hq⟩
    apply hrBad (Set.mem_union_right _ _)
    refine ⟨q, ?_⟩
    dsimp [badNeg] at hq ⊢
    linarith
  have hc : 0 < (letterWord bs 1 0).toNat := by
    have := h.fixedPoint.lowerLeft_pos
    omega
  let m : FiveTermIndex (letterWord bs) := ⟨0, hc⟩
  have hplus := (fiveTermWordCrossingAvoids_regular bs τ y y r
    (fiveTermWordCrossingAvoids_of_not_mem bs τ y y r hrPlus)).2 m
  have hminus := (fiveTermWordCrossingAvoids_regular bs τ y y (-r)
    (fiveTermWordCrossingAvoids_of_not_mem bs τ y y (-r) hrMinus)).2 m
  exact ⟨r, hrI.1, hrI.2, by simpa [m] using hplus, by simpa [m] using hminus⟩
private theorem fiveTermWord_line_shift (bs : List ℤ) (τ x t : ℝ) :
    ((x : ℂ) + t * I) +
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
          (letterWord bs 1 0 : ℂ) =
      ((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I := by
  rw [← ofReal_fltDenominator]
  push_cast
  ring
private theorem fiveTermWord_integral_telescope {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y x : ℝ)
    (hreg : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x - ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
          (letterWord bs 1 0 : ℝ)))
    (hregRight : ∀ m : FiveTermIndex (letterWord bs),
      IsFiveTermResidueCrossing (letterWord bs) τ ((m : ℕ) : ℤ) y
        (x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
          (letterWord bs 1 0 : ℝ) -
          ((m : ℕ) : ℝ) * fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
            (letterWord bs 1 0 : ℝ)))
    (hupper : (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (letterWord bs) ℓ w τ)
    (hlower : fiveTermLowerRate (letterWord bs) ℓ p w y τ < 0)
    (hw : Complex.exp (2 * Real.pi * I *
        ((w : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((w : ℂ) + (ℓ - 1) * (τ : ℂ))))
    (hy : Complex.exp (2 * Real.pi * I *
        ((y : ℂ) / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I * ((y : ℂ) + p * (τ : ℂ)))) :
    (∫ t : ℝ, fiveTermWordDifferenceSum bs ℓ p w y τ ((x : ℂ) + t * I) * I) =
      (∫ t : ℝ, fiveTermWordResidueSum bs ℓ p w y τ ((x : ℂ) + t * I) * I) -
        (∫ t : ℝ, fiveTermWordResidueSum bs ℓ p w y τ
          (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
            (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I) := by
  let L := fiveTermWordResidueSum bs ℓ p w y τ
  have hleft := integrable_fiveTermWordResidueSum h ℓ p w y x hreg hupper hlower
  have hright := integrable_fiveTermWordResidueSum h ℓ p w y
    (x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
      (letterWord bs 1 0 : ℝ)) hregRight hupper hlower
  have hrightShift : Integrable (fun t : ℝ => L (((x : ℂ) + t * I) +
      (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
        (letterWord bs 1 0 : ℂ))) volume := by
    convert hright using 1
    funext t
    exact congrArg L (fiveTermWord_line_shift bs τ x t)
  have hae := ae_fiveTermWordResidueSum_sub_shift_eq h ℓ p w y hw hy x
  calc
    _ = ∫ t : ℝ, (L ((x : ℂ) + t * I) -
        L (((x : ℂ) + t * I) +
          (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
            (letterWord bs 1 0 : ℂ))) * I := by
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      rw [ht]
    _ = _ := by
      simp_rw [sub_mul]
      rw [integral_sub (hleft.mul_const I) (hrightShift.mul_const I)]
      have heq : (∫ t : ℝ, L (((x : ℂ) + t * I) +
          (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) - 1) /
            (letterWord bs 1 0 : ℂ)) * I) =
          (∫ t : ℝ, L
            (((x + (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
              (letterWord bs 1 0 : ℝ) : ℝ) : ℂ) + t * I) * I) := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [fiveTermWord_line_shift bs τ x t]
      exact congrArg₂ (· - ·) rfl heq
private theorem fiveTermWord_crossed_prefactor_eq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) :
    ((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) /
        (((fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) - 1) =
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) /
        (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ) := by
  let ε : ℝ := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let s : ℝ := Real.sqrt ε
  let n : ℝ := Real.sqrt (finiteDilogOrder (letterWord bs))
  have hε : 1 < ε := h.fixedPoint.one_lt_fltDenominator
  have hs0 : s ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hn0 : n ≠ 0 := Real.sqrt_ne_zero'.mpr (by
    exact_mod_cast finiteDilogOrder_pos h.fixedPoint)
  have hsq : s ^ 2 = ε := Real.sq_sqrt (by linarith)
  have hrel : ε - 1 = n * s := by
    have hroot := sqrt_finiteDilogOrder_eq h.fixedPoint
    have hmul := congrArg (fun t : ℝ => t * s) hroot
    have hinv := mul_inv_cancel₀ hs0
    dsimp [s, n, ε] at *
    nlinarith [hmul]
  have heC : (ε : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (by linarith : 0 < ε - 1))
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  suffices heq : (ε : ℂ) / ((ε : ℂ) - 1) = (s : ℂ) / (n : ℂ) by
    simpa only [ε, s, n] using heq
  apply (div_eq_div_iff heC hnC).2
  have hsqC : (s : ℂ) ^ 2 = (ε : ℂ) := by exact_mod_cast hsq
  have hrelC : (ε : ℂ) - 1 = (n : ℂ) * s := by exact_mod_cast hrel
  calc
    (ε : ℂ) * n = (s : ℂ) ^ 2 * n := by rw [hsqC]
    _ = (s : ℂ) * ((ε : ℂ) - 1) := by rw [hrelC]; ring
private theorem fiveTermWord_normalize {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (A B S : ℂ)
    (heq : (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) * A / B =
      ((Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) /
        (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) * S) :
    (1 / (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) * S = A / B := by
  have hs0 : (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr h.fixedPoint.fltDenominator_pos)
  have hcancel :
      (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) * (A / B) =
        (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) *
          ((1 / (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) * S) := by
    calc
      _ = (Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) * A / B := by ring
      _ = ((Real.sqrt (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) : ℂ) /
        (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) * S := heq
      _ = _ := by ring
  exact (mul_left_cancel₀ hs0 hcancel).symm
theorem finiteDilogFiveTerm_letterWord_of_ne_zero_right {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    {u v : Fin 2 → ZMod (finiteDilogOrder (letterWord bs))}
    (hu : u ∈ finiteDilogGroup (letterWord bs)) (hv : v ∈ finiteDilogGroup (letterWord bs))
    (hv0 : v ≠ 0) :
    (1 / (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) *
        ∑ x : finiteDilogGroup (letterWord bs),
          fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) x u *
            (finiteDilogE (letterWord bs) τ x / finiteDilogEMinus (letterWord bs) τ (x + v)) =
      finiteDilogE (letterWord bs) τ (u + v) /
        (finiteDilogEMinus (letterWord bs) τ u * finiteDilogEMinus (letterWord bs) τ v) := by
  obtain ⟨u₁, u₂, v₁, v₂, huEq, hvEq, huBound, hvBound, huZero, huvZero⟩ :=
    exists_fiveTerm_positive_representatives h.fixedPoint hu hv hv0
  have hvNonzero : fiveTermCharacteristicResidue (letterWord bs) v₁ v₂ ≠ 0 := by
    simpa only [hvEq] using hv0
  have huZero' : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ = 0 →
      u₁ = 0 ∧ u₂ = 0 := by
    intro hz
    exact huZero (by simpa only [huEq] using hz)
  have huvZero' : fiveTermCharacteristicResidue (letterWord bs) (u₁ + v₁) (u₂ + v₂) = 0 →
      u₁ + v₁ = letterWord bs 0 0 - 1 ∧ u₂ + v₂ = letterWord bs 0 1 := by
    intro hz
    apply huvZero
    simpa only [fiveTermCharacteristicResidue_add, huEq, hvEq] using hz
  have huvPos : 0 < fiveTermLatticeIndex (letterWord bs) u₁ u₂ +
      fiveTermLatticeIndex (letterWord bs) v₁ v₂ := by omega
  obtain ⟨hupper, hlower⟩ :=
    fiveTermLatticeArgument_source_rates h.fixedPoint u₁ u₂ v₁ v₂ huBound.2 huvPos
  let w := fiveTermLatticeArgument (letterWord bs) τ u₁ u₂
  let y := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
  let y' := fiveTermShiftedParameter (letterWord bs) τ y
  obtain ⟨x, F, hβx, hxδ, hxε, hF, hstable, hreg, hregRight⟩ :=
    exists_fiveTermWord_crossed_line h v₁ v₂ hvBound
  have hw := fiveTermLatticeArgument_exp_div h.fixedPoint u₁ u₂
  have hy := fiveTermLatticeArgument_exp_div h.fixedPoint v₁ v₂
  have hbridge := fiveTermWord_integral_telescope h (u₁ + 1) v₁ w y x
    hreg hregRight hupper hlower (by simpa [w] using hw) hy
  have hstrip := integral_fiveTermWordResidueSum_of_crossed h
    u₁ u₂ v₁ v₂ huBound hvBound hvNonzero x F hβx hxδ hxε hF hstable hreg
  have hshift := integral_fiveTermWordDifferenceSum_of_crossed h
    u₁ u₂ v₁ v₂ huBound hvBound hvNonzero huZero' huvZero'
      x F hβx hxε hF hstable hreg
  obtain ⟨b, hb, hbsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset).1 (hstrip.and hshift)
  obtain ⟨r, hr0, hrb, hrplus, hrminus⟩ :=
    exists_fiveTermWord_regular_radius h y' b hb
  obtain ⟨hstripR, hshiftR⟩ := hbsub ⟨hr0, hrb⟩
  have hshiftR := hshiftR hrplus hrminus
  rw [← hbridge] at hstripR
  have hmain := hshiftR.symm.trans hstripR
  rw [fiveTermWord_crossed_prefactor_eq h] at hmain
  have hresult := fiveTermWord_normalize h _ _ _ hmain
  rw [fiveTermCharacteristicResidue_add, huEq, hvEq] at hresult
  exact hresult
theorem finiteDilogFiveTerm_letterWord {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))]
    {u v : Fin 2 → ZMod (finiteDilogOrder (letterWord bs))}
    (hu : u ∈ finiteDilogGroup (letterWord bs)) (hv : v ∈ finiteDilogGroup (letterWord bs))
    (huv : (u, v) ≠ (0, 0)) :
    (1 / (Real.sqrt (finiteDilogOrder (letterWord bs)) : ℂ)) *
        ∑ x : finiteDilogGroup (letterWord bs),
          fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs)) x u *
            (finiteDilogE (letterWord bs) τ x / finiteDilogEMinus (letterWord bs) τ (x + v)) =
      finiteDilogE (letterWord bs) τ (u + v) /
        (finiteDilogEMinus (letterWord bs) τ u * finiteDilogEMinus (letterWord bs) τ v) := by
  by_cases hv0 : v = 0
  · subst v
    have hu0 : u ≠ 0 := by
      intro hz
      exact huv (by simp [hz])
    let M := fixedMetricGroup (letterWord bs) (finiteDilogOrder (letterWord bs))
      (det_sub_one_eq_neg_finiteDilogOrder h.fixedPoint)
    let E : finiteDilogGroup (letterWord bs) → ℂ := fun x => finiteDilogE (letterWord bs) τ x
    let Fm : finiteDilogGroup (letterWord bs) → ℂ :=
      fun x => finiteDilogEMinus (letterWord bs) τ x
    have hzero := M.fiveTerm_zero_right (E := E) (Fm := Fm)
      (by
        intro x
        simpa only [M, E, Fm, fixedMetricGroup_gaussian, AddSubgroup.coe_neg] using
          finiteDilogE_mul_EMinus_neg h.fixedPoint x.property)
      (by
        intro x hx
        exact finiteDilogEMinus_of_ne_zero h.fixedPoint
          (fun hz => hx (Subtype.ext hz)))
      (by
        simpa only [M, E, fixedMetricGroup_sqrtCard, AddSubgroup.coe_zero] using
          finiteDilogE_zero_sq h.fixedPoint)
      (u := ⟨u, hu⟩) (fun hz => hu0 (congrArg Subtype.val hz))
    simpa only [M, E, Fm, fixedMetricGroup_sqrtCard, fixedMetricGroup_bichar,
      inv_eq_one_div, AddSubgroup.coe_add, AddSubgroup.coe_zero, add_zero] using hzero
  · exact finiteDilogFiveTerm_letterWord_of_ne_zero_right h hu hv hv0
end SIC
end
end

section
noncomputable section
open Complex
open scoped MatrixGroups
namespace SIC
def FiniteDilogFiveTerm (A : SL(2, ℤ)) (τ : ℝ) [NeZero (finiteDilogOrder A)] : Prop :=
  ∀ u ∈ finiteDilogGroup A, ∀ v ∈ finiteDilogGroup A, (u, v) ≠ (0, 0) →
    (1 / (Real.sqrt (finiteDilogOrder A) : ℂ)) *
        ∑ x : finiteDilogGroup A,
          fixedBicharacter A (finiteDilogOrder A) x u *
            (finiteDilogE A τ x / finiteDilogEMinus A τ (x + v)) =
      finiteDilogE A τ (u + v) / (finiteDilogEMinus A τ u * finiteDilogEMinus A τ v)
private theorem finiteDilog_reflection_metric {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) [NeZero (finiteDilogOrder A)]
    (x : finiteDilogGroup A) :
    finiteDilogE A τ x * finiteDilogEMinus A τ (-x) =
      ((fixedMetricGroup A (finiteDilogOrder A)
        (det_sub_one_eq_neg_finiteDilogOrder h)).gaussian x)⁻¹ := by
  simpa only [fixedMetricGroup_gaussian, AddSubgroup.coe_neg] using
    finiteDilogE_mul_EMinus_neg h x.property
private theorem finiteDilog_EMinus_metric {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) [NeZero (finiteDilogOrder A)]
    {x : finiteDilogGroup A} (hx : x ≠ 0) :
    finiteDilogEMinus A τ x = finiteDilogE A τ x := by
  exact finiteDilogEMinus_of_ne_zero h (fun hz => hx (Subtype.ext hz))
private theorem finiteDilog_zero_sq_metric {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) [NeZero (finiteDilogOrder A)] :
    finiteDilogE A τ (0 : finiteDilogGroup A) ^ 2 =
      (fixedMetricGroup A (finiteDilogOrder A)
        (det_sub_one_eq_neg_finiteDilogOrder h)).sqrtCard *
          finiteDilogE A τ 0 + 1 := by
  simpa only [fixedMetricGroup_sqrtCard, AddSubgroup.coe_zero] using
    finiteDilogE_zero_sq h
def finiteDilogFiniteQuantum {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ)
    [NeZero (finiteDilogOrder A)] (hfive : FiniteDilogFiveTerm A τ) :
    FiniteQuantumDilog (fixedMetricGroup A (finiteDilogOrder A)
      (det_sub_one_eq_neg_finiteDilogOrder h)) :=
  FiniteQuantumDilog.ofFiveTerm _ (fun x => finiteDilogE A τ x)
    (fun x => finiteDilogEMinus A τ x)
    (by
      intro x
      exact finiteDilog_reflection_metric h x)
    (by
      intro x hx
      exact finiteDilog_EMinus_metric h hx)
    (by
      exact finiteDilog_zero_sq_metric h)
    (by
      intro u v hv
      have huv : ((u : Fin 2 → ZMod (finiteDilogOrder A)),
          (v : Fin 2 → ZMod (finiteDilogOrder A))) ≠ (0, 0) := by
        intro heq
        exact hv (Subtype.ext (congrArg Prod.snd heq))
      simpa only [fixedMetricGroup_sqrtCard, fixedMetricGroup_bichar,
        inv_eq_one_div, AddSubgroup.coe_add] using
          hfive u u.property v v.property huv)
theorem IsLetterWordFixedPoint.finiteDilogFiveTerm {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) [NeZero (finiteDilogOrder (letterWord bs))] :
    FiniteDilogFiveTerm (letterWord bs) τ := by
  intro u hu v hv huv
  exact finiteDilogFiveTerm_letterWord h hu hv huv
private theorem finiteDilogFiveTerm_sum_conj {A : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint A τ) [NeZero (finiteDilogOrder A)]
    (R : SL(2, ℤ)) (hR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    [NeZero (finiteDilogOrder (R * A * R⁻¹))] (u v : finiteDilogGroup A) :
    (∑ x : finiteDilogGroup A,
      fixedBicharacter A (finiteDilogOrder A) x u *
        (finiteDilogE A τ x / finiteDilogEMinus A τ (x + v))) =
    ∑ y : finiteDilogGroup (R * A * R⁻¹),
      fixedBicharacter (R * A * R⁻¹) (finiteDilogOrder (R * A * R⁻¹)) y
        (finiteDilogGroup_conjAddEquiv A R u) *
        (finiteDilogE (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ) y /
          finiteDilogEMinus (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (y + finiteDilogGroup_conjAddEquiv A R v)) := by
  let e := finiteDilogGroup_conjAddEquiv A R
  apply Fintype.sum_equiv e
  intro x
  have hm := finiteDilogEMinus_conj h R hR (x + v)
  have he := finiteDilogE_conj h R hR x
  have hb := finiteDilogGroup_conj_bichar A R x u
  convert congrArg₂ (fun a b : ℂ => a * b) hb.symm
    (congrArg₂ (fun a b : ℂ => a / b) he.symm hm.symm) using 1;
    simp only [e, map_add, AddSubgroup.coe_add]; rfl
theorem FiniteDilogFiveTerm.of_conj {A : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint A τ)
    [NeZero (finiteDilogOrder A)] (R : SL(2, ℤ)) (hR : 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    [NeZero (finiteDilogOrder (R * A * R⁻¹))]
    (hfive : FiniteDilogFiveTerm (R * A * R⁻¹) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) :
    FiniteDilogFiveTerm A τ := by
  intro u hu v hv huv
  let e := finiteDilogGroup_conjAddEquiv A R
  let U : finiteDilogGroup A := ⟨u, hu⟩
  let V : finiteDilogGroup A := ⟨v, hv⟩
  have hpair : (((e U : finiteDilogGroup (R * A * R⁻¹)) :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹))),
      ((e V : finiteDilogGroup (R * A * R⁻¹)) :
        Fin 2 → ZMod (finiteDilogOrder (R * A * R⁻¹)))) ≠ (0, 0) := by
    intro hz
    have hU0 : e U = 0 := Subtype.ext (congrArg Prod.fst hz)
    have hV0 : e V = 0 := Subtype.ext (congrArg Prod.snd hz)
    have hu0 : U = 0 := e.injective (by simpa using hU0)
    have hv0 : V = 0 := e.injective (by simpa using hV0)
    exact huv (by simpa only [U, V, hu0, hv0] using
      (show (((U : Fin 2 → ZMod (finiteDilogOrder A))),
        ((V : Fin 2 → ZMod (finiteDilogOrder A)))) = (0, 0) by simp [hu0, hv0]))
  have hsum := finiteDilogFiveTerm_sum_conj h R hR U V
  have hright := hfive (e U) (e U).property (e V) (e V).property hpair
  have hsqrt : (1 / (Real.sqrt (finiteDilogOrder (R * A * R⁻¹)) : ℂ)) =
      (1 / (Real.sqrt (finiteDilogOrder A) : ℂ)) := by
    rw [finiteDilogOrder_conj]
  rw [hsqrt, ← hsum] at hright
  have hnum := finiteDilogE_conj h R hR (U + V)
  have hdenU := finiteDilogEMinus_conj h R hR U
  have hdenV := finiteDilogEMinus_conj h R hR V
  simp only [← AddSubgroup.coe_add, ← map_add] at hright
  rw [hnum, hdenU, hdenV] at hright
  simpa only [U, V, AddSubgroup.coe_add] using hright
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
namespace PseudolatticeBasis.IsPeriod
variable (h : B.IsPeriod ε)
def residue (x : K) : Fin 2 → ZMod (finiteDilogOrder h.matrix) :=
  fun i => ((⌊(finiteDilogOrder h.matrix : ℚ) * B.characteristic x i⌋ : ℤ) : ZMod _)
theorem isIntegralIndex_order_mul_characteristic {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    IsIntegralIndex (fun i => (finiteDilogOrder h.matrix : ℚ) * B.characteristic x i) := by
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) - 1
  let r := B.characteristic x
  obtain ⟨k₀, hk₀⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) 0
  obtain ⟨k₁, hk₁⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) 1
  have h₀ : (M 0 0 : ℚ) * r 0 + (M 0 1 : ℚ) * r 1 = k₀ := by
    simp only [M, r, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply] at hk₀ ⊢
    push_cast at hk₀ ⊢
    linear_combination hk₀
  have h₁ : (M 1 0 : ℚ) * r 0 + (M 1 1 : ℚ) * r 1 = k₁ := by
    simp only [M, r, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply] at hk₁ ⊢
    push_cast at hk₁ ⊢
    linear_combination hk₁
  have hdet : (M 0 0 : ℚ) * M 1 1 - (M 0 1 : ℚ) * M 1 0 =
      -(finiteDilogOrder h.matrix : ℚ) := by
    have hd := det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  intro i
  fin_cases i
  · refine ⟨-(M 1 1 * k₀) + M 0 1 * k₁, ?_⟩
    dsimp only
    push_cast
    linear_combination (M 0 1 : ℚ) * h₁ - (M 1 1 : ℚ) * h₀ + r 0 * hdet
  · refine ⟨M 1 0 * k₀ - M 0 0 * k₁, ?_⟩
    dsimp only
    push_cast
    linear_combination (M 1 0 : ℚ) * h₀ - (M 0 0 : ℚ) * h₁ + r 1 * hdet
theorem isIntegralIndex_zmodCharacteristic_residue_sub {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) :
    IsIntegralIndex
      (zmodCharacteristic (finiteDilogOrder h.matrix) (h.residue x) - B.characteristic x) := by
  let N := finiteDilogOrder h.matrix
  have : NeZero N := finiteDilogOrder_neZero h.isAttractiveFixedPoint
  choose k hk using h.isIntegralIndex_order_mul_characteristic hx
  have hres : h.residue x = fun i => (k i : ZMod N) := by
    funext i
    simp only [residue]
    have hki := hk i
    change (N : ℚ) * B.characteristic x i = (k i : ℚ) at hki
    rw [hki, Int.floor_intCast]
  have hq : (fun i => (k i : ℚ) / N) = B.characteristic x := by
    funext i
    have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hki := hk i
    change (N : ℚ) * B.characteristic x i = (k i : ℚ) at hki
    simp only [← hki]
    field_simp
  simpa only [hres, hq] using isIntegralIndex_zmodCharacteristic_intCast_sub N k
theorem residue_mem {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    h.residue x ∈ finiteDilogGroup h.matrix := by
  apply (mem_finiteDilogGroup_iff h.isAttractiveFixedPoint _).mpr
  exact mem_gammaSubgroup_of_isIntegralIndex_sub
    (h.isIntegralIndex_zmodCharacteristic_residue_sub hx)
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx)
@[simp]
theorem residue_zero : h.residue 0 = 0 := by
  funext i
  simp [residue]
theorem residue_add {x y : K} (hx : (ε - 1) * x ∈ B.submodule) (hy : (ε - 1) * y ∈ B.submodule) :
    h.residue (x + y) = h.residue x + h.residue y := by
  funext i
  obtain ⟨a, ha⟩ := h.isIntegralIndex_order_mul_characteristic hx i
  obtain ⟨b, hb⟩ := h.isIntegralIndex_order_mul_characteristic hy i
  change (finiteDilogOrder h.matrix : ℚ) * B.characteristic x i = (a : ℚ) at ha
  change (finiteDilogOrder h.matrix : ℚ) * B.characteristic y i = (b : ℚ) at hb
  simp only [residue, Pi.add_apply, B.characteristic_add, mul_add]
  rw [ha, hb, ← Int.cast_add, Int.floor_intCast]
  simp
theorem residue_neg {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    h.residue (-x) = -h.residue x := by
  funext i
  obtain ⟨a, ha⟩ := h.isIntegralIndex_order_mul_characteristic hx i
  change (finiteDilogOrder h.matrix : ℚ) * B.characteristic x i = (a : ℚ) at ha
  simp only [residue, Pi.neg_apply, B.characteristic_neg, mul_neg]
  rw [ha, ← Int.cast_neg, Int.floor_intCast]
  simp
theorem residue_eq_zero_iff {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    h.residue x = 0 ↔ x ∈ B.submodule := by
  rw [← B.isIntegralIndex_characteristic_iff]
  have : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  exact ((isIntegralIndex_zmodCharacteristic_iff _ (h.residue x)).symm).trans
    (isIntegralIndex_iff_of_isIntegralIndex_sub
      (h.isIntegralIndex_zmodCharacteristic_residue_sub hx))
theorem residue_eq_iff {x y : K} (hx : (ε - 1) * x ∈ B.submodule)
    (hy : (ε - 1) * y ∈ B.submodule) :
    h.residue x = h.residue y ↔ x - y ∈ B.submodule := by
  have hsub : (ε - 1) * (x - y) ∈ B.submodule := by
    simpa only [mul_sub] using B.submodule.sub_mem hx hy
  have hneg : (ε - 1) * (-y) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hy
  have hr : h.residue (x - y) = h.residue x - h.residue y := by
    rw [sub_eq_add_neg, h.residue_add hx hneg, h.residue_neg hy, sub_eq_add_neg]
  rw [← h.residue_eq_zero_iff hsub, hr, sub_eq_zero]
theorem exists_residue_eq {y : Fin 2 → ZMod (finiteDilogOrder h.matrix)}
    (hy : y ∈ finiteDilogGroup h.matrix) :
    ∃ x : K, (ε - 1) * x ∈ B.submodule ∧ h.residue x = y := by
  let r := zmodCharacteristic (finiteDilogOrder h.matrix) y
  let x := B.scale * fracSymplecticFormRat r B.tau
  have hc : B.characteristic x = r := B.characteristic_scale_fracSymplecticFormRat r
  have hx : (ε - 1) * x ∈ B.submodule := by
    apply (h.mem_gammaSubgroup_characteristic_iff x).mp
    rw [hc]
    exact (mem_finiteDilogGroup_iff h.isAttractiveFixedPoint y).mp hy
  refine ⟨x, hx, ?_⟩
  have : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  apply eq_of_isIntegralIndex_zmodCharacteristic_sub (finiteDilogOrder h.matrix)
  simpa only [hc, r] using h.isIntegralIndex_zmodCharacteristic_residue_sub hx
end PseudolatticeBasis.IsPeriod
variable (h : B.IsPeriod ε)
theorem pseudolatticeDilog_eq_finiteDilogE {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    pseudolatticeDilog h x = finiteDilogE h.matrix B.beta (h.residue x) := by
  exact (finiteDilogValue_congr h.isAttractiveFixedPoint
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx)
    (h.isIntegralIndex_zmodCharacteristic_residue_sub hx)).symm
theorem pseudolatticeGaussian_eq_fixedGaussian {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    pseudolatticeGaussian h x =
      fixedGaussian h.matrix (finiteDilogOrder h.matrix) (h.residue x) := by
  let r := B.characteristic x
  let t := zmodCharacteristic (finiteDilogOrder h.matrix) (h.residue x)
  have he : IsIntegralIndex (t - r) := h.isIntegralIndex_zmodCharacteristic_residue_sub hx
  have hindex : r + (t - r) = t := by abel
  change thetaCharacter r _ = thetaCharacter t _
  rw [← hindex, thetaCharacter_add_of_isIntegralIndex h.matrix
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) he]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
namespace PseudolatticeBasis
def torsionLattice (B : PseudolatticeBasis F) (ε : K) : Submodule ℤ K :=
  B.submodule.comap (LinearMap.mulLeft ℤ (ε - 1))
theorem torsionLattice_mono {B B' : PseudolatticeBasis F} {ε : K}
    (hle : B.submodule ≤ B'.submodule) : B.torsionLattice ε ≤ B'.torsionLattice ε := by
  exact Submodule.comap_mono hle
theorem mul_mem_torsionLattice {B B₀ : PseudolatticeBasis F} {ε α : K}
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z) {x : K}
    (hx : x ∈ B₀.torsionLattice ε) : α * x ∈ B.torsionLattice ε := by
  apply (hI _).2
  refine ⟨(ε - 1) * x, hx, ?_⟩
  change (ε - 1) * (α * x) = α * ((ε - 1) * x)
  ring
private def torsionMulEquiv {B B₀ : PseudolatticeBasis F} {ε α : K} (hα : α ≠ 0)
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z) :
    B₀.torsionLattice ε ≃+ B.torsionLattice ε := by
  have hback {y : K} (hy : y ∈ B.torsionLattice ε) :
      α⁻¹ * y ∈ B₀.torsionLattice ε := by
    obtain ⟨z, hz, heq⟩ := (hI _).1 hy
    change (ε - 1) * y = α * z at heq
    change (ε - 1) * (α⁻¹ * y) ∈ B₀.submodule
    have heq' : (ε - 1) * (α⁻¹ * y) = z := by
      calc
        (ε - 1) * (α⁻¹ * y) = α⁻¹ * ((ε - 1) * y) := by ring
        _ = z := by rw [heq]; simp [hα]
    rw [heq']
    exact hz
  refine {
    toFun := fun x => ⟨α * x, mul_mem_torsionLattice hI x.2⟩
    invFun := fun y => ⟨α⁻¹ * y, hback y.2⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
  }
  · intro x
    apply Subtype.ext
    change α⁻¹ * (α * (x : K)) = x
    simp [hα]
  · intro y
    apply Subtype.ext
    change α * (α⁻¹ * (y : K)) = y
    simp [hα]
  · intro x y
    apply Subtype.ext
    exact mul_add α (x : K) y
namespace IsPeriod
variable {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε)
theorem sub_one_sq :
    (ε - 1) ^ 2 = (finiteDilogOrder h.matrix : K) * ε := by
  apply (realEmbeddingAt K F.place).injective
  simpa only [map_pow, map_sub, map_one, map_mul, map_natCast,
    ← h.fltDenominator_matrix] using
    h.isAttractiveFixedPoint.denominator_sub_one_sq
theorem pow_sub_one_mul_mem (h : B.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) (n : ℕ) :
    (ε ^ n - 1) * x ∈ B.submodule := by
  induction n with
  | zero => simp
  | succ n ih =>
      have heq : (ε ^ (n + 1) - 1) * x =
          ε * ((ε ^ n - 1) * x) + (ε - 1) * x := by
        ring
      rw [heq]
      exact B.submodule.add_mem (h.mul_mem ih) hx
def residueHom : B.torsionLattice ε →+ finiteDilogGroup h.matrix :=
  AddMonoidHom.mk' (fun x => ⟨h.residue x, h.residue_mem x.2⟩) (fun x y => by
    apply Subtype.ext
    exact h.residue_add x.2 y.2)
theorem coe_residueHom (x : B.torsionLattice ε) :
    (h.residueHom x : Fin 2 → ZMod (finiteDilogOrder h.matrix)) = h.residue x :=
  rfl
theorem residueHom_surjective : Function.Surjective h.residueHom := by
  intro y
  obtain ⟨x, hx, hxy⟩ := h.exists_residue_eq y.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
theorem residueHom_eq_zero_iff (x : B.torsionLattice ε) :
    h.residueHom x = 0 ↔ (x : K) ∈ B.submodule := by
  rw [← h.residue_eq_zero_iff x.2]
  exact Subtype.ext_iff
theorem residueHom_nsmul_eq_zero_iff (x : B.torsionLattice ε) (n : ℕ) :
    n • h.residueHom x = 0 ↔ (n : K) * (x : K) ∈ B.submodule := by
  rw [← map_nsmul, h.residueHom_eq_zero_iff]
  simp only [Submodule.coe_smul_of_tower, nsmul_eq_mul]
theorem finiteDilogOrder_eq {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε) :
    finiteDilogOrder h.matrix = finiteDilogOrder h'.matrix := by
  have hh := cast_finiteDilogOrder_eq h.isAttractiveFixedPoint
  have hh' := cast_finiteDilogOrder_eq h'.isAttractiveFixedPoint
  rw [h.fltDenominator_matrix] at hh
  rw [h'.fltDenominator_matrix] at hh'
  exact_mod_cast hh.trans hh'.symm
private def descendResidueHom {G : Type*} [AddGroup G] (f : B.torsionLattice ε →+ G)
    (hf : ∀ x : B.torsionLattice ε, (x : K) ∈ B.submodule → f x = 0) :
    finiteDilogGroup h.matrix →+ G :=
  h.residueHom.liftOfSurjective h.residueHom_surjective ⟨f, by
    intro x hx
    exact AddMonoidHom.mem_ker.mpr
      (hf x ((h.residueHom_eq_zero_iff x).mp (AddMonoidHom.mem_ker.mp hx)))⟩
private theorem descendResidueHom_apply {G : Type*} [AddGroup G]
    (f : B.torsionLattice ε →+ G)
    (hf : ∀ x : B.torsionLattice ε, (x : K) ∈ B.submodule → f x = 0)
    (x : B.torsionLattice ε) : h.descendResidueHom f hf (h.residueHom x) = f x := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
private def residueEquiv {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε)
    (e : B₀.torsionLattice ε ≃+ B.torsionLattice ε)
    (he : ∀ x : B₀.torsionLattice ε,
      (x : K) ∈ B₀.submodule ↔ ((e x : B.torsionLattice ε) : K) ∈ B.submodule) :
    finiteDilogGroup h₀.matrix ≃+ finiteDilogGroup h.matrix := by
  let f := h₀.descendResidueHom (h.residueHom.comp e.toAddMonoidHom)
    (fun x hx => (h.residueHom_eq_zero_iff (e x)).2 ((he x).1 hx))
  let g := h.descendResidueHom (h₀.residueHom.comp e.symm.toAddMonoidHom)
    (fun y hy => (h₀.residueHom_eq_zero_iff (e.symm y)).2 <|
      (he (e.symm y)).2 (by simpa using hy))
  refine {
    toFun := f
    invFun := g
    left_inv := ?_
    right_inv := ?_
    map_add' := f.map_add
  }
  · intro a
    obtain ⟨x, rfl⟩ := h₀.residueHom_surjective a
    rw [show f (h₀.residueHom x) = h.residueHom (e x) from
      h₀.descendResidueHom_apply _ _ x]
    rw [show g (h.residueHom (e x)) = h₀.residueHom (e.symm (e x)) from
      h.descendResidueHom_apply _ _ (e x), e.symm_apply_apply]
  · intro a
    obtain ⟨y, rfl⟩ := h.residueHom_surjective a
    rw [show g (h.residueHom y) = h₀.residueHom (e.symm y) from
      h.descendResidueHom_apply _ _ y]
    rw [show f (h₀.residueHom (e.symm y)) = h.residueHom (e (e.symm y)) from
      h₀.descendResidueHom_apply _ _ (e.symm y), e.apply_symm_apply]
private theorem residueEquiv_residueHom {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε)
    (e : B₀.torsionLattice ε ≃+ B.torsionLattice ε)
    (he : ∀ x : B₀.torsionLattice ε,
      (x : K) ∈ B₀.submodule ↔ ((e x : B.torsionLattice ε) : K) ∈ B.submodule)
    (x : B₀.torsionLattice ε) :
    h.residueEquiv h₀ e he (h₀.residueHom x) = h.residueHom (e x) := by
  simp only [residueEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  exact h₀.descendResidueHom_apply
    (h.residueHom.comp e.toAddMonoidHom)
    (fun x hx => (h.residueHom_eq_zero_iff (e x)).2 ((he x).1 hx)) x
def inclusionHom {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule) : finiteDilogGroup h.matrix →+ finiteDilogGroup h'.matrix :=
  h.descendResidueHom
    (h'.residueHom.comp (Submodule.inclusion (torsionLattice_mono hle)).toAddMonoidHom)
    (fun x hx => (h'.residueHom_eq_zero_iff
      (Submodule.inclusion (torsionLattice_mono hle) x)).2 (hle hx))
theorem inclusionHom_residueHom {B' : PseudolatticeBasis F} (h' : B'.IsPeriod ε)
    (hle : B.submodule ≤ B'.submodule) (x : B.torsionLattice ε) :
    h.inclusionHom h' hle (h.residueHom x) =
      h'.residueHom (Submodule.inclusion (torsionLattice_mono hle) x) := by
  exact h.descendResidueHom_apply _ _ x
def smulEquiv {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε) {α : K} (hα : α ≠ 0)
    (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z) :
    finiteDilogGroup h₀.matrix ≃+ finiteDilogGroup h.matrix := by
  apply h.residueEquiv h₀ (torsionMulEquiv hα hI)
  intro x
  change (x : K) ∈ B₀.submodule ↔ α * (x : K) ∈ B.submodule
  constructor
  · intro hx
    exact (hI _).2 ⟨x, hx, rfl⟩
  · intro hx
    obtain ⟨z, hz, heq⟩ := (hI _).1 hx
    have hzx : z = (x : K) := by
      apply mul_left_cancel₀ hα
      exact heq.symm
    rwa [hzx] at hz
theorem smulEquiv_residueHom {B₀ : PseudolatticeBasis F} (h₀ : B₀.IsPeriod ε) {α : K}
    (hα : α ≠ 0) (hI : ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z)
    (x : B₀.torsionLattice ε) :
    h.smulEquiv h₀ hα hI (h₀.residueHom x) =
      h.residueHom ⟨α * x, mul_mem_torsionLattice hI x.2⟩ := by
  unfold smulEquiv
  rw [h.residueEquiv_residueHom]
  rfl
def inducedChar (Ψ : AddChar K ℂ) (hΨ : ∀ x ∈ B.submodule, Ψ x = 1) :
    AddChar (finiteDilogGroup h.matrix) ℂ :=
  (Units.coeHom ℂ).compAddChar
    (AddChar.toAddMonoidHomEquiv.symm <|
      h.descendResidueHom
        ((AddChar.toMonoidHomEquiv.symm Ψ.toMonoidHom.toHomUnits).toAddMonoidHom.comp
          (Submodule.subtype (B.torsionLattice ε)).toAddMonoidHom)
        (fun x hx => by
          change Ψ.toMonoidHom.toHomUnits (Multiplicative.ofAdd (x : K)) = (1 : ℂˣ)
          apply Units.ext
          exact hΨ x hx))
theorem inducedChar_residueHom (Ψ : AddChar K ℂ) (hΨ : ∀ x ∈ B.submodule, Ψ x = 1)
    (x : B.torsionLattice ε) : h.inducedChar Ψ hΨ (h.residueHom x) = Ψ x := by
  simp only [inducedChar, MonoidHom.coe_compAddChar, Function.comp_apply,
    AddChar.toAddMonoidHomEquiv_symm_apply]
  rw [h.descendResidueHom_apply]
  rfl
theorem inducedChar_compAddMonoidHom_inclusionHom {B' : PseudolatticeBasis F}
    (h' : B'.IsPeriod ε) (hle : B.submodule ≤ B'.submodule) (Ψ : AddChar K ℂ)
    (hΨ' : ∀ x ∈ B'.submodule, Ψ x = 1) :
    (h'.inducedChar Ψ hΨ').compAddMonoidHom (h.inclusionHom h' hle) =
      h.inducedChar Ψ (fun x hx => hΨ' x (hle hx)) := by
  apply AddChar.ext
  intro y
  obtain ⟨x, rfl⟩ := h.residueHom_surjective y
  rw [AddChar.compAddMonoidHom_apply, h.inclusionHom_residueHom,
    h'.inducedChar_residueHom, h.inducedChar_residueHom]
  rfl
end IsPeriod
end PseudolatticeBasis
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
namespace PseudolatticeBasis.IsPeriod
theorem finiteDilogFiveTerm (h : B.IsPeriod ε) [NeZero (finiteDilogOrder h.matrix)] :
    FiniteDilogFiveTerm h.matrix B.beta := by
  obtain ⟨R, bs, hne, htwo, hjR, hconj, hfixed⟩ := h.exists_letterWord_conj
  let hword : IsLetterWordFixedPoint bs (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta) :=
    ⟨hne, (fun b hb => htwo b (List.mem_of_mem_tail hb)), hfixed⟩
  let _ : NeZero (finiteDilogOrder (R * h.matrix * R⁻¹)) :=
    finiteDilogOrder_neZero (hconj ▸ hfixed)
  have hfive : FiniteDilogFiveTerm (R * h.matrix * R⁻¹)
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta) := by
    simp only [hconj]
    let _ : NeZero (finiteDilogOrder (letterWord bs)) := finiteDilogOrder_neZero hfixed
    exact hword.finiteDilogFiveTerm
  exact FiniteDilogFiveTerm.of_conj h.isAttractiveFixedPoint R hjR hfive
def finiteQuantumDilog (h : B.IsPeriod ε) [NeZero (finiteDilogOrder h.matrix)] :
    FiniteQuantumDilog (fixedMetricGroup h.matrix (finiteDilogOrder h.matrix)
      (det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint)) :=
  finiteDilogFiniteQuantum h.isAttractiveFixedPoint h.finiteDilogFiveTerm
theorem finiteQuantumDilog_apply (h : B.IsPeriod ε) [NeZero (finiteDilogOrder h.matrix)]
    (x : finiteDilogGroup h.matrix) :
    h.finiteQuantumDilog x = finiteDilogE h.matrix B.beta x :=
  rfl
theorem finiteQuantumDilog_residueHom (h : B.IsPeriod ε)
    [NeZero (finiteDilogOrder h.matrix)] (x : B.torsionLattice ε) :
    h.finiteQuantumDilog (h.residueHom x) = pseudolatticeDilog h x := by
  rw [h.finiteQuantumDilog_apply]
  exact (pseudolatticeDilog_eq_finiteDilogE h x.2).symm
end PseudolatticeBasis.IsPeriod
theorem finiteDilogFiveTerm_of_isAttractiveFixedPoint {A : SL(2, ℤ)} {τ : K}
    (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ))
    [NeZero (finiteDilogOrder A)] :
    FiniteDilogFiveTerm A (realEmbeddingAt K F.place τ) := by
  let h := PseudolatticeBasis.isPeriod_ofAttractiveFixedPoint hA
  have hm : h.matrix = A :=
    PseudolatticeBasis.matrix_isPeriod_ofAttractiveFixedPoint hA
  have hn : NeZero (finiteDilogOrder h.matrix) := finiteDilogOrder_neZero h.isAttractiveFixedPoint
  have hfive : FiniteDilogFiveTerm h.matrix (realEmbeddingAt K F.place τ) :=
    @PseudolatticeBasis.IsPeriod.finiteDilogFiveTerm K _ _ _ F _ _ h hn
  simpa only [hm] using hfive
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups ComplexConjugate
namespace SIC
section MetricGroup
variable {G : Type*} [AddCommGroup G] [Fintype G]
private theorem exists_rotate_to_norm (S : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * S = (‖S‖ : ℂ) := by
  by_cases hS : S = 0
  · exact ⟨1, by simp, by simp [hS]⟩
  have hSn : ‖S‖ ≠ 0 := by simpa using hS
  refine ⟨(starRingEnd ℂ) S / (‖S‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg S), div_self hSn]
  · calc
      _ = ((starRingEnd ℂ) S * S) / (‖S‖ : ℂ) := by ring
      _ = (‖S‖ : ℂ) := by rw [Complex.conj_mul']; field_simp [hSn]
private theorem unit_re_sq (w : ℂ) (hw : ‖w‖ = 1) :
    2 * w.re ^ 2 = 1 + (w ^ 2).re := by
  have hnormsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have hh := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw] at hh
    nlinarith
  have hpow : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    rw [pow_two, Complex.mul_re]
    ring
  rw [hpow]
  nlinarith
private theorem sum_re_sq_eq {α : Type*} (s : Finset α) (z : α → ℂ) (u : ℂ)
    (hu : ‖u‖ = 1) (hz : ∀ x ∈ s, ‖z x‖ = 1) :
    2 * (∑ x ∈ s, (u * z x).re ^ 2) =
      (s.card : ℝ) + (u ^ 2 * ∑ x ∈ s, z x ^ 2).re := by
  have hsumSquare : (∑ x ∈ s, ((u * z x) ^ 2).re) =
      (u ^ 2 * ∑ x ∈ s, z x ^ 2).re := by
    rw [← Complex.re_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  calc
    _ = ∑ x ∈ s, 2 * (u * z x).re ^ 2 := by rw [Finset.mul_sum]
    _ = ∑ x ∈ s, ((1 : ℝ) + ((u * z x) ^ 2).re) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply unit_re_sq
      rw [norm_mul, hu, hz x hx, one_mul]
    _ = _ := by rw [Finset.sum_add_distrib, hsumSquare]; simp
private theorem norm_sum_sq_le_card_add_norm_sq {α : Type*} (s : Finset α) (z : α → ℂ)
    (hz : ∀ x ∈ s, ‖z x‖ = 1) :
    2 * ‖∑ x ∈ s, z x‖ ^ 2 ≤
      (s.card : ℝ) * ((s.card : ℝ) + ‖∑ x ∈ s, z x ^ 2‖) := by
  obtain ⟨u, hu, hrot⟩ := exists_rotate_to_norm (∑ x ∈ s, z x)
  have hRe : (∑ x ∈ s, (u * z x).re) = ‖∑ x ∈ s, z x‖ := by
    calc
      _ = (∑ x ∈ s, u * z x).re := (Complex.re_sum s _).symm
      _ = (u * ∑ x ∈ s, z x).re := by rw [← Finset.mul_sum]
      _ = _ := by rw [hrot]; simp
  have hcs : (∑ x ∈ s, (u * z x).re) ^ 2 ≤
      (∑ x ∈ s, (u * z x).re ^ 2) * (s.card : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun x => (u * z x).re)
      (fun _ => (1 : ℝ))
  have hS2 : (u ^ 2 * ∑ x ∈ s, z x ^ 2).re ≤ ‖∑ x ∈ s, z x ^ 2‖ := by
    calc
      _ ≤ ‖u ^ 2 * ∑ x ∈ s, z x ^ 2‖ := Complex.re_le_norm _
      _ = _ := by rw [norm_mul, norm_pow, hu]; norm_num
  have hupper : 2 * (∑ x ∈ s, (u * z x).re ^ 2) * (s.card : ℝ) ≤
      (s.card : ℝ) * ((s.card : ℝ) + ‖∑ x ∈ s, z x ^ 2‖) := by
    rw [sum_re_sq_eq s z u hu hz]
    calc
      _ = (s.card : ℝ) * ((s.card : ℝ) +
          (u ^ 2 * ∑ x ∈ s, z x ^ 2).re) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hS2]) (Nat.cast_nonneg _)
  rw [hRe] at hcs
  nlinarith
private theorem final_real_inequality (N : ℕ) (hN : 25 ≤ N) :
    ((N : ℝ) - 1) * ((N : ℝ) + Real.sqrt N) / 2 <
      (N : ℝ) * (Real.sqrt N - 1) ^ 2 := by
  let t : ℝ := Real.sqrt N
  have ht : 5 ≤ t := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    exact_mod_cast hN
  have hsq : t ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hq : 0 < t ^ 2 - 4 * t - 1 := by
    have hh : 0 ≤ (t - 5) * (t + 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiff : 0 < t * (t - 1) * (t ^ 2 - 4 * t - 1) := by
    exact mul_pos (mul_pos (by linarith) (by linarith)) hq
  have heq : 2 * (t ^ 2 * (t - 1) ^ 2 -
      (t ^ 2 - 1) * (t ^ 2 + t) / 2) =
      t * (t - 1) * (t ^ 2 - 4 * t - 1) := by ring
  have hbound : (t ^ 2 - 1) * (t ^ 2 + t) / 2 <
      t ^ 2 * (t - 1) ^ 2 := by linarith
  simpa only [t, hsq] using hbound
variable [DecidableEq G]
namespace FiniteQuantumDilog
variable {M : MetricGroup G ℂ} (E : FiniteQuantumDilog M)
private theorem sum_erase_zero :
    (∑ x ∈ (Finset.univ.erase (0 : G)), E x) =
      E 0 * (E.multiplier * M.sqrtCard - 1) := by
  classical
  have hf := E.fourier_eq (0 : G)
  simp only [MetricGroup.fourier, neg_zero, M.bichar_zero_right, mul_one,
    M.gaussian_zero] at hf
  have hsum : (∑ x, E x) = M.sqrtCard * E.multiplier * E 0 := by
    calc
      _ = M.sqrtCard * (M.sqrtCard⁻¹ * ∑ x, E x) := by
        field_simp [M.sqrtCard_ne_zero]
      _ = _ := by rw [hf]; ring
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : G)), hsum]
  ring
private theorem sum_sq_erase_zero
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x)
    (hunit : ∀ x : G, x ≠ 0 → ‖E x‖ = 1) :
    (∑ x ∈ (Finset.univ.erase (0 : G)), E x ^ 2) =
      E.multiplier ^ 3 * M.sqrtCard - 1 := by
  classical
  have heq (x : G) (hx : x ≠ 0) : E x ^ 2 = (M.gaussian x)⁻¹ := by
    have hm : E x * (starRingEnd ℂ) (E x) = 1 := by
      rw [Complex.mul_conj', hunit x hx]
      norm_num
    rw [hconj x] at hm
    apply eq_inv_of_mul_eq_one_right
    convert hm using 1; ring
  calc
    _ = ∑ x ∈ (Finset.univ.erase (0 : G)), (M.gaussian x)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      exact heq x (Finset.ne_of_mem_erase hx)
    _ = (∑ x, (M.gaussian x)⁻¹) - 1 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : G)), M.gaussian_zero, inv_one]
    _ = _ := by
      rw [E.multiplier_pow_three]
      simp only [MetricGroup.gaussSum]
      field_simp [M.sqrtCard_ne_zero]
private theorem zero_eq_re
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x) :
    E 0 = ((E 0).re : ℂ) := by
  have hi : (E 0).im = 0 := by
    have hc := congrArg Complex.im (hconj (0 : G))
    simp only [M.gaussian_zero, one_mul, Complex.conj_im] at hc
    linarith
  apply Complex.ext
  · simp
  · simpa only [Complex.ofReal_im] using hi
private theorem zero_re_gt_sqrtCard
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ))
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x)
    (h0 : 0 < (E 0).re) : Real.sqrt (Fintype.card G) < (E 0).re := by
  have hr := E.zero_eq_re hconj
  have hz : (E 0).re ^ 2 = Real.sqrt (Fintype.card G) * (E 0).re + 1 := by
    have he := E.zero_sq
    rw [hr, hs] at he
    exact_mod_cast he
  by_contra hn
  have hle : (E 0).re ≤ Real.sqrt (Fintype.card G) := le_of_not_gt hn
  have hm := mul_nonpos_of_nonneg_of_nonpos h0.le (sub_nonpos.mpr hle)
  nlinarith
private theorem norm_multiplier
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ)) :
    ‖E.multiplier‖ = 1 := by
  have hcube : ‖E.multiplier ^ 3‖ = 1 := by
    rw [E.multiplier_pow_three]
    exact M.norm_gaussSum hs
  apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 3 ≠ 0)).mp
  simpa only [norm_pow, one_pow] using hcube
private theorem norm_sum_erase_zero_gt
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ))
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x)
    (h0 : 0 < (E 0).re) (hN : 25 ≤ Fintype.card G) :
    Real.sqrt (Fintype.card G) * (Real.sqrt (Fintype.card G) - 1) <
      ‖∑ x ∈ (Finset.univ.erase (0 : G)), E x‖ := by
  let t : ℝ := Real.sqrt (Fintype.card G)
  have ht : 5 ≤ t := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    exact_mod_cast hN
  have hzeroNorm : ‖E 0‖ = (E 0).re := by
    rw [E.zero_eq_re hconj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    simp
  have hdiff : t - 1 ≤ ‖E.multiplier * M.sqrtCard - 1‖ := by
    have hh := norm_sub_norm_le (E.multiplier * M.sqrtCard) (1 : ℂ)
    simpa only [norm_mul, E.norm_multiplier hs, one_mul, hs, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_one, t] using hh
  calc
    _ < (E 0).re * (t - 1) := by
      exact mul_lt_mul_of_pos_right (E.zero_re_gt_sqrtCard hs hconj h0)
        (by linarith)
    _ ≤ (E 0).re * ‖E.multiplier * M.sqrtCard - 1‖ :=
      mul_le_mul_of_nonneg_left hdiff h0.le
    _ = _ := by rw [E.sum_erase_zero, norm_mul, hzeroNorm]
private theorem norm_sum_sq_erase_zero_le
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ))
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x)
    (hunit : ∀ x : G, x ≠ 0 → ‖E x‖ = 1) :
    ‖∑ x ∈ (Finset.univ.erase (0 : G)), E x ^ 2‖ ≤
      Real.sqrt (Fintype.card G) + 1 := by
  rw [E.sum_sq_erase_zero hconj hunit]
  have hcube : ‖E.multiplier ^ 3‖ = 1 := by
    rw [E.multiplier_pow_three]
    exact M.norm_gaussSum hs
  have hh := norm_sub_le (E.multiplier ^ 3 * M.sqrtCard) (1 : ℂ)
  simpa only [norm_mul, hcube, one_mul, hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_one] using hh
private theorem norm_sum_erase_zero_cs
    (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ))
    (hconj : ∀ x, (starRingEnd ℂ) (E x) = M.gaussian x * E x)
    (hunit : ∀ x : G, x ≠ 0 → ‖E x‖ = 1) :
    2 * ‖∑ x ∈ (Finset.univ.erase (0 : G)), E x‖ ^ 2 ≤
      ((Fintype.card G : ℝ) - 1) *
        ((Fintype.card G : ℝ) + Real.sqrt (Fintype.card G)) := by
  let s := Finset.univ.erase (0 : G)
  have hcard : (s.card : ℝ) = (Fintype.card G : ℝ) - 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card G)]
    norm_num
  calc
    _ ≤ (s.card : ℝ) * ((s.card : ℝ) + ‖∑ x ∈ s, E x ^ 2‖) :=
      norm_sum_sq_le_card_add_norm_sq s E
        (fun x hx => hunit x (Finset.ne_of_mem_erase hx))
    _ ≤ (s.card : ℝ) * ((s.card : ℝ) +
        (Real.sqrt (Fintype.card G) + 1)) := by
      gcongr
      exact E.norm_sum_sq_erase_zero_le hs hconj hunit
    _ = _ := by rw [hcard]; ring
end FiniteQuantumDilog
theorem FiniteQuantumDilog.exists_norm_ne_one {M : MetricGroup G ℂ}
    (E : FiniteQuantumDilog M) (hs : M.sqrtCard = (Real.sqrt (Fintype.card G) : ℂ))
    (hconj : ∀ x, conj (E x) = M.gaussian x * E x) (h0 : 0 < (E 0).re)
    (hN : 25 ≤ Fintype.card G) : ∃ x, x ≠ 0 ∧ ‖E x‖ ≠ 1 := by
  classical
  by_contra hn
  push Not at hn
  have hunit (x : G) (hx : x ≠ 0) : ‖E x‖ = 1 := hn x hx
  let N := Fintype.card G
  let t : ℝ := Real.sqrt N
  let s := Finset.univ.erase (0 : G)
  have ht : 5 ≤ t := by
    apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    exact_mod_cast hN
  have hS1 := E.norm_sum_erase_zero_gt hs hconj h0 hN
  have hcs := E.norm_sum_erase_zero_cs hs hconj hunit
  have hsq : t ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hlow : (N : ℝ) * (t - 1) ^ 2 < ‖∑ x ∈ s, E x‖ ^ 2 := by
    rw [← hsq]
    have hp : 0 < (‖∑ x ∈ s, E x‖ - t * (t - 1)) *
        (‖∑ x ∈ s, E x‖ + t * (t - 1)) := by
      have htp : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
      exact mul_pos (by linarith)
        (add_pos_of_pos_of_nonneg (lt_trans htp hS1) htp.le)
    nlinarith
  have hfinal := final_real_inequality N hN
  change ((N : ℝ) - 1) * ((N : ℝ) + t) / 2 <
    (N : ℝ) * (t - 1) ^ 2 at hfinal
  nlinarith
end MetricGroup
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
theorem pseudolatticeDilog_exists_norm_ne_one (h : B.IsPeriod ε)
    (hN : 25 ≤ finiteDilogOrder h.matrix) :
    ∃ x : K, (ε - 1) * x ∈ B.submodule ∧ x ∉ B.submodule ∧ ‖pseudolatticeDilog h x‖ ≠ 1 := by
  let _ : NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  let hdet := det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint
  let M := fixedMetricGroup h.matrix (finiteDilogOrder h.matrix) hdet
  let E := h.finiteQuantumDilog
  have hc : Fintype.card (finiteDilogGroup h.matrix) = finiteDilogOrder h.matrix :=
    card_fixedCharacteristics h.matrix (finiteDilogOrder h.matrix) hdet
  have hs : M.sqrtCard = (Real.sqrt (Fintype.card (finiteDilogGroup h.matrix)) : ℂ) := by
    rw [hc]
    exact fixedMetricGroup_sqrtCard h.matrix (finiteDilogOrder h.matrix) hdet
  have hconj (y : finiteDilogGroup h.matrix) :
      (starRingEnd ℂ) (E y) = M.gaussian y * E y := by
    obtain ⟨x, hx, hr⟩ := h.exists_residue_eq y.property
    have he : pseudolatticeDilog h x = E y := by
      rw [pseudolatticeDilog_eq_finiteDilogE h hx, hr]
      exact (h.finiteQuantumDilog_apply y).symm
    have hg : pseudolatticeGaussian h x = M.gaussian y := by
      rw [pseudolatticeGaussian_eq_fixedGaussian h hx, hr]
      rfl
    simpa only [he, hg] using pseudolatticeDilog_conj h hx
  have h0 : 0 < (E 0).re := by
    have he0 : E 0 = ((Real.sqrt (realEmbeddingAt K F.place ε) : ℝ) : ℂ) := by
      rw [h.finiteQuantumDilog_apply]
      have hx : (ε - 1) * (0 : K) ∈ B.submodule := by simp
      have he := pseudolatticeDilog_eq_finiteDilogE h hx
      rw [h.residue_zero, pseudolatticeDilog_of_mem h B.submodule.zero_mem] at he
      exact he.symm
    rw [he0, Complex.ofReal_re]
    exact Real.sqrt_pos.mpr (lt_trans zero_lt_one h.one_lt)
  have hNgroup : 25 ≤ Fintype.card (finiteDilogGroup h.matrix) := by
    rw [hc]
    exact hN
  obtain ⟨y, hy, hynorm⟩ := E.exists_norm_ne_one hs hconj h0 hNgroup
  obtain ⟨x, hx, hr⟩ := h.exists_residue_eq y.property
  refine ⟨x, hx, ?_, ?_⟩
  · intro hxi
    apply hy
    apply Subtype.ext
    exact hr.symm.trans ((h.residue_eq_zero_iff hx).mpr hxi)
  · rw [pseudolatticeDilog_eq_finiteDilogE h hx, hr]
    exact hynorm
end SIC
end
end

section
noncomputable section
open Filter Metric Set
open scoped Topology
namespace SIC
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
private theorem exists_nhds_norm_sub_eq {f : F → F} {a b : F}
    (hf : HasStrictDerivAt f b a) (hb : b ≠ 0) :
    ∃ s ∈ 𝓝 a, ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ = ‖b‖ * ‖x - y‖ := by
  have hbn : 0 < ‖b‖₊ := nnNorm_pos.mpr hb
  obtain ⟨s, hs, happrox⟩ := hf.hasStrictFDerivAt.approximates_deriv_on_nhds
    (c := ‖b‖₊ / 2) (Or.inr (half_pos hbn))
  refine ⟨s, hs, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · simp [hxy]
  have hxypos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsmall : ‖f x - f y - b * (x - y)‖ < ‖b * (x - y)‖ := by
    have he := happrox x hx y hy
    change ‖f x - f y - (x - y) • b‖ ≤ ↑(‖b‖₊ / 2) * ‖x - y‖ at he
    rw [smul_eq_mul, mul_comm (x - y) b] at he
    refine he.trans_lt ?_
    simp only [NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, norm_mul]
    nlinarith [norm_pos_iff.mpr hb]
  have heq := IsUltrametricDist.norm_eq_of_add_norm_lt_max
    (x := f x - f y) (y := -(b * (x - y)))
    (by simpa only [← sub_eq_add_neg, norm_neg] using
      hsmall.trans_le (le_max_right ‖f x - f y‖ ‖b * (x - y)‖))
  simpa only [norm_neg, norm_mul] using heq
theorem exists_closedBall_bijOn [CompleteSpace F]
    {f : F → F} {a b : F} (hf : HasStrictDerivAt f b a) (hb : b ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
        ‖f x - f y‖ = ‖b‖ * ‖x - y‖) ∧
      BijOn f (closedBall a r) (closedBall (f a) (‖b‖ * r)) := by
  obtain ⟨s, hs, hnorm⟩ := exists_nhds_norm_sub_eq hf hb
  have ha : a ∈ s := mem_of_mem_nhds hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  have himg : f '' s ∈ 𝓝 (f a) := by
    rw [← hf.map_nhds_eq hb]
    exact Filter.image_mem_map hs
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp himg
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨r, hr, hrbound⟩ := exists_between (lt_min hε (lt_min (div_pos hδ hbn) zero_lt_one))
  have hre : r < ε := hrbound.trans_le (min_le_left _ _)
  have hrd : ‖b‖ * r < δ := by
    have hh := hrbound.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [mul_comm r ‖b‖] using (lt_div_iff₀ hbn).mp hh
  have hr1 : r < 1 := hrbound.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrs : closedBall a r ⊆ s :=
    fun x hx => hball (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt hre))
  have hnorm' := fun x hx y hy => hnorm x (hrs hx) y (hrs hy)
  refine ⟨r, hr, hr1, hnorm', ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall, dist_eq_norm, hnorm x (hrs hx) a ha]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx) hbn.le
  · intro x hx y hy hxy
    have heq := hnorm' x hx y hy
    rw [hxy, sub_self, norm_zero] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hbn.ne'))
  · intro y hy
    have hyimg : y ∈ f '' s := hδball (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hrd))
    obtain ⟨x, hx, hxy⟩ := hyimg
    refine ⟨x, ?_, hxy⟩
    have heq := hnorm x hx a ha
    rw [hxy] at heq
    rw [mem_closedBall, dist_eq_norm]
    apply (mul_le_mul_iff_right₀ hbn).mp
    rw [← heq]
    simpa only [dist_eq_norm] using mem_closedBall.mp hy
end SIC
end
end
