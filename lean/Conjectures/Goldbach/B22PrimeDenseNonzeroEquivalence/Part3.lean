import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part2

section

-- B22PrimeDenseNonzeroProof.B22VaughanActualScales

open Finset Filter

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Integer powers of this scale express the two sets of Vaughan bounds. -/
def b22VaughanScale (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 24 : ℝ)

/-- A common auxiliary Vaughan cutoff for every short slice. -/
def b22VaughanUniformCutoff (X : ℕ) : ℕ := ⌊(b22VaughanScale X) ^ 2⌋₊

/-- A common logarithmic bound for the coefficient and harmonic estimates. -/
def b22VaughanLogScale (cap : ℕ) : ℝ := 1 + Real.log ((8 * (cap + 1) : ℕ) : ℝ)

theorem b22VaughanScale_pow (X k : ℕ) :
    (b22VaughanScale X) ^ k = (X : ℝ) ^ ((k : ℝ) / 24) := by
  unfold b22VaughanScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
  congr 1
  ring

theorem b22VaughanScale_one_le {X : ℕ} (hX : 1 ≤ X) : 1 ≤ b22VaughanScale X :=
  Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)

theorem b22VaughanScale_pow_twentyFour (X : ℕ) : (b22VaughanScale X) ^ 24 = (X : ℝ) := by
  rw [b22VaughanScale_pow]
  norm_num

theorem b22VaughanScale_pow_six (X : ℕ) : (b22VaughanScale X) ^ 6 = (X : ℝ) ^ (1 / 4 : ℝ) := by
  rw [b22VaughanScale_pow, show ((6 : ℕ) : ℝ) / 24 = 1 / 4 by norm_num]

theorem b22VaughanScale_pow_eight (X : ℕ) : (b22VaughanScale X) ^ 8 = (X : ℝ) ^ (1 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((8 : ℕ) : ℝ) / 24 = 1 / 3 by norm_num]

theorem b22VaughanScale_pow_sixteen (X : ℕ) : (b22VaughanScale X) ^ 16 = (X : ℝ) ^ (2 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((16 : ℕ) : ℝ) / 24 = 2 / 3 by norm_num]

/-- The fixed short window contains the original short range of every
target between X and 2X. -/
def b22VaughanShortRange (X : ℕ) : Finset ℕ := Ico (edgeOne X + 1) (edgeTwo (2 * X) + 1)

theorem b22VaughanShortRange_mem {X n a : ℕ} (hXn : X ≤ n) (hn : n ≤ 2 * X)
    (ha : edgeOne n < a) (ha' : a ≤ edgeTwo n) : a ∈ b22VaughanShortRange X := by
  have h1 : edgeOne X ≤ edgeOne n := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXn) (by norm_num)
  have h2 : edgeTwo n ≤ edgeTwo (2 * X) := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (h1.trans_lt ha), Nat.lt_succ_of_le (ha'.trans h2)⟩

theorem b22VaughanShortRange_scales {X : ℕ} (hX : 1 ≤ X) :
    (b22VaughanScale X) ^ 6 ≤ (↑(edgeOne X + 1) : ℝ) ∧
      (↑(edgeTwo (2 * X) + 1) : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8 := by
  constructor
  · rw [b22VaughanScale_pow_six, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_add, Nat.cast_one, b22VaughanScale_pow_eight]
    have hEnd : (edgeTwo (2 * X) : ℝ) ≤ (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    have hDouble : (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hRoot : 1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    linarith only [hEnd.trans hDouble, hRoot]

theorem b22VaughanUniformCutoff_scales {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ b22VaughanUniformCutoff X ∧ (b22VaughanUniformCutoff X : ℝ) ≤ (b22VaughanScale X) ^ 2 ∧
      (b22VaughanScale X) ^ 2 < (↑(b22VaughanUniformCutoff X + 1) : ℝ) ∧
      (b22VaughanUniformCutoff X) ^ 2 ≤ X := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  have hs := b22VaughanScale_one_le hX
  have hV : (V : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
  have hV2 : (V : ℝ) ^ 2 ≤ X := calc
    _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2
    _ = s ^ 4 := by ring
    _ ≤ s ^ 24 := pow_le_pow_right₀ hs (by decide)
    _ = _ := b22VaughanScale_pow_twentyFour X
  refine ⟨Nat.le_floor (by simpa using pow_le_pow_left₀ zero_le_one hs 2), hV, ?_, by exact_mod_cast hV2⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem b22VaughanLogScale_bounds (cap m : ℕ) (hm : m ≤ 8 * (cap + 1)) :
    1 + Real.log (m : ℝ) ≤ b22VaughanLogScale cap := by
  by_cases h0 : m = 0
  · subst m
    simp only [Nat.cast_zero, Real.log_zero, add_zero, b22VaughanLogScale]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  · have hmPos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmR : (m : ℝ) ≤ ((8 * (cap + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    exact add_le_add le_rfl (Real.log_le_log hmPos hmR)

theorem b22VaughanLogScale_one_le (cap : ℕ) : 1 ≤ b22VaughanLogScale cap := by
  simpa only [Nat.cast_zero, Real.log_zero, add_zero] using b22VaughanLogScale_bounds cap 0 (Nat.zero_le _)

theorem b22VaughanLogScale_harmonic_le {cap q : ℕ} (hq : q ≤ cap) :
    (harmonic (2 * q - 2) : ℝ) ≤ b22VaughanLogScale cap :=
  (harmonic_le_one_add_log _).trans (b22VaughanLogScale_bounds cap _ (by omega))

/-- The endpoint-row bound needed in the Type I estimate holds uniformly
throughout every relevant row interval at sufficiently large ambient size. -/
theorem eventually_b22VaughanRowDivisorBound :
    ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (eventually_natDivisorCount_pow_le_rpow 3 (show (0 : ℝ) < 1 / 24 by norm_num))
  refine eventually_atTop.2 ⟨(b + 1) ^ 4, ?_⟩
  intro X hX x hx hCap
  have hPow : (((b + 1 : ℕ) ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (↑(b + 1) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (↑(b + 1) : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg (b + 1)),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hbX : (↑(b + 1) : ℝ) ≤ (b22VaughanScale X) ^ 6 := by
    rw [b22VaughanScale_pow_six, ← hPow]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  have hbx : b ≤ x := by
    exact (Nat.le_succ b).trans (by exact_mod_cast hbX.trans hx)
  have hEight : (8 : ℝ) ^ (1 / 24 : ℝ) ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (1 / 24 : ℝ) ≤ 1)
  calc
    _ ≤ (x : ℝ) ^ (1 / 24 : ℝ) := hb x hbx
    _ ≤ (8 * (X : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCap) (by norm_num)
    _ = (8 : ℝ) ^ (1 / 24 : ℝ) * b22VaughanScale X :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg X)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hEight.trans (by norm_num)) (by unfold b22VaughanScale; positivity)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22AtomDyadicBoxes

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22AtomCoordinates (r : Atom) : Fin 4 → ℕ :=
  ![r.short, r.long, r.divisor, r.physical]

private def b22CutLower (n : ℕ) : Fin 4 → ℕ :=
  ![edgeOne n + 1, cutoff n + 1, 0, 0]

private def b22CutUpper (n M : ℕ) : Fin 4 → ℕ :=
  ![edgeTwo n + 1, M + 1, cutoff n + 1, n + 1]

/-- One depth works for all four coordinates and all positive targets at most M. -/
def b22BoxDepth (M : ℕ) : ℕ := Nat.clog 2 (M + 1)

private theorem b22CutUpper_le_pow {n M : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M) (i : Fin 4) :
    b22CutUpper n M i ≤ 2 ^ b22BoxDepth M := by
  have he : edgeTwo n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hPos) (by norm_num))
  have hc : cutoff n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hPos) (by norm_num))
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (M + 1))
  fin_cases i
  · exact Nat.succ_le_succ (he.trans hn)
  · exact le_rfl
  · exact Nat.succ_le_succ (hc.trans hn)
  · exact Nat.succ_le_succ hn

private theorem b22Atoms_eq_coordinate_box {n M : ℕ} (hn : n ≤ M) :
    atoms n .second = (b22AmbientAtoms M).filter fun r =>
      ∀ i, b22CutLower n i ≤ b22AtomCoordinates r i ∧ b22AtomCoordinates r i < b22CutUpper n M i := by
  classical
  rw [b22Atoms_eq_ambientFilter hn]
  apply filter_congr
  intro r hr
  have hm : r.physical ≤ M := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hr).1)
  have hLong : r.long ≤ M := (Nat.div_le_self r.physical r.short).trans hm
  constructor
  · rintro ⟨hPhysical, hShortLo, hShortHi, hLongLo, hDivisor⟩ i
    fin_cases i
    · exact ⟨hShortLo, Nat.lt_succ_of_le hShortHi⟩
    · exact ⟨hLongLo, Nat.lt_succ_of_le hLong⟩
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le hDivisor⟩
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le hPhysical⟩
  · intro h
    exact ⟨Nat.le_of_lt_succ (h 3).2, (h 0).1, Nat.le_of_lt_succ (h 0).2,
      (h 1).1, Nat.le_of_lt_succ (h 2).2⟩

/-- The four-coordinate boxes selected by the physical bounds of one target. -/
def b22TargetBoxes (M n : ℕ) : Finset (Fin 4 → DyadicCell) :=
  dyadicRectangleCells (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M)

/-- Records in a fixed dyadic box, independent of the target. -/
def b22BoxAtoms (M : ℕ) (C : Fin 4 → DyadicCell) : Finset Atom :=
  (b22AmbientAtoms M).filter fun r => ∀ i, b22AtomCoordinates r i ∈ dyadicCell (C i)

theorem b22TargetBoxes_subset {M n : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M) :
    b22TargetBoxes M n ⊆ dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M) :=
  dyadicRectangleCells_subset _ _ _ (b22CutUpper_le_pow hPos hn)

theorem b22TargetBoxes_card_le (M n : ℕ) :
    (b22TargetBoxes M n).card ≤ (2 * (b22BoxDepth M + 1)) ^ 4 := by
  simpa only [b22TargetBoxes, prod_const, card_univ, Fintype.card_fin] using
    dyadicRectangleCells_card_le (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M)

theorem b22BoxAtoms_disjoint_of_same_levels (M : ℕ) {C D : Fin 4 → DyadicCell}
    (hLevels : ∀ i, (C i).1 = (D i).1) (hne : C ≠ D) :
    Disjoint (b22BoxAtoms M C) (b22BoxAtoms M D) :=
  Finset.disjoint_left.mpr fun _ hr hs =>
    Set.disjoint_left.mp (dyadicRectangle_disjoint_of_same_levels hLevels hne)
      (mem_filter.mp hr).2 (mem_filter.mp hs).2

/-- Exact expansion with the same atom weights in all the selected boxes. -/
theorem b22Atoms_sum_targetBoxes {A : Type*} [AddCommMonoid A] {M n : ℕ}
    (hPos : 1 ≤ n) (hn : n ≤ M) (f : Atom → A) :
    (∑ r ∈ atoms n .second, f r) =
      ∑ C ∈ b22TargetBoxes M n, ∑ r ∈ b22BoxAtoms M C, f r := by
  rw [b22Atoms_eq_coordinate_box hn]
  unfold b22TargetBoxes b22BoxAtoms
  convert dyadicRectangle_sum_filter (b22AmbientAtoms M) b22AtomCoordinates f
    (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M) (b22CutUpper_le_pow hPos hn) using 1
  · refine sum_congr ?_ fun _ _ => rfl
    exact Finset.ext fun _ => by simp only [mem_filter]
  · refine sum_congr rfl fun _ _ => sum_congr ?_ fun _ _ => rfl
    exact Finset.ext fun _ => by simp only [mem_filter]

/-- The phase coefficient is exactly the sum of the Fourier coefficients
of the fixed box products, at the original deep-arc mask for this target. -/
theorem b22PhaseValue_eq_dyadicFourier {M n : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs =
      ∑ C ∈ b22TargetBoxes M n, ∑ D ∈ b22TargetBoxes M n,
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          ((wideArcs n)ᶜ.indicator fun x =>
            atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) x *
              atomFourierSeries (b22BoxAtoms M D) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) x)
          (n : ℤ) := by
  let f (r t : Atom) : ℂ :=
    ((r.weight (u r.short) : ℂ) * lhs r.short) * ((t.weight (v t.short) : ℂ) * rhs t.short) *
      kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
  calc
    _ = ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second, f r t := by
      unfold b22PhaseValue
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by dsimp only [f]; ring
    _ = ∑ C ∈ b22TargetBoxes M n, ∑ D ∈ b22TargetBoxes M n,
        ∑ r ∈ b22BoxAtoms M C, ∑ t ∈ b22BoxAtoms M D, f r t := by
      rw [b22Atoms_sum_targetBoxes hPos hn (fun r => ∑ t ∈ atoms n .second, f r t)]
      refine sum_congr rfl fun C _ => ?_
      calc
        _ = ∑ r ∈ b22BoxAtoms M C, ∑ D ∈ b22TargetBoxes M n, ∑ t ∈ b22BoxAtoms M D, f r t :=
          sum_congr rfl fun r _ => b22Atoms_sum_targetBoxes hPos hn (f r)
        _ = _ := sum_comm
    _ = _ := by
      refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
      rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22MaskScales

open Finset Filter

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  exact h

private theorem two_log_bound_of_pow_le {n k : ℕ} (h : 2 ^ k ≤ n) :
    (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hp : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) hp
  rw [Real.log_pow] at hlog
  have hklog := mul_le_mul_of_nonneg_left one_half_le_log_two (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith only [hklog, hlog]

theorem b22BoxDepth_add_one_le_logScale {M cap : ℕ} (hM : M + 1 ≤ 8 * (cap + 1)) :
    (↑(b22BoxDepth M + 1) : ℝ) ≤ 2 * b22VaughanLogScale cap := by
  have hL := b22VaughanLogScale_one_le cap
  by_cases h0 : b22BoxDepth M = 0
  · simp only [h0, zero_add, Nat.cast_one]
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hp : 2 ^ k < M + 1 := Nat.pow_lt_of_lt_clog (by
    change k < b22BoxDepth M
    rw [hk]
    exact Nat.lt_succ_self k)
  have hLog := two_log_bound_of_pow_le hp.le
  have hBound := b22VaughanLogScale_bounds cap (M + 1) hM
  rw [hk]
  push_cast
  linarith only [hLog, hBound]

theorem b22EdgeTwo_monotone : Monotone edgeTwo := by
  intro m n hmn
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) (by norm_num))

theorem b22EdgeTwo_le_self {n : ℕ} (hn : 1 ≤ n) : edgeTwo n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

private theorem b22Height_monotone : Monotone height := by
  intro m n hmn
  unfold height
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (b22EdgeTwo_monotone hmn))
    (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right hmn 2)) _)

/-- All normalized widths in the ambient target interval. -/
def b22TargetArcWidths (X : ℕ) : Finset ℝ :=
  (Icc X (2 * X)).image b22NormalizedArcWidth

/-- One outer radius that includes the frozen wide arcs of every target
from X to 2X. -/
def b22OuterArcWidth (X : ℕ) : ℝ := (height (2 * X) : ℝ) / (X : ℝ)

theorem b22OuterArcWidth_nonneg (X : ℕ) : 0 ≤ b22OuterArcWidth X := by
  unfold b22OuterArcWidth
  positivity

theorem b22NormalizedArcWidth_le_outer {X n : ℕ} (hX : 1 ≤ X) (hXn : X ≤ n) (hn : n ≤ 2 * X) :
    b22NormalizedArcWidth n ≤ b22OuterArcWidth X := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  unfold b22NormalizedArcWidth b22OuterArcWidth
  exact (div_le_div_of_nonneg_right (by exact_mod_cast b22Height_monotone hn) (Nat.cast_nonneg n)).trans <|
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX0 (by exact_mod_cast hXn)

theorem b22TargetArcBoxDepth_le_logScale {X : ℕ} (hX : 1 ≤ X) :
    (↑(b22ArcBoxDepth (b22TargetArcWidths X) (edgeTwo (2 * X)) + 1) : ℝ) ≤
      2 * b22VaughanLogScale (2 * X) := by
  have hCap : 1 ≤ 2 * X := by omega
  have hQ := b22EdgeTwo_le_self hCap
  have hS : (b22TargetArcWidths X).card ≤ 2 * X + 1 := by
    classical
    have hSub : Icc X (2 * X) ⊆ range (2 * X + 1) :=
      fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    simpa only [card_range, b22TargetArcWidths] using (card_image_le.trans (card_le_card hSub) :
      ((Icc X (2 * X)).image b22NormalizedArcWidth).card ≤ (range (2 * X + 1)).card)
  have hMax : max (edgeTwo (2 * X)) (b22TargetArcWidths X).card ≤ 2 * X + 1 :=
    max_le (hQ.trans (Nat.le_succ _)) hS
  change (↑(b22BoxDepth (max (edgeTwo (2 * X)) (b22TargetArcWidths X).card) + 1) : ℝ) ≤ _
  exact b22BoxDepth_add_one_le_logScale (by omega)

private theorem eventually_log_nat_sq_le_vaughanScale :
    ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ (b22VaughanScale X) ^ 4 := by
  have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1 / 6 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hLog] with X h
  rw [b22VaughanScale_pow]
  norm_num only [Nat.cast_ofNat, show (4 / 24 : ℝ) = 1 / 6 by norm_num]
  simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (X : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul] using h

/-- The common outer windows around reduced fractions are disjoint for all
sufficiently large ambient intervals. -/
theorem eventually_b22OuterArcWidth_small :
    ∀ᶠ X : ℕ in atTop, 2 * b22OuterArcWidth X * (edgeTwo (2 * X) : ℝ) < 1 := by
  let c : ℕ := 663553
  have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (c ^ 6),
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)),
    eventually_log_nat_sq_le_vaughanScale] with X hX hLarge hLog hLogSq
  let Q := edgeTwo (2 * X)
  let k := Nat.log 2 (2 * X + 2)
  let s := b22VaughanScale X
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hs : 0 < s := zero_lt_one.trans_le (b22VaughanScale_one_le hX)
  have hX24 : s ^ 24 = (X : ℝ) := b22VaughanScale_pow_twentyFour X
  have hq : (Q : ℝ) ≤ 3 * s ^ 8 := by
    have h := (b22VaughanShortRange_scales hX).2
    push_cast at h
    change (Q : ℝ) + 1 ≤ 3 * s ^ 8 at h
    linarith only [h]
  have hK := two_log_bound_of_pow_le (Nat.pow_log_le_self 2 (show 2 * X + 2 ≠ 0 by omega))
  have hLog4 : Real.log (4 : ℝ) ≤ 3 := by
    exact (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)).trans_eq (by norm_num)
  have hFour : (↑(2 * X + 2 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (show 2 * X + 2 ≤ 4 * X by omega)
  have hL := Real.log_le_log (by positivity : (0 : ℝ) < (↑(2 * X + 2 : ℕ) : ℝ)) hFour
  rw [Real.log_mul (by norm_num) hX0.ne'] at hL
  change (k : ℝ) ≤ 2 * Real.log (↑(2 * X + 2 : ℕ) : ℝ) at hK
  have hk : (k : ℝ) ≤ 12 * Real.log (X : ℝ) := by linarith only [hK, hL, hLog4, hLog]
  have hk2 : (k : ℝ) ^ 2 ≤ 144 * s ^ 4 := calc
    _ ≤ (12 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    _ = 144 * (Real.log (X : ℝ)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLogSq (by norm_num)
  have hc : (c : ℝ) ≤ s ^ 4 := by
    have hPower : ((c : ℝ) ^ 6) ≤ X := by exact_mod_cast hLarge
    have hScale : s ^ 4 = (X : ℝ) ^ (1 / 6 : ℝ) := by rw [b22VaughanScale_pow]; norm_num
    have hRoot : ((c : ℝ) ^ 6) ^ (1 / 6 : ℝ) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]
      norm_num
    rw [hScale, ← hRoot]
    exact Real.rpow_le_rpow (by positivity) hPower (by norm_num)
  have hSmall : 2 * (256 * (Q : ℝ) * (k : ℝ) ^ 2) * (Q : ℝ) < (X : ℝ) := calc
    _ = 512 * (Q : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ 512 * (3 * s ^ 8) ^ 2 * (144 * s ^ 4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hq 2) (by norm_num))
        hk2 (sq_nonneg _) (by positivity)
    _ = 663552 * s ^ 20 := by ring
    _ < s ^ 4 * s ^ 20 := by
      apply mul_lt_mul_of_pos_right _ (pow_pos hs 20)
      exact (show (663552 : ℝ) < c by norm_num [c]).trans_le hc
    _ = (X : ℝ) := by rw [← pow_add]; exact hX24
  unfold b22OuterArcWidth
  have hHeight : (height (2 * X) : ℝ) = 256 * (Q : ℝ) * (k : ℝ) ^ 2 := by
    unfold height Q k
    push_cast
    rfl
  rw [hHeight, ← mul_div_assoc, div_mul_eq_mul_div]
  exact (div_lt_iff₀ hX0).2 (by simpa only [one_mul] using hSmall)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SharedPrimeArc

open Finset Filter MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Cost of restricting a shared-prime periodic product to the complement of
the frozen wide arcs. -/
def primeArcLiftCost (r Q : ℕ) (w : ℝ) : ℝ :=
  16 * w * (Q : ℝ) + 2 * ((Nat.log 2 Q : ℝ) + 1) / (r : ℝ)

theorem primeArcLiftCost_nonneg (r Q : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ primeArcLiftCost r Q w := by
  unfold primeArcLiftCost
  positivity

/-- A shared-prime periodic factor has small projected mass on the original
arc complement. The full-circle coefficient vanishes at this fixed target. -/
theorem norm_integral_rationalArcCover_compl_sharedPrime_le
    {n r Q : ℕ} {w : ℝ} (F : ℝ → ℂ) (hr : r.Prime) (hNot : ¬r ∣ n)
    (hQ : 0 < Q) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u) :
    ‖∫ x in 0..1, (rationalArcCover Q w)ᶜ.indicator
      (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) x‖ ≤
      primeArcLiftCost r Q w * ∫ u in 0..1, ‖F u‖ := by
  let A := rationalArcCover Q w
  let g (t : ℝ) := F ((r : ℝ) * t) * phase (-(n : ℝ) * t)
  let K : ℝ := 16 * (r : ℝ) * w * Q + 2 * ((Nat.log 2 Q : ℝ) + 1)
  let ω (j : ℕ) := phase (-(n : ℝ) * (j : ℝ) / r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hA : MeasurableSet A := measurableSet_rationalArcCover Q w
  have hC : Continuous g := by unfold g phase; fun_prop
  have hInt := hC.integrableOn_Ioc (a := (0 : ℝ)) (b := 1) (μ := volume)
  have hWide := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hInt.indicator hA)
  have hCompl := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hInt.indicator hA.compl)
  have hZero : ∑ j ∈ range r, ω j = 0 := sum_phase_lift_eq_zero hr.pos hNot
  have hFull : (∫ x in 0..1, g x) = 0 := by
    have h := integral_signedLiftMask_eq Set.univ n r F hr.pos MeasurableSet.univ hF hPeriod
    have hMask (u : ℝ) : signedLiftMask Set.univ n r u = 0 := by
      simpa only [signedLiftMask, Set.mem_univ, ite_true] using hZero
    simpa only [g, Set.indicator_univ, hMask, mul_zero, intervalIntegral.integral_zero, smul_zero] using h
  have hPartition : (∫ x in 0..1, A.indicator g x) +
      (∫ x in 0..1, Aᶜ.indicator g x) = 0 := by
    rw [← intervalIntegral.integral_add hWide hCompl]
    calc
      _ = ∫ x in 0..1, g x := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        by_cases hx : x ∈ A <;> simp [hx]
      _ = 0 := hFull
  have hOpp : (∫ x in 0..1, Aᶜ.indicator g x) = -(∫ x in 0..1, A.indicator g x) := by
    calc
      _ = ((∫ x in 0..1, A.indicator g x) + (∫ x in 0..1, Aᶜ.indicator g x)) -
          (∫ x in 0..1, A.indicator g x) := by abel
      _ = _ := by rw [hPartition, zero_sub]
  have hBound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖signedLiftMask A n r u‖ ≤ K :=
    primeArcCover_weighted_lifts_bound ω hr hQ hw hDisjoint hu.1 hu.2
      (fun j _ => (norm_circle_phase (-(n : ℝ) * (j : ℝ) / r)).le) hZero
  have hRatio : K / (r : ℝ) = primeArcLiftCost r Q w := by
    dsimp only [K, primeArcLiftCost]
    field_simp [hrR.ne']
  change ‖∫ x in 0..1, Aᶜ.indicator g x‖ ≤ _
  rw [hOpp, norm_neg, ← hRatio]
  exact norm_integral_signedLiftMask_le A n r F hr.pos hA hF hPeriod K hBound

theorem rationalArcCover_eq_wideArcs (n : ℕ) :
    rationalArcCover (edgeTwo n) (b22NormalizedArcWidth n) = wideArcs n := by
  ext x
  constructor
  · rintro ⟨q, a, hqa, hx⟩
    exact b22_mem_wideArcs_normalized.mpr ⟨q, a, hqa.1, hqa.2.1, hqa.2.2.1, hqa.2.2.2, hx⟩
  · intro hx
    obtain ⟨q, a, hq, hqCap, haq, hCop, hArc⟩ := b22_mem_wideArcs_normalized.mp hx
    exact ⟨q, a, ⟨hq, hqCap, haq, hCop⟩, hArc⟩

theorem eventually_b22WideArc_cover_disjoint :
    ∀ᶠ n : ℕ in atTop, 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1 := by
  filter_upwards [eventually_b22OuterArcWidth_small, eventually_ge_atTop (1 : ℕ)] with n hOuter hn
  have hWidth := b22NormalizedArcWidth_le_outer hn le_rfl (show n ≤ 2 * n by omega)
  have hQ : (edgeTwo n : ℝ) ≤ edgeTwo (2 * n) := by
    exact_mod_cast b22EdgeTwo_monotone (show n ≤ 2 * n by omega)
  have hScaled : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) ≤
      2 * b22OuterArcWidth n * (edgeTwo (2 * n) : ℝ) := by
    have hOuter0 := b22OuterArcWidth_nonneg n
    exact mul_le_mul (mul_le_mul_of_nonneg_left hWidth (by norm_num)) hQ (Nat.cast_nonneg _) (by positivity)
  exact hScaled.trans_lt hOuter

/-- Fixed-target bound on the actual B22 deep arcs for two continuous
one-periodic factors whose physical frequencies are multiples of the same prime. -/
theorem b22_sharedPrime_pair_le {n r : ℕ} (P S : ℝ → ℂ) (hr : r.Prime) (hNot : ¬r ∣ n)
    (hQ : 0 < edgeTwo n) (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : Continuous P) (hS : Continuous S)
    (hPPeriod : ∀ u : ℝ, ∀ j : ℕ, P (u + j) = P u)
    (hSPeriod : ∀ u : ℝ, ∀ j : ℕ, S (u + j) = S u) :
    ‖∫ x in 0..1, (wideArcs n)ᶜ.indicator
      (fun t => (P ((r : ℝ) * t) * S ((r : ℝ) * t)) * phase (-(n : ℝ) * t)) x‖ ≤
      primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) *
        (((∫ u in 0..1, ‖P u‖ ^ 2) + (∫ u in 0..1, ‖S u‖ ^ 2)) / 2) := by
  have hw : 0 ≤ b22NormalizedArcWidth n := by unfold b22NormalizedArcWidth; positivity
  have hPeriod (u : ℝ) (j : ℕ) : P (u + j) * S (u + j) = P u * S u := by
    rw [hPPeriod, hSPeriod]
  rw [← rationalArcCover_eq_wideArcs]
  refine (norm_integral_rationalArcCover_compl_sharedPrime_le (fun u => P u * S u)
    hr hNot hQ hw hDisjoint (hP.mul hS) hPeriod).trans ?_
  apply mul_le_mul_of_nonneg_left _ (primeArcLiftCost_nonneg r (edgeTwo n) hw)
  have hIntP : IntervalIntegrable (fun u => ‖P u‖ ^ 2) volume 0 1 := (hP.norm.pow 2).intervalIntegrable 0 1
  have hIntS : IntervalIntegrable (fun u => ‖S u‖ ^ 2) volume 0 1 := (hS.norm.pow 2).intervalIntegrable 0 1
  have hHalf : IntervalIntegrable (fun u => (‖P u‖ ^ 2 + ‖S u‖ ^ 2) / 2) volume 0 1 :=
    (hIntP.add hIntS).div_const 2
  calc
    _ ≤ ∫ u in 0..1, (‖P u‖ ^ 2 + ‖S u‖ ^ 2) / 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hP.mul hS).norm.intervalIntegrable 0 1) hHalf fun u _ => ?_
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖P u‖ - ‖S u‖)]
    _ = _ := by rw [intervalIntegral.integral_div, intervalIntegral.integral_add hIntP hIntS]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeMarkedPair

open Finset MeasureTheory AddCircle
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def markedAtomWeight (n r : ℕ) (z : ℕ → ℂ) (a : Atom) : ℂ :=
  (a.weight (b22VaughanMarkedRest n r a.short) : ℂ) * z a.short

private def markedQuotientCoefficient (n r : ℕ) (z : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ (atoms n .second).filter (fun a => a.physical = r * m), markedAtomWeight n r z a

private theorem markedAtomWeight_eq_zero_of_not_dvd (n r : ℕ) (z : ℕ → ℂ) (a : Atom)
    (hNot : ¬r ∣ a.long) : markedAtomWeight n r z a = 0 := by
  simp [markedAtomWeight, Atom.weight, b22VaughanMarkedRest_eq_zero_of_not_dvd hNot]

/-- Group the weights at the physical frequencies that are multiples of a fixed divisor. -/
def b22PhysicalQuotientCoefficient (n r : ℕ) (w : Atom → ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ (atoms n .second).filter (fun a => a.physical = r * m), w a

/-- If the physical support is in multiples of r, divide the frequency by r. -/
theorem b22AtomSeries_eq_physicalQuotient (n r : ℕ) (hr : 0 < r) (w : Atom → ℂ) (t : ℝ)
    (hSupport : ∀ a ∈ atoms n .second, ¬r ∣ a.physical → w a = 0) :
    atomFourierSeries (atoms n .second) w t =
      b22FiniteFrequencySeries (n / r) (b22PhysicalQuotientCoefficient n r w) ((r : ℝ) * t) := by
  let A := atoms n .second
  let T := range (n / r + 1)
  have hMap (a : Atom) (ha : a ∈ A) : a.physical / r ∈ T := by
    have hp : a.physical ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hp))
  unfold atomFourierSeries b22FiniteFrequencySeries
  rw [← sum_fiberwise_of_maps_to hMap]
  refine sum_congr rfl fun m _ => ?_
  unfold b22PhysicalQuotientCoefficient
  rw [sum_mul, sum_filter, sum_filter]
  refine sum_congr rfl fun a ha => ?_
  by_cases hP : r ∣ a.physical
  · have hEq : r * (a.physical / r) = a.physical := by rw [mul_comm, Nat.div_mul_cancel hP]
    have hIndex : a.physical / r = m ↔ a.physical = r * m := by
      constructor
      · intro hm
        rw [hm] at hEq
        exact hEq.symm
      · intro hm
        exact Nat.eq_of_mul_eq_mul_left hr (hEq.trans hm)
    by_cases hm : a.physical = r * m
    · rw [ite_eq_left (hIndex.mpr hm), ite_eq_left hm]
      congr 1
      unfold mode
      congr 1
      rw [hm]
      push_cast
      ring
    · rw [ite_eq_right (fun hx => hm (hIndex.mp hx)), ite_eq_right hm]
  · simp [hSupport a ha hP]

private theorem markedAtomSeries_eq_quotientSeries (n r : ℕ) (hr : 0 < r) (z : ℕ → ℂ) (t : ℝ) :
    atomFourierSeries (atoms n .second) (markedAtomWeight n r z) t =
      b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r z) ((r : ℝ) * t) := by
  apply b22AtomSeries_eq_physicalQuotient n r hr
  intro a ha hNot
  apply markedAtomWeight_eq_zero_of_not_dvd
  intro hD
  exact hNot ((b22Atom_physical_eq_mul ha).symm ▸ dvd_mul_of_dvd_right hD a.short)

theorem b22AtomPhysicalFiber_card_le (n m : ℕ) :
    ((atoms n .second).filter fun a => a.physical = m).card ≤ m.divisors.card ^ 2 := by
  let U := (atoms n .second).filter fun a => a.physical = m
  let D := m.divisors ×ˢ m.divisors
  let index (a : Atom) := (a.short, a.divisor)
  have hMap (a : Atom) (ha : a ∈ U) : index a ∈ D := by
    obtain ⟨haA, ham⟩ := mem_filter.mp ha
    obtain ⟨haShort, haDiv⟩ := mem_sigma.mp (mem_sigma.mp haA).2
    have hS := (mem_filter.mp haShort).1
    change a.short ∈ a.physical.divisors at hS
    have hD := (Nat.mem_divisors.mp (mem_filter.mp haDiv).1).1
    obtain ⟨hP, hp⟩ := Nat.mem_divisors.mp hS
    have hMember : a.divisor ∈ a.physical.divisors := Nat.mem_divisors.mpr ⟨hD.trans hP, hp⟩
    rw [ham] at hMember hS
    exact mem_product.mpr ⟨hS, hMember⟩
  have hInj : Set.InjOn index (U : Set Atom) := by
    rintro ⟨x, a, d⟩ hx ⟨y, b, e⟩ hy h
    have hX := (mem_filter.mp (show ⟨x, a, d⟩ ∈ U from hx)).2
    have hY := (mem_filter.mp (show ⟨y, b, e⟩ ∈ U from hy)).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact congrArg (fun u : ℕ => (⟨u, a, d⟩ : Atom)) (hX.trans hY.symm)
  simpa only [U, D, card_product, pow_two] using card_le_card_of_injOn index hMap hInj

private theorem norm_markedAtomWeight_le {n r : ℕ} {T : ℝ} {a : Atom} (z : ℕ → ℂ)
    (hr : 0 < r) (hrn : r ≤ n) (ha : a ∈ atoms n .second) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T) (hz : ∀ u, ‖z u‖ ≤ 1) :
    ‖markedAtomWeight n r z a‖ ≤ (1 + Real.log (n : ℝ)) * T := by
  let V := b22SecondaryCutoff n a.short
  let L := 1 + Real.log (n : ℝ)
  have hMu : ‖mu a.divisor‖ ≤ 1 := by
    unfold mu
    rw [Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a.divisor))
  have hTail : ‖b22VaughanMuFactor V (a.long / r)‖ ≤ T :=
    (norm_b22VaughanMuFactor_le _ _).trans (hDiv _ ((Nat.div_le_self _ _).trans (b22Atom_long_le ha)))
  have hLambda : ‖b22VaughanLambdaFactor V r‖ ≤ L := calc
    _ ≤ Real.log (r : ℝ) := norm_b22VaughanLambdaFactor_le_log _ _
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast hrn)
    _ ≤ _ := by dsimp [L]; linarith
  by_cases hM : r ∈ a.long.divisors
  · rw [markedAtomWeight, norm_mul, Complex.norm_real, Atom.weight,
      b22VaughanMarkedRest, ite_eq_left hM, norm_mul, norm_neg, norm_mul]
    have hT0 := zero_le_one.trans hT
    have hL0 := (norm_nonneg _).trans hLambda
    calc
      _ ≤ (1 * (L * T)) * 1 := by
        exact mul_le_mul
          (mul_le_mul hMu (mul_le_mul hLambda hTail (norm_nonneg _) hL0)
            (by positivity) zero_le_one)
          (hz a.short) (norm_nonneg _) (by positivity)
      _ = _ := by simp [L]
  · have hZ : markedAtomWeight n r z a = 0 := by
      simp [markedAtomWeight, Atom.weight, b22VaughanMarkedRest, hM]
    rw [hZ, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans hLambda) (zero_le_one.trans hT)

private theorem norm_markedQuotientCoefficient_le {n r m : ℕ} {T : ℝ} (z : ℕ → ℂ)
    (hr : 0 < r) (hrn : r ≤ n) (hm : r * m ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T) (hz : ∀ u, ‖z u‖ ≤ 1) :
    ‖markedQuotientCoefficient n r z m‖ ≤ T ^ 3 * (1 + Real.log (n : ℝ)) := by
  let A := (atoms n .second).filter fun a => a.physical = r * m
  let L := 1 + Real.log (n : ℝ)
  have hL0 : 0 ≤ L := by
    have hLog := Real.log_natCast_nonneg n
    dsimp [L]
    positivity
  have hCard : (A.card : ℝ) ≤ T ^ 2 := by
    have h := b22AtomPhysicalFiber_card_le n (r * m)
    exact (show (A.card : ℝ) ≤ ((r * m).divisors.card : ℝ) ^ 2 by exact_mod_cast h).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hDiv (r * m) hm) 2)
  calc
    _ ≤ ∑ a ∈ A, ‖markedAtomWeight n r z a‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ A, L * T := by
      exact sum_le_sum fun a ha =>
        norm_markedAtomWeight_le z hr hrn (mem_filter.mp ha).1 hT hDiv hz
    _ = (A.card : ℝ) * (L * T) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ T ^ 2 * (L * T) :=
      mul_le_mul_of_nonneg_right hCard (mul_nonneg hL0 (zero_le_one.trans hT))
    _ = _ := by dsimp [L]; ring

private theorem b22_markedQuotientSeries_energy_le {n r : ℕ} {T : ℝ} (z : ℕ → ℂ)
    (hr : 0 < r) (hrn : r ≤ n) (hT : 1 ≤ T)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T) (hz : ∀ u, ‖z u‖ ≤ 1) :
    (∫ t in 0..1, ‖b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r z) t‖ ^ 2) ≤
      (2 * (n : ℝ) / r) * (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hM : (↑(n / r : ℕ) : ℝ) ≤ (n : ℝ) / r :=
    (le_div_iff₀ hrR).2 (by exact_mod_cast Nat.div_mul_le_self n r)
  have hOne : (1 : ℝ) ≤ ↑(n / r : ℕ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le hr).2 (by simpa using hrn : 1 * r ≤ n)
  have hCount : (↑(n / r + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / r := by
    push_cast
    rw [mul_div_assoc]
    linarith only [hM, hOne]
  rw [integral_sq_norm_b22FiniteFrequencySeries]
  calc
    _ ≤ ∑ _ ∈ range (n / r + 1), (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2 := by
      refine sum_le_sum fun m hm => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hm' := (Nat.le_div_iff_mul_le hr).1 (Nat.le_of_lt_succ (mem_range.mp hm))
      exact norm_markedQuotientCoefficient_le z hr hrn (by simpa [mul_comm] using hm') hT hDiv hz
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      exact mul_le_mul_of_nonneg_right hCount (sq_nonneg _)

private theorem b22Phase_sharedPrime_mark_eq_integral (n r : ℕ) (hr : 0 < r) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r) lhs rhs =
      ∫ x in 0..1, (wideArcs n)ᶜ.indicator (fun t =>
        (b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r lhs) ((r : ℝ) * t) *
          b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r rhs) ((r : ℝ) * t)) *
            phase (-(n : ℝ) * t)) x := by
  rw [b22PhaseValue_eq_fourierCoeffOn, fourierCoeffOn_eq_integral,
    show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  have hPhase : fourier (-(n : ℤ)) (x : AddCircle ((1 : ℝ) - 0)) = phase (-(n : ℝ) * x) := by
    rw [fourier_coe_apply, phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  simp only [hPhase, smul_eq_mul]
  by_cases hx : x ∈ (wideArcs n)ᶜ
  · simp only [Set.indicator_of_mem hx]
    change phase (-(n : ℝ) * x) * (atomFourierSeries (atoms n .second) (markedAtomWeight n r lhs) x *
      atomFourierSeries (atoms n .second) (markedAtomWeight n r rhs) x) = _
    rw [markedAtomSeries_eq_quotientSeries n r hr lhs, markedAtomSeries_eq_quotientSeries n r hr rhs]
    exact mul_comm _ _
  · simp [hx]

/-- Both sides carry the original short Möbius phases and the same genuine
Vaughan prime. The bound holds on the original strict comparison and deep arcs. -/
theorem b22_sharedPrime_mark_norm_le {n r : ℕ} {T : ℝ} (hr : r.Prime) (hNot : ¬r ∣ n)
    (hrn : r ≤ n) (hT : 1 ≤ T) (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hQ : 0 < edgeTwo n) (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22SeparatedWeighted n (b22VaughanMarkedRest n r) (b22VaughanMarkedRest n r)‖ ≤
      (2 + Real.log 37 + 3 * Real.log (edgeTwo n : ℝ)) *
        (primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) *
          ((2 * (n : ℝ) / r) * (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2)) := by
  let C := primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n)
  let E := (2 * (n : ℝ) / r) * (T ^ 3 * (1 + Real.log (n : ℝ))) ^ 2
  have hC : 0 ≤ C := primeArcLiftCost_nonneg r (edgeTwo n) (by unfold b22NormalizedArcWidth; positivity)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine b22Separated_norm_le_of_phaseBound n (edgeTwo n) hQ le_rfl _ _ (mul_nonneg hC hE) ?_
  intro lhs rhs hL hR
  let P := b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r lhs)
  let S := b22FiniteFrequencySeries (n / r) (markedQuotientCoefficient n r rhs)
  rw [b22Phase_sharedPrime_mark_eq_integral n r hr.pos lhs rhs]
  have hBound := b22_sharedPrime_pair_le P S hr hNot hQ hDisjoint
    (continuous_b22FiniteFrequencySeries _ _) (continuous_b22FiniteFrequencySeries _ _)
    (b22FiniteFrequencySeries_translate _ _) (b22FiniteFrequencySeries_translate _ _)
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hLeft := b22_markedQuotientSeries_energy_le lhs hr.pos hrn hT hDiv hL
  have hRight := b22_markedQuotientSeries_energy_le rhs hr.pos hrn hT hDiv hR
  change ((∫ u in 0..1, ‖P u‖ ^ 2) + (∫ u in 0..1, ‖S u‖ ^ 2)) / 2 ≤ E
  change (∫ u in 0..1, ‖P u‖ ^ 2) ≤ E at hLeft
  change (∫ u in 0..1, ‖S u‖ ^ 2) ≤ E at hRight
  linarith only [hLeft, hRight]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SupportedPair

open Finset MeasureTheory AddCircle
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22AtomPhaseWeight (u : ℕ → ℕ → ℝ) (z : ℕ → ℂ) (a : Atom) : ℂ :=
  (a.weight (u a.short) : ℂ) * z a.short

theorem b22PhaseValue_eq_masked_integral (n : ℕ) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs = ∫ x in 0..1, (wideArcs n)ᶜ.indicator (fun t =>
      (atomFourierSeries (atoms n .second) (b22AtomPhaseWeight u lhs) t *
        atomFourierSeries (atoms n .second) (b22AtomPhaseWeight v rhs) t) * phase (-(n : ℝ) * t)) x := by
  rw [b22PhaseValue_eq_fourierCoeffOn, fourierCoeffOn_eq_integral,
    show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hPhase : fourier (-(n : ℤ)) (x : AddCircle ((1 : ℝ) - 0)) = phase (-(n : ℝ) * x) := by
    rw [fourier_coe_apply, phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  by_cases hx : x ∈ (wideArcs n)ᶜ
  · simp only [hPhase, smul_eq_mul, Set.indicator_of_mem hx]
    exact mul_comm _ _
  · simp [hx]

theorem b22PhaseValue_norm_le_sqrt_energy (n : ℕ) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    ‖b22PhaseValue n u v lhs rhs‖ ≤
      √(∫ x in 0..1, ‖atomFourierSeries (atoms n .second) (b22AtomPhaseWeight u lhs) x‖ ^ 2) *
      √(∫ x in 0..1, ‖atomFourierSeries (atoms n .second) (b22AtomPhaseWeight v rhs) x‖ ^ 2) := by
  let A := atoms n .second
  let P := atomFourierSeries A (b22AtomPhaseWeight u lhs)
  let S := atomFourierSeries A (b22AtomPhaseWeight v rhs)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hCont (w : Atom → ℂ) : Continuous (atomFourierSeries A w) := by
    unfold atomFourierSeries mode phase
    fun_prop
  have hInt : Integrable (fun x => ‖P x‖ * ‖S x‖) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((hCont _).norm.mul (hCont _).norm).intervalIntegrable 0 1))
  have hConj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hP : MemLp P (ENNReal.ofReal 2) μ := by simpa [P, μ] using memLp_atomFourierSeries A (b22AtomPhaseWeight u lhs)
  have hS : MemLp S (ENNReal.ofReal 2) μ := by simpa [S, μ] using memLp_atomFourierSeries A (b22AtomPhaseWeight v rhs)
  have hCS := integral_mul_norm_le_Lp_mul_Lq hConj hP hS
  rw [b22PhaseValue_eq_masked_integral]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ ∫ x, ‖P x‖ * ‖S x‖ ∂μ := by
      refine norm_integral_le_of_norm_le hInt (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ (wideArcs n)ᶜ
      · simp only [Set.indicator_of_mem hx, norm_mul, norm_circle_phase, mul_one, P, S, A]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hx, norm_zero]
        positivity
    _ ≤ _ := by simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using hCS

/-- Parseval bound after division of the frequencies, with an arbitrary
finite set containing the resulting support. -/
theorem b22QuotientSeries_energy_le {n r : ℕ} {w : Atom → ℂ} {C : ℝ} (S : Finset ℕ)
    (hSupport : ∀ a ∈ atoms n .second, ∀ m, a.physical = r * m → w a ≠ 0 → m ∈ S)
    (hCoef : ∀ m ≤ n / r, ‖b22PhysicalQuotientCoefficient n r w m‖ ≤ C) :
    (∫ t in 0..1, ‖b22FiniteFrequencySeries (n / r) (b22PhysicalQuotientCoefficient n r w) t‖ ^ 2) ≤
      (S.card : ℝ) * C ^ 2 := by
  let I := range (n / r + 1)
  let F := I.filter (· ∈ S)
  let c := b22PhysicalQuotientCoefficient n r w
  have hZero (m : ℕ) (hm : m ∉ S) : c m = 0 := by
    exact sum_eq_zero fun a ha =>
      not_not.mp (fun hNZ => hm (hSupport a (mem_filter.mp ha).1 m (mem_filter.mp ha).2 hNZ))
  rw [integral_sq_norm_b22FiniteFrequencySeries]
  change ∑ m ∈ I, ‖c m‖ ^ 2 ≤ _
  calc
    _ = ∑ m ∈ F, ‖c m‖ ^ 2 := by
      rw [show F = I.filter (· ∈ S) from rfl, sum_filter]
      exact sum_congr rfl fun m _ => by
        by_cases hm : m ∈ S
        · simp [hm]
        · simp [hm, hZero m hm]
    _ ≤ ∑ _ ∈ F, C ^ 2 := sum_le_sum fun m hm =>
      pow_le_pow_left₀ (norm_nonneg _) (hCoef m (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))) 2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (show F ⊆ S from fun m hm =>
        (mem_filter.mp hm).2)) (sq_nonneg C)

theorem b22AtomSeries_energy_le {n : ℕ} {w : Atom → ℂ} {C : ℝ} (S : Finset ℕ)
    (hSupport : ∀ a ∈ atoms n .second, w a ≠ 0 → a.physical ∈ S)
    (hCoef : ∀ m ≤ n, ‖b22PhysicalQuotientCoefficient n 1 w m‖ ≤ C) :
    (∫ t in 0..1, ‖atomFourierSeries (atoms n .second) w t‖ ^ 2) ≤ (S.card : ℝ) * C ^ 2 := by
  have hSeries t := b22AtomSeries_eq_physicalQuotient n 1 Nat.one_pos w t (by simp)
  simp only [Nat.div_one, Nat.cast_one, one_mul] at hSeries
  simp_rw [hSeries]
  have hs (a : Atom) (ha : a ∈ atoms n .second) (m : ℕ) (hm : a.physical = 1 * m)
      (hw : w a ≠ 0) : m ∈ S := by simpa only [hm, one_mul] using hSupport a ha hw
  simpa only [Nat.div_one] using b22QuotientSeries_energy_le (n := n) (r := 1) S hs (by simpa using hCoef)

theorem norm_b22PhysicalQuotientCoefficient_le {n r m : ℕ} {T C : ℝ} {w : Atom → ℂ}
    (hDivisor : ((r * m).divisors.card : ℝ) ≤ T) (hC : 0 ≤ C)
    (hWeight : ∀ a ∈ atoms n .second, ‖w a‖ ≤ C) :
    ‖b22PhysicalQuotientCoefficient n r w m‖ ≤ T ^ 2 * C := by
  let A := (atoms n .second).filter fun a => a.physical = r * m
  have hCard : (A.card : ℝ) ≤ T ^ 2 :=
    (show (A.card : ℝ) ≤ ((r * m).divisors.card : ℝ) ^ 2 by
      exact_mod_cast b22AtomPhysicalFiber_card_le n (r * m)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hDivisor 2)
  calc
    _ ≤ ∑ a ∈ A, ‖w a‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ A, C := sum_le_sum fun a ha => hWeight a (mem_filter.mp ha).1
    _ = (A.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard hC

theorem norm_b22AtomWeight_le_of_norm_value_le {a : Atom} {u : ℕ → ℝ} {C : ℝ}
    (hu : ‖u a.long‖ ≤ C) : ‖a.weight u‖ ≤ C := by
  have hMu : ‖mu a.divisor‖ ≤ 1 := by
    unfold mu
    rw [Real.norm_eq_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := a.divisor))
  rw [Atom.weight, norm_mul, norm_neg]
  exact (mul_le_mul hMu hu (norm_nonneg _) zero_le_one).trans_eq (one_mul C)

theorem norm_b22AtomPhaseWeight_le {n : ℕ} {u : ℕ → ℕ → ℝ} {z : ℕ → ℂ} {C : ℝ}
    {a : Atom} (ha : a ∈ atoms n .second) (hC : 0 ≤ C)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ C) (hz : ∀ a, ‖z a‖ ≤ 1) :
    ‖b22AtomPhaseWeight u z a‖ ≤ C := by
  rw [b22AtomPhaseWeight, norm_mul, Complex.norm_real]
  exact (mul_le_mul (norm_b22AtomWeight_le_of_norm_value_le (hu a ha))
    (hz _) (norm_nonneg _) hC).trans_eq (mul_one C)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanRowIntervals

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The preimages of two half-open product ranges cut out an integer interval
inside the original long-factor range. -/
theorem mem_Ico_productRanges {u x : ℕ} (hu : 0 < u) (hx : 0 < x)
    (v lo hi pLo pHi mLo mHi : ℕ) :
    v ∈ Ico (max lo (max (pLo ⌈/⌉ u) (mLo ⌈/⌉ x)))
        (min hi (min (pHi ⌈/⌉ u) (mHi ⌈/⌉ x))) ↔
      v ∈ Ico lo hi ∧ u * v ∈ Ico pLo pHi ∧ x * v ∈ Ico mLo mHi := by
  have upper {k r : ℕ} (hk : 0 < k) : v < r ⌈/⌉ k ↔ k * v < r := by
    simp only [lt_iff_not_ge, ceilDiv_le_iff_le_mul hk]
  simp only [mem_Ico, max_le_iff, lt_min_iff, ceilDiv_le_iff_le_mul hu, ceilDiv_le_iff_le_mul hx,
    upper hu, upper hx]
  tauto

/-- The lower endpoint of the long-factor interval for fixed product boxes. -/
def vaughanBoxRowLo (lo u x : ℕ) (c : DyadicCell × DyadicCell) : ℕ :=
  max lo (max ((c.1.2 * 2 ^ c.1.1) ⌈/⌉ u) ((c.2.2 * 2 ^ c.2.1) ⌈/⌉ x))

/-- The upper endpoint also imposes the physical bound on the outer product. -/
def vaughanBoxRowHi (hi cap u x : ℕ) (c : DyadicCell × DyadicCell) : ℕ :=
  min hi (min (((c.1.2 + 1) * 2 ^ c.1.1) ⌈/⌉ u)
    ((min (cap + 1) ((c.2.2 + 1) * 2 ^ c.2.1)) ⌈/⌉ x))

theorem vaughanBoxRowHi_le (hi cap u x : ℕ) (c : DyadicCell × DyadicCell) :
    vaughanBoxRowHi hi cap u x c ≤ hi :=
  min_le_left _ _

/-- The endpoints implement all original product conditions, including the cap. -/
theorem mem_vaughanBoxRow {u x : ℕ} (hu : 0 < u) (hx : 0 < x)
    (v lo hi cap : ℕ) (c : DyadicCell × DyadicCell) :
    v ∈ Ico (vaughanBoxRowLo lo u x c) (vaughanBoxRowHi hi cap u x c) ↔
      v ∈ Ico lo hi ∧ u * v ∈ dyadicCell c.1 ∧ x * v ∈ dyadicCell c.2 ∧ x * v ≤ cap := by
  unfold vaughanBoxRowLo vaughanBoxRowHi
  rw [mem_Ico_productRanges hu hx]
  simp only [dyadicCell, mem_Ico, lt_min_iff, Nat.lt_succ_iff]
  tauto

/-- Fixing both dyadic levels gives disjoint long-factor intervals in each row. -/
theorem vaughanBoxRows_disjoint {u x : ℕ} (hu : 0 < u) (hx : 0 < x)
    (lo hi cap : ℕ) {c d : DyadicCell × DyadicCell}
    (hFirst : c.1.1 = d.1.1) (hSecond : c.2.1 = d.2.1) (hne : c ≠ d) :
    Disjoint (Ico (vaughanBoxRowLo lo u x c) (vaughanBoxRowHi hi cap u x c))
      (Ico (vaughanBoxRowLo lo u x d) (vaughanBoxRowHi hi cap u x d)) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨_, hvp, hvm, _⟩ := (mem_vaughanBoxRow hu hx v lo hi cap c).1 hv
  obtain ⟨_, hwp, hwm, _⟩ := (mem_vaughanBoxRow hu hx v lo hi cap d).1 hw
  by_cases hEq : c.1 = d.1
  · have hDiff : c.2 ≠ d.2 := fun h => hne (Prod.ext hEq h)
    exact disjoint_left.mp (dyadicCell_disjoint_of_same_level hSecond hDiff) hvm hwm
  · exact disjoint_left.mp (dyadicCell_disjoint_of_same_level hFirst hEq) hvp hwp

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanLongBlock

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The two-factor convolution restricted to one pair of factor blocks. -/
def b22VaughanLongBlockWeight (U : Finset ℕ) (vLo vHi : ℕ) (γ β : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ u ∈ p.divisors, if u ∈ U ∧ p / u ∈ Ico vLo vHi then γ u * β (p / u) else 0

/-- A pair of actual interval blocks can be oriented with the smaller factor
as the row coordinate, interchanging the weights at the same time. -/
theorem b22VaughanLongBlockWeight_swap (uLo uHi vLo vHi : ℕ) (γ β : ℕ → ℝ) (p : ℕ) :
    b22VaughanLongBlockWeight (Ico uLo uHi) vLo vHi γ β p =
      b22VaughanLongBlockWeight (Ico vLo vHi) uLo uHi β γ p := by
  let f (u v : ℕ) := if u ∈ Ico uLo uHi ∧ v ∈ Ico vLo vHi then γ u * β v else 0
  calc
    _ = ∑ t ∈ p.divisorsAntidiagonal, f t.1 t.2 := (Nat.sum_divisorsAntidiagonal f).symm
    _ = ∑ v ∈ p.divisors, f (p / v) v := Nat.sum_divisorsAntidiagonal' f
    _ = _ := by
      unfold b22VaughanLongBlockWeight
      exact sum_congr rfl fun v _ => by simp only [f, and_comm, mul_comm]

/-- On the original two product coordinates, expanding a restricted
two-factor convolution gives exactly the row intervals used by the sieve. -/
theorem sum_b22VaughanLongBlockWeight_eq_rows
    (U : Finset ℕ) (vLo vHi cap a : ℕ) (C : DyadicCell × DyadicCell)
    (γ β : ℕ → ℝ) (w : ℕ → ℂ)
    (ha : 0 < a) (hU : ∀ u ∈ U, 0 < u) (hvLo : 0 < vLo) :
    (∑ p ∈ (Icc 1 (cap / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2),
      (b22VaughanLongBlockWeight U vLo vHi γ β p : ℂ) * w p) =
      ∑ u ∈ U, (γ u : ℂ) *
        ∑ v ∈ Ico (vaughanBoxRowLo vLo u (a * u) C) (vaughanBoxRowHi vHi cap u (a * u) C),
          (β v : ℂ) * w (u * v) := by
  classical
  let W (p : ℕ) := p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2
  let B (u : ℕ) := Icc 1 ((cap / a) / u)
  let G (u v : ℕ) := u ∈ U ∧ v ∈ Ico vLo vHi ∧ u * v ∈ dyadicCell C.1 ∧ a * (u * v) ∈ dyadicCell C.2
  let F (u v : ℕ) := (γ u : ℂ) * (β v : ℂ) * w (u * v)
  let T (u v : ℕ) := if G u v then F u v else 0
  let J (u : ℕ) := Ico (vaughanBoxRowLo vLo u (a * u) C) (vaughanBoxRowHi vHi cap u (a * u) C)
  have hExpand (p : ℕ) :
      (if W p then (b22VaughanLongBlockWeight U vLo vHi γ β p : ℂ) * w p else 0) =
        ∑ u ∈ p.divisors, T u (p / u) := by
    by_cases hW : W p
    · rw [ite_eq_left hW, b22VaughanLongBlockWeight, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun u hu => ?_
      have hp : u * (p / u) = p := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1
      dsimp only [T, G, F]
      rw [hp]
      by_cases hSupp : u ∈ U ∧ p / u ∈ Ico vLo vHi
      · rw [ite_eq_left hSupp, ite_eq_left ⟨hSupp.1, hSupp.2, hW.1, hW.2⟩, Complex.ofReal_mul]
      · rw [ite_eq_right hSupp, ite_eq_right (fun h => hSupp ⟨h.1, h.2.1⟩),
          Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right hW]
      symm
      refine sum_eq_zero fun u hu => ?_
      dsimp only [T, G, F]
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]
      exact ite_eq_right fun h => hW ⟨h.2.2.1, h.2.2.2⟩
  have hSupport : (Icc 1 (cap / a)).sigma (fun u => (B u).filter (G u)) = U.sigma J := by
    ext t
    rcases t with ⟨u, v⟩
    simp only [mem_sigma, mem_filter]
    constructor
    · rintro ⟨hu, hv, huU, hvV, hpC, hmC⟩
      have huPos := (mem_Icc.mp hu).1
      have hvM : v * u ≤ cap / a := (Nat.le_div_iff_mul_le huPos).mp (mem_Icc.mp hv).2
      have hm : (a * u) * v ≤ cap := by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hvM
      exact ⟨huU, (mem_vaughanBoxRow huPos (Nat.mul_pos ha huPos) v vLo vHi cap C).2
        ⟨hvV, hpC, (by simpa only [Nat.mul_assoc] using hmC), hm⟩⟩
    · rintro ⟨huU, hv⟩
      have huPos := hU u huU
      obtain ⟨hvV, hpC, hmC, hm⟩ :=
        (mem_vaughanBoxRow huPos (Nat.mul_pos ha huPos) v vLo vHi cap C).1 hv
      have hvPos := hvLo.trans_le (mem_Ico.mp hvV).1
      have hvM : v * u ≤ cap / a := (Nat.le_div_iff_mul_le ha).2 (by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hm)
      have huM : u ≤ cap / a := by
        calc
          u ≤ v * u := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right u hvPos
          _ ≤ _ := hvM
      exact ⟨mem_Icc.mpr ⟨huPos, huM⟩,
        mem_Icc.mpr ⟨hvPos, (Nat.le_div_iff_mul_le huPos).2 hvM⟩,
        huU, hvV, hpC, (by simpa only [Nat.mul_assoc] using hmC)⟩
  calc
    _ = ∑ p ∈ Icc 1 (cap / a), ∑ u ∈ p.divisors, T u (p / u) := by
      rw [sum_filter]
      exact sum_congr rfl fun p _ => hExpand p
    _ = ∑ u ∈ Icc 1 (cap / a), ∑ v ∈ B u, T u v := sum_divisorSplits_eq _ T
    _ = ∑ u ∈ Icc 1 (cap / a), ∑ v ∈ (B u).filter (G u), F u v :=
      sum_congr rfl fun u _ => (sum_filter _ _).symm
    _ = ∑ u ∈ U, ∑ v ∈ J u, F u v := by rw [sum_sigma', sum_sigma', hSupport]
    _ = _ := by simp only [F, J, mul_sum, mul_assoc]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOneWeights

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The restricted convolution on the short side of the zeta-weighted
term in the actual Vaughan main part. -/
def b22VaughanMainShortPair (V : ℕ) : ArithmeticFunction ℝ :=
  truncate (μ : ArithmeticFunction ℝ) V * truncate ArithmeticFunction.vonMangoldt V

theorem vaughanMain_eq_typeOne (V : ℕ) :
    vaughanMain V = truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log -
      b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ) + truncate ArithmeticFunction.vonMangoldt V :=
  rfl

theorem norm_truncate_moebius_le_one (V u : ℕ) :
    ‖truncate (μ : ArithmeticFunction ℝ) V u‖ ≤ 1 := by
  change ‖if u ≤ V then mu u else 0‖ ≤ 1
  split_ifs
  · rw [Real.norm_eq_abs]
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := u))
  · simp

theorem norm_truncate_vonMangoldt_le_log (V u : ℕ) :
    ‖truncate ArithmeticFunction.vonMangoldt V u‖ ≤ Real.log (V : ℝ) := by
  change ‖if u ≤ V then lambda u else 0‖ ≤ Real.log (V : ℝ)
  by_cases hu : u = 0
  · subst u
    simpa [lambda, Nat.zero_le V] using Real.log_natCast_nonneg V
  by_cases h : u ≤ V
  · rw [ite_eq_left h, Real.norm_eq_abs, abs_of_nonneg
      (show 0 ≤ lambda u from ArithmeticFunction.vonMangoldt_nonneg)]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hu) (by exact_mod_cast h))
  · simpa only [ite_eq_right h, norm_zero] using Real.log_natCast_nonneg V

theorem b22VaughanMainShortPair_apply (V u : ℕ) :
    b22VaughanMainShortPair V u =
      ∑ d ∈ u.divisors, truncate (μ : ArithmeticFunction ℝ) V d * truncate ArithmeticFunction.vonMangoldt V (u / d) := by
  rw [b22VaughanMainShortPair, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal fun d v => truncate (μ : ArithmeticFunction ℝ) V d *
    truncate ArithmeticFunction.vonMangoldt V v

theorem b22VaughanMainShortPair_eq_zero {V u : ℕ} (hu : V ^ 2 < u) :
    b22VaughanMainShortPair V u = 0 := by
  rw [b22VaughanMainShortPair_apply]
  refine sum_eq_zero fun d hd => ?_
  by_cases h : d ≤ V
  · have hq : ¬u / d ≤ V := by
      intro hq
      have hMul := Nat.mul_le_mul h hq
      rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, ← pow_two] at hMul
      exact (not_le_of_gt hu) hMul
    change truncate (μ : ArithmeticFunction ℝ) V d * (if u / d ≤ V then lambda (u / d) else 0) = 0
    rw [ite_eq_right hq, mul_zero]
  · change (if d ≤ V then mu d else 0) * truncate ArithmeticFunction.vonMangoldt V (u / d) = 0
    rw [ite_eq_right h, zero_mul]

theorem norm_b22VaughanMainShortPair_le (V u : ℕ) :
    ‖b22VaughanMainShortPair V u‖ ≤ Real.log (V : ℝ) * (natDivisorCount u : ℝ) := by
  rw [b22VaughanMainShortPair_apply]
  calc
    _ ≤ ∑ d ∈ u.divisors, ‖truncate (μ : ArithmeticFunction ℝ) V d *
        truncate ArithmeticFunction.vonMangoldt V (u / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ u.divisors, Real.log (V : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul]
      exact (mul_le_mul (norm_truncate_moebius_le_one V d) (norm_truncate_vonMangoldt_le_log V (u / d))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, natDivisorCount, mul_comm]

theorem b22VaughanLogFactor_monotone : Monotone (ArithmeticFunction.log : ℕ → ℝ) := by
  intro u v huv
  simp only [ArithmeticFunction.log_apply]
  by_cases hu : u = 0
  · simpa only [hu, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg v
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hu) (by exact_mod_cast huv)

theorem b22VaughanLogFactor_nonneg_le {v N : ℕ} (h : v ≤ N) :
    0 ≤ ArithmeticFunction.log v ∧ ArithmeticFunction.log v ≤ Real.log (N : ℝ) :=
  ⟨Real.log_natCast_nonneg v, b22VaughanLogFactor_monotone h⟩

theorem b22VaughanZetaFactor_monotone : Monotone ((ζ : ArithmeticFunction ℝ) : ℕ → ℝ) := by
  intro u v huv
  simp only [ArithmeticFunction.natCoe_apply]
  by_cases hu : u = 0
  · simpa [hu] using (show (0 : ℝ) ≤ (↑(ζ v) : ℝ) from Nat.cast_nonneg _)
  · have hv := Nat.ne_of_gt ((Nat.pos_of_ne_zero hu).trans_le huv)
    simp only [ArithmeticFunction.zeta_apply_ne hu, ArithmeticFunction.zeta_apply_ne hv, le_refl]

theorem b22VaughanZetaFactor_nonneg_le (v : ℕ) :
    0 ≤ (ζ : ArithmeticFunction ℝ) v ∧ (ζ : ArithmeticFunction ℝ) v ≤ 1 := by
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  split_ifs <;> norm_num

private theorem b22VaughanTypeOneLongBlock_full_eq_mul (U : Finset ℕ) (cap p : ℕ)
    (γ β : ArithmeticFunction ℝ) (hp : p ≤ cap)
    (hγ : ∀ u ∈ p.divisors, u ∉ U → γ u = 0) :
    b22VaughanLongBlockWeight U 1 (cap + 1) γ β p = (γ * β) p := by
  rw [b22VaughanLongBlockWeight, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun u v => γ u * β v)]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hDvd, hpNe⟩ := Nat.mem_divisors.mp hu
  have hpPos := Nat.pos_of_ne_zero hpNe
  have huPos := Nat.pos_of_dvd_of_pos hDvd hpPos
  have hv : p / u ∈ Ico 1 (cap + 1) := mem_Ico.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hpPos hDvd) huPos, Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hp)⟩
  by_cases hU : u ∈ U
  · rw [ite_eq_left ⟨hU, hv⟩]
  · rw [ite_eq_right (fun h => hU h.1), hγ u hu hU, zero_mul]

/-- A full positive long axis and the genuine Möbius cutoff recover the
first one-free-factor term of the original Vaughan main part. -/
theorem b22VaughanTypeOneLog_full_eq (V cap p : ℕ) (hp : p ≤ cap) :
    b22VaughanLongBlockWeight (Icc 1 V) 1 (cap + 1)
      (truncate (μ : ArithmeticFunction ℝ) V) ArithmeticFunction.log p =
      (truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log) p := by
  refine b22VaughanTypeOneLongBlock_full_eq_mul _ cap p _ _ hp fun u hu hn => ?_
  have hPos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
  change (if u ≤ V then mu u else 0) = 0
  exact ite_eq_right fun h => hn (mem_Icc.mpr ⟨hPos, h⟩)

/-- A full positive long axis and the support up to the square of the
cutoff recover the second one-free-factor term. -/
theorem b22VaughanTypeOneZeta_full_eq (V cap p : ℕ) (hp : p ≤ cap) :
    b22VaughanLongBlockWeight (Icc 1 (V ^ 2)) 1 (cap + 1)
      (b22VaughanMainShortPair V) (ζ : ArithmeticFunction ℝ) p =
      (b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ)) p := by
  refine b22VaughanTypeOneLongBlock_full_eq_mul _ cap p _ _ hp fun u hu hn => ?_
  have hPos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
  exact b22VaughanMainShortPair_eq_zero (lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨hPos, h⟩))

/-- The short cutoff term is a restricted convolution with the long
factor fixed at one. -/
theorem b22VaughanCutoff_eq_unit_block (V p : ℕ) :
    b22VaughanLongBlockWeight (Icc 1 V) 1 2
      (truncate ArithmeticFunction.vonMangoldt V) (ζ : ArithmeticFunction ℝ) p =
      truncate ArithmeticFunction.vonMangoldt V p := by
  by_cases hp : p = 0
  · subst p
    simp [b22VaughanLongBlockWeight]
  have hpPos := Nat.pos_of_ne_zero hp
  have hDiv : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hp⟩
  calc
    _ = if p ∈ Icc 1 V ∧ p / p ∈ Ico 1 2 then
        truncate ArithmeticFunction.vonMangoldt V p * (ζ : ArithmeticFunction ℝ) (p / p) else 0 := by
      unfold b22VaughanLongBlockWeight
      refine sum_eq_single p (fun u hu hne => ?_) (fun h => (h hDiv).elim)
      refine ite_eq_right fun h => ?_
      obtain ⟨hl, hh⟩ := mem_Ico.mp h.2
      have hOne : p / u = 1 := by omega
      have hMul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1
      rw [hOne, Nat.mul_one] at hMul
      exact hne hMul
    _ = _ := by
      rw [Nat.div_self hpPos]
      by_cases h : p ≤ V
      · rw [ite_eq_left ⟨mem_Icc.mpr ⟨hpPos, h⟩, mem_Ico.mpr ⟨le_rfl, by decide⟩⟩]
        simp
      · rw [ite_eq_right (fun t => h (mem_Icc.mp t.1).2)]
        change 0 = if p ≤ V then lambda p else 0
        rw [ite_eq_right h]

/-- Both Type I terms can use the same left window up to the square cutoff. -/
theorem b22VaughanTypeOneLog_squareWindow_eq (V cap p : ℕ) (hV : 1 ≤ V) (hp : p ≤ cap) :
    b22VaughanLongBlockWeight (Ico 1 (V ^ 2 + 1)) 1 (cap + 1)
      (truncate (μ : ArithmeticFunction ℝ) V) ArithmeticFunction.log p =
      (truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log) p := by
  refine b22VaughanTypeOneLongBlock_full_eq_mul _ cap p _ _ hp fun u hu hn => ?_
  have huPos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
  have hV2 : V ≤ V ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left V hV
  change (if u ≤ V then mu u else 0) = 0
  exact ite_eq_right fun huv => hn (mem_Ico.mpr ⟨huPos, Nat.lt_succ_of_le (huv.trans hV2)⟩)

theorem b22VaughanTypeOneZeta_squareWindow_eq (V cap p : ℕ) (hp : p ≤ cap) :
    b22VaughanLongBlockWeight (Ico 1 (V ^ 2 + 1)) 1 (cap + 1)
      (b22VaughanMainShortPair V) (ζ : ArithmeticFunction ℝ) p =
      (b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ)) p := by
  have hI : Ico 1 (V ^ 2 + 1) = Icc 1 (V ^ 2) := by
    ext u
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [hI]
  exact b22VaughanTypeOneZeta_full_eq V cap p hp

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SecondaryWaves

open Finset
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

namespace B22SecondaryWaves

open DyadicMixedB4Geometric (wave)
open B12TypeI (suffixLogIncrement)

/-- The logarithmic suffix, short convolution, and remaining Mangoldt term. -/
abbrev Tag := (Σ _ : ℕ, ℕ) ⊕ (ℕ ⊕ ℕ)
abbrev Index := Σ _ : ℕ, Tag

def shortBand (n : ℕ) : Finset ℕ := Ioc (edgeOne n) (edgeTwo n)

def tags (n a : ℕ) : Finset Tag :=
  let D := b22SecondaryCutoff n a
  ((Icc 1 D).sigma fun u => Ico (cutoff n / u) (n / (a * u))).disjSum
    ((Icc 1 (D ^ 2)).disjSum (Ioc (cutoff n) (min D (n / a))))

def indices (n : ℕ) : Finset Index := (shortBand n).sigma (tags n)

def factor : Tag → ℕ
  | .inl i => i.1
  | .inr (.inl u) => u
  | .inr (.inr k) => k

def step (i : Index) : ℕ := i.1 * factor i.2

def lower (n : ℕ) : Tag → ℕ
  | .inl i => i.2
  | .inr (.inl u) => cutoff n / u
  | .inr (.inr _) => 0

def upper (n a : ℕ) : Tag → ℕ
  | .inl i => n / (a * i.1)
  | .inr (.inl u) => n / (a * u)
  | .inr (.inr _) => 1

def coefficient (n a : ℕ) : Tag → ℂ
  | .inl i => (truncate (μ : ArithmeticFunction ℝ) (b22SecondaryCutoff n a) i.1 : ℂ) *
      (suffixLogIncrement (cutoff n / i.1) i.2 : ℂ)
  | .inr (.inl u) => -(b22VaughanMainShortPair (b22SecondaryCutoff n a) u : ℂ)
  | .inr (.inr k) => lambda k

def weight (n : ℕ) (θ : ℕ → ℂ) (i : Index) : ℂ :=
  ((mobiusWeight n i.1 : ℂ) * θ i.1) * coefficient n i.1 i.2

theorem cutoff_square_mul_le (n a : ℕ) :
    a * b22SecondaryCutoff n a ^ 2 ≤ verifiedStepCap n := by
  unfold b22SecondaryCutoff
  calc
    _ ≤ a * (verifiedStepCap n / a) := Nat.mul_le_mul_left a (Nat.sqrt_le' _)
    _ ≤ _ := Nat.mul_comm a _ ▸ Nat.div_mul_le_self _ _

private theorem le_square (D : ℕ) : D ≤ D ^ 2 := by
  cases D with
  | zero => decide
  | succ D =>
      simpa only [pow_two, mul_one] using
        Nat.mul_le_mul_left (D + 1) (show 1 ≤ D + 1 by omega)

theorem step_bounds {n : ℕ} {i : Index} (hi : i ∈ indices n) :
    0 < step i ∧ step i ≤ verifiedStepCap n := by
  rcases i with ⟨a, i⟩
  obtain ⟨ha, hi⟩ := mem_sigma.mp hi
  have ha0 : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
  have h (h0 : 0 < factor i) (hD : factor i ≤ b22SecondaryCutoff n a ^ 2) :
      0 < step ⟨a, i⟩ ∧ step ⟨a, i⟩ ≤ verifiedStepCap n :=
    ⟨Nat.mul_pos ha0 h0, (Nat.mul_le_mul_left a hD).trans (cutoff_square_mul_le n a)⟩
  cases i with
  | inl i =>
      have hu := mem_Icc.mp (mem_sigma.mp (inl_mem_disjSum.mp hi)).1
      exact h hu.1 (hu.2.trans (le_square _))
  | inr i =>
      have hi := inr_mem_disjSum.mp hi
      cases i with
      | inl u =>
          have hu := mem_Icc.mp (inl_mem_disjSum.mp hi)
          exact h hu.1 hu.2
      | inr k =>
          have hk := mem_Ioc.mp (inr_mem_disjSum.mp hi)
          exact h ((Nat.zero_le _).trans_lt hk.1) ((hk.2.trans (min_le_left ..)).trans (le_square _))

theorem upper_le {n : ℕ} {i : Index} (hi : i ∈ indices n) :
    upper n i.1 i.2 ≤ n / step i := by
  rcases i with ⟨a, i⟩
  cases i with
  | inl i => rfl
  | inr i =>
      cases i with
      | inl i => rfl
      | inr k =>
          obtain ⟨ha, ht⟩ := mem_sigma.mp hi
          have ha0 : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1
          have hk := (mem_Ioc.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp ht))).2.trans
            (min_le_right _ _)
          have hprod : a * k ≤ n := by
            simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hk
          exact Nat.succ_le_of_lt (Nat.div_pos hprod (step_bounds hi).1)

private theorem sum_second_atoms_shortLong {G : Type*} [AddCommMonoid G]
    (n : ℕ) (f : ℕ → ℕ → ℕ → G) :
    (∑ r ∈ atoms n .second, f r.short r.long r.divisor) =
      ∑ a ∈ shortBand n, ∑ k ∈ Ioc (cutoff n) (n / a),
        ∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff n), f a k d := by
  let T : Finset Atom := (shortBand n).sigma fun a => (Ioc (cutoff n) (n / a)).sigma
    fun _ => a.divisors.filter (fun d => d ≤ cutoff n)
  calc
    _ = ∑ t ∈ T, f t.1 t.2.1 t.2.2 := by
      refine sum_bij' (fun r _ => (⟨r.short, r.long, r.divisor⟩ : Atom))
        (fun t _ => (⟨t.1 * t.2.1, t.1, t.2.2⟩ : Atom)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨m, a, d⟩ hr
        obtain ⟨hm, hao, hd⟩ := (mem_sigma.mp hr).imp id mem_sigma.mp
        obtain ⟨hadvd, hal, hau, hak⟩ := mem_filter.mp hao
        exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hal, hau⟩,
          mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hak, Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hm))⟩, hd⟩⟩
      · rintro ⟨a, k, d⟩ ht
        obtain ⟨ha, hk, hd⟩ := (mem_sigma.mp ht).imp id mem_sigma.mp
        obtain ⟨hal, hau⟩ := mem_Ioc.mp ha
        obtain ⟨hkl, hku⟩ := mem_Ioc.mp hk
        have ha0 : 0 < a := (Nat.zero_le _).trans_lt hal
        have hk0 : 0 < k := (Nat.zero_le _).trans_lt hkl
        have hm : a * k ≤ n := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hku
        have hdiv : a * k / a = k := Nat.mul_div_cancel_left k ha0
        exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm), mem_sigma.mpr
          ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, (Nat.mul_pos ha0 hk0).ne'⟩,
            hal, hau, by change cutoff n < a * k / a; rwa [hdiv]⟩, hd⟩⟩
      · rintro ⟨m, a, d⟩ hr
        have ha := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hr).2).1).1
        change (⟨a * (m / a), a, d⟩ : Atom) = ⟨m, a, d⟩
        rw [Nat.mul_div_cancel' ha]
      · rintro ⟨a, k, d⟩ ht
        have ha0 : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_sigma.mp ht).1).1
        change (⟨a, a * k / a, d⟩ : Atom) = ⟨a, k, d⟩
        rw [Nat.mul_div_cancel_left k ha0]
      · intro _ _
        rfl
    _ = _ := by simp only [T, sum_sigma]

private theorem long_sum_eq_waves (n a : ℕ) (t : ℝ) :
    (∑ k ∈ Ioc (cutoff n) (n / a), (b22VaughanMain n a k : ℂ) *
      DyadicMixedB4Geometric.phase (((a * k : ℕ) : ℝ) * t)) =
    ∑ j ∈ tags n a, coefficient n a j * wave (a * factor j) (lower n j) (upper n a j) t := by
  let D := b22SecondaryCutoff n a
  let u := truncate (μ : ArithmeticFunction ℝ) D
  let v := b22VaughanMainShortPair D
  have hu (m : ℕ) (hm : D < m) : u m = 0 := by simp [u, truncate, hm.not_ge]
  have hv (m : ℕ) (hm : D ^ 2 < m) : v m = 0 := b22VaughanMainShortPair_eq_zero hm
  have hTail :
      (∑ k ∈ Ioc (cutoff n) (n / a), (truncate ArithmeticFunction.vonMangoldt D k : ℂ) *
        DyadicMixedB4Geometric.phase (((a * k : ℕ) : ℝ) * t)) =
        ∑ k ∈ Ioc (cutoff n) (min D (n / a)), (lambda k : ℂ) * wave (a * k) 0 1 t := by
    have hFilter : (Ioc (cutoff n) (n / a)).filter (· ≤ D) = Ioc (cutoff n) (min D (n / a)) := by
      ext k
      simp only [mem_filter, mem_Ioc, le_min_iff]
      tauto
    rw [← hFilter, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ D
    · simp [truncate, hk, lambda, wave, show Ioc 0 1 = ({1} : Finset ℕ) by decide]
    · simp [truncate, hk]
  change (∑ k ∈ Ioc (cutoff n) (n / a), (vaughanMain D k : ℂ) * _) = _
  simp only [vaughanMain_eq_typeOne, add_apply, sub_apply,
    Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [B12TypeI.log_cofactor_sum_eq_waves n (cutoff n) a D u hu t,
    B12TypeI.zeta_cofactor_sum_eq_waves n (cutoff n) a (D ^ 2) v hv t, hTail]
  simp only [tags, sum_disjSum, sum_sigma, B12TypeI.logarithmicWave_suffixes, mul_sum,
    coefficient, factor, lower, upper, neg_mul, sum_neg_distrib, mul_assoc]
  ring

/-- Exact geometric waves for the original short phase and the separate
secondary Vaughan cutoff of each actual short factor. -/
theorem atomSeries_eq_waveSeries (n : ℕ) (θ : ℕ → ℂ) (t : ℝ) :
    atomFourierSeries (atoms n .second)
      (fun r => (r.weight (b22VaughanMain n r.short) : ℂ) * θ r.short) t =
      ∑ i ∈ indices n, weight n θ i * wave (step i) (lower n i.2) (upper n i.1 i.2) t := by
  let f (a k d : ℕ) : ℂ := ((-mu d * b22VaughanMain n a k : ℝ) : ℂ) * θ a *
    DyadicMixedB4Geometric.phase (((a * k : ℕ) : ℝ) * t)
  calc
    _ = ∑ r ∈ atoms n .second, f r.short r.long r.divisor := by
      refine sum_congr rfl fun r hr => ?_
      have h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors
        (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hr).2).1).1)
      have hm : r.short * r.long = r.physical := h
      simp only [f, hm, Atom.weight, mode, Int.cast_natCast]
      rfl
    _ = ∑ a ∈ shortBand n, ∑ k ∈ Ioc (cutoff n) (n / a),
        ∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff n), f a k d :=
      sum_second_atoms_shortLong n f
    _ = ∑ a ∈ shortBand n, ((mobiusWeight n a : ℂ) * θ a) *
        ∑ k ∈ Ioc (cutoff n) (n / a), (b22VaughanMain n a k : ℂ) *
          DyadicMixedB4Geometric.phase (((a * k : ℕ) : ℝ) * t) := by
      refine sum_congr rfl fun a _ => ?_
      simp only [mobiusWeight, Complex.ofReal_sum, mul_sum, sum_mul, f, Complex.ofReal_mul]
      refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
      ring
    _ = _ := by
      simp only [indices, sum_sigma, long_sum_eq_waves, mul_sum, weight, step, mul_assoc]


private theorem norm_mobiusWeight_le (n a : ℕ) :
    ‖(mobiusWeight n a : ℂ)‖ ≤ (a.divisors.card : ℝ) := by
  rw [mobiusWeight, Complex.ofReal_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ a.divisors.filter (fun d => d ≤ cutoff n), (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [Complex.ofReal_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, mu]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_le _ _

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem log_nat_le_budget {n m : ℕ} (h : m ≤ n) :
    Real.log (m : ℝ) ≤ logBudget n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [Nat.cast_zero, Real.log_zero] using (zero_le_one.trans (one_le_logBudget n))
  · exact DyadicMixedB4TailScale.log_le_logBudget hm h

private theorem tagFibre_norm_le (n a s : ℕ) {T : ℝ}
    (ha : 0 < a) (had : a ∣ s) (hs : s ≤ n) (hCap : verifiedStepCap n ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ j ∈ (tags n a).filter (fun j => a * factor j = s), ‖coefficient n a j‖) ≤
      (T + 2) * logBudget n := by
  let D := b22SecondaryCutoff n a
  let u := s / a
  let L := logBudget n
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hSnap (v : ℕ) : a * v = s ↔ v = u := by
    constructor
    · intro hv
      dsimp only [u]
      rw [← hv, Nat.mul_div_cancel_left v ha]
    · intro hv
      rw [hv, show a * u = s from Nat.mul_div_cancel' had]
  have hu : u ≤ n := (Nat.div_le_self s a).trans hs
  have hD : D ≤ n := by
    have hd := (le_square D).trans (Nat.le_mul_of_pos_left _ ha)
    exact hd.trans ((cutoff_square_mul_le n a).trans hCap)
  have hLog :
      (∑ j ∈ Ico (cutoff n / u) (n / (a * u)),
        ‖(truncate (μ : ArithmeticFunction ℝ) D u : ℂ) * (suffixLogIncrement (cutoff n / u) j : ℂ)‖) ≤ L := by
    simp only [norm_mul, ← mul_sum]
    have hm : ‖(truncate (μ : ArithmeticFunction ℝ) D u : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real] using norm_truncate_moebius_le_one D u
    have hSum := B12TypeI.log_wave_suffix_weights_le (cutoff n / u) (n / (a * u))
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => norm_nonneg _) hm).trans
      (hSum.trans (log_nat_le_budget (Nat.div_le_self _ _)))
  have hPair : ‖(b22VaughanMainShortPair D u : ℂ)‖ ≤ T * L := by
    rw [Complex.norm_real]
    refine (norm_b22VaughanMainShortPair_le D u).trans ?_
    rw [natDivisorCount]
    simpa only [mul_comm] using
      mul_le_mul (log_nat_le_budget hD) (hDiv u hu) (Nat.cast_nonneg _) hL
  have hExpand :
      (∑ v ∈ Icc 1 D, ∑ j ∈ Ico (cutoff n / v) (n / (a * v)), if v = u then
        ‖(truncate (μ : ArithmeticFunction ℝ) D v : ℂ) * (suffixLogIncrement (cutoff n / v) j : ℂ)‖
        else 0) =
      (∑ v ∈ Icc 1 D, if v = u then ∑ j ∈ Ico (cutoff n / v) (n / (a * v)),
        ‖(truncate (μ : ArithmeticFunction ℝ) D v : ℂ) * (suffixLogIncrement (cutoff n / v) j : ℂ)‖
        else 0) := by
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v = u <;> simp [hv]
  simp only [tags, sum_filter, sum_disjSum, sum_sigma, factor, hSnap, coefficient, norm_neg]
  change (∑ v ∈ Icc 1 D, ∑ j ∈ Ico (cutoff n / v) (n / (a * v)), if v = u then
      ‖(truncate (μ : ArithmeticFunction ℝ) D v : ℂ) * (suffixLogIncrement (cutoff n / v) j : ℂ)‖
      else 0) + ((∑ v ∈ Icc 1 (D ^ 2), if v = u then ‖(b22VaughanMainShortPair D v : ℂ)‖ else 0) +
      (∑ v ∈ Ioc (cutoff n) (min D (n / a)), if v = u then ‖(lambda v : ℂ)‖ else 0)) ≤ _
  rw [hExpand]
  simp only [sum_ite_eq']
  have h₁ : (if u ∈ Icc 1 D then ∑ j ∈ Ico (cutoff n / u) (n / (a * u)),
      ‖(truncate (μ : ArithmeticFunction ℝ) D u : ℂ) * (suffixLogIncrement (cutoff n / u) j : ℂ)‖
      else 0) ≤ L := by split_ifs <;> assumption
  have h₂ : (if u ∈ Icc 1 (D ^ 2) then ‖(b22VaughanMainShortPair D u : ℂ)‖ else 0) ≤ T * L :=
    by
    split_ifs
    · exact hPair
    · exact mul_nonneg (zero_le_one.trans hT) hL
  have h₃ : (if u ∈ Ioc (cutoff n) (min D (n / a)) then ‖(lambda u : ℂ)‖ else 0) ≤ L :=
    by
    split_ifs
    · exact B12Actual.norm_mangoldt n u hu
    · exact hL
  exact (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq (by ring)

/-- After fixing a wave step, the only outer short labels are its divisors.
The logarithmic suffixes belonging to each label have total mass at most one
logarithm, even though the cutoff depends on the label. -/
theorem fibre_norm_le (n s : ℕ) (θ : ℕ → ℂ) {T : ℝ}
    (hs0 : 0 < s) (hs : s ≤ n) (hCap : verifiedStepCap n ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hPhase : ∀ a ∈ shortBand n, ‖θ a‖ ≤ 1) :
    (∑ i ∈ (indices n).filter (fun i => step i = s), ‖weight n θ i‖) ≤
      3 * T ^ 3 * logBudget n := by
  let L := logBudget n
  let U := T * ((T + 2) * L)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hU : 0 ≤ U := mul_nonneg hT0 (mul_nonneg (by linarith) hL)
  have hRow (a : ℕ) (ha : a ∈ shortBand n) :
      ‖(mobiusWeight n a : ℂ) * θ a‖ *
        (∑ j ∈ (tags n a).filter (fun j => a * factor j = s), ‖coefficient n a j‖) ≤
        if a ∣ s then U else 0 := by
    by_cases hd : a ∣ s
    · rw [ite_eq_left hd]
      have hw : ‖(mobiusWeight n a : ℂ) * θ a‖ ≤ T := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hPhase a ha)).trans
          ((norm_mobiusWeight_le n a).trans (hDiv a ((Nat.le_of_dvd hs0 hd).trans hs)))
      exact mul_le_mul hw (tagFibre_norm_le n a s ((Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1)
        hd hs hCap hT hDiv) (sum_nonneg fun _ _ => norm_nonneg _) hT0
    · rw [ite_eq_right hd, filter_eq_empty_iff.mpr (fun j _ hj => hd ⟨factor j, hj.symm⟩),
        sum_empty, mul_zero]
  calc
    _ = ∑ a ∈ shortBand n, ‖(mobiusWeight n a : ℂ) * θ a‖ *
          (∑ j ∈ (tags n a).filter (fun j => a * factor j = s), ‖coefficient n a j‖) := by
      rw [sum_filter]
      simp only [indices, sum_sigma, step, weight]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : a * factor j = s <;> simp [h]
    _ ≤ ∑ a ∈ shortBand n, if a ∣ s then U else 0 := sum_le_sum hRow
    _ ≤ ∑ _ ∈ s.divisors, U := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun a ha => Nat.mem_divisors.mpr ⟨(mem_filter.mp ha).2, hs0.ne'⟩) (fun _ _ _ => hU)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      calc
        (s.divisors.card : ℝ) * U ≤ T * U := mul_le_mul_of_nonneg_right (hDiv s hs) hU
        _ ≤ T * (T * ((3 * T) * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hL) hT0) hT0
        _ = _ := by ring

end B22SecondaryWaves

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SingleMixedOutside

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB3ShortStep (bigStep bigStep_pos bigStep_le finalScaleB outsideScaleB
  outsideScaleB_positive outside_budget_le)
open DyadicMixedB4ArcGeometry (radius)
open DyadicMixedB4Geometric (offWave)
open DyadicMixedB4ArcDecomposition (plainPolynomial shiftedPolynomial shiftedPolynomial_continuous
  shiftedPolynomial_parseval)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)
open DyadicMixedB4OffWaveMoment (offWave_measurable intervalIntegrable_offWave_norm_sq
  offWave_mass_le_weighted)
open B22SecondaryWaves

/-- The von Mangoldt band with its original short divisor sum and a bounded
complex phase on the actual short label. -/
def b22PrimePhaseCoefficient (n : ℕ) (θ : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ a ∈ shortDivisors n .second m, ((mobiusWeight n a : ℂ) * θ a) * (lambda (m / a) : ℂ)

theorem b22PrimePhase_polynomial (n : ℕ) (θ : ℕ → ℂ) (t : ℝ) :
    atomFourierSeries (atoms n .second) (fun r => (r.weight lambda : ℂ) * θ r.short) t =
      plainPolynomial n (b22PrimePhaseCoefficient n θ) t := by
  unfold atomFourierSeries plainPolynomial b22PrimePhaseCoefficient
  simp only [atoms, sum_sigma, Atom.weight, Atom.long, Atom.short, Atom.physical, Atom.divisor,
    mode, Int.cast_natCast, sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun a _ => ?_
  simp only [mobiusWeight, Complex.ofReal_sum, sum_mul, Complex.ofReal_mul]
  refine sum_congr rfl fun d _ => ?_
  change (((-mu d : ℝ) : ℂ) * (lambda (m / a) : ℂ)) * θ a *
      phase ((m : ℝ) * t) =
    (((-mu d : ℝ) : ℂ) * θ a) * (lambda (m / a) : ℂ) * phase ((m : ℝ) * t)
  rw [mul_right_comm (((-mu d : ℝ) : ℂ))]

theorem b22PrimePhase_coefficient_norm_le {n m : ℕ} {T : ℝ} (θ : ℕ → ℂ)
    (hm : m ≤ n) (hT : 1 ≤ T) (hDiv : ∀ v ≤ n, (v.divisors.card : ℝ) ≤ T)
    (hθ : ∀ a, ‖θ a‖ ≤ 1) :
    ‖b22PrimePhaseCoefficient n θ m‖ ≤ T ^ 2 * logBudget n := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  unfold b22PrimePhaseCoefficient
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ shortDivisors n .second m, T * logBudget n := by
      refine sum_le_sum fun a ha => ?_
      have ha' : a ∈ m.divisors := (mem_filter.mp ha).1
      have hm0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha')
      have haN := (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors ha')).trans hm
      have ha1 : 1 < a := (one_le_lower n (hm0.trans_le hm) .second).trans_lt
        (mem_filter.mp ha).2.1
      have hWeight : ‖(mobiusWeight n a : ℂ)‖ ≤ (a.divisors.card : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, mobiusWeight_eq n ha1]
        exact DyadicMixedB4LowBand.abs_lowMoebiusWeight_le (cutoff n) a
      have hShort : ‖(mobiusWeight n a : ℂ) * θ a‖ ≤ T := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hθ a)).trans (hWeight.trans (hDiv a haN))
      rw [norm_mul]
      exact mul_le_mul hShort (B12Actual.norm_mangoldt n (m / a) ((Nat.div_le_self ..).trans hm))
        (norm_nonneg _) hT0
    _ ≤ ∑ _ ∈ m.divisors, T * logBudget n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg hT0 hL0)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (hDiv m hm) (mul_nonneg hT0 hL0)).trans_eq (by ring)

/-- The part of the single-main phase coefficient outside the rational grid
of each genuine Vaughan wave, on the original deep arcs. -/
def b22SingleMixedOutsideValue (n : ℕ) (lhs rhs : ℕ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
    (fun x => shiftedPolynomial n (b22PrimePhaseCoefficient n lhs) x *
      ∑ i ∈ indices n, weight n rhs i * offWave (radius (bigStep n)) (step i)
        (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2) x) t

/-- The off-grid estimate for the original single-main term, uniform in both
bounded short phases and in the label-dependent auxiliary cutoff. -/
theorem b22SingleMixedOutside_norm_le (n : ℕ) (lhs rhs : ℕ → ℂ) {T : ℝ}
    (hn : 65536 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖b22SingleMixedOutsideValue n lhs rhs‖ ≤ (3 * T ^ 3) * (577 * finalScaleB n T) := by
  have hn0 : 0 < n := by omega
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  let C := 3 * T ^ 3
  let M := bigStep n
  let L := logBudget n
  let A := T ^ 2 * L
  let F := shiftedPolynomial n (b22PrimePhaseCoefficient n lhs)
  let c (i : Index) := weight n rhs i / (C : ℂ)
  let G (t : ℝ) := ∑ i ∈ indices n, c i * offWave (radius M) (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2) t
  have hC : 0 < C := by dsimp [C]; positivity
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) hL0
  have hF : Continuous F := shiftedPolynomial_continuous n _
  have hG : Measurable G := Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (offWave_measurable ..)
  have hFint : IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume 0 1 :=
    (hF.norm.pow 2).intervalIntegrable 0 1
  have hGint : IntervalIntegrable (fun t => ‖G t‖ ^ 2) volume 0 1 :=
    intervalIntegrable_offWave_norm_sq (indices n) (radius M) step
      (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2) c
  have hFbound : (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) ≤ ((n : ℝ) + 1) * A ^ 2 := by
    rw [show F = shiftedPolynomial n (b22PrimePhaseCoefficient n lhs) by rfl,
      shiftedPolynomial_parseval]
    calc
      _ ≤ ∑ _ ∈ range (n + 1), A ^ 2 := sum_le_sum fun m hm =>
        pow_le_pow_left₀ (norm_nonneg _) (b22PrimePhase_coefficient_norm_le lhs
          (Nat.le_of_lt_succ (mem_range.mp hm)) hT hDiv hL) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
  have hWeights (u : ℕ) (hu : u ∈ Icc 1 M) :
      (∑ i ∈ (indices n).filter (fun i => step i = u), ‖c i‖) ≤ L := by
    have huN := (mem_Icc.mp hu).2.trans (bigStep_le n hn0)
    simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le, ← sum_div]
    apply (div_le_iff₀ hC).mpr
    exact (fibre_norm_le n u rhs (mem_Icc.mp hu).1 huN (bigStep_le n hn0) hT hDiv
      (fun a _ => hR a)).trans_eq (by dsimp [L, C]; ring)
  have hRad : 0 < radius M := by
    have hM : (0 : ℝ) < M := by exact_mod_cast bigStep_pos n hn0
    unfold radius
    positivity
  have hGbound := offWave_mass_le_weighted (indices n) n M (radius M) L
    (bigStep_pos n hn0) (bigStep_le n hn0) hRad hL0
    step (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2) c
    (fun _ hi => step_bounds hi) (fun _ hi => upper_le hi) hWeights
  have hScale := outsideScaleB_positive n hn0
  have hPair := DyadicMixedB4YoungIntegral.norm_indicator_product_le hScale
    (wideArcs_measurable n).compl hF.measurable hG hFint hGint
  have hNorm :
      ‖∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => F x * G x) t‖ ≤
        577 * finalScaleB n T := by
    refine hPair.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hFbound hScale.le)
      (mul_le_mul_of_nonneg_left hGbound (inv_nonneg.mpr hScale.le))) (by norm_num)).trans ?_)
    exact outside_budget_le n hn0 hn hT
  have hEq : b22SingleMixedOutsideValue n lhs rhs = (C : ℂ) *
      ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => F x * G x) t := by
    rw [b22SingleMixedOutsideValue, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have hc (i : Index) : (C : ℂ) * c i = weight n rhs i := by
      have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
      dsimp [c]
      field_simp
    by_cases ht : t ∈ (wideArcs n)ᶜ
    · simp only [Set.indicator_of_mem ht]
      rw [mul_left_comm (C : ℂ)]
      change F t * _ = F t * ((C : ℂ) * ∑ i ∈ indices n, c i * _)
      apply congrArg (F t * ·)
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [← mul_assoc, hc]
    · simp [ht]
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le]
  exact mul_le_mul_of_nonneg_left hNorm hC.le

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SecondaryMixed

open Finset Filter MeasureTheory AddCircle
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB3ShortStep (B2cut Hcut bigStep bigStep_le eventually_width_bigStep)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)
open DyadicMixedB4TailScale (log_le_logBudget)
open B22SecondaryWaves

def b22SeparatedMainMainValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (b22VaughanMain n) (b22VaughanMain n)

def b22SeparatedSingleMixedValue (n : ℕ) : ℂ :=
  b22SeparatedWeighted n (fun _ => lambda) (b22VaughanMain n)

set_option maxHeartbeats 300000 in
private theorem phase_mainMain_eq_pair (n : ℕ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n (b22VaughanMain n) (b22VaughanMain n) lhs rhs =
      B12TwoWaves.pair n (indices n) (indices n)
        step (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2)
        step (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2)
        (weight n lhs) (weight n rhs) := by
  rw [b22PhaseValue_eq_fourierCoeffOn, fourierCoeffOn_eq_integral]
  rw [show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul,
    ← B12Estimates.waves_integral_eq_pair n (indices n) (indices n) step
      (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2) step
      (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2) (weight n lhs) (weight n rhs)]
  apply intervalIntegral.integral_congr
  intro t _
  have hw : wideArcs n = DyadicMixedB4ArcGeometry.wide n (B2cut n) (Hcut n) := rfl
  have hPhase : fourier (-(n : ℤ)) (t : AddCircle ((1 : ℝ) - 0)) =
      DyadicMixedB4Geometric.phase (-(n : ℝ) * t) := by
    rw [fourier_coe_apply, DyadicMixedB4Geometric.phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  simp only [hPhase, hw, smul_eq_mul, atomSeries_eq_waveSeries]
  by_cases ht : t ∈ (DyadicMixedB4ArcGeometry.wide n (B2cut n) (Hcut n))ᶜ
  · simp only [Set.indicator_of_mem ht]
    exact mul_comm _ _
  · simp [ht]

set_option maxHeartbeats 350000 in
/-- B12's two-wave bound with the actual B22 auxiliary cutoff and arbitrary
bounded phases on the two original short factors. -/
theorem b22Phase_mainMain_norm_le (n : ℕ) (lhs rhs : ℕ → ℂ) {T : ℝ}
    (hn : 65536 ≤ n) (hWidth : 4 * Hcut n * bigStep n ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖b22PhaseValue n (b22VaughanMain n) (b22VaughanMain n) lhs rhs‖ ≤
      36 * B12TwoWaves.K * T ^ 7 * logBudget n ^ 5 * (n : ℝ) ^ (127 / 128 : ℝ) := by
  let W := 3 * T ^ 3 * logBudget n
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hStepN := bigStep_le n (by omega)
  have hSteps (i : Index) (hi : i ∈ indices n) : step i ∈ Icc 1 (bigStep n) :=
    mem_Icc.mpr (step_bounds hi)
  have hWeights (θ : ℕ → ℂ) (hθ : ∀ a, ‖θ a‖ ≤ 1) (s : ℕ) (hs : s ∈ Icc 1 (bigStep n)) :
      (∑ i ∈ (indices n).filter (fun i => step i = s), ‖weight n θ i‖) ≤ W :=
    fibre_norm_le n s θ (mem_Icc.mp hs).1 ((mem_Icc.mp hs).2.trans hStepN) hStepN hT hDiv
      (fun a _ => hθ a)
  rw [phase_mainMain_eq_pair]
  refine (B12TwoWaves.norm_pair_le n _ _ step (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2)
    step (fun i => B22SecondaryWaves.lower n i.2) (fun i => B22SecondaryWaves.upper n i.1 i.2) (weight n lhs) (weight n rhs)
    W W hW hW hn hWidth hSteps hSteps (fun _ hi => upper_le hi) (fun _ hi => upper_le hi)
    (hWeights lhs hL) (hWeights rhs hR)).trans ?_
  calc
    _ ≤ B12TwoWaves.K * W * W * (4 * T * logBudget n ^ 3 * (n : ℝ) ^ (127 / 128 : ℝ)) :=
      mul_le_mul_of_nonneg_left (B12TwoBudget.cost_sum_le n hn hT hDiv)
        (mul_nonneg (mul_nonneg B12TwoWaves.Kpos.le hW) hW)
    _ = _ := by dsimp [W]; ring

/-- The two-main contribution to the exact frozen mixed term saves a fixed
power before absorbing the divisor and logarithm factors. -/
theorem b22Separated_mainMain_norm_le (n : ℕ) {T : ℝ}
    (hn : 65536 ≤ n) (hWidth : 4 * Hcut n * bigStep n ≤ n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22SeparatedMainMainValue n‖ ≤ (5 + Real.log 37) * (36 * B12TwoWaves.K) *
      T ^ 7 * logBudget n ^ 6 * (n : ℝ) ^ (127 / 128 : ℝ) := by
  let X := 36 * B12TwoWaves.K * T ^ 7 * logBudget n ^ 5 * (n : ℝ) ^ (127 / 128 : ℝ)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hL0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hA : 0 ≤ B12TwoWaves.K := B12TwoWaves.Kpos.le
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hLn : Real.log (n : ℝ) ≤ logBudget n := log_le_logBudget (by omega) le_rfl
  have hLog37 : 0 ≤ Real.log (37 : ℝ) := Real.log_nonneg (by norm_num)
  have hLog :
      2 + Real.log 37 + 3 * Real.log n ≤ (5 + Real.log 37) * logBudget n := by
    nlinarith only [one_le_logBudget n, hLn,
      mul_nonneg hLog37 (sub_nonneg.mpr (one_le_logBudget n))]
  unfold b22SeparatedMainMainValue
  refine (b22Separated_norm_le_of_phaseBound n n (by omega) (B12Generic.b2cut_le n (by omega))
    (b22VaughanMain n) (b22VaughanMain n) hX
    (fun lhs rhs hL hR => b22Phase_mainMain_norm_le n lhs rhs hn hWidth hT hDiv hL hR)).trans ?_
  exact (mul_le_mul_of_nonneg_right hLog hX).trans_eq (by dsimp [X]; ring)

theorem b22Separated_mainMain_saving : Saving b22SeparatedMainMainValue := by
  let C := (5 + Real.log 37) * (36 * B12TwoWaves.K)
  have hC : 0 ≤ C := by
    dsimp [C]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 37 by norm_num)
    have := B12TwoWaves.Kpos
    positivity
  intro e he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (65536 : ℕ), eventually_width_bigStep,
    B12Scales.eventually_budget C e hC he] with n hn hWidth hBudget
  obtain ⟨T, hT, hDiv, hBudget⟩ := hBudget
  intro _
  refine (b22Separated_mainMain_norm_le n hn hWidth hT hDiv).trans ?_
  refine le_trans ?_ hBudget
  have hL := one_le_logBudget n
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 6 ≤ 7))
    (mul_nonneg hC (pow_nonneg hT0 7))) (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)

private theorem separatedWeighted_comm (n : ℕ) (u v : ℕ → ℕ → ℝ) :
    b22SeparatedWeighted n u v = b22SeparatedWeighted n v u := by
  unfold b22SeparatedWeighted
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  have hSym : balancedShorts n t r ↔ balancedShorts n r t := by
    unfold balancedShorts
    rw [max_comm (t.short : ℝ) (r.short : ℝ), min_comm (t.short : ℝ) (r.short : ℝ)]
  by_cases h : balancedShorts n r t
  · simp only [h, hSym.mpr h, not_true_eq_false, ite_false]
  · have h' : ¬ balancedShorts n t r := h ∘ hSym.mp
    rw [ite_eq_left h, ite_eq_left h', add_comm (t.physical : ℤ) (r.physical : ℤ),
      mul_comm (t.weight (u t.short) : ℂ)]

theorem b22Separated_mixed_eq_single_and_mainMain (n : ℕ) :
    b22SeparatedMixedValue n = 2 * b22SeparatedSingleMixedValue n - b22SeparatedMainMainValue n := by
  rw [b22SeparatedMixedValue, separatedWeighted_comm n (b22VaughanMain n) (fun _ => lambda)]
  unfold b22SeparatedSingleMixedValue b22SeparatedMainMainValue
  ring

/-- The original mixed assertion has exactly one independent single-main
estimate once the two-main correction is estimated. -/
theorem b22Separated_mixed_iff_single : B22SeparatedMixed ↔ Saving b22SeparatedSingleMixedValue := by
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h e he
    obtain ⟨M, hM⟩ := b22Separated_mainMain_saving e he
    refine ⟨max N M, fun n hn hEven => ?_⟩
    have hAdd := norm_add_le (b22SeparatedMixedValue n) (b22SeparatedMainMainValue n)
    rw [b22Separated_mixed_eq_single_and_mainMain, sub_add_cancel, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hAdd
    rw [← b22Separated_mixed_eq_single_and_mainMain n] at hAdd
    linarith only [hAdd, hN n ((le_max_left N M).trans hn) hEven, hM n ((le_max_right N M).trans hn) hEven]
  · intro h
    have hNeg : Saving (fun n => -b22SeparatedMainMainValue n) := by
      intro e he
      obtain ⟨N, hN⟩ := b22Separated_mainMain_saving e he
      exact ⟨N, fun n hn hEven => by simpa only [norm_neg] using hN n hn hEven⟩
    have hBoth : Saving (fun n => b22SeparatedSingleMixedValue n + b22SeparatedSingleMixedValue n) :=
      h.add h (fun _ _ => rfl)
    exact hBoth.add hNeg (fun n _ => by rw [b22Separated_mixed_eq_single_and_mainMain]; ring)

/-- The single-main estimate and the original bilateral remainder recover the
frozen separated B22 assertion. -/
theorem b22Separated_recovery_of_single (hSingle : Saving b22SeparatedSingleMixedValue)
    (hBilateral : B22SeparatedBilateral) : B22Separated :=
  b22Separated_recovery (b22Separated_mixed_iff_single.mpr hSingle) hBilateral

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SingleMixedGrid

open Finset MeasureTheory AddCircle
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB3ShortStep (bigStep B2cut Hcut B2cut_le_bigStep)
open DyadicMixedB4ArcGeometry (radius window)
open DyadicMixedB4ArcCenters (ramanujan)
open DyadicMixedB4Geometric (offWave wave)
open DyadicMixedB4Scale (cutoffR cutoffs_ordered)
open DyadicMixedB4ArcDecomposition (shiftedPolynomial shiftedPolynomial_continuous
  shiftedPolynomial_eq split_shifted_wave)
open B22SecondaryWaves

/-- The remaining single-main contribution. Each wave contributes only on the
near windows of divisors of its actual step. -/
def b22SingleMixedNearValue (n : ℕ) (lhs rhs : ℕ → ℂ) : ℂ :=
  ∑ i ∈ indices n, weight n rhs i *
    ∑ q ∈ (step i).divisors.filter (fun q => cutoffR n < q),
      ∑ m ∈ range (n + 1), b22PrimePhaseCoefficient n lhs m * ramanujan q ((m : ℤ) - n) *
        ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
          DyadicMixedB4Geometric.phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
            wave (step i) (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2) t

private theorem integral_weighted_waves (n : ℕ) (F : ℝ → ℂ) (c : Index → ℂ)
    (G : Index → ℝ → ℂ)
    (hInt : ∀ i ∈ indices n, IntervalIntegrable ((wideArcs n)ᶜ.indicator (fun x => F x * G i x))
      volume 0 1) :
    (∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
      (fun x => F x * ∑ i ∈ indices n, c i * G i x) t) =
      ∑ i ∈ indices n, c i * ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => F x * G i x) t := by
  have hPoint (x : ℝ) :
      (wideArcs n)ᶜ.indicator (fun t => F t * ∑ i ∈ indices n, c i * G i t) x =
      ∑ i ∈ indices n, c i * (wideArcs n)ᶜ.indicator (fun t => F t * G i t) x := by
    by_cases hx : x ∈ (wideArcs n)ᶜ
    · simp only [Set.indicator_of_mem hx, mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    · simp [hx]
  simp only [hPoint]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hInt i hi).const_mul (c i))]
  simp only [intervalIntegral.integral_const_mul]

/-- The original single-main phase is exactly the sum of its off-grid term
and the residual near the genuine divisors of the wave steps. -/
theorem b22SingleMixed_grid_partition (n : ℕ) (lhs rhs : ℕ → ℂ)
    (hn : 65536 ≤ n) (hWidth : 4 * Hcut n * bigStep n ≤ n)
    (hCover : (cutoffR n : ℝ) * n * radius (bigStep n) ≤ Hcut n) :
    b22PhaseValue n (fun _ => lambda) (b22VaughanMain n) lhs rhs =
      b22SingleMixedOutsideValue n lhs rhs + b22SingleMixedNearValue n lhs rhs := by
  let F := shiftedPolynomial n (b22PrimePhaseCoefficient n lhs)
  let G (i : Index) := wave (step i) (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
  let Goff (i : Index) := offWave (radius (bigStep n)) (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
  have hfull : b22PhaseValue n (fun _ => lambda) (b22VaughanMain n) lhs rhs =
      ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator
        (fun x => F x * ∑ i ∈ indices n, weight n rhs i * G i x) t := by
    rw [b22PhaseValue_eq_fourierCoeffOn, fourierCoeffOn_eq_integral,
      show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
    apply intervalIntegral.integral_congr
    intro t _
    have hPhase : fourier (-(n : ℤ)) (t : AddCircle ((1 : ℝ) - 0)) =
        DyadicMixedB4Geometric.phase (-(n : ℝ) * t) := by
      rw [fourier_coe_apply, DyadicMixedB4Geometric.phase]
      simp only [sub_zero, Complex.ofReal_one, div_one]
      congr 1
      push_cast
      ring
    by_cases ht : t ∈ (wideArcs n)ᶜ
    · simp only [hPhase, smul_eq_mul, Set.indicator_of_mem ht, b22PrimePhase_polynomial,
        atomSeries_eq_waveSeries, F, G, shiftedPolynomial_eq]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
    · simp [ht]
  have hF : Continuous F := shiftedPolynomial_continuous n _
  have hG (i : Index) : Continuous (G i) := DyadicMixedB4OffWaveMoment.wave_continuous ..
  have hInt (i : Index) (_ : i ∈ indices n) : IntervalIntegrable
      ((wideArcs n)ᶜ.indicator (fun x => F x * G i x)) volume 0 1 :=
    DyadicMixedB4ArcDecomposition.indicator_intervalIntegrable (hF.mul (hG i))
      (wideArcs_measurable n).compl
  have hIntOff (i : Index) (_ : i ∈ indices n) : IntervalIntegrable
      ((wideArcs n)ᶜ.indicator (fun x => F x * Goff i x)) volume 0 1 := by
    let peak := DyadicMixedB4Geometric.gridNear (radius (bigStep n)) (step i)
    have eq :
        (wideArcs n)ᶜ.indicator (fun x => F x * Goff i x) =
          ((wideArcs n)ᶜ ∩ peakᶜ).indicator (fun x => F x * G i x) := by
      funext t
      change (wideArcs n)ᶜ.indicator (fun x => F x * peakᶜ.indicator (G i) x) t =
        ((wideArcs n)ᶜ ∩ peakᶜ).indicator (fun x => F x * G i x) t
      by_cases hWide : t ∈ (wideArcs n)ᶜ <;> by_cases hPeak : t ∈ peak <;>
        simp only [Set.indicator_of_mem, Set.indicator_of_notMem, Set.mem_inter_iff,
          Set.mem_compl_iff, hWide, hPeak, not_true_eq_false, not_false_eq_true,
          true_and, false_and, mul_zero]
    rw [eq]
    exact DyadicMixedB4ArcDecomposition.indicator_intervalIntegrable (hF.mul (hG i))
      ((wideArcs_measurable n).compl.inter (DyadicMixedB4Geometric.gridNear_measurable ..).compl)
  have hOutside : b22SingleMixedOutsideValue n lhs rhs =
      ∑ i ∈ indices n, weight n rhs i *
        ∫ t in (0 : ℝ)..1, (wideArcs n)ᶜ.indicator (fun x => F x * Goff i x) t :=
    integral_weighted_waves n F (weight n rhs) Goff hIntOff
  rw [hfull, integral_weighted_waves n F (weight n rhs) G hInt, hOutside]
  unfold b22SingleMixedNearValue
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_add]
  apply congrArg (weight n rhs i * ·)
  obtain ⟨hStep0, hStepM⟩ := step_bounds hi
  have hn0 : 0 < n := by omega
  have hR := cutoffs_ordered n hn0
  dsimp only [F, G, Goff]
  rw [show wideArcs n = DyadicMixedB4ArcGeometry.wide n (B2cut n) (Hcut n) by rfl]
  have hStep : step i ≤ bigStep n := hStepM
  have hCut : cutoffR n ≤ B2cut n := hR.2.1
  exact split_shifted_wave n (bigStep n) (B2cut n) (Hcut n) (cutoffR n) (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
    (b22PrimePhaseCoefficient n lhs) hn0 hStep0 hStep (B2cut_le_bigStep n hn) hWidth
    hR.1 hCut hCover

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SingleMixedNearReplacement

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof.B22SingleMixedNear

noncomputable section

open DyadicMixedB3ShortStep (bigStep bigStep_pos bigStep_le B2cut Hcut finalScaleB
  smoothing_budget_le primitive_replacement_budget_le)
open DyadicMixedB4ArcGeometry (radius radius_le_product window)
open DyadicMixedB4ArcCenters (ramanujan)
open DyadicMixedB4Arithmetic (finite_divisor_hyperbola)
open DyadicMixedB4BilinearBlock (primitiveBlock)
open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)
open DyadicMixedB4Geometric (wave)
open DyadicMixedB4KernelControl (windowKernel abs_windowKernel_le)
open DyadicMixedB4LowBand (abs_lowMoebiusWeight_le)
open DyadicMixedB4NearReplacement (norm_sum_windowKernel_difference_le)
open DyadicMixedB4PrimitiveAt (primitiveAt reducedModulus norm_mangoldt_replacement_le)
open DyadicMixedB4Scale (cutoffR cutoffs_ordered)
open B22SecondaryWaves (Index indices step step_bounds shortBand weight fibre_norm_le)

def moduli (n : ℕ) (i : Index) : Finset ℕ :=
  (step i).divisors.filter (fun q => cutoffR n < q)

def sumAtoms (n : ℕ) (rhs : ℕ → ℂ) (v : Index → ℕ → ℂ) : ℂ :=
  ∑ i ∈ indices n, weight n rhs i * ∑ q ∈ moduli n i, v i q

def shortWeight (n : ℕ) (lhs : ℕ → ℂ) (a : ℕ) : ℂ :=
  (mobiusWeight n a : ℂ) * lhs a

theorem shortWeight_norm_le (n : ℕ) (lhs : ℕ → ℂ) {T : ℝ} (hn0 : 0 < n)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) (hL : ∀ a, ‖lhs a‖ ≤ 1)
    {a : ℕ} (ha : a ∈ shortBand n) : ‖shortWeight n lhs a‖ ≤ T := by
  have hBounds := mem_Ioc.mp ha
  have haN : a ≤ n := hBounds.2.trans (B12Generic.b2cut_le n hn0)
  have ha1 : 1 < a := (one_le_lower n hn0 .second).trans_lt hBounds.1
  have hWeight : ‖(mobiusWeight n a : ℂ)‖ ≤ (a.divisors.card : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, mobiusWeight_eq n ha1]
    exact abs_lowMoebiusWeight_le (cutoff n) a
  rw [shortWeight, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hL a)).trans (hWeight.trans (hDiv a haN))

theorem weight_sum_bound (n : ℕ) (rhs : ℕ → ℂ) {T : ℝ} (hn0 : 0 < n)
    (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    (∑ i ∈ indices n, ‖weight n rhs i‖) ≤ (bigStep n : ℝ) * (3 * T ^ 3 * logBudget n) := by
  have hM := bigStep_le n hn0
  have mapsInto (i : Index) (hi : i ∈ indices n) : step i ∈ Icc 1 (bigStep n) :=
    mem_Icc.mpr (step_bounds hi)
  calc
    _ = ∑ s ∈ Icc 1 (bigStep n), ∑ i ∈ (indices n).filter (fun i => step i = s), ‖weight n rhs i‖ :=
      (sum_fiberwise_of_maps_to mapsInto _).symm
    _ ≤ ∑ _ ∈ Icc 1 (bigStep n), 3 * T ^ 3 * logBudget n := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨hs1, hsM⟩ := mem_Icc.mp hs
      exact fibre_norm_le n s rhs hs1 (hsM.trans hM) hM hT hDiv (fun a _ => hR a)
    _ = _ := by simp [nsmul_eq_mul]

private theorem sumAtoms_sub_bound (n : ℕ) (rhs : ℕ → ℂ) (f g : Index → ℕ → ℂ)
    {C T : ℝ} (hC : 0 ≤ C) (hn0 : 0 < n)
    (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hAtom : ∀ i ∈ indices n, ∀ q ∈ moduli n i, ‖f i q - g i q‖ ≤ C) :
    ‖sumAtoms n rhs f - sumAtoms n rhs g‖ ≤ (∑ i ∈ indices n, ‖weight n rhs i‖) * (T * C) := by
  unfold sumAtoms
  rw [← sum_sub_distrib]
  simp only [← mul_sub, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∑ q ∈ moduli n i, ‖f i q - g i q‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ moduli n i, C := sum_le_sum (hAtom i hi)
    _ ≤ ∑ _ ∈ (step i).divisors, C :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hC)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (hDiv _ ((step_bounds hi).2.trans (bigStep_le n hn0))) hC

private def kernel (n : ℕ) (i : Index) (q m : ℕ) : ℂ :=
  (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
    (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) : ℂ)

private theorem kernel_at_product (n : ℕ) (i : Index) (q a b : ℕ) :
    kernel n i q (a * b) =
      (windowKernel n (bigStep n) (B2cut n) (Hcut n) q (step i)
        (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
        (((a * b : ℕ) : ℤ) - (n : ℤ) : ℝ) : ℂ) := by
  simp only [kernel, Int.cast_sub]

private def nearAtom (n : ℕ) (lhs : ℕ → ℂ) (i : Index) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), b22PrimePhaseCoefficient n lhs m * ramanujan q ((m : ℤ) - n) *
    ∫ t in window n (bigStep n) (B2cut n) (Hcut n) q,
      DyadicMixedB4Geometric.phase ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) *
        wave (step i) (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2) t

private def smoothAtom (n : ℕ) (lhs : ℕ → ℂ) (i : Index) (q : ℕ) : ℂ :=
  ∑ m ∈ range (n + 1), b22PrimePhaseCoefficient n lhs m * ramanujan q ((m : ℤ) - n) *
    kernel n i q m

/-- The primitive approximation in the conductor window of a genuine Vaughan wave.
The \(a\)-weight is the original short weight times the input phase. -/
def primitiveAtom (n : ℕ) (lhs : ℕ → ℂ) (i : Index) (q : ℕ) : ℂ :=
  primitiveBlock n (bigStep n) (B2cut n) (Hcut n) q (step i)
    (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
    (cutoff n) (shortBand n) (shortWeight n lhs)

def primitiveValue (n : ℕ) (lhs rhs : ℕ → ℂ) : ℂ :=
  sumAtoms n rhs (primitiveAtom n lhs)

private theorem coefficient_hyperbola (n : ℕ) (lhs : ℕ → ℂ) (f : ℕ → ℂ) (hn0 : 0 < n) :
    (∑ m ∈ range (n + 1), b22PrimePhaseCoefficient n lhs m * f m) =
      ∑ a ∈ shortBand n, shortWeight n lhs a *
        ∑ b ∈ Ioc (cutoff n) (n / a), (lambda b : ℂ) * f (a * b) := by
  let term (a b : ℕ) := shortWeight n lhs a * ((lambda b : ℂ) * f (a * b))
  let supported (a b : ℕ) := if a ∈ shortBand n ∧ cutoff n < b then term a b else 0
  have interval : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [interval, sum_insert (by simp)]
  simp only [b22PrimePhaseCoefficient, shortDivisors, Nat.divisors_zero, filter_empty,
    sum_empty, zero_mul, zero_add]
  calc
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors, supported a (m / a) := by
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun a ha => ?_
      have same : (lower n .second < a ∧ a ≤ upper n .second ∧ cutoff n < m / a) ↔
          (a ∈ shortBand n ∧ cutoff n < m / a) := by
        simp only [B22PrimeDenseNonzeroProof.lower, B22PrimeDenseNonzeroProof.upper, shortBand, mem_Ioc]
        exact and_assoc.symm
      by_cases h : a ∈ shortBand n ∧ cutoff n < m / a
      · rw [ite_eq_left (same.mpr h)]
        simp only [supported, ite_eq_left h, term, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),
          shortWeight, mul_assoc]
      · rw [ite_eq_right (fun hc => h (same.mp hc))]
        simp only [supported, ite_eq_right h]
    _ = ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n / a), supported a b :=
      finite_divisor_hyperbola n supported
    _ = ∑ a ∈ (Icc 1 n).filter (fun a => a ∈ shortBand n),
          ∑ b ∈ (Icc 1 (n / a)).filter (fun b => cutoff n < b), term a b := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ shortBand n
      · simp only [supported, ha, true_and, sum_filter, ite_true]
      · simp only [supported, ha, false_and, ite_false, sum_const_zero]
    _ = _ := by
      have intervalA : (Icc 1 n).filter (fun a => a ∈ shortBand n) = shortBand n := by
        ext a
        rw [mem_filter]
        refine ⟨And.right, fun ha => ⟨?_, ha⟩⟩
        have h := mem_Ioc.mp ha
        exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt h.1, h.2.trans (B12Generic.b2cut_le n hn0)⟩
      have intervalB (a : ℕ) : (Icc 1 (n / a)).filter (fun b => cutoff n < b) =
          Ioc (cutoff n) (n / a) := by
        ext b
        simp only [mem_filter, mem_Icc, mem_Ioc]
        omega
      simp_rw [intervalA, intervalB, term, ← mul_sum]

private theorem smoothAtom_eq (n : ℕ) (lhs : ℕ → ℂ) (i : Index) (q : ℕ) (hn0 : 0 < n) :
    smoothAtom n lhs i q =
      ∑ a ∈ shortBand n, shortWeight n lhs a *
        ∑ b ∈ Ioc (cutoff n) (n / a),
          (lambda b : ℂ) * (ramanujan q (((a * b : ℕ) : ℤ) - (n : ℤ)) * kernel n i q (a * b)) := by
  simpa only [smoothAtom, mul_assoc] using
    coefficient_hyperbola n lhs (fun m => ramanujan q ((m : ℤ) - n) * kernel n i q m) hn0

private theorem nearAtom_sub_smoothAtom_le (n : ℕ) (lhs : ℕ → ℂ) {T : ℝ}
    (hn0 : 0 < n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) {i : Index} (hi : i ∈ indices n) {q : ℕ} (hq : q ∈ moduli n i) :
    ‖nearAtom n lhs i q - smoothAtom n lhs i q‖ ≤
      (T ^ 2 * logBudget n) * (2 * Real.pi * (2 * radius (bigStep n))) * (T * (2 * (n : ℝ))) := by
  obtain ⟨hg0, hg⟩ := step_bounds hi
  obtain ⟨hqd, hqR⟩ := mem_filter.mp hq
  have hqLower : 1 < q := (cutoffs_ordered n hn0).1.trans_lt hqR
  let : NeZero q := ⟨(Nat.pos_of_mem_divisors hqd).ne'⟩
  have hqN := (Nat.le_of_dvd hg0 (Nat.dvd_of_mem_divisors hqd)).trans (hg.trans (bigStep_le n hn0))
  have hgReal : (0 : ℝ) < step i := by exact_mod_cast hg0
  have hr : (step i : ℝ) * radius (bigStep n) ≤ 1 / 2 := by
    have h := radius_le_product (q := step i) (r := 1) hg0 (by decide) hg (bigStep_pos n hn0)
    calc
      _ ≤ (step i : ℝ) * (1 / (4 * (step i : ℝ) * 1)) :=
        mul_le_mul_of_nonneg_left h hgReal.le
      _ = (1 : ℝ) / 4 := by field_simp
      _ ≤ _ := by norm_num
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hLog : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hBound (m : ℕ) (hm : m ∈ range (n + 1)) :
      ‖b22PrimePhaseCoefficient n lhs m‖ ≤ T ^ 2 * logBudget n :=
    b22PrimePhase_coefficient_norm_le lhs (Nat.le_of_lt_succ (mem_range.mp hm)) hT hDiv hL
  have actual := norm_sum_windowKernel_difference_le n (bigStep n) (B2cut n) (Hcut n) q
    (step i) (B22SecondaryWaves.lower n i.2) (B22SecondaryWaves.upper n i.1 i.2)
    (b22PrimePhaseCoefficient n lhs) hqLower hg0 hr hBound (mul_nonneg (sq_nonneg T) hLog)
  refine (show ‖nearAtom n lhs i q - smoothAtom n lhs i q‖ ≤ _ from actual).trans ?_
  have hqReal : (q : ℝ) ≤ n := by exact_mod_cast hqN
  apply mul_le_mul_of_nonneg_left
    (mul_le_mul (hDiv q hqN) (by linarith only [hqReal]) (by positivity) hT0)
  unfold radius
  positivity

private theorem smoothAtom_sub_primitiveAtom_le (n : ℕ) (lhs : ℕ → ℂ) {T : ℝ}
    (hn0 : 0 < n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) {i : Index} (hi : i ∈ indices n) {q : ℕ} (hq : q ∈ moduli n i) :
    ‖smoothAtom n lhs i q - primitiveAtom n lhs i q‖ ≤
      16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n := by
  let V := (16 : ℝ) / (step i : ℝ)
  let E := (V * ((q : ℝ) * (1 + T))) * (T * (Nat.log 2 n : ℝ) * Real.log n)
  obtain ⟨hg0, hg⟩ := step_bounds hi
  obtain ⟨hqd, hqR⟩ := mem_filter.mp hq
  have hqLower : 1 < q := (cutoffs_ordered n hn0).1.trans_lt hqR
  have hqStep := Nat.le_of_dvd hg0 (Nat.dvd_of_mem_divisors hqd)
  have hqN := hqStep.trans (hg.trans (bigStep_le n hn0))
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hLog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
  have hV : 0 ≤ V := by unfold V; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have boundAt (a : ℕ) : ‖∑ b ∈ Ioc (cutoff n) (n / a), (lambda b : ℂ) *
      ((ramanujan q (((a * b : ℕ) : ℤ) - (n : ℤ)) - primitiveAt q n a b) *
        kernel n i q (a * b))‖ ≤ E := by
    have within : Ioc (cutoff n) (n / a) ⊆ Icc 1 n := by
      intro b hb
      obtain ⟨hbl, hbu⟩ := mem_Ioc.mp hb
      exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hbl, hbu.trans (Nat.div_le_self n a)⟩
    have kernelBound (b : ℕ) (_ : b ∈ Ioc (cutoff n) (n / a)) :
        ‖kernel n i q (a * b)‖ ≤ V := by
      unfold kernel V
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_windowKernel_le _ _ _ _ _ _ _ _ _
    refine (norm_mangoldt_replacement_le hqLower hn0 a _ within (fun b => kernel n i q (a * b))
      hV kernelBound).trans ?_
    unfold E
    have hReduced : reducedModulus q a ≤ n := (Nat.div_le_self q (a.gcd q)).trans hqN
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_right (hDiv n le_rfl) 1) (Nat.cast_nonneg _)) hV
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hDiv _ hReduced) (Nat.cast_nonneg _)) hLog
    · positivity
    · positivity
  have perShort : ‖smoothAtom n lhs i q - primitiveAtom n lhs i q‖ ≤
      (B2cut n : ℝ) * (T * E) := by
    rw [smoothAtom_eq n lhs i q hn0]
    unfold primitiveAtom primitiveBlock
    simp_rw [← kernel_at_product]
    rw [← sum_sub_distrib]
    simp only [← mul_sub, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ shortBand n, T * E := by
        refine sum_le_sum fun a ha => ?_
        rw [norm_mul]
        refine mul_le_mul (shortWeight_norm_le n lhs hn0 hDiv hL ha) ?_ (norm_nonneg _) hT0
        simpa only [lambda, sub_mul, mul_sub] using boundAt a
      _ ≤ ∑ _ ∈ Icc 1 (B2cut n), T * E :=
        sum_le_sum_of_subset_of_nonneg
          (fun a ha => mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp ha).1, (mem_Ioc.mp ha).2⟩)
          (fun _ _ _ => mul_nonneg hT0 hE)
      _ = _ := by simp [nsmul_eq_mul]
  refine perShort.trans ?_
  have hgReal : (step i : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hqReal : (q : ℝ) ≤ step i := by exact_mod_cast hqStep
  have hgNonneg : 0 ≤ (step i : ℝ) := Nat.cast_nonneg _
  have hRatio : ((q : ℝ) / (step i : ℝ)) ≤ 1 := (div_le_one (lt_of_le_of_ne hgNonneg hgReal.symm)).mpr hqReal
  calc
    _ = (16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n) *
        ((q : ℝ) / (step i : ℝ)) := by unfold E V; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hRatio

/-- Both changes of kernel keep the original complex phases. The factor
\(3T^3\) is the only change to the B12 smoothing and replacement budgets. -/
theorem norm_near_sub_primitive_le (n : ℕ) (lhs rhs : ℕ → ℂ) {T : ℝ}
    (hn : 65536 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hL : ∀ a, ‖lhs a‖ ≤ 1) (hR : ∀ a, ‖rhs a‖ ≤ 1) :
    ‖b22SingleMixedNearValue n lhs rhs - primitiveValue n lhs rhs‖ ≤
      (3 * T ^ 3) * (176 * finalScaleB n T) := by
  have hn0 : 0 < n := by omega
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hLog : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hLogN : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
  have hRadius : 0 ≤ radius (bigStep n) := by unfold radius; positivity
  have hWeights := weight_sum_bound n rhs hn0 hT hDiv hR
  let A := (T ^ 2 * logBudget n) * (2 * Real.pi * (2 * radius (bigStep n))) * (T * (2 * (n : ℝ)))
  let B := 16 * (B2cut n : ℝ) * T ^ 2 * (1 + T) * (Nat.log 2 n : ℝ) * Real.log n
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have smooth := (sumAtoms_sub_bound n rhs (nearAtom n lhs) (smoothAtom n lhs) hA hn0 hDiv
    (fun _ hi _ hq => nearAtom_sub_smoothAtom_le n lhs hn0 hT hDiv hL hi hq)).trans
    (mul_le_mul_of_nonneg_right hWeights (mul_nonneg hT0 hA))
  have primitive := (sumAtoms_sub_bound n rhs (smoothAtom n lhs) (primitiveAtom n lhs) hB hn0 hDiv
    (fun _ hi _ hq => smoothAtom_sub_primitiveAtom_le n lhs hn0 hT hDiv hL hi hq)).trans
    (mul_le_mul_of_nonneg_right hWeights (mul_nonneg hT0 hB))
  have hSmoothBudget := mul_le_mul_of_nonneg_left (smoothing_budget_le n hn0 hn hT)
    (show 0 ≤ 3 * T ^ 3 by positivity)
  have hPrimitiveBudget := mul_le_mul_of_nonneg_left (primitive_replacement_budget_le n (by omega) hn hT)
    (show 0 ≤ 3 * T ^ 3 by positivity)
  have hSmooth : ‖sumAtoms n rhs (nearAtom n lhs) - sumAtoms n rhs (smoothAtom n lhs)‖ ≤
      (3 * T ^ 3) * (16 * finalScaleB n T) := by
    refine smooth.trans ?_
    convert hSmoothBudget using 1
    dsimp [A]
    ring
  have hPrimitive : ‖sumAtoms n rhs (smoothAtom n lhs) - primitiveValue n lhs rhs‖ ≤
      (3 * T ^ 3) * (160 * finalScaleB n T) := by
    refine primitive.trans ?_
    convert hPrimitiveBudget using 1
    dsimp [B]
    ring
  change ‖sumAtoms n rhs (nearAtom n lhs) - primitiveValue n lhs rhs‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hSmooth hPrimitive).trans_eq (by ring))

end

end B22PrimeDenseNonzeroProof.B22SingleMixedNear

end
