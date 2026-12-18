import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part4

section

-- B22PrimeDenseNonzeroProof.B22VaughanBoxWeights

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The Möbius coefficient on one of the original divisor-coordinate cells. -/
def b22DivisorCellWeight (a : ℕ) (C : DyadicCell) : ℂ :=
  ∑ d ∈ a.divisors.filter (fun d => d ∈ dyadicCell C), ((-mu d : ℝ) : ℂ)

private theorem sum_dyadicFilters_le (I : Finset DyadicCell) (S : Finset ℕ) (f : ℕ → ℝ)
    (hLevels : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) (hf : ∀ v ∈ S, 0 ≤ f v) :
    (∑ c ∈ I, ∑ v ∈ S.filter (fun v => v ∈ dyadicCell c), f v) ≤ ∑ v ∈ S, f v := by
  classical
  let F (c : DyadicCell) := S.filter (fun v => v ∈ dyadicCell c)
  have hPair : (↑I : Set DyadicCell).PairwiseDisjoint F := by
    intro c hc d hd hne
    refine disjoint_left.mpr fun v hvc hvd => ?_
    exact disjoint_left.mp (dyadicCell_disjoint_of_same_level (hLevels c hc d hd) hne)
      (mem_filter.mp hvc).2 (mem_filter.mp hvd).2
  have hSub : I.biUnion F ⊆ S := by
    intro v hv
    obtain ⟨c, _, hvC⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hvC).1
  change (∑ c ∈ I, ∑ v ∈ F c, f v) ≤ _
  rw [← sum_biUnion hPair]
  exact sum_le_sum_of_subset_of_nonneg hSub fun v hv _ => hf v hv

/-- At a fixed dyadic level, a row can contribute to at most one short cell. -/
theorem sum_dyadicCell_indicator_le (I : Finset DyadicCell) (a : ℕ) {B : ℝ}
    (hLevels : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) (hB : 0 ≤ B) :
    (∑ c ∈ I, if a ∈ dyadicCell c then B else 0) ≤ B := by
  simpa only [sum_filter, sum_singleton] using
    sum_dyadicFilters_le I {a} (fun _ => B) hLevels (fun _ _ => hB)

set_option maxHeartbeats 800000 in
/-- The sum of squared Möbius coefficients on any one divisor layer is
bounded by the square of the total divisor count. -/
theorem sum_sq_norm_b22DivisorCellWeight_le (I : Finset DyadicCell) (a : ℕ)
    (hLevels : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) :
    (∑ c ∈ I, ‖b22DivisorCellWeight a c‖ ^ 2) ≤ (natDivisorCount a : ℝ) ^ 2 := by
  have hWeight (d : ℕ) : ‖((-mu d : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hOne : (∑ c ∈ I, ‖b22DivisorCellWeight a c‖) ≤ (natDivisorCount a : ℝ) := calc
    _ ≤ ∑ c ∈ I, ∑ d ∈ a.divisors.filter (fun d => d ∈ dyadicCell c), (1 : ℝ) := by
      refine sum_le_sum fun c _ => ?_
      unfold b22DivisorCellWeight
      exact (norm_sum_le _ _).trans (sum_le_sum fun d _ => hWeight d)
    _ ≤ ∑ _ ∈ a.divisors, (1 : ℝ) :=
      sum_dyadicFilters_le I a.divisors _ hLevels fun _ _ => zero_le_one
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, natDivisorCount]
  calc
    _ ≤ (∑ c ∈ I, ‖b22DivisorCellWeight a c‖) ^ 2 := by
      rw [pow_two, sum_mul_sum]
      refine sum_le_sum fun c hc => ?_
      rw [pow_two]
      exact single_le_sum (fun d _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hOne 2

/-- The left-hand row weight in weighted Cauchy–Schwarz for an actual pair
of short and divisor cells. -/
def b22VaughanLeftEnergy (A U : Finset ℕ) (S D : DyadicCell) (z γ : ℕ → ℂ) : ℝ :=
  ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S), ∑ u ∈ U,
    (natDivisorCount (a * u) : ℝ) * ‖z a * b22DivisorCellWeight a D * γ u‖ ^ 2

/-- The original Möbius weights may be summed over all short and divisor
cells at fixed levels. The left-hand row factor costs just two divisor moments. -/
theorem sum_b22VaughanLeftEnergy_le (A U : Finset ℕ) (I J : Finset DyadicCell)
    (z γ : ℕ → ℂ) (hz : ∀ a ∈ A, ‖z a‖ ≤ 1)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hI : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) (hJ : ∀ c ∈ J, ∀ d ∈ J, c.1 = d.1) :
    (∑ S ∈ I, ∑ D ∈ J, b22VaughanLeftEnergy A U S D z γ) ≤
      (∑ a ∈ A, (natDivisorCount a : ℝ) ^ 3) *
        ∑ u ∈ U, (natDivisorCount u : ℝ) * ‖γ u‖ ^ 2 := by
  let G (u : ℕ) := (natDivisorCount u : ℝ) * ‖γ u‖ ^ 2
  let E := ∑ u ∈ U, G u
  have hE : 0 ≤ E := sum_nonneg fun _ _ => by dsimp only [G]; positivity
  have hLocal (a : ℕ) (ha : a ∈ A) (u : ℕ) (hu : u ∈ U) (D : DyadicCell) :
      (natDivisorCount (a * u) : ℝ) * ‖z a * b22DivisorCellWeight a D * γ u‖ ^ 2 ≤
        ((natDivisorCount a : ℝ) * ‖b22DivisorCellWeight a D‖ ^ 2) * G u := by
    have hτ : (natDivisorCount (a * u) : ℝ) ≤ (natDivisorCount a : ℝ) * (natDivisorCount u : ℝ) := by
      exact_mod_cast natDivisorCount_mul_le (hA a ha).ne' (hU u hu).ne'
    have hzSq : ‖z a‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hz a ha) 2
    have hProd : ‖z a * b22DivisorCellWeight a D * γ u‖ ^ 2 ≤
        ‖b22DivisorCellWeight a D‖ ^ 2 * ‖γ u‖ ^ 2 := by
      simp only [norm_mul, mul_pow, mul_assoc]
      exact (mul_le_mul_of_nonneg_right hzSq (by positivity)).trans_eq (one_mul _)
    calc
      _ ≤ ((natDivisorCount a : ℝ) * (natDivisorCount u : ℝ)) *
          (‖b22DivisorCellWeight a D‖ ^ 2 * ‖γ u‖ ^ 2) :=
        mul_le_mul hτ hProd (sq_nonneg _) (by positivity)
      _ = _ := by dsimp only [G]; ring
  calc
    _ ≤ ∑ S ∈ I, ∑ D ∈ J,
        (∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
          (natDivisorCount a : ℝ) * ‖b22DivisorCellWeight a D‖ ^ 2) * E := by
      refine sum_le_sum fun S _ => sum_le_sum fun D _ => ?_
      rw [b22VaughanLeftEnergy]
      unfold E
      rw [sum_mul_sum]
      exact sum_le_sum fun a ha => sum_le_sum fun u hu => hLocal a (mem_filter.mp ha).1 u hu D
    _ = (∑ S ∈ I, ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        (natDivisorCount a : ℝ) * ∑ D ∈ J, ‖b22DivisorCellWeight a D‖ ^ 2) * E := by
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun S _ => sum_comm
    _ ≤ (∑ S ∈ I, ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        (natDivisorCount a : ℝ) ^ 3) * E := by
      apply mul_le_mul_of_nonneg_right _ hE
      refine sum_le_sum fun S _ => sum_le_sum fun a _ => ?_
      calc
        _ ≤ (natDivisorCount a : ℝ) * (natDivisorCount a : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_b22DivisorCellWeight_le J a hJ) (Nat.cast_nonneg _)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (sum_dyadicFilters_le I A (fun a => (natDivisorCount a : ℝ) ^ 3) hI fun _ _ => by positivity) hE

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22DyadicIntervalEnergy

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The coefficients on an interval can be summed over its fixed dyadic cells. -/
theorem dyadicInterval_sum_eq {A : Type*} [AddCommMonoid A]
    (depth lo hi : ℕ) (hHi : hi ≤ 2 ^ depth) (f : ℕ → A) :
    (∑ x ∈ Ico lo hi, f x) =
      ∑ C ∈ dyadicIntervalCells depth lo hi, ∑ x ∈ dyadicCell C, f x := by
  calc
    _ = ∑ x ∈ Ico lo hi, if lo ≤ x ∧ x < hi then f x else 0 :=
      sum_congr rfl fun x hx => (ite_eq_left (mem_Ico.mp hx)).symm
    _ = ∑ x ∈ Ico lo hi, ∑ C ∈ dyadicIntervalCells depth lo hi,
        if x ∈ dyadicCell C then f x else 0 :=
      sum_congr rfl fun x _ => (dyadicInterval_sum_indicator depth lo hi x hHi (f x)).symm
    _ = ∑ C ∈ dyadicIntervalCells depth lo hi,
        ∑ x ∈ (Ico lo hi).filter (fun x => x ∈ dyadicCell C), f x := by
      simp only [sum_filter]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun C hC => sum_congr ?_ fun _ _ => rfl
      ext x
      rw [mem_filter]
      exact ⟨And.right, fun hx => ⟨dyadicInterval_cell_subset hHi hC hx, hx⟩⟩

/-- Disjoint original intervals select disjoint collections of dyadic cells. -/
theorem dyadicIntervalCells_disjoint_of_disjoint {depth lo hi lo' hi' : ℕ}
    (hHi : hi ≤ 2 ^ depth) (hHi' : hi' ≤ 2 ^ depth) (hDis : Disjoint (Ico lo hi) (Ico lo' hi')) :
    Disjoint (dyadicIntervalCells depth lo hi) (dyadicIntervalCells depth lo' hi') := by
  refine Finset.disjoint_left.mpr fun C hC hC' => ?_
  have hx : C.2 * 2 ^ C.1 ∈ dyadicCell C :=
    mem_Ico.mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (by decide) _)⟩
  exact Finset.disjoint_left.mp hDis (dyadicInterval_cell_subset hHi hC hx)
    (dyadicInterval_cell_subset hHi' hC' hx)

/-- A disjoint family of original intervals costs one factor of its dyadic
depth in the total squared norm. The fixed cells can be shared across rows. -/
theorem disjointIntervals_dyadicEnergy_le {ι : Type*} (I : Finset ι)
    (depth : ℕ) (lo hi : ι → ℕ) (f : ℕ → ℂ) (hHi : ∀ i ∈ I, hi i ≤ 2 ^ depth)
    (hDis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))) :
    (∑ i ∈ I, ‖∑ x ∈ Ico (lo i) (hi i), f x‖ ^ 2) ≤
      (↑(2 * (depth + 1)) : ℝ) * ∑ C ∈ dyadicCells depth, ‖∑ x ∈ dyadicCell C, f x‖ ^ 2 := by
  classical
  let U (i : ι) := dyadicIntervalCells depth (lo i) (hi i)
  let F (C : DyadicCell) := ∑ x ∈ dyadicCell C, f x
  let L : ℝ := (↑(2 * (depth + 1)) : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hPair : (↑I : Set ι).PairwiseDisjoint U :=
    fun i hi' j hj hne => dyadicIntervalCells_disjoint_of_disjoint (hHi i hi') (hHi j hj) (hDis i hi' j hj hne)
  have hCover : I.biUnion U ⊆ dyadicCells depth := by
    intro C hC
    obtain ⟨i, hi', hCi⟩ := mem_biUnion.mp hC
    exact dyadicIntervalCells_subset depth (lo i) (hi i) (hHi i hi') hCi
  calc
    _ ≤ ∑ i ∈ I, L * ∑ C ∈ U i, ‖F C‖ ^ 2 := by
      refine sum_le_sum fun i hi' => ?_
      have hU : ((U i).card : ℝ) ≤ L := by
        dsimp only [U, L]
        exact_mod_cast dyadicIntervalCells_card_le depth (lo i) (hi i)
      rw [dyadicInterval_sum_eq depth (lo i) (hi i) (hHi i hi') f]
      change ‖∑ C ∈ U i, F C‖ ^ 2 ≤ _
      calc
        _ ≤ (∑ C ∈ U i, ‖F C‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((U i).card : ℝ) * ∑ C ∈ U i, ‖F C‖ ^ 2 := by
          simpa using sum_mul_sq_le_sq_mul_sq (U i) (fun _ => (1 : ℝ)) (fun C => ‖F C‖)
        _ ≤ _ := mul_le_mul_of_nonneg_right hU (sum_nonneg fun _ _ => sq_nonneg _)
    _ = L * ∑ C ∈ I.biUnion U, ‖F C‖ ^ 2 := by rw [← mul_sum, sum_biUnion hPair]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hCover
      (fun _ _ _ => sq_nonneg _)) hL

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RationalBlocks

open Finset

namespace B22PrimeDenseNonzeroProof

/-- Assemble a sum over an integer interval from blocks of diameter at most q/2. -/
theorem sum_Ico_le_rationalBlocks (q lo hi : ℕ) (f : ℕ → ℝ) (budget : ℝ)
    (hBudget : ∀ C : Finset ℕ, C ⊆ Ico lo hi →
      (∀ x ∈ C, ∀ y ∈ C, 2 * |(x : ℤ) - (y : ℤ)| ≤ (q : ℤ)) →
      (∑ x ∈ C, f x) ≤ budget) :
    (∑ x ∈ Ico lo hi, f x) ≤ (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * budget := by
  let width : ℕ := q / 2 + 1
  let slot (x : ℕ) := (x - lo) / width
  let bins := range ((hi - lo) / width + 1)
  have hWidth : 0 < width := Nat.succ_pos _
  have hMap : ∀ x ∈ Ico lo hi, slot x ∈ bins := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.sub_le_sub_right (mem_Ico.mp hx).2.le lo)))
  have hSpread (b : ℕ) :
      ∀ x ∈ (Ico lo hi).filter (fun x => slot x = b),
      ∀ y ∈ (Ico lo hi).filter (fun y => slot y = b),
      2 * |(x : ℤ) - (y : ℤ)| ≤ (q : ℤ) := by
    intro x hx y hy
    obtain ⟨hxI, hxB⟩ := mem_filter.mp hx
    obtain ⟨hyI, hyB⟩ := mem_filter.mp hy
    have hx0 : lo ≤ x := (mem_Ico.mp hxI).1
    have hy0 : lo ≤ y := (mem_Ico.mp hyI).1
    have hxL : b * width ≤ x - lo := (Nat.le_div_iff_mul_le hWidth).mp hxB.ge
    have hyL : b * width ≤ y - lo := (Nat.le_div_iff_mul_le hWidth).mp hyB.ge
    have hxU : x - lo < (b + 1) * width := (Nat.div_lt_iff_lt_mul hWidth).mp
      (hxB.trans_lt (Nat.lt_succ_self b))
    have hyU : y - lo < (b + 1) * width := (Nat.div_lt_iff_lt_mul hWidth).mp
      (hyB.trans_lt (Nat.lt_succ_self b))
    rw [Nat.add_mul, Nat.one_mul] at hxU hyU
    have hxy : x < y + width := by omega
    have hyx : y < x + width := by omega
    have hxy' : (x : ℤ) < (y : ℤ) + width := by exact_mod_cast hxy
    have hyx' : (y : ℤ) < (x : ℤ) + width := by exact_mod_cast hyx
    have habs : |(x : ℤ) - (y : ℤ)| < (width : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hHalf : 2 * (q / 2) ≤ q := by omega
    have hHalf' : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ q := by exact_mod_cast hHalf
    have hWidth' : (width : ℤ) = ((q / 2 : ℕ) : ℤ) + 1 := by simp [width]
    omega
  calc
    _ = ∑ b ∈ bins, ∑ x ∈ (Ico lo hi).filter (fun x => slot x = b), f x :=
      (sum_fiberwise_of_maps_to hMap f).symm
    _ ≤ ∑ _b ∈ bins, budget :=
      sum_le_sum fun b _ => hBudget _ (filter_subset _ _) (hSpread b)
    _ = _ := by simp [bins, width, sum_const, nsmul_eq_mul]

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RationalRowLargeSieve

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem phase_on_rationalRow (α : ℝ) (x j : ℕ) :
    B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.mode (j : ℤ) (Int.fract (α * x)) = phase (α * x * j) := by
  have hShift : α * (x : ℝ) * (j : ℝ) =
      Int.fract (α * (x : ℝ)) * j + (((⌊α * (x : ℝ)⌋ : ℤ) * (j : ℤ) : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  calc
    _ = phase (Int.fract (α * (x : ℝ)) * j) := by
      unfold B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.mode B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.frequency phase
      congr 1
      push_cast
      ring
    _ = _ := by rw [hShift, ← phase_add, phase_intCast, mul_one]

/-- A rational approximation separates the fractional parts in a short block of rows.
The resulting large-sieve bound is uniform in the complex long coefficients. -/
theorem rationalRowLargeSieve_block {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (rows : Finset ℕ)
    (hSpread : ∀ x ∈ rows, ∀ y ∈ rows, 2 * |(x : ℤ) - (y : ℤ)| ≤ (q : ℤ))
    (N : ℕ) (c : ℕ → ℂ) :
    (∑ x ∈ rows, ‖∑ j ∈ range N, c j * phase (α * x * j)‖ ^ 2) ≤
      (6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N)) * ∑ j ∈ range N, ‖c j‖ ^ 2 := by
  classical
  let frac (x : ℕ) := Int.fract (α * (x : ℝ))
  let points := rows.image frac
  let ρ : ℝ := 1 / (4 * (q : ℝ))
  have hqI : (0 : ℤ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hApprox' : |α - (a : ℝ) / (↑(q : ℤ) : ℝ)| ≤ 1 / (↑(q : ℤ) : ℝ) ^ 2 := by
    simpa only [Int.cast_natCast] using hApprox
  have hSep (x : ℕ) (hx : x ∈ rows) (y : ℕ) (hy : y ∈ rows) (hne : x ≠ y) :
      1 / (2 * (q : ℝ)) ≤ |frac x - frac y| := by
    have hn : (x : ℤ) ≠ (y : ℤ) := by exact_mod_cast hne
    let k : ℤ := ⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋
    have heq : α * (↑((x : ℤ) - (y : ℤ)) : ℝ) - (k : ℝ) = frac x - frac y := by
      dsimp only [frac, k]
      unfold Int.fract
      push_cast
      ring
    simpa only [Int.cast_natCast, heq] using rationalApprox_difference_abs_ge (k := k) hqI hCoprime
      (sub_ne_zero.mpr hn) (hSpread x hx y hy) hApprox'
  have hInj : Set.InjOn frac (↑rows : Set ℕ) := by
    intro x hx y hy heq
    by_contra hne
    have h := hSep x hx y hy hne
    rw [heq, sub_self, abs_zero] at h
    exact (not_le_of_gt (by positivity : 0 < 1 / (2 * (q : ℝ)))) h
  have hUnit : (↑points : Set ℝ) ⊆ Set.Icc 0 1 := by
    intro t ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_one (by positivity)).2
    linarith
  have hRadius : 2 * ρ = 1 / (2 * (q : ℝ)) := by
    dsimp [ρ]
    field_simp <;> ring
  have hSeparated : (↑points : Set ℝ).Pairwise (fun x y => 2 * ρ ≤ |x - y|) := by
    intro s hs t ht hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact hRadius.le.trans (hSep x hx y hy (fun h => hne (congrArg frac h)))
  have hConstant : 3 / (2 * ρ) = 6 * (q : ℝ) := by
    rw [hRadius]
    field_simp
    ring
  calc
    _ = ∑ t ∈ points, ‖∑ j ∈ range N, c j * B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.mode (j : ℤ) t‖ ^ 2 := by
      dsimp only [points]
      rw [sum_image]
      · exact sum_congr rfl fun x _ => by simp only [frac, phase_on_rationalRow]
      · exact fun x hx y hy h => hInj hx hy h
    _ ≤ _ := by
      simpa only [hConstant] using
        B13BilateralVaughanReductionProof.DyadicMixedB4Fourier.additive_large_sieve N c points hρ hρ1 hUnit hSeparated

/-- The same bound on a full interval, with one contribution per short row block. -/
theorem rationalRowLargeSieve_interval {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (lo hi N : ℕ) (c : ℕ → ℂ) :
    (∑ x ∈ Ico lo hi, ‖∑ j ∈ range N, c j * phase (α * x * j)‖ ^ 2) ≤
      (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) *
        ((6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N)) * ∑ j ∈ range N, ‖c j‖ ^ 2) :=
  sum_Ico_le_rationalBlocks q lo hi _ _ fun C _ hC =>
    rationalRowLargeSieve_block hq hCoprime hApprox C hC N c

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanRowsLargeSieve

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem sum_dyadicCell_masks_le (depth N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ v ∈ range N, 0 ≤ f v) :
    (∑ C ∈ dyadicCells depth, ∑ v ∈ range N, if v ∈ dyadicCell C then f v else 0) ≤
      (↑(depth + 1) : ℝ) * ∑ v ∈ range N, f v := by
  classical
  rw [dyadicCells, sum_product]
  calc
    _ ≤ ∑ _ ∈ range (depth + 1), ∑ v ∈ range N, f v := by
      refine sum_le_sum fun k _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun v hv => ?_
      let S := (range (2 ^ depth)).filter fun j => v ∈ dyadicCell (k, j)
      have hS : S.card ≤ 1 := by
        refine card_le_one.mpr fun i hi j hj => ?_
        by_contra hne
        have hCells : (k, i) ≠ (k, j) := fun h => hne (congrArg Prod.snd h)
        exact disjoint_left.mp (dyadicCell_disjoint_of_same_level (a := (k, i)) (b := (k, j)) rfl hCells)
          (mem_filter.mp hi).2 (mem_filter.mp hj).2
      calc
        _ = ∑ _ ∈ S, f v := (sum_filter _ _).symm
        _ = (S.card : ℝ) * f v := by rw [sum_const, nsmul_eq_mul]
        _ ≤ f v := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS : (S.card : ℝ) ≤ 1) (hf v hv)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The rational-approximation sieve constant for frequencies in a common row interval. -/
def rationalRowSieveConstant (q rowLo rowHi N : ℕ) : ℝ :=
  (↑((rowHi - rowLo) / (q / 2 + 1) + 1) : ℝ) * (6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N))

private theorem rationalRowLargeSieve_dyadic {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (rowLo rowHi N depth : ℕ) (β : ℕ → ℂ) :
    (∑ x ∈ Ico rowLo rowHi, ∑ C ∈ dyadicCells depth,
      ‖∑ v ∈ range N, (if v ∈ dyadicCell C then β v else 0) * phase (α * x * v)‖ ^ 2) ≤
      (↑(depth + 1) : ℝ) * (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖β v‖ ^ 2) := by
  classical
  let K := rationalRowSieveConstant q rowLo rowHi N
  have hK : 0 ≤ K := by
    unfold K rationalRowSieveConstant
    positivity
  have hMask :
      (∑ C ∈ dyadicCells depth, ∑ v ∈ range N, ‖if v ∈ dyadicCell C then β v else 0‖ ^ 2) ≤
        (↑(depth + 1) : ℝ) * ∑ v ∈ range N, ‖β v‖ ^ 2 := by
    convert sum_dyadicCell_masks_le depth N (fun v => ‖β v‖ ^ 2) (fun _ _ => sq_nonneg _) using 1
    refine sum_congr rfl fun C _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [sum_comm]
  calc
    _ ≤ ∑ C ∈ dyadicCells depth, K * ∑ v ∈ range N, ‖if v ∈ dyadicCell C then β v else 0‖ ^ 2 := by
      refine sum_le_sum fun C _ => ?_
      simpa only [K, rationalRowSieveConstant, mul_assoc] using
        rationalRowLargeSieve_interval hq hCoprime hApprox rowLo rowHi N
          (fun v => if v ∈ dyadicCell C then β v else 0)
    _ = K * ∑ C ∈ dyadicCells depth, ∑ v ∈ range N, ‖if v ∈ dyadicCell C then β v else 0‖ ^ 2 := by
      rw [mul_sum]
    _ ≤ K * ((↑(depth + 1) : ℝ) * ∑ v ∈ range N, ‖β v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hMask hK
    _ = _ := mul_left_comm _ _ _

private theorem sum_dyadicCell_zeroExtended_eq {R : Type*} [AddCommMonoid R] (C : DyadicCell) (N : ℕ) (f : ℕ → R) :
    (∑ v ∈ dyadicCell C, if v < N then f v else 0) =
      ∑ v ∈ range N, if v ∈ dyadicCell C then f v else 0 := by
  classical
  rw [← sum_filter]
  simp only [← mem_range, ← sum_filter]
  exact sum_congr (by ext v; simp only [mem_filter, and_comm]) fun _ _ => rfl

/-- Disjoint long intervals may depend on the entire row (including the two
factors representing its product). The divisor normalization then pays all such
representations before the shared rational large sieve is used. -/
theorem sum_productRows_intervalEnergy_le {ι : Type*} {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (A U : Finset ℕ) (I : Finset ι) (rowLo rowHi N depth : ℕ)
    (lo hi : ℕ → ℕ → ι → ℕ) (β : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico rowLo rowHi)
    (hHi : ∀ a ∈ A, ∀ u ∈ U, ∀ c ∈ I, hi a u c ≤ min N (2 ^ depth))
    (hDis : ∀ a ∈ A, ∀ u ∈ U, ∀ c ∈ I, ∀ d ∈ I, c ≠ d →
      Disjoint (Ico (lo a u c) (hi a u c)) (Ico (lo a u d) (hi a u d))) :
    (∑ a ∈ A, ∑ u ∈ U,
      (∑ c ∈ I, ‖∑ v ∈ Ico (lo a u c) (hi a u c),
        β v * phase (α * ((a * u : ℕ) : ℝ) * v)‖ ^ 2) / (natDivisorCount (a * u) : ℝ)) ≤
      (↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) *
        (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖β v‖ ^ 2)) := by
  classical
  let F (x : ℕ) := ∑ C ∈ dyadicCells depth,
    ‖∑ v ∈ range N, (if v ∈ dyadicCell C then β v else 0) * phase (α * x * v)‖ ^ 2
  let L : ℝ := ↑(2 * (depth + 1) : ℕ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hFourier (a : ℕ) (ha : a ∈ A) (u : ℕ) (hu : u ∈ U) :
      (∑ c ∈ I, ‖∑ v ∈ Ico (lo a u c) (hi a u c),
        β v * phase (α * ((a * u : ℕ) : ℝ) * v)‖ ^ 2) ≤ L * F (a * u) := by
    let f (v : ℕ) := β v * phase (α * ((a * u : ℕ) : ℝ) * v)
    let f₀ (v : ℕ) := if v < N then f v else 0
    have hCut : ∀ c ∈ I, hi a u c ≤ 2 ^ depth :=
      fun c hc => (hHi a ha u hu c hc).trans (min_le_right _ _)
    have hAbs (c : ι) (hc : c ∈ I) :
        (∑ v ∈ Ico (lo a u c) (hi a u c), f v) = ∑ v ∈ Ico (lo a u c) (hi a u c), f₀ v := by
      refine sum_congr rfl fun v hv => ?_
      have hN := (mem_Ico.mp hv).2.trans_le ((hHi a ha u hu c hc).trans (min_le_left _ _))
      exact (ite_eq_left hN).symm
    have hCell (C : DyadicCell) :
        (∑ v ∈ dyadicCell C, f₀ v) =
          ∑ v ∈ range N, (if v ∈ dyadicCell C then β v else 0) *
            phase (α * ((a * u : ℕ) : ℝ) * v) := by
      rw [show (∑ v ∈ dyadicCell C, f₀ v) =
          ∑ v ∈ range N, if v ∈ dyadicCell C then f v else 0 from sum_dyadicCell_zeroExtended_eq C N f]
      simp only [ite_mul, zero_mul, f]
    change (∑ c ∈ I, ‖∑ v ∈ Ico (lo a u c) (hi a u c), f v‖ ^ 2) ≤ L * F (a * u)
    calc
      _ = ∑ c ∈ I, ‖∑ v ∈ Ico (lo a u c) (hi a u c), f₀ v‖ ^ 2 :=
        sum_congr rfl fun c hc => by rw [hAbs c hc]
      _ ≤ L * ∑ C ∈ dyadicCells depth, ‖∑ v ∈ dyadicCell C, f₀ v‖ ^ 2 :=
        disjointIntervals_dyadicEnergy_le I depth (lo a u) (hi a u) f₀ hCut (hDis a ha u hu)
      _ = _ := by
        unfold F
        congr 1
        exact sum_congr rfl fun C _ => by rw [hCell C]
  calc
    _ ≤ ∑ a ∈ A, ∑ u ∈ U, L * F (a * u) / (natDivisorCount (a * u) : ℝ) := by
      refine sum_le_sum fun a ha => sum_le_sum fun u hu => ?_
      exact div_le_div_of_nonneg_right (hFourier a ha u hu) (Nat.cast_nonneg _)
    _ = L * ∑ a ∈ A, ∑ u ∈ U, F (a * u) / (natDivisorCount (a * u) : ℝ) := by
      simp only [mul_sum, mul_div_assoc]
    _ ≤ L * ∑ x ∈ Ico rowLo rowHi, F x := mul_le_mul_of_nonneg_left
      (sum_productRows_div_count_le hA hU hRows F (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) hL
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rationalRowLargeSieve_dyadic hq hCoprime hApprox rowLo rowHi N depth β) hL

/-- The two actual product coordinates and the physical cap satisfy the
moving-interval large sieve at fixed levels of the two coordinate boxes. -/
theorem vaughanBoxRowEnergy_le {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (A U : Finset ℕ) (I : Finset (DyadicCell × DyadicCell))
    (rowLo rowHi N depth vLo vHi cap : ℕ) (β : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico rowLo rowHi)
    (hHi : vHi ≤ min N (2 ^ depth))
    (hLevels : ∀ c ∈ I, ∀ d ∈ I, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    (∑ a ∈ A, ∑ u ∈ U,
      (∑ c ∈ I, ‖∑ v ∈ Ico (vaughanBoxRowLo vLo u (a * u) c) (vaughanBoxRowHi vHi cap u (a * u) c),
        β v * phase (α * ((a * u : ℕ) : ℝ) * v)‖ ^ 2) / (natDivisorCount (a * u) : ℝ)) ≤
      (↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) *
        (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖β v‖ ^ 2)) :=
  sum_productRows_intervalEnergy_le hq hCoprime hApprox A U I rowLo rowHi N depth
    (fun a u => vaughanBoxRowLo vLo u (a * u))
    (fun a u => vaughanBoxRowHi vHi cap u (a * u)) β hA hU hRows
    (fun a _ u _ c _ => (vaughanBoxRowHi_le vHi cap u (a * u) c).trans hHi)
    (fun a ha u hu c hc d hd hne =>
      vaughanBoxRows_disjoint (hU u hu) (Nat.mul_pos (hA a ha) (hU u hu)) vLo vHi cap
        (hLevels c hc d hd).1 (hLevels c hc d hd).2 hne)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTwoFactorBoxes

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The long-factor sum in a single row of the two-factor box. -/
def b22VaughanLongRow (vLo vHi cap a u : ℕ) (C : DyadicCell × DyadicCell)
    (β : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ v ∈ Ico (vaughanBoxRowLo vLo u (a * u) C) (vaughanBoxRowHi vHi cap u (a * u) C),
    β v * phase (α * ((a * u : ℕ) : ℝ) * v)

/-- The two-factor exponential sum, preserving the short phase and the
original Möbius, short, inner-product and outer-product coordinates. -/
def b22VaughanTwoFactorBox (A U : Finset ℕ) (S D : DyadicCell) (C : DyadicCell × DyadicCell)
    (vLo vHi cap : ℕ) (z γ β : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S), ∑ u ∈ U,
    (z a * b22DivisorCellWeight a D * γ u) * b22VaughanLongRow vLo vHi cap a u C β α

/-- Fixed levels of the four actual box coordinates obey the two-factor
pointwise square-sum estimate for arbitrary complex split coefficients. -/
theorem sum_sq_norm_b22VaughanTwoFactorBox_le {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (A U : Finset ℕ) (I J : Finset DyadicCell) (K : Finset (DyadicCell × DyadicCell))
    (rowLo rowHi N depth vLo vHi cap : ℕ) (z γ β : ℕ → ℂ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico rowLo rowHi)
    (hHi : vHi ≤ min N (2 ^ depth))
    (hI : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) (hJ : ∀ c ∈ J, ∀ d ∈ J, c.1 = d.1)
    (hK : ∀ c ∈ K, ∀ d ∈ K, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    (∑ S ∈ I, ∑ D ∈ J, ∑ C ∈ K,
      ‖b22VaughanTwoFactorBox A U S D C vLo vHi cap z γ β α‖ ^ 2) ≤
      ((∑ a ∈ A, (natDivisorCount a : ℝ) ^ 3) *
        ∑ u ∈ U, (natDivisorCount u : ℝ) * ‖γ u‖ ^ 2) *
      ((↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) *
        (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖β v‖ ^ 2))) := by
  let R (C : DyadicCell × DyadicCell) :=
    ∑ a ∈ A, ∑ u ∈ U, ‖b22VaughanLongRow vLo vHi cap a u C β α‖ ^ 2 / (natDivisorCount (a * u) : ℝ)
  let B : ℝ := (↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) *
    (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖β v‖ ^ 2))
  have hB : 0 ≤ B := by
    unfold B rationalRowSieveConstant
    positivity
  have hRight : (∑ C ∈ K, R C) ≤ B := by
    calc
      _ = ∑ a ∈ A, ∑ u ∈ U,
          (∑ C ∈ K, ‖b22VaughanLongRow vLo vHi cap a u C β α‖ ^ 2) / (natDivisorCount (a * u) : ℝ) := by
        simp only [R, sum_div]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
      _ ≤ _ := vaughanBoxRowEnergy_le hq hCoprime hApprox A U K rowLo rowHi N depth vLo vHi cap
        β hA hU hRows hHi hK
  have hLeft (S D : DyadicCell) : 0 ≤ b22VaughanLeftEnergy A U S D z γ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hTerm (S D : DyadicCell) (C : DyadicCell × DyadicCell) :
      ‖b22VaughanTwoFactorBox A U S D C vLo vHi cap z γ β α‖ ^ 2 ≤
        b22VaughanLeftEnergy A U S D z γ * R C := by
    let A' := A.filter (fun a => a ∈ dyadicCell S)
    let f (p : ℕ × ℕ) := z p.1 * b22DivisorCellWeight p.1 D * γ p.2
    let g (p : ℕ × ℕ) := b22VaughanLongRow vLo vHi cap p.1 p.2 C β α
    let w (p : ℕ × ℕ) := (natDivisorCount (p.1 * p.2) : ℝ)
    have hWeight (p : ℕ × ℕ) (hp : p ∈ A' ×ˢ U) : 0 < w p := by
      obtain ⟨ha, hu⟩ := mem_product.mp hp
      have hPos := Nat.mul_pos (hA p.1 (mem_filter.mp ha).1) (hU p.2 hu)
      have hCount : 0 < natDivisorCount (p.1 * p.2) :=
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hPos.ne'⟩⟩
      change (0 : ℝ) < (natDivisorCount (p.1 * p.2) : ℝ)
      exact_mod_cast hCount
    have hSubset : (∑ a ∈ A', ∑ u ∈ U, ‖g (a, u)‖ ^ 2 / w (a, u)) ≤ R C :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sum_nonneg fun _ _ => by dsimp only [w]; positivity
    calc
      _ ≤ b22VaughanLeftEnergy A U S D z γ * ∑ a ∈ A', ∑ u ∈ U, ‖g (a, u)‖ ^ 2 / w (a, u) := by
        simpa only [b22VaughanTwoFactorBox, b22VaughanLeftEnergy, A', f, g, w, sum_product] using
          norm_sum_mul_sq_le_weighted (A' ×ˢ U) f g w hWeight
      _ ≤ _ := mul_le_mul_of_nonneg_left hSubset (hLeft S D)
  calc
    _ ≤ ∑ S ∈ I, ∑ D ∈ J, b22VaughanLeftEnergy A U S D z γ * B := by
      refine sum_le_sum fun S _ => sum_le_sum fun D _ => ?_
      calc
        _ ≤ ∑ C ∈ K, b22VaughanLeftEnergy A U S D z γ * R C := sum_le_sum fun C _ => hTerm S D C
        _ = b22VaughanLeftEnergy A U S D z γ * ∑ C ∈ K, R C := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hRight (hLeft S D)
    _ = (∑ S ∈ I, ∑ D ∈ J, b22VaughanLeftEnergy A U S D z γ) * B := by simp only [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_b22VaughanLeftEnergy_le A U I J z γ hz hA hU hI hJ) hB

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanAtomBoxes

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The two-factor box sum is exactly the original atom polynomial with
the indicated restriction on the long convolution factors. -/
theorem b22AtomFourierSeries_vaughanLongBlock_eq
    (cap : ℕ) (A U : Finset ℕ) (S D : DyadicCell) (C : DyadicCell × DyadicCell)
    (vLo vHi : ℕ) (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u) (hvLo : 0 < vLo) :
    atomFourierSeries ((b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A))
      (fun r => (r.weight (b22VaughanLongBlockWeight U vLo vHi γ β) : ℂ) * z r.short) α =
      b22VaughanTwoFactorBox A U S D C vLo vHi cap z (fun u => (γ u : ℂ)) (fun v => (β v : ℂ)) α := by
  classical
  let W := b22VaughanLongBlockWeight U vLo vHi γ β
  let f (a p d : ℕ) := (((-mu d : ℝ) : ℂ) * z a) * ((W p : ℂ) * phase (α * a * p))
  have hPhase (a u v : ℕ) : phase (α * (a * ((u * v : ℕ) : ℝ))) = phase (α * (((a * u : ℕ) : ℝ) * v)) := by
    congr 1
    push_cast
    ring
  unfold atomFourierSeries
  calc
    _ = ∑ r ∈ (b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A),
        f r.short r.long r.divisor := by
      refine sum_congr rfl fun r hr => ?_
      have hAmbient : r ∈ b22AmbientAtoms cap := (mem_filter.mp (mem_filter.mp hr).1).1
      have ha := (Nat.mem_divisors.mp (mem_sigma.mp (mem_sigma.mp hAmbient).2).1).1
      have hp : r.short * r.long = r.physical := Nat.mul_div_cancel' ha
      have hMode : mode r.physical α = phase (α * r.short * r.long) := by
        rw [mode, Int.cast_natCast, ← hp, Nat.cast_mul]
        congr 1
        ring
      simp only [f, W, Atom.weight, Complex.ofReal_mul, hMode]
      ring
    _ = ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        ∑ p ∈ (Icc 1 (cap / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2),
          ∑ d ∈ a.divisors.filter (fun d => d ∈ dyadicCell D), f a p d :=
      sum_b22BoxAtoms_eq_shortLong cap A S D C f hA
    _ = ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        ∑ p ∈ (Icc 1 (cap / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2),
          (z a * b22DivisorCellWeight a D) * ((W p : ℂ) * phase (α * a * p)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun p _ => ?_
      simp only [b22DivisorCellWeight, sum_mul, mul_sum, f]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      unfold b22VaughanTwoFactorBox
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_sum]
      rw [sum_b22VaughanLongBlockWeight_eq_rows U vLo vHi cap a C γ β
        (fun p => phase (α * a * p)) (hA a (mem_filter.mp ha).1) hU hvLo, mul_sum]
      simp only [b22VaughanLongRow, hPhase, mul_assoc]

/-- All possible factor pairs of the original remainder at a cofactor at
most the physical bound are contained in these finite factor blocks. -/
theorem b22VaughanLongBlockWeight_full_eq_rest (V cap p : ℕ) (hp : p ≤ cap) :
    b22VaughanLongBlockWeight (Icc (V + 1) cap) (V + 1) (cap + 1)
      (b22VaughanMuFactor V) (b22VaughanLambdaFactor V) p = vaughanRest V p := by
  rw [b22VaughanLongBlockWeight, vaughanRest_apply_eq_divisorSum]
  refine sum_congr rfl fun u hu => ?_
  have hDiv := Nat.mem_divisors.mp hu
  have huCap := (Nat.le_of_dvd (Nat.pos_of_ne_zero hDiv.2) hDiv.1).trans hp
  have hvCap := (Nat.div_le_self p u).trans hp
  by_cases hU : V + 1 ≤ u
  · by_cases hV : V + 1 ≤ p / u
    · exact ite_eq_left ⟨mem_Icc.mpr ⟨hU, huCap⟩, mem_Ico.mpr ⟨hV, Nat.lt_succ_of_le hvCap⟩⟩
    · rw [ite_eq_right (fun h => hV (mem_Ico.mp h.2).1),
        b22VaughanLambdaFactor_eq_zero (Nat.lt_succ_iff.mp (lt_of_not_ge hV)), mul_zero]
  · rw [ite_eq_right (fun h => hU (mem_Icc.mp h.1).1),
      b22VaughanMuFactor_eq_zero (Nat.lt_succ_iff.mp (lt_of_not_ge hU)), zero_mul]

/-- A fixed pair of genuine Vaughan factor blocks, with both original
weights, obeys the atom-box pointwise square-sum bound. -/
theorem sum_sq_norm_b22VaughanRestAtomBoxes_le {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (V : ℕ) (A U : Finset ℕ) (I J : Finset DyadicCell) (K : Finset (DyadicCell × DyadicCell))
    (rowLo rowHi N depth vLo vHi cap : ℕ) (z : ℕ → ℂ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hvLo : 0 < vLo) (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico rowLo rowHi)
    (hHi : vHi ≤ min N (2 ^ depth))
    (hI : ∀ c ∈ I, ∀ d ∈ I, c.1 = d.1) (hJ : ∀ c ∈ J, ∀ d ∈ J, c.1 = d.1)
    (hK : ∀ c ∈ K, ∀ d ∈ K, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    (∑ S ∈ I, ∑ D ∈ J, ∑ C ∈ K,
      ‖atomFourierSeries ((b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun t => t.short ∈ A))
        (fun t => (t.weight (b22VaughanLongBlockWeight U vLo vHi
          (b22VaughanMuFactor V) (b22VaughanLambdaFactor V)) : ℂ) * z t.short) α‖ ^ 2) ≤
      ((∑ a ∈ A, (natDivisorCount a : ℝ) ^ 3) *
        ∑ u ∈ U, (natDivisorCount u : ℝ) * ‖b22VaughanMuFactor V u‖ ^ 2) *
      ((↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) *
        (rationalRowSieveConstant q rowLo rowHi N * ∑ v ∈ range N, ‖b22VaughanLambdaFactor V v‖ ^ 2))) := by
  simp only [b22AtomFourierSeries_vaughanLongBlock_eq cap A U _ _ _ vLo vHi z
    (b22VaughanMuFactor V) (b22VaughanLambdaFactor V) α hA hU hvLo]
  simpa only [Complex.norm_real] using
    sum_sq_norm_b22VaughanTwoFactorBox_le hq hCoprime hApprox A U I J K rowLo rowHi N depth
      vLo vHi cap z (fun u => ((b22VaughanMuFactor V u : ℝ) : ℂ))
      (fun v => ((b22VaughanLambdaFactor V v : ℝ) : ℂ)) hz hA hU hRows hHi hI hJ hK

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanBlockMoments

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The divisor moment of a bounded support, also allowing the zero
index since the positive divisor powers vanish there. -/
theorem divisorMoment_on_support_le (S : Finset ℕ) (M k : ℕ)
    (hM : 1 ≤ M) (hk : 0 < k) (hS : ∀ x ∈ S, x ≤ M) :
    (∑ x ∈ S, (natDivisorCount x : ℝ) ^ k) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ k - 1) := by
  let F (x : ℕ) := (natDivisorCount x : ℝ) ^ k
  have hZero : F 0 = 0 := by simp [F, natDivisorCount, hk.ne']
  have hErase : (∑ x ∈ S, F x) = ∑ x ∈ S.erase 0, F x := by
    by_cases h0 : 0 ∈ S
    · simpa only [hZero, add_zero] using (sum_erase_add S F h0).symm
    · rw [erase_eq_of_notMem h0]
  have hSubset : S.erase 0 ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨hne, hxS⟩ := mem_erase.mp hx
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, hS x hxS⟩
  calc
    _ = ∑ x ∈ S.erase 0, F x := hErase
    _ ≤ ∑ x ∈ Icc 1 M, F x := sum_le_sum_of_subset_of_nonneg hSubset fun _ _ _ => by
      dsimp only [F]
      positivity
    _ ≤ _ := divisorMoment_le M k hM

/-- A divisor-bounded factor weight can be estimated in the same moment
budget on either side of the two-factor sieve. -/
theorem sum_sq_norm_mul_divisorPower_le {𝕂 : Type*} [NormedAddCommGroup 𝕂]
    (S : Finset ℕ) (M k : ℕ) (c : ℕ → 𝕂) (L : ℝ)
    (hM : 1 ≤ M) (hS : ∀ x ∈ S, x ≤ M)
    (hc : ∀ x ∈ S, ‖c x‖ ≤ L * (natDivisorCount x : ℝ)) :
    (∑ x ∈ S, (natDivisorCount x : ℝ) ^ k * ‖c x‖ ^ 2) ≤
      L ^ 2 * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ (k + 2) - 1)) := by
  calc
    _ ≤ ∑ x ∈ S, L ^ 2 * (natDivisorCount x : ℝ) ^ (k + 2) := by
      refine sum_le_sum fun x hx => ?_
      calc
        _ ≤ (natDivisorCount x : ℝ) ^ k * (L * (natDivisorCount x : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc x hx) 2) (by positivity)
        _ = _ := by rw [pow_add, mul_pow]; ring
    _ = L ^ 2 * ∑ x ∈ S, (natDivisorCount x : ℝ) ^ (k + 2) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (divisorMoment_on_support_le S M (k + 2) hM (by omega) hS) (sq_nonneg _)

theorem norm_b22VaughanLambdaFactor_le_log_mul_divisorCount (V M v : ℕ) (hv : v ≤ M) :
    ‖b22VaughanLambdaFactor V v‖ ≤ Real.log (M : ℝ) * (natDivisorCount v : ℝ) := by
  by_cases h0 : v = 0
  · rw [h0, b22VaughanLambdaFactor_eq_zero (Nat.zero_le V), norm_zero]
    exact mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  · have hτ : (1 : ℝ) ≤ natDivisorCount v := by
      have h : 1 ≤ natDivisorCount v := card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, h0⟩⟩
      exact_mod_cast h
    calc
      _ ≤ Real.log (v : ℝ) := norm_b22VaughanLambdaFactor_le_log V v
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast hv)
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ (Real.log_natCast_nonneg M)

theorem sum_b22VaughanMuFactor_moment_le (V : ℕ) (S : Finset ℕ) (M k : ℕ)
    (hM : 1 ≤ M) (hS : ∀ x ∈ S, x ≤ M) :
    (∑ u ∈ S, (natDivisorCount u : ℝ) ^ k * ‖b22VaughanMuFactor V u‖ ^ 2) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ (k + 2) - 1) := by
  simpa only [one_mul, one_pow] using sum_sq_norm_mul_divisorPower_le S M k (b22VaughanMuFactor V) 1 hM hS
    (fun u _ => by simpa only [one_mul] using norm_b22VaughanMuFactor_le V u)

theorem sum_b22VaughanLambdaFactor_moment_le (V : ℕ) (S : Finset ℕ) (M k : ℕ)
    (hM : 1 ≤ M) (hS : ∀ x ∈ S, x ≤ M) :
    (∑ v ∈ S, (natDivisorCount v : ℝ) ^ k * ‖b22VaughanLambdaFactor V v‖ ^ 2) ≤
      (Real.log (M : ℝ)) ^ 2 * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ (2 ^ (k + 2) - 1)) :=
  sum_sq_norm_mul_divisorPower_le S M k (b22VaughanLambdaFactor V) _ hM hS
    (fun v hv => norm_b22VaughanLambdaFactor_le_log_mul_divisorCount V M v (hS v hv))

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanBoxBudget

namespace B22PrimeDenseNonzeroProof

/-- Numerical budget for the two-free-factor boxes. Here `s` is the
cube-root scale, `A` the short scale, `D ≤ E` the auxiliary factors,
and `q` the denominator of the common deep-arc approximation. -/
theorem vaughanTwoFactorBoxBudget_le {s K A D E q : ℝ}
    (hs : 0 < s) (hK : 1 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D) (hDE : D ≤ E)
    (hShort : A ≤ K * s) (hMass : A * D * E ≤ K * s ^ 3)
    (hStep : s ≤ K * (A * D)) (hDenLow : s ≤ K * q) (hDenHigh : q ≤ K * s ^ 2) :
    (A * D) ^ 2 * E + A * D * E ^ 2 + (A * D * E) ^ 2 / q + A * D * E * q ≤
      (2 * K ^ 2 + 2 * K ^ 3) * s ^ 5 := by
  let M := A * D
  let P := M * E
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hE : 0 ≤ E := hD.trans hDE
  have hM : 0 ≤ M := mul_nonneg hA hD
  have hP : 0 ≤ P := mul_nonneg hM hE
  have hMHigh : M ≤ K * s ^ 2 := by
    apply (sq_le_sq₀ hM (by positivity)).mp
    calc
      _ = A * (M * D) := by dsimp [M]; ring
      _ ≤ A * P := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDE hM) hA
      _ ≤ (K * s) * (K * s ^ 3) := mul_le_mul hShort hMass hP (by positivity)
      _ = _ := by ring
  have hEHigh : E ≤ K ^ 2 * s ^ 2 := by
    apply (mul_le_mul_iff_left₀ hs).mp
    calc
      E * s = s * E := mul_comm _ _
      _ ≤ (K * M) * E := mul_le_mul_of_nonneg_right hStep hE
      _ = K * P := by dsimp [P]; ring
      _ ≤ K * (K * s ^ 3) := mul_le_mul_of_nonneg_left hMass hK0
      _ = _ := by ring
  have hq : 0 < q := by
    by_contra! h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hK0 h
    linarith
  have hFirst : M ^ 2 * E ≤ K ^ 2 * s ^ 5 := calc
    _ = P * M := by dsimp [P]; ring
    _ ≤ (K * s ^ 3) * (K * s ^ 2) := mul_le_mul hMass hMHigh hM (by positivity)
    _ = _ := by ring
  have hSecond : M * E ^ 2 ≤ K ^ 3 * s ^ 5 := calc
    _ = P * E := by dsimp [P]; ring
    _ ≤ (K * s ^ 3) * (K ^ 2 * s ^ 2) := mul_le_mul hMass hEHigh hE (by positivity)
    _ = _ := by ring
  have hThird : P ^ 2 / q ≤ K ^ 3 * s ^ 5 := by
    apply (div_le_iff₀ hq).2
    calc
      _ ≤ (K * s ^ 3) ^ 2 := pow_le_pow_left₀ hP hMass 2
      _ = (K ^ 2 * s ^ 5) * s := by ring
      _ ≤ (K ^ 2 * s ^ 5) * (K * q) := mul_le_mul_of_nonneg_left hDenLow (by positivity)
      _ = _ := by ring
  have hLast : P * q ≤ K ^ 2 * s ^ 5 := calc
    _ ≤ (K * s ^ 3) * (K * s ^ 2) := mul_le_mul hMass hDenHigh hq.le (by positivity)
    _ = _ := by ring
  change M ^ 2 * E + M * E ^ 2 + P ^ 2 / q + P * q ≤ _
  calc
    _ ≤ K ^ 2 * s ^ 5 + K ^ 3 * s ^ 5 + K ^ 3 * s ^ 5 + K ^ 2 * s ^ 5 :=
      by exact add_le_add (add_le_add (add_le_add hFirst hSecond) hThird) hLast
    _ = _ := by ring

/-- The number of short rational blocks and the single-block sieve size
are controlled by the common row and long-variable scales. -/
theorem vaughanRationalBlockBudget_le {q rowLo rowHi N : ℕ} {M E : ℝ}
    (hq : 0 < q) (hM : ((rowHi - rowLo : ℕ) : ℝ) ≤ M) (hE : (N : ℝ) ≤ E) :
    (↑((rowHi - rowLo) / (q / 2 + 1) + 1) : ℝ) * (6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N)) ≤
      (24 + 24 * Real.pi) * (1 + M / (q : ℝ)) * ((q : ℝ) + E) := by
  let k := (rowHi - rowLo) / (q / 2 + 1)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqOne : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMt : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  have hEt : 0 ≤ E := (Nat.cast_nonneg _).trans hE
  have hkMul : k * q ≤ 2 * (rowHi - rowLo) := by
    have hStep : q ≤ 2 * (q / 2 + 1) := by omega
    calc
      _ ≤ k * (2 * (q / 2 + 1)) := Nat.mul_le_mul_left k hStep
      _ = 2 * (k * (q / 2 + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  have hkMulR : (k : ℝ) * q ≤ 2 * ((rowHi - rowLo : ℕ) : ℝ) := by exact_mod_cast hkMul
  have hk : (k : ℝ) ≤ 2 * M / (q : ℝ) :=
    (le_div_iff₀ hqR).2 (hkMulR.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
  have hBlocks : (↑(k + 1) : ℝ) ≤ 2 * (1 + M / (q : ℝ)) := by
    rw [mul_div_assoc] at hk
    push_cast
    linarith
  have hSize : 6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N) ≤ (12 + 12 * Real.pi) * ((q : ℝ) + E) := by
    have hLong := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 12 * Real.pi)
    calc
      _ ≤ 12 * (q : ℝ) + 12 * Real.pi * E := by linarith
      _ ≤ 12 * (q : ℝ) + 12 * Real.pi * E + (12 * E + 12 * Real.pi * q) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  change (↑(k + 1) : ℝ) * (6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N)) ≤ _
  calc
    _ ≤ (2 * (1 + M / (q : ℝ))) * ((12 + 12 * Real.pi) * ((q : ℝ) + E)) :=
      mul_le_mul hBlocks hSize (by positivity) (by positivity)
    _ = _ := by ring

/-- Multiplying the rational row bound by the two coefficient masses gives
the four terms in the cube-root-scale budget. -/
theorem vaughanRationalBlockBudget_mul_mass_le {q rowLo rowHi N : ℕ} {M E : ℝ}
    (hq : 0 < q) (hM : ((rowHi - rowLo : ℕ) : ℝ) ≤ M) (hE : (N : ℝ) ≤ E) :
    (M * E) * ((↑((rowHi - rowLo) / (q / 2 + 1) + 1) : ℝ) *
      (6 * (q : ℝ) + 6 * (1 + 2 * Real.pi * N))) ≤
      (24 + 24 * Real.pi) * (M ^ 2 * E + M * E ^ 2 + (M * E) ^ 2 / (q : ℝ) + M * E * q) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hMt : 0 ≤ M := (Nat.cast_nonneg _).trans hM
  have hEt : 0 ≤ E := (Nat.cast_nonneg _).trans hE
  calc
    _ ≤ (M * E) * ((24 + 24 * Real.pi) * (1 + M / (q : ℝ)) * ((q : ℝ) + E)) :=
      mul_le_mul_of_nonneg_left (vaughanRationalBlockBudget_le hq hM hE) (mul_nonneg hMt hEt)
    _ = _ := by field_simp [hqR]; ring

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeTwoPointwise

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The energy of the original atom boxes for one fixed pair of decomposition blocks. -/
def b22VaughanAtomBlockEnergy (cap : ℕ) (A U : Finset ℕ)
    (I J : Finset DyadicCell) (K : Finset (DyadicCell × DyadicCell))
    (vLo vHi : ℕ) (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ S ∈ I, ∑ D ∈ J, ∑ C ∈ K,
    ‖atomFourierSeries ((b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun t => t.short ∈ A))
      (fun t => (t.weight (b22VaughanLongBlockWeight U vLo vHi γ β) : ℂ) * z t.short) α‖ ^ 2

set_option maxHeartbeats 1200000 in
/-- A fixed pair of Vaughan factor blocks has the cube-root-scale energy
bound on the original atoms, uniformly in the sharp cutoff cells. Either
factor can be on the row axis when its support is the smaller one. -/
theorem b22VaughanAtomBlockEnergy_le_fiveThirds {q : ℕ} {r : ℤ} {α s K L : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (cap aMax uMax N depth vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hAS : ∀ a ∈ A, a ≤ aMax) (hUS : ∀ u ∈ U, u ≤ uMax)
    (haMax : 1 ≤ aMax) (huMax : 1 ≤ uMax) (hN : 1 ≤ N)
    (hvLo : 0 < vLo) (hHi : vHi ≤ min N (2 ^ depth))
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1)
    (hLA : 1 + Real.log (aMax : ℝ) ≤ L) (hLU : 1 + Real.log (uMax : ℝ) ≤ L)
    (hLN : 1 + Real.log (N : ℝ) ≤ L)
    (hγ : ∀ u ∈ U, ‖γ u‖ ≤ L * (natDivisorCount u : ℝ))
    (hβ : ∀ v ∈ range N, ‖β v‖ ≤ L * (natDivisorCount v : ℝ))
    (hs : 0 < s) (hK : 1 ≤ K)
    (hOrder : (uMax : ℝ) ≤ (N : ℝ)) (hShort : (aMax : ℝ) ≤ K * s)
    (hMass : (aMax : ℝ) * (uMax : ℝ) * (N : ℝ) ≤ K * s ^ 3)
    (hStep : s ≤ K * ((aMax : ℝ) * (uMax : ℝ)))
    (hDenLow : s ≤ K * (q : ℝ)) (hDenHigh : (q : ℝ) ≤ K * s ^ 2) :
    b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α ≤
      (24 + 24 * Real.pi) * ((2 * K ^ 2 + 2 * K ^ 3) * s ^ 5) *
        (2 * (↑(depth + 1) : ℝ) ^ 2 * L ^ 21) := by
  let M := (aMax : ℝ) * (uMax : ℝ)
  let C := rationalRowSieveConstant q 1 (aMax * uMax + 1) N
  let F := ∑ a ∈ A, (natDivisorCount a : ℝ) ^ 3
  let G := ∑ u ∈ U, (natDivisorCount u : ℝ) * ‖γ u‖ ^ 2
  let B := ∑ v ∈ range N, ‖β v‖ ^ 2
  have hC : 0 ≤ C := by unfold C rationalRowSieveConstant; positivity
  have hL : 0 ≤ L := (add_nonneg zero_le_one (Real.log_natCast_nonneg _)).trans hLA
  have hRow (a : ℕ) (ha : a ∈ A) (u : ℕ) (hu : u ∈ U) :
      a * u ∈ Ico 1 (aMax * uMax + 1) :=
    mem_Ico.mpr ⟨Nat.mul_pos (hA a ha) (hU u hu),
      Nat.lt_succ_of_le (Nat.mul_le_mul (hAS a ha) (hUS u hu))⟩
  have hF : F ≤ (aMax : ℝ) * L ^ 7 := by
    have h := divisorMoment_on_support_le A aMax 3 haMax (by decide) hAS
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hLA 7) (Nat.cast_nonneg _))
  have hG : G ≤ (uMax : ℝ) * L ^ 9 := calc
    _ ≤ L ^ 2 * ((uMax : ℝ) * (1 + Real.log (uMax : ℝ)) ^ 7) := by
      simpa only [G, pow_one, show (2 ^ (1 + 2) - 1 : ℕ) = 7 by decide] using sum_sq_norm_mul_divisorPower_le U uMax 1 γ L huMax hUS hγ
    _ ≤ L ^ 2 * ((uMax : ℝ) * L ^ 7) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLU 7) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by ring
  have hB : B ≤ (N : ℝ) * L ^ 5 := calc
    _ ≤ L ^ 2 * ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) := by
      simpa only [B, pow_zero, one_mul, show (2 ^ (0 + 2) - 1 : ℕ) = 3 by decide] using
        sum_sq_norm_mul_divisorPower_le (range N) N 0 β L hN (fun _ h => (mem_range.mp h).le) hβ
    _ ≤ L ^ 2 * ((N : ℝ) * L ^ 3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLN 3) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by ring
  have hWidth : ((aMax * uMax + 1 - 1 : ℕ) : ℝ) ≤ M := by simp [M]
  have hMassSieve : (M * (N : ℝ)) * C ≤ (24 + 24 * Real.pi) * ((2 * K ^ 2 + 2 * K ^ 3) * s ^ 5) := by
    have hSieve := vaughanRationalBlockBudget_mul_mass_le (q := q) (rowLo := 1) (rowHi := aMax * uMax + 1)
      (N := N) hq hWidth (le_refl (N : ℝ))
    refine hSieve.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact vaughanTwoFactorBoxBudget_le hs hK (Nat.cast_nonneg _) (Nat.cast_nonneg _) hOrder
      hShort hMass hStep hDenLow hDenHigh
  calc
    _ ≤ (F * G) * ((↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) * (C * B))) := by
      unfold b22VaughanAtomBlockEnergy
      simp only [b22AtomFourierSeries_vaughanLongBlock_eq cap A U _ _ _ vLo vHi z γ β α hA hU hvLo]
      simpa only [Complex.norm_real, C, F, G, B] using
        sum_sq_norm_b22VaughanTwoFactorBox_le hq hCoprime hApprox A U IA ID IPM 1 (aMax * uMax + 1)
          N depth vLo vHi cap z (fun u => (γ u : ℂ)) (fun v => (β v : ℂ)) hz hA hU hRow hHi hIA hID hIPM
    _ ≤ (((aMax : ℝ) * L ^ 7) * ((uMax : ℝ) * L ^ 9)) *
        ((↑(2 * (depth + 1)) : ℝ) * ((↑(depth + 1) : ℝ) * (C * ((N : ℝ) * L ^ 5)))) := by
      apply mul_le_mul
      · exact mul_le_mul hF hG (by unfold G; positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB hC) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      · unfold B
        positivity
      · positivity
    _ = ((M * (N : ℝ)) * C) * (2 * (↑(depth + 1) : ℝ) ^ 2 * L ^ 21) := by
      unfold M
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hMassSieve (by positivity)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanFactorPartitions

open Finset

namespace B22PrimeDenseNonzeroProof

private theorem sum_partition_indicator {ι R : Type*} [AddCommMonoid R]
    (I : Finset ι) (F : ι → Finset ℕ) (hDis : (↑I : Set ι).PairwiseDisjoint F)
    (x : ℕ) (c : R) :
    (∑ i ∈ I, if x ∈ F i then c else 0) = if x ∈ I.biUnion F then c else 0 := by
  classical
  by_cases hx : x ∈ I.biUnion F
  · rw [ite_eq_left hx]
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    calc
      _ = if x ∈ F i then c else 0 := by
        refine sum_eq_single_of_mem i hi fun j hj hne => ?_
        exact ite_eq_right fun hxj => disjoint_left.mp (hDis hj hi hne) hxj hxi
      _ = _ := ite_eq_left hxi
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun i hi => ite_eq_right fun hxi => hx (mem_biUnion.mpr ⟨i, hi, hxi⟩)

/-- The genuine two-factor coefficient splits exactly over disjoint factor
partitions. The long pieces remain half-open intervals for the row estimates. -/
theorem b22VaughanLongBlockWeight_eq_sum_of_partitions {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (U : ι → Finset ℕ) (lo hi : κ → ℕ)
    (A : Finset ℕ) (vLo vHi : ℕ) (γ β : ℕ → ℝ) (p : ℕ)
    (hU : (↑I : Set ι).PairwiseDisjoint U)
    (hV : (↑J : Set κ).PairwiseDisjoint (fun j => Ico (lo j) (hi j)))
    (hCoverU : I.biUnion U = A)
    (hCoverV : J.biUnion (fun j => Ico (lo j) (hi j)) = Ico vLo vHi) :
    b22VaughanLongBlockWeight A vLo vHi γ β p =
      ∑ i ∈ I, ∑ j ∈ J, b22VaughanLongBlockWeight (U i) (lo j) (hi j) γ β p := by
  classical
  unfold b22VaughanLongBlockWeight
  symm
  calc
    _ = ∑ u ∈ p.divisors, ∑ i ∈ I, ∑ j ∈ J,
        if u ∈ U i ∧ p / u ∈ Ico (lo j) (hi j) then γ u * β (p / u) else 0 := by
      simp_rw [sum_comm (s := J) (t := p.divisors)]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun u _ => ?_
      have hInner (i : ι) :
          (∑ j ∈ J, if u ∈ U i ∧ p / u ∈ Ico (lo j) (hi j) then γ u * β (p / u) else 0) =
            if u ∈ U i ∧ p / u ∈ Ico vLo vHi then γ u * β (p / u) else 0 := by
        by_cases hu : u ∈ U i
        · simpa only [hu, true_and, hCoverV] using
            sum_partition_indicator J (fun j => Ico (lo j) (hi j)) hV (p / u) (γ u * β (p / u))
        · simp only [hu, false_and, ite_false, sum_const_zero]
      simp_rw [hInner]
      by_cases hv : p / u ∈ Ico vLo vHi
      · simpa only [hv, and_true, hCoverU] using sum_partition_indicator I U hU u (γ u * β (p / u))
      · simp only [hv, and_false, ite_false, sum_const_zero]

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanDyadicFactorCells

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The selected dyadic cells cover the original interval as a disjoint union. -/
theorem dyadicIntervalCells_biUnion_eq_Ico (depth lo hi : ℕ) (hHi : hi ≤ 2 ^ depth) :
    (dyadicIntervalCells depth lo hi).biUnion dyadicCell = Ico lo hi := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
    exact dyadicInterval_cell_subset hHi hc hxc
  · intro hx
    by_contra hNo
    have h0 : (∑ c ∈ dyadicIntervalCells depth lo hi, if x ∈ dyadicCell c then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun c hc => ite_eq_right fun hxc => hNo (mem_biUnion.mpr ⟨c, hc, hxc⟩)
    have h1 := dyadicInterval_sum_indicator depth lo hi x hHi (1 : ℕ)
    rw [h0, ite_eq_left (mem_Ico.mp hx)] at h1
    omega

/-- A cell selected inside a positive integer interval has comparable
lower and upper endpoints, independently of its dyadic depth. -/
theorem dyadicInterval_cell_positive_endpoints {depth lo hi : ℕ} (hlo : 0 < lo)
    (hHi : hi ≤ 2 ^ depth) {c : DyadicCell} (hc : c ∈ dyadicIntervalCells depth lo hi) :
    lo ≤ c.2 * 2 ^ c.1 ∧ (c.2 + 1) * 2 ^ c.1 ≤ hi ∧
      (c.2 + 1) * 2 ^ c.1 ≤ 2 * (c.2 * 2 ^ c.1) := by
  let B : ℕ := 2 ^ c.1
  have hB : 0 < B := pow_pos (by decide) _
  have hLoMem : c.2 * B ∈ dyadicCell c :=
    mem_Ico.mpr ⟨le_rfl, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hB⟩
  have hLower := (mem_Ico.mp (dyadicInterval_cell_subset hHi hc hLoMem)).1
  have hLastMem : (c.2 + 1) * B - 1 ∈ dyadicCell c := by
    change (c.2 + 1) * B - 1 ∈ Ico (c.2 * B) ((c.2 + 1) * B)
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hUpper : (c.2 + 1) * B ≤ hi := by
    have h := (mem_Ico.mp (dyadicInterval_cell_subset hHi hc hLastMem)).2
    have hPos := Nat.mul_pos (Nat.succ_pos c.2) hB
    omega
  have hIndex : 1 ≤ c.2 := by
    by_contra! hzero
    have hz : c.2 = 0 := by omega
    rw [hz, Nat.zero_mul] at hLower
    omega
  refine ⟨hLower, hUpper, ?_⟩
  have hWidth : B ≤ c.2 * B := by simpa using Nat.mul_le_mul_right B hIndex
  change (c.2 + 1) * B ≤ 2 * (c.2 * B)
  rw [Nat.add_mul, Nat.one_mul, two_mul]
  exact Nat.add_le_add_left hWidth _

/-- Exact auxiliary factor boxes obtained from the same dyadic interval
decomposition used for the original mobile cutoff cells. -/
theorem b22VaughanLongBlockWeight_eq_dyadic_factor_sum
    (uDepth vDepth uLo uHi vLo vHi : ℕ) (γ β : ℕ → ℝ) (p : ℕ)
    (hu : uHi ≤ 2 ^ uDepth) (hv : vHi ≤ 2 ^ vDepth) :
    b22VaughanLongBlockWeight (Ico uLo uHi) vLo vHi γ β p =
      ∑ c ∈ dyadicIntervalCells uDepth uLo uHi, ∑ d ∈ dyadicIntervalCells vDepth vLo vHi,
        b22VaughanLongBlockWeight (dyadicCell c) (d.2 * 2 ^ d.1) ((d.2 + 1) * 2 ^ d.1) γ β p := by
  exact b22VaughanLongBlockWeight_eq_sum_of_partitions
    (dyadicIntervalCells uDepth uLo uHi) (dyadicIntervalCells vDepth vLo vHi) dyadicCell
    (fun d => d.2 * 2 ^ d.1) (fun d => (d.2 + 1) * 2 ^ d.1)
    (Ico uLo uHi) vLo vHi γ β p
    (fun c hc d hd hne => dyadicInterval_cells_disjoint hu hc hd hne)
    (fun c hc d hd hne => dyadicInterval_cells_disjoint hv hc hd hne)
    (dyadicIntervalCells_biUnion_eq_Ico uDepth uLo uHi hu)
    (dyadicIntervalCells_biUnion_eq_Ico vDepth vLo vHi hv)

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanBoxAssembly

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The square-sum energy on the original fixed B22 boxes for a long weight. -/
def b22RestrictedAtomBoxEnergy (cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (w : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ S ∈ IA, ∑ D ∈ ID, ∑ C ∈ IPM,
    ‖atomFourierSeries ((b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun t => t.short ∈ A))
      (fun t => (t.weight w : ℂ) * z t.short) α‖ ^ 2

/-- An exact decomposition of the long coefficient incurs only the
number of pieces in the bound on the box energy. -/
theorem b22RestrictedAtomBoxEnergy_le_finite_sum {ι : Type*} (F : Finset ι)
    (cap : ℕ) (A : Finset ℕ) (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (w : ℕ → ℝ) (c : ι → ℕ → ℝ) (α : ℝ)
    (hEq : ∀ p ≤ cap, w p = ∑ i ∈ F, c i p) :
    b22RestrictedAtomBoxEnergy cap A IA ID IPM z w α ≤
      (F.card : ℝ) * ∑ i ∈ F, b22RestrictedAtomBoxEnergy cap A IA ID IPM z (c i) α := by
  let S (s d : DyadicCell) (b : DyadicCell × DyadicCell) :=
    (b22BoxAtoms cap ![s, b.1, d, b.2]).filter (fun t => t.short ∈ A)
  let P (s d : DyadicCell) (b : DyadicCell × DyadicCell) (u : ℕ → ℝ) :=
    atomFourierSeries (S s d b) (fun t => (t.weight u : ℂ) * z t.short) α
  have hLin (s d : DyadicCell) (b : DyadicCell × DyadicCell) :
      P s d b w = ∑ i ∈ F, P s d b (c i) := by
    unfold P atomFourierSeries
    calc
      _ = ∑ t ∈ S s d b, ∑ i ∈ F, ((t.weight (c i) : ℂ) * z t.short) * mode t.physical α := by
        refine sum_congr rfl fun t ht => ?_
        have ha : t ∈ b22AmbientAtoms cap := (mem_filter.mp (mem_filter.mp ht).1).1
        have hm : t.physical ≤ cap := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1)
        have hp : t.long ≤ cap := (Nat.div_le_self _ _).trans hm
        simp only [Atom.weight, hEq _ hp, mul_sum, Complex.ofReal_sum, sum_mul]
      _ = _ := sum_comm
  change (∑ s ∈ IA, ∑ d ∈ ID, ∑ b ∈ IPM, ‖P s d b w‖ ^ 2) ≤
    (F.card : ℝ) * ∑ i ∈ F, ∑ s ∈ IA, ∑ d ∈ ID, ∑ b ∈ IPM, ‖P s d b (c i)‖ ^ 2
  calc
    _ ≤ ∑ s ∈ IA, ∑ d ∈ ID, ∑ b ∈ IPM, (F.card : ℝ) * ∑ i ∈ F, ‖P s d b (c i)‖ ^ 2 := by
      refine sum_le_sum fun s _ => sum_le_sum fun d _ => sum_le_sum fun b _ => ?_
      rw [hLin]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ)) (fun i => ‖P s d b (c i)‖)
    _ = _ := by
      simp only [mul_sum]
      simp_rw [sum_comm (s := IPM) (t := F), sum_comm (s := ID) (t := F)]
      rw [sum_comm (s := IA) (t := F)]

theorem b22RestrictedAtomBoxEnergy_neg (cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (w : ℕ → ℝ) (α : ℝ) :
    b22RestrictedAtomBoxEnergy cap A IA ID IPM z (fun p => -w p) α =
      b22RestrictedAtomBoxEnergy cap A IA ID IPM z w α := by
  unfold b22RestrictedAtomBoxEnergy
  refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => sum_congr rfl fun b _ => ?_
  let S := (b22BoxAtoms cap ![s, b.1, d, b.2]).filter (fun t => t.short ∈ A)
  have hNeg : atomFourierSeries S (fun t => (t.weight (fun p => -w p) : ℂ) * z t.short) α =
      -atomFourierSeries S (fun t => (t.weight w : ℂ) * z t.short) α := by
    unfold atomFourierSeries
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by
      have h : t.weight (fun p => -w p) = -t.weight w := by simp only [Atom.weight, mul_neg]
      dsimp only
      rw [h, Complex.ofReal_neg, neg_mul, neg_mul]
  change ‖atomFourierSeries S _ α‖ ^ 2 = ‖atomFourierSeries S _ α‖ ^ 2
  rw [hNeg, norm_neg]

/-- The energy after restoring all four Vaughan terms on the original atoms. -/
theorem b22RestrictedAtomBoxEnergy_lambda_le_vaughan (V cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (α : ℝ) :
    b22RestrictedAtomBoxEnergy cap A IA ID IPM z lambda α ≤
      4 * (b22RestrictedAtomBoxEnergy cap A IA ID IPM z
          ((truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log : ArithmeticFunction ℝ) : ℕ → ℝ) α +
        b22RestrictedAtomBoxEnergy cap A IA ID IPM z
          ((b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) : ℕ → ℝ) α +
        b22RestrictedAtomBoxEnergy cap A IA ID IPM z (truncate ArithmeticFunction.vonMangoldt V) α +
        b22RestrictedAtomBoxEnergy cap A IA ID IPM z (vaughanRest V) α) := by
  let c : Fin 4 → ℕ → ℝ :=
    ![((truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log : ArithmeticFunction ℝ) : ℕ → ℝ),
      (fun p => -(b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ)) p),
      truncate ArithmeticFunction.vonMangoldt V, vaughanRest V]
  have hEq (p : ℕ) : lambda p = ∑ i : Fin 4, c i p := by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f p) (secondary_vaughan V)
    change (truncate (μ : ArithmeticFunction ℝ) V * ArithmeticFunction.log) p -
      (b22VaughanMainShortPair V * (ζ : ArithmeticFunction ℝ)) p +
      truncate ArithmeticFunction.vonMangoldt V p + vaughanRest V p = lambda p at h
    rw [← h]
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    ring
  refine (b22RestrictedAtomBoxEnergy_le_finite_sum univ cap A IA ID IPM z lambda c α (fun p _ => hEq p)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, c, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, b22RestrictedAtomBoxEnergy_neg]
  ring

/-- Sum the analytic bounds over an exact pair of auxiliary factor partitions. -/
theorem b22VaughanAtomBlockEnergy_le_sum_of_partitions {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (U : ι → Finset ℕ) (lo hi : κ → ℕ)
    (Uall : Finset ℕ) (vLo vHi cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ)
    (hU : (↑I : Set ι).PairwiseDisjoint U)
    (hV : (↑J : Set κ).PairwiseDisjoint (fun j => Ico (lo j) (hi j)))
    (hCoverU : I.biUnion U = Uall)
    (hCoverV : J.biUnion (fun j => Ico (lo j) (hi j)) = Ico vLo vHi) :
    b22VaughanAtomBlockEnergy cap A Uall IA ID IPM vLo vHi z γ β α ≤
      ((I.card : ℝ) * (J.card : ℝ)) *
        ∑ i ∈ I, ∑ j ∈ J, b22VaughanAtomBlockEnergy cap A (U i) IA ID IPM (lo j) (hi j) z γ β α := by
  have hEq (p : ℕ) :
      b22VaughanLongBlockWeight Uall vLo vHi γ β p =
        ∑ ij ∈ I ×ˢ J, b22VaughanLongBlockWeight (U ij.1) (lo ij.2) (hi ij.2) γ β p := by
    rw [sum_product]
    exact b22VaughanLongBlockWeight_eq_sum_of_partitions I J U lo hi Uall vLo vHi γ β p hU hV hCoverU hCoverV
  simpa only [b22RestrictedAtomBoxEnergy, b22VaughanAtomBlockEnergy, card_product, Nat.cast_mul, sum_product] using
    b22RestrictedAtomBoxEnergy_le_finite_sum (I ×ˢ J) cap A IA ID IPM z
      (b22VaughanLongBlockWeight Uall vLo vHi γ β)
      (fun ij => b22VaughanLongBlockWeight (U ij.1) (lo ij.2) (hi ij.2) γ β) α (fun p _ => hEq p)

/-- A bound uniform over the selected dyadic factor cells sums to the
full coefficient window at the square of the number of factor blocks. -/
theorem b22VaughanAtomBlockEnergy_le_dyadic_factor_budget
    (uDepth vDepth uLo uHi vLo vHi cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α B : ℝ)
    (hu : uHi ≤ 2 ^ uDepth) (hv : vHi ≤ 2 ^ vDepth) (hB : 0 ≤ B)
    (hBlock : ∀ c ∈ dyadicIntervalCells uDepth uLo uHi, ∀ d ∈ dyadicIntervalCells vDepth vLo vHi,
      b22VaughanAtomBlockEnergy cap A (dyadicCell c) IA ID IPM
        (d.2 * 2 ^ d.1) ((d.2 + 1) * 2 ^ d.1) z γ β α ≤ B) :
    b22VaughanAtomBlockEnergy cap A (Ico uLo uHi) IA ID IPM vLo vHi z γ β α ≤
      ((↑(2 * (uDepth + 1)) : ℝ) * (↑(2 * (vDepth + 1)) : ℝ)) ^ 2 * B := by
  let I := dyadicIntervalCells uDepth uLo uHi
  let J := dyadicIntervalCells vDepth vLo vHi
  let R := (I.card : ℝ) * (J.card : ℝ)
  have hR : 0 ≤ R := by unfold R; positivity
  have hCardI : (I.card : ℝ) ≤ (↑(2 * (uDepth + 1)) : ℝ) := by
    exact_mod_cast dyadicIntervalCells_card_le uDepth uLo uHi
  have hCardJ : (J.card : ℝ) ≤ (↑(2 * (vDepth + 1)) : ℝ) := by
    exact_mod_cast dyadicIntervalCells_card_le vDepth vLo vHi
  calc
    _ ≤ R * ∑ c ∈ I, ∑ d ∈ J, b22VaughanAtomBlockEnergy cap A (dyadicCell c) IA ID IPM
        (d.2 * 2 ^ d.1) ((d.2 + 1) * 2 ^ d.1) z γ β α :=
      b22VaughanAtomBlockEnergy_le_sum_of_partitions I J dyadicCell
        (fun d => d.2 * 2 ^ d.1) (fun d => (d.2 + 1) * 2 ^ d.1) (Ico uLo uHi)
        vLo vHi cap A IA ID IPM z γ β α (fun c hc d hd hne => dyadicInterval_cells_disjoint hu hc hd hne)
        (fun c hc d hd hne => dyadicInterval_cells_disjoint hv hc hd hne)
        (dyadicIntervalCells_biUnion_eq_Ico uDepth uLo uHi hu)
        (dyadicIntervalCells_biUnion_eq_Ico vDepth vLo vHi hv)
    _ ≤ R * ∑ _ ∈ I, ∑ _ ∈ J, B := mul_le_mul_of_nonneg_left
      (sum_le_sum fun c hc => sum_le_sum fun d hd => hBlock c hc d hd) hR
    _ = R ^ 2 * B := by simp only [R, sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR
      (mul_le_mul hCardI hCardJ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) 2) hB

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanProductCap

open Finset

namespace B22PrimeDenseNonzeroProof

private theorem b22Vaughan_factor_product_le_cap {aLo uLo u p cap : ℕ}
    (hu : uLo ≤ u) (hDiv : u ∣ p) (hp : aLo * p ≤ cap) :
    (aLo * uLo) * (p / u) ≤ cap := calc
  _ ≤ (aLo * u) * (p / u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
  _ = aLo * p := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hDiv]
  _ ≤ _ := hp

/-- Trimming the right factor at the physical cap preserves the block
coefficient evaluated at any cofactor of a real atom. -/
theorem b22VaughanLongBlockWeight_eq_of_trim_right (U : Finset ℕ) (aLo uLo cap vLo vHi p : ℕ)
    (γ β : ℕ → ℝ) (haU : 0 < aLo * uLo) (hU : ∀ u ∈ U, uLo ≤ u)
    (hp : aLo * p ≤ cap) :
    b22VaughanLongBlockWeight U vLo vHi γ β p =
      b22VaughanLongBlockWeight U vLo (min vHi (cap / (aLo * uLo) + 1)) γ β p := by
  unfold b22VaughanLongBlockWeight
  refine sum_congr rfl fun u hu => ?_
  have hSupport : (u ∈ U ∧ p / u ∈ Ico vLo vHi) ↔
      (u ∈ U ∧ p / u ∈ Ico vLo (min vHi (cap / (aLo * uLo) + 1))) := by
    constructor
    · rintro ⟨huU, huv⟩
      have hv : p / u ≤ cap / (aLo * uLo) := (Nat.le_div_iff_mul_le haU).2 (by
        simpa only [Nat.mul_comm] using b22Vaughan_factor_product_le_cap (hU u huU) (Nat.mem_divisors.mp hu).1 hp)
      exact ⟨huU, mem_Ico.mpr ⟨(mem_Ico.mp huv).1, lt_min (mem_Ico.mp huv).2 (Nat.lt_succ_of_le hv)⟩⟩
    · rintro ⟨huU, huv⟩
      exact ⟨huU, mem_Ico.mpr ⟨(mem_Ico.mp huv).1, (mem_Ico.mp huv).2.trans_le (min_le_left _ _)⟩⟩
  simp only [hSupport]

/-- If the lower endpoints already exceed the physical cap, there is no
coefficient from that factor block on the original atoms. -/
theorem b22VaughanLongBlockWeight_eq_zero_of_product_cap (U : Finset ℕ) (aLo uLo cap vLo vHi p : ℕ)
    (γ β : ℕ → ℝ) (hU : ∀ u ∈ U, uLo ≤ u) (hp : aLo * p ≤ cap) (hEmpty : cap < aLo * uLo * vLo) :
    b22VaughanLongBlockWeight U vLo vHi γ β p = 0 := by
  unfold b22VaughanLongBlockWeight
  refine sum_eq_zero fun u hu => ite_eq_right fun h => ?_
  have hBound := b22Vaughan_factor_product_le_cap (hU u h.1) (Nat.mem_divisors.mp hu).1 hp
  exact (not_le_of_gt hEmpty) ((Nat.mul_le_mul_left _ (mem_Ico.mp h.2).1).trans hBound)

/-- Long-weight equalities on the physical support transfer to the
fixed atom boxes before any Fourier estimate. -/
theorem b22RestrictedAtomBoxEnergy_congr_longWeight (cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (γ β : ℕ → ℝ) (α : ℝ) (h : ∀ a ∈ A, ∀ p, a * p ≤ cap → γ p = β p) :
    b22RestrictedAtomBoxEnergy cap A IA ID IPM z γ α = b22RestrictedAtomBoxEnergy cap A IA ID IPM z β α := by
  unfold b22RestrictedAtomBoxEnergy
  refine sum_congr rfl fun S _ => sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
  apply congrArg (fun w : ℂ => ‖w‖ ^ 2)
  unfold atomFourierSeries
  refine sum_congr rfl fun r hr => ?_
  have hA := (mem_filter.mp hr).2
  have hAmb : r ∈ b22AmbientAtoms cap := (mem_filter.mp (mem_filter.mp hr).1).1
  have hCap : r.physical ≤ cap := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hAmb).1)
  have hDiv : r.short ∣ r.physical := (Nat.mem_divisors.mp (mem_sigma.mp (mem_sigma.mp hAmb).2).1).1
  have hProd : r.short * r.long = r.physical := Nat.mul_div_cancel' hDiv
  simp only [Atom.weight, h _ hA _ (hProd.trans_le hCap)]

theorem b22VaughanAtomBlockEnergy_eq_of_trim_right
    (cap aLo uLo vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ)
    (haU : 0 < aLo * uLo) (hA : ∀ a ∈ A, aLo ≤ a) (hU : ∀ u ∈ U, uLo ≤ u) :
    b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α =
      b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo (min vHi (cap / (aLo * uLo) + 1)) z γ β α :=
  b22RestrictedAtomBoxEnergy_congr_longWeight cap A IA ID IPM z _ _ α
    (fun a ha p hp =>
      b22VaughanLongBlockWeight_eq_of_trim_right U aLo uLo cap vLo vHi p γ β haU hU
        ((Nat.mul_le_mul_right p (hA a ha)).trans hp))

theorem b22VaughanAtomBlockEnergy_eq_zero_of_product_cap
    (cap aLo uLo vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ)
    (hA : ∀ a ∈ A, aLo ≤ a) (hU : ∀ u ∈ U, uLo ≤ u) (hEmpty : cap < aLo * uLo * vLo) :
    b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α = 0 := by
  have hEq := b22RestrictedAtomBoxEnergy_congr_longWeight cap A IA ID IPM z
    (b22VaughanLongBlockWeight U vLo vHi γ β) (fun _ => 0) α
    (fun a ha p hp => b22VaughanLongBlockWeight_eq_zero_of_product_cap U aLo uLo cap vLo vHi p γ β hU
      ((Nat.mul_le_mul_right p (hA a ha)).trans hp) hEmpty)
  exact hEq.trans (by simp [b22RestrictedAtomBoxEnergy, atomFourierSeries, Atom.weight])

theorem b22VaughanAtomBlockEnergy_swap
    (cap uLo uHi vLo vHi : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α : ℝ) :
    b22VaughanAtomBlockEnergy cap A (Ico uLo uHi) IA ID IPM vLo vHi z γ β α =
      b22VaughanAtomBlockEnergy cap A (Ico vLo vHi) IA ID IPM uLo uHi z β γ α :=
  b22RestrictedAtomBoxEnergy_congr_longWeight cap A IA ID IPM z _ _ α
    (fun _ _ p _ => b22VaughanLongBlockWeight_swap uLo uHi vLo vHi γ β p)

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOneFinite

open Finset

namespace B22PrimeDenseNonzeroProof

/-- The triangle bound for a finite family of square sums, with a separate
bound on the squared norm of each row. -/
theorem sum_norm_sq_sum_le_of_row_bounds {ι κ : Type*} (I : Finset ι) (R : Finset κ)
    (f : κ → ι → ℂ) (B : κ → ℝ) (hB : ∀ r ∈ R, 0 ≤ B r)
    (hNorm : ∀ r ∈ R, (∑ i ∈ I, ‖f r i‖ ^ 2) ≤ (B r) ^ 2) :
    (∑ i ∈ I, ‖∑ r ∈ R, f r i‖ ^ 2) ≤ (∑ r ∈ R, B r) ^ 2 := by
  have hCross (r : κ) (hr : r ∈ R) (t : κ) (ht : t ∈ R) :
      (∑ i ∈ I, ‖f r i‖ * ‖f t i‖) ≤ B r * B t := by
    apply (sq_le_sq₀ (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (hB r hr) (hB t ht))).mp
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq I (fun i => ‖f r i‖) (fun i => ‖f t i‖)).trans
      (mul_le_mul (hNorm r hr) (hNorm t ht) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i ∈ I, (∑ r ∈ R, ‖f r i‖) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = ∑ r ∈ R, ∑ t ∈ R, ∑ i ∈ I, ‖f r i‖ * ‖f t i‖ := by
      simp only [pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_comm
    _ ≤ ∑ r ∈ R, ∑ t ∈ R, B r * B t := sum_le_sum fun r hr => sum_le_sum fun t ht => hCross r hr t ht
    _ = _ := by rw [pow_two, sum_mul_sum]

theorem natDivisorCount_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < natDivisorCount n :=
  card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩

theorem natDivisorCount_le_of_dvd_ne_zero {n m : ℕ} (hm : m ≠ 0) (hnm : n ∣ m) :
    natDivisorCount n ≤ natDivisorCount m :=
  card_le_card fun _ hd => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hnm, hm⟩

/-- Removing the divisor normalization counts the full multiplicity of
each representation of a product. -/
theorem sum_productRows_le_divisorCount {A U W : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hW : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ W)
    (f : ℕ → ℝ) (hf : ∀ x ∈ W, 0 ≤ f x) :
    (∑ a ∈ A, ∑ u ∈ U, f (a * u)) ≤ ∑ x ∈ W, (natDivisorCount x : ℝ) * f x := by
  calc
    _ = ∑ a ∈ A, ∑ u ∈ U, ((natDivisorCount (a * u) : ℝ) * f (a * u)) /
        (natDivisorCount (a * u) : ℝ) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun u hu => ?_
      have hτ : (natDivisorCount (a * u) : ℝ) ≠ 0 := by
        exact_mod_cast (natDivisorCount_pos_of_ne_zero (Nat.mul_pos (hA a ha) (hU u hu)).ne').ne'
      exact (mul_div_cancel_left₀ (f (a * u)) hτ).symm
    _ ≤ _ := sum_productRows_div_count_le hA hU hW (fun x => (natDivisorCount x : ℝ) * f x)
      (fun x hx => mul_nonneg (Nat.cast_nonneg _) (hf x hx))

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22ArcWeightedInterval

open Finset

namespace B22PrimeDenseNonzeroProof

theorem cappedPhaseInverse_nonneg {A : ℝ} (hA : 0 ≤ A) (θ : ℝ) :
    0 ≤ cappedPhaseInverse A θ := by
  unfold cappedPhaseInverse
  dsimp only
  split
  · exact hA
  · exact le_min hA (inv_nonneg.mpr (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)))

theorem cappedPhaseInverse_le_length (A θ : ℝ) :
    cappedPhaseInverse A θ ≤ A := by
  unfold cappedPhaseInverse
  dsimp only
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem cappedPhaseInverse_mono_length (θ : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    cappedPhaseInverse A θ ≤ cappedPhaseInverse B θ := by
  unfold cappedPhaseInverse
  dsimp only
  split
  · exact hAB
  · exact min_le_min_right _ hAB

/-- Discrete Abel summation retains the capped phase-inverse bound
for a nonnegative, increasing coefficient on the interval. -/
theorem norm_weighted_phase_Ico_sum_le (lo hi : ℕ) (θ L : ℝ) (w : ℕ → ℝ)
    (hL : 0 ≤ L) (hMono : MonotoneOn w (Set.Ico lo hi))
    (hW : ∀ v ∈ Ico lo hi, 0 ≤ w v ∧ w v ≤ L) :
    ‖∑ v ∈ Ico lo hi, (w v : ℂ) * phase ((v : ℝ) * θ)‖ ≤
      2 * L * cappedPhaseInverse (↑(hi - lo) : ℝ) θ := by
  let C := cappedPhaseInverse (↑(hi - lo) : ℝ) θ
  have hC : 0 ≤ C := cappedPhaseInverse_nonneg (Nat.cast_nonneg _) θ
  by_cases hne : lo < hi
  · let G (j : ℕ) := ∑ v ∈ Ico lo j, phase ((v : ℝ) * θ)
    let f (v : ℕ) := if lo ≤ v then phase ((v : ℝ) * θ) else 0
    have hEq (j : ℕ) : (∑ v ∈ range j, f v) = G j := by
      unfold f G
      rw [← sum_filter]
      exact sum_congr (by ext v; simp only [mem_filter, mem_range, mem_Ico, and_comm]) fun _ _ => rfl
    have hZero : G lo = 0 := by simp only [G, Ico_self, sum_empty]
    have hPrefix (j : ℕ) (hj : lo ≤ j) (hj' : j ≤ hi) : ‖G j‖ ≤ C :=
      (norm_phase_Ico_sum_le_cappedInverse lo j hj θ).trans
        (cappedPhaseInverse_mono_length θ (by exact_mod_cast Nat.sub_le_sub_right hj' lo))
    have hEnd : lo ≤ hi - 1 := by omega
    have hEndMem : hi - 1 ∈ Ico lo hi := mem_Ico.mpr ⟨hEnd, by omega⟩
    have hLoMem : lo ∈ Ico lo hi := mem_Ico.mpr ⟨le_rfl, hne⟩
    have hDiff (v : ℕ) (hv : v ∈ Ico lo (hi - 1)) : 0 ≤ w (v + 1) - w v := by
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hv
      exact sub_nonneg.mpr (hMono ⟨hlo, by omega⟩ ⟨by omega, by omega⟩ (Nat.le_succ _))
    have hParts := sum_Ico_by_parts (fun v => (w v : ℂ)) f hne
    simp only [smul_eq_mul, hEq, hZero, mul_zero, sub_zero] at hParts
    have hTail :
        ‖∑ v ∈ Ico lo (hi - 1), ((w (v + 1) : ℂ) - (w v : ℂ)) * G (v + 1)‖ ≤
          (w (hi - 1) - w lo) * C := by
      calc
        _ ≤ ∑ v ∈ Ico lo (hi - 1), ‖((w (v + 1) : ℂ) - (w v : ℂ)) * G (v + 1)‖ :=
          norm_sum_le _ _
        _ = ∑ v ∈ Ico lo (hi - 1), (w (v + 1) - w v) * ‖G (v + 1)‖ := by
          refine sum_congr rfl fun v hv => ?_
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hDiff v hv)]
        _ ≤ ∑ v ∈ Ico lo (hi - 1), (w (v + 1) - w v) * C := by
          refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hDiff v hv)
          obtain ⟨hl, hh⟩ := mem_Ico.mp hv
          exact hPrefix (v + 1) (by omega) (by omega)
        _ = _ := by rw [← sum_mul, sum_Ico_sub w hEnd]
    have hLead : ‖(w (hi - 1) : ℂ) * G hi‖ ≤ w (hi - 1) * C := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW _ hEndMem).1]
      exact mul_le_mul_of_nonneg_left (hPrefix hi hne.le le_rfl) (hW _ hEndMem).1
    calc
      _ = ‖∑ v ∈ Ico lo hi, (w v : ℂ) * f v‖ := by
        congr 1
        exact sum_congr rfl fun v hv => by simp only [f, ite_eq_left (mem_Ico.mp hv).1]
      _ ≤ ‖(w (hi - 1) : ℂ) * G hi‖ +
          ‖∑ v ∈ Ico lo (hi - 1), ((w (v + 1) : ℂ) - (w v : ℂ)) * G (v + 1)‖ := by
        rw [hParts]
        exact norm_sub_le _ _
      _ ≤ w (hi - 1) * C + (w (hi - 1) - w lo) * C := add_le_add hLead hTail
      _ = (w (hi - 1) + (w (hi - 1) - w lo)) * C := by ring
      _ ≤ 2 * L * C := mul_le_mul_of_nonneg_right
        (by linarith only [(hW _ hEndMem).2, (hW _ hLoMem).1]) hC
  · rw [Ico_eq_empty_of_le (not_lt.mp hne), sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hL) hC

/-- Squared sums over disjoint long intervals cost one long length and
one capped phase inverse, including logarithmic weights. -/
theorem sum_sq_norm_weighted_phase_intervals_le {ι : Type*} (I : Finset ι)
    (lo hi : ι → ℕ) (N : ℕ) (θ L : ℝ) (w : ℕ → ℝ)
    (hL : 0 ≤ L) (hMono : MonotoneOn w (Set.Iio N)) (hW : ∀ v < N, 0 ≤ w v ∧ w v ≤ L)
    (hHi : ∀ i ∈ I, hi i ≤ N)
    (hDis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Ico (lo i) (hi i)) (Ico (lo j) (hi j))) :
    (∑ i ∈ I, ‖∑ v ∈ Ico (lo i) (hi i), (w v : ℂ) * phase ((v : ℝ) * θ)‖ ^ 2) ≤
      4 * L ^ 2 * (N : ℝ) * cappedPhaseInverse (N : ℝ) θ := by
  classical
  let C := cappedPhaseInverse (N : ℝ) θ
  have hC : 0 ≤ C := cappedPhaseInverse_nonneg (Nat.cast_nonneg _) θ
  let J (i : ι) := Ico (lo i) (hi i)
  have hPair : (↑I : Set ι).PairwiseDisjoint J := hDis
  have hSet : I.biUnion J ⊆ range N := by
    intro v hv
    obtain ⟨i, hiI, hvJ⟩ := mem_biUnion.mp hv
    exact mem_range.mpr ((mem_Ico.mp hvJ).2.trans_le (hHi i hiI))
  have hCount : (∑ i ∈ I, (↑(hi i - lo i) : ℝ)) ≤ N := by
    have h := card_le_card hSet
    rw [card_range, card_biUnion hPair] at h
    simp only [J, Nat.card_Ico] at h
    exact_mod_cast h
  calc
    _ ≤ ∑ i ∈ I, (4 * L ^ 2 * C) * (↑(hi i - lo i) : ℝ) := by
      refine sum_le_sum fun i hiI => ?_
      let d := cappedPhaseInverse (↑(hi i - lo i) : ℝ) θ
      have hMono' : MonotoneOn w (Set.Ico (lo i) (hi i)) :=
        hMono.mono fun v hv => hv.2.trans_le (hHi i hiI)
      have hW' (v : ℕ) (hv : v ∈ Ico (lo i) (hi i)) : 0 ≤ w v ∧ w v ≤ L :=
        hW v ((mem_Ico.mp hv).2.trans_le (hHi i hiI))
      have hdC : d ≤ C := cappedPhaseInverse_mono_length θ (by
        exact_mod_cast (Nat.sub_le (hi i) (lo i)).trans (hHi i hiI))
      calc
        _ ≤ (2 * L * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_weighted_phase_Ico_sum_le (lo i) (hi i) θ L w hL hMono' hW') 2
        _ = 4 * L ^ 2 * (d * d) := by ring
        _ ≤ 4 * L ^ 2 * ((↑(hi i - lo i) : ℝ) * C) := mul_le_mul_of_nonneg_left
          (mul_le_mul (cappedPhaseInverse_le_length _ _) hdC
            (cappedPhaseInverse_nonneg (Nat.cast_nonneg _) θ) (Nat.cast_nonneg _)) (by positivity)
        _ = _ := by ring
    _ = (4 * L ^ 2 * C) * ∑ i ∈ I, (↑(hi i - lo i) : ℝ) := by rw [mul_sum]
    _ ≤ (4 * L ^ 2 * C) * N := mul_le_mul_of_nonneg_left hCount (by positivity)
    _ = _ := by ring

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22RationalIntervalHarmonic

open Finset

namespace B22PrimeDenseNonzeroProof

private theorem sum_Ico_le_rationalBlocks_int (q lo hi : ℕ) (f : ℤ → ℝ) (budget : ℝ)
    (hBudget : ∀ C : Finset ℤ, (∀ x ∈ C, ∀ y ∈ C, 2 * |x - y| ≤ (q : ℤ)) →
      (∑ x ∈ C, f x) ≤ budget) :
    (∑ x ∈ Ico lo hi, f (x : ℤ)) ≤ (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * budget := by
  refine sum_Ico_le_rationalBlocks q lo hi _ _ fun C _ hC => ?_
  let e : ℕ ↪ ℤ := ⟨fun x => (x : ℤ), fun _ _ h => Int.ofNat.inj h⟩
  have hSpread : ∀ x ∈ C.map e, ∀ y ∈ C.map e, 2 * |x - y| ≤ (q : ℤ) := by
    intro u hu v hv
    obtain ⟨x, hx, hxeq⟩ := mem_map.mp hu
    obtain ⟨y, hy, hyeq⟩ := mem_map.mp hv
    rw [← hxeq, ← hyeq]
    change 2 * |(x : ℤ) - (y : ℤ)| ≤ (q : ℤ)
    exact hC x hx y hy
  have he (x : ℕ) : e x = (x : ℤ) := rfl
  simpa only [sum_map, he] using hBudget (C.map e) hSpread

/-- The capped reciprocal-phase budget on a whole interval of integer rows. -/
theorem cappedPhaseInverse_sum_Ico_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α A : ℝ} (hA : 0 ≤ A) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (lo hi : ℕ) :
    (∑ x ∈ Ico lo hi, cappedPhaseInverse A (α * (x : ℝ))) ≤
      (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) *
        (2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ)) := by
  simpa only [Int.cast_natCast] using
    sum_Ico_le_rationalBlocks_int q lo hi (fun x => cappedPhaseInverse A (α * (x : ℝ))) _
      (fun C hC => cappedPhaseInverse_sum_le_of_rationalApprox hq hA C hCoprime hApprox hC)

/-- The total count of rows in the two endpoint slots, summed over the interval. -/
theorem arcEndpointSlot_count_Ico_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α : ℝ} (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (lo hi : ℕ) :
    (((Ico lo hi).filter (fun x : ℕ => arcEndpointSlot q α (x : ℤ))).card : ℝ) ≤
      (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * 2 := by
  calc
    _ = ∑ x ∈ Ico lo hi, if arcEndpointSlot q α (x : ℤ) then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine sum_Ico_le_rationalBlocks_int q lo hi (fun x => if arcEndpointSlot q α x then 1 else 0) 2
        (fun C hC => ?_)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast arcEndpointSlot_count_le_of_rationalApprox hq C hCoprime hApprox hC

/-- The reciprocal-phase sum on all non-endpoint rows in a whole interval. -/
theorem cappedPhaseInverse_sum_away_Ico_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α A : ℝ} (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (lo hi : ℕ) :
    (∑ x ∈ (Ico lo hi).filter (fun x : ℕ => ¬arcEndpointSlot q α (x : ℤ)), cappedPhaseInverse A (α * (x : ℝ))) ≤
      (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * (4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ)) := by
  rw [sum_filter]
  simpa only [Int.cast_natCast] using
    sum_Ico_le_rationalBlocks_int q lo hi
      (fun x => if ¬arcEndpointSlot q α x then cappedPhaseInverse A (α * (x : ℝ)) else 0) _
      (fun C hC => by
        rw [← sum_filter]
        exact cappedPhaseInverse_sum_away_le_of_rationalApprox hq C hCoprime hApprox hC)

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOneRowSum

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The remaining row sum in the one-free-factor pointwise estimate. -/
def b22VaughanTypeOneRowSum (lo hi N : ℕ) (α : ℝ) : ℝ :=
  ∑ x ∈ Ico lo hi, (natDivisorCount x : ℝ) ^ 3 * Real.sqrt (cappedPhaseInverse (N : ℝ) (α * x))

/-- The endpoint rows cost the pointwise divisor bound. All other rows
use a sixth divisor moment and the cutoff-free harmonic estimate. -/
theorem b22VaughanTypeOneRowSum_le {q : ℕ} {r : ℤ} {α B : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (lo hi N M : ℕ) (hM : 1 ≤ M) (hX : ∀ x ∈ Ico lo hi, x ≤ M) (hB : 0 ≤ B)
    (hDiv : ∀ x ∈ Ico lo hi, arcEndpointSlot q α (x : ℤ) → (natDivisorCount x : ℝ) ^ 3 ≤ B) :
    b22VaughanTypeOneRowSum lo hi N α ≤
      (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * (2 * B * Real.sqrt (N : ℝ)) +
        Real.sqrt (((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 63) *
          ((↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) * (4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ)))) := by
  let S := Ico lo hi
  let p (x : ℕ) := arcEndpointSlot q α (x : ℤ)
  let v (x : ℕ) := cappedPhaseInverse (N : ℝ) (α * (x : ℝ))
  let w (x : ℕ) := (natDivisorCount x : ℝ) ^ 3
  let C : ℝ := ↑((hi - lo) / (q / 2 + 1) + 1 : ℕ)
  let H : ℝ := C * (4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ))
  let E : ℝ := (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 63
  have hv (x : ℕ) : 0 ≤ v x := cappedPhaseInverse_nonneg (Nat.cast_nonneg _) _
  have hw (x : ℕ) : 0 ≤ w x := by dsimp only [w]; positivity
  have hCard : ((S.filter p).card : ℝ) ≤ C * 2 :=
    arcEndpointSlot_count_Ico_le_of_rationalApprox hq hCoprime hApprox lo hi
  have hNear : (∑ x ∈ S.filter p, w x * Real.sqrt (v x)) ≤ C * (2 * B * Real.sqrt (N : ℝ)) := by
    calc
      _ ≤ ∑ _ ∈ S.filter p, B * Real.sqrt (N : ℝ) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx, hxp⟩ := mem_filter.mp hx
        exact mul_le_mul (hDiv x hx hxp)
          (Real.sqrt_le_sqrt (cappedPhaseInverse_le_length _ _)) (Real.sqrt_nonneg _) hB
      _ = ((S.filter p).card : ℝ) * (B * Real.sqrt (N : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C * 2) * (B * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = _ := by ring
  have hAwayV : (∑ x ∈ S.filter (fun x => ¬p x), v x) ≤ H :=
    cappedPhaseInverse_sum_away_Ico_le_of_rationalApprox hq hCoprime hApprox lo hi
  have hH : 0 ≤ H := (sum_nonneg fun x _ => hv x).trans hAwayV
  have hE : 0 ≤ E := by unfold E; positivity
  have hAwayW : (∑ x ∈ S.filter (fun x => ¬p x), (w x) ^ 2) ≤ E := by
    simpa only [w, E, ← pow_mul, show (3 * 2 : ℕ) = 6 by decide, show (2 ^ 6 - 1 : ℕ) = 63 by decide] using
      divisorMoment_on_support_le (S.filter (fun x => ¬p x)) M 6 hM (by decide)
        (fun x hx => hX x (mem_filter.mp hx).1)
  have hAway : (∑ x ∈ S.filter (fun x => ¬p x), w x * Real.sqrt (v x)) ≤ Real.sqrt (E * H) := by
    apply (sq_le_sq₀ (sum_nonneg fun x _ => mul_nonneg (hw x) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg hE hH)]
    refine (sum_mul_sq_le_sq_mul_sq (S.filter (fun x => ¬p x)) w (fun x => Real.sqrt (v x))).trans ?_
    rw [show (∑ x ∈ S.filter (fun x => ¬p x), (Real.sqrt (v x)) ^ 2) =
        ∑ x ∈ S.filter (fun x => ¬p x), v x from sum_congr rfl fun x _ => Real.sq_sqrt (hv x)]
    exact mul_le_mul hAwayW hAwayV (sum_nonneg fun x _ => hv x) hE
  calc
    _ = (∑ x ∈ S.filter p, w x * Real.sqrt (v x)) +
        ∑ x ∈ S.filter (fun x => ¬p x), w x * Real.sqrt (v x) :=
      (sum_filter_add_sum_filter_not S p (fun x => w x * Real.sqrt (v x))).symm
    _ ≤ _ := add_le_add hNear hAway

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOneBoxes

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The authentic atom boxes for a single free, increasing long weight
are bounded by the sum of the row norms. -/
theorem b22VaughanAtomBlockEnergy_le_typeOne
    (cap rowLo rowHi N vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α Lγ Lβ : ℝ)
    (hLγ : 0 ≤ Lγ) (hLβ : 0 ≤ Lβ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hγ : ∀ u ∈ U, ‖γ u‖ ≤ Lγ * (natDivisorCount u : ℝ))
    (hβMono : MonotoneOn β (Set.Iio N)) (hβ : ∀ v < N, 0 ≤ β v ∧ β v ≤ Lβ)
    (hvLo : 0 < vLo) (hHi : vHi ≤ N) (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico rowLo rowHi)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α ≤
      (2 * Lγ * Lβ * Real.sqrt (N : ℝ) * b22VaughanTypeOneRowSum rowLo rowHi N α) ^ 2 := by
  classical
  let Box := DyadicCell × (DyadicCell × (DyadicCell × DyadicCell))
  let T : Finset Box := IA ×ˢ (ID ×ˢ IPM)
  let R := A ×ˢ U
  let V (p : ℕ × ℕ) (C : DyadicCell × DyadicCell) :=
    b22VaughanLongRow vLo vHi cap p.1 p.2 C (fun v => (β v : ℂ)) α
  let P (x : ℕ) := cappedPhaseInverse (N : ℝ) (α * (x : ℝ))
  let K := 2 * Lγ * Lβ * Real.sqrt (N : ℝ)
  let B (p : ℕ × ℕ) :=
    K * ((natDivisorCount p.1 : ℝ) * (natDivisorCount p.2 : ℝ)) * Real.sqrt (P (p.1 * p.2))
  let f (p : ℕ × ℕ) (t : Box) : ℂ :=
    if p.1 ∈ dyadicCell t.1 then
      (z p.1 * b22DivisorCellWeight p.1 t.2.1 * (γ p.2 : ℂ)) * V p t.2.2 else 0
  have hP (x : ℕ) : 0 ≤ P x := cappedPhaseInverse_nonneg (Nat.cast_nonneg _) _
  have hK : 0 ≤ K := by unfold K; positivity
  have hB (p : ℕ × ℕ) : 0 ≤ B p := by unfold B; positivity
  have hAtom : b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α =
      ∑ t ∈ T, ‖∑ p ∈ R, f p t‖ ^ 2 := by
    simp only [b22VaughanAtomBlockEnergy, T, Box, sum_product]
    refine sum_congr rfl fun S _ => sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
    rw [b22AtomFourierSeries_vaughanLongBlock_eq cap A U S D C vLo vHi z γ β α hA hU hvLo]
    apply congrArg (fun a : ℂ => ‖a‖ ^ 2)
    simp only [b22VaughanTwoFactorBox, R, sum_product, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases haS : a ∈ dyadicCell S
    · simp only [f, V, ite_eq_left haS]
    · simp only [f, ite_eq_right haS, sum_const_zero]
  have hLong (a u : ℕ) (ha : a ∈ A) (hu : u ∈ U) :
      (∑ C ∈ IPM, ‖V (a, u) C‖ ^ 2) ≤ 4 * Lβ ^ 2 * (N : ℝ) * P (a * u) := by
    have hLongSum := sum_sq_norm_weighted_phase_intervals_le IPM
      (vaughanBoxRowLo vLo u (a * u)) (vaughanBoxRowHi vHi cap u (a * u)) N
      (α * ((a * u : ℕ) : ℝ)) Lβ β hLβ hβMono hβ
      (fun C _ => (vaughanBoxRowHi_le vHi cap u (a * u) C).trans hHi)
      (fun C hc D hd hne =>
        vaughanBoxRows_disjoint (hU u hu) (Nat.mul_pos (hA a ha) (hU u hu)) vLo vHi cap
          (hIPM C hc D hd).1 (hIPM C hc D hd).2 hne)
    simpa only [V, b22VaughanLongRow, P, mul_comm] using hLongSum
  have hRow (p : ℕ × ℕ) (hp : p ∈ R) : (∑ t ∈ T, ‖f p t‖ ^ 2) ≤ (B p) ^ 2 := by
    rcases p with ⟨a, u⟩
    obtain ⟨ha, hu⟩ := mem_product.mp hp
    let F := ∑ D ∈ ID, ∑ C ∈ IPM,
      ‖(z a * b22DivisorCellWeight a D * (γ u : ℂ)) * V (a, u) C‖ ^ 2
    have hF : 0 ≤ F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hzSq : ‖z a‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hz a ha) 2
    have hγSq : ‖z a‖ ^ 2 * ‖γ u‖ ^ 2 ≤ (Lγ * (natDivisorCount u : ℝ)) ^ 2 := by
      calc
        _ ≤ 1 * (Lγ * (natDivisorCount u : ℝ)) ^ 2 :=
          mul_le_mul hzSq (pow_le_pow_left₀ (norm_nonneg _) (hγ u hu) 2) (sq_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc
      _ = ∑ S ∈ IA, if a ∈ dyadicCell S then F else 0 := by
        simp only [T, Box, sum_product]
        refine sum_congr rfl fun S _ => ?_
        by_cases haS : a ∈ dyadicCell S
        · simp only [f, F, ite_eq_left haS]
        · simp only [f, ite_eq_right haS, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
      _ ≤ F := sum_dyadicCell_indicator_le IA a hIA hF
      _ = ((‖z a‖ ^ 2 * ‖γ u‖ ^ 2) * ∑ D ∈ ID, ‖b22DivisorCellWeight a D‖ ^ 2) *
          ∑ C ∈ IPM, ‖V (a, u) C‖ ^ 2 := by
        simp only [F, norm_mul, Complex.norm_real, mul_pow, sum_mul, mul_sum]
        rw [sum_comm (s := IPM) (t := ID)]
        exact sum_congr rfl fun D _ => sum_congr rfl fun C _ => by ring
      _ ≤ (((Lγ * (natDivisorCount u : ℝ)) ^ 2) * (natDivisorCount a : ℝ) ^ 2) *
          (4 * Lβ ^ 2 * (N : ℝ) * P (a * u)) := by
        apply mul_le_mul
        · exact mul_le_mul hγSq (sum_sq_norm_b22DivisorCellWeight_le ID a hID)
            (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        · exact hLong a u ha hu
        · exact sum_nonneg fun _ _ => sq_nonneg _
        · positivity
      _ = _ := by
        simp only [B, K, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (hP (a * u))]
        ring
  have hSumB : (∑ p ∈ R, B p) ≤ K * b22VaughanTypeOneRowSum rowLo rowHi N α := by
    let W (x : ℕ) := (natDivisorCount x : ℝ) ^ 2 * Real.sqrt (P x)
    calc
      _ ≤ ∑ a ∈ A, ∑ u ∈ U, K * W (a * u) := by
        simp only [R, sum_product]
        refine sum_le_sum fun a ha => sum_le_sum fun u hu => ?_
        have hne := (Nat.mul_pos (hA a ha) (hU u hu)).ne'
        have hτa : (natDivisorCount a : ℝ) ≤ (natDivisorCount (a * u) : ℝ) := by
          exact_mod_cast natDivisorCount_le_of_dvd_ne_zero hne (show a ∣ a * u from ⟨u, rfl⟩)
        have hτu : (natDivisorCount u : ℝ) ≤ (natDivisorCount (a * u) : ℝ) := by
          exact_mod_cast natDivisorCount_le_of_dvd_ne_zero hne (show u ∣ a * u from ⟨a, Nat.mul_comm _ _⟩)
        have hτ : (natDivisorCount a : ℝ) * (natDivisorCount u : ℝ) ≤
            (natDivisorCount (a * u) : ℝ) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul hτa hτu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc
          _ ≤ K * (natDivisorCount (a * u) : ℝ) ^ 2 * Real.sqrt (P (a * u)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hK) (Real.sqrt_nonneg _)
          _ = _ := by unfold W; rw [mul_assoc]
      _ = K * ∑ a ∈ A, ∑ u ∈ U, W (a * u) := by simp only [mul_sum]
      _ ≤ K * ∑ x ∈ Ico rowLo rowHi, (natDivisorCount x : ℝ) * W x :=
        mul_le_mul_of_nonneg_left (sum_productRows_le_divisorCount hA hU hRows W
          (fun _ _ => by unfold W; positivity)) hK
      _ = _ := by
        unfold b22VaughanTypeOneRowSum
        congr 1
        exact sum_congr rfl fun x _ => by unfold W P; ring
  calc
    _ = ∑ t ∈ T, ‖∑ p ∈ R, f p t‖ ^ 2 := hAtom
    _ ≤ (∑ p ∈ R, B p) ^ 2 := sum_norm_sq_sum_le_of_row_bounds T R f B (fun p _ => hB p) hRow
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun p _ => hB p) hSumB 2

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOneScale

open Finset

namespace B22PrimeDenseNonzeroProof

private theorem b22TypeOne_blockCount_le {q lo hi M : ℕ} (hq : 0 < q) (hWidth : hi - lo ≤ M) :
    (↑((hi - lo) / (q / 2 + 1) + 1) : ℝ) ≤ 2 * (1 + (M : ℝ) / q) := by
  let k := (hi - lo) / (q / 2 + 1)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hk : k * q ≤ 2 * M := calc
    _ ≤ k * (2 * (q / 2 + 1)) := Nat.mul_le_mul_left k (by omega)
    _ = 2 * (k * (q / 2 + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 ((Nat.div_mul_le_self (hi - lo) (q / 2 + 1)).trans hWidth)
  have hkR : (k : ℝ) * q ≤ 2 * (M : ℝ) := by exact_mod_cast hk
  have hDiv := (le_div_iff₀ hqR).mpr hkR
  rw [mul_div_assoc] at hDiv
  change (↑(k + 1) : ℝ) ≤ _
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
/-- The single-free-factor scale calculation, in units where the ambient
size is the 24th power. The endpoint part and the moment part both fit
the five-sixths bound for the box vector norm. -/
theorem b22VaughanTypeOneRowBudget_le {q : ℕ} {r : ℤ} {α s K L : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (lo hi N M : ℕ) (hM : 1 ≤ M) (hX : ∀ x ∈ Ico lo hi, x ≤ M) (hWidth : hi - lo ≤ M)
    (hs : 1 ≤ s) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hLog : 1 + Real.log (M : ℝ) ≤ L) (hHarm : (harmonic (2 * q - 2) : ℝ) ≤ L)
    (hMHigh : (M : ℝ) ≤ K * s ^ 16) (hNHigh : (N : ℝ) ≤ K * s ^ 18)
    (hMass : (N : ℝ) * M ≤ K * s ^ 24)
    (hQlo : s ^ 8 ≤ K * (q : ℝ)) (hQhi : (q : ℝ) ≤ K * s ^ 16)
    (hDiv : ∀ x ∈ Ico lo hi, arcEndpointSlot q α (x : ℤ) → (natDivisorCount x : ℝ) ^ 3 ≤ K * s) :
    Real.sqrt (N : ℝ) * b22VaughanTypeOneRowSum lo hi N α ≤
      (8 * K ^ 3 + 4 * K) * L ^ 32 * s ^ 20 := by
  let C : ℝ := ↑((hi - lo) / (q / 2 + 1) + 1 : ℕ)
  let H : ℝ := C * (4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ))
  let W : ℝ := (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 63
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hCbound : C ≤ 2 * (1 + (M : ℝ) / q) := b22TypeOne_blockCount_le hq hWidth
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hHarm0 : (0 : ℝ) ≤ (harmonic (2 * q - 2) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  have hH0 : 0 ≤ H := by unfold H; positivity
  have hW0 : 0 ≤ W := by unfold W; positivity
  have hLpow : (1 : ℝ) ≤ L ^ 32 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hL 32
  have hKsq : K ≤ K ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hK hK0
  have hRatio : ((N : ℝ) * M) / (q : ℝ) ≤ K ^ 2 * s ^ 16 := by
    apply (div_le_iff₀ hqR).mpr
    calc
      _ ≤ K * s ^ 24 := hMass
      _ = (K * s ^ 16) * s ^ 8 := by ring
      _ ≤ (K * s ^ 16) * (K * q) := mul_le_mul_of_nonneg_left hQlo (by positivity)
      _ = _ := by ring
  have hNandRatio : (N : ℝ) + ((N : ℝ) * M) / q ≤ 2 * (K ^ 2 * s ^ 19) := by
    have hN19 : (N : ℝ) ≤ K ^ 2 * s ^ 19 :=
      hNHigh.trans (mul_le_mul hKsq (pow_le_pow_right₀ hs (by decide : 18 ≤ 19)) (by positivity) (by positivity))
    have hRatio19 : ((N : ℝ) * M) / q ≤ K ^ 2 * s ^ 19 :=
      hRatio.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide : 16 ≤ 19)) (by positivity))
    linarith only [hN19, hRatio19]
  have hNear : Real.sqrt (N : ℝ) * (C * (2 * (K * s) * Real.sqrt (N : ℝ))) ≤
      8 * K ^ 3 * s ^ 20 := by
    calc
      _ = C * (2 * (K * s) * (Real.sqrt (N : ℝ)) ^ 2) := by ring
      _ = C * (2 * (K * s) * (N : ℝ)) := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ (2 * (1 + (M : ℝ) / q)) * (2 * (K * s) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hCbound (by positivity)
      _ = (4 * (K * s)) * ((N : ℝ) + ((N : ℝ) * M) / q) := by simp only [div_eq_mul_inv]; ring
      _ ≤ (4 * (K * s)) * (2 * (K ^ 2 * s ^ 19)) := mul_le_mul_of_nonneg_left hNandRatio (by positivity)
      _ = _ := by ring
  have hH : H ≤ 16 * K * s ^ 16 * L := by
    have hMQ : (q : ℝ) + M ≤ 2 * (K * s ^ 16) := by
      linarith only [hMHigh, hQhi]
    calc
      _ ≤ (2 * (1 + (M : ℝ) / q)) * (4 * (q : ℝ) * L) :=
        mul_le_mul hCbound (mul_le_mul_of_nonneg_left hHarm (by positivity)) (by positivity) (by positivity)
      _ = 8 * ((q : ℝ) + M) * L := by field_simp [hqR.ne']; ring
      _ ≤ 8 * (2 * (K * s ^ 16)) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMQ (by positivity)) hL0
      _ = _ := by ring
  have hAway : Real.sqrt (N : ℝ) * Real.sqrt (W * H) ≤ 4 * K * L ^ 32 * s ^ 20 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (mul_nonneg hW0 hH0)]
    calc
      _ = ((N : ℝ) * M) * ((1 + Real.log (M : ℝ)) ^ 63 * H) := by unfold W; ring
      _ ≤ (K * s ^ 24) * (L ^ 63 * (16 * K * s ^ 16 * L)) :=
        mul_le_mul hMass (mul_le_mul (pow_le_pow_left₀ (by positivity) hLog 63) hH hH0 (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  have hRows := b22VaughanTypeOneRowSum_le hq hCoprime hApprox lo hi N M hM hX (mul_nonneg hK0 hs0) hDiv
  calc
    _ ≤ Real.sqrt (N : ℝ) * (C * (2 * (K * s) * Real.sqrt (N : ℝ)) + Real.sqrt (W * H)) :=
      mul_le_mul_of_nonneg_left hRows (Real.sqrt_nonneg _)
    _ ≤ 8 * K ^ 3 * s ^ 20 + 4 * K * L ^ 32 * s ^ 20 := by
      rw [mul_add]
      exact add_le_add hNear hAway
    _ ≤ (8 * K ^ 3 * s ^ 20) * L ^ 32 + 4 * K * L ^ 32 * s ^ 20 := by
      refine add_le_add ?_ le_rfl
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hLpow
        (show 0 ≤ 8 * K ^ 3 * s ^ 20 by positivity)
    _ = _ := by ring

/-- An unweighted phase cap suffices when the long factor is concentrated
at one integer. -/
theorem b22VaughanTypeOneRowSum_le_length (lo hi N M : ℕ) (α : ℝ)
    (hM : 1 ≤ M) (hX : ∀ x ∈ Ico lo hi, x ≤ M) :
    b22VaughanTypeOneRowSum lo hi N α ≤
      ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 7) * Real.sqrt (N : ℝ) := by
  unfold b22VaughanTypeOneRowSum
  calc
    _ ≤ ∑ x ∈ Ico lo hi, (natDivisorCount x : ℝ) ^ 3 * Real.sqrt (N : ℝ) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.sqrt_le_sqrt (cappedPhaseInverse_le_length _ _)
    _ = (∑ x ∈ Ico lo hi, (natDivisorCount x : ℝ) ^ 3) * Real.sqrt (N : ℝ) := by rw [sum_mul]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      simpa only [show (2 ^ 3 - 1 : ℕ) = 7 by decide] using
        divisorMoment_on_support_le (Ico lo hi) M 3 hM (by decide) hX

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTypeOnePointwise

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

/-- At the one-free-factor scales, the original atom boxes have the
five-thirds pointwise square-sum bound. Here the ambient scale is s^24. -/
theorem b22VaughanAtomBlockEnergy_le_typeOne_fiveThirds {q : ℕ} {r : ℤ} {α s K L : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (cap lo hi N M vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hγ : ∀ u ∈ U, ‖γ u‖ ≤ L * (natDivisorCount u : ℝ))
    (hβMono : MonotoneOn β (Set.Iio N)) (hβ : ∀ v < N, 0 ≤ β v ∧ β v ≤ L)
    (hvLo : 0 < vLo) (hHi : vHi ≤ N) (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico lo hi)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1)
    (hM : 1 ≤ M) (hX : ∀ x ∈ Ico lo hi, x ≤ M) (hWidth : hi - lo ≤ M)
    (hs : 1 ≤ s) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hLog : 1 + Real.log (M : ℝ) ≤ L) (hHarm : (harmonic (2 * q - 2) : ℝ) ≤ L)
    (hMHigh : (M : ℝ) ≤ K * s ^ 16) (hNHigh : (N : ℝ) ≤ K * s ^ 18)
    (hMass : (N : ℝ) * M ≤ K * s ^ 24)
    (hQlo : s ^ 8 ≤ K * (q : ℝ)) (hQhi : (q : ℝ) ≤ K * s ^ 16)
    (hDiv : ∀ x ∈ Ico lo hi, arcEndpointSlot q α (x : ℤ) → (natDivisorCount x : ℝ) ^ 3 ≤ K * s) :
    b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α ≤
      (16 * K ^ 3 + 8 * K) ^ 2 * L ^ 68 * s ^ 40 := by
  have hL0 := zero_le_one.trans hL
  have hRowsBound := b22VaughanTypeOneRowBudget_le hq hCoprime hApprox lo hi N M hM hX hWidth
    hs hK hL hLog hHarm hMHigh hNHigh hMass hQlo hQhi hDiv
  have hRowNonneg : 0 ≤ b22VaughanTypeOneRowSum lo hi N α := by
    unfold b22VaughanTypeOneRowSum
    positivity
  calc
    _ ≤ (2 * L * L * Real.sqrt (N : ℝ) * b22VaughanTypeOneRowSum lo hi N α) ^ 2 :=
      b22VaughanAtomBlockEnergy_le_typeOne cap lo hi N vLo vHi A U IA ID IPM z γ β α L L hL0 hL0
        hz hA hU hγ hβMono hβ hvLo hHi hRows hIA hID hIPM
    _ = (2 * L ^ 2 * (Real.sqrt (N : ℝ) * b22VaughanTypeOneRowSum lo hi N α)) ^ 2 := by ring
    _ ≤ (2 * L ^ 2 * ((8 * K ^ 3 + 4 * K) * L ^ 32 * s ^ 20)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hRowsBound (by positivity)) 2
    _ = _ := by ring

/-- Both genuine one-free-factor terms meet the same fixed-block estimate. -/
theorem b22VaughanMainTypeOneAtomBlockBounds {q : ℕ} {r : ℤ} {α s K L : ℝ}
    (hq : 0 < q) (hCoprime : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (V cap lo hi N M vLo vHi : ℕ) (A U : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hvLo : 0 < vLo) (hHi : vHi ≤ N) (hRows : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ Ico lo hi)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1)
    (hM : 1 ≤ M) (hX : ∀ x ∈ Ico lo hi, x ≤ M) (hWidth : hi - lo ≤ M)
    (hs : 1 ≤ s) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hLog : 1 + Real.log (M : ℝ) ≤ L) (hHarm : (harmonic (2 * q - 2) : ℝ) ≤ L)
    (hLogN : Real.log (N : ℝ) ≤ L) (hLogV : Real.log (V : ℝ) ≤ L)
    (hMHigh : (M : ℝ) ≤ K * s ^ 16) (hNHigh : (N : ℝ) ≤ K * s ^ 18)
    (hMass : (N : ℝ) * M ≤ K * s ^ 24)
    (hQlo : s ^ 8 ≤ K * (q : ℝ)) (hQhi : (q : ℝ) ≤ K * s ^ 16)
    (hDiv : ∀ x ∈ Ico lo hi, arcEndpointSlot q α (x : ℤ) → (natDivisorCount x : ℝ) ^ 3 ≤ K * s) :
    max
      (b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z
        (truncate (μ : ArithmeticFunction ℝ) V) ArithmeticFunction.log α)
      (b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z
        (b22VaughanMainShortPair V) (ζ : ArithmeticFunction ℝ) α) ≤
      (16 * K ^ 3 + 8 * K) ^ 2 * L ^ 68 * s ^ 40 := by
  have hL0 := zero_le_one.trans hL
  have hEstimate (γ β : ℕ → ℝ)
      (hγ : ∀ u ∈ U, ‖γ u‖ ≤ L * (natDivisorCount u : ℝ))
      (hβMono : MonotoneOn β (Set.Iio N)) (hβ : ∀ v < N, 0 ≤ β v ∧ β v ≤ L) :
      b22VaughanAtomBlockEnergy cap A U IA ID IPM vLo vHi z γ β α ≤
        (16 * K ^ 3 + 8 * K) ^ 2 * L ^ 68 * s ^ 40 :=
    b22VaughanAtomBlockEnergy_le_typeOne_fiveThirds hq hCoprime hApprox cap lo hi N M vLo vHi A U IA ID IPM
      z γ β hz hA hU hγ hβMono hβ hvLo hHi hRows hIA hID hIPM hM hX hWidth hs hK hL hLog hHarm
      hMHigh hNHigh hMass hQlo hQhi hDiv
  refine max_le_iff.mpr ⟨?_, ?_⟩
  · refine hEstimate _ _ ?_ (b22VaughanLogFactor_monotone.monotoneOn _) ?_
    · intro u hu
      have hτ : (1 : ℝ) ≤ natDivisorCount u := by exact_mod_cast natDivisorCount_pos_of_ne_zero (hU u hu).ne'
      calc
        _ ≤ 1 := norm_truncate_moebius_le_one _ _
        _ ≤ L := hL
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ hL0
    · intro v hv
      obtain ⟨h0, hNv⟩ := b22VaughanLogFactor_nonneg_le hv.le
      exact ⟨h0, hNv.trans hLogN⟩
  · refine hEstimate _ _ ?_ (b22VaughanZetaFactor_monotone.monotoneOn _) ?_
    · intro u _
      exact (norm_b22VaughanMainShortPair_le V u).trans
        (mul_le_mul_of_nonneg_right hLogV (Nat.cast_nonneg _))
    · intro v _
      obtain ⟨h0, hv⟩ := b22VaughanZetaFactor_nonneg_le v
      exact ⟨h0, hv.trans hL⟩

/-- The cutoff von Mangoldt term has a direct bound on the original atom
boxes, obtained by placing its free coordinate at one. -/
theorem sum_sq_norm_b22VaughanCutoffAtomBoxes_le (cap aMax V : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (α : ℝ) (hAmax : 1 ≤ aMax) (hV : 1 ≤ V)
    (hz : ∀ a ∈ A, ‖z a‖ ≤ 1) (hA : ∀ a ∈ A, 0 < a) (hAS : ∀ a ∈ A, a ≤ aMax)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    (∑ S ∈ IA, ∑ D ∈ ID, ∑ C ∈ IPM,
      ‖atomFourierSeries ((b22BoxAtoms cap ![S, C.1, D, C.2]).filter (fun t => t.short ∈ A))
        (fun t => (t.weight (truncate ArithmeticFunction.vonMangoldt V) : ℂ) * z t.short) α‖ ^ 2) ≤
      (4 * Real.log (V : ℝ) * ((aMax * V : ℕ) : ℝ) *
        (1 + Real.log ((aMax * V : ℕ) : ℝ)) ^ 7) ^ 2 := by
  let M : ℕ := aMax * V
  let U := Icc 1 V
  let E := (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 7
  let L := Real.log (V : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg V
  have hU (u : ℕ) (hu : u ∈ U) : 0 < u := (mem_Icc.mp hu).1
  have hγ (u : ℕ) (hu : u ∈ U) : ‖truncate ArithmeticFunction.vonMangoldt V u‖ ≤ L * (natDivisorCount u : ℝ) := by
    have hτ : (1 : ℝ) ≤ natDivisorCount u := by exact_mod_cast natDivisorCount_pos_of_ne_zero (hU u hu).ne'
    exact (norm_truncate_vonMangoldt_le_log V u).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hτ hL)
  have hRows (a : ℕ) (ha : a ∈ A) (u : ℕ) (hu : u ∈ U) : a * u ∈ Ico 1 (M + 1) :=
    mem_Ico.mpr ⟨Nat.mul_pos (hA a ha) (hU u hu),
      Nat.lt_succ_of_le (Nat.mul_le_mul (hAS a ha) (mem_Icc.mp hu).2)⟩
  have hRowBound : b22VaughanTypeOneRowSum 1 (M + 1) 2 α ≤ E * Real.sqrt 2 :=
    b22VaughanTypeOneRowSum_le_length 1 (M + 1) 2 M α (Nat.mul_pos hAmax hV)
      (fun _ hx => Nat.le_of_lt_succ (mem_Ico.mp hx).2)
  have hRaw := b22VaughanAtomBlockEnergy_le_typeOne cap 1 (M + 1) 2 1 2 A U IA ID IPM z
    (truncate ArithmeticFunction.vonMangoldt V) (ζ : ArithmeticFunction ℝ) α L 1 hL zero_le_one
    hz hA hU hγ (b22VaughanZetaFactor_monotone.monotoneOn _) (fun v _ => b22VaughanZetaFactor_nonneg_le v)
    (by decide) le_rfl hRows hIA hID hIPM
  calc
    _ ≤ (2 * L * 1 * Real.sqrt 2 * b22VaughanTypeOneRowSum 1 (M + 1) 2 α) ^ 2 := by
      simpa only [b22VaughanAtomBlockEnergy, U, Atom.weight, b22VaughanCutoff_eq_unit_block, Nat.cast_ofNat] using hRaw
    _ ≤ (2 * L * 1 * Real.sqrt 2 * (E * Real.sqrt 2)) ^ 2 :=
      pow_le_pow_left₀ (by unfold b22VaughanTypeOneRowSum; positivity)
        (mul_le_mul_of_nonneg_left hRowBound (by positivity)) 2
    _ = (2 * L * E * (Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; unfold E L M; ring

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanActualBlockEnergy

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22VaughanActualTypeOneBudget (X : ℕ) : ℝ :=
  (16 * (64 : ℝ) ^ 3 + 8 * 64) ^ 2 * (b22VaughanLogScale (2 * X)) ^ 68 * (b22VaughanScale X) ^ 40

def b22VaughanActualTypeTwoBudget (X : ℕ) : ℝ :=
  (24 + 24 * Real.pi) * ((2 * (64 : ℝ) ^ 2 + 2 * 64 ^ 3) * ((b22VaughanScale X) ^ 8) ^ 5) *
    (2 * (↑(b22BoxDepth (2 * X) + 1) : ℝ) ^ 2 * (b22VaughanLogScale (2 * X)) ^ 21)

set_option maxHeartbeats 1300000 in
/-- Both actual Type I coefficients on one auxiliary interval, with the
free axis trimmed by the original product cap. -/
theorem b22VaughanActualTypeOneBlock_le {X q : ℕ} {r : ℤ} {α : ℝ}
    (hX : 1 ≤ X) (hq : 0 < q) (hC : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hQlo : (b22VaughanScale X) ^ 8 ≤ (q : ℝ)) (hQhi : (q : ℝ) ≤ (b22VaughanScale X) ^ 16)
    (hDiv : ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X)
    (aLo aHi uLo uHi : ℕ)
    (haLo : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ)) (haHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo) (hU0 : 0 < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (huV : uHi ≤ (b22VaughanUniformCutoff X) ^ 2 + 1)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (hz : ∀ a ∈ Ico aLo aHi, ‖z a‖ ≤ 1)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    max
      (b22VaughanAtomBlockEnergy (2 * X) (Ico aLo aHi) (Ico uLo uHi) IA ID IPM 1 (2 * X + 1) z
        (truncate (μ : ArithmeticFunction ℝ) (b22VaughanUniformCutoff X)) ArithmeticFunction.log α)
      (b22VaughanAtomBlockEnergy (2 * X) (Ico aLo aHi) (Ico uLo uHi) IA ID IPM 1 (2 * X + 1) z
        (b22VaughanMainShortPair (b22VaughanUniformCutoff X)) (ζ : ArithmeticFunction ℝ) α) ≤
      b22VaughanActualTypeOneBudget X := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  let cap := 2 * X
  let L := b22VaughanLogScale cap
  let A := Ico aLo aHi
  let U := Ico uLo uHi
  let lo := aLo * uLo
  let M := aHi * uHi
  let N := b22VaughanTypeOneLongUpper cap aLo uLo
  let γ₁ := truncate (μ : ArithmeticFunction ℝ) V
  let γ₂ := b22VaughanMainShortPair V
  let β₁ := ArithmeticFunction.log
  let β₂ : ArithmeticFunction ℝ := ζ
  change max (b22VaughanAtomBlockEnergy cap A U IA ID IPM 1 (cap + 1) z γ₁ β₁ α)
    (b22VaughanAtomBlockEnergy cap A U IA ID IPM 1 (cap + 1) z γ₂ β₂ α) ≤ _
  have hs := b22VaughanScale_one_le hX
  have ha0 : 0 < aLo := by exact_mod_cast (pow_pos (zero_lt_one.trans_le hs) 6).trans_le haLo
  have hAL (a : ℕ) (h : a ∈ A) : aLo ≤ a := (mem_Ico.mp h).1
  have hUL (u : ℕ) (h : u ∈ U) : uLo ≤ u := (mem_Ico.mp h).1
  by_cases hNonempty : lo ≤ cap
  · obtain ⟨hLo, hM, hMCap, hNCap, hMHigh, hNHigh, hMass⟩ :=
      b22VaughanTypeOne_actual_sizes hX haLo haHi ha ha' hU0 hu hu' huV hNonempty
    have htrim (γ β : ℕ → ℝ) :
        b22VaughanAtomBlockEnergy cap A U IA ID IPM 1 (cap + 1) z γ β α =
          b22VaughanAtomBlockEnergy cap A U IA ID IPM 1 N z γ β α := by
      rw [b22VaughanAtomBlockEnergy_eq_of_trim_right cap aLo uLo 1 (cap + 1) A U IA ID IPM z γ β α
        (Nat.mul_pos ha0 hU0) hAL hUL]
      exact congrArg (fun vHi => b22VaughanAtomBlockEnergy cap A U IA ID IPM 1 vHi z γ β α) (min_eq_right hNCap)
    rw [htrim γ₁ β₁, htrim γ₂ β₂]
    have hRows (a : ℕ) (hA : a ∈ A) (u : ℕ) (hU : u ∈ U) : a * u ∈ Ico lo (M + 1) :=
      mem_Ico.mpr ⟨Nat.mul_le_mul (hAL a hA) (hUL u hU),
        Nat.lt_succ_of_le (Nat.mul_le_mul (mem_Ico.mp hA).2.le (mem_Ico.mp hU).2.le)⟩
    have hXRow (x : ℕ) (hx : x ∈ Ico lo (M + 1)) : x ≤ M := Nat.le_of_lt_succ (mem_Ico.mp hx).2
    have hDiv' (x : ℕ) (hx : x ∈ Ico lo (M + 1)) :
        (natDivisorCount x : ℝ) ^ 3 ≤ 64 * s :=
      hDiv x (hLo.trans (by exact_mod_cast (mem_Ico.mp hx).1)) ((hXRow x hx).trans hMCap)
    have hWidth : M + 1 - lo ≤ M := by have := Nat.mul_pos ha0 hU0; dsimp only [lo]; omega
    have hV1 := (b22VaughanUniformCutoff_scales hX).1
    have hVC : V ≤ cap := calc
      _ ≤ V ^ 2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left V hV1
      _ ≤ X := (b22VaughanUniformCutoff_scales hX).2.2.2
      _ ≤ _ := by unfold cap; omega
    have hqX : (q : ℝ) ≤ X :=
      hQhi.trans ((pow_le_pow_right₀ hs (by decide : 16 ≤ 24)).trans (b22VaughanScale_pow_twentyFour X).le)
    have hqCap : q ≤ cap := (by exact_mod_cast hqX : q ≤ X).trans (by unfold cap; omega)
    have hLogM : 1 + Real.log (M : ℝ) ≤ L := b22VaughanLogScale_bounds cap M (by unfold cap; omega)
    have hLogN : Real.log (N : ℝ) ≤ L := by
      have hNCap' : N ≤ cap + 1 := hNCap
      have h := b22VaughanLogScale_bounds cap N (by omega)
      linarith only [h]
    have hLogV : Real.log (V : ℝ) ≤ L := by
      have h := b22VaughanLogScale_bounds cap V (by omega)
      linarith only [h]
    have hQlo' : s ^ 8 ≤ 64 * (q : ℝ) := hQlo.trans (by nlinarith only [show (0 : ℝ) ≤ q from Nat.cast_nonneg q])
    have hQhi' : (q : ℝ) ≤ 64 * s ^ 16 := hQhi.trans (by nlinarith only [show 0 ≤ s ^ 16 by positivity])
    exact b22VaughanMainTypeOneAtomBlockBounds hq hC hApprox V cap lo (M + 1) N M 1 N A U IA ID IPM z hz
      (fun a haA => ha0.trans_le (hAL a haA)) (fun u huU => hU0.trans_le (hUL u huU)) (by decide) le_rfl
      hRows hIA hID hIPM hM hXRow hWidth hs (by norm_num) (b22VaughanLogScale_one_le cap)
      hLogM (b22VaughanLogScale_harmonic_le hqCap) hLogN hLogV hMHigh hNHigh hMass hQlo' hQhi'
      (fun x hx _ => hDiv' x hx)
  · have hEmpty : cap < aLo * uLo * 1 := by simpa only [Nat.mul_one] using lt_of_not_ge hNonempty
    rw [b22VaughanAtomBlockEnergy_eq_zero_of_product_cap cap aLo uLo 1 (cap + 1) A U IA ID IPM z γ₁ β₁ α
      hAL hUL hEmpty, b22VaughanAtomBlockEnergy_eq_zero_of_product_cap cap aLo uLo 1 (cap + 1) A U IA ID IPM z γ₂ β₂ α
      hAL hUL hEmpty, max_self]
    unfold b22VaughanActualTypeOneBudget
    positivity

set_option maxHeartbeats 1300000 in
private theorem b22VaughanActualTypeTwoBlock_ordered_le {X q : ℕ} {r : ℤ} {α : ℝ}
    (hX : 1 ≤ X) (hq : 0 < q) (hC : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hQlo : (b22VaughanScale X) ^ 8 ≤ (q : ℝ)) (hQhi : (q : ℝ) ≤ (b22VaughanScale X) ^ 16)
    (aLo aHi uLo uHi vLo vHi : ℕ)
    (haLo : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ)) (haHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU0 : b22VaughanUniformCutoff X < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV0 : b22VaughanUniformCutoff X < vLo) (hv : vLo ≤ vHi) (hv' : vHi ≤ 2 * vLo)
    (hVCap : vHi ≤ 2 * X + 1) (hOrder : uHi ≤ vHi)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ)
    (hz : ∀ a ∈ Ico aLo aHi, ‖z a‖ ≤ 1)
    (hγ : ∀ u ≤ 2 * X + 1, ‖γ u‖ ≤ b22VaughanLogScale (2 * X) * (natDivisorCount u : ℝ))
    (hβ : ∀ v ≤ 2 * X + 1, ‖β v‖ ≤ b22VaughanLogScale (2 * X) * (natDivisorCount v : ℝ))
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    b22VaughanAtomBlockEnergy (2 * X) (Ico aLo aHi) (Ico uLo uHi) IA ID IPM vLo vHi z γ β α ≤
      b22VaughanActualTypeTwoBudget X := by
  let s := b22VaughanScale X
  let cap := 2 * X
  let L := b22VaughanLogScale cap
  let A := Ico aLo aHi
  let U := Ico uLo uHi
  let d := b22BoxDepth cap
  have hs := b22VaughanScale_one_le hX
  have hs0 := zero_lt_one.trans_le hs
  have ha0 : 0 < aLo := by exact_mod_cast (pow_pos hs0 6).trans_le haLo
  have hu0 : 0 < uLo := (Nat.zero_le _).trans_lt hU0
  have hv0 : 0 < vLo := (Nat.zero_le _).trans_lt hV0
  have hAL (a : ℕ) (h : a ∈ A) : aLo ≤ a := (mem_Ico.mp h).1
  have hUL (u : ℕ) (h : u ∈ U) : uLo ≤ u := (mem_Ico.mp h).1
  by_cases hNonempty : aLo * uLo * vLo ≤ cap
  · obtain ⟨hAS, hUS, hVS, hMass, hStep, _⟩ :=
      b22VaughanTypeTwo_actual_sizes hX haLo ha ha' hU0 hu hu' hV0 hv hv' hNonempty
    have hvDepth : vHi ≤ 2 ^ d := hVCap.trans (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (cap + 1))
    have hShort : (aHi : ℝ) ≤ 64 * s ^ 8 := haHi.trans (by nlinarith only [show 0 ≤ s ^ 8 by positivity])
    have hMass' : (aHi : ℝ) * uHi * vHi ≤ 64 * (s ^ 8) ^ 3 := by
      simpa only [← pow_mul, show (8 * 3 : ℕ) = 24 by decide] using hMass
    have hStep' : s ^ 8 ≤ 64 * ((aHi : ℝ) * uHi) :=
      hStep.trans (by nlinarith only [show 0 ≤ (aHi : ℝ) * (uHi : ℝ) by positivity])
    have hQlo' : s ^ 8 ≤ 64 * (q : ℝ) := hQlo.trans (by nlinarith only [show (0 : ℝ) ≤ q from Nat.cast_nonneg q])
    have hQhi' : (q : ℝ) ≤ 64 * (s ^ 8) ^ 2 := by
      rw [← pow_mul, show (8 * 2 : ℕ) = 16 by decide]
      exact hQhi.trans (by nlinarith only [show 0 ≤ s ^ 16 by positivity])
    have hLA := b22VaughanLogScale_bounds cap aHi (by unfold cap; omega)
    have hLU := b22VaughanLogScale_bounds cap uHi (by unfold cap; omega)
    have hLN := b22VaughanLogScale_bounds cap vHi (by unfold cap; omega)
    simpa only [b22VaughanActualTypeTwoBudget, cap, s, L, d] using
      b22VaughanAtomBlockEnergy_le_fiveThirds (s := s ^ 8) (K := 64) hq hC hApprox cap aHi uHi vHi d vLo vHi
        A U IA ID IPM z γ β hz (fun a haA => ha0.trans_le (hAL a haA)) (fun u huU => hu0.trans_le (hUL u huU))
        (fun a haA => (mem_Ico.mp haA).2.le) (fun u huU => (mem_Ico.mp huU).2.le)
        (ha0.trans_le ha) (hu0.trans_le hu) (hv0.trans_le hv) hv0 (le_min le_rfl hvDepth)
        hIA hID hIPM hLA hLU hLN
        (fun u huU => hγ u ((mem_Ico.mp huU).2.le.trans (hOrder.trans hVCap)))
        (fun v hvR => hβ v ((mem_range.mp hvR).le.trans hVCap))
        (pow_pos hs0 _) (by norm_num) (by exact_mod_cast hOrder) hShort hMass' hStep' hQlo' hQhi'
  · rw [b22VaughanAtomBlockEnergy_eq_zero_of_product_cap cap aLo uLo vLo vHi A U IA ID IPM z γ β α
      hAL hUL (lt_of_not_ge hNonempty)]
    have hL0 : 0 ≤ b22VaughanLogScale (2 * X) := zero_le_one.trans (b22VaughanLogScale_one_le (2 * X))
    have hS0 : 0 ≤ b22VaughanScale X := hs0.le
    unfold b22VaughanActualTypeTwoBudget
    positivity

/-- The actual Vaughan remainder block, including the exchange of the
two factor weights when the second interval is shorter. -/
theorem b22VaughanActualRestBlock_le {X q : ℕ} {r : ℤ} {α : ℝ}
    (hX : 1 ≤ X) (hq : 0 < q) (hC : IsCoprime (q : ℤ) r)
    (hApprox : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hQlo : (b22VaughanScale X) ^ 8 ≤ (q : ℝ)) (hQhi : (q : ℝ) ≤ (b22VaughanScale X) ^ 16)
    (aLo aHi uLo uHi vLo vHi : ℕ)
    (haLo : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ)) (haHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU0 : b22VaughanUniformCutoff X < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV0 : b22VaughanUniformCutoff X < vLo) (hv : vLo ≤ vHi) (hv' : vHi ≤ 2 * vLo)
    (hUCap : uHi ≤ 2 * X + 1) (hVCap : vHi ≤ 2 * X + 1)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (hz : ∀ a ∈ Ico aLo aHi, ‖z a‖ ≤ 1)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    b22VaughanAtomBlockEnergy (2 * X) (Ico aLo aHi) (Ico uLo uHi) IA ID IPM vLo vHi z
      (b22VaughanMuFactor (b22VaughanUniformCutoff X)) (b22VaughanLambdaFactor (b22VaughanUniformCutoff X)) α ≤
      b22VaughanActualTypeTwoBudget X := by
  let V := b22VaughanUniformCutoff X
  let L := b22VaughanLogScale (2 * X)
  have hL := b22VaughanLogScale_one_le (2 * X)
  have hMu (u : ℕ) (_ : u ≤ 2 * X + 1) : ‖b22VaughanMuFactor V u‖ ≤ L * (natDivisorCount u : ℝ) := calc
    _ ≤ (natDivisorCount u : ℝ) := norm_b22VaughanMuFactor_le V u
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (natDivisorCount u))
  have hLogBound : Real.log ((↑(2 * X + 1) : ℝ)) ≤ L := by
    have h := b22VaughanLogScale_bounds (2 * X) (2 * X + 1) (by omega)
    linarith only [h]
  have hLambda (v : ℕ) (hvCap : v ≤ 2 * X + 1) :
      ‖b22VaughanLambdaFactor V v‖ ≤ L * (natDivisorCount v : ℝ) :=
    (norm_b22VaughanLambdaFactor_le_log_mul_divisorCount V (2 * X + 1) v hvCap).trans
      (mul_le_mul_of_nonneg_right hLogBound (Nat.cast_nonneg _))
  rcases le_total uHi vHi with hOrder | hOrder
  · exact b22VaughanActualTypeTwoBlock_ordered_le hX hq hC hApprox hQlo hQhi aLo aHi uLo uHi vLo vHi
      haLo haHi ha ha' hU0 hu hu' hV0 hv hv' hVCap hOrder IA ID IPM z _ _ hz hMu hLambda hIA hID hIPM
  · rw [b22VaughanAtomBlockEnergy_swap]
    exact b22VaughanActualTypeTwoBlock_ordered_le hX hq hC hApprox hQlo hQhi aLo aHi vLo vHi uLo uHi
      haLo haHi ha ha' hV0 hv hv' hU0 hu hu' hUCap hOrder IA ID IPM z _ _ hz hLambda hMu hIA hID hIPM

end

end B22PrimeDenseNonzeroProof

end
