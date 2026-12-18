import Conjectures.Goldbach.B22SeparatedMeanSquare.Part1

section

open Finset
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Fixed short-factor phases replace the comparison after Fourier expansion. -/
def b22PhaseValue (n : ℕ) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    (r.weight (u r.short) : ℂ) * lhs r.short * (t.weight (v t.short) : ℂ) * rhs t.short *
      kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)

private theorem b22Second_short_bounds {n : ℕ} {r : Atom} (hr : r ∈ atoms n .second) :
    1 ≤ r.short ∧ r.short ≤ edgeTwo n := by
  have hm := (mem_sigma.mp (mem_sigma.mp hr).2).1
  have hf := (mem_filter.mp hm).2
  exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hf.1), hf.2.1⟩

/-- Exact expansion of the frozen comparison. The same modulus and phase functions
work for all targets sharing the bound `B` on their short factors. -/
theorem b22Separated_fourier_expansion (B n : ℕ) (hB : 0 < B) (hEdge : edgeTwo n ≤ B)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ u v : ℕ → ℕ → ℝ, b22SeparatedWeighted n u v =
        ∑ k : ZMod N, c k * b22PhaseValue n u v
          (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
          (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))) := by
  let s := (1 + Real.log n) ^ (3 / 50 : ℝ)
  obtain ⟨c, hc, hcut⟩ := shortLogLabel_fourierCut B hB s hN
  refine ⟨c, hc, ?_⟩
  intro u v
  have hMask (r t : Atom) (hr : r ∈ atoms n .second) (ht : t ∈ atoms n .second) :
      (if ¬ balancedShorts n r t then (1 : ℂ) else 0) =
        ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B r.short : ZMod N)) *
          ZMod.stdAddChar (-(k * (shortLogLabel B t.short : ZMod N))) := by
    have hR := b22Second_short_bounds hr
    have hT := b22Second_short_bounds ht
    simpa only [balancedShorts, not_le, s] using
      hcut r.short t.short hR.1 (hR.2.trans hEdge) hT.1 (hT.2.trans hEdge)
  unfold b22SeparatedWeighted b22PhaseValue
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun t ht => ?_
  let term : ℂ := (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
    kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
  calc
    _ = (if ¬ balancedShorts n r t then (1 : ℂ) else 0) * term := by
      by_cases h : ¬ balancedShorts n r t <;> simp [h, term]
    _ = _ := by
      rw [hMask r t hr ht, sum_mul]
      exact sum_congr rfl fun k _ => by dsimp [term]; ring

/-- Weighted finite Fourier transfer of any common phase-energy budget to the
original separated coefficients over a finite collection of targets. -/
theorem b22Separated_energy_le_of_phaseEnergy (T : Finset ℕ) (B : ℕ) (hB : 0 < B)
    (hEdge : ∀ n ∈ T, edgeTwo n ≤ B) (hN : 2 * shortLogLabel B B < (N : ℤ))
    (u v : ℕ → ℕ → ℕ → ℝ) (budget : ℝ)
    (hBudget : ∀ k : ZMod N, ∑ n ∈ T, ‖b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))))‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖b22SeparatedWeighted n (u n) (v n)‖ ^ 2 ≤
      (∑ k : ZMod N, centeredCutEnvelope k) ^ 2 * budget := by
  choose c hc hExact using fun n hn =>
    b22Separated_fourier_expansion (N := N) B n hB (hEdge n hn) hN
  let weights (n : ℕ) : ZMod N → ℂ := if hn : n ∈ T then c n hn else fun _ => 0
  refine varyingWeightedTargetEnergy_le T univ
    (fun n => b22SeparatedWeighted n (u n) (v n)) (fun n k =>
      b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))))
    weights centeredCutEnvelope budget ?_ (fun k _ => centeredCutEnvelope_nonneg k) ?_
    (fun k _ => hBudget k)
  · intro n hn k _
    simpa only [weights, dite_eq_left hn] using hc n hn k
  · intro n hn
    simpa only [weights, dite_eq_left hn] using hExact n hn (u n) (v n)

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory AddCircle

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The same divisor records can be used for every target up to a common bound. -/
def b22AmbientAtoms (M : ℕ) : Finset Atom :=
  (range (M + 1)).sigma fun m => m.divisors.sigma fun a => a.divisors

/-- The original atom set is the intersection of four coordinate cuts on the
common records. The short interval uses both endpoints. -/
theorem b22Atoms_eq_ambientFilter {n M : ℕ} (hn : n ≤ M) :
    atoms n .second =
      (b22AmbientAtoms M).filter fun r =>
        r.physical ≤ n ∧ edgeOne n < r.short ∧ r.short ≤ edgeTwo n ∧
          cutoff n < r.long ∧ r.divisor ≤ cutoff n := by
  classical
  ext r
  rcases r with ⟨m, a, d⟩
  constructor
  · intro h
    obtain ⟨hm, hrest⟩ := mem_sigma.mp h
    obtain ⟨ha, hd⟩ := mem_sigma.mp hrest
    obtain ⟨haDiv, haLow, haHi, haLong⟩ := mem_filter.mp ha
    obtain ⟨hdDiv, hdCut⟩ := mem_filter.mp hd
    have hm' := mem_range.mp hm
    have hmLow := Nat.le_of_lt_succ hm'
    exact mem_filter.mpr
      ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmLow.trans hn)),
        mem_sigma.mpr ⟨haDiv, hdDiv⟩⟩, ⟨hmLow, haLow, haHi, haLong, hdCut⟩⟩
  · intro h
    obtain ⟨hm, hmLow, haLow, haHi, haLong, hdCut⟩ := mem_filter.mp h
    obtain ⟨_, hrest⟩ := mem_sigma.mp hm
    obtain ⟨haDiv, hdDiv⟩ := mem_sigma.mp hrest
    exact mem_sigma.mpr
      ⟨mem_range.mpr (by simpa [Atom.physical] using Nat.lt_succ_of_le hmLow),
        mem_sigma.mpr ⟨mem_filter.mpr ⟨haDiv, haLow, haHi, haLong⟩, mem_filter.mpr ⟨hdDiv, hdCut⟩⟩⟩

/-- A fixed finite collection of B22 records gives a trigonometric polynomial. -/
def atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) : ℂ :=
  ∑ r ∈ A, w r * mode r.physical t

private theorem norm_mode_eq_one (h : ℤ) (t : ℝ) : ‖mode h t‖ = 1 := by
  simp [mode, phase, Complex.norm_exp]

private theorem norm_atomFourierSeries_le (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) :
    ‖atomFourierSeries A w t‖ ≤ ∑ r ∈ A, ‖w r‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mode_eq_one, mul_one]

/-- The product attached to one fixed box and one fixed arc mask is square
integrable on the period interval. -/
theorem memLp_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    MemLp (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t)
      2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hSeries (S : Finset Atom) (w : Atom → ℂ) : Continuous (atomFourierSeries S w) := by
    unfold atomFourierSeries mode phase
    fun_prop
  have hCont : Continuous (fun t => atomFourierSeries A u t * atomFourierSeries B v t) :=
    (hSeries A u).mul (hSeries B v)
  refine MemLp.of_bound (hCont.aestronglyMeasurable.indicator hs)
    ((∑ r ∈ A, ‖u r‖) * ∑ t ∈ B, ‖v t‖) (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, norm_mul]
    exact mul_le_mul (norm_atomFourierSeries_le A u t) (norm_atomFourierSeries_le B v t)
      (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

private theorem maskedAtomFourierProduct_intervalIntegral {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    (∫ x in (0 : ℝ)..1, mode (-n) x *
      s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x) =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  let f (r t : Atom) : ℝ → ℂ := fun x =>
    u r * v t * s.indicator (mode ((r.physical : ℤ) + t.physical - n)) x
  have hf (r t : Atom) : IntervalIntegrable (f r t) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑ r ∈ A, ∑ t ∈ B, f r t x := by
      apply intervalIntegral.integral_congr
      intro x _
      change mode (-n) x *
        s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x =
        ∑ r ∈ A, ∑ t ∈ B, f r t x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx, atomFourierSeries, f]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        calc
          _ = u r * v t * (mode r.physical x * mode t.physical x * mode (-n) x) := by ring
          _ = _ := by
            congr 1
            unfold mode
            rw [phase_add, phase_add]
            congr 1
            push_cast
            ring
      · simp [f, hx]
    _ = ∑ r ∈ A, ∑ t ∈ B, ∫ x in (0 : ℝ)..1, f r t x := by
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun r _ => intervalIntegral.integral_finsetSum fun t _ => hf r t
      · intro r _
        convert IntervalIntegrable.sum (f := f r) B (fun t _ => hf r t) using 1
        ext x
        simp
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

/-- On a fixed arc mask, the finite atom kernel sum is exactly the target
Fourier coefficient of the product of the two box polynomials. -/
theorem fourierCoeffOn_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t) n =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  have hPhase (x : ℝ) : fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = mode (-n) x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [fourierCoeffOn_eq_integral, show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
  simpa only [hPhase, smul_eq_mul] using maskedAtomFourierProduct_intervalIntegral hs n A B u v

/-- The unfrozen phase coefficients in the sharp-cut expansion already have
the correct Fourier normalization for Bessel on a common target set. -/
theorem b22PhaseValue_eq_fourierCoeffOn (n : ℕ) (u v : ℕ → ℕ → ℝ)
    (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      ((wideArcs n)ᶜ.indicator fun t =>
        atomFourierSeries (atoms n .second) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) t *
          atomFourierSeries (atoms n .second) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) t)
      (n : ℤ) := by
  rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl]
  unfold b22PhaseValue
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset Filter

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The exact Fourier coefficient of a masked product of two finite atom series. -/
theorem fourierCoeffOn_atomProduct_add_rankedArcMasks
    {D : Set ℝ} {S : Finset ℝ} {Q n : ℕ} {width : ℝ}
    (hD : MeasurableSet D) (hDeep : (wideArcs n)ᶜ ⊆ D)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    let coeff (s : Set ℝ) := fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      (s.indicator fun x => atomFourierSeries A u x * atomFourierSeries B v x) (n : ℤ)
    coeff (wideArcs n)ᶜ +
      (∑ C ∈ b22ArcTargetCells S Q n, coeff (b22RankedArcMask D S Q width C)) = coeff D := by
  dsimp only
  rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl,
    fourierCoeffOn_atomFourierProduct hD]
  have hCoeff (C : Fin 2 → DyadicCell) := fourierCoeffOn_atomFourierProduct
    (measurableSet_b22RankedArcMask hD S Q width C) (n : ℤ) A B u v
  simp_rw [hCoeff]
  rw [sum_comm (s := b22ArcTargetCells S Q n) (t := A), ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm (s := b22ArcTargetCells S Q n) (t := B), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, ← mul_add, b22Kernel_add_rankedArcMasks hD hDeep hWidth hSmall hnQ hnW hnS]

/-- The coefficient for two fixed boxes and one fixed frequency mask. -/
def b22BoxMaskCoefficient (M n : ℕ) (s : Set ℝ)
    (C E : Fin 4 → DyadicCell) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) : ℂ :=
  fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
    (s.indicator fun x =>
      atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) x *
        atomFourierSeries (b22BoxAtoms M E) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) x)
    (n : ℤ)

/-- Both sides use fixed boxes and the frequency masks are fixed as well.
All dependence of the three selections on the target is in their finite index sets. -/
theorem b22PhaseValue_eq_boxMaskCoefficients
    {M n Q : ℕ} {S : Finset ℝ} {D : Set ℝ} {width : ℝ}
    (hPos : 1 ≤ n) (hn : n ≤ M) (hD : MeasurableSet D) (hDeep : (wideArcs n)ᶜ ⊆ D)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hnQ : edgeTwo n ≤ Q) (hnW : b22NormalizedArcWidth n ≤ width) (hnS : b22NormalizedArcWidth n ∈ S)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs =
      ∑ C ∈ b22TargetBoxes M n, ∑ E ∈ b22TargetBoxes M n,
        (b22BoxMaskCoefficient M n D C E u v lhs rhs -
          ∑ B ∈ b22ArcTargetCells S Q n,
            b22BoxMaskCoefficient M n (b22RankedArcMask D S Q width B) C E u v lhs rhs) := by
  rw [b22PhaseValue_eq_dyadicFourier hPos hn]
  refine sum_congr rfl fun C _ => sum_congr rfl fun E _ => ?_
  exact eq_sub_of_add_eq (fourierCoeffOn_atomProduct_add_rankedArcMasks hD hDeep hWidth hSmall
    hnQ hnW hnS (b22BoxAtoms M C) (b22BoxAtoms M E)
    (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
    (fun r => (r.weight (v r.short) : ℂ) * rhs r.short))

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

section Levels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest possible levels for each coordinate of a dyadic rectangle. -/
theorem dyadicRectangles_levels_le {depth : ℕ} {C : ι → DyadicCell}
    (hC : C ∈ dyadicRectangles (fun _ => depth)) (i : ι) : (C i).1 ≤ depth :=
  Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (Fintype.mem_piFinset.mp hC i)).1)

/-- Pay for the fixed-level budget once per vector of coordinate levels. -/
theorem dyadicRectangles_sum_le_of_levelBudget {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    (depth : ℕ) (f : (ι → DyadicCell) → A) (B : A)
    (hB : ∀ T : Finset (ι → DyadicCell),
      T ⊆ dyadicRectangles (fun _ => depth) →
      (∀ C ∈ T, ∀ E ∈ T, ∀ i, (C i).1 = (E i).1) → ∑ C ∈ T, f C ≤ B) :
    ∑ C ∈ dyadicRectangles (fun _ => depth), f C ≤
      ((depth + 1) ^ Fintype.card ι) • B := by
  classical
  let boxes : Finset (ι → DyadicCell) := dyadicRectangles (fun _ => depth)
  let levels : Finset (ι → ℕ) := Fintype.piFinset (fun _ => range (depth + 1))
  let ℓ (C : ι → DyadicCell) (i : ι) := (C i).1
  have hMap : ∀ C ∈ boxes, ℓ C ∈ levels := by
    intro C hC
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (dyadicRectangles_levels_le hC i))
  calc
    _ = ∑ L ∈ levels, ∑ C ∈ boxes.filter (fun C => ℓ C = L), f C :=
      (sum_fiberwise_of_maps_to hMap f).symm
    _ ≤ ∑ _L ∈ levels, B := by
      refine sum_le_sum fun L _ => hB _ (filter_subset _ _) ?_
      intro C hC E hE i
      exact congrFun ((mem_filter.mp hC).2.trans (mem_filter.mp hE).2.symm) i
    _ = _ := by simp [levels, sum_const, Fintype.card_piFinset]

end Levels

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The two phases associated with one frequency of the common short-factor modulus. -/
def b22RatioPhaseValue (B n : ℕ) (k : ZMod (shortRatioModulus B)) : ℂ :=
  b22PhaseValue n (fun _ => lambda) (fun _ => lambda)
    (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod (shortRatioModulus B))))
    (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod (shortRatioModulus B)))))

/-- A uniform budget for the phase coefficients yields the same budget for the
frozen separated sum up to a logarithmic square. -/
theorem b22Separated_deepPart_energy_le_of_phaseBudget
    (T : Finset ℕ) (B : ℕ) (hB : 0 < B) (hEdge : ∀ n ∈ T, edgeTwo n ≤ B) (budget : ℝ)
    (hBudget : ∀ k : ZMod (shortRatioModulus B),
      ∑ n ∈ T, ‖b22RatioPhaseValue B n k‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ^ 2 ≤
      (2 + Real.log 37 + 3 * Real.log B) ^ 2 * budget := by
  have hMod := shortRatioModulus_properties hB
  have hEnergy := b22Separated_energy_le_of_phaseEnergy
    (N := shortRatioModulus B) T B hB hEdge hMod.1 (fun _ _ => lambda) (fun _ _ => lambda)
    budget (fun k => by simpa only [b22RatioPhaseValue] using hBudget k)
  change (∑ n ∈ T, ‖b22SeparatedWeighted n (fun _ => lambda) (fun _ => lambda)‖ ^ 2) ≤ _
  refine hEnergy.trans ?_
  have hEnvelope := shortRatioEnvelope_sum_le B hB
  have hBudget0 : 0 ≤ budget := (sum_nonneg fun n _ => sq_nonneg ‖b22RatioPhaseValue B n 0‖).trans
    (hBudget 0)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun k _ => centeredCutEnvelope_nonneg k) hEnvelope 2) hBudget0

private theorem disjointMasks_sum_norm_sq_le {κ : Type*} (masks : Finset κ) (E : κ → Set ℝ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (f : ℝ → ℂ) (x : ℝ) :
    ∑ k ∈ masks, ‖(E k).indicator f x‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
  classical
  by_cases h : ∃ k ∈ masks, x ∈ E k
  · obtain ⟨k, hk, hx⟩ := h
    rw [sum_eq_single_of_mem k hk]
    · rw [Set.indicator_of_mem hx]
    · intro j hj hjk
      have hxj : x ∉ E j := fun hmem =>
        Set.disjoint_left.mp (hDisjoint j hj k hk hjk) hmem hx
      simp [Set.indicator_of_notMem hxj]
  · refine (sum_eq_zero fun k hk => ?_).le.trans (sq_nonneg _)
    simp [Set.indicator_of_notMem (fun hmem => h ⟨k, hk, hmem⟩)]

/-- At a fixed pair of box levels, disjoint arc masks cost at most the product
of the two squared norms of the box series. -/
theorem disjointMasks_boxProduct_energy_le {ι κ ρ : Type*}
    (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (x : ℝ) :
    ∑ i ∈ left, ∑ j ∈ right, ∑ k ∈ masks,
      ‖(E k).indicator (fun t => u i t * v j t) x‖ ^ 2 ≤
        (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ left, ∑ j ∈ right, ‖u i x * v j x‖ ^ 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        disjointMasks_sum_norm_sq_le masks E hDisjoint (fun t => u i t * v j t) x
    _ = _ := by simp only [norm_mul, mul_pow, sum_mul_sum]

/-- Target-dependent choices of fixed box products obey one Bessel bound.
Pairwise disjoint arc masks allow the fixed coefficients to be controlled by
the product of the two sums of squared box norms. -/
theorem varyingMaskedBoxFourierTargetEnergy_le {ι κ ρ : Type*}
    (T : Finset ℤ) (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ)
    (use : ℤ → Finset (ι × κ × ρ)) (limit : ℕ)
    (F : ℤ → ℂ) (w : ℤ → ι × κ × ρ → ℂ)
    (hDisjoint : ∀ i ∈ masks, ∀ j ∈ masks, i ≠ j → Disjoint (E i) (E j))
    (hSub : ∀ n ∈ T, use n ⊆ left ×ˢ (right ×ˢ masks))
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x) n)
    (hL2 : ∀ k ∈ left ×ˢ (right ×ˢ masks),
      MemLp ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hProduct : IntervalIntegrable
      (fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2)
        volume 0 1) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (limit : ℝ) *
      ∫ x in (0 : ℝ)..1, (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2 := by
  let boxes := left ×ˢ (right ×ˢ masks)
  let g (k : ι × κ × ρ) : ℝ → ℂ := (E k.2.2).indicator fun x => u k.1 x * v k.2.1 x
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hInt (k : ι × κ × ρ) (hk : k ∈ boxes) :
      IntervalIntegrable (fun x => ‖g k x‖ ^ 2) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).2
    exact (hL2 k hk).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine (varyingFourierTargetEnergy_le T boxes use limit F g w hSub hSize hWeight hF hL2).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← intervalIntegral.integral_finsetSum hInt]
  have hSumInt : IntervalIntegrable (fun x => ∑ k ∈ boxes, ‖g k x‖ ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum boxes (f := fun k x => ‖g k x‖ ^ 2) hInt using 1
    ext x
    simp
  refine intervalIntegral.integral_mono_on h01 hSumInt hProduct fun x _ => ?_
  simpa only [boxes, g, sum_product] using
    disjointMasks_boxProduct_energy_le left right masks u v E hDisjoint x

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

private theorem sum_norm_sq_indicators_eq_overlap {ρ : Type*} (masks : Finset ρ) (E : ρ → Set ℝ)
    (f : ℝ → ℂ) (x : ℝ) :
    (∑ k ∈ masks, ‖(E k).indicator f x‖ ^ 2) =
      (↑(masks.filter (fun k => x ∈ E k)).card : ℝ) * ‖f x‖ ^ 2 := by
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun k _ => by
    by_cases hx : x ∈ E k <;> simp [hx]

/-- Bessel's inequality for varying selections of fixed box products on masks
of bounded overlap inside a common frequency domain. -/
theorem varyingMaskedBoxFourierEnergy_le_of_overlap {ι κ ρ : Type*}
    (T : Finset ℤ) (left : Finset ι) (right : Finset κ) (masks : Finset ρ)
    (u : ι → ℝ → ℂ) (v : κ → ℝ → ℂ) (E : ρ → Set ℝ) (D : Set ℝ)
    (use : ℤ → Finset (ι × κ × ρ)) (limit overlap : ℕ)
    (F : ℤ → ℂ) (w : ℤ → ι × κ × ρ → ℂ)
    (hMask : ∀ k ∈ masks, E k ⊆ D)
    (hOverlap : ∀ x, (masks.filter (fun k => x ∈ E k)).card ≤ overlap)
    (hSub : ∀ n ∈ T, use n ⊆ left ×ˢ (right ×ˢ masks))
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x) n)
    (hL2 : ∀ k ∈ left ×ˢ (right ×ˢ masks),
      MemLp ((E k.2.2).indicator fun x => u k.1 x * v k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hProduct : IntervalIntegrable
      (D.indicator fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2)
        volume 0 1) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ ((limit : ℝ) * (overlap : ℝ)) *
      ∫ x in (0 : ℝ)..1, D.indicator
        (fun t => (∑ i ∈ left, ‖u i t‖ ^ 2) * ∑ j ∈ right, ‖v j t‖ ^ 2) x := by
  let boxes := left ×ˢ (right ×ˢ masks)
  let g (k : ι × κ × ρ) : ℝ → ℂ := (E k.2.2).indicator fun x => u k.1 x * v k.2.1 x
  let P := D.indicator fun x => (∑ i ∈ left, ‖u i x‖ ^ 2) * ∑ j ∈ right, ‖v j x‖ ^ 2
  have hInt (k : ι × κ × ρ) (hk : k ∈ boxes) :
      IntervalIntegrable (fun x => ‖g k x‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      (hL2 k hk).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hSumInt : IntervalIntegrable (fun x => ∑ k ∈ boxes, ‖g k x‖ ^ 2) volume 0 1 := by
    convert IntervalIntegrable.sum boxes (f := fun k x => ‖g k x‖ ^ 2) hInt using 1
    ext x
    simp
  have hPoint (x : ℝ) : ∑ k ∈ boxes, ‖g k x‖ ^ 2 ≤ (overlap : ℝ) * P x := by
    by_cases hx : x ∈ D
    · simp only [boxes, sum_product, g, P, Set.indicator_of_mem hx]
      calc
        _ ≤ ∑ i ∈ left, ∑ j ∈ right, (overlap : ℝ) * ‖u i x * v j x‖ ^ 2 := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          rw [sum_norm_sq_indicators_eq_overlap]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap x) (sq_nonneg _)
        _ = _ := by simp only [← mul_sum, norm_mul, mul_pow, sum_mul_sum]
    · have hOff (k : ι × κ × ρ) (hk : k ∈ boxes) : x ∉ E k.2.2 :=
        fun hxk => hx (hMask k.2.2 (mem_product.mp (mem_product.mp hk).2).2 hxk)
      rw [sum_eq_zero (fun k hk => by simp only [g, Set.indicator_of_notMem (hOff k hk), norm_zero, zero_pow (by decide : 2 ≠ 0)])]
      simp only [P, Set.indicator_of_notMem hx, mul_zero, le_refl]
  have hIntegrate := intervalIntegral.integral_mono_on zero_le_one hSumInt
    (hProduct.const_mul (overlap : ℝ)) (fun x _ => hPoint x)
  calc
    _ ≤ (limit : ℝ) * ∑ k ∈ boxes, ∫ x in (0 : ℝ)..1, ‖g k x‖ ^ 2 :=
      varyingFourierTargetEnergy_le T boxes use limit F g w hSub hSize hWeight hF hL2
    _ ≤ (limit : ℝ) * ∫ x in (0 : ℝ)..1, (overlap : ℝ) * P x := by
      rw [← intervalIntegral.integral_finsetSum hInt]
      exact mul_le_mul_of_nonneg_left hIntegrate (Nat.cast_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, mul_assoc]

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

private def b22PhaseMask (D : Set ℝ) (S : Finset ℝ) (Q : ℕ) (width : ℝ) :
    Option (Fin 2 → DyadicCell) → Set ℝ
  | none => D
  | some C => b22RankedArcMask D S Q width C

private theorem b22PhaseMask_overlap_le (D : Set ℝ) (S : Finset ℝ) (Q : ℕ) (width : ℝ)
    (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1) (x : ℝ) :
    ((dyadicRectangles (fun _ : Fin 2 => b22ArcBoxDepth S Q)).insertNone.filter
        (fun k => x ∈ b22PhaseMask D S Q width k)).card ≤ (b22ArcBoxDepth S Q + 1) ^ 2 + 1 := by
  let d := b22ArcBoxDepth S Q
  let f (C : Fin 2 → DyadicCell) := if x ∈ b22RankedArcMask D S Q width C then (1 : ℕ) else 0
  have hCount : ∑ C ∈ dyadicRectangles (fun _ : Fin 2 => d), f C ≤ (d + 1) ^ 2 := by
    have hBudget (T : Finset (Fin 2 → DyadicCell))
        (hT : ∀ C ∈ T, ∀ E ∈ T, ∀ i, (C i).1 = (E i).1) : ∑ C ∈ T, f C ≤ 1 := by
      by_cases h : ∃ C ∈ T, x ∈ b22RankedArcMask D S Q width C
      · obtain ⟨C, hC, hx⟩ := h
        rw [sum_eq_single_of_mem C hC]
        · simp [f, hx]
        · intro E hE hne
          have hxE : x ∉ b22RankedArcMask D S Q width E :=
            fun hxE => Set.disjoint_left.mp (b22RankedArcMask_disjoint_of_same_levels hWidth hSmall
              (hT E hE C hC) hne) hxE hx
          simp [f, hxE]
      · exact (sum_eq_zero fun C hC => by simp [f, show x ∉ b22RankedArcMask D S Q width C from
          fun hx => h ⟨C, hC, hx⟩]).le.trans (Nat.zero_le _)
    simpa [Fintype.card_fin, nsmul_eq_mul] using
      dyadicRectangles_sum_le_of_levelBudget d f 1 (fun T _ hT => hBudget T hT)
  let boxes := (dyadicRectangles (fun _ : Fin 2 => d)).insertNone
  have hCard : (boxes.filter (fun k => x ∈ b22PhaseMask D S Q width k)).card =
      ∑ k ∈ boxes, if x ∈ b22PhaseMask D S Q width k then (1 : ℕ) else 0 := by
    simp
  change (boxes.filter _).card ≤ _
  rw [hCard, show boxes = (dyadicRectangles (fun _ : Fin 2 => d)).insertNone from rfl, sum_insertNone]
  change (if x ∈ D then 1 else 0) + ∑ C ∈ dyadicRectangles (fun _ : Fin 2 => d), f C ≤ (d + 1) ^ 2 + 1
  have hOne : (if x ∈ D then (1 : ℕ) else 0) ≤ 1 := by split <;> omega
  omega

/-- Exact original phase coefficients on any fixed target interval obey
the common-mask integral budget, with explicit box and frequency factors. -/
theorem b22PhaseValue_energy_le_maskIntegral
    (T : Finset ℕ) (M Q : ℕ) (S : Finset ℝ) (D : Set ℝ) (width : ℝ)
    (hD : MeasurableSet D) (hWidth : 0 ≤ width) (hSmall : 2 * width * Q < 1)
    (hPos : ∀ n ∈ T, 1 ≤ n) (hM : ∀ n ∈ T, n ≤ M)
    (hDeep : ∀ n ∈ T, (wideArcs n)ᶜ ⊆ D)
    (hQ : ∀ n ∈ T, edgeTwo n ≤ Q) (hW : ∀ n ∈ T, b22NormalizedArcWidth n ≤ width)
    (hS : ∀ n ∈ T, b22NormalizedArcWidth n ∈ S)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    let boxes := dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M)
    let U := fun C => atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
    let V := fun C => atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short)
    let limit : ℕ := (2 * (b22BoxDepth M + 1)) ^ 8 * ((2 * (b22ArcBoxDepth S Q + 1)) ^ 2 + 1)
    let overlap : ℕ := (b22ArcBoxDepth S Q + 1) ^ 2 + 1
    (∑ n ∈ T, ‖b22PhaseValue n u v lhs rhs‖ ^ 2) ≤ ((limit : ℝ) * (overlap : ℝ)) *
      ∫ x in (0 : ℝ)..1, D.indicator (fun t =>
        (∑ C ∈ boxes, ‖U C t‖ ^ 2) * ∑ C ∈ boxes, ‖V C t‖ ^ 2) x := by
  dsimp only
  let boxes := dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M)
  let masks := (dyadicRectangles (fun _ : Fin 2 => b22ArcBoxDepth S Q)).insertNone
  let E := b22PhaseMask D S Q width
  let U C := atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short)
  let V C := atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short)
  let limit : ℕ := (2 * (b22BoxDepth M + 1)) ^ 8 * ((2 * (b22ArcBoxDepth S Q + 1)) ^ 2 + 1)
  let overlap : ℕ := (b22ArcBoxDepth S Q + 1) ^ 2 + 1
  let J := T.map (Nat.castEmbedding (R := ℤ))
  let F (n : ℤ) := b22PhaseValue n.toNat u v lhs rhs
  let use (n : ℤ) := b22TargetBoxes M n.toNat ×ˢ
    (b22TargetBoxes M n.toNat ×ˢ (b22ArcTargetCells S Q n.toNat).insertNone)
  let w : ℤ → (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) × Option (Fin 2 → DyadicCell) → ℂ :=
    fun _ k => k.2.2.elim 1 (fun _ => -1)
  have hMem (n : ℤ) (hn : n ∈ J) : n.toNat ∈ T ∧ (n.toNat : ℤ) = n := by
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hn
    simpa [Nat.castEmbedding_apply] using ha
  have hMeas (k : Option (Fin 2 → DyadicCell)) : MeasurableSet (E k) := by
    cases k
    · exact hD
    · exact measurableSet_b22RankedArcMask hD S Q width _
  have hSupport (k : Option (Fin 2 → DyadicCell)) (_ : k ∈ masks) : E k ⊆ D := by
    cases k
    · exact Set.Subset.rfl
    · exact Set.inter_subset_left
  have hSub (n : ℤ) (hn : n ∈ J) : use n ⊆ boxes ×ˢ (boxes ×ˢ masks) := by
    obtain ⟨hT, _⟩ := hMem n hn
    have hB := b22TargetBoxes_subset (hPos _ hT) (hM _ hT)
    have hA := b22ArcTargetCells_subset (S := S) (hQ _ hT)
    exact product_subset_product hB (product_subset_product hB (Finset.insertNone.monotone hA))
  have hSize (n : ℤ) (_ : n ∈ J) : (use n).card ≤ limit := by
    have hB := b22TargetBoxes_card_le M n.toNat
    have hA := b22ArcTargetCells_card_le S Q n.toNat
    simp only [use, card_product, card_insertNone]
    refine (Nat.mul_le_mul hB (Nat.mul_le_mul hB (Nat.add_le_add_right hA 1))).trans_eq ?_
    dsimp only [limit]
    ring
  have hSign (n : ℤ) (_ : n ∈ J) (k : (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) ×
      Option (Fin 2 → DyadicCell)) (_ : k ∈ use n) : ‖w n k‖ ≤ 1 := by
    unfold w
    cases k.2.2 <;> simp
  have hF (n : ℤ) (hn : n ∈ J) : F n = ∑ k ∈ use n, w n k *
      fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        ((E k.2.2).indicator fun x => U k.1 x * V k.2.1 x) n := by
    obtain ⟨hT, hInt⟩ := hMem n hn
    rw [show F n = b22PhaseValue n.toNat u v lhs rhs from rfl,
      b22PhaseValue_eq_boxMaskCoefficients (hPos _ hT) (hM _ hT) hD (hDeep _ hT)
        hWidth hSmall (hQ _ hT) (hW _ hT) (hS _ hT)]
    simp only [use, w, E, b22PhaseMask, U, V, sum_product, sum_insertNone, Option.elim,
      b22BoxMaskCoefficient, one_mul, neg_one_mul, sum_neg_distrib, sub_eq_add_neg, hInt]
  have hL2 (k : (Fin 4 → DyadicCell) × (Fin 4 → DyadicCell) × Option (Fin 2 → DyadicCell))
      (_ : k ∈ boxes ×ˢ (boxes ×ˢ masks)) :
      MemLp ((E k.2.2).indicator fun x => U k.1 x * V k.2.1 x)
        2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    memLp_atomFourierProduct (hMeas _) _ _ _ _
  have hUc (C : Fin 4 → DyadicCell) : Continuous (U C) := by
    unfold U atomFourierSeries mode phase
    fun_prop
  have hVc (C : Fin 4 → DyadicCell) : Continuous (V C) := by
    unfold V atomFourierSeries mode phase
    fun_prop
  have hProd : IntervalIntegrable (D.indicator fun x =>
      (∑ C ∈ boxes, ‖U C x‖ ^ 2) * ∑ C ∈ boxes, ‖V C x‖ ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      ((continuous_finsetSum _ (fun C _ => (hUc C).norm.pow 2)).mul
        (continuous_finsetSum _ (fun C _ => (hVc C).norm.pow 2))).integrableOn_Ioc.indicator hD
  have hEnergy := varyingMaskedBoxFourierEnergy_le_of_overlap J boxes boxes masks U V E D use limit overlap F w
    hSupport (b22PhaseMask_overlap_le D S Q width hWidth hSmall) hSub hSize hSign hF hL2 hProd
  rw [show (∑ n ∈ T, ‖b22PhaseValue n u v lhs rhs‖ ^ 2) = ∑ n ∈ J, ‖F n‖ ^ 2 by
    simp [J, F, sum_map, Nat.castEmbedding_apply]]
  exact hEnergy

end

end B22SeparatedMeanSquareProof

end

section

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The physical product cap gives the common long endpoint in a Type I slice. -/
def b22VaughanTypeOneLongUpper (cap aLo uLo : ℕ) : ℕ := cap / (aLo * uLo) + 1

/-- The numerical hypotheses of the Type I theorem on a nonempty pair
of short and auxiliary intervals. -/
theorem b22VaughanTypeOne_actual_sizes {X aLo aHi uLo uHi : ℕ}
    (hX : 1 ≤ X) (hA : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ))
    (hAHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU : 0 < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV : uHi ≤ (b22VaughanUniformCutoff X) ^ 2 + 1)
    (hNonempty : aLo * uLo ≤ 2 * X) :
    let M := aHi * uHi
    let N := b22VaughanTypeOneLongUpper (2 * X) aLo uLo
    (b22VaughanScale X) ^ 6 ≤ (↑(aLo * uLo) : ℝ) ∧
      1 ≤ M ∧ M ≤ 8 * X ∧ N ≤ 2 * X + 1 ∧
      (M : ℝ) ≤ 64 * (b22VaughanScale X) ^ 16 ∧
      (N : ℝ) ≤ 64 * (b22VaughanScale X) ^ 18 ∧
      (N : ℝ) * M ≤ 64 * (b22VaughanScale X) ^ 24 := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  let M := aHi * uHi
  let aU := aLo * uLo
  let N := b22VaughanTypeOneLongUpper (2 * X) aLo uLo
  have hs := b22VaughanScale_one_le hX
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha0 : 0 < aLo := by exact_mod_cast (pow_pos hs0 6).trans_le hA
  have hM1 : 1 ≤ M := Nat.mul_pos (ha0.trans_le ha) (hU.trans_le hu)
  have hLo : s ^ 6 ≤ (aU : ℝ) := by
    have hNat : aLo ≤ aU := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left aLo (show 1 ≤ uLo from hU)
    exact hA.trans (by exact_mod_cast hNat)
  have hM : M ≤ 4 * aU := calc
    _ ≤ (2 * aLo) * (2 * uLo) := Nat.mul_le_mul ha' hu'
    _ = _ := by unfold aU; ring
  have hMCap : M ≤ 8 * X := calc
    _ ≤ 4 * aU := hM
    _ ≤ 4 * (2 * X) := Nat.mul_le_mul_left _ hNonempty
    _ = _ := by ring
  have hNCap : N ≤ 2 * X + 1 :=
    Nat.succ_le_succ (Nat.div_le_self _ _)
  have hUHi : (uHi : ℝ) ≤ 2 * s ^ 4 := by
    have hVUpper : (V : ℝ) ≤ s ^ 2 := (b22VaughanUniformCutoff_scales hX).2.1
    have hV2 : (V : ℝ) ^ 2 ≤ s ^ 4 := calc
      _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVUpper 2
      _ = _ := by ring
    have hUH : (uHi : ℝ) ≤ (V : ℝ) ^ 2 + 1 := by exact_mod_cast hV
    have hs4 : 1 ≤ s ^ 4 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hs 4
    linarith only [hUH, hV2, hs4]
  have hMHigh : (M : ℝ) ≤ 64 * s ^ 16 := calc
    _ ≤ (3 * s ^ 8) * (2 * s ^ 4) := by
      unfold M
      rw [Nat.cast_mul]
      exact mul_le_mul hAHi hUHi (Nat.cast_nonneg _) (by positivity)
    _ = 6 * s ^ 12 := by ring
    _ ≤ 64 * s ^ 16 := mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hs (by decide : 12 ≤ 16)) (by positivity) (by norm_num)
  have hDiv : ((2 * X / aU : ℕ) : ℝ) ≤ 2 * s ^ 18 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hs0 6)
    calc
      _ ≤ ((2 * X / aU : ℕ) : ℝ) * (aU : ℝ) := mul_le_mul_of_nonneg_left hLo (Nat.cast_nonneg _)
      _ ≤ 2 * (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self (2 * X) aU
      _ = _ := by rw [← b22VaughanScale_pow_twentyFour X]; unfold s; ring
  have hNHigh : (N : ℝ) ≤ 64 * s ^ 18 := by
    have hs18 : 1 ≤ s ^ 18 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hs 18
    have hN : (N : ℝ) = ((2 * X / aU : ℕ) : ℝ) + 1 := by simp only [N, aU, b22VaughanTypeOneLongUpper, Nat.cast_add, Nat.cast_one]
    linarith only [hN,hDiv,hs18]
  have hMass0 : N * aU ≤ 2 * X + aU := by
    change (2 * X / aU + 1) * aU ≤ _
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hMassNat : N * M ≤ 16 * X := calc
    _ ≤ N * (4 * aU) := Nat.mul_le_mul_left _ hM
    _ = 4 * (N * aU) := by ring
    _ ≤ 4 * (2 * X + aU) := Nat.mul_le_mul_left _ hMass0
    _ ≤ 4 * (2 * X + 2 * X) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hNonempty _)
    _ = _ := by ring
  refine ⟨hLo, hM1, hMCap, hNCap, hMHigh, hNHigh, ?_⟩
  rw [b22VaughanScale_pow_twentyFour]
  have hMassR : (N : ℝ) * M ≤ 16 * (X : ℝ) := by exact_mod_cast hMassNat
  exact hMassR.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

/-- The numerical hypotheses of the fixed Type II estimate on a box with
positive lower factors and a nonempty physical product range. -/
theorem b22VaughanTypeTwo_actual_sizes {X aLo aHi uLo uHi vLo vHi : ℕ}
    (hX : 1 ≤ X) (hA : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ))
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (hU : b22VaughanUniformCutoff X < uLo) (hu : uLo ≤ uHi) (hu' : uHi ≤ 2 * uLo)
    (hV : b22VaughanUniformCutoff X < vLo) (hv : vLo ≤ vHi) (hv' : vHi ≤ 2 * vLo)
    (hNonempty : aLo * uLo * vLo ≤ 2 * X) :
    aHi ≤ 4 * X ∧ uHi ≤ 4 * X ∧ vHi ≤ 4 * X ∧
      (aHi : ℝ) * (uHi : ℝ) * (vHi : ℝ) ≤ 64 * (b22VaughanScale X) ^ 24 ∧
      (b22VaughanScale X) ^ 8 ≤ (aHi : ℝ) * (uHi : ℝ) ∧
      (b22VaughanScale X) ^ 8 ≤ (aHi : ℝ) * (vHi : ℝ) := by
  let s := b22VaughanScale X
  have hs := b22VaughanScale_one_le hX
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have ha0 : 1 ≤ aLo := by exact_mod_cast (pow_pos hs0 6).trans_le hA
  have hu0 : 1 ≤ uLo := (b22VaughanUniformCutoff_scales hX).1.trans hU.le
  have hv0 : 1 ≤ vLo := (b22VaughanUniformCutoff_scales hX).1.trans hV.le
  have hA0 : aLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_left aLo hu0) hv0)
  have hU0 : uLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.one_mul, Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul_right uLo ha0) hv0)
  have hV0 : vLo ≤ 2 * X := hNonempty |> le_trans (by
    simpa only [Nat.mul_one, Nat.one_mul] using Nat.mul_le_mul_right vLo (Nat.mul_le_mul ha0 hu0))
  have hMass : aHi * uHi * vHi ≤ 16 * X := calc
    _ ≤ (2 * aLo) * (2 * uLo) * (2 * vLo) := Nat.mul_le_mul (Nat.mul_le_mul ha' hu') hv'
    _ = 8 * (aLo * uLo * vLo) := by ring
    _ ≤ 8 * (2 * X) := Nat.mul_le_mul_left _ hNonempty
    _ = _ := by ring
  have hMassR : (aHi : ℝ) * uHi * vHi ≤ 16 * (X : ℝ) := by exact_mod_cast hMass
  have hVaughan : s ^ 2 < (↑(b22VaughanUniformCutoff X + 1) : ℝ) := (b22VaughanUniformCutoff_scales hX).2.2.1
  have hStep (w wHi : ℕ) (hw : b22VaughanUniformCutoff X < w) (hw' : w ≤ wHi) :
      s ^ 8 ≤ (aHi : ℝ) * (wHi : ℝ) := by
    have hRow : s ^ 2 ≤ (wHi : ℝ) := hVaughan.le.trans (by exact_mod_cast (Nat.succ_le_of_lt hw).trans hw')
    have hShort : s ^ 6 ≤ (aHi : ℝ) := hA.trans (by exact_mod_cast ha)
    calc
      _ = s ^ 6 * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul hShort hRow (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, hStep uLo uHi hU hu, hStep vLo vHi hV hv⟩
  · exact ha'.trans ((Nat.mul_le_mul_left 2 hA0).trans_eq (by ring))
  · exact hu'.trans ((Nat.mul_le_mul_left 2 hU0).trans_eq (by ring))
  · exact hv'.trans ((Nat.mul_le_mul_left 2 hV0).trans_eq (by ring))
  · rw [b22VaughanScale_pow_twentyFour]
    exact hMassR.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

private theorem mem_b22VaughanAtomFilter {M m a d : ℕ} (A : Finset ℕ)
    (S D : DyadicCell) (C : DyadicCell × DyadicCell) :
    (⟨m, a, d⟩ : Atom) ∈ (b22BoxAtoms M ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A) ↔
      m ≤ M ∧ a ∈ m.divisors ∧ d ∈ a.divisors ∧ a ∈ A ∧
        a ∈ dyadicCell S ∧ m / a ∈ dyadicCell C.1 ∧ d ∈ dyadicCell D ∧ m ∈ dyadicCell C.2 := by
  simp only [b22BoxAtoms, b22AmbientAtoms, mem_filter, mem_sigma, mem_range, Nat.lt_succ_iff,
    b22AtomCoordinates, Fin.forall_fin_succ, Fin.forall_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Atom.physical, Atom.short, Atom.long, Atom.divisor]
  tauto

/-- Reorder the original atomic records by short factor, long cofactor and
Möbius divisor, preserving all four dyadic cells and the physical cutoff. -/
theorem sum_b22BoxAtoms_eq_shortLong {G : Type*} [AddCommMonoid G] (M : ℕ) (A : Finset ℕ)
    (S D : DyadicCell) (C : DyadicCell × DyadicCell) (w : ℕ → ℕ → ℕ → G)
    (hA : ∀ a ∈ A, 0 < a) :
    (∑ r ∈ (b22BoxAtoms M ![S, C.1, D, C.2]).filter (fun r => r.short ∈ A), w r.short r.long r.divisor) =
      ∑ a ∈ A.filter (fun a => a ∈ dyadicCell S),
        ∑ p ∈ (Icc 1 (M / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2),
          ∑ d ∈ a.divisors.filter (fun d => d ∈ dyadicCell D), w a p d := by
  let P (a : ℕ) := (Icc 1 (M / a)).filter (fun p => p ∈ dyadicCell C.1 ∧ a * p ∈ dyadicCell C.2)
  let F (a : ℕ) := a.divisors.filter (fun d => d ∈ dyadicCell D)
  let T : Finset Atom := (A.filter (fun a => a ∈ dyadicCell S)).sigma fun a => (P a).sigma fun _ => F a
  calc
    _ = ∑ t ∈ T, w t.1 t.2.1 t.2.2 := by
      refine sum_bij (fun r _ => (⟨r.short, r.long, r.divisor⟩ : Atom)) ?_ ?_ ?_ ?_
      · rintro ⟨m, a, d⟩ hr
        obtain ⟨hm, ha, hd, haA, haS, hpC, hdD, hmC⟩ := (mem_b22VaughanAtomFilter A S D C).1 hr
        obtain ⟨haDvd, hmNe⟩ := Nat.mem_divisors.mp ha
        have hma : a * (m / a) = m := Nat.mul_div_cancel' haDvd
        have hmPos := Nat.pos_of_ne_zero hmNe
        have hpPos := Nat.div_pos (Nat.le_of_dvd hmPos haDvd) (hA a haA)
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨haA, haS⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpPos, Nat.div_le_div_right hm⟩, hpC,
              by change a * (m / a) ∈ dyadicCell C.2; rwa [hma]⟩,
            mem_filter.mpr ⟨hd, hdD⟩⟩⟩
      · rintro ⟨m, a, d⟩ hr ⟨n, b, e⟩ hs heq
        have hShort : a = b := congrArg Atom.physical heq
        have hLong : m / a = n / b := congrArg Atom.short heq
        have hDiv : d = e := congrArg Atom.divisor heq
        subst b
        have ha := (Nat.mem_divisors.mp ((mem_b22VaughanAtomFilter A S D C).1 hr).2.1).1
        have hb := (Nat.mem_divisors.mp ((mem_b22VaughanAtomFilter A S D C).1 hs).2.1).1
        have hPhysical : m = n := (Nat.mul_div_cancel' ha).symm.trans
          ((congrArg (a * ·) hLong).trans (Nat.mul_div_cancel' hb))
        subst n
        subst e
        rfl
      · rintro ⟨a, p, d⟩ ht
        obtain ⟨ha, hRest⟩ := mem_sigma.mp ht
        obtain ⟨hp, hd⟩ := mem_sigma.mp hRest
        obtain ⟨haA, haS⟩ := mem_filter.mp ha
        obtain ⟨hp, hpC, hmC⟩ := mem_filter.mp hp
        obtain ⟨hd, hdD⟩ := mem_filter.mp hd
        obtain ⟨hpPos, hpM⟩ := mem_Icc.mp hp
        have haPos := hA a haA
        have hm : a * p ≤ M := by
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le haPos).mp hpM
        have hmNe := (Nat.mul_pos haPos hpPos).ne'
        have hLong : a * p / a = p := Nat.mul_div_cancel_left p haPos
        refine ⟨⟨a * p, a, d⟩, (mem_b22VaughanAtomFilter A S D C).2
          ⟨hm, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hmNe⟩, hd, haA, haS,
            by rwa [hLong], hdD, hmC⟩, ?_⟩
        change (⟨a, a * p / a, d⟩ : Atom) = ⟨a, p, d⟩
        rw [hLong]
      · intro _ _
        rfl
    _ = _ := by simp only [T, P, F, sum_sigma]

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The first free factor of the genuine Vaughan remainder. -/
def b22VaughanMuFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V) * (ζ : ArithmeticFunction ℝ)

/-- The second free factor of the genuine Vaughan remainder. -/
def b22VaughanLambdaFactor (V : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt - truncate ArithmeticFunction.vonMangoldt V

theorem vaughanRest_eq_twoFactors (V : ℕ) :
    vaughanRest V = b22VaughanMuFactor V * b22VaughanLambdaFactor V := by
  unfold vaughanRest b22VaughanMuFactor b22VaughanLambdaFactor
  ac_rfl

theorem vaughanRest_apply_eq_divisorSum (V p : ℕ) :
    vaughanRest V p = ∑ u ∈ p.divisors, b22VaughanMuFactor V u * b22VaughanLambdaFactor V (p / u) := by
  rw [vaughanRest_eq_twoFactors, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun u v => b22VaughanMuFactor V u * b22VaughanLambdaFactor V v)

theorem b22VaughanMuFactor_apply (V u : ℕ) :
    b22VaughanMuFactor V u = ∑ d ∈ u.divisors, if V < d then mu d else 0 := by
  rw [b22VaughanMuFactor, mul_comm]
  change ((ζ : ArithmeticFunction ℝ) • ((μ : ArithmeticFunction ℝ) - truncate (μ : ArithmeticFunction ℝ) V)) u = _
  rw [ArithmeticFunction.coe_zeta_smul_apply]
  refine sum_congr rfl fun d _ => ?_
  change mu d - (if d ≤ V then mu d else 0) = _
  by_cases h : d ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanMuFactor_eq_zero {V u : ℕ} (hu : u ≤ V) :
    b22VaughanMuFactor V u = 0 := by
  rw [b22VaughanMuFactor_apply]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hDiv, hne⟩ := Nat.mem_divisors.mp hd
  exact ite_eq_right (not_lt_of_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hDiv).trans hu))

theorem norm_b22VaughanMuFactor_le (V u : ℕ) :
    ‖b22VaughanMuFactor V u‖ ≤ (natDivisorCount u : ℝ) := by
  rw [b22VaughanMuFactor_apply]
  calc
    _ ≤ ∑ d ∈ u.divisors, ‖if V < d then mu d else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ u.divisors, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      split_ifs
      · have habs : |mu d| ≤ 1 := by
          unfold mu
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        simpa only [Real.norm_eq_abs] using habs
      · simp
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, natDivisorCount]

theorem b22VaughanLambdaFactor_apply (V v : ℕ) :
    b22VaughanLambdaFactor V v = if V < v then lambda v else 0 := by
  change lambda v - (if v ≤ V then lambda v else 0) = _
  by_cases h : v ≤ V
  · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h), sub_self]
  · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), sub_zero]

theorem b22VaughanLambdaFactor_eq_zero {V v : ℕ} (hv : v ≤ V) :
    b22VaughanLambdaFactor V v = 0 := by
  rw [b22VaughanLambdaFactor_apply, ite_eq_right (not_lt_of_ge hv)]

theorem norm_b22VaughanLambdaFactor_le_log (V v : ℕ) :
    ‖b22VaughanLambdaFactor V v‖ ≤ Real.log (v : ℝ) := by
  rw [b22VaughanLambdaFactor_apply]
  split_ifs
  · change ‖ArithmeticFunction.vonMangoldt v‖ ≤ Real.log (v : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa only [norm_zero] using Real.log_natCast_nonneg v

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

/-- A product of two positive factors has at most as many presentations as
positive divisors, even when the two factors have separately restricted supports. -/
theorem card_productRows_le_divisorCount (A U : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u) (x : ℕ) :
    ((A ×ˢ U).filter fun r => r.1 * r.2 = x).card ≤ natDivisorCount x := by
  let R := (A ×ˢ U).filter fun r => r.1 * r.2 = x
  have hMap : Set.MapsTo Prod.fst (↑R : Set (ℕ × ℕ)) (↑x.divisors : Set ℕ) := by
    intro p hp
    obtain ⟨hp, hpEq⟩ := mem_filter.mp (show p ∈ R from hp)
    obtain ⟨ha, hu⟩ := mem_product.mp hp
    have hpos : 0 < x := hpEq ▸ Nat.mul_pos (hA _ ha) (hU _ hu)
    exact Nat.mem_divisors.mpr ⟨⟨p.2, hpEq.symm⟩, hpos.ne'⟩
  have hInj : Set.InjOn Prod.fst (↑R : Set (ℕ × ℕ)) := by
    intro p hp r hr h
    obtain ⟨hp, hpEq⟩ := mem_filter.mp (show p ∈ R from hp)
    have hrEq := (mem_filter.mp (show r ∈ R from hr)).2
    have hmul : p.1 * p.2 = p.1 * r.2 := hpEq.trans (hrEq.symm.trans (by rw [h]))
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (hA _ (mem_product.mp hp).1) hmul)
  exact card_le_card_of_injOn Prod.fst hMap hInj

/-- Dividing each row weight by the divisor count pays all repeated products. -/
theorem sum_productRows_div_count_le {A U W : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hU : ∀ u ∈ U, 0 < u)
    (hW : ∀ a ∈ A, ∀ u ∈ U, a * u ∈ W)
    (f : ℕ → ℝ) (hf : ∀ x ∈ W, 0 ≤ f x) :
    (∑ a ∈ A, ∑ u ∈ U, f (a * u) / (natDivisorCount (a * u) : ℝ)) ≤ ∑ x ∈ W, f x := by
  let R := A ×ˢ U
  let product (r : ℕ × ℕ) := r.1 * r.2
  have hMaps : ∀ r ∈ R, product r ∈ W := by
    intro r hr
    obtain ⟨ha, hu⟩ := mem_product.mp hr
    exact hW _ ha _ hu
  calc
    _ = ∑ r ∈ R, f (product r) / (natDivisorCount (product r) : ℝ) := by
      simp only [R, product, sum_product]
    _ = ∑ x ∈ W, ∑ r ∈ R.filter (fun r => product r = x), f x / (natDivisorCount x : ℝ) := by
      rw [← sum_fiberwise_of_maps_to hMaps]
      refine sum_congr rfl fun x _ => sum_congr rfl fun r hr => ?_
      rw [(mem_filter.mp hr).2]
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      have hCard : ((R.filter fun r => product r = x).card : ℝ) ≤ (natDivisorCount x : ℝ) := by
        exact_mod_cast card_productRows_le_divisorCount A U hA hU x
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hCard (div_nonneg (hf _ hx) (Nat.cast_nonneg _))).trans ?_
      by_cases h0 : natDivisorCount x = 0
      · simpa [h0] using hf x hx
      · have hτ : (natDivisorCount x : ℝ) ≠ 0 := by exact_mod_cast h0
        calc
          _ = (f x * (natDivisorCount x : ℝ)) / (natDivisorCount x : ℝ) := by
            rw [← mul_div_assoc, mul_comm (natDivisorCount x : ℝ) (f x)]
          _ ≤ f x := by rw [mul_div_assoc, div_self hτ, mul_one]

/-- Cauchy–Schwarz with the same positive weight in the first norm and
in the denominator of the second norm. -/
theorem norm_sum_mul_sq_le_weighted {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, f i * g i‖ ^ 2 ≤
      (∑ i ∈ S, w i * ‖f i‖ ^ 2) * ∑ i ∈ S, ‖g i‖ ^ 2 / w i := by
  let F (i : ι) := Real.sqrt (w i) * ‖f i‖
  let G (i : ι) := ‖g i‖ / Real.sqrt (w i)
  have hFG (i : ι) (hi : i ∈ S) : F i * G i = ‖f i * g i‖ := by
    have hs : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.2 (hw i hi)).ne'
    rw [norm_mul]
    dsimp [F, G]
    field_simp
  have hF (i : ι) (hi : i ∈ S) : (F i) ^ 2 = w i * ‖f i‖ ^ 2 := by
    dsimp [F]
    rw [mul_pow, Real.sq_sqrt (hw i hi).le]
  have hG (i : ι) (hi : i ∈ S) : (G i) ^ 2 = ‖g i‖ ^ 2 / w i := by
    dsimp [G]
    rw [div_pow, Real.sq_sqrt (hw i hi).le]
  calc
    _ ≤ (∑ i ∈ S, ‖f i * g i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ S, F i * G i) ^ 2 := by rw [sum_congr rfl hFG]
    _ ≤ (∑ i ∈ S, (F i) ^ 2) * ∑ i ∈ S, (G i) ^ 2 := sum_mul_sq_le_sq_mul_sq S F G
    _ = _ := by rw [sum_congr rfl hF, sum_congr rfl hG]

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

namespace B22SeparatedMeanSquareProof

/-- A rational approximation of quality `q⁻²` separates all phases whose
frequencies differ by a nonzero integer of absolute value at most `q/2`. -/
theorem rationalApprox_difference_abs_ge {α : ℝ} {a q h k : ℤ}
    (hq : 0 < q) (hCoprime : IsCoprime q a) (hh : h ≠ 0) (hHalf : 2 * |h| ≤ q)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - (k : ℝ)| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : h.natAbs < q.natAbs := by
    have h : (h.natAbs : ℤ) < (q.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hq]
      have h0 := abs_nonneg h
      omega
    exact_mod_cast h
  have hDet : a * h - k * q ≠ 0 := by
    intro hzero
    have hdiv : q ∣ a * h := ⟨k, (sub_eq_zero.mp hzero).trans (mul_comm _ _)⟩
    exact hh (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hCoprime.dvd_of_dvd_mul_left hdiv) hsmall)
  have hDetOne : (1 : ℝ) ≤ |((a * h - k * q : ℤ) : ℝ)| := by
    have hInt : (1 : ℤ) ≤ |a * h - k * q| := by
      have hPos := abs_pos.mpr hDet
      omega
    exact_mod_cast hInt
  have hRational : 1 / (q : ℝ) ≤ |(a : ℝ) / q * (h : ℝ) - (k : ℝ)| := by
    rw [show (a : ℝ) / q * (h : ℝ) - (k : ℝ) =
        ((a * h - k * q : ℤ) : ℝ) / q by push_cast; field_simp,
      abs_div, abs_of_pos hq']
    exact div_le_div_of_nonneg_right hDetOne hq'.le
  have hhHalf : |(h : ℝ)| ≤ (q : ℝ) / 2 := by
    have h : 2 * |(h : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hHalf
    linarith
  have hError : |(α - (a : ℝ) / q) * (h : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) :=
        mul_le_mul hApprox hhHalf (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hTriangle := abs_sub_abs_le_abs_sub ((a : ℝ) / q * h - k) (α * h - k)
  rw [show ((a : ℝ) / q * h - k) - (α * h - k) = -((α - (a : ℝ) / q) * h) by ring,
    abs_neg] at hTriangle
  have hSplit : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
    field_simp
    norm_num
  linarith only [hRational, hError, hTriangle, hSplit]

/-- Label the fractional phase by its interval of length `1 / (2*q)`. -/
noncomputable def arcSpacingLabel (q : ℕ) (α : ℝ) (h : ℤ) : ℕ :=
  ⌊2 * (q : ℝ) * Int.fract (α * (h : ℝ))⌋₊

theorem arcSpacingLabel_lt {q : ℕ} (hq : 0 < q) (α : ℝ) (h : ℤ) :
    arcSpacingLabel q α h < 2 * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold arcSpacingLabel
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).2
  push_cast
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (α * (h : ℝ)))
    (show (0 : ℝ) < 2 * q by positivity)

/-- A short frequency block occupies each fractional-phase interval at most once. -/
theorem arcSpacingLabel_injOn {q : ℕ} (hq : 0 < q) {a : ℤ} {α : ℝ} (S : Set ℤ)
    (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    Set.InjOn (arcSpacingLabel q α) S := by
  intro x hx y hy heq
  by_contra hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let s : ℝ := 2 * (q : ℝ) * Int.fract (α * (x : ℝ))
  let t : ℝ := 2 * (q : ℝ) * Int.fract (α * (y : ℝ))
  have hEqNat : ⌊s⌋₊ = ⌊t⌋₊ := heq
  have hEq : (⌊s⌋₊ : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast hEqNat
  have hs : 0 ≤ s := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hClose : |s - t| < 1 := abs_lt.mpr
    ⟨by linarith [Nat.floor_le hs, Nat.lt_floor_add_one t],
     by linarith [Nat.floor_le ht, Nat.lt_floor_add_one s]⟩
  change |2 * (q : ℝ) * Int.fract (α * ↑x) - 2 * (q : ℝ) * Int.fract (α * ↑y)| < 1 at hClose
  rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * q by positivity)] at hClose
  have hd : |Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ))| < 1 / (2 * (q : ℝ)) :=
    (lt_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hClose)
  have hFrac : Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ)) =
      α * ((x - y : ℤ) : ℝ) -
        ((⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  have hFar := rationalApprox_difference_abs_ge
    (k := ⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋) (by exact_mod_cast hq) hCoprime
    (sub_ne_zero.mpr hne) (hDiameter x hx y hy)
    (by simpa only [Int.cast_natCast] using hApprox)
  rw [← hFrac] at hFar
  exact hd.not_ge hFar

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The geometric-sum majorant, with the value at an integral phase set to
the length of the summation interval. -/
def cappedPhaseInverse (A θ : ℝ) : ℝ :=
  let d := min (Int.fract θ) (1 - Int.fract θ)
  if d = 0 then A else min A d⁻¹

private def arcSlotWeight (q : ℕ) (A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ j + 1 = 2 * q then A
  else 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((2 * q - (j + 1) : ℕ) : ℝ)⁻¹)

private theorem arcSlotWeight_nonneg (q : ℕ) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ arcSlotWeight q A j := by
  unfold arcSlotWeight
  split
  · exact hA
  · positivity

private theorem cappedPhaseInverse_le_arcSlotWeight {q : ℕ} (hq : 0 < q)
    (A α : ℝ) (h : ℤ) :
    cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A (arcSpacingLabel q α h) := by
  let j := arcSpacingLabel q α h
  let m := 2 * q - (j + 1)
  let z := Int.fract (α * (h : ℝ))
  let scale : ℝ := 2 * (q : ℝ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hJ := arcSpacingLabel_lt hq α h
  change cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A j
  by_cases he : j = 0 ∨ j + 1 = 2 * q
  · rw [arcSlotWeight, ite_eq_left he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤ A
    split
    · exact le_rfl
    · exact min_le_left _ _
  · have hj : 0 < j := Nat.pos_of_ne_zero (not_or.mp he).1
    have hm : 0 < m := by dsimp [m]; omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hLow : (j : ℝ) ≤ scale * z :=
      Nat.floor_le (mul_nonneg hScale.le (Int.fract_nonneg _))
    have hHigh : scale * z < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLo : (j : ℝ) / scale ≤ z := (div_le_iff₀ hScale).2 (by linarith)
    have hHi : (m : ℝ) / scale ≤ 1 - z := by
      have hCast : (m : ℝ) = scale - ((j : ℝ) + 1) := by
        dsimp [m, scale]
        rw [Nat.cast_sub (Nat.succ_le_of_lt hJ)]
        push_cast
        ring
      exact (div_le_iff₀ hScale).2 (by linarith only [hCast, hHigh])
    have hz : 0 < z := (div_pos hjR hScale).trans_le hLo
    have hz' : 0 < 1 - z := (div_pos hmR hScale).trans_le hHi
    have hd : 0 < min z (1 - z) := lt_min hz hz'
    rw [arcSlotWeight, ite_eq_right he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤
      scale * ((j : ℝ)⁻¹ + (m : ℝ)⁻¹)
    rw [ite_eq_right hd.ne']
    refine (min_le_right _ _).trans ?_
    rcases le_total z (1 - z) with hle | hle
    · rw [min_eq_left hle]
      calc
        _ ≤ ((j : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hjR hScale) hLo
        _ = scale * (j : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hScale.le
    · rw [min_eq_right hle]
      calc
        _ ≤ ((m : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hmR hScale) hHi
        _ = scale * (m : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hScale.le

private theorem sum_arcSlotWeight (q : ℕ) (hq : 0 < q) (A : ℝ) :
    ∑ j ∈ range (2 * q), arcSlotWeight q A j =
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let d := 2 * q - 1
  let inner := Icc 1 (d - 1)
  have hRange : range (2 * q) = insert 0 (insert d inner) := by
    ext j
    simp only [mem_range, mem_insert, inner, mem_Icc, d]
    omega
  have hd0 : 0 < d := by dsimp [d]; omega
  have hz : 0 ∉ insert d inner := by simp [hd0.ne, inner]
  have hdin : d ∉ inner := by
    intro hd
    have h := (mem_Icc.mp hd).2
    omega
  have hLast : d + 1 = 2 * q := by dsimp [d]; omega
  have hW (j : ℕ) (hj : j ∈ inner) :
      arcSlotWeight q A j = 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((d - j : ℕ) : ℝ)⁻¹) := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have h0 : j ≠ 0 := by omega
    have hend : j + 1 ≠ 2 * q := by omega
    have hSub : 2 * q - (j + 1) = d - j := by dsimp [d]; omega
    simp only [arcSlotWeight, h0, hend, or_self, ite_false, hSub]
  have hMirror : ∑ j ∈ inner, ((d - j : ℕ) : ℝ)⁻¹ = ∑ j ∈ inner, (j : ℝ)⁻¹ := by
    refine sum_bij (fun j _ => d - j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj heq
      have hi' := (mem_Icc.mp hi).2
      have hj' := (mem_Icc.mp hj).2
      omega
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact ⟨d - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hH : (∑ j ∈ inner, (j : ℝ)⁻¹) = (harmonic (2 * q - 2) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [show 2 * q - 2 = d - 1 by dsimp [d]; omega]
  rw [hRange, sum_insert hz, sum_insert hdin,
    show arcSlotWeight q A 0 = A by simp [arcSlotWeight],
    show arcSlotWeight q A d = A by simp [arcSlotWeight, hLast],
    sum_congr rfl hW, ← mul_sum, sum_add_distrib, hMirror, hH]
  ring

/-- The one-block harmonic estimate used on the common deep arcs. -/
theorem cappedPhaseInverse_sum_le_of_rationalApprox {q : ℕ} (hq : 0 < q) {a : ℤ} {α A : ℝ}
    (hA : 0 ≤ A) (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    ∑ h ∈ S, cappedPhaseInverse A (α * (h : ℝ)) ≤
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : S.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ S, arcSlotWeight q A (label x) :=
      sum_le_sum fun x _ => cappedPhaseInverse_le_arcSlotWeight hq A α x
    _ = ∑ j ∈ S.image label, arcSlotWeight q A j :=
      (sum_image (fun _ hi _ hj h => hInj hi hj h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q A j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q hA j
    _ = _ := sum_arcSlotWeight q hq A

/-- The two slots touching zero and one in the fractional-part grid. -/
abbrev arcEndpointSlot (q : ℕ) (α : ℝ) (x : ℤ) : Prop :=
  arcSpacingLabel q α x = 0 ∨ arcSpacingLabel q α x + 1 = 2 * q

/-- Each endpoint slot contains at most one row in a single rational block. -/
theorem arcEndpointSlot_count_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (S.filter (arcEndpointSlot q α)).card ≤ 2 := by
  let T := S.filter (arcEndpointSlot q α)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ ({0, 2 * q - 1} : Finset ℕ) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain h | h := (mem_filter.mp hx).2
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by change arcSpacingLabel q α x = 2 * q - 1; omega)))
  calc
    _ = (T.image label).card :=
      (card_image_of_injOn (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ({0, 2 * q - 1} : Finset ℕ).card := card_le_card hSub
    _ ≤ 2 := by simpa only [card_singleton] using (card_insert_le (s := {2 * q - 1}) (a := 0))

/-- Off the two endpoint slots, the reciprocal-phase budget is independent
of the original length cutoff. -/
theorem cappedPhaseInverse_sum_away_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α A : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (∑ x ∈ S.filter (fun x => ¬arcEndpointSlot q α x), cappedPhaseInverse A (α * (x : ℝ))) ≤
      4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let T := S.filter (fun x => ¬arcEndpointSlot q α x)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ T, arcSlotWeight q 0 (label x) := by
      refine sum_le_sum fun x hx => ?_
      have hOff := (mem_filter.mp hx).2
      have hMajor := cappedPhaseInverse_le_arcSlotWeight hq A α x
      simpa only [label, arcSlotWeight, ite_eq_right hOff] using hMajor
    _ = ∑ j ∈ T.image label, arcSlotWeight q 0 j :=
      (sum_image (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q 0 j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q le_rfl j
    _ = _ := by simpa only [mul_zero, zero_add] using sum_arcSlotWeight q hq 0

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

noncomputable section

private theorem norm_phase_eq_one (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_intCast (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
    (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_fract (θ : ℝ) : phase θ = phase (Int.fract θ) := by
  have hθ : (⌊θ⌋ : ℝ) + Int.fract θ = θ := by unfold Int.fract; ring
  calc
    _ = phase ((⌊θ⌋ : ℝ) + Int.fract θ) := congrArg phase hθ.symm
    _ = _ := by rw [← phase_add, phase_intCast, one_mul]

private theorem phase_chord_lower (θ : ℝ) :
    4 * min (Int.fract θ) (1 - Int.fract θ) ≤ ‖phase θ - 1‖ := by
  let z := Int.fract θ
  let d := min z (1 - z)
  have hz : 0 ≤ z := Int.fract_nonneg _
  have hz' : z < 1 := Int.fract_lt_one _
  have hd : 0 ≤ d := le_min hz (by linarith)
  have hd' : d ≤ 1 / 2 := by
    have h1 : d ≤ z := min_le_left _ _
    have h2 : d ≤ 1 - z := min_le_right _ _
    linarith only [h1, h2]
  have hp : Real.pi * d ≤ Real.pi / 2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd' Real.pi_pos.le
  have hSin : 2 * d ≤ Real.sin (Real.pi * d) := by
    calc
      _ = 2 / Real.pi * (Real.pi * d) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd) hp
  have hSymm : Real.sin (Real.pi * z) = Real.sin (Real.pi * d) := by
    rcases le_total z (1 - z) with hzL | hzR
    · simp only [d, min_eq_left hzL]
    · rw [show d = 1 - z from min_eq_right hzR, mul_sub, mul_one, Real.sin_pi_sub]
  have hPhase : phase z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold phase
    rw [mul_comm]
  have hSin0 : 0 ≤ Real.sin (Real.pi * d) := by linarith only [hSin, hd]
  change 4 * d ≤ ‖phase θ - 1‖
  rw [phase_fract, show Int.fract θ = z from rfl, hPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * z) / 2 = Real.pi * z by ring, hSymm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hSin0)]
  linarith only [hSin]

/-- A genuine phase sum on an interval is controlled by its capped reciprocal
distance from the integers. -/
theorem norm_phase_Ico_sum_le_cappedInverse (a b : ℕ) (hab : a ≤ b) (θ : ℝ) :
    ‖∑ j ∈ Ico a b, phase ((j : ℝ) * θ)‖ ≤ cappedPhaseInverse (↑(b - a) : ℝ) θ := by
  let z := phase θ
  let G := ∑ j ∈ Ico a b, z ^ j
  let d := min (Int.fract θ) (1 - Int.fract θ)
  have hz : ‖z‖ = 1 := norm_phase_eq_one θ
  have hPow (j : ℕ) : phase ((j : ℝ) * θ) = z ^ j := by
    induction j with
    | zero => simp [phase]
    | succ j ih => rw [Nat.cast_succ, add_mul, ← phase_add, ih, one_mul, pow_succ]
  simp_rw [hPow]
  change ‖G‖ ≤ if d = 0 then (↑(b - a) : ℝ) else min (↑(b - a) : ℝ) d⁻¹
  have hLength : ‖G‖ ≤ (↑(b - a) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz, Nat.card_Ico]
  by_cases hd : d = 0
  · simpa only [hd, ite_true] using hLength
  · have hd0 : 0 < d := lt_of_le_of_ne
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one θ).le)) (fun h => hd h.symm)
    rw [ite_eq_right hd]
    refine le_min hLength ?_
    have hGeo : ‖G‖ * ‖z - 1‖ ≤ 2 := by
      dsimp only [G]
      rw [← norm_mul, geom_sum_Ico_mul _ hab]
      exact (norm_sub_le _ _).trans_eq (by simp [norm_pow, hz]; norm_num)
    have hChord : 4 * d ≤ ‖z - 1‖ := phase_chord_lower θ
    have hMult := (mul_le_mul_of_nonneg_left hChord (norm_nonneg G)).trans hGeo
    rw [← one_div]
    exact (le_div_iff₀ hd0).2 (by linarith only [hMult])

end

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end

section

open Finset

namespace B22SeparatedMeanSquareProof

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

end B22SeparatedMeanSquareProof

end
