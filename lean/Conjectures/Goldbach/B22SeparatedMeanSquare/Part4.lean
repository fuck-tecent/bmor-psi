import Conjectures.Goldbach.B22SeparatedMeanSquare.Part3

section

open Finset

namespace B22SeparatedMeanSquareProof

noncomputable section

private theorem b22GatedBoxSum_le_restrictedEnergy (X : ℕ) (T : Finset (Fin 4 → DyadicCell))
    (z : ℕ → ℂ) (α : ℝ) :
    (∑ C ∈ T, ‖atomFourierSeries (b22BoxAtoms (2 * X) C)
      (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short) α‖ ^ 2) ≤
      b22RestrictedAtomBoxEnergy (2 * X) (b22VaughanShortRange X)
        (T.image fun C => C 0) (T.image fun C => C 2) (T.image fun C => (C 1, C 3)) z lambda α := by
  classical
  let key (C : Fin 4 → DyadicCell) : DyadicCell × (DyadicCell × (DyadicCell × DyadicCell)) :=
    (C 0, C 2, C 1, C 3)
  let W (t : DyadicCell × (DyadicCell × (DyadicCell × DyadicCell))) : ℝ :=
    ‖atomFourierSeries ((b22BoxAtoms (2 * X) ![t.1, t.2.2.1, t.2.1, t.2.2.2]).filter
      (fun r => r.short ∈ b22VaughanShortRange X)) (fun r => (r.weight lambda : ℂ) * z r.short) α‖ ^ 2
  have hInj : Set.InjOn key (↑T : Set (Fin 4 → DyadicCell)) := by
    intro C _ E _ h
    funext i
    fin_cases i
    · exact congrArg (fun t => t.1) h
    · exact congrArg (fun t => t.2.2.1) h
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => t.2.2.2) h
  have hSub : T.image key ⊆ (T.image fun C => C 0) ×ˢ
      ((T.image fun C => C 2) ×ˢ (T.image fun C => (C 1, C 3))) := by
    intro t ht
    obtain ⟨C, hC, rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨mem_image_of_mem _ hC,
      mem_product.mpr ⟨mem_image_of_mem _ hC, mem_image_of_mem _ hC⟩⟩
  calc
    _ = ∑ t ∈ T.image key, W t := by
      rw [sum_image hInj]
      refine sum_congr rfl fun C _ => ?_
      have hC : ![C 0, C 1, C 2, C 3] = C := by
        funext i
        fin_cases i <;> rfl
      simpa only [W, key, hC] using congrArg (fun a : ℂ => ‖a‖ ^ 2)
        (b22AtomSeries_gatedShort_eq X (b22BoxAtoms (2 * X) C) (fun _ => lambda) z α)
    _ ≤ ∑ t ∈ (T.image fun C => C 0) ×ˢ
        ((T.image fun C => C 2) ×ˢ (T.image fun C => (C 1, C 3))), W t :=
      sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => sq_nonneg _)
    _ = _ := by simp only [b22RestrictedAtomBoxEnergy, sum_product, W]

/-- On each choice of the four box levels the short-band budget applies to
the same atom series that produces the exact original Fourier coefficient. -/
theorem eventually_b22GatedShortBoxes_fixedLevel_le :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∈ b22CommonDeepArcs X →
      ∀ (T : Finset (Fin 4 → DyadicCell)) (z : ℕ → ℂ),
        (∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) →
        (∀ C ∈ T, ∀ E ∈ T, ∀ i, (C i).1 = (E i).1) →
        (∑ C ∈ T, ‖atomFourierSeries (b22BoxAtoms (2 * X) C)
          (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short) α‖ ^ 2) ≤
          b22VaughanShortBandBudget X := by
  classical
  filter_upwards [eventually_b22VaughanShortBand_lambda_le] with X hBand
  intro α hα hDeep T z hz hT
  refine (b22GatedBoxSum_le_restrictedEnergy X T z α).trans ?_
  refine hBand α hα hDeep _ _ _ z hz ?_ ?_ ?_
  · rintro S hS D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
    exact hT C hC E hE 0
  · rintro S hS D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
    exact hT C hC E hE 2
  · rintro S hS D hD
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hS
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hD
    exact ⟨hT C hC E hE 1, hT C hC E hE 3⟩

/-- A single pointwise budget over all ambient boxes, keeping the original
von Mangoldt weights and the common short support. -/
theorem eventually_b22GatedShortBoxes_le :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∈ b22CommonDeepArcs X →
      ∀ z : ℕ → ℂ, (∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) →
        (∑ C ∈ dyadicRectangles (fun _ : Fin 4 => b22BoxDepth (2 * X)),
          ‖atomFourierSeries (b22BoxAtoms (2 * X) C)
            (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short) α‖ ^ 2) ≤
          (↑(b22BoxDepth (2 * X) + 1) : ℝ) ^ 4 * b22VaughanShortBandBudget X := by
  filter_upwards [eventually_b22GatedShortBoxes_fixedLevel_le] with X hLevels
  intro α hα hDeep z hz
  simpa only [nsmul_eq_mul, Nat.cast_pow, Fintype.card_fin] using
    (dyadicRectangles_sum_le_of_levelBudget (b22BoxDepth (2 * X))
      (fun C : Fin 4 → DyadicCell => ‖atomFourierSeries (b22BoxAtoms (2 * X) C)
        (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short) α‖ ^ 2)
      (b22VaughanShortBandBudget X) (fun T _ hT => hLevels α hα hDeep T z hz hT))

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory AddCircle

namespace B22SeparatedMeanSquareProof

noncomputable section

private def zeroAtom : Atom := ⟨0, 0, 0⟩

private theorem atomFourierSeries_zeroAtom (x : ℝ) :
    atomFourierSeries {zeroAtom} (fun _ => 1) x = 1 := by
  simp [atomFourierSeries, zeroAtom, Atom.physical, mode, phase]

private theorem kernel_univ_eq (k : ℤ) :
    kernel Set.univ k = if k = 0 then 1 else 0 := by
  let this : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hMode (x : ℝ) : fourier k (x : AddCircle (1 : ℝ)) = mode k x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  have hCoeff : fourierCoeff (fourier (T := (1 : ℝ)) k) 0 = kernel Set.univ k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, kernel, Set.indicator_univ]
    simp only [zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simpa using hMode x
  rw [← hCoeff, fourierCoeff_fourier]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- The ordinary Fourier coefficient groups exactly the atoms of the same frequency. -/
theorem fourierCoeffOn_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (k : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A.filter (fun r => (r.physical : ℤ) = k), w r := by
  have h := fourierCoeffOn_atomFourierProduct (s := Set.univ) MeasurableSet.univ k
    A {zeroAtom} w (fun _ => 1)
  have hSeries : fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A, w r * kernel Set.univ ((r.physical : ℤ) - k) := by
    simp only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one, sum_singleton] at h
    simpa only [Atom.physical, zeroAtom, Nat.cast_zero, add_zero] using h
  rw [hSeries, sum_filter]
  exact sum_congr rfl fun r _ => by simp [kernel_univ_eq, sub_eq_zero, mul_ite]

theorem memLp_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    MemLp (atomFourierSeries A w) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  simpa only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one] using
    memLp_atomFourierProduct (s := Set.univ) MeasurableSet.univ A {zeroAtom} w (fun _ => 1)

theorem intervalIntegrable_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    IntervalIntegrable (fun x => ‖atomFourierSeries A w x‖ ^ 2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    ((memLp_atomFourierSeries A w).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

/-- Parseval for an atom series supported on frequencies from zero to M. -/
theorem integral_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (M : ℕ)
    (hSupport : ∀ r ∈ A, r.physical ≤ M) :
    (∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2) =
      ∑ m ∈ range (M + 1), ‖∑ r ∈ A.filter (fun r => r.physical = m), w r‖ ^ 2 := by
  have hP := tsum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (memLp_atomFourierSeries A w)
  have hP' : (∑' k : ℤ, ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      (atomFourierSeries A w) k‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2 := by
    simpa only [sub_zero, inv_one, one_smul] using hP
  let T := (range (M + 1)).image (fun m : ℕ => (m : ℤ))
  rw [← hP', tsum_eq_sum (s := T)]
  · dsimp only [T]
    rw [sum_image]
    · refine sum_congr rfl fun m _ => ?_
      simpa only [Int.natCast_inj] using congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (fourierCoeffOn_atomFourierSeries A w (m : ℤ))
    · intro i _ j _ h
      change (i : ℤ) = (j : ℤ) at h
      exact_mod_cast h
  · intro k hk
    rw [fourierCoeffOn_atomFourierSeries]
    have hEmpty : A.filter (fun r => (r.physical : ℤ) = k) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => hk ?_
      obtain ⟨hr, hrk⟩ := mem_filter.mp hr
      exact mem_image.mpr ⟨r.physical, mem_range.mpr (Nat.lt_succ_of_le (hSupport r hr)), hrk⟩
    simp [hEmpty]

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory

namespace B22SeparatedMeanSquareProof

noncomputable section

private theorem b22AmbientAtoms_physical_le {M : ℕ} {r : Atom} (hr : r ∈ b22AmbientAtoms M) :
    r.physical ≤ M := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hr).1)

private theorem b22AmbientFiber_card_le (M m : ℕ) :
    ((b22AmbientAtoms M).filter fun r => r.physical = m).card ≤ natDivisorCount m ^ 2 := by
  let S := (b22AmbientAtoms M).filter fun r => r.physical = m
  let T := m.divisors ×ˢ m.divisors
  let index (r : Atom) := (r.short, r.divisor)
  have hMap : Set.MapsTo index (↑S : Set Atom) (↑T : Set (ℕ × ℕ)) := by
    intro r hr
    obtain ⟨hr, heq⟩ := mem_filter.mp (show r ∈ S from hr)
    obtain ⟨ha, hd⟩ := mem_sigma.mp (mem_sigma.mp hr).2
    have ha' := Nat.mem_divisors.mp ha
    have hd' := Nat.mem_divisors.mp hd
    have hShort : r.short ∈ r.physical.divisors := ha
    have hDivisor : r.divisor ∈ r.physical.divisors :=
      Nat.mem_divisors.mpr ⟨hd'.1.trans ha'.1, ha'.2⟩
    rw [heq] at hShort hDivisor
    exact mem_product.mpr ⟨hShort, hDivisor⟩
  have hInj : Set.InjOn index (↑S : Set Atom) := by
    rintro ⟨x, a, d⟩ hr ⟨y, a', d'⟩ ht h
    have hx : x = m := (mem_filter.mp (show ⟨x, a, d⟩ ∈ S from hr)).2
    have hy : y = m := (mem_filter.mp (show ⟨y, a', d'⟩ ∈ S from ht)).2
    have hp : (a, d) = (a', d') := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    rw [hx, hy]
  have h := card_le_card_of_injOn index hMap hInj
  simpa only [S, T, card_product, natDivisorCount, pow_two] using h

/-- The original Möbius and von Mangoldt atom weight, with a short phase of norm at most one. -/
theorem norm_b22LambdaAtom_le_log {M : ℕ} {r : Atom} (hr : r ∈ b22AmbientAtoms M)
    (z : ℕ → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1) :
    ‖(r.weight lambda : ℂ) * z r.short‖ ≤ Real.log (M : ℝ) := by
  have ha : r.short ∈ r.physical.divisors := (mem_sigma.mp (mem_sigma.mp hr).2).1
  obtain ⟨haDvd, hm0⟩ := Nat.mem_divisors.mp ha
  have hm := Nat.pos_of_ne_zero hm0
  have hLong : 0 < r.long := Nat.div_pos (Nat.le_of_dvd hm haDvd) (Nat.pos_of_dvd_of_pos haDvd hm)
  have hLongM : r.long ≤ M := (Nat.div_le_self _ _).trans (b22AmbientAtoms_physical_le hr)
  have hMu : |mu r.divisor| ≤ 1 := by
    unfold mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r.divisor))
  have hLam : 0 ≤ lambda r.long := ArithmeticFunction.vonMangoldt_nonneg
  calc
    _ = (|mu r.divisor| * lambda r.long) * ‖z r.short‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Atom.weight, abs_mul, abs_neg, abs_of_nonneg hLam]
    _ ≤ (|mu r.divisor| * lambda r.long) * 1 :=
      mul_le_mul_of_nonneg_left (hz r.short) (mul_nonneg (abs_nonneg _) hLam)
    _ ≤ lambda r.long := by
      rw [mul_one]
      exact (mul_le_mul_of_nonneg_right hMu hLam).trans_eq (one_mul _)
    _ ≤ Real.log (r.long : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ _ := Real.log_le_log (by exact_mod_cast hLong) (by exact_mod_cast hLongM)

private theorem sum_sq_norm_b22Fiber_le {ι : Type*} (I : Finset ι) (A : ι → Finset Atom)
    (w : Atom → ℂ) {B : ℝ} (hB : 0 ≤ B) (M m : ℕ)
    (hSupport : ∀ i ∈ I, A i ⊆ b22AmbientAtoms M)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hWeight : ∀ r ∈ b22AmbientAtoms M, ‖w r‖ ≤ B) :
    (∑ i ∈ I, ‖∑ r ∈ (A i).filter (fun r => r.physical = m), w r‖ ^ 2) ≤
      B ^ 2 * (natDivisorCount m : ℝ) ^ 4 := by
  classical
  let S (i : ι) := (A i).filter fun r => r.physical = m
  let v (i : ι) := ‖∑ r ∈ S i, w r‖
  have hPair : (↑I : Set ι).PairwiseDisjoint S := by
    intro i hi j hj hne
    refine Finset.disjoint_left.mpr fun r hri hrj => ?_
    exact Finset.disjoint_left.mp (hDisjoint i hi j hj hne) (mem_filter.mp hri).1 (mem_filter.mp hrj).1
  have hCover : I.biUnion S ⊆ (b22AmbientAtoms M).filter (fun r => r.physical = m) := by
    intro r hr
    obtain ⟨i, hi, hs⟩ := mem_biUnion.mp hr
    obtain ⟨hri, hrm⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hSupport i hi hri, hrm⟩
  have hCard : ((I.biUnion S).card : ℝ) ≤ (natDivisorCount m : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card hCover).trans (b22AmbientFiber_card_le M m)
  have hNorm : (∑ i ∈ I, v i) ≤ B * (natDivisorCount m : ℝ) ^ 2 := calc
    _ ≤ ∑ i ∈ I, ∑ r ∈ S i, ‖w r‖ := sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ r ∈ I.biUnion S, ‖w r‖ := (sum_biUnion hPair).symm
    _ ≤ ∑ _r ∈ I.biUnion S, B := sum_le_sum fun r hr => hWeight r (mem_filter.mp (hCover hr)).1
    _ = ((I.biUnion S).card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hCard hB).trans_eq (mul_comm _ _)
  have hSq : (∑ i ∈ I, v i ^ 2) ≤ (∑ i ∈ I, v i) ^ 2 := by
    rw [pow_two, sum_mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [pow_two]
    exact single_le_sum (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi
  calc
    _ ≤ (∑ i ∈ I, v i) ^ 2 := hSq
    _ ≤ (B * (natDivisorCount m : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hNorm 2
    _ = _ := by rw [mul_pow, ← pow_mul]

/-- The full-period energy of any disjoint collection of original atom sets. -/
theorem sum_integral_sq_norm_b22Atoms_le {ι : Type*} (I : Finset ι) (A : ι → Finset Atom)
    (w : Atom → ℂ) {B : ℝ} (hB : 0 ≤ B) (M : ℕ) (hM : 1 ≤ M)
    (hSupport : ∀ i ∈ I, A i ⊆ b22AmbientAtoms M)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hWeight : ∀ r ∈ b22AmbientAtoms M, ‖w r‖ ≤ B) :
    (∑ i ∈ I, ∫ x in (0 : ℝ)..1, ‖atomFourierSeries (A i) w x‖ ^ 2) ≤
      B ^ 2 * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 15) := by
  have hSubset : Icc 1 M ⊆ range (M + 1) := fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
  calc
    _ = ∑ m ∈ range (M + 1), ∑ i ∈ I, ‖∑ r ∈ (A i).filter (fun r => r.physical = m), w r‖ ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => integral_sq_norm_atomFourierSeries (A i) w M
        (fun r hr => b22AmbientAtoms_physical_le (hSupport i hi hr))
    _ ≤ ∑ m ∈ range (M + 1), B ^ 2 * (natDivisorCount m : ℝ) ^ 4 :=
      sum_le_sum fun m _ => sum_sq_norm_b22Fiber_le I A w hB M m hSupport hDisjoint hWeight
    _ = B ^ 2 * ∑ m ∈ Icc 1 M, (natDivisorCount m : ℝ) ^ 4 := by
      rw [mul_sum]
      symm
      refine sum_subset hSubset fun m hm hm' => ?_
      have hz : m = 0 := by
        have hle := Nat.le_of_lt_succ (mem_range.mp hm)
        by_contra hne
        exact hm' (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, hle⟩)
      simp [hz, natDivisorCount]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa using divisorMoment_le M 4 hM) (sq_nonneg B)

/-- The mean-square budget for the original von Mangoldt weights on disjoint boxes. -/
theorem sum_integral_sq_norm_b22LambdaAtoms_le {ι : Type*} (I : Finset ι) (A : ι → Finset Atom)
    (M : ℕ) (hM : 1 ≤ M) (z : ℕ → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hSupport : ∀ i ∈ I, A i ⊆ b22AmbientAtoms M)
    (hDisjoint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) :
    (∑ i ∈ I, ∫ x in (0 : ℝ)..1,
      ‖atomFourierSeries (A i) (fun r => (r.weight lambda : ℂ) * z r.short) x‖ ^ 2) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 17 := by
  let L := 1 + Real.log (M : ℝ)
  have hLog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hLogL : Real.log (M : ℝ) ≤ L := by dsimp [L]; linarith
  have hL : 0 ≤ L := hLog.trans hLogL
  refine (sum_integral_sq_norm_b22Atoms_le I A _ hLog M hM hSupport hDisjoint
    (fun r hr => norm_b22LambdaAtom_le_log hr z hz)).trans ?_
  calc
    _ ≤ L ^ 2 * ((M : ℝ) * L ^ 15) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLog hLogL _) (by positivity)
    _ = (M : ℝ) * (L ^ 2 * L ^ 15) := by ring
    _ = _ := by rw [← pow_add]

/-- Fixed coordinate levels of the actual B22 boxes obey the common energy budget. -/
theorem sum_integral_sq_norm_b22LambdaBoxes_le (I : Finset (Fin 4 → DyadicCell))
    (M : ℕ) (hM : 1 ≤ M) (z : ℕ → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hLevels : ∀ C ∈ I, ∀ E ∈ I, ∀ i, (C i).1 = (E i).1) :
    (∑ C ∈ I, ∫ x in (0 : ℝ)..1,
      ‖atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight lambda : ℂ) * z r.short) x‖ ^ 2) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) ^ 17 :=
  sum_integral_sq_norm_b22LambdaAtoms_le I (b22BoxAtoms M) M hM z hz
    (fun _ _ => filter_subset _ _) fun C hC E hE hne =>
      b22BoxAtoms_disjoint_of_same_levels M (hLevels C hC E hE) hne

/-- The product integral on the common deep-arc set pays the pointwise
budget on one side and the full-period von Mangoldt energy on the other. -/
theorem integral_b22LambdaBoxProduct_le {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (u : ι → ℝ → ℂ) (hu : ∀ i ∈ I, Continuous (u i)) (A : κ → Finset Atom)
    {D : Set ℝ} (hD : MeasurableSet D) {P : ℝ} (hP : 0 ≤ P)
    (hSup : ∀ x ∈ D, ∑ i ∈ I, ‖u i x‖ ^ 2 ≤ P)
    (M : ℕ) (hM : 1 ≤ M) (z : ℕ → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1)
    (hSupport : ∀ j ∈ J, A j ⊆ b22AmbientAtoms M)
    (hDisjoint : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (A j) (A k)) :
    let v := fun j => atomFourierSeries (A j) (fun r => (r.weight lambda : ℂ) * z r.short)
    (∫ x in (0 : ℝ)..1, D.indicator
      (fun t => (∑ i ∈ I, ‖u i t‖ ^ 2) * ∑ j ∈ J, ‖v j t‖ ^ 2) x) ≤
      P * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 17) := by
  let w := fun r : Atom => (r.weight lambda : ℂ) * z r.short
  let v := fun j => atomFourierSeries (A j) w
  let U := fun x => ∑ i ∈ I, ‖u i x‖ ^ 2
  let V := fun x => ∑ j ∈ J, ‖v j x‖ ^ 2
  have hVj (j : κ) : Continuous (v j) := by
    unfold v atomFourierSeries mode phase
    fun_prop
  have hUc : Continuous U := continuous_finsetSum _ fun i hi => (hu i hi).norm.pow 2
  have hVc : Continuous V := continuous_finsetSum _ fun j _ => (hVj j).norm.pow 2
  have hIntD : IntervalIntegrable (D.indicator (fun x => U x * V x)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((hUc.mul hVc).integrableOn_Ioc.indicator hD)
  have hIntV : IntervalIntegrable V volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hVc.integrableOn_Ioc
  change (∫ x in (0 : ℝ)..1, D.indicator (fun x => U x * V x) x) ≤ _
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, P * V x := by
      refine intervalIntegral.integral_mono_on zero_le_one hIntD (hIntV.const_mul P) fun x _ => ?_
      have hV0 : 0 ≤ V x := sum_nonneg fun _ _ => sq_nonneg _
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hSup x hx) hV0
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg hP hV0
    _ = P * ∑ j ∈ J, ∫ x in (0 : ℝ)..1, ‖v j x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun y => P * y) (intervalIntegral.integral_finsetSum fun j _ =>
        intervalIntegrable_sq_norm_atomFourierSeries (A j) w)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_integral_sq_norm_b22LambdaAtoms_le J A M hM z hz hSupport hDisjoint) hP

end

end B22SeparatedMeanSquareProof

end

section

open Finset MeasureTheory

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- The original weighted boxes over every coordinate level, integrated over one period. -/
theorem sum_integral_sq_norm_b22AmbientBoxes_le {M : ℕ} (hM : 1 ≤ M) (z : ℕ → ℂ)
    (hz : ∀ a, ‖z a‖ ≤ 1) :
    (∑ C ∈ dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M), ∫ x in (0 : ℝ)..1,
      ‖atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight lambda : ℂ) * z r.short) x‖ ^ 2) ≤
      (↑(b22BoxDepth M + 1) : ℝ) ^ 4 * ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 17) := by
  simpa only [nsmul_eq_mul, Nat.cast_pow, Fintype.card_fin] using
    dyadicRectangles_sum_le_of_levelBudget (b22BoxDepth M) (fun C : Fin 4 → DyadicCell =>
      ∫ x in (0 : ℝ)..1, ‖atomFourierSeries (b22BoxAtoms M C)
        (fun r => (r.weight lambda : ℂ) * z r.short) x‖ ^ 2)
      ((M : ℝ) * (1 + Real.log (M : ℝ)) ^ 17)
      (fun T _ hLevels => sum_integral_sq_norm_b22LambdaBoxes_le T M hM z hz hLevels)

/-- Product energy with one side bounded pointwise on the common deep arcs
and the other integrated over a full period. Both keep the original weights. -/
theorem eventually_integral_b22VaughanAmbientProduct_le :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ z w : ℕ → ℂ,
      (∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) →
      (∀ a ∈ b22VaughanShortRange X, ‖w a‖ ≤ 1) →
      let boxes := dyadicRectangles (fun _ : Fin 4 => b22BoxDepth (2 * X))
      let U := fun C => atomFourierSeries (b22BoxAtoms (2 * X) C)
        (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short)
      let V := fun C => atomFourierSeries (b22BoxAtoms (2 * X) C)
        (fun r => (r.weight lambda : ℂ) * b22GatedShortPhase X w r.short)
      (∫ x in (0 : ℝ)..1, (b22CommonDeepArcs X).indicator
        (fun t => (∑ C ∈ boxes, ‖U C t‖ ^ 2) * ∑ C ∈ boxes, ‖V C t‖ ^ 2) x) ≤
        ((↑(b22BoxDepth (2 * X) + 1) : ℝ) ^ 4 * b22VaughanShortBandBudget X) *
          ((↑(b22BoxDepth (2 * X) + 1) : ℝ) ^ 4 *
            ((↑(2 * X : ℕ) : ℝ) * (1 + Real.log (↑(2 * X : ℕ) : ℝ)) ^ 17)) := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), eventually_b22GatedShortBoxes_le] with X hX hBudget
  intro z w hz hw
  dsimp only
  let M := 2 * X
  let d := b22BoxDepth M
  let D := b22CommonDeepArcs X
  let boxes := dyadicRectangles (fun _ : Fin 4 => d)
  let wz (r : Atom) := (r.weight lambda : ℂ) * b22GatedShortPhase X z r.short
  let ww (r : Atom) := (r.weight lambda : ℂ) * b22GatedShortPhase X w r.short
  let U x := ∑ C ∈ boxes, ‖atomFourierSeries (b22BoxAtoms M C) wz x‖ ^ 2
  let V x := ∑ C ∈ boxes, ‖atomFourierSeries (b22BoxAtoms M C) ww x‖ ^ 2
  let P := (↑(d + 1) : ℝ) ^ 4 * b22VaughanShortBandBudget X
  have hM : 1 ≤ M := by unfold M; omega
  have hP : 0 ≤ P := by
    have hs : 0 ≤ b22VaughanScale X := zero_le_one.trans (b22VaughanScale_one_le hX)
    have hL : 0 ≤ b22VaughanLogScale M := zero_le_one.trans (b22VaughanLogScale_one_le M)
    unfold P b22VaughanShortBandBudget b22VaughanShortSliceBudget b22VaughanActualTypeOneBudget
      b22VaughanActualTypeTwoBudget
    positivity
  have hSeries (A : Finset Atom) (weight : Atom → ℂ) : Continuous (atomFourierSeries A weight) := by
    unfold atomFourierSeries mode phase
    fun_prop
  have hUc : Continuous U := continuous_finsetSum _ fun C _ => (hSeries _ _).norm.pow 2
  have hVc : Continuous V := continuous_finsetSum _ fun C _ => (hSeries _ _).norm.pow 2
  have hProduct : IntervalIntegrable (D.indicator fun x => U x * V x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      (hUc.mul hVc).integrableOn_Ioc.indicator (measurableSet_b22CommonDeepArcs X)
  have hRight : IntervalIntegrable V volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hVc.integrableOn_Ioc
  change (∫ x in (0 : ℝ)..1, D.indicator (fun t => U t * V t) x) ≤ P * _
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, P * V x := by
      refine intervalIntegral.integral_mono_on zero_le_one hProduct (hRight.const_mul P) fun x hx => ?_
      have hVx : 0 ≤ V x := sum_nonneg fun _ _ => sq_nonneg _
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD]
        exact mul_le_mul_of_nonneg_right (hBudget x hx hxD z hz) hVx
      · rw [Set.indicator_of_notMem hxD]
        exact mul_nonneg hP hVx
    _ = P * ∑ C ∈ boxes, ∫ x in (0 : ℝ)..1, ‖atomFourierSeries (b22BoxAtoms M C) ww x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun t => P * t) (intervalIntegral.integral_finsetSum fun C _ =>
        intervalIntegrable_sq_norm_atomFourierSeries (b22BoxAtoms M C) ww)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_integral_sq_norm_b22AmbientBoxes_le hM _ (norm_b22GatedShortPhase_le hw)) hP

end

end B22SeparatedMeanSquareProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- Explicit target-energy budget for two fixed short phases. -/
def b22TargetPhaseEnergyBudget (X : ℕ) : ℝ :=
  let d : ℝ := ↑(b22BoxDepth (2 * X) + 1)
  let a : ℝ := ↑(b22ArcBoxDepth (b22TargetArcWidths X) (edgeTwo (2 * X)) + 1)
  ((2 * d) ^ 8 * ((2 * a) ^ 2 + 1) * (a ^ 2 + 1)) *
    (d ^ 4 * b22VaughanShortBandBudget X *
      (d ^ 4 * ((↑(2 * X : ℕ) : ℝ) * (1 + Real.log (↑(2 * X : ℕ) : ℝ)) ^ 17)))

/-- The exact target coefficient with arbitrary bounded short phases has a
common mean-square bound throughout the ambient target interval. -/
theorem eventually_b22PhaseValue_energy_le_vaughanBudget :
    ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X), ∀ z w : ℕ → ℂ,
      (∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) →
      (∀ a ∈ b22VaughanShortRange X, ‖w a‖ ≤ 1) →
      ∑ n ∈ T, ‖b22PhaseValue n (fun _ => lambda) (fun _ => lambda) z w‖ ^ 2 ≤
        b22TargetPhaseEnergyBudget X := by
  classical
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22OuterArcWidth_small,
    eventually_integral_b22VaughanAmbientProduct_le] with X hX hSmall hProduct
  intro T hT z w hz hw
  let Q := edgeTwo (2 * X)
  let S := b22TargetArcWidths X
  let D := b22CommonDeepArcs X
  let hRange (n : ℕ) (hn : n ∈ T) := mem_Icc.mp (hT hn)
  have hGate (n : ℕ) (hn : n ∈ T) := b22PhaseValue_gatedShort_eq
    (hRange n hn).1 (hRange n hn).2 (fun _ => lambda) (fun _ => lambda) z w
  have hExact : (∑ n ∈ T, ‖b22PhaseValue n (fun _ => lambda) (fun _ => lambda) z w‖ ^ 2) =
      ∑ n ∈ T, ‖b22PhaseValue n (fun _ => lambda) (fun _ => lambda)
        (b22GatedShortPhase X z) (b22GatedShortPhase X w)‖ ^ 2 :=
    sum_congr rfl fun n hn => congrArg (fun c : ℂ => ‖c‖ ^ 2) (hGate n hn).symm
  rw [hExact]
  have hEnergy := b22PhaseValue_energy_le_maskIntegral T (2 * X) Q S D (b22OuterArcWidth X)
    (measurableSet_b22CommonDeepArcs X) (b22OuterArcWidth_nonneg X) hSmall
    (fun n hn => hX.trans (hRange n hn).1) (fun n hn => (hRange n hn).2)
    (fun n hn => b22_deepArcs_subset_commonDeepArcs hX (hRange n hn).1 (hRange n hn).2)
    (fun n hn => b22EdgeTwo_monotone (hRange n hn).2)
    (fun n hn => b22NormalizedArcWidth_le_outer hX (hRange n hn).1 (hRange n hn).2)
    (fun n hn => mem_image_of_mem _ (hT hn))
    (fun _ => lambda) (fun _ => lambda) (b22GatedShortPhase X z) (b22GatedShortPhase X w)
  apply hEnergy.trans
  have hBound := mul_le_mul_of_nonneg_left (hProduct z w hz hw)
    (mul_nonneg (Nat.cast_nonneg ((2 * (b22BoxDepth (2 * X) + 1)) ^ 8 *
      ((2 * (b22ArcBoxDepth S Q + 1)) ^ 2 + 1))) (Nat.cast_nonneg ((b22ArcBoxDepth S Q + 1) ^ 2 + 1)))
  simpa only [b22TargetPhaseEnergyBudget, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, Q, S, D] using hBound

/-- The budget for the original strict unequal-scale cut, including its
common Fourier envelope. -/
def b22SeparatedDeepEnergyBudget (X : ℕ) : ℝ :=
  (2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * X) : ℝ)) ^ 2 * b22TargetPhaseEnergyBudget X

set_option maxRecDepth 2048 in
/-- The finite budget applies to the frozen unequal-scale coefficient itself. -/
theorem eventually_b22Separated_deepPart_energy_le_vaughanBudget :
    ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X),
      (∑ n ∈ T, ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ^ 2) ≤
        b22SeparatedDeepEnergyBudget X := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22PhaseValue_energy_le_vaughanBudget] with X hX hPhase
  intro T hT
  let Q := edgeTwo (2 * X)
  have hx : (1 : ℝ) ≤ (↑(2 * X : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * X by omega)
  have hQ : 0 < Q := Nat.le_floor <| by
    simpa only [Nat.cast_one] using Real.one_le_rpow hx (by norm_num : 0 ≤ (1 / 3 : ℝ))
  refine b22Separated_deepPart_energy_le_of_phaseBudget T Q hQ
    (fun n hn => b22EdgeTwo_monotone (mem_Icc.mp (hT hn)).2) (b22TargetPhaseEnergyBudget X) ?_
  intro k
  unfold b22RatioPhaseValue
  refine hPhase T hT _ _ (fun a _ => ?_) (fun a _ => ?_) <;>
    rw [ZMod.stdAddChar_apply] <;> simp

end

end B22SeparatedMeanSquareProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

/-- Even targets in one interval for which the original separated coefficient
exceeds the linear scale with one logarithmic saving. -/
def b22SeparatedExceptionalTargets (X : ℕ) : Finset ℕ :=
  ((Icc X (2 * X)).filter Even).filter fun n =>
    (X : ℝ) / (1 + Real.log (X : ℝ)) ≤
      ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖

/-- The remaining pointwise statement restricted to the explicit exceptional
sets of the dyadic intervals. -/
def B22SeparatedExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedExceptionalTargets (2 ^ k) →
    ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ≤ e * (n : ℝ)

/-- The sparse-set statement recovers the exact fixed-target conjecture. -/
theorem b22Separated_iff_exceptional : B22Separated ↔ B22SeparatedExceptional := by
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h e he
    refine ⟨N, fun k n hk hn => ?_⟩
    have hn' := mem_filter.mp (mem_filter.mp hn).1
    exact hN n (hk.trans (mem_Icc.mp hn'.1).1) hn'.2
  · intro h e he
    obtain ⟨X₀, hX₀⟩ := h e he
    have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.1
      (hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1 / e)))
    let Xmin := max 1 (max X₀ X₁)
    refine ⟨2 * Xmin, fun n hn hEven => ?_⟩
    let k := Nat.log 2 n
    let X := 2 ^ k
    have hn0 : n ≠ 0 := by have hm : 1 ≤ Xmin := le_max_left _ _; omega
    have hLow : X ≤ n := Nat.pow_log_le_self 2 hn0
    have hHigh : n < 2 * X := by
      simpa only [k, X, Nat.succ_eq_add_one, pow_succ, mul_comm] using
        Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
    have hMin : Xmin ≤ X := by omega
    have hGe₀ : X₀ ≤ X := (le_max_left X₀ X₁).trans ((le_max_right 1 _).trans hMin)
    have hGe₁ : X₁ ≤ X := (le_max_right X₀ X₁).trans ((le_max_right 1 _).trans hMin)
    have hL := hX₁ X hGe₁
    have hL0 : 0 < 1 + Real.log (X : ℝ) := by
      have hLog := Real.log_natCast_nonneg X
      positivity
    have hI := ((div_le_iff₀ he).mp hL)
    have hOne : 1 ≤ e * (1 + Real.log (X : ℝ)) := calc
      _ ≤ Real.log (X : ℝ) * e := hI
      _ ≤ e + Real.log (X : ℝ) * e := le_add_of_nonneg_left he.le
      _ = _ := by ring
    by_cases hExc : n ∈ b22SeparatedExceptionalTargets X
    · exact hX₀ k n hGe₀ hExc
    · have hBelow : ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ <
          (X : ℝ) / (1 + Real.log (X : ℝ)) := by
        by_contra! hLarge
        exact hExc (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hLow, hHigh.le⟩, hEven⟩, hLarge⟩)
      refine hBelow.le.trans ?_
      calc
        _ ≤ e * (X : ℝ) := by
          apply (div_le_iff₀ hL0).2
          calc
            (X : ℝ) = 1 * X := (one_mul _).symm
            _ ≤ (e * (1 + Real.log (X : ℝ))) * X :=
              mul_le_mul_of_nonneg_right hOne (Nat.cast_nonneg X)
            _ = _ := by ring
        _ ≤ e * (n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hLow) he.le

/-- The known balanced component and pointwise control of the exceptional
targets give the entire frozen B22 statement. -/
theorem b22_recovery_of_exceptional (hBalanced : B22Balanced)
    (hExceptional : B22SeparatedExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_exceptional.mpr hExceptional)

end

end B22SeparatedMeanSquareProof

end

section

open Finset Filter
open scoped Classical

namespace B22SeparatedMeanSquareProof

noncomputable section

private def b22TypeOneConstant : ℝ := (16 * (64 : ℝ) ^ 3 + 8 * 64) ^ 2

private def b22TypeTwoConstant : ℝ := (24 + 24 * Real.pi) * (2 * (64 : ℝ) ^ 2 + 2 * 64 ^ 3)

private def b22ShortBandConstant : ℝ :=
  64 * (32 * b22TypeOneConstant + 144 + 2048 * b22TypeTwoConstant)

private theorem b22VaughanShortBandBudget_le {X : ℕ} (hX : 1 ≤ X) :
    b22VaughanShortBandBudget X ≤
      b22ShortBandConstant * (b22VaughanScale X) ^ 40 * (b22VaughanLogScale (2 * X)) ^ 72 := by
  let s := b22VaughanScale X
  let L := b22VaughanLogScale (2 * X)
  let d : ℝ := ↑(b22BoxDepth (2 * X) + 1)
  have hL1 : 1 ≤ L := b22VaughanLogScale_one_le _
  have hs1 : 1 ≤ s := b22VaughanScale_one_le hX
  have hL0 := zero_le_one.trans hL1
  have hs0 := zero_le_one.trans hs1
  have hD0 : 0 ≤ d := Nat.cast_nonneg _
  have hD : d ≤ 2 * L := b22BoxDepth_add_one_le_logScale (by omega)
  have h2D : 2 * d ≤ 4 * L := by linarith only [hD]
  have hC1 : 0 ≤ b22TypeOneConstant := by unfold b22TypeOneConstant; positivity
  have hC2 : 0 ≤ b22TypeTwoConstant := by unfold b22TypeTwoConstant; positivity
  have hL18 : L ^ 18 ≤ L ^ 72 := pow_le_pow_right₀ hL1 (by decide)
  have hL29 : L ^ 29 ≤ L ^ 72 := pow_le_pow_right₀ hL1 (by decide)
  have hs20 : s ^ 20 ≤ s ^ 40 := pow_le_pow_right₀ hs1 (by decide)
  calc
    _ = (2 * d) ^ 2 * (4 * (2 * (2 * d) ^ 2 * (b22TypeOneConstant * L ^ 68 * s ^ 40) +
        (12 * L ^ 8 * s ^ 10) ^ 2 +
        (2 * d) ^ 4 * (b22TypeTwoConstant * s ^ 40 * (2 * d ^ 2 * L ^ 21)))) := by
      unfold b22VaughanShortBandBudget b22VaughanShortSliceBudget b22VaughanActualTypeOneBudget
        b22VaughanActualTypeTwoBudget b22TypeOneConstant b22TypeTwoConstant s L d
      push_cast
      ring
    _ ≤ (4 * L) ^ 2 * (4 * (2 * (4 * L) ^ 2 * (b22TypeOneConstant * L ^ 68 * s ^ 40) +
        (12 * L ^ 8 * s ^ 10) ^ 2 +
        (4 * L) ^ 4 * (b22TypeTwoConstant * s ^ 40 * (2 * (2 * L) ^ 2 * L ^ 21)))) := by
      gcongr
    _ = 64 * (32 * b22TypeOneConstant * s ^ 40 * L ^ 72 + 144 * s ^ 20 * L ^ 18 +
        2048 * b22TypeTwoConstant * s ^ 40 * L ^ 29) := by ring
    _ ≤ 64 * (32 * b22TypeOneConstant * s ^ 40 * L ^ 72 + 144 * s ^ 40 * L ^ 72 +
        2048 * b22TypeTwoConstant * s ^ 40 * L ^ 72) := by
      gcongr
    _ = _ := by unfold b22ShortBandConstant L s; ring

private def b22SeparatedEnergyScaleConstant : ℝ :=
  (38 : ℝ) ^ 2 * ((4 : ℝ) ^ 8 * 17 * 5) * ((2 : ℝ) ^ 4 * b22ShortBandConstant * ((2 : ℝ) ^ 4 * 2))

set_option maxRecDepth 2048 in
private theorem b22SeparatedDeepEnergyBudget_le {X : ℕ} (hX : 1 ≤ X) :
    b22SeparatedDeepEnergyBudget X ≤ b22SeparatedEnergyScaleConstant *
      (X : ℝ) ^ (8 / 3 : ℝ) * (b22VaughanLogScale (2 * X)) ^ 111 := by
  let s := b22VaughanScale X
  let L := b22VaughanLogScale (2 * X)
  let d : ℝ := ↑(b22BoxDepth (2 * X) + 1)
  let Q := edgeTwo (2 * X)
  let a : ℝ := ↑(b22ArcBoxDepth (b22TargetArcWidths X) Q + 1)
  have hCap : 1 ≤ 2 * X := by omega
  have hQ := b22EdgeTwo_le_self hCap
  have hL1 : 1 ≤ L := b22VaughanLogScale_one_le _
  have hL0 := zero_le_one.trans hL1
  have hs0 : 0 ≤ s := zero_le_one.trans (b22VaughanScale_one_le hX)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hd : d ≤ 2 * L := b22BoxDepth_add_one_le_logScale (by omega)
  have h2d : 2 * d ≤ 4 * L := by linarith only [hd]
  have ha : a ≤ 2 * L := b22TargetArcBoxDepth_le_logScale hX
  have h2a : 2 * a ≤ 4 * L := by linarith only [ha]
  have hOne : 1 ≤ L ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hL1 2
  have hArcCost : (2 * a) ^ 2 + 1 ≤ 17 * L ^ 2 := by
    have h := add_le_add (pow_le_pow_left₀ (mul_nonneg (by norm_num) ha0) h2a 2) hOne
    linarith only [h]
  have hOverlap : a ^ 2 + 1 ≤ 5 * L ^ 2 := by
    have h := add_le_add (pow_le_pow_left₀ ha0 ha 2) hOne
    linarith only [h]
  have hLogQ : 1 + Real.log (Q : ℝ) ≤ L :=
    b22VaughanLogScale_bounds (2 * X) Q (by omega)
  have hLog37 : Real.log (37 : ℝ) ≤ 36 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 37)).trans_eq (by norm_num)
  have hRatio : 2 + Real.log 37 + 3 * Real.log (Q : ℝ) ≤ 38 * L :=
    by linarith only [hLogQ, hLog37, hL1]
  have hRatio0 : 0 ≤ 2 + Real.log 37 + 3 * Real.log (Q : ℝ) := by
    have h := Real.log_natCast_nonneg Q
    have h37 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 37)
    positivity
  have hLogCap : 1 + Real.log (↑(2 * X : ℕ) : ℝ) ≤ L :=
    b22VaughanLogScale_bounds (2 * X) (2 * X) (by omega)
  have hLogCap0 : 0 ≤ 1 + Real.log (↑(2 * X : ℕ) : ℝ) := by
    have h := Real.log_natCast_nonneg (2 * X)
    positivity
  have hShort : b22VaughanShortBandBudget X ≤ b22ShortBandConstant * s ^ 40 * L ^ 72 :=
    b22VaughanShortBandBudget_le hX
  have hBand0 : 0 ≤ b22VaughanShortBandBudget X := by
    unfold b22VaughanShortBandBudget b22VaughanShortSliceBudget b22VaughanActualTypeOneBudget
      b22VaughanActualTypeTwoBudget
    positivity
  have hShortConst : 0 ≤ b22ShortBandConstant := by
    unfold b22ShortBandConstant b22TypeOneConstant b22TypeTwoConstant
    positivity
  calc
    _ = (2 + Real.log 37 + 3 * Real.log (Q : ℝ)) ^ 2 *
        (((2 * d) ^ 8 * ((2 * a) ^ 2 + 1) * (a ^ 2 + 1)) *
          (d ^ 4 * b22VaughanShortBandBudget X * (d ^ 4 *
            ((↑(2 * X : ℕ) : ℝ) * (1 + Real.log (↑(2 * X : ℕ) : ℝ)) ^ 17)))) := rfl
    _ ≤ (38 * L) ^ 2 * (((4 * L) ^ 8 * (17 * L ^ 2) * (5 * L ^ 2)) *
        ((2 * L) ^ 4 * (b22ShortBandConstant * s ^ 40 * L ^ 72) *
          ((2 * L) ^ 4 * ((↑(2 * X : ℕ) : ℝ) * L ^ 17)))) := by
      gcongr
    _ = b22SeparatedEnergyScaleConstant * s ^ 64 * L ^ 111 := by
      push_cast
      rw [← b22VaughanScale_pow_twentyFour X]
      unfold b22SeparatedEnergyScaleConstant s
      ring
    _ = _ := by
      unfold s L
      rw [b22VaughanScale_pow]
      norm_num

private theorem b22VaughanLogScale_le_one_add_log {X : ℕ} (hX : 1 ≤ X) :
    b22VaughanLogScale (2 * X) ≤ 24 * (1 + Real.log (X : ℝ)) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hCast : (↑(8 * (2 * X + 1) : ℕ) : ℝ) ≤ 24 * (X : ℝ) := by
    exact_mod_cast (show 8 * (2 * X + 1) ≤ 24 * X by omega)
  have hL := Real.log_le_log (by positivity : (0 : ℝ) < (↑(8 * (2 * X + 1) : ℕ) : ℝ)) hCast
  have hLog24 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)
  have hLogX := Real.log_natCast_nonneg X
  rw [Real.log_mul (by norm_num) hX0.ne'] at hL
  unfold b22VaughanLogScale
  linarith only [hL, hLog24, hLogX]

/-- Unconditional mean-square estimate for the original B22 separated
coefficient, over any set of targets in the ambient interval. -/
theorem b22Separated_deepPart_eightThirds_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X),
      (∑ n ∈ T, ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ^ 2) ≤
        C * (X : ℝ) ^ (8 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 111 := by
  have hC : 0 < b22SeparatedEnergyScaleConstant := by
    unfold b22SeparatedEnergyScaleConstant b22ShortBandConstant b22TypeOneConstant b22TypeTwoConstant
    positivity
  refine ⟨b22SeparatedEnergyScaleConstant * 24 ^ 111, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22Separated_deepPart_energy_le_vaughanBudget]
    with X hX hEnergy
  intro T hT
  refine ((hEnergy T hT).trans (b22SeparatedDeepEnergyBudget_le hX)).trans ?_
  calc
    _ ≤ b22SeparatedEnergyScaleConstant * (X : ℝ) ^ (8 / 3 : ℝ) *
        (24 * (1 + Real.log (X : ℝ))) ^ 111 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (b22VaughanLogScale_one_le _))
          (b22VaughanLogScale_le_one_add_log hX) 111) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The mean square gives a power-saving exceptional set with the same
frozen unequal-scale coefficient and an arbitrary fixed threshold exponent. -/
theorem b22Separated_deepPart_exception_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X), ∀ J : ℕ,
      (↑(T.filter fun n => (X : ℝ) / (1 + Real.log (X : ℝ)) ^ J ≤
        ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖).card : ℝ) ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ (111 + 2 * J) := by
  obtain ⟨C, hC, hEnergy⟩ := b22Separated_deepPart_eightThirds_energy
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hEnergy] with X hX hBound
  intro T hT J
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hL0 : 0 < 1 + Real.log (X : ℝ) := by have h := Real.log_natCast_nonneg X; positivity
  exact count_large_targets_le_of_eightThirds_energy T _ 111 J hX0 hL0 (hBound T hT)

/-- The explicit remaining even targets are sparse in every large interval. -/
theorem b22SeparatedExceptionalTargets_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (↑(b22SeparatedExceptionalTargets X).card : ℝ) ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 113 := by
  obtain ⟨C, hC, hCount⟩ := b22Separated_deepPart_exception_count
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCount] with X hX
  classical
  simpa only [b22SeparatedExceptionalTargets, pow_one, show 111 + 2 * 1 = 113 by decide] using
    hX ((Icc X (2 * X)).filter Even) (filter_subset _ _) 1

end

end B22SeparatedMeanSquareProof

end
