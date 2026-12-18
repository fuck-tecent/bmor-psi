import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part10

section

-- B22PrimeDenseNonzeroProof.B22PrimePrincipalMassBounds

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

theorem sum_norm_b22PrimeAtomSheetWeight_le {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (i : ℕ) :
    (∑ a ∈ atoms (2 * p) .second, ‖b22PrimeAtomSheetWeight p d i a‖) ≤
      (((2 * p : ℕ) : ℝ) / d) * (d.divisors.card : ℝ) ^ 4 * logBudget (2 * p) ^ 16 := by
  let n := 2 * p
  let L := logBudget n
  let T := atoms n .second
  let X := (Icc 1 n).filter (fun x => d ∣ x)
  let W (a : Atom) := ‖(a.weight (b22GoodVaughanRest n a.short) : ℂ)‖
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hSend (a : Atom) (ha : a ∈ T.filter (fun a => d ∣ a.physical)) : a.physical ∈ X :=
    mem_filter.mpr ⟨b22Atom_physical_mem_Icc (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  calc
    _ ≤ ∑ a ∈ T, if d ∣ a.physical then W a else 0 := by
      refine sum_le_sum fun a _ => ?_
      unfold b22PrimeAtomSheetWeight
      by_cases h : (i * p < a.physical ∧ a.physical < (i + 1) * p) ∧
          d ∣ a.physical ∧ b22InteriorPhysicalLower n a.physical
      · rw [ite_eq_left h, ite_eq_left h.2.1]
      · rw [ite_eq_right h, norm_zero]
        split_ifs <;> positivity
    _ = ∑ a ∈ T.filter (fun a => d ∣ a.physical), W a := (sum_filter ..).symm
    _ = ∑ m ∈ X, ∑ a ∈ (T.filter (fun a => d ∣ a.physical)).filter (fun a => a.physical = m), W a :=
      (sum_fiberwise_of_maps_to hSend W).symm
    _ = ∑ m ∈ X, ∑ a ∈ T.filter (fun a => a.physical = m), W a := by
      refine sum_congr rfl fun m hm => ?_
      congr 1
      have hd' : d ∣ m := (mem_filter.mp hm).2
      ext a
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨ha, _⟩, he⟩
        exact ⟨ha, he⟩
      · rintro ⟨ha, he⟩
        exact ⟨⟨ha, he.symm ▸ hd'⟩, he⟩
    _ ≤ ∑ m ∈ X, (m.divisors.card : ℝ) ^ 4 * L := by
      refine sum_le_sum fun m _ => ?_
      simpa only [W, T, L, b22AtomPhaseWeight, mul_one] using
        sum_norm_b22GoodRestPhysicalCoefficient_le_local hn m (fun _ => 1) (by simp)
    _ ≤ (((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 4 * L ^ 15) * L := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (b22DivisorMoment_on_multiples_le (k := 4) hd) hL
    _ = _ := by change _ = ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 4 * L ^ 16; ring

theorem norm_b22PrimePrincipalGateMass_le_of_interval_bound {p : ℕ} [Fact p.Prime]
    (d i j c : ℕ) {D : ℝ} (h : ∀ b ∈ atoms (2 * p) .second,
      ‖b22VaughanSelectedInterval (2 * p) d (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).1
        (b22PrimeFixedCarryWindow p i c (b.physical : ZMod p)).2 (b22GoodVaughanRest (2 * p))
        (b22PrincipalShortIndices (2 * p) b)‖ ≤ D) :
    ‖b22PrimePrincipalGateMass p d i j c‖ ≤
      (∑ b ∈ atoms (2 * p) .second, ‖b22PrimeAtomSheetWeight p d j b‖) * D := by
  rw [b22PrimePrincipalGateMass_eq_selectedIntervals, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h b hb) (norm_nonneg _)

theorem norm_b22PrimePrincipalGateMass_le_absolute {p : ℕ} [Fact p.Prime] (d i j c : ℕ) :
    ‖b22PrimePrincipalGateMass p d i j c‖ ≤
      (∑ a ∈ atoms (2 * p) .second, ‖b22PrimeAtomSheetWeight p d i a‖) *
        (∑ b ∈ atoms (2 * p) .second, ‖b22PrimeAtomSheetWeight p d j b‖) := by
  unfold b22PrimePrincipalGateMass
  rw [sum_mul]
  simp only [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  split_ifs
  · exact (norm_mul _ _).le
  · simp only [norm_zero]
    positivity

theorem norm_b22PrimePrincipalKernelFactor_le {p : ℕ} [Fact p.Prime] (t : ℕ) :
    ‖b22PrimePrincipalKernelFactor p t‖ ≤ 16 * logBudget (2 * p) / ((2 * p : ℕ) : ℝ) := by
  let n := 2 * p
  let Q := ((p - 1 : ℕ) : ℝ)
  let L := logBudget n
  have hp := (Fact.out : p.Prime).two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hn0 : (0 : ℝ) < n := by dsimp only [n]; push_cast; positivity
  have hQ : (n : ℝ) / 4 ≤ Q := by
    dsimp only [n, Q]
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hLog : 1 + Real.log (p : ℝ) ≤ L := by
    have h := Real.log_le_log hp0 (show (p : ℝ) ≤ (n : ℝ) + 2 by dsimp only [n]; push_cast; linarith)
    unfold L logBudget
    linarith
  have hA : ‖(p : ℂ) - 2‖ ≤ Q := by
    rw [show (p : ℂ) - 2 = (((p : ℝ) - 2 : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hpR)]
    dsimp only [Q]
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    linarith
  have hH : ‖∑ z : ZMod p, b22PrimeInteriorSheetKernel p t z‖ ≤ 4 * L :=
    (norm_b22PrimeSheetKernel_totalGate_le (p := p) n (t * p)).trans (by linarith)
  unfold b22PrimePrincipalKernelFactor
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (Q / Q ^ 2) * (4 * L) :=
      mul_le_mul (div_le_div_of_nonneg_right hA (sq_nonneg Q)) hH (norm_nonneg _)
        (div_nonneg hQ0.le (sq_nonneg Q))
    _ = (4 * L) / Q := by field_simp [hQ0.ne']
    _ ≤ (4 * L) / ((n : ℝ) / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hQ
    _ = _ := by change _ = 16 * L / n; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeTargetEventualGates

open Filter
open scoped Topology

namespace B22PrimeDenseNonzeroProof

theorem tendsto_b22TwiceTarget_atTop : Tendsto (fun p : ℕ => 2 * p) atTop atTop :=
  tendsto_atTop_mono (fun p => show p ≤ 2 * p by omega) tendsto_id

/-- The representation and disjoint-arc conditions hold for all
sufficiently large twice-prime targets. -/
theorem eventually_b22PrimeTarget_gates :
    ∀ᶠ p : ℕ in atTop, 2 < p ∧ 2 ≤ edgeOne (2 * p) ∧ edgeTwo (2 * p) < p ∧
      2 ≤ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ ∧ ⌊((2 * p : ℕ) : ℝ) ^ (3 / 8 : ℝ)⌋₊ < p ∧
      2 * b22NormalizedArcWidth (2 * p) * (edgeTwo (2 * p) : ℝ) < 1 := by
  have ht : Tendsto (fun p : ℕ => ((2 * p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_b22TwiceTarget_atTop
  have hPow (a : ℝ) (ha : 0 < a) :
      ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ (((2 * p : ℕ) : ℝ) ^ a) :=
    ((tendsto_rpow_atTop ha).comp ht).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_gt_atTop (2 : ℕ), hPow (1 / 4) (by norm_num),
    hPow (3 / 8) (by norm_num),
    tendsto_b22TwiceTarget_atTop.eventually eventually_b22WideArc_cover_disjoint] with p hp hQuarter hCut hArc
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hN : (1 : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by push_cast; linarith
  have hSqrt : (((2 * p : ℕ) : ℝ) ^ (1 / 2 : ℝ)) < (p : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' hp0]
    push_cast
    nlinarith only [mul_pos hp0 (sub_pos.mpr hpR)]
  have hFloor (s : ℝ) (hs : s ≤ 1 / 2) : ⌊((2 * p : ℕ) : ℝ) ^ s⌋₊ < p := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hN) s)).trans_lt
      ((Real.rpow_le_rpow_of_exponent_le hN hs).trans_lt hSqrt)
  exact ⟨hp, Nat.le_floor hQuarter, hFloor (1 / 3) (by norm_num), Nat.le_floor hCut,
    hFloor (3 / 8) (by norm_num), hArc⟩

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimePrincipalLogSaving

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22PrimePrincipalPhysicalValue (p : ℕ) [NeZero p] : ℂ :=
  ∑ d ∈ Icc 1 (2 * p), b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff (2 * p)) d *
    ∑ i ∈ range 2, ∑ j ∈ range 2, ∑ c ∈ range 2,
      b22PrimePrincipalKernelFactor p (i + j + c) * b22PrimePrincipalGateMass p d i j c

/-- The signed interval bounds handle the small common divisors. Their
complement is summed using the absolute divisor moments. -/
theorem norm_b22PrimePrincipalPhysicalValue_le {p : ℕ} [Fact p.Prime] (K : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hI : ∀ {d lo hi : ℕ} {S : Finset ℕ},
      S ⊆ Ioc (edgeOne (2 * p)) (edgeTwo (2 * p)) → 0 < d →
      (d : ℝ) ≤ logBudget (2 * p) ^ (K + 545) → hi ≤ 2 * p →
      ‖b22VaughanSelectedInterval (2 * p) d lo hi (b22GoodVaughanRest (2 * p)) S‖ ≤
        C * ((2 * p : ℕ) : ℝ) / logBudget (2 * p) ^ (K + 49)) :
    ‖b22PrimePrincipalPhysicalValue p‖ ≤
      256 * (C + 1) * ((2 * p : ℕ) : ℝ) / logBudget (2 * p) ^ K := by
  let T : ℕ := K + 545
  let n := 2 * p
  let L := logBudget n
  let D := Icc 1 n
  let I := range 2
  let a (d : ℕ) := b22SmallCommonDivisorCoefficient (b22CommonDivisorCutoff n) d
  let τ (d : ℕ) : ℝ := d.divisors.card
  let W (d : ℕ) := ((n : ℝ) / d) * τ d ^ 4 * L ^ 16
  let Y (d : ℕ) := C * (τ d ^ 5 / d / L ^ 32) + τ d ^ 9 / d / L ^ 512
  let R := 2 * (n : ℝ) ^ 2 / L ^ (K + 1)
  let F := 16 * L / (n : ℝ)
  have hp := (Fact.out : p.Prime).pos
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hτ (d : ℕ) : 0 ≤ τ d := Nat.cast_nonneg _
  have hW (d : ℕ) : 0 ≤ W d := by unfold W; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hMoment (k : ℕ) : (∑ d ∈ D, τ d ^ k / d) ≤ L ^ (2 ^ k) := by
    have hLog := Real.log_le_log (x := (n : ℝ)) (y := (n : ℝ) + 2) hn0 (by linarith)
    have hL' : 1 + Real.log (n : ℝ) ≤ L := by unfold L logBudget; linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hPos : 0 ≤ 1 + Real.log (n : ℝ) := by linarith only [Real.log_nonneg hn1]
    exact (weightedDivisorMoment_le n k).trans (pow_le_pow_left₀ hPos hL' _)
  have hBudget (k : ℕ) : (∑ d ∈ D, τ d ^ k / d / L ^ (2 ^ k)) ≤ 1 := by
    rw [← sum_div, div_le_iff₀ (pow_pos hL _), one_mul]
    exact hMoment k
  have hY : (∑ d ∈ D, Y d) ≤ C + 1 := by
    simp only [Y, sum_add_distrib, ← mul_sum]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hBudget 5) hC |>.trans_eq (mul_one C))
      (hBudget 9)
  have hWeighted (d : ℕ) (hd : d ∈ D) (i j c : ℕ) :
      ‖a d‖ * ‖b22PrimePrincipalGateMass p d i j c‖ ≤ R * Y d := by
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hTNat : 1 ≤ d.divisors.card :=
      Nat.succ_le_of_lt (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd0.ne'⟩⟩)
    have hT : 1 ≤ τ d := by dsimp only [τ]; exact_mod_cast hTNat
    have hA : ‖a d‖ ≤ 2 * τ d :=
      (norm_b22SmallCommonDivisorCoefficient_le _ d).trans (by change 1 + τ d ≤ 2 * τ d; linarith)
    by_cases hSmall : (d : ℝ) ≤ L ^ T
    · have hD : 0 ≤ C * (n : ℝ) / L ^ (K + 49) := by positivity
      have hM : ‖b22PrimePrincipalGateMass p d i j c‖ ≤ W d * (C * (n : ℝ) / L ^ (K + 49)) := by
        refine (norm_b22PrimePrincipalGateMass_le_of_interval_bound d i j c (D := C * (n : ℝ) / L ^ (K + 49))
          (fun b _ => hI (b22PrincipalShortIndices_subset _ b) hd0 hSmall (b22PrimeFixedCarryWindow_upper_le ..))).trans ?_
        exact mul_le_mul_of_nonneg_right (sum_norm_b22PrimeAtomSheetWeight_le hp hd0 j) hD
      calc
        _ ≤ (2 * τ d) * (W d * (C * (n : ℝ) / L ^ (K + 49))) :=
          mul_le_mul hA hM (norm_nonneg _) (by positivity)
        _ = R * (C * (τ d ^ 5 / d / L ^ 32)) := by
          unfold R W
          rw [show K + 49 = (K + 1) + 32 + 16 by omega, pow_add, pow_add]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hR
    · have hM : ‖b22PrimePrincipalGateMass p d i j c‖ ≤ W d * W d :=
        (norm_b22PrimePrincipalGateMass_le_absolute d i j c).trans
          (mul_le_mul (sum_norm_b22PrimeAtomSheetWeight_le hp hd0 i) (sum_norm_b22PrimeAtomSheetWeight_le hp hd0 j)
            (sum_nonneg fun _ _ => norm_nonneg _) (hW d))
      have hTail : L ^ T ≤ (d : ℝ) := by
        rcases le_total (L ^ T) (d : ℝ) with h | h
        · exact h
        · exact False.elim (hSmall h)
      have hInv : ((1 : ℝ) / d) * L ^ T ≤ 1 := by
        rw [show ((1 : ℝ) / d) * L ^ T = L ^ T / d by ring, div_le_iff₀ hdR, one_mul]
        exact hTail
      calc
        _ ≤ (2 * τ d) * (W d * W d) := mul_le_mul hA hM (norm_nonneg _) (by positivity)
        _ = (2 * (n : ℝ) ^ 2 * L ^ 32 * (τ d ^ 9 / d)) * ((1 : ℝ) / d) := by unfold W; ring
        _ = (R * (τ d ^ 9 / d / L ^ 512)) * (((1 : ℝ) / d) * L ^ T) := by
          unfold R
          rw [show T = (K + 1) + 512 + 32 from rfl, pow_add, pow_add]
          field_simp
          rw [← pow_add, show (513 : ℕ) + K = K + 1 + 512 by omega]
        _ ≤ R * (τ d ^ 9 / d / L ^ 512) :=
          (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (mul_one _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hR
  unfold b22PrimePrincipalPhysicalValue
  simp only [mul_sum]
  calc
    _ ≤ ∑ d ∈ D, ∑ i ∈ I, ∑ j ∈ I, ∑ c ∈ I, (F * R) * Y d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
      rw [norm_mul, norm_mul]
      calc
        _ = ‖b22PrimePrincipalKernelFactor p (i + j + c)‖ * (‖a d‖ * ‖b22PrimePrincipalGateMass p d i j c‖) := by
          change ‖a d‖ * _ = _
          ring
        _ ≤ F * (R * Y d) := mul_le_mul (norm_b22PrimePrincipalKernelFactor_le (i + j + c))
          (hWeighted d hd i j c) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hF
        _ = _ := by ring
    _ = (8 * F * R) * ∑ d ∈ D, Y d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [I, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ (8 * F * R) * (C + 1) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = _ := by
      change (8 * F * R) * (C + 1) = 256 * (C + 1) * (n : ℝ) / L ^ K
      unfold F R
      rw [pow_add, pow_one]
      field_simp
      ring

theorem eventually_norm_b22PrimePrincipalPhysicalValue_le (hμ : B22UnweightedMoebiusLogBound) (K : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ‖b22PrimePrincipalPhysicalValue p‖ ≤
        B * ((2 * p : ℕ) : ℝ) / logBudget (2 * p) ^ K := by
  obtain ⟨C, hC, hI⟩ := eventually_norm_b22VaughanSelectedInterval_good_le hμ (K + 545) (K + 49)
  refine ⟨256 * (C + 1), by positivity, ?_⟩
  filter_upwards [tendsto_b22TwiceTarget_atTop.eventually hI] with p hP
  intro hp
  have hFact : Fact p.Prime := ⟨hp⟩
  exact @norm_b22PrimePrincipalPhysicalValue_le p hFact K C hC.le hP

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeJacobiPowerBounds

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

theorem b22PrimeInteriorKernelBudget_le {n : ℕ} (hn : 1 ≤ n) :
    b22PrimeInteriorKernelBudget n ≤ 2048 * logBudget n ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hEdge : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hProduct :
      (height n : ℝ) * (edgeTwo n : ℝ) ≤ 1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (1024 * logBudget n ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
        mul_le_mul (b22Height_le_logBudget_rpow_third hn) hEdge (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
  unfold b22PrimeInteriorKernelBudget b22NormalizedArcWidth
  calc
    _ = 2 / (n : ℝ) * ((height n : ℝ) * (edgeTwo n : ℝ)) := by ring
    _ ≤ 2 / (n : ℝ) * (1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hProduct (by positivity)
    _ = 2048 * logBudget n ^ 2 * ((n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
      ring
    _ = _ := by rw [← Real.rpow_sub hn0]; norm_num

private theorem primeHalfTarget_le_four_mul {p : ℕ} (hp : 2 ≤ p) :
    (((2 * p : ℕ) : ℝ) / 4) ≤ ((p - 1 : ℕ) : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  push_cast
  linarith

theorem norm_b22PrimeJacobiBlockSum_singlePrincipalAndInverse_power {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hβ : (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ))
    (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ))
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) :
    ‖b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorSinglePrincipalAndInverseBlock p)‖ ≤
      755712 * logBudget (2 * p) ^ 772 * (((2 * p : ℕ) : ℝ) ^ (1 / 3 : ℝ)) := by
  let n := 2 * p
  let L := logBudget n
  let Q := ((p - 1 : ℕ) : ℝ)
  have hp := (Fact.out : p.Prime).two_le
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hQ : (n : ℝ) / 4 ≤ Q := primeHalfTarget_le_four_mul hp
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hPow : ((n : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 = (n : ℝ) ^ (-(4 / 3) : ℝ) := by
    rw [pow_two, ← Real.rpow_add hn0]
    norm_num
  have hRoot : Real.sqrt (b22PrimeInteriorKernelBudget n / Q) ≤
      128 * L * (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ (2048 * L ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ)) / Q :=
        div_le_div_of_nonneg_right (b22PrimeInteriorKernelBudget_le hn) hQ0.le
      _ ≤ (2048 * L ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ)) / ((n : ℝ) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hQ
      _ = 8192 * L ^ 2 * ((n : ℝ) ^ (-(1 / 3) : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
        ring
      _ = 8192 * L ^ 2 * (n : ℝ) ^ (-(4 / 3) : ℝ) := by rw [← Real.rpow_sub hn0]; norm_num
      _ ≤ _ := by rw [mul_pow, mul_pow, hPow]; gcongr; norm_num
  have hFinal : (n : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hn0.ne']
    norm_num
  calc
    _ ≤ 5904 * (n : ℝ) * L ^ 771 * Real.sqrt (b22PrimeInteriorKernelBudget n / Q) :=
      norm_b22PrimeJacobiBlockSum_singlePrincipalAndInverse_le β γ hβ hγ hArc
    _ ≤ 5904 * (n : ℝ) * L ^ 771 * (128 * L * (n : ℝ) ^ (-(2 / 3) : ℝ)) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = 755712 * L ^ 772 * ((n : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by ring
    _ = _ := by rw [hFinal]

theorem norm_b22PrimeJacobiBlockSum_nonprincipalProducts_power {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hβ : (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ))
    (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ))
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1) (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p S)‖ ≤
      125952 * logBudget (2 * p) ^ 772 * Real.sqrt (S.card : ℝ) * (((2 * p : ℕ) : ℝ) ^ (5 / 6 : ℝ)) := by
  let n := 2 * p
  let L := logBudget n
  let Q := ((p - 1 : ℕ) : ℝ)
  let E := b22PrimeInteriorKernelBudget n
  have hp := (Fact.out : p.Prime).two_le
  have hn : 1 ≤ n := by dsimp only [n]; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hE : 0 ≤ E := b22PrimeInteriorKernelBudget_nonneg n
  have hQ : (n : ℝ) / 4 ≤ Q := primeHalfTarget_le_four_mul hp
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hpQ : (p : ℝ) / Q ≤ 2 := by
    apply (div_le_iff₀ hQ0).mpr
    change (((2 * p : ℕ) : ℝ) / 4) ≤ Q at hQ
    push_cast at hQ
    linarith
  have hPow : ((n : ℝ) ^ (-(1 / 6) : ℝ)) ^ 2 = (n : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [pow_two, ← Real.rpow_add hn0]
    norm_num
  have hRoot : Real.sqrt ((S.card : ℝ) * (p : ℝ) * E / Q) ≤
      64 * L * Real.sqrt (S.card : ℝ) * (n : ℝ) ^ (-(1 / 6) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ = (S.card : ℝ) * E * ((p : ℝ) / Q) := by ring
      _ ≤ (S.card : ℝ) * E * 2 := mul_le_mul_of_nonneg_left hpQ (by positivity)
      _ ≤ (S.card : ℝ) * (2048 * L ^ 2 * (n : ℝ) ^ (-(1 / 3) : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b22PrimeInteriorKernelBudget_le hn) (by positivity))
          (by norm_num)
      _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, hPow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
  have hFinal : (n : ℝ) * (n : ℝ) ^ (-(1 / 6) : ℝ) = (n : ℝ) ^ (5 / 6 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hn0.ne']
    norm_num
  calc
    _ ≤ 1968 * (n : ℝ) * L ^ 771 * Real.sqrt ((S.card : ℝ) * (p : ℝ) * E / Q) :=
      norm_b22PrimeJacobiBlockSum_nonprincipalProducts_le β γ hβ hγ hArc S hS
    _ ≤ 1968 * (n : ℝ) * L ^ 771 * (64 * L * Real.sqrt (S.card : ℝ) * (n : ℝ) ^ (-(1 / 6) : ℝ)) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = 125952 * L ^ 772 * Real.sqrt (S.card : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-(1 / 6) : ℝ)) := by ring
    _ = _ := by rw [hFinal]

/-- The parts controlled by the two energy estimates can be subtracted
from the original physical sum using its exact Jacobi expansion. -/
theorem norm_b22PrimeTargetIndependentNonzero_remainder_le {p : ℕ} [Fact p.Prime]
    (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ)
    (hβ : (∑ k, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ))
    (hγ : ∀ c ∈ range 2, (∑ ℓ, ‖γ c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ))
    (hArc : b22PrimeInteriorKernelBudget (2 * p) < 1)
    (hExpansion : b22PrimeTargetIndependentNonzero (2 * p) =
      b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorJacobiBlock p))
    (S : Finset (DirichletCharacter ℂ p)) (hS : 1 ∉ S) :
    ‖b22PrimeTargetIndependentNonzero (2 * p) -
        b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorBothPrincipalBlock p) -
        b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S))‖ ≤
      755712 * logBudget (2 * p) ^ 772 * (((2 * p : ℕ) : ℝ) ^ (1 / 3 : ℝ)) +
      125952 * logBudget (2 * p) ^ 772 * Real.sqrt (S.card : ℝ) * (((2 * p : ℕ) : ℝ) ^ (5 / 6 : ℝ)) := by
  rw [hExpansion, b22PrimeJacobiBlockSum_partition p β γ S hS]
  let B := b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorBothPrincipalBlock p)
  let E := b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorSinglePrincipalAndInverseBlock p)
  let P := b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p S)
  let D := b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S))
  change ‖B + E + P + D - B - D‖ ≤ _
  rw [show B + E + P + D - B - D = E + P by abel]
  exact (norm_add_le E P).trans (add_le_add
    (norm_b22PrimeJacobiBlockSum_singlePrincipalAndInverse_power β γ hβ hγ hArc)
    (norm_b22PrimeJacobiBlockSum_nonprincipalProducts_power β γ hβ hγ hArc S hS))

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeDenseRecovery

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- The coefficients used to isolate the remaining products retain the exact
physical gates and their bounded Fourier masses. -/
structure B22PrimeJacobiExpansion (p : ℕ) [Fact p.Prime] where
  shortCoeff : B22RatioFrequency (2 * p) → ℂ
  carryCoeff : ℕ → B22CarryFrequency p → ℂ
  shortBound : (∑ k, ‖shortCoeff k‖) ≤ 2 + Real.log 37 + 3 * Real.log (edgeTwo (2 * p) : ℝ)
  carryBound : ∀ c ∈ range 2, (∑ ℓ, ‖carryCoeff c ℓ‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)
  shortGate : ∀ a ∈ atoms (2 * p) .second, ∀ b ∈ atoms (2 * p) .second,
    (if ¬balancedShorts (2 * p) a b then (1 : ℂ) else 0) =
      ∑ k, shortCoeff k * b22RatioLeftPhase (2 * p) k a.short * b22RatioRightPhase (2 * p) k b.short
  carryGate : ∀ c ∈ range 2, ∀ u v : ZMod p,
    (if b22PrimeCarry u v = c then (1 : ℂ) else 0) = ∑ ℓ, carryCoeff c ℓ * b22CarryPhase ℓ u * b22CarryPhase ℓ v
  expansion : b22PrimeTargetIndependentNonzero (2 * p) =
    b22PrimeJacobiBlockSum p shortCoeff carryCoeff (b22PrimeInteriorJacobiBlock p)

theorem eventually_b22PrimeJacobiExpansion_exists :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      Nonempty (B22PrimeJacobiExpansion p) := by
  filter_upwards [eventually_b22PrimeTarget_gates] with p hP
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2, hSL, hSU, hL, hU, _⟩ := hP
  have hpOdd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨β, γ, hβ, hγ, hShort, hCarry, hEq⟩ :=
    b22PrimeTargetIndependentNonzero_eq_jacobi hpOdd hSL hSU hL hU
  exact ⟨⟨β, γ, hβ, hγ, hShort, hCarry, hEq⟩⟩

def b22PrimeDenseProductValue {p : ℕ} [Fact p.Prime] (E : B22PrimeJacobiExpansion p)
    (S : Finset (DirichletCharacter ℂ p)) : ℂ :=
  b22PrimeJacobiBlockSum p E.shortCoeff E.carryCoeff
    (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S))

/-- The open twice-prime, nonzero-offset task after removing the proven
principal and sparse parts. It uses the same dyadic exceptional targets. -/
def B22PrimeDenseNonzeroOnExceptional : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
    ∀ p : ℕ, ∀ hp : p.Prime, n = 2 * p →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ (E : B22PrimeJacobiExpansion p) (S : Finset (DirichletCharacter ℂ p)),
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
          ‖b22PrimeDenseProductValue E S‖ ≤ ε * (n : ℝ)

private theorem tendsto_b22LogBudget_atTop : Tendsto logBudget atTop atTop := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n : ℕ => show Real.log ((n : ℝ) + 2) ≤ logBudget n by
    unfold logBudget; linarith) (Real.tendsto_log_atTop.comp hCast)

private theorem eventually_b22PrimeDenseProduct_error (hμ : B22UnweightedMoebiusLogBound)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      ∀ (E : B22PrimeJacobiExpansion p) (S : Finset (DirichletCharacter ℂ p)), 1 ∉ S →
        (S.card : ℝ) ≤ (((2 * p : ℕ) : ℝ) ^ (1 / 6 : ℝ)) →
        ‖b22PrimeTargetIndependentNonzero (2 * p) - b22PrimeDenseProductValue E S‖ ≤ ε * ((2 * p : ℕ) : ℝ) := by
  obtain ⟨C, hC, hPrincipal⟩ := eventually_norm_b22PrimePrincipalPhysicalValue_le hμ 1
  have hL := tendsto_b22TwiceTarget_atTop.eventually
    (tendsto_b22LogBudget_atTop.eventually (eventually_ge_atTop (C / (ε / 2))))
  have hPow := ((tendsto_rpow_atTop (show 0 < (1 / 24 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_b22TwiceTarget_atTop)).eventually
      (eventually_ge_atTop (881664 / (ε / 2)))
  have hLog := tendsto_b22TwiceTarget_atTop.eventually
    (eventually_logBudget_pow_le_rpow 772 (show 0 < (1 / 24 : ℝ) by norm_num))
  filter_upwards [hPrincipal, hL, hPow, hLog, eventually_b22PrimeTarget_gates] with p hP hBudget hBig hSmall hG
  intro hp
  letI : Fact p.Prime := ⟨hp⟩
  intro E S hS hCard
  let n := 2 * p
  let L := logBudget n
  let N := (n : ℝ)
  have hn1 : 1 ≤ N := by dsimp only [N, n]; exact_mod_cast (show 1 ≤ 2 * p by have := hp.pos; omega)
  have hn0 : 0 < N := zero_lt_one.trans_le hn1
  have hL0 : 0 < L := zero_lt_one.trans_le (one_le_logBudget n)
  have hHalf : 0 < ε / 2 := half_pos hε
  have hHB : C ≤ ε / 2 * L := by
    exact (div_le_iff₀ hHalf).mp hBudget |>.trans_eq (mul_comm _ _)
  have hBP : ‖b22PrimeJacobiBlockSum p E.shortCoeff E.carryCoeff (b22PrimeInteriorBothPrincipalBlock p)‖ ≤
      ε / 2 * N := by
    rw [b22PrimeJacobiBlockSum_bothPrincipal_eq_gateMass E.shortCoeff E.carryCoeff E.shortGate E.carryGate]
    change ‖b22PrimePrincipalPhysicalValue p‖ ≤ ε / 2 * N
    have hh : ‖b22PrimePrincipalPhysicalValue p‖ ≤ C * N / L := by
      simpa only [pow_one, N, n, L] using hP hp
    exact hh.trans ((div_le_iff₀ hL0).mpr (by nlinarith only [hHB, mul_le_mul_of_nonneg_right hHB hn0.le]))
  have hA : b22PrimeInteriorKernelBudget n < 1 := hG.2.2.2.2.2
  have hSq : Real.sqrt (S.card : ℝ) ≤ N ^ (1 / 12 : ℝ) := by
    refine (Real.sqrt_le_sqrt hCard).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
    norm_num
  have hLarge : 881664 ≤ ε / 2 * N ^ (1 / 24 : ℝ) :=
    (div_le_iff₀ hHalf).mp hBig |>.trans_eq (mul_comm _ _)
  let B := b22PrimeJacobiBlockSum p E.shortCoeff E.carryCoeff (b22PrimeInteriorBothPrincipalBlock p)
  let A := b22PrimeTargetIndependentNonzero n - B - b22PrimeDenseProductValue E S
  have hA' : ‖A‖ ≤ ε / 2 * N := by
    calc
      _ ≤ 755712 * L ^ 772 * N ^ (1 / 3 : ℝ) + 125952 * L ^ 772 * Real.sqrt (S.card : ℝ) * N ^ (5 / 6 : ℝ) :=
        norm_b22PrimeTargetIndependentNonzero_remainder_le E.shortCoeff E.carryCoeff E.shortBound E.carryBound
          hA E.expansion S hS
      _ ≤ 755712 * L ^ 772 * N ^ (11 / 12 : ℝ) + 125952 * L ^ 772 * N ^ (1 / 12 : ℝ) * N ^ (5 / 6 : ℝ) :=
        (add_le_add)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity))
      _ = 881664 * L ^ 772 * N ^ (11 / 12 : ℝ) := by
        rw [mul_assoc (125952 * L ^ 772), ← Real.rpow_add hn0, show (1 / 12 : ℝ) + 5 / 6 = 11 / 12 by norm_num]
        ring
      _ ≤ 881664 * (N ^ (1 / 24 : ℝ)) * N ^ (11 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by norm_num)) (by positivity)
      _ = 881664 * N ^ (23 / 24 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
        norm_num
      _ ≤ (ε / 2 * N ^ (1 / 24 : ℝ)) * N ^ (23 / 24 : ℝ) :=
        mul_le_mul_of_nonneg_right hLarge (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num
  change ‖b22PrimeTargetIndependentNonzero n - b22PrimeDenseProductValue E S‖ ≤ ε * N
  rw [show b22PrimeTargetIndependentNonzero n - b22PrimeDenseProductValue E S = A + B by unfold A; abel]
  exact (norm_add_le A B).trans ((add_le_add hA' hBP).trans_eq (by ring))

theorem b22_prime_dense_nonzero_recovery (hμ : B22UnweightedMoebiusLogBound)
    (hDense : B22PrimeDenseNonzeroOnExceptional) : B22PrimeNonzeroOnExceptional := by
  intro e he
  obtain ⟨X, hX⟩ := hDense (e / 2) (half_pos he)
  obtain ⟨P, hP⟩ := eventually_atTop.mp (eventually_b22PrimeDenseProduct_error hμ (half_pos he))
  refine ⟨max X (2 * P), fun k n hk hn => ?_⟩
  change ‖(if b22TwicePrime n then b22PrimeTargetIndependentNonzero n else 0)‖ ≤ e * (n : ℝ)
  by_cases h : b22TwicePrime n
  · rw [ite_eq_left h]
    obtain ⟨p, hp, rfl⟩ := h
    letI : Fact p.Prime := ⟨hp⟩
    have hN : 2 ^ k ≤ 2 * p := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hpP : P ≤ p := by have := (le_max_right X (2 * P)).trans (hk.trans hN); omega
    obtain ⟨E, S, hS, hCard, hDense'⟩ :=
      hX k (2 * p) ((le_max_left ..).trans hk) hn p hp rfl
    have hE := hP p hpP hp E S hS hCard
    rw [show b22PrimeTargetIndependentNonzero (2 * p) =
        (b22PrimeTargetIndependentNonzero (2 * p) - b22PrimeDenseProductValue E S) + b22PrimeDenseProductValue E S by abel]
    exact (norm_add_le _ _).trans ((add_le_add hE hDense').trans_eq (by ring))
  · rw [ite_eq_right h, norm_zero]
    positivity

/-- The dense statement with the exact bounded-mass Fourier gates is
equivalent to the original twice-prime nonzero statement on the same targets. -/
theorem b22_prime_dense_iff_nonzero (hμ : B22UnweightedMoebiusLogBound) :
    B22PrimeDenseNonzeroOnExceptional ↔ B22PrimeNonzeroOnExceptional := by
  refine ⟨b22_prime_dense_nonzero_recovery hμ, ?_⟩
  intro h e he
  obtain ⟨X, hX⟩ := h (e / 2) (half_pos he)
  obtain ⟨P, hP⟩ := eventually_atTop.mp
    ((eventually_b22PrimeDenseProduct_error hμ (half_pos he)).and eventually_b22PrimeJacobiExpansion_exists)
  refine ⟨max X (2 * P), fun k n hk hn p hp heq => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hn0 : 2 ^ k ≤ n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
  have hpP : P ≤ p := by have := (le_max_right X (2 * P)).trans (hk.trans hn0); omega
  obtain ⟨E⟩ := (hP p hpP).2 hp
  have hCard : ((∅ : Finset (DirichletCharacter ℂ p)).card : ℝ) ≤ (((2 * p : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by
    simp only [card_empty, Nat.cast_zero]
    positivity
  have hDiff := (hP p hpP).1 hp E ∅ (by simp) hCard
  have hTwice : b22TwicePrime n := ⟨p, hp, heq⟩
  have hOrig := hX k n ((le_max_left X (2 * P)).trans hk) hn
  change ‖(if b22TwicePrime n then b22PrimeTargetIndependentNonzero n else 0)‖ ≤ e / 2 * (n : ℝ) at hOrig
  rw [ite_eq_left hTwice] at hOrig
  refine ⟨E, ∅, by simp, heq.symm ▸ hCard, ?_⟩
  rw [heq] at hOrig ⊢
  let B := b22PrimeTargetIndependentNonzero (2 * p)
  let D := b22PrimeDenseProductValue E ∅
  change ‖D‖ ≤ e * ((2 * p : ℕ) : ℝ)
  rw [show D = B - (B - D) by abel]
  exact (norm_sub_le B (B - D)).trans ((add_le_add hOrig hDiff).trans_eq (by ring))

theorem b22_prime_dense_separated_recovery (hμ : B22UnweightedMoebiusLogBound)
    (hZero : B22PrimeExactOnExceptional) (hDense : B22PrimeDenseNonzeroOnExceptional)
    (hOther : B22OtherEvenOnExceptional) : B22Separated :=
  b22_prime_target_split_separated_recovery hZero (b22_prime_dense_nonzero_recovery hμ hDense) hOther

end

end B22PrimeDenseNonzeroProof

end


open Finset Filter MeasureTheory
namespace B22PrimeDenseNonzeroProof

set_option maxHeartbeats 1400000 in
def B22CatalogueExact : Prop := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) →
      ‖@ite ℂ (twicePrime n) (Classical.propDecidable _)
          (totalValue n (fun x y => logInteriorCut n x y ∧ x + y = n)) 0‖ ≤ e * (n : ℝ)

set_option maxHeartbeats 1400000 in
def B22CatalogueDense : Prop := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) →
      ∀ p : ℕ, ∀ hp : p.Prime, n = 2 * p →
      letI : Fact p.Prime := ⟨hp⟩
      let target := 2 * p
      let modulus := ratioModulus target
      letI : NeZero modulus := ⟨by dsimp only [modulus, ratioModulus]; omega⟩
      let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (k * (Label target a : ZMod modulus))
      let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
        ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
      let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
      let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
        let m := i * p + u.val
        if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
          carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
            ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
        else 0
      let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
      let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
        (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
      let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
        let h : ℤ := (u.val : ℤ) + shift
        if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
      let sheet := fun t : ℕ =>
        sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
      let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
      let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
          (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
        ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
          jacobiSum χ (ν * χ⁻¹)
      let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
          (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
        ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
          ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
            ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
      ∃ (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (S : Finset (DirichletCharacter ℂ p)),
        (∑ k : ZMod modulus, ‖β k‖) ≤ 2 + Real.log 37 + 3 * Real.log (B₂ target : ℝ) ∧
        (∀ c ∈ Finset.range 2, (∑ l : ZMod (2 * p + 1), ‖γ c l‖) ≤ 3 + Real.log (2 * p + 1 : ℕ)) ∧
        (∀ a ∈ A target (B₁ target) (B₂ target), ∀ b ∈ A target (B₁ target) (B₂ target),
          (@ite ℂ (¬selected target a b) (@instDecidableNot _ (Classical.propDecidable (selected target a b))) 1 0) =
            ∑ k : ZMod modulus, β k * leftPhase k a.2.1 * rightPhase k b.2.1) ∧
        (∀ c ∈ Finset.range 2, ∀ u v : ZMod p, (if (u.val + v.val) / p = c then (1 : ℂ) else 0) =
          ∑ l : ZMod (2 * p + 1), γ c l * carryPhase l u * carryPhase l v) ∧
        (independent target = block β γ fun d i j c k l =>
          ∑ ν : DirichletCharacter ℂ p, row d i j k l ν Finset.univ * kernelCoeff (i + j + c) ν) ∧
        1 ∉ S ∧ (S.card : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) ∧
        ‖block β γ (fun d i j c k l =>
          ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) *
            kernelCoeff (i + j + c) ν)‖ ≤ e * (n : ℝ)

set_option maxHeartbeats 1400000 in
def B22CatalogueOther : Prop := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) →
      ‖@ite ℂ (twicePrime n) (Classical.propDecidable _) 0
          (totalValue n (logInteriorCut n))‖ ≤ e * (n : ℝ)

set_option maxHeartbeats 1400000 in
def B22CatalogueParent : Prop := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let interior := fun n : ℕ =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y))
          (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
      n ∈ exceptional (2 ^ k) → ‖interior n‖ ≤ e * (n : ℝ)

set_option maxHeartbeats 1400000 in
theorem b22CatalogueExact_iff : B22CatalogueExact ↔ B22PrimeExactOnExceptional := Iff.rfl
theorem b22CatalogueOther_iff : B22CatalogueOther ↔ B22OtherEvenOnExceptional := Iff.rfl
theorem b22CatalogueParent_iff : B22CatalogueParent ↔ B22InteriorOffsetsExceptional := Iff.rfl

open scoped Classical

set_option maxHeartbeats 1400000 in
noncomputable def rawDenseRow (p : ℕ) [Fact p.Prime] (S : Finset (DirichletCharacter ℂ p)) : ℕ → ℕ → ℕ → ℕ → B22RatioFrequency (2 * p) → B22CarryFrequency p → ℂ := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    let target := 2 * p
    let modulus := ratioModulus target
    letI : NeZero modulus := ⟨by dsimp only [modulus, ratioModulus]; omega⟩
    let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
      ZMod.stdAddChar (k * (Label target a : ZMod modulus))
    let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
      ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
    let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
      ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
    let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
      let m := i * p + u.val
      if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
        carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
          ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
      else 0
    let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
    let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
      (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
    let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
      let h : ℤ := (u.val : ℤ) + shift
      if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
    let sheet := fun t : ℕ =>
      sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
    let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
    let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
        (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
      ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
        jacobiSum χ (ν * χ⁻¹)
    let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
      ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
          ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
    fun d i j c k l => ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) * kernelCoeff (i + j + c) ν

set_option maxHeartbeats 1400000 in
theorem rawDenseRow_test (p : ℕ) [Fact p.Prime] (S : Finset (DirichletCharacter ℂ p)) : rawDenseRow p S = (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S)) := by
  funext d i j c k l
  unfold rawDenseRow b22PrimeInteriorNonprincipalProductsBlock
  dsimp only
  refine Finset.sum_congr ?_ (fun ν _ => ?_)
  · ext ν
    simp
  · congr 1
    all_goals
      unfold jacobiNonprincipalProductRow
      refine Finset.sum_congr ?_ (fun χ _ => ?_)
      · ext χ <;> simp
      · rfl

set_option maxHeartbeats 1400000 in
noncomputable def rawDenseValue (p : ℕ) [Fact p.Prime] (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ) (S : Finset (DirichletCharacter ℂ p)) : ℂ := by
  classical
  exact
    let E := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let B₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let B₂ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let H : ℕ → ℕ := fun n => 256 * B₂ n * (Nat.log 2 (n + 2)) ^ 2
    let W := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ B₂ n ∧ a ≤ q ∧
      Nat.Coprime a q ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (H n : ℝ) / ((q : ℝ) * (n : ℝ))}
    let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
    let A := fun (n lo hi : ℕ) => (Finset.range (n + 1)).sigma fun m =>
      (m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a)).sigma fun a =>
        a.divisors.filter fun d => d ≤ U n
    let I := fun (n : ℕ) (h : ℤ) =>
      intervalIntegral (fun t => (W n)ᶜ.indicator (fun x => E ((h : ℝ) * x)) t)
        (0 : ℝ) 1 MeasureTheory.volume
    let selected := fun (n : ℕ) (r t : Σ _ : ℕ, Σ _ : ℕ, ℕ) => (max r.2.1 t.2.1 : ℝ) ≤ Real.exp ((1 + Real.log n) ^ (3 / 50 : ℝ)) * (min r.2.1 t.2.1 : ℝ)
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let mangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt
    let zeta : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let trunc : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f D =>
      ⟨fun k => if k ≤ D then f k else 0, by simp⟩
    let cap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
    let D := fun (n a : ℕ) => Nat.sqrt (cap n / a)
    let R := fun (n a k : ℕ) =>
      (show ArithmeticFunction ℝ from
        (M - trunc M (D n a)) * (mangoldt - trunc mangoldt (D n a)) * zeta) k
    let G := fun (n : ℕ) (u v : ℕ → ℕ → ℝ) =>
      ∑ r ∈ A n (B₁ n) (B₂ n), ∑ t ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (¬selected n r t) (@instDecidableNot _ (Classical.propDecidable (selected n r t)))
          (          ((-μ r.2.2 * u r.2.1 (r.1 / r.2.1) : ℝ) : ℂ) *
            ((-μ t.2.2 * v t.2.1 (t.1 / t.2.1) : ℝ) : ℂ) * I n ((r.1 : ℤ) + t.1 - n)) 0
    let F := fun n : ℕ => G n (R n) (R n)
    let Y := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊
    let goodPhysical := fun n m : ℕ => m.gcd n ≤ Y n ∧ ∀ b > Y n, ¬b ^ 2 ∣ m
    let marks := fun n : ℕ =>
      (Finset.Icc (U n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n
    let mark := fun n r a k : ℕ =>
      if r ∈ k.divisors then
        (mangoldt - trunc mangoldt (D n a)) r *
          (show ArithmeticFunction ℝ from (M - trunc M (D n a)) * zeta) (k / r)
      else 0
    let goodMark := fun n r a k : ℕ =>
      @ite ℝ (goodPhysical n (a * k)) (Classical.propDecidable _) (mark n r a k) 0
    let offMark := fun n r s a k : ℕ =>
      @ite ℝ (¬s ∣ a * k) (Classical.propDecidable _) (goodMark n r a k) 0
    let near := fun n r s : ℕ =>
      let lower := ⌈(n : ℝ) ^ (3 / 8 : ℝ)⌉₊
      let radius := ⌊(n : ℝ) ^ (1 / 32 : ℝ)⌋₊
      lower ≤ r ∧ lower ≤ s ∧ r ≠ s ∧ r ≤ s + radius ∧ s ≤ r + radius
    let pairWeight := fun (n : ℕ) (a b : Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      @ite ℂ (a.1.gcd b.1 ≤ Y n ^ 2 ∧ ¬selected n a b)
        (@instDecidableAnd _ _ ((a.1.gcd b.1).decLe (Y n ^ 2))
          (@instDecidableNot _ (Classical.propDecidable (selected n a b))))
        (∑ r ∈ marks n, ∑ s ∈ marks n,
          @ite ℂ (near n r s) (Classical.propDecidable _) 0
            (((-μ a.2.2 * offMark n r s a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
              ((-μ b.2.2 * offMark n s r b.2.1 (b.1 / b.2.1) : ℝ) : ℂ))) 0
    let physicalCoefficient := fun n x y : ℕ =>
      ∑ a ∈ (A n (B₁ n) (B₂ n)).filter (fun a => a.1 = x),
        ∑ b ∈ (A n (B₁ n) (B₂ n)).filter (fun b => b.1 = y), pairWeight n a b
    let closeOffset := fun n m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ B₁ n
    let lowPhysical := fun n x y : ℕ =>
      let level := ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊
      x ≤ level ∨ y ≤ level
    let endpoint := fun n m : ℕ =>
      let level := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      m ≤ level ∨ 2 * n - level ≤ m
    let exceptional := fun X : ℕ =>
      ((Finset.Icc X (2 * X)).filter Even).filter (fun n =>
        (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖F n‖)
    let twicePrime := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = 2 * p
    let logBudget := fun n : ℕ => 1 + Real.log ((n : ℝ) + 2)
    let logCutoff := fun n : ℕ => ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + (1 : ℕ))⌋₊
    let close := fun n J m : ℕ => m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J
    let largeGcd := fun n m : ℕ =>
      m ≠ n ∧ ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ < ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    let interiorCut := fun n x y : ℕ =>
      ¬closeOffset n (x + y) ∧ ¬lowPhysical n x y ∧ ¬endpoint n (x + y)
    let widerCut := fun n x y : ℕ =>
      interiorCut n x y ∧ ¬close n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)
    let gcdCut := fun n x y : ℕ => widerCut n x y ∧ ¬largeGcd n (x + y)
    let logInteriorCut := fun n x y : ℕ => gcdCut n x y ∧ ¬close n (logCutoff n) (x + y)
    let totalValue := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ x ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n,
        @ite ℂ (P x y) (Classical.propDecidable _) (physicalCoefficient n x y * I n ((x : ℤ) + y - n)) 0
    let Label := fun n a : ℕ => ⌊(8 * (B₂ n : ℝ) ^ 2) * Real.log (a : ℝ)⌋
    let ratioModulus := fun n : ℕ => 4 * ((Label n (B₂ n)).toNat + 1) + 1
    let goodRest := fun n a j : ℕ =>
      @ite ℝ (goodPhysical n (a * j)) (Classical.propDecidable _) (R n a j) 0
    let independentAt := fun (n : ℕ) (P : ℕ → ℕ → Prop) =>
      ∑ a ∈ A n (B₁ n) (B₂ n), ∑ b ∈ A n (B₁ n) (B₂ n),
        @ite ℂ (P a.1 b.1 ∧ ¬selected n a b)
          (@instDecidableAnd _ _ (Classical.propDecidable _) (@instDecidableNot _ (Classical.propDecidable _)))
          (((-μ a.2.2 * goodRest n a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) *
            ((-μ b.2.2 * goodRest n b.2.1 (b.1 / b.2.1) : ℝ) : ℂ) * I n ((a.1 : ℤ) + b.1 - n)) 0
    let independent := fun n : ℕ =>
      independentAt n (fun x y => x.gcd y ≤ Y n ^ 2 ∧ (logInteriorCut n x y ∧ x + y ≠ n))
    let divisorIndicator : ℕ → ArithmeticFunction ℂ := fun Z =>
      ⟨fun m => if Z < m then 1 else 0, by simp⟩
    let convolution := fun (a b : ArithmeticFunction ℂ) => (a * b : ArithmeticFunction ℂ)
    let commonCoeff := fun (Z d : ℕ) =>
      (if d = 1 then (1 : ℂ) else 0) -
        convolution (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (divisorIndicator Z) d
    let interiorGap := fun n : ℕ =>
      max (B₁ n) (max ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (logCutoff n))
    let totalGate := fun n m : ℕ =>
      let edge := ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊
      edge < m ∧ m < 2 * n - edge ∧ (m + interiorGap n < n ∨ n + interiorGap n < m)
    let target := 2 * p
    let modulus := ratioModulus target
    letI : NeZero modulus := ⟨by dsimp only [modulus, ratioModulus]; omega⟩
    let leftPhase := fun (k : ZMod modulus) (a : ℕ) =>
      ZMod.stdAddChar (k * (Label target a : ZMod modulus))
    let rightPhase := fun (k : ZMod modulus) (a : ℕ) =>
      ZMod.stdAddChar (-(k * (Label target a : ZMod modulus)))
    let carryPhase := fun (l : ZMod (2 * p + 1)) (u : ZMod p) =>
      ZMod.stdAddChar (l * (u.val : ZMod (2 * p + 1)))
    let inputAt := fun (P : ℕ → Prop) (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (u : ZMod p) =>
      let m := i * p + u.val
      if u ≠ 0 ∧ m ∈ Finset.Icc 1 target ∧ d ∣ m ∧ P m then
        carryPhase l u * ∑ a ∈ (A target (B₁ target) (B₂ target)).filter (fun a => a.1 = 1 * m),
          ((-μ a.2.2 * goodRest target a.2.1 (a.1 / a.2.1) : ℝ) : ℂ) * z a.2.1
      else 0
    let input := inputAt (fun m => ⌊(target : ℝ) ^ (5 / 8 : ℝ)⌋₊ < m)
    let transform := fun (d i : ℕ) (z : ℕ → ℂ) (l : ZMod (2 * p + 1)) (χ : DirichletCharacter ℂ p) =>
      (∑ u : ZMod p, input d i z l u * χ⁻¹ u) / ((p - 1 : ℕ) : ℂ)
    let sheetAt := fun (P : ℕ → Prop) (shift : ℤ) (u : ZMod p) =>
      let h : ℤ := (u.val : ℤ) + shift
      if u ≠ 0 ∧ P u.val ∧ h ≠ 0 then I target h else 0
    let sheet := fun t : ℕ =>
      sheetAt (fun z => totalGate target (t * p + z)) (((t * p : ℕ) : ℤ) - (target : ℤ))
    let kernelCoeff := fun (t : ℕ) (ν : DirichletCharacter ℂ p) => ∑ u : ZMod p, sheet t u * ν u
    let row := fun (d i j : ℕ) (k : ZMod modulus) (l : ZMod (2 * p + 1))
        (ν : DirichletCharacter ℂ p) (T : Finset (DirichletCharacter ℂ p)) =>
      ∑ χ ∈ T, transform d i (leftPhase k) l χ * transform d j (rightPhase k) l (ν * χ⁻¹) *
        jacobiSum χ (ν * χ⁻¹)
    let block := fun (β : ZMod modulus → ℂ) (γ : ℕ → ZMod (2 * p + 1) → ℂ)
        (G : ℕ → ℕ → ℕ → ℕ → ZMod modulus → ZMod (2 * p + 1) → ℂ) =>
      ∑ k : ZMod modulus, β k * ∑ d ∈ Finset.Icc 1 target, commonCoeff (Y target ^ 2) d *
        ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
          ∑ l : ZMod (2 * p + 1), γ c l * G d i j c k l
    block β γ fun d i j c k l => ∑ ν ∈ (Finset.univ.erase 1) \ S, row d i j k l ν ((Finset.univ.erase 1).erase ν) * kernelCoeff (i + j + c) ν

set_option maxHeartbeats 1400000 in
theorem rawDenseValue_test (p : ℕ) [Fact p.Prime] (β : B22RatioFrequency (2 * p) → ℂ) (γ : ℕ → B22CarryFrequency p → ℂ) (S : Finset (DirichletCharacter ℂ p)) : rawDenseValue p β γ S = (b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S))) := by
  change b22PrimeJacobiBlockSum p β γ (rawDenseRow p S) =
    b22PrimeJacobiBlockSum p β γ (b22PrimeInteriorNonprincipalProductsBlock p ((univ.erase 1) \ S))
  rw [rawDenseRow_test]

set_option maxHeartbeats 1400000 in
theorem b22CatalogueDense_iff : B22CatalogueDense ↔ B22PrimeDenseNonzeroOnExceptional := by
  constructor
  · intro h e he
    obtain ⟨X, hX⟩ := h e he
    refine ⟨X, fun k n hk hn p hp heq => ?_⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨β, γ, S, hβ, hγ, hShort, hCarry, hEq, hS, hCard, hDense⟩ := hX k n hk hn p hp heq
    let E : B22PrimeJacobiExpansion p :=
      ⟨β, γ, hβ, hγ, hShort, hCarry, by
        refine Eq.trans ?_ (hEq.trans ?_)
        · rfl
        · rfl⟩
    refine ⟨E, S, hS, hCard, ?_⟩
    change ‖rawDenseValue p β γ S‖ ≤ e * (n : ℝ) at hDense
    exact (congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ)) (rawDenseValue_test p β γ S)).mp hDense
  · intro h e he
    obtain ⟨X, hX⟩ := h e he
    refine ⟨X, fun k n hk hn p hp heq => ?_⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, S, hS, hCard, hDense⟩ := hX k n hk hn p hp heq
    refine ⟨E.shortCoeff, E.carryCoeff, S, ?_, ?_, ?_, ?_, ?_, hS, hCard, ?_⟩
    · exact E.shortBound
    · exact E.carryBound
    · exact E.shortGate
    · exact E.carryGate
    · refine Eq.trans ?_ (E.expansion.trans ?_)
      · rfl
      · rfl
    · change ‖rawDenseValue p E.shortCoeff E.carryCoeff S‖ ≤ e * (n : ℝ)
      exact (congrArg (fun z : ℂ => ‖z‖ ≤ e * (n : ℝ))
        (rawDenseValue_test p E.shortCoeff E.carryCoeff S).symm).mp hDense

end B22PrimeDenseNonzeroProof
