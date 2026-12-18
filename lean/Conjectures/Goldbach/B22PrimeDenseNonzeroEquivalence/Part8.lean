import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part7

section

-- B22PrimeDenseNonzeroProof.B22PhysicalWindowSavings

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22CloseNonzeroTotal (n J m : ℕ) : Prop :=
  m ≠ n ∧ ((m : ℤ) - (n : ℤ)).natAbs ≤ J

theorem b22Height_le_logBudget_rpow_third {n : ℕ} (hn : 1 ≤ n) :
    (height n : ℝ) ≤ 1024 * logBudget n ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let L := logBudget n
  let k := Nat.log 2 (n + 2)
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hk : (k : ℝ) ≤ 2 * L := by
    have h := log2_nat_le_two_log (show 0 < n + 2 by omega)
    push_cast at h
    dsimp only [k, L, logBudget]
    linarith only [h]
  calc
    _ = 256 * ((edgeTwo n : ℝ) * (k : ℝ) ^ 2) := by
      unfold height
      dsimp only [k]
      push_cast
      ring
    _ ≤ 256 * ((n : ℝ) ^ (1 / 3 : ℝ) * (2 * L) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hQ (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2) (sq_nonneg _) (by positivity))
        (by norm_num)
    _ = _ := by dsimp only [L]; ring

private theorem b22Height_mul_edgeTwo_le {n : ℕ} (hn : 1 ≤ n) :
    (height n : ℝ) * (edgeTwo n : ℝ) ≤
      1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ (1024 * logBudget n ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul (b22Height_le_logBudget_rpow_third hn) hQ (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn0]; norm_num

/-- The close nonzero offsets allow a pointwise bound even when all prime
marks, signed atomic weights and the separation cut are kept. -/
theorem b22OtherMark_closeOffset_finite {n J : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22CloseNonzeroTotal n J (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4096 * (J : ℝ) * (T ^ 8 * logBudget n ^ 4) * (n : ℝ) ^ (2 / 3 : ℝ) := by
  let M := (Icc (n - J) (n + J)).erase n
  let W := T ^ 8 * logBudget n ^ 2
  let Q := edgeTwo n
  let w := b22NormalizedArcWidth n
  have hM (x : ℕ) (_hx : x ∈ Icc 1 n) (y : ℕ) (_hy : y ∈ Icc 1 n) (h : P x y) : x + y ∈ M := by
    obtain ⟨hne, habs⟩ := hP x y h
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hCard : (M.card : ℝ) ≤ 2 * (J : ℝ) := by
    have hCenter : n ∈ Icc (n - J) (n + J) := mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
    have h : M.card ≤ 2 * J := by
      rw [show M = (Icc (n - J) (n + J)).erase n from rfl, card_erase_of_mem hCenter, Nat.card_Icc]
      omega
    exact_mod_cast h
  have hKernel : (∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) ≤ (2 * (J : ℝ)) * (2 * w * (Q : ℝ)) := by
    have hW : 0 ≤ w := by unfold w b22NormalizedArcWidth; positivity
    calc
      _ ≤ ∑ _ ∈ M, 2 * w * (Q : ℝ) := by
        refine sum_le_sum fun m hm => ?_
        have hne := (mem_erase.mp hm).1
        exact b22Kernel_norm_le_width_of_ne_zero hn hArc (by omega)
      _ = (M.card : ℝ) * (2 * w * (Q : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ (n : ℝ) * W * ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM
        (fun m _ => b22PhysicalPairsAtTotal_card_le n m P)
    _ ≤ (n : ℝ) * W * (2 * (J : ℝ) * (2 * w * (Q : ℝ))) :=
      mul_le_mul_of_nonneg_left hKernel (by dsimp only [W]; positivity)
    _ = (4 * (J : ℝ) * W) * ((height n : ℝ) * (Q : ℝ)) := by
      dsimp only [w, b22NormalizedArcWidth]
      field_simp [hn0.ne']
      ring
    _ ≤ (4 * (J : ℝ) * W) * (1024 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (b22Height_mul_edgeTwo_le hn) (by dsimp only [W]; positivity)
    _ = _ := by dsimp only [W]; ring

theorem b22OtherMark_closeOffset_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (2 / 3 + θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 4096) (j := 8) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hCut : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ ≤ _ := b22OtherMark_closeOffset_finite hn hT hDiv hArc (hP n)
    _ ≤ 4096 * (n : ℝ) ^ θ * (T ^ 8 * logBudget n ^ 4) * (n : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (by norm_num)) (by positivity))
        (by positivity)
    _ = _ := by
      have hPow : (n : ℝ) ^ (2 / 3 + θ) = (n : ℝ) ^ θ * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_add hn0, mul_comm]
      rw [hPow]
      ring

theorem b22OtherMark_closeOffset_saving {θ : ℝ} (hθ : θ < 1 / 3) {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (2 / 3 + θ : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_closeOffset_power hP)

private theorem b22PhysicalPairsAtTotal_card_le_low {n m Y : ℕ} {P : ℕ → ℕ → Prop}
    (hP : ∀ x y, P x y → x ≤ Y ∨ y ≤ Y) :
    (b22PhysicalPairsAtTotal n m P).card ≤ 2 * Y := by
  let F := b22PhysicalPairsAtTotal n m P
  let L := F.filter (fun p => p.1 ≤ Y)
  let R := F.filter (fun p => p.2 ≤ Y)
  have hCover : F ⊆ L ∪ R := by
    intro p hp
    have hp' : P p.1 p.2 := (mem_filter.mp (mem_filter.mp hp).1).2
    rcases hP _ _ hp' with h | h
    · exact mem_union_left R (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right L (mem_filter.mpr ⟨hp,h⟩)
  have hL : L.card ≤ Y := by
    have hBound : L.card ≤ (Icc 1 Y).card := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        obtain ⟨hpF, hpY⟩ := mem_filter.mp hp
        have hx := (mem_product.mp (mem_filter.mp (mem_filter.mp hpF).1).1).1
        exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1, hpY⟩
      · intro p hp q hq he
        have ht := (mem_filter.mp (mem_filter.mp (show p ∈ L from hp)).1).2
        have hu := (mem_filter.mp (mem_filter.mp (show q ∈ L from hq)).1).2
        exact Prod.ext he (by omega)
    simpa [Nat.card_Icc] using hBound
  have hR : R.card ≤ Y := by
    have hBound : R.card ≤ (Icc 1 Y).card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hpF, hpY⟩ := mem_filter.mp hp
        have hy := (mem_product.mp (mem_filter.mp (mem_filter.mp hpF).1).1).2
        exact mem_Icc.mpr ⟨(mem_Icc.mp hy).1, hpY⟩
      · intro p hp q hq he
        have ht := (mem_filter.mp (mem_filter.mp (show p ∈ R from hp)).1).2
        have hu := (mem_filter.mp (mem_filter.mp (show q ∈ R from hq)).1).2
        exact Prod.ext (by omega) he
    simpa [Nat.card_Icc] using hBound
  exact ((card_le_card hCover).trans (card_union_le L R)).trans (by omega)

theorem b22OtherMark_lowPhysical_finite {n Y : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → x ≤ Y ∨ y ≤ Y) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      6 * (Y : ℝ) * (edgeTwo n : ℝ) * (T ^ 8 * logBudget n ^ 4) := by
  let M := Icc 0 (2 * n)
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (_ : P x y) : x + y ∈ M :=
    mem_Icc.mpr ⟨Nat.zero_le _, (Nat.add_le_add (mem_Icc.mp hx).2 (mem_Icc.mp hy).2).trans_eq (by omega)⟩
  calc
    _ ≤ ((2 * Y : ℕ) : ℝ) * (T ^ 8 * logBudget n ^ 2) *
        ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM
        (fun _ _ => b22PhysicalPairsAtTotal_card_le_low hP)
    _ ≤ ((2 * Y : ℕ) : ℝ) * (T ^ 8 * logBudget n ^ 2) * (3 * (edgeTwo n : ℝ) * logBudget n ^ 2) :=
      mul_le_mul_of_nonneg_left (b22KernelAbsoluteMass_le hn hArc) (by positivity)
    _ = _ := by push_cast; ring

theorem b22OtherMark_lowPhysical_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → x ≤ ⌊(n : ℝ) ^ θ⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ θ⌋₊)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (1 / 3 + θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 6) (j := 8) (k := 4)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hCut : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hQ : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ _ := b22OtherMark_lowPhysical_finite hn hT hDiv hArc (hP n)
    _ ≤ 6 * (n : ℝ) ^ θ * (n : ℝ) ^ (1 / 3 : ℝ) * (T ^ 8 * logBudget n ^ 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hCut (by norm_num)) hQ (by positivity) (by positivity))
        (by positivity)
    _ = _ := by
      have hPow : (n : ℝ) ^ (1 / 3 + θ) = (n : ℝ) ^ θ * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_add hn0, mul_comm]
      rw [hPow]
      ring

theorem b22OtherMark_lowPhysical_saving {θ : ℝ} (hθ : θ < 2 / 3) {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → x ≤ ⌊(n : ℝ) ^ θ⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ θ⌋₊) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (1 / 3 + θ : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_lowPhysical_power hP)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PhysicalEndpointTotals

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget)

def b22EndpointTotal (n Y m : ℕ) : Prop := m ≤ Y ∨ 2 * n - Y ≤ m

/-- In an endpoint window there are at most Y+1 physical pairs per total,
and the nonzero offset is comparable to the target. -/
theorem b22OtherMark_endpointTotal_finite {n Y : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hY : 2 * Y ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22EndpointTotal n Y (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4 * ((Y : ℝ) + 1) ^ 2 * (T ^ 9 * logBudget n ^ 2) * ((edgeTwo n : ℝ) / n) := by
  let M := Icc 0 Y ∪ Icc (2 * n - Y) (2 * n)
  let K (m : ℕ) := ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖
  let k (m : ℕ) := ((m : ℤ) - (n : ℤ)).natAbs
  let W := T ^ 8 * logBudget n ^ 2
  let C := 2 * (edgeTwo n : ℝ) * T / n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hT0 := zero_le_one.trans hT
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (h : P x y) : x + y ∈ M := by
    have hxy := Nat.add_le_add (mem_Icc.mp hx).2 (mem_Icc.mp hy).2
    rcases hP x y h with h | h
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.zero_le _, h⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨h, by omega⟩)
  have hCount (m : ℕ) (hm : m ∈ M) : (b22PhysicalPairsAtTotal n m P).card ≤ Y + 1 := by
    rcases mem_union.mp hm with h | h
    · have hMax := (mem_Icc.mp h).2
      refine (b22PhysicalPairsAtTotal_card_le_first (I := Icc 0 Y) (fun p hp => ?_)).trans ?_
      · have hEq := (mem_filter.mp hp).2
        exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · simp [Nat.card_Icc]
    · have hMin := (mem_Icc.mp h).1
      refine (b22PhysicalPairsAtTotal_card_le_first (I := Icc (n - Y) n) (fun p hp => ?_)).trans ?_
      · have hEq := (mem_filter.mp hp).2
        obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
        have hy' := (mem_Icc.mp hy).2
        exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp hx).2⟩
      · rw [Nat.card_Icc]
        omega
  have hCard : (M.card : ℝ) ≤ 2 * ((Y : ℝ) + 1) := by
    have hNat : M.card ≤ 2 * (Y + 1) := by
      refine (card_union_le (Icc 0 Y) (Icc (2 * n - Y) (2 * n))).trans ?_
      rw [Nat.card_Icc, Nat.card_Icc]
      omega
    exact_mod_cast hNat
  have hOff (m : ℕ) (hm : m ∈ M) : m ≠ n ∧ n ≤ 2 * k m ∧ k m ≤ n := by
    dsimp only [k]
    rcases mem_union.mp hm with h | h
    · have hMax := (mem_Icc.mp h).2
      exact ⟨by omega, by omega, by omega⟩
    · obtain ⟨hMin, hMax⟩ := mem_Icc.mp h
      exact ⟨by omega, by omega, by omega⟩
  have hEach (m : ℕ) (hm : m ∈ M) : K m ≤ C := by
    obtain ⟨hne, hLo, hHi⟩ := hOff m hm
    have hkR : (0 : ℝ) < k m := by exact_mod_cast (show 0 < k m by omega)
    have hLoR : (n : ℝ) ≤ 2 * (k m : ℝ) := by exact_mod_cast hLo
    have hQ0 : 0 ≤ (edgeTwo n : ℝ) := Nat.cast_nonneg _
    have hStep : (edgeTwo n : ℝ) * T / (k m : ℝ) ≤ C := by
      dsimp only [C]
      apply (div_le_div_iff₀ hkR hn0).2
      calc
        _ ≤ ((edgeTwo n : ℝ) * T) * (2 * (k m : ℝ)) :=
          mul_le_mul_of_nonneg_left hLoR (mul_nonneg hQ0 hT0)
        _ = _ := by ring
    calc
      _ ≤ (edgeTwo n : ℝ) * ((k m).divisors.card : ℝ) / (k m : ℝ) :=
        b22Kernel_norm_le_divisorTail hn hArc (by omega)
      _ ≤ (edgeTwo n : ℝ) * T / (k m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hDiv (k m) hHi) hQ0) hkR.le
      _ ≤ _ := hStep
  have hMass : (∑ m ∈ M, K m) ≤ 2 * ((Y : ℝ) + 1) * C := by
    calc
      _ ≤ ∑ _ ∈ M, C := sum_le_sum hEach
      _ = (M.card : ℝ) * C := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard hC
  calc
    _ ≤ ((Y + 1 : ℕ) : ℝ) * W * ∑ m ∈ M, K m :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM hCount
    _ ≤ ((Y + 1 : ℕ) : ℝ) * W * (2 * ((Y : ℝ) + 1) * C) :=
      mul_le_mul_of_nonneg_left hMass (by dsimp only [W]; positivity)
    _ = _ := by dsimp only [W, C]; push_cast; ring

private theorem eventually_twice_floor_rpow_le_self {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ n : ℕ in atTop, 2 * ⌊(n : ℝ) ^ θ⌋₊ ≤ n := by
  have hLarge := ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with n hn hLarge
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  change 2 ≤ (n : ℝ) ^ (1 - θ) at hLarge
  have hReal := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hn0.le θ)
  rw [← Real.rpow_add hn0, sub_add_cancel, Real.rpow_one] at hReal
  have hFloor : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  exact_mod_cast (show (2 : ℝ) * (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) by linarith only [hFloor, hReal])

theorem b22OtherMark_endpointTotal_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hP : ∀ n x y, P n x y → b22EndpointTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (2 * θ - 2 / 3 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 16) (j := 9) (k := 2)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint, eventually_twice_floor_rpow_le_self hθ]
    with n hArc hY hn T hT hDiv
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  let Y := ⌊(n : ℝ) ^ θ⌋₊
  have hCut : (Y : ℝ) + 1 ≤ 2 * (n : ℝ) ^ θ := by
    have hFloor : (Y : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
    linarith only [hFloor, Real.one_le_rpow hnR hθ0]
  have hQ : (edgeTwo n : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(2 / 3) : ℝ) := by
    have hQ' : (edgeTwo n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    calc
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hQ' hn0.le
      _ = (n : ℝ) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hn0]; norm_num
  calc
    _ ≤ _ := b22OtherMark_endpointTotal_finite hn hY hT hDiv hArc (hP n)
    _ ≤ 4 * (2 * (n : ℝ) ^ θ) ^ 2 * (T ^ 9 * logBudget n ^ 2) * (n : ℝ) ^ (-(2 / 3) : ℝ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCut 2)
          (by norm_num)) (by positivity))
        hQ (by positivity) (by positivity)
    _ = _ := by
      have hPow : ((n : ℝ) ^ θ) ^ (2 : ℕ) * (n : ℝ) ^ (-(2 / 3) : ℝ) =
          (n : ℝ) ^ (2 * θ - 2 / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        norm_num
        congr 1
        ring
      rw [← hPow]
      ring

theorem b22OtherMark_endpointTotal_saving {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 5 / 6)
    {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22EndpointTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (2 * θ - 2 / 3 : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_endpointTotal_power hθ0 (by linarith only [hθ]) hP)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22InteriorOffsetsExceptional

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22ClosePhysicalOffsetWindow (n x y : ℕ) : Prop :=
  b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊ (x + y)

def b22LowPhysicalWindow (n x y : ℕ) : Prop :=
  x ≤ ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ ∨ y ≤ ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊

def b22EndpointPhysicalWindow (n x y : ℕ) : Prop :=
  b22EndpointTotal n ⌊(n : ℝ) ^ (4 / 5 : ℝ)⌋₊ (x + y)

def b22InteriorPhysicalCut (n x y : ℕ) : Prop :=
  ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧ ¬b22EndpointPhysicalWindow n x y

def b22OtherMarkInteriorValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22InteriorPhysicalCut n)

def b22OtherMarkPhysicalWindowError (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22ClosePhysicalOffsetWindow n) +
    b22OtherMarkPhysicalValue n (fun x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ b22LowPhysicalWindow n x y) +
    b22OtherMarkPhysicalValue n (fun x y =>
      ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧ b22EndpointPhysicalWindow n x y)

theorem b22OtherMarkPhysicalWindow_partition (n : ℕ) :
    b22OtherMarkInteriorValue n + b22OtherMarkPhysicalWindowError n = b22NoCrossOtherMarkValue n := by
  rw [← b22OtherMarkPhysicalValue_true]
  unfold b22OtherMarkInteriorValue b22OtherMarkPhysicalWindowError b22OtherMarkPhysicalValue b22InteriorPhysicalCut
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hC : b22ClosePhysicalOffsetWindow n x y <;>
    by_cases hL : b22LowPhysicalWindow n x y <;>
    by_cases hE : b22EndpointPhysicalWindow n x y <;> simp [hC, hL, hE]

theorem b22OtherMarkPhysicalWindowError_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22OtherMarkPhysicalWindowError n‖ ≤ C * (n : ℝ) ^ (23 / 24 + ε) := by
  obtain ⟨A, hA, hClose⟩ := b22OtherMark_closeOffset_power (θ := 1 / 4) (P := b22ClosePhysicalOffsetWindow)
    (fun _ _ _ h => h) hε
  obtain ⟨B, hB, hLow⟩ := b22OtherMark_lowPhysical_power (θ := 5 / 8)
    (P := fun n x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ b22LowPhysicalWindow n x y)
    (fun _ _ _ h => h.2) hε
  obtain ⟨D, hD, hEdge⟩ := b22OtherMark_endpointTotal_power (θ := 4 / 5)
    (P := fun n x y => ¬b22ClosePhysicalOffsetWindow n x y ∧ ¬b22LowPhysicalWindow n x y ∧
      b22EndpointPhysicalWindow n x y) (by norm_num) (by norm_num) (fun _ _ _ h => h.2.2) hε
  refine ⟨A + B + D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hClose, hLow, hEdge] with n hn hC hL hE
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let S := (n : ℝ) ^ (23 / 24 + ε)
  have hC' := hC.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (2 / 3 + 1 / 4 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hA.le)
  have hL' := hL.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (1 / 3 + 5 / 8 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hB.le)
  have hE' := hE.trans (mul_le_mul_of_nonneg_left
    (show (n : ℝ) ^ (2 * (4 / 5) - 2 / 3 + ε) ≤ S from
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [])) hD.le)
  unfold b22OtherMarkPhysicalWindowError
  calc
    _ ≤ A * S + B * S + D * S :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hC' hL')) hE')
    _ = _ := by rw [add_mul, add_mul]

theorem b22OtherMarkPhysicalWindowError_saving : Saving b22OtherMarkPhysicalWindowError :=
  b22_saving_of_pointwise_power (by norm_num : (23 / 24 : ℝ) < 1)
    (fun _ => b22OtherMarkPhysicalWindowError_power)

/-- The same sparse targets, with the three pointwise physical windows
removed from the exact original signed bilateral remainder. -/
def B22InteriorOffsetsExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22OtherMarkInteriorValue n‖ ≤ e * (n : ℝ)

theorem b22Separated_iff_interiorOffsets_exceptional :
    B22Separated ↔ B22InteriorOffsetsExceptional := by
  rw [b22Separated_iff_otherMarks_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22OtherMarkPhysicalWindowError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22OtherMarkPhysicalWindow_partition n)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22OtherMarkPhysicalWindowError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22OtherMarkPhysicalWindow_partition n]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_interiorOffsets_exceptional (hBalanced : B22Balanced)
    (hRest : B22InteriorOffsetsExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_interiorOffsets_exceptional.mpr hRest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22InteriorFejerCenter

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget)

def b22InteriorOffsetCoeff (n : ℕ) (h : ℤ) : ℂ :=
  ∑ p ∈ b22PhysicalPairsAtTotal n ((h + (n : ℤ)).toNat) (b22InteriorPhysicalCut n),
    b22OtherMarkPhysicalCoefficient n p.1 p.2

theorem b22OtherMarkInteriorValue_eq_offsets (n : ℕ) :
    b22OtherMarkInteriorValue n =
      ∑ h ∈ Icc (-(n : ℤ)) (n : ℤ), b22InteriorOffsetCoeff n h * kernel (wideArcs n)ᶜ h := by
  unfold b22OtherMarkInteriorValue
  rw [b22OtherMarkPhysicalValue_eq_sum_totals _ (Icc 0 (2 * n))]
  · refine sum_bij (fun m _ => (m : ℤ) - n) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := (mem_Icc.mp hm).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro h hh
      have hBounds := mem_Icc.mp hh
      refine ⟨(h + (n : ℤ)).toNat, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      omega
    · intro m _
      have hm : (((m : ℤ) - n + n).toNat) = m := by omega
      simp only [b22InteriorOffsetCoeff, hm]
  · intro x hx y hy _
    have hX := (mem_Icc.mp hx).2
    have hY := (mem_Icc.mp hy).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩

private theorem norm_b22InteriorOffsetCoeff_le {n : ℕ} (h : ℤ) {T : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖b22InteriorOffsetCoeff n h‖ ≤ (n : ℝ) * (T ^ 8 * logBudget n ^ 2) := by
  have hCoords {m : ℕ} {P : ℕ → ℕ → Prop} {p : ℕ × ℕ}
      (hp : p ∈ b22PhysicalPairsAtTotal n m P) : p.1 ≤ n ∧ p.2 ≤ n := by
    have hXY := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact ⟨(mem_Icc.mp hXY.1).2, (mem_Icc.mp hXY.2).2⟩
  unfold b22InteriorOffsetCoeff
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => T ^ 8 * logBudget n ^ 2)
    fun p hp => ?_).trans ?_)
  · obtain ⟨hx, hy⟩ := hCoords hp
    exact norm_b22OtherMarkPhysicalCoefficient_le hn hT hDiv hx hy
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast b22PhysicalPairsAtTotal_card_le n _ _) (by positivity)

/-- The original interior offset sum after removing a Fejér reference
with the same exact-target coefficient. -/
def b22CenteredInteriorValue (n : ℕ) : ℂ :=
  ∑ h ∈ (Icc (-(n : ℤ)) (n : ℤ)).erase 0,
    (b22InteriorOffsetCoeff n h - (fejerWeight n h : ℂ) * b22InteriorOffsetCoeff n 0) *
      kernel (wideArcs n)ᶜ h

def b22InteriorFejerCorrection (n : ℕ) : ℂ :=
  b22InteriorOffsetCoeff n 0 *
    ∑ h ∈ Icc (-(n : ℤ)) (n : ℤ), (fejerWeight n h : ℂ) * kernel (wideArcs n)ᶜ h

theorem b22OtherMarkInteriorValue_eq_centered_add (n : ℕ) :
    b22OtherMarkInteriorValue n = b22CenteredInteriorValue n + b22InteriorFejerCorrection n := by
  rw [b22OtherMarkInteriorValue_eq_offsets]
  exact sum_kernel_eq_sum_centered_fejer_add (wideArcs n)ᶜ n (b22InteriorOffsetCoeff n)

private theorem rpow_third_le_b22Height {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 3 : ℝ) ≤ (height n : ℝ) := by
  have hQ : 1 ≤ edgeTwo n := b22EdgeTwo_pos hn
  have hQR : (1 : ℝ) ≤ edgeTwo n := by exact_mod_cast hQ
  have hFloor : (n : ℝ) ^ (1 / 3 : ℝ) < (edgeTwo n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hLog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hLogPow : 1 ≤ Nat.log 2 (n + 2) ^ 2 := Nat.succ_le_of_lt (pow_pos hLog _)
  have hHeight : 2 * edgeTwo n ≤ height n := by
    unfold height
    exact (Nat.mul_le_mul_right _ (show 2 ≤ 256 by decide)).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (256 * edgeTwo n) hLogPow)
  exact (show (n : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (edgeTwo n : ℝ) by linarith only [hFloor, hQR]).trans
    (by exact_mod_cast hHeight)

theorem b22_fejer_constant_le {n : ℕ} (hn : 1 ≤ n) :
    4 / (((n : ℝ) + 1) * b22NormalizedArcWidth n) ≤ 4 / (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hw := b22Width_pos hn
  have hDen : (height n : ℝ) ≤ ((n : ℝ) + 1) * b22NormalizedArcWidth n := by
    calc
      _ = (n : ℝ) * b22NormalizedArcWidth n := by
        unfold b22NormalizedArcWidth
        field_simp [hn0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only []) hw.le
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hn0 _)
    ((rpow_third_le_b22Height hn).trans hDen)

private theorem norm_b22InteriorFejerCorrection_finite {n : ℕ} {T : ℝ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1) :
    ‖b22InteriorFejerCorrection n‖ ≤ 4 * T ^ 8 * logBudget n ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  let w := b22NormalizedArcWidth n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hQ : 1 ≤ edgeTwo n := b22EdgeTwo_pos hn
  have hQR : (1 : ℝ) ≤ edgeTwo n := by exact_mod_cast hQ
  have hw := b22Width_pos hn
  have hw1 : w < 1 := by
    have h := mul_le_mul_of_nonneg_left hQR (show 0 ≤ 2 * w from mul_nonneg (by norm_num) hw.le)
    rw [mul_one] at h
    change 2 * w * (edgeTwo n : ℝ) < 1 at hArc
    linarith only [h, hw, hArc]
  have hDen : (height n : ℝ) ≤ ((n : ℝ) + 1) * w := by
    calc
      _ = (n : ℝ) * w := by
        dsimp only [w, b22NormalizedArcWidth]
        field_simp [hn0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only []) hw.le
  have hHeight := rpow_third_le_b22Height hn
  have hRatio : (n : ℝ) / (height n : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) :=
        div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hHeight
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn0]
        norm_num
  have hWave : ‖∑ h ∈ Icc (-(n : ℤ)) (n : ℤ),
      (fejerWeight n h : ℂ) * kernel (wideArcs n)ᶜ h‖ ≤
        4 / (((n : ℝ) + 1) * w) := by
    have hb : (1 : ℕ) * 1 ≤ edgeTwo n := by simpa using hQ
    have h := norm_b22_fejer_progression_kernel_le (N := n) hn (by decide : (0 : ℕ) < 1)
      (by decide : (0 : ℕ) < 1) hb hw1 0 0
    simpa [w, phase] using h
  unfold b22InteriorFejerCorrection
  rw [norm_mul]
  calc
    _ ≤ (n : ℝ) * (T ^ 8 * logBudget n ^ 2) * (4 / (((n : ℝ) + 1) * w)) :=
      mul_le_mul (norm_b22InteriorOffsetCoeff_le 0 hn hT hDiv) hWave (norm_nonneg _) (by positivity)
    _ ≤ (n : ℝ) * (T ^ 8 * logBudget n ^ 2) * (4 / (height n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) ((Real.rpow_pos_of_pos hn0 _).trans_le hHeight) hDen
    _ = 4 * T ^ 8 * logBudget n ^ 2 * ((n : ℝ) / (height n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRatio (by positivity)

theorem b22InteriorFejerCorrection_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22InteriorFejerCorrection n‖ ≤ C * (n : ℝ) ^ (2 / 3 + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 4) (j := 8) (k := 2)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  exact norm_b22InteriorFejerCorrection_finite hn hT hDiv hArc

theorem b22InteriorFejerCorrection_saving : Saving b22InteriorFejerCorrection :=
  b22_saving_of_pointwise_power (by norm_num : (2 / 3 : ℝ) < 1)
    (fun _ => b22InteriorFejerCorrection_power)

def B22InteriorSavingOnExceptionalTargets (f : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) → ‖f n‖ ≤ e * (n : ℝ)

/-- Adding a pointwise saving on even targets preserves the estimate on the
actual dyadic exceptional sets. -/
theorem b22InteriorSaving_iff_of_add {f g r : ℕ → ℂ} (hEq : ∀ n, 1 ≤ n → f n = g n + r n)
    (hSaving : Saving r) :
    B22InteriorSavingOnExceptionalTargets f ↔ B22InteriorSavingOnExceptionalTargets g := by
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := hSaving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    have hn1 : 1 ≤ n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hXn
    rw [eq_sub_of_add_eq ((hEq n hn1).symm)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := hSaving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    have hn1 : 1 ≤ n := (Nat.pow_pos (by decide : 0 < 2)).trans_le hXn
    rw [hEq n hn1]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

def B22CenteredInteriorExceptional : Prop :=
  B22InteriorSavingOnExceptionalTargets b22CenteredInteriorValue

theorem b22InteriorOffsets_iff_centeredInterior_exceptional :
    B22InteriorOffsetsExceptional ↔ B22CenteredInteriorExceptional :=
  b22InteriorSaving_iff_of_add (fun n _ => b22OtherMarkInteriorValue_eq_centered_add n)
    b22InteriorFejerCorrection_saving

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22FejerRationalCenter

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A Fejér reference with prescribed central value and separate rational
modes for the desired periodic components. -/
def fejerRationalReference {ι : Type*} (N : ℕ) (S : Finset ι) (C₀ : ℂ)
    (q : ι → ℕ) (a : ι → ℤ) (b : ι → ℂ) (h : ℤ) : ℂ :=
  (fejerWeight N h : ℂ) *
    (C₀ - (∑ i ∈ S, b i) + ∑ i ∈ S, b i * phase (-(h : ℝ) * ((a i : ℝ) / (q i : ℝ))))

theorem fejerRationalReference_zero {ι : Type*} (N : ℕ) (S : Finset ι) (C₀ : ℂ)
    (q : ι → ℕ) (a : ι → ℤ) (b : ι → ℂ) :
    fejerRationalReference N S C₀ q a b 0 = C₀ := by
  simp [fejerRationalReference, fejerWeight_zero, phase]

theorem sum_kernel_eq_sum_rational_centered_add {ι : Type*} (T : Set ℝ) (N : ℕ)
    (S : Finset ι) (C : ℤ → ℂ) (q : ι → ℕ) (a : ι → ℤ) (b : ι → ℂ) :
    (∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), C h * kernel T h) =
      (∑ h ∈ (Icc (-(N : ℤ)) (N : ℤ)).erase 0,
        (C h - fejerRationalReference N S (C 0) q a b h) * kernel T h) +
      ∑ h ∈ Icc (-(N : ℤ)) (N : ℤ), fejerRationalReference N S (C 0) q a b h * kernel T h := by
  let H := Icc (-(N : ℤ)) (N : ℤ)
  let R := fejerRationalReference N S (C 0) q a b
  let f (h : ℤ) := (C h - R h) * kernel T h
  have h0 : (0 : ℤ) ∈ H := mem_Icc.mpr ⟨by omega, by omega⟩
  have hz : f 0 = 0 := by simp [f, R, fejerRationalReference_zero]
  calc
    _ = (∑ h ∈ H, f h) + ∑ h ∈ H, R h * kernel T h := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun h _ => by dsimp only [f]; ring
    _ = _ := by rw [← sum_erase_add H f h0, hz, add_zero]

private theorem norm_b22_fejer_mode_kernel_le {n N q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hqQ : q ≤ edgeTwo n) (hw : b22NormalizedArcWidth n < 1) (a : ℤ) :
    ‖∑ h ∈ Icc (-(N : ℤ)) (N : ℤ),
      ((fejerWeight N h : ℂ) * phase (-(h : ℝ) * ((a : ℝ) / (q : ℝ)))) *
        kernel (wideArcs n)ᶜ h‖ ≤
      (4 / (((N : ℝ) + 1) * b22NormalizedArcWidth n)) * (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hTail := norm_b22_fejer_progression_kernel_le (N := N) hn (by decide : 0 < (1 : ℕ)) hq
    (by simpa only [one_mul] using hqQ) hw 0 a
  calc
    _ ≤ 4 / (((N : ℝ) + 1) * (b22NormalizedArcWidth n / (q : ℝ))) := by simpa using hTail
    _ = _ := by field_simp [hN.ne', hqR.ne', (b22Width_pos hn).ne']

/-- Any finite collection of rational modes with allowed denominators can
be included in the centered reference, with a denominator-weighted error. -/
theorem norm_b22_fejer_rational_reference_le {ι : Type*} {n N : ℕ}
    (hn : 1 ≤ n) (hw : b22NormalizedArcWidth n < 1) (S : Finset ι) (C₀ : ℂ)
    (q : ι → ℕ) (a : ι → ℤ) (b : ι → ℂ)
    (hq : ∀ i ∈ S, 0 < q i ∧ q i ≤ edgeTwo n) :
    ‖∑ h ∈ Icc (-(N : ℤ)) (N : ℤ),
      fejerRationalReference N S C₀ q a b h * kernel (wideArcs n)ᶜ h‖ ≤
      (4 / (((N : ℝ) + 1) * b22NormalizedArcWidth n)) *
        (‖C₀ - ∑ i ∈ S, b i‖ + ∑ i ∈ S, (q i : ℝ) * ‖b i‖) := by
  let H := Icc (-(N : ℤ)) (N : ℤ)
  let K := kernel (wideArcs n)ᶜ
  let c := 4 / (((N : ℝ) + 1) * b22NormalizedArcWidth n)
  let C := C₀ - ∑ i ∈ S, b i
  let Z := ∑ h ∈ H, (fejerWeight N h : ℂ) * K h
  let L (i : ι) := ∑ h ∈ H,
    ((fejerWeight N h : ℂ) * phase (-(h : ℝ) * ((a i : ℝ) / (q i : ℝ)))) * K h
  have hQ1 : 1 ≤ edgeTwo n := by
    unfold edgeTwo
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow (by exact_mod_cast hn) (by norm_num : 0 ≤ (1 / 3 : ℝ))
  have hZ : ‖Z‖ ≤ c := by
    simpa [Z, H, K, c, phase] using
      norm_b22_fejer_mode_kernel_le (N := N) hn (by decide : 0 < (1 : ℕ)) hQ1 hw 0
  have hL (i : ι) (hi : i ∈ S) : ‖L i‖ ≤ c * (q i : ℝ) :=
    norm_b22_fejer_mode_kernel_le hn (hq i hi).1 (hq i hi).2 hw (a i)
  have hExpand : (∑ h ∈ H, fejerRationalReference N S C₀ q a b h * K h) =
      C * Z + ∑ i ∈ S, b i * L i := by
    calc
      _ = ∑ h ∈ H, (C * ((fejerWeight N h : ℂ) * K h) +
          ∑ i ∈ S, b i * (((fejerWeight N h : ℂ) *
            phase (-(h : ℝ) * ((a i : ℝ) / (q i : ℝ)))) * K h)) := by
        refine sum_congr rfl fun h _ => ?_
        change (fejerWeight N h : ℂ) *
          (C + ∑ i ∈ S, b i * phase (-(h : ℝ) * ((a i : ℝ) / (q i : ℝ)))) * K h = _
        rw [mul_add, add_mul, mul_sum, sum_mul]
        refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun i _ => by ring)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_comm (s := H) (t := S)]
        refine congrArg (C * Z + ·) (sum_congr rfl fun i _ => ?_)
        dsimp only [L]
        rw [mul_sum]
  change ‖∑ h ∈ H, fejerRationalReference N S C₀ q a b h * K h‖ ≤ c * (‖C‖ + _)
  rw [hExpand]
  calc
    _ ≤ ‖C * Z‖ + ∑ i ∈ S, ‖b i * L i‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ ‖C‖ * c + ∑ i ∈ S, c * ((q i : ℝ) * ‖b i‖) := by
      simp only [norm_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) (sum_le_sum fun i hi => ?_)
      exact (mul_le_mul_of_nonneg_left (hL i hi) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [← mul_sum]; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22InteriorRationalCenter

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

variable {ι : Type*}

/-- The interior difference after matching its zero offset and subtracting a
finite family of rational modes. -/
def b22RationalCenteredInteriorValue (S : ℕ → Finset ι) (q : ℕ → ι → ℕ)
    (a : ℕ → ι → ℤ) (b : ℕ → ι → ℂ) (n : ℕ) : ℂ :=
  ∑ h ∈ (Icc (-(n : ℤ)) (n : ℤ)).erase 0,
    (b22InteriorOffsetCoeff n h -
      fejerRationalReference n (S n) (b22InteriorOffsetCoeff n 0) (q n) (a n) (b n) h) *
        kernel (wideArcs n)ᶜ h

def b22InteriorRationalCorrection (S : ℕ → Finset ι) (q : ℕ → ι → ℕ)
    (a : ℕ → ι → ℤ) (b : ℕ → ι → ℂ) (n : ℕ) : ℂ :=
  ∑ h ∈ Icc (-(n : ℤ)) (n : ℤ),
    fejerRationalReference n (S n) (b22InteriorOffsetCoeff n 0) (q n) (a n) (b n) h *
      kernel (wideArcs n)ᶜ h

def b22InteriorRationalBudget (S : ℕ → Finset ι) (q : ℕ → ι → ℕ)
    (b : ℕ → ι → ℂ) (n : ℕ) : ℝ :=
  ‖b22InteriorOffsetCoeff n 0 - ∑ i ∈ S n, b n i‖ + ∑ i ∈ S n, (q n i : ℝ) * ‖b n i‖

theorem b22OtherMarkInteriorValue_eq_rationalCentered_add
    (S : ℕ → Finset ι) (q : ℕ → ι → ℕ) (a : ℕ → ι → ℤ) (b : ℕ → ι → ℂ) (n : ℕ) :
    b22OtherMarkInteriorValue n =
      b22RationalCenteredInteriorValue S q a b n + b22InteriorRationalCorrection S q a b n := by
  rw [b22OtherMarkInteriorValue_eq_offsets]
  exact sum_kernel_eq_sum_rational_centered_add (wideArcs n)ᶜ n (S n) (b22InteriorOffsetCoeff n)
    (q n) (a n) (b n)

private theorem b22InteriorRationalCorrection_power {S : ℕ → Finset ι} {q : ℕ → ι → ℕ}
    (a : ℕ → ι → ℤ) {b : ℕ → ι → ℂ} {A δ : ℝ}
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S n, 0 < q n i ∧ q n i ≤ edgeTwo n)
    (hBudget : ∀ᶠ n : ℕ in atTop, b22InteriorRationalBudget S q b n ≤ A * (n : ℝ) ^ (4 / 3 - δ)) :
    ∀ᶠ n : ℕ in atTop, ‖b22InteriorRationalCorrection S q a b n‖ ≤ 4 * A * (n : ℝ) ^ (1 - δ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22WideArc_cover_disjoint, hQ, hBudget]
    with n hn hArc hq hB
  have hw := b22Width_pos hn
  have hw1 : b22NormalizedArcWidth n < 1 := by
    have hQ1 : (1 : ℝ) ≤ edgeTwo n := by exact_mod_cast b22EdgeTwo_pos hn
    have h := mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ 2 * b22NormalizedArcWidth n by positivity)
    rw [mul_one] at h
    linarith only [h, hw, hArc]
  have hPos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hBudget0 : 0 ≤ b22InteriorRationalBudget S q b n := by
    unfold b22InteriorRationalBudget
    positivity
  have hPow : (n : ℝ) ^ (4 / 3 - δ) / (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (1 - δ) := by
    rw [← Real.rpow_sub hPos]
    congr 1
    ring
  calc
    _ ≤ (4 / (((n : ℝ) + 1) * b22NormalizedArcWidth n)) * b22InteriorRationalBudget S q b n :=
      norm_b22_fejer_rational_reference_le hn hw1 (S n) _ (q n) (a n) (b n) hq
    _ ≤ (4 / (n : ℝ) ^ (1 / 3 : ℝ)) * b22InteriorRationalBudget S q b n :=
      mul_le_mul_of_nonneg_right (b22_fejer_constant_le hn) hBudget0
    _ ≤ (4 / (n : ℝ) ^ (1 / 3 : ℝ)) * (A * (n : ℝ) ^ (4 / 3 - δ)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (4 * A) * ((n : ℝ) ^ (4 / 3 - δ) / (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ = _ := by rw [hPow]

theorem b22InteriorRationalCorrection_saving {S : ℕ → Finset ι} {q : ℕ → ι → ℕ}
    (a : ℕ → ι → ℤ) {b : ℕ → ι → ℂ} {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S n, 0 < q n i ∧ q n i ≤ edgeTwo n)
    (hBudget : ∀ᶠ n : ℕ in atTop, b22InteriorRationalBudget S q b n ≤ A * (n : ℝ) ^ (4 / 3 - δ)) :
    Saving (b22InteriorRationalCorrection S q a b) := by
  refine b22_saving_of_pointwise_power (show 1 - δ < 1 by linarith only [hδ]) fun ε hε => ?_
  refine ⟨4 * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), b22InteriorRationalCorrection_power a hQ hBudget]
    with n hn hB
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact hB.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hε])) (by positivity))

theorem b22InteriorOffsets_iff_rationalCentered_exceptional {S : ℕ → Finset ι} {q : ℕ → ι → ℕ}
    (a : ℕ → ι → ℤ) {b : ℕ → ι → ℂ} {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hQ : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S n, 0 < q n i ∧ q n i ≤ edgeTwo n)
    (hBudget : ∀ᶠ n : ℕ in atTop, b22InteriorRationalBudget S q b n ≤ A * (n : ℝ) ^ (4 / 3 - δ)) :
    B22InteriorOffsetsExceptional ↔
      B22InteriorSavingOnExceptionalTargets (b22RationalCenteredInteriorValue S q a b) :=
  b22InteriorSaving_iff_of_add (fun n _ => b22OtherMarkInteriorValue_eq_rationalCentered_add S q a b n)
    (b22InteriorRationalCorrection_saving a hA hδ hQ hBudget)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22SmallDivisorMarkSimplification

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

theorem b22CommonDivisorCutoff_le_cutoff {n : ℕ} (hn : 1 ≤ n) :
    b22CommonDivisorCutoff n ≤ cutoff n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := (zero_le_one.trans hnR)
  have hFloor : (b22PhysicalCutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 48 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hn0 _)
  unfold b22CommonDivisorCutoff cutoff
  apply Nat.le_floor
  rw [Nat.cast_pow]
  calc
    _ ≤ ((n : ℝ) ^ (1 / 48 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hFloor _
    _ = (n : ℝ) ^ (1 / 24 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)

private theorem b22_mark_not_dvd_other_of_small_gcd {n x y r : ℕ} (hn : 1 ≤ n)
    (hx : 0 < x) (hCut : x.gcd y ≤ b22CommonDivisorCutoff n)
    (hr : r ∈ b22GoodPrimeMarks n) (hrx : r ∣ x) : ¬r ∣ y := by
  intro hry
  have hGcdPos := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left x y) hx
  have hrGcd := Nat.le_of_dvd hGcdPos (Nat.dvd_gcd hrx hry)
  have hrLower : cutoff n < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  exact hrLower.not_ge (hrGcd.trans (hCut.trans (b22CommonDivisorCutoff_le_cutoff hn)))

/-- On the small physical gcd support, both cross-multiple tests already
follow from the support of the original one-sided weights. -/
theorem b22MarkOffMultiples_pair_eq_original_of_small_gcd {n : ℕ} {a b : Atom}
    (hn : 1 ≤ n) (ha : a ∈ atoms n .second) (hb : b ∈ atoms n .second)
    (hGcd : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n)
    {r s : ℕ} (hr : r ∈ b22GoodPrimeMarks n) (hs : s ∈ b22GoodPrimeMarks n) :
    (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
        (b.weight (b22MarkOffMultiples n s r b.short) : ℂ) =
      (a.weight (b22GoodVaughanMark n r a.short) : ℂ) *
        (b.weight (b22GoodVaughanMark n s b.short) : ℂ) := by
  by_cases hLeft : b22GoodVaughanMark n r a.short a.long = 0
  · simp [b22MarkOffMultiples, b22RestrictPhysical, Atom.weight, hLeft]
  by_cases hRight : b22GoodVaughanMark n s b.short b.long = 0
  · simp [b22MarkOffMultiples, b22RestrictPhysical, Atom.weight, hRight]
  have hrx := (b22GoodVaughanMark_support hn ha hLeft).2.1
  have hsy := (b22GoodVaughanMark_support hn hb hRight).2.1
  have hx := (mem_Icc.mp (b22Atom_physical_mem_Icc ha)).1
  have hy := (mem_Icc.mp (b22Atom_physical_mem_Icc hb)).1
  have hLeftCross := b22_mark_not_dvd_other_of_small_gcd hn hx hGcd hr hrx
  have hSwap : b.physical.gcd a.physical ≤ b22CommonDivisorCutoff n := by
    rw [Nat.gcd_comm]
    exact hGcd
  have hRightCross := b22_mark_not_dvd_other_of_small_gcd hn hy hSwap hs hsy
  simp [b22MarkOffMultiples, b22RestrictPhysical, Atom.weight,
    ← b22Atom_physical_eq_mul ha, ← b22Atom_physical_eq_mul hb, hLeftCross, hRightCross]

theorem b22OtherMarkPairWeight_eq_without_cross_tests {n : ℕ} {a b : Atom}
    (hn : 1 ≤ n) (ha : a ∈ atoms n .second) (hb : b ∈ atoms n .second) :
    b22OtherMarkPairWeight n a b =
      if a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b then
        ∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
          if b22NearMarks n r s then 0 else
            (a.weight (b22GoodVaughanMark n r a.short) : ℂ) *
              (b.weight (b22GoodVaughanMark n s b.short) : ℂ)
      else 0 := by
  unfold b22OtherMarkPairWeight
  split_ifs with hCut
  · refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
    by_cases hNear : b22NearMarks n r s
    · simp only [hNear, ite_true]
    · simp only [hNear, ite_false]
      exact b22MarkOffMultiples_pair_eq_original_of_small_gcd hn ha hb hCut.1 hr hs
  · rfl

/-- After summing all mark pairs on the same gcd support, the left and
right coefficients factor with no dependence on the physical total. -/
theorem b22CrossMarkSum_eq_original_product_of_small_gcd {n : ℕ} {a b : Atom}
    (hn : 1 ≤ n) (ha : a ∈ atoms n .second) (hb : b ∈ atoms n .second)
    (hGcd : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n) :
    (∑ r ∈ b22GoodPrimeMarks n, ∑ s ∈ b22GoodPrimeMarks n,
      (a.weight (b22MarkOffMultiples n r s a.short) : ℂ) *
        (b.weight (b22MarkOffMultiples n s r b.short) : ℂ)) =
      (a.weight (b22GoodVaughanRest n a.short) : ℂ) *
        (b.weight (b22GoodVaughanRest n b.short) : ℂ) := by
  have hWeight (c : Atom) (hc : c ∈ atoms n .second) :
      c.weight (b22GoodVaughanRest n c.short) =
        ∑ r ∈ b22GoodPrimeMarks n, c.weight (b22GoodVaughanMark n r c.short) := by
    simp only [Atom.weight, b22GoodVaughanRest_eq_sum_prime_marks hn hc, mul_sum]
  rw [hWeight a ha, hWeight b hb, Complex.ofReal_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s hs => b22MarkOffMultiples_pair_eq_original_of_small_gcd hn ha hb hGcd hr hs

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22InteriorConvolution

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Restoring the close-mark pairs gives the product of the two original
one-sided Vaughan weights on any physical cut with the small-gcd guard. -/
theorem b22IndependentWeightedTotal_eq_far_add_near {n : ℕ} (hn : 1 ≤ n)
    (P : ℕ → ℕ → Prop) (k : ℕ → ℂ) :
    b22SeparatedWeightedTotal n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
        (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n ∧ P x y) k =
      (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
        if P x y then b22OtherMarkPhysicalCoefficient n x y * k (x + y) else 0) +
      b22NoCrossNearMarkedWeightedValue n (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n ∧ P x y) k := by
  let A := atoms n .second
  let G := b22GoodPrimeMarks n
  let Q (x y : ℕ) := x.gcd y ≤ b22CommonDivisorCutoff n ∧ P x y
  let left (r s : ℕ) (a : Atom) := (a.weight (b22MarkOffMultiples n r s a.short) : ℂ)
  let near (a b : Atom) (r s : ℕ) :=
    if b22NearMarks n r s ∧ (Q a.physical b.physical ∧ ¬balancedShorts n a b) then
      left r s a * left s r b * k (a.physical + b.physical)
    else 0
  have hNear : b22NoCrossNearMarkedWeightedValue n Q k =
      ∑ p ∈ A ×ˢ A, ∑ rs ∈ G ×ˢ G, near p.1 p.2 rs.1 rs.2 := by
    rw [sum_comm, b22NoCrossNearMarkedWeightedValue, sum_product]
    refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    by_cases h : b22NearMarks n r s
    · rw [ite_eq_left h, sum_product]
      unfold b22SeparatedWeightedTotal
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      by_cases hc : Q a.physical b.physical ∧ ¬balancedShorts n a b <;>
        simp [near, left, h, hc]
    · simp [near, h]
  rw [b22OtherMarkPhysicalCoeff_sum_eq_atomic]
  change b22SeparatedWeightedTotal n _ _ Q k =
    (∑ a ∈ A, ∑ b ∈ A, if P a.physical b.physical then
      b22OtherMarkPairWeight n a b * k (a.physical + b.physical) else 0) +
    b22NoCrossNearMarkedWeightedValue n Q k
  rw [hNear, sum_product, ← sum_add_distrib]
  unfold b22SeparatedWeightedTotal
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  by_cases hp : P a.physical b.physical
  · by_cases hg : a.physical.gcd b.physical ≤ b22CommonDivisorCutoff n ∧ ¬balancedShorts n a b
    · have hcut : Q a.physical b.physical ∧ ¬balancedShorts n a b := ⟨⟨hg.1, hp⟩, hg.2⟩
      rw [ite_eq_left hcut, ite_eq_left hp, b22OtherMarkPairWeight, ite_eq_left hg, sum_product,
        ← b22CrossMarkSum_eq_original_product_of_small_gcd hn ha hb hg.1]
      simp only [sum_mul]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      by_cases h : b22NearMarks n r s <;> simp [near, left, h, hcut]
    · have hcut : ¬(Q a.physical b.physical ∧ ¬balancedShorts n a b) :=
        fun h => hg ⟨h.1.1, h.2⟩
      simp [hp, hg, hcut, near, b22OtherMarkPairWeight]
  · have hcut : ¬(Q a.physical b.physical ∧ ¬balancedShorts n a b) := fun h => hp h.1.2
    simp [hp, hcut, near]

/-- A physical cut using the genuine separated condition and small gcd,
with both original weights independent of the total. -/
def b22InteriorConvolutionCut (n x y : ℕ) : Prop :=
  x.gcd y ≤ b22CommonDivisorCutoff n ∧ b22InteriorPhysicalCut n x y

def b22InteriorConvolutionValue (n : ℕ) : ℂ :=
  b22SeparatedWeightedPhysicalCut n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
    (b22InteriorConvolutionCut n)

def b22InteriorConvolutionError (n : ℕ) : ℂ :=
  b22NoCrossNearPhysicalValue n (b22InteriorConvolutionCut n)

theorem b22InteriorConvolutionValue_eq_interior_add {n : ℕ} (hn : 1 ≤ n) :
    b22InteriorConvolutionValue n = b22OtherMarkInteriorValue n + b22InteriorConvolutionError n := by
  unfold b22InteriorConvolutionValue b22InteriorConvolutionError
  rw [← b22SeparatedWeightedTotal_eq_physicalCut]
  unfold b22InteriorConvolutionCut b22NoCrossNearPhysicalValue
  simpa only [b22OtherMarkInteriorValue, b22OtherMarkPhysicalValue, Nat.cast_add] using
    b22IndependentWeightedTotal_eq_far_add_near hn (b22InteriorPhysicalCut n)
      (fun m => kernel (wideArcs n)ᶜ ((m : ℤ) - n))

/-- The convolution retains the same physical windows at each offset. -/
def b22InteriorConvolutionCoeff (n : ℕ) (h : ℤ) : ℂ :=
  b22SeparatedWeightedTotal n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
    (b22InteriorConvolutionCut n) (fun t => if t = (h + (n : ℤ)).toNat then 1 else 0)

theorem b22InteriorConvolutionCoeff_eq_offset_add {n : ℕ} (hn : 1 ≤ n) (h : ℤ) :
    b22InteriorConvolutionCoeff n h =
      b22InteriorOffsetCoeff n h +
      b22NoCrossNearMarkAtTotal n ((h + (n : ℤ)).toNat) (b22InteriorConvolutionCut n) := by
  let P := b22InteriorPhysicalCut n
  let m := (h + (n : ℤ)).toNat
  let k (t : ℕ) : ℂ := if t = m then 1 else 0
  have hCoeff : (∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n,
      if P x y then b22OtherMarkPhysicalCoefficient n x y * k (x + y) else 0) =
      b22InteriorOffsetCoeff n h := by
    unfold b22InteriorOffsetCoeff b22PhysicalPairsAtTotal
    rw [sum_filter, sum_filter, sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hp : P x y <;> by_cases ht : x + y = m <;> simp [hp, ht, k, P, m] at *
  change b22SeparatedWeightedTotal n (b22GoodVaughanRest n) (b22GoodVaughanRest n)
    (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n ∧ P x y) k =
      b22InteriorOffsetCoeff n h + b22NoCrossNearMarkedWeightedValue n
        (fun x y => x.gcd y ≤ b22CommonDivisorCutoff n ∧ P x y) k
  rw [b22IndependentWeightedTotal_eq_far_add_near hn P k, hCoeff]

theorem b22InteriorConvolutionCoeff_error_power (h : ℕ → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ‖b22InteriorConvolutionCoeff n (h n) - b22InteriorOffsetCoeff n (h n)‖ ≤
        C * (n : ℝ) ^ (337 / 512 + ε) := by
  obtain ⟨C, hC, hBound⟩ := b22NoCrossNearMarkAtTotal_power_bound b22InteriorConvolutionCut
    (fun n => (h n + (n : ℤ)).toNat) hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hBound] with n hn hB
  rw [b22InteriorConvolutionCoeff_eq_offset_add hn, add_sub_cancel_left]
  exact hB

theorem b22InteriorOffsets_iff_convolution_exceptional :
    B22InteriorOffsetsExceptional ↔ B22InteriorSavingOnExceptionalTargets b22InteriorConvolutionValue :=
  (b22InteriorSaving_iff_of_add (fun _ hn => b22InteriorConvolutionValue_eq_interior_add hn)
    (b22NoCrossNearPhysicalValue_saving b22InteriorConvolutionCut)).symm

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CloseOffsetDivisorWidth

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- A sparse collection of physical totals costs only its cardinality
times the divisor-width bound. The zero offset is excluded explicitly. -/
theorem b22OtherMark_sparseTotals_divisorWidth_finite {n : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (M : Finset ℕ) (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M)
    (hRange : ∀ m ∈ M, m ≠ n ∧ m ≤ 2 * n) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      2048 * (M.card : ℝ) * (T ^ 9 * logBudget n ^ 5) * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let W := T ^ 8 * logBudget n ^ 2
  let w := b22NormalizedArcWidth n
  have hw : 0 ≤ w := by unfold w b22NormalizedArcWidth; positivity
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hKernel : (∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖) ≤
      (M.card : ℝ) * (2 * w * T * logBudget n) := by
    calc
      _ ≤ ∑ _ ∈ M, 2 * w * T * logBudget n := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨hmne, hm2⟩ := hRange m hm
        have hAbs : ((m : ℤ) - (n : ℤ)).natAbs ≤ n := by omega
        exact (b22Kernel_norm_le_arcWidth_divisors hn hArc (show (m : ℤ) - n ≠ 0 by omega)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hDiv _ hAbs) (by positivity)) hL)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  calc
    _ ≤ (n : ℝ) * W * ∑ m ∈ M, ‖kernel (wideArcs n)ᶜ ((m : ℤ) - n)‖ :=
      b22OtherMarkPhysicalValue_norm_le_by_total hn hT hDiv P M hM
        (fun m _ => b22PhysicalPairsAtTotal_card_le n m P)
    _ ≤ (n : ℝ) * W * ((M.card : ℝ) * (2 * w * T * logBudget n)) :=
      mul_le_mul_of_nonneg_left hKernel (by dsimp [W]; positivity)
    _ = (2 * (M.card : ℝ) * (T ^ 9 * logBudget n ^ 3)) * (height n : ℝ) := by
      dsimp only [w, W, b22NormalizedArcWidth]
      field_simp [hn0.ne']
    _ ≤ (2 * (M.card : ℝ) * (T ^ 9 * logBudget n ^ 3)) *
        (1024 * logBudget n ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (b22Height_le_logBudget_rpow_third hn) (by positivity)
    _ = _ := by ring

theorem b22OtherMark_closeOffset_divisorWidth_finite {n J : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22CloseNonzeroTotal n J (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4096 * (J : ℝ) * (T ^ 9 * logBudget n ^ 5) * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let I := (Icc (n - J) (n + J)).erase n
  let M := I.filter (fun m => m ≤ 2 * n)
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (h : P x y) :
      x + y ∈ M := by
    obtain ⟨hne, habs⟩ := hP x y h
    have hxle := (mem_Icc.mp hx).2
    have hyle := (mem_Icc.mp hy).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  have hRange (m : ℕ) (hm : m ∈ M) : m ≠ n ∧ m ≤ 2 * n :=
    ⟨(mem_erase.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩
  have hCard : (M.card : ℝ) ≤ 2 * (J : ℝ) := by
    have hCenter : n ∈ Icc (n - J) (n + J) := mem_Icc.mpr ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩
    have hI : I.card ≤ 2 * J := by
      rw [show I = (Icc (n - J) (n + J)).erase n from rfl, card_erase_of_mem hCenter, Nat.card_Icc]
      omega
    exact_mod_cast ((card_filter_le I (fun m => m ≤ 2 * n)).trans hI)
  refine (b22OtherMark_sparseTotals_divisorWidth_finite hn hT hDiv hArc M hM hRange).trans ?_
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCard (by norm_num : 0 ≤ (2048 : ℝ)))
      (show 0 ≤ T ^ 9 * logBudget n ^ 5 by positivity))
    (show 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) by positivity) using 1
  ring

theorem b22OtherMark_closeOffset_divisorWidth_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (1 / 3 + θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 4096) (j := 9) (k := 5)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hCut : (⌊(n : ℝ) ^ θ⌋₊ : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  calc
    _ ≤ _ := b22OtherMark_closeOffset_divisorWidth_finite hn hT hDiv hArc (hP n)
    _ ≤ 4096 * (n : ℝ) ^ θ * (T ^ 9 * logBudget n ^ 5) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (by norm_num)) (by positivity))
        (by positivity)
    _ = _ := by
      rw [Real.rpow_add hn0]
      ring

theorem b22OtherMark_closeOffset_divisorWidth_saving {θ : ℝ} (hθ : θ < 2 / 3)
    {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n ⌊(n : ℝ) ^ θ⌋₊ (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) :=
  b22_saving_of_pointwise_power (show (1 / 3 + θ : ℝ) < 1 by linarith only [hθ])
    (fun _ => b22OtherMark_closeOffset_divisorWidth_power hP)

/-- The wider near-offset cutoff preserves the target itself. -/
def b22WiderInteriorPhysicalCut (n x y : ℕ) : Prop :=
  b22InteriorPhysicalCut n x y ∧ ¬b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y)

def b22WiderInteriorValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22WiderInteriorPhysicalCut n)

def b22WiderInteriorRemovedValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y =>
    b22InteriorPhysicalCut n x y ∧ b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y))

theorem b22WiderInteriorRemovedValue_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22WiderInteriorRemovedValue n‖ ≤
      C * (n : ℝ) ^ (23 / 24 + ε) := by
  simpa only [b22WiderInteriorRemovedValue, show (1 / 3 : ℝ) + 5 / 8 = 23 / 24 by norm_num] using
    b22OtherMark_closeOffset_divisorWidth_power
      (θ := 5 / 8) (P := fun n x y =>
        b22InteriorPhysicalCut n x y ∧ b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y))
      (fun _ _ _ h => h.2) hε

theorem b22InteriorOffsets_iff_wider_exceptional :
    B22InteriorOffsetsExceptional ↔ B22InteriorSavingOnExceptionalTargets b22WiderInteriorValue := by
  change B22InteriorSavingOnExceptionalTargets b22OtherMarkInteriorValue ↔ _
  apply b22InteriorSaving_iff_of_add (r := b22WiderInteriorRemovedValue)
  · intro n _
    unfold b22OtherMarkInteriorValue b22WiderInteriorValue b22WiderInteriorRemovedValue
      b22OtherMarkPhysicalValue b22WiderInteriorPhysicalCut
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : b22InteriorPhysicalCut n x y <;>
      by_cases hj : b22CloseNonzeroTotal n ⌊(n : ℝ) ^ (5 / 8 : ℝ)⌋₊ (x + y) <;> simp [h, hj]
  · exact b22_saving_of_pointwise_power (by norm_num : (23 / 24 : ℝ) < 1)
      (fun _ => b22WiderInteriorRemovedValue_power)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22LargeTargetGcdOffsets

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

def b22LargeTargetOffsetGcd (n J m : ℕ) : Prop :=
  m ≠ n ∧ J < ((m : ℤ) - (n : ℤ)).natAbs.gcd n

private theorem offset_gcd_dvd_total (m n : ℕ) :
    (((m : ℤ) - (n : ℤ)).natAbs.gcd n) ∣ m := by
  let k := ((m : ℤ) - (n : ℤ)).natAbs
  have hk : k.gcd n ∣ k := Nat.gcd_dvd_left k n
  have hn : k.gcd n ∣ n := Nat.gcd_dvd_right k n
  by_cases h : n ≤ m
  · have heq : k = m - n := by dsimp only [k]; omega
    have hSub : k.gcd n ∣ m - n := by rw [← heq]; exact hk
    have hTotal : n + (m - n) = m := by omega
    have hResult : k.gcd n ∣ n + (m - n) := dvd_add hn hSub
    simpa only [hTotal] using hResult
  · have heq : k = n - m := by dsimp only [k]; omega
    have hSub : k.gcd n ∣ n - m := by rw [← heq]; exact hk
    have hTotal : n - (n - m) = m := by omega
    have hResult : k.gcd n ∣ n - (n - m) := Nat.dvd_sub hn hSub
    simpa only [hTotal] using hResult

/-- A nonzero offset sharing a large divisor with the fixed target lies in
one of a sparse collection of physical totals. -/
theorem b22OtherMark_largeTargetOffsetGcd_finite {n J : ℕ} {T : ℝ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hDiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22LargeTargetOffsetGcd n J (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4096 * T ^ 10 * logBudget n ^ 5 * ((n : ℝ) / ((J : ℝ) + 1)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let I := Icc 1 (2 * n)
  let M := I.filter (b22LargeTargetOffsetGcd n J)
  let G := n.divisors.filter (fun d => J < d)
  let R (d : ℕ) := I.filter (fun m => d ∣ m)
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hM (x : ℕ) (hx : x ∈ Icc 1 n) (y : ℕ) (hy : y ∈ Icc 1 n) (h : P x y) :
      x + y ∈ M := by
    obtain ⟨hx1, hxn⟩ := mem_Icc.mp hx
    obtain ⟨hy1, hyn⟩ := mem_Icc.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hP x y h⟩
  have hRange (m : ℕ) (hm : m ∈ M) : m ≠ n ∧ m ≤ 2 * n := by
    obtain ⟨hmI, hmG⟩ := mem_filter.mp hm
    exact ⟨hmG.1, (mem_Icc.mp hmI).2⟩
  have hCover : M ⊆ G.biUnion R := by
    intro m hm
    obtain ⟨hmI, hmG⟩ := mem_filter.mp hm
    let d := ((m : ℤ) - (n : ℤ)).natAbs.gcd n
    have hdDiv : d ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (Nat.zero_lt_one.trans_le hn).ne'⟩
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨hdDiv, hmG.2⟩,
      mem_filter.mpr ⟨hmI, offset_gcd_dvd_total m n⟩⟩
  have hGcard : (G.card : ℝ) ≤ T :=
    (show (G.card : ℝ) ≤ (n.divisors.card : ℝ) by exact_mod_cast card_filter_le _ _).trans (hDiv n le_rfl)
  have hRow (d : ℕ) (hd : d ∈ G) : ((R d).card : ℝ) ≤ 2 * (n : ℝ) / ((J : ℝ) + 1) := by
    have hJd : J < d := (mem_filter.mp hd).2
    have hPos : 0 < d := (Nat.zero_le J).trans_lt hJd
    have hJdR : (J : ℝ) + 1 ≤ d := by exact_mod_cast (show J + 1 ≤ d from hJd)
    calc
      _ ≤ ((2 * n : ℕ) : ℝ) / (d : ℝ) := card_multiples_in_Icc_le_div hPos
      _ ≤ _ := by
        push_cast
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hJdR
  have hMcard : (M.card : ℝ) ≤ T * (2 * (n : ℝ) / ((J : ℝ) + 1)) := by
    calc
      _ ≤ ∑ d ∈ G, ((R d).card : ℝ) := by
        exact_mod_cast (card_le_card hCover).trans card_biUnion_le
      _ ≤ ∑ _ ∈ G, 2 * (n : ℝ) / ((J : ℝ) + 1) := sum_le_sum hRow
      _ = (G.card : ℝ) * (2 * (n : ℝ) / ((J : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hGcard (by positivity)
  calc
    _ ≤ _ := b22OtherMark_sparseTotals_divisorWidth_finite hn hT hDiv hArc M hM hRange
    _ ≤ 2048 * (T * (2 * (n : ℝ) / ((J : ℝ) + 1))) * (T ^ 9 * logBudget n ^ 5) *
      (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMcard (by norm_num)) (by positivity))
        (by positivity)
    _ = _ := by ring

theorem b22OtherMark_largeTargetOffsetGcd_power {θ ε : ℝ} {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22LargeTargetOffsetGcd n ⌊(n : ℝ) ^ θ⌋₊ (x + y))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤
      C * (n : ℝ) ^ (4 / 3 - θ + ε) := by
  refine b22_pointwise_power_of_divisor_log_bound (A := 4096) (j := 10) (k := 5)
    (by norm_num) (by decide) ?_ hε
  filter_upwards [eventually_b22WideArc_cover_disjoint] with n hArc hn T hT hDiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hL : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have hCut : (n : ℝ) ^ θ ≤ (⌊(n : ℝ) ^ θ⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hNumer : (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  calc
    _ ≤ _ := b22OtherMark_largeTargetOffsetGcd_finite hn hT hDiv hArc (hP n)
    _ ≤ 4096 * T ^ 10 * logBudget n ^ 5 * ((n : ℝ) / (n : ℝ) ^ θ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn0.le (Real.rpow_pos_of_pos hn0 _) hCut)
          (by positivity)) (by positivity)
    _ = (4096 * T ^ 10 * logBudget n ^ 5) * (((n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / (n : ℝ) ^ θ) := by ring
    _ = _ := by rw [hNumer, ← Real.rpow_sub hn0]

/-- The original physical filter retains the target and the wide offsets
whose common divisor with the target is at most the new threshold. -/
def b22TargetGcdInteriorPhysicalCut (n x y : ℕ) : Prop :=
  b22WiderInteriorPhysicalCut n x y ∧
    ¬b22LargeTargetOffsetGcd n ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ (x + y)

def b22TargetGcdInteriorValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (b22TargetGcdInteriorPhysicalCut n)

def b22TargetGcdInteriorRemovedValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y =>
    b22WiderInteriorPhysicalCut n x y ∧
      b22LargeTargetOffsetGcd n ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ (x + y))

theorem b22TargetGcdInteriorRemovedValue_power {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ‖b22TargetGcdInteriorRemovedValue n‖ ≤
      C * (n : ℝ) ^ (23 / 24 + ε) := by
  simpa only [b22TargetGcdInteriorRemovedValue, show (4 / 3 : ℝ) - 3 / 8 = 23 / 24 by norm_num] using
    b22OtherMark_largeTargetOffsetGcd_power
      (θ := 3 / 8) (P := fun n x y =>
        b22WiderInteriorPhysicalCut n x y ∧
          b22LargeTargetOffsetGcd n ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ (x + y))
      (fun _ _ _ h => h.2) hε

theorem b22InteriorOffsets_iff_targetGcd_exceptional :
    B22InteriorOffsetsExceptional ↔ B22InteriorSavingOnExceptionalTargets b22TargetGcdInteriorValue := by
  refine b22InteriorOffsets_iff_wider_exceptional.trans ?_
  apply b22InteriorSaving_iff_of_add (r := b22TargetGcdInteriorRemovedValue)
  · intro n _
    unfold b22WiderInteriorValue b22TargetGcdInteriorValue b22TargetGcdInteriorRemovedValue
      b22OtherMarkPhysicalValue b22TargetGcdInteriorPhysicalCut
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : b22WiderInteriorPhysicalCut n x y <;>
      by_cases hj : b22LargeTargetOffsetGcd n ⌊(n : ℝ) ^ (3 / 8 : ℝ)⌋₊ (x + y) <;> simp [h, hj]
  · exact b22_saving_of_pointwise_power (by norm_num : (23 / 24 : ℝ) < 1)
      (fun _ => b22TargetGcdInteriorRemovedValue_power)


end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22OffsetDivisorMoments

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

private theorem one_add_log_le_b22Budget {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    1 + Real.log (m : ℝ) ≤ logBudget n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm)
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  change 1 + Real.log (m : ℝ) ≤ 1 + Real.log ((n : ℝ) + 2)
  have hUpper : (m : ℝ) ≤ (n : ℝ) + 2 := hmnR.trans (by linarith)
  exact add_le_add le_rfl (Real.log_le_log hm0 hUpper)

private theorem b22DivisorMoment_le_logBudget {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ j ∈ Icc 1 m, (j.divisors.card : ℝ) ^ k) ≤ (m : ℝ) * logBudget n ^ (2 ^ k - 1) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hLog : 0 ≤ 1 + Real.log (m : ℝ) := by
    linarith only [Real.log_nonneg hmR]
  exact (divisorMoment_le m k hm).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hLog (one_add_log_le_b22Budget hm hmn) _) (Nat.cast_nonneg _))

/-- Divisor moments restricted to multiples retain the scale n / d. -/
theorem b22DivisorMoment_on_multiples_le {n d k : ℕ} (hd : 0 < d) :
    (∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), (m.divisors.card : ℝ) ^ k) ≤
      ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ k * logBudget n ^ (2 ^ k - 1) := by
  let I := Icc 1 (n / d)
  let D : ℝ := d.divisors.card
  let L := logBudget n
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hImage : (Icc 1 n).filter (fun m => d ∣ m) = I.image (fun j => d * j) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hmI, j, rfl⟩ := mem_filter.mp hm
      obtain ⟨hPos, hN⟩ := mem_Icc.mp hmI
      have hj : 1 ≤ j := by
        by_contra h
        have h0 : j = 0 := by omega
        simp [h0] at hPos
      exact mem_image.mpr ⟨j, mem_Icc.mpr
        ⟨hj, (Nat.le_div_iff_mul_le hd).2 (by simpa [mul_comm] using hN)⟩, rfl⟩
    · intro hm
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
      obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hj1,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).1 hjn⟩, dvd_mul_right _ _⟩
  have hQn : n / d ≤ n := Nat.div_le_self _ _
  have hMoment :
      (∑ j ∈ I, (j.divisors.card : ℝ) ^ k) ≤ ((n / d : ℕ) : ℝ) * L ^ (2 ^ k - 1) := by
    by_cases h0 : n / d = 0
    · simp [I, h0]
    · exact b22DivisorMoment_le_logBudget (Nat.one_le_iff_ne_zero.mpr h0) hQn
  have hDiv : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hd)).2
    exact_mod_cast Nat.div_mul_le_self n d
  have hInj : Set.InjOn (fun j : ℕ => d * j) (I : Set ℕ) := by
    intro x hx y hy he
    exact Nat.eq_of_mul_eq_mul_left hd he
  rw [hImage, sum_image hInj]
  calc
    _ ≤ ∑ j ∈ I, D ^ k * (j.divisors.card : ℝ) ^ k := by
      refine sum_le_sum fun j hj => ?_
      have hj0 := (zero_lt_one.trans_le (mem_Icc.mp hj).1).ne'
      have hTau : ((d * j).divisors.card : ℝ) ≤ D * (j.divisors.card : ℝ) := by
        dsimp only [D]
        exact_mod_cast natDivisorCount_mul_le hd.ne' hj0
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hTau k).trans_eq (mul_pow _ _ _)
    _ = D ^ k * (∑ j ∈ I, (j.divisors.card : ℝ) ^ k) := (mul_sum ..).symm
    _ ≤ D ^ k * (((n : ℝ) / d) * L ^ (2 ^ k - 1)) :=
      mul_le_mul_of_nonneg_left (hMoment.trans (mul_le_mul_of_nonneg_right hDiv (by positivity))) (by positivity)
    _ = _ := by change _ = ((n : ℝ) / d) * D ^ k * L ^ (2 ^ k - 1); ring

/-- A true one-sided Vaughan wave on multiples of d has the original
physical second-moment scale n / d, with only divisor and logarithmic losses. -/
theorem b22GoodRestPhysicalCoefficient_energy_on_multiples_le {n d : ℕ}
    (hn : 1 ≤ n) (hd : 0 < d) (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) :
    (∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m),
      ‖b22PhysicalQuotientCoefficient n 1 (b22AtomPhaseWeight (b22GoodVaughanRest n) z) m‖ ^ 2) ≤
      ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * logBudget n ^ 257 := by
  let L := logBudget n
  let S := (Icc 1 n).filter (fun m => d ∣ m)
  have hL : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  calc
    _ ≤ ∑ m ∈ S, L ^ 2 * (m.divisors.card : ℝ) ^ 8 := by
      refine sum_le_sum fun m _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_b22GoodRestPhysicalCoefficient_le_local hn m z hz) 2).trans_eq ?_
      change ((m.divisors.card : ℝ) ^ 4 * L) ^ 2 = L ^ 2 * (m.divisors.card : ℝ) ^ 8
      ring
    _ ≤ L ^ 2 * (((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * L ^ 255) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (b22DivisorMoment_on_multiples_le (k := 8) hd) (by positivity)
    _ = _ := by change _ = ((n : ℝ) / d) * (d.divisors.card : ℝ) ^ 8 * L ^ 257; ring

private theorem sum_physical_pair_divisor_pow_le {n : ℕ} {S : Finset (ℕ × ℕ)}
    (f : ℕ × ℕ → ℕ) (hMem : ∀ p ∈ S, f p ∈ Icc 1 n)
    (hInj : Set.InjOn f (S : Set (ℕ × ℕ))) :
    (∑ p ∈ S, ((f p).divisors.card : ℝ) ^ 8) ≤
      ∑ x ∈ Icc 1 n, (x.divisors.card : ℝ) ^ 8 := by
  calc
    _ = ∑ x ∈ S.image f, (x.divisors.card : ℝ) ^ 8 := by
      symm
      exact sum_image hInj
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact hMem p hp

/-- At a fixed total, the original physical pairs have an averaged divisor
bound because each of the two coordinate projections is injective. -/
theorem sum_norm_b22OtherMarkPhysicalCoefficient_atTotal_le
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (P : ℕ → ℕ → Prop) :
    (∑ p ∈ b22PhysicalPairsAtTotal n m P, ‖b22OtherMarkPhysicalCoefficient n p.1 p.2‖) ≤
      (n : ℝ) * logBudget n ^ 257 := by
  let S := b22PhysicalPairsAtTotal n m P
  let D (x : ℕ) : ℝ := x.divisors.card
  let L := logBudget n
  have hSupport (p : ℕ × ℕ) (hp : p ∈ S) :
      p ∈ (Icc 1 n) ×ˢ (Icc 1 n) ∧ p.1 + p.2 = m := by
    obtain ⟨hp', hSum⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp').1, hSum⟩
  have hFirst : (∑ p ∈ S, D p.1 ^ 8) ≤ ∑ x ∈ Icc 1 n, D x ^ 8 := by
    apply sum_physical_pair_divisor_pow_le Prod.fst
      (fun p hp => (mem_product.mp (hSupport p hp).1).1)
    intro p hp q hq h
    have h1 := (hSupport p hp).2
    have h2 := (hSupport q hq).2
    change p.1 = q.1 at h
    exact Prod.ext h (by omega)
  have hSecond : (∑ p ∈ S, D p.2 ^ 8) ≤ ∑ x ∈ Icc 1 n, D x ^ 8 := by
    apply sum_physical_pair_divisor_pow_le Prod.snd
      (fun p hp => (mem_product.mp (hSupport p hp).1).2)
    intro p hp q hq h
    have h1 := (hSupport p hp).2
    have h2 := (hSupport q hq).2
    change p.2 = q.2 at h
    exact Prod.ext (by omega) h
  have hSum : (∑ x ∈ Icc 1 n, D x ^ 8) ≤ (n : ℝ) * L ^ 255 := by
    simpa only [D, L, show 2 ^ 8 - 1 = (255 : ℕ) by decide] using
      b22DivisorMoment_le_logBudget (n := n) (k := 8) hn le_rfl
  calc
    _ ≤ ∑ p ∈ S, ((D p.1 ^ 8 + D p.2 ^ 8) / 2) * L ^ 2 := by
      refine sum_le_sum fun p _ => (norm_b22OtherMarkPhysicalCoefficient_le_local hn).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_nonneg (D p.1 ^ 4 - D p.2 ^ 4)]
    _ = (((∑ p ∈ S, D p.1 ^ 8) + ∑ p ∈ S, D p.2 ^ 8) / 2) * L ^ 2 := by
      rw [← sum_add_distrib]
      simp only [div_eq_mul_inv]
      rw [← sum_mul, ← sum_mul]
    _ ≤ ((n : ℝ) * L ^ 255) * L ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [hFirst.trans hSum, hSecond.trans hSum]
    _ = _ := by dsimp only [L]; rw [mul_assoc, ← pow_add]

/-- Arbitrary nonzero totals are charged by the divisor count of each offset. -/
theorem b22OtherMark_sparseTotals_divisorMoment_finite {n : ℕ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (M : Finset ℕ) (hM : ∀ x ∈ Icc 1 n, ∀ y ∈ Icc 1 n, P x y → x + y ∈ M)
    (hRange : ∀ m ∈ M, m ≠ n) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      2048 * (n : ℝ) ^ (1 / 3 : ℝ) * logBudget n ^ 260 *
        ∑ m ∈ M, (((m : ℤ) - n).natAbs.divisors.card : ℝ) := by
  let w := b22NormalizedArcWidth n
  let L := logBudget n
  let mass (m : ℕ) : ℝ := (((m : ℤ) - n).natAbs.divisors.card : ℝ)
  let C := ∑ m ∈ M, mass m
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hw : 0 ≤ w := by dsimp [w, b22NormalizedArcWidth]; positivity
  have hC0 : 0 ≤ C := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans_le hn)
  rw [b22OtherMarkPhysicalValue_eq_sum_totals P M hM]
  calc
    _ ≤ ∑ m ∈ M, ((n : ℝ) * L ^ 257) * (2 * w * mass m * L) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
      rw [norm_mul]
      refine mul_le_mul ((norm_sum_le _ _).trans
        (sum_norm_b22OtherMarkPhysicalCoefficient_atTotal_le hn m P))
        (b22Kernel_norm_le_arcWidth_divisors hn hArc ?_) (norm_nonneg _) (by positivity)
      have hne := hRange m hm
      omega
    _ = (height n : ℝ) * (2 * L ^ 258 * C) := by
      calc
        _ = ((n : ℝ) * w * (2 * L ^ 258)) * (∑ m ∈ M, mass m) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          rw [show (258 : ℕ) = 257 + 1 by decide, pow_succ]
          ring
        _ = _ := by
          change ((n : ℝ) * w * (2 * L ^ 258)) * C = _
          dsimp only [w, b22NormalizedArcWidth]
          field_simp [hn0.ne']
    _ ≤ (1024 * L ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) * (2 * L ^ 258 * C) :=
      mul_le_mul_of_nonneg_right (b22Height_le_logBudget_rpow_third hn) (by positivity)
    _ = _ := by
      change _ = 2048 * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 260 * C
      rw [show (260 : ℕ) = 2 + 258 by decide, pow_add]
      ring

private theorem offset_divisor_mass_near_le {n J : ℕ} (hJn : J ≤ n) :
    (∑ m ∈ (Icc (n - J) (n + J)).erase n, (((m : ℤ) - n).natAbs.divisors.card : ℝ)) ≤
      2 * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) := by
  let I := Icc 1 J
  let near := (Icc (n - J) (n + J)).erase n
  let pos := I.image (fun j => n + j)
  let neg := I.image (fun j => n - j)
  let d (m : ℕ) : ℝ := (((m : ℤ) - n).natAbs.divisors.card : ℝ)
  have hSubset : near ⊆ pos ∪ neg := by
    intro m hm
    obtain ⟨hmn, hm⟩ := mem_erase.mp hm
    obtain ⟨hmin, hmax⟩ := mem_Icc.mp hm
    by_cases h : n < m
    · exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m - n, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩))
    · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨n - m, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩))
  have hDisj : Disjoint pos neg := by
    refine disjoint_left.mpr fun m hp hn => ?_
    obtain ⟨j, hj, h⟩ := mem_image.mp hp
    obtain ⟨k, hk, h'⟩ := mem_image.mp hn
    have hJ := (mem_Icc.mp hj).1
    omega
  have hInjPos : Set.InjOn (fun j : ℕ => n + j) (I : Set ℕ) := by
    intro j hj k hk h
    change n + j = n + k at h
    omega
  have hInjNeg : Set.InjOn (fun j : ℕ => n - j) (I : Set ℕ) := by
    intro j hj k hk h
    have hjn := (mem_Icc.mp (show j ∈ I from hj)).2.trans hJn
    have hkn := (mem_Icc.mp (show k ∈ I from hk)).2.trans hJn
    change n - j = n - k at h
    omega
  have hPos : (∑ m ∈ pos, d m) = ∑ j ∈ I, (j.divisors.card : ℝ) := by
    rw [show pos = I.image (fun j => n + j) from rfl, sum_image hInjPos]
    refine sum_congr rfl fun j _ => ?_
    simp only [d, Nat.cast_add, add_sub_cancel_left, Int.natAbs_natCast]
  have hNeg : (∑ m ∈ neg, d m) = ∑ j ∈ I, (j.divisors.card : ℝ) := by
    rw [show neg = I.image (fun j => n - j) from rfl, sum_image hInjNeg]
    refine sum_congr rfl fun j hj => ?_
    have hjn := (mem_Icc.mp hj).2.trans hJn
    have heq : ((↑(n - j) : ℤ) - ↑n).natAbs = j := by omega
    simp only [d, heq]
  calc
    _ ≤ ∑ m ∈ pos ∪ neg, d m := sum_le_sum_of_subset_of_nonneg hSubset (fun _ _ _ => by
      dsimp only [d]
      positivity)
    _ = _ := by rw [sum_union hDisj, hPos, hNeg, two_mul]

theorem b22OtherMark_closeOffset_divisorMoment_finite {n J : ℕ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hJn : J ≤ n)
    (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22CloseNonzeroTotal n J (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤
      4096 * (n : ℝ) ^ (1 / 3 : ℝ) * logBudget n ^ 261 * (J : ℝ) := by
  let M := (Icc (n - J) (n + J)).erase n
  let L := logBudget n
  have hL0 : 0 ≤ L := zero_le_one.trans (one_le_logBudget n)
  have hM (x : ℕ) (_hx : x ∈ Icc 1 n) (y : ℕ) (_hy : y ∈ Icc 1 n) (hp : P x y) :
      x + y ∈ M := by
    obtain ⟨hne, habs⟩ := hP x y hp
    exact mem_erase.mpr ⟨hne, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hD : (∑ j ∈ Icc 1 J, (j.divisors.card : ℝ)) ≤ (J : ℝ) * L := by
    by_cases h : J = 0
    · simp [h]
    · have hMoment := b22DivisorMoment_le_logBudget (k := 1) (Nat.one_le_iff_ne_zero.mpr h) hJn
      change (∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 1) ≤ (J : ℝ) * L ^ 1 at hMoment
      simpa only [pow_one] using hMoment
  have hMass := (offset_divisor_mass_near_le hJn).trans
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 2))
  calc
    _ ≤ _ := b22OtherMark_sparseTotals_divisorMoment_finite hn hArc M hM
      (fun _ hm => (mem_erase.mp hm).1)
    _ ≤ (2048 * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 260) * (2 * ((J : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by
      change _ = 4096 * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 261 * (J : ℝ)
      rw [show (261 : ℕ) = 260 + 1 by decide, pow_succ]
      ring

/-- The near window reaches the scale n^(2/3) up to an explicit logarithmic factor. -/
def b22LogOffsetCutoff (n A : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (2 / 3 : ℝ) / logBudget n ^ (261 + A)⌋₊

theorem b22OtherMark_closeLogOffset_finite {n A : ℕ} {P : ℕ → ℕ → Prop}
    (hn : 1 ≤ n) (hArc : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : ∀ x y, P x y → b22CloseNonzeroTotal n (b22LogOffsetCutoff n A) (x + y)) :
    ‖b22OtherMarkPhysicalValue n P‖ ≤ 4096 * (n : ℝ) / logBudget n ^ A := by
  let L := logBudget n
  let J := b22LogOffsetCutoff n A
  have hL := one_le_logBudget n
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hDen : (1 : ℝ) ≤ L ^ (261 + A) := one_le_pow₀ hL
  have hCut : (J : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) / L ^ (261 + A) :=
    Nat.floor_le (by positivity)
  have hJnR : (J : ℝ) ≤ n := by
    refine hCut.trans ((div_le_self (Real.rpow_nonneg hn0.le _) hDen).trans ?_)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hJn : J ≤ n := by exact_mod_cast hJnR
  have hPow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = n := by
    rw [← Real.rpow_add hn0, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  calc
    _ ≤ _ := b22OtherMark_closeOffset_divisorMoment_finite hn hJn hArc hP
    _ ≤ (4096 * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 261) *
        ((n : ℝ) ^ (2 / 3 : ℝ) / L ^ (261 + A)) :=
      mul_le_mul_of_nonneg_left hCut (by positivity)
    _ = 4096 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) / L ^ A := by
      rw [pow_add]
      field_simp [hL0.ne']
    _ = _ := by rw [hPow]

theorem b22OtherMark_closeLogOffset_saving {P : ℕ → ℕ → ℕ → Prop}
    (hP : ∀ n x y, P n x y → b22CloseNonzeroTotal n (b22LogOffsetCutoff n 1) (x + y)) :
    Saving (fun n => b22OtherMarkPhysicalValue n (P n)) := by
  intro e he
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (4096 / e))
  have hEventually : ∀ᶠ n : ℕ in atTop, ‖b22OtherMarkPhysicalValue n (P n)‖ ≤ e * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_b22WideArc_cover_disjoint, hLog]
      with n hn hArc hLn
    have hLe : 4096 / e ≤ logBudget n :=
      hLn.trans ((show Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ) by linarith).trans
        (one_add_log_le_b22Budget hn le_rfl))
    have hL : 0 < logBudget n := zero_lt_one.trans_le (one_le_logBudget n)
    have hMul : (4096 : ℝ) ≤ e * logBudget n := by
      simpa only [mul_comm] using (div_le_iff₀ he).mp hLe
    refine (b22OtherMark_closeLogOffset_finite hn hArc (hP n)).trans ?_
    rw [pow_one, div_le_iff₀ hL]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hMul (Nat.cast_nonneg n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  exact ⟨N, fun n hn _ => hN n hn⟩

def b22LogOffsetInteriorValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y =>
    b22TargetGcdInteriorPhysicalCut n x y ∧ ¬b22CloseNonzeroTotal n (b22LogOffsetCutoff n 1) (x + y))

def b22LogOffsetInteriorRemovedValue (n : ℕ) : ℂ :=
  b22OtherMarkPhysicalValue n (fun x y =>
    b22TargetGcdInteriorPhysicalCut n x y ∧ b22CloseNonzeroTotal n (b22LogOffsetCutoff n 1) (x + y))

theorem b22InteriorOffsets_iff_logOffset_exceptional :
    B22InteriorOffsetsExceptional ↔ B22InteriorSavingOnExceptionalTargets b22LogOffsetInteriorValue := by
  refine b22InteriorOffsets_iff_targetGcd_exceptional.trans ?_
  apply b22InteriorSaving_iff_of_add (r := b22LogOffsetInteriorRemovedValue)
  · intro n _
    unfold b22TargetGcdInteriorValue b22LogOffsetInteriorValue b22LogOffsetInteriorRemovedValue
      b22OtherMarkPhysicalValue
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : b22TargetGcdInteriorPhysicalCut n x y <;>
      by_cases hj : b22CloseNonzeroTotal n (b22LogOffsetCutoff n 1) (x + y) <;> simp [h, hj]
  · exact b22OtherMark_closeLogOffset_saving (fun _ _ _ h => h.2)


end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B13Residue

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The inner and outer signed terms of the verified B13 residue reduction. -/
def b13ResidueParts : ℕ → ℂ × ℂ :=
  let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
      let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (u k:ℂ)*E ((k:ℝ)*t))
      let Q := fun n : ℕ => (Nat.log 2 (n+2))^2
      let Q₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let H := fun n : ℕ => 256 * Q₁ n * Q n
      let wideArcs := fun n : ℕ => {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤Q₁ n ∧ a≤q ∧ Nat.Coprime a q ∧ |t-(a:ℝ)/(q:ℝ)| ≤ (H n:ℝ)/((q:ℝ)*(n:ℝ))}
      let Λ := ArithmeticFunction.vonMangoldt
      let μ := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ)
      let U := fun n : ℕ => ⌊(n:ℝ)^(1/16:ℝ)⌋₊
      let B₁ := fun n : ℕ => ⌊(n:ℝ)^(1/4:ℝ)⌋₊
      let B₂ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
      let B₃ := fun n : ℕ => ⌊(n:ℝ)^(2/3:ℝ)⌋₊
      let τ₁ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => U n < a ∧ a ≤ B₁ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let τ₃ := fun (n m : ℕ) => ∑ a ∈ (Nat.divisors m).filter (fun a => B₂ n < a ∧ a ≤ B₃ n ∧ U n < m / a), (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), μ d) * Λ (m / a)
      let Jdeep := fun (n : ℕ) (u v : ℕ → ℝ) => intervalIntegral (fun t => (wideArcs n)ᶜ.indicator (fun x => S n u x * S n v x * E (-(n:ℝ)*x)) t) (0:ℝ) 1 MeasureTheory.volume
      let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      let truncate : ArithmeticFunction ℝ → ℕ → ArithmeticFunction ℝ := fun f H => ⟨fun m => if m ≤ H then f m else 0, by simp⟩
      let PL := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 96 : ℝ)⌋₊
      let PR := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 256 : ℝ)⌋₊
      let K := fun n : ℕ => ⌊(n : ℝ) ^ (33 / 64 : ℝ)⌋₊
      let Lcap := fun n : ℕ => ⌊(n : ℝ) ^ (3 / 10 : ℝ)⌋₊
      let split := fun n : ℕ => ⌊(n : ℝ) ^ (7 / 12 : ℝ)⌋₊
      let stepCap := fun n : ℕ => U n * ⌊(n : ℝ) ^ (111 / 256 : ℝ)⌋₊
      let F := fun (P : ℕ) => ((M - truncate M P) * (Λ - truncate Λ P) : ArithmeticFunction ℝ)
      let u := fun i : ℕ × ℕ => i.1 * i.2
      let vl := fun j : (Σ _ : ℕ, ℕ) => j.2 * j.1
      let vh := fun j : (Σ _ : ℕ, ℕ × ℕ) => j.1 * j.2.1 * j.2.2
      let X := fun n : ℕ => (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter (fun i => u i ≤ n))
      let Y := fun n : ℕ => (Finset.Ioc (U n) (min n (K n))).sigma (fun b => Finset.Icc 1 (min (U n) (n / b)))
      let Z := fun n : ℕ => ((Finset.Icc 1 (U n)).sigma (fun d => Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d)) ×ˢ Finset.Icc 1 n)).filter (fun j => vh j ≤ n)
      let geo := fun (g a b : ℕ) (t : ℝ) => ∑ s ∈ Finset.Ioc a b, E (((g * s : ℕ) : ℝ) * t)
      let integral := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; let volume : ℝ := if e ∣ n then ((max 0 (B-A) : ℤ) : ℝ)/((h/e : ℕ) : ℝ) else 0; let discrepancy : ℝ := if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0; (discrepancy : ℂ) + ((volume : ℂ) - (intervalIntegral (fun x => (wideArcs n).indicator (fun t => E (((-(n : ℤ)) : ℝ) * t) * (geo g a b t * geo h c d t)) x) (0 : ℝ) 1 MeasureTheory.volume)))
      let w := fun (n : ℕ) (i : ℕ × ℕ) => ((∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), μ d : ℝ) : ℂ) * (F (PL n) i.2 : ℂ)
      let errorPart := fun (n g h a b c d : ℕ) => (let e := g.gcd h; let A := max (a : ℤ) (((n : ℤ) - (h : ℤ)*d - 1)/(g : ℤ)); let B := min (b : ℤ) (((n : ℤ) - (h : ℤ)*((c : ℤ)+1))/(g : ℤ)); let m : ℤ := (h/e : ℕ); let z := ((n/e : ℕ) : ℤ) * Nat.gcdA (g/e) (h/e) % m; if e ∣ n then (if A ≤ B then ((((A-z) % m : ℤ) : ℝ) - (((B-z) % m : ℤ) : ℝ))/(m : ℝ) else 0) else 0)
      let expandedCap := fun n : ℕ => ⌊(n : ℝ)^(511/768 : ℝ)⌋₊
      let inside := fun (n u v : ℕ) =>
        stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n
      let outside := fun (n u v : ℕ) =>
        (stepCap n^2 < u*v ∧ u.gcd v ≤ stepCap n) ∧ ¬(u ≤ expandedCap n ∧ v ≤ expandedCap n)
      let insideLow := fun n : ℕ =>
        ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
        ∑ j ∈ ((Y n).filter (fun j => ¬j.1 ∣ n)).filter (fun j => vl j ≤ expandedCap n),
          @ite ℂ (inside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
            (errorPart n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j)) : ℂ)) 0
      let insideHigh := fun n : ℕ =>
        ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
        ∑ j ∈ (Z n).filter (fun j => vh j ≤ expandedCap n),
          @ite ℂ (inside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
            (errorPart n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j) : ℂ)) 0
      let outsideLow := fun n : ℕ =>
        ∑ i ∈ X n, ∑ j ∈ (Y n).filter (fun j => ¬j.1 ∣ n),
          @ite ℂ (outside n (u i) (vl j)) (Classical.propDecidable _) (w n i*((-(μ j.2 : ℂ))*(Λ j.1 : ℂ))*
            integral n (u i) (vl j) 0 (n/u i) 0 (min (B₃ n/j.2) (n/vl j))) 0
      let outsideHigh := fun n : ℕ =>
        ∑ i ∈ X n, ∑ j ∈ Z n,
          @ite ℂ (outside n (u i) (vh j)) (Classical.propDecidable _) (w n i*((-(μ j.1 : ℂ))*(F (PR n) j.2.2 : ℂ))*
            integral n (u i) (vh j) 0 (n/u i) (K n/j.2.2) (n/vh j)) 0
  fun n => (insideLow n + insideHigh n, outsideLow n + outsideHigh n)

def B13Inner : Prop := Saving (fun n => (b13ResidueParts n).1)
def B13Outer : Prop := Saving (fun n => (b13ResidueParts n).2)

theorem b13_recovery (hInner : B13Inner) (hOuter : B13Outer) : Frozen.B13 := by
  apply Conjectures.Goldbach.B13BilateralVaughanReduction.mpr
  apply Conjectures.Goldbach.B13NondividingResidueReduction.mpr
  exact Saving.add hInner hOuter (fun _ _ => rfl)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B23Trusted

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

private theorem short_weight_eq (n m : ℕ) :
    (b23Short n m : ℂ) =
      DyadicMixedB3ShortStep.shortCoeff n (edgeTwo n) (edgeThree n) (verifiedStepCap n) m := by
  simp only [b23Short, DyadicMixedB3ShortStep.shortCoeff, DyadicMixedB3ShortStep.Ucut,
    DyadicMixedB3ShortStep.bigStep, DyadicMixedB3ShortStep.muReal, cutoff, mu, lambda,
    verifiedStepCap, min_self, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
  refine sum_congr (by ext a; simp) fun a _ => ?_
  exact sum_congr (by ext d; simp) (fun d _ => rfl)

theorem verified_b23_short : B23Short := by
  intro e he
  obtain ⟨N, hN⟩ := DyadicMixedB3ShortStep.deepIntegral_eventually e he
  refine ⟨N, fun n hn _ => ?_⟩
  have heq : pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n) =
      DyadicMixedB3ShortStep.deepIntegral n (edgeTwo n) (edgeThree n) (verifiedStepCap n) := by
    unfold pairIntegral DyadicMixedB3ShortStep.deepIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only [series, DyadicMixedB4ArcDecomposition.plainPolynomial, short_weight_eq] <;> rfl
  change ‖pairIntegral (wideArcs n)ᶜ n (upperCoefficient n .second lambda) (b23Short n)‖ ≤ e * (n : ℝ)
  rw [heq]
  exact hN n hn (edgeTwo n) (edgeThree n) (verifiedStepCap n)

theorem b23_recovery (hLong : B23Long) : Frozen.B23 :=
  b23_recovery_of_short verified_b23_short hLong

end B22PrimeDenseNonzeroProof

end
