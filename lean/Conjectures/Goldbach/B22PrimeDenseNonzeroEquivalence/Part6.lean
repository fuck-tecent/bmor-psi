import Conjectures.Goldbach.B22PrimeDenseNonzeroEquivalence.Part5

section

-- B22PrimeDenseNonzeroProof.B22VaughanShortSlice

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem b22VaughanAtomBlockEnergy_le_dyadic_left_budget
    (depth uLo uHi vLo vHi cap : ℕ) (A : Finset ℕ)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell))
    (z : ℕ → ℂ) (γ β : ℕ → ℝ) (α B : ℝ)
    (hu : uHi ≤ 2 ^ depth) (hB : 0 ≤ B)
    (hBlock : ∀ c ∈ dyadicIntervalCells depth uLo uHi,
      b22VaughanAtomBlockEnergy cap A (dyadicCell c) IA ID IPM vLo vHi z γ β α ≤ B) :
    b22VaughanAtomBlockEnergy cap A (Ico uLo uHi) IA ID IPM vLo vHi z γ β α ≤
      (↑(2 * (depth + 1)) : ℝ) ^ 2 * B := by
  let I := dyadicIntervalCells depth uLo uHi
  let J : Finset Unit := {()}
  have hI : (I.card : ℝ) ≤ (↑(2 * (depth + 1)) : ℝ) := by
    exact_mod_cast dyadicIntervalCells_card_le depth uLo uHi
  have hSum := b22VaughanAtomBlockEnergy_le_sum_of_partitions I J dyadicCell
    (fun _ => vLo) (fun _ => vHi) (Ico uLo uHi) vLo vHi cap A IA ID IPM z γ β α
    (fun c hc d hd hne => dyadicInterval_cells_disjoint hu hc hd hne)
    (fun _ _ _ _ hne => (hne (Subsingleton.elim _ _)).elim)
    (dyadicIntervalCells_biUnion_eq_Ico depth uLo uHi hu) (by simp [J])
  calc
    _ ≤ (I.card : ℝ) * ∑ c ∈ I, b22VaughanAtomBlockEnergy cap A (dyadicCell c) IA ID IPM vLo vHi z γ β α := by
      simpa only [J, card_singleton, Nat.cast_one, mul_one, sum_singleton] using hSum
    _ ≤ (I.card : ℝ) * ∑ _ ∈ I, B :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun c hc => hBlock c hc) (Nat.cast_nonneg _)
    _ = (I.card : ℝ) ^ 2 * B := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hI 2) hB

def b22VaughanShortSliceBudget (X : ℕ) : ℝ :=
  let D : ℝ := ↑(2 * (b22BoxDepth (2 * X) + 1) : ℕ)
  let s := b22VaughanScale X
  let L := b22VaughanLogScale (2 * X)
  4 * (2 * D ^ 2 * b22VaughanActualTypeOneBudget X +
    (12 * L ^ 8 * s ^ 10) ^ 2 + D ^ 4 * b22VaughanActualTypeTwoBudget X)

set_option maxHeartbeats 2400000 in
/-- Uniform pointwise square-sum bound on the original von Mangoldt
boxes of one positive short slice of comparable endpoints. -/
theorem b22VaughanShortSlice_lambda_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hDeep : α ∈ b22CommonDeepArcs X)
    (hDiv : ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X)
    (aLo aHi : ℕ) (haLo : (b22VaughanScale X) ^ 6 ≤ (aLo : ℝ))
    (haHi : (aHi : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8)
    (ha : aLo ≤ aHi) (ha' : aHi ≤ 2 * aLo)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (hz : ∀ a ∈ Ico aLo aHi, ‖z a‖ ≤ 1)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    b22RestrictedAtomBoxEnergy (2 * X) (Ico aLo aHi) IA ID IPM z lambda α ≤ b22VaughanShortSliceBudget X := by
  let cap := 2 * X
  let V := b22VaughanUniformCutoff X
  let d := b22BoxDepth cap
  let s := b22VaughanScale X
  let L := b22VaughanLogScale cap
  let A := Ico aLo aHi
  let D : ℝ := ↑(2 * (d + 1) : ℕ)
  let B₁ := b22VaughanActualTypeOneBudget X
  let B₂ := b22VaughanActualTypeTwoBudget X
  let E (w : ℕ → ℝ) := b22RestrictedAtomBoxEnergy cap A IA ID IPM z w α
  let γ₁ := truncate (μ : ArithmeticFunction ℝ) V
  let γ₂ := b22VaughanMainShortPair V
  let β₁ := ArithmeticFunction.log
  let β₂ : ArithmeticFunction ℝ := ζ
  let γR := b22VaughanMuFactor V
  let βR := b22VaughanLambdaFactor V
  let G (U : Finset ℕ) (l r : ℕ) (γ β : ℕ → ℝ) :=
    b22VaughanAtomBlockEnergy cap A U IA ID IPM l r z γ β α
  have hs := b22VaughanScale_one_le hX
  have ha0 : 0 < aLo := by exact_mod_cast (pow_pos (zero_lt_one.trans_le hs) 6).trans_le haLo
  have hA (a : ℕ) (h : a ∈ A) : 0 < a := ha0.trans_le (mem_Ico.mp h).1
  obtain ⟨q, r, hq, hqLo, hqHi, hC, hApprox⟩ := b22CommonDeepArcs_exists_reduced_approx hX hα hDeep
  have hQlo : s ^ 8 ≤ (q : ℝ) := (b22VaughanScale_pow_eight X).trans_le hqLo
  have hQhi : (q : ℝ) ≤ s ^ 16 := hqHi.trans (b22VaughanScale_pow_sixteen X).symm.le
  obtain ⟨hV, hVR, _, hVX⟩ := b22VaughanUniformCutoff_scales hX
  have hV2Cap : V ^ 2 ≤ cap := hVX.trans (by unfold cap; omega)
  have hd : cap + 1 ≤ 2 ^ d := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (cap + 1)
  have hVDepth : V ^ 2 + 1 ≤ 2 ^ d := (Nat.succ_le_succ hV2Cap).trans hd
  have hB1 : 0 ≤ B₁ := by unfold B₁ b22VaughanActualTypeOneBudget; positivity
  have hL0 : 0 ≤ L := zero_le_one.trans (b22VaughanLogScale_one_le cap)
  have hB2 : 0 ≤ B₂ := by unfold B₂ b22VaughanActualTypeTwoBudget; positivity
  have hTo (w : ℕ → ℝ) (U : Finset ℕ) (vLo vHi : ℕ) (γ β : ℕ → ℝ)
      (hW : ∀ p ≤ cap, w p = b22VaughanLongBlockWeight U vLo vHi γ β p) :
      E w = G U vLo vHi γ β :=
    b22RestrictedAtomBoxEnergy_congr_longWeight cap A IA ID IPM z w _ α fun a haA p hp => by
      have hpa : p ≤ a * p := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (hA a haA)
      exact hW p (hpa.trans hp)
  have hTypeOne (c : DyadicCell) (hc : c ∈ dyadicIntervalCells d 1 (V ^ 2 + 1)) :
      max (G (dyadicCell c) 1 (cap + 1) γ₁ β₁) (G (dyadicCell c) 1 (cap + 1) γ₂ β₂) ≤ B₁ := by
    obtain ⟨hLo, hHi, hWidth⟩ := dyadicInterval_cell_positive_endpoints (by decide : 0 < 1) hVDepth hc
    exact b22VaughanActualTypeOneBlock_le hX hq hC hApprox hQlo hQhi hDiv aLo aHi
      (c.2 * 2 ^ c.1) ((c.2 + 1) * 2 ^ c.1) haLo haHi ha ha' hLo
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) hWidth hHi IA ID IPM z hz hIA hID hIPM
  have hOneLog : E ((γ₁ * β₁ : ArithmeticFunction ℝ) : ℕ → ℝ) ≤ D ^ 2 * B₁ := by
    rw [hTo _ (Ico 1 (V ^ 2 + 1)) 1 (cap + 1) γ₁ β₁ (fun p hp => (b22VaughanTypeOneLog_squareWindow_eq V cap p hV hp).symm)]
    exact b22VaughanAtomBlockEnergy_le_dyadic_left_budget d 1 (V ^ 2 + 1) 1 (cap + 1) cap A IA ID IPM
      z γ₁ β₁ α B₁ hVDepth hB1 (fun c hc => (max_le_iff.mp (hTypeOne c hc)).1)
  have hOneZeta : E ((γ₂ * β₂ : ArithmeticFunction ℝ) : ℕ → ℝ) ≤ D ^ 2 * B₁ := by
    rw [hTo _ (Ico 1 (V ^ 2 + 1)) 1 (cap + 1) γ₂ β₂ (fun p hp => (b22VaughanTypeOneZeta_squareWindow_eq V cap p hp).symm)]
    exact b22VaughanAtomBlockEnergy_le_dyadic_left_budget d 1 (V ^ 2 + 1) 1 (cap + 1) cap A IA ID IPM
      z γ₂ β₂ α B₁ hVDepth hB1 (fun c hc => (max_le_iff.mp (hTypeOne c hc)).2)
  have hRest : E (vaughanRest V) ≤ D ^ 4 * B₂ := by
    have hEq : Ico (V + 1) (cap + 1) = Icc (V + 1) cap := by
      ext u
      simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
    rw [hTo _ (Ico (V + 1) (cap + 1)) (V + 1) (cap + 1) γR βR (fun p hp => by
      rw [hEq]
      exact (b22VaughanLongBlockWeight_full_eq_rest V cap p hp).symm)]
    calc
      _ ≤ (D * D) ^ 2 * B₂ := by
        refine b22VaughanAtomBlockEnergy_le_dyadic_factor_budget d d (V + 1) (cap + 1) (V + 1) (cap + 1)
          cap A IA ID IPM z γR βR α B₂ hd hd hB2 fun c hc e he => ?_
        obtain ⟨hULo, hUHi, hUWidth⟩ := dyadicInterval_cell_positive_endpoints (Nat.succ_pos V) hd hc
        obtain ⟨hVLo, hVHi, hVWidth⟩ := dyadicInterval_cell_positive_endpoints (Nat.succ_pos V) hd he
        exact b22VaughanActualRestBlock_le hX hq hC hApprox hQlo hQhi aLo aHi
          (c.2 * 2 ^ c.1) ((c.2 + 1) * 2 ^ c.1) (e.2 * 2 ^ e.1) ((e.2 + 1) * 2 ^ e.1)
          haLo haHi ha ha' hULo (Nat.mul_le_mul_right _ (Nat.le_succ _)) hUWidth
          hVLo (Nat.mul_le_mul_right _ (Nat.le_succ _)) hVWidth hUHi hVHi IA ID IPM z hz hIA hID hIPM
      _ = _ := by ring
  have hCut : E (truncate ArithmeticFunction.vonMangoldt V) ≤ (12 * L ^ 8 * s ^ 10) ^ 2 := by
    have hM : (↑(aHi * V) : ℝ) ≤ 3 * s ^ 10 := calc
      _ ≤ (3 * s ^ 8) * s ^ 2 := by
        rw [Nat.cast_mul]
        exact mul_le_mul haHi hVR (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
    have hMcap : aHi * V ≤ 8 * (cap + 1) := by
      have hS : s ^ 10 ≤ X := (pow_le_pow_right₀ hs (by decide : 10 ≤ 24)).trans (b22VaughanScale_pow_twentyFour X).le
      have hM3 : (↑(aHi * V) : ℝ) ≤ 3 * (X : ℝ) := hM.trans (mul_le_mul_of_nonneg_left hS (by norm_num))
      have hN : aHi * V ≤ 3 * X := by exact_mod_cast hM3
      unfold cap
      omega
    have hVC : V ≤ cap := calc
      _ ≤ V ^ 2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left V hV
      _ ≤ X := hVX
      _ ≤ _ := by unfold cap; omega
    have hLogV : Real.log (V : ℝ) ≤ L := by
      have h := b22VaughanLogScale_bounds cap V (by omega)
      linarith only [h]
    have hLogM := b22VaughanLogScale_bounds cap (aHi * V) hMcap
    calc
      _ ≤ (4 * Real.log (V : ℝ) * (↑(aHi * V) : ℝ) * (1 + Real.log (↑(aHi * V) : ℝ)) ^ 7) ^ 2 :=
        sum_sq_norm_b22VaughanCutoffAtomBoxes_le cap aHi V A IA ID IPM z α (ha0.trans_le ha) hV
          hz hA (fun a haA => (mem_Ico.mp haA).2.le) hIA hID hIPM
      _ ≤ (4 * L * (3 * s ^ 10) * L ^ 7) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hLogV (by norm_num)) hM
            (Nat.cast_nonneg _) (by unfold L b22VaughanLogScale; positivity))
            (pow_le_pow_left₀ (by positivity) hLogM 7) (by positivity) (by unfold L b22VaughanLogScale; positivity)) 2
      _ = _ := by ring
  change E lambda ≤ _
  calc
    _ ≤ 4 * (E ((γ₁ * β₁ : ArithmeticFunction ℝ) : ℕ → ℝ) + E ((γ₂ * β₂ : ArithmeticFunction ℝ) : ℕ → ℝ) +
        E (truncate ArithmeticFunction.vonMangoldt V) + E (vaughanRest V)) :=
      b22RestrictedAtomBoxEnergy_lambda_le_vaughan V cap A IA ID IPM z α
    _ ≤ 4 * (D ^ 2 * B₁ + D ^ 2 * B₁ + (12 * L ^ 8 * s ^ 10) ^ 2 + D ^ 4 * B₂) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hOneLog hOneZeta) hCut) hRest) (by norm_num)
    _ = _ := by unfold b22VaughanShortSliceBudget D B₁ B₂ L s cap d; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanShortBand

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Uniform pointwise budget for the original short range on [X, 2X]. -/
def b22VaughanShortBandBudget (X : ℕ) : ℝ :=
  (↑(2 * (b22BoxDepth (2 * X) + 1)) : ℝ) ^ 2 * b22VaughanShortSliceBudget X

set_option maxHeartbeats 1800000 in
/-- The fixed-level atom boxes with the actual common short window satisfy
one pointwise Vaughan bound, uniformly in the two short phases. -/
theorem b22VaughanShortBand_lambda_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hDeep : α ∈ b22CommonDeepArcs X)
    (hDiv : ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X)
    (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ)
    (hz : ∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1)
    (hIA : ∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) (hID : ∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1)
    (hIPM : ∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) :
    b22RestrictedAtomBoxEnergy (2 * X) (b22VaughanShortRange X) IA ID IPM z lambda α ≤
      b22VaughanShortBandBudget X := by
  classical
  let cap := 2 * X
  let d := b22BoxDepth cap
  let lo := edgeOne X + 1
  let hi := edgeTwo cap + 1
  let I := dyadicIntervalCells d lo hi
  let Box := DyadicCell × (DyadicCell × (DyadicCell × DyadicCell))
  let T : Finset Box := IA ×ˢ (ID ×ˢ IPM)
  let B := b22VaughanShortSliceBudget X
  let atomSet (t : Box) := b22BoxAtoms cap ![t.1, t.2.2.1, t.2.1, t.2.2.2]
  let rows (t : Box) (U : Finset ℕ) := (atomSet t).filter (fun r => r.short ∈ U)
  let w (r : Atom) : ℂ := (r.weight lambda : ℂ) * z r.short
  let f (c : DyadicCell) (t : Box) := atomFourierSeries (rows t (dyadicCell c)) w α
  have hB : 0 ≤ B := by
    have hL : 0 ≤ b22VaughanLogScale cap := zero_le_one.trans (b22VaughanLogScale_one_le cap)
    have hs : 0 ≤ b22VaughanScale X := zero_le_one.trans (b22VaughanScale_one_le hX)
    unfold B b22VaughanShortSliceBudget b22VaughanActualTypeOneBudget b22VaughanActualTypeTwoBudget
    positivity
  have hCap : 1 ≤ cap := by unfold cap; omega
  have hEdge : edgeTwo cap ≤ cap := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hCap : (1 : ℝ) ≤ cap)
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hDepth : hi ≤ 2 ^ d := (Nat.succ_le_succ hEdge).trans (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (cap + 1))
  have hI : (I.biUnion dyadicCell) = b22VaughanShortRange X :=
    dyadicIntervalCells_biUnion_eq_Ico d lo hi hDepth
  have hCover (t : Box) : (I.biUnion fun c => rows t (dyadicCell c)) = rows t (b22VaughanShortRange X) := by
    ext r
    constructor
    · intro hr
      obtain ⟨c, hc, hrC⟩ := mem_biUnion.mp hr
      obtain ⟨hrB, hrS⟩ := mem_filter.mp hrC
      exact mem_filter.mpr ⟨hrB, hI ▸ mem_biUnion.mpr ⟨c, hc, hrS⟩⟩
    · intro hr
      obtain ⟨hrB, hrS⟩ := mem_filter.mp hr
      obtain ⟨c, hc, hrC⟩ := mem_biUnion.mp (hI.symm ▸ hrS)
      exact mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hrB, hrC⟩⟩
  have hSeries (t : Box) : atomFourierSeries (rows t (b22VaughanShortRange X)) w α =
      ∑ c ∈ I, f c t := by
    have hPair : (↑I : Set DyadicCell).PairwiseDisjoint (fun c => rows t (dyadicCell c)) := by
      intro c hc e he hne
      exact disjoint_left.mpr fun r hrC hrE => disjoint_left.mp (dyadicInterval_cells_disjoint hDepth hc he hne)
        (mem_filter.mp hrC).2 (mem_filter.mp hrE).2
    unfold f atomFourierSeries
    rw [← hCover t, sum_biUnion hPair]
  have hSlice (c : DyadicCell) (hc : c ∈ I) : (∑ t ∈ T, ‖f c t‖ ^ 2) ≤ (Real.sqrt B) ^ 2 := by
    obtain ⟨hLo, hHi, hRatio⟩ := dyadicInterval_cell_positive_endpoints (Nat.succ_pos (edgeOne X)) hDepth hc
    obtain ⟨hShortLo, hShortHi⟩ := b22VaughanShortRange_scales hX
    have hLower : (b22VaughanScale X) ^ 6 ≤ (↑(c.2 * 2 ^ c.1) : ℝ) := hShortLo.trans (by exact_mod_cast hLo)
    have hUpper : (↑((c.2 + 1) * 2 ^ c.1) : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8 :=
      (by exact_mod_cast hHi : (↑((c.2 + 1) * 2 ^ c.1) : ℝ) ≤ (hi : ℝ)).trans hShortHi
    have hSliceBound := b22VaughanShortSlice_lambda_le hX hα hDeep hDiv
      (c.2 * 2 ^ c.1) ((c.2 + 1) * 2 ^ c.1) hLower hUpper (Nat.mul_le_mul_right _ (Nat.le_succ _))
      hRatio IA ID IPM z (fun a ha => hz a (dyadicInterval_cell_subset hDepth hc ha)) hIA hID hIPM
    rw [Real.sq_sqrt hB]
    simpa only [T, Box, sum_product, f, rows, atomSet, w, dyadicCell, B, cap, b22RestrictedAtomBoxEnergy] using hSliceBound
  calc
    _ = ∑ t ∈ T, ‖∑ c ∈ I, f c t‖ ^ 2 := by
      simp only [T, Box, sum_product]
      refine sum_congr rfl fun S _ => sum_congr rfl fun D _ => sum_congr rfl fun C _ => ?_
      exact congrArg (fun v : ℂ => ‖v‖ ^ 2) (hSeries (S,D,C))
    _ ≤ (∑ _c ∈ I, Real.sqrt B) ^ 2 :=
      sum_norm_sq_sum_le_of_row_bounds T I f _ (fun _ _ => Real.sqrt_nonneg _) hSlice
    _ = (I.card : ℝ) ^ 2 * B := by rw [sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt hB]
    _ ≤ _ := by
      have hCount : (I.card : ℝ) ≤ (↑(2 * (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast dyadicIntervalCells_card_le d lo hi
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hCount 2) hB

/-- The required fixed-level bound holds uniformly once the ambient target
is large enough for the pointwise divisor majorant. -/
theorem eventually_b22VaughanShortBand_lambda_le :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ α ∈ Set.Icc (0 : ℝ) 1, α ∈ b22CommonDeepArcs X →
      ∀ (IA ID : Finset DyadicCell) (IPM : Finset (DyadicCell × DyadicCell)) (z : ℕ → ℂ),
        (∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) →
        (∀ c ∈ IA, ∀ d ∈ IA, c.1 = d.1) → (∀ c ∈ ID, ∀ d ∈ ID, c.1 = d.1) →
        (∀ c ∈ IPM, ∀ d ∈ IPM, c.1.1 = d.1.1 ∧ c.2.1 = d.2.1) →
        b22RestrictedAtomBoxEnergy (2 * X) (b22VaughanShortRange X) IA ID IPM z lambda α ≤ b22VaughanShortBandBudget X := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), eventually_b22VaughanRowDivisorBound] with X hX hDiv
  intro α hα hDeep IA ID IPM z hz hIA hID hIPM
  exact b22VaughanShortBand_lambda_le hX hα hDeep hDiv IA ID IPM z hz hIA hID hIPM

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22ShortBandMaskTransfer

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Cut a fixed phase off outside the common short interval. -/
def b22GatedShortPhase (X : ℕ) (z : ℕ → ℂ) (a : ℕ) : ℂ :=
  if a ∈ b22VaughanShortRange X then z a else 0

theorem norm_b22GatedShortPhase_le {X : ℕ} {z : ℕ → ℂ}
    (hz : ∀ a ∈ b22VaughanShortRange X, ‖z a‖ ≤ 1) (a : ℕ) :
    ‖b22GatedShortPhase X z a‖ ≤ 1 := by
  by_cases ha : a ∈ b22VaughanShortRange X
  · simpa only [b22GatedShortPhase, ite_eq_left ha] using hz a ha
  · simp [b22GatedShortPhase, ha]

/-- Cutting off the phases preserves the actual coefficients throughout the target interval. -/
theorem b22PhaseValue_gatedShort_eq {X n : ℕ} (hXn : X ≤ n) (hn : n ≤ 2 * X)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v (b22GatedShortPhase X lhs) (b22GatedShortPhase X rhs) =
      b22PhaseValue n u v lhs rhs := by
  have hShort (r : Atom) (hr : r ∈ atoms n .second) : r.short ∈ b22VaughanShortRange X := by
    rw [b22Atoms_eq_ambientFilter hn] at hr
    obtain ⟨_, hs⟩ := mem_filter.mp hr
    exact b22VaughanShortRange_mem hXn hn hs.2.1 hs.2.2.1
  unfold b22PhaseValue
  exact sum_congr rfl fun r hr => sum_congr rfl fun t ht => by
    simp only [b22GatedShortPhase, ite_eq_left (hShort r hr), ite_eq_left (hShort t ht)]

/-- The cutoff can be applied to either the atoms or the weights in any fixed series. -/
theorem b22AtomSeries_gatedShort_eq (X : ℕ) (A : Finset Atom) (u : ℕ → ℕ → ℝ)
    (z : ℕ → ℂ) (α : ℝ) :
    atomFourierSeries A (fun r => (r.weight (u r.short) : ℂ) * b22GatedShortPhase X z r.short) α =
      atomFourierSeries (A.filter fun r => r.short ∈ b22VaughanShortRange X)
        (fun r => (r.weight (u r.short) : ℂ) * z r.short) α := by
  unfold atomFourierSeries
  rw [sum_filter]
  exact sum_congr rfl fun r _ => by
    by_cases hr : r.short ∈ b22VaughanShortRange X <;> simp [b22GatedShortPhase, hr]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanBoxLevelBudget

open Finset

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22AtomL2Budget

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanAmbientEnergy

open Finset MeasureTheory

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanTargetEnergy

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22ExceptionalRecovery

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22VaughanEnergyGrowth

open Finset Filter
open scoped Classical

namespace B22PrimeDenseNonzeroProof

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

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22BilateralTail

open Finset Filter Topology
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private abbrev separatedCoefficient : ℕ → ℂ :=
  deepPart .second .second (fun n r t => ¬ balancedShorts n r t)

private theorem eventually_mixed_ambient_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2 * X),
      ‖b22SeparatedMixedValue n‖ ≤ A * (X : ℝ) ^ (255 / 256 + ε) := by
  obtain ⟨C, hC, hMixed⟩ := b22SeparatedMixed_power_bound hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hMixed
  let s : ℝ := 255 / 256 + ε
  refine ⟨C * (2 : ℝ) ^ s, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with X hXN
  intro n hn
  obtain ⟨hLow, hHigh⟩ := mem_Icc.mp hn
  have hHigh' : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hHigh
  have hs : 0 ≤ s := by dsimp [s]; positivity
  calc
    _ ≤ C * (n : ℝ) ^ s := hN n (hXN.trans hLow)
    _ ≤ C * (2 * (X : ℝ)) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hHigh' hs) hC.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg X), mul_assoc]

private theorem separated_bilateral_norm_le (n : ℕ) :
    ‖b22SeparatedBilateralValue n‖ ≤ ‖separatedCoefficient n‖ + ‖b22SeparatedMixedValue n‖ := by
  calc
    _ = ‖separatedCoefficient n - b22SeparatedMixedValue n‖ := by
      congr 1
      rw [show separatedCoefficient n = b22SeparatedMixedValue n +
        b22SeparatedBilateralValue n from (b22Separated_vaughan_partition n).symm]
      ring
    _ ≤ _ := norm_sub_le _ _

private theorem bilateral_energy_of_mixed_small (T : Finset ℕ)
    (hSmall : ∀ n ∈ T, 2 * ‖b22SeparatedMixedValue n‖ ≤ ‖b22SeparatedBilateralValue n‖) :
    (∑ n ∈ T, ‖b22SeparatedBilateralValue n‖ ^ 2) ≤
      4 * ∑ n ∈ T, ‖separatedCoefficient n‖ ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hNorm := separated_bilateral_norm_le n
  have hPoint : ‖b22SeparatedBilateralValue n‖ ≤ 2 * ‖separatedCoefficient n‖ :=
    by linarith only [hNorm, hSmall n hn]
  exact (pow_le_pow_left₀ (norm_nonneg _) hPoint 2).trans_eq (by ring)

/-- The frozen bilateral remainder inherits the original mean-square estimate
on values whose size is above the uniform mixed-term scale. -/
theorem b22Separated_bilateral_tail_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X),
      ∀ t : ℝ, A * (X : ℝ) ^ (255 / 256 + ε) ≤ t →
        (∑ n ∈ T.filter (fun n => t ≤ ‖b22SeparatedBilateralValue n‖),
          ‖b22SeparatedBilateralValue n‖ ^ 2) ≤
          C * (X : ℝ) ^ (8 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 111 := by
  obtain ⟨A, hA, hMixed⟩ := eventually_mixed_ambient_bound hε
  obtain ⟨C, hC, hEnergy⟩ := b22Separated_deepPart_eightThirds_energy
  refine ⟨2 * A, 4 * C, by positivity, by positivity, ?_⟩
  filter_upwards [hMixed, hEnergy] with X hXM hXE
  intro T hT t ht
  let S := T.filter (fun n => t ≤ ‖b22SeparatedBilateralValue n‖)
  have hST : S ⊆ T := filter_subset _ _
  have hSmall : ∀ n ∈ S, 2 * ‖b22SeparatedMixedValue n‖ ≤ ‖b22SeparatedBilateralValue n‖ := by
    intro n hn
    calc
      _ ≤ 2 * (A * (X : ℝ) ^ (255 / 256 + ε)) :=
        mul_le_mul_of_nonneg_left (hXM n (hT (hST hn))) (by norm_num)
      _ = (2 * A) * (X : ℝ) ^ (255 / 256 + ε) := by ring
      _ ≤ t := ht
      _ ≤ _ := (mem_filter.mp hn).2
  calc
    _ ≤ 4 * ∑ n ∈ S, ‖separatedCoefficient n‖ ^ 2 := bilateral_energy_of_mixed_small S hSmall
    _ ≤ 4 * (C * (X : ℝ) ^ (8 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 111) :=
      mul_le_mul_of_nonneg_left (hXE S (hST.trans hT)) (by norm_num)
    _ = _ := by ring

private theorem eventually_power_le_log_threshold {A s : ℝ} (hA : 0 < A) (hs : s < 1) (J : ℕ) :
    ∀ᶠ X : ℕ in atTop, A * (X : ℝ) ^ s ≤ (X : ℝ) / (4 * (1 + Real.log (X : ℝ)) ^ J) := by
  let K := 4 * A * (2 : ℝ) ^ J
  have hK : 0 < K := by dsimp [K]; positivity
  have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLittle := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (J : ℝ) (sub_pos.mpr hs)).bound
    (inv_pos.mpr hK))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hLittle] with X hX hLog hSmall
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hL0 := Real.log_natCast_nonneg X
  have hSmall' : (Real.log (X : ℝ)) ^ J ≤ K⁻¹ * (X : ℝ) ^ (1 - s) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0 J),
      abs_of_nonneg (Real.rpow_nonneg hX0.le (1 - s))] using hSmall
  have hScaled : K * (Real.log (X : ℝ)) ^ J ≤ (X : ℝ) ^ (1 - s) := by
    calc
      _ ≤ K * (K⁻¹ * (X : ℝ) ^ (1 - s)) := mul_le_mul_of_nonneg_left hSmall' hK.le
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  have hLogPow : (1 + Real.log (X : ℝ)) ^ J ≤ (2 * Real.log (X : ℝ)) ^ J :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hLog]) J
  apply (le_div_iff₀ (by positivity : 0 < 4 * (1 + Real.log (X : ℝ)) ^ J)).2
  calc
    _ ≤ A * (X : ℝ) ^ s * (4 * (2 * Real.log (X : ℝ)) ^ J) := by gcongr
    _ = (X : ℝ) ^ s * (K * (Real.log (X : ℝ)) ^ J) := by dsimp [K]; rw [mul_pow]; ring
    _ ≤ (X : ℝ) ^ s * (X : ℝ) ^ (1 - s) :=
      mul_le_mul_of_nonneg_left hScaled (Real.rpow_nonneg hX0.le _)
    _ = X := by rw [← Real.rpow_add hX0, show s + (1 - s) = 1 by ring, Real.rpow_one]

private theorem eventually_mixedBelowLogThreshold (J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2 * X),
      ‖b22SeparatedMixedValue n‖ ≤ (X : ℝ) / (4 * (1 + Real.log (X : ℝ)) ^ J) := by
  obtain ⟨A, hA, hMixed⟩ := eventually_mixed_ambient_bound (show (0 : ℝ) < 1 / 512 by norm_num)
  have hPower := eventually_power_le_log_threshold hA (show (255 / 256 + 1 / 512 : ℝ) < 1 by norm_num) J
  filter_upwards [hMixed, hPower] with X hXM hXP
  exact fun n hn => (hXM n hn).trans hXP

/-- At a fixed logarithmic threshold, the true bilateral remainder has the same
power-saving exceptional count as the original separated coefficient. -/
theorem b22Separated_bilateral_log_exception_count (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ T ⊆ Icc X (2 * X),
      (↑(T.filter fun n => (X : ℝ) / (2 * (1 + Real.log (X : ℝ)) ^ J) ≤
        ‖b22SeparatedBilateralValue n‖).card : ℝ) ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ (111 + 2 * J) := by
  obtain ⟨C, hC, hEnergy⟩ := b22Separated_deepPart_eightThirds_energy
  refine ⟨16 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_mixedBelowLogThreshold J, hEnergy]
    with X hX hXM hXE
  intro T hT
  let L := 1 + Real.log (X : ℝ)
  let S := T.filter fun n => (X : ℝ) / (2 * L ^ J) ≤ ‖b22SeparatedBilateralValue n‖
  have hST : S ⊆ T := filter_subset _ _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hLog0 := Real.log_natCast_nonneg X
  have hL0 : 0 < L := by dsimp [L]; positivity
  have hSmall : ∀ n ∈ S, 2 * ‖b22SeparatedMixedValue n‖ ≤ ‖b22SeparatedBilateralValue n‖ := by
    intro n hn
    have hm := hXM n (hT (hST hn))
    calc
      _ ≤ 2 * ((X : ℝ) / (4 * L ^ J)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = (X : ℝ) / (2 * L ^ J) := by ring
      _ ≤ _ := (mem_filter.mp hn).2
  have hRescale :
      (∑ n ∈ S, ‖(2 : ℂ) * b22SeparatedBilateralValue n‖ ^ 2) ≤
        (16 * C) * (X : ℝ) ^ (8 / 3 : ℝ) * L ^ 111 := by
    simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_pow, ← mul_sum]
    calc
      _ ≤ 2 ^ 2 * (4 * ∑ n ∈ S, ‖separatedCoefficient n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (bilateral_energy_of_mixed_small S hSmall) (by norm_num)
      _ ≤ 2 ^ 2 * (4 * (C * (X : ℝ) ^ (8 / 3 : ℝ) * L ^ 111)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hXE S (hST.trans hT)) (by norm_num))
          (by norm_num)
      _ = _ := by ring
  have hAll : ∀ n ∈ S, (X : ℝ) / L ^ J ≤ ‖(2 : ℂ) * b22SeparatedBilateralValue n‖ := by
    intro n hn
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ = 2 * ((X : ℝ) / (2 * L ^ J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mem_filter.mp hn).2 (by norm_num)
  have hCount := count_large_targets_le_of_eightThirds_energy S
    (fun n => (2 : ℂ) * b22SeparatedBilateralValue n) 111 J hX0 hL0 hRescale
  rw [filter_eq_self.mpr hAll] at hCount
  exact hCount

/-- Even dyadic targets selected by the bilateral signal itself. -/
def b22SeparatedBilateralExceptionalTargets (X : ℕ) : Finset ℕ :=
  ((Icc X (2 * X)).filter Even).filter fun n =>
    (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖b22SeparatedBilateralValue n‖

theorem b22SeparatedBilateralExceptionalTargets_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (↑(b22SeparatedBilateralExceptionalTargets X).card : ℝ) ≤
        C * (X : ℝ) ^ (2 / 3 : ℝ) * (1 + Real.log (X : ℝ)) ^ 113 := by
  obtain ⟨C, hC, hCount⟩ := b22Separated_bilateral_log_exception_count 1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCount] with X hX
  simpa only [b22SeparatedBilateralExceptionalTargets, pow_one, show 111 + 2 * 1 = 113 by decide] using
    hX ((Icc X (2 * X)).filter Even) (filter_subset _ _)

def B22SeparatedBilateralExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) → ‖b22SeparatedBilateralValue n‖ ≤ e * (n : ℝ)

/-- It suffices to prove the actual signed bilateral estimate on its own sparse
dyadic exceptional sets. -/
theorem b22Separated_iff_bilateral_exceptional : B22Separated ↔ B22SeparatedBilateralExceptional := by
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := b22Separated_iff_bilateral.mp h e he
    exact ⟨N, fun k n hk hn => by
      have hn' := mem_filter.mp (mem_filter.mp hn).1
      exact hN n (hk.trans (mem_Icc.mp hn'.1).1) hn'.2⟩
  · intro h
    apply b22Separated_iff_exceptional.mpr
    intro e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22SeparatedMixed_saving (e / 2) (half_pos he)
    obtain ⟨P, hP⟩ := eventually_atTop.mp (eventually_mixedBelowLogThreshold 1)
    refine ⟨max N (max M P), fun k n hk hn => ?_⟩
    let X := (2 : ℕ) ^ k
    have hMem := mem_filter.mp hn
    have hMem' := mem_filter.mp hMem.1
    have hnX : X ≤ n := (mem_Icc.mp hMem'.1).1
    have hm := hP X (((le_max_right M P).trans (le_max_right N _)).trans hk) n hMem'.1
    have hTri : ‖separatedCoefficient n‖ ≤ ‖b22SeparatedMixedValue n‖ + ‖b22SeparatedBilateralValue n‖ := by
      change ‖deepPart .second .second (fun n r t => ¬ balancedShorts n r t) n‖ ≤ _
      rw [← b22Separated_vaughan_partition n]
      exact norm_add_le _ _
    have hLog0 := Real.log_natCast_nonneg X
    have hLogPos : 0 < 1 + Real.log (X : ℝ) := by positivity
    have hHalf0 : 0 ≤ (X : ℝ) / (4 * (1 + Real.log (X : ℝ))) := by positivity
    have hR : (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) ≤ ‖b22SeparatedBilateralValue n‖ := by
      have hFull : (X : ℝ) / (1 + Real.log (X : ℝ)) ≤ ‖separatedCoefficient n‖ := hMem.2
      rw [pow_one] at hm
      rw [show (X : ℝ) / (2 * (1 + Real.log (X : ℝ))) =
        2 * ((X : ℝ) / (4 * (1 + Real.log (X : ℝ)))) by
          field_simp [hLogPos.ne']
          ring]
      rw [show (X : ℝ) / (1 + Real.log (X : ℝ)) =
        4 * ((X : ℝ) / (4 * (1 + Real.log (X : ℝ)))) by field_simp [hLogPos.ne']] at hFull
      linarith only [hFull, hTri, hm, hHalf0]
    have hBMem : n ∈ b22SeparatedBilateralExceptionalTargets X := mem_filter.mpr ⟨hMem.1, hR⟩
    have hRest := hN k n ((le_max_left N _).trans hk) hBMem
    have hMix := hM n ((((le_max_left M P).trans (le_max_right N _)).trans hk).trans hnX) hMem'.2
    linarith only [hRest, hMix, hTri]

/-- The original B22 cell follows from its same-scale estimate and the
bilateral estimate on the explicit even dyadic sets. -/
theorem b22_recovery_of_bilateral_exceptional (hBalanced : B22Balanced)
    (hExceptional : B22SeparatedBilateralExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_bilateral_exceptional.mpr hExceptional)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22PrimeSupportExceptional

open Finset

namespace B22PrimeDenseNonzeroProof

noncomputable section

def b22PrimeSupportError (n : ℕ) : ℂ := b22PhysicalError n + b22CrossError n

/-- The sparse target restriction now uses genuine, uncrossed prime marks
on the original signed bilateral coefficient. -/
def B22PrimeSupportExceptional : Prop :=
  ∀ e : ℝ, 0 < e → ∃ X₀ : ℕ, ∀ k n : ℕ, X₀ ≤ 2 ^ k →
    n ∈ b22SeparatedBilateralExceptionalTargets (2 ^ k) →
      ‖b22BilateralNoCrossValue n‖ ≤ e * (n : ℝ)

theorem b22Bilateral_primeSupport_partition {n : ℕ} (hn : 1 ≤ n) :
    b22BilateralNoCrossValue n + b22PrimeSupportError n = b22SeparatedBilateralValue n := by
  calc
    _ = (b22BilateralNoCrossValue n + b22CrossError n) + b22PhysicalError n := by
      unfold b22PrimeSupportError
      abel
    _ = _ := by rw [b22Bilateral_noCross_partition hn, b22Bilateral_physical_partition]

theorem b22PrimeSupportError_saving : Saving b22PrimeSupportError :=
  Saving.add b22PhysicalError_saving b22CrossError_saving (fun _ _ => rfl)

theorem b22Separated_iff_primeSupport_exceptional :
    B22Separated ↔ B22PrimeSupportExceptional := by
  rw [b22Separated_iff_bilateral_exceptional]
  constructor
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22PrimeSupportError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hn1 : 1 ≤ n := (show 0 < (2 : ℕ) ^ k by positivity).trans_le hXn
    have hOriginal := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [eq_sub_of_add_eq (b22Bilateral_primeSupport_partition hn1)]
    exact (norm_sub_le _ _).trans (by linarith only [hOriginal, hError])
  · intro h e he
    obtain ⟨N, hN⟩ := h (e / 2) (half_pos he)
    obtain ⟨M, hM⟩ := b22PrimeSupportError_saving (e / 2) (half_pos he)
    refine ⟨max N M, fun k n hk hn => ?_⟩
    have hTarget := mem_filter.mp (mem_filter.mp hn).1
    have hXn := (mem_Icc.mp hTarget.1).1
    have hn1 : 1 ≤ n := (show 0 < (2 : ℕ) ^ k by positivity).trans_le hXn
    have hNew := hN k n ((le_max_left N M).trans hk) hn
    have hError := hM n (((le_max_right N M).trans hk).trans hXn) hTarget.2
    rw [← b22Bilateral_primeSupport_partition hn1]
    exact (norm_add_le _ _).trans (by linarith only [hNew, hError])

theorem b22_recovery_of_primeSupport_exceptional (hBalanced : B22Balanced)
    (hRest : B22PrimeSupportExceptional) : Frozen.B22 :=
  b22_recovery hBalanced (b22Separated_iff_primeSupport_exceptional.mpr hRest)

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonDivisorCoefficients

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private def divisorCutoffIndicator (Z : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun m => if Z < m then 1 else 0, by simp⟩

/-- Möbius inversion of the indicator that a common divisor exceeds a cutoff. -/
def b22CommonDivisorCoefficient (Z : ℕ) : ArithmeticFunction ℂ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * divisorCutoffIndicator Z

theorem b22CommonDivisorCoefficient_apply (Z D : ℕ) :
    b22CommonDivisorCoefficient Z D =
      ∑ e ∈ D.divisors, if Z < D / e then (ArithmeticFunction.moebius e : ℂ) else 0 := by
  unfold b22CommonDivisorCoefficient
  rw [ArithmeticFunction.mul_apply]
  calc
    _ = ∑ e ∈ D.divisors, (ArithmeticFunction.moebius e : ℂ) * divisorCutoffIndicator Z (D / e) :=
      Nat.sum_divisorsAntidiagonal fun e d => (ArithmeticFunction.moebius e : ℂ) * divisorCutoffIndicator Z d
    _ = _ := by
      refine sum_congr rfl fun e _ => ?_
      change (ArithmeticFunction.moebius e : ℂ) * (if Z < D / e then 1 else 0) = _
      split_ifs <;> simp

theorem b22CommonDivisorCoefficient_eq_zero {Z D : ℕ} (h : D ≤ Z) :
    b22CommonDivisorCoefficient Z D = 0 := by
  rw [b22CommonDivisorCoefficient_apply]
  exact sum_eq_zero fun e _ => ite_eq_right (not_lt_of_ge ((Nat.div_le_self D e).trans h))

theorem norm_b22CommonDivisorCoefficient_le (Z D : ℕ) :
    ‖b22CommonDivisorCoefficient Z D‖ ≤ (D.divisors.card : ℝ) := by
  rw [b22CommonDivisorCoefficient_apply]
  calc
    _ ≤ ∑ e ∈ D.divisors, ‖if Z < D / e then (ArithmeticFunction.moebius e : ℂ) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ D.divisors, (1 : ℝ) := by
      refine sum_le_sum fun e _ => ?_
      split_ifs
      · rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
      · simp
    _ = _ := by simp

theorem sum_b22CommonDivisorCoefficient (Z m : ℕ) :
    (∑ D ∈ m.divisors, b22CommonDivisorCoefficient Z D) = if Z < m then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply]
  have h : b22CommonDivisorCoefficient Z * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) =
      divisorCutoffIndicator Z := by
    unfold b22CommonDivisorCoefficient
    rw [mul_right_comm, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  rw [h]
  rfl

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CommonDivisorPartition

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Restrict physical positions on the exact original two-variable kernel. -/
def b22SeparatedWeightedPhysicalCut (n : ℕ) (u v : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) : ℂ :=
  ∑ a ∈ atoms n .second, ∑ b ∈ atoms n .second,
    if P a.physical b.physical ∧ ¬balancedShorts n a b then
      (a.weight (u a.short) : ℂ) * (b.weight (v b.short) : ℂ) *
        kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
    else 0

/-- The common-divisor condition is an exact signed sum of pairs whose
physical supports are both multiples of a fixed integer. -/
theorem b22SeparatedWeightedlargeCommonDivisor_eq (n Z : ℕ) (u v : ℕ → ℕ → ℝ) :
    (∑ D ∈ Icc 1 n, b22CommonDivisorCoefficient Z D *
      b22SeparatedWeighted n (b22RestrictPhysical (fun m => D ∣ m) u)
        (b22RestrictPhysical (fun m => D ∣ m) v)) =
      b22SeparatedWeightedPhysicalCut n u v (fun x y => Z < x.gcd y) := by
  unfold b22SeparatedWeighted b22SeparatedWeightedPhysicalCut
  simp only [mul_sum]
  rw [sum_comm (s := Icc 1 n) (t := atoms n .second)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := Icc 1 n) (t := atoms n .second)]
  refine sum_congr rfl fun b hb => ?_
  by_cases hShort : ¬balancedShorts n a b
  · let m := a.physical.gcd b.physical
    let K := kernel (wideArcs n)ᶜ ((a.physical : ℤ) + b.physical - n)
    let W := (a.weight (u a.short) : ℂ) * (b.weight (v b.short) : ℂ) * K
    have hA := mem_Icc.mp (b22Atom_physical_mem_Icc ha)
    have hm0 : 0 < m := Nat.gcd_pos_of_pos_left b.physical hA.1
    have hmn : m ≤ n := (Nat.le_of_dvd hA.1 (Nat.gcd_dvd_left a.physical b.physical)).trans hA.2
    have hSub : m.divisors ⊆ Icc 1 n := by
      intro d hd
      have hD := (Nat.mem_divisors.mp hd).1
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hD hm0, (Nat.le_of_dvd hm0 hD).trans hmn⟩
    calc
      _ = ∑ D ∈ Icc 1 n, if D ∣ m then b22CommonDivisorCoefficient Z D * W else 0 := by
        refine sum_congr rfl fun D _ => ?_
        by_cases hDA : D ∣ a.physical <;> by_cases hDB : D ∣ b.physical <;>
          simp [hShort, hDA, hDB, m, W, K, b22RestrictPhysical, Atom.weight,
            ← b22Atom_physical_eq_mul ha, ← b22Atom_physical_eq_mul hb, Nat.dvd_gcd_iff]
      _ = ∑ D ∈ m.divisors, b22CommonDivisorCoefficient Z D * W := by
        symm
        calc
          _ = ∑ D ∈ m.divisors, if D ∣ m then b22CommonDivisorCoefficient Z D * W else 0 :=
            sum_congr rfl fun D hD => (ite_eq_left (Nat.mem_divisors.mp hD).1).symm
          _ = _ := sum_subset hSub fun D _ hD => ite_eq_right fun hd =>
            hD (Nat.mem_divisors.mpr ⟨hd, hm0.ne'⟩)
      _ = _ := by
        rw [← sum_mul, sum_b22CommonDivisorCoefficient]
        by_cases h : Z < m <;> simp [h, hShort, m, W, K]
  · simp [hShort]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CompositeLiftCover

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A lift meeting an original arc has a reduced projected centre in the row
of its exact numerator gcd. The row retains the original denominator cap. -/
theorem compositeArcLift_of_mem_cover {D Q j : ℕ} {w u : ℝ}
    (hD : 0 < D) (hw : 0 ≤ w) (hSmall : (D : ℝ) * w < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hHit : (u + (j : ℝ)) / D ∈ rationalArcCover Q w) :
    ∃ g ∈ D.divisors, ∃ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
      D.gcd (c.2 + j * c.1) = g := by
  obtain ⟨q, a, ⟨hq, hqQ, _, hCop⟩, hx⟩ := hHit
  let h := D.gcd q
  let g := D / h
  let v := q / h
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hD
  have hhD : h ∣ D := Nat.gcd_dvd_left D q
  have hhq : h ∣ q := Nat.gcd_dvd_right D q
  have hgEq : g * h = D := Nat.div_mul_cancel hhD
  have hvEq : v * h = q := Nat.div_mul_cancel hhq
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, zero_mul] at hgEq
    exact hD.ne' hgEq.symm)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, zero_mul] at hvEq
    exact (Nat.ne_of_gt hq) hvEq.symm)
  have hDg : D / g = h := by rw [← hgEq, Nat.mul_div_cancel_left _ hg]
  have hvQ : v ≤ Q / (D / g) := by
    rw [hDg]
    exact (Nat.le_div_iff_mul_le hh).2 (hvEq.trans_le hqQ)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hGE : (g : ℝ) * h = D := by exact_mod_cast hgEq
  have hVE : (v : ℝ) * h = q := by exact_mod_cast hvEq
  have hRat : (g : ℝ) * (q : ℝ) / (D : ℝ) = v := (div_eq_iff hDR.ne').2 (by
    rw [← hVE, ← hGE]
    ring)
  have hScaled : |(v : ℝ) * (u + (j : ℝ)) - (g * a : ℕ)| ≤ (g : ℝ) * w := by
    have hEq : (v : ℝ) * (u + (j : ℝ)) - (g * a : ℕ) =
        (g : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / D) - a) := by
      push_cast
      rw [← hRat]
      ring
    rw [hEq, abs_mul, abs_of_pos hgR]
    exact mul_le_mul_of_nonneg_left ((mem_rationalArcWindow_scaled_iff hq).1 hx) hgR.le
  have hWidth : (g : ℝ) * w < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self D h) hw).trans_lt hSmall
  obtain ⟨b, hb, hSum, hBand⟩ := arcLift_translate_numerator hu0 hu1 hWidth hScaled
  have hCgh : g.Coprime v := Nat.coprime_div_gcd_div_gcd hh
  have hCapA : a.Coprime v := hCop.coprime_dvd_right (show v ∣ q from ⟨h, hvEq.symm⟩)
  have hC : Nat.Coprime b v :=
    (Nat.coprime_add_mul_right_left b v j).1 (by rw [hSum]; exact hCgh.mul_left hCapA)
  have hGcd : D.gcd (b + j * v) = g := by
    rw [hSum, ← hgEq, Nat.gcd_mul_left, (hCop.coprime_dvd_right hhq).symm.gcd_eq_one, mul_one]
  exact ⟨g, Nat.mem_divisors.mpr ⟨⟨h, hgEq.symm⟩, hD.ne'⟩, (v, b),
    mem_filter.mpr ⟨mem_reducedArcCenters.mpr ⟨hv, hvQ, hb, hC⟩, hBand⟩, hGcd⟩

/-- Recover the original reduced arc index from a projected centre and
the exact gcd of its lifted numerator. -/
theorem compositeArcLift_original_index {D Q j g v b : ℕ} {w u : ℝ}
    (hD : 0 < D) (hj : j < D) (hc : (v, b) ∈ nearbyArcCenters g (Q / (D / g)) w u)
    (hG : D.gcd (b + j * v) = g) :
    ∃ q a, normalizedArcIndex Q q a ∧ (u + (j : ℝ)) / D ∈ rationalArcWindow q a w ∧
      (a : ℝ) / q = ((b : ℝ) + (j : ℝ) * v) / ((D : ℝ) * v) := by
  obtain ⟨hc, hBand⟩ := mem_filter.mp hc
  obtain ⟨hv, hvQ, hb, hCop⟩ := mem_reducedArcCenters.mp hc
  let k := D / g
  let C := b + j * v
  let a := C / g
  let q := k * v
  have hg : 0 < g := hG ▸ Nat.gcd_pos_of_pos_left C hD
  have hgD : g ∣ D := hG ▸ Nat.gcd_dvd_left D C
  have hgC : g ∣ C := hG ▸ Nat.gcd_dvd_right D C
  have hkEq : k * g = D := Nat.div_mul_cancel hgD
  have haEq : a * g = C := Nat.div_mul_cancel hgC
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, zero_mul] at hkEq
    exact hD.ne' hkEq.symm)
  have hq : 0 < q := Nat.mul_pos hk hv
  have hqQ : q ≤ Q := by
    rw [show q = v * k by exact mul_comm _ _]
    exact (Nat.le_div_iff_mul_le hk).1 hvQ
  have hCv : Nat.Coprime C v := (Nat.coprime_add_mul_right_left b v j).2 hCop
  have hAk : a.Coprime k := by
    have h := (Nat.coprime_div_gcd_div_gcd (m := D) (n := C) (show 0 < D.gcd C by rw [hG]; exact hg)).symm
    change (C / g).Coprime (D / g)
    rw [← hG]
    exact h
  have hAv := hCv.coprime_dvd_left (show a ∣ C from ⟨g, haEq.symm⟩)
  have haq : a.Coprime q := Nat.coprime_mul_iff_right.2 ⟨hAk, hAv⟩
  have hCcap : C ≤ D * v := calc
    _ ≤ v + j * v := Nat.add_le_add_right hb _
    _ = (j + 1) * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
  have haQ : a ≤ q := by
    refine Nat.le_of_mul_le_mul_right ?_ hg
    rw [haEq]
    change C ≤ (k * v) * g
    rw [mul_right_comm k v g, hkEq]
    exact hCcap
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hKR : (k : ℝ) * g = D := by exact_mod_cast hkEq
  have hQR : (q : ℝ) = (k : ℝ) * v := by exact_mod_cast (show q = k * v from rfl)
  have hAR : (a : ℝ) * g = (b : ℝ) + (j : ℝ) * v := by
    exact_mod_cast (show a * g = b + j * v from haEq)
  have hRat : (q : ℝ) / (D : ℝ) = (v : ℝ) / g :=
    (div_eq_div_iff hDR.ne' hgR.ne').2 (by rw [hQR, ← hKR]; ring)
  refine ⟨q, a, ⟨hq, hqQ, haQ, haq⟩, ?_, ?_⟩
  · apply (mem_rationalArcWindow_scaled_iff hq).2
    have hEq : (q : ℝ) * ((u + (j : ℝ)) / D) - a = ((v : ℝ) * u - b) / g := by
      rw [show (q : ℝ) * ((u + (j : ℝ)) / D) = ((q : ℝ) / D) * (u + (j : ℝ)) by ring, hRat]
      field_simp [hgR.ne']
      linear_combination -hAR
    rw [hEq, abs_div, abs_of_pos hgR]
    exact (div_le_iff₀ hgR).2 (by simpa only [mul_comm] using hBand)
  · apply (div_eq_div_iff hqR.ne' (mul_pos hDR hvR).ne').2
    rw [← hKR, hQR, ← hAR]
    ring

private theorem compositeArcLift_centres_eq {D Q g h j : ℕ} {w u : ℝ} {c c' : ℕ × ℕ}
    (hD : 0 < D) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1) (hj : j < D)
    (hc : c ∈ nearbyArcCenters g (Q / (D / g)) w u)
    (hc' : c' ∈ nearbyArcCenters h (Q / (D / h)) w u)
    (hg : D.gcd (c.2 + j * c.1) = g) (hh : D.gcd (c'.2 + j * c'.1) = h) :
    c = c' ∧ g = h := by
  obtain ⟨q, a, hqa, hWin, hFrac⟩ := compositeArcLift_original_index hD hj hc hg
  obtain ⟨q', a', hqa', hWin', hFrac'⟩ := compositeArcLift_original_index hD hj hc' hh
  have hOrig : (q, a) = (q', a') := by
    by_contra hNe
    exact Set.disjoint_left.mp
      (rationalArcWindow_disjoint hw hDisjoint hqa.1 hqa'.1 hqa.2.1 hqa'.2.1
        hqa.2.2.2 hqa'.2.2.2 hNe) hWin hWin'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOrig
  have hc0 := mem_reducedArcCenters.mp (mem_filter.mp hc).1
  have hc0' := mem_reducedArcCenters.mp (mem_filter.mp hc').1
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hShift {v b : ℕ} (hv : 0 < v) :
      (D : ℝ) * (((b : ℝ) + (j : ℝ) * v) / ((D : ℝ) * v)) - j = (b : ℝ) / v := by
    have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp [hDR, hvR]
    ring
  have hFractions := congrArg (fun z : ℝ => (D : ℝ) * z - j) (hFrac.symm.trans hFrac')
  change (D : ℝ) * (((c.2 : ℝ) + (j : ℝ) * c.1) / ((D : ℝ) * c.1)) - j =
    (D : ℝ) * (((c'.2 : ℝ) + (j : ℝ) * c'.1) / ((D : ℝ) * c'.1)) - j at hFractions
  rw [hShift hc0.1, hShift hc0'.1] at hFractions
  have hC : c = c' := by
    by_contra hNe
    have hSep := reducedFraction_one_le_scaled_distance hc0.1 hc0'.1 hc0.2.2.2 hc0'.2.2.2
      (show (c.1, c.2) ≠ (c'.1, c'.2) from hNe)
    rw [hFractions, sub_self, abs_zero, mul_zero] at hSep
    norm_num at hSep
  exact ⟨hC, hg.symm.trans (hC ▸ hh)⟩

/-- An individual lift is counted in exactly the row determined by its
reduced projected centre and numerator gcd. -/
theorem compositeArcCover_weighted_lift_eq {D Q j : ℕ} {w u : ℝ} (z : ℂ)
    (hD : 0 < D) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hSmall : (D : ℝ) * w < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hj : j < D) :
    (if (u + (j : ℝ)) / D ∈ rationalArcCover Q w then z else 0) =
      ∑ g ∈ D.divisors, ∑ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
        if D.gcd (c.2 + j * c.1) = g then z else 0 := by
  by_cases hHit : (u + (j : ℝ)) / D ∈ rationalArcCover Q w
  · obtain ⟨g, hg, c, hc, hG⟩ := compositeArcLift_of_mem_cover hD hw hSmall hu0 hu1 hHit
    rw [ite_eq_left hHit, sum_eq_single_of_mem g hg, sum_eq_single_of_mem c hc, ite_eq_left hG]
    · intro c' hc' hNe
      exact ite_eq_right (fun hG' => hNe (compositeArcLift_centres_eq hD hw hDisjoint hj hc' hc hG' hG).1)
    · intro g' _ hNe
      exact sum_eq_zero fun c' hc' =>
        ite_eq_right (fun hG' => hNe (compositeArcLift_centres_eq hD hw hDisjoint hj hc' hc hG' hG).2)
  · rw [ite_eq_right hHit]
    symm
    refine sum_eq_zero fun g _ => sum_eq_zero fun c hc => ite_eq_right fun hG => ?_
    obtain ⟨q, a, hqa, hWin, _⟩ := compositeArcLift_original_index hD hj hc hG
    exact hHit ⟨q, a, hqa, hWin⟩

theorem signedLiftMask_eq_composite_rows {D Q n : ℕ} {w u : ℝ}
    (hD : 0 < D) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hSmall : (D : ℝ) * w < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    signedLiftMask (rationalArcCover Q w) n D u =
      ∑ g ∈ D.divisors, ∑ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
        ∑ j ∈ range D, if D.gcd (c.2 + j * c.1) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0 := by
  unfold signedLiftMask
  calc
    _ = ∑ j ∈ range D, ∑ g ∈ D.divisors, ∑ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
        if D.gcd (c.2 + j * c.1) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0 :=
      sum_congr rfl fun j hj => compositeArcCover_weighted_lift_eq _ hD hw hDisjoint hSmall hu0 hu1 (mem_range.mp hj)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => sum_comm

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22LiftProgressions

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- Arrange an interval of complete residue classes by residue and quotient. -/
theorem sum_lift_residue_quotients {M k : ℕ} {A : Type*} [AddCommMonoid A]
    (hk : 0 < k) (hDiv : k ∣ M) (f : ℕ → A) :
    (∑ j ∈ range M, f j) = ∑ a ∈ range k, ∑ t ∈ range (M / k), f (a + k * t) := by
  have hResidue (j : ℕ) (_ : j ∈ range M) : j % k ∈ range k := mem_range.mpr (Nat.mod_lt j hk)
  calc
    _ = ∑ a ∈ range k, ∑ j ∈ (range M).filter (fun j => j % k = a), f j :=
      (sum_fiberwise_of_maps_to hResidue f).symm
    _ = _ := by
      refine sum_congr rfl fun a ha => ?_
      have hA := mem_range.mp ha
      let shift (t : ℕ) := a + k * t
      have hFiber : (range M).filter (fun j => j % k = a) =
          (range (M / k)).image shift := by
        ext j
        constructor
        · intro hj
          obtain ⟨hjM, hjA⟩ := mem_filter.mp hj
          refine mem_image.mpr ⟨j / k, mem_range.mpr ?_, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul hk).2 (by simpa only [Nat.div_mul_cancel hDiv] using mem_range.mp hjM)
          · dsimp only [shift]
            rw [← hjA]
            exact Nat.mod_add_div j k
        · intro hj
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
          have ht' := Nat.succ_le_of_lt (mem_range.mp ht)
          refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
          · calc
              shift t < k + k * t := Nat.add_lt_add_right hA _
              _ = k * (t + 1) := by ring
              _ ≤ M := (Nat.mul_le_mul_left k ht').trans_eq (Nat.mul_div_cancel' hDiv)
          · simp [shift, Nat.add_mod, Nat.mod_eq_of_lt hA]
      rw [hFiber, sum_image]
      intro x _ y _ heq
      exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel heq)

theorem lift_progression_residue_unique {k b v a a' : ℕ} (hC : b.Coprime v) (ha : a < k) (ha' : a' < k)
    (hD : k ∣ b + a * v) (hD' : k ∣ b + a' * v) : a = a' := by
  have hCv : k.Coprime v := by
    have hCommon := (Nat.gcd_dvd_left k v).trans hD
    have hb : k.gcd v ∣ b := (Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right k v) a)).mpr hCommon
    have hg := Nat.dvd_gcd hb (Nat.gcd_dvd_right k v)
    rw [hC.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  have hOrder {a a' : ℕ} (h : a ≤ a') (hA : a' < k)
      (hD : k ∣ b + a * v) (hD' : k ∣ b + a' * v) : a = a' := by
    have hEq : b + a' * v = (b + a * v) + (a' - a) * v := by
      rw [Nat.sub_mul, add_assoc, Nat.add_sub_cancel' (Nat.mul_le_mul_right _ h)]
    have hDel : k ∣ (a' - a) * v := (Nat.dvd_add_iff_right hD).mpr (hEq ▸ hD')
    have hGap : k ∣ a' - a := hCv.dvd_of_dvd_mul_right hDel
    have hz : a' - a = 0 := Nat.eq_zero_of_dvd_of_lt hGap (by omega)
    omega
  rcases le_total a a' with h | h
  · exact hOrder h ha' hD hD'
  · exact (hOrder h ha hD' hD).symm

/-- The target phase on a divisibility class factors into a sum over its
small residue and a geometric sum over the full progression. -/
theorem lift_progression_phase_factorization {D k n b v : ℕ} (hD : 0 < D) (hk : 0 < k) (hDiv : k ∣ D) :
    (∑ j ∈ range D, if k ∣ b + j * v then phase (-(n : ℝ) * (j : ℝ) / D) else 0) =
      (∑ a ∈ (range k).filter (fun a => k ∣ b + a * v), phase (-(n : ℝ) * (a : ℝ) / D)) *
        ∑ t ∈ range (D / k), phase (-(n : ℝ) * (t : ℝ) / (D / k : ℕ)) := by
  let L := D / k
  have hMul : k * L = D := Nat.mul_div_cancel' hDiv
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hMul; exact hD.ne' hMul.symm)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hKRL : (k : ℝ) * (L : ℝ) = D := by exact_mod_cast hMul
  have hFrac : (k : ℝ) / (D : ℝ) = 1 / L :=
    (div_eq_div_iff hDR.ne' hLR.ne').2 (by simpa using hKRL)
  have hCond (a t : ℕ) : k ∣ b + (a + k * t) * v ↔ k ∣ b + a * v := by
    rw [Nat.add_mul, ← add_assoc]
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right k t) v)).symm
  have hPhase (a t : ℕ) : phase (-(n : ℝ) * ((a + k * t : ℕ) : ℝ) / D) =
      phase (-(n : ℝ) * (a : ℝ) / D) * phase (-(n : ℝ) * (t : ℝ) / (L : ℝ)) := by
    rw [phase_add]
    congr 1
    push_cast
    calc
      _ = -(n : ℝ) * a / D + (-(n : ℝ) * t) * ((k : ℝ) / D) := by ring
      _ = _ := by rw [hFrac]; ring
  rw [sum_lift_residue_quotients hk hDiv, sum_filter, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : k ∣ b + a * v
  · rw [ite_eq_left ((hCond a t).2 h), ite_eq_left h]
    exact hPhase a t
  · simp only [ite_eq_right (fun ht => h ((hCond a t).1 ht)), ite_eq_right h, zero_mul]

/-- After summing a complete progression, there is no contribution when
its quotient length does not divide the target. -/
theorem norm_lift_progression_phase_le {D k n b v : ℕ} (hD : 0 < D) (hk : 0 < k)
    (hDiv : k ∣ D) (hC : b.Coprime v) :
    ‖∑ j ∈ range D, if k ∣ b + j * v then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ ≤
      if D / k ∣ n then ((D / k : ℕ) : ℝ) else 0 := by
  rw [lift_progression_phase_factorization hD hk hDiv]
  let L := D / k
  have hMul : k * L = D := Nat.mul_div_cancel' hDiv
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hMul; exact hD.ne' hMul.symm)
  by_cases hN : L ∣ n
  · let S := (range k).filter (fun a => k ∣ b + a * v)
    have hCard : S.card ≤ 1 := card_le_one.mpr (fun a ha a' ha' =>
      lift_progression_residue_unique hC (mem_range.mp (mem_filter.mp ha).1)
        (mem_range.mp (mem_filter.mp ha').1) (mem_filter.mp ha).2 (mem_filter.mp ha').2)
    have hResidue : ‖∑ a ∈ S, phase (-(n : ℝ) * (a : ℝ) / D)‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_circle_phase, sum_const, nsmul_eq_mul, mul_one] using
        (show (S.card : ℝ) ≤ 1 by exact_mod_cast hCard)
    have hGeom : ‖∑ t ∈ range L, phase (-(n : ℝ) * (t : ℝ) / (L : ℝ))‖ ≤ L := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_circle_phase]
    rw [ite_eq_left hN, norm_mul]
    exact (mul_le_mul hResidue hGeom (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [ite_eq_right hN, sum_phase_lift_eq_zero hL hN, mul_zero, norm_zero]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CompositeLiftMobius

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem sum_moebius_complex (m : ℕ) :
    (∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ)) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) m = (1 : ArithmeticFunction ℂ) m at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- Invert the exact gcd condition along the divisors of the quotient. -/
theorem gcd_row_indicator_eq_moebius_sum {D g C : ℕ} (hD : 0 < D) (hg : 0 < g) (hgD : g ∣ D) (z : ℂ) :
    (if D.gcd C = g then z else 0) =
      ∑ e ∈ (D / g).divisors, if g * e ∣ C then (ArithmeticFunction.moebius e : ℂ) * z else 0 := by
  let A := D.gcd C
  let L := D / g
  have hLD : g * L = D := Nat.mul_div_cancel' hgD
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hLD; exact hD.ne' hLD.symm)
  have hA : 0 < A := Nat.gcd_pos_of_pos_left C hD
  have heD (e : ℕ) (he : e ∈ L.divisors) : g * e ∣ D := by
    rw [← hLD]
    exact Nat.mul_dvd_mul_left g (Nat.mem_divisors.mp he).1
  change (if A = g then z else 0) = _
  by_cases hG : g ∣ A
  · let t := A / g
    have htA : g * t = A := Nat.mul_div_cancel' hG
    have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at htA; exact hA.ne' htA.symm)
    have htL : t ∣ L := by
      obtain ⟨f, hf⟩ := Nat.gcd_dvd_left D C
      refine ⟨f, Nat.eq_of_mul_eq_mul_left hg ?_⟩
      rw [hLD, ← mul_assoc, htA]
      exact hf
    have hOne : A = g ↔ t = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hg (by rw [htA, h, mul_one])
      · intro h
        exact htA.symm.trans (by rw [h, mul_one])
    have hEq (e : ℕ) (he : e ∈ L.divisors) : g * e ∣ C ↔ e ∣ t := by
      constructor
      · intro hd
        obtain ⟨f, hf⟩ := Nat.dvd_gcd (heD e he) hd
        exact ⟨f, Nat.eq_of_mul_eq_mul_left hg (by rw [htA, ← mul_assoc]; exact hf)⟩
      · intro hd
        have hh : g * e ∣ A := htA ▸ Nat.mul_dvd_mul_left g hd
        exact hh.trans (Nat.gcd_dvd_right D C)
    have hFilter : L.divisors.filter (fun e => g * e ∣ C) = t.divisors := by
      ext e
      constructor
      · intro he
        obtain ⟨heL, heC⟩ := mem_filter.mp he
        exact Nat.mem_divisors.mpr ⟨(hEq e heL).1 heC, ht.ne'⟩
      · intro he
        have heT := (Nat.mem_divisors.mp he).1
        have heL := Nat.mem_divisors.mpr ⟨heT.trans htL, hL.ne'⟩
        exact mem_filter.mpr ⟨heL, (hEq e heL).2 heT⟩
    calc
      _ = (∑ e ∈ t.divisors, (ArithmeticFunction.moebius e : ℂ)) * z := by
        rw [sum_moebius_complex]
        by_cases ht1 : t = 1 <;> simp [hOne, ht1]
      _ = ∑ e ∈ t.divisors, (ArithmeticFunction.moebius e : ℂ) * z := sum_mul _ _ _
      _ = _ := by rw [← sum_filter]; exact sum_congr hFilter.symm (fun _ _ => rfl)
  · have hNe : A ≠ g := fun h => hG (h.symm ▸ dvd_refl g)
    rw [ite_eq_right hNe]
    symm
    refine sum_eq_zero fun e he => ite_eq_right fun h => hG ?_
    exact (dvd_mul_right g e).trans (Nat.dvd_gcd (heD e he) h)

private theorem gcd_row_phase_sum_eq {D g n b v : ℕ} (hD : 0 < D) (hg : 0 < g) (hgD : g ∣ D) :
    (∑ j ∈ range D, if D.gcd (b + j * v) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0) =
      ∑ e ∈ (D / g).divisors, (ArithmeticFunction.moebius e : ℂ) *
        ∑ j ∈ range D, if g * e ∣ b + j * v then phase (-(n : ℝ) * (j : ℝ) / D) else 0 := by
  simp_rw [gcd_row_indicator_eq_moebius_sum hD hg hgD]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Only progressions with quotient length dividing the target survive in
a row indexed by an exact gcd. -/
theorem norm_gcd_row_phase_sum_le {D g n b v : ℕ}
    (hD : 0 < D) (hg : 0 < g) (hgD : g ∣ D) (hC : b.Coprime v) :
    ‖∑ j ∈ range D, if D.gcd (b + j * v) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ ≤
      ∑ e ∈ (D / g).divisors, if D / (g * e) ∣ n then ((D / (g * e) : ℕ) : ℝ) else 0 := by
  rw [gcd_row_phase_sum_eq hD hg hgD]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he => ?_)
  have heD := (Nat.mem_divisors.mp he).1
  have hePos : 0 < e := Nat.pos_of_dvd_of_pos heD (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2)
  have hgeD : g * e ∣ D := by
    conv_rhs => rw [← Nat.mul_div_cancel' hgD]
    exact Nat.mul_dvd_mul_left g heD
  rw [norm_mul]
  have hM : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e))
  calc
    _ ≤ 1 * ‖∑ j ∈ range D, if g * e ∣ b + j * v then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ :=
      mul_le_mul_of_nonneg_right hM (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using norm_lift_progression_phase_le (n := n) hD (Nat.mul_pos hg hePos) hgeD hC

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CompositeLiftSmall

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- The complete progressions give a signed mask bound for any positive
dilation with small scaled width. -/
theorem signedLiftMask_norm_le_composite_small {D Q n : ℕ} {w u : ℝ}
    (hD : 0 < D) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hSmall : (D : ℝ) * w < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖signedLiftMask (rationalArcCover Q w) n D u‖ ≤ (D.divisors.card : ℝ) ^ 2 *
      (16 * (D : ℝ) * w * Q + 2 * (1 + (Nat.log 2 Q : ℝ)) * (D.gcd n : ℝ)) := by
  let L := 1 + (Nat.log 2 Q : ℝ)
  let B := 16 * (D : ℝ) * w * Q + 2 * L * (D.gcd n : ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hRows (g : ℕ) (hg : g ∈ D.divisors) :
      ‖∑ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
        ∑ j ∈ range D, if D.gcd (c.2 + j * c.1) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ ≤
        (D.divisors.card : ℝ) * B := by
    let V := Q / (D / g)
    let S := nearbyArcCenters g V w u
    let E (e : ℕ) : ℝ := if D / (g * e) ∣ n then ((D / (g * e) : ℕ) : ℝ) else 0
    have hgD := (Nat.mem_divisors.mp hg).1
    have hg0 := Nat.pos_of_dvd_of_pos hgD hD
    have hCard : (S.card : ℝ) ≤ 16 * (g : ℝ) * w * Q + 2 * L := by
      by_cases hV : V = 0
      · have hS : S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro c hc
          have hV1 := mem_reducedArcCenters.mp (mem_filter.mp hc).1
          have hLe : c.1 ≤ V := hV1.2.1
          have hPos := hV1.1
          omega
        rw [hS, card_empty, Nat.cast_zero]
        positivity
      · have hVQ : V ≤ Q := Nat.div_le_self _ _
        have hVQR : (V : ℝ) ≤ Q := by exact_mod_cast hVQ
        have hLog : (Nat.log 2 V : ℝ) ≤ Nat.log 2 Q := by exact_mod_cast Nat.log_monotone hVQ
        refine (nearbyArcCenters_card_le g V hw (Nat.pos_of_ne_zero hV)).trans ?_
        dsimp only [L]
        have hwg : 0 ≤ (16 : ℝ) * g * w := by positivity
        have hWidth := mul_le_mul_of_nonneg_left hVQR hwg
        linarith only [hWidth, hLog]
    have hBudget (e : ℕ) (he : e ∈ (D / g).divisors) : (S.card : ℝ) * E e ≤ B := by
      let k := D / (g * e)
      have hE : E e = if k ∣ n then (k : ℝ) else 0 := rfl
      rw [hE]
      by_cases hkn : k ∣ n
      · rw [ite_eq_left hkn]
        have hePos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2)
        have hgeD : g * e ∣ D := by
          conv_rhs => rw [← Nat.mul_div_cancel' hgD]
          exact Nat.mul_dvd_mul_left g (Nat.mem_divisors.mp he).1
        have hkEq : k * (g * e) = D := Nat.div_mul_cancel hgeD
        have hkD : k ∣ D := ⟨g * e, hkEq.symm⟩
        have hgK : g * k ≤ D := calc
          _ ≤ (g * e) * k := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right g hePos)
          _ = _ := (mul_comm _ _).trans hkEq
        have hkG : k ≤ D.gcd n := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hD) (Nat.dvd_gcd hkD hkn)
        have hgKR : (g : ℝ) * k ≤ D := by exact_mod_cast hgK
        have hkGR : (k : ℝ) ≤ D.gcd n := by exact_mod_cast hkG
        calc
          _ ≤ (16 * (g : ℝ) * w * Q + 2 * L) * k :=
            mul_le_mul_of_nonneg_right hCard (Nat.cast_nonneg _)
          _ = (16 * w * Q) * ((g : ℝ) * k) + 2 * L * k := by ring
          _ ≤ (16 * w * Q) * D + 2 * L * (D.gcd n : ℝ) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hgKR (by positivity))
              (mul_le_mul_of_nonneg_left hkGR (by positivity))
          _ = B := by unfold B; ring
      · rw [ite_eq_right hkn, mul_zero]
        exact hB
    have hCD : ((D / g).divisors.card : ℝ) ≤ D.divisors.card := by
      have hDiv : D / g ∣ D := ⟨g, (Nat.div_mul_cancel hgD).symm⟩
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hD.ne' hDiv)
    calc
      _ ≤ ∑ c ∈ S, ‖∑ j ∈ range D, if D.gcd (c.2 + j * c.1) = g
            then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ S, ∑ e ∈ (D / g).divisors, E e := by
        refine sum_le_sum fun c hc => ?_
        exact norm_gcd_row_phase_sum_le hD hg0 hgD (mem_reducedArcCenters.mp (mem_filter.mp hc).1).2.2.2
      _ = ∑ e ∈ (D / g).divisors, (S.card : ℝ) * E e := by
        rw [sum_comm]
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ _ ∈ (D / g).divisors, B := sum_le_sum hBudget
      _ = ((D / g).divisors.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCD hB
  rw [signedLiftMask_eq_composite_rows hD hw hDisjoint hSmall hu0 hu1]
  calc
    _ ≤ ∑ g ∈ D.divisors, ‖∑ c ∈ nearbyArcCenters g (Q / (D / g)) w u,
        ∑ j ∈ range D, if D.gcd (c.2 + j * c.1) = g then phase (-(n : ℝ) * (j : ℝ) / D) else 0‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ D.divisors, (D.divisors.card : ℝ) * B := sum_le_sum hRows
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold B; ring

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CompositeLiftLarge

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

private theorem arcDenominatorHits_le_of_divide_gcd {D q : ℕ} {w u : ℝ} (hD : 0 < D) (hw : 0 ≤ w) :
    ((arcDenominatorHits D q w u).card : ℝ) ≤ 2 * (D : ℝ) * w + 2 * (D.gcd q : ℝ) := by
  let g := D.gcd q
  let K := D / g
  let v := q / g
  let S := arcDenominatorHits D q w u
  let T := arcDenominatorHits K v w u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hD
  have hgD : g ∣ D := Nat.gcd_dvd_left D q
  have hK : K * g = D := Nat.div_mul_cancel hgD
  have hv : v * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right D q)
  have hK0 : 0 < K := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hK; exact hD.ne' hK.symm)
  have hKR : (K : ℝ) * (g : ℝ) = D := by exact_mod_cast hK
  have hvR : (v : ℝ) * g = q := by exact_mod_cast hv
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hDiv : K ∣ D := ⟨g, hK.symm⟩
  have hDL : D / K = g := by rw [← hK, Nat.mul_div_cancel_left _ hK0]
  have hResidue (a t : ℕ) (ha : a < K) (hS : a + K * t ∈ S) : a ∈ T := by
    obtain ⟨_, z, hz⟩ := mem_filter.mp hS
    refine mem_filter.mpr ⟨mem_range.mpr ha, ⟨z - (v : ℤ) * (t : ℤ), ?_⟩⟩
    have hEq : (q : ℝ) * u + (((q : ℤ) * (a + K * t : ℕ) - (D : ℤ) * z : ℤ) : ℝ) =
        (g : ℝ) * ((v : ℝ) * u + (((v : ℤ) * a - (K : ℤ) * (z - (v : ℤ) * t) : ℤ) : ℝ)) := by
      push_cast
      rw [← hvR, ← hKR]
      ring
    rw [hEq, abs_mul, abs_of_pos hgR, ← hKR] at hz
    exact (le_of_mul_le_mul_left (by simpa only [mul_assoc, mul_comm (K : ℝ) (g : ℝ)] using hz) hgR)
  have hIndicator {M : ℕ} (U : Finset ℕ) (hU : U ⊆ range M) :
      (U.card : ℝ) = ∑ j ∈ range M, if j ∈ U then 1 else (0 : ℝ) := by
    have hFilter : (range M).filter (fun j => j ∈ U) = U := by
      ext j
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hU h, h⟩⟩
    rw [← sum_filter, hFilter]
    simp
  have hSum : (S.card : ℝ) ≤ (g : ℝ) * T.card := by
    calc
      _ = ∑ j ∈ range D, if j ∈ S then 1 else (0 : ℝ) :=
        hIndicator S (filter_subset _ _)
      _ = ∑ a ∈ range K, ∑ t ∈ range (D / K), if a + K * t ∈ S then 1 else (0 : ℝ) :=
        sum_lift_residue_quotients hK0 hDiv _
      _ ≤ ∑ a ∈ range K, ∑ _ ∈ range (D / K), if a ∈ T then 1 else (0 : ℝ) := by
        refine sum_le_sum fun a ha => sum_le_sum fun t _ => ?_
        by_cases h : a + K * t ∈ S
        · simp [h, hResidue a t (mem_range.mp ha) h]
        · rw [ite_eq_right h]
          split_ifs <;> norm_num
      _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul, hDL, ← mul_sum]
        rw [← hIndicator T (filter_subset _ _)]
  have hCop : K.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  calc
    _ ≤ (g : ℝ) * T.card := hSum
    _ ≤ (g : ℝ) * (2 * (K : ℝ) * w + 2) :=
      mul_le_mul_of_nonneg_left (arcDenominatorHits_card_le_coprime hw hCop.symm) hgR.le
    _ = _ := by rw [← hKR]; ring

private theorem sum_denominator_gcd_le (Q : ℕ) {D : ℕ} (hD : 0 < D) :
    (∑ q ∈ Icc 1 Q, (D.gcd q : ℝ)) ≤ (D.divisors.card : ℝ) * (Q : ℝ) := by
  have hPoint (q : ℕ) : (D.gcd q : ℝ) ≤ ∑ g ∈ D.divisors, if g ∣ q then (g : ℝ) else 0 := by
    have hMem := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left D q, hD.ne'⟩
    have hPos (g : ℕ) : 0 ≤ (if g ∣ q then (g : ℝ) else 0) := by split_ifs <;> positivity
    simpa only [ite_eq_left (Nat.gcd_dvd_right D q)] using
      (single_le_sum (f := fun g => if g ∣ q then (g : ℝ) else 0) (fun g _ => hPos g) hMem)
  have hCount (g : ℕ) (hg : g ∈ D.divisors) :
      (∑ q ∈ Icc 1 Q, if g ∣ q then (g : ℝ) else 0) ≤ Q := by
    have hg0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 hD
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hM : (((Icc 1 Q).filter fun q => g ∣ q).card : ℝ) ≤ (↑(Q / g : ℕ) : ℝ) := by
      exact_mod_cast card_multiples_in_Icc_le g Q hg0
    exact (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg g)).trans
      (by exact_mod_cast Nat.div_mul_le_self Q g)
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ g ∈ D.divisors, if g ∣ q then (g : ℝ) else 0 := sum_le_sum fun q _ => hPoint q
    _ = ∑ g ∈ D.divisors, ∑ q ∈ Icc 1 Q, if g ∣ q then (g : ℝ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ D.divisors, (Q : ℝ) := sum_le_sum hCount
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- For a large scaled width, the unsigned hit count suffices for the
composite lift. This uses all possible original denominators. -/
theorem signedLiftMask_norm_le_composite_large {D Q n : ℕ} {w u : ℝ}
    (hD : 0 < D) (hw : 0 ≤ w) (hLarge : 1 ≤ (D : ℝ) * w) :
    ‖signedLiftMask (rationalArcCover Q w) n D u‖ ≤
      (2 + 2 * (D.divisors.card : ℝ)) * ((D : ℝ) * w * Q) := by
  let J := (range D).filter fun j : ℕ => (u + (j : ℝ)) / D ∈ rationalArcCover Q w
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hSub : J ⊆ (Icc 1 Q).biUnion (fun q => arcDenominatorHits D q w u) := by
    intro j hj
    obtain ⟨hjR, q, a, hqa, hArc⟩ := mem_filter.mp hj
    refine mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hqa.1, hqa.2.1⟩, mem_filter.mpr ⟨hjR, ⟨(a : ℤ), ?_⟩⟩⟩
    have hEq : (q : ℝ) * u + (((q : ℤ) * j - (D : ℤ) * (a : ℤ) : ℤ) : ℝ) =
        (D : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / D) - a) := by
      push_cast
      field_simp [hDR.ne']
      ring
    rw [hEq, abs_mul, abs_of_pos hDR]
    exact mul_le_mul_of_nonneg_left ((mem_rationalArcWindow_scaled_iff hqa.1).1 hArc) hDR.le
  have hUnion : (J.card : ℝ) ≤ ∑ q ∈ Icc 1 Q, ((arcDenominatorHits D q w u).card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans card_biUnion_le
  unfold signedLiftMask
  rw [← sum_filter]
  change ‖∑ j ∈ J, phase (-(n : ℝ) * (j : ℝ) / D)‖ ≤ _
  calc
    _ ≤ ∑ j ∈ J, ‖phase (-(n : ℝ) * (j : ℝ) / D)‖ := norm_sum_le _ _
    _ = (J.card : ℝ) := by simp [norm_circle_phase]
    _ ≤ ∑ q ∈ Icc 1 Q, ((arcDenominatorHits D q w u).card : ℝ) := hUnion
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * (D : ℝ) * w + 2 * (D.gcd q : ℝ)) :=
      sum_le_sum fun _ _ => arcDenominatorHits_le_of_divide_gcd hD hw
    _ = (Q : ℝ) * (2 * (D : ℝ) * w) + 2 * ∑ q ∈ Icc 1 Q, (D.gcd q : ℝ) := by
      rw [sum_add_distrib, show (∑ q ∈ Icc 1 Q, 2 * (D.gcd q : ℝ)) =
          2 * ∑ q ∈ Icc 1 Q, (D.gcd q : ℝ) from (mul_sum _ _ _).symm, sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ (Q : ℝ) * (2 * (D : ℝ) * w) + 2 * ((D.divisors.card : ℝ) * Q) :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (sum_denominator_gcd_le Q hD) (by norm_num))
    _ ≤ _ := by
      have hOne : (D.divisors.card : ℝ) * Q ≤ (D.divisors.card : ℝ) * Q * ((D : ℝ) * w) :=
        le_mul_of_one_le_right (by positivity) hLarge
      nlinarith only [hOne]

end

end B22PrimeDenseNonzeroProof

end

section

-- B22PrimeDenseNonzeroProof.B22CompositeLiftBound

open Finset MeasureTheory
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

/-- A shared composite divisor can be used even when no one prime factor is
large. The normalized cost accounts for the divisors of the dilation and its
gcd with the fixed target. -/
def compositeArcLiftCost (D Q n : ℕ) (w : ℝ) : ℝ :=
  (D.divisors.card : ℝ) ^ 2 *
    (16 * w * Q + 2 * (1 + (Nat.log 2 Q : ℝ)) * (D.gcd n : ℝ) / (D : ℝ))

theorem compositeArcLiftCost_nonneg (D Q n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ compositeArcLiftCost D Q n w := by
  unfold compositeArcLiftCost
  positivity

theorem signedLiftMask_norm_le_composite {D Q n : ℕ} {w u : ℝ}
    (hD : 0 < D) (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖signedLiftMask (rationalArcCover Q w) n D u‖ ≤ (D : ℝ) * compositeArcLiftCost D Q n w := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hExpand : (D : ℝ) * compositeArcLiftCost D Q n w = (D.divisors.card : ℝ) ^ 2 *
      (16 * (D : ℝ) * w * Q + 2 * (1 + (Nat.log 2 Q : ℝ)) * (D.gcd n : ℝ)) := by
    unfold compositeArcLiftCost
    field_simp [hDR.ne']
  rw [hExpand]
  by_cases h : (D : ℝ) * w < 1
  · exact signedLiftMask_norm_le_composite_small hD hw hDisjoint h hu.1 hu.2
  · let τ := (D.divisors.card : ℝ)
    let W := (D : ℝ) * w * Q
    have hMem : 1 ∈ D.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hD.ne'⟩
    have hT : (1 : ℝ) ≤ τ := by
      dsimp only [τ]
      exact_mod_cast (Finset.one_le_card.mpr ⟨1, hMem⟩)
    have hCost : 2 + 2 * τ ≤ 16 * τ ^ 2 := by nlinarith only [hT, sq_nonneg (τ - 1)]
    calc
      _ ≤ (2 + 2 * τ) * W := signedLiftMask_norm_le_composite_large hD hw (le_of_not_gt h)
      _ ≤ (16 * τ ^ 2) * W := mul_le_mul_of_nonneg_right hCost (by unfold W; positivity)
      _ = τ ^ 2 * (16 * (D : ℝ) * w * Q) := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

theorem signedLiftMask_compl_eq_neg_of_not_dvd {A : Set ℝ} {D n : ℕ} (hD : 0 < D) (hNot : ¬D ∣ n)
    (u : ℝ) : signedLiftMask Aᶜ n D u = - signedLiftMask A n D u := by
  have hZero := sum_phase_lift_eq_zero hD hNot
  have hSum : signedLiftMask Aᶜ n D u + signedLiftMask A n D u = 0 := by
    unfold signedLiftMask
    rw [← sum_add_distrib]
    refine (sum_congr rfl fun j _ => ?_).trans hZero
    by_cases hj : (u + (j : ℝ)) / D ∈ A <;> simp [hj]
  exact eq_neg_iff_add_eq_zero.2 hSum

/-- The composite mask bounds the fixed-target pairing on the original
wide arc complement whenever the full-circle coefficient vanishes. -/
theorem norm_integral_rationalArcCover_compl_composite_le
    {D Q n : ℕ} {w : ℝ} (F : ℝ → ℂ) (hD : 0 < D) (hNot : ¬D ∣ n)
    (hw : 0 ≤ w) (hDisjoint : 2 * w * Q < 1)
    (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u) :
    ‖∫ x in 0..1, (rationalArcCover Q w)ᶜ.indicator
      (fun t => F ((D : ℝ) * t) * phase (-(n : ℝ) * t)) x‖ ≤
      compositeArcLiftCost D Q n w * ∫ u in 0..1, ‖F u‖ := by
  let A := rationalArcCover Q w
  let K := (D : ℝ) * compositeArcLiftCost D Q n w
  have hA : MeasurableSet A := measurableSet_rationalArcCover Q w
  have hDR : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hRatio : K / (D : ℝ) = compositeArcLiftCost D Q n w := by unfold K; field_simp [hDR]
  rw [← hRatio]
  refine norm_integral_signedLiftMask_le Aᶜ n D F hD hA.compl hF hPeriod K fun u hu => ?_
  rw [signedLiftMask_compl_eq_neg_of_not_dvd hD hNot, norm_neg]
  exact signedLiftMask_norm_le_composite hD hw hDisjoint hu

/-- The original B22 wide arc mask can be transferred for any common
physical divisor that does not divide the target. -/
theorem b22_commonDivisor_pair_le {n D : ℕ} (P S : ℝ → ℂ)
    (hD : 0 < D) (hNot : ¬D ∣ n)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hP : Continuous P) (hS : Continuous S)
    (hPPeriod : ∀ u : ℝ, ∀ j : ℕ, P (u + j) = P u)
    (hSPeriod : ∀ u : ℝ, ∀ j : ℕ, S (u + j) = S u) :
    ‖∫ x in 0..1, (wideArcs n)ᶜ.indicator
      (fun t => (P ((D : ℝ) * t) * S ((D : ℝ) * t)) * phase (-(n : ℝ) * t)) x‖ ≤
      compositeArcLiftCost D (edgeTwo n) n (b22NormalizedArcWidth n) *
        (((∫ u in 0..1, ‖P u‖ ^ 2) + (∫ u in 0..1, ‖S u‖ ^ 2)) / 2) := by
  have hw : 0 ≤ b22NormalizedArcWidth n := by unfold b22NormalizedArcWidth; positivity
  have hPeriod (u : ℝ) (j : ℕ) : P (u + j) * S (u + j) = P u * S u := by rw [hPPeriod, hSPeriod]
  rw [← rationalArcCover_eq_wideArcs]
  refine (norm_integral_rationalArcCover_compl_composite_le (fun u => P u * S u)
    hD hNot hw hDisjoint (hP.mul hS) hPeriod).trans ?_
  apply mul_le_mul_of_nonneg_left _ (compositeArcLiftCost_nonneg D (edgeTwo n) n hw)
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

-- B22PrimeDenseNonzeroProof.B22CompositePhysicalPair

open Finset
open scoped Classical

namespace B22PrimeDenseNonzeroProof

noncomputable section

open DyadicMixedB4EnergyTail (logBudget one_le_logBudget)

/-- Apply a composite lift to the original weighted pair on a shared
physical support. The additional divisor remains in the quotient energy. -/
theorem b22SeparatedWeighted_le_of_common_composite_factor {n D s : ℕ} {T : ℝ} {u v : ℕ → ℕ → ℝ}
    (hn : 1 ≤ n) (hD : 0 < D) (hNot : ¬D ∣ n) (hs : 0 < s)
    (hDisjoint : 2 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) < 1)
    (hDiv : ∀ k ≤ n, (k.divisors.card : ℝ) ≤ T)
    (hu : ∀ a ∈ atoms n .second, ‖u a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hv : ∀ a ∈ atoms n .second, ‖v a.short a.long‖ ≤ T ^ 2 * logBudget n)
    (hSuppU : ∀ a ∈ atoms n .second, u a.short a.long ≠ 0 → D * s ∣ a.physical)
    (hSuppV : ∀ a ∈ atoms n .second, v a.short a.long ≠ 0 → D * s ∣ a.physical) :
    ‖b22SeparatedWeighted n u v‖ ≤
      (41 * logBudget n) * (compositeArcLiftCost D (edgeTwo n) n (b22NormalizedArcWidth n) *
        (((n : ℝ) / (D : ℝ) / (s : ℝ)) * (T ^ 4 * logBudget n) ^ 2)) :=
  b22SeparatedWeighted_le_of_shared_physical_support hn hD hs
    (compositeArcLiftCost_nonneg D (edgeTwo n) n (by unfold b22NormalizedArcWidth; positivity))
    hDiv hu hv hSuppU hSuppV
    (fun P S hP hS hPP hSP => b22_commonDivisor_pair_le P S hD hNot hDisjoint hP hS hPP hSP)

def b22CommonDivisorCutoff (n : ℕ) : ℕ := b22PhysicalCutoff n ^ 2

theorem b22PhysicalCutoff_le_commonDivisorCutoff {n : ℕ} (hn : 1 ≤ n) :
    b22PhysicalCutoff n ≤ b22CommonDivisorCutoff n := by
  unfold b22CommonDivisorCutoff
  rw [pow_two]
  exact Nat.le_mul_of_pos_right _ (b22PhysicalCutoff_pos hn)

theorem b22_large_common_divisor_not_dvd {D n : ℕ} (hn : 1 ≤ n)
    (hLarge : b22CommonDivisorCutoff n < D) (hGcd : D.gcd n ≤ b22PhysicalCutoff n) : ¬D ∣ n := by
  intro hD
  have hEq : D.gcd n = D := Nat.gcd_eq_left hD
  exact (not_le_of_gt hLarge) ((hEq ▸ hGcd).trans (b22PhysicalCutoff_le_commonDivisorCutoff hn))

theorem b22_compositeArcLiftCost_le {D n : ℕ} (hn : 1 ≤ n)
    (hLarge : b22CommonDivisorCutoff n < D) (hGcd : D.gcd n ≤ b22PhysicalCutoff n) :
    compositeArcLiftCost D (edgeTwo n) n (b22NormalizedArcWidth n) ≤
      (D.divisors.card : ℝ) ^ 2 * (16396 * logBudget n ^ 2 * (n : ℝ) ^ (-(1 / 48) : ℝ)) := by
  let Y := b22PhysicalCutoff n
  let L := logBudget n
  let P := (n : ℝ) ^ (-(1 / 48) : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnR
  have hD : 0 < D := (Nat.zero_le _).trans_lt hLarge
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hYR : (0 : ℝ) < Y := by exact_mod_cast b22PhysicalCutoff_pos hn
  have hL1 : 1 ≤ L := one_le_logBudget n
  have hL0 := zero_le_one.trans hL1
  have hLsq : L ≤ L ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hL1 hL0]
  have hP0 : 0 ≤ P := by unfold P; positivity
  have hInv : (Y : ℝ)⁻¹ ≤ 2 * P := by
    dsimp only [P]
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 _)).2
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hYR).2 (b22PhysicalCutoff_rpow_le_two_mul hn)
  have hG : (D.gcd n : ℝ) / (D : ℝ) ≤ 2 * P := by
    have hYsq : (Y : ℝ) ^ 2 ≤ D := by
      exact_mod_cast (show Y ^ 2 ≤ D from hLarge.le)
    calc
      _ ≤ (Y : ℝ) / (D : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hGcd) hDR.le
      _ ≤ (Y : ℝ) / (Y : ℝ) ^ 2 := div_le_div_of_nonneg_left hYR.le (by positivity) hYsq
      _ = (Y : ℝ)⁻¹ := by field_simp [hYR.ne']
      _ ≤ _ := hInv
  have hLog : 1 + (Nat.log 2 (edgeTwo n) : ℝ) ≤ 2 * L := by
    have hLog2 := log2_nat_le_two_log (b22EdgeTwo_pos hn)
    have hMon := Real.log_le_log (show (0 : ℝ) < edgeTwo n by exact_mod_cast b22EdgeTwo_pos hn)
      (show (edgeTwo n : ℝ) ≤ (n : ℝ) + 2 by exact_mod_cast (show edgeTwo n ≤ n + 2 from
        (b22EdgeTwo_le_self hn).trans (by omega)))
    unfold L logBudget
    linarith only [hLog2, hMon]
  have hWide : 16 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) ≤ 16388 * L ^ 2 * P := by
    let r := cutoff n + 1
    calc
      _ ≤ primeArcLiftCost r (edgeTwo n) (b22NormalizedArcWidth n) := by
        unfold primeArcLiftCost
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ 16388 * L ^ 2 * (n : ℝ) ^ (-(1 / 16) : ℝ) :=
        b22_primeLiftCost_le hn (Nat.lt_succ_self _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by positivity)
  have hNarrow : 2 * (1 + (Nat.log 2 (edgeTwo n) : ℝ)) * (D.gcd n : ℝ) / (D : ℝ) ≤ 8 * L ^ 2 * P := by
    calc
      _ = (2 * (1 + (Nat.log 2 (edgeTwo n) : ℝ))) * ((D.gcd n : ℝ) / (D : ℝ)) := by ring
      _ ≤ (4 * L) * (2 * P) := by
        refine mul_le_mul (by linarith only [hLog]) hG (by positivity) (by positivity)
      _ = (8 * L) * P := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLsq (by norm_num : (0 : ℝ) ≤ 8)) hP0
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change 16 * b22NormalizedArcWidth n * (edgeTwo n : ℝ) +
    2 * (1 + (Nat.log 2 (edgeTwo n) : ℝ)) * (D.gcd n : ℝ) / (D : ℝ) ≤ _
  linarith only [hWide, hNarrow]

end

end B22PrimeDenseNonzeroProof

end
