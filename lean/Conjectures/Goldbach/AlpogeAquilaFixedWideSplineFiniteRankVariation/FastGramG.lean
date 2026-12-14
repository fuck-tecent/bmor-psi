import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramNorms
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.ProfileG
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SpanDataG

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

def gramNumeratorG (q : ℕ) (D t : ℤ) : ℤ :=
  ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    changeNumG i.1 * changeNumG j.1 * max ((signedPlaceG j - signedPlaceG i) * D - 2 * t) 0 ^ q

theorem signedPlaceG_cast (i : JumpIndexG) : (signedPlaceG i : ℝ) = 2 * placeG i := by
  unfold placeG
  ring

theorem jumpNumG_cast (i : JumpIndexG) : (changeNumG i.1 : ℝ) = 10000 * changeG i := by
  unfold changeG
  ring

theorem gram_cast_G (q : ℕ) {D : ℤ} (hD : 0 < D) (t : ℤ) :
    (gramNumeratorG q D t : ℝ) =
      10000 ^ 2 * (2 * D : ℝ) ^ q *
        ∑ i : JumpIndexG, ∑ j : JumpIndexG,
          changeG i * changeG j * max (placeG j - placeG i - (t : ℝ) / D) 0 ^ q := by
  unfold gramNumeratorG
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hD' : (0 : ℝ) < D := Int.cast_pos.mpr hD
  simp only [signedPlaceG_cast, jumpNumG_cast]
  rw [show (2 * placeG j - 2 * placeG i) * D - 2 * t = (placeG j - placeG i - (t : ℝ) / D) * (2 * D) by
        field_simp,
    Fit.positive_part_scale (by positivity), mul_pow]
  ring

theorem corr_G_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    corrReal G ((t : ℝ) / D) = -(gramNumeratorG 5 D t : ℝ) / (120 * 10000 ^ 2 * (2 * D) ^ 5) := by
  have hd : (D : ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_G, gram_cast_G 5 hD]
  have hmul :
      (∑ i : JumpIndexG, ∑ j : JumpIndexG,
        -(changeG i * changeG j) * max (placeG j - placeG i - (t : ℝ) / D) 0 ^ 5 / 120) =
      (-1 / 120 : ℝ) *
        ∑ i : JumpIndexG, ∑ j : JumpIndexG,
          changeG i * changeG j * max (placeG j - placeG i - (t : ℝ) / D) 0 ^ 5 := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hmul]
  generalize (∑ i : JumpIndexG, ∑ j : JumpIndexG, changeG i * changeG j * max (placeG j - placeG i - (t : ℝ) / D) 0 ^ 5) = S
  field_simp <;> ring

theorem corr_G2_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    corrReal G2 ((t : ℝ) / D) = -(gramNumeratorG 1 D t : ℝ) / (10000 ^ 2 * (2 * D)) := by
  have hd : (D : ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_G2, gram_cast_G 1 hD, pow_one]
  have hmul :
      (∑ i : JumpIndexG, ∑ j : JumpIndexG,
        -(changeG i * changeG j) * max (placeG j - placeG i - (t : ℝ) / D) 0) =
      -(∑ i : JumpIndexG, ∑ j : JumpIndexG,
        changeG i * changeG j * max (placeG j - placeG i - (t : ℝ) / D) 0 ^ 1) := by
    simp_rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hmul]
  simp only [pow_one]
  generalize (∑ i : JumpIndexG, ∑ j : JumpIndexG, changeG i * changeG j * max (placeG j - placeG i - (t : ℝ) / D) 0) = S
  field_simp <;> ring

def knotSpanG (i j : JumpIndexG) : ℤ := signedPlaceG j - signedPlaceG i

def knotWeightG (d : ℤ) : ℤ :=
  ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    if knotSpanG i j = d then changeNumG i.1 * changeNumG j.1 else 0

def coeffAtSignedG (k : ℤ) : ℤ :=
  if h1 : 1 ≤ k ∧ k ≤ 30 then changeNumG ⟨(k - 1).toNat, by omega⟩
  else if h2 : -30 ≤ k ∧ k ≤ -1 then changeNumG ⟨(-k - 1).toNat, by omega⟩
  else 0

theorem signedPlaceG_injective : Function.Injective signedPlaceG := by
  intro ⟨i1, b1⟩ ⟨i2, b2⟩ h
  cases b1 <;> cases b2 <;> simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_true, ite_false] at h
  · have : i1.val = i2.val := by omega
    exact Prod.ext (Fin.ext this) rfl
  · omega
  · omega
  · have : i1.val = i2.val := by omega
    exact Prod.ext (Fin.ext this) rfl

theorem signedPlaceG_bounds (i : JumpIndexG) : -30 ≤ signedPlaceG i ∧ signedPlaceG i ≤ 30 := by
  rcases i with ⟨j, b⟩
  cases b <;> simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem knotSpanG_bounds (i j : JumpIndexG) : -60 ≤ knotSpanG i j ∧ knotSpanG i j ≤ 60 := by
  have hi := signedPlaceG_bounds i
  have hj := signedPlaceG_bounds j
  unfold knotSpanG
  omega

theorem coeffAtSignedG_of_signedPlaceG (j : JumpIndexG) :
    coeffAtSignedG (signedPlaceG j) = changeNumG j.1 := by
  rcases j with ⟨k, b⟩
  cases b
  · have h1 : ¬ (1 ≤ signedPlaceG (k, false) ∧ signedPlaceG (k, false) ≤ 30) := by
      simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_false]; omega
    have h2 : -30 ≤ signedPlaceG (k, false) ∧ signedPlaceG (k, false) ≤ -1 := by
      simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_false]; omega
    simp only [coeffAtSignedG, dif_neg h1, dif_pos h2]
    congr 1
    apply Fin.ext
    simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_false]
    omega
  · have h1 : 1 ≤ signedPlaceG (k, true) ∧ signedPlaceG (k, true) ≤ 30 := by
      simp only [signedPlaceG, placeNumG, ite_true]; omega
    simp only [coeffAtSignedG, dif_pos h1]
    congr 1
    apply Fin.ext
    simp only [signedPlaceG, placeNumG, ite_true]
    omega

theorem sum_signedPlaceG_eq (z : ℤ) :
    (∑ j : JumpIndexG, if signedPlaceG j = z then changeNumG j.1 else 0) = coeffAtSignedG z := by
  by_cases h1 : 1 ≤ z ∧ z ≤ 30
  · let j0 : JumpIndexG := (⟨(z - 1).toNat, by omega⟩, true)
    have hj0 : signedPlaceG j0 = z := by simp only [j0, signedPlaceG, placeNumG, ite_true]; omega
    rw [Finset.sum_eq_single j0]
    · rw [if_pos hj0, ← hj0, coeffAtSignedG_of_signedPlaceG]
    · intro j _ hj
      rw [if_neg (fun h ↦ hj (signedPlaceG_injective (h.trans hj0.symm)))]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · by_cases h2 : -30 ≤ z ∧ z ≤ -1
    · let j0 : JumpIndexG := (⟨(-z - 1).toNat, by omega⟩, false)
      have hj0 : signedPlaceG j0 = z := by
        simp only [j0, signedPlaceG, placeNumG, Bool.false_eq_true, ite_false]; omega
      rw [Finset.sum_eq_single j0]
      · rw [if_pos hj0, ← hj0, coeffAtSignedG_of_signedPlaceG]
      · intro j _ hj
        rw [if_neg (fun h ↦ hj (signedPlaceG_injective (h.trans hj0.symm)))]
      · intro h; exact absurd (Finset.mem_univ j0) h
    · simp only [coeffAtSignedG, dif_neg h1, dif_neg h2]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro hz
      subst hz
      rcases j with ⟨k, b⟩
      cases b <;> simp only [signedPlaceG, placeNumG, Bool.false_eq_true, ite_true, ite_false] at h1 h2 <;> omega

def knotWeightFastG (d : ℤ) : ℤ :=
  ∑ i : JumpIndexG, changeNumG i.1 * coeffAtSignedG (signedPlaceG i + d)

theorem knotWeightG_eq_fast (d : ℤ) : knotWeightG d = knotWeightFastG d := by
  unfold knotWeightG knotWeightFastG knotSpanG
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_signedPlaceG_eq (signedPlaceG i + d), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : signedPlaceG j - signedPlaceG i = d
  · have h' : signedPlaceG j = signedPlaceG i + d := by omega
    simp [h, h']
  · have h' : signedPlaceG j ≠ signedPlaceG i + d := by omega
    simp [h, h']

theorem knotWeightG_neg (d : ℤ) : knotWeightG (-d) = knotWeightG d := by
  unfold knotWeightG knotSpanG
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : signedPlaceG j - signedPlaceG i = d
  · simp [h, show signedPlaceG i - signedPlaceG j = -d by omega, mul_comm]
  · simp [h, show signedPlaceG i - signedPlaceG j ≠ -d by omega]

set_option maxRecDepth 8192 in
theorem storedWeightG_check :
    (List.range 61).all (fun k ↦ storedWeightG[k]?.getD 0 == knotWeightFastG (k : ℤ)) = true := by
  decide +kernel

theorem storedWeightG_eq {k : ℕ} (hk : k ≤ 60) :
    storedWeightG[k]?.getD 0 = knotWeightG (k : ℤ) := by
  have h := List.all_eq_true.mp storedWeightG_check k (List.mem_range.mpr (by omega))
  rw [beq_iff_eq.mp h, knotWeightG_eq_fast]

set_option maxRecDepth 8192 in
theorem pair_spans_nodup_G : (spanPairsG.map Prod.fst).Nodup := by decide

set_option maxRecDepth 8192 in
theorem pair_spans_valid_G :
    (spanPairsG.all (fun z ↦ z.2 == storedWeightG[z.1.natAbs]?.getD 0 && z.1.natAbs ≤ 60)) = true := by
  decide

set_option maxRecDepth 8192 in
theorem activeSpanG_complete :
    (List.range 121).all (fun n ↦ decide (((n : ℤ) - 60) ∈ activeSpanG)) = true := by
  decide

theorem span_contains_G (i j : JumpIndexG) : knotSpanG i j ∈ activeSpanG := by
  have hb := knotSpanG_bounds i j
  let n : ℕ := (knotSpanG i j + 60).toNat
  have hn : n < 121 := by omega
  have heq : (n : ℤ) - 60 = knotSpanG i j := by omega
  rw [← heq]
  exact of_decide_eq_true (List.all_eq_true.mp activeSpanG_complete n (List.mem_range.mpr hn))

theorem span_pair_weight_G {z : ℤ × ℤ} (hz : z ∈ spanPairsG) : z.2 = knotWeightG z.1 := by
  have hv := List.all_eq_true.mp pair_spans_valid_G _ hz
  have hh := Bool.and_eq_true_iff.mp hv
  have hW := beq_iff_eq.mp hh.1
  have hN : z.1.natAbs ≤ 60 := of_decide_eq_true hh.2
  rw [hW, storedWeightG_eq hN]
  rcases le_total 0 z.1 with h | h
  · rw [Int.natCast_natAbs, abs_of_nonneg h]
  · rw [Int.natCast_natAbs, abs_of_nonpos h, knotWeightG_neg]

theorem sum_over_spans_G (f : ℤ → ℤ) (L : List (ℤ × ℤ)) (hN : (L.map Prod.fst).Nodup)
    (hW : ∀ z ∈ L, z.2 = knotWeightG z.1) :
    (L.map (fun z ↦ z.2 * f z.1)).sum = ∑ k ∈ (L.map Prod.fst).toFinset, knotWeightG k * f k := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hN
    have hin : a.1 ∉ (l.map Prod.fst).toFinset := by simpa using ha
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hin, hW a (by simp)]
    rw [ih hl (fun z hz ↦ hW z (List.mem_cons_of_mem _ hz))]

theorem spanSumG_pairs (f : ℤ → ℤ) :
    spanSumG f =
      ∑ i : JumpIndexG, ∑ j : JumpIndexG, (changeNumG i.1 * changeNumG j.1) * f (knotSpanG i j) := by
  rw [spanSumG, sum_over_spans_G f spanPairsG pair_spans_nodup_G (fun _ h ↦ span_pair_weight_G h)]
  symm
  exact group_pairs Finset.univ activeSpanG knotSpanG (fun i j ↦ changeNumG i.1 * changeNumG j.1) f
    (fun i _ j _ ↦ span_contains_G i j)

def tailRowG (k : ℤ) (n : ℕ) : ℤ :=
  ∑ i : JumpIndexG, ∑ j : JumpIndexG,
    if k < knotSpanG i j then changeNumG i.1 * changeNumG j.1 * knotSpanG i j ^ n else 0

theorem tailRowG_zero {k : ℤ} (hk : 60 ≤ k) (n : ℕ) : tailRowG k n = 0 := by
  unfold tailRowG
  simp only [if_neg (not_lt.mpr ((knotSpanG_bounds _ _).2.trans hk)), Finset.sum_const_zero]

theorem tailRowG_step (k : ℤ) (n : ℕ) :
    tailRowG k n = tailRowG (k + 1) n + knotWeightG (k + 1) * (k + 1) ^ n := by
  unfold tailRowG knotWeightG
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : knotSpanG i j = k + 1
  · simp [h]
  · by_cases h' : k + 1 < knotSpanG i j
    · simp [h, h', show k < knotSpanG i j by omega]
    · simp [h, h', show ¬ k < knotSpanG i j by omega]

theorem momentG_base_check :
    (List.range 6).all (fun n ↦ momentG 60 n == 0) = true := by decide

theorem momentG_step_check :
    (List.range 60).all (fun k ↦
      (List.range 6).all (fun n ↦
        momentG k n == momentG (k + 1) n + storedWeightG[k + 1]?.getD 0 * ((k + 1 : ℤ) ^ n))) = true := by
  decide

set_option maxRecDepth 8000 in
theorem momentG_correct {k n : ℕ} (hk : k ≤ 60) (hn : n < 6) :
    momentG k n = tailRowG (k : ℤ) n := by
  have hrev : ∀ d : ℕ, d ≤ 60 → momentG (60 - d) n = tailRowG ((60 - d : ℕ) : ℤ) n := by
    intro d hd
    induction d with
    | zero =>
      have h0 := beq_iff_eq.mp (List.all_eq_true.mp momentG_base_check n (List.mem_range.mpr hn))
      exact h0.trans (tailRowG_zero (by decide : 60 ≤ ((60 - 0 : ℕ) : ℤ)) n).symm
    | succ d ih =>
      let m := 60 - (d + 1)
      have hm : m < 60 := by omega
      have hstep := List.all_eq_true.mp
        (List.all_eq_true.mp momentG_step_check m (List.mem_range.mpr hm)) n (List.mem_range.mpr hn)
      have heq := beq_iff_eq.mp hstep
      have hsucc : m + 1 = 60 - d := by omega
      have hih := ih (by omega)
      rw [← hsucc] at hih
      change momentG m n = tailRowG (m : ℤ) n
      rw [heq, hih, storedWeightG_eq (by omega), tailRowG_step (m : ℤ) n]
      push_cast
      rfl
  have h := hrev (60 - k) (by omega)
  rwa [show 60 - (60 - k) = k by omega] at h

theorem gram_five_row_G {k D t : ℤ} (hD : 0 < D) (hl : k * D ≤ 2 * t) (hr : 2 * t < (k + 1) * D) :
    gramNumeratorG 5 D t = Fit.evalFive D (2 * t) (tailRowG k) := by
  unfold gramNumeratorG Fit.evalFive tailRowG
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change changeNumG i.1 * changeNumG j.1 * max (knotSpanG i j * D - 2 * t) 0 ^ 5 = _
  rw [Fit.threshold_hinge hD hl hr]
  by_cases h : k < knotSpanG i j <;> simp [h] <;> ring

theorem gram_one_row_G {k D t : ℤ} (hD : 0 < D) (hl : k * D ≤ 2 * t) (hr : 2 * t < (k + 1) * D) :
    gramNumeratorG 1 D t = Fit.evalOne D (2 * t) (tailRowG k) := by
  unfold gramNumeratorG Fit.evalOne tailRowG
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change changeNumG i.1 * changeNumG j.1 * max (knotSpanG i j * D - 2 * t) 0 ^ 1 = _
  rw [Fit.threshold_hinge hD hl hr]
  by_cases h : k < knotSpanG i j <;> simp [h] <;> ring

theorem gramCurvature_zero_G : gramNumeratorG 1 1 0 = -185182564 := by
  rw [gram_one_row_G (k := 0) (by decide) (by decide) (by decide)]
  unfold Fit.evalOne
  have h0 := momentG_correct (k := 0) (n := 0) (by decide) (by decide)
  have h1 := momentG_correct (k := 0) (n := 1) (by decide) (by decide)
  norm_num only [Nat.cast_zero] at h0 h1
  rw [← h0, ← h1]
  decide

theorem G2vec_norm_sq : ‖G2vec‖ ^ 2 = 185182564 / 200000000 := by
  have h := norm_sq_toLp_corr G2_memLp
  change ‖G2vec‖ ^ 2 = corrReal G2 0 at h
  rw [h, show (0 : ℝ) = ((0 : ℤ) : ℝ) / (1 : ℤ) by norm_num, corr_G2_integer (by decide),
    gramCurvature_zero_G]
  norm_num

theorem G2vec_bound : ‖G2vec‖ ≤ 962244 / 1000000 := by
  have h := G2vec_norm_sq
  have hle : ‖G2vec‖ ^ 2 ≤ (962244 / 1000000 : ℝ) ^ 2 := by rw [h]; norm_num
  nlinarith [norm_nonneg G2vec]

def fastBareG (q : ℕ) (t : ℤ) : ℤ :=
  if t < 0 then -spanSumG (fun d ↦ max (d * 4194304 - 2 * t) 0 ^ q) else
  let k := (2 * t / 4194304).toNat
  if 60 ≤ k then 0 else
  if q = 1 then -Fit.evalOne 4194304 (2 * t) (momentG k)
  else -Fit.evalFive 4194304 (2 * t) (momentG k)

def fastSpecG (q : ℕ) (l t : ℤ) : ℤ :=
  -spanSumG (fun d ↦ KernelCert.fastTerm q (d * 4194304 - 2 * t) (2 * (l / 16)))

theorem fastBareG_correct {q : ℕ} (hq : q = 1 ∨ q = 5) (t : ℤ) :
    fastBareG q t = -gramNumeratorG q KernelCert.latticeP t := by
  unfold fastBareG
  unfold KernelCert.latticeP
  by_cases ht : t < 0
  · rw [if_pos ht, spanSumG_pairs]
    rfl
  · rw [if_neg ht]
    let k := (2 * t / 4194304).toNat
    have hk0 : (k : ℤ) = 2 * t / 4194304 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by decide))
    have hl : (k : ℤ) * 4194304 ≤ 2 * t := (Int.le_ediv_iff_mul_le (by decide)).mp hk0.le
    have hr : 2 * t < ((k : ℤ) + 1) * 4194304 := by
      by_contra hh
      have hg := (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 4194304)).mpr (le_of_not_gt hh)
      omega
    change (if 60 ≤ k then 0 else if q = 1 then _ else _) = _
    by_cases hk : 60 ≤ k
    · rw [if_pos hk]
      have hK : (60 : ℤ) ≤ k := by exact_mod_cast hk
      rcases hq with rfl | rfl
      · rw [gram_one_row_G (by decide) hl hr]
        simp [Fit.evalOne, tailRowG_zero hK]
      · rw [gram_five_row_G (by decide) hl hr]
        simp [Fit.evalFive, tailRowG_zero hK]
    · rw [if_neg hk]
      have hrow (j : ℕ) (hj : j < 6) := momentG_correct (by omega : k ≤ 60) hj
      rcases hq with rfl | rfl
      · rw [gram_one_row_G (by decide) hl hr]
        change -Fit.evalOne 4194304 (2 * t) (momentG k) = _
        simp only [Fit.evalOne, hrow _ (by decide : 1 < 6), hrow _ (by decide : 0 < 6)]
      · rw [gram_five_row_G (by decide) hl hr]
        change -Fit.evalFive 4194304 (2 * t) (momentG k) = _
        simp only [Fit.evalFive, hrow _ (by decide : 0 < 6), hrow _ (by decide : 1 < 6),
          hrow _ (by decide : 2 < 6), hrow _ (by decide : 3 < 6), hrow _ (by decide : 4 < 6),
          hrow _ (by decide : 5 < 6)]

theorem fastSpecG_correct {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    fastSpecG q l t =
      ∑ k ∈ KernelCert.offsets, KernelCert.diagonal k * (-gramNumeratorG q KernelCert.latticeP (t + k * (l / 16))) := by
  have hdiv := Int.ediv_mul_cancel h16
  have hy : 0 < 2 * (l / 16) := by omega
  unfold fastSpecG
  rw [spanSumG_pairs]
  simp_rw [KernelCert.fastTerm_correct (fun _ h ↦ KernelCert.corrTable_eq h) hq _ hy,
    Finset.mul_sum, mul_neg, Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  rw [KernelCert.three_sum]
  unfold gramNumeratorG
  unfold KernelCert.latticeP
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show knotSpanG i j * 4194304 - 2 * t - 2 * (l / 16) * k =
      (signedPlaceG j - signedPlaceG i) * 4194304 - 2 * (t + k * (l / 16)) by unfold knotSpanG; ring]
  ring

def gramDenG (q : ℕ) : ℤ := (if q = 5 then 120 else 1) * 10000 ^ 2 * (2 * KernelCert.latticeP) ^ q

def rawNormDenG (q : ℕ) (spec : Bool) : ℤ :=
  gramDenG q * (if spec then 34359738368 ^ 2 else 1)

def gramProfileG (q : ℕ) : RealL2 := if q = 5 then Gvec else G2vec

def rawNormVectorG (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) : RealL2 :=
  let f := KernelCert.tickDifferences (gramProfileG q) s v mode
  if spec then KernelCert.projected (KernelCert.tickShift l) f else f

def rawNormNumG (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) : ℤ :=
  KernelCert.differenceNumerator (if spec then fastSpecG q l else fastBareG q) s v mode

theorem rawNormDenG_pos (q : ℕ) (spec : Bool) : 0 < rawNormDenG q spec := by
  have hden : 0 < gramDenG q := by
    unfold gramDenG KernelCert.latticeP
    have h : 0 < (if q = 5 then 120 else (1 : ℤ)) := by split <;> decide
    positivity
  cases spec <;> simp only [rawNormDenG, Bool.false_eq_true, ite_false, ite_true, mul_one]
  · exact hden
  · exact mul_pos hden (by decide)

theorem gramProfileG_corr {q : ℕ} (hq : q = 1 ∨ q = 5) (t : ℤ) :
    vecCorr (gramProfileG q) (KernelCert.tickShift t) = (fastBareG q t : ℝ) / (gramDenG q : ℝ) := by
  have hp : 0 < KernelCert.latticeP := by decide
  rw [fastBareG_correct hq]
  rcases hq with rfl | rfl
  · change vecCorr (G2_memLp.toLp G2) _ = _
    rw [vecCorr_toLp, KernelCert.tickShift, corr_G2_integer hp]
    simp only [gramDenG, show ¬ (1 : ℕ) = 5 by decide, ite_false, one_mul, pow_one,
      Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  · change vecCorr (G_memLp.toLp G) _ = _
    rw [vecCorr_toLp, KernelCert.tickShift, corr_G_integer hp]
    simp only [gramDenG, ite_true, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem gramProfileG_projected_corr {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l)
    (h16 : 16 ∣ l) (t : ℤ) :
    vecCorr (KernelCert.projected (KernelCert.tickShift l) (gramProfileG q)) (KernelCert.tickShift t) =
      (fastSpecG q l t : ℝ) / (rawNormDenG q true : ℝ) := by
  let A := fun k : ℤ ↦ -gramNumeratorG q KernelCert.latticeP (t + k * (l / 16))
  have he (k : ℤ) :
      vecCorr (gramProfileG q) (KernelCert.tickShift t + KernelCert.tickShift l * (k : ℝ) / 16) =
        (A k : ℝ) / (gramDenG q : ℝ) := by
    rw [KernelCert.tickShift_projected_offset h16, gramProfileG_corr hq, fastBareG_correct hq]
  have hsum := KernelCert.integer_sum_divide KernelCert.offsets KernelCert.diagonal A (gramDenG q) 34359738368
  rw [KernelCert.projected_corr]
  simp only [he]
  calc
    _ = ((∑ k ∈ KernelCert.offsets, KernelCert.diagonal k * A k : ℤ) : ℝ) /
          ((gramDenG q * 34359738368 ^ 2 : ℤ) : ℝ) := hsum
    _ = _ := by rw [fastSpecG_correct hq hl h16]; rfl

theorem rawNorm_sq_G {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (mode : ℕ) (spec : Bool) :
    ‖rawNormVectorG q l s v mode spec‖ ^ 2 = (rawNormNumG q l s v mode spec : ℝ) / (rawNormDenG q spec : ℝ) := by
  cases spec
  · simpa only [rawNormVectorG, rawNormNumG, rawNormDenG, Bool.false_eq_true, ite_false, mul_one] using
      KernelCert.tickDifferences_sq (gramProfileG q) (fastBareG q) (gramDenG q)
        (gramProfileG_corr hq) s v mode
  · simp only [rawNormVectorG, rawNormNumG, ite_true, KernelCert.projected_tickDifferences]
    exact KernelCert.tickDifferences_sq _ _ _ (gramProfileG_projected_corr hq hl h16) s v mode

end FiniteWideG
end AquilaSpline

end
end
