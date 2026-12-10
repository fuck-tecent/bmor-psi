import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.NatBspline

namespace Polymath246
noncomputable section
open Finset BigOperators

/-! ### Part 1: Basic strict-evaluation and data-array helper lemmas -/

private lemma blk6_match_beq_zero {α : Type*} (x : ℕ) (F : ℕ → α) :
    (match Nat.beq x 0 with | false => F x | true => F 0) = F x := by
  cases x with
  | zero => rfl
  | succ _ => rfl

private lemma blk6_match_beq_zero2 {α : Type*} (x y : ℕ) (F : ℕ → ℕ → α) :
    (match Nat.beq x 0, Nat.beq y 0 with
     | false, false => F x y
     | false, true => F x 0
     | true, false => F 0 y
     | true, true => F 0 0) = F x y := by
  cases x <;> cases y <;> rfl

set_option maxRecDepth 8000 in
private lemma blk6_gInt_length : gInt.length = 1200 := by
  decide +kernel

set_option maxRecDepth 8000 in
private lemma blk6_gInt_zero : gInt.getD 0 0 = 9187 := by
  decide +kernel

private lemma blk6_hInt_length : hInt.length = 1200 := by
  simp [hInt]

private lemma blk6_hInt_getD (n : ℕ) (hn : n < 1200) :
    hInt.getD n 0 = hPolyNat n := by
  have hlen : n < hInt.length := by rw [blk6_hInt_length]; exact hn
  rw [List.getD_eq_getElem _ _ hlen]
  simp [hInt]

private lemma blk6_getD_take_reverse (l : List ℕ) (N k : ℕ)
    (hN : N ≤ l.length) (hk : k < N) :
    ((l.take N).reverse).getD k 0 = l.getD (N - 1 - k) 0 := by
  have htlen : (l.take N).length = N := List.length_take_of_le hN
  have hrlen : ((l.take N).reverse).length = N := by rw [List.length_reverse, htlen]
  have hk1 : k < ((l.take N).reverse).length := by rw [hrlen]; exact hk
  have hk2 : N - 1 - k < l.length := by omega
  rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2]
  rw [List.getElem_reverse]
  simp only [htlen, List.getElem_take]

private lemma blk6_getD_drop (l : List ℕ) (m k : ℕ) :
    (l.drop m).getD k 0 = l.getD (m + k) 0 := by
  by_cases h : m + k < l.length
  · have hd : k < (l.drop m).length := by rw [List.length_drop]; omega
    rw [List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ h, List.getElem_drop]
  · have hd : (l.drop m).length ≤ k := by rw [List.length_drop]; omega
    have hl : l.length ≤ m + k := by omega
    rw [List.getD_eq_default _ _ hd, List.getD_eq_default _ _ hl]

private lemma blk6_getD_take (l : List ℕ) (m k : ℕ) (hk : k < m) :
    (l.take m).getD k 0 = l.getD k 0 := by
  by_cases h : k < l.length
  · have ht : k < (l.take m).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ h, List.getElem_take]
  · have ht : (l.take m).length ≤ k := by rw [List.length_take]; omega
    have hl : l.length ≤ k := by omega
    rw [List.getD_eq_default _ _ ht, List.getD_eq_default _ _ hl]

/-! ### Part 2: Specification lemmas for sumDenLoop and sumDiagLoop -/

private lemma blk6_sumDenLoop_eq (hs ws : List ℕ) (hlen : hs.length = ws.length) (acc : ℕ) :
    sumDenLoop hs ws acc =
      acc + ∑ i ∈ Finset.range hs.length, (hs.getD i 0) ^ 2 * ws.getD i 0 := by
  induction hs generalizing ws acc with
  | nil =>
    cases ws with
    | nil => simp [sumDenLoop]
    | cons _ _ => simp at hlen
  | cons h hs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hstep : sumDenLoop (h :: hs) (w :: ws) acc = sumDenLoop hs ws (acc + h * h * w) :=
        blk6_match_beq_zero (acc + h * h * w) (fun a => sumDenLoop hs ws a)
      rw [hstep, ih ws hlen (acc + h * h * w)]
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      ring

private lemma blk6_sumDiagLoop_eq (k : ℕ) (hs w0s w1s : List ℕ)
    (h1 : hs.length = w0s.length) (h2 : hs.length = w1s.length) (acc : ℕ) :
    sumDiagLoop k hs w0s w1s acc =
      acc + ∑ i ∈ Finset.range hs.length,
        (hs.getD i 0) ^ 2 * ((1299 - (k + i)) * w0s.getD i 0 + w1s.getD i 0) := by
  induction hs generalizing k w0s w1s acc with
  | nil =>
    cases w0s with
    | nil =>
      cases w1s with
      | nil => simp [sumDiagLoop]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons h hs ih =>
    cases w0s with
    | nil => simp at h1
    | cons w0 w0s =>
      cases w1s with
      | nil => simp at h2
      | cons w1 w1s =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        have hstep : sumDiagLoop k (h :: hs) (w0 :: w0s) (w1 :: w1s) acc =
            sumDiagLoop (k + 1) hs w0s w1s (acc + h * h * ((1299 - k) * w0 + w1)) :=
          blk6_match_beq_zero (acc + h * h * ((1299 - k) * w0 + w1))
            (fun a => sumDiagLoop (k + 1) hs w0s w1s a)
        rw [hstep, ih (k + 1) w0s w1s h1 h2 (acc + h * h * ((1299 - k) * w0 + w1))]
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
        have hsum :
            ∑ i ∈ Finset.range hs.length,
              (hs.getD i 0) ^ 2 * ((1299 - (k + 1 + i)) * w0s.getD i 0 + w1s.getD i 0) =
            ∑ i ∈ Finset.range hs.length,
              (hs.getD i 0) ^ 2 * ((1299 - (k + (i + 1))) * w0s.getD i 0 + w1s.getD i 0) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          have hk : k + 1 + i = k + (i + 1) := by omega
          rw [hk]
        rw [hsum]
        ring

private lemma blk6_sumDen_hInt (ws : List ℕ) (hws : ws.length = 1200) :
    sumDenLoop hInt ws 0 =
      ∑ n ∈ Finset.range N_bin, (hPolyNat n) ^ 2 * ws.getD n 0 := by
  have hlen : hInt.length = ws.length := by rw [blk6_hInt_length, hws]
  refine (blk6_sumDenLoop_eq hInt ws hlen 0).trans ?_
  rw [zero_add, blk6_hInt_length]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Finset.mem_range] at hn
  rw [blk6_hInt_getD n hn]

private lemma blk6_sumDiag_hInt (w0s w1s : List ℕ)
    (h0 : w0s.length = 1200) (h1 : w1s.length = 1200) :
    sumDiagLoop 0 hInt w0s w1s 0 =
      ∑ n ∈ Finset.range N_bin,
        (hPolyNat n) ^ 2 * ((N_bin + m0_bin - n - 1) * w0s.getD n 0 + w1s.getD n 0) := by
  have hl1 : hInt.length = w0s.length := by rw [blk6_hInt_length, h0]
  have hl2 : hInt.length = w1s.length := by rw [blk6_hInt_length, h1]
  refine (blk6_sumDiagLoop_eq 0 hInt w0s w1s hl1 hl2 0).trans ?_
  rw [zero_add, blk6_hInt_length]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Finset.mem_range] at hn
  rw [blk6_hInt_getD n hn]
  have hc : 1299 - (0 + n) = N_bin + m0_bin - n - 1 := by
    simp only [N_bin, m0_bin]; omega
  rw [hc]

/-! ### Part 3: Specification of fVec, ftVec, buildTList, and optIIPairs -/

private lemma blk6_mkPowG_length (d k : ℕ) (gs : List ℕ) :
    (mkPowG d k gs).length = gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [mkPowG, ih]

private lemma blk6_mkPowG_getD (d k : ℕ) (gs : List ℕ) (i : ℕ) :
    (mkPowG d k gs).getD i 0 = (k + i) ^ d * gs.getD i 0 := by
  induction gs generalizing k i with
  | nil => simp [mkPowG]
  | cons g gs ih =>
    cases i with
    | zero =>
      simp [mkPowG]
    | succ i =>
      simp only [mkPowG, List.getD_cons_succ]
      rw [ih (k + 1) i]
      have hk : k + 1 + i = k + (i + 1) := by omega
      rw [hk]

private lemma blk6_fVec_length (d : ℕ) : (fVec d).length = 1200 := by
  rw [fVec, blk6_mkPowG_length, blk6_gInt_length]

private lemma blk6_fVec_getD (d i : ℕ) :
    (fVec d).getD i 0 = i ^ d * gInt.getD i 0 := by
  rw [fVec, blk6_mkPowG_getD, zero_add]

private lemma blk6_ftVec_length (d : ℕ) : (ftVec d).length = 1200 := by
  simp [ftVec, blk6_fVec_length]

private lemma blk6_ftVec_getD (d i : ℕ) :
    (ftVec d).getD i 0 = if 100 ≤ i then (fVec d).getD i 0 else 0 := by
  unfold ftVec
  by_cases hi : i < 100
  · have h1 : i < (List.replicate 100 0).length := by simp [hi]
    have h2 : i < (List.replicate 100 0 ++ (fVec d).drop 100).length := by
      rw [List.length_append]; omega
    rw [List.getD_eq_getElem _ _ h2, List.getElem_append_left h1, List.getElem_replicate]
    have hnot : ¬ (100 ≤ i) := by omega
    simp only [hnot, ↓reduceIte]
  · have hge : 100 ≤ i := by omega
    simp only [hge, ↓reduceIte]
    by_cases hlt : i < 1200
    · have hlen : (List.replicate 100 0 ++ (fVec d).drop 100).length = 1200 := by
        simp [blk6_fVec_length]
      have h2 : i < (List.replicate 100 0 ++ (fVec d).drop 100).length := by
        rw [hlen]; exact hlt
      have h1 : (List.replicate 100 0).length ≤ i := by simp [hge]
      rw [List.getD_eq_getElem _ _ h2, List.getElem_append_right h1]
      simp only [List.length_replicate, List.getElem_drop]
      have h3 : i < (fVec d).length := by rw [blk6_fVec_length]; exact hlt
      rw [List.getD_eq_getElem _ _ h3]
      congr 1
      omega
    · have hlen1 : (List.replicate 100 0 ++ (fVec d).drop 100).length ≤ i := by
        simp [blk6_fVec_length]; omega
      have hlen2 : (fVec d).length ≤ i := by rw [blk6_fVec_length]; omega
      rw [List.getD_eq_default _ _ hlen1, List.getD_eq_default _ _ hlen2]

set_option maxRecDepth 8000 in
private lemma blk6_ftVec3_all_le :
    (ftVec 3).all (fun x => decide (x ≤ 350000000000)) = true := by
  decide +kernel

private lemma blk6_ftVec_le (d : ℕ) (hd : d ≤ 3) (i : ℕ) :
    (ftVec d).getD i 0 ≤ 350000000000 := by
  by_cases hi : i < 1200
  · rw [blk6_ftVec_getD]
    split_ifs with h100
    · have hpow : i ^ d ≤ i ^ 3 := Nat.pow_le_pow_right (by omega) hd
      have hle : (fVec d).getD i 0 ≤ (ftVec 3).getD i 0 := by
        rw [blk6_ftVec_getD]
        simp only [h100, ↓reduceIte, blk6_fVec_getD]
        exact Nat.mul_le_mul_right _ hpow
      have h3len : i < (ftVec 3).length := by rw [blk6_ftVec_length]; exact hi
      have hmem : (ftVec 3)[i] ∈ ftVec 3 := List.getElem_mem h3len
      have hall := List.all_eq_true.mp blk6_ftVec3_all_le _ hmem
      have hbd : (ftVec 3)[i] ≤ 350000000000 := of_decide_eq_true hall
      rw [List.getD_eq_getElem _ _ h3len] at hle
      exact le_trans hle hbd
    · omega
  · have hlen : (ftVec d).length ≤ i := by rw [blk6_ftVec_length]; omega
    rw [List.getD_eq_default _ _ hlen]
    omega

private lemma blk6_ftVec_conv_fit (d1 d2 : ℕ) (hd1 : d1 ≤ 3) (hd2 : d2 ≤ 3) (k : ℕ) :
    convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) k < 2 ^ 88 := by
  unfold convSpec
  have hzero : ∀ i : ℕ, 1200 ≤ i → (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 = 0 := by
    intro i hi
    have hlen : (ftVec d1).length ≤ i := by rw [blk6_ftVec_length]; exact hi
    rw [List.getD_eq_default _ _ hlen, zero_mul]
  have h1 :
      ∑ i ∈ Finset.range (k + 1), (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 =
      ∑ i ∈ (Finset.range (k + 1)) ∩ (Finset.range 1200),
        (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro i hi hni
    simp only [Finset.mem_inter, Finset.mem_range, not_and, not_lt] at hi hni
    exact hzero i (hni hi)
  have h2 :
      ∑ i ∈ (Finset.range (k + 1)) ∩ (Finset.range 1200),
        (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 ≤
      ∑ i ∈ Finset.range 1200, (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have h3 :
      ∑ i ∈ Finset.range 1200, (ftVec d1).getD i 0 * (ftVec d2).getD (k - i) 0 ≤
      ∑ _i ∈ Finset.range 1200, (350000000000 * 350000000000 : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact Nat.mul_le_mul (blk6_ftVec_le d1 hd1 i) (blk6_ftVec_le d2 hd2 (k - i))
  rw [h1]
  refine lt_of_le_of_lt (le_trans h2 h3) ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  norm_num

private lemma blk6_sumListStrict_eq (xs : List ℕ) (acc : ℕ) :
    sumListStrict xs acc = acc + ∑ i ∈ Finset.range xs.length, xs.getD i 0 := by
  induction xs generalizing acc with
  | nil => simp [sumListStrict]
  | cons x xs ih =>
    have hstep : sumListStrict (x :: xs) acc = sumListStrict xs (acc + x) :=
      blk6_match_beq_zero (acc + x) (fun a => sumListStrict xs a)
    rw [hstep, ih (acc + x), List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    ring

private lemma blk6_PmVal_eq (d : ℕ) :
    PmVal d = ∑ i ∈ Finset.range 100, (fVec d).getD i 0 := by
  unfold PmVal
  rw [blk6_sumListStrict_eq, zero_add]
  have hlen : ((fVec d).take 100).length = 100 := by
    rw [List.length_take, blk6_fVec_length]; omega
  rw [hlen]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  exact blk6_getD_take (fVec d) 100 i hi

private lemma blk6_cumSumsStrict_length (xs : List ℕ) (acc : ℕ) :
    (cumSumsStrict xs acc).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hstep : cumSumsStrict (x :: xs) acc = (acc + x) :: cumSumsStrict xs (acc + x) :=
      blk6_match_beq_zero (acc + x) (fun a => a :: cumSumsStrict xs a)
    rw [hstep, List.length_cons, List.length_cons, ih]

private lemma blk6_cumSumsStrict_getD (xs : List ℕ) (acc k : ℕ) (hk : k < xs.length) :
    (cumSumsStrict xs acc).getD k 0 = acc + ∑ i ∈ Finset.range (k + 1), xs.getD i 0 := by
  induction xs generalizing acc k with
  | nil => simp at hk
  | cons x xs ih =>
    have hstep : cumSumsStrict (x :: xs) acc = (acc + x) :: cumSumsStrict xs (acc + x) :=
      blk6_match_beq_zero (acc + x) (fun a => a :: cumSumsStrict xs a)
    rw [hstep]
    cases k with
    | zero =>
      simp
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.getD_cons_succ]
      rw [ih (acc + x) k (by omega)]
      have hsr :
          ∑ i ∈ Finset.range (k + 1 + 1), (x :: xs).getD i 0 =
          (∑ i ∈ Finset.range (k + 1), xs.getD i 0) + x := by
        rw [Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [hsr]
      ring

private lemma blk6_buildTUpper_length (p1 p2 : ℕ) (xs1 xs2 cs : List ℕ) (prev : ℕ) :
    (buildTUpper p1 p2 xs1 xs2 cs prev).length = min xs1.length (min xs2.length cs.length) := by
  induction xs1 generalizing xs2 cs prev with
  | nil =>
    simp [buildTUpper]
  | cons x1 xs1 ih =>
    cases xs2 with
    | nil => simp [buildTUpper]
    | cons x2 xs2 =>
      cases cs with
      | nil => simp [buildTUpper]
      | cons c cs =>
        have hstep : buildTUpper p1 p2 (x1 :: xs1) (x2 :: xs2) (c :: cs) prev =
            (prev + (x1 * p2 + p1 * x2 + c)) ::
              buildTUpper p1 p2 xs1 xs2 cs (prev + (x1 * p2 + p1 * x2 + c)) := by
          have h : buildTUpper p1 p2 (x1 :: xs1) (x2 :: xs2) (c :: cs) prev =
              (prev + (x1 * p2 + (p1 * x2 + c))) ::
                buildTUpper p1 p2 xs1 xs2 cs (prev + (x1 * p2 + (p1 * x2 + c))) :=
            blk6_match_beq_zero (prev + (x1 * p2 + (p1 * x2 + c)))
              (fun a => a :: buildTUpper p1 p2 xs1 xs2 cs a)
          simpa [Nat.add_assoc] using h
        rw [hstep, List.length_cons, ih]
        simp only [List.length_cons]
        omega

private lemma blk6_buildTUpper_getD (p1 p2 : ℕ) (xs1 xs2 cs : List ℕ) (prev r : ℕ)
    (hr1 : r < xs1.length) (hr2 : r < xs2.length) (hrc : r < cs.length) :
    (buildTUpper p1 p2 xs1 xs2 cs prev).getD r 0 =
      prev + ∑ s ∈ Finset.range (r + 1),
        (xs1.getD s 0 * p2 + p1 * xs2.getD s 0 + cs.getD s 0) := by
  induction xs1 generalizing xs2 cs prev r with
  | nil => simp at hr1
  | cons x1 xs1 ih =>
    cases xs2 with
    | nil => simp at hr2
    | cons x2 xs2 =>
      cases cs with
      | nil => simp at hrc
      | cons c cs =>
        have hstep : buildTUpper p1 p2 (x1 :: xs1) (x2 :: xs2) (c :: cs) prev =
            (prev + (x1 * p2 + p1 * x2 + c)) ::
              buildTUpper p1 p2 xs1 xs2 cs (prev + (x1 * p2 + p1 * x2 + c)) := by
          have h : buildTUpper p1 p2 (x1 :: xs1) (x2 :: xs2) (c :: cs) prev =
              (prev + (x1 * p2 + (p1 * x2 + c))) ::
                buildTUpper p1 p2 xs1 xs2 cs (prev + (x1 * p2 + (p1 * x2 + c))) :=
            blk6_match_beq_zero (prev + (x1 * p2 + (p1 * x2 + c)))
              (fun a => a :: buildTUpper p1 p2 xs1 xs2 cs a)
          simpa [Nat.add_assoc] using h
        rw [hstep]
        cases r with
        | zero =>
          simp
        | succ r =>
          simp only [List.length_cons] at hr1 hr2 hrc
          simp only [List.getD_cons_succ]
          rw [ih xs2 cs (prev + (x1 * p2 + p1 * x2 + c)) r (by omega) (by omega) (by omega)]
          have hsr :
              ∑ s ∈ Finset.range (r + 1 + 1),
                ((x1 :: xs1).getD s 0 * p2 + p1 * (x2 :: xs2).getD s 0 + (c :: cs).getD s 0) =
              (∑ s ∈ Finset.range (r + 1),
                (xs1.getD s 0 * p2 + p1 * xs2.getD s 0 + cs.getD s 0)) +
                (x1 * p2 + p1 * x2 + c) := by
            rw [Finset.sum_range_succ']
            simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [hsr]
          ring

private def blk6_TSpec (d1 d2 v : ℕ) : ℕ :=
  ∑ p ∈ optIIPairs (1199 - v), (fVec d1).getD p.1 0 * (fVec d2).getD p.2 0

private lemma blk6_optIIPairs_eq (n : ℕ) :
    optIIPairs n =
      ((Finset.range (N_bin - n - 1)) ×ˢ (Finset.range (N_bin - n - 1))).filter
        (fun p => p.1 + p.2 ≤ (N_bin - n - 1) + m0_bin - 2) := rfl

private lemma blk6_mem_optIIPairs_sub (v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ 1199) (p : ℕ × ℕ) :
    p ∈ optIIPairs (1199 - v) ↔ p.1 < v ∧ p.2 < v ∧ p.1 + p.2 ≤ v + 98 := by
  rw [blk6_optIIPairs_eq]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  simp only [N_bin, m0_bin]
  omega

private lemma blk6_optIIPairs_low (v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ 100) :
    optIIPairs (1199 - v) = (Finset.range v) ×ˢ (Finset.range v) := by
  ext ⟨i, j⟩
  rw [blk6_mem_optIIPairs_sub v hv1 (by omega)]
  simp only [Finset.mem_product, Finset.mem_range]
  omega

private lemma blk6_TSpec_low (d1 d2 v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ 100) :
    blk6_TSpec d1 d2 v =
      (∑ i ∈ Finset.range v, (fVec d1).getD i 0) *
      (∑ j ∈ Finset.range v, (fVec d2).getD j 0) := by
  unfold blk6_TSpec
  rw [blk6_optIIPairs_low v hv1 hv2, Finset.sum_product, Finset.sum_mul_sum]

private lemma blk6_TSpec_step (d1 d2 v : ℕ) (hv1 : 100 ≤ v) (hv2 : v < 1199) :
    blk6_TSpec d1 d2 (v + 1) =
      blk6_TSpec d1 d2 v +
      (fVec d1).getD v 0 * PmVal d2 +
      PmVal d1 * (fVec d2).getD v 0 +
      convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (v + 99) := by
  let A : Finset (ℕ × ℕ) := optIIPairs (1199 - v)
  let B : Finset (ℕ × ℕ) := (Finset.range 100).image (fun j => (v, j))
  let C : Finset (ℕ × ℕ) := (Finset.range 100).image (fun i => (i, v))
  let D : Finset (ℕ × ℕ) := (Finset.Icc 100 (v - 1)).image (fun i => (i, v + 99 - i))
  have hunion : optIIPairs (1199 - (v + 1)) = ((A ∪ B) ∪ C) ∪ D := by
    ext ⟨i, j⟩
    rw [blk6_mem_optIIPairs_sub (v + 1) (by omega) (by omega)]
    simp only [A, B, C, D, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc,
      blk6_mem_optIIPairs_sub v (by omega) (by omega), Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj, hij⟩
      by_cases hi1 : i = v
      · left; left; right
        exact ⟨j, by omega, hi1.symm, rfl⟩
      · by_cases hj1 : j = v
        · left; right
          exact ⟨i, by omega, rfl, hj1.symm⟩
        · by_cases hsum : i + j ≤ v + 98
          · left; left; left
            exact ⟨by omega, by omega, hsum⟩
          · right
            exact ⟨i, ⟨by omega, by omega⟩, rfl, by omega⟩
    · rintro (((⟨hi, hj, hij⟩ | ⟨j', hj', rfl, rfl⟩) | ⟨i', hi', rfl, rfl⟩) |
        ⟨i', ⟨h1, h2⟩, rfl, rfl⟩) <;> omega
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hA hB
    rw [blk6_mem_optIIPairs_sub v (by omega) (by omega)] at hA
    simp only [B, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hB
    rcases hB with ⟨_, _, rfl, _⟩
    omega
  have hdABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hAB hC
    simp only [C, Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hC
    rcases hC with ⟨i', hi', rfl, rfl⟩
    simp only [A, B, Finset.mem_union, blk6_mem_optIIPairs_sub v (by omega) (by omega),
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hAB
    rcases hAB with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  have hdABCD : Disjoint ((A ∪ B) ∪ C) D := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hABC hD
    simp only [D, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at hD
    rcases hD with ⟨i', ⟨h1, h2⟩, rfl, rfl⟩
    simp only [A, B, C, Finset.mem_union, blk6_mem_optIIPairs_sub v (by omega) (by omega),
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at hABC
    rcases hABC with (⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _, _, _⟩ <;> omega
  let F : ℕ × ℕ → ℕ := fun p => (fVec d1).getD p.1 0 * (fVec d2).getD p.2 0
  have hsumB : ∑ p ∈ B, F p = (fVec d1).getD v 0 * PmVal d2 := by
    rw [Finset.sum_image (fun j1 _ j2 _ h => (Prod.mk.inj h).2)]
    simp only [F, blk6_PmVal_eq, Finset.mul_sum]
  have hsumC : ∑ p ∈ C, F p = PmVal d1 * (fVec d2).getD v 0 := by
    rw [Finset.sum_image (fun i1 _ i2 _ h => (Prod.mk.inj h).1)]
    simp only [F, blk6_PmVal_eq, Finset.sum_mul]
  have hsumD : ∑ p ∈ D, F p =
      convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (v + 99) := by
    rw [Finset.sum_image (fun i1 _ i2 _ h => (Prod.mk.inj h).1)]
    unfold convSpec
    have hsub : Finset.Icc 100 (v - 1) ⊆ Finset.range (v + 99 + 1) := by
      intro i hi
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hge1 : 100 ≤ i := hi.1
      have hge2 : 100 ≤ v + 99 - i := by omega
      simp only [F, blk6_ftVec_getD, hge1, hge2, ↓reduceIte]
    · intro i hi hni
      simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hi hni
      dsimp only
      rw [blk6_ftVec_getD, blk6_ftVec_getD]
      by_cases h100 : 100 ≤ i
      · have hgt : v - 1 < i := hni h100
        have hlt : ¬ (100 ≤ v + 99 - i) := by omega
        simp only [h100, hlt, ↓reduceIte, mul_zero]
      · simp only [h100, ↓reduceIte, zero_mul]
  change ∑ p ∈ optIIPairs (1199 - (v + 1)), F p = _
  rw [hunion, Finset.sum_union hdABCD, Finset.sum_union hdABC, Finset.sum_union hdAB]
  rw [hsumB, hsumC, hsumD]
  rfl

private lemma blk6_TSpec_high (d1 d2 r : ℕ) (hr : r < 1099) :
    blk6_TSpec d1 d2 (100 + r + 1) =
      blk6_TSpec d1 d2 100 +
      ∑ s ∈ Finset.range (r + 1),
        ((fVec d1).getD (100 + s) 0 * PmVal d2 +
         PmVal d1 * (fVec d2).getD (100 + s) 0 +
         convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (199 + s)) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero]
    rw [Finset.sum_range_one]
    have h := blk6_TSpec_step d1 d2 100 (by omega) (by omega)
    simpa [Nat.add_assoc] using h
  | succ r ih =>
    have hprev := ih (by omega)
    have hstep := blk6_TSpec_step d1 d2 (100 + r + 1) (by omega) (by omega)
    have hidx1 : 100 + (r + 1) + 1 = (100 + r + 1) + 1 := by omega
    have hidx2 : 100 + (r + 1) = 100 + r + 1 := by omega
    have hidx3 : 199 + (r + 1) = (100 + r + 1) + 99 := by omega
    rw [hidx1, hstep, hprev]
    have hsr :
        ∑ s ∈ Finset.range (r + 1 + 1),
          ((fVec d1).getD (100 + s) 0 * PmVal d2 +
           PmVal d1 * (fVec d2).getD (100 + s) 0 +
           convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (199 + s)) =
        (∑ s ∈ Finset.range (r + 1),
          ((fVec d1).getD (100 + s) 0 * PmVal d2 +
           PmVal d1 * (fVec d2).getD (100 + s) 0 +
           convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (199 + s))) +
        ((fVec d1).getD (100 + (r + 1)) 0 * PmVal d2 +
         PmVal d1 * (fVec d2).getD (100 + (r + 1)) 0 +
         convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0)
           (199 + (r + 1))) := Finset.sum_range_succ _ (r + 1)
    rw [hsr, hidx2, hidx3]
    ring

private lemma blk6_buildTList_length (d1 d2 : ℕ) :
    (buildTList d1 d2).length = 1200 := by
  unfold buildTList
  rw [List.length_append, List.length_zipWith, blk6_cumSumsStrict_length, blk6_cumSumsStrict_length]
  rw [blk6_buildTUpper_length]
  have hf1 : (fVec d1).length = 1200 := blk6_fVec_length d1
  have hf2 : (fVec d2).length = 1200 := blk6_fVec_length d2
  have hc : (convKronecker 88 1300 (ftVec d1) (ftVec d2)).length = 1300 :=
    convKronecker_length 88 1300 (ftVec d1) (ftVec d2)
  simp only [List.length_take, List.length_drop, hf1, hf2, hc]
  omega

private lemma blk6_buildTList_getD (d1 d2 : ℕ) (hd1 : d1 ≤ 3) (hd2 : d2 ≤ 3)
    (k : ℕ) (hk : k < 1199) :
    (buildTList d1 d2).getD k 0 = blk6_TSpec d1 d2 (k + 1) := by
  unfold buildTList
  set s1 := cumSumsStrict ((fVec d1).take 100) 0
  set s2 := cumSumsStrict ((fVec d2).take 100) 0
  set low := List.zipWith Nat.mul s1 s2
  set conv := convKronecker 88 1300 (ftVec d1) (ftVec d2)
  set high := buildTUpper (PmVal d1) (PmVal d2)
    ((fVec d1).drop 100) ((fVec d2).drop 100) (conv.drop 199) (Nat.mul (PmVal d1) (PmVal d2))
  have hs1len : s1.length = 100 := by
    rw [blk6_cumSumsStrict_length, List.length_take, blk6_fVec_length]; omega
  have hs2len : s2.length = 100 := by
    rw [blk6_cumSumsStrict_length, List.length_take, blk6_fVec_length]; omega
  have hlowlen : low.length = 100 := by
    rw [List.length_zipWith, hs1len, hs2len]; omega
  have hconvlen : conv.length = 1300 := convKronecker_length 88 1300 (ftVec d1) (ftVec d2)
  have hhighlen : high.length = 1100 := by
    rw [blk6_buildTUpper_length, List.length_drop, List.length_drop, List.length_drop,
      blk6_fVec_length, blk6_fVec_length, hconvlen]
    omega
  by_cases hk100 : k < 100
  · have hlt : k < (low ++ high).length := by rw [List.length_append, hlowlen, hhighlen]; omega
    have hltlow : k < low.length := by rw [hlowlen]; exact hk100
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left hltlow]
    have h1 : k < s1.length := by rw [hs1len]; exact hk100
    have h2 : k < s2.length := by rw [hs2len]; exact hk100
    have hzip : low[k]'hltlow = s1.getD k 0 * s2.getD k 0 := by
      simp only [low, List.getElem_zipWith, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
      rfl
    rw [hzip]
    have ht1 : k < ((fVec d1).take 100).length := by
      rw [List.length_take, blk6_fVec_length]; omega
    have ht2 : k < ((fVec d2).take 100).length := by
      rw [List.length_take, blk6_fVec_length]; omega
    rw [blk6_cumSumsStrict_getD _ 0 k ht1, blk6_cumSumsStrict_getD _ 0 k ht2, zero_add, zero_add]
    have hsum1 :
        ∑ i ∈ Finset.range (k + 1), ((fVec d1).take 100).getD i 0 =
        ∑ i ∈ Finset.range (k + 1), (fVec d1).getD i 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      exact blk6_getD_take (fVec d1) 100 i (by omega)
    have hsum2 :
        ∑ i ∈ Finset.range (k + 1), ((fVec d2).take 100).getD i 0 =
        ∑ i ∈ Finset.range (k + 1), (fVec d2).getD i 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.mem_range] at hi
      exact blk6_getD_take (fVec d2) 100 i (by omega)
    rw [hsum1, hsum2, blk6_TSpec_low d1 d2 (k + 1) (by omega) (by omega)]
  · set r := k - 100
    have hr : r < 1099 := by omega
    have hk_eq : k = 100 + r := by omega
    have hlt : k < (low ++ high).length := by rw [List.length_append, hlowlen, hhighlen]; omega
    have hge : low.length ≤ k := by rw [hlowlen]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right hge]
    have hidx : k - low.length = r := by rw [hlowlen]
    have hr_high : r < high.length := by rw [hhighlen]; omega
    have hget : high[k - low.length]'(by omega) = high.getD r 0 := by
      rw [List.getD_eq_getElem _ _ hr_high]
      congr 1
    rw [hget]
    have hr1 : r < ((fVec d1).drop 100).length := by
      rw [List.length_drop, blk6_fVec_length]; omega
    have hr2 : r < ((fVec d2).drop 100).length := by
      rw [List.length_drop, blk6_fVec_length]; omega
    have hrc : r < (conv.drop 199).length := by
      rw [List.length_drop, hconvlen]; omega
    rw [blk6_buildTUpper_getD _ _ _ _ _ _ r hr1 hr2 hrc]
    have ht100 : Nat.mul (PmVal d1) (PmVal d2) = blk6_TSpec d1 d2 100 := by
      rw [blk6_TSpec_low d1 d2 100 (by omega) (by omega), blk6_PmVal_eq, blk6_PmVal_eq]
      rfl
    have hsum :
        ∑ s ∈ Finset.range (r + 1),
          (((fVec d1).drop 100).getD s 0 * PmVal d2 +
           PmVal d1 * ((fVec d2).drop 100).getD s 0 +
           (conv.drop 199).getD s 0) =
        ∑ s ∈ Finset.range (r + 1),
          ((fVec d1).getD (100 + s) 0 * PmVal d2 +
           PmVal d1 * (fVec d2).getD (100 + s) 0 +
           convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (199 + s)) := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [Finset.mem_range] at hs
      rw [blk6_getD_drop, blk6_getD_drop, blk6_getD_drop]
      have hconv_s :
          conv.getD (199 + s) 0 =
          convSpec (fun i => (ftVec d1).getD i 0) (fun j => (ftVec d2).getD j 0) (199 + s) :=
        convKronecker_getD 88 1300 (ftVec d1) (ftVec d2) (by omega)
          (blk6_ftVec_conv_fit d1 d2 hd1 hd2) (199 + s) (by omega)
      rw [hconv_s]
    rw [ht100, hsum, ← blk6_TSpec_high d1 d2 r hr, hk_eq]

/-! ### Part 4: Algebraic specification of dotPairLoop and offAllPairs -/

private def blk6_a0 (v : ℕ) : ℕ :=
  Nat.sub (Nat.add 186700000 (Nat.mul 1555000 v)) (Nat.mul v (Nat.mul v v))

private def blk6_a1p (v : ℕ) : ℕ := Nat.mul 3 (Nat.mul v v)

private def blk6_a2n (v : ℕ) : ℕ := Nat.mul 3 v

private def blk6_coeffDiff (d1 d2 x0 x1p x1n x2n y0 y1p y1n y2n : ℕ) : ℝ :=
  ((coeffOne d1 d2 x0 x1p x1n x2n y0 y1p y1n y2n).1 : ℝ) -
  ((coeffOne d1 d2 x0 x1p x1n x2n y0 y1p y1n y2n).2 : ℝ)

private def blk6_dotRowDiff (d1 d2 v t w0 w1 w2 : ℕ) : ℝ :=
  (2 * (t : ℝ)) *
    (blk6_coeffDiff d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
        (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v) * (w0 : ℝ) +
     blk6_coeffDiff d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
        (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1)) * (w1 : ℝ) +
     blk6_coeffDiff d1 d2 (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
        (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1)) * (w2 : ℝ))

private lemma blk6_dotPairLoop_cons (d1 d2 v t w0 w1 w2 : ℕ)
    (ts w0s w1s w2s : List ℕ) (accP accN : ℕ) :
    dotPairLoop d1 d2 v (t :: ts) (w0 :: w0s) (w1 :: w1s) (w2 :: w2s) accP accN =
      let ca := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
                  (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
      let cab := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
                  (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
      let cb := coeffOne d1 d2 (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
                  (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
      let rowP := 2 * t * (ca.1 * w0 + (cab.1 * w1 + cb.1 * w2))
      let rowN := 2 * t * (ca.2 * w0 + (cab.2 * w1 + cb.2 * w2))
      dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s (accP + rowP) (accN + rowN) := by
  let ca := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
              (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
  let cab := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
              (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
  let cb := coeffOne d1 d2 (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
              (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
  let rowP := 2 * t * (ca.1 * w0 + (cab.1 * w1 + cb.1 * w2))
  let rowN := 2 * t * (ca.2 * w0 + (cab.2 * w1 + cb.2 * w2))
  have hstep :
      dotPairLoop d1 d2 v (t :: ts) (w0 :: w0s) (w1 :: w1s) (w2 :: w2s) accP accN =
      (match Nat.beq (accP + rowP) 0, Nat.beq (accN + rowN) 0 with
       | false, false => dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s (accP + rowP) (accN + rowN)
       | false, true => dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s (accP + rowP) 0
       | true, false => dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s 0 (accN + rowN)
       | true, true => dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s 0 0) := rfl
  rw [hstep]
  exact blk6_match_beq_zero2 (accP + rowP) (accN + rowN)
    (fun p n => dotPairLoop d1 d2 (v + 1) ts w0s w1s w2s p n)

private lemma blk6_dotPairLoop_diff (d1 d2 v : ℕ) (ts w0s w1s w2s : List ℕ)
    (ht : w0s.length ≤ ts.length) (h1 : w1s.length = w0s.length) (h2 : w2s.length = w0s.length)
    (accP accN : ℕ) :
    ((dotPairLoop d1 d2 v ts w0s w1s w2s accP accN).1 : ℝ) -
    ((dotPairLoop d1 d2 v ts w0s w1s w2s accP accN).2 : ℝ) =
      ((accP : ℝ) - (accN : ℝ)) +
      ∑ k ∈ Finset.range w0s.length,
        blk6_dotRowDiff d1 d2 (v + k) (ts.getD k 0) (w0s.getD k 0) (w1s.getD k 0) (w2s.getD k 0) := by
  induction w0s generalizing v ts w1s w2s accP accN with
  | nil =>
    cases w1s with
    | nil =>
      cases w2s with
      | nil =>
        cases ts <;> simp [dotPairLoop]
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons w0 w0s ih =>
    cases ts with
    | nil => simp at ht
    | cons t ts =>
      cases w1s with
      | nil => simp at h1
      | cons w1 w1s =>
        cases w2s with
        | nil => simp at h2
        | cons w2 w2s =>
          simp only [List.length_cons] at ht h1 h2
          rw [blk6_dotPairLoop_cons]
          dsimp only
          set ca := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
                      (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
          set cab := coeffOne d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
                      (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
          set cb := coeffOne d1 d2 (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
                      (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
          set rowP := 2 * t * (ca.1 * w0 + (cab.1 * w1 + cb.1 * w2))
          set rowN := 2 * t * (ca.2 * w0 + (cab.2 * w1 + cb.2 * w2))
          rw [ih (v + 1) ts w1s w2s (by omega) (by omega) (by omega)
            (accP + rowP) (accN + rowN)]
          rw [List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
          have hshift :
              ∑ k ∈ Finset.range w0s.length,
                blk6_dotRowDiff d1 d2 (v + 1 + k) (ts.getD k 0)
                  (w0s.getD k 0) (w1s.getD k 0) (w2s.getD k 0) =
              ∑ k ∈ Finset.range w0s.length,
                blk6_dotRowDiff d1 d2 (v + (k + 1)) (ts.getD k 0)
                  (w0s.getD k 0) (w1s.getD k 0) (w2s.getD k 0) := by
            refine Finset.sum_congr rfl ?_
            intro k _
            have hk : v + 1 + k = v + (k + 1) := by omega
            rw [hk]
          rw [hshift]
          have hrow : ((rowP : ℝ) - (rowN : ℝ)) = blk6_dotRowDiff d1 d2 v t w0 w1 w2 := by
            simp only [rowP, rowN, blk6_dotRowDiff, blk6_coeffDiff, ca, cab, cb]
            push_cast
            ring
          push_cast
          linarith only [hrow]

private lemma blk6_TSpec_comm (d1 d2 v : ℕ) :
    blk6_TSpec d1 d2 v = blk6_TSpec d2 d1 v := by
  unfold blk6_TSpec
  refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    rw [blk6_optIIPairs_eq] at hp ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p1 _ p2 _ h
    exact Prod.swap_inj.mp h
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    rw [blk6_optIIPairs_eq] at hp ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

private lemma blk6_poly_pair_sum (n : ℕ) (hn : n < 1199)
    (x0 x1p x1n x2n y0 y1p y1n y2n : ℕ) :
    let v := 1199 - n
    let P : ℕ → ℝ := fun i =>
      (x0 : ℝ) + ((x1p : ℝ) - (x1n : ℝ)) * (i : ℝ) - (x2n : ℝ) * (i : ℝ) ^ 2 + (i : ℝ) ^ 3
    let Q : ℕ → ℝ := fun j =>
      (y0 : ℝ) + ((y1p : ℝ) - (y1n : ℝ)) * (j : ℝ) - (y2n : ℝ) * (j : ℝ) ^ 2 + (j : ℝ) ^ 3
    let C : ℕ → ℕ → ℝ := fun d1 d2 =>
      blk6_coeffDiff d1 d2 x0 x1p x1n x2n y0 y1p y1n y2n * (blk6_TSpec d1 d2 v : ℝ)
    C 0 0 + C 0 1 + C 0 2 + C 0 3 + C 1 1 + C 1 2 + C 1 3 + C 2 2 + C 2 3 + C 3 3 =
      ∑ p ∈ optIIPairs n, (P p.1 * (gInt.getD p.1 0 : ℝ)) * (Q p.2 * (gInt.getD p.2 0 : ℝ)) := by
  intro v P Q C
  let T : ℕ → ℕ → ℝ := fun d1 d2 =>
    ∑ p ∈ optIIPairs n,
      (((p.1 : ℝ) ^ d1) * (gInt.getD p.1 0 : ℝ)) * (((p.2 : ℝ) ^ d2) * (gInt.getD p.2 0 : ℝ))
  have hT_eq : ∀ d1 d2 : ℕ, (blk6_TSpec d1 d2 v : ℝ) = T d1 d2 := by
    intro d1 d2
    have hsub : 1199 - v = n := by omega
    simp only [blk6_TSpec, hsub, T]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [blk6_fVec_getD, blk6_fVec_getD]
    push_cast
    rfl
  have hT_comm : ∀ d1 d2 : ℕ, T d1 d2 = T d2 d1 := by
    intro d1 d2
    rw [← hT_eq d1 d2, ← hT_eq d2 d1]
    exact_mod_cast blk6_TSpec_comm d1 d2 v
  let α0 : ℝ := (x0 : ℝ)
  let α1 : ℝ := (x1p : ℝ) - (x1n : ℝ)
  let α2 : ℝ := -(x2n : ℝ)
  let α3 : ℝ := 1
  let β0 : ℝ := (y0 : ℝ)
  let β1 : ℝ := (y1p : ℝ) - (y1n : ℝ)
  let β2 : ℝ := -(y2n : ℝ)
  let β3 : ℝ := 1
  have h16 :
      C 0 0 + C 0 1 + C 0 2 + C 0 3 + C 1 1 + C 1 2 + C 1 3 + C 2 2 + C 2 3 + C 3 3 =
      α0 * β0 * T 0 0 + α0 * β1 * T 0 1 + α0 * β2 * T 0 2 + α0 * β3 * T 0 3 +
      α1 * β0 * T 1 0 + α1 * β1 * T 1 1 + α1 * β2 * T 1 2 + α1 * β3 * T 1 3 +
      α2 * β0 * T 2 0 + α2 * β1 * T 2 1 + α2 * β2 * T 2 2 + α2 * β3 * T 2 3 +
      α3 * β0 * T 3 0 + α3 * β1 * T 3 1 + α3 * β2 * T 3 2 + α3 * β3 * T 3 3 := by
    simp only [C, hT_eq, blk6_coeffDiff, coeffOne, α0, α1, α2, α3, β0, β1, β2, β3,
      Nat.add_eq, Nat.mul_eq]
    rw [hT_comm 1 0, hT_comm 2 0, hT_comm 3 0, hT_comm 2 1, hT_comm 3 1, hT_comm 3 2]
    push_cast
    ring
  rw [h16]
  simp only [T, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  simp only [P, Q, α0, α1, α2, α3, β0, β1, β2, β3]
  ring

private lemma blk6_cube_le_lin (u : ℕ) (hu : u ≤ 1199) :
    u * (u * u) ≤ 186700000 + 1555000 * u := by
  have hu2 : u * u ≤ 1555000 := by nlinarith only [hu]
  have hu3 : u * (u * u) ≤ u * 1555000 := Nat.mul_le_mul_left u hu2
  omega

private lemma blk6_hPolyNat_expand (n i : ℕ) (hni : n + i < 1200) :
    let v := 1199 - n
    (hPolyNat (n + i) : ℝ) =
      (blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - 1555000) * (i : ℝ) -
        (blk6_a2n v : ℝ) * (i : ℝ) ^ 2 + (i : ℝ) ^ 3 := by
  intro v
  set u := 1199 - (n + i)
  have hv_le : v ≤ 1199 := by omega
  have hu_le : u ≤ 1199 := by omega
  have hi_le : i ≤ v := by omega
  have hu_eq : u = v - i := by omega
  have hcu : u * (u * u) ≤ 186700000 + 1555000 * u := blk6_cube_le_lin u hu_le
  have hcv : v * (v * v) ≤ 186700000 + 1555000 * v := blk6_cube_le_lin v hv_le
  have hh : (hPolyNat (n + i) : ℝ) =
      (186700000 : ℝ) + 1555000 * (u : ℝ) - (u : ℝ) * ((u : ℝ) * (u : ℝ)) := by
    change ((186700000 + 1555000 * u - u * (u * u) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hcu]
    push_cast
    ring
  have ha0 : (blk6_a0 v : ℝ) =
      (186700000 : ℝ) + 1555000 * (v : ℝ) - (v : ℝ) * ((v : ℝ) * (v : ℝ)) := by
    change ((186700000 + 1555000 * v - v * (v * v) : ℕ) : ℝ) = _
    rw [Nat.cast_sub hcv]
    push_cast
    ring
  have huR : (u : ℝ) = (v : ℝ) - (i : ℝ) := by
    rw [hu_eq, Nat.cast_sub hi_le]
  have ha1p : (blk6_a1p v : ℝ) = 3 * ((v : ℝ) * (v : ℝ)) := by
    change ((3 * (v * v) : ℕ) : ℝ) = _; push_cast; ring
  have ha2n : (blk6_a2n v : ℝ) = 3 * (v : ℝ) := by
    change ((3 * v : ℕ) : ℝ) = _; push_cast; ring
  rw [hh, ha0, ha1p, ha2n, huR]
  ring

private lemma blk6_ten_factor (f0 f1 f2 t : ℕ → ℕ → ℝ) (w0 w1 w2 : ℝ) :
    let D : ℕ → ℕ → ℝ := fun d1 d2 =>
      (2 * t d1 d2) * (f0 d1 d2 * w0 + f1 d1 d2 * w1 + f2 d1 d2 * w2)
    D 0 0 + D 0 1 + D 0 2 + D 0 3 + D 1 1 + D 1 2 + D 1 3 + D 2 2 + D 2 3 + D 3 3 =
      2 *
        ((f0 0 0 * t 0 0 + f0 0 1 * t 0 1 + f0 0 2 * t 0 2 + f0 0 3 * t 0 3 +
          f0 1 1 * t 1 1 + f0 1 2 * t 1 2 + f0 1 3 * t 1 3 + f0 2 2 * t 2 2 +
          f0 2 3 * t 2 3 + f0 3 3 * t 3 3) * w0 +
         (f1 0 0 * t 0 0 + f1 0 1 * t 0 1 + f1 0 2 * t 0 2 + f1 0 3 * t 0 3 +
          f1 1 1 * t 1 1 + f1 1 2 * t 1 2 + f1 1 3 * t 1 3 + f1 2 2 * t 2 2 +
          f1 2 3 * t 2 3 + f1 3 3 * t 3 3) * w1 +
         (f2 0 0 * t 0 0 + f2 0 1 * t 0 1 + f2 0 2 * t 0 2 + f2 0 3 * t 0 3 +
          f2 1 1 * t 1 1 + f2 1 2 * t 1 2 + f2 1 3 * t 1 3 + f2 2 2 * t 2 2 +
          f2 2 3 * t 2 3 + f2 3 3 * t 3 3) * w2) := by
  dsimp only
  ring

private lemma blk6_rowSum_identity_gen (b0 b1 b2 : List ℕ) (n : ℕ) (hn : n < 1199) :
    let v := 1199 - n
    let D : ℕ → ℕ → ℝ := fun d1 d2 =>
      blk6_dotRowDiff d1 d2 v (blk6_TSpec d1 d2 v)
        (b0.getD n 0) (b1.getD n 0) (b2.getD n 0)
    D 0 0 + D 0 1 + D 0 2 + D 0 3 + D 1 1 + D 1 2 + D 1 3 + D 2 2 + D 2 3 + D 3 3 =
      2 * (rowSaa n * (b0.getD n 0 : ℝ) +
           rowSab n * (b1.getD n 0 : ℝ) +
           rowSbb n * (b2.getD n 0 : ℝ)) := by
  intro v D
  have hmem : ∀ p ∈ optIIPairs n, p.1 < v ∧ p.2 < v := by
    intro p hp
    rw [blk6_optIIPairs_eq] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [N_bin] at hp
    omega
  have hPa : ∀ p ∈ optIIPairs n,
      (hPolyNat (n + p.1) : ℝ) =
        (blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - 1555000) * (p.1 : ℝ) -
          (blk6_a2n v : ℝ) * (p.1 : ℝ) ^ 2 + (p.1 : ℝ) ^ 3 := by
    intro p hp
    have hlt := (hmem p hp).1
    exact blk6_hPolyNat_expand n p.1 (by omega)
  have hQa : ∀ p ∈ optIIPairs n,
      (hPolyNat (n + p.2) : ℝ) =
        (blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - 1555000) * (p.2 : ℝ) -
          (blk6_a2n v : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3 := by
    intro p hp
    have hlt := (hmem p hp).2
    exact blk6_hPolyNat_expand n p.2 (by omega)
  have hPb : ∀ p ∈ optIIPairs n,
      (hPolyNat (n + 1 + p.1) : ℝ) =
        (blk6_a0 (v - 1) : ℝ) + ((blk6_a1p (v - 1) : ℝ) - 1555000) * (p.1 : ℝ) -
          (blk6_a2n (v - 1) : ℝ) * (p.1 : ℝ) ^ 2 + (p.1 : ℝ) ^ 3 := by
    intro p hp
    have hlt := (hmem p hp).1
    have h := blk6_hPolyNat_expand (n + 1) p.1 (by omega)
    have hv1 : 1199 - (n + 1) = v - 1 := by omega
    simpa only [hv1] using h
  have hQb : ∀ p ∈ optIIPairs n,
      (hPolyNat (n + 1 + p.2) : ℝ) =
        (blk6_a0 (v - 1) : ℝ) + ((blk6_a1p (v - 1) : ℝ) - 1555000) * (p.2 : ℝ) -
          (blk6_a2n (v - 1) : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3 := by
    intro p hp
    have hlt := (hmem p hp).2
    have h := blk6_hPolyNat_expand (n + 1) p.2 (by omega)
    have hv1 : 1199 - (n + 1) = v - 1 := by omega
    simpa only [hv1] using h
  have hSaa := blk6_poly_pair_sum n hn
    (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
    (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
  have hSab := blk6_poly_pair_sum n hn
    (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
    (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
  have hSbb := blk6_poly_pair_sum n hn
    (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
    (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
  have hSaa' :
      (∑ p ∈ optIIPairs n,
        (((blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.1 : ℝ) -
            (blk6_a2n v : ℝ) * (p.1 : ℝ) ^ 2 + (p.1 : ℝ) ^ 3) * (gInt.getD p.1 0 : ℝ)) *
        (((blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.2 : ℝ) -
            (blk6_a2n v : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3) * (gInt.getD p.2 0 : ℝ))) =
      rowSaa n := by
    unfold rowSaa
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [hPa p hp, hQa p hp]
    norm_num
  have hSab' :
      (∑ p ∈ optIIPairs n,
        (((blk6_a0 v : ℝ) + ((blk6_a1p v : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.1 : ℝ) -
            (blk6_a2n v : ℝ) * (p.1 : ℝ) ^ 2 + (p.1 : ℝ) ^ 3) * (gInt.getD p.1 0 : ℝ)) *
        (((blk6_a0 (v - 1) : ℝ) + ((blk6_a1p (v - 1) : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.2 : ℝ) -
            (blk6_a2n (v - 1) : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3) * (gInt.getD p.2 0 : ℝ))) =
      rowSab n := by
    unfold rowSab
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [hPa p hp, hQb p hp]
    norm_num
  have hSbb' :
      (∑ p ∈ optIIPairs n,
        (((blk6_a0 (v - 1) : ℝ) + ((blk6_a1p (v - 1) : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.1 : ℝ) -
            (blk6_a2n (v - 1) : ℝ) * (p.1 : ℝ) ^ 2 + (p.1 : ℝ) ^ 3) * (gInt.getD p.1 0 : ℝ)) *
        (((blk6_a0 (v - 1) : ℝ) + ((blk6_a1p (v - 1) : ℝ) - ((1555000 : ℕ) : ℝ)) * (p.2 : ℝ) -
            (blk6_a2n (v - 1) : ℝ) * (p.2 : ℝ) ^ 2 + (p.2 : ℝ) ^ 3) * (gInt.getD p.2 0 : ℝ))) =
      rowSbb n := by
    unfold rowSbb
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [hPb p hp, hQb p hp]
    norm_num
  dsimp only at hSaa hSab hSbb
  rw [hSaa'] at hSaa
  rw [hSab'] at hSab
  rw [hSbb'] at hSbb
  have hfactor := blk6_ten_factor
    (fun d1 d2 => blk6_coeffDiff d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
      (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v))
    (fun d1 d2 => blk6_coeffDiff d1 d2 (blk6_a0 v) (blk6_a1p v) 1555000 (blk6_a2n v)
      (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1)))
    (fun d1 d2 => blk6_coeffDiff d1 d2 (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1))
      (blk6_a0 (v - 1)) (blk6_a1p (v - 1)) 1555000 (blk6_a2n (v - 1)))
    (fun d1 d2 => (blk6_TSpec d1 d2 v : ℝ))
    (b0.getD n 0 : ℝ) (b1.getD n 0 : ℝ) (b2.getD n 0 : ℝ)
  dsimp only at hfactor
  rw [hSaa, hSab, hSbb] at hfactor
  exact hfactor

private def blk6_offAllPairsGen (b0 b1 b2 : List ℕ) : ℕ × ℕ :=
  let w0r := (b0.take 1199).reverse
  let w1r := (b1.take 1199).reverse
  let w2r := (b2.take 1199).reverse
  let go (d1 d2 : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
    let (p, n) := dotPairLoop d1 d2 1 (buildTList d1 d2) w0r w1r w2r 0 0
    (Nat.add acc.1 p, Nat.add acc.2 n)
  let acc := go 0 0 (0, 0)
  let acc := go 0 1 acc
  let acc := go 0 2 acc
  let acc := go 0 3 acc
  let acc := go 1 1 acc
  let acc := go 1 2 acc
  let acc := go 1 3 acc
  let acc := go 2 2 acc
  let acc := go 2 3 acc
  go 3 3 acc

private lemma blk6_ten_pairs_diff (f : ℕ → ℕ → ℕ × ℕ) :
    let go (d1 d2 : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
      let (p, n) := f d1 d2
      (Nat.add acc.1 p, Nat.add acc.2 n)
    let acc := go 0 0 (0, 0)
    let acc := go 0 1 acc
    let acc := go 0 2 acc
    let acc := go 0 3 acc
    let acc := go 1 1 acc
    let acc := go 1 2 acc
    let acc := go 1 3 acc
    let acc := go 2 2 acc
    let acc := go 2 3 acc
    let acc := go 3 3 acc
    ((acc.1 : ℝ) - (acc.2 : ℝ)) =
      (((f 0 0).1 : ℝ) - ((f 0 0).2 : ℝ)) +
      (((f 0 1).1 : ℝ) - ((f 0 1).2 : ℝ)) +
      (((f 0 2).1 : ℝ) - ((f 0 2).2 : ℝ)) +
      (((f 0 3).1 : ℝ) - ((f 0 3).2 : ℝ)) +
      (((f 1 1).1 : ℝ) - ((f 1 1).2 : ℝ)) +
      (((f 1 2).1 : ℝ) - ((f 1 2).2 : ℝ)) +
      (((f 1 3).1 : ℝ) - ((f 1 3).2 : ℝ)) +
      (((f 2 2).1 : ℝ) - ((f 2 2).2 : ℝ)) +
      (((f 2 3).1 : ℝ) - ((f 2 3).2 : ℝ)) +
      (((f 3 3).1 : ℝ) - ((f 3 3).2 : ℝ)) := by
  dsimp only
  simp only [Nat.add_eq]
  push_cast
  ring

private lemma blk6_offAllPairsGen_diff (b0 b1 b2 : List ℕ)
    (hb0 : b0.length = 1200) (hb1 : b1.length = 1200) (hb2 : b2.length = 1200) :
    (((blk6_offAllPairsGen b0 b1 b2).1 : ℝ) - ((blk6_offAllPairsGen b0 b1 b2).2 : ℝ)) =
      2 * ∑ n ∈ Finset.range N_bin,
        (rowSaa n * (b0.getD n 0 : ℝ) +
         rowSab n * (b1.getD n 0 : ℝ) +
         rowSbb n * (b2.getD n 0 : ℝ)) := by
  set w0r := (b0.take 1199).reverse
  set w1r := (b1.take 1199).reverse
  set w2r := (b2.take 1199).reverse
  have hr0 : w0r.length = 1199 := by
    simp only [w0r, List.length_reverse, List.length_take, hb0]; omega
  have hr1 : w1r.length = 1199 := by
    simp only [w1r, List.length_reverse, List.length_take, hb1]; omega
  have hr2 : w2r.length = 1199 := by
    simp only [w2r, List.length_reverse, List.length_take, hb2]; omega
  let S : ℕ → ℕ → ℝ := fun d1 d2 =>
    ∑ k ∈ Finset.range 1199,
      blk6_dotRowDiff d1 d2 (1 + k) (blk6_TSpec d1 d2 (k + 1))
        (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0)
  have hpair : ∀ d1 d2 : ℕ, d1 ≤ 3 → d2 ≤ 3 →
      ((dotPairLoop d1 d2 1 (buildTList d1 d2) w0r w1r w2r 0 0).1 : ℝ) -
      ((dotPairLoop d1 d2 1 (buildTList d1 d2) w0r w1r w2r 0 0).2 : ℝ) = S d1 d2 := by
    intro d1 d2 hd1 hd2
    have ht : w0r.length ≤ (buildTList d1 d2).length := by
      rw [hr0, blk6_buildTList_length]; omega
    rw [blk6_dotPairLoop_diff d1 d2 1 (buildTList d1 d2) w0r w1r w2r ht
      (by rw [hr1, hr0]) (by rw [hr2, hr0]) 0 0, hr0]
    simp only [Nat.cast_zero, sub_self, zero_add, S]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    rw [blk6_buildTList_getD d1 d2 hd1 hd2 k hk]
    rw [blk6_getD_take_reverse b0 1199 k (by omega) hk]
    rw [blk6_getD_take_reverse b1 1199 k (by omega) hk]
    rw [blk6_getD_take_reverse b2 1199 k (by omega) hk]
  have hdecomp :
      (((blk6_offAllPairsGen b0 b1 b2).1 : ℝ) - ((blk6_offAllPairsGen b0 b1 b2).2 : ℝ)) =
        S 0 0 + S 0 1 + S 0 2 + S 0 3 + S 1 1 + S 1 2 + S 1 3 + S 2 2 + S 2 3 + S 3 3 := by
    have hten := blk6_ten_pairs_diff
      (fun d1 d2 => dotPairLoop d1 d2 1 (buildTList d1 d2) w0r w1r w2r 0 0)
    have hoff :
        (((blk6_offAllPairsGen b0 b1 b2).1 : ℝ) - ((blk6_offAllPairsGen b0 b1 b2).2 : ℝ)) =
        (((dotPairLoop 0 0 1 (buildTList 0 0) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 0 0 1 (buildTList 0 0) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 0 1 1 (buildTList 0 1) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 0 1 1 (buildTList 0 1) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 0 2 1 (buildTList 0 2) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 0 2 1 (buildTList 0 2) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 0 3 1 (buildTList 0 3) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 0 3 1 (buildTList 0 3) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 1 1 1 (buildTList 1 1) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 1 1 1 (buildTList 1 1) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 1 2 1 (buildTList 1 2) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 1 2 1 (buildTList 1 2) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 1 3 1 (buildTList 1 3) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 1 3 1 (buildTList 1 3) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 2 2 1 (buildTList 2 2) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 2 2 1 (buildTList 2 2) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 2 3 1 (buildTList 2 3) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 2 3 1 (buildTList 2 3) w0r w1r w2r 0 0).2 : ℝ)) +
        (((dotPairLoop 3 3 1 (buildTList 3 3) w0r w1r w2r 0 0).1 : ℝ) -
          ((dotPairLoop 3 3 1 (buildTList 3 3) w0r w1r w2r 0 0).2 : ℝ)) := by
      rw [blk6_offAllPairsGen]
      exact hten
    refine hoff.trans ?_
    rw [hpair 0 0 (by omega) (by omega), hpair 0 1 (by omega) (by omega),
      hpair 0 2 (by omega) (by omega), hpair 0 3 (by omega) (by omega),
      hpair 1 1 (by omega) (by omega), hpair 1 2 (by omega) (by omega),
      hpair 1 3 (by omega) (by omega), hpair 2 2 (by omega) (by omega),
      hpair 2 3 (by omega) (by omega), hpair 3 3 (by omega) (by omega)]
  refine hdecomp.trans ?_
  simp only [S, ← Finset.sum_add_distrib]
  have hterm :
      ∑ k ∈ Finset.range 1199,
        (blk6_dotRowDiff 0 0 (1 + k) (blk6_TSpec 0 0 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 0 1 (1 + k) (blk6_TSpec 0 1 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 0 2 (1 + k) (blk6_TSpec 0 2 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 0 3 (1 + k) (blk6_TSpec 0 3 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 1 1 (1 + k) (blk6_TSpec 1 1 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 1 2 (1 + k) (blk6_TSpec 1 2 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 1 3 (1 + k) (blk6_TSpec 1 3 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 2 2 (1 + k) (blk6_TSpec 2 2 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 2 3 (1 + k) (blk6_TSpec 2 3 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0) +
         blk6_dotRowDiff 3 3 (1 + k) (blk6_TSpec 3 3 (k + 1))
            (b0.getD (1198 - k) 0) (b1.getD (1198 - k) 0) (b2.getD (1198 - k) 0)) =
      ∑ k ∈ Finset.range 1199,
        2 * (rowSaa (1198 - k) * (b0.getD (1198 - k) 0 : ℝ) +
             rowSab (1198 - k) * (b1.getD (1198 - k) 0 : ℝ) +
             rowSbb (1198 - k) * (b2.getD (1198 - k) 0 : ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hrow := blk6_rowSum_identity_gen b0 b1 b2 (1198 - k) (by omega)
    have hv1 : 1199 - (1198 - k) = 1 + k := by omega
    dsimp only at hrow
    rw [hv1] at hrow
    have hk_eq : 1 + k = k + 1 := by omega
    simpa only [hk_eq] using hrow
  rw [hterm, ← Finset.mul_sum]
  apply congrArg (2 * ·)
  have href := Finset.sum_range_reflect
    (fun n => rowSaa n * (b0.getD n 0 : ℝ) +
      rowSab n * (b1.getD n 0 : ℝ) + rowSbb n * (b2.getD n 0 : ℝ)) 1199
  rw [href]
  have hlast : optIIPairs 1199 = ∅ := by
    rw [blk6_optIIPairs_eq]
    simp [N_bin]
  have h1199_aa : rowSaa 1199 = 0 := by simp [rowSaa, hlast]
  have h1199_ab : rowSab 1199 = 0 := by simp [rowSab, hlast]
  have h1199_bb : rowSbb 1199 = 0 := by simp [rowSbb, hlast]
  have h1199 :
      rowSaa 1199 * (b0.getD 1199 0 : ℝ) +
      rowSab 1199 * (b1.getD 1199 0 : ℝ) +
      rowSbb 1199 * (b2.getD 1199 0 : ℝ) = 0 := by
    rw [h1199_aa, h1199_ab, h1199_bb]
    ring
  have hN : N_bin = 1199 + 1 := rfl
  conv_rhs => rw [hN, Finset.sum_range_succ, h1199, add_zero]

/-! ### Part 5: Separate kernel evaluations and continuous-scale comparisons -/

set_option maxRecDepth 8000 in
private lemma blk6_sumDen_val :
    sumDenLoop hInt W49_0_hi 0 =
      27876702872992914616461380561492834476351064117705459887006443 := by
  decide +kernel

set_option maxRecDepth 8000 in
private lemma blk6_sumDiag_val :
    sumDiagLoop 0 hInt W49_0_lo W49_1mw_lo 0 =
      12126727010485795253736344977847530368357674804986304283220207415 := by
  decide +kernel

set_option maxRecDepth 8000 in
private lemma blk6_offAllPairs_eq :
    blk6_offAllPairsGen W48_b0 W48_b1 W48_b2 =
      (9318252037622579539886493943784769754884634561117221680554803168,
       4122647579116120344988428313795107751799557565951668168984099934) := by
  decide +kernel

private lemma blk6_offDiff_cast_aux {p p' : ℕ × ℕ} (hp : p = p') (hle : p'.2 ≤ p'.1) :
    ((4900 * (p.1 - p.2) : ℕ) : ℝ) = 4900 * ((p.1 : ℝ) - (p.2 : ℝ)) := by
  rw [hp, Nat.cast_mul, Nat.cast_sub hle]
  norm_num

private lemma blk6_nat_ineq_of_eq {a b : ℕ} {p : ℕ × ℕ} {a' b' : ℕ} {p' : ℕ × ℕ}
    (ha : a = a') (hb : b = b') (hp : p = p')
    (hlt : 4001 * (250000 * a') < 1000 * (200 * b' + 4900 * (p'.1 - p'.2))) :
    4001 * (250000 * a) < 1000 * (200 * b + 4900 * (p.1 - p.2)) := by
  rw [ha, hb, hp]
  exact hlt

private lemma blk6_rowSaa_nonneg (n : ℕ) : 0 ≤ rowSaa n := by
  unfold rowSaa
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private lemma blk6_rowSab_nonneg (n : ℕ) : 0 ≤ rowSab n := by
  unfold rowSab
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private lemma blk6_rowSbb_nonneg (n : ℕ) : 0 ≤ rowSbb n := by
  unfold rowSbb
  exact Finset.sum_nonneg (fun _ _ => by positivity)

private lemma blk6_dConv_zero_pos (k : ℕ) : 0 < dConv k 0 := by
  induction k with
  | zero =>
    simp [dConv]
  | succ k ih =>
    have hstep : dConv (k + 1) 0 = dConv k 0 * g2Fn 0 := by
      simp [dConv, convSpec]
    rw [hstep]
    have hg0 : 0 < g2Fn 0 := by
      unfold g2Fn
      rw [blk6_gInt_zero]
      norm_num
    exact Nat.mul_pos ih hg0

/-! Abstract real arithmetic helpers guarded by freezeReal so Real.lt never unfolds powers or sums. -/

private lemma blk6_freeze_pos {x : ℝ} (hx : 0 < x) : 0 < freezeReal x := by
  rw [freezeReal_eq]
  exact hx

private lemma blk6_freeze_pow_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < freezeReal (x ^ n) := by
  rw [freezeReal_eq]
  exact pow_pos hx n

private lemma blk6_two_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ n :=
  pow_nonneg (by norm_num) n

private lemma blk6_delta_pow_nonneg (n : ℕ) : (0 : ℝ) ≤ delta_bin ^ n :=
  pow_nonneg (by unfold delta_bin; norm_num) n

private lemma blk6_freeze_mul_pos {a b : ℝ}
    (ha : 0 < freezeReal a) (hb : 0 < freezeReal b) : 0 < freezeReal (a * b) := by
  rw [freezeReal_eq] at ha hb ⊢
  exact mul_pos ha hb

private lemma blk6_freeze_lt_of_lt_le {a b : ℝ}
    (ha : 0 < freezeReal a) (hab : a ≤ b) : 0 < freezeReal b := by
  rw [freezeReal_eq] at ha ⊢
  exact lt_of_lt_of_le ha hab

private lemma blk6_freeze_scale_pos (a b c : ℕ) :
    (0 : ℝ) < freezeReal ((delta_bin ^ a / 4) * ((2 : ℝ) ^ b) / ((2 : ℝ) ^ c)) := by
  rw [freezeReal_eq]
  have hd : (0 : ℝ) < delta_bin := by unfold delta_bin; norm_num
  exact div_pos
    (mul_pos (div_pos (pow_pos hd a) (by norm_num)) (pow_pos (by norm_num) b))
    (pow_pos (by norm_num) c)

private lemma blk6_nonneg_of_mul_freeze_pos {x p : ℝ}
    (hp : 0 < freezeReal p) (h : 0 ≤ x * p) : 0 ≤ x := by
  rw [freezeReal_eq] at hp
  exact nonneg_of_mul_nonneg_left h hp

private lemma blk6_freeze_pos_of_mul_freeze_pos {x p : ℝ}
    (hp : 0 < freezeReal p) (h : 0 < freezeReal (x * p)) : 0 < freezeReal x := by
  rw [freezeReal_eq] at hp h ⊢
  exact pos_of_mul_pos_left h hp.le

private lemma blk6_freeze_nat_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < freezeReal (n : ℝ) := by
  rw [freezeReal_eq]
  exact_mod_cast hn

private lemma blk6_freeze_sq_pos {x : ℝ} (hx : 0 < freezeReal x) : 0 < freezeReal (x ^ 2) := by
  rw [freezeReal_eq] at hx ⊢
  exact sq_pos_of_pos hx

private lemma blk6_scale_le_mul {a b x y p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < freezeReal p) (h : x * p ≤ y * q) :
    (a * b) * x ≤ (a * q / p) * (b * y) := by
  rw [freezeReal_eq] at hp
  have h1 : x ≤ (q / p) * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith only [h]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)
  have heq : (a * b) * ((q / p) * y) = (a * q / p) * (b * y) := by ring
  rwa [heq] at h2

private lemma blk6_scale_ge_mul {a b x y p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < freezeReal p) (h : x * q ≤ y * p) :
    (a * q / p) * (b * x) ≤ (a * b) * y := by
  rw [freezeReal_eq] at hp
  have h1 : (q / p) * x ≤ y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [h]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)
  have heq : (a * b) * ((q / p) * x) = (a * q / p) * (b * x) := by ring
  rwa [heq] at h2

private lemma blk6_scale_ge_mul2 {a b c x y p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 < freezeReal p) (h : x * q ≤ y * p) :
    (a * q / p) * (b * (c * x)) ≤ (a * (b * c)) * y := by
  have hmain := blk6_scale_ge_mul ha (mul_nonneg hb hc) hp h
  have hl : (a * q / p) * (b * (c * x)) = (a * q / p) * (b * c * x) := by ring
  rw [hl]
  exact hmain

private lemma blk6_ratio_of_bounds_nat {S Den Diag Off : ℝ} {dN gN oN : ℕ}
    (hS : 0 < freezeReal S)
    (hDen : Den ≤ S * (dN : ℝ)) (hDiag : S * (gN : ℝ) ≤ Diag) (hOff : S * (oN : ℝ) ≤ Off)
    (hnat : 4001 * dN < 1000 * (gN + oN)) :
    (4001 / 1000 : ℝ) * Den < Diag + Off := by
  rw [freezeReal_eq] at hS
  have hcast : ((4001 * dN : ℕ) : ℝ) < ((1000 * (gN + oN) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  have h1 : (4001 / 1000 : ℝ) * (dN : ℝ) < (gN : ℝ) + (oN : ℝ) := by linarith only [hcast]
  have h2 : S * ((4001 / 1000 : ℝ) * (dN : ℝ)) < S * ((gN : ℝ) + (oN : ℝ)) :=
    mul_lt_mul_of_pos_left h1 hS
  linarith only [hDen, hDiag, hOff, h2]

private lemma blk6_DenExact_pos : 0 < DenExact := by
  unfold DenExact
  have hd : (0 : ℝ) < delta_bin := by unfold delta_bin; norm_num
  have hfac : (0 : ℝ) < freezeReal (50 * delta_bin ^ 49) :=
    blk6_freeze_mul_pos (blk6_freeze_pos (by norm_num)) (blk6_freeze_pow_pos hd 49)
  have h2 : (0 : ℝ) < freezeReal ((2 : ℝ) ^ 60) := blk6_freeze_pow_pos (by norm_num) 60
  have h2s : (0 : ℝ) ≤ (2 : ℝ) ^ S48_shift := blk6_two_pow_nonneg S48_shift
  have hsum_pos :
      0 < freezeReal (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) := by
    have hnonneg : ∀ n ∈ Finset.range N_bin, 0 ≤ ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hw := (W_exact_bounds n hn).2.1
      have hlo : (0 : ℝ) ≤ (W49_0_lo.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) :=
        mul_nonneg (Nat.cast_nonneg _) h2s
      have hw0 : 0 ≤ W49Exact0 n := blk6_nonneg_of_mul_freeze_pos h2 (le_trans hlo hw)
      exact mul_nonneg (sq_nonneg _) hw0
    have h24mem : 24 ∈ Finset.range N_bin := by simp [N_bin]
    have h24pos : 0 < freezeReal (((hPolyNat 24 : ℝ) ^ 2) * W49Exact0 24) := by
      have hh24 : 0 < freezeReal (hPolyNat 24 : ℝ) := blk6_freeze_nat_pos (by decide)
      have hmu_nonneg : ∀ m ∈ Finset.range 49, 0 ≤ muBSpline 49 0 m := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hbd := (bspline_moment_bounds.1 m hm).1
        exact blk6_nonneg_of_mul_freeze_pos h2 (le_trans (Nat.cast_nonneg _) hbd)
      have hmu24 : 0 < freezeReal (muBSpline 49 0 24) := by
        have hbd := (bspline_moment_bounds.1 24 (by omega)).1
        have he24 : (0 : ℝ) < freezeReal (e49_0_lo.getD 24 0 : ℝ) :=
          blk6_freeze_nat_pos (by decide)
        exact blk6_freeze_pos_of_mul_freeze_pos h2 (blk6_freeze_lt_of_lt_le he24 hbd)
      have hW24 : 0 < freezeReal (W49Exact0 24) := by
        unfold W49Exact0
        have hterm_nonneg : ∀ m ∈ Finset.range 49,
            0 ≤ if m ≤ 24 then (dConv 49 (24 - m) : ℝ) * muBSpline 49 0 m else 0 := by
          intro m hm
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (hmu_nonneg m hm)
          · exact le_rfl
        have h24in : 24 ∈ Finset.range 49 := by simp
        have hle := Finset.single_le_sum hterm_nonneg h24in
        simp only [le_refl, ↓reduceIte, Nat.sub_self] at hle
        have hd0 : (0 : ℝ) < freezeReal (dConv 49 0 : ℝ) :=
          blk6_freeze_nat_pos (blk6_dConv_zero_pos 49)
        exact blk6_freeze_lt_of_lt_le (blk6_freeze_mul_pos hd0 hmu24) hle
      exact blk6_freeze_mul_pos (blk6_freeze_sq_pos hh24) hW24
    exact blk6_freeze_lt_of_lt_le h24pos (Finset.single_le_sum hnonneg h24mem)
  exact blk6_freeze_mul_pos hfac hsum_pos

private lemma blk6_DenExact_le_gen (ws : List ℕ) (hws : ws.length = 1200)
    (hbd : ∀ n : ℕ, n < N_bin → W49Exact0 n * ((2 : ℝ) ^ 60) ≤ (ws.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift)) :
    DenExact ≤
      ((delta_bin ^ 50 / 4) * ((2 : ℝ) ^ S48_shift) / ((2 : ℝ) ^ 60)) *
        ((250000 * sumDenLoop hInt ws 0 : ℕ) : ℝ) := by
  rw [DenExact, freezeReal_eq, blk6_sumDen_hInt ws hws]
  push_cast
  have hscale :
      50 * delta_bin ^ 49 = (delta_bin ^ 50 / 4) * 250000 := by
    have hd : delta_bin = 1 / 1250 := rfl
    have h50 : delta_bin ^ 50 = delta_bin ^ 49 * delta_bin := pow_succ delta_bin 49
    rw [h50, hd]
    generalize delta_bin ^ 49 = d49
    ring
  rw [hscale]
  have hsum :
      (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * W49Exact0 n) * ((2 : ℝ) ^ 60) ≤
      (∑ n ∈ Finset.range N_bin, ((hPolyNat n : ℝ) ^ 2) * (ws.getD n 0 : ℝ)) *
        ((2 : ℝ) ^ S48_shift) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [Finset.mem_range] at hn
    have hmul := mul_le_mul_of_nonneg_left (hbd n hn) (sq_nonneg (hPolyNat n : ℝ))
    linarith only [hmul]
  exact blk6_scale_le_mul
    (div_nonneg (blk6_delta_pow_nonneg 50) (by norm_num))
    (by norm_num) (blk6_freeze_pow_pos (by norm_num) 60) hsum

private lemma blk6_DiagExact_ge_gen (w0s w1s : List ℕ)
    (h0 : w0s.length = 1200) (h1 : w1s.length = 1200)
    (hbd0 : ∀ n : ℕ, n < N_bin → (w0s.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W49Exact0 n * ((2 : ℝ) ^ 60))
    (hbd1 : ∀ n : ℕ, n < N_bin → (w1s.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W49Exact1mw n * ((2 : ℝ) ^ 60)) :
    ((delta_bin ^ 50 / 4) * ((2 : ℝ) ^ S48_shift) / ((2 : ℝ) ^ 60)) *
        ((200 * sumDiagLoop 0 hInt w0s w1s 0 : ℕ) : ℝ) ≤
      DiagExact := by
  rw [DiagExact, freezeReal_eq, blk6_sumDiag_hInt w0s w1s h0 h1]
  push_cast
  have hscale : 50 * delta_bin ^ 50 = (delta_bin ^ 50 / 4) * 200 := by
    generalize delta_bin ^ 50 = d50
    ring
  rw [hscale]
  have hsum :
      (∑ n ∈ Finset.range N_bin,
        ((hPolyNat n : ℝ) ^ 2) *
          (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * (w0s.getD n 0 : ℝ) +
            (w1s.getD n 0 : ℝ))) * ((2 : ℝ) ^ S48_shift) ≤
      (∑ n ∈ Finset.range N_bin,
        ((hPolyNat n : ℝ) ^ 2) *
          (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n)) *
        ((2 : ℝ) ^ 60) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [Finset.mem_range] at hn
    have hcoeff : (0 : ℝ) ≤ ((N_bin + m0_bin - n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlin :
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * (w0s.getD n 0 : ℝ) +
          (w1s.getD n 0 : ℝ)) * ((2 : ℝ) ^ S48_shift) ≤
        (((N_bin + m0_bin - n - 1 : ℕ) : ℝ) * W49Exact0 n + W49Exact1mw n) *
          ((2 : ℝ) ^ 60) := by
      have hm := mul_le_mul_of_nonneg_left (hbd0 n hn) hcoeff
      linarith only [hm, hbd1 n hn]
    have hmul := mul_le_mul_of_nonneg_left hlin (sq_nonneg (hPolyNat n : ℝ))
    linarith only [hmul]
  exact blk6_scale_ge_mul
    (div_nonneg (blk6_delta_pow_nonneg 50) (by norm_num))
    (by norm_num) (blk6_freeze_pow_pos (by norm_num) 60) hsum

private lemma blk6_OffExact_ge_gen (b0 b1 b2 : List ℕ)
    (h0 : b0.length = 1200) (h1 : b1.length = 1200) (h2 : b2.length = 1200)
    (hcast : ((4900 * ((blk6_offAllPairsGen b0 b1 b2).1 - (blk6_offAllPairsGen b0 b1 b2).2) : ℕ) : ℝ) =
      4900 * (((blk6_offAllPairsGen b0 b1 b2).1 : ℝ) - ((blk6_offAllPairsGen b0 b1 b2).2 : ℝ)))
    (hbd0 : ∀ n : ℕ, n < N_bin → (b0.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB0 n * ((2 : ℝ) ^ 60))
    (hbd1 : ∀ n : ℕ, n < N_bin → (b1.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB1 n * ((2 : ℝ) ^ 60))
    (hbd2 : ∀ n : ℕ, n < N_bin → (b2.getD n 0 : ℝ) * ((2 : ℝ) ^ S48_shift) ≤ W48ExactB2 n * ((2 : ℝ) ^ 60)) :
    ((delta_bin ^ 50 / 4) * ((2 : ℝ) ^ S48_shift) / ((2 : ℝ) ^ 60)) *
        ((4900 * ((blk6_offAllPairsGen b0 b1 b2).1 - (blk6_offAllPairsGen b0 b1 b2).2) : ℕ) : ℝ) ≤
      OffExact := by
  rw [OffExact, freezeReal_eq, hcast, blk6_offAllPairsGen_diff b0 b1 b2 h0 h1 h2]
  have hscale : 50 * 49 * delta_bin ^ 50 = (delta_bin ^ 50 / 4) * (4900 * 2) := by
    generalize delta_bin ^ 50 = d50
    ring
  rw [hscale]
  have hsum :
      (∑ n ∈ Finset.range N_bin,
        (rowSaa n * (b0.getD n 0 : ℝ) +
         rowSab n * (b1.getD n 0 : ℝ) +
         rowSbb n * (b2.getD n 0 : ℝ))) * ((2 : ℝ) ^ S48_shift) ≤
      (∑ n ∈ Finset.range N_bin,
        (rowSaa n * W48ExactB0 n + rowSab n * W48ExactB1 n + rowSbb n * W48ExactB2 n)) *
        ((2 : ℝ) ^ 60) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro n hn
    rw [Finset.mem_range] at hn
    have hm0 := mul_le_mul_of_nonneg_left (hbd0 n hn) (blk6_rowSaa_nonneg n)
    have hm1 := mul_le_mul_of_nonneg_left (hbd1 n hn) (blk6_rowSab_nonneg n)
    have hm2 := mul_le_mul_of_nonneg_left (hbd2 n hn) (blk6_rowSbb_nonneg n)
    linarith only [hm0, hm1, hm2]
  exact blk6_scale_ge_mul2
    (div_nonneg (blk6_delta_pow_nonneg 50) (by norm_num))
    (by norm_num) (by norm_num) (blk6_freeze_pow_pos (by norm_num) 60) hsum

/-- Final exact continuous-scale variational certificate M_{50, 1/25} > 4001 / 1000. -/
theorem polymath8b_certificate_ratio :
    0 < DenExact ∧ (4001 / 1000 : ℝ) * DenExact < DiagExact + OffExact := by
  refine ⟨blk6_DenExact_pos, ?_⟩
  have hw49hi : W49_0_hi.length = 1200 := by
    rw [W49_0_hi]; exact convKronecker_length 160 1200 U49List e49_0_hi
  have hw49lo : W49_0_lo.length = 1200 := by
    rw [W49_0_lo]; exact convKronecker_length 160 1200 L49List e49_0_lo
  have hw49mw : W49_1mw_lo.length = 1200 := by
    rw [W49_1mw_lo]; exact convKronecker_length 160 1200 L49List e49_1mw_lo
  have hw48b0 : W48_b0.length = 1200 := by
    rw [W48_b0]; exact convKronecker_length 128 1200 L48List e48_b0_lo
  have hw48b1 : W48_b1.length = 1200 := by
    rw [W48_b1]; exact convKronecker_length 128 1200 L48List e48_b1_lo
  have hw48b2 : W48_b2.length = 1200 := by
    rw [W48_b2]; exact convKronecker_length 128 1200 L48List e48_b2_lo
  have hDen := blk6_DenExact_le_gen W49_0_hi hw49hi (fun n hn => (W_exact_bounds n hn).1)
  have hDiag := blk6_DiagExact_ge_gen W49_0_lo W49_1mw_lo hw49lo hw49mw
    (fun n hn => (W_exact_bounds n hn).2.1) (fun n hn => (W_exact_bounds n hn).2.2.1)
  have hcast := blk6_offDiff_cast_aux blk6_offAllPairs_eq (by decide)
  have hOff := blk6_OffExact_ge_gen W48_b0 W48_b1 W48_b2 hw48b0 hw48b1 hw48b2 hcast
    (fun n hn => (W_exact_bounds n hn).2.2.2.1)
    (fun n hn => (W_exact_bounds n hn).2.2.2.2.1)
    (fun n hn => (W_exact_bounds n hn).2.2.2.2.2)
  have hnat := blk6_nat_ineq_of_eq blk6_sumDen_val blk6_sumDiag_val blk6_offAllPairs_eq (by decide)
  exact blk6_ratio_of_bounds_nat
    (blk6_freeze_scale_pos 50 S48_shift 60) hDen hDiag hOff hnat

end
end Polymath246

