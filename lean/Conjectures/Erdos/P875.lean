import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
ERDOS PROBLEM 875: ADMISSIBLE SEQUENCE WITH POLYNOMIAL GAPS BELOW 3 + 2 * SQRT 2.

MATHEMATICAL ATTRIBUTION:
BASED ON SECTION 6 OF WILL HOWE, GRANT HUFFMAN, JENSEN KOHLMEYER, AND LIAM KRUER,
SHARP GROWTH AND GAP EXPONENTS FOR ADMISSIBLE SEQUENCES,
HEXAGON:2611.00581V1, NOV 17, 2026, CC BY 4.0.

ORIGINAL CLEAN-ROOM FORMALIZATION WRITTEN FROM SCRATCH USING A PURE-NAT
INTEGER-EXPONENT SPECIALIZATION (S = 2, T = 4, C = 600, EXPONENT C_GAP = 5 < 3 + 2 * SQRT 2)
WITH SPLIT MONOTONE INTEGER-DIVISION ROW INDICES AND DYADIC CUBIC BUCKET COUNTING.
-/

namespace ErdosP875Proof

private structure Stage where
  seq : List ℕ
  B : ℕ
  h : ℕ
  d : ℕ

private def stageC : ℕ := 600

private def stepK (N d : ℕ) : ℕ :=
  d * ((16 * N ^ 2 + d - 1) / d)

private def stepk (N : ℕ) : ℕ :=
  stageC * N ^ 4

private def stepBigR (N d : ℕ) : ℕ :=
  (64 * (stepk N) ^ 2 + stepK N d - 1) / stepK N d

private def stepH (N d : ℕ) : ℕ :=
  stepBigR N d - stepk N - N ^ 3

private def rowIdx (N d i : ℕ) : ℕ :=
  i ^ 3 / N ^ 3 + stepH N d * i ^ 7 / (N ^ 2) ^ 7

private def rowPos (N d i : ℕ) : ℕ :=
  ((Finset.range i).filter (fun a => rowIdx N d a = rowIdx N d i)).card

private def fillerFn (st : Stage) (i : ℕ) : ℕ :=
  st.B + (st.B * stepK st.seq.length st.d) * rowIdx st.seq.length st.d i +
    st.h * rowPos st.seq.length st.d i

private def denseFn (st : Stage) (t : ℕ) : ℕ :=
  st.B + (st.B * stepK st.seq.length st.d) *
    (stepBigR st.seq.length st.d - stepk st.seq.length + t)

private def stepFillers (st : Stage) : List ℕ :=
  (List.range (st.seq.length ^ 2)).map (fillerFn st)

private def stepDense (st : Stage) : List ℕ :=
  (List.range (stepk st.seq.length)).map (denseFn st)

private def stepNext (st : Stage) : Stage :=
  { seq := (st.seq ++ stepFillers st) ++ stepDense st
    B := st.B + (st.B * stepK st.seq.length st.d) * stepBigR st.seq.length st.d
    h := st.B * stepK st.seq.length st.d
    d := stepK st.seq.length st.d }

private def baseStage : Stage :=
  { seq := [46, 47]
    B := 48
    h := 1
    d := 1 }

private def stage (m : ℕ) : Stage :=
  Nat.rec baseStage (fun _ st => stepNext st) m

private def defect (st : Stage) : ℕ :=
  (st.seq.map (fun a => st.B - a)).sum

private lemma stepFillers_length (st : Stage) :
    (stepFillers st).length = st.seq.length ^ 2 := by
  simp [stepFillers]

private lemma stepDense_length (st : Stage) :
    (stepDense st).length = stepk st.seq.length := by
  simp [stepDense]

private lemma stepNext_length (st : Stage) :
    (stepNext st).seq.length = st.seq.length + st.seq.length ^ 2 + stepk st.seq.length := by
  simp only [stepNext, List.length_append, stepFillers_length, stepDense_length]

private lemma getElem_idx_eq {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma getElem_append3_left {α : Type*} (a b c : List α) (i : ℕ)
    (hi : i < a.length) (h : i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[i]'h = a[i]'hi := by
  have hab : i < (a ++ b).length := by rw [List.length_append]; omega
  rw [List.getElem_append_left hab, List.getElem_append_left hi]

private lemma getElem_append3_mid {α : Type*} (a b c : List α) (i : ℕ)
    (hi : i < b.length) (h : a.length + i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[a.length + i]'h = b[i]'hi := by
  have hab : a.length + i < (a ++ b).length := by rw [List.length_append]; omega
  rw [List.getElem_append_left hab, List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private lemma getElem_append3_right {α : Type*} (a b c : List α) (i : ℕ)
    (hi : i < c.length) (h : a.length + b.length + i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[a.length + b.length + i]'h = c[i]'hi := by
  have hge : (a ++ b).length ≤ a.length + b.length + i := by rw [List.length_append]; omega
  rw [List.getElem_append_right hge]
  have hsub : a.length + b.length + i - (a ++ b).length = i := by rw [List.length_append]; omega
  simp only [hsub]

private lemma nat_add_sub_add {a1 a2 b1 b2 : ℕ} (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := by
  omega

private lemma ceil_mul_bounds {x d : ℕ} (hd : 1 ≤ d) :
    x ≤ d * ((x + d - 1) / d) ∧ d * ((x + d - 1) / d) < x + d := by
  have hmod : (x + d - 1) % d < d := Nat.mod_lt _ hd
  have hdiv : d * ((x + d - 1) / d) + (x + d - 1) % d = x + d - 1 := Nat.div_add_mod _ _
  omega

private lemma div_sub_div_mul_le {a b d : ℕ} (hab : b ≤ a) (hd : 0 < d) :
    (a / d - b / d) * d ≤ a - b + d := by
  have ha : a / d * d ≤ a := Nat.div_mul_le_self a d
  have hbmod : b % d < d := Nat.mod_lt b hd
  have hbdiv : d * (b / d) + b % d = b := Nat.div_add_mod b d
  rw [Nat.sub_mul]
  have hb : b < b / d * d + d := by linarith
  omega

private lemma cube_diff_le (i : ℕ) : (i + 1) ^ 3 - i ^ 3 ≤ 3 * (i + 1) ^ 2 := by
  have h : i ^ 3 + 3 * (i + 1) ^ 2 = (i + 1) ^ 3 + (3 * i + 2) := by ring
  omega

private lemma pow7_diff_le (i : ℕ) : (i + 1) ^ 7 - i ^ 7 ≤ 7 * (i + 1) ^ 6 := by
  have h : i ^ 7 + 7 * (i + 1) ^ 6 =
      (i + 1) ^ 7 + (21 * i ^ 5 + 70 * i ^ 4 + 105 * i ^ 3 + 84 * i ^ 2 + 35 * i + 6) := by
    ring
  omega

private lemma cube_lt_pow8 (n : ℕ) : n ^ 3 < 8 ^ n := by
  refine Nat.rec (by norm_num) (fun m ih => ?_) n
  by_cases hm : m = 0
  · subst hm
    norm_num
  · have h1 : m + 1 ≤ 2 * m := by omega
    calc (m + 1) ^ 3
        ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = 8 * m ^ 3 := by ring
      _ < 8 * 8 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ = 8 ^ (m + 1) := by ring

private lemma sum_pow2_rev (n : ℕ) :
    (∑ q ∈ Finset.range n, 2 ^ (n - q)) + 2 = 2 * 2 ^ n := by
  refine Nat.rec (by simp) (fun m ih => ?_) n
  rw [Finset.sum_range_succ]
  have hsub : m + 1 - m = 1 := by omega
  rw [hsub]
  have hshift :
      ∑ q ∈ Finset.range m, 2 ^ (m + 1 - q) =
        2 * ∑ q ∈ Finset.range m, 2 ^ (m - q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqm : q < m := Finset.mem_range.mp hq
    have hexp : m + 1 - q = (m - q) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hshift]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  omega

private lemma sum_Ico_pow8 (f : ℕ → ℕ) (n : ℕ) :
    ∑ m ∈ Finset.Ico 1 (8 ^ n), f m =
      ∑ q ∈ Finset.range n, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), f m := by
  refine Nat.rec (by simp) (fun m ih => ?_) n
  rw [Finset.sum_range_succ, ← ih]
  have h1 : 1 ≤ 8 ^ m := Nat.one_le_pow m 8 (by norm_num)
  have h2 : 8 ^ m ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
  have hunion :
      Finset.Ico 1 (8 ^ (m + 1)) =
        Finset.Ico 1 (8 ^ m) ∪ Finset.Ico (8 ^ m) (8 ^ (m + 1)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 (8 ^ m)) (Finset.Ico (8 ^ m) (8 ^ (m + 1))) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma two_mul_sum_lt_card (S : Finset ℕ) :
    2 * ∑ i ∈ S, (S.filter (· < i)).card = S.card * (S.card - 1) := by
  have hstrong : ∀ k : ℕ, ∀ T : Finset ℕ, T.card = k →
      2 * ∑ i ∈ T, (T.filter (· < i)).card = T.card * (T.card - 1) := by
    intro k
    refine Nat.rec (fun T hT => ?_) (fun m ih T hT => ?_) k
    · rw [Finset.card_eq_zero.mp hT]
      simp
    · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let M := T.max' hne
      have hM : M ∈ T := Finset.max'_mem T hne
      let U := T.erase M
      have hMU : M ∉ U := Finset.notMem_erase M T
      have hTU : insert M U = T := Finset.insert_erase hM
      have hUcard : U.card = m := by
        change (T.erase M).card = m
        rw [Finset.card_erase_of_mem hM, hT]
        omega
      have hsum :
          ∑ i ∈ T, (T.filter (· < i)).card =
            U.card + ∑ i ∈ U, (U.filter (· < i)).card := by
        rw [← hTU, Finset.sum_insert hMU]
        have htop : (insert M U).filter (· < M) = U := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro hx
            rcases hx.1 with rfl | hxU
            · exact (lt_irrefl _ hx.2).elim
            · exact hxU
          · intro hxU
            have hxT : x ∈ T := Finset.mem_of_mem_erase hxU
            have hxne : x ≠ M := (Finset.mem_erase.mp hxU).1
            have hxle : x ≤ M := Finset.le_max' T x hxT
            exact ⟨Or.inr hxU, lt_of_le_of_ne hxle hxne⟩
        rw [htop]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiT : i ∈ T := Finset.mem_of_mem_erase hi
        have hile : i ≤ M := Finset.le_max' T i hiT
        have hfilt : (insert M U).filter (· < i) = U.filter (· < i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro hx
            rcases hx.1 with rfl | hxU
            · omega
            · exact ⟨hxU, hx.2⟩
          · intro hx
            exact ⟨Or.inr hx.1, hx.2⟩
        rw [hfilt]
      have hih : 2 * ∑ i ∈ U, (U.filter (· < i)).card = m * (m - 1) := by
        have := ih U hUcard
        rwa [hUcard] at this
      have hTsucc : T.card = m + 1 := hT
      rw [hsum, hTsucc, hUcard]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      by_cases hm0 : m = 0
      · subst hm0
        simp at hih ⊢
        omega
      · have hmul : m * (m - 1) + 2 * m = (m + 1) * m := by
          have : m = (m - 1) + 1 := by omega
          nlinarith
        linarith
  exact hstrong S.card S rfl

private lemma list_map_sum_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hf : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  refine List.rec (fun _ => by simp) (fun a t ih h => ?_) l hf
  simp only [List.map_cons, List.sum_cons, List.length_cons]
  have ha : f a ≤ M := h a (by simp)
  have ht : (t.map f).sum ≤ t.length * M := ih fun x hx => h x (by simp [hx])
  have hmul : (t.length + 1) * M = M + t.length * M := by ring
  omega

private lemma list_range_map_sum_int (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  refine Nat.rec (by simp) (fun m ih => ?_) n
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    Finset.sum_range_succ, ih]

private lemma abs_sum_mul_le {α : Type*} (S : Finset α) (ε : α → ℤ) (w : α → ℕ)
    (hε : ∀ x ∈ S, |ε x| ≤ 1) :
    |∑ x ∈ S, ε x * (w x : ℤ)| ≤ ((∑ x ∈ S, w x : ℕ) : ℤ) := by
  calc |∑ x ∈ S, ε x * (w x : ℤ)|
      ≤ ∑ x ∈ S, |ε x * (w x : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, (w x : ℤ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have h1 : |ε x| ≤ 1 := hε x hx
        have h2 : (0 : ℤ) ≤ (w x : ℤ) := Int.natCast_nonneg _
        nlinarith
    _ = ((∑ x ∈ S, w x : ℕ) : ℤ) := by rw [Nat.cast_sum]

private lemma int_eq_zero_of_dvd_of_abs_lt {m x : ℤ} (hm : 0 < m) (hdvd : m ∣ x)
    (hlt : |x| < m) : x = 0 := by
  rcases hdvd with ⟨z, rfl⟩
  rw [abs_mul, abs_of_pos hm] at hlt
  have hnn : 0 ≤ |z| := abs_nonneg z
  have hzlt : |z| < 1 := by nlinarith
  have habs0 : |z| = 0 := by omega
  have hz0 : z = 0 := abs_eq_zero.mp habs0
  simp [hz0]

private lemma mono_add_eq_left {f₁ f₂ : ℕ → ℕ} (h₁ : Monotone f₁) (h₂ : Monotone f₂)
    {a b : ℕ} (heq : f₁ a + f₂ a = f₁ b + f₂ b) : f₁ a = f₁ b := by
  rcases le_total a b with hab | hba
  · have := h₁ hab
    have := h₂ hab
    omega
  · have := h₁ hba
    have := h₂ hba
    omega

private lemma step_param_bounds {N B d : ℕ} (hN : 2 ≤ N) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdle : d ≤ N ^ 2) :
    d ∣ stepK N d ∧
    16 * N ^ 2 ≤ stepK N d ∧
    stepK N d < 17 * N ^ 2 ∧
    64 * (stepk N) ^ 2 ≤ stepK N d * stepBigR N d ∧
    stepK N d * stepBigR N d < 64 * (stepk N) ^ 2 + stepK N d ∧
    2 * stepk N < stepBigR N d ∧
    N ^ 3 < stepk N ∧
    N + N ^ 2 ≤ stepk N ∧
    64 * B * (stepk N) ^ 2 ≤ B + (B * stepK N d) * stepBigR N d ∧
    B + (B * stepK N d) * stepBigR N d ≤ 65 * B * (stepk N) ^ 2 := by
  have hdvd : d ∣ stepK N d := ⟨(16 * N ^ 2 + d - 1) / d, rfl⟩
  have hK := ceil_mul_bounds (x := 16 * N ^ 2) hd
  have hKlo : 16 * N ^ 2 ≤ stepK N d := hK.1
  have hKhi : stepK N d < 17 * N ^ 2 := by
    have : stepK N d < 16 * N ^ 2 + d := hK.2
    omega
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have hKpos : 1 ≤ stepK N d := by omega
  have hR := ceil_mul_bounds (x := 64 * (stepk N) ^ 2) hKpos
  have hRlo : 64 * (stepk N) ^ 2 ≤ stepK N d * stepBigR N d := hR.1
  have hRhi : stepK N d * stepBigR N d < 64 * (stepk N) ^ 2 + stepK N d := hR.2
  have hkdef : stepk N = 600 * N ^ 4 := rfl
  have hN4 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
  have hN3_lt_k : N ^ 3 < stepk N := by
    rw [hkdef]
    have : N ^ 4 = N * N ^ 3 := by ring
    have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    nlinarith
  have hNr_le_k : N + N ^ 2 ≤ stepk N := by
    rw [hkdef]
    nlinarith
  have hK_lt_k : stepK N d < stepk N := by
    rw [hkdef]
    nlinarith
  have hkpos : 1 ≤ stepk N := by omega
  have h2k_lt_R : 2 * stepk N < stepBigR N d := by
    have hmul : stepK N d * (2 * stepk N) < stepK N d * stepBigR N d := by
      calc stepK N d * (2 * stepk N)
          ≤ stepk N * (2 * stepk N) := Nat.mul_le_mul_right _ (le_of_lt hK_lt_k)
        _ = 2 * (stepk N) ^ 2 := by ring
        _ < 64 * (stepk N) ^ 2 := by nlinarith
        _ ≤ stepK N d * stepBigR N d := hRlo
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hB'lo : 64 * B * (stepk N) ^ 2 ≤ B + (B * stepK N d) * stepBigR N d := by
    have : B * (64 * (stepk N) ^ 2) ≤ B * (stepK N d * stepBigR N d) :=
      Nat.mul_le_mul_left B hRlo
    linarith [show B * (64 * (stepk N) ^ 2) = 64 * B * (stepk N) ^ 2 by ring,
              show B * (stepK N d * stepBigR N d) = (B * stepK N d) * stepBigR N d by ring]
  have hB'hi : B + (B * stepK N d) * stepBigR N d ≤ 65 * B * (stepk N) ^ 2 := by
    have hK_le_ksq : stepK N d ≤ (stepk N) ^ 2 := by nlinarith
    have h2 : 1 + stepK N d * stepBigR N d ≤ 65 * (stepk N) ^ 2 := by omega
    have h3 : B * (1 + stepK N d * stepBigR N d) ≤ B * (65 * (stepk N) ^ 2) :=
      Nat.mul_le_mul_left B h2
    linarith [show B * (1 + stepK N d * stepBigR N d) = B + (B * stepK N d) * stepBigR N d by ring,
              show B * (65 * (stepk N) ^ 2) = 65 * B * (stepk N) ^ 2 by ring]
  exact ⟨hdvd, hKlo, hKhi, hRlo, hRhi, h2k_lt_R, hN3_lt_k, hNr_le_k, hB'lo, hB'hi⟩

private lemma rowIdx_mono (N d : ℕ) : Monotone (rowIdx N d) := by
  intro a b hab
  unfold rowIdx
  refine Nat.add_le_add ?_ ?_
  · exact Nat.div_le_div_right (Nat.pow_le_pow_left hab 3)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 7))

private lemma rowIdx_zero (N d : ℕ) : rowIdx N d 0 = 0 := by
  simp [rowIdx]

private lemma rowIdx_at_r {N d : ℕ} (hN : 2 ≤ N)
    (hR : stepk N + N ^ 3 ≤ stepBigR N d) :
    rowIdx N d (N ^ 2) = stepBigR N d - stepk N := by
  unfold rowIdx stepH
  have hN3pos : 0 < N ^ 3 := Nat.pow_pos (by omega)
  have hr7pos : 0 < (N ^ 2) ^ 7 := Nat.pow_pos (Nat.pow_pos (by omega))
  have h1 : (N ^ 2) ^ 3 / N ^ 3 = N ^ 3 := by
    rw [show (N ^ 2) ^ 3 = N ^ 3 * N ^ 3 by ring, Nat.mul_div_left _ hN3pos]
  have h2 : (stepBigR N d - stepk N - N ^ 3) * (N ^ 2) ^ 7 / (N ^ 2) ^ 7 =
      stepBigR N d - stepk N - N ^ 3 :=
    Nat.mul_div_left _ hr7pos
  rw [h1, h2]
  omega

private lemma rowIdx_lt_at_r {N d i : ℕ} (hN : 2 ≤ N) (hi : i < N ^ 2)
    (hR : stepk N + N ^ 3 ≤ stepBigR N d) :
    rowIdx N d i < stepBigR N d - stepk N := by
  unfold rowIdx stepH
  have hr7pos : 0 < (N ^ 2) ^ 7 := Nat.pow_pos (Nat.pow_pos (by omega))
  have hcube : i ^ 3 < N ^ 3 * N ^ 3 := by
    calc i ^ 3 < (N ^ 2) ^ 3 := Nat.pow_lt_pow_left hi (by omega)
      _ = N ^ 3 * N ^ 3 := by ring
  have h1 : i ^ 3 / N ^ 3 < N ^ 3 := Nat.div_lt_of_lt_mul hcube
  have h2 : (stepBigR N d - stepk N - N ^ 3) * i ^ 7 / (N ^ 2) ^ 7 ≤
      stepBigR N d - stepk N - N ^ 3 := by
    calc (stepBigR N d - stepk N - N ^ 3) * i ^ 7 / (N ^ 2) ^ 7
        ≤ (stepBigR N d - stepk N - N ^ 3) * (N ^ 2) ^ 7 / (N ^ 2) ^ 7 :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hi) 7))
      _ = stepBigR N d - stepk N - N ^ 3 := Nat.mul_div_left _ hr7pos
  omega

private lemma rowIdx_eq_imp_cube_div_eq {N d a b : ℕ}
    (heq : rowIdx N d a = rowIdx N d b) : a ^ 3 / N ^ 3 = b ^ 3 / N ^ 3 := by
  unfold rowIdx at heq
  exact mono_add_eq_left
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
    (fun _ _ hxy => Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy 7)))
    heq

private def cubeBucket (N m : ℕ) : Finset ℕ :=
  (Finset.range (N ^ 2)).filter (fun i => i ^ 3 / N ^ 3 = m)

private lemma cubeBucket_zero {N : ℕ} (hN : 2 ≤ N) :
    cubeBucket N 0 = Finset.range N := by
  ext i
  simp only [cubeBucket, Finset.mem_filter, Finset.mem_range]
  have hN3pos : 0 < N ^ 3 := Nat.pow_pos (by omega)
  constructor
  · intro h
    have hmod : i ^ 3 % N ^ 3 < N ^ 3 := Nat.mod_lt _ hN3pos
    have hdiv : N ^ 3 * (i ^ 3 / N ^ 3) + i ^ 3 % N ^ 3 = i ^ 3 := Nat.div_add_mod _ _
    rw [h.2, mul_zero, zero_add] at hdiv
    have hlt : i ^ 3 < N ^ 3 := by omega
    exact (Nat.pow_lt_pow_iff_left (by omega : 3 ≠ 0)).mp hlt
  · intro hi
    have hNlt : N < N ^ 2 := by nlinarith
    refine ⟨lt_trans hi hNlt, ?_⟩
    exact Nat.div_eq_of_lt (Nat.pow_lt_pow_left hi (by omega))

private lemma cubeBucket_card_dyadic {N q m : ℕ} (hN : 2 ≤ N) (hm : 8 ^ q ≤ m) :
    3 * 4 ^ q * ((cubeBucket N m).card - 1) < N := by
  by_cases hcard : (cubeBucket N m).card ≤ 1
  · have : (cubeBucket N m).card - 1 = 0 := by omega
    rw [this, mul_zero]
    omega
  · have hne : (cubeBucket N m).Nonempty := Finset.card_pos.mp (by omega)
    let a0 := (cubeBucket N m).min' hne
    let b0 := (cubeBucket N m).max' hne
    have ha0 : a0 ∈ cubeBucket N m := Finset.min'_mem _ hne
    have hb0 : b0 ∈ cubeBucket N m := Finset.max'_mem _ hne
    have hab : a0 ≤ b0 := Finset.min'_le _ b0 hb0
    have hsub : cubeBucket N m ⊆ Finset.Icc a0 b0 := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
    have hcard_le : (cubeBucket N m).card ≤ b0 + 1 - a0 := by
      calc (cubeBucket N m).card ≤ (Finset.Icc a0 b0).card := Finset.card_le_card hsub
        _ = b0 + 1 - a0 := Nat.card_Icc a0 b0
    have hcm1 : (cubeBucket N m).card - 1 ≤ b0 - a0 := by omega
    have hN3pos : 0 < N ^ 3 := Nat.pow_pos (by omega)
    have ha0_div : a0 ^ 3 / N ^ 3 = m := (Finset.mem_filter.mp ha0).2
    have hb0_div : b0 ^ 3 / N ^ 3 = m := (Finset.mem_filter.mp hb0).2
    have ha0_cube : m * N ^ 3 ≤ a0 ^ 3 := by
      rw [← ha0_div]; exact Nat.div_mul_le_self _ _
    have ha0_ge : 2 ^ q * N ≤ a0 := by
      have hpow : (2 ^ q * N) ^ 3 ≤ a0 ^ 3 := by
        calc (2 ^ q * N) ^ 3 = 8 ^ q * N ^ 3 := by
              rw [mul_pow, ← pow_mul, show q * 3 = 3 * q by ring, pow_mul]
              norm_num
          _ ≤ m * N ^ 3 := Nat.mul_le_mul_right _ hm
          _ ≤ a0 ^ 3 := ha0_cube
      exact (Nat.pow_le_pow_iff_left (by omega : 3 ≠ 0)).mp hpow
    have hb0_cube : b0 ^ 3 < a0 ^ 3 + N ^ 3 := by
      have hmod : b0 ^ 3 % N ^ 3 < N ^ 3 := Nat.mod_lt _ hN3pos
      have hdiv : N ^ 3 * (b0 ^ 3 / N ^ 3) + b0 ^ 3 % N ^ 3 = b0 ^ 3 := Nat.div_add_mod _ _
      rw [hb0_div] at hdiv
      linarith
    let δ := b0 - a0
    have hb0_eq : b0 = a0 + δ := (Nat.add_sub_cancel' hab).symm
    have hdiff : 3 * a0 ^ 2 * δ < N ^ 3 := by
      have hexp : b0 ^ 3 = a0 ^ 3 + 3 * a0 ^ 2 * δ + 3 * a0 * δ ^ 2 + δ ^ 3 := by
        rw [hb0_eq]; ring
      linarith [Nat.zero_le (3 * a0 * δ ^ 2), Nat.zero_le (δ ^ 3)]
    have ha0_sq : 4 ^ q * N ^ 2 ≤ a0 ^ 2 := by
      calc 4 ^ q * N ^ 2 = (2 ^ q * N) ^ 2 := by
            rw [mul_pow, ← pow_mul, show q * 2 = 2 * q by ring, pow_mul]
            norm_num
        _ ≤ a0 ^ 2 := Nat.pow_le_pow_left ha0_ge 2
    have hmul_lt : (3 * 4 ^ q * δ) * N ^ 2 < N * N ^ 2 := by
      calc (3 * 4 ^ q * δ) * N ^ 2 = 3 * (4 ^ q * N ^ 2) * δ := by ring
        _ ≤ 3 * a0 ^ 2 * δ :=
            Nat.mul_le_mul_right δ (Nat.mul_le_mul_left 3 ha0_sq)
        _ < N ^ 3 := hdiff
        _ = N * N ^ 2 := by ring
    have hδ : 3 * 4 ^ q * δ < N := Nat.lt_of_mul_lt_mul_right hmul_lt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcm1) hδ

private lemma rowPos_lt_N {N d i : ℕ} (hN : 2 ≤ N) (hi : i < N ^ 2) :
    rowPos N d i < N := by
  set m := i ^ 3 / N ^ 3
  have him : i ∈ cubeBucket N m := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩
  have hsub : (Finset.range i).filter (fun a => rowIdx N d a = rowIdx N d i) ⊆
      (cubeBucket N m).filter (· < i) := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have hai : a < i := Finset.mem_range.mp ha'.1
    have hacube : a ^ 3 / N ^ 3 = m := rowIdx_eq_imp_cube_div_eq ha'.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hai hi),
      hacube⟩, hai⟩
  have hssub : (cubeBucket N m).filter (· < i) ⊂ cubeBucket N m := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have : i ∈ (cubeBucket N m).filter (· < i) := by rw [heq]; exact him
    exact lt_irrefl i (Finset.mem_filter.mp this).2
  have hlt_card : rowPos N d i < (cubeBucket N m).card :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_lt_card hssub)
  have hcard_le : (cubeBucket N m).card ≤ N := by
    by_cases hm0 : m = 0
    · rw [hm0, cubeBucket_zero hN, Finset.card_range]
    · have h1 : 8 ^ 0 ≤ m := by rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr hm0
      have hdy := cubeBucket_card_dyadic (q := 0) hN h1
      simp only [pow_zero, mul_one] at hdy
      omega
  exact lt_of_lt_of_le hlt_card hcard_le

private lemma sum_rowPos_lt {N d : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range (N ^ 2), rowPos N d i < 10 * N ^ 2 := by
  let lCube : ℕ → ℕ := fun i =>
    ((Finset.range i).filter (fun a => a ^ 3 / N ^ 3 = i ^ 3 / N ^ 3)).card
  have hpoint : ∑ i ∈ Finset.range (N ^ 2), rowPos N d i ≤
      ∑ i ∈ Finset.range (N ^ 2), lCube i := by
    refine Finset.sum_le_sum fun i _ => Finset.card_le_card fun a ha => ?_
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha'.1, rowIdx_eq_imp_cube_div_eq ha'.2⟩
  have hmaps : ∀ i ∈ Finset.range (N ^ 2), i ^ 3 / N ^ 3 ∈ Finset.range (N ^ 3) := by
    intro i hi
    have hir : i < N ^ 2 := Finset.mem_range.mp hi
    refine Finset.mem_range.mpr (Nat.div_lt_of_lt_mul ?_)
    calc i ^ 3 < (N ^ 2) ^ 3 := Nat.pow_lt_pow_left hir (by omega)
      _ = N ^ 3 * N ^ 3 := by ring
  have hfib : ∑ i ∈ Finset.range (N ^ 2), lCube i =
      ∑ m ∈ Finset.range (N ^ 3), ∑ i ∈ cubeBucket N m, lCube i :=
    (Finset.sum_fiberwise_of_maps_to hmaps lCube).symm
  have hpair : 2 * ∑ i ∈ Finset.range (N ^ 2), lCube i =
      ∑ m ∈ Finset.range (N ^ 3), (cubeBucket N m).card * ((cubeBucket N m).card - 1) := by
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∑ i ∈ cubeBucket N m, lCube i =
        ∑ i ∈ cubeBucket N m, ((cubeBucket N m).filter (· < i)).card := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_filter.mp hi
      have hir : i < N ^ 2 := Finset.mem_range.mp hi'.1
      have him : i ^ 3 / N ^ 3 = m := hi'.2
      dsimp only [lCube]
      congr 1
      ext a
      simp only [cubeBucket, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ha; exact ⟨⟨lt_trans ha.1 hir, ha.2.trans him⟩, ha.1⟩
      · intro ha; exact ⟨ha.2, ha.1.2.trans him.symm⟩
    rw [hcongr]
    exact two_mul_sum_lt_card (cubeBucket N m)
  let gB : ℕ → ℕ := fun m => (cubeBucket N m).card * ((cubeBucket N m).card - 1)
  have hsplit : Finset.range (N ^ 3) = insert 0 (Finset.Ico 1 (N ^ 3)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    omega
  have h0not : (0 : ℕ) ∉ Finset.Ico 1 (N ^ 3) := by simp
  have hg0 : gB 0 ≤ N ^ 2 := by
    change (cubeBucket N 0).card * ((cubeBucket N 0).card - 1) ≤ N ^ 2
    rw [cubeBucket_zero hN, Finset.card_range]
    have : N - 1 ≤ N := by omega
    calc N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N this
      _ = N ^ 2 := by ring
  have hsub_ico : Finset.Ico 1 (N ^ 3) ⊆ Finset.Ico 1 (8 ^ N) := by
    intro m hm
    simp only [Finset.mem_Ico] at hm ⊢
    exact ⟨hm.1, lt_trans hm.2 (cube_lt_pow8 N)⟩
  have hdy_block : ∀ q : ℕ,
      9 * 2 ^ q * (∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) ≤ 14 * N ^ 2 := by
    intro q
    have hterm : ∀ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)),
        9 * 16 ^ q * gB m ≤ 2 * N ^ 2 := by
      intro m hm
      have hqm : 8 ^ q ≤ m := (Finset.mem_Ico.mp hm).1
      have hbd := le_of_lt (cubeBucket_card_dyadic hN hqm)
      have hsq : 9 * 16 ^ q * ((cubeBucket N m).card - 1) ^ 2 ≤ N ^ 2 := by
        calc 9 * 16 ^ q * ((cubeBucket N m).card - 1) ^ 2
            = (3 * 4 ^ q * ((cubeBucket N m).card - 1)) ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul, show q * 2 = 2 * q by ring, pow_mul]
              norm_num
          _ ≤ N ^ 2 := Nat.pow_le_pow_left hbd 2
      have hbb : gB m ≤ 2 * ((cubeBucket N m).card - 1) ^ 2 := by
        set b := (cubeBucket N m).card
        change b * (b - 1) ≤ 2 * (b - 1) ^ 2
        by_cases hb : b ≤ 1
        · have : b - 1 = 0 := by omega
          simp [this]
        · have : b ≤ 2 * (b - 1) := by omega
          calc b * (b - 1) ≤ 2 * (b - 1) * (b - 1) := Nat.mul_le_mul_right _ this
            _ = 2 * (b - 1) ^ 2 := by ring
      calc 9 * 16 ^ q * gB m
          ≤ 9 * 16 ^ q * (2 * ((cubeBucket N m).card - 1) ^ 2) := Nat.mul_le_mul_left _ hbb
        _ = 2 * (9 * 16 ^ q * ((cubeBucket N m).card - 1) ^ 2) := by ring
        _ ≤ 2 * N ^ 2 := Nat.mul_le_mul_left 2 hsq
    have hsum_bd : 9 * 16 ^ q * (∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) ≤
        (7 * 8 ^ q) * (2 * N ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), 9 * 16 ^ q * gB m
          ≤ ∑ _m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), (2 * N ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (Finset.Ico (8 ^ q) (8 ^ (q + 1))).card * (2 * N ^ 2) := by simp
        _ = (7 * 8 ^ q) * (2 * N ^ 2) := by
            rw [Nat.card_Ico, pow_succ]
            have : 8 ^ q * 8 - 8 ^ q = 7 * 8 ^ q := by omega
            rw [this]
    have h16 : 16 ^ q = 2 ^ q * 8 ^ q := by
      rw [← mul_pow]; norm_num
    have hcancel : (9 * 2 ^ q * ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) * 8 ^ q ≤
        (14 * N ^ 2) * 8 ^ q := by
      linarith [show (9 * 2 ^ q * ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) * 8 ^ q =
                  9 * 16 ^ q * ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m by
                    rw [h16]; ring,
                show (7 * 8 ^ q) * (2 * N ^ 2) = (14 * N ^ 2) * 8 ^ q by ring]
    exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos (by norm_num))
  have hsum_pos : ∑ m ∈ Finset.Ico 1 (8 ^ N), gB m ≤ 4 * N ^ 2 := by
    rw [sum_Ico_pow8]
    have hweighted :
        9 * 2 ^ N * (∑ q ∈ Finset.range N, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) ≤
          (14 * N ^ 2) * (∑ q ∈ Finset.range N, 2 ^ (N - q)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqN : q < N := Finset.mem_range.mp hq
      have hexp : 2 ^ q * 2 ^ (N - q) = 2 ^ N := by
        rw [← pow_add, show q + (N - q) = N by omega]
      calc 9 * 2 ^ N * ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m
          = (9 * 2 ^ q * ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) * 2 ^ (N - q) := by
            rw [← hexp]; ring
        _ ≤ (14 * N ^ 2) * 2 ^ (N - q) := Nat.mul_le_mul_right _ (hdy_block q)
    have hgeo : ∑ q ∈ Finset.range N, 2 ^ (N - q) ≤ 2 * 2 ^ N := by
      have := sum_pow2_rev N
      omega
    have hmul_tot :
        (9 * ∑ q ∈ Finset.range N, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) * 2 ^ N ≤
          (28 * N ^ 2) * 2 ^ N := by
      calc (9 * ∑ q ∈ Finset.range N, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m) * 2 ^ N
          = 9 * 2 ^ N * ∑ q ∈ Finset.range N, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m := by
            ring
        _ ≤ (14 * N ^ 2) * ∑ q ∈ Finset.range N, 2 ^ (N - q) := hweighted
        _ ≤ (14 * N ^ 2) * (2 * 2 ^ N) := Nat.mul_le_mul_left _ hgeo
        _ = (28 * N ^ 2) * 2 ^ N := by ring
    have h9 : 9 * ∑ q ∈ Finset.range N, ∑ m ∈ Finset.Ico (8 ^ q) (8 ^ (q + 1)), gB m ≤
        28 * N ^ 2 :=
      Nat.le_of_mul_le_mul_right hmul_tot (Nat.pow_pos (by norm_num))
    omega
  have htot : ∑ m ∈ Finset.range (N ^ 3), gB m ≤ 5 * N ^ 2 := by
    rw [hsplit, Finset.sum_insert h0not]
    have hsub_sum : ∑ m ∈ Finset.Ico 1 (N ^ 3), gB m ≤ ∑ m ∈ Finset.Ico 1 (8 ^ N), gB m :=
      Finset.sum_le_sum_of_subset hsub_ico
    omega
  have hN2pos : 0 < N ^ 2 := Nat.pow_pos (by omega)
  change 2 * ∑ i ∈ Finset.range (N ^ 2), lCube i = ∑ m ∈ Finset.range (N ^ 3), gB m at hpair
  omega

private structure StageInv (st : Stage) : Prop where
  len_ge : 2 ≤ st.seq.length
  B_pos : 1 ≤ st.B
  h_pos : 1 ≤ st.h
  h_le_B : st.h ≤ st.B
  d_pos : 1 ≤ st.d
  d_le_sq : st.d ≤ st.seq.length ^ 2
  h_dvd_Bd : st.h ∣ st.B * st.d
  pairwise : st.seq.Pairwise (· < ·)
  mem_bounds : ∀ a ∈ st.seq, 1 ≤ a ∧ a < st.B
  last_eq : ∀ hlt : st.seq.length - 1 < st.seq.length,
    st.seq[st.seq.length - 1]'hlt = st.B - st.h
  defect_lt : defect st + 10 * st.h * st.seq.length ^ 2 < st.B * st.d
  mod_inv : ∀ ε : ℕ → ℤ, (∀ a ∈ st.seq.toFinset, |ε a| ≤ 1) → ∀ q : ℤ,
    (st.h : ℤ) ∣ (∑ a ∈ st.seq.toFinset, ε a * (a : ℤ)) + (st.B : ℤ) * q →
    (st.d : ℤ) ∣ (∑ a ∈ st.seq.toFinset, ε a) + q
  norm_bound : st.B ^ 3 ≤ 48 ^ 3 * st.seq.length ^ 8

private lemma baseStage_inv : StageInv baseStage := by
  refine
    { len_ge := by simp [baseStage]
      B_pos := by norm_num [baseStage]
      h_pos := by norm_num [baseStage]
      h_le_B := by norm_num [baseStage]
      d_pos := by norm_num [baseStage]
      d_le_sq := by norm_num [baseStage]
      h_dvd_Bd := by simp [baseStage]
      pairwise := by simp [baseStage]
      mem_bounds := by
        intro a ha
        simp [baseStage] at ha ⊢
        omega
      last_eq := by intro _; rfl
      defect_lt := by simp [baseStage, defect]
      mod_inv := by
        intro _ _ _ _
        exact one_dvd _
      norm_bound := by norm_num [baseStage] }

private lemma step_hl_lt_g {st : Stage} (inv : StageInv st) {i : ℕ}
    (hi : i < st.seq.length ^ 2) :
    st.h * rowPos st.seq.length st.d i < st.B * stepK st.seq.length st.d := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hN2 : 4 ≤ st.seq.length ^ 2 := by nlinarith [inv.len_ge]
  have hKpos : 1 ≤ stepK st.seq.length st.d := by have := hp.2.1; omega
  have hd_le_K : st.d ≤ stepK st.seq.length st.d := Nat.le_of_dvd hKpos hp.1
  have hBd_le_g : st.B * st.d ≤ st.B * stepK st.seq.length st.d :=
    Nat.mul_le_mul_left st.B hd_le_K
  have hltN : rowPos st.seq.length st.d i < st.seq.length := rowPos_lt_N inv.len_ge hi
  have h1 : st.h * rowPos st.seq.length st.d i < st.h * st.seq.length :=
    Nat.mul_lt_mul_of_pos_left hltN inv.h_pos
  have hN_le : st.seq.length ≤ 10 * st.seq.length ^ 2 := by nlinarith [inv.len_ge]
  have h2 : st.h * st.seq.length ≤ 10 * st.h * st.seq.length ^ 2 := by
    calc st.h * st.seq.length ≤ st.h * (10 * st.seq.length ^ 2) := Nat.mul_le_mul_left _ hN_le
      _ = 10 * st.h * st.seq.length ^ 2 := by ring
  have h3 : defect st + 10 * st.h * st.seq.length ^ 2 < st.B * st.d := inv.defect_lt
  omega

private lemma step_filler_bounds {st : Stage} (inv : StageInv st) {i : ℕ}
    (hi : i < st.seq.length ^ 2) :
    st.B ≤ fillerFn st i ∧
      fillerFn st i <
        st.B + (st.B * stepK st.seq.length st.d) *
          (stepBigR st.seq.length st.d - stepk st.seq.length) := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hRkN3 : stepk st.seq.length + st.seq.length ^ 3 ≤ stepBigR st.seq.length st.d := by
    have := hp.2.2.2.2.2.1; have := hp.2.2.2.2.2.2.1; omega
  have hjlt := rowIdx_lt_at_r inv.len_ge hi hRkN3
  have hhl := step_hl_lt_g inv hi
  set g := st.B * stepK st.seq.length st.d
  set j := rowIdx st.seq.length st.d i
  set rem := stepBigR st.seq.length st.d - stepk st.seq.length
  change st.B ≤ st.B + g * j + st.h * rowPos st.seq.length st.d i ∧
    st.B + g * j + st.h * rowPos st.seq.length st.d i < st.B + g * rem
  refine ⟨by omega, ?_⟩
  have hstep : g * j + g ≤ g * rem := by
    calc g * j + g = g * (j + 1) := by ring
      _ ≤ g * rem := Nat.mul_le_mul_left g (by omega)
  omega

private lemma step_dense_bounds {st : Stage} (inv : StageInv st) {t : ℕ}
    (ht : t < stepk st.seq.length) :
    st.B + (st.B * stepK st.seq.length st.d) *
        (stepBigR st.seq.length st.d - stepk st.seq.length) ≤ denseFn st t ∧
      denseFn st t < (stepNext st).B := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hN2 : 4 ≤ st.seq.length ^ 2 := by nlinarith [inv.len_ge]
  have hKpos : 1 ≤ stepK st.seq.length st.d := by have := hp.2.1; omega
  have hgpos : 1 ≤ st.B * stepK st.seq.length st.d := Nat.mul_pos inv.B_pos hKpos
  have hRk : stepk st.seq.length ≤ stepBigR st.seq.length st.d := by
    have := hp.2.2.2.2.2.1; omega
  unfold denseFn stepNext
  dsimp only
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _,
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hgpos) _⟩

private lemma stepNext_pairwise {st : Stage} (inv : StageInv st) :
    (stepNext st).seq.Pairwise (· < ·) := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hN2 : 4 ≤ st.seq.length ^ 2 := by nlinarith [inv.len_ge]
  have hKpos : 1 ≤ stepK st.seq.length st.d := by have := hp.2.1; omega
  have hgpos : 1 ≤ st.B * stepK st.seq.length st.d := Nat.mul_pos inv.B_pos hKpos
  have hfill_pw : (stepFillers st).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i1 i2 _h1 h2 hlt
    rw [stepFillers_length] at h2
    have h1' : i1 < st.seq.length ^ 2 := lt_trans hlt h2
    simp only [stepFillers, List.getElem_map, List.getElem_range]
    set N := st.seq.length
    set g := st.B * stepK N st.d
    change st.B + g * rowIdx N st.d i1 + st.h * rowPos N st.d i1 <
      st.B + g * rowIdx N st.d i2 + st.h * rowPos N st.d i2
    have hjle : rowIdx N st.d i1 ≤ rowIdx N st.d i2 := rowIdx_mono N st.d (le_of_lt hlt)
    by_cases hjeq : rowIdx N st.d i1 = rowIdx N st.d i2
    · rw [hjeq]
      have hpos_lt : rowPos N st.d i1 < rowPos N st.d i2 := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro a ha
          have ha' := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp ha'.1) hlt),
             ha'.2.trans hjeq⟩
        · intro heq
          have hi1_in : i1 ∈
              (Finset.range i2).filter (fun a => rowIdx N st.d a = rowIdx N st.d i2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hjeq⟩
          rw [← heq] at hi1_in
          exact lt_irrefl i1 (Finset.mem_range.mp (Finset.mem_filter.mp hi1_in).1)
      have := Nat.mul_lt_mul_of_pos_left hpos_lt inv.h_pos
      omega
    · have hhl : st.h * rowPos N st.d i1 < g := step_hl_lt_g inv h1'
      have hstep : g * rowIdx N st.d i1 + g ≤ g * rowIdx N st.d i2 := by
        calc g * rowIdx N st.d i1 + g = g * (rowIdx N st.d i1 + 1) := by ring
          _ ≤ g * rowIdx N st.d i2 := Nat.mul_le_mul_left g (by omega)
      omega
  have hden_pw : (stepDense st).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro t1 t2 _h1 _h2 hlt
    simp only [stepDense, List.getElem_map, List.getElem_range]
    unfold denseFn
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega) hgpos) _
  change ((st.seq ++ stepFillers st) ++ stepDense st).Pairwise (· < ·)
  rw [List.pairwise_append]
  refine ⟨?_, hden_pw, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨inv.pairwise, hfill_pw, ?_⟩
    intro a ha b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    have haB := (inv.mem_bounds a ha).2
    have hbB := (step_filler_bounds inv (List.mem_range.mp hi)).1
    omega
  · intro x hx z hz
    rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
    have hzlo := (step_dense_bounds inv (List.mem_range.mp ht)).1
    rcases List.mem_append.mp hx with ha | hb
    · have haB := (inv.mem_bounds x ha).2
      omega
    · rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
      have hbhi := (step_filler_bounds inv (List.mem_range.mp hi)).2
      omega

private lemma stepNext_mem_bounds {st : Stage} (inv : StageInv st) :
    ∀ a ∈ (stepNext st).seq, 1 ≤ a ∧ a < (stepNext st).B := by
  intro a ha
  have hBpos := inv.B_pos
  have hB_le : st.B ≤ (stepNext st).B := Nat.le_add_right _ _
  change a ∈ (st.seq ++ stepFillers st) ++ stepDense st at ha
  rcases List.mem_append.mp ha with hab | hc
  · rcases List.mem_append.mp hab with h1 | h2
    · have hb := inv.mem_bounds a h1
      exact ⟨hb.1, lt_of_lt_of_le hb.2 hB_le⟩
    · rcases List.mem_map.mp h2 with ⟨i, hi, rfl⟩
      have hb := step_filler_bounds inv (List.mem_range.mp hi)
      have hmul : (st.B * stepK st.seq.length st.d) *
          (stepBigR st.seq.length st.d - stepk st.seq.length) ≤
          (st.B * stepK st.seq.length st.d) * stepBigR st.seq.length st.d :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hhi : st.B + (st.B * stepK st.seq.length st.d) *
          (stepBigR st.seq.length st.d - stepk st.seq.length) ≤ (stepNext st).B :=
        Nat.add_le_add_left hmul st.B
      exact ⟨le_trans hBpos hb.1, lt_of_lt_of_le hb.2 hhi⟩
  · rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
    have hb := step_dense_bounds inv (List.mem_range.mp ht)
    exact ⟨le_trans hBpos (le_trans (Nat.le_add_right _ _) hb.1), hb.2⟩

private lemma stepNext_last_eq {st : Stage} (inv : StageInv st)
    (hlt : (stepNext st).seq.length - 1 < (stepNext st).seq.length) :
    (stepNext st).seq[(stepNext st).seq.length - 1]'hlt = (stepNext st).B - (stepNext st).h := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hkpos : 1 ≤ stepk st.seq.length := by have := hp.2.2.2.2.2.2.1; omega
  have hRk : stepk st.seq.length ≤ stepBigR st.seq.length st.d := by
    have := hp.2.2.2.2.2.1; omega
  have hRpos : 1 ≤ stepBigR st.seq.length st.d := by omega
  have hidx : (stepNext st).seq.length - 1 =
      st.seq.length + (stepFillers st).length + (stepk st.seq.length - 1) := by
    rw [stepNext_length, stepFillers_length]; omega
  have hkm1 : stepk st.seq.length - 1 < (stepDense st).length := by
    rw [stepDense_length]; omega
  have heq : (stepNext st).seq[(stepNext st).seq.length - 1]'hlt =
      (stepDense st)[stepk st.seq.length - 1]'hkm1 := by
    have hlt' : st.seq.length + (stepFillers st).length + (stepk st.seq.length - 1) <
        ((st.seq ++ stepFillers st) ++ stepDense st).length := by
      rw [← hidx]; exact hlt
    have h1 := getElem_append3_right st.seq (stepFillers st) (stepDense st)
      (stepk st.seq.length - 1) hkm1 hlt'
    exact (getElem_idx_eq hidx hlt hlt').trans h1
  rw [heq]
  simp only [stepDense, List.getElem_map, List.getElem_range]
  unfold denseFn stepNext
  dsimp only
  set g := st.B * stepK st.seq.length st.d
  set R := stepBigR st.seq.length st.d
  set k := stepk st.seq.length
  have hRk1 : R - k + (k - 1) = R - 1 := by omega
  rw [hRk1]
  have hgR : g * (R - 1) + g = g * R := by
    calc g * (R - 1) + g = g * ((R - 1) + 1) := by ring
      _ = g * R := by rw [Nat.sub_add_cancel hRpos]
  omega

private lemma stepNext_defect_lt {st : Stage} (inv : StageInv st) :
    defect (stepNext st) + 10 * (stepNext st).h * (stepNext st).seq.length ^ 2 <
      (stepNext st).B * (stepNext st).d := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hKlo := hp.2.1
  have hNr_le_k := hp.2.2.2.2.2.2.2.1
  have hB'lo := hp.2.2.2.2.2.2.2.2.1
  have hRk : stepk st.seq.length ≤ stepBigR st.seq.length st.d := by
    have := hp.2.2.2.2.2.1; omega
  have hN2 : 4 ≤ st.seq.length ^ 2 := by nlinarith [inv.len_ge]
  have hKpos : 1 ≤ stepK st.seq.length st.d := by omega
  set N := st.seq.length
  set K := stepK N st.d
  set g := st.B * K
  set k := stepk N
  set R := stepBigR N st.d
  set B' := st.B + g * R
  have hlen' : (stepNext st).seq.length = N + N ^ 2 + k := stepNext_length st
  have hdef_split : defect (stepNext st) =
      (st.seq.map (fun a => B' - a)).sum +
      ((stepFillers st).map (fun a => B' - a)).sum +
      ((stepDense st).map (fun a => B' - a)).sum := by
    simp only [defect, stepNext, List.map_append, List.sum_append]
    rfl
  have hd1 : (st.seq.map (fun a => B' - a)).sum ≤ N * B' :=
    list_map_sum_le st.seq (fun a => B' - a) B' (fun _ _ => Nat.sub_le _ _)
  have hd2 : ((stepFillers st).map (fun a => B' - a)).sum ≤ N ^ 2 * B' := by
    have := list_map_sum_le (stepFillers st) (fun a => B' - a) B' (fun _ _ => Nat.sub_le _ _)
    rwa [stepFillers_length] at this
  have hd3 : ((stepDense st).map (fun a => B' - a)).sum ≤ k * (g * k) := by
    have := list_map_sum_le (stepDense st) (fun a => B' - a) (g * k) (fun z hz => by
      rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
      have htk : t < k := List.mem_range.mp ht
      change st.B + g * R - (st.B + g * (R - k + t)) ≤ g * k
      have hsum_R : g * (R - k + t) + g * (k - t) = g * R := by
        calc g * (R - k + t) + g * (k - t) = g * ((R - k + t) + (k - t)) := by ring
          _ = g * R := by congr 1; omega
      have hle_gk : g * (k - t) ≤ g * k := Nat.mul_le_mul_left g (by omega)
      omega)
    rwa [stepDense_length] at this
  have hN'_le_2k : (stepNext st).seq.length ≤ 2 * k := by omega
  have hsq_le : 10 * g * (stepNext st).seq.length ^ 2 ≤ 40 * g * k ^ 2 := by
    calc 10 * g * (stepNext st).seq.length ^ 2
        ≤ 10 * g * (2 * k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN'_le_2k 2)
      _ = 40 * g * k ^ 2 := by ring
  have hsum_le : defect (stepNext st) + 10 * g * (stepNext st).seq.length ^ 2 ≤
      (N + N ^ 2) * B' + 41 * g * k ^ 2 := by
    calc defect (stepNext st) + 10 * g * (stepNext st).seq.length ^ 2
        ≤ (N * B' + N ^ 2 * B' + k * (g * k)) + 40 * g * k ^ 2 := by
          rw [hdef_split]
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hd1 hd2) hd3) hsq_le
      _ = (N + N ^ 2) * B' + 41 * g * k ^ 2 := by ring
  have hNr_le : N + N ^ 2 ≤ 2 * N ^ 2 := by nlinarith [inv.len_ge]
  have h64Nr : 64 * (N + N ^ 2) ≤ 8 * K := by omega
  have hterm1 : 64 * ((N + N ^ 2) * B') ≤ 8 * (B' * K) := by
    calc 64 * ((N + N ^ 2) * B') = (64 * (N + N ^ 2)) * B' := by ring
      _ ≤ (8 * K) * B' := Nat.mul_le_mul_right B' h64Nr
      _ = 8 * (B' * K) := by ring
  have hterm2 : 64 * (41 * g * k ^ 2) ≤ 41 * (B' * K) := by
    calc 64 * (41 * g * k ^ 2) = 41 * (64 * st.B * k ^ 2) * K := by ring
      _ ≤ 41 * B' * K := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 41 hB'lo)
      _ = 41 * (B' * K) := by ring
  have hB'pos : 1 ≤ B' := by have := inv.B_pos; omega
  have hB'Kpos : 0 < B' * K := Nat.mul_pos hB'pos hKpos
  have h64 : 64 * (defect (stepNext st) + 10 * g * (stepNext st).seq.length ^ 2) <
      64 * (B' * K) := by
    calc 64 * (defect (stepNext st) + 10 * g * (stepNext st).seq.length ^ 2)
        ≤ 64 * ((N + N ^ 2) * B' + 41 * g * k ^ 2) := Nat.mul_le_mul_left 64 hsum_le
      _ = 64 * ((N + N ^ 2) * B') + 64 * (41 * g * k ^ 2) := by ring
      _ ≤ 8 * (B' * K) + 41 * (B' * K) := Nat.add_le_add hterm1 hterm2
      _ = 49 * (B' * K) := by ring
      _ < 64 * (B' * K) := by omega
  change defect (stepNext st) + 10 * g * (stepNext st).seq.length ^ 2 < B' * K
  omega

private lemma stepNext_mod_inv {st : Stage} (inv : StageInv st)
    (ε : ℕ → ℤ) (hε : ∀ a ∈ (stepNext st).seq.toFinset, |ε a| ≤ 1) (q : ℤ)
    (hgdvd : ((stepNext st).h : ℤ) ∣
      (∑ a ∈ (stepNext st).seq.toFinset, ε a * (a : ℤ)) + ((stepNext st).B : ℤ) * q) :
    ((stepNext st).d : ℤ) ∣ (∑ a ∈ (stepNext st).seq.toFinset, ε a) + q := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hdvdK : st.d ∣ stepK st.seq.length st.d := hp.1
  set N := st.seq.length
  set K := stepK N st.d
  set g := st.B * K
  set k := stepk N
  set R := stepBigR N st.d
  set B' := st.B + g * R
  have hBd_dvd_g : st.B * st.d ∣ g := Nat.mul_dvd_mul_left st.B hdvdK
  have h_dvd_g : st.h ∣ g := dvd_trans inv.h_dvd_Bd hBd_dvd_g
  have hnodup' : (stepNext st).seq.Nodup := (stepNext_pairwise inv).imp fun h => Nat.ne_of_lt h
  have hnodup : st.seq.Nodup := inv.pairwise.imp fun h => Nat.ne_of_lt h
  have hsplit_sum : ∀ F : ℕ → ℤ,
      ∑ a ∈ (stepNext st).seq.toFinset, F a =
        (∑ a ∈ st.seq.toFinset, F a) +
        (∑ i ∈ Finset.range (N ^ 2), F (fillerFn st i)) +
        (∑ t ∈ Finset.range k, F (denseFn st t)) := by
    intro F
    rw [List.sum_toFinset F hnodup']
    change (((st.seq ++ stepFillers st) ++ stepDense st).map F).sum = _
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
      ← List.sum_toFinset F hnodup]
    congr 1
    · congr 1
      simp only [stepFillers, List.map_map]
      exact list_range_map_sum_int (N ^ 2) (F ∘ fillerFn st)
    · simp only [stepDense, List.map_map]
      exact list_range_map_sum_int k (F ∘ denseFn st)
  set cOld : ℤ := ∑ a ∈ st.seq.toFinset, ε a
  set cFill : ℤ := ∑ i ∈ Finset.range (N ^ 2), ε (fillerFn st i)
  set cDen : ℤ := ∑ t ∈ Finset.range k, ε (denseFn st t)
  set sCnt : ℤ := cOld + cFill + cDen + q
  set sOld : ℤ := ∑ a ∈ st.seq.toFinset, ε a * (a : ℤ)
  set sDef : ℤ := ∑ a ∈ st.seq.toFinset, ε a * ((st.B - a : ℕ) : ℤ)
  set sJ : ℤ := ∑ i ∈ Finset.range (N ^ 2), ε (fillerFn st i) * (rowIdx N st.d i : ℤ)
  set sL : ℤ := ∑ i ∈ Finset.range (N ^ 2), ε (fillerFn st i) * (rowPos N st.d i : ℤ)
  set sDenG : ℤ := ∑ t ∈ Finset.range k, ε (denseFn st t) * ((R - k + t : ℕ) : ℤ)
  set Mg : ℤ := sJ + sDenG + (R : ℤ) * q
  set Delta : ℤ := (st.h : ℤ) * sL - sDef
  set sVal : ℤ := (∑ a ∈ (stepNext st).seq.toFinset, ε a * (a : ℤ)) + (B' : ℤ) * q
  have hgdvd' : (g : ℤ) ∣ sVal := hgdvd
  have hsCnt_eq : (∑ a ∈ (stepNext st).seq.toFinset, ε a) + q = sCnt := by
    rw [hsplit_sum ε]
  have hsOld_eq : sOld = (st.B : ℤ) * cOld - sDef := by
    rw [show (st.B : ℤ) * cOld = ∑ a ∈ st.seq.toFinset, (st.B : ℤ) * ε a from Finset.mul_sum ..]
    rw [show (∑ a ∈ st.seq.toFinset, (st.B : ℤ) * ε a) - sDef =
        ∑ a ∈ st.seq.toFinset, ((st.B : ℤ) * ε a - ε a * ((st.B - a : ℕ) : ℤ)) from
      (Finset.sum_sub_distrib _ _).symm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haB : a ≤ st.B := le_of_lt (inv.mem_bounds a (List.mem_toFinset.mp ha)).2
    rw [Nat.cast_sub haB]
    ring
  have hsFill_eq :
      ∑ i ∈ Finset.range (N ^ 2), ε (fillerFn st i) * (fillerFn st i : ℤ) =
        (st.B : ℤ) * cFill + (g : ℤ) * sJ + (st.h : ℤ) * sL := by
    rw [show (st.B : ℤ) * cFill = ∑ i ∈ Finset.range (N ^ 2), (st.B : ℤ) * ε (fillerFn st i)
          from Finset.mul_sum ..,
        show (g : ℤ) * sJ = ∑ i ∈ Finset.range (N ^ 2),
          (g : ℤ) * (ε (fillerFn st i) * (rowIdx N st.d i : ℤ)) from Finset.mul_sum ..,
        show (st.h : ℤ) * sL = ∑ i ∈ Finset.range (N ^ 2),
          (st.h : ℤ) * (ε (fillerFn st i) * (rowPos N st.d i : ℤ)) from Finset.mul_sum ..,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : (fillerFn st i : ℤ) =
        (st.B : ℤ) + (g : ℤ) * (rowIdx N st.d i : ℤ) + (st.h : ℤ) * (rowPos N st.d i : ℤ) := by
      change ((st.B + g * rowIdx N st.d i + st.h * rowPos N st.d i : ℕ) : ℤ) = _
      push_cast; ring
    rw [hcast]; ring
  have hsDen_eq :
      ∑ t ∈ Finset.range k, ε (denseFn st t) * (denseFn st t : ℤ) =
        (st.B : ℤ) * cDen + (g : ℤ) * sDenG := by
    rw [show (st.B : ℤ) * cDen = ∑ t ∈ Finset.range k, (st.B : ℤ) * ε (denseFn st t)
          from Finset.mul_sum ..,
        show (g : ℤ) * sDenG = ∑ t ∈ Finset.range k,
          (g : ℤ) * (ε (denseFn st t) * ((R - k + t : ℕ) : ℤ)) from Finset.mul_sum ..,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcast : (denseFn st t : ℤ) = (st.B : ℤ) + (g : ℤ) * ((R - k + t : ℕ) : ℤ) := by
      change ((st.B + g * (R - k + t) : ℕ) : ℤ) = _
      push_cast; ring
    rw [hcast]; ring
  have hB'cast : (B' : ℤ) = (st.B : ℤ) + (g : ℤ) * (R : ℤ) := by
    rw [show B' = st.B + g * R from rfl]; push_cast; ring
  have hsVal_old : sVal =
      sOld + (st.B : ℤ) * (cFill + cDen + q) + (g : ℤ) * Mg + (st.h : ℤ) * sL := by
    have hs := hsplit_sum (fun a => ε a * (a : ℤ))
    have hrew : sVal = (sOld +
        (∑ i ∈ Finset.range (N ^ 2), ε (fillerFn st i) * (fillerFn st i : ℤ)) +
        (∑ t ∈ Finset.range k, ε (denseFn st t) * (denseFn st t : ℤ))) + (B' : ℤ) * q := by
      change (∑ a ∈ (stepNext st).seq.toFinset, ε a * (a : ℤ)) + (B' : ℤ) * q = _
      rw [hs]
    rw [hrew, hsFill_eq, hsDen_eq, hB'cast]
    dsimp only [Mg]
    ring
  have hsVal_full : sVal = (st.B : ℤ) * sCnt + (g : ℤ) * Mg + Delta := by
    rw [hsVal_old, hsOld_eq]
    dsimp only [sCnt, Delta]
    ring
  have hhdvd_g : (st.h : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr h_dvd_g
  have hhdvd_old : (st.h : ℤ) ∣ sOld + (st.B : ℤ) * (cFill + cDen + q) := by
    have heq : sOld + (st.B : ℤ) * (cFill + cDen + q) =
        sVal - (g : ℤ) * Mg - (st.h : ℤ) * sL := by linarith [hsVal_old]
    rw [heq]
    exact dvd_sub (dvd_sub (dvd_trans hhdvd_g hgdvd') (dvd_mul_of_dvd_left hhdvd_g Mg))
      (dvd_mul_right _ _)
  have hε_old : ∀ a ∈ st.seq.toFinset, |ε a| ≤ 1 := by
    intro a ha
    refine hε a (List.mem_toFinset.mpr ?_)
    change a ∈ (st.seq ++ stepFillers st) ++ stepDense st
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_toFinset.mp ha))
  have hddvd : (st.d : ℤ) ∣ sCnt := by
    have hih : (st.d : ℤ) ∣ cOld + (cFill + cDen + q) :=
      inv.mod_inv ε hε_old (cFill + cDen + q) hhdvd_old
    have heq : cOld + (cFill + cDen + q) = sCnt := by dsimp only [sCnt]; ring
    rwa [heq] at hih
  have hBd_dvd_gZ : ((st.B * st.d : ℕ) : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr hBd_dvd_g
  have hBd_dvd_Delta : ((st.B * st.d : ℕ) : ℤ) ∣ Delta := by
    have heq : Delta = sVal - (st.B : ℤ) * sCnt - (g : ℤ) * Mg := by linarith [hsVal_full]
    rw [heq]
    refine dvd_sub (dvd_sub (dvd_trans hBd_dvd_gZ hgdvd') ?_) (dvd_mul_of_dvd_left hBd_dvd_gZ Mg)
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left (st.B : ℤ) hddvd
  have hε_fill : ∀ i ∈ Finset.range (N ^ 2), |ε (fillerFn st i)| ≤ 1 := by
    intro i hi
    refine hε (fillerFn st i) (List.mem_toFinset.mpr ?_)
    change fillerFn st i ∈ (st.seq ++ stepFillers st) ++ stepDense st
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩))
  have hsL_abs : |sL| ≤ ((∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i : ℕ) : ℤ) :=
    abs_sum_mul_le (Finset.range (N ^ 2)) (fun i => ε (fillerFn st i)) (rowPos N st.d) hε_fill
  have hsDef_abs : |sDef| ≤ (defect st : ℤ) := by
    have h1 := abs_sum_mul_le st.seq.toFinset ε (fun a => st.B - a) hε_old
    have h2 : ∑ a ∈ st.seq.toFinset, (st.B - a) = defect st :=
      List.sum_toFinset (fun a => st.B - a) hnodup
    rwa [h2] at h1
  have hsumL_lt : ∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i < 10 * N ^ 2 :=
    sum_rowPos_lt inv.len_ge
  have hDelta_abs : |Delta| < ((st.B * st.d : ℕ) : ℤ) := by
    have htri : |Delta| ≤ |(st.h : ℤ) * sL| + |sDef| := abs_sub _ _
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at htri
    have hhL : (st.h : ℤ) * |sL| ≤
        ((st.h * ∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hsL_abs (Int.natCast_nonneg _)
    have hnat_lt :
        st.h * (∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i) + defect st < st.B * st.d := by
      have hmul_lt :
          st.h * (∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i) < st.h * (10 * N ^ 2) :=
        Nat.mul_lt_mul_of_pos_left hsumL_lt inv.h_pos
      have hdef := inv.defect_lt
      linarith [show st.h * (10 * N ^ 2) = 10 * st.h * N ^ 2 by ring]
    have hcast_lt :
        ((st.h * ∑ i ∈ Finset.range (N ^ 2), rowPos N st.d i : ℕ) : ℤ) + (defect st : ℤ) <
          ((st.B * st.d : ℕ) : ℤ) := by
      exact_mod_cast hnat_lt
    linarith
  have hBd_pos : (0 : ℤ) < ((st.B * st.d : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos inv.B_pos inv.d_pos
  have hDelta0 : Delta = 0 := int_eq_zero_of_dvd_of_abs_lt hBd_pos hBd_dvd_Delta hDelta_abs
  have hg_dvd_Bs : (g : ℤ) ∣ (st.B : ℤ) * sCnt := by
    have heq : (st.B : ℤ) * sCnt = sVal - (g : ℤ) * Mg := by linarith [hsVal_full, hDelta0]
    rw [heq]
    exact dvd_sub hgdvd' (dvd_mul_right _ _)
  change (K : ℤ) ∣ (∑ a ∈ (stepNext st).seq.toFinset, ε a) + q
  rw [hsCnt_eq]
  rcases hg_dvd_Bs with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have hBpos := inv.B_pos
  have hBne : (st.B : ℤ) ≠ 0 := by exact_mod_cast (show st.B ≠ 0 by omega)
  have hgcast : (g : ℤ) = (st.B : ℤ) * (K : ℤ) := Nat.cast_mul st.B K
  rw [hgcast] at hz
  exact mul_left_cancel₀ hBne (by linarith)

private lemma stepNext_norm_bound {st : Stage} (inv : StageInv st) :
    (stepNext st).B ^ 3 ≤ 48 ^ 3 * (stepNext st).seq.length ^ 8 := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hB'hi := hp.2.2.2.2.2.2.2.2.2
  have h65 : 65 ^ 3 ≤ stageC ^ 2 := by norm_num [stageC]
  set N := st.seq.length
  set k := stepk N
  have hk_le_N' : k ≤ (stepNext st).seq.length := by rw [stepNext_length]; exact Nat.le_add_left _ _
  have hksq : stageC ^ 2 * N ^ 8 = k ^ 2 := by
    change stageC ^ 2 * N ^ 8 = (stageC * N ^ 4) ^ 2; ring
  have hmul : (stepNext st).B ^ 3 * N ^ 8 ≤ (48 ^ 3 * (stepNext st).seq.length ^ 8) * N ^ 8 := by
    calc (stepNext st).B ^ 3 * N ^ 8
        ≤ (65 * st.B * k ^ 2) ^ 3 * N ^ 8 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB'hi 3)
      _ = 65 ^ 3 * (st.B ^ 3 * k ^ 6 * N ^ 8) := by ring
      _ ≤ stageC ^ 2 * (st.B ^ 3 * k ^ 6 * N ^ 8) := Nat.mul_le_mul_right _ h65
      _ = st.B ^ 3 * k ^ 6 * (stageC ^ 2 * N ^ 8) := by ring
      _ = st.B ^ 3 * k ^ 6 * k ^ 2 := by rw [hksq]
      _ = st.B ^ 3 * k ^ 8 := by ring
      _ ≤ st.B ^ 3 * (stepNext st).seq.length ^ 8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk_le_N' 8)
      _ ≤ (48 ^ 3 * N ^ 8) * (stepNext st).seq.length ^ 8 :=
          Nat.mul_le_mul_right _ inv.norm_bound
      _ = (48 ^ 3 * (stepNext st).seq.length ^ 8) * N ^ 8 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by have := inv.len_ge; omega))

private lemma stepNext_inv {st : Stage} (inv : StageInv st) : StageInv (stepNext st) := by
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hN := inv.len_ge
  have hB := inv.B_pos
  have hN2 : 4 ≤ st.seq.length ^ 2 := by nlinarith
  have hKpos : 1 ≤ stepK st.seq.length st.d := by have := hp.2.1; omega
  have hgpos : 1 ≤ st.B * stepK st.seq.length st.d := Nat.mul_pos hB hKpos
  have hRpos : 1 ≤ stepBigR st.seq.length st.d := by
    have := hp.2.2.2.2.2.1; have := hp.2.2.2.2.2.2.1; omega
  refine
    { len_ge := by rw [stepNext_length]; omega
      B_pos := by change 1 ≤ st.B + _; omega
      h_pos := hgpos
      h_le_B := by
        change st.B * stepK st.seq.length st.d ≤
          st.B + (st.B * stepK st.seq.length st.d) * stepBigR st.seq.length st.d
        have := Nat.le_mul_of_pos_right (st.B * stepK st.seq.length st.d) hRpos
        omega
      d_pos := hKpos
      d_le_sq := by
        change stepK st.seq.length st.d ≤ (stepNext st).seq.length ^ 2
        have hKhi := hp.2.2.1
        have hkdef : stepk st.seq.length = 600 * st.seq.length ^ 4 := rfl
        have hN4 : st.seq.length ^ 4 = st.seq.length ^ 2 * st.seq.length ^ 2 := by ring
        have hK_le_k : stepK st.seq.length st.d ≤ stepk st.seq.length := by nlinarith
        have hk_le : stepk st.seq.length ≤ (stepNext st).seq.length := by
          rw [stepNext_length]; omega
        have h1 : 1 ≤ (stepNext st).seq.length := by rw [stepNext_length]; omega
        calc stepK st.seq.length st.d
            ≤ stepk st.seq.length := hK_le_k
          _ ≤ (stepNext st).seq.length := hk_le
          _ = (stepNext st).seq.length * 1 := (mul_one _).symm
          _ ≤ (stepNext st).seq.length * (stepNext st).seq.length := Nat.mul_le_mul_left _ h1
          _ = (stepNext st).seq.length ^ 2 := by ring
      h_dvd_Bd := by
        change st.B * stepK st.seq.length st.d ∣
          (st.B + (st.B * stepK st.seq.length st.d) * stepBigR st.seq.length st.d) *
            stepK st.seq.length st.d
        refine ⟨1 + stepBigR st.seq.length st.d * stepK st.seq.length st.d, ?_⟩
        ring
      pairwise := stepNext_pairwise inv
      mem_bounds := stepNext_mem_bounds inv
      last_eq := stepNext_last_eq inv
      defect_lt := stepNext_defect_lt inv
      mod_inv := stepNext_mod_inv inv
      norm_bound := stepNext_norm_bound inv }

private lemma stage_inv (m : ℕ) : StageInv (stage m) :=
  Nat.rec baseStage_inv (fun _ ih => stepNext_inv ih) m

private lemma stage_len_succ (m : ℕ) :
    (stage (m + 1)).seq.length =
      (stage m).seq.length + (stage m).seq.length ^ 2 + stepk (stage m).seq.length :=
  stepNext_length (stage m)

private lemma stage_len_lt_succ (m : ℕ) :
    (stage m).seq.length < (stage (m + 1)).seq.length := by
  rw [stage_len_succ]
  have hN := (stage_inv m).len_ge
  have : 1 ≤ (stage m).seq.length ^ 2 := by nlinarith
  omega

private lemma stage_len_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    (stage m1).seq.length ≤ (stage m2).seq.length := by
  refine Nat.le_induction le_rfl (fun m _ ih => ?_) m2 h
  exact le_trans ih (le_of_lt (stage_len_lt_succ m))

private lemma lt_stage_len (m : ℕ) : m < (stage m).seq.length := by
  refine Nat.rec (by simp [stage, baseStage]) (fun k ih => ?_) m
  change k + 1 < (stage (k + 1)).seq.length
  have := stage_len_lt_succ k
  omega

private lemma stage_getElem_succ (m n : ℕ) (hn : n < (stage m).seq.length) :
    (stage (m + 1)).seq[n]'(lt_trans hn (stage_len_lt_succ m)) = (stage m).seq[n]'hn :=
  getElem_append3_left (stage m).seq (stepFillers (stage m)) (stepDense (stage m)) n hn _

private lemma stage_getElem_mono {m1 m2 : ℕ} (h : m1 ≤ m2) (n : ℕ)
    (hn : n < (stage m1).seq.length) :
    (stage m2).seq[n]'(lt_of_lt_of_le hn (stage_len_mono h)) = (stage m1).seq[n]'hn := by
  refine Nat.le_induction rfl (fun m hm ih => ?_) m2 h
  have hnm : n < (stage m).seq.length := lt_of_lt_of_le hn (stage_len_mono hm)
  rw [stage_getElem_succ m n hnm, ih]

private lemma stage_toFinset_mono {m1 m2 : ℕ} (h : m1 ≤ m2) :
    (stage m1).seq.toFinset ⊆ (stage m2).seq.toFinset := by
  intro x hx
  rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hx) with ⟨n, hn, rfl⟩
  rw [← stage_getElem_mono h n hn]
  exact List.mem_toFinset.mpr (List.getElem_mem _)

private def globalSeq (n : ℕ) : ℕ :=
  (stage n).seq[n]'(lt_stage_len n)

private lemma globalSeq_eq_stage {m n : ℕ} (hn : n < (stage m).seq.length) :
    globalSeq n = (stage m).seq[n]'hn := by
  unfold globalSeq
  rcases le_total n m with hnm | hmn
  · exact (stage_getElem_mono hnm n (lt_stage_len n)).symm
  · exact stage_getElem_mono hmn n hn

private lemma globalSeq_strictMono : StrictMono globalSeq := by
  intro i j hij
  have hi : i < (stage j).seq.length := lt_trans hij (lt_stage_len j)
  have hj : j < (stage j).seq.length := lt_stage_len j
  rw [globalSeq_eq_stage hi, globalSeq_eq_stage hj]
  exact List.pairwise_iff_getElem.mp (stage_inv j).pairwise i j hi hj hij

private def globalSet : Set ℕ :=
  Set.range globalSeq

private lemma globalSet_infinite : globalSet.Infinite :=
  Set.infinite_range_of_injective globalSeq_strictMono.injective

private lemma strictMono_eq_of_range_eq {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) (n : ℕ) :
    f n = g n := by
  refine Nat.strong_induction_on n fun k ih => ?_
  have hle1 : f k ≤ g k := by
    have hmem : g k ∈ Set.range f := by rw [hr]; exact ⟨k, rfl⟩
    rcases hmem with ⟨j, hj⟩
    by_cases hjk : j < k
    · have : g j = g k := (ih j hjk).symm.trans hj
      exact (ne_of_lt hjk (hg.injective this)).elim
    · rw [← hj]
      exact hf.monotone (by omega)
  have hle2 : g k ≤ f k := by
    have hmem : f k ∈ Set.range g := by rw [← hr]; exact ⟨k, rfl⟩
    rcases hmem with ⟨j, hj⟩
    by_cases hjk : j < k
    · have : f j = f k := (ih j hjk).trans hj
      exact (ne_of_lt hjk (hf.injective this)).elim
    · rw [← hj]
      exact hg.monotone (by omega)
  exact le_antisymm hle1 hle2

private lemma nth_globalSet_eq (n : ℕ) :
    Nat.nth (· ∈ globalSet) n = globalSeq n := by
  have hinf : (Set.ofPred (· ∈ globalSet)).Infinite := globalSet_infinite
  have hf : StrictMono (Nat.nth (· ∈ globalSet)) := Nat.nth_strictMono hinf
  have hr : Set.range (Nat.nth (· ∈ globalSet)) = Set.range globalSeq :=
    Nat.range_nth_of_infinite hinf
  exact strictMono_eq_of_range_eq hf globalSeq_strictMono hr n

private lemma finset_subset_stage (S : Finset ℕ) :
    (S : Set ℕ) ⊆ globalSet → ∃ m : ℕ, S ⊆ (stage m).seq.toFinset := by
  classical
  refine Finset.induction_on S (fun _ => ⟨0, Finset.empty_subset _⟩) ?_
  intro x s _hxs ih hsub
  have hx : x ∈ globalSet := hsub (by simp)
  have hs : (s : Set ℕ) ⊆ globalSet := fun y hy => hsub (by simp [hy])
  rcases ih hs with ⟨m1, hm1⟩
  rcases hx with ⟨n, rfl⟩
  refine ⟨max m1 n, ?_⟩
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hys
  · exact stage_toFinset_mono (le_max_right m1 n)
      (List.mem_toFinset.mpr (by unfold globalSeq; exact List.getElem_mem _))
  · exact stage_toFinset_mono (le_max_left m1 n) (hm1 hys)

private lemma globalSet_card_eq_of_sum_eq {T1 T2 : Finset ℕ}
    (h1 : (T1 : Set ℕ) ⊆ globalSet) (h2 : (T2 : Set ℕ) ⊆ globalSet)
    (hsum : ∑ x ∈ T1, x = ∑ x ∈ T2, x) : T1.card = T2.card := by
  classical
  have hunion : ((T1 ∪ T2 : Finset ℕ) : Set ℕ) ⊆ globalSet := by
    intro x hx
    simp only [Finset.coe_union, Set.mem_union] at hx
    exact hx.elim (fun h => h1 h) (fun h => h2 h)
  rcases finset_subset_stage (T1 ∪ T2) hunion with ⟨m, hm⟩
  have hT1 : T1 ⊆ (stage m).seq.toFinset := Finset.Subset.trans Finset.subset_union_left hm
  have hT2 : T2 ⊆ (stage m).seq.toFinset := Finset.Subset.trans Finset.subset_union_right hm
  set st := stage m
  have inv : StageInv st := stage_inv m
  set Am := st.seq.toFinset
  let ε : ℕ → ℤ := fun x => (if x ∈ T1 then (1 : ℤ) else 0) - (if x ∈ T2 then (1 : ℤ) else 0)
  have hε : ∀ a ∈ Am, |ε a| ≤ 1 := by
    intro a _
    by_cases ha1 : a ∈ T1 <;> by_cases ha2 : a ∈ T2 <;> simp [ε, ha1, ha2]
  have hsum_val : ∑ a ∈ Am, ε a * (a : ℤ) = 0 := by
    have hrew : ∑ a ∈ Am, ε a * (a : ℤ) =
        (∑ a ∈ Am, if a ∈ T1 then (a : ℤ) else 0) -
        (∑ a ∈ Am, if a ∈ T2 then (a : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha1 : a ∈ T1 <;> by_cases ha2 : a ∈ T2 <;> simp [ε, ha1, ha2]
    rw [hrew, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hT1, Finset.inter_eq_right.mpr hT2]
    have hcast : (∑ x ∈ T1, (x : ℤ)) = ∑ x ∈ T2, (x : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsum]
    omega
  have hsum_cnt : ∑ a ∈ Am, ε a = (T1.card : ℤ) - (T2.card : ℤ) := by
    have hrew : ∑ a ∈ Am, ε a =
        (∑ a ∈ Am, if a ∈ T1 then (1 : ℤ) else 0) -
        (∑ a ∈ Am, if a ∈ T2 then (1 : ℤ) else 0) :=
      Finset.sum_sub_distrib _ _
    rw [hrew, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hT1, Finset.inter_eq_right.mpr hT2]
    simp
  have hddvd : (st.d : ℤ) ∣ (T1.card : ℤ) - (T2.card : ℤ) := by
    have h0 : (st.h : ℤ) ∣ (∑ a ∈ Am, ε a * (a : ℤ)) + (st.B : ℤ) * 0 := by
      rw [hsum_val]; simp
    have hd := inv.mod_inv ε hε 0 h0
    rw [add_zero] at hd
    rwa [hsum_cnt] at hd
  set J : ℤ := (T1.card : ℤ) - (T2.card : ℤ)
  have hBd_dvd : ((st.B * st.d : ℕ) : ℤ) ∣ (st.B : ℤ) * J := by
    rw [Nat.cast_mul]
    exact mul_dvd_mul_left (st.B : ℤ) hddvd
  have hBJ_eq : (st.B : ℤ) * J = ∑ a ∈ Am, ε a * ((st.B - a : ℕ) : ℤ) := by
    have : (st.B : ℤ) * J = (st.B : ℤ) * (∑ a ∈ Am, ε a) - ∑ a ∈ Am, ε a * (a : ℤ) := by
      rw [hsum_cnt, hsum_val]; ring
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haB : a ≤ st.B := le_of_lt (inv.mem_bounds a (List.mem_toFinset.mp ha)).2
    rw [Nat.cast_sub haB]
    ring
  have hnodup : st.seq.Nodup := inv.pairwise.imp fun h => Nat.ne_of_lt h
  have hBJ_abs : |(st.B : ℤ) * J| < ((st.B * st.d : ℕ) : ℤ) := by
    rw [hBJ_eq]
    have hle := abs_sum_mul_le Am ε (fun a => st.B - a) hε
    have hdef : ∑ a ∈ Am, (st.B - a) = defect st :=
      List.sum_toFinset (fun a => st.B - a) hnodup
    rw [hdef] at hle
    have hnat : defect st < st.B * st.d := by
      have := inv.defect_lt
      omega
    have hcast : (defect st : ℤ) < ((st.B * st.d : ℕ) : ℤ) := by exact_mod_cast hnat
    linarith
  have hBd_pos : (0 : ℤ) < ((st.B * st.d : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_pos inv.B_pos inv.d_pos
  have hBJ0 : (st.B : ℤ) * J = 0 := int_eq_zero_of_dvd_of_abs_lt hBd_pos hBd_dvd hBJ_abs
  have hBpos := inv.B_pos
  have hBne : (st.B : ℤ) ≠ 0 := by exact_mod_cast (show st.B ≠ 0 by omega)
  have hJ0 : (T1.card : ℤ) - (T2.card : ℤ) = 0 := by
    rcases mul_eq_zero.mp hBJ0 with h | h
    · exact (hBne h).elim
    · exact h
  omega

private lemma stage2_len_ge : 10 ^ 12 ≤ (stage 2).seq.length := by
  have h0 : (stage 0).seq.length = 2 := rfl
  have h1 : 9600 ≤ (stage 1).seq.length := by
    rw [stage_len_succ 0, h0]
    norm_num [stepk, stageC]
  have h2 : stepk 9600 ≤ (stage 2).seq.length := by
    rw [stage_len_succ 1]
    have : stepk 9600 ≤ stepk (stage 1).seq.length :=
      Nat.mul_le_mul_left stageC (Nat.pow_le_pow_left h1 4)
    omega
  have hnum : 10 ^ 12 ≤ stepk 9600 := by norm_num [stepk, stageC]
  exact le_trans hnum h2

private lemma exists_stage_of_ge (n : ℕ) (hn : (stage 2).seq.length ≤ n) :
    ∃ m : ℕ, 2 ≤ m ∧ (stage m).seq.length ≤ n ∧ n < (stage (m + 1)).seq.length := by
  classical
  have hex : ∃ m : ℕ, n < (stage (m + 1)).seq.length :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_of_lt (lt_stage_len (n + 1)))⟩
  let m := Nat.find hex
  have hm_lt : n < (stage (m + 1)).seq.length := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m + 1 ≤ 2 := by omega
    have hle := stage_len_mono hm1
    omega
  have hm_le : (stage m).seq.length ≤ n := by
    have hprev : ¬ n < (stage ((m - 1) + 1)).seq.length :=
      Nat.find_min hex (by omega)
    rw [show (m - 1) + 1 = m by omega] at hprev
    omega
  exact ⟨m, hm_ge2, hm_le, hm_lt⟩

private lemma large_stage_gap_constants {st : Stage} (inv : StageInv st)
    (hbig : 10 ^ 12 ≤ st.seq.length) :
    8 * (st.B * stepK st.seq.length st.d) ≤ st.seq.length ^ 5 ∧
    12 * (st.B * stepK st.seq.length st.d) ≤ st.seq.length ^ 6 ∧
    28 * (st.B + (st.B * stepK st.seq.length st.d) * stepBigR st.seq.length st.d) ≤
      st.seq.length ^ 12 := by
  set N := st.seq.length
  set K := stepK N st.d
  set g := st.B * K
  set k := stepk N
  set R := stepBigR N st.d
  set B' := st.B + g * R
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hKle : K ≤ 17 * N ^ 2 := le_of_lt hp.2.2.1
  have hB'le : B' ≤ 65 * st.B * k ^ 2 := hp.2.2.2.2.2.2.2.2.2
  have hNpos : 1 ≤ N := by omega
  have h1 : 8 * g ≤ N ^ 5 := by
    have hc : (8 * 48 * 17) ^ 3 ≤ 10 ^ 12 := by norm_num
    have hpow : (8 * g) ^ 3 ≤ (N ^ 5) ^ 3 := by
      calc (8 * g) ^ 3 = 8 ^ 3 * st.B ^ 3 * K ^ 3 := by ring
        _ ≤ 8 ^ 3 * (48 ^ 3 * N ^ 8) * (17 * N ^ 2) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ inv.norm_bound) (Nat.pow_le_pow_left hKle 3)
        _ = (8 * 48 * 17) ^ 3 * N ^ 14 := by ring
        _ ≤ 10 ^ 12 * N ^ 14 := Nat.mul_le_mul_right _ hc
        _ ≤ N * N ^ 14 := Nat.mul_le_mul_right _ hbig
        _ = (N ^ 5) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by omega : 3 ≠ 0)).mp hpow
  have h2 : 12 * g ≤ N ^ 6 := by
    have hc : (12 * 48 * 17) ^ 3 ≤ 10 ^ 12 := by norm_num
    have hNle4 : N ≤ N ^ 4 := by
      calc N = N ^ 1 := by ring
        _ ≤ N ^ 4 := Nat.pow_le_pow_right hNpos (by omega)
    have hpow : (12 * g) ^ 3 ≤ (N ^ 6) ^ 3 := by
      calc (12 * g) ^ 3 = 12 ^ 3 * st.B ^ 3 * K ^ 3 := by ring
        _ ≤ 12 ^ 3 * (48 ^ 3 * N ^ 8) * (17 * N ^ 2) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ inv.norm_bound) (Nat.pow_le_pow_left hKle 3)
        _ = (12 * 48 * 17) ^ 3 * N ^ 14 := by ring
        _ ≤ 10 ^ 12 * N ^ 14 := Nat.mul_le_mul_right _ hc
        _ ≤ N * N ^ 14 := Nat.mul_le_mul_right _ hbig
        _ ≤ N ^ 4 * N ^ 14 := Nat.mul_le_mul_right _ hNle4
        _ = (N ^ 6) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by omega : 3 ≠ 0)).mp hpow
  have h3 : 28 * B' ≤ N ^ 12 := by
    have hc : 28 * 65 * stageC ^ 2 * 48 ≤ 10 ^ 12 := by norm_num [stageC]
    have hc3 : (28 * 65 * stageC ^ 2 * 48) ^ 3 ≤ N ^ 3 :=
      le_trans (Nat.pow_le_pow_left hc 3) (Nat.pow_le_pow_left hbig 3)
    have hN3le4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hNpos (by omega)
    have hpow : (28 * B') ^ 3 ≤ (N ^ 12) ^ 3 := by
      calc (28 * B') ^ 3
          ≤ (28 * (65 * st.B * (stageC * N ^ 4) ^ 2)) ^ 3 :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 28 hB'le) 3
        _ = (28 * 65 * stageC ^ 2) ^ 3 * st.B ^ 3 * N ^ 24 := by ring
        _ ≤ (28 * 65 * stageC ^ 2) ^ 3 * (48 ^ 3 * N ^ 8) * N ^ 24 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ inv.norm_bound)
        _ = (28 * 65 * stageC ^ 2 * 48) ^ 3 * N ^ 32 := by ring
        _ ≤ N ^ 3 * N ^ 32 := Nat.mul_le_mul_right _ hc3
        _ ≤ N ^ 4 * N ^ 32 := Nat.mul_le_mul_right _ hN3le4
        _ = (N ^ 12) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by omega : 3 ≠ 0)).mp hpow
  exact ⟨h1, h2, h3⟩

private lemma row_change_gap_le {st : Stage} (inv : StageInv st)
    (hbig : 10 ^ 12 ≤ st.seq.length) {i : ℕ} (hi : i < st.seq.length ^ 2) :
    (st.B * stepK st.seq.length st.d) *
        (rowIdx st.seq.length st.d (i + 1) - rowIdx st.seq.length st.d i) ≤
      (st.seq.length + i + 1) ^ 5 := by
  set N := st.seq.length
  set r := N ^ 2
  set K := stepK N st.d
  set g := st.B * K
  set R := stepBigR N st.d
  set H := stepH N st.d
  set B' := st.B + g * R
  set n := N + i + 1
  have hconst := large_stage_gap_constants inv hbig
  rcases hconst with ⟨h8g, h12g, h28B'⟩
  have hN3pos : 0 < N ^ 3 := Nat.pow_pos (by omega)
  have hr7pos : 0 < r ^ 7 := Nat.pow_pos (Nat.pow_pos (by omega))
  have ha1 : i ^ 3 / N ^ 3 ≤ (i + 1) ^ 3 / N ^ 3 :=
    Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.le_succ i) 3)
  have ha2 : H * i ^ 7 / r ^ 7 ≤ H * (i + 1) ^ 7 / r ^ 7 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.le_succ i) 7))
  have hjdiff :
      rowIdx N st.d (i + 1) - rowIdx N st.d i =
        ((i + 1) ^ 3 / N ^ 3 - i ^ 3 / N ^ 3) +
        (H * (i + 1) ^ 7 / r ^ 7 - H * i ^ 7 / r ^ 7) :=
    nat_add_sub_add ha1 ha2
  have hd1 : ((i + 1) ^ 3 / N ^ 3 - i ^ 3 / N ^ 3) * N ^ 3 ≤ 3 * (i + 1) ^ 2 + N ^ 3 :=
    le_trans (div_sub_div_mul_le (Nat.pow_le_pow_left (Nat.le_succ i) 3) hN3pos)
      (Nat.add_le_add_right (cube_diff_le i) (N ^ 3))
  have hd2 : (H * (i + 1) ^ 7 / r ^ 7 - H * i ^ 7 / r ^ 7) * r ^ 7 ≤
      7 * H * (i + 1) ^ 6 + r ^ 7 := by
    have hdiv := div_sub_div_mul_le
      (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.le_succ i) 7)) hr7pos
    rw [← Nat.mul_sub] at hdiv
    have h7 : H * ((i + 1) ^ 7 - i ^ 7) ≤ 7 * H * (i + 1) ^ 6 := by
      calc H * ((i + 1) ^ 7 - i ^ 7) ≤ H * (7 * (i + 1) ^ 6) :=
            Nat.mul_le_mul_left H (pow7_diff_le i)
        _ = 7 * H * (i + 1) ^ 6 := by ring
    exact le_trans hdiv (Nat.add_le_add_right h7 (r ^ 7))
  have hmul_j :
      (rowIdx N st.d (i + 1) - rowIdx N st.d i) * (N ^ 3 * r ^ 7) ≤
        2 * (N ^ 3 * r ^ 7) + 3 * (i + 1) ^ 2 * r ^ 7 + 7 * H * (i + 1) ^ 6 * N ^ 3 := by
    rw [hjdiff, Nat.add_mul]
    have hp1 : ((i + 1) ^ 3 / N ^ 3 - i ^ 3 / N ^ 3) * (N ^ 3 * r ^ 7) ≤
        (3 * (i + 1) ^ 2 + N ^ 3) * r ^ 7 := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hd1
    have hp2 : (H * (i + 1) ^ 7 / r ^ 7 - H * i ^ 7 / r ^ 7) * (N ^ 3 * r ^ 7) ≤
        (7 * H * (i + 1) ^ 6 + r ^ 7) * N ^ 3 := by
      rw [mul_comm (N ^ 3) (r ^ 7), ← mul_assoc]; exact Nat.mul_le_mul_right _ hd2
    calc ((i + 1) ^ 3 / N ^ 3 - i ^ 3 / N ^ 3) * (N ^ 3 * r ^ 7) +
          (H * (i + 1) ^ 7 / r ^ 7 - H * i ^ 7 / r ^ 7) * (N ^ 3 * r ^ 7)
        ≤ (3 * (i + 1) ^ 2 + N ^ 3) * r ^ 7 + (7 * H * (i + 1) ^ 6 + r ^ 7) * N ^ 3 :=
          Nat.add_le_add hp1 hp2
      _ = 2 * (N ^ 3 * r ^ 7) + 3 * (i + 1) ^ 2 * r ^ 7 + 7 * H * (i + 1) ^ 6 * N ^ 3 := by
          ring
  have hgH : g * H ≤ B' := by
    have hHR : H ≤ R := le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
    exact le_trans (Nat.mul_le_mul_left g hHR) (Nat.le_add_left _ _)
  have hN_le_n : N ≤ n := by omega
  have hi1_le_n : i + 1 ≤ n := by omega
  have hi1_le_r : i + 1 ≤ r := Nat.succ_le_of_lt hi
  have hr7_eq : r ^ 7 = N ^ 14 := by change (N ^ 2) ^ 7 = N ^ 14; ring
  have ht1 : (8 * g) * (N ^ 3 * r ^ 7) ≤ n ^ 5 * (N ^ 3 * r ^ 7) :=
    Nat.mul_le_mul_right _ (le_trans h8g (Nat.pow_le_pow_left hN_le_n 5))
  have ht2 : (12 * g) * (i + 1) ^ 2 * r ^ 7 ≤ n ^ 5 * (N ^ 3 * r ^ 7) := by
    calc (12 * g) * (i + 1) ^ 2 * r ^ 7
        ≤ N ^ 6 * n ^ 2 * r ^ 7 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h12g (Nat.pow_le_pow_left hi1_le_n 2))
      _ = N ^ 3 * n ^ 2 * (N ^ 3 * r ^ 7) := by ring
      _ ≤ n ^ 3 * n ^ 2 * (N ^ 3 * r ^ 7) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN_le_n 3))
      _ = n ^ 5 * (N ^ 3 * r ^ 7) := by ring
  have ht3 : (28 * B') * (i + 1) ^ 6 * N ^ 3 ≤ n ^ 5 * (N ^ 3 * r ^ 7) := by
    have hi6 : (i + 1) ^ 6 ≤ n ^ 5 * N ^ 2 := by
      calc (i + 1) ^ 6 = (i + 1) ^ 5 * (i + 1) := by ring
        _ ≤ n ^ 5 * N ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hi1_le_n 5) hi1_le_r
    calc (28 * B') * (i + 1) ^ 6 * N ^ 3
        ≤ N ^ 12 * (n ^ 5 * N ^ 2) * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h28B' hi6)
      _ = n ^ 5 * (N ^ 3 * N ^ 14) := by ring
      _ = n ^ 5 * (N ^ 3 * r ^ 7) := by rw [← hr7_eq]
  have h28gH : 4 * g * (7 * H * (i + 1) ^ 6 * N ^ 3) ≤ n ^ 5 * (N ^ 3 * r ^ 7) := by
    calc 4 * g * (7 * H * (i + 1) ^ 6 * N ^ 3)
        = (28 * (g * H)) * (i + 1) ^ 6 * N ^ 3 := by ring
      _ ≤ (28 * B') * (i + 1) ^ 6 * N ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 28 hgH))
      _ ≤ n ^ 5 * (N ^ 3 * r ^ 7) := ht3
  have hfull :
      (g * (rowIdx N st.d (i + 1) - rowIdx N st.d i)) * (4 * (N ^ 3 * r ^ 7)) ≤
        n ^ 5 * (4 * (N ^ 3 * r ^ 7)) := by
    calc (g * (rowIdx N st.d (i + 1) - rowIdx N st.d i)) * (4 * (N ^ 3 * r ^ 7))
        = 4 * g * ((rowIdx N st.d (i + 1) - rowIdx N st.d i) * (N ^ 3 * r ^ 7)) := by ring
      _ ≤ 4 * g * (2 * (N ^ 3 * r ^ 7) + 3 * (i + 1) ^ 2 * r ^ 7 +
            7 * H * (i + 1) ^ 6 * N ^ 3) := Nat.mul_le_mul_left (4 * g) hmul_j
      _ = (8 * g) * (N ^ 3 * r ^ 7) + (12 * g) * (i + 1) ^ 2 * r ^ 7 +
            4 * g * (7 * H * (i + 1) ^ 6 * N ^ 3) := by ring
      _ ≤ n ^ 5 * (N ^ 3 * r ^ 7) + n ^ 5 * (N ^ 3 * r ^ 7) + n ^ 5 * (N ^ 3 * r ^ 7) :=
          Nat.add_le_add (Nat.add_le_add ht1 ht2) h28gH
      _ ≤ n ^ 5 * (4 * (N ^ 3 * r ^ 7)) := by
          have : n ^ 5 * (4 * (N ^ 3 * r ^ 7)) =
              n ^ 5 * (N ^ 3 * r ^ 7) + n ^ 5 * (N ^ 3 * r ^ 7) +
              n ^ 5 * (N ^ 3 * r ^ 7) + n ^ 5 * (N ^ 3 * r ^ 7) := by ring
          omega
  exact Nat.le_of_mul_le_mul_right hfull (Nat.mul_pos (by norm_num) (Nat.mul_pos hN3pos hr7pos))

private lemma globalSeq_getElem_filler (m i : ℕ) (hi : i < (stage m).seq.length ^ 2) :
    globalSeq ((stage m).seq.length + i) = fillerFn (stage m) i := by
  have hlt : (stage m).seq.length + i < (stage (m + 1)).seq.length := by
    rw [stage_len_succ]; omega
  have hif : i < (stepFillers (stage m)).length := by rw [stepFillers_length]; exact hi
  rw [globalSeq_eq_stage hlt]
  have h1 := getElem_append3_mid (stage m).seq (stepFillers (stage m)) (stepDense (stage m))
    i hif hlt
  rw [show (stage (m + 1)).seq[(stage m).seq.length + i]'hlt =
      (stepFillers (stage m))[i]'hif from h1]
  simp [stepFillers]

private lemma globalSeq_getElem_dense (m t : ℕ) (ht : t < stepk (stage m).seq.length) :
    globalSeq ((stage m).seq.length + (stage m).seq.length ^ 2 + t) = denseFn (stage m) t := by
  have hlt : (stage m).seq.length + (stage m).seq.length ^ 2 + t < (stage (m + 1)).seq.length := by
    rw [stage_len_succ]; omega
  have htd : t < (stepDense (stage m)).length := by rw [stepDense_length]; exact ht
  rw [globalSeq_eq_stage hlt]
  have hidx : (stage m).seq.length + (stage m).seq.length ^ 2 + t =
      (stage m).seq.length + (stepFillers (stage m)).length + t := by
    rw [stepFillers_length]
  have hlt' : (stage m).seq.length + (stepFillers (stage m)).length + t <
      (((stage m).seq ++ stepFillers (stage m)) ++ stepDense (stage m)).length := by
    rw [← hidx]; exact hlt
  have h1 := getElem_append3_right (stage m).seq (stepFillers (stage m)) (stepDense (stage m))
    t htd hlt'
  have h2 : (stage (m + 1)).seq[(stage m).seq.length + (stage m).seq.length ^ 2 + t]'hlt =
      (stepDense (stage m))[t]'htd :=
    (getElem_idx_eq hidx hlt hlt').trans h1
  rw [h2]
  simp [stepDense]

private lemma gap_le_pow5 (n : ℕ) (hn : (stage 2).seq.length ≤ n) :
    globalSeq n - globalSeq (n - 1) ≤ n ^ 5 := by
  rcases exists_stage_of_ge n hn with ⟨m, hm2, hNle, hnlt⟩
  rw [stage_len_succ] at hnlt
  set st := stage m with hst_def
  have inv : StageInv st := stage_inv m
  set N := st.seq.length
  set r := N ^ 2
  set K := stepK N st.d
  set g := st.B * K
  set k := stepk N
  set R := stepBigR N st.d
  have hbig : 10 ^ 12 ≤ N := le_trans stage2_len_ge (stage_len_mono hm2)
  have hconst := large_stage_gap_constants inv hbig
  have hp := step_param_bounds inv.len_ge inv.B_pos inv.d_pos inv.d_le_sq
  have hN2 : 4 ≤ r := by change 4 ≤ N ^ 2; nlinarith [inv.len_ge]
  have hKpos : 1 ≤ K := by have h1 : 16 * N ^ 2 ≤ K := hp.2.1; have h2 : 4 ≤ N ^ 2 := hN2; omega
  have hgpos : 1 ≤ g := Nat.mul_pos inv.B_pos hKpos
  have hh_le_g : st.h ≤ g :=
    Nat.le_of_dvd hgpos (dvd_trans inv.h_dvd_Bd (Nat.mul_dvd_mul_left st.B hp.1))
  have hg_le_n5 : g ≤ n ^ 5 :=
    le_trans (by omega : g ≤ 8 * g) (le_trans hconst.1 (Nat.pow_le_pow_left hNle 5))
  have hh_le_n5 : st.h ≤ n ^ 5 := le_trans hh_le_g hg_le_n5
  by_cases hcase1 : n = N
  · rw [hcase1]
    have hprev : globalSeq (N - 1) = st.B - st.h := by
      have hlt : N - 1 < N := by have := inv.len_ge; omega
      rw [globalSeq_eq_stage (m := m) hlt]
      exact inv.last_eq hlt
    have hcur : globalSeq N = st.B := by
      have h0 : 0 < r := by omega
      have hf := globalSeq_getElem_filler m 0 h0
      rw [Nat.add_zero] at hf
      rw [hf]
      unfold fillerFn
      rw [rowIdx_zero]
      simp [rowPos, hst_def]
    rw [hcur, hprev]
    have := inv.h_le_B
    have hh_le_N5 : st.h ≤ N ^ 5 := by rwa [← hcase1]
    omega
  · by_cases hcase2 : n ≤ N + r
    · set i := n - N - 1
      have hi : i < r := by omega
      have hn_eq : n = N + i + 1 := by omega
      have hnm1_eq : n - 1 = N + i := by omega
      have hprev : globalSeq (n - 1) = fillerFn st i := by
        rw [hnm1_eq]; exact globalSeq_getElem_filler m i hi
      by_cases hi1 : i + 1 < r
      · have hcur : globalSeq n = fillerFn st (i + 1) := by
          rw [show n = N + (i + 1) by omega]
          exact globalSeq_getElem_filler m (i + 1) hi1
        rw [hcur, hprev]
        by_cases hjeq : rowIdx N st.d (i + 1) = rowIdx N st.d i
        · have hpos_succ : rowPos N st.d (i + 1) = rowPos N st.d i + 1 := by
            unfold rowPos
            have hset :
                (Finset.range (i + 1)).filter (fun a => rowIdx N st.d a = rowIdx N st.d (i + 1)) =
                  insert i ((Finset.range i).filter (fun a => rowIdx N st.d a = rowIdx N st.d i)) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
              constructor
              · intro ha
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha.1) with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨hlt, ha.2.trans hjeq⟩
              · intro ha
                rcases ha with rfl | ⟨hlt, heq⟩
                · exact ⟨Nat.lt_succ_self i, hjeq.symm⟩
                · exact ⟨lt_trans hlt (Nat.lt_succ_self i), heq.trans hjeq.symm⟩
            have hnot : i ∉
                (Finset.range i).filter (fun a => rowIdx N st.d a = rowIdx N st.d i) := by
              simp
            rw [hset, Finset.card_insert_of_notMem hnot]
          change (st.B + g * rowIdx N st.d (i + 1) + st.h * rowPos N st.d (i + 1)) -
            (st.B + g * rowIdx N st.d i + st.h * rowPos N st.d i) ≤ n ^ 5
          rw [hjeq, hpos_succ]
          have : st.h * (rowPos N st.d i + 1) = st.h * rowPos N st.d i + st.h := by ring
          omega
        · have hjlt : rowIdx N st.d i < rowIdx N st.d (i + 1) :=
            lt_of_le_of_ne (rowIdx_mono N st.d (Nat.le_succ i)) (Ne.symm hjeq)
          have hpos_zero : rowPos N st.d (i + 1) = 0 := by
            unfold rowPos
            refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha => ?_)
            have hale : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have : rowIdx N st.d a ≤ rowIdx N st.d i := rowIdx_mono N st.d hale
            omega
          have hgap_le : fillerFn st (i + 1) - fillerFn st i ≤
              g * (rowIdx N st.d (i + 1) - rowIdx N st.d i) := by
            change (st.B + g * rowIdx N st.d (i + 1) + st.h * rowPos N st.d (i + 1)) -
              (st.B + g * rowIdx N st.d i + st.h * rowPos N st.d i) ≤ _
            rw [hpos_zero, mul_zero, add_zero, Nat.mul_sub]
            omega
          have hrc := row_change_gap_le inv hbig hi
          rw [← hn_eq] at hrc
          exact le_trans hgap_le hrc
      · have hi_eq : i + 1 = r := by omega
        have hkpos : 0 < k := by have := hp.2.2.2.2.2.2.1; omega
        have hcur : globalSeq n = denseFn st 0 := by
          rw [show n = N + r + 0 by omega]
          exact globalSeq_getElem_dense m 0 hkpos
        have hRkN3 : k + N ^ 3 ≤ R := by
          have h1 : 2 * k < R := hp.2.2.2.2.2.1
          have h2 : N ^ 3 < k := hp.2.2.2.2.2.2.1
          omega
        have hden0 : denseFn st 0 = st.B + g * rowIdx N st.d (i + 1) := by
          change st.B + g * (R - k + 0) = st.B + g * rowIdx N st.d (i + 1)
          rw [add_zero, hi_eq, rowIdx_at_r inv.len_ge hRkN3]
        rw [hcur, hden0, hprev]
        have hgap_le : (st.B + g * rowIdx N st.d (i + 1)) - fillerFn st i ≤
            g * (rowIdx N st.d (i + 1) - rowIdx N st.d i) := by
          change (st.B + g * rowIdx N st.d (i + 1)) -
            (st.B + g * rowIdx N st.d i + st.h * rowPos N st.d i) ≤ _
          rw [Nat.mul_sub]
          omega
        have hrc := row_change_gap_le inv hbig hi
        rw [← hn_eq] at hrc
        exact le_trans hgap_le hrc
    · set t := n - (N + r) - 1
      have ht1 : t + 1 < k := by omega
      have ht : t < k := by omega
      have hprev : globalSeq (n - 1) = denseFn st t := by
        rw [show n - 1 = N + r + t by omega]
        exact globalSeq_getElem_dense m t ht
      have hcur : globalSeq n = denseFn st (t + 1) := by
        rw [show n = N + r + (t + 1) by omega]
        exact globalSeq_getElem_dense m (t + 1) ht1
      rw [hcur, hprev]
      have hdiff : denseFn st (t + 1) - denseFn st t = g := by
        change (st.B + g * (R - k + (t + 1))) - (st.B + g * (R - k + t)) = g
        have : st.B + g * (R - k + (t + 1)) = st.B + g * (R - k + t) + g := by ring
        omega
      rw [hdiff]
      exact hg_le_n5

private theorem main_proof :
(
letI := Classical.propDecidable;
let rSums (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {s | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ T.card = r ∧ ∑ x ∈ T, x = s};
let IsAdmissible (A : Set ℕ) : Prop :=
  (Set.Ici (1 : ℕ)).PairwiseDisjoint (rSums A);
let gap (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) n - Nat.nth (· ∈ A) (n - 1);
∃ c : ℝ, c < 3 + 2 * Real.sqrt 2 ∧
  ∃ A : Set ℕ, A.Infinite ∧ IsAdmissible A ∧
    ∀ᶠ n : ℕ in Filter.atTop, (gap A n : ℝ) ≤ (n : ℝ) ^ c
) := by
  have hc : (5 : ℝ) < 3 + 2 * Real.sqrt 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  refine ⟨(5 : ℝ), hc, globalSet, globalSet_infinite, ?_, ?_⟩
  · intro r1 _hr1 r2 _hr2 hne
    refine Set.disjoint_left.mpr fun s hs1 hs2 => ?_
    rcases hs1 with ⟨T1, hT1, hc1, hs1⟩
    rcases hs2 with ⟨T2, hT2, hc2, hs2⟩
    have hceq := globalSet_card_eq_of_sum_eq hT1 hT2 (hs1.trans hs2.symm)
    exact hne (hc1.symm.trans (hceq.trans hc2))
  · refine Filter.eventually_atTop.mpr ⟨(stage 2).seq.length, fun n hn => ?_⟩
    show ((Nat.nth (· ∈ globalSet) n - Nat.nth (· ∈ globalSet) (n - 1) : ℕ) : ℝ) ≤
      (n : ℝ) ^ (5 : ℝ)
    rw [nth_globalSet_eq n, nth_globalSet_eq (n - 1)]
    have h5 : (n : ℝ) ^ (5 : ℝ) = ((n ^ 5 : ℕ) : ℝ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    rw [h5]
    exact Nat.cast_le.mpr (gap_le_pow5 n hn)

end ErdosP875Proof

theorem Conjectures.Erdos.P875 :
(
letI := Classical.propDecidable;
let rSums (A : Set ℕ) (r : ℕ) : Set ℕ :=
  {s | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ A ∧ T.card = r ∧ ∑ x ∈ T, x = s};
let IsAdmissible (A : Set ℕ) : Prop :=
  (Set.Ici (1 : ℕ)).PairwiseDisjoint (rSums A);
let gap (A : Set ℕ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A) n - Nat.nth (· ∈ A) (n - 1);
∃ c : ℝ, c < 3 + 2 * Real.sqrt 2 ∧
  ∃ A : Set ℕ, A.Infinite ∧ IsAdmissible A ∧
    ∀ᶠ n : ℕ in Filter.atTop, (gap A n : ℝ) ≤ (n : ℝ) ^ c
) :=
  ErdosP875Proof.main_proof
