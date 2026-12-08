import Conjectures.Erdos.P1186.M01
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.SplitIfs

/- M21: SHARED KRONECKER-SUBSTITUTION GMP DOT-PRODUCT CHECKER (ADAPTS MIDDLE_DIGIT / GRAMPACKING FROM PR #24918, APACHE-2.0).
   ADAPTED FROM LEFTTOSOLVE2/OPEN-MATH-AGENTS (43b93376863504b013d32a228979b5b85199cabd), APACHE-2.0.
   UPSTREAM CREDITS, FULL APACHE-2.0, MIT, CC BY 4.0, AND NOTICES IN CONJECTURES.ERDOS.P1186. -/

namespace Erdos1186Port.Kronecker

def tableAt (t : List (List ℕ)) (i : ℕ) : ℕ :=
  (t.getD (i / 12) []).getD (i % 12) 0

def packUp (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, k => f k + (packUp w f m (k + 1) <<< w)

theorem packUp_eq (w : ℕ) (f : ℕ → ℕ) :
    ∀ m k : ℕ, packUp w f m k = ∑ i ∈ Finset.range m, f (k + i) * (2 ^ w) ^ i
  | 0, _ => by simp [packUp]
  | m + 1, k => by
    rw [packUp, packUp_eq w f m (k + 1), Nat.shiftLeft_eq, Finset.sum_mul, Finset.sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm]
    apply congrArg (· + f k)
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← pow_succ, show k + 1 + i = k + (i + 1) by omega]

def packDown (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (packDown w f k <<< w) + f k

theorem packDown_eq (w : ℕ) (f : ℕ → ℕ) :
    ∀ n : ℕ, packDown w f n = ∑ j ∈ Finset.range n, f j * (2 ^ w) ^ (n - 1 - j)
  | 0 => by simp [packDown]
  | n + 1 => by
    rw [packDown, packDown_eq w f n, Nat.shiftLeft_eq, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    apply congrArg (· + f n)
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n - j by omega]

def packSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => packSum f k + f k

theorem packSum_eq (f : ℕ → ℕ) : ∀ n : ℕ, packSum f n = ∑ k ∈ Finset.range n, f k
  | 0 => by simp [packSum]
  | n + 1 => by rw [packSum, Finset.sum_range_succ, packSum_eq f n]

theorem digit_pack (B : ℕ) (hB : 0 < B) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ a < n, d a < B) →
    ∀ a < n, ((∑ c ∈ Finset.range n, d c * B ^ c) / B ^ a) % B = d a := by
  intro n
  induction n with
  | zero => intro d _ a ha; exact absurd ha (Nat.not_lt_zero _)
  | succ n ih =>
    intro d hd a ha
    have hd0 : d 0 < B := hd 0 (Nat.succ_pos n)
    have e : ∑ c ∈ Finset.range (n + 1), d c * B ^ c =
        d 0 + B * ∑ c ∈ Finset.range n, d (c + 1) * B ^ c := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one]
      rw [add_comm]
      apply congrArg (d 0 + ·)
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [e]
    have hdiv : (d 0 + B * ∑ c ∈ Finset.range n, d (c + 1) * B ^ c) / B =
        ∑ c ∈ Finset.range n, d (c + 1) * B ^ c := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd0, zero_add]
    cases a with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    | succ a =>
      have ha' : a < n := by omega
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (fun c => d (c + 1)) (fun c hc => hd (c + 1) (by omega)) a ha'

def convolution (n : ℕ) (x y : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i + (n - 1 - j) = k then x i * y j else 0

theorem middle_digit_tight (n base bound : ℕ) (hn : 0 < n) (hb : n * (bound * bound) < base)
    (x y : ℕ → ℕ) (hx : ∀ i < n, x i ≤ bound) (hy : ∀ i < n, y i ≤ bound) :
    ((∑ i ∈ Finset.range n, x i * base ^ i) *
      (∑ j ∈ Finset.range n, y j * base ^ (n - 1 - j)) / base ^ (n - 1)) % base =
      ∑ i ∈ Finset.range n, x i * y i := by
  have hd (k : ℕ) : convolution n x y k < base := by
    apply lt_of_le_of_lt _ hb
    unfold convolution
    calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
            (if i + (n - 1 - j) = k then x i * y j else 0)
        ≤ ∑ _i ∈ Finset.range n, bound * bound := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hle : ∀ j ∈ Finset.range n,
              (if i + (n - 1 - j) = k then x i * y j else 0) ≤
              (if i + (n - 1) - k = j then bound * bound else 0) := by
            intro j hj
            have hj' := Finset.mem_range.mp hj
            by_cases h1 : i + (n - 1 - j) = k
            · have h2 : i + (n - 1) - k = j := by omega
              simp only [h1, h2, ite_true]
              exact Nat.mul_le_mul (hx i hi') (hy j hj')
            · simp only [h1, ite_false]
              exact Nat.zero_le _
          refine (Finset.sum_le_sum hle).trans ?_
          rw [Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
      _ = n * (bound * bound) := by simp
  have he : ∑ k ∈ Finset.range (2 * n), convolution n x y k * base ^ k =
      (∑ i ∈ Finset.range n, x i * base ^ i) *
        (∑ j ∈ Finset.range n, y j * base ^ (n - 1 - j)) := by
    unfold convolution
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hik : i + (n - 1 - j) ∈ Finset.range (2 * n) := by simp; omega
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [hik, ite_true, pow_add]
    ring
  have hbase : 0 < base := lt_of_le_of_lt (Nat.zero_le _) hb
  have hdigit := digit_pack base hbase (2 * n) (convolution n x y) (fun k _ => hd k) (n - 1) (by omega)
  rw [← he, hdigit]
  unfold convolution
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  calc ∑ j ∈ Finset.range n, (if i + (n - 1 - j) = n - 1 then x i * y j else 0)
      = ∑ j ∈ Finset.range n, (if i = j then x i * y j else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hiff : i + (n - 1 - j) = n - 1 ↔ i = j := by omega
        simp only [hiff]
    _ = x i * y i := by
        rw [Finset.sum_ite_eq]
        simp only [hi, ite_true]

structure KPack where
  n : ℕ
  width : ℕ
  offset : ℕ
  fwd : List (List ℕ)
  bwd : List (List ℕ)
  tot : List ℕ

def KPack.dig (p : KPack) (i k : ℕ) : ℕ :=
  (tableAt p.fwd i >>> (p.width * k)) &&& ((1 <<< p.width) - 1)

def KPack.val (p : KPack) (i k : ℕ) : ℤ :=
  (p.dig i k : ℤ) - (p.offset : ℤ)

def KPack.readDot (p : KPack) (i j : ℕ) : ℤ :=
  let v := ((tableAt p.fwd i * tableAt p.bwd j) >>> (p.width * (p.n - 1))) % (2 ^ p.width)
  (v : ℤ) - (p.offset : ℤ) * ((p.tot.getD i 0 : ℤ) + (p.tot.getD j 0 : ℤ)) +
    (p.n : ℤ) * (p.offset : ℤ) ^ 2

def KPack.check (p : KPack) (i : ℕ) : Bool :=
  (List.range p.n).all (fun k => decide (p.dig i k ≤ 2 * p.offset)) &&
    decide (tableAt p.fwd i = packUp p.width (p.dig i) p.n 0 ∧
      tableAt p.bwd i = packDown p.width (p.dig i) p.n ∧
      p.tot.getD i 0 = packSum (p.dig i) p.n)

theorem KPack.dot_correct (p : KPack) (hn : 0 < p.n)
    (hb : p.n * (2 * p.offset * (2 * p.offset)) < 2 ^ p.width)
    (i j : ℕ) (hi : p.check i = true) (hj : p.check j = true) :
    p.readDot i j = ∑ k ∈ Finset.range p.n, p.val i k * p.val j k := by
  unfold KPack.check at hi hj
  rw [Bool.and_eq_true] at hi hj
  obtain ⟨hib, hiw⟩ := hi
  obtain ⟨hjb, hjw⟩ := hj
  have Bi (k : ℕ) (hk : k < p.n) : p.dig i k ≤ 2 * p.offset :=
    of_decide_eq_true (List.all_eq_true.mp hib k (List.mem_range.mpr hk))
  have Bj (k : ℕ) (hk : k < p.n) : p.dig j k ≤ 2 * p.offset :=
    of_decide_eq_true (List.all_eq_true.mp hjb k (List.mem_range.mpr hk))
  obtain ⟨hif, _, hit⟩ := of_decide_eq_true hiw
  obtain ⟨_, hjr, hjt⟩ := of_decide_eq_true hjw
  rw [packUp_eq] at hif
  simp only [Nat.zero_add] at hif
  rw [packDown_eq] at hjr
  rw [packSum_eq] at hit hjt
  have h := middle_digit_tight p.n (2 ^ p.width) (2 * p.offset) hn hb (p.dig i) (p.dig j) Bi Bj
  unfold KPack.readDot
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, pow_mul, hif, hjr, h, hit, hjt]
  push_cast
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  have hconst : (p.n : ℤ) * (p.offset : ℤ) ^ 2 = ∑ _k ∈ Finset.range p.n, (p.offset : ℤ) ^ 2 := by
    simp
  rw [hconst, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold KPack.val
  ring

theorem KPack.dot_symm_correct (p : KPack) (hn : 0 < p.n)
    (hb : p.n * (2 * p.offset * (2 * p.offset)) < 2 ^ p.width)
    (hchk : ∀ a < p.n, p.check a = true) {i j : ℕ} (hi : i < p.n) (hj : j < p.n) :
    p.readDot (min i j) (max i j) = ∑ k ∈ Finset.range p.n, p.val i k * p.val j k := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
    exact p.dot_correct hn hb i j (hchk i hi) (hchk j hj)
  · rw [min_eq_right hji, max_eq_left hji, p.dot_correct hn hb j i (hchk j hj) (hchk i hi)]
    apply Finset.sum_congr rfl
    intro k _
    ring

def KPack.quickDom (N : ℕ → ℕ → ℤ) (p : KPack) (i : ℕ) : Bool :=
  decide ((packSum (fun j => (N i j - p.readDot i j).natAbs) p.n : ℤ) ≤
    2 * (N i i - p.readDot i i))

theorem KPack.dom_of_quick (p : KPack) (N : ℕ → ℕ → ℤ) (hn : 0 < p.n)
    (hb : p.n * (2 * p.offset * (2 * p.offset)) < 2 ^ p.width)
    (hchk : ∀ a < p.n, p.check a = true) {i : ℕ} (hi : i < p.n)
    (hq : p.quickDom N i = true) :
    (∑ j ∈ Finset.range p.n, |N i j - ∑ k ∈ Finset.range p.n, p.val i k * p.val j k|) ≤
      2 * (N i i - ∑ k ∈ Finset.range p.n, p.val i k * p.val i k) := by
  have hh := of_decide_eq_true hq
  rw [packSum_eq, Nat.cast_sum] at hh
  rw [← p.dot_correct hn hb i i (hchk i hi) (hchk i hi)]
  calc ∑ j ∈ Finset.range p.n, |N i j - ∑ k ∈ Finset.range p.n, p.val i k * p.val j k|
      = ∑ j ∈ Finset.range p.n, ((N i j - p.readDot i j).natAbs : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← p.dot_correct hn hb i j (hchk i hi) (hchk j (Finset.mem_range.mp hj)),
          Int.natCast_natAbs]
    _ ≤ 2 * (N i i - p.readDot i i) := hh

def KPack.rows (p : KPack) : List (List ℤ) :=
  (List.range p.n).map fun i => (List.range p.n).map (p.val i)

theorem KPack.rows_length (p : KPack) : p.rows.length = p.n := by
  simp [KPack.rows]

theorem KPack.rows_getD (p : KPack) {i : ℕ} (hi : i < p.n) :
    p.rows.getD i [] = (List.range p.n).map (p.val i) := by
  simp [KPack.rows, List.getD_eq_getElem?_getD, List.getElem?_range hi]

theorem KPack.row_getD (p : KPack) (i : ℕ) {k : ℕ} (hk : k < p.n) :
    ((List.range p.n).map (p.val i)).getD k 0 = p.val i k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hk]

theorem all_of_range' {f : ℕ → Bool} {a len : ℕ} (h : (List.range' a len).all f = true) :
    ∀ i, a ≤ i → i < a + len → f i = true := by
  intro i ha hb
  exact List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - a, by omega, by omega⟩)

end Erdos1186Port.Kronecker
