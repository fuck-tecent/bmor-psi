import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring

namespace Pal

def corr (a : ℕ → ℝ) (h n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, a j * a (j+h)

def Bound (a : ℕ → ℝ) (L h : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ n ≤ L - h, |corr a h n| ≤ b

def len : ℕ → ℕ
  | 0 => 0
  | k + 1 => len k + 4^k + 4^k + len k

def joinSeq (a : ℕ → ℝ) (L : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < L then a i else d (i - L)

def revSeq (r : ℕ → ℝ) (M i : ℕ) : ℝ := r (M - 1 - i)

def P (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | k + 1 => joinSeq (joinSeq (joinSeq (P r k) (len k) r)
      (len k + 4^k) (revSeq r (4^k))) (len k + 4^k + 4^k) (P r k)

private theorem join_sign {a d : ℕ → ℝ} (ha : ∀ i, a i = 1 ∨ a i = -1)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (L i : ℕ) :
    joinSeq a L d i = 1 ∨ joinSeq a L d i = -1 := by
  unfold joinSeq
  split
  · exact ha _
  · exact hd _

private theorem join_bound {a d : ℕ → ℝ} {L M h : ℕ} {b c : ℝ}
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hb : Bound a L h b) (hc : Bound d M h c) :
    Bound (joinSeq a L d) (L + M) h (b + c + h) := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  refine ⟨add_nonneg (add_nonneg hb.1 hc.1) hh, ?_⟩
  intro n hn
  let z := joinSeq a L d
  let u := min n L
  let v := min u (L - h)
  have hu : u + (n - u) = n := by unfold u; omega
  have hv : v + (u - v) = u := by unfold v; omega
  let err := ∑ j ∈ Finset.range (u - v), z (v + j) * z (v + j + h)
  have ef : corr z h n = corr a h v + err + corr d h (n - u) := by
    dsimp only [corr, err]
    conv_lhs => rw [← hu, Finset.sum_range_add]
    apply congrArg₂ (· + ·)
    · conv_lhs => rw [← hv, Finset.sum_range_add]
      apply congrArg (· + err)
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have iL : i + h < L := by unfold v at hi'; omega
      simp only [z, joinSeq, ite_eq_left iL, ite_eq_left (show i < L by omega)]
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have uu : u = L := by unfold u at *; omega
      simp only [z, joinSeq, uu, ite_eq_right (show ¬ L + i < L by omega),
        ite_eq_right (show ¬ L + i + h < L by omega), show L + i - L = i by omega,
        show L + i + h - L = i + h by omega]
  have he : |err| ≤ h := by
    have one (i : ℕ) : |z i| = 1 := by
      change |joinSeq a L d i| = 1
      rcases join_sign ha hd L i with hi | hi <;> simp [hi]
    have hle : u - v ≤ h := by unfold v u; omega
    calc
      _ ≤ ∑ j ∈ Finset.range (u - v), |z (v + j) * z (v + j + h)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ((u - v : ℕ) : ℝ) := by simp [abs_mul, one]
      _ ≤ (h : ℝ) := Nat.cast_le.mpr hle
  change |corr z h n| ≤ _
  rw [ef]
  have h₁ := hb.2 v (min_le_right _ _)
  have h₂ := hc.2 (n-u) (by unfold u; omega)
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ he))
    h₂).trans (by linarith))

private theorem rev_bound {r : ℕ → ℝ} {M h : ℕ} {c : ℝ} (hc : Bound r M h c) :
    Bound (revSeq r M) M h (2*c) := by
  refine ⟨by linarith [hc.1], ?_⟩
  intro n hn
  let d := M - h - n
  have hd : d + n = M - h := Nat.sub_add_cancel hn
  have hf : corr (revSeq r M) h n = corr r h (M-h) - corr r h d := by
    rw [eq_sub_iff_add_eq, add_comm]
    unfold corr
    conv_rhs => rw [← hd, Finset.sum_range_add]
    apply congrArg (_ + ·)
    rw [← Finset.sum_range_reflect (fun i => r (d + i) * r (d + i + h)) n]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [revSeq, show d + (n - 1 - i) = M - 1 - (i+h) by unfold d; omega,
      show M - 1 - (i+h) + h = M - 1 - i by omega, mul_comm]
  rw [hf]
  exact (abs_sub _ _).trans ((add_le_add (hc.2 _ le_rfl) (hc.2 d (Nat.sub_le _ _))).trans
    (by linarith))

private theorem P_sign {r : ℕ → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1) (k : ℕ) :
    ∀ j, P r k j = 1 ∨ P r k j = -1 := by
  induction k with
  | zero => intro j; exact .inl rfl
  | succ k ih =>
    rw [P]
    exact join_sign (join_sign (join_sign ih hr _) (fun i => hr (4^k-1-i)) _) ih _

theorem step {r : ℕ → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1)
    {k h : ℕ} {b c : ℝ} (hp : Bound (P r k) (len k) h b) (hc : Bound r (4^k) h c) :
    Bound (P r (k+1)) (len (k+1)) h (2*b + 3*c + 3*h) := by
  have hs := P_sign hr k
  have hv : ∀ i, revSeq r (4^k) i = 1 ∨ revSeq r (4^k) i = -1 := fun i => hr _
  have hj := join_bound hs hr hp hc
  have hk := join_bound (join_sign hs hr (len k)) hv hj (rev_bound hc)
  have hl := join_bound (join_sign (join_sign hs hr (len k)) hv (len k + 4^k)) hs hk hp
  rw [P, len]
  rw [show 2*b + 3*c + 3*h = b + c + h + 2*c + h + b + h by linarith]
  exact hl

theorem len_ge (k : ℕ) : k ≤ len k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [len]
    have : 0 < (4 : ℕ)^k := Nat.pow_pos (by decide)
    omega

def seq (r : ℕ → ℝ) (j : ℕ) : ℝ := P r (j+1) j

theorem seq_sign {r : ℕ → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1) (j : ℕ) :
    seq r j = 1 ∨ seq r j = -1 := P_sign hr (j+1) j

private theorem P_left (r : ℕ → ℝ) (k j : ℕ) (hj : j < len k) :
    P r (k+1) j = P r k j := by
  rw [P]
  simp only [joinSeq, ite_eq_left hj, ite_eq_left (show j < len k + 4^k from Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)),
    ite_eq_left (show j < len k + 4^k + 4^k from Nat.lt_of_lt_of_le hj ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))]

private theorem agree (r : ℕ → ℝ) (k j : ℕ) (hj : j < len k) (l : ℕ) (hl : k ≤ l) :
    P r l j = P r k j ∧ j < len l := by
  induction l, hl using Nat.le_induction with
  | base => exact ⟨rfl, hj⟩
  | succ l _ ih =>
    exact ⟨(P_left r l j ih.2).trans ih.1, by rw [len]; exact Nat.lt_of_lt_of_le ih.2 (Nat.le_add_left _ _)⟩

theorem prefix_eq (r : ℕ → ℝ) (k j : ℕ) (hj : j < len k) : P r k j = seq r j := by
  rcases le_total k (j+1) with ha | hb
  · exact (agree r k j hj (j+1) ha).1.symm
  · exact (agree r (j+1) j (len_ge (j+1)) k hb).1

private theorem P_pal (r : ℕ → ℝ) (k : ℕ) :
    ∀ j < len k, P r k j = P r k (len k - 1 - j) := by
  induction k with
  | zero => simp [len]
  | succ k ih =>
    let L := len k
    let M : ℕ := 4^k
    let D := L + M + M + L
    have left (i : ℕ) (hi : i < L + M) :
        P r (k+1) i = P r (k+1) (D - 1 - i) := by
      have hL : i < L + M + M := Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
      have hR : L + M ≤ D - 1 - i := by unfold D; omega
      rw [P]
      change joinSeq (joinSeq (joinSeq (P r k) L r) (L + M) (revSeq r M))
          (L + M + M) (P r k) i =
        joinSeq (joinSeq (joinSeq (P r k) L r) (L + M) (revSeq r M))
          (L + M + M) (P r k) (D - 1 - i)
      by_cases ha : i < L
      · have h : ¬ D - 1 - i < L + M + M := by unfold D; omega
        simp only [joinSeq, ite_eq_left ha, ite_eq_left hi, ite_eq_left hL, ite_eq_right h,
          show D - 1 - i - (L + M + M) = L - 1 - i by unfold D; omega]
        exact ih i ha
      · have h : D - 1 - i < L + M + M := by unfold D; omega
        simp only [joinSeq, ite_eq_right ha, ite_eq_left hi, ite_eq_left hL, ite_eq_left h,
          ite_eq_right (not_lt.mpr hR), revSeq,
          show M - 1 - (D - 1 - i - (L + M)) = i - L by unfold D; omega]
    intro j hj
    rw [len] at hj ⊢
    change j < D at hj
    change P r (k+1) j = P r (k+1) (D - 1 - j)
    by_cases hl : j < L + M
    · exact left j hl
    · have hh := left (D - 1 - j) (by unfold D at *; omega)
      rwa [show D - 1 - (D - 1 - j) = j by omega, eq_comm] at hh

theorem palindrome (r : ℕ → ℝ) (k j : ℕ) (hj : j < len k) :
    seq r j = seq r (len k - 1 - j) := by
  rw [← prefix_eq r k j hj, ← prefix_eq r k (len k - 1 - j) (by omega)]
  exact P_pal r k j hj

end Pal

namespace RSPal
open Finset

def rs : ℕ → ℝ :=
  Nat.binaryRec (motive := fun _ => ℝ) 1 (fun b n x => if b then (-1:ℝ)^n * x else x)

theorem rs_even (n : ℕ) : rs (2*n) = rs n := by
  rw [← Nat.bit_false_apply]
  unfold rs
  rw [Nat.binaryRec_eq _ _ (Or.inl rfl)]
  rfl

theorem rs_odd (n : ℕ) : rs (2*n+1) = (-1:ℝ)^n * rs n := by
  rw [← Nat.bit_true_apply]
  unfold rs
  rw [Nat.binaryRec_eq _ _ (Or.inl rfl)]
  rfl

theorem rs_abs (n : ℕ) : |rs n| = 1 := by
  induction n using Nat.binaryRec with
  | zero => exact abs_one
  | bit b n ih =>
    cases b with
    | false => rw [Nat.bit_false_apply,rs_even,ih]
    | true => rw [Nat.bit_true_apply,rs_odd,abs_mul,abs_pow,abs_neg,abs_one,one_pow,ih,one_mul]

def C (h : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, b^i * rs i * rs (i+h)

lemma C_add (h : ℕ) (b : ℝ) (n : ℕ) :
    C h b (n+1) = C h b n + b^n * rs n * rs (n+h) := sum_range_succ _ _

lemma C_bound (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) : |C h b n| ≤ n := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [C_add,Nat.cast_succ]
    apply (abs_add_le _ _).trans
    apply add_le_add ih
    simp [abs_mul, abs_pow, hb, rs_abs]

lemma C_half (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) :
    |C h b n| ≤ |C h b (2*(n/2))| + 1 := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he|he
  · exact le_add_of_le_of_nonneg (le_of_eq (congrArg (fun i => |C h b i|) he)) zero_le_one
  · conv_lhs => rw [he, C_add]
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    simp [abs_mul, abs_pow, hb, rs_abs]

lemma pow_even {b : ℝ} (hb : |b| = 1) (n : ℕ) : b^(2*n) = 1 := by
  rw [pow_mul, ← sq_abs, hb, one_pow, one_pow]

lemma C_even (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) :
    C (2*h) b (2*n) = (1+b*(-1)^h) * C h 1 n := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [Nat.mul_succ, C_add, C_add, ih, C_add, pow_succ b (2*n), pow_even hb,
      show 2*n+1+2*h=2*(n+h)+1 by omega, show 2*n+2*h=2*(n+h) by omega,
      rs_even, rs_even, rs_odd, rs_odd, pow_add, one_pow]
    have hsq : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,Nat.mul_comm]; exact pow_even (by norm_num) n
    linear_combination b * (-1:ℝ)^h * rs n * rs (n+h) * hsq

lemma C_odd (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) :
    C (2*h+1) b (2*n) = (-1:ℝ)^h * C h (-1) n + b * C (h+1) (-1) n := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    rw [Nat.mul_succ, C_add, C_add, ih, C_add, C_add, pow_succ b (2*n), pow_even hb,
      show 2*n+1+(2*h+1)=2*(n+(h+1)) by omega, show 2*n+(2*h+1)=2*(n+h)+1 by omega,
      rs_even, rs_even, rs_odd, rs_odd, pow_add]
    ring

lemma C_zero (n : ℕ) : |C 0 (-1) n| ≤ 1 := by
  have hz : C 0 (-1) (2*(n/2)) = 0 := by
    have h := C_even 0 (b := -1) (by norm_num) (n/2)
    simpa using h
  have h := C_half 0 (b := -1) (by norm_num) n
  rw [hz, abs_zero, zero_add] at h
  exact h

lemma C_even_bound (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) :
    |C (2*h) b n| ≤ 2 * |C h 1 (n/2)| + 1 := by
  apply (C_half _ hb n).trans
  rw [C_even _ hb, abs_mul]
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (by rw [abs_one,abs_mul,hb,abs_pow,abs_neg,abs_one,one_pow]; norm_num))
    (abs_nonneg _)

lemma C_odd_bound (h : ℕ) {b : ℝ} (hb : |b| = 1) (n : ℕ) :
    |C (2*h+1) b n| ≤ |C h (-1) (n/2)| + |C (h+1) (-1) (n/2)| + 1 := by
  apply (C_half _ hb n).trans
  rw [C_odd _ hb]
  refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, hb, one_mul, le_refl]

lemma C_one_bound (ε : ℝ) (he : 0 < ε) (n : ℕ) (b : ℝ) (hb : |b| = 1) :
    |C 1 b n| ≤ ε*n + (4/ε+2) := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    by_cases hn : (n:ℝ) ≤ 4/ε + 2
    · exact (C_bound _ hb _).trans (hn.trans (le_add_of_nonneg_left (by positivity)))
    have hn0 : 0 < n := by
      by_contra! h
      have hzero : n = 0 := by omega
      subst n
      exact hn (by norm_num; positivity)
    have hhalf : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have hlarge : 4 < (n:ℝ) * ε := (div_lt_iff₀ he).mp (by linarith)
    have haux := ih (n/2) (by omega) (-1) (by norm_num)
    apply (C_odd_bound 0 hb n).trans
    change |C 0 (-1) (n/2)| + |C 1 (-1) (n/2)| + 1 ≤ _
    linarith only [haux,C_zero (n/2), hlarge,mul_le_mul_of_nonneg_right hhalf he.le]

lemma C_small (h : ℕ) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ b : ℝ, |b| = 1 → |C h b n| ≤ ε*n + K := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases h1 : h = 1
    · subst h
      exact ⟨4/ε + 2, by positivity, C_one_bound ε he⟩
    obtain ⟨L,hL,hLc⟩ := ih (h/2) (by omega) (by omega)
    obtain ⟨M,hM,hMc⟩ := ih ((h-1)/2+1) (by omega) (by omega)
    refine ⟨2*L+M+1,by positivity,?_⟩
    intro n b hb
    have hhalf : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    rcases (show h = 2*(h/2) ∨ h = 2*(h/2)+1 by omega) with heq|heq
    · rw [heq]
      apply (C_even_bound (h/2) hb n).trans
      linarith only [hLc (n/2) 1 abs_one,hM,mul_le_mul_of_nonneg_left hhalf he.le]
    · rw [heq]
      apply (C_odd_bound (h/2) hb n).trans
      rw [show (h-1)/2+1 = h/2+1 by omega] at hMc
      linarith only [hLc (n/2) (-1) (by norm_num), hMc (n/2) (-1) (by norm_num),
        hL, mul_le_mul_of_nonneg_left hhalf he.le]

theorem rs_small (h : ℕ) (hh : 0 < h) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      |∑ j ∈ Finset.range n, rs j * rs (j+h)| ≤ ε*n + K := by
  obtain ⟨K,hK,hbound⟩ := C_small h hh ε he
  refine ⟨K,hK,?_⟩
  intro n
  simpa only [C,one_pow,one_mul] using hbound n 1 abs_one

end RSPal

namespace PalGrowth

theorem cover {L : ℕ → ℕ} (hlo : ∀ k, 4^k ≤ L (k+1))
    (_hhi : ∀ k, L k ≤ 4^k) (M X h : ℕ) (hx : 4^M ≤ X) (hh : h ≤ X) :
    ∃ k, M ≤ k ∧ X+h ≤ L k ∧ (4:ℝ)^k ≤ 32*(X:ℝ) := by
  have hpos : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hne : X+h ≠ 0 := by omega
  let m := Nat.log 4 (X+h)
  have ha : (4:ℕ)^m ≤ X+h := Nat.pow_log_le_self _ hne
  have hb : X+h < (4:ℕ)^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨m+2, ?_, hb.le.trans (hlo (m+1)), ?_⟩
  · have hc := Nat.le_log_iff_pow_le (b := 4) (by decide) hne |>.2 (show (4:ℕ)^M ≤ X+h by omega)
    change M ≤ m at hc
    omega
  · have hc : (4:ℕ)^(m+2) ≤ 32*X := by
      rw [show m+2 = (m+1)+1 by omega, pow_succ, pow_succ]
      omega
    exact_mod_cast hc

theorem linError (B : ℕ → ℝ) (δ C : ℝ) (hδ : 0 ≤ δ)
    (h0 : B 0 ≤ 0) (h : ∀ k, B (k+1) ≤ 2*B k+3*δ*4^k+C) :
    ∀ k : ℕ, B k ≤ (2^k-1)*C+(3/2)*δ*4^k := by
  intro k
  induction k with
  | zero => simp; linarith only [h0,hδ]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    linarith only [h k, ih]

theorem absorb (B : ℕ → ℝ) (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hB : ∀ k : ℕ, B k ≤ (2^k-1)*C+(3/2)*(ε/128)*4^k) :
    ∃ M : ℕ, ∀ k ≥ M, B k ≤ (ε/32)*4^k := by
  refine ⟨Nat.ceil (64*C/ε), ?_⟩
  intro k hk
  have hk' : 64*C/ε ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hnat : ∀ t : ℕ, t ≤ (2:ℕ)^t := by
    intro t
    induction t with
    | zero => decide
    | succ a ih =>
      rw [pow_succ]
      have : 0 < (2:ℕ)^a := by positivity
      omega
  have hkpow : (k : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hnat k
  have hd : 64*C ≤ (2:ℝ)^k*ε := (div_le_iff₀ hε).mp (hk'.trans hkpow)
  have hmul := mul_le_mul_of_nonneg_right hd (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k)
  have hp : (2:ℝ)^k * 2^k = 4^k := by rw [← mul_pow]; norm_num
  have hx : (2:ℝ)^k*C ≤ (ε/64)*4^k := by
    calc
      _ = (64*C*2^k)/64 := by ring
      _ ≤ (((2:ℝ)^k*ε)*2^k)/64 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = _ := by rw [mul_right_comm, hp]; ring
  have hnon : 0 ≤ ε*4^k := by positivity
  nlinarith only [hB k,hx,hC,hnon]

theorem output (a : ℕ → ℝ) (L : ℕ → ℕ)
    (hsign : ∀ i, a i = 1 ∨ a i = -1)
    (hlen : ∀ k, k ≤ L k)
    (hpal : ∀ k j : ℕ, j < L k → a j = a (L k-1-j))
    (hcorr : ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |∑ j ∈ Finset.range X, a j * a (j+h)| ≤ ε*X) :
    (by
      classical
      exact
        ∃ b : ℕ → ℝ, (∀ i, b i = 1 ∨ b i = -1) ∧
          (∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
            |∑ j ∈ Finset.Icc 1 X, b j * b (j+h)| ≤ ε * X) ∧
          ∀ B : ℕ, ∃ N > B, ∀ j ∈ Finset.Ico 1 N, b j = b (N-j)) := by
  let b := fun n : ℕ => a (n-1)
  refine ⟨b, fun i => hsign _, ?_, ?_⟩
  · intro h hh ε hε
    obtain ⟨M,hM⟩ := hcorr h hh ε hε
    refine ⟨M, ?_⟩
    intro X hX
    have heq : (∑ j ∈ Finset.Icc 1 X, b j * b (j+h)) =
        ∑ j ∈ Finset.range X, a j * a (j+h) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [b, Nat.add_comm 1]
    rw [heq]
    exact hM X hX
  · intro B
    have hB := hlen B
    refine ⟨L B+1, by omega, ?_⟩
    intro j hj
    have hmem := Finset.mem_Ico.mp hj
    unfold b
    rw [hpal B (j-1) (by omega)]
    congr 1
    omega

end PalGrowth

namespace PalGrowth

def corr (a : ℕ → ℝ) (h n : ℕ) : ℝ := ∑ j ∈ Finset.range n, a j * a (j+h)

def good (a : ℕ → ℝ) (L h : ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ n ≤ L-h, |corr a h n| ≤ b

private def budget (δ C : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2*budget δ C k+3*δ*4^k+C

theorem assemble (r a : ℕ → ℝ) (P : ℕ → ℕ → ℝ) (L : ℕ → ℕ)
    (hl0 : L 0 = 0) (hlo : ∀ k, 4^k ≤ L (k+1)) (hhi : ∀ k, L k ≤ 4^k)
    (hlen : ∀ k, k ≤ L k)
    (hsign : ∀ i, a i = 1 ∨ a i = -1)
    (hpal : ∀ k j : ℕ, j < L k → a j = a (L k-1-j))
    (hpre : ∀ k j : ℕ, j < L k → P k j = a j)
    (hstep : ∀ (k h : ℕ) (b c : ℝ),
      good (P k) (L k) h b → good r (4^k) h c →
      good (P (k+1)) (L (k+1)) h (2*b+3*c+3*h))
    (hsmall : ∀ (h : ℕ), 0 < h → ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, |corr r h n| ≤ δ*n+K) :
    (by
      classical
      exact
        ∃ b : ℕ → ℝ, (∀ i, b i = 1 ∨ b i = -1) ∧
          (∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
            |∑ j ∈ Finset.Icc 1 X, b j * b (j+h)| ≤ ε * X) ∧
          ∀ B : ℕ, ∃ N > B, ∀ j ∈ Finset.Ico 1 N, b j = b (N-j)) := by
  apply output a L hsign hlen hpal
  intro h hh ε hε
  let δ : ℝ := ε/128
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hR⟩ := hsmall h hh δ hδ
  let C : ℝ := 3*K+3*h
  have hC : 0 ≤ C := by unfold C; positivity
  have hg : ∀ k, good (P k) (L k) h (budget δ C k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨le_refl _, ?_⟩
      intro n hn
      have hz : n=0 := by rw [hl0] at hn; omega
      simp [hz,budget,corr]
    | succ k ih =>
      have hc : good r (4^k) h (δ*(4:ℝ)^k+K) := by
        refine ⟨by positivity, ?_⟩
        intro n hn
        have hnn : n ≤ (4:ℕ)^k := hn.trans (Nat.sub_le _ _)
        have hcast : (n:ℝ) ≤ (4:ℝ)^k := by exact_mod_cast hnn
        have hmul := mul_le_mul_of_nonneg_left hcast hδ.le
        exact (hR n).trans (by linarith only [hmul])
      have hs := hstep k h _ _ ih hc
      convert hs using 1
      simp [budget, C]
      ring
  have hlim := linError (budget δ C) δ C hδ.le (le_refl _) (fun k => le_refl _)
  obtain ⟨M,hM⟩ := absorb (budget δ C) ε C hε hC hlim
  refine ⟨max h (4^M), ?_⟩
  intro X hX
  obtain ⟨k,hk,hfit,hsize⟩ := cover hlo hhi M X h
    ((le_max_right _ _).trans hX) ((le_max_left _ _).trans hX)
  have heq : (∑ j ∈ Finset.range X, a j * a (j+h)) = corr (P k) h X := by
    unfold corr
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hpre k j (by omega), hpre k (j+h) (by omega)]
  rw [heq]
  calc
    _ ≤ budget δ C k := (hg k).2 X (by omega)
    _ ≤ (ε/32)*(4:ℝ)^k := hM k hk
    _ ≤ (ε/32)*(32*(X:ℝ)) := mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by ring

end PalGrowth

namespace PalGrowth

theorem rs_sign (i : ℕ) : RSPal.rs i = 1 ∨ RSPal.rs i = -1 := by
  have h := RSPal.rs_abs i
  by_cases hn : 0 ≤ RSPal.rs i
  · left
    rwa [abs_of_nonneg hn] at h
  · right
    rw [abs_of_neg (lt_of_not_ge hn)] at h
    linarith only [h]

theorem lower_length (k : ℕ) : 4^k ≤ Pal.len (k+1) := by
  rw [Pal.len]
  exact (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem upper_length (k : ℕ) : Pal.len k ≤ 4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Pal.len, pow_succ]
    omega

end PalGrowth

theorem Conjectures.Goldbach.RedPalindromicCorrelationObstruction : (by
  classical
  exact
    ∃ a : ℕ → ℝ, (∀ i, a i = 1 ∨ a i = -1) ∧
      (∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
        |∑ j ∈ Finset.Icc 1 X, a j * a (j+h)| ≤ ε * X) ∧
      ∀ B : ℕ, ∃ N > B, ∀ j ∈ Finset.Ico 1 N, a j = a (N-j)) := by
  exact PalGrowth.assemble RSPal.rs (Pal.seq RSPal.rs) (Pal.P RSPal.rs) Pal.len
    rfl PalGrowth.lower_length PalGrowth.upper_length Pal.len_ge
    (Pal.seq_sign PalGrowth.rs_sign) (Pal.palindrome RSPal.rs) (Pal.prefix_eq RSPal.rs)
    (fun _ _ _ _ hp hc => Pal.step PalGrowth.rs_sign hp hc) RSPal.rs_small
