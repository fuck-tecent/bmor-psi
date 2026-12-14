import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.IntervalCases
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
section
namespace CutSound.Layout
open Finset CutSound.Signed
variable {R : Type*} [CommSemiring R]
theorem lmod_add_mul (a b n : ℕ) : Nat.mod (a + b * n) b = Nat.mod a b := Nat.add_mul_mod_self_left a b n
theorem lmod_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
theorem gword_zero (b : R) (n : ℕ) : gword b n (fun _ => (0:R)) = 0 := by
  simp [gword]
theorem gword_add (b : R) (n : ℕ) (f g : ℕ → R) :
    gword b n (fun i => f i + g i) = gword b n f + gword b n g := by
  simp only [gword, add_mul, Finset.sum_add_distrib]
theorem gword_smul (b c : R) (n : ℕ) (f : ℕ → R) :
    c * gword b n f = gword b n (fun i => c * f i) := by
  simp only [gword, Finset.mul_sum, mul_assoc]
theorem gword_mulc (b c : R) (n : ℕ) (f : ℕ → R) :
    gword b n f * c = gword b n (fun i => f i * c) := by
  simp only [gword, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem gword_congr (b : R) (n : ℕ) {f g : ℕ → R} (h : ∀ i < n, f i = g i) :
    gword b n f = gword b n g := by
  unfold gword
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]
theorem gword_sum {ι : Type*} (b : R) (n : ℕ) (s : Finset ι) (F : ι → ℕ → R) :
    ∑ j ∈ s, gword b n (F j) = gword b n (fun i => ∑ j ∈ s, F j i) := by
  simp only [gword]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
theorem gword_split (b : R) (l k : ℕ) (f : ℕ → R) :
    gword b (l + k) f = gword b l f + b^l * gword b k (fun j => f (l + j)) := by
  simp only [gword, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem gword_succ (b : R) (n : ℕ) (f : ℕ → R) :
    gword b (n + 1) f = gword b n f + f n * b^n := by
  simp only [gword, Finset.sum_range_succ]
theorem gword_shift (b : R) (n s : ℕ) (f : ℕ → R) :
    b^s * gword b n f = gword b (s + n) (fun i => if s ≤ i then f (i - s) else 0) := by
  rw [gword_split]
  have h0 : gword b s (fun i => if s ≤ i then f (i - s) else 0) = 0 := by
    unfold gword
    apply Finset.sum_eq_zero
    intro j hj
    have : ¬ (s ≤ j) := by have := Finset.mem_range.mp hj; omega
    simp [this]
  rw [h0, zero_add]
  congr 1
  apply gword_congr
  intro j _
  have h1 : s ≤ s + j := by omega
  simp [h1]
theorem gword_shift1 (b : R) (n : ℕ) (f : ℕ → R) :
    b * gword b n f = gword b (1 + n) (fun i => if 1 ≤ i then f (i - 1) else 0) := by
  rw [← gword_shift b n 1 f, pow_one]
theorem gword_extend (b : R) (n e : ℕ) (f : ℕ → R) (hz : ∀ i, n ≤ i → i < n + e → f i = 0) :
    gword b (n + e) f = gword b n f := by
  rw [gword_split]
  have h0 : gword b e (fun j => f (n + j)) = 0 := by
    unfold gword
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc : f (n + j) = 0 := hz (n + j) (by omega) (by omega)
    simp [hc]
  rw [h0, mul_zero, add_zero]
theorem gconv_total (n m : ℕ) (f g : ℕ → R) :
    ∑ k ∈ range (n + m), gconv n m f g k = (∑ i ∈ range n, f i) * (∑ j ∈ range m, g j) := by
  have h := gword_mul (1:R) n m f g
  simp only [gword, one_pow, mul_one] at h
  exact h.symm
def lane2 (B : R) (h : ℕ) (G D : ℕ → R) : R := gword B h G + B^h * gword B h D
def lword (B : R) (h n : ℕ) (G D : ℕ → ℕ → R) : R :=
  gword (B^(2*h)) n (fun l => lane2 B h (G l) (D l))
def enc (B : R) (h n : ℕ) (a : ℕ → ℕ → R) : R :=
  gword (B^(2*h)) n (fun l => B^h * gword B h (a l))
theorem enc_eq_lword (B : R) (h n : ℕ) (a : ℕ → ℕ → R) :
    enc B h n a = lword B h n (fun _ _ => 0) a := by
  unfold enc lword lane2
  apply gword_congr
  intro l _
  simp only [gword_zero, zero_add]
theorem lword_add (B : R) (h n : ℕ) (G D G' D' : ℕ → ℕ → R) :
    lword B h n G D + lword B h n G' D' =
      lword B h n (fun l s => G l s + G' l s) (fun l s => D l s + D' l s) := by
  simp only [lword, lane2]
  rw [← gword_add]
  apply gword_congr
  intro l _
  simp only [gword_add]
  ring
theorem lword_extend (B : R) (h n e : ℕ) (G D : ℕ → ℕ → R)
    (hz : ∀ l, n ≤ l → l < n + e → (∀ s < h, G l s = 0) ∧ (∀ s < h, D l s = 0)) :
    lword B h (n + e) G D = lword B h n G D := by
  unfold lword
  apply gword_extend
  intro l h1 h2
  obtain ⟨hG, hD⟩ := hz l h1 h2
  have eG : gword B h (G l) = gword B h (fun _ => (0:R)) := gword_congr B h hG
  have eD : gword B h (D l) = gword B h (fun _ => (0:R)) := gword_congr B h hD
  show gword B h (G l) + B^h * gword B h (D l) = 0
  rw [eG, eD, gword_zero, mul_zero, add_zero]
def lsh (a : ℕ → ℕ → R) (l : ℕ) : ℕ → R := fun s => if 1 ≤ l then a (l - 1) s else 0
theorem enc_shift (B : R) (h n : ℕ) (a : ℕ → ℕ → R) :
    enc B h n a * B^(2*h) = enc B h (1 + n) (lsh a) := by
  unfold enc
  rw [mul_comm, gword_shift1]
  apply gword_congr
  intro l _
  by_cases hl : 1 ≤ l
  · rw [ite_eq_left hl]
    congr 1
    apply gword_congr
    intro s _
    show a (l - 1) s = (if 1 ≤ l then a (l - 1) s else 0)
    rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    have e2 : gword B h (lsh a l) = gword B h (fun _ => (0:R)) := by
      apply gword_congr
      intro s _
      show (if 1 ≤ l then a (l - 1) s else 0) = 0
      rw [ite_eq_right hl]
    rw [e2, gword_zero, mul_zero]
def ucv (h La Lb : ℕ) (a b : ℕ → ℕ → R) (L : ℕ) : ℕ → R := fun t =>
  ∑ p ∈ antidiagonal L, if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0
theorem lane_term (B : R) (h : ℕ) (f g : ℕ → R) :
    (B^h * gword B h f) * (B^h * gword B h g) = B^(2*h) * gword B (h + h) (gconv h h f g) := by
  rw [← gword_mul]
  ring
theorem ucv_word (B : R) (h La Lb L : ℕ) (a b : ℕ → ℕ → R) :
    gword B (h + h) (ucv h La Lb a b L) =
      ∑ p ∈ antidiagonal L,
        gword B (h + h) (fun t => if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) := by
  rw [gword_sum]
  rfl
theorem enc_mul (B : R) (h La Lb : ℕ) (a b : ℕ → ℕ → R) :
    enc B h La a * enc B h Lb b =
      gword (B^(2*h)) (La + Lb) (fun L => B^(2*h) * gword B (h + h) (ucv h La Lb a b L)) := by
  unfold enc
  rw [gword_mul]
  apply gword_congr
  intro L _
  rw [ucv_word, Finset.mul_sum]
  show (∑ v ∈ antidiagonal L, (if v.1 < La then B^h * gword B h (a v.1) else 0) *
      (if v.2 < Lb then B^h * gword B h (b v.2) else 0)) = _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 < La ∧ p.2 < Lb
  · rw [ite_eq_left hp.1, ite_eq_left hp.2, lane_term]
    congr 1
    apply gword_congr
    intro t _
    exact (ite_eq_left hp).symm
  · have h0 : (if p.1 < La then B^h * gword B h (a p.1) else 0) *
        (if p.2 < Lb then B^h * gword B h (b p.2) else 0) = 0 := by
      by_cases h1 : p.1 < La
      · have h2 : ¬ p.2 < Lb := fun h2 => hp ⟨h1, h2⟩
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    have h3 : gword B (h + h)
        (fun t => if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) =
        gword B (h + h) (fun _ => (0:R)) := by
      apply gword_congr
      intro t _
      exact ite_eq_right hp
    rw [h0, h3, gword_zero, mul_zero]
theorem ucv_zero (h La Lb : ℕ) (a b : ℕ → ℕ → R) {L : ℕ} (hL : La + Lb ≤ L + 1) (t : ℕ) :
    ucv h La Lb a b L t = 0 := by
  show (∑ p ∈ antidiagonal L, if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) = 0
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = L := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hn : ¬ (p.1 < La ∧ p.2 < Lb) := by omega
  exact ite_eq_right hn
theorem fold_lane (B : R) (h : ℕ) (c : ℕ → R) :
    gword B (h + h) c * (B^h + 1) =
      gword B h c + B^h * gword B h (fun s => c s + c (h + s)) +
        B^(2*h) * gword B h (fun s => c (h + s)) := by
  rw [gword_split, gword_add]
  ring
def fx (B : R) (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) : R :=
  gword B h (u L) + B^h * gword B h (fun s => u L s + u L (h + s))
def fy (B : R) (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) : R := gword B h (fun s => u L (h + s))
def fdat (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) : ℕ → R := fun s =>
  if 1 ≤ L then u (L - 1) s + u (L - 1) (h + s) else 0
def fgar (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) : ℕ → R := fun s =>
  (if 1 ≤ L then u (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0)
theorem fdat_eq (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) :
    fdat h u L = fun s => if 1 ≤ L then u (L - 1) s + u (L - 1) (h + s) else 0 := rfl
theorem fgar_eq (h : ℕ) (u : ℕ → ℕ → R) (L : ℕ) :
    fgar h u L = fun s =>
      (if 1 ≤ L then u (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0) := rfl
theorem fold_point (B : R) (h : ℕ) (u : ℕ → ℕ → R) (i : ℕ) :
    (if 1 ≤ i then fx B h u (i - 1) else 0) + (if 2 ≤ i then fy B h u (i - 2) else 0) =
      lane2 B h (fgar h u i) (fdat h u i) := by
  rw [fgar_eq, fdat_eq]
  simp only [fx, fy, lane2]
  by_cases h1 : 1 ≤ i
  · by_cases h2 : 2 ≤ i
    · simp only [h1, h2, ite_true, gword_add]
      all_goals ring
    · simp only [h1, h2, ite_true, ite_false, add_zero, gword_add]
      all_goals ring
  · have h2 : ¬ 2 ≤ i := by omega
    simp only [h1, h2, ite_false, add_zero, gword_zero, mul_zero]
    all_goals simp [gword_zero]
theorem shift_merge (b : R) (n : ℕ) (x y : ℕ → R) (hx : x n = 0) :
    gword b (1 + n) (fun i => if 1 ≤ i then x (i - 1) else 0) +
      gword b (2 + n) (fun i => if 2 ≤ i then y (i - 2) else 0) =
    gword b (n + 2) (fun i => (if 1 ≤ i then x (i - 1) else 0) + (if 2 ≤ i then y (i - 2) else 0)) := by
  have e1 : gword b (n + 2) (fun i => if 1 ≤ i then x (i - 1) else 0) =
      gword b (1 + n) (fun i => if 1 ≤ i then x (i - 1) else 0) := by
    rw [show n + 2 = (1 + n) + 1 by omega]
    apply gword_extend
    intro i hi1 hi2
    have hi : i - 1 = n := by omega
    have hi3 : 1 ≤ i := by omega
    rw [ite_eq_left hi3, hi, hx]
  rw [← e1, show 2 + n = n + 2 by omega, ← gword_add]
theorem prod_fold (B : R) (h La Lb : ℕ) (a b : ℕ → ℕ → R) :
    enc B h La a * (enc B h Lb b * (B^h + 1)) =
      lword B h (La + Lb + 2) (fgar h (ucv h La Lb a b)) (fdat h (ucv h La Lb a b)) := by
  have e1 : enc B h La a * (enc B h Lb b * (B^h + 1)) =
      B^(2*h) * gword (B^(2*h)) (La + Lb) (fx B h (ucv h La Lb a b)) +
        (B^(2*h))^2 * gword (B^(2*h)) (La + Lb) (fy B h (ucv h La Lb a b)) := by
    rw [← mul_assoc, enc_mul, gword_mulc, gword_smul (B^(2*h)) (B^(2*h)),
      gword_smul (B^(2*h)) ((B^(2*h))^2), ← gword_add]
    apply gword_congr
    intro L _
    simp only [fx, fy]
    rw [mul_assoc, fold_lane]
    ring
  have hx : fx B h (ucv h La Lb a b) (La + Lb) = 0 := by
    have hz : ∀ s, ucv h La Lb a b (La + Lb) s = 0 := fun s => ucv_zero h La Lb a b (by omega) s
    have e2 : gword B h (ucv h La Lb a b (La + Lb)) = gword B h (fun _ => (0:R)) :=
      gword_congr B h (fun s _ => hz s)
    have e3 : gword B h (fun s => ucv h La Lb a b (La + Lb) s + ucv h La Lb a b (La + Lb) (h + s)) =
        gword B h (fun _ => (0:R)) :=
      gword_congr B h (fun s _ => by simp [hz])
    unfold fx
    rw [e2, e3, gword_zero, mul_zero, add_zero]
  rw [e1, gword_shift (B^(2*h)) (La + Lb) 2, gword_shift1,
    shift_merge (B^(2*h)) (La + Lb) (fx B h (ucv h La Lb a b)) (fy B h (ucv h La Lb a b)) hx]
  unfold lword
  apply gword_congr
  intro i _
  exact fold_point B h (ucv h La Lb a b) i
theorem fold_zero (h La Lb : ℕ) (a b : ℕ → ℕ → R) (L : ℕ) (hL : La + Lb + 2 ≤ L) (s : ℕ) :
    fgar h (ucv h La Lb a b) L s = 0 ∧ fdat h (ucv h La Lb a b) L s = 0 := by
  have z1 : ucv h La Lb a b (L - 1) s = 0 := ucv_zero h La Lb a b (L := L - 1) (by omega) s
  have z2 : ucv h La Lb a b (L - 1) (h + s) = 0 := ucv_zero h La Lb a b (L := L - 1) (by omega) (h + s)
  have z3 : ucv h La Lb a b (L - 2) (h + s) = 0 := ucv_zero h La Lb a b (L := L - 2) (by omega) (h + s)
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  constructor
  · show (if 1 ≤ L then ucv h La Lb a b (L - 1) s else 0) +
        (if 2 ≤ L then ucv h La Lb a b (L - 2) (h + s) else 0) = 0
    rw [ite_eq_left h1, ite_eq_left h2, z1, z3, add_zero]
  · show (if 1 ≤ L then ucv h La Lb a b (L - 1) s + ucv h La Lb a b (L - 1) (h + s) else 0) = 0
    rw [ite_eq_left h1, z1, z2, add_zero]
theorem prod_fold_ext (B : R) (h La Lb N : ℕ) (a b : ℕ → ℕ → R) (hN : La + Lb + 2 ≤ N) :
    enc B h La a * (enc B h Lb b * (B^h + 1)) =
      lword B h N (fgar h (ucv h La Lb a b)) (fdat h (ucv h La Lb a b)) := by
  have e := lword_extend B h (La + Lb + 2) (N - (La + Lb + 2)) (fgar h (ucv h La Lb a b))
    (fdat h (ucv h La Lb a b))
    (fun l hl1 _ => ⟨fun s _ => (fold_zero h La Lb a b l hl1 s).1,
      fun s _ => (fold_zero h La Lb a b l hl1 s).2⟩)
  rw [show La + Lb + 2 + (N - (La + Lb + 2)) = N by omega] at e
  rw [e, prod_fold]
theorem cyc_fold (h s : ℕ) (hs : s < h) (f g : ℕ → R) :
    gconv h h f g s + gconv h h f g (h + s) =
      ∑ d ∈ range h, f d * g (Nat.mod (s + h - d) h) := by
  have e1 : gconv h h f g s = ∑ d ∈ range h, (if d ≤ s then f d * g (s - d) else 0) := by
    unfold gconv
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hF : ∀ k ∈ range (s + 1),
        (if k < h then f k else 0) * (if s - k < h then g (s - k) else 0) =
          (if k ≤ s then f k * g (s - k) else 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h1 : k < h := by omega
      have h2 : s - k < h := by omega
      have h3 : k ≤ s := by omega
      simp [h1, h2, h3]
    refine (Finset.sum_congr rfl hF).trans ?_
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_range] at hk
      have h4 : ¬ k ≤ s := by omega
      simp [h4]
  have e2 : gconv h h f g (h + s) = ∑ d ∈ range h, (if s < d then f d * g (h + s - d) else 0) := by
    unfold gconv
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hF : ∀ k ∈ range (h + s + 1),
        (if k < h then f k else 0) * (if h + s - k < h then g (h + s - k) else 0) =
          (if k < h ∧ s < k then f k * g (h + s - k) else 0) := by
      intro k _
      by_cases h1 : k < h
      · by_cases h2 : s < k
        · have h3 : h + s - k < h := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (h + s - k < h) := by omega
          simp [h1, h2, h3]
      · simp [h1]
    refine (Finset.sum_congr rfl hF).trans ?_
    symm
    have hG : ∀ k ∈ range h, (if s < k then f k * g (h + s - k) else 0) =
        (if k < h ∧ s < k then f k * g (h + s - k) else 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      by_cases h2 : s < k
      · simp [hk', h2]
      · simp [h2]
    refine (Finset.sum_congr rfl hG).trans ?_
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_range] at hk
      have h4 : ¬ (k < h ∧ s < k) := by omega
      simp [h4]
  rw [e1, e2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_range.mp hd
  by_cases hds : d ≤ s
  · have hm : Nat.mod (s + h - d) h = s - d := by
      have e : s + h - d = (s - d) + h * 1 := by omega
      rw [e, lmod_add_mul]
      exact lmod_of_lt (by omega)
    have hn : ¬ s < d := by omega
    rw [ite_eq_left hds, ite_eq_right hn, add_zero, hm]
  · have hm : Nat.mod (s + h - d) h = h + s - d := by
      rw [show s + h - d = h + s - d by omega]
      exact lmod_of_lt (by omega)
    have hn : s < d := by omega
    rw [ite_eq_right hds, ite_eq_left hn, zero_add, hm]
theorem fdat_ucv (h La Lb : ℕ) (a b : ℕ → ℕ → R) (L s : ℕ) (hL : 1 ≤ L) (hs : s < h) :
    fdat h (ucv h La Lb a b) L s =
      ∑ p ∈ antidiagonal (L - 1), if p.1 < La ∧ p.2 < Lb then
        ∑ d ∈ range h, a p.1 d * b p.2 (Nat.mod (s + h - d) h) else 0 := by
  show (if 1 ≤ L then ucv h La Lb a b (L - 1) s + ucv h La Lb a b (L - 1) (h + s) else 0) = _
  rw [ite_eq_left hL]
  show (∑ p ∈ antidiagonal (L - 1), if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) s else 0) +
      (∑ p ∈ antidiagonal (L - 1), if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) (h + s) else 0)
      = _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 < La ∧ p.2 < Lb
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, cyc_fold h s hs]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, add_zero]
end CutSound.Layout
end
section
namespace CutSound.Guard
open Finset CutSound.Word
private theorem bit_mod (x j i : ℕ) :
    (Nat.mod x (2^j)).testBit i = (decide (i<j) && x.testBit i) := Nat.testBit_mod_two_pow x j i
theorem testBit_chk {w b j : ℕ} (hb : b ≤ w) :
    (2^w - 2^b).testBit j = true ↔ b ≤ j ∧ j < w := by
  have e : 2^w - 2^b = (2^(w-b) - 1) * 2^b := by
    rw [Nat.sub_mul, ← pow_add, Nat.sub_add_cancel hb, one_mul]
  rw [e, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
theorem and_chk_eq_zero_iff {y w b : ℕ} (hb : b ≤ w) (hy : y < 2^w) :
    y &&& (2^w - 2^b) = 0 ↔ y < 2^b := by
  constructor
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hiw : i < w
    · have hbit : (y &&& (2^w - 2^b)).testBit i = false := by rw [h, Nat.zero_testBit]
      rw [Nat.testBit_and] at hbit
      have hm : (2^w - 2^b).testBit i = true := (testBit_chk hb).mpr ⟨hi, hiw⟩
      rw [hm, Bool.and_true] at hbit
      exact hbit
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hib : b ≤ i
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hib)),
        Bool.false_and]
    · have hm : (2^w - 2^b).testBit i = false := by
        cases hc : (2^w - 2^b).testBit i
        · rfl
        · exact absurd ((testBit_chk hb).mp hc).1 hib
      rw [hm, Bool.and_false]
theorem and_mod_of_lt {x y K : ℕ} (hy : y < 2^K) : x &&& y = Nat.mod x (2^K) &&& y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, bit_mod]
  by_cases hi : i < K
  · simp [hi]
  · have hyi : y.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hyi, Bool.and_false, Bool.and_false]
theorem packed_eq_zero_iff (w n : ℕ) (f : ℕ → ℕ) (hf : Fits w n f) :
    packed w n f = 0 ↔ ∀ i < n, f i = 0 := by
  constructor
  · intro h i hi
    have h' : word (2^w) n f = 0 := h
    have e := lane_word w n f hf hi
    rw [h'] at e
    rw [← e]
    show Nat.mod (0 >>> (w*i)) (2^w) = 0
    rw [Nat.zero_shiftRight]
    exact Nat.zero_mod _
  · intro h
    show word (2^w) n f = 0
    apply Finset.sum_eq_zero
    intro i hi
    rw [h i (Finset.mem_range.mp hi), Nat.zero_mul]
theorem chk_zero_iff {w b n : ℕ} (hw : 0 < w) (hb : b ≤ w) (f : ℕ → ℕ) (hf : Fits w n f)
    (p : ℕ → Bool) :
    packed w n f &&& packed w n (fun i => if p i = true then 2^w - 2^b else 0) = 0 ↔
      ∀ i < n, p i = true → f i < 2^b := by
  have hm : Fits w n (fun i => if p i = true then 2^w - 2^b else 0) := by
    intro i _
    have := Nat.two_pow_pos b
    have := Nat.two_pow_pos w
    dsimp only
    split <;> omega
  rw [word_and hw f _ hf hm]
  have hfit : Fits w n (fun i => f i &&& (if p i = true then 2^w - 2^b else 0)) := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (hf i hi)
  rw [packed_eq_zero_iff w n _ hfit]
  constructor
  · intro h i hi hp
    have h1 : f i &&& (if p i = true then 2^w - 2^b else 0) = 0 := h i hi
    rw [ite_eq_left hp] at h1
    exact (and_chk_eq_zero_iff hb (hf i hi)).mp h1
  · intro h i hi
    show f i &&& (if p i = true then 2^w - 2^b else 0) = 0
    by_cases hp : p i = true
    · rw [ite_eq_left hp]
      exact (and_chk_eq_zero_iff hb (hf i hi)).mpr (h i hi hp)
    · rw [ite_eq_right hp, Nat.and_zero]
theorem chk_const_zero_iff {w b n : ℕ} (hw : 0 < w) (hb : b ≤ w) (f : ℕ → ℕ) (hf : Fits w n f) :
    packed w n f &&& packed w n (fun _ => 2^w - 2^b) = 0 ↔ ∀ i < n, f i < 2^b := by
  have e : packed w n (fun _ => 2^w - 2^b) =
      packed w n (fun i => if (fun _ => true) i = true then 2^w - 2^b else 0) :=
    pack_congr w n (fun i _ => by simp)
  rw [e, chk_zero_iff hw hb f hf]
  constructor
  · intro h i hi
    exact h i hi rfl
  · intro h i hi _
    exact h i hi
theorem tagged_le {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i<n, f i < 2^(w-1)) (hg : ∀ i<n, g i < 2^(w-1))
    (ok : ((ones w n * 2^(w-1) + packed w n g - packed w n f) &&& (ones w n * 2^(w-1))) =
      ones w n * 2^(w-1)) {i : ℕ} (hi : i<n) : f i ≤ g i := by
  have pow2 : 2^w = 2^(w-1)+2^(w-1) := by
    conv_lhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
  have large (j : ℕ) (hj : j<n) : f j ≤ 2^(w-1)+g j := by have := hf j hj; omega
  let diff := fun j => 2^(w-1)+g j-f j
  have fit : Fits w n diff := by intro j hj; dsimp [diff]; have := hg j hj; omega
  have mid : 2^(w-1) < 2^w := by have := Nat.two_pow_pos (w-1); omega
  rw [constant_eq _ _ _ hw,pack_add,pack_sub _ _ _ _ large] at ok
  change (packed w n diff &&& packed w n (fun _ => 2^(w-1))) = packed w n (fun _ => 2^(w-1)) at ok
  have bit := congrArg (fun v : ℕ => v.testBit (w*i+(w-1))) ok
  have hj : w-1<w := by omega
  rw [Nat.testBit_and,word_testBit diff fit hi hj,
    word_testBit (fun _ => 2^(w-1)) (fun _ _ => mid) hi hj] at bit
  simp only [Nat.testBit_two_pow,decide_true,eq_self,Bool.and_true] at bit
  rcases Nat.lt_or_ge (g i) (f i) with bad | good
  · have small : diff i < 2^(w-1) := by dsimp [diff]; omega
    rw [Nat.testBit_lt_two_pow small] at bit
    exact absurd bit (by decide)
  · exact good
theorem mod_packed_low (w n N : ℕ) (c : ℕ → ℕ) (fit : Fits w N c)
    (hz : ∀ i, n ≤ i → i < N → c i = 0) :
    Nat.mod (packed w n c) (2^(w*N)) = packed w N c := by
  by_cases hN : N ≤ n
  · have hs := (split_word w N (n - N) c fit).1
    rw [show N + (n - N) = n by omega] at hs
    exact hs
  · have e : packed w N c = packed w n c := by
      have hsp := word_split (2^w) n (N - n) c
      rw [show n + (N - n) = N by omega] at hsp
      have h0 : word (2^w) (N - n) (fun j => c (n + j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hc : c (n + j) = 0 := hz (n + j) (by omega) (by omega)
        simp [hc]
      simp only [packed]
      rw [hsp, h0, Nat.mul_zero, Nat.add_zero]
    rw [← e]
    exact Nat.mod_eq_of_lt (packed_lt w N c fit)
theorem conv_eq_zero {n m k : ℕ} (f g : ℕ → ℕ) (hk : n + m ≤ k + 1) : conv n m f g k = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro v hv
  have hv' : v.1 + v.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  by_cases h1 : v.1 < n
  · have h2 : ¬ v.2 < m := by omega
    simp [h2]
  · simp [h1]
theorem tprod_exact {w n m N M : ℕ} (f g : ℕ → ℕ) (hg : ∀ j < N, g j ≤ M)
    (hT : total f N * M < 2^w) :
    Nat.mod (packed w n f * packed w m g) (2^(w*N)) = packed w N (conv n m f g) := by
  rw [word_mul_eq_conv]
  apply mod_packed_low
  · intro k hk
    exact lt_of_le_of_lt (CutSound.Carry.conv_le n m N f g M hg hk) hT
  · intro i hi _
    exact conv_eq_zero f g (by omega)
theorem total_le_mul {f : ℕ → ℕ} {N M : ℕ} (h : ∀ i < N, f i ≤ M) : total f N ≤ N * M := by
  unfold total
  calc ∑ i ∈ range N, f i ≤ ∑ _i ∈ range N, M := Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
    _ = N * M := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
theorem conv_le_sq {n m N M k : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N, f i ≤ M) (hg : ∀ j < N, g j ≤ M)
    (hk : k < N) : conv n m f g k ≤ N * (M * M) := by
  have h1 := CutSound.Carry.conv_le n m N f g M hg hk
  have h2 : total f N * M ≤ (N * M) * M := Nat.mul_le_mul_right M (total_le_mul hf)
  calc conv n m f g k ≤ total f N * M := h1
    _ ≤ (N * M) * M := h2
    _ = N * (M * M) := by ring
theorem tprod_sq {w n m N M : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N, f i ≤ M) (hg : ∀ j < N, g j ≤ M)
    (hT : N * (M * M) < 2^w) :
    Nat.mod (packed w n f * packed w m g) (2^(w*N)) = packed w N (conv n m f g) := by
  rw [word_mul_eq_conv]
  apply mod_packed_low
  · intro k hk
    exact lt_of_le_of_lt (conv_le_sq f g hf hg hk) hT
  · intro i hi _
    exact conv_eq_zero f g (by omega)
theorem and_low (x K : ℕ) : x &&& ((1 <<< K) - 1) = Nat.mod x (2^K) := by
  rw [Nat.one_shiftLeft]
  exact Nat.and_two_pow_sub_one_eq_mod x K
theorem tsum_word (w m : ℕ) (T : ℕ → ℕ) :
    packed w m T + (packed w m T <<< w) =
      packed w (m+1) (fun l => (if l < m then T l else 0) + (if 1 ≤ l then T (l-1) else 0)) := by
  rw [Nat.shiftLeft_eq, show (2:ℕ)^w = 2^(w*1) by rw [Nat.mul_one], packed_shift,
    packed_extend w m 1 T, Nat.add_comm 1 m, pack_add]
theorem mod_and (x y K : ℕ) : Nat.mod (x &&& y) (2^K) = Nat.mod x (2^K) &&& Nat.mod y (2^K) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit_mod, Nat.testBit_and, Nat.testBit_and, bit_mod, bit_mod]
  by_cases hi : i < K <;> simp [hi]
theorem tcheck {w b m N : ℕ} (hw : 0 < w) (hb : b ≤ w) (hmN : m ≤ N) (T : ℕ → ℕ)
    (hT : ∀ l < m, T l < 2^(w-1))
    (ok : (packed w m T + (packed w m T <<< w)) &&& packed w N (fun _ => 2^w - 2^b) = 0) :
    ∀ l < m, T l + (if 1 ≤ l then T (l-1) else 0) < 2^b := by
  have pow2 : 2^w = 2^(w-1)+2^(w-1) := by
    conv_lhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
  have hS : Fits w m (fun l => (if l < m then T l else 0) + (if 1 ≤ l then T (l-1) else 0)) := by
    intro l hl
    have h1 : (if l < m then T l else 0) < 2^(w-1) := by
      rw [ite_eq_left hl]; exact hT l hl
    have h2 : (if 1 ≤ l then T (l-1) else 0) < 2^(w-1) := by
      by_cases h : 1 ≤ l
      · rw [ite_eq_left h]; exact hT (l-1) (by omega)
      · rw [ite_eq_right h]; exact Nat.two_pow_pos _
    show (if l < m then T l else 0) + (if 1 ≤ l then T (l-1) else 0) < 2^w
    omega
  have hmask : Fits w N (fun _ => 2^w - 2^b) := fun _ _ => by
    have := Nat.two_pow_pos b
    have := Nat.two_pow_pos w
    show 2^w - 2^b < 2^w
    omega
  rw [tsum_word] at ok
  have h0 : Nat.mod ((packed w (m+1) (fun l => (if l < m then T l else 0) +
      (if 1 ≤ l then T (l-1) else 0))) &&& packed w N (fun _ => 2^w - 2^b)) (2^(w*m)) = 0 := by
    rw [ok]
    exact Nat.zero_mod _
  have hlo := (split_word w m 1 (fun l => (if l < m then T l else 0) +
      (if 1 ≤ l then T (l-1) else 0)) hS).1
  have hlow := (split_word w m (N - m) (fun _ => 2^w - 2^b)
    (fun i hi => hmask i (by omega))).1
  rw [show m + (N - m) = N by omega] at hlow
  rw [mod_and, hlo, hlow] at h0
  have key := (chk_const_zero_iff hw hb _ hS).mp h0
  intro l hl
  have h := key l hl
  rw [ite_eq_left hl] at h
  exact h
theorem one_eq (lb m : ℕ) (hlb : 2 ≤ lb) :
    (1 <<< (m * lb)) / ((1 <<< lb) - 1) = packed lb m (fun _ => 1) := by
  have step (j : ℕ) : packed lb j (fun _ => 1)*(2^lb-1)=(2^lb)^j-1 := by
    induction j with
    | zero => simp [packed,word]
    | succ j ih =>
      change (∑ i ∈ range (j+1), 1*(2^lb)^i)*(2^lb-1) = _
      rw [sum_range_succ,Nat.add_mul,one_mul]
      change packed lb j (fun _ => 1)*(2^lb-1) + _ = _
      rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
      have h : 0 < (2^lb)^j := Nat.pow_pos (Nat.two_pow_pos lb)
      have b := Nat.le_mul_of_pos_right ((2^lb)^j) (Nat.two_pow_pos lb)
      omega
  have h4 : 4 ≤ 2^lb := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^lb := Nat.pow_le_pow_right (by norm_num) hlb
  have hge : 0 < (2^lb)^m := Nat.pow_pos (Nat.two_pow_pos lb)
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.mul_comm m lb, pow_mul]
  have e : (2^lb)^m = 1 + (2^lb - 1) * packed lb m (fun _ => 1) := by
    rw [Nat.mul_comm (2^lb - 1), step m]
    omega
  have hy : 0 < 2^lb - 1 := by omega
  have h1 : 1 < 2^lb - 1 := by omega
  rw [e, Nat.add_mul_div_left _ _ hy, Nat.div_eq_of_lt h1, Nat.zero_add]
theorem one_mul_const (lb m v : ℕ) : packed lb m (fun _ => 1) * v = packed lb m (fun _ => v) := by
  rw [pack_scale]
  apply pack_congr
  intro i _
  rw [one_mul]
theorem shr_const (w M m v : ℕ) (hv : v < 2^w) (hm : m ≤ M) :
    packed w M (fun _ => v) >>> ((M - m) * w) = packed w m (fun _ => v) := by
  have h := (split_word w (M - m) m (fun _ => v) (fun _ _ => hv)).2
  rw [show M - m + m = M by omega, Nat.mul_comm w (M - m)] at h
  exact h
end CutSound.Guard
end
section
namespace CutSound.LayoutNat
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.Guard
def patHi (h w : ℕ) : ℕ := lowMask (h * w) <<< (h * w)
def cm (h w : ℕ) : ℕ := (1 <<< (h * w)) + 1
def cT (h w : ℕ) : ℕ := cm h w <<< (2 * h * w)
def patChk (h w b : ℕ) : ℕ := (ones w h * (lowMask w - lowMask b)) <<< (h * w)
theorem patHi_eq (h w : ℕ) : patHi h w = (2^(h*w) - 1) * 2^(h*w) := by
  rw [patHi, lowMask_eq, Nat.shiftLeft_eq]
theorem cm_eq (h w : ℕ) : cm h w = (2^w)^h + 1 := by
  rw [cm, Nat.one_shiftLeft, Nat.mul_comm h w, pow_mul]
theorem cT_eq (h w : ℕ) : cT h w = ((2^w)^h + 1) * ((2^w)^(2*h)) := by
  rw [cT, cm_eq, Nat.shiftLeft_eq, Nat.mul_comm (2*h) w, pow_mul]
theorem patHi_lt (h w : ℕ) : patHi h w < 2^(2*h*w) := by
  rw [patHi_eq]
  have hp : 0 < 2^(h*w) := Nat.two_pow_pos _
  have e : (2:ℕ)^(2*h*w) = 2^(h*w) * 2^(h*w) := by ring
  rw [e]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hp
theorem mh_eq (h w m : ℕ) (hlb : 2 ≤ 2*h*w) :
    (1 <<< (m * (2*h*w))) / ((1 <<< (2*h*w)) - 1) * patHi h w =
      packed (2*h*w) m (fun _ => patHi h w) := by
  rw [one_eq (2*h*w) m hlb, one_mul_const]
theorem chk_eq (h w b m : ℕ) (hlb : 2 ≤ 2*h*w) :
    (1 <<< (m * (2*h*w))) / ((1 <<< (2*h*w)) - 1) * patChk h w b =
      packed (2*h*w) m (fun _ => patChk h w b) := by
  rw [one_eq (2*h*w) m hlb, one_mul_const]
theorem lane_and_hi (k X Y : ℕ) (hX : X < 2^k) (hY : Y < 2^k) :
    (X + 2^k * Y) &&& ((2^k - 1) * 2^k) = 2^k * Y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.add_comm X, Nat.testBit_two_pow_mul_add Y hX, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_mul]
  by_cases hj : j < k
  · have hkj : ¬ k ≤ j := by omega
    simp [hj, hkj]
  · have hjk : k ≤ j := by omega
    by_cases hj2 : j - k < k
    · simp [hj, hjk, hj2]
    · have hYb : Y.testBit (j - k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hj, hjk, hj2, hYb]
theorem lword_and_mh (w h n m : ℕ) (hw : 0 < w) (hh : 0 < h) (G D : ℕ → ℕ → ℕ)
    (hG : ∀ l < m, ∀ s < h, G l s < 2^w) (hD : ∀ l < m, ∀ s < h, D l s < 2^w)
    (hz : ∀ l, n ≤ l → l < m → (∀ s < h, G l s = 0) ∧ (∀ s < h, D l s = 0)) :
    lword (2^w) h n G D &&& packed (2*h*w) m (fun _ => patHi h w) = enc (2^w) h m D := by
  have hlb : 0 < 2*h*w := Nat.mul_pos (Nat.mul_pos (by norm_num) hh) hw
  have hQ : ((2:ℕ)^w)^(2*h) = 2^(2*h*w) := by rw [← pow_mul, Nat.mul_comm w (2*h)]
  have hP : ((2:ℕ)^w)^h = 2^(h*w) := by rw [← pow_mul, Nat.mul_comm w h]
  have hext : lword (2^w) h n G D = lword (2^w) h (n + (m - n)) G D :=
    (lword_extend (2^w) h n (m - n) G D (fun l h1 h2 => hz l h1 (by omega))).symm
  have hVfit : Fits (2*h*w) m (fun l => lane2 (2^w) h (G l) (D l)) := by
    intro l hl
    have h1 : word (2^w) h (G l) < (2^w)^h :=
      word_bound _ _ _ (Nat.two_pow_pos w) (fun s hs => hG l hl s hs)
    have h2 : word (2^w) h (D l) < (2^w)^h :=
      word_bound _ _ _ (Nat.two_pow_pos w) (fun s hs => hD l hl s hs)
    have e2 : (2:ℕ)^(2*h*w) = (2^w)^h * (2^w)^h := by ring
    show word (2^w) h (G l) + (2^w)^h * word (2^w) h (D l) < 2^(2*h*w)
    rw [e2]
    calc word (2^w) h (G l) + (2^w)^h * word (2^w) h (D l)
        < (2^w)^h + (2^w)^h * word (2^w) h (D l) := Nat.add_lt_add_right h1 _
      _ = (2^w)^h * (word (2^w) h (D l) + 1) := by ring
      _ ≤ (2^w)^h * (2^w)^h := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h2)
  have hmh : packed (2*h*w) m (fun _ => patHi h w) < 2^((2*h*w)*m) :=
    packed_lt _ _ _ (fun _ _ => patHi_lt h w)
  have hw2 : lword (2^w) h (n + (m - n)) G D =
      packed (2*h*w) (m + (n + (m - n) - m)) (fun l => lane2 (2^w) h (G l) (D l)) := by
    rw [show m + (n + (m - n) - m) = n + (m - n) by omega]
    unfold lword
    rw [hQ]
    rfl
  have hsplit := (split_word (2*h*w) m (n + (m - n) - m) (fun l => lane2 (2^w) h (G l) (D l)) hVfit).1
  rw [hext, hw2, and_mod_of_lt hmh, hsplit, word_and hlb _ _ hVfit (fun _ _ => patHi_lt h w)]
  unfold enc
  rw [hQ]
  show packed (2*h*w) m (fun l => lane2 (2^w) h (G l) (D l) &&& patHi h w) =
    packed (2*h*w) m (fun l => (2^w)^h * word (2^w) h (D l))
  apply pack_congr
  intro l hl
  have h1 : word (2^w) h (G l) < 2^(h*w) := by
    rw [← hP]; exact word_bound _ _ _ (Nat.two_pow_pos w) (fun s hs => hG l hl s hs)
  have h2 : word (2^w) h (D l) < 2^(h*w) := by
    rw [← hP]; exact word_bound _ _ _ (Nat.two_pow_pos w) (fun s hs => hD l hl s hs)
  show (word (2^w) h (G l) + (2^w)^h * word (2^w) h (D l)) &&& patHi h w =
    (2^w)^h * word (2^w) h (D l)
  rw [hP, patHi_eq]
  exact lane_and_hi (h*w) _ _ h1 h2
theorem enc_and_mh (w h n m : ℕ) (hw : 0 < w) (hh : 0 < h) (D : ℕ → ℕ → ℕ)
    (hD : ∀ l < m, ∀ s < h, D l s < 2^w) (hz : ∀ l, n ≤ l → l < m → ∀ s < h, D l s = 0) :
    enc (2^w) h n D &&& packed (2*h*w) m (fun _ => patHi h w) = enc (2^w) h m D := by
  rw [enc_eq_lword (2^w) h n D]
  exact lword_and_mh w h n m hw hh _ D (fun _ _ _ _ => Nat.two_pow_pos w) hD
    (fun l h1 h2 => ⟨fun _ _ => rfl, hz l h1 h2⟩)
def ftot (h : ℕ) (u : ℕ → ℕ → ℕ) (L : ℕ) : ℕ := ∑ s ∈ range h, fdat h u L s
theorem fdat_le_ftot (h : ℕ) (u : ℕ → ℕ → ℕ) (L s : ℕ) (hs : s < h) : fdat h u L s ≤ ftot h u L :=
  Finset.single_le_sum (f := fun s => fdat h u L s) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
theorem fgar_le_ftot (h : ℕ) (u : ℕ → ℕ → ℕ) (L s : ℕ) (hs : s < h) :
    fgar h u L s ≤ ftot h u L + (if 1 ≤ L then ftot h u (L - 1) else 0) := by
  have a1 : (if 1 ≤ L then u (L - 1) s else 0) ≤ fdat h u L s := by
    show (if 1 ≤ L then u (L - 1) s else 0) ≤ (if 1 ≤ L then u (L - 1) s + u (L - 1) (h + s) else 0)
    split_ifs <;> omega
  have a2 : (if 2 ≤ L then u (L - 2) (h + s) else 0) ≤ (if 1 ≤ L then fdat h u (L - 1) s else 0) := by
    show _ ≤ (if 1 ≤ L then (if 1 ≤ L - 1 then u (L - 1 - 1) s + u (L - 1 - 1) (h + s) else 0) else 0)
    rw [show L - 1 - 1 = L - 2 by omega]
    split_ifs <;> omega
  have a3 : (if 1 ≤ L then fdat h u (L - 1) s else 0) ≤ (if 1 ≤ L then ftot h u (L - 1) else 0) := by
    by_cases h1 : 1 ≤ L
    · rw [ite_eq_left h1, ite_eq_left h1]
      exact fdat_le_ftot h u (L - 1) s hs
    · simp [h1]
  have a4 := fdat_le_ftot h u L s hs
  show (if 1 ≤ L then u (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0) ≤ _
  omega
theorem fold_fits (w h m : ℕ) (u : ℕ → ℕ → ℕ)
    (hU : ∀ L < m, ftot h u L + (if 1 ≤ L then ftot h u (L - 1) else 0) < 2^w) :
    (∀ l < m, ∀ s < h, fgar h u l s < 2^w) ∧ (∀ l < m, ∀ s < h, fdat h u l s < 2^w) := by
  constructor
  · intro l hl s hs
    exact lt_of_le_of_lt (fgar_le_ftot h u l s hs) (hU l hl)
  · intro l hl s hs
    have h1 := hU l hl
    have h2 := fdat_le_ftot h u l s hs
    omega
theorem ftot_ucv (h La Lb : ℕ) (a b : ℕ → ℕ → ℕ) (L : ℕ) :
    ftot h (ucv h La Lb a b) L =
      if 1 ≤ L then conv La Lb (fun l => ∑ d ∈ range h, a l d) (fun l => ∑ e ∈ range h, b l e) (L - 1)
      else 0 := by
  by_cases hL : 1 ≤ L
  · rw [ite_eq_left hL]
    have e1 : ftot h (ucv h La Lb a b) L = ∑ t ∈ range (h + h), ucv h La Lb a b (L - 1) t := by
      unfold ftot
      rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      show (if 1 ≤ L then ucv h La Lb a b (L - 1) s + ucv h La Lb a b (L - 1) (h + s) else 0) = _
      rw [ite_eq_left hL]
    rw [e1]
    show (∑ t ∈ range (h + h), ∑ p ∈ antidiagonal (L - 1),
        if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) = _
    rw [Finset.sum_comm]
    unfold conv
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 < La ∧ p.2 < Lb
    · have e2 : ∀ t ∈ range (h + h),
          (if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) =
            gconv h h (a p.1) (b p.2) t := fun t _ => ite_eq_left hp
      rw [Finset.sum_congr rfl e2, gconv_total, ite_eq_left hp.1, ite_eq_left hp.2]
    · have e2 : ∀ t ∈ range (h + h),
          (if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0) = 0 :=
        fun t _ => ite_eq_right hp
      rw [Finset.sum_congr rfl e2, Finset.sum_const_zero]
      by_cases h1 : p.1 < La
      · have h2 : ¬ p.2 < Lb := fun h2 => hp ⟨h1, h2⟩
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  · rw [ite_eq_right hL]
    unfold ftot
    apply Finset.sum_eq_zero
    intro s _
    show (if 1 ≤ L then _ else 0) = 0
    rw [ite_eq_right hL]
theorem step_mul (w h La Lb m : ℕ) (hw : 0 < w) (hh : 0 < h) (a b : ℕ → ℕ → ℕ)
    (hU : ∀ L < m, ftot h (ucv h La Lb a b) L +
      (if 1 ≤ L then ftot h (ucv h La Lb a b) (L - 1) else 0) < 2^w) :
    (enc (2^w) h La a * (enc (2^w) h Lb b * cm h w)) &&& packed (2*h*w) m (fun _ => patHi h w) =
      enc (2^w) h m (fdat h (ucv h La Lb a b)) := by
  obtain ⟨hG, hD⟩ := fold_fits w h m _ hU
  rw [cm_eq, prod_fold_ext (2^w) h La Lb (La + Lb + 2 + m) a b (by omega)]
  exact lword_and_mh w h (La + Lb + 2 + m) m hw hh _ _ hG hD (fun l h1 h2 => absurd h2 (by omega))
theorem step_mul2 (w h La Lb Lc Ld m : ℕ) (hw : 0 < w) (hh : 0 < h) (a b c d : ℕ → ℕ → ℕ)
    (hU : ∀ L < m, (ftot h (ucv h La Lb a b) L + ftot h (ucv h Lc Ld c d) L) +
      (if 1 ≤ L then ftot h (ucv h La Lb a b) (L - 1) + ftot h (ucv h Lc Ld c d) (L - 1) else 0)
        < 2^w) :
    (enc (2^w) h La a * (enc (2^w) h Lb b * cm h w) + enc (2^w) h Lc c * (enc (2^w) h Ld d * cm h w))
      &&& packed (2*h*w) m (fun _ => patHi h w) =
      enc (2^w) h m (fun L s => fdat h (ucv h La Lb a b) L s + fdat h (ucv h Lc Ld c d) L s) := by
  have hN1 : La + Lb + 2 ≤ La + Lb + Lc + Ld + 2 + m := by omega
  have hN2 : Lc + Ld + 2 ≤ La + Lb + Lc + Ld + 2 + m := by omega
  rw [cm_eq, prod_fold_ext (2^w) h La Lb _ a b hN1, prod_fold_ext (2^w) h Lc Ld _ c d hN2, lword_add]
  apply lword_and_mh w h _ m hw hh
  · intro l hl s hs
    have g1 := fgar_le_ftot h (ucv h La Lb a b) l s hs
    have g2 := fgar_le_ftot h (ucv h Lc Ld c d) l s hs
    have g3 := hU l hl
    show fgar h (ucv h La Lb a b) l s + fgar h (ucv h Lc Ld c d) l s < 2^w
    by_cases h1 : 1 ≤ l
    · rw [ite_eq_left h1] at g1 g2 g3
      omega
    · rw [ite_eq_right h1] at g1 g2 g3
      omega
  · intro l hl s hs
    have d1 := fdat_le_ftot h (ucv h La Lb a b) l s hs
    have d2 := fdat_le_ftot h (ucv h Lc Ld c d) l s hs
    have g3 := hU l hl
    show fdat h (ucv h La Lb a b) l s + fdat h (ucv h Lc Ld c d) l s < 2^w
    omega
  · intro l h1 h2
    exact absurd h2 (by omega)
theorem enc_mul_cT (w h n : ℕ) (a : ℕ → ℕ → ℕ) :
    enc (2^w) h n a * cT h w = enc (2^w) h (1 + n) (lsh a) * cm h w := by
  rw [cT_eq, cm_eq, ← enc_shift]
  ring
end CutSound.LayoutNat
end
section
namespace CutSound.ChainG
open Finset CutSound.Word CutSound.Layout CutSound.LayoutNat CutSound.Guard
structure CU where
  one : ℕ
  mh2 : ℕ
  mh3 : ℕ
  mh4 : ℕ
  mh5 : ℕ
  mh6 : ℕ
  mh7 : ℕ
def cstU {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (k : CU → α) : α :=
  strict (1 <<< (m2 * (2*h*w))) fun p2 =>
  strict (p2 / ((1 <<< (2*h*w)) - 1)) fun onw =>
  strict (onw * patHi h w) fun mh2 =>
  strict (mh2 >>> ((m2 - m3) * (2*h*w))) fun mh3 =>
  strict (mh2 >>> ((m2 - m4) * (2*h*w))) fun mh4 =>
  strict (mh2 >>> ((m2 - m5) * (2*h*w))) fun mh5 =>
  strict (mh2 >>> ((m2 - m6) * (2*h*w))) fun mh6 =>
  strict (mh2 >>> ((m2 - m7) * (2*h*w))) fun mh7 =>
  k ⟨onw, mh2, mh3, mh4, mh5, mh6, mh7⟩
def chainG {α : Type} (h : ℕ) (cu : CU) (w P0 Wc R1 R1cT AcT Amc : ℕ) (k : List ℕ → α) : α :=
  strict ((P0 * Wc + R1 * R1cT) &&& cu.mh2) fun f2 =>
  strict ((f2 * Amc) &&& cu.mh3) fun f3 =>
  strict (f2 &&& cu.mh4) fun f24 =>
  strict ((f24 * (f24 * cm h w)) &&& cu.mh4) fun f4 =>
  strict ((f4 * AcT) &&& cu.mh5) fun f5 =>
  strict (f24 &&& cu.mh6) fun f26 =>
  strict (((f4 &&& cu.mh6) * (f26 * cm h w)) &&& cu.mh6) fun f6 =>
  strict (((f5 &&& cu.mh7) * ((f26 &&& cu.mh7) * cm h w)) &&& cu.mh7) fun f7 =>
  k [f2, f3, f4, f5, f6, f7]
abbrev mhW (h w m : ℕ) : ℕ := packed (2*h*w) m (fun _ => patHi h w)
theorem cstU_spec {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (hlb : 2 ≤ 2*h*w) (k : CU → α)
    (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2) :
    cstU h w m2 m3 m4 m5 m6 m7 k =
      k ⟨packed (2*h*w) m2 (fun _ => 1), mhW h w m2, mhW h w m3, mhW h w m4, mhW h w m5,
        mhW h w m6, mhW h w m7⟩ := by
  simp only [cstU, strict_eq]
  rw [one_eq (2*h*w) m2 hlb, one_mul_const,
    shr_const (2*h*w) m2 m3 (patHi h w) (patHi_lt h w) h3,
    shr_const (2*h*w) m2 m4 (patHi h w) (patHi_lt h w) h4,
    shr_const (2*h*w) m2 m5 (patHi h w) (patHi_lt h w) h5,
    shr_const (2*h*w) m2 m6 (patHi h w) (patHi_lt h w) h6,
    shr_const (2*h*w) m2 m7 (patHi h w) (patHi_lt h w) h7]
structure GIn where
  n0 : ℕ
  nw : ℕ
  nr : ℕ
  na : ℕ
  nm : ℕ
  p0 : ℕ → ℕ → ℕ
  wv : ℕ → ℕ → ℕ
  r1 : ℕ → ℕ → ℕ
  av : ℕ → ℕ → ℕ
  am : ℕ → ℕ → ℕ
structure Len where
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
def u2a (h : ℕ) (I : GIn) : ℕ → ℕ → ℕ := ucv h I.n0 I.nw I.p0 I.wv
def u2b (h : ℕ) (I : GIn) : ℕ → ℕ → ℕ := ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)
def g2 (h : ℕ) (I : GIn) : ℕ → ℕ → ℕ := fun L s => fdat h (u2a h I) L s + fdat h (u2b h I) L s
def u3 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := ucv h m.m2 I.nm (g2 h I) I.am
def g3 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := fdat h (u3 h I m)
def u4 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := ucv h m.m4 m.m4 (g2 h I) (g2 h I)
def g4 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := fdat h (u4 h I m)
def u5 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := ucv h m.m4 (1 + I.na) (g4 h I m) (lsh I.av)
def g5 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := fdat h (u5 h I m)
def u6 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := ucv h m.m6 m.m6 (g4 h I m) (g2 h I)
def g6 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := fdat h (u6 h I m)
def u7 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := ucv h m.m7 m.m7 (g5 h I m) (g2 h I)
def g7 (h : ℕ) (I : GIn) (m : Len) : ℕ → ℕ → ℕ := fdat h (u7 h I m)
def UOK (h w m : ℕ) (u : ℕ → ℕ → ℕ) : Prop :=
  ∀ L < m, ftot h u L + (if 1 ≤ L then ftot h u (L - 1) else 0) < 2^w
def UOK2 (h w m : ℕ) (u v : ℕ → ℕ → ℕ) : Prop :=
  ∀ L < m, (ftot h u L + ftot h v L) + (if 1 ≤ L then ftot h u (L - 1) + ftot h v (L - 1) else 0) < 2^w
structure GOK (h w : ℕ) (I : GIn) (m : Len) : Prop where
  o4 : m.m4 ≤ m.m2
  o6 : m.m6 ≤ m.m4
  o7 : m.m7 ≤ m.m6
  o75 : m.m7 ≤ m.m5
  U2 : UOK2 h w m.m2 (u2a h I) (u2b h I)
  U3 : UOK h w m.m3 (u3 h I m)
  U4 : UOK h w m.m4 (u4 h I m)
  U5 : UOK h w m.m5 (u5 h I m)
  U6 : UOK h w m.m6 (u6 h I m)
  U7 : UOK h w m.m7 (u7 h I m)
theorem g2_fit (h w m2 : ℕ) (I : GIn) (hU : UOK2 h w m2 (u2a h I) (u2b h I)) :
    ∀ l < m2, ∀ s < h, g2 h I l s < 2^w := by
  intro l hl s hs
  have d1 := fdat_le_ftot h (u2a h I) l s hs
  have d2 := fdat_le_ftot h (u2b h I) l s hs
  have g3 := hU l hl
  show fdat h (u2a h I) l s + fdat h (u2b h I) l s < 2^w
  omega
theorem chainG_spec {α : Type} (h w : ℕ) (hw : 0 < w) (hh : 0 < h) (cu : CU) (I : GIn) (m : Len)
    (k : List ℕ → α)
    (hm2 : cu.mh2 = mhW h w m.m2) (hm3 : cu.mh3 = mhW h w m.m3) (hm4 : cu.mh4 = mhW h w m.m4)
    (hm5 : cu.mh5 = mhW h w m.m5) (hm6 : cu.mh6 = mhW h w m.m6) (hm7 : cu.mh7 = mhW h w m.m7)
    (ok : GOK h w I m) :
    chainG h cu w (enc (2^w) h I.n0 I.p0) (enc (2^w) h I.nw I.wv * cm h w) (enc (2^w) h I.nr I.r1)
      (enc (2^w) h (1 + I.nr) (lsh I.r1) * cm h w) (enc (2^w) h (1 + I.na) (lsh I.av) * cm h w)
      (enc (2^w) h I.nm I.am * cm h w) k =
    k [enc (2^w) h m.m2 (g2 h I), enc (2^w) h m.m3 (g3 h I m), enc (2^w) h m.m4 (g4 h I m),
       enc (2^w) h m.m5 (g5 h I m), enc (2^w) h m.m6 (g6 h I m), enc (2^w) h m.m7 (g7 h I m)] := by
  have fit2 := g2_fit h w m.m2 I ok.U2
  have fit4 := (fold_fits w h m.m4 _ ok.U4).2
  have fit5 := (fold_fits w h m.m5 _ ok.U5).2
  have o4 := ok.o4
  have o6 := ok.o6
  have o7 := ok.o7
  have o75 := ok.o75
  have f2 : (enc (2^w) h I.n0 I.p0 * (enc (2^w) h I.nw I.wv * cm h w) +
      enc (2^w) h I.nr I.r1 * (enc (2^w) h (1 + I.nr) (lsh I.r1) * cm h w)) &&& cu.mh2 =
      enc (2^w) h m.m2 (g2 h I) := by
    rw [hm2]
    exact step_mul2 w h _ _ _ _ m.m2 hw hh _ _ _ _ ok.U2
  have f3 : (enc (2^w) h m.m2 (g2 h I) * (enc (2^w) h I.nm I.am * cm h w)) &&& cu.mh3 =
      enc (2^w) h m.m3 (g3 h I m) := by
    rw [hm3]
    exact step_mul w h _ _ m.m3 hw hh _ _ ok.U3
  have f24 : enc (2^w) h m.m2 (g2 h I) &&& cu.mh4 = enc (2^w) h m.m4 (g2 h I) := by
    rw [hm4]
    exact enc_and_mh w h m.m2 m.m4 hw hh _ (fun l hl s hs => fit2 l (by omega) s hs)
      (fun l h1 h2 => absurd h2 (by omega))
  have f4 : (enc (2^w) h m.m4 (g2 h I) * (enc (2^w) h m.m4 (g2 h I) * cm h w)) &&& cu.mh4 =
      enc (2^w) h m.m4 (g4 h I m) := by
    rw [hm4]
    exact step_mul w h _ _ m.m4 hw hh _ _ ok.U4
  have f5 : (enc (2^w) h m.m4 (g4 h I m) * (enc (2^w) h (1 + I.na) (lsh I.av) * cm h w)) &&& cu.mh5 =
      enc (2^w) h m.m5 (g5 h I m) := by
    rw [hm5]
    exact step_mul w h _ _ m.m5 hw hh _ _ ok.U5
  have f26 : enc (2^w) h m.m4 (g2 h I) &&& cu.mh6 = enc (2^w) h m.m6 (g2 h I) := by
    rw [hm6]
    exact enc_and_mh w h m.m4 m.m6 hw hh _ (fun l hl s hs => fit2 l (by omega) s hs)
      (fun l h1 h2 => absurd h2 (by omega))
  have f46 : enc (2^w) h m.m4 (g4 h I m) &&& cu.mh6 = enc (2^w) h m.m6 (g4 h I m) := by
    rw [hm6]
    exact enc_and_mh w h m.m4 m.m6 hw hh _ (fun l hl s hs => fit4 l (by omega) s hs)
      (fun l h1 h2 => absurd h2 (by omega))
  have f6 : (enc (2^w) h m.m6 (g4 h I m) * (enc (2^w) h m.m6 (g2 h I) * cm h w)) &&& cu.mh6 =
      enc (2^w) h m.m6 (g6 h I m) := by
    rw [hm6]
    exact step_mul w h _ _ m.m6 hw hh _ _ ok.U6
  have f57 : enc (2^w) h m.m5 (g5 h I m) &&& cu.mh7 = enc (2^w) h m.m7 (g5 h I m) := by
    rw [hm7]
    exact enc_and_mh w h m.m5 m.m7 hw hh _ (fun l hl s hs => fit5 l (by omega) s hs)
      (fun l h1 h2 => absurd h2 (by omega))
  have f267 : enc (2^w) h m.m6 (g2 h I) &&& cu.mh7 = enc (2^w) h m.m7 (g2 h I) := by
    rw [hm7]
    exact enc_and_mh w h m.m6 m.m7 hw hh _ (fun l hl s hs => fit2 l (by omega) s hs)
      (fun l h1 h2 => absurd h2 (by omega))
  have f7 : (enc (2^w) h m.m7 (g5 h I m) * (enc (2^w) h m.m7 (g2 h I) * cm h w)) &&& cu.mh7 =
      enc (2^w) h m.m7 (g7 h I m) := by
    rw [hm7]
    exact step_mul w h _ _ m.m7 hw hh _ _ ok.U7
  simp only [chainG, strict_eq]
  rw [f2, f3, f24, f4, f5, f26, f46, f6, f57, f267, f7]
end CutSound.ChainG
end
section
namespace CutSound.ChainT
open Finset CutSound.Word CutSound.Guard
def lmk (TW m : ℕ) : ℕ := (1 <<< (m * TW)) - 1
def thiW (TW B m2 : ℕ) : ℕ := ((1 <<< (m2 * TW)) / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))
def tchk (TW thi t : ℕ) : ℕ := (t + (t <<< TW)) &&& thi
def chainT {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) : α :=
  strict (1 <<< (m2 * TW)) fun p2 =>
  strict (p2 - 1) fun l2 =>
  strict ((1 <<< (m3 * TW)) - 1) fun l3 =>
  strict ((1 <<< (m4 * TW)) - 1) fun l4 =>
  strict ((1 <<< (m5 * TW)) - 1) fun l5 =>
  strict ((1 <<< (m6 * TW)) - 1) fun l6 =>
  strict ((1 <<< (m7 * TW)) - 1) fun l7 =>
  strict ((P0 * W + R1 * (R1 <<< TW)) &&& l2) fun t2 =>
  strict (((t2 &&& l3) * Am) &&& l3) fun t3 =>
  strict (t2 &&& l4) fun t24 =>
  strict ((t24 * t24) &&& l4) fun t4 =>
  strict ((t4 * (A <<< TW)) &&& l5) fun t5 =>
  strict (((t4 &&& l6) * (t24 &&& l6)) &&& l6) fun t6 =>
  strict (((t5 &&& l7) * (t24 &&& l7)) &&& l7) fun t7 =>
  strict ((p2 / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< B))) fun thi =>
  k [t2, t3, t4, t5, t6, t7]
    [tchk TW thi P0, tchk TW thi W, tchk TW thi R1, tchk TW thi A, tchk TW thi Am,
     tchk TW thi t2, tchk TW thi t3, tchk TW thi t4, tchk TW thi t5, tchk TW thi t6, tchk TW thi t7]
def tw2 (TW m2 P0 W R1 : ℕ) : ℕ := (P0 * W + R1 * (R1 <<< TW)) &&& lmk TW m2
def tw3 (TW m3 t2 Am : ℕ) : ℕ := ((t2 &&& lmk TW m3) * Am) &&& lmk TW m3
def tw24 (TW m4 t2 : ℕ) : ℕ := t2 &&& lmk TW m4
def tw4 (TW m4 t24 : ℕ) : ℕ := (t24 * t24) &&& lmk TW m4
def tw5 (TW m5 t4 A : ℕ) : ℕ := (t4 * (A <<< TW)) &&& lmk TW m5
def tw6 (TW m6 t4 t24 : ℕ) : ℕ := ((t4 &&& lmk TW m6) * (t24 &&& lmk TW m6)) &&& lmk TW m6
def tw7 (TW m7 t5 t24 : ℕ) : ℕ := ((t5 &&& lmk TW m7) * (t24 &&& lmk TW m7)) &&& lmk TW m7
structure TWords where
  t2 : ℕ
  t3 : ℕ
  t24 : ℕ
  t4 : ℕ
  t5 : ℕ
  t6 : ℕ
  t7 : ℕ
def words (TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) : TWords :=
  ⟨tw2 TW m2 P0 W R1,
   tw3 TW m3 (tw2 TW m2 P0 W R1) Am,
   tw24 TW m4 (tw2 TW m2 P0 W R1),
   tw4 TW m4 (tw24 TW m4 (tw2 TW m2 P0 W R1)),
   tw5 TW m5 (tw4 TW m4 (tw24 TW m4 (tw2 TW m2 P0 W R1))) A,
   tw6 TW m6 (tw4 TW m4 (tw24 TW m4 (tw2 TW m2 P0 W R1))) (tw24 TW m4 (tw2 TW m2 P0 W R1)),
   tw7 TW m7 (tw5 TW m5 (tw4 TW m4 (tw24 TW m4 (tw2 TW m2 P0 W R1))) A)
     (tw24 TW m4 (tw2 TW m2 P0 W R1))⟩
theorem chainT_eval {α : Type} (TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → List ℕ → α) :
    chainT TW B m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      k [(words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t2, (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t3,
         (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t4, (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t5,
         (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t6, (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t7]
        [tchk TW (thiW TW B m2) P0, tchk TW (thiW TW B m2) W, tchk TW (thiW TW B m2) R1,
         tchk TW (thiW TW B m2) A, tchk TW (thiW TW B m2) Am,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t2,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t3,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t4,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t5,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t6,
         tchk TW (thiW TW B m2) (words TW m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t7] := by
  simp only [chainT, strict_eq]
  rfl
def lsT (f : ℕ → ℕ) (i : ℕ) : ℕ := if 1 ≤ i then f (i - 1) else 0
theorem shl_packed (w n : ℕ) (f : ℕ → ℕ) : packed w n f <<< w = packed w (1 + n) (lsT f) := by
  rw [Nat.shiftLeft_eq, show (2:ℕ)^w = 2^(w*1) by rw [Nat.mul_one], packed_shift]
  rfl
theorem conv_tr (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    conv n m f g k =
      conv n m (fun i => if i < n then f i else 0) (fun j => if j < m then g j else 0) k := by
  unfold conv
  apply Finset.sum_congr rfl
  intro v _
  by_cases h1 : v.1 < n <;> by_cases h2 : v.2 < m <;> simp [h1, h2]
theorem conv_le_tr {n m N M k : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N, i < n → f i ≤ M)
    (hg : ∀ j < N, j < m → g j ≤ M) (hk : k < N) : conv n m f g k ≤ N * (M * M) := by
  rw [conv_tr]
  apply conv_le_sq
  · intro i hi
    by_cases h : i < n
    · rw [ite_eq_left h]; exact hf i hi h
    · rw [ite_eq_right h]; exact Nat.zero_le _
  · intro j hj
    by_cases h : j < m
    · rw [ite_eq_left h]; exact hg j hj h
    · rw [ite_eq_right h]; exact Nat.zero_le _
  · exact hk
theorem conv_len_l {n n' m k : ℕ} (f g : ℕ → ℕ) (h1 : k < n) (h2 : k < n') :
    conv n m f g k = conv n' m f g k := by
  unfold conv
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.1 + v.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  have a1 : v.1 < n := by omega
  have a2 : v.1 < n' := by omega
  rw [ite_eq_left a1, ite_eq_left a2]
theorem packed_ext_zero (w n e : ℕ) (c : ℕ → ℕ) (hz : ∀ i, n ≤ i → i < n + e → c i = 0) :
    packed w (n + e) c = packed w n c := by
  have hsp := word_split (2^w) n e c
  have h0 : word (2^w) e (fun j => c (n + j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hc : c (n + j) = 0 := hz (n + j) (by omega) (by omega)
    simp [hc]
  simp only [packed]
  rw [hsp, h0, Nat.mul_zero, Nat.add_zero]
theorem prod_low {w n m N M : ℕ} (f g : ℕ → ℕ) (hf : ∀ i < N, i < n → f i ≤ M)
    (hg : ∀ j < N, j < m → g j ≤ M) (hT : N * (M * M) < 2^w) :
    (packed w n f * packed w m g) &&& lmk w N = packed w N (conv n m f g) := by
  rw [lmk, and_low, Nat.mul_comm N w, word_mul_eq_conv]
  apply mod_packed_low
  · intro k hk
    exact lt_of_le_of_lt (conv_le_tr f g hf hg hk) hT
  · intro i hi _
    exact conv_eq_zero f g (by omega)
theorem prod2_low {w n m n' m' N M : ℕ} (f g f' g' : ℕ → ℕ)
    (hf : ∀ i < N, i < n → f i ≤ M) (hg : ∀ j < N, j < m → g j ≤ M)
    (hf' : ∀ i < N, i < n' → f' i ≤ M) (hg' : ∀ j < N, j < m' → g' j ≤ M)
    (hT : 2 * (N * (M * M)) < 2^w) :
    (packed w n f * packed w m g + packed w n' f' * packed w m' g') &&& lmk w N =
      packed w N (fun k => conv n m f g k + conv n' m' f' g' k) := by
  rw [lmk, and_low, Nat.mul_comm N w, word_mul_eq_conv, word_mul_eq_conv]
  have e1 : word (2^w) (n + m) (conv n m f g) = packed w (n + m + (n' + m')) (conv n m f g) :=
    (packed_ext_zero w (n + m) (n' + m') _ (fun i hi _ => conv_eq_zero f g (by omega))).symm
  have e2 : word (2^w) (n' + m') (conv n' m' f' g') =
      packed w (n + m + (n' + m')) (conv n' m' f' g') := by
    rw [show n + m + (n' + m') = n' + m' + (n + m) by omega]
    exact (packed_ext_zero w (n' + m') (n + m) _ (fun i hi _ => conv_eq_zero f' g' (by omega))).symm
  rw [e1, e2, pack_add]
  apply mod_packed_low
  · intro k hk
    have b1 := conv_le_tr f g hf hg hk
    have b2 := conv_le_tr f' g' hf' hg' hk
    show conv n m f g k + conv n' m' f' g' k < 2^w
    omega
  · intro i hi _
    show conv n m f g i + conv n' m' f' g' i = 0
    rw [conv_eq_zero f g (by omega), conv_eq_zero f' g' (by omega)]
theorem trunc_low (w n m : ℕ) (f : ℕ → ℕ) (hm : m ≤ n) (fit : ∀ i < m, f i < 2^w) :
    packed w n f &&& lmk w m = packed w m f := by
  rw [lmk, and_low, Nat.mul_comm m w]
  have h := (split_word w m (n - m) f fit).1
  rw [show m + (n - m) = n by omega] at h
  exact h
theorem tcheck_gen {w b m N : ℕ} (hw : 0 < w) (hb : b ≤ w) (T : ℕ → ℕ)
    (hT : ∀ l < m, l < N → T l < 2^(w-1))
    (ok : (packed w m T + (packed w m T <<< w)) &&& packed w N (fun _ => 2^w - 2^b) = 0) :
    ∀ l < m, l < N → T l + (if 1 ≤ l then T (l-1) else 0) < 2^b := by
  have pow2 : 2^w = 2^(w-1)+2^(w-1) := by
    conv_lhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
  obtain ⟨K, hKm, hKN, hKl⟩ : ∃ K, K ≤ m ∧ K ≤ N ∧ ∀ l, l < m → l < N → l < K :=
    ⟨min m N, Nat.min_le_left m N, Nat.min_le_right m N, fun l h1 h2 => Nat.lt_min.mpr ⟨h1, h2⟩⟩
  have hS : Fits w K (fun l => (if l < m then T l else 0) + (if 1 ≤ l then T (l-1) else 0)) := by
    intro l hl
    have h1 : (if l < m then T l else 0) < 2^(w-1) := by
      rw [ite_eq_left (show l < m by omega)]
      exact hT l (by omega) (by omega)
    have h2 : (if 1 ≤ l then T (l-1) else 0) < 2^(w-1) := by
      by_cases h : 1 ≤ l
      · rw [ite_eq_left h]; exact hT (l-1) (by omega) (by omega)
      · rw [ite_eq_right h]; exact Nat.two_pow_pos _
    show (if l < m then T l else 0) + (if 1 ≤ l then T (l-1) else 0) < 2^w
    omega
  have hmask : Fits w N (fun _ => 2^w - 2^b) := fun _ _ => by
    have := Nat.two_pow_pos b
    have := Nat.two_pow_pos w
    show 2^w - 2^b < 2^w
    omega
  rw [tsum_word] at ok
  have h0 : Nat.mod ((packed w (m+1) (fun l => (if l < m then T l else 0) +
      (if 1 ≤ l then T (l-1) else 0))) &&& packed w N (fun _ => 2^w - 2^b)) (2^(w*K)) = 0 := by
    rw [ok]
    exact Nat.zero_mod _
  have hlo := (split_word w K (m + 1 - K) (fun l => (if l < m then T l else 0) +
      (if 1 ≤ l then T (l-1) else 0)) hS).1
  rw [show K + (m + 1 - K) = m + 1 by omega] at hlo
  have hlow := (split_word w K (N - K) (fun _ => 2^w - 2^b) (fun i hi => hmask i (by omega))).1
  rw [show K + (N - K) = N by omega] at hlow
  rw [mod_and, hlo, hlow] at h0
  have key := (chk_const_zero_iff hw hb _ hS).mp h0
  intro l hl hlN
  have h := key l (hKl l hl hlN)
  rw [ite_eq_left hl] at h
  exact h
theorem thi_gen (TW m2 b : ℕ) (hTW : 2 ≤ TW) :
    ((1 <<< (m2 * TW)) / ((1 <<< TW) - 1)) * ((1 <<< TW) - (1 <<< b)) =
      packed TW m2 (fun _ => 2^TW - 2^b) := by
  rw [one_eq TW m2 hTW, Nat.one_shiftLeft, Nat.one_shiftLeft, one_mul_const]
theorem thi_eq (TW B m2 : ℕ) (hTW : 2 ≤ TW) :
    thiW TW B m2 = packed TW m2 (fun _ => 2^TW - 2^B) :=
  thi_gen TW m2 B hTW
structure TIn where
  n0 : ℕ
  nw : ℕ
  nr : ℕ
  na : ℕ
  nm : ℕ
  f0 : ℕ → ℕ
  fw : ℕ → ℕ
  fr : ℕ → ℕ
  fa : ℕ → ℕ
  fm : ℕ → ℕ
structure TLen where
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
def T2 (I : TIn) (k : ℕ) : ℕ := conv I.n0 I.nw I.f0 I.fw k + conv I.nr (1 + I.nr) I.fr (lsT I.fr) k
def T3 (I : TIn) (m : TLen) : ℕ → ℕ := conv m.m2 I.nm (T2 I) I.fm
def T4 (I : TIn) (m : TLen) : ℕ → ℕ := conv m.m4 m.m4 (T2 I) (T2 I)
def T5 (I : TIn) (m : TLen) : ℕ → ℕ := conv m.m4 (1 + I.na) (T4 I m) (lsT I.fa)
def T6 (I : TIn) (m : TLen) : ℕ → ℕ := conv m.m6 m.m6 (T4 I m) (T2 I)
def T7 (I : TIn) (m : TLen) : ℕ → ℕ := conv m.m7 m.m7 (T5 I m) (T2 I)
def Pair (B m : ℕ) (T : ℕ → ℕ) : Prop := ∀ l < m, T l + (if 1 ≤ l then T (l-1) else 0) < 2^B
structure TOK (TW B : ℕ) (I : TIn) (m : TLen) : Prop where
  hB : 1 ≤ B
  hTW : B + 1 ≤ TW
  o3 : m.m3 ≤ m.m2
  o4 : m.m4 ≤ m.m2
  o5 : m.m5 ≤ m.m2
  o6 : m.m6 ≤ m.m4
  o7 : m.m7 ≤ m.m6
  o75 : m.m7 ≤ m.m5
  hN : 2 * (m.m2 * ((2^B - 1) * (2^B - 1))) < 2^(TW - 1)
  b0 : ∀ i < I.n0, I.f0 i < 2^(TW - 1)
  bw : ∀ i < I.nw, I.fw i < 2^(TW - 1)
  br : ∀ i < I.nr, I.fr i < 2^(TW - 1)
  ba : ∀ i < I.na, I.fa i < 2^(TW - 1)
  bm : ∀ i < I.nm, I.fm i < 2^(TW - 1)
  c0 : tchk TW (thiW TW B m.m2) (packed TW I.n0 I.f0) = 0
  cw : tchk TW (thiW TW B m.m2) (packed TW I.nw I.fw) = 0
  cr : tchk TW (thiW TW B m.m2) (packed TW I.nr I.fr) = 0
  ca : tchk TW (thiW TW B m.m2) (packed TW I.na I.fa) = 0
  cm : tchk TW (thiW TW B m.m2) (packed TW I.nm I.fm) = 0
  c2 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t2 = 0
  c3 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t3 = 0
  c4 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t4 = 0
  c5 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t5 = 0
  c6 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t6 = 0
  c7 : tchk TW (thiW TW B m.m2) (words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0)
    (packed TW I.nw I.fw) (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)).t7 = 0
theorem in_bound {TW B m2 n : ℕ} (hB : 1 ≤ B) (hTW : B + 1 ≤ TW) (f : ℕ → ℕ)
    (hb : ∀ i < n, f i < 2^(TW - 1)) (hc : tchk TW (thiW TW B m2) (packed TW n f) = 0) :
    ∀ i < m2, i < n → f i ≤ 2^B - 1 := by
  unfold tchk at hc
  rw [thi_eq TW B m2 (by omega)] at hc
  have key := tcheck_gen (w := TW) (b := B) (m := n) (N := m2) (by omega) (by omega) f
    (fun l hl _ => hb l hl) hc
  intro i hi hin
  have := key i hin hi
  omega
theorem out_pair {TW B m2 mk : ℕ} (hB : 1 ≤ B) (hTW : B + 1 ≤ TW) (hmk : mk ≤ m2) (T : ℕ → ℕ)
    (hb : ∀ l < mk, T l < 2^(TW - 1)) (hc : tchk TW (thiW TW B m2) (packed TW mk T) = 0) :
    Pair B mk T := by
  unfold tchk at hc
  rw [thi_eq TW B m2 (by omega)] at hc
  have key := tcheck_gen (w := TW) (b := B) (m := mk) (N := m2) (by omega) (by omega) T
    (fun l hl _ => hb l hl) hc
  intro l hl
  exact key l hl (by omega)
theorem pair_le {B m : ℕ} {T : ℕ → ℕ} (h : Pair B m T) : ∀ i < m, T i ≤ 2^B - 1 := by
  intro i hi
  have := h i hi
  omega
theorem chainT_sound (TW B : ℕ) (I : TIn) (m : TLen) (ok : TOK TW B I m) :
    let ws := words TW m.m2 m.m3 m.m4 m.m5 m.m6 m.m7 (packed TW I.n0 I.f0) (packed TW I.nw I.fw)
      (packed TW I.nr I.fr) (packed TW I.na I.fa) (packed TW I.nm I.fm)
    ws.t2 = packed TW m.m2 (T2 I) ∧ ws.t3 = packed TW m.m3 (T3 I m) ∧
    ws.t4 = packed TW m.m4 (T4 I m) ∧ ws.t5 = packed TW m.m5 (T5 I m) ∧
    ws.t6 = packed TW m.m6 (T6 I m) ∧ ws.t7 = packed TW m.m7 (T7 I m) ∧
    Pair B m.m2 (T2 I) ∧ Pair B m.m3 (T3 I m) ∧ Pair B m.m4 (T4 I m) ∧ Pair B m.m5 (T5 I m) ∧
    Pair B m.m6 (T6 I m) ∧ Pair B m.m7 (T7 I m) := by
  intro ws
  have hB := ok.hB
  have hTW := ok.hTW
  have o3 := ok.o3
  have o4 := ok.o4
  have o5 := ok.o5
  have o6 := ok.o6
  have o7 := ok.o7
  have o75 := ok.o75
  have hN := ok.hN
  have hM : (2:ℕ)^(TW - 1) ≤ 2^TW := Nat.pow_le_pow_right (by norm_num) (by omega)
  have i0 := in_bound hB hTW I.f0 ok.b0 ok.c0
  have iw := in_bound hB hTW I.fw ok.bw ok.cw
  have ir := in_bound hB hTW I.fr ok.br ok.cr
  have ia := in_bound hB hTW I.fa ok.ba ok.ca
  have im := in_bound hB hTW I.fm ok.bm ok.cm
  have irs : ∀ j < m.m2, j < 1 + I.nr → lsT I.fr j ≤ 2^B - 1 := by
    intro j hj hjn
    unfold lsT
    by_cases h : 1 ≤ j
    · rw [ite_eq_left h]; exact ir (j - 1) (by omega) (by omega)
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have ias : ∀ j < m.m2, j < 1 + I.na → lsT I.fa j ≤ 2^B - 1 := by
    intro j hj hjn
    unfold lsT
    by_cases h : 1 ≤ j
    · rw [ite_eq_left h]; exact ia (j - 1) (by omega) (by omega)
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have e2 : ws.t2 = packed TW m.m2 (T2 I) := by
    show (packed TW I.n0 I.f0 * packed TW I.nw I.fw +
        packed TW I.nr I.fr * (packed TW I.nr I.fr <<< TW)) &&& lmk TW m.m2 = _
    rw [shl_packed]
    exact prod2_low (M := 2^B - 1) I.f0 I.fw I.fr (lsT I.fr) i0 iw ir irs (by omega)
  have b2 : ∀ l < m.m2, T2 I l < 2^(TW - 1) := by
    intro l hl
    have x1 := conv_le_tr (n := I.n0) (m := I.nw) (N := m.m2) (M := 2^B - 1) I.f0 I.fw i0 iw hl
    have x2 := conv_le_tr (n := I.nr) (m := 1 + I.nr) (N := m.m2) (M := 2^B - 1) I.fr (lsT I.fr) ir irs hl
    show conv I.n0 I.nw I.f0 I.fw l + conv I.nr (1 + I.nr) I.fr (lsT I.fr) l < 2^(TW - 1)
    omega
  have p2 : Pair B m.m2 (T2 I) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m2 (T2 I)) = 0 := by
      rw [← e2]
      exact ok.c2
    exact out_pair hB hTW (le_refl _) (T2 I) b2 hc
  have q2 := pair_le p2
  have e24 : ws.t24 = packed TW m.m4 (T2 I) := by
    show ws.t2 &&& lmk TW m.m4 = _
    rw [e2]
    exact trunc_low TW m.m2 m.m4 (T2 I) o4 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)
  have e3 : ws.t3 = packed TW m.m3 (T3 I m) := by
    show ((ws.t2 &&& lmk TW m.m3) * packed TW I.nm I.fm) &&& lmk TW m.m3 = _
    have ht := trunc_low TW m.m2 m.m3 (T2 I) o3 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)
    have hmul : m.m3 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o3
    have hp := prod_low (w := TW) (n := m.m3) (m := I.nm) (N := m.m3) (M := 2^B - 1) (T2 I) I.fm
      (fun i hi _ => q2 i (by omega)) (fun j hj hj2 => im j (by omega) hj2) (by omega)
    rw [e2, ht, hp]
    exact pack_congr TW m.m3 (fun k hk => conv_len_l (T2 I) I.fm hk (by omega))
  have b3 : ∀ l < m.m3, T3 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m2) (m := I.nm) (N := m.m3) (M := 2^B - 1) (T2 I) I.fm (fun i hi hi2 => q2 i hi2)
      (fun j hj hj2 => im j (by omega) hj2) hl
    have hmul : m.m3 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o3
    show conv m.m2 I.nm (T2 I) I.fm l < 2^(TW - 1)
    omega
  have p3 : Pair B m.m3 (T3 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m3 (T3 I m)) = 0 := by
      rw [← e3]
      exact ok.c3
    exact out_pair hB hTW o3 (T3 I m) b3 hc
  have e4 : ws.t4 = packed TW m.m4 (T4 I m) := by
    show (ws.t24 * ws.t24) &&& lmk TW m.m4 = _
    rw [e24]
    exact prod_low (M := 2^B - 1) (T2 I) (T2 I) (fun i hi hi2 => q2 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m4 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ o4
        omega)
  have b4 : ∀ l < m.m4, T4 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m4) (m := m.m4) (N := m.m4) (M := 2^B - 1) (T2 I) (T2 I) (fun i hi hi2 => q2 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m4 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o4
    show conv m.m4 m.m4 (T2 I) (T2 I) l < 2^(TW - 1)
    omega
  have p4 : Pair B m.m4 (T4 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m4 (T4 I m)) = 0 := by
      rw [← e4]
      exact ok.c4
    exact out_pair hB hTW o4 (T4 I m) b4 hc
  have q4 := pair_le p4
  have e5 : ws.t5 = packed TW m.m5 (T5 I m) := by
    show (ws.t4 * (packed TW I.na I.fa <<< TW)) &&& lmk TW m.m5 = _
    rw [e4, shl_packed]
    exact prod_low (M := 2^B - 1) (T4 I m) (lsT I.fa) (fun i hi hi2 => q4 i hi2)
      (fun j hj hj2 => ias j (by omega) hj2) (by
        have : m.m5 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ o5
        omega)
  have b5 : ∀ l < m.m5, T5 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m4) (m := 1 + I.na) (N := m.m5) (M := 2^B - 1) (T4 I m) (lsT I.fa) (fun i hi hi2 => q4 i hi2)
      (fun j hj hj2 => ias j (by omega) hj2) hl
    have hmul : m.m5 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ o5
    show conv m.m4 (1 + I.na) (T4 I m) (lsT I.fa) l < 2^(TW - 1)
    omega
  have p5 : Pair B m.m5 (T5 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m5 (T5 I m)) = 0 := by
      rw [← e5]
      exact ok.c5
    exact out_pair hB hTW o5 (T5 I m) b5 hc
  have q5 := pair_le p5
  have e6 : ws.t6 = packed TW m.m6 (T6 I m) := by
    show ((ws.t4 &&& lmk TW m.m6) * (ws.t24 &&& lmk TW m.m6)) &&& lmk TW m.m6 = _
    rw [e4, e24, trunc_low TW m.m4 m.m6 (T4 I m) o6 (fun i hi => lt_of_lt_of_le (b4 i (by omega)) hM),
      trunc_low TW m.m4 m.m6 (T2 I) o6 (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)]
    exact prod_low (M := 2^B - 1) (T4 I m) (T2 I) (fun i hi hi2 => q4 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m6 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  have b6 : ∀ l < m.m6, T6 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m6) (m := m.m6) (N := m.m6) (M := 2^B - 1) (T4 I m) (T2 I) (fun i hi hi2 => q4 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m6 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    show conv m.m6 m.m6 (T4 I m) (T2 I) l < 2^(TW - 1)
    omega
  have p6 : Pair B m.m6 (T6 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m6 (T6 I m)) = 0 := by
      rw [← e6]
      exact ok.c6
    exact out_pair hB hTW (by omega) (T6 I m) b6 hc
  have e7 : ws.t7 = packed TW m.m7 (T7 I m) := by
    show ((ws.t5 &&& lmk TW m.m7) * (ws.t24 &&& lmk TW m.m7)) &&& lmk TW m.m7 = _
    rw [e5, e24, trunc_low TW m.m5 m.m7 (T5 I m) o75 (fun i hi => lt_of_lt_of_le (b5 i (by omega)) hM),
      trunc_low TW m.m4 m.m7 (T2 I) (by omega) (fun i hi => lt_of_lt_of_le (b2 i (by omega)) hM)]
    exact prod_low (M := 2^B - 1) (T5 I m) (T2 I) (fun i hi hi2 => q5 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) (by
        have : m.m7 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
          Nat.mul_le_mul_right _ (by omega)
        omega)
  have b7 : ∀ l < m.m7, T7 I m l < 2^(TW - 1) := by
    intro l hl
    have x := conv_le_tr (n := m.m7) (m := m.m7) (N := m.m7) (M := 2^B - 1) (T5 I m) (T2 I) (fun i hi hi2 => q5 i (by omega))
      (fun j hj hj2 => q2 j (by omega)) hl
    have hmul : m.m7 * ((2^B - 1) * (2^B - 1)) ≤ m.m2 * ((2^B - 1) * (2^B - 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    show conv m.m7 m.m7 (T5 I m) (T2 I) l < 2^(TW - 1)
    omega
  have p7 : Pair B m.m7 (T7 I m) := by
    have hc : tchk TW (thiW TW B m.m2) (packed TW m.m7 (T7 I m)) = 0 := by
      rw [← e7]
      exact ok.c7
    exact out_pair hB hTW (by omega) (T7 I m) b7 hc
  exact ⟨e2, e3, e4, e5, e6, e7, p2, p3, p4, p5, p6, p7⟩
end CutSound.ChainT
end
section
namespace CutSound.ChainLink
open Finset CutSound.Word CutSound.Layout CutSound.LayoutNat CutSound.ChainG CutSound.ChainT
def shf (d : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ := if d ≤ L then f (L - d) else 0
def tot (h : ℕ) (a : ℕ → ℕ → ℕ) (l : ℕ) : ℕ := ∑ s ∈ range h, a l s
theorem shf_zero (f : ℕ → ℕ) : shf 0 f = f := by
  funext L
  simp [shf]
theorem shf_add (a b : ℕ) (f : ℕ → ℕ) : shf a (shf b f) = shf (a + b) f := by
  funext L
  unfold shf
  by_cases h1 : a ≤ L
  · by_cases h2 : b ≤ L - a
    · have h3 : a + b ≤ L := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, show L - a - b = L - (a + b) by omega]
    · have h3 : ¬ a + b ≤ L := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
  · have h3 : ¬ a + b ≤ L := by omega
    rw [ite_eq_right h1, ite_eq_right h3]
theorem shf_congr_lt {d K L : ℕ} {X Y : ℕ → ℕ} (h : ∀ i < K, X i = Y i) (hL : L < K + d) :
    shf d X L = shf d Y L := by
  unfold shf
  by_cases hd : d ≤ L
  · rw [ite_eq_left hd, ite_eq_left hd, h (L - d) (by omega)]
  · rw [ite_eq_right hd, ite_eq_right hd]
theorem conv_sh1_l_succ (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    conv (n + 1) m (shf 1 f) g (k + 1) = conv n m f g k := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_succ]
  have h0 : shf 1 f 0 = 0 := by simp [shf]
  first
    | (simp only [h0, ite_self, zero_mul, zero_add]
       apply Finset.sum_congr rfl
       intro p _
       by_cases h : p.1 < n <;> simp [shf, h])
    | simp [shf]
theorem conv_sh1_r_succ (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    conv n (m + 1) f (shf 1 g) (k + 1) = conv n m f g k := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_succ']
  have h0 : shf 1 g 0 = 0 := by simp [shf]
  first
    | (simp only [h0, ite_self, mul_zero, zero_add]
       apply Finset.sum_congr rfl
       intro p _
       by_cases h : p.2 < m <;> simp [shf, h])
    | simp [shf]
theorem conv_sh1_l (n m : ℕ) (f g : ℕ → ℕ) : conv (n + 1) m (shf 1 f) g = shf 1 (conv n m f g) := by
  funext k
  cases k with
  | zero => simp [conv, shf]
  | succ k =>
    rw [conv_sh1_l_succ]
    simp [shf]
theorem conv_sh1_r (n m : ℕ) (f g : ℕ → ℕ) : conv n (m + 1) f (shf 1 g) = shf 1 (conv n m f g) := by
  funext k
  cases k with
  | zero => simp [conv, shf]
  | succ k =>
    rw [conv_sh1_r_succ]
    simp [shf]
theorem conv_shd_l (n m d : ℕ) (f g : ℕ → ℕ) : conv (n + d) m (shf d f) g = shf d (conv n m f g) := by
  induction d with
  | zero => rw [shf_zero, shf_zero, Nat.add_zero]
  | succ d ih =>
    have e : shf (d + 1) f = shf 1 (shf d f) := by rw [shf_add, Nat.add_comm 1 d]
    rw [show n + (d + 1) = (n + d) + 1 by omega, e, conv_sh1_l, ih, shf_add, Nat.add_comm 1 d]
theorem conv_shd_r (n m e : ℕ) (f g : ℕ → ℕ) : conv n (m + e) f (shf e g) = shf e (conv n m f g) := by
  induction e with
  | zero => rw [shf_zero, shf_zero, Nat.add_zero]
  | succ e ih =>
    have he : shf (e + 1) g = shf 1 (shf e g) := by rw [shf_add, Nat.add_comm 1 e]
    rw [show m + (e + 1) = (m + e) + 1 by omega, he, conv_sh1_r, ih, shf_add, Nat.add_comm 1 e]
theorem conv_len {n m n' m' k : ℕ} (f g : ℕ → ℕ) (h1 : k < n) (h2 : k < n') (h3 : k < m) (h4 : k < m') :
    conv n m f g k = conv n' m' f g k := by
  unfold conv
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.1 + v.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  have a1 : v.1 < n := by omega
  have a2 : v.1 < n' := by omega
  have a3 : v.2 < m := by omega
  have a4 : v.2 < m' := by omega
  simp [a1, a2, a3, a4]
theorem conv_congr_le {n m k : ℕ} {f f' g g' : ℕ → ℕ} (hf : ∀ i ≤ k, f i = f' i)
    (hg : ∀ j ≤ k, g j = g' j) : conv n m f g k = conv n m f' g' k := by
  unfold conv
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.1 + v.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  rw [hf v.1 (by omega), hg v.2 (by omega)]
theorem tot_lsh (h : ℕ) (a : ℕ → ℕ → ℕ) : tot h (lsh a) = shf 1 (tot h a) := by
  funext l
  simp only [tot, shf]
  by_cases hl : 1 ≤ l
  · rw [ite_eq_left hl]
    apply Finset.sum_congr rfl
    intro s _
    show (if 1 ≤ l then a (l - 1) s else 0) = a (l - 1) s
    rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    apply Finset.sum_eq_zero
    intro s _
    show (if 1 ≤ l then a (l - 1) s else 0) = 0
    rw [ite_eq_right hl]
theorem tot_g2 (h : ℕ) (I : GIn) (L : ℕ) :
    tot h (g2 h I) L = ftot h (u2a h I) L + ftot h (u2b h I) L := by
  simp only [tot, ftot]
  rw [← Finset.sum_add_distrib]
  rfl
theorem ftot_ucv' (h La Lb : ℕ) (a b : ℕ → ℕ → ℕ) (L : ℕ) :
    ftot h (ucv h La Lb a b) L = shf 1 (conv La Lb (tot h a) (tot h b)) L := by
  rw [ftot_ucv]
  rfl
def tin (h : ℕ) (I : GIn) : TIn :=
  ⟨I.n0, I.nw, I.nr, I.na, I.nm, tot h I.p0, tot h I.wv, tot h I.r1, tot h I.av, tot h I.am⟩
theorem stage2 (h : ℕ) (I : GIn) (L : ℕ) :
    ftot h (u2a h I) L + ftot h (u2b h I) L = shf 1 (T2 (tin h I)) L := by
  rw [u2a, u2b, ftot_ucv', ftot_ucv', tot_lsh]
  unfold shf
  by_cases hL : 1 ≤ L
  · rw [ite_eq_left hL, ite_eq_left hL, ite_eq_left hL]
    rfl
  · simp [hL]
theorem tot_g2_eq (h : ℕ) (I : GIn) : tot h (g2 h I) = shf 1 (T2 (tin h I)) :=
  funext fun L => (tot_g2 h I L).trans (stage2 h I L)
theorem stage3 (h : ℕ) (I : GIn) (m : Len) (mT : TLen) (e2 : m.m2 = mT.m2 + 1) (L : ℕ) :
    ftot h (u3 h I m) L = shf 2 (T3 (tin h I) mT) L := by
  have e : shf 2 (T3 (tin h I) mT) = shf 1 (shf 1 (T3 (tin h I) mT)) := (shf_add 1 1 _).symm
  rw [u3, ftot_ucv', tot_g2_eq, e2, conv_sh1_l, e]
  rfl
theorem stage4 (h : ℕ) (I : GIn) (m : Len) (mT : TLen) (e4 : m.m4 = mT.m4 + 3) (L : ℕ)
    (hL : L < m.m4) :
    ftot h (u4 h I m) L = shf 3 (T4 (tin h I) mT) L := by
  have e : shf 3 (T4 (tin h I) mT) = shf 1 (shf 1 (shf 1 (T4 (tin h I) mT))) :=
    ((shf_add 1 1 _).trans (shf_add (1 + 1) 1 _)).symm
  rw [u4, ftot_ucv', tot_g2_eq, e4, show mT.m4 + 3 = (mT.m4 + 2) + 1 by omega, conv_sh1_l,
    conv_sh1_r, e]
  refine shf_congr_lt (K := mT.m4 + 2) ?_ (by omega)
  intro i hi
  refine shf_congr_lt (K := mT.m4 + 1) ?_ (by omega)
  intro j hj
  refine shf_congr_lt (K := mT.m4) ?_ (by omega)
  intro k hk
  exact conv_len _ _ (by omega) (by omega) (by omega) (by omega)
theorem stage5 (h : ℕ) (I : GIn) (m : Len) (mT : TLen) (e4 : m.m4 = mT.m4 + 3)
    (e5 : m.m5 = mT.m5 + 4) (t54 : mT.m5 ≤ mT.m4) (L : ℕ) (hL : L < m.m5) :
    ftot h (u5 h I m) L = shf 4 (T5 (tin h I) mT) L := by
  have hg4 : ∀ i < m.m4, tot h (g4 h I m) i = shf 3 (T4 (tin h I) mT) i :=
    fun i hi => stage4 h I m mT e4 i hi
  have e : shf 4 (T5 (tin h I) mT) = shf 1 (shf 3 (T5 (tin h I) mT)) := (shf_add 1 3 _).symm
  rw [u5, ftot_ucv', tot_lsh, e]
  refine shf_congr_lt (K := m.m4) ?_ (by omega)
  intro i hi
  have hc1 : conv m.m4 (1 + I.na) (tot h (g4 h I m)) (shf 1 (tot h I.av)) i =
      conv m.m4 (1 + I.na) (shf 3 (T4 (tin h I) mT)) (shf 1 (tot h I.av)) i :=
    conv_congr_le (fun j hj => hg4 j (by omega)) (fun j _ => rfl)
  rw [hc1, e4, conv_shd_l]
  rfl
theorem stage6 (h : ℕ) (I : GIn) (m : Len) (mT : TLen) (e4 : m.m4 = mT.m4 + 3)
    (e6 : m.m6 = mT.m6 + 5) (t64 : mT.m6 < mT.m4) (L : ℕ) (hL : L < m.m6) :
    ftot h (u6 h I m) L = shf 5 (T6 (tin h I) mT) L := by
  have hg4 : ∀ i < m.m4, tot h (g4 h I m) i = shf 3 (T4 (tin h I) mT) i :=
    fun i hi => stage4 h I m mT e4 i hi
  have e : shf 5 (T6 (tin h I) mT) = shf 1 (shf 4 (T6 (tin h I) mT)) := (shf_add 1 4 _).symm
  rw [u6, ftot_ucv', tot_g2_eq, e]
  refine shf_congr_lt (K := mT.m6 + 4) ?_ (by omega)
  intro i hi
  have hc1 : conv m.m6 m.m6 (tot h (g4 h I m)) (shf 1 (T2 (tin h I))) i =
      conv m.m6 m.m6 (shf 3 (T4 (tin h I) mT)) (shf 1 (T2 (tin h I))) i :=
    conv_congr_le (fun j hj => hg4 j (by omega)) (fun j _ => rfl)
  have hc2 : conv m.m6 m.m6 (shf 3 (T4 (tin h I) mT)) (shf 1 (T2 (tin h I))) i =
      conv (mT.m6 + 1 + 3) (mT.m6 + 3 + 1) (shf 3 (T4 (tin h I) mT)) (shf 1 (T2 (tin h I))) i :=
    conv_len _ _ (by omega) (by omega) (by omega) (by omega)
  have e' : shf 4 (T6 (tin h I) mT) = shf 3 (shf 1 (T6 (tin h I) mT)) := (shf_add 3 1 _).symm
  rw [hc1, hc2, conv_shd_l, conv_shd_r, e']
  refine shf_congr_lt (K := mT.m6 + 1) ?_ (by omega)
  intro j hj
  refine shf_congr_lt (K := mT.m6) ?_ (by omega)
  intro k hk
  exact conv_len _ _ (by omega) (by omega) (by omega) (by omega)
theorem stage7 (h : ℕ) (I : GIn) (m : Len) (mT : TLen) (e4 : m.m4 = mT.m4 + 3)
    (e5 : m.m5 = mT.m5 + 4) (e7 : m.m7 = mT.m7 + 6) (t54 : mT.m5 ≤ mT.m4) (t75 : mT.m7 < mT.m5)
    (L : ℕ) (hL : L < m.m7) :
    ftot h (u7 h I m) L = shf 6 (T7 (tin h I) mT) L := by
  have hg5 : ∀ i < m.m5, tot h (g5 h I m) i = shf 4 (T5 (tin h I) mT) i :=
    fun i hi => stage5 h I m mT e4 e5 t54 i hi
  have e : shf 6 (T7 (tin h I) mT) = shf 1 (shf 5 (T7 (tin h I) mT)) := (shf_add 1 5 _).symm
  rw [u7, ftot_ucv', tot_g2_eq, e]
  refine shf_congr_lt (K := mT.m7 + 5) ?_ (by omega)
  intro i hi
  have hc1 : conv m.m7 m.m7 (tot h (g5 h I m)) (shf 1 (T2 (tin h I))) i =
      conv m.m7 m.m7 (shf 4 (T5 (tin h I) mT)) (shf 1 (T2 (tin h I))) i :=
    conv_congr_le (fun j hj => hg5 j (by omega)) (fun j _ => rfl)
  have hc2 : conv m.m7 m.m7 (shf 4 (T5 (tin h I) mT)) (shf 1 (T2 (tin h I))) i =
      conv (mT.m7 + 1 + 4) (mT.m7 + 4 + 1) (shf 4 (T5 (tin h I) mT)) (shf 1 (T2 (tin h I))) i :=
    conv_len _ _ (by omega) (by omega) (by omega) (by omega)
  have e' : shf 5 (T7 (tin h I) mT) = shf 4 (shf 1 (T7 (tin h I) mT)) := (shf_add 4 1 _).symm
  rw [hc1, hc2, conv_shd_l, conv_shd_r, e']
  refine shf_congr_lt (K := mT.m7 + 1) ?_ (by omega)
  intro j hj
  refine shf_congr_lt (K := mT.m7) ?_ (by omega)
  intro k hk
  exact conv_len _ _ (by omega) (by omega) (by omega) (by omega)
theorem pair_shf {B mT mG d : ℕ} {T TG : ℕ → ℕ} (hp : Pair B mT T) (hm : mG ≤ mT + d)
    (he : ∀ L < mG, TG L = shf d T L) :
    ∀ L < mG, TG L + (if 1 ≤ L then TG (L - 1) else 0) < 2^B := by
  intro L hL
  have h30 : 0 < 2^B := Nat.two_pow_pos B
  rw [he L hL]
  by_cases h1 : 1 ≤ L
  · rw [ite_eq_left h1, he (L - 1) (by omega)]
    unfold shf
    by_cases h2 : d + 1 ≤ L
    · have p := hp (L - d) (by omega)
      have h3 : 1 ≤ L - d := by omega
      rw [ite_eq_left h3, show L - d - 1 = L - 1 - d by omega] at p
      rw [ite_eq_left (show d ≤ L by omega), ite_eq_left (show d ≤ L - 1 by omega)]
      exact p
    · by_cases h3 : d ≤ L
      · have hLd : L - d = 0 := by omega
        have p := hp 0 (by omega)
        rw [ite_eq_right (show ¬ (1 ≤ 0) by omega)] at p
        rw [ite_eq_left h3, ite_eq_right (show ¬ (d ≤ L - 1) by omega), hLd]
        omega
      · rw [ite_eq_right h3, ite_eq_right (show ¬ (d ≤ L - 1) by omega)]
        omega
  · rw [ite_eq_right h1]
    unfold shf
    by_cases h3 : d ≤ L
    · have hLd : L - d = 0 := by omega
      have p := hp 0 (by omega)
      rw [ite_eq_right (show ¬ (1 ≤ 0) by omega)] at p
      rw [ite_eq_left h3, hLd]
      omega
    · rw [ite_eq_right h3]
      omega
structure LinkLen (m : Len) (mT : TLen) : Prop where
  e2 : m.m2 = mT.m2 + 1
  e3 : m.m3 = mT.m3 + 2
  e4 : m.m4 = mT.m4 + 3
  e5 : m.m5 = mT.m5 + 4
  e6 : m.m6 = mT.m6 + 5
  e7 : m.m7 = mT.m7 + 6
  t54 : mT.m5 ≤ mT.m4
  t64 : mT.m6 < mT.m4
  t75 : mT.m7 < mT.m5
  o4 : m.m4 ≤ m.m2
  o6 : m.m6 ≤ m.m4
  o7 : m.m7 ≤ m.m6
  o75 : m.m7 ≤ m.m5
theorem GOK_of_TOK (h TW B : ℕ) (I : GIn) (m : Len) (mT : TLen) (hl : LinkLen m mT)
    (tok : TOK TW B (tin h I) mT) : GOK h B I m := by
  obtain ⟨_, _, _, _, _, _, p2, p3, p4, p5, p6, p7⟩ := chainT_sound TW B (tin h I) mT tok
  have e2 := hl.e2
  have e3 := hl.e3
  have e4 := hl.e4
  have e5 := hl.e5
  have e6 := hl.e6
  have e7 := hl.e7
  refine ⟨hl.o4, hl.o6, hl.o7, hl.o75, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pair_shf (mT := mT.m2) (mG := m.m2) (d := 1)
      (TG := fun L => ftot h (u2a h I) L + ftot h (u2b h I) L) p2 (by omega)
      (fun L _ => stage2 h I L)
  · exact pair_shf (mT := mT.m3) (mG := m.m3) (d := 2) (TG := ftot h (u3 h I m)) p3 (by omega)
      (fun L _ => stage3 h I m mT e2 L)
  · exact pair_shf (mT := mT.m4) (mG := m.m4) (d := 3) (TG := ftot h (u4 h I m)) p4 (by omega)
      (fun L hL => stage4 h I m mT e4 L hL)
  · exact pair_shf (mT := mT.m5) (mG := m.m5) (d := 4) (TG := ftot h (u5 h I m)) p5 (by omega)
      (fun L hL => stage5 h I m mT e4 e5 hl.t54 L hL)
  · exact pair_shf (mT := mT.m6) (mG := m.m6) (d := 5) (TG := ftot h (u6 h I m)) p6 (by omega)
      (fun L hL => stage6 h I m mT e4 e6 hl.t64 L hL)
  · exact pair_shf (mT := mT.m7) (mG := m.m7) (d := 6) (TG := ftot h (u7 h I m)) p7 (by omega)
      (fun L hL => stage7 h I m mT e4 e5 e7 hl.t54 hl.t75 L hL)
end CutSound.ChainLink
end
section
noncomputable section
namespace CutSound.S1I
open Finset CutSound.AtomTuples CutSound.Refined CutSound.Word CutSound.Layout CutSound.LayoutNat
open CutSound.ChainG CutSound.ChainT CutSound.ChainLink
def Pab (q R B r i s : ℕ) : ℕ :=
  (univ.filter (fun m : Atom B => fineBin R (value m) = 3 * i + r ∧ GroupCyclic.cls q (value m) = s)).card
def Mab (q R M B i s : ℕ) : ℕ :=
  (univ.filter (fun m : Atom B => mixIdx R M (value m) = i ∧ GroupCyclic.cls q (value m) = s)).card
def arrays (q R M B a0 n : ℕ) : GIn where
  n0 := n
  nw := n + 1
  nr := n
  na := n
  nm := n + 1
  p0 := fun l s => Pab q R B 0 (a0 + l) s
  wv := fun l s => Pab q R B 0 (a0 + l) s + 2 * Pab q R B 1 (a0 + l) s +
    2 * (if 1 ≤ l then Pab q R B 2 (a0 + l - 1) s else 0)
  r1 := fun l s => Pab q R B 1 (a0 + l) s + Pab q R B 2 (a0 + l) s
  av := fun l s => Pab q R B 0 (a0 + l) s + Pab q R B 1 (a0 + l) s + Pab q R B 2 (a0 + l) s
  am := fun l s => Mab q R M B (a0 + l) s
def Cover (R B a0 n : ℕ) : Prop := ∀ m : Atom B, a0 ≤ coarse R (value m) ∧ coarse R (value m) < a0 + n
structure GWords (h w : ℕ) (I : GIn) (P0 Wc R1 R1cT AcT Amc : ℕ) : Prop where
  gP0 : P0 = enc (2^w) h I.n0 I.p0
  gWc : Wc = enc (2^w) h I.nw I.wv * cm h w
  gR1 : R1 = enc (2^w) h I.nr I.r1
  gR1cT : R1cT = enc (2^w) h (1 + I.nr) (lsh I.r1) * cm h w
  gAcT : AcT = enc (2^w) h (1 + I.na) (lsh I.av) * cm h w
  gAmc : Amc = enc (2^w) h I.nm I.am * cm h w
structure TIns (h TW : ℕ) (I : GIn) (T0 Tw Tr Ta Tm : ℕ) : Prop where
  t0 : T0 = packed TW I.n0 (tot h I.p0)
  tw : Tw = packed TW I.nw (tot h I.wv)
  tr : Tr = packed TW I.nr (tot h I.r1)
  ta : Ta = packed TW I.na (tot h I.av)
  tm : Tm = packed TW I.nm (tot h I.am)
def chiL (h : ℕ) (chi : ℕ → ℤ) (a : ℕ → ℕ → ℕ) (l : ℕ) : ℤ := ∑ s ∈ range h, chi s * (a l s : ℤ)
structure UWords (h : ℕ) (E : ℕ → (ℕ → ℤ) → ℕ) (chi : ℕ → ℤ) (I : GIn) (U0 Uw Ur Ua Um : ℕ) : Prop where
  u0 : U0 = E I.n0 (chiL h chi I.p0)
  uw : Uw = E I.nw (chiL h chi I.wv)
  ur : Ur = E I.nr (chiL h chi I.r1)
  ua : Ua = E I.na (chiL h chi I.av)
  um : Um = E I.nm (chiL h chi I.am)
theorem chiL_one (h : ℕ) (a : ℕ → ℕ → ℕ) (l : ℕ) : chiL h (fun _ => 1) a l = (tot h a l : ℤ) := by
  simp only [chiL, tot, one_mul, Nat.cast_sum]
def tBool (TW b : ℕ) (mT : TLen) (T0 Tw Tr Ta Tm : ℕ) : Bool :=
  chainT TW b mT.m2 mT.m3 mT.m4 mT.m5 mT.m6 mT.m7 T0 Tw Tr Ta Tm (fun _ cs => cs.all (fun c => c == 0))
structure TLit (TW b : ℕ) (mT : TLen) : Prop where
  hB : 1 ≤ b
  hTW : b + 1 ≤ TW
  o3 : mT.m3 ≤ mT.m2
  o4 : mT.m4 ≤ mT.m2
  o5 : mT.m5 ≤ mT.m2
  o6 : mT.m6 ≤ mT.m4
  o7 : mT.m7 ≤ mT.m6
  o75 : mT.m7 ≤ mT.m5
  hN : 2 * (mT.m2 * ((2^b - 1) * (2^b - 1))) < 2^(TW - 1)
theorem TOK_of_check (TW b : ℕ) (J : TIn) (mT : TLen) (lit : TLit TW b mT)
    (b0 : ∀ i < J.n0, J.f0 i < 2^(TW - 1)) (bw : ∀ i < J.nw, J.fw i < 2^(TW - 1))
    (br : ∀ i < J.nr, J.fr i < 2^(TW - 1)) (ba : ∀ i < J.na, J.fa i < 2^(TW - 1))
    (bm : ∀ i < J.nm, J.fm i < 2^(TW - 1))
    (hc : tBool TW b mT (packed TW J.n0 J.f0) (packed TW J.nw J.fw) (packed TW J.nr J.fr)
      (packed TW J.na J.fa) (packed TW J.nm J.fm) = true) :
    TOK TW b J mT := by
  unfold tBool at hc
  rw [chainT_eval] at hc
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨c0, cw, cr, ca, cm', c2, c3, c4, c5, c6, c7⟩ := hc
  exact ⟨lit.hB, lit.hTW, lit.o3, lit.o4, lit.o5, lit.o6, lit.o7, lit.o75, lit.hN, b0, bw, br, ba, bm,
    c0, cw, cr, ca, cm', c2, c3, c4, c5, c6, c7⟩
theorem tok_of_S1 (h TW b : ℕ) (I : GIn) (mT : TLen) (T0 Tw Tr Ta Tm : ℕ) (hT : TIns h TW I T0 Tw Tr Ta Tm)
    (lit : TLit TW b mT)
    (b0 : ∀ i < I.n0, tot h I.p0 i < 2^(TW - 1)) (bw : ∀ i < I.nw, tot h I.wv i < 2^(TW - 1))
    (br : ∀ i < I.nr, tot h I.r1 i < 2^(TW - 1)) (ba : ∀ i < I.na, tot h I.av i < 2^(TW - 1))
    (bm : ∀ i < I.nm, tot h I.am i < 2^(TW - 1))
    (hc : tBool TW b mT T0 Tw Tr Ta Tm = true) : TOK TW b (tin h I) mT := by
  rw [hT.t0, hT.tw, hT.tr, hT.ta, hT.tm] at hc
  exact TOK_of_check TW b (tin h I) mT lit b0 bw br ba bm hc
theorem chainG_of_S1 {α : Type} (h TW b : ℕ) (hh : 0 < h) (I : GIn) (m : Len) (mT : TLen)
    (cu : CU) (k : List ℕ → α) (P0 Wc R1 R1cT AcT Amc : ℕ) (hG : GWords h b I P0 Wc R1 R1cT AcT Amc)
    (hl : LinkLen m mT) (tok : TOK TW b (tin h I) mT)
    (hm2 : cu.mh2 = mhW h b m.m2) (hm3 : cu.mh3 = mhW h b m.m3) (hm4 : cu.mh4 = mhW h b m.m4)
    (hm5 : cu.mh5 = mhW h b m.m5) (hm6 : cu.mh6 = mhW h b m.m6) (hm7 : cu.mh7 = mhW h b m.m7) :
    chainG h cu b P0 Wc R1 R1cT AcT Amc k =
    k [enc (2^b) h m.m2 (g2 h I), enc (2^b) h m.m3 (g3 h I m), enc (2^b) h m.m4 (g4 h I m),
       enc (2^b) h m.m5 (g5 h I m), enc (2^b) h m.m6 (g6 h I m), enc (2^b) h m.m7 (g7 h I m)] := by
  rw [hG.gP0, hG.gWc, hG.gR1, hG.gR1cT, hG.gAcT, hG.gAmc]
  have hb : 0 < b := tok.hB
  exact chainG_spec h b hb hh cu I m k hm2 hm3 hm4 hm5 hm6 hm7 (GOK_of_TOK h TW b I m mT hl tok)
theorem card_atoms_le (B : ℕ) (p : Atom B → Prop) [DecidablePred p] : (univ.filter p).card ≤ B + 1 :=
  calc (univ.filter p).card ≤ (univ : Finset (Atom B)).card := Finset.card_filter_le _ _
    _ = Fintype.card (Atom B) := Finset.card_univ
    _ ≤ Fintype.card (Fin (B + 1)) := Fintype.card_subtype_le _
    _ = B + 1 := Fintype.card_fin _
theorem Pab_le (q R B r i s : ℕ) : Pab q R B r i s ≤ B + 1 := card_atoms_le B _
theorem Mab_le (q R M B i s : ℕ) : Mab q R M B i s ≤ B + 1 := card_atoms_le B _
theorem tot_le {h K : ℕ} {a : ℕ → ℕ → ℕ} (ha : ∀ l s, a l s ≤ K) (l : ℕ) : tot h a l ≤ h * K := by
  unfold tot
  calc ∑ s ∈ range h, a l s ≤ ∑ _s ∈ range h, K := Finset.sum_le_sum (fun s _ => ha l s)
    _ = h * K := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
theorem arrays_le (q R M B a0 n : ℕ) :
    (∀ l s, (arrays q R M B a0 n).p0 l s ≤ 5 * (B + 1)) ∧ (∀ l s, (arrays q R M B a0 n).wv l s ≤ 5 * (B + 1)) ∧
    (∀ l s, (arrays q R M B a0 n).r1 l s ≤ 5 * (B + 1)) ∧ (∀ l s, (arrays q R M B a0 n).av l s ≤ 5 * (B + 1)) ∧
    (∀ l s, (arrays q R M B a0 n).am l s ≤ 5 * (B + 1)) := by
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · have := Pab_le q R B 0 (a0 + l) s
    show Pab q R B 0 (a0 + l) s ≤ 5 * (B + 1)
    omega
  · have h0 := Pab_le q R B 0 (a0 + l) s
    have h1 := Pab_le q R B 1 (a0 + l) s
    have h2 : (if 1 ≤ l then Pab q R B 2 (a0 + l - 1) s else 0) ≤ B + 1 := by
      by_cases hl : 1 ≤ l
      · rw [ite_eq_left hl]; exact Pab_le q R B 2 (a0 + l - 1) s
      · rw [ite_eq_right hl]; exact Nat.zero_le _
    show Pab q R B 0 (a0 + l) s + 2 * Pab q R B 1 (a0 + l) s +
      2 * (if 1 ≤ l then Pab q R B 2 (a0 + l - 1) s else 0) ≤ 5 * (B + 1)
    omega
  · have h1 := Pab_le q R B 1 (a0 + l) s
    have h2 := Pab_le q R B 2 (a0 + l) s
    show Pab q R B 1 (a0 + l) s + Pab q R B 2 (a0 + l) s ≤ 5 * (B + 1)
    omega
  · have h0 := Pab_le q R B 0 (a0 + l) s
    have h1 := Pab_le q R B 1 (a0 + l) s
    have h2 := Pab_le q R B 2 (a0 + l) s
    show Pab q R B 0 (a0 + l) s + Pab q R B 1 (a0 + l) s + Pab q R B 2 (a0 + l) s ≤ 5 * (B + 1)
    omega
  · have := Mab_le q R M B (a0 + l) s
    show Mab q R M B (a0 + l) s ≤ 5 * (B + 1)
    omega
theorem tin_lt (q R M B a0 n h TW : ℕ) (hlt : h * (5 * (B + 1)) < 2^(TW - 1)) :
    (∀ i, tot h (arrays q R M B a0 n).p0 i < 2^(TW - 1)) ∧
    (∀ i, tot h (arrays q R M B a0 n).wv i < 2^(TW - 1)) ∧
    (∀ i, tot h (arrays q R M B a0 n).r1 i < 2^(TW - 1)) ∧
    (∀ i, tot h (arrays q R M B a0 n).av i < 2^(TW - 1)) ∧
    (∀ i, tot h (arrays q R M B a0 n).am i < 2^(TW - 1)) := by
  obtain ⟨a0', a1', a2', a3', a4'⟩ := arrays_le q R M B a0 n
  exact ⟨fun i => lt_of_le_of_lt (tot_le a0' i) hlt, fun i => lt_of_le_of_lt (tot_le a1' i) hlt,
    fun i => lt_of_le_of_lt (tot_le a2' i) hlt, fun i => lt_of_le_of_lt (tot_le a3' i) hlt,
    fun i => lt_of_le_of_lt (tot_le a4' i) hlt⟩
theorem tok_arrays (q R M B a0 n h TW b : ℕ) (mT : TLen) (T0 Tw Tr Ta Tm : ℕ)
    (hT : TIns h TW (arrays q R M B a0 n) T0 Tw Tr Ta Tm) (lit : TLit TW b mT)
    (hlt : h * (5 * (B + 1)) < 2^(TW - 1)) (hc : tBool TW b mT T0 Tw Tr Ta Tm = true) :
    TOK TW b (tin h (arrays q R M B a0 n)) mT := by
  obtain ⟨b0, bw, br, ba, bm⟩ := tin_lt q R M B a0 n h TW hlt
  exact tok_of_S1 h TW b _ mT T0 Tw Tr Ta Tm hT lit (fun i _ => b0 i) (fun i _ => bw i) (fun i _ => br i)
    (fun i _ => ba i) (fun i _ => bm i) hc
end CutSound.S1I
end
end
section
namespace CutSound.ChainU
open Finset CutSound.Signed
def x0 (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def x3 (f : ℕ → ℤ) : ℤ := f 0 - f 1 + f 2 - f 3 + f 4 - f 5
def e1r (f : ℕ → ℤ) : ℤ := f 0 + f 1 - f 3 - f 4
def e1i (f : ℕ → ℤ) : ℤ := f 1 + f 2 - f 4 - f 5
def e2r (f : ℕ → ℤ) : ℤ := f 0 - f 2 + f 3 - f 5
def e2i (f : ℕ → ℤ) : ℤ := f 1 - f 2 + f 4 - f 5
def emr (a b c d : ℤ) : ℤ := a * c - b * d
def emi (a b c d : ℤ) : ℤ := a * d + b * c - b * d
theorem kara_eis {R : Type*} [CommRing R] (a b c d : R) :
    (a + b) * (c + d) - a * c - 2 * (b * d) = a * d + b * c - b * d := by ring
def cy (f g : ℕ → ℤ) (s : ℕ) : ℤ := ∑ d ∈ range 6, f d * g (Nat.mod (s + 6 - d) 6)
theorem cy_subClass (f g : ℕ → ℤ) (s : ℕ) :
    cy f g s = ∑ d ∈ range (GroupCyclic.size 9), f d * g (GroupCyclic.subClass 9 s d) := rfl
theorem cy0 (f g : ℕ → ℤ) : cy f g 0 = f 0 * g 0 + f 1 * g 5 + f 2 * g 4 + f 3 * g 3 + f 4 * g 2 + f 5 * g 1 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem cy1 (f g : ℕ → ℤ) : cy f g 1 = f 0 * g 1 + f 1 * g 0 + f 2 * g 5 + f 3 * g 4 + f 4 * g 3 + f 5 * g 2 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem cy2 (f g : ℕ → ℤ) : cy f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 + f 3 * g 5 + f 4 * g 4 + f 5 * g 3 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem cy3 (f g : ℕ → ℤ) : cy f g 3 = f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 + f 4 * g 5 + f 5 * g 4 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem cy4 (f g : ℕ → ℤ) : cy f g 4 = f 0 * g 4 + f 1 * g 3 + f 2 * g 2 + f 3 * g 1 + f 4 * g 0 + f 5 * g 5 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem cy5 (f g : ℕ → ℤ) : cy f g 5 = f 0 * g 5 + f 1 * g 4 + f 2 * g 3 + f 3 * g 2 + f 4 * g 1 + f 5 * g 0 := by
  simp only [cy, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
theorem x0_cy (f g : ℕ → ℤ) : x0 (cy f g) = x0 f * x0 g := by
  simp only [x0, cy0, cy1, cy2, cy3, cy4, cy5]
  ring
theorem x3_cy (f g : ℕ → ℤ) : x3 (cy f g) = x3 f * x3 g := by
  simp only [x3, cy0, cy1, cy2, cy3, cy4, cy5]
  ring
theorem e1_cy (f g : ℕ → ℤ) :
    e1r (cy f g) = emr (e1r f) (e1i f) (e1r g) (e1i g) ∧ e1i (cy f g) = emi (e1r f) (e1i f) (e1r g) (e1i g) := by
  constructor
  · simp only [e1r, e1i, emr, cy0, cy1, cy2, cy3, cy4, cy5]
    ring
  · simp only [e1r, e1i, emi, cy0, cy1, cy2, cy3, cy4, cy5]
    ring
theorem e2_cy (f g : ℕ → ℤ) :
    e2r (cy f g) = emr (e2r f) (e2i f) (e2r g) (e2i g) ∧ e2i (cy f g) = emi (e2r f) (e2i f) (e2r g) (e2i g) := by
  constructor
  · simp only [e2r, e2i, emr, cy0, cy1, cy2, cy3, cy4, cy5]
    ring
  · simp only [e2r, e2i, emi, cy0, cy1, cy2, cy3, cy4, cy5]
    ring
theorem x0_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    x0 (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, x0 (H p) := by
  simp only [x0, Finset.sum_add_distrib]
theorem x3_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    x3 (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, x3 (H p) := by
  simp only [x3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem e1r_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    e1r (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, e1r (H p) := by
  simp only [e1r, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem e1i_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    e1i (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, e1i (H p) := by
  simp only [e1i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem e2r_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    e2r (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, e2r (H p) := by
  simp only [e2r, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem e2i_lin {ι : Type*} (S : Finset ι) (H : ι → ℕ → ℤ) :
    e2i (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, e2i (H p) := by
  simp only [e2i, Finset.sum_add_distrib, Finset.sum_sub_distrib]
def trn (n : ℕ) (F : ℕ → ℕ → ℤ) (l : ℕ) : ℕ → ℤ := if l < n then F l else fun _ => 0
theorem lin_trn {T : (ℕ → ℤ) → ℤ} (hT : T (fun _ => 0) = 0) (n : ℕ) (F : ℕ → ℕ → ℤ) (l : ℕ) :
    T (trn n F l) = if l < n then T (F l) else 0 := by
  unfold trn
  by_cases h : l < n
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, hT]
theorem x0_zero : x0 (fun _ => 0) = 0 := by norm_num [x0]
theorem x3_zero : x3 (fun _ => 0) = 0 := by norm_num [x3]
theorem e1r_zero : e1r (fun _ => 0) = 0 := by norm_num [e1r]
theorem e1i_zero : e1i (fun _ => 0) = 0 := by norm_num [e1i]
theorem e2r_zero : e2r (fun _ => 0) = 0 := by norm_num [e2r]
theorem e2i_zero : e2i (fun _ => 0) = 0 := by norm_num [e2i]
def lcv (n m : ℕ) (F G : ℕ → ℕ → ℤ) (k : ℕ) : ℕ → ℤ :=
  fun s => ∑ p ∈ antidiagonal k, cy (trn n F p.1) (trn m G p.2) s
theorem x0_gconv (n m k : ℕ) (F G : ℕ → ℕ → ℤ) :
    x0 (lcv n m F G k) = gconv n m (fun l => x0 (F l)) (fun l => x0 (G l)) k := by
  unfold lcv gconv
  rw [x0_lin]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [x0_cy, lin_trn x0_zero, lin_trn x0_zero]
theorem x3_gconv (n m k : ℕ) (F G : ℕ → ℕ → ℤ) :
    x3 (lcv n m F G k) = gconv n m (fun l => x3 (F l)) (fun l => x3 (G l)) k := by
  unfold lcv gconv
  rw [x3_lin]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [x3_cy, lin_trn x3_zero, lin_trn x3_zero]
theorem e1_gconv (n m k : ℕ) (F G : ℕ → ℕ → ℤ) :
    e1r (lcv n m F G k) = gconv n m (fun l => e1r (F l)) (fun l => e1r (G l)) k -
      gconv n m (fun l => e1i (F l)) (fun l => e1i (G l)) k ∧
    e1i (lcv n m F G k) = gconv n m (fun l => e1r (F l)) (fun l => e1i (G l)) k +
      gconv n m (fun l => e1i (F l)) (fun l => e1r (G l)) k -
      gconv n m (fun l => e1i (F l)) (fun l => e1i (G l)) k := by
  unfold lcv gconv
  constructor
  · rw [e1r_lin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(e1_cy _ _).1, lin_trn e1r_zero, lin_trn e1i_zero, lin_trn e1r_zero, lin_trn e1i_zero]
    rfl
  · rw [e1i_lin, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(e1_cy _ _).2, lin_trn e1r_zero, lin_trn e1i_zero, lin_trn e1r_zero, lin_trn e1i_zero]
    rfl
theorem e2_gconv (n m k : ℕ) (F G : ℕ → ℕ → ℤ) :
    e2r (lcv n m F G k) = gconv n m (fun l => e2r (F l)) (fun l => e2r (G l)) k -
      gconv n m (fun l => e2i (F l)) (fun l => e2i (G l)) k ∧
    e2i (lcv n m F G k) = gconv n m (fun l => e2r (F l)) (fun l => e2i (G l)) k +
      gconv n m (fun l => e2i (F l)) (fun l => e2r (G l)) k -
      gconv n m (fun l => e2i (F l)) (fun l => e2i (G l)) k := by
  unfold lcv gconv
  constructor
  · rw [e2r_lin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(e2_cy _ _).1, lin_trn e2r_zero, lin_trn e2i_zero, lin_trn e2r_zero, lin_trn e2i_zero]
    rfl
  · rw [e2i_lin, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [(e2_cy _ _).2, lin_trn e2r_zero, lin_trn e2i_zero, lin_trn e2r_zero, lin_trn e2i_zero]
    rfl
def inv6 (X0 X3 A1 B1 A2 B2 : ℤ) : ℕ → ℤ
  | 0 => X0 + X3 + (2 * A1 - B1) + (2 * A2 - B2)
  | 1 => X0 - X3 + (A1 + B1) + (2 * B2 - A2)
  | 2 => X0 + X3 + (2 * B1 - A1) + (-A2 - B2)
  | 3 => X0 - X3 + (B1 - 2 * A1) + (2 * A2 - B2)
  | 4 => X0 + X3 + (-A1 - B1) + (2 * B2 - A2)
  | 5 => X0 - X3 + (A1 - 2 * B1) + (-A2 - B2)
  | _ => 0
theorem inv6_spec (f : ℕ → ℤ) {s : ℕ} (hs : s < 6) :
    inv6 (x0 f) (x3 f) (e1r f) (e1i f) (e2r f) (e2i f) s = 6 * f s := by
  interval_cases s <;> simp only [inv6, x0, x3, e1r, e1i, e2r, e2i] <;> ring
theorem inv6_div (f : ℕ → ℤ) {s : ℕ} (hs : s < 6) :
    inv6 (x0 f) (x3 f) (e1r f) (e1i f) (e2r f) (e2i f) s / 6 = f s := by
  rw [inv6_spec f hs]
  exact Int.mul_ediv_cancel_left (f s) (by norm_num)
def t3 : ℕ → ℤ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1 | 4 => 1 | 5 => -1 | _ => 0
def t1r : ℕ → ℤ | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0 | _ => 0
def t1i : ℕ → ℤ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1 | _ => 0
def t2r : ℕ → ℤ | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 1 | 4 => 0 | 5 => -1 | _ => 0
def t2i : ℕ → ℤ | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 1 | 5 => -1 | _ => 0
def slots (a : ℕ → ℕ → ℕ) (l s : ℕ) : ℤ := (a l s : ℤ)
theorem chiL_x0 (a : ℕ → ℕ → ℕ) (l : ℕ) : S1I.chiL 6 (fun _ => 1) a l = x0 (slots a l) := by
  simp only [S1I.chiL, slots, x0, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_mul]
theorem chiL_x3 (a : ℕ → ℕ → ℕ) (l : ℕ) : S1I.chiL 6 t3 a l = x3 (slots a l) := by
  simp only [S1I.chiL, slots, x3, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t3]
  ring
theorem chiL_e1 (a : ℕ → ℕ → ℕ) (l : ℕ) :
    S1I.chiL 6 t1r a l = e1r (slots a l) ∧ S1I.chiL 6 t1i a l = e1i (slots a l) := by
  constructor
  · simp only [S1I.chiL, slots, e1r, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t1r]
    ring
  · simp only [S1I.chiL, slots, e1i, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t1i]
    ring
theorem chiL_e2 (a : ℕ → ℕ → ℕ) (l : ℕ) :
    S1I.chiL 6 t2r a l = e2r (slots a l) ∧ S1I.chiL 6 t2i a l = e2i (slots a l) := by
  constructor
  · simp only [S1I.chiL, slots, e2r, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t2r]
    ring
  · simp only [S1I.chiL, slots, e2i, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t2i]
    ring
end CutSound.ChainU
end
section
namespace CutSound.ChainUW
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainU Pilot.ChainU
theorem natStrict_eq {α : Type} (x : ℕ) (next : ℕ → α) : Pilot.natStrict x next = next x := by
  show strict x next = next x
  exact strict_eq x next
def pw (w m : ℕ) : ℕ := 1 <<< (m * w)
def zl (w m : ℕ) : ℕ := (1 <<< (m * w)) - 1
def emRe (p l xr xi yr yi : ℕ) : ℕ := (((xr * yr) &&& l) + p - ((xi * yi) &&& l)) &&& l
def emIm (p l xr xi yr yi : ℕ) : ℕ :=
  ((((xr + xi) * (yr + yi)) &&& l) + 3 * p - ((xr * yr) &&& l) - 2 * ((xi * yi) &&& l)) &&& l
theorem emul_eval {α : Type} (p l xr xi yr yi : ℕ) (k : ℕ → ℕ → α) :
    emul p l xr xi yr yi k = k (emRe p l xr xi yr yi) (emIm p l xr xi yr yi) := by
  simp only [emul, natStrict_eq, emRe, emIm]
theorem esq_eval {α : Type} (p l xr xi : ℕ) (k : ℕ → ℕ → α) :
    esq p l xr xi k = k (emRe p l xr xi xr xi) (emIm p l xr xi xr xi) := by
  simp only [esq, natStrict_eq, emRe, emIm]
structure ZW where
  t2 : ℕ
  t3 : ℕ
  t24 : ℕ
  t4 : ℕ
  t5 : ℕ
  t6 : ℕ
  t7 : ℕ
def zwords (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) : ZW :=
  let t2 := (P0 * W + R1 * (R1 <<< w)) &&& zl w m2
  let t24 := t2 &&& zl w m4
  let t4 := (t24 * t24) &&& zl w m4
  let t5 := (t4 * (A <<< w)) &&& zl w m5
  ⟨t2, ((t2 &&& zl w m3) * Am) &&& zl w m3, t24, t4, t5,
   ((t4 &&& zl w m6) * (t24 &&& zl w m6)) &&& zl w m6, ((t5 &&& zl w m7) * (t24 &&& zl w m7)) &&& zl w m7⟩
theorem chainZ_eval {α : Type} (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (k : List ℕ → α) :
    chainZ w m2 m3 m4 m5 m6 m7 P0 W R1 A Am k =
      k [(zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t2, (zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t3,
         (zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t4, (zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t5,
         (zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t6, (zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am).t7] := by
  simp only [chainZ, natStrict_eq]
  try rfl
structure EW where
  c2r : ℕ
  c2i : ℕ
  c3r : ℕ
  c3i : ℕ
  d4r : ℕ
  d4i : ℕ
  c4r : ℕ
  c4i : ℕ
  c5r : ℕ
  c5i : ℕ
  c6r : ℕ
  c6i : ℕ
  c7r : ℕ
  c7i : ℕ
def ewords (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) : EW :=
  let c2r := (emRe (pw w m2) (zl w m2) P0r P0i Wr Wi +
    (emRe (pw w m2) (zl w m2) R1r R1i R1r R1i <<< w)) &&& zl w m2
  let c2i := (emIm (pw w m2) (zl w m2) P0r P0i Wr Wi +
    (emIm (pw w m2) (zl w m2) R1r R1i R1r R1i <<< w)) &&& zl w m2
  let d4r := c2r &&& zl w m4
  let d4i := c2i &&& zl w m4
  let c4r := emRe (pw w m4) (zl w m4) d4r d4i d4r d4i
  let c4i := emIm (pw w m4) (zl w m4) d4r d4i d4r d4i
  let c5r := emRe (pw w m5) (zl w m5) c4r c4i (Ar <<< w) (Ai <<< w)
  let c5i := emIm (pw w m5) (zl w m5) c4r c4i (Ar <<< w) (Ai <<< w)
  ⟨c2r, c2i,
   emRe (pw w m3) (zl w m3) (c2r &&& zl w m3) (c2i &&& zl w m3) Amr Ami,
   emIm (pw w m3) (zl w m3) (c2r &&& zl w m3) (c2i &&& zl w m3) Amr Ami,
   d4r, d4i, c4r, c4i, c5r, c5i,
   emRe (pw w m6) (zl w m6) (c4r &&& zl w m6) (c4i &&& zl w m6) (d4r &&& zl w m6) (d4i &&& zl w m6),
   emIm (pw w m6) (zl w m6) (c4r &&& zl w m6) (c4i &&& zl w m6) (d4r &&& zl w m6) (d4i &&& zl w m6),
   emRe (pw w m7) (zl w m7) (c5r &&& zl w m7) (c5i &&& zl w m7) (d4r &&& zl w m7) (d4i &&& zl w m7),
   emIm (pw w m7) (zl w m7) (c5r &&& zl w m7) (c5i &&& zl w m7) (d4r &&& zl w m7) (d4i &&& zl w m7)⟩
theorem chainE_eval {α : Type} (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ)
    (k : List ℕ → α) :
    chainE w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami k =
      k [(ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c2r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c2i,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c3r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c3i,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c4r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c4i,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c5r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c5i,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c6r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c6i,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c7r,
         (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c7i] := by
  simp only [chainE, natStrict_eq, emul_eval, esq_eval]
  try rfl
def cv (a b : ℕ → ℤ) (L : ℕ) : ℤ := ∑ p ∈ antidiagonal L, a p.1 * b p.2
def lsZ (a : ℕ → ℤ) (L : ℕ) : ℤ := if 1 ≤ L then a (L - 1) else 0
def Rep (w K V : ℕ) (v : ℕ → ℤ) : Prop := (V : ℤ) ≡ gword ((2:ℤ)^w) K v [ZMOD (2:ℤ)^(w*K)]
theorem gconv_cv {K L : ℕ} (hL : L < K) (a b : ℕ → ℤ) : gconv K K a b L = cv a b L := by
  unfold gconv cv
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v.1 + v.2 = L := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  rw [ite_eq_left (show v.1 < K by omega), ite_eq_left (show v.2 < K by omega)]
theorem cv_add4 (a b c d : ℕ → ℤ) (L : ℕ) :
    cv (fun i => a i + b i) (fun i => c i + d i) L = cv a c L + cv a d L + cv b c L + cv b d L := by
  unfold cv
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring
theorem gword_sub3 (B : ℤ) (n : ℕ) (a b c : ℕ → ℤ) :
    gword B n (fun i => c i - a i - 2 * b i) = gword B n c - gword B n a - 2 * gword B n b := by
  unfold gword
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem gword_sub (B : ℤ) (n : ℕ) (a b : ℕ → ℤ) :
    gword B n (fun i => a i - b i) = gword B n a - gword B n b := by
  unfold gword
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem gword_trunc (w : ℕ) {K N : ℕ} (h : K ≤ N) (f : ℕ → ℤ) :
    gword ((2:ℤ)^w) N f ≡ gword ((2:ℤ)^w) K f [ZMOD (2:ℤ)^(w*K)] := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gword_split]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(gword ((2:ℤ)^w) e (fun j => f (K + j))), ?_⟩
  rw [← pow_mul]
  ring
theorem rep_congr {w K V : ℕ} {v v' : ℕ → ℤ} (hr : Rep w K V v) (h : ∀ L < K, v L = v' L) : Rep w K V v' := by
  unfold Rep at *
  rw [← gword_congr _ K h]
  exact hr
theorem rep_mono {w K K' V : ℕ} {v : ℕ → ℤ} (h : K' ≤ K) (hr : Rep w K V v) : Rep w K' V v := by
  unfold Rep at *
  have hd : (2:ℤ)^(w*K') ∣ (2:ℤ)^(w*K) := pow_dvd_pow 2 (Nat.mul_le_mul (le_refl w) h)
  exact (Int.ModEq.of_dvd hd hr).trans (gword_trunc w h v)
theorem and_zl (V w K : ℕ) : V &&& zl w K = Nat.mod V (2^(w*K)) := by
  rw [Nat.mul_comm w K]
  exact and_lowMask V (K * w)
theorem zl_lt (V w K : ℕ) : V &&& zl w K < 2^(w*K) := by
  rw [and_zl]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem pw_eq (w K : ℕ) : pw w K = 2^(w*K) := by
  unfold pw
  rw [Nat.one_shiftLeft, Nat.mul_comm]
theorem rep_mask {w K K' V : ℕ} {v : ℕ → ℤ} (h : K' ≤ K) (hr : Rep w K V v) : Rep w K' (V &&& zl w K') v := by
  have hm : ((2^(w*K') : ℕ) : ℤ) = (2:ℤ)^(w*K') := by push_cast; ring
  have h1 : ((Nat.mod V (2^(w*K')) : ℕ) : ℤ) = Int.emod (V : ℤ) (((2^(w*K') : ℕ)) : ℤ) :=
    Int.natCast_mod V (2^(w*K'))
  unfold Rep
  rw [and_zl, h1, hm]
  exact (Int.mod_modEq _ _).trans (rep_mono h hr)
theorem rep_mul {w K X Y : ℕ} {a b : ℕ → ℤ} (ha : Rep w K X a) (hb : Rep w K Y b) :
    Rep w K (X * Y) (cv a b) := by
  unfold Rep at *
  have hc : gword ((2:ℤ)^w) K (gconv K K a b) = gword ((2:ℤ)^w) K (cv a b) :=
    gword_congr _ K (fun L hL => gconv_cv hL a b)
  have h1 := ha.mul hb
  rw [gword_mul] at h1
  rw [Nat.cast_mul, ← hc]
  exact h1.trans (gword_trunc w (Nat.le_add_right K K) _)
theorem rep_add {w K X Y : ℕ} {a b : ℕ → ℤ} (ha : Rep w K X a) (hb : Rep w K Y b) :
    Rep w K (X + Y) (fun L => a L + b L) := by
  unfold Rep at *
  rw [Nat.cast_add, gword_add]
  exact ha.add hb
theorem rep_shl {w K X : ℕ} {a : ℕ → ℤ} (ha : Rep w K X a) : Rep w K (X <<< w) (lsZ a) := by
  unfold Rep at *
  have e : (2:ℤ)^w * gword ((2:ℤ)^w) K a = gword ((2:ℤ)^w) (1 + K) (lsZ a) := gword_shift1 _ K a
  have h1 : (X : ℤ) * 2^w ≡ gword ((2:ℤ)^w) (1 + K) (lsZ a) [ZMOD (2:ℤ)^(w*K)] := by
    rw [← e, mul_comm ((2:ℤ)^w)]
    exact ha.mul_right _
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact h1.trans (gword_trunc w (Nat.le_add_left K 1) _)
theorem rep_subp {w K p e1 e2 : ℕ} {a b : ℕ → ℤ} (hp : p = 2^(w*K)) (h2 : e2 < p)
    (ha : Rep w K e1 a) (hb : Rep w K e2 b) : Rep w K (e1 + p - e2) (fun L => a L - b L) := by
  unfold Rep at *
  have hp0 : (p : ℤ) ≡ 0 [ZMOD (2:ℤ)^(w*K)] := by
    rw [hp]
    push_cast
    exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hcast : ((e1 + p - e2 : ℕ) : ℤ) = (e1 : ℤ) + (p : ℤ) - (e2 : ℤ) := by omega
  have h := (ha.add hp0).sub hb
  rw [add_zero] at h
  rw [hcast, gword_sub]
  exact h
theorem rep_imp {w K p e1 e2 e3 : ℕ} {a b c : ℕ → ℤ} (hp : p = 2^(w*K)) (h1 : e1 < p) (h2 : e2 < p)
    (ha : Rep w K e1 a) (hb : Rep w K e2 b) (hc : Rep w K e3 c) :
    Rep w K (e3 + 3 * p - e1 - 2 * e2) (fun L => c L - a L - 2 * b L) := by
  unfold Rep at *
  have hp0 : 3 * (p : ℤ) ≡ 0 [ZMOD (2:ℤ)^(w*K)] := by
    rw [hp]
    push_cast
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hcast : ((e3 + 3 * p - e1 - 2 * e2 : ℕ) : ℤ) = (e3 : ℤ) + 3 * (p : ℤ) - (e1 : ℤ) - 2 * (e2 : ℤ) := by
    omega
  have h := ((hc.add hp0).sub ha).sub (hb.mul_left 2)
  rw [add_zero] at h
  rw [hcast, gword_sub3]
  exact h
def emR (ar ai br bi : ℕ → ℤ) (L : ℕ) : ℤ := cv ar br L - cv ai bi L
def emI (ar ai br bi : ℕ → ℤ) (L : ℕ) : ℤ := cv ar bi L + cv ai br L - cv ai bi L
theorem emul_rep {w K xr xi yr yi : ℕ} {ar ai br bi : ℕ → ℤ}
    (hxr : Rep w K xr ar) (hxi : Rep w K xi ai) (hyr : Rep w K yr br) (hyi : Rep w K yi bi) :
    Rep w K (emRe (pw w K) (zl w K) xr xi yr yi) (emR ar ai br bi) ∧
    Rep w K (emIm (pw w K) (zl w K) xr xi yr yi) (emI ar ai br bi) := by
  have hp := pw_eq w K
  have r1 := rep_mask (le_refl K) (rep_mul hxr hyr)
  have r2 := rep_mask (le_refl K) (rep_mul hxi hyi)
  have r3 := rep_mask (le_refl K) (rep_mul (rep_add hxr hxi) (rep_add hyr hyi))
  have l1 : (xr * yr) &&& zl w K < pw w K := by rw [hp]; exact zl_lt _ _ _
  have l2 : (xi * yi) &&& zl w K < pw w K := by rw [hp]; exact zl_lt _ _ _
  constructor
  · exact rep_mask (le_refl K) (rep_subp hp l2 r1 r2)
  · refine rep_congr (rep_mask (le_refl K) (rep_imp hp l1 l2 r1 r2 r3)) ?_
    intro L _
    show cv (fun i => ar i + ai i) (fun i => br i + bi i) L - cv ar br L - 2 * cv ai bi L = emI ar ai br bi L
    rw [cv_add4]
    unfold emI
    ring
structure ULen (m2 m3 m4 m5 m6 m7 : ℕ) : Prop where
  o3 : m3 ≤ m2
  o4 : m4 ≤ m2
  o5 : m5 ≤ m4
  o6 : m6 ≤ m4
  o7 : m7 ≤ m6
  o75 : m7 ≤ m5
structure ZIn where
  v0 : ℕ → ℤ
  vw : ℕ → ℤ
  vr : ℕ → ℤ
  va : ℕ → ℤ
  vm : ℕ → ℤ
def Z2 (I : ZIn) (L : ℕ) : ℤ := cv I.v0 I.vw L + cv I.vr (lsZ I.vr) L
def Z3 (I : ZIn) : ℕ → ℤ := cv (Z2 I) I.vm
def Z4 (I : ZIn) : ℕ → ℤ := cv (Z2 I) (Z2 I)
def Z5 (I : ZIn) : ℕ → ℤ := cv (Z4 I) (lsZ I.va)
def Z6 (I : ZIn) : ℕ → ℤ := cv (Z4 I) (Z2 I)
def Z7 (I : ZIn) : ℕ → ℤ := cv (Z5 I) (Z2 I)
theorem chainZ_spec (w m2 m3 m4 m5 m6 m7 P0 W R1 A Am : ℕ) (I : ZIn) (hm : ULen m2 m3 m4 m5 m6 m7)
    (h0 : Rep w m2 P0 I.v0) (hw : Rep w m2 W I.vw) (hr : Rep w m2 R1 I.vr) (ha : Rep w m2 A I.va)
    (hmm : Rep w m2 Am I.vm) :
    let Zw := zwords w m2 m3 m4 m5 m6 m7 P0 W R1 A Am
    Rep w m2 Zw.t2 (Z2 I) ∧ Rep w m3 Zw.t3 (Z3 I) ∧ Rep w m4 Zw.t4 (Z4 I) ∧ Rep w m5 Zw.t5 (Z5 I) ∧
    Rep w m6 Zw.t6 (Z6 I) ∧ Rep w m7 Zw.t7 (Z7 I) := by
  intro Zw
  have p2 : Rep w m2 Zw.t2 (Z2 I) := rep_mask (le_refl _) (rep_add (rep_mul h0 hw) (rep_mul hr (rep_shl hr)))
  have p24 : Rep w m4 Zw.t24 (Z2 I) := rep_mask hm.o4 p2
  have p4 : Rep w m4 Zw.t4 (Z4 I) := rep_mask (le_refl _) (rep_mul p24 p24)
  have p5 : Rep w m5 Zw.t5 (Z5 I) :=
    rep_mask (le_refl _) (rep_mul (rep_mono hm.o5 p4) (rep_shl (rep_mono (hm.o5.trans hm.o4) ha)))
  have p3 : Rep w m3 Zw.t3 (Z3 I) := rep_mask (le_refl _) (rep_mul (rep_mask hm.o3 p2) (rep_mono hm.o3 hmm))
  have p6 : Rep w m6 Zw.t6 (Z6 I) := rep_mask (le_refl _) (rep_mul (rep_mask hm.o6 p4) (rep_mask hm.o6 p24))
  have p7 : Rep w m7 Zw.t7 (Z7 I) :=
    rep_mask (le_refl _) (rep_mul (rep_mask hm.o75 p5) (rep_mask (hm.o7.trans hm.o6) p24))
  exact ⟨p2, p3, p4, p5, p6, p7⟩
structure EIn where
  u0r : ℕ → ℤ
  u0i : ℕ → ℤ
  uwr : ℕ → ℤ
  uwi : ℕ → ℤ
  urr : ℕ → ℤ
  uri : ℕ → ℤ
  uar : ℕ → ℤ
  uai : ℕ → ℤ
  umr : ℕ → ℤ
  umi : ℕ → ℤ
def E2r (I : EIn) (L : ℕ) : ℤ := emR I.u0r I.u0i I.uwr I.uwi L + lsZ (emR I.urr I.uri I.urr I.uri) L
def E2i (I : EIn) (L : ℕ) : ℤ := emI I.u0r I.u0i I.uwr I.uwi L + lsZ (emI I.urr I.uri I.urr I.uri) L
def E3r (I : EIn) : ℕ → ℤ := emR (E2r I) (E2i I) I.umr I.umi
def E3i (I : EIn) : ℕ → ℤ := emI (E2r I) (E2i I) I.umr I.umi
def E4r (I : EIn) : ℕ → ℤ := emR (E2r I) (E2i I) (E2r I) (E2i I)
def E4i (I : EIn) : ℕ → ℤ := emI (E2r I) (E2i I) (E2r I) (E2i I)
def E5r (I : EIn) : ℕ → ℤ := emR (E4r I) (E4i I) (lsZ I.uar) (lsZ I.uai)
def E5i (I : EIn) : ℕ → ℤ := emI (E4r I) (E4i I) (lsZ I.uar) (lsZ I.uai)
def E6r (I : EIn) : ℕ → ℤ := emR (E4r I) (E4i I) (E2r I) (E2i I)
def E6i (I : EIn) : ℕ → ℤ := emI (E4r I) (E4i I) (E2r I) (E2i I)
def E7r (I : EIn) : ℕ → ℤ := emR (E5r I) (E5i I) (E2r I) (E2i I)
def E7i (I : EIn) : ℕ → ℤ := emI (E5r I) (E5i I) (E2r I) (E2i I)
theorem chainE_spec (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) (I : EIn)
    (hm : ULen m2 m3 m4 m5 m6 m7)
    (h0r : Rep w m2 P0r I.u0r) (h0i : Rep w m2 P0i I.u0i) (hwr : Rep w m2 Wr I.uwr) (hwi : Rep w m2 Wi I.uwi)
    (hrr : Rep w m2 R1r I.urr) (hri : Rep w m2 R1i I.uri) (har : Rep w m2 Ar I.uar) (hai : Rep w m2 Ai I.uai)
    (hmr : Rep w m2 Amr I.umr) (hmi : Rep w m2 Ami I.umi) :
    let E := ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami
    Rep w m2 E.c2r (E2r I) ∧ Rep w m2 E.c2i (E2i I) ∧ Rep w m3 E.c3r (E3r I) ∧ Rep w m3 E.c3i (E3i I) ∧
    Rep w m4 E.c4r (E4r I) ∧ Rep w m4 E.c4i (E4i I) ∧ Rep w m5 E.c5r (E5r I) ∧ Rep w m5 E.c5i (E5i I) ∧
    Rep w m6 E.c6r (E6r I) ∧ Rep w m6 E.c6i (E6i I) ∧ Rep w m7 E.c7r (E7r I) ∧ Rep w m7 E.c7i (E7i I) := by
  intro E
  obtain ⟨a1, a2⟩ := emul_rep h0r h0i hwr hwi
  obtain ⟨b1, b2⟩ := emul_rep hrr hri hrr hri
  have c2r : Rep w m2 E.c2r (E2r I) := rep_mask (le_refl _) (rep_add a1 (rep_shl b1))
  have c2i : Rep w m2 E.c2i (E2i I) := rep_mask (le_refl _) (rep_add a2 (rep_shl b2))
  have d4r : Rep w m4 E.d4r (E2r I) := rep_mask hm.o4 c2r
  have d4i : Rep w m4 E.d4i (E2i I) := rep_mask hm.o4 c2i
  obtain ⟨c3r, c3i⟩ := emul_rep (rep_mask hm.o3 c2r) (rep_mask hm.o3 c2i) (rep_mono hm.o3 hmr)
    (rep_mono hm.o3 hmi)
  obtain ⟨c4r, c4i⟩ := emul_rep d4r d4i d4r d4i
  have o52 : m5 ≤ m2 := hm.o5.trans hm.o4
  obtain ⟨c5r, c5i⟩ := emul_rep (rep_mono hm.o5 c4r) (rep_mono hm.o5 c4i) (rep_shl (rep_mono o52 har))
    (rep_shl (rep_mono o52 hai))
  obtain ⟨c6r, c6i⟩ := emul_rep (rep_mask hm.o6 c4r) (rep_mask hm.o6 c4i) (rep_mask hm.o6 d4r)
    (rep_mask hm.o6 d4i)
  have o74 : m7 ≤ m4 := hm.o7.trans hm.o6
  obtain ⟨c7r, c7i⟩ := emul_rep (rep_mask hm.o75 c5r) (rep_mask hm.o75 c5i) (rep_mask o74 d4r)
    (rep_mask o74 d4i)
  exact ⟨c2r, c2i, c3r, c3i, c4r, c4i, c5r, c5i, c6r, c6i, c7r, c7i⟩
theorem decodeB_eq {w m V : ℕ} {v : ℕ → ℤ} (hw : 0 < w) (hr : Rep w m V v)
    (hv : ∀ i < m, -(2:ℤ)^(w-1) ≤ v i ∧ v i < 2^(w-1)) :
    decodeB w m V = packed w m (biased w v) := by
  show (V + (ones w m <<< (w - 1))) &&& lowMask (m * w) = _
  rw [Nat.shiftLeft_eq, and_lowMask, Nat.mul_comm m w]
  exact decode_twos w m hw v hv V hr
theorem dec_range {w B T : ℕ} {x : ℤ} (hBw : B + 1 ≤ w) (hx : |x| ≤ (T : ℤ)) (hT : T + 1 ≤ 2^B) :
    -(2:ℤ)^(w-1) ≤ x ∧ x < 2^(w-1) := by
  have h1 : (2:ℤ)^B ≤ 2^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (T : ℤ) + 1 ≤ 2^B := by exact_mod_cast hT
  have h3 := abs_le.mp hx
  constructor <;> linarith [h3.1, h3.2]
theorem chi_le {f : ℕ → ℤ} (hf : ∀ s, 0 ≤ f s) :
    |x3 f| ≤ x0 f ∧ |e1r f| ≤ x0 f ∧ |e1i f| ≤ x0 f ∧ |e2r f| ≤ x0 f ∧ |e2i f| ≤ x0 f := by
  have f0 := hf 0
  have f1 := hf 1
  have f2 := hf 2
  have f3 := hf 3
  have f4 := hf 4
  have f5 := hf 5
  simp only [x0, x3, e1r, e1i, e2r, e2i]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
theorem recon6_spec (beta x0n d3 a1 b1 a2 b2 : ℕ) (X3 A1 B1 A2 B2 : ℤ) (g : ℕ → ℕ)
    (e3 : (d3 : ℤ) = X3 + beta) (ea1 : (a1 : ℤ) = A1 + beta) (eb1 : (b1 : ℤ) = B1 + beta)
    (ea2 : (a2 : ℤ) = A2 + beta) (eb2 : (b2 : ℤ) = B2 + beta)
    (hg : ∀ s < 6, inv6 (x0n : ℤ) X3 A1 B1 A2 B2 s = 6 * (g s : ℤ)) :
    recon6 beta x0n d3 a1 b1 a2 b2 = ([g 0, g 1, g 2, g 3, g 4, g 5], true) := by
  have g0 := hg 0 (by norm_num)
  have g1 := hg 1 (by norm_num)
  have g2 := hg 2 (by norm_num)
  have g3 := hg 3 (by norm_num)
  have g4 := hg 4 (by norm_num)
  have g5 := hg 5 (by norm_num)
  simp only [inv6] at g0 g1 g2 g3 g4 g5
  have q0 : x0n + d3 + 2 * a1 + 2 * a2 - (b1 + b2 + 3 * beta) = 6 * g 0 := by omega
  have q1 : x0n + a1 + b1 + 2 * b2 - (d3 + a2 + 2 * beta) = 6 * g 1 := by omega
  have q2 : x0n + d3 + 2 * b1 - (a1 + a2 + b2) = 6 * g 2 := by omega
  have q3 : x0n + b1 + 2 * a2 + beta - (d3 + 2 * a1 + b2) = 6 * g 3 := by omega
  have q4 : x0n + d3 + 2 * b2 - (a1 + b1 + a2) = 6 * g 4 := by omega
  have q5 : x0n + a1 + 4 * beta - (d3 + 2 * b1 + a2 + b2) = 6 * g 5 := by omega
  have l0 : Nat.ble (b1 + b2 + 3 * beta) (x0n + d3 + 2 * a1 + 2 * a2) = true := Nat.ble_eq_true_of_le (by omega)
  have l1 : Nat.ble (d3 + a2 + 2 * beta) (x0n + a1 + b1 + 2 * b2) = true := Nat.ble_eq_true_of_le (by omega)
  have l2 : Nat.ble (a1 + a2 + b2) (x0n + d3 + 2 * b1) = true := Nat.ble_eq_true_of_le (by omega)
  have l3 : Nat.ble (d3 + 2 * a1 + b2) (x0n + b1 + 2 * a2 + beta) = true := Nat.ble_eq_true_of_le (by omega)
  have l4 : Nat.ble (a1 + b1 + a2) (x0n + d3 + 2 * b2) = true := Nat.ble_eq_true_of_le (by omega)
  have l5 : Nat.ble (d3 + 2 * b1 + a2 + b2) (x0n + a1 + 4 * beta) = true := Nat.ble_eq_true_of_le (by omega)
  have md : ∀ x : ℕ, Nat.mod (6 * x) 6 = 0 := fun x => Nat.mul_mod_right 6 x
  have dv : ∀ x : ℕ, 6 * x / 6 = x := fun x => Nat.mul_div_cancel_left x (by norm_num)
  simp only [recon6, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.all_cons,
    List.all_nil, q0, q1, q2, q3, q4, q5, l0, l1, l2, l3, l4, l5, md, dv, beq_self_eq_true, Bool.and_self,
    Bool.true_and, Bool.and_true]
def uenc (w M n : ℕ) (v : ℕ → ℤ) : ℕ := Int.toNat (Int.emod (gword ((2:ℤ)^w) n v) ((2:ℤ)^(w*M)))
theorem rep_uenc {w M n : ℕ} {v : ℕ → ℤ} (hn : n ≤ M) (hz : ∀ l, n ≤ l → l < M → v l = 0) :
    Rep w M (uenc w M n v) v := by
  unfold Rep uenc
  have hpos : (2:ℤ)^(w*M) ≠ 0 := (by positivity : (0:ℤ) < 2^(w*M)).ne'
  have hnn : 0 ≤ Int.emod (gword ((2:ℤ)^w) n v) ((2:ℤ)^(w*M)) := Int.emod_nonneg _ hpos
  rw [Int.toNat_of_nonneg hnn]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [gword_extend _ n e v (fun i h1 h2 => hz i h1 h2)]
  exact Int.mod_modEq _ _
end CutSound.ChainUW
end
section
namespace CutSound.SwarWord
open Finset CutSound.Word
theorem nmod_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
theorem nmod_lt (a : ℕ) {b : ℕ} (h : 0 < b) : Nat.mod a b < b := Nat.mod_lt a h
theorem nmod_add_div (a b : ℕ) : Nat.mod a b + b * (a / b) = a := Nat.mod_add_div a b
theorem nmod_add_mul (a b n : ℕ) : Nat.mod (a + b * n) b = Nat.mod a b :=
  Nat.add_mul_mod_self_left a b n
theorem nmod_add_mul_right (a b n : ℕ) : Nat.mod (a + n * b) b = Nat.mod a b :=
  Nat.add_mul_mod_self_right a n b
theorem bit_mod (x j i : ℕ) :
    (Nat.mod x (2^j)).testBit i = (decide (i<j) && x.testBit i) := Nat.testBit_mod_two_pow x j i
theorem digit_split (a k : ℕ) :
    Nat.mod a (2^(k+1)) = Nat.mod a (2^k)+2^k*Nat.mod (a >>> k) 2 := by
  rw [Nat.shiftRight_eq_div_pow,pow_succ]
  exact Nat.mod_mul
theorem packed_one (w : ℕ) (f : ℕ → ℕ) : packed w 1 f = f 0 := by
  simp [packed, word]
theorem packed_zero (w : ℕ) (f : ℕ → ℕ) : packed w 0 f = 0 := by
  simp [packed, word]
theorem mask_one (w n : ℕ) : mask w n 1 = ones w n := by
  rw [mask, lowMask_eq]; norm_num
theorem packed_append (w n m : ℕ) (f g : ℕ → ℕ) :
    packed w n f + (packed w m g <<< (w * n)) =
      packed w (n + m) (fun i => if i < n then f i else g (i - n)) := by
  simp only [packed]
  rw [word_split, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (word (2^w) m g)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    have h1 : ¬ (n + j < n) := by omega
    simp [h1]
theorem packed_snoc (w n v : ℕ) (f : ℕ → ℕ) :
    packed w n f + (v <<< (w * n)) = packed w (n + 1) (fun i => if i < n then f i else v) := by
  have h := packed_append w n 1 f (fun _ => v)
  rw [packed_one] at h
  exact h
theorem packed_blocks (a b : ℕ) (hb : 0 < b) (g : ℕ → ℕ → ℕ) : ∀ m : ℕ,
    packed (a*b) m (fun t => packed a b (g t)) =
      packed a (m*b) (fun u => g (u / b) (Nat.mod u b))
  | 0 => by simp [packed, word]
  | m+1 => by
    have ih := packed_blocks a b hb g m
    have hsz : (m+1)*b = m*b + b := by ring
    have hpow : ((2:ℕ)^(a*b))^m = ((2:ℕ)^a)^(m*b) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hblk : word (2^a) b (g m) =
        word (2^a) b (fun j => g ((m*b + j) / b) (Nat.mod (m*b + j) b)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjb : j < b := Finset.mem_range.mp hj
      have e1 : (m*b + j) / b = m := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hjb, Nat.zero_add]
      have e2 : Nat.mod (m*b + j) b = j := by
        rw [Nat.add_comm, nmod_add_mul_right, nmod_of_lt hjb]
      dsimp only
      rw [e1, e2]
    simp only [packed] at ih ⊢
    rw [hsz, word_split (2^a) (m*b) b, ← ih, ← hblk, ← hpow]
    simp only [word, Finset.sum_range_succ]
    ring
theorem replicate_rows (n q K : ℕ) (hn : 0 < n) (hq : 0 < q) (f : ℕ → ℕ) :
    packed (n*q) K f * ones n q = packed n (K*q) (fun u => f (u / q)) := by
  rw [pack_scale]
  have h : (fun i => f i * ones n q) = (fun t => packed n q (fun _ => f t)) := by
    funext t
    rw [ones_eq n q hn, scale_pack]
    simp only [Nat.mul_one]
  rw [h]
  exact packed_blocks n q hq (fun t _ => f t) K
def slice (w n s k x : ℕ) := (x >>> s) &&& mask w n k
theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ)
    (fit : Fits w n f) (hs : s+k≤w) :
    slice w n s k (packed w n f) = packed w n (fun i => Nat.mod (f i >>> s) (2^k)) := by
  have mf : Fits w n (fun _ => 2^k-1) := by
    intro i hi
    change 2^k-1<2^w
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤w by omega)
    have := Nat.two_pow_pos k
    omega
  have nf : Fits w n (fun i => Nat.mod (f i >>> s) (2^k)) :=
    fun i hi => (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [slice,mask_eq _ _ _ wp]
  apply word_eq_of_testBit wp _ nf
  · intro i hi j hj
    rw [Nat.testBit_and,word_testBit _ mf hi hj,Nat.testBit_two_pow_sub_one,bit_mod,Nat.testBit_shiftRight]
    by_cases h : j<k
    · have sj : s+j<w := by omega
      rw [Nat.testBit_shiftRight,show s+(w*i+j)=w*i+(s+j) by omega,word_testBit f fit hi sj]
      simp [h]
    · simp [h]
  · intro t ht
    rw [Nat.testBit_and,high_bit _ mf ht,Bool.and_false]
theorem slice_div {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ)
    (fit : Fits w n f) (hs : s+k≤w) (small : ∀ i < n, f i < 2^s * 2^k) :
    slice w n s k (packed w n f) = packed w n (fun i => f i / 2^s) := by
  rw [slice_eq wp s k f fit hs]
  apply pack_congr
  intro i hi
  rw [Nat.shiftRight_eq_div_pow]
  apply nmod_of_lt
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr (by rw [Nat.mul_comm]; exact small i hi)
theorem slice_bit {w n : ℕ} (wp : 0 < w) (k : ℕ) (hk : k < w) (f : ℕ → ℕ) (fit : Fits w n f) :
    (packed w n f >>> k) &&& ones w n = packed w n (fun i => Nat.mod (f i >>> k) 2) := by
  have h := slice_eq wp k 1 f fit (by omega)
  rw [slice, mask_one, pow_one] at h
  exact h
def pattern (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | d+1 => strict (pattern w x d) fun z => z + (z <<< (w * (1 <<< d)))
theorem pattern_eq (w x d : ℕ) : pattern w x d = packed w (2^d) (fun _ => x) := by
  induction d with
  | zero => simp [pattern, packed, word]
  | succ d ih =>
    have e : 2^(d+1) = 2^d + 2^d := by rw [pow_succ, Nat.mul_two]
    simp only [pattern, strict_eq]
    rw [ih, Nat.one_shiftLeft, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2^w)^(2^d)), e]
    exact (word_split (2^w) (2^d) (2^d) (fun _ => x)).symm
theorem pattern_rows (n p d : ℕ) (hp : 0 < p) (g : ℕ → ℕ) :
    pattern (n*p) (packed n p g) d = packed n (2^d*p) (fun u => g (Nat.mod u p)) := by
  rw [pattern_eq]
  exact packed_blocks n p hp (fun _ j => g j) (2^d)
def fieldStarts : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldStarts k + (1 <<< (64 * k))
theorem fieldStarts_eq (k : ℕ) : fieldStarts k = packed 64 k (fun _ => 1) := by
  induction k with
  | zero => simp [fieldStarts, packed, word]
  | succ k ih =>
    rw [fieldStarts, ih, Nat.one_shiftLeft]
    simp only [packed, word, Finset.sum_range_succ, one_mul, ← pow_mul]
end CutSound.SwarWord
end
