import Mathlib
-- The sieve and popcount follow team109's public Refutefe6e6b8c0f53823987e564ef.
namespace TriCheck
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))
def row (d : ℕ) : ℕ := pat d (17 - Nat.log 2 d) <<< (2*d)
def bad : ℕ → ℕ
  | 0 => 3
  | j+1 => bad j ||| row (j+2)
def bits := (2^131072 - 1) ^^^ ((bad 361) &&& (2^131072 - 1))
lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

lemma span (d : ℕ) (hd : 2 ≤ d) : 131072 ≤ d * 2^(17 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^17 := by decide
    _ ≤ 2^(Nat.log 2 d + (17 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma hit (p d : ℕ) (hp : p < 131072) (hd : 2 ≤ d) :
    (row d).testBit p = true ↔ 2*d ≤ p ∧ d ∣ p := by
  have sp := span d hd
  simp only [row, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  by_cases h : 2*d ≤ p
  · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)]; omega
  · omega
lemma sieve (p j : ℕ) (hp : p < 131072) :
    (bad j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ (2*d ≤ p ∧ d ∣ p) := by
  induction j with
  | zero =>
    rw [bad, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact iff_of_eq (propext ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩)
  | succ j ih =>
    rw [bad, Nat.testBit_lor, Bool.or_eq_true, ih, hit p _ hp (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|h)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h⟩
    · rintro (h|⟨d,h,h',he⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d; exact .inr he
      · exact .inl (.inr ⟨d,h,by omega,he⟩)

lemma correct (p : ℕ) (hp : p < 131072) : bits.testBit p = true ↔ p.Prime := by
  simp only [bits, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  simp [hp, ← Bool.not_eq_true, sieve p 361 hp]
  constructor
  · rintro ⟨h, he⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
    have hu := Nat.le_sqrt.mp hl
    have h2 := Nat.mul_le_mul_right d hd
    have h3 := Nat.sqrt_le_sqrt hp.le
    have h4 : Nat.sqrt 131072 ≤ 362 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
    exact he d hd (by omega) (by omega) hv
  · intro a
    refine ⟨a.two_le, fun d hd hu h hv => ?_⟩
    have := a.eq_one_or_self_of_dvd _ hv
    omega
def cnt (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => cnt p i + if decide (6*i < p) && bits.testBit (82342+6*i-p) then 1 else 0
def valid (p : ℕ) : Bool :=
  !(bits.testBit p && decide (p < 82342) && bits.testBit (82378-p) && decide (84 < p) &&
    bits.testBit (82426-p) && decide (cnt p 15 = 3))
def batch : ℕ → ℕ → Bool
  | 0,p => valid p
  | i+1,p => batch i p && batch i (p+2^i)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma doneB : batch 17 0 = true := by decide +kernel

lemma unpack (i a p : ℕ) (h : batch i a = true) (ha : a ≤ p) (hb : p < a+2^i) :
    valid p = true := by
  induction i generalizing a with
  | zero =>
    rw [pow_zero] at hb
    have : p = a := by omega
    simpa [this, batch] using h
  | succ i ih =>
    rw [batch, Bool.and_eq_true] at h
    rw [pow_succ] at hb
    by_cases e : p < a+2^i
    · exact ih a h.1 ha e
    exact ih _ h.2 (by omega) (by omega)

def P := (Ico 3 82342).filter Nat.Prime
def S (p : ℕ) := (univ : Finset (Fin 15)).filter (fun i => 82342+6*i.val-p ∈ P)
lemma card (p : ℕ) (hp : p ∈ P) : (S p).card = cnt p 15 := by
  have aux (m : ℕ) : cnt p m = ∑ i ∈ range m, if decide (6*i < p) && bits.testBit (82342+6*i-p) then 1 else 0 := by
    induction m with
    | zero => simp [cnt]
    | succ m ih => rw [cnt, ih, sum_range_succ]
  rw [aux, ← Fin.sum_univ_eq_sum_range]
  unfold S
  have eq (i : Fin 15) : (82342+6*i.val-p ∈ P) ↔
      (decide (6*i.val < p) && bits.testBit (82342+6*i.val-p)) = true := by
    simp only [P, mem_filter, mem_Ico, Bool.and_eq_true, decide_eq_true_eq, correct (82342+6*i.val-p) (by omega)] at *
    have h := hp.2.eq_two_or_odd
    have hq : (82342+6*i.val-p).Prime → 2 ≤ 82342+6*i.val-p := fun t => t.two_le
    constructor
    · rintro ⟨⟨l,u⟩,pr⟩; exact ⟨by omega,pr⟩
    · rintro ⟨l,pr⟩; have z := hq pr; exact ⟨⟨by omega,by omega⟩,pr⟩
  simp only [eq, sum_boole, Nat.cast_id]

lemma miss (p : ℕ) (hp : p ∈ P) (hc : (S p).card = 3) (h : 6 ∈ S p ∧ 14 ∈ S p) : False := by
  rw [card p hp] at hc
  simp only [S, mem_filter, mem_univ, true_and, P, mem_Ico] at h hp
  change ((3 ≤ 82378-p ∧ 82378-p < 82342) ∧ (82378-p).Prime) ∧
    ((3 ≤ 82426-p ∧ 82426-p < 82342) ∧ (82426-p).Prime) at h
  have e := unpack 17 0 p doneB (by omega) (by omega)
  simp [valid, hp.1.2, (correct p (by omega)).mpr hp.2, (correct (82378-p) (by omega)).mpr h.1.2,
    (correct (82426-p) (by omega)).mpr h.2.2, hc, show 84 < p by omega] at e
end TriCheck
open TriCheck

theorem Conjectures.Cuts.Refutedf653c2a9c9d34f948e76f98 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin 15)).filter
        (fun i => n+6*i.val-p ∈ P)
      ∃ m : Fin 15 → Fin 15 → Fin 15,
        (∀ i, m i i = i) ∧ (∀ i j, m i j = m j i) ∧ (∀ i j, m i (m i j) = j) ∧
        ∀ i j, i ≠ j → ∃ p ∈ P, S p = ({i,j,m i j} : Finset (Fin 15))) := by
  intro h
  obtain ⟨m,d,s,t,w⟩ := h 82342 (by decide) ⟨41171,by decide⟩
  obtain ⟨p,hp,he⟩ := w 6 14 (by decide)
  change S p = _ at he
  have a : m 6 14 ≠ 6 := by
    intro e
    have j := t 6 14
    rw [e,d] at j
    contradiction
  have b : m 6 14 ≠ 14 := by
    intro e
    have j := t 14 6
    rw [s 14 6,e,d] at j
    contradiction
  apply miss p hp
  · rw [he]
    simp [Finset.card_insert_of_notMem, Ne.symm a, Ne.symm b, show (6:Fin 15) ≠ 14 by decide]
  · rw [he]; simp
