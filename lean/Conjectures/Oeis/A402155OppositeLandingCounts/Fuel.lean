import Conjectures.Oeis.A402155OppositeLandingCounts.Base

namespace Landing
abbrev Pt := ℤ × ℕ
abbrev Hist := List Pt

def tally (h : Hist) (f : Pt → ℕ → ℤ) :=
  ∑ v ∈ h.toFinset, f v (h.count v % 4)

lemma tally_step (h : Hist) (p : Pt) (f : Pt → ℕ → ℤ) (hf : ∀ v, f v 0 = 0) :
    tally (p :: h) f = tally h f + f p ((h.count p + 1) % 4) - f p (h.count p % 4) := by
  unfold tally
  rw [List.toFinset_cons, ← Finset.insert_erase (Finset.mem_insert_self p h.toFinset),
    Finset.sum_insert (Finset.notMem_erase _ _), Finset.erase_insert_eq_erase]
  have rest : (∑ v ∈ h.toFinset.erase p, f v ((p :: h).count v % 4)) =
      ∑ v ∈ h.toFinset.erase p, f v (h.count v % 4) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    simp [(Finset.mem_erase.mp hv).1.symm]
  rw [rest, List.count_cons_self]
  by_cases hp : p ∈ h.toFinset
  · rw [← Finset.add_sum_erase _ (fun v => f v (h.count v % 4)) hp]
    ring
  · have hz : h.count p = 0 := List.count_eq_zero_of_not_mem (by simpa using hp)
    rw [Finset.erase_eq_of_notMem hp, hz]
    simp [hf, add_comm]

/-- A site has one unmatched downward departure exactly in phases 1 and 2. -/
def mark (k : ℕ) (v : Pt) (r : ℕ) : ℤ :=
  if k < v.2 ∧ (r = 1 ∨ r = 2) then 1 else 0

def Safe (B y : ℕ) (h : Hist) : Prop :=
  ∀ k : ℕ, tally h (mark k) + ↑(y - k : ℕ) ≤ ↑(B - k : ℕ)

lemma climb (h : Hist) (p : Pt) (hy : 0 < p.2) (hr : h.count p % 4 = 2) :
    tally h (mark p.2) + 1 ≤ tally h (mark (p.2 - 1)) := by
  have hp : p ∈ h.toFinset := by
    rw [List.mem_toFinset, ← List.count_pos_iff]; omega
  unfold tally
  rw [← Finset.add_sum_erase _ (fun v => mark p.2 v (h.count v % 4)) hp,
      ← Finset.add_sum_erase _ (fun v => mark (p.2 - 1) v (h.count v % 4)) hp]
  have le := Finset.sum_le_sum (s := h.toFinset.erase p)
    (f := fun v => mark p.2 v (h.count v % 4))
    (g := fun v => mark (p.2 - 1) v (h.count v % 4))
    (fun v _ => by unfold mark; split_ifs <;> omega)
  have : p.2 - 1 < p.2 := by omega
  simp only [hr, mark, this, lt_self_iff_false, or_true, and_true, ite_true, ite_false]
  unfold mark at le
  linarith

lemma safe_step {B : ℕ} {p : Pt} {h : Hist} (hy : 0 < p.2) (hs : Safe B p.2 h) :
    Safe B (move p (h.count p)).2 (p :: h) := by
  intro k
  have a := hs k
  rw [tally_step h p _ (by simp [mark])]
  have mm : h.count p % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases e : h.count p % 4
  · rw [show (h.count p + 1) % 4 = 1 by omega]
    simp [move, e, mark]
    split_ifs <;> omega
  · rw [show (h.count p + 1) % 4 = 2 by omega]
    simp [move, e, mark] at *
    omega
  · rw [show (h.count p + 1) % 4 = 3 by omega]
    by_cases eq : k = p.2
    · subst k
      have c := climb h p hy e
      have b := hs (p.2 - 1)
      simp [move, e, mark] at a b c ⊢
      omega
    · simp [move, e, mark] at a ⊢
      split_ifs <;> omega
  · rw [show (h.count p + 1) % 4 = 0 by omega]
    simp [move, e, mark] at a ⊢
    omega

def weight (k : ℕ) (v : Pt) (r : ℕ) : ℤ :=
  if k < v.2 ∧ (r = 1 ∨ r = 2) then 4 * (v.2 : ℤ) - 4 * k - 2 else 0

lemma levels (k : ℕ) (h : Hist) :
    tally h (weight k) = tally h (weight (k+1)) +
      2 * tally h (mark k) + 2 * tally h (mark (k+1)) := by
  unfold tally
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold weight mark
  split_ifs <;> omega

lemma cap (B y : ℕ) (h : Hist) (hs : Safe B y h) (k : ℕ) (hk : k ≤ B) :
    tally h (weight k) + 2 * (↑(y - k : ℕ) : ℤ)^2 ≤ 2 * (↑(B - k : ℕ) : ℤ)^2 := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have a := hs B
    have nn : 0 ≤ tally h (mark B) := by
      apply Finset.sum_nonneg
      intro v _
      unfold mark; split <;> decide
    have hy : y - B = 0 := by omega
    have zero : tally h (weight B) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      unfold weight
      split
      · rename_i e
        have le : mark B v (h.count v % 4) ≤ tally h (mark B) :=
          Finset.single_le_sum (f := fun w => mark B w (h.count w % 4))
            (fun w _ => by unfold mark; split <;> decide) hv
        rw [show mark B v (h.count v % 4) = 1 from ite_eq_left e] at le
        omega
      · rfl
    simp [hy, zero]
  | of_succ k hk ih =>
    rw [levels k h]
    have a := hs k
    have b := hs (k+1)
    have c : (↑(B - k : ℕ) : ℤ) = ↑(B - (k+1) : ℕ) + (1 : ℤ) := by omega
    have d : 2 * (↑(y-k : ℕ) : ℤ)^2 = 2 * (↑(y-(k+1) : ℕ) : ℤ)^2 +
        2 * ↑(y-k : ℕ) + 2 * ↑(y-(k+1) : ℕ) := by
      by_cases lt : k < y
      · rw [show (↑(y-k : ℕ) : ℤ) = ↑(y-(k+1) : ℕ) + (1 : ℤ) by omega]; ring
      · rw [Nat.sub_eq_zero_of_le (by omega : y ≤ k), Nat.sub_eq_zero_of_le (by omega : y ≤ k+1)]; norm_num
    rw [c] at a ⊢
    linarith

/-- Height potential plus rotor corrections. Every departure costs exactly one. -/
def charge (v : Pt) (r : ℕ) : ℤ :=
  if r = 1 then 4 * (v.2 : ℤ) - 3 else
  if r = 2 then 4 * (v.2 : ℤ) - 2 else
  if r = 3 then -1 else 0

def energy (y : ℕ) (h : Hist) : ℤ :=
  tally h charge + 2 * (y : ℤ) * (y - (1 : ℤ))

lemma energy_step (p : Pt) (h : Hist) (hy : 0 < p.2) :
    energy (move p (h.count p)).2 (p :: h) = energy p.2 h + 1 := by
  unfold energy
  rw [tally_step h p _ (by simp [charge])]
  have mm : h.count p % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases e : h.count p % 4
  · rw [show (h.count p + 1) % 4 = 1 by omega]
    simp [charge, move, e, Nat.cast_sub hy]; ring
  · rw [show (h.count p + 1) % 4 = 2 by omega]
    simp [charge, move, e]; ring
  · rw [show (h.count p + 1) % 4 = 3 by omega]
    simp [charge, move, e]; ring
  · rw [show (h.count p + 1) % 4 = 0 by omega]
    simp [charge, move, e]; ring

lemma budget (B y : ℕ) (h : Hist) (hs : Safe B y h) (hy : 0 < y)
    (pos : ∀ v ∈ h, 0 < v.2) : energy y h < 2 * (B : ℤ)^2 := by
  have a := cap B y h hs 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at a
  have b : tally h charge ≤ tally h (weight 0) := by
    apply Finset.sum_le_sum
    intro v hv
    have good := pos v (List.mem_toFinset.mp hv)
    unfold charge weight
    split_ifs <;> omega
  unfold energy
  linarith

lemma restart {B : ℕ} {h : Hist} (a : Safe B 0 h) : Safe (B+1) 1 h := by
  intro k
  have b := a k
  omega

theorem finish (N fuel n B : ℕ) (p : Pt) (h : Hist)
    (hn : B + n = N + 1) (hy : 0 < p.2) (pos : ∀ v ∈ h, 0 < v.2)
    (hs : Safe B p.2 h) (he : energy p.2 h + fuel = 2 * (N : ℤ)^2) :
    ∃ xs, simulate fuel n p h = some xs := by
  induction fuel generalizing n B p h with
  | zero =>
    by_cases e : n = 0
    · subst n; exact ⟨[], rfl⟩
    have a := budget _ _ _ hs hy pos
    have b : (B : ℤ) ^ 2 ≤ (N : ℤ)^2 := by
      exact pow_le_pow_left₀ (by omega) (by omega) _
    simp only [Nat.cast_zero] at he
    linarith
  | succ fuel ih =>
    cases n with
    | zero => exact ⟨[], rfl⟩
    | succ n =>
      let q := move p (h.count p)
      change ∃ xs, (if q.2 = 0 then (simulate fuel n (0,1) (p :: h)).map
        (fun ys => q.1 :: ys) else simulate fuel (n+1) q (p :: h)) = some xs
      have hp : ∀ v ∈ p :: h, 0 < v.2 := by simpa using And.intro hy pos
      have a : Safe B q.2 (p :: h) := safe_step hy hs
      have b : energy q.2 (p :: h) + fuel = 2 * (N : ℤ)^2 := by
        rw [show energy q.2 (p :: h) = energy p.2 h + 1 from energy_step p h hy]
        push_cast at he; linarith
      by_cases hq : q.2 = 0
      · rw [hq] at a b
        have c : energy 1 (p :: h) + fuel = 2 * (N : ℤ)^2 := by simpa [energy] using b
        obtain ⟨ys,hys⟩ := ih n (B+1) (0,1) (p :: h) (by omega) (by decide) hp (restart a) c
        exact ⟨q.1 :: ys, by rw [ite_eq_left hq, hys]; rfl⟩
      · rw [ite_eq_right hq]
        exact ih _ B q _ hn (by omega) hp a b

theorem terminates (N : ℕ) : ∃ xs, simulate (2 * N ^ 2) N (0, 1) [] = some xs := by
  apply finish N _ _ 1 _ _ (by omega) (by decide) (by simp)
  · intro k; simp [tally]
  · simp [energy, tally]

end Landing
