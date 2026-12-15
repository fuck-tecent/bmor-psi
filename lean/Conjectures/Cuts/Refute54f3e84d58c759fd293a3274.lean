import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

namespace QVotes

def slate : List ℕ := [137,173,174,40,320,129,250,97,190,5,135,9,90,54,279,140,84]

def votes (p i : ℕ) : Bool :=
  Nat.gcd (501926 + 6*i - p) (710).factorial == 1

def checkP (p : ℕ) : Bool :=
  !(if p ≤ 324 then decide (Nat.Prime p) else Nat.gcd p (324).factorial == 1) ||
    !(votes p 160) || (slate.filter (votes p)).length != 1

def block (a : ℕ) : ℕ → Bool
  | 0 => true
  | b+1 => checkP (6*(a+b)+1) && block a b

def batches : ℕ → Bool
  | 0 => true
  | b+1 => block (512*b) 512 && batches b

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem certificate : (batches 34 && block 17408 88) = true := by decide +kernel

theorem block_ok (a b j : ℕ) (h : block a b = true) (hj : a ≤ j) (hu : j < a+b) :
    checkP (6*j+1) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [block, Bool.and_eq_true] at h
    by_cases e : j = a+b
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem batches_ok (b j : ℕ) (h : batches b = true) (hj : j < 512*b) :
    checkP (6*j+1) = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [batches, Bool.and_eq_true] at h
    by_cases e : j < 512*b
    · exact ih h.2 e
    · exact block_ok (512*b) 512 j h.1 (by omega) (by omega)

theorem via_gcd (m t : ℕ) (lo : t < m) (hi : m ≤ t^2) :
    (Nat.gcd m t.factorial == 1) = true ↔ Nat.Prime m := by
  rw [beq_iff_eq]
  constructor
  · intro h
    by_contra bad
    have hm := Nat.minFac_sq_le_self (show 0 < m by omega) bad
    have hl : m.minFac ≤ t := by
      by_contra! hh
      exact (Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)).not_ge (hm.trans hi)
    have hp := Nat.minFac_prime (show m ≠ 1 by
      rintro rfl
      have : t = 0 := by omega
      subst t
      exact absurd hi (by decide))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (hp.dvd_factorial.mpr hl)
    rw [h] at hd
    exact hp.not_dvd_one hd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun hd => lo.not_ge (hp.dvd_factorial.mp hd))

def A := slate.toFinset

theorem small (i : ℕ) (hi : i ∈ A) : i < 324 := by
  have z : ∀ j ∈ slate, j < 324 := by decide
  exact z i (List.mem_toFinset.mp hi)

theorem notin : 160 ∉ A := by decide

theorem nonsingle (p : ℕ) (hp : p.Prime) (pl : 5 ≤ p) (pu : p ≤ 104976)
    (hq : Nat.Prime (501926 + 6*160 - p)) :
    (A.filter (fun i => Nat.Prime (501926 + 6*i - p))).card ≠ 1 := by
  have oddp := hp.eq_two_or_odd
  have d3 : ¬3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have q3 : ¬3 ∣ (501926 + 6*160 - p) := by
    intro h
    rcases hq.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have eq : 6*(p/6)+1 = p := by
    have ex : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by
      have z := hp.mod_two_eq_one_iff_ne_two.mpr (show p ≠ 2 by omega)
      have : p/2 = 3*(p/6) ∨ p/2 = 3*(p/6)+1 ∨ p/2 = 3*(p/6)+2 := by omega
      omega
    rcases ex with e | e | e
    · exact e.symm
    · exact (d3 ⟨2*(p/6)+1, by omega⟩).elim
    · exact (q3 ⟨167627-2*(p/6), by omega⟩).elim
  have cert := Bool.and_eq_true _ _ |>.mp certificate
  have c : checkP (6*(p/6)+1) = true := by
    by_cases e : p/6 < 512*34
    · exact batches_ok 34 _ cert.1 e
    · exact block_ok 17408 88 _ cert.2 (by omega) (by omega)
  rw [eq] at c
  have pp : (if p ≤ 324 then decide (Nat.Prime p) else Nat.gcd p (324).factorial == 1) = true := by
    split
    · exact decide_eq_true hp
    · exact (via_gcd p 324 (by omega) (by omega)).mpr hp
  have qq : votes p 160 = true :=
    (via_gcd _ 710 (by omega) (by omega)).mpr hq
  have hf : A.filter (fun i => Nat.Prime (501926 + 6*i - p)) =
      (slate.filter (votes p)).toFinset := by
    rw [List.toFinset_filter]
    apply Finset.filter_congr
    intro i hi
    have hi' := small i hi
    exact (via_gcd (501926 + 6*i - p) 710 (by omega) (by omega)).symm
  rw [hf, List.toFinset_card_of_nodup ((show slate.Nodup by decide).filter _)]
  simpa only [checkP, pp, qq, Bool.not_true, Bool.false_or, bne_iff_ne] using c

theorem same (p : ℕ) (hp : p.Prime) (pl : 5 ≤ p) (pu : p ≤ 104976) :
    2 ≤ (A.filter (fun i => Nat.Prime (501926 + 6*i - p))).card ↔
    2 ≤ ((insert 160 A).filter (fun i => Nat.Prime (501926 + 6*i - p))).card := by
  rw [Finset.filter_insert]
  split
  · next h =>
    rw [Finset.card_insert_of_notMem (fun hmem => notin (Finset.mem_filter.mp hmem).1)]
    have hn := nonsingle p hp pl pu h
    omega
  · exact Iff.rfl

end QVotes

open QVotes

theorem Conjectures.Cuts.Refute54f3e84d58c759fd293a3274 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let D := (Finset.Icc 5 (k^4)).filter Nat.Prime
        let hit := fun p i : ℕ => Nat.Prime (n+6*i-p)
        let I := Finset.range (k^2)
        let yes := fun S : Finset ℕ => D.filter (fun p => 2 ≤ (S.filter (hit p)).card)
        ∀ A B : Finset ℕ, A ⊆ I → B ⊆ I →
          2 ≤ A.card → A.card ≤ k → 2 ≤ B.card → B.card ≤ k →
          yes A = yes B → A = B) := by
  intro H
  have ha : A ⊆ Finset.range (18^2) := fun i hi => Finset.mem_range.mpr (small i hi)
  have hb : insert 160 A ⊆ Finset.range (18^2) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with e | h
    · subst i
      exact Finset.mem_range.mpr (by decide)
    · exact ha h
  have ca : A.card = 17 := by decide
  have cb : (insert 160 A).card = 18 := by rw [Finset.card_insert_of_notMem notin, ca]
  have he := H 18 le_rfl 501926 (by decide) (by decide) ⟨250963, rfl⟩ A (insert 160 A)
    ha hb (by omega) (by omega) (by omega) (by omega)
  apply notin
  have eq : A = insert 160 A := by
    apply he
    apply Finset.filter_congr
    intro p hp
    obtain ⟨h, hprime⟩ := Finset.mem_filter.mp hp
    exact same p hprime (Finset.mem_Icc.mp h).1 (Finset.mem_Icc.mp h).2
  exact eq.symm ▸ Finset.mem_insert_self 160 A
