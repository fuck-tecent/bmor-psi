import Conjectures.Erdos.Ms19PortraitGap.Infinity

/-! The two filtered coordinates allow one cancellation at each pole.
The index of the successful combination may vary from place to place. -/

namespace Portrait
open Finset Sieve

variable {K : Type} [Field K] {c z p : K} {t n : ℕ}
  (O : ValuationSubring K) {x : ℕ → K}

lemma val_int (a : ℤ) : O.valuation (a:K) ≤ 1 :=
  by
    have e := O.valuation_le_one (a : O)
    change O.valuation (O.subtype (a : O)) ≤ 1 at e
    rwa [map_intCast] at e

lemma val_int_mul {R : O.ValueGroup} (a : ℤ) {x : K} (hx : O.valuation x ≤ R) :
    O.valuation (a*x) ≤ R := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (val_int O a)).trans hx

lemma val_signal {R : O.ValueGroup} (h : ∀ i, O.valuation (x i) ≤ R) (n i : ℕ) :
    O.valuation (signal n x i) ≤ R := by
  unfold signal differences
  refine O.valuation.map_sum_le (fun s _ => ?_)
  simpa only [Int.cast_pow,Int.cast_neg,Int.cast_one] using
    val_int_mul O ((-1:ℤ)^s.card) (h (i+offset n s))

lemma val_combo {R : O.ValueGroup} (h : ∀ i, O.valuation (x i) ≤ R) (n : ℕ) (a b : ℤ) :
    O.valuation (combo n x a b) ≤ R :=
  O.valuation.map_add_le (val_int_mul O a (val_signal O h n 0))
    (val_int_mul O b (val_signal O h n 1))

lemma signal_remainder (x : ℕ → K) (s : ℕ → ℤ) (p : K) (n i : ℕ) :
    signal n (fun j => x j - (s j:K)*p) i =
      signal n x i - ((signal n s i : ℤ):K)*p := by
  simp only [signal,differences,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma combo_remainder (x : ℕ → K) (w : Word n) (p : K) :
    combo n (fun j => x j - (signs w j:K)*p) (weights n w).1 (weights n w).2 =
    combo n x (weights n w).1 (weights n w).2 := by
  have h := congrArg (Int.cast : ℤ → K) (kill_signs n w)
  simp only [combo,Int.cast_id,Int.cast_add,Int.cast_mul,Int.cast_zero] at h
  rw [combo,combo,signal_remainder,signal_remainder]
  linear_combination -p*h

variable [CharZero (IsLocalRing.ResidueField O)]

lemma near_sign (h : Bounded c p) (hc : 1 < O.valuation c) (i : ℕ) :
    O.valuation (it c p i-p) ≤ 1 ∨ O.valuation (it c p i+p) ≤ 1 := by
  have hR := polar_pos O.valuation h hc
  have hp := zero_lt_one.trans hR
  have sc := polar_scale O.valuation h hc (polar_orbit O.valuation h hc)
  let u := it c p i
  have ul : O.valuation (u+p) * O.valuation (u-p) ≤ O.valuation p := by
    rw [← map_mul,← sq_sub_sq,show u^2-p^2 = it c p (i+1) - it c p 1 by
        rw [it_succ,it_succ,it_zero,add_sub_add_right_eq_sub]]
    exact O.valuation.map_sub_le (sc _).le (sc _).le
  have hl : O.valuation p ≤ max (O.valuation (u+p)) (O.valuation (u-p)) := by
    have e := O.valuation.map_sub (u+p) (u-p)
    rwa [show u+p-(u-p)=2*p by ring,map_mul,val_two,one_mul] at e
  rcases le_max_iff.mp hl with e|e
  · left
    exact le_of_mul_le_mul_left (ul.trans (by rw [mul_one];exact e)) (hp.trans_le e)
  · right
    exact le_of_mul_le_mul_right (ul.trans (by rw [one_mul];exact e)) (hp.trans_le e)

lemma good_word (h : Marked c z p t n) (hc : 1 < O.valuation c) :
    ∃ w : Word n, ∀ i, O.valuation (it c p i - (signs w i:K)*p) ≤ 1 := by
  let w : Word n := fun j => decide (O.valuation (it c p j.val-p) ≤ 1)
  refine ⟨w, fun i => ?_⟩
  have per : it c p i = it c p (i % n) := by
    have e := (periodic h.ret).nat_mul (i/n) (i % n)
    rw [Nat.cast_id,Nat.mul_comm,Nat.mod_add_div] at e
    exact e
  rw [per,signs,dite_eq_left h.pos]
  simp only [w,decide_eq_true_eq]
  split
  next e => simpa using e
  next e =>
    simpa [sub_eq_add_neg] using (near_sign O h.cycleBound hc (i % n)).resolve_left e

lemma sample_small (h : Marked c z p t n) (hc : 1 < O.valuation c) (hn : 3 ≤ n) :
    ∃ w : Word n, O.valuation (sample n (it c p) w) ≤ 1 := by
  obtain ⟨w,hw⟩ := good_word O h hc
  refine ⟨w,?_⟩
  rw [sample,ite_eq_right (by omega : n ≠ 1),ite_eq_right (by omega : n ≠ 2),
    ← combo_remainder (it c p) w p]
  exact val_combo O hw _ _ _

end Portrait
