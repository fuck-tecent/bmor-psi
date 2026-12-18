import Mathlib.Tactic
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Data

/- The separated-lane counting method follows the verified
   Conjectures.Cuts.Refute7b27394d020e858209798f1b.Popcount.
   Here the lanes are 17 bits wide, and the no-wrap bound gives equality. -/
namespace Rev23
open Finset

private def stripe (n : ℕ) := ((1 <<< (17*n)) - 1) / 131071

private lemma geometric (n : ℕ) : 131071 * stripe n + 1 = 2^(17*n) := by
  have hd : 2^17-1 ∣ (2:ℕ)^(17*n)-1 := by
    rw [pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2^17) 1 n
  change 131071 ∣ (2:ℕ)^(17*n)-1 at hd
  unfold stripe
  rw [Nat.shiftLeft_eq,one_mul,Nat.mul_div_cancel' hd]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

private lemma next (n : ℕ) : stripe (n+1) = 1 + 2^17*stripe n := by
  have h := geometric (n+1)
  rw [Nat.mul_succ,pow_add,← geometric n] at h
  omega

private lemma split17 (n x : ℕ) :
    x &&& stripe (n+1) =
      (x.testBit 0).toNat + 2^17 * (x / 2^17 &&& stripe n) := by
  have d : stripe (n+1) / 2^17 = stripe n := by
    rw [next, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by decide),zero_add]
  have r : stripe (n+1) % 2^17 = 1 := by
    rw [next,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide)]
  have e := Nat.mod_add_div (x &&& stripe (n+1)) (2^17)
  rw [Nat.and_mod_two_pow,r,Nat.and_one_is_mod,Nat.mod_mod_of_dvd _ (by decide),
    Nat.and_div_two_pow,d] at e
  simpa only [Nat.toNat_testBit,pow_zero,Nat.div_one] using e.symm

private lemma stripe_count (n x : ℕ) :
    x &&& stripe n ≡ ∑ i ∈ range n, (x.testBit (17*i)).toNat [MOD 131071] := by
  induction n generalizing x with
  | zero => simp [stripe,Nat.ModEq]
  | succ n ih =>
    rw [split17,sum_range_succ',add_comm (∑ i ∈ range n, _)]
    have e : 2^17 ≡ 1 [MOD 131071] := by decide
    have u := (e.mul (ih (x/2^17))).add_left (x.testBit 0).toNat
    simpa only [one_mul,Nat.testBit_div_two_pow,Nat.mul_succ,Nat.mul_zero] using u

private lemma exact_count (n x : ℕ) (hn : n < 131071) :
    (x &&& stripe n) % 131071 =
      ∑ i ∈ range n, (x.testBit (17*i)).toNat := by
  have h : (∑ i ∈ range n, (x.testBit (17*i)).toNat) ≤ n := by
    calc
      _ ≤ ∑ _i ∈ range n, (1:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        cases x.testBit (17*i) <;> decide
      _ = _ := by simp
  exact Eq.trans (stripe_count n x) (Nat.mod_eq_of_lt (by omega))

private lemma rec_total (n : ℕ) (f : ℕ → ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i t => t + f i) n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,← ih]

private lemma interlace (n x : ℕ) :
    (∑ j ∈ range 17, ∑ i ∈ range n, (x.testBit (j+17*i)).toNat) =
      ∑ i ∈ range (17*n), (x.testBit i).toNat := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add]
    simp only [sum_range_succ (n:=n),sum_add_distrib,ih]
    simp_rw [Nat.add_comm _ (17*n)]

private theorem full (n x : ℕ) (hn : n < 131071) :
    Nat.rec (motive := fun _ => ℕ) 0
      (fun j t => t + (((x >>> j) &&& stripe n) % 131071)) 17 =
    ((range (17*n)).filter (fun i => x.testBit i = true)).card := by
  have w (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  rw [rec_total 17 (fun j => ((x >>> j) &&& stripe n) % 131071)]
  simp only [exact_count n _ hn,Nat.testBit_shiftRight]
  rw [interlace]
  simp only [w,sum_boole,Nat.cast_id]

theorem pc_counts (x : ℕ) :
    pc x = ((range 2097154).filter (fun i => x.testBit i = true)).card :=
  full 123362 x (by decide)

end Rev23
