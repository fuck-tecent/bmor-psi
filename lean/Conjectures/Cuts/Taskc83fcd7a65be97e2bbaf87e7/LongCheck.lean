import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongScan

/-!
The checks of the tagged inequalities use the argument for rankPageCheck
in Task2ad0eab4fc1ead57a1ac07f4.Sources16.  Instead of independently
evaluating the wheel rank at each boundary, we propagate the exact
cumulative count and prove that neighboring runs agree.
-/

namespace QuadAP.Words

open Finset PrimePowerAP.WordOps

private theorem indices_eq {n : ℕ} (hn : n < 2^64-1) :
    prefixW 64 n (ones 64 n) = packed 64 n (fun i => i+1) := by
  have bound : total (fun _ => 1) n < 2^64-1 := by simpa [total]
  rw [ones_eq _ _ (by decide),prefix_eq (by decide) _ _ bound]
  apply pack_congr
  intro i _
  simp [cumulative, total]

private theorem pageOK_sound {n den num lo hi V off : ℕ}
    (hline : num*n+hi < 2^63) (hcnt : den*(64*n)+lo < 2^63)
    (hn : 64*n < 2^64-1)
    (ok : pageOK n den num lo hi (packed 64 n (blocks 64 V off)) = true)
    {i : ℕ} (hi' : i < n) :
    num*(i+1) ≤ den*cumulative (blocks 64 V off) i + lo ∧
      den*cumulative (blocks 64 V off) i ≤ num*(i+1)+hi := by
  let C := cumulative (blocks 64 V off)
  have lc (j : ℕ) (hj : j < n) : num*(j+1)+hi < 2^63 :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hj) _) hline
  have cc (j : ℕ) (hj : j < n) : den*C j+lo < 2^63 := by
    have totalLe : C j ≤ 64*n := by
      have z := total_cap (n:=j+1) (fun i _ => blocks_le 64 V off i)
      exact z.trans (by rw [Nat.mul_comm 64]; exact Nat.mul_le_mul_right _ hj)
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ totalLe) _).trans_lt hcnt
  have small : total (blocks 64 V off) n < 2^64-1 := by
    have h := total_cap (n:=n) (fun i _ => blocks_le 64 V off i)
    rw [Nat.mul_comm n 64] at h
    exact h.trans_lt hn
  have hn' : n < 2^64-1 := by omega
  simp only [pageOK,indices_eq hn',prefix_eq (by decide) _ _ small,
    scale_pack,constant_eq _ _ lo (by decide : 0 < 64),constant_eq _ _ hi (by decide : 0 < 64),
    pack_add,Bool.and_eq_true] at ok
  obtain ⟨l,u⟩ := ok
  exact ⟨tagged_le (w:=64) (by decide) (fun j => num*(j+1)) (fun j => den*C j+lo)
      (fun j h => (Nat.le_add_right _ _).trans_lt (lc j h)) cc (of_decide_eq_true l) hi',
    tagged_le (w:=64) (by decide) (fun j => den*C j) (fun j => num*(j+1)+hi)
      (fun j h => (Nat.le_add_right _ _).trans_lt (cc j h)) lc (of_decide_eq_true u) hi'⟩

def upto (V off i : ℕ) := total (hit V off) (64*i)

private theorem upto_add (V off i n : ℕ) :
    upto V off (i+n) = upto V off i + total (blocks 64 V (off+64*i)) n := by
  rw [blocks_total]
  unfold upto total
  rw [Nat.mul_add,sum_range_add]
  simp only [hit,Nat.add_assoc]

def Estimate (den num err V off i : ℕ) : Prop :=
  num*i ≤ err*den+den*upto V off i ∧ den*upto V off i ≤ err*den+num*i

set_option maxHeartbeats 600000 in
private theorem scan_sound {n off den num err i last : ℕ} {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (hn : 64*n < 2^64-1) {k : ℕ}
    (ok : scan n off den num err ps last k i (upto ps.prod off i) = true) :
    upto ps.prod off (i+k*n) = last ∧
      ∀ j, i < j → j ≤ i+k*n → Estimate den num err ps.prod off j := by
  induction k generalizing i with
  | zero =>
    rw [scan, beq_iff_eq] at ok
    simpa [ok] using (show upto ps.prod off i = last ∧
      ∀ j, i < j → j ≤ i → Estimate den num err ps.prod off j from
        ⟨ok,fun _ a b => (not_lt_of_ge b a).elim⟩)
  | succ k ih =>
    rw [scan, count_eq hp, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨low,upp,hcnt,hline⟩,page⟩,rest⟩ := ok
    let C := blocks 64 ps.prod (off+64*i)
    have htot : total C n < 2^64-1 := by
      have h := total_cap (n:=n) (fun t _ => blocks_le 64 ps.prod (off+64*i) t)
      rw [Nat.mul_comm n 64] at h
      exact h.trans_lt hn
    have mod : Nat.mod (packed 64 n C) ((1 <<< 64)-1) = total C n := by
      rw [Nat.one_shiftLeft, show Nat.mod (packed 64 n C) (2^64-1) =
        Nat.mod (total C n) (2^64-1) from word_mod 64 n C]
      exact Nat.mod_eq_of_lt htot
    dsimp only [C] at mod
    rw [mod, ← upto_add] at rest
    rw [show i+k.succ*n = i+n+k*n by rw [Nat.succ_mul]; omega]
    refine ⟨(ih rest).1, ?_⟩
    intro j hj hu
    by_cases t : i+n < j
    · exact (ih rest).2 j t hu
    let m := j-i-1
    have hm : m < n := by dsimp [m]; omega
    have hpos : j=i+(m+1) := by dsimp [m]; omega
    have ⟨l,u⟩ := pageOK_sound hline hcnt hn page hm
    have before := Nat.sub_add_cancel low
    have after := Nat.sub_add_cancel upp
    rw [Estimate,hpos,upto_add,Nat.mul_add num,Nat.mul_add den]
    unfold cumulative at l u
    omega

theorem batch_sound {P : Plan} {q a : ℕ} (hp : ∀ p ∈ P.ps, p.Prime)
    (full : Batch P q 0 (q*P.runs)) (ha : a < q) (hc : a.Coprime q)
    (j : ℕ) (hj : j ≤ P.runs*P.pages*width) :
    Estimate P.den P.num (level q) P.ps.prod (P.off q a) j := by
  have byRuns (k : ℕ) (hk : k ≤ P.runs) :
      upto P.ps.prod (P.off q a) (k*P.pages*width) = P.boundary a k ∧
        ∀ u ≤ k*P.pages*width, Estimate P.den P.num (level q) P.ps.prod (P.off q a) u := by
    induction k with
    | zero =>
      constructor
      · simp [upto, total, Plan.boundary]
      · intro u hu
        obtain rfl : u=0 := by simp at hu; exact hu
        simp [Estimate,upto,total]
    | succ k ih =>
      obtain ⟨atK,before⟩ := ih (Nat.le_of_succ_le hk)
      have ok := one_run full ha hc hk
      rw [← atK] at ok
      have current := scan_sound hp (by decide) ok
      rw [Nat.succ_mul, Nat.add_mul]
      refine ⟨current.1, ?_⟩
      intro u hu
      rcases le_or_gt u (k*P.pages*width) with h | h
      · exact before u h
      · exact current.2 u h hu
  exact (byRuns P.runs le_rfl).2 j hj

end QuadAP.Words
