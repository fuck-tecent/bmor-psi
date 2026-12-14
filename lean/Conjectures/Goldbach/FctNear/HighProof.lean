import Conjectures.Goldbach.FctNear.High
import Conjectures.Goldbach.FctNear.Proof
namespace FctNearCheck

theorem hash_ok {m x : ℕ} {xs : List ℕ} (h : x ∈ xs) :
    (hash m xs).testBit (x % m) = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [hash,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · left; simp [Nat.shiftLeft_eq]
    exact .inr (ih h)

theorem fold_ok {i k j n : ℕ} (hi : i < stride*j) (hj : j ≤ 2^k)
    (h : n.testBit i = true) : (foldBits k j n).testBit (i % stride) = true := by
  induction k generalizing i j n with
  | zero =>
    have hlt : i < stride := by unfold stride at *; norm_num at hj; omega
    rwa [foldBits,Nat.mod_eq_of_lt hlt]
  | succ k ih =>
    rw [foldBits]
    let half := (j+1)/2
    have hhalf : half ≤ 2^k := by rw [pow_succ] at hj; unfold half; omega
    by_cases ht : i < stride*half
    · exact ih ht hhalf (by rw [Nat.testBit_or,h,Bool.true_or])
    have hh : i - stride*half < stride*half := by unfold half stride at *; omega
    have heq : (i-stride*half) % stride = i % stride := by
      conv_rhs => rw [← Nat.sub_add_cancel (le_of_not_gt ht),Nat.add_mul_mod_self_left]
    rw [← heq]
    apply ih hh hhalf
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.add_sub_of_le (le_of_not_gt ht),
      h,Bool.or_true]

theorem highRow_ok {x y j : ℕ} (hj : 0 < j) (hj' : j ≤ 32)
    (hy : y ∈ pool 5) (hz : x+y ∈ newSums) :
    (highRow x j).testBit (y % stride) = true := by
  let m := stride*j
  have hm := Nat.mul_pos (show 0 < stride by decide) hj
  have hy' := Nat.mod_lt y hm
  have hx' := Nat.mod_lt x hm
  rw [← Nat.mod_mod_of_dvd y (Nat.dvd_mul_right stride j)]
  apply fold_ok hy' hj'
  rw [Nat.testBit_and, hash_ok hy, Bool.true_and,Nat.testBit_shiftRight]
  have hit := @double_ok (hash m newSums) 1 m (x % m + y % m)
    (by unfold m; omega) (by rw [Nat.mul_one,← Nat.add_mod]; exact hash_ok hz)
  simpa only [Nat.mul_one] using hit

theorem high_no_odd {x y : ℕ} (hx : x ∈ pool 5) (hy : y ∈ pool 5) (hz : x+y ∈ newSums)
    (hc : x.Coprime y) (ho : x % 2 ≠ 0) : False := by
  have hh : (highMask x).testBit (y % stride) = true := by
    have hm := Nat.mod_lt y (show 0 < stride by decide)
    simp only [highMask,Nat.testBit_and,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,decide_eq_true hm,Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨trivial,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩ <;> exact highRow_ok (by decide) (by decide) hy hz
  have hn : highMask x ≠ 0 := by intro he; simp [he] at hh
  have he := List.all_eq_true.mp high_ok x hx
  simp only [highCheck,beq_iff_eq,Bool.or_eq_true,ho,hn,false_or] at he
  have hh' := List.all_eq_true.mp he y hy
  simp [hh,cg_true hc] at hh'

theorem high_no {x y : ℕ} (hx : x ∈ pool 5) (hy : y ∈ pool 5) (hz : x+y ∈ newSums)
    (hc : x.Coprime y) : False := by
  by_cases h : x % 2 = 0
  · have hy' : y % 2 ≠ 0 := by
      intro ht
      have he := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero ht)
      rw [hc.gcd_eq_one] at he
      exact (by decide : ¬ 2 ∣ 1) he
    exact high_no_odd hy hx (by rwa [Nat.add_comm]) hc.symm hy'
  exact high_no_odd hx hy hz hc h
