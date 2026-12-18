import Mathlib

namespace LC3
open Finset

def tag (M B x : ℕ) (j : Fin (M/B)) :=
  decide (B < 2 * ((Finset.range B).filter fun i => x.testBit (j.val*B+i) = true).card)

namespace TagAux

def bits (B x : ℕ) := (range B).filter fun i => x.testBit i = true

def center (B r : ℕ) := Icc (B/2-r) (B/2+r)

def bad (B r : ℕ) := (range (2^B)).filter fun x => (bits B x).card ∈ center B r

lemma central_sq (n : ℕ) :
    ((2:ℝ) * n+1) * (n.centralBinom:ℝ)^2 ≤ (16:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>

    have h : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
        2 * (2*(n:ℝ)+1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, pow_succ (16:ℝ) n]
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
    calc
      _ = (2*((n:ℝ)+1)+1) * (((n:ℝ)+1)*((n+1).centralBinom:ℝ))^2 := by ring
      _ ≤ ((n:ℝ)+1)^2 * (((2:ℝ)*n+1) * (n.centralBinom:ℝ)^2 * 16) := by
        rw [h]
        have hz : 0 ≤ 4*(2*(n:ℝ)+1) * (n.centralBinom:ℝ)^2 := by positivity
        linear_combination hz
      _ ≤ _ := by gcongr

lemma central_bound (B : ℕ) :
    (((B+1)/2).centralBinom:ℝ) * Real.sqrt B ≤ 2 * (2:ℝ)^B := by
  let m := (B+1)/2
  have hm : B ≤ 2*m+1 := by unfold m; omega
  have hm' : 2*m ≤ B+1 := by unfold m; omega
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  calc
    _ ≤ (2*(m:ℝ)+1) * (m.centralBinom:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg _)
    _ ≤ 16^m := central_sq m
    _ = ((2:ℝ)^(2*m))^2 := by rw [pow_mul, pow_right_comm ((2:ℝ)^2) m 2]; norm_num
    _ ≤ ((2:ℝ)^(B+1))^2 := by
      gcongr
      norm_num
    _ = _ := by rw [pow_succ (2:ℝ) B, mul_comm]

lemma bits_inj (B : ℕ) : Set.InjOn (bits B) ↑(range (2^B)) := by
  intro x hx y hy h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < B
  · have ht : i ∈ bits B x ↔ i ∈ bits B y := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa only [bits, mem_filter, mem_range, hi, true_and] using ht
  · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt ((mem_range.mp hx).trans_le hl),
      Nat.testBit_eq_false_of_lt ((mem_range.mp hy).trans_le hl)]

lemma bad_count (B r : ℕ) :
    (bad B r).card ≤ (2*r+1) * ((B+1)/2).centralBinom := by
  let A := (center B r).biUnion (fun k => powersetCard k (range B))
  have hk : (bad B r).card ≤ A.card := by
    refine card_le_card_of_injOn (bits B) ?_ ((bits_inj B).mono ?_)
    · intro x hx
      have h := (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨_, h, mem_powersetCard.mpr ⟨filter_subset _ _, rfl⟩⟩
    · exact fun _ hx => (mem_filter.mp hx).1
  have hc : (center B r).card ≤ 2*r+1 := by rw [center,Nat.card_Icc]; omega
  refine hk.trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _k ∈ center B r, ((B+1)/2).centralBinom := by
      refine sum_le_sum (fun k _ => ?_)
      rw [card_powersetCard,card_range]
      exact (Nat.choose_le_choose k (by omega : B ≤ 2*((B+1)/2))).trans
        (Nat.choose_le_centralBinom k _)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc

lemma small_bad (B r : ℕ) (hB : 1 ≤ B) :
    ((bad B r).card:ℝ) ≤ 100*((r:ℝ)+1)*(2:ℝ)^B / Real.sqrt B := by
  rw [le_div_iff₀ (by positivity : 0 < Real.sqrt B)]
  calc
    _ ≤ ((2*(r:ℝ)+1) * (((B+1)/2).centralBinom:ℝ)) * Real.sqrt B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bad_count B r) (Real.sqrt_nonneg _)
    _ ≤ (2*(r:ℝ)+1) * (2 * (2:ℝ)^B) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (central_bound B) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) r]

lemma high_bit {x y r : ℕ} (h : x / 2^r = y / 2^r) {i : ℕ} (hi : r ≤ i) :
    x.testBit i = y.testBit i := by
  have ht := congrArg (fun z : ℕ => z.testBit (i-r)) h
  simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi] using ht

lemma bits_mod (B x : ℕ) : bits B (x % 2^B) = bits B x := by
  refine filter_congr (fun i hi => ?_)
  simp only [Nat.testBit_mod_two_pow, mem_range.mp hi, decide_true, Bool.true_and]

lemma bits_add (B : ℕ) {x y r : ℕ} (h : x / 2^r = y / 2^r) :
    (bits B x).card ≤ (bits B y).card + r := by
  have hs : bits B x ⊆ bits B y ∪ range r := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    by_cases hr : r ≤ i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,(high_bit h hr).symm.trans ht⟩))
    · exact mem_union.mpr (Or.inr (mem_range.mpr (lt_of_not_ge hr)))
  simpa only [card_range] using (card_le_card hs).trans (card_union_le _ _)

lemma bits_majority {x y B r : ℕ} (hg : x % 2^B ∉ bad B r) (h : x / 2^r = y / 2^r) :
    (B < 2 * (bits B x).card) ↔ (B < 2 * (bits B y).card) := by
  have hn : (bits B x).card ∉ center B r := by
    intro hc
    apply hg
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rwa [bits_mod]
  rw [center, mem_Icc] at hn
  have h1 := bits_add B h
  have h2 := bits_add B h.symm
  omega

lemma tag_stable {M B x y r : ℕ} (hr : 2*r ≤ B)
    (hg : x % 2^B ∉ bad B r) (h : x / 2^r = y / 2^r) :
    tag M B x = tag M B y := by
  funext j
  by_cases hz : j.val = 0
  · simp only [tag,hz,zero_mul,zero_add]
    exact decide_eq_decide.mpr (bits_majority hg h)
  · have hj : B ≤ j.val * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero hz)
    have he : ((range B).filter fun i => x.testBit (j.val*B+i) = true) =
        ((range B).filter fun i => y.testBit (j.val*B+i) = true) := by
      refine filter_congr (fun i _ => ?_)
      rw [high_bit h (show r ≤ j.val*B+i by omega)]
    simp only [tag,he]

end TagAux

theorem tag_good (M B r : ℕ) (_hM : B ≤ M) (hB : 1 ≤ B) (hr : 2*r ≤ B) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (2^B) ∧
      (S.card:ℝ) ≤ 100*(r+1)*(2:ℝ)^B / Real.sqrt B ∧
      ∀ x y : ℕ, x < 2^M → y < 2^M → x % 2^B ∉ S → x / 2^r = y / 2^r →
        tag M B x = tag M B y := by
  refine ⟨TagAux.bad B r, filter_subset _ _, TagAux.small_bad B r hB, ?_⟩
  intro x y _ _ hg h
  exact TagAux.tag_stable hr hg h

end LC3
