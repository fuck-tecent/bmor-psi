import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuClosePairDefs
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealGrid
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-!
SPDX-License-Identifier: Apache-2.0

Grid form of Buchstab's identity.  On one cell there are X distinct
prime divisors.  Removing X is a lower bound for the loss of survivors
with the sign reversed.  The error X(X-1) for the other direction is
carried by a pair of distinct primes in that cell.
-/
noncomputable section
namespace WuChen.Peel
open Finset Mesh WangSieve Dyadic2k.RI
open scoped Classical

def I (N m : ℕ) (z : ℝ) : ℝ :=
  sieveSetIndicator (primeSet z N) m

def X (n N m i : ℕ) : ℝ := hits (band (bot n i) (top n i) N) m

def pair (n N m i : ℕ) : ℝ := X n N m i * (X n N m i - 1)

def penalty (n N m : ℕ) : ℝ :=
  I N m h * ∑ i ∈ cells n h a, pair n N m i

variable {n N m i : ℕ} {l u z : ℝ}

theorem I_nn (N m : ℕ) (z : ℝ) : 0 ≤ I N m z := by
  unfold I sieveSetIndicator
  split <;> norm_num

theorem I_mono (hN : 1 ≤ N) (hl : l ≤ u) (m : ℕ) : I N m u ≤ I N m l := by
  unfold I sieveSetIndicator
  split
  · rename_i h
    rw [ite_eq_left (show ∀ p ∈ primeSet l N, ¬ p ∣ m from
      fun p hp => h p (primeSet_mono hN hl hp))]
  split <;> norm_num

theorem X_nn (n N m i : ℕ) : 0 ≤ X n N m i := Nat.cast_nonneg _

theorem pair_nn (n N m i : ℕ) : 0 ≤ pair n N m i := by
  unfold pair
  by_cases he : X n N m i = 0
  · rw [he,zero_mul]
  have hp : 1 ≤ X n N m i := by
    unfold X hits at *
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp he)
  exact mul_nonneg (X_nn ..) (sub_nonneg.mpr hp)

theorem penalty_nn (n N m : ℕ) : 0 ≤ penalty n N m :=
  mul_nonneg (I_nn ..) (sum_nonneg fun i _ => pair_nn n N m i)

theorem telescope (hl : Edge n l) (hu : Edge n u)
    (h₀ : 0 ≤ l) (hlu : l ≤ u) (h₁ : u ≤ 1) (f : ℝ → ℝ) :
    (∑ i ∈ cells n l u, (f (top n i) - f (bot n i))) = f u - f l := by
  obtain ⟨r,rfl⟩ := hl
  obtain ⟨s,rfl⟩ := hu
  have hrs := (top_strict n).le_iff_le.mp hlu
  have he : cells n (top n r) (top n s) = Finset.Ioc r s := by
    ext i
    rw [mem_cells_iff h₀ h₁,Finset.mem_Ioc,(top_strict n).lt_iff_lt,(top_strict n).le_iff_le]
  rw [he]
  clear hlu h₁ he
  induction s, hrs using Nat.le_induction with
  | base => simp
  | succ s hrs ih =>
    have hq : Finset.Ioc r (s+1) = insert (s+1) (Finset.Ioc r s) := by
      ext i
      simp only [Finset.mem_Ioc,mem_insert]
      omega
    rw [hq,sum_insert (by simp),bot_succ,ih]
    ring

theorem hits_sub (hN : 1 ≤ N) (hlu : l ≤ u) (m : ℕ) :
    hits (band l u N) m = hits (primeSet u N) m - hits (primeSet l N) m := by
  have he : (band l u N).filter (fun q => q ∣ m) =
      (primeSet u N).filter (fun q => q ∣ m) \ (primeSet l N).filter (fun q => q ∣ m) := by
    ext p
    simp only [mem_filter,band,mem_sdiff]
    tauto
  have hs := filter_subset_filter (fun q => q ∣ m) (primeSet_mono hN hlu)
  unfold hits
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

theorem sum_X (hN : 1 ≤ N) (hl : Edge n l) (hu : Edge n u)
    (h₀ : 0 ≤ l) (hlu : l ≤ u) (h₁ : u ≤ 1) (m : ℕ) :
    ∑ i ∈ cells n l u, X n N m i = hits (band l u N) m := by
  rw [hits_sub hN hlu]
  refine (sum_congr rfl ?_).trans (telescope hl hu h₀ hlu h₁ (fun x => hits (primeSet x N) m))
  exact fun i _ => hits_sub hN (bot_lt n i).le m

theorem incident (hN : 1 ≤ N) (hle : h ≤ bot n i) (m : ℕ) :
    -(X n N m i * I N m (bot n i)) ≤ I N m (top n i) - I N m (bot n i) ∧
    I N m (top n i) - I N m (bot n i) ≤
      -(X n N m i * I N m (bot n i)) + I N m h * pair n N m i := by
  let S := (band (bot n i) (top n i) N).filter (fun p => p ∣ m)
  have hx : X n N m i = (S.card:ℝ) := rfl
  by_cases hs : S.Nonempty
  · obtain ⟨p,hp⟩ := hs
    have hsize : 1 ≤ X n N m i := by
      rw [hx]
      exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨p,hp⟩))
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    have htop : I N m (top n i) = 0 := by
      unfold I sieveSetIndicator
      exact ite_eq_right fun hu => hu p (mem_sdiff.mp hm).1 hd
    rw [htop]
    have hn := I_nn N m (bot n i)
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hsize hn]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (I_mono hN hle m) (pair_nn n N m i)))
    unfold pair
    linarith only [mul_nonneg hn (sq_nonneg (X n N m i - 1))]
  have hzero : X n N m i = 0 := by rw [hx,not_nonempty_iff_eq_empty.mp hs];simp
  have heq : I N m (top n i) = I N m (bot n i) := by
    apply le_antisymm (I_mono hN (bot_lt n i).le m)
    unfold I sieveSetIndicator
    split
    · rename_i hbot
      have ht : ∀ q ∈ primeSet (top n i) N, ¬ q ∣ m := by
        intro q hq hd
        by_cases hh : q ∈ primeSet (bot n i) N
        · exact hbot q hh hd
        exact hs ⟨q,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,hh⟩,hd⟩⟩
      rw [ite_eq_left ht]
    split <;> norm_num
  simp [heq,pair,hzero]

theorem negative (hN : 1 ≤ N) (he : Edge n z) (hz : h ≤ z) (hu : z ≤ 1) (m : ℕ) :
    -I N m z ≤ -I N m h + ∑ i ∈ cells n h z, X n N m i * I N m (bot n i) := by
  have hs := sum_le_sum (s := cells n h z) (fun i hi =>
    (incident hN (bot_ge (edge_h n) hi) m).1)
  rw [sum_neg_distrib,telescope (edge_h n) he h_pos.le hz hu] at hs
  linarith only [hs]

theorem positive (hN : 1 ≤ N) (n m : ℕ) (hu : u ≤ a) (huz : u ≤ z) (hz : h ≤ z) :
    I N m z ≤ I N m h + (∑ i ∈ cells n h u, X n N m i * (-I N m (bot n i))) +
      penalty n N m := by
  by_cases hlu : h ≤ u
  · obtain ⟨v,_,hvu,_,ht⟩ := Ideal.grid_tel (edge_h n) h_pos.le hlu (hu.trans a_one.le)
    have hs := sum_le_sum (s := cells n h u) (fun i hi =>
      (incident hN (bot_ge (edge_h n) hi) m).2)
    rw [ht (I N m),sum_add_distrib,← mul_sum] at hs
    have hd : cells n h u ⊆ cells n h a := fun i hi =>
      mem_cells.mpr ⟨(mem_cells.mp hi).1,(mem_cells.mp hi).2.1,(mem_cells.mp hi).2.2.1,
        (mem_cells.mp hi).2.2.2.trans hu⟩
    have hh : I N m h * ∑ i ∈ cells n h u, pair n N m i ≤ penalty n N m :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hd
        (fun i _ _ => pair_nn n N m i)) (I_nn ..)
    simp only [mul_neg]
    linarith only [hs,hh,I_mono hN (hvu.trans huz) m]
  have he : cells n h u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hlu ((mem_cells.mp hi).2.2.1.le.trans (mem_cells.mp hi).2.2.2)
  rw [he,sum_empty,add_zero]
  exact (I_mono hN hz m).trans (le_add_of_nonneg_right (penalty_nn ..))

end WuChen.Peel
end
