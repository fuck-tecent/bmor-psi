import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitPairTotal

/-! Sparse exceptional pairs for the short variables, including the diagonal. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


open MeanSum
variable {b : ℕ}

private theorem monotone_diff {B t : ℝ} (hb : 0 ≤ B) (ht : 0 < t) :
    B/(t+1)^2 ≤ -B/(t+1) - -B/t := by
  field_simp
  linarith only [hb]

private theorem term_count {A : Finset ℕ} (hA : A ⊆ Icc 1 N) {i : ℕ} (hi : 0 < i) :
    (∑ n ∈ A, if (i+1)^2 ∣ n then (1:ℝ) else 0) ≤ -(N:ℝ)/(↑(i+1:ℕ):ℝ) - (-(N:ℝ)/i) := by
  have h := multiples_sum hA (show 0 < (i+1)^2 by positivity)
  rw [← sum_filter]
  calc
    _ ≤ (N:ℝ)/((i:ℝ)+1)^2 := by
      rw [le_div_iff₀ (by positivity),sum_mul]
      simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,one_mul] using h
    _ ≤ _ := by
      rw [Nat.cast_add,Nat.cast_one]
      exact monotone_diff (by positivity) (by positivity)

private theorem floor_tail {T : ℝ} (ht : 1 ≤ T) (hT : T ≤ N) :
    (∑ i ∈ Ico ⌊T⌋₊ N, (-(N:ℝ)/(↑(i+1:ℕ):ℝ) - (-(N:ℝ)/i))) ≤ 2*(N:ℝ)/T := by
  have hi : 0 < ⌊T⌋₊ := Nat.floor_pos.mpr ht
  have hu : ⌊T⌋₊ ≤ N := Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans hT)
  rw [sum_Ico_sub (fun i : ℕ => -(N:ℝ)/i) hu]
  have hm : T ≤ 2*(⌊T⌋₊:ℝ) := by
    have h := Nat.lt_succ_floor T
    rw [Nat.cast_succ] at h
    have h1 : 1 ≤ (⌊T⌋₊:ℝ) := by exact_mod_cast hi
    linarith
  rw [neg_div,neg_div,sub_neg_eq_add]
  calc
    _ ≤ (N:ℝ)/⌊T⌋₊ := add_le_of_nonpos_left (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_comm 2 (N:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
def failed (x n : ℕ) : ℝ := if clear x n then 0 else 1

theorem failed_nonneg : 0 ≤ failed x n := by unfold failed; split <;> norm_num

private theorem fail_charge {T : ℝ} (hT : 1 ≤ T) (hn : n ∈ Icc 1 N) :
    (if (∀ v : ℕ, v^2 ∣ n → (v:ℝ) ≤ T) then (0:ℝ) else 1) ≤ ∑ i ∈ Ico ⌊T⌋₊ N, if (i+1)^2 ∣ n then (1:ℝ) else 0 := by
  have hpos : ∀ i ∈ Ico ⌊T⌋₊ N, (0:ℝ) ≤ if (i+1)^2 ∣ n then 1 else 0 :=
    fun _ _ => by split <;> norm_num
  split
  · exact sum_nonneg hpos
  next h =>
    push Not at h
    obtain ⟨v,hv,ht⟩ := h
    have h1 : ⌊T⌋₊ < v := Nat.floor_lt (zero_le_one.trans hT) |>.mpr ht
    have h2 := (Nat.le_self_pow (by decide : 2 ≠ 0) v).trans
      ((Nat.le_of_dvd (mem_Icc.mp hn).1 hv).trans (mem_Icc.mp hn).2)
    have hi : v-1 ∈ Ico ⌊T⌋₊ N := mem_Ico.mpr (by omega)
    have hh := single_le_sum hpos hi
    rw [show v-1+1=v by omega,ite_eq_left hv] at hh
    exact hh

theorem fail_count (p : Pad x M N Q c b a) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (∑ n ∈ A, failed x n) ≤ 2 * N / W x := by
  unfold failed clear
  have hT := le_trans (by norm_num : (1:ℝ) ≤ 100) p.wlo
  refine (sum_le_sum fun n hn => fail_charge hT (hA hn)).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (floor_tail hT (W_le p.box))
  exact sum_le_sum fun _ hi => term_count hA (lt_of_lt_of_le (Nat.floor_pos.mpr hT)
    (mem_Ico.mp hi).1)

theorem gcd_count (p : Pad x M N Q c b a) (hn : Short N c a n)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (∑ m ∈ A, (n.gcd m:ℝ)) ≤ L x * N := by
  have h0 : 0 < n := lt_of_lt_of_le (by decide) (p.nlarge hn)
  have hux : N ≤ x := (Nat.le_mul_of_pos_left _ p.box.hm).trans p.box.hi
  have hτ := p.tau _ (hn.hi.trans (hux.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _)))
  refine le_trans ?_ ((common_sum hA h0 0).trans (mul_le_mul_of_nonneg_right hτ (by positivity)))
  refine sum_le_sum fun m _ => ?_
  have hg := Nat.gcd_pos_of_pos_left m h0
  exact single_le_sum (f:=fun e : ℕ => (e : ℝ)) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hg.ne'⟩,hg⟩)

end Frame

end TDAP.Complete
end
