import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.MertensCore

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open WeightedTorusJets.Mertens

def ssRem (c : ℤ) (p : ℕ) :=
  |ssG c p - 1 / (p : ℝ)| + |Real.log ((1 - ssG c p)⁻¹) - 1 / (p : ℝ)|

lemma ssRem_nn (c : ℤ) (p : ℕ) : 0 ≤ ssRem c p :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _))

set_option maxHeartbeats 600000 in
lemma ssRem_est {c : ℤ} (hc : c ≠ 0) {p : ℕ} (hp : p.Prime)
    (hl : 16 ≤ p) (hh : c.natAbs < p) :
    ssRem c p ≤ 40 * (1 / (p : ℝ)^2) := by
  have h := ssG_est hc hp (by omega) hh
  have h0 : (16 : ℝ) ≤ p := by exact_mod_cast hl
  have hx : (0 : ℝ) < p := by linarith
  have ha : ssG c p ≤ 2 / (p : ℝ) := by
    have hs : 16 * (1 / (p : ℝ)^2) ≤ 1 / (p : ℝ) := by field_simp; linarith
    rw [show 2/(p:ℝ) = 1/(p:ℝ) + 1/(p:ℝ) by ring]
    linarith [(abs_le.mp h).2]
  have hb : 1/2 ≤ 1 - ssG c p := by
    have hh : 2 / (p : ℝ) ≤ 1/2 := by field_simp; linarith
    linarith
  have hp' : 0 < 1 - ssG c p := by linarith
  have he : 0 ≤ Real.log ((1 - ssG c p)⁻¹) - ssG c p ∧
      Real.log ((1 - ssG c p)⁻¹) - ssG c p ≤ 8 * (1 / (p : ℝ)^2) := by
    constructor
    · rw [Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hp']
    · refine (sub_le_sub (Real.log_le_sub_one_of_pos (inv_pos.mpr hp')) (le_refl (ssG c p))).trans ?_
      rw [show (1 - ssG c p)⁻¹ - 1 - ssG c p = ssG c p ^ 2 / (1 - ssG c p) by field_simp; ring]
      calc
        _ ≤ (2 / (p : ℝ))^2 / (1/2) := by have := (ssG_mem c hp).1; gcongr
        _ = _ := by field_simp; ring
  unfold ssRem
  rw [abs_le] at h
  rw [show (40 : ℝ) * (1 / (p : ℝ)^2) =
     16 * (1 / (p : ℝ)^2) + 24 * (1 / (p : ℝ)^2) by ring]
  exact add_le_add (abs_le.mpr h) (abs_le.mpr ⟨by linarith, by linarith⟩)

def ssErr (c : ℤ) (p : ℕ) := if p.Prime then ssRem c p * Real.log p else 0

lemma ssErr_nn (c : ℤ) (p : ℕ) : 0 ≤ ssErr c p := by
  unfold ssErr
  split
  · exact mul_nonneg (ssRem_nn c p) (Real.log_natCast_nonneg p)
  · exact le_rfl

lemma ssErr_sum {c : ℤ} (hc : c ≠ 0) : Summable (ssErr c) := by
  refine (E₁.summable.mul_left 40).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 16, eventually_gt_atTop c.natAbs] with p hl hh
  rw [Real.norm_eq_abs, abs_of_nonneg (ssErr_nn c p)]
  by_cases hp : p.Prime
  swap
  · simp [ssErr, hp]
  rw [ssErr, ite_eq_left hp, ite_eq_left hp]
  have h0 : (16 : ℝ) ≤ p := by exact_mod_cast hl
  have hx : (0 : ℝ) < p := by linarith
  have hy : 0 < (p : ℝ)-1 := by linarith
  refine (mul_le_mul_of_nonneg_right (ssRem_est hc hp hl hh) (Real.log_natCast_nonneg p)).trans ?_
  rw [mul_assoc, one_div, inv_mul_eq_div]
  gcongr
  nlinarith

def ssC (c : ℤ) := ∑' p : ℕ, ssErr c p

lemma ssC_nn (c : ℤ) : 0 ≤ ssC c := tsum_nonneg (ssErr_nn c)

lemma ssRem_log {c : ℤ} (hc : c ≠ 0) {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, ssRem c p * Real.log p) ≤ ssC c := by
  refine le_trans (le_of_eq ?_) ((ssErr_sum hc).sum_le_tsum S fun p _ => ssErr_nn c p)
  exact sum_congr rfl fun p h => (ite_eq_left (hs p h)).symm

lemma ssRem_sum {c : ℤ} (hc : c ≠ 0) {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {u : ℝ} (hu : 1 < u) (hp : ∀ p ∈ S, u ≤ (p : ℝ)) :
    (∑ p ∈ S, ssRem c p) ≤ ssC c / Real.log u := by
  rw [le_div_iff₀ (Real.log_pos hu), sum_mul]
  exact le_trans (sum_le_sum fun p h => mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) (hp p h)) (ssRem_nn c p)) (ssRem_log hc hs)

open ChenMertens

lemma ssRecip_diff {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) {u v : ℝ}
    (hu : 2 ≤ u) (huv : u ≤ v) (hu' : ∀ p ∈ S, u ≤ (p : ℝ)) (hv' : ∀ p ∈ S, (p : ℝ) ≤ v) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ Real.log (Real.log v) - Real.log (Real.log u) +
      (2*mertensC+1)/Real.log u := by
  have he : (∑ p ∈ S, 1 / (p : ℝ)) + primeRecipSumLt u ≤ primeRecipSum v := by
    unfold primeRecipSumLt primeRecipSum
    rw [← sum_union (show Disjoint S ((range ⌈u⌉₊).filter Nat.Prime) by
      refine disjoint_left.mpr fun p hp hp' => ?_
      exact (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp').1)).not_ge (hu' p hp))]
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro p hp
    rw [mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by linarith : 0 ≤ v)]
    rcases mem_union.mp hp with h | h
    · exact ⟨hv' p h, hs p h⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact ⟨(Nat.lt_ceil.mp (mem_range.mp h1)).le.trans huv, h2⟩
  have hle : mertensC / Real.log v ≤ mertensC / Real.log u :=
    div_le_div_of_nonneg_left mertensC_pos.le (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) huv)
  have he' : (2*mertensC+1)/Real.log u = mertensC/Real.log u + (mertensC+1)/Real.log u := by ring
  linarith [(abs_le.mp (mertens_reciprocal_sum_lt hu)).1,
    (abs_le.mp (mertens_reciprocal_sum_explicit (hu.trans huv))).2]

lemma ssExpBound {D : ℝ} (hd : 0 ≤ D) {u : ℝ} (hu : 2 ≤ u) :
    Real.exp (D / Real.log u) ≤ 1 + (D * Real.exp (D / Real.log 2)) / Real.log u := by
  have hu' : 0 < Real.log u := Real.log_pos (by linarith)
  have ht := Real.add_one_le_exp (-(D / Real.log u))
  have hle := Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hd (Real.log_pos one_lt_two)
      (Real.log_le_log (by norm_num) hu))
  have h := mul_le_mul_of_nonneg_right ht (Real.exp_pos (D / Real.log u)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left hle (div_nonneg hd hu'.le)
  rw [mul_div_right_comm]
  nlinarith

def ssDlog (c : ℤ) := 2*mertensC+1 + ssC c

def ssMert (c : ℤ) := 1 + ssDlog c * Real.exp (ssDlog c / Real.log 2)

lemma ssDlog_pos (c : ℤ) : 0 < ssDlog c := by
  unfold ssDlog
  linarith [mertensC_pos, ssC_nn c]

lemma ssMert_ge (c : ℤ) : 1 ≤ ssMert c :=
  le_add_of_nonneg_right (mul_nonneg (ssDlog_pos c).le (Real.exp_pos _).le)

set_option maxHeartbeats 600000 in
lemma ssMert_bound {c : ℤ} (hc : c ≠ 0) {P : Finset ℕ} (hs : ∀ p ∈ P, Nat.Prime p)
    (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    (∏ p ∈ P with u ≤ ((p:ℕ):ℝ) ∧ (p:ℝ) ≤ v, (1 - ssG c p)⁻¹) ≤
      Real.log v / Real.log u * (1 + ssMert c / Real.log u) := by
  let S := P.filter fun p : ℕ => u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v
  have hS (p) (hp : p ∈ S) := hs p (mem_filter.mp hp).1
  have hL (p) (hp : p ∈ S) : u ≤ (p:ℝ) := (mem_filter.mp hp).2.1
  have hU (p) (hp : p ∈ S) : (p:ℝ) ≤ v := (mem_filter.mp hp).2.2
  have hl := Real.log_pos (show 1 < u by linarith)
  have hr := Real.log_pos (show 1 < v by linarith)
  have hpos (p) (hp : p ∈ S) : 0 < (1 - ssG c p)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (ssG_mem c (hS p hp)).2)
  change (∏ p ∈ S, (1 - ssG c p)⁻¹) ≤ _
  rw [← Real.exp_log (prod_pos hpos), Real.log_prod (fun p hp => (hpos p hp).ne')]
  calc
    _ ≤ Real.exp (Real.log (Real.log v) - Real.log (Real.log u) + ssDlog c / Real.log u) := by
      apply Real.exp_le_exp.mpr
      have he : (∑ p ∈ S, Real.log ((1 - ssG c p)⁻¹)) ≤ ∑ p ∈ S, (1 / (p:ℝ) + ssRem c p) := by
        refine sum_le_sum ?_
        intro p _
        unfold ssRem
        linarith [abs_nonneg (ssG c p - 1/(p:ℝ)), le_abs_self (Real.log ((1 - ssG c p)⁻¹) - 1/(p:ℝ))]
      rw [sum_add_distrib] at he
      rw [ssDlog, add_div, ← add_assoc]
      exact he.trans (add_le_add (ssRecip_diff hS hu huv hL hU)
        (ssRem_sum hc hS (by linarith) hL))
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hr, Real.exp_log hl]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr.le hl.le)
      exact (ssExpBound (ssDlog_pos c).le hu).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le))

lemma ssG_log_bound {c : ℤ} (hc : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ z) →
      (∑ p ∈ S, ssG c p * Real.log p) ≤ Real.log z + C := by
  obtain ⟨A,hA,ha⟩ := prime_log_div_bounded_error
  refine ⟨A + ssC c, add_pos_of_pos_of_nonneg hA (ssC_nn _), ?_⟩
  intro z hz S hS
  have hsub : S ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE]
    have := hS p hp
    exact (by have := Nat.le_floor this.2; tauto)
  calc
    _ ≤ ∑ p ∈ S, (Real.log p / p + ssRem c p * Real.log p) := by
      refine sum_le_sum fun p _ => ?_
      have h : ssG c p ≤ 1/(p:ℝ) + ssRem c p := by
        unfold ssRem
        linarith [abs_nonneg (Real.log ((1 - ssG c p)⁻¹) - 1 / (p : ℝ)),
          le_abs_self (ssG c p - 1/(p:ℝ))]
      refine (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)).trans_eq ?_
      ring
    _ ≤ (∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / p) + ssC c := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg _) (by positivity)) (ssRem_log hc fun p hp => (hS p hp).1)
    _ ≤ _ := by linarith [(abs_le.mp (ha z hz)).2]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
