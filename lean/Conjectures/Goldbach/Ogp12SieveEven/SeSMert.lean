import Conjectures.Goldbach.Ogp12SieveEven.SeSLocal
import Conjectures.Goldbach.Ogp12SieveShift.SsMertens

/- Uniform version of the sieve product and logarithmic sum bounds in
   Conjectures.Goldbach.Ogp12SieveShift.SsMertens. For a coprime
   residue, use its least nonnegative representative in ssRem_est.
   If the residue is not coprime the local weight vanishes. -/
namespace Conjectures.Goldbach.Ogp12SieveEven_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
noncomputable section

open WeightedTorusJets.Mertens

def seUpperRem (p : ℕ) : ℝ :=
  if p < 16 then ∑ a ∈ range p, ssRem a p else 40 * (1 / (p:ℝ)^2)

lemma seUpperRem_nn (p : ℕ) : 0 ≤ seUpperRem p := by
  unfold seUpperRem
  split
  · exact sum_nonneg fun a _ => ssRem_nn a p
  · positivity

lemma seUpperRem_bound {c : ℤ} {p : ℕ} (hp : p.Prime) (hcop : (ssRes c p).Coprime p) :
    ssRem c p ≤ seUpperRem p := by
  have hlt := ssRes_lt c hp.pos
  have he : ssRes (ssRes c p) p = ssRes c p := by
    rw [ssRes, Int.emod_eq_of_lt (by positivity)
      (show (ssRes c p:ℤ) < p by exact_mod_cast hlt), Int.toNat_natCast]
  have heq : ssRem (ssRes c p) p = ssRem c p := by
    simp only [ssRem, ssG, he]
  rw [← heq, seUpperRem]
  split
  · exact single_le_sum (f := fun a : ℕ => ssRem a p)
      (fun a _ => ssRem_nn a p) (mem_range.mpr hlt)
  next h =>
    have hn : ssRes c p ≠ 0 := by
      intro hz
      rw [hz,Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    apply ssRem_est (by exact_mod_cast hn : (ssRes c p:ℤ) ≠ 0) hp (le_of_not_gt h)
    simpa using hlt

lemma seUpperRem_ctrl (c : ℤ) {p : ℕ} (hp : p.Prime) :
    ssG c p ≤ 1/(p:ℝ) + seUpperRem p ∧
    Real.log ((1 - ssG c p)⁻¹) ≤ 1/(p:ℝ) + seUpperRem p := by
  by_cases h : (ssRes c p).Coprime p
  · have hr := seUpperRem_bound hp h
    unfold ssRem at hr
    constructor
    · linarith only [hr, abs_nonneg (Real.log ((1 - ssG c p)⁻¹) - 1 / (p:ℝ)),
        le_abs_self (ssG c p - 1/(p:ℝ))]
    · linarith only [hr, abs_nonneg (ssG c p - 1/(p:ℝ)),
        le_abs_self (Real.log ((1 - ssG c p)⁻¹) - 1 / (p:ℝ))]
  · have hr := add_nonneg (by positivity : 0 ≤ 1/(p:ℝ)) (seUpperRem_nn p)
    rw [seG_zero h, sub_zero, inv_one, Real.log_one]
    exact ⟨hr,hr⟩

def seUpperErr (p : ℕ) := if p.Prime then seUpperRem p * Real.log p else 0

lemma seUpperErr_nn (p : ℕ) : 0 ≤ seUpperErr p := by
  unfold seUpperErr
  split
  · exact mul_nonneg (seUpperRem_nn p) (Real.log_natCast_nonneg p)
  · exact le_rfl

lemma seUpperErr_sum : Summable seUpperErr := by
  refine (E₁.summable.mul_left 40).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 16] with p hl
  rw [Real.norm_eq_abs,abs_of_nonneg (seUpperErr_nn p)]
  by_cases hp : p.Prime
  swap
  · simp [seUpperErr,hp]
  rw [seUpperErr, ite_eq_left hp, ite_eq_left hp, seUpperRem, ite_eq_right (not_lt.mpr hl)]
  have h0 : (16 : ℝ) ≤ p := by exact_mod_cast hl
  have hx : (0 : ℝ) < p := by linarith
  have hy : 0 < (p : ℝ)-1 := by linarith
  rw [mul_assoc, one_div, inv_mul_eq_div]
  gcongr
  nlinarith

def seUpperC := ∑' p : ℕ, seUpperErr p

lemma seUpperC_nn : 0 ≤ seUpperC := tsum_nonneg seUpperErr_nn

lemma seUpperRem_log {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, seUpperRem p * Real.log p) ≤ seUpperC := by
  refine le_trans (le_of_eq ?_) (seUpperErr_sum.sum_le_tsum S fun p _ => seUpperErr_nn p)
  exact sum_congr rfl fun p h => (ite_eq_left (hs p h)).symm

lemma seUpperRem_sum {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    {u : ℝ} (hu : 1 < u) (hp : ∀ p ∈ S, u ≤ (p : ℝ)) :
    (∑ p ∈ S, seUpperRem p) ≤ seUpperC / Real.log u := by
  rw [le_div_iff₀ (Real.log_pos hu), sum_mul]
  exact le_trans (sum_le_sum fun p h => mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith) (hp p h)) (seUpperRem_nn p)) (seUpperRem_log hs)

open ChenMertens

def seUpperD := 2*mertensC+1 + seUpperC

def seMert := 1 + seUpperD * Real.exp (seUpperD / Real.log 2)

lemma seUpperD_pos : 0 < seUpperD := by
  unfold seUpperD
  linarith [mertensC_pos, seUpperC_nn]

lemma seMert_ge : 1 ≤ seMert :=
  le_add_of_nonneg_right (mul_nonneg seUpperD_pos.le (Real.exp_pos _).le)

set_option maxHeartbeats 600000 in
lemma seMert_bound (c : ℤ) {P : Finset ℕ} (hs : ∀ p ∈ P, Nat.Prime p)
    (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    (∏ p ∈ P with u ≤ ((p:ℕ):ℝ) ∧ (p:ℝ) ≤ v, (1 - ssG c p)⁻¹) ≤
      Real.log v / Real.log u * (1 + seMert / Real.log u) := by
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
    _ ≤ Real.exp (Real.log (Real.log v) - Real.log (Real.log u) + seUpperD / Real.log u) := by
      apply Real.exp_le_exp.mpr
      have he : (∑ p ∈ S, Real.log ((1 - ssG c p)⁻¹)) ≤ ∑ p ∈ S, (1 / (p:ℝ) + seUpperRem p) :=
        sum_le_sum fun p hp => (seUpperRem_ctrl c (hS p hp)).2
      rw [sum_add_distrib] at he
      rw [seUpperD, add_div, ← add_assoc]
      exact he.trans (add_le_add (ssRecip_diff hS hu huv hL hU)
        (seUpperRem_sum hS (by linarith) hL))
    _ ≤ _ := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log hr, Real.exp_log hl]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hr.le hl.le)
      exact (ssExpBound seUpperD_pos.le hu).trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hl.le))

lemma seG_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℤ) (z : ℝ), 1 ≤ z → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ z) →
      (∑ p ∈ S, ssG c p * Real.log p) ≤ Real.log z + C := by
  obtain ⟨A,hA,ha⟩ := prime_log_div_bounded_error
  refine ⟨A + seUpperC, add_pos_of_pos_of_nonneg hA seUpperC_nn, ?_⟩
  intro c z hz S hS
  have hsub : S ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE]
    have := hS p hp
    exact (by have := Nat.le_floor this.2; tauto)
  calc
    _ ≤ ∑ p ∈ S, (Real.log p / p + seUpperRem p * Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      have h := (seUpperRem_ctrl c (hS p hp).1).1
      refine (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)).trans_eq ?_
      ring
    _ ≤ (∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / p) + seUpperC := by
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        div_nonneg (Real.log_natCast_nonneg _) (by positivity)) (seUpperRem_log fun p hp => (hS p hp).1)
    _ ≤ _ := by linarith [(abs_le.mp (ha z hz)).2]

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
