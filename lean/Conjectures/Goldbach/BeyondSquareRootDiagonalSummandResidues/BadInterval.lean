import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadMajorants
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadCount

/- Fixed-power estimates by a convergent divisor expansion. The slope may itself
vary, in which case its prime factors are charged to a separate moment. -/
namespace GBDiag
noncomputable section
open Finset Filter
open scoped BigOperators

private theorem bad_div_cost {L q : ℕ} (hq : 0 < q) (hm : q ≤ L ^ 16)
    (z : ℝ) (hz : z ≤ (L : ℝ) / q + 1) :
    z * (q:ℝ)^((-31:ℝ)/32) / L ≤ 2 * (q:ℝ)^((-33:ℝ)/32) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by positivity
  have hL : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (by decide)] at hm
    omega
  have hL' : (0:ℝ) < L := by positivity
  have ht : (q:ℝ)^((1:ℝ)/16) ≤ (L:ℝ) := by
    apply (Real.rpow_le_rpow hq0.le (show (q:ℝ) ≤ (L:ℝ)^16 by exact_mod_cast hm)
      (show (0:ℝ) ≤ 1/16 by norm_num)).trans
    rw [← Real.rpow_natCast_mul (by positivity), show (↑(16:ℕ) : ℝ) * (1 / 16) = 1 by norm_num,
      Real.rpow_one]
  have hu : (q:ℝ)^((1:ℝ)/16) ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hq' (by norm_num : (1:ℝ)/16 ≤ 1)).trans
      (Real.rpow_one _).le
  have hx : (L:ℝ) / q * (q:ℝ)^((1:ℝ)/16) ≤ (L:ℝ) := by
    apply (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ (L:ℝ) / q by positivity)).trans
    rw [div_mul_cancel₀ _ hq0.ne']
  have hy : z * (q:ℝ)^((1:ℝ)/16) ≤ 2 * L := by
    apply (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ (q:ℝ)^((1:ℝ)/16))).trans
    rw [add_mul, one_mul]
    linarith
  rw [div_le_iff₀ hL', show (-31:ℝ)/32 = 1/16 + (-33:ℝ)/32 by norm_num,
    Real.rpow_add hq0, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ (q:ℝ)^((-33:ℝ)/32))).trans
    (le_of_eq (by ring))

private theorem bad_div_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ S : Finset ℕ, (∀ q ∈ S, w < q) →
      (∑ q ∈ S, 2 * (q:ℝ)^((-33:ℝ)/32)) ≤ ε := by
  let f := fun q : ℕ => 2 * (q:ℝ)^((-33:ℝ)/32)
  have hf : Summable f := (Real.summable_nat_rpow.mpr
    (by norm_num : (-33:ℝ)/32 < -1)).mul_left 2
  filter_upwards [(tendsto_sum_nat_add f).eventually (gt_mem_nhds hε)] with w hw S hS
  have hfw := (summable_nat_add_iff w).mpr hf
  apply le_trans _ (le_of_lt hw)
  apply le_trans _ (hfw.sum_le_tsum (S.image (· - w)) (fun i _ => by unfold f; positivity))
  apply sum_le_sum_of_injOn (· - w) _ (Subset.refl _) _ (fun _ _ _ => by unfold f; positivity)
  · intro i hi j hj hij
    have hi' := hS i hi
    have hj' := hS j hj
    dsimp at hij
    omega
  · intro i hi
    change f i ≤ f (i - w + w)
    rw [Nat.sub_add_cancel (hS i hi).le]

theorem ellFree_avg
    {K : ℝ} (hK : 0 ≤ K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ a b l r : ℤ,
      (∀ x ∈ Icc l r, (a * x + b).natAbs ≤ (Icc l r).card ^ 16) →
      (𝔼 x ∈ Icc l r, ((ellFree w K a (a*x+b))^k - 1)) ≤ ε := by
  filter_upwards [ellFree_divisor_majorant hK k, bad_div_tail hε] with w hmaj htail a b l r h
  let L := (Icc l r).card
  let S := (Ioc w (L^16)).filter (fun q => Nat.Coprime q a.natAbs)
  apply le_trans (expect_le_expect fun x hx => hmaj (L^16) a (a*x+b) (h x hx))
  rw [expect_sum_comm]
  apply le_trans _ (htail S fun q hq => (mem_Ioc.mp (mem_filter.mp hq).1).1)
  apply sum_le_sum
  intro q hq
  obtain ⟨hq', hc⟩ := mem_filter.mp hq
  obtain ⟨hwq, hm⟩ := mem_Ioc.mp hq'
  have hq0 := Nat.zero_lt_of_lt hwq
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul]
  exact bad_div_cost hq0 hm _ (affine_count hq0 a b l r hc)

def ellLoss (w : ℕ) (K : ℝ) (k : ℕ) (n : ℤ) : ℝ := (ell w K n)^k - 1

theorem ellLoss_nonneg (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) (n : ℤ) :
    0 ≤ ellLoss w K k n :=
  sub_nonneg.mpr (one_le_pow₀ (ell_ge_one w hK n))

@[simp] theorem ellLoss_zero (w : ℕ) (K : ℝ) (k : ℕ) : ellLoss w K k 0 = 0 := by
  simp [ellLoss]

@[simp] theorem ellLoss_one (w : ℕ) (K : ℝ) (k : ℕ) : ellLoss w K k 1 = 0 := by
  simp [ellLoss]

theorem ellLoss_of_small (w : ℕ) (K : ℝ) (k : ℕ) {n : ℤ} (hn : n.natAbs ≤ w) :
    ellLoss w K k n = 0 := by
  have h : n.natAbs.primeFactors.filter (w < ·) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun _ h => not_lt_of_ge ((Nat.le_of_mem_primeFactors h).trans hn)
  simp [ellLoss, ell, h]

private theorem pow_mul_excess {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : z ≤ x*y) (k : ℕ) :
    z ^ k - 1 ≤ (x ^ (k*2) - 1) + (y ^ (k*2) - 1) := by
  have hz' : 0 ≤ z := by linarith
  apply le_trans (sub_le_sub (pow_le_pow_left₀ hz' h k) (le_refl 1))
  rw [mul_pow, pow_mul, pow_mul]
  nlinarith [one_le_pow₀ hx (n := k), one_le_pow₀ hy (n := k), sq_nonneg (x^k - y^k)]

theorem ellLoss_mul (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) (x y : ℤ) :
    ellLoss w K k (x*y) ≤ ellLoss w K (k*2) x + ellLoss w K (k*2) y :=
  pow_mul_excess (ell_ge_one w hK x) (ell_ge_one w hK y) (ell_ge_one w hK (x*y))
    (ell_mul_le w hK x y) k

theorem ellLoss_mono (w : ℕ) {K : ℝ} (hK : 0 ≤ K) {j k : ℕ} (hjk : j ≤ k) (n : ℤ) :
    ellLoss w K j n ≤ ellLoss w K k n :=
  sub_le_sub (pow_le_pow_right₀ (ell_ge_one w hK n) hjk) (le_refl _)

theorem ellLoss_prod {ι : Type*} (w : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : ℕ)
    (s : Finset ι) (f : ι → ℤ) :
    ellLoss w K k (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ellLoss w K (k * 2^s.card) (f i) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, sum_insert hi, pow_succ', ← mul_assoc]
    apply (ellLoss_mul w hK _ _ _).trans
    exact add_le_add (ellLoss_mono w hK (Nat.le_mul_of_pos_right _ (by positivity)) _) (ih _)

def AffineBudget (w : ℕ) (K : ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ (j : ℕ), j ≤ k → ∀ a b l r : ℤ, a ≠ 0 →
    (∀ x ∈ Icc l r, (a * x + b).natAbs ≤ (Icc l r).card ^ 16) →
    (𝔼 x ∈ Icc l r, ellLoss w K j (a*x+b)) ≤ ellLoss w K (k*2) a + ε

theorem affine_budget {K : ℝ} (hK : 0 ≤ K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, AffineBudget w K k ε := by
  filter_upwards [ellFree_avg hK (k*2) hε] with w hw j hj a b l r ha h
  by_cases hne : (Icc l r).Nonempty
  · have hbound := hw a b l r h
    calc
      _ ≤ 𝔼 x ∈ Icc l r, (ellLoss w K (k*2) a + ((ellFree w K a (a*x+b))^(k*2)-1)) := by
        apply expect_le_expect
        intro x _
        apply (ellLoss_mono w hK hj _).trans
        exact pow_mul_excess (ell_ge_one w hK _) (ellFree_ge_one w hK _ _)
          (ell_ge_one w hK _) (ell_le_free w hK ha _) k
      _ ≤ _ := by rw [expect_add_distrib, expect_const hne]; gcongr
  · rw [not_nonempty_iff_eq_empty.mp hne, expect_empty]
    exact add_nonneg (ellLoss_nonneg w hK _ _) hε.le

theorem AffineBudget.small {w k j : ℕ} {K ε : ℝ} (hw : AffineBudget w K k ε)
    (hj : j ≤ k) {a : ℤ} (ha : a ≠ 0) (hs : a.natAbs ≤ w) (b l r : ℤ)
    (h : ∀ x ∈ Icc l r, (a * x + b).natAbs ≤ (Icc l r).card ^ 16) :
    (𝔼 x ∈ Icc l r, ellLoss w K j (a*x+b)) ≤ ε := by
  simpa only [ellLoss_of_small w K (k*2) hs, zero_add] using hw j hj a b l r ha h

end
end GBDiag
