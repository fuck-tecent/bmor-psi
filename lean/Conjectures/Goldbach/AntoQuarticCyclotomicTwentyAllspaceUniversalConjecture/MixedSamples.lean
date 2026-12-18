import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.HitPiece

/-!
# Covariance of Selberg components on lattice samples

Combine the exact residue computation with the lattice transfer from
the conductor-twenty adaptation of @zhengjieji's seventh cyclotomic
argument (108bb05fa) and MaynardIdealAnalytic.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open NumberField CMGold Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Twenty

variable {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
  {b : Finset (Ideal O) → ℝ} {L : ℝ}

/-- A bound for the diagonal sum that also allows a small-prime mask. -/
theorem piece_diagonal_bound (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ A.powerset)
    (hL : 1 ≤ L) (hρ : (primeDensity A)⁻¹ ≤ L^4)
    (hb : ∀ d ∈ S, |b d| ≤ L^16 * 8^d.card) :
    (∑ d ∈ S, b d ^ 2 * ∏ P ∈ d, selCost P) ≤ L^1024 := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have he : (∑ d ∈ A.powerset, ∏ P ∈ d, 64 * selCost P) ≤ ((primeDensity A)⁻¹)^64 := by
    rw [← prod_add_one,primeDensity,← prod_inv_distrib,← prod_pow]
    refine prod_le_prod₀ (fun P hP => by have := selCost_pos (hp P hP); positivity) fun P hP => ?_
    have h := selCost_pos (hp P hP)
    have hh : (1-1/(P.absNorm:ℝ))⁻¹ = selCost P + 1 := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_add,selCost_cancel (hp P hP),mul_one]
      ring
    rw [hh]
    simpa only [Nat.cast_ofNat,add_comm] using
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ selCost P) (64:ℕ))
  have he' : (∑ d ∈ S, ∏ P ∈ d, 64 * selCost P) ≤ (L^4)^64 := by
    refine (sum_le_sum_of_subset_of_nonneg hS ?_).trans (he.trans
      (pow_le_pow_left₀ (inv_pos.mpr (primeDensity_pos hp)).le hρ _))
    exact fun d hd _ => prod_nonneg fun P hP =>
      mul_nonneg (by norm_num) (selCost_pos (hp P (mem_powerset.mp hd hP))).le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ (L^16)^2)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hb d hd) 2
    rw [sq_abs,mul_pow,pow_right_comm (8:ℝ),show (8:ℝ)^2 = 64 by norm_num] at hx
    rw [prod_mul_distrib,prod_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx
      (prod_nonneg fun P hP => (selCost_pos (hp P (mem_powerset.mp (hS hd) hP))).le)
  · rw [← pow_mul,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hL (by decide)

private lemma hit_price_small :
    ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, a ≤ 2*log (10*log T) →
      let L := 10*log T
      L^16*(L^4)^8 * (L^16*(L^4)^8) * T^(-100:ℝ) * exp (2048^2 * a) ≤ T^(-99:ℝ) := by
  have ht : Tendsto (fun x => 10*log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/100000000))]
    with T hT hL h a ha L
  have hT' := zero_lt_one.trans hT
  change 1 ≤ L at hL
  have hL' := zero_lt_one.trans_le hL
  change ‖log L‖ ≤ 1/100000000 * ‖L‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),abs_of_pos hL'] at h
  have hp : L = 10 * log T := rfl
  change a ≤ 2*log L at ha
  rw [← pow_mul,← pow_add,← pow_add,← Real.rpow_natCast L,Real.rpow_def_of_pos hL',
    Real.rpow_def_of_pos hT',Real.rpow_def_of_pos hT',← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [hp,h,ha,log_pos hT]

open Twenty.ConeSelection

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
/-- A correlation estimate on samples. The number of CRT draws and all
cutoffs may vary. Only the exponents r, s, and η must be fixed. -/
theorem sample_piece_cov {r η : ℝ} (s : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ T : ℝ in atTop, ∀ {m T₀ h d l n M N H : ℕ} {z : O} {ε δ c C : ℝ} {S₀ : Finset ℕ}
      (q : ConeSelection m z ε δ c C T₀ h S₀)
      {A : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
      {b : Finset (Ideal O) → ℝ} (v w : O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ T^10) →
      S ⊆ selPack A H → (∀ e ∈ S, |b e| ≤ (10 * log T)^16 * 8^e.card) →
      (∀ e ∈ S, b e ≠ 0 → T^r ≤ ∏ P ∈ e, (P.absNorm:ℝ)) →
      (nrm (v-w):ℝ) ≤ T^s → Disjoint A q.selFixed → 0 < d → 0 < l →
      geoConst K * N ≤ M → H*H * splitB q.D * q.lattice.index < N^8 →
      (32*M / (l:ℝ))^n * (N:ℝ)^8 ≤ T^(-100:ℝ) →
      |∑ x ∈ q.selSamples d l n, q.selPay d x *
        (selPiece S b (A.filter fun P => selPoint x + v ∈ P) *
         selPiece S b (A.filter fun P => selPoint x + w ∈ P))| ≤
        (if v = w then (10 * log T)^1024 else 0) +
          (T^(-99:ℝ) + T^(s-r+η) * (10 * log T)^1024) := by
  have ht : Tendsto (fun x => 10*log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop 1),
    ht.eventually prime_reciprocal_le,hit_price_small,shiftFactor_decay_general s hr hη]
    with T hT hL hlaw hprice hrate m T₀ h d l n M N H z ε δ c C S₀ q A S b v w
      hp hnorm hS hb hf hn hdis hd hl hgeo hq herr
  have hT' := zero_lt_one.trans hT
  have hc : (∑ P ∈ A, 1/(P.absNorm:ℝ)) ≤ 2*log (10*log T) := by
    refine hlaw A hp fun P hP => (hnorm P hP).trans_eq ?_
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hT']
  have hρ := selDensity_inv_pow hp (zero_lt_one.trans_le hL) hc
  have hs : S ⊆ A.powerset := hS.trans (filter_subset _ _)
  let _ : ∀ P : A, Finite (O ⧸ P.val) := fun P => (Ideal.absNorm_ne_zero_iff P.val).mp
    (absNorm_pos (hp P.val P.property).ne_zero).ne'
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := fun P => Fintype.ofFinite _
  have hcrt := (q.selPiece_CRT v w hp hS hb (by positivity) hρ hdis hd hl hgeo hq herr).trans
    (hprice _ hc)
  have ht' := selPiece_shift_bound hp hs b v w (C:=if v=w then 1 else T^(s-r+η))
    (by split <;> positivity) (piece_diagonal_bound hp hs hL hρ hb) (by
      intro e he hne
      split
      · rename_i h
        rw [h,sub_self,shiftFactor_zero,abs_one]
      · rename_i h
        exact hrate e _ (fun P hP => hp P (mem_powerset.mp (hs he) hP)) (sub_ne_zero.mpr h)
          (hf e he hne) hn)
  have ha := (abs_sub_abs_le_abs_sub _ _).trans hcrt
  refine (sub_le_iff_le_add.mp ha).trans ((add_le_add le_rfl ht').trans ?_)
  split
  · rw [one_mul,add_comm]
    exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _
  · rw [zero_add]

end Twenty
end
