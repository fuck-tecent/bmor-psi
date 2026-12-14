import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.AHSpace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Removing the higher powers from the Dwork connection.

The estimates use the public bounds for the Dwork coefficients and for
factorial denominators. We work in the weighted Banach algebra itself,
so the subsequent change of basis is valid on the whole required disk.

The factorial-series arguments below adapt the scalar exponential in
Google DeepMind formal-papers, Apache-2.0, as formalized in
Deligne1977HyperKloostermanKl3PrimeBound.DworkGamma.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkGamma.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section
namespace Dwork.Birch.AH
open DworkSpace Filter Topology
open scoped BigOperators NNReal

section Exp

variable {p n : ℕ} [Fact p.Prime] {ρ : ℝ}

private def expTerm (x : DworkSpace p n ρ) (k : ℕ) : DworkSpace p n ρ :=
  (k.factorial : ℂ_[p])⁻¹ • x ^ k

def expD (x : DworkSpace p n ρ) : DworkSpace p n ρ :=
  ∑' k : ℕ, expTerm x k

private lemma norm_expTerm (x : DworkSpace p n ρ) (k : ℕ) :
    ‖expTerm x k‖ ≤ (‖x‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ k := by
  have h := norm_div_factorial_le (1 : ℂ_[p]) k
  rw [one_pow, one_div, norm_one, one_mul] at h
  rw [expTerm, norm_smul, mul_pow, mul_comm]
  exact mul_le_mul (norm_pow_le x k) h (norm_nonneg _) (by positivity)

private lemma exp_ratio_lt {x : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖) :
    ‖x‖ * (p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) < 1 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Fact.out : p.Prime).pos
  refine (mul_lt_mul_of_pos_right hx (Real.rpow_pos_of_pos hp _)).trans_eq ?_
  rw [norm_dworkGamma, ← Real.rpow_add hp, neg_div, neg_add_cancel, Real.rpow_zero]

private lemma summable_expTerm_norm {x : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖) :
    Summable (fun k => ‖expTerm x k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_expTerm x)
    (summable_geometric_of_lt_one (by positivity) (exp_ratio_lt hx))

lemma norm_expD_sub_one {x : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖) :
    ‖expD x - 1‖ < 1 := by
  have hz : expTerm x 0 = 1 := by simp [expTerm]
  rw [expD, (summable_expTerm_norm hx).of_norm.tsum_eq_zero_add, hz, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (by positivity) ?_) (exp_ratio_lt hx)
  intro k
  exact (norm_expTerm x (k+1)).trans (pow_le_of_le_one (by positivity) (exp_ratio_lt hx).le
    (Nat.succ_ne_zero k))

lemma expD_zero : expD (0 : DworkSpace p n ρ) = 1 := by
  rw [expD, tsum_eq_single 0]
  · simp [expTerm]
  · intro k hk
    simp [expTerm, zero_pow hk]

lemma expD_add {x y : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖)
    (hy : ‖y‖ < ‖dworkGamma p‖) : expD (x+y) = expD x * expD y := by
  rw [expD, expD, expD, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_expTerm_norm hx) (summable_expTerm_norm hy)]
  refine tsum_congr fun m => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => expTerm x i * expTerm y j), expTerm, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : (m.choose k : ℂ_[p]) * (k.factorial : ℂ_[p]) * ((m-k).factorial : ℂ_[p]) =
      (m.factorial : ℂ_[p]) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hd : (m.factorial : ℂ_[p])⁻¹ * (m.choose k : ℂ_[p]) =
      (k.factorial : ℂ_[p])⁻¹ * ((m-k).factorial : ℂ_[p])⁻¹ := by
    have hm : (m.factorial : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have h1 : (k.factorial : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h2 : ((m-k).factorial : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m-k)
    field_simp
    exact he
  rw [expTerm, expTerm, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (_ * _) (m.choose k : DworkSpace p n ρ), ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul, hd]

lemma expD_mul_expD_neg {x : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖) :
    expD x * expD (-x) = 1 := by
  rw [← expD_add hx (by rwa [norm_neg]), add_neg_cancel, expD_zero]

private lemma euler_one (i : Fin n) : eulerOp i (1 : DworkSpace p n ρ) = 0 := by
  have h := eulerOp_mul i (1 : DworkSpace p n ρ) 1
  rw [one_mul, one_mul, mul_one] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

private lemma euler_pow (i : Fin n) (x : DworkSpace p n ρ) (k : ℕ) :
    eulerOp i (x ^ (k+1)) = ((k+1:ℕ) : ℂ_[p]) • (eulerOp i x * x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x (k+1), eulerOp_mul, ih, Nat.cast_succ (k+1), add_smul, one_smul, smul_mul_assoc,
      pow_succ, mul_assoc, mul_comm _ (eulerOp i x)]

lemma euler_expD (i : Fin n) {x : DworkSpace p n ρ} (hx : ‖x‖ < ‖dworkGamma p‖) :
    eulerOp i (expD x) = eulerOp i x * expD x := by
  have hs := (summable_expTerm_norm hx).of_norm
  have he : Summable (fun k => eulerOp i (expTerm x k)) :=
    (hs.hasSum.map (eulerOp i) (eulerOp i).continuous).summable
  have hz : expTerm x 0 = 1 := by simp [expTerm]
  rw [expD, ContinuousLinearMap.map_tsum _ hs, he.tsum_eq_zero_add, hz, euler_one,
    zero_add, ← mulLeftCLM_apply, ContinuousLinearMap.map_tsum _ hs]
  refine tsum_congr fun k => ?_
  have hk : ((k+1:ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [expTerm, map_smul, euler_pow, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hk, mul_one, mulLeftCLM_apply, expTerm, mul_smul_comm]

lemma eval_expD {f : DworkSpace p n ρ} (hf : ‖f‖ < ‖dworkGamma p‖)
    (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) :
    eval x hx (expD f) = padicExp (eval x hx f) := by
  rw [expD, ← evalCLM_apply, ContinuousLinearMap.map_tsum _ (summable_expTerm_norm hf).of_norm,
      padicExp]
  refine tsum_congr fun k => ?_
  rw [evalCLM_apply, expTerm, map_smul, map_pow, smul_eq_mul, mul_comm, div_eq_mul_inv]

end Exp

section HigherTerms

variable {p n : ℕ} [Fact p.Prime] {ρ : ℝ}

private def aTerm (p : ℕ) [Fact p.Prime] (ρ : ℝ) (i : Fin n) (m : ℕ) : DworkSpace p n ρ :=
  monomial (Pi.single i (p ^ (m+1))) (dworkACoeff p (m+1))

/-- The logarithm of the gauge, with the linear term removed. -/
def potential (p : ℕ) [Fact p.Prime] (ρ : ℝ) (i : Fin n) : DworkSpace p n ρ :=
  ∑' m : ℕ, aTerm p ρ i m

private lemma norm_aTerm (hp : 64 < p) (hρ : ρ ≤ 3/4) (i : Fin n) (m : ℕ) :
    ‖aTerm p ρ i m‖ ≤ ((p : ℝ)⁻¹) ^ (m+1) := by
  have hp' : (64 : ℝ) < p := by exact_mod_cast hp
  have hp1 : 1 < (p : ℝ) := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have hδ : 0 < (p : ℝ) - 1 := by linarith
  have hpow : (m:ℝ) + 1 ≤ (p : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt (n := m))
  have hbig : 64 * ((m:ℝ)+1) ≤ (p:ℝ) ^ (m+1) := by
    rw [pow_succ']
    exact mul_le_mul hp'.le hpow (by positivity) hp0.le
  have hsmall : (p:ℝ) ^ (m+1) ≤ (p:ℝ) ^ (m+1+1) / ((p:ℝ)-1) := by
    rw [le_div_iff₀ hδ, pow_succ _ (m+1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [aTerm, norm_monomial, dworkWeight_single, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (norm_dworkACoeff_le (p := p) (m+1))
    (Real.rpow_nonneg hp0.le _)).trans ?_
  rw [← Real.rpow_add hp0]
  conv_rhs => rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hp0.le]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  push_cast
  linarith [mul_le_mul_of_nonneg_right hρ (pow_pos hp0 (m+1)).le]

private lemma summable_aTerm (hp : 64 < p) (hρ : ρ ≤ 3/4) (i : Fin n) :
    Summable (aTerm p ρ i) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_aTerm hp hρ i)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ hp1)))).of_norm

lemma inv_lt_gamma (hp : 64 < p) : (p : ℝ)⁻¹ < ‖dworkGamma p‖ := by
  have hbig : (64:ℝ) < p := by exact_mod_cast hp
  have hp1 : 1 < (p:ℝ) := by linarith
  rw [norm_dworkGamma, ← Real.rpow_neg_one]
  exact Real.rpow_lt_rpow_of_exponent_lt hp1
    ((lt_div_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))

lemma norm_potential_le (hp : 64 < p) (hρ : ρ ≤ 3/4) (i : Fin n) :
    ‖potential p ρ i‖ ≤ (p:ℝ)⁻¹ := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m =>
    (norm_aTerm hp hρ i m).trans ?_
  exact pow_le_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp1).le (Nat.succ_ne_zero m)

lemma norm_potential_lt (hp : 64 < p) (hρ : ρ ≤ 3/4) (i : Fin n) :
    ‖potential p ρ i‖ < ‖dworkGamma p‖ :=
  (norm_potential_le hp hρ i).trans_lt (inv_lt_gamma hp)

lemma euler_potential (hp : 64 < p) (hρ : ρ ≤ 3/4)
    (hρ' : ρ < (p:ℝ) / ((p:ℝ)-1)) (i : Fin n) :
    eulerOp i (potential p ρ i) = etaTail hρ' i := by
  rw [potential, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ i), etaTail]
  refine tsum_congr fun m => ?_
  rw [aTerm, eulerOp_monomial, Pi.single_eq_same, Nat.cast_pow, dworkEtaCoeff, monomial_smul]

lemma euler_potential_ne (hp : 64 < p) (hρ : ρ ≤ 3/4) {i j : Fin n} (h : i ≠ j) :
    eulerOp i (potential p ρ j) = 0 := by
  rw [potential, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ j)]
  simp only [aTerm, eulerOp_monomial, Pi.single_eq_of_ne h, Nat.cast_zero, zero_smul, tsum_zero]

lemma eval_potential (hp : 64 < p) (hρ : ρ ≤ 3/4)
    (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p:ℝ) ^ ρ) (i : Fin n) :
    eval x hx (potential p ρ i) =
      ∑' m : ℕ, dworkACoeff p (m+1) * x i ^ (p ^ (m+1)) := by
  rw [potential, ← evalCLM_apply, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ i)]
  refine tsum_congr fun m => ?_
  rw [evalCLM_apply, aTerm, eval_monomial, Finset.prod_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · exact fun h => absurd (Finset.mem_univ i) h

end HigherTerms

section Gauge

variable {p n : ℕ} [Fact p.Prime] {ρ : ℝ}

omit [Fact p.Prime] in
lemma B_le (hp : 64 < p) : dworkB p ≤ 3/4 := by
  have hbig : (64:ℝ) < p := by exact_mod_cast hp
  have h : (1:ℝ) / ((p:ℝ)-1) ≤ 1/2 :=
    (div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)
  unfold dworkB
  linarith

private lemma norm_neg_sum_potential (hp : 64 < p) (hρ : ρ ≤ 3/4) (s : Finset (Fin n)) :
    ‖-∑ i ∈ s, potential p ρ i‖ < ‖dworkGamma p‖ := by
  rw [norm_neg]
  refine lt_of_le_of_lt ?_ (inv_lt_gamma hp)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    (fun i _ => norm_potential_le hp hρ i)

private lemma expD_neg_sum_potential (hp : 64 < p) (hρ : ρ ≤ 3/4) (s : Finset (Fin n)) :
    expD (-∑ i ∈ s, potential p ρ i) = ∏ i ∈ s, expD (-potential p ρ i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, neg_zero, expD_zero, Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, neg_add, expD_add (by
      rw [norm_neg]; exact norm_potential_lt hp hρ i) (norm_neg_sum_potential hp hρ s),
      ih, Finset.prod_insert hi]

variable (p) in
/-- Gauge on the three-variable disk for the Kloosterman complex. -/
def h (_hp : 64 < p) : DworkSpace p 3 (dworkB p) :=
  expD (-∑ i : Fin 3, potential p (dworkB p) i)

variable (p) in
theorem h_prod (hp : 64 < p) :
    h p hp = ∏ i : Fin 3, expD (-potential p (dworkB p) i) :=
  expD_neg_sum_potential hp (B_le hp) _

variable (p) in
theorem norm_h_sub_one (hp : 64 < p) : ‖h p hp - 1‖ < 1 :=
  norm_expD_sub_one (norm_neg_sum_potential hp (B_le hp) _)

variable (p) in
theorem euler_h (hp : 64 < p) (i : Fin 3) :
    eulerOp i (h p hp) = -etaTail
      (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt) i * h p hp := by
  rw [h, euler_expD i (norm_neg_sum_potential hp (B_le hp) Finset.univ), map_neg, map_sum,
      Finset.sum_eq_single i]
  · rw [euler_potential hp (B_le hp) (dworkB_le_p_mul_dworkC.trans_lt p_mul_dworkC_lt)]
  · exact fun j _ hji => euler_potential_ne hp (B_le hp) hji.symm
  · exact fun h => absurd (Finset.mem_univ i) h

variable (p) in
theorem twistedOp_h_mul (hp : 64 < p) (i : Fin 3) (v : DworkSpace p 3 (dworkB p)) :
    twistedOp (dworkB_le_p_mul_dworkC.trans_lt DworkSpace.p_mul_dworkC_lt)
        1 i (h p hp * v) =
      h p hp * (eulerOp i v + dworkGamma p • (var i * v)) := by
  rw [twistedOp_apply, eulerOp_mul, euler_h, etaElem_eq_add_tail, Units.val_one,
      Int.cast_one, one_smul, ← smul_mul_assoc]
  ring

end Gauge
end Dwork.Birch.AH
