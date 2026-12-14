import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.AHDisk
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.AHTheta.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! An exact splitting function for the linear phase. We correct the
Artin–Hasse factor by the quotient of two convergent gauges. The correction
has product one around every Frobenius orbit, including the origin. -/

noncomputable section
namespace Dwork.Birch.AH
open DworkSpace

section Var

variable {p : ℕ} [Fact p.Prime] {ρ : ℝ}

private lemma euler_frob (f : DworkSpace p 1 ((p : ℝ) * ρ)) :
    eulerOp 0 (dworkFrob p (Fact.out : p.Prime).pos f) =
      (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos (eulerOp 0 f) := by
  apply DworkSpace.ext
  intro v
  simp only [coeff_eulerOp, coeff_smul, coeff_dworkFrob]
  split_ifs with h
  · rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (h 0)]
  · rw [mul_zero, mul_zero]

private lemma frob_var :
    dworkFrob p (Fact.out : p.Prime).pos (var 0 : DworkSpace p 1 ((p:ℝ)*ρ)) =
      var 0 ^ p := by
  rw [← one_tElem, ← ofTateDisk_T, dworkFrob_ofTateDisk, tateFrobRes_T, map_pow,
    ofTateDisk_T, one_tElem]

private lemma theta_euler (hp : 64 < p) (hρ : ρ < 1 / ((p:ℝ)-1))
    (hρ' : ρ ≤ 3/4) (hρ'' : (p:ℝ)*ρ ≤ 3/4) :
    let f : DworkSpace p 1 ρ := dworkThetaSeries hρ 1 *
      dworkFrob p (Fact.out : p.Prime).pos (expD (potential p ((p:ℝ)*ρ) 0)) *
      expD (-potential p ρ 0)
    eulerOp 0 f = (dworkGamma p • var 0 - ((p : ℂ_[p]) * dworkGamma p) • var 0 ^ p) * f := by
  dsimp only
  rw [eulerOp_mul, eulerOp_mul, eulerOp_dworkThetaSeries, Units.val_one, Int.cast_one,
      one_smul, euler_frob, euler_expD 0 (norm_potential_lt hp hρ'' 0),
      euler_expD 0 (by rw [norm_neg]; exact norm_potential_lt hp hρ' _),
      map_neg, euler_potential hp hρ' (rho_lt_p_div_sub_one hρ),
      euler_potential hp hρ'' (p_mul_rho_lt_p_div_sub_one hρ),
      etaElem_eq_add_tail, etaElem_eq_add_tail, map_add, map_smul, frob_var, map_mul,
      smul_add, smul_smul, ← smul_mul_assoc]
  ring

end Var

section Theta

variable (p : ℕ) [Fact p.Prime]

private abbrev rho (p : ℕ) := 1 / (4 * (p : ℝ))

private lemma rho_lt : rho p < 1 / ((p:ℝ)-1) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private lemma rho_le : rho p ≤ 3/4 := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (div_le_iff₀ (by linarith : 0 < 4 * (p : ℝ))).mpr (by linarith)

private lemma rho_big_le : (p:ℝ) * rho p ≤ 3/4 := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [rho, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  linarith

private lemma rd_le : (rd p).1 ≤ (dworkRadius p 1 (rho p)).1 := by
  rw [rd_val, dworkRadius_val, Nat.cast_one, one_mul]

private def thetaSpace : DworkSpace p 1 (rho p) :=
  dworkThetaSeries (rho_lt p) 1 *
  dworkFrob p (Fact.out : p.Prime).pos (expD (potential p ((p:ℝ)*rho p) 0)) *
  expD (-potential p (rho p) 0)

/-- The corrected splitting series for a single coordinate. -/
def theta (_hp : 64 < p) : TateDisk p (rd p) :=
  TateDisk.restrict (rd_le p) (oneDisk (thetaSpace p))

private lemma D_raw (hp : 64 < p) :
    TateDisk.D (oneDisk (thetaSpace p)) =
      (dworkGamma p • TateDisk.T - ((p : ℂ_[p]) * dworkGamma p) • TateDisk.T ^ p) *
      oneDisk (thetaSpace p) := by
  apply DworkSpace.ofTateDisk_injective
  rw [← eulerOp_ofTateDisk 0, of_oneDisk, map_mul, map_sub, map_smul, map_smul,
    map_pow, ofTateDisk_T, one_tElem, of_oneDisk]
  exact theta_euler hp (rho_lt p) (rho_le p) (rho_big_le p)

theorem D_theta (hp : 64 < p) :
    TateDisk.D (theta p hp) =
      (dworkGamma p • TateDisk.T - ((p : ℂ_[p]) * dworkGamma p) • TateDisk.T ^ p) *
      theta p hp := by
  have hd (f : TateDisk p (dworkRadius p 1 (rho p))) :
      TateDisk.D (TateDisk.restrict (rd_le p) f) =
        TateDisk.restrict (rd_le p) (TateDisk.D f) :=
    TateDisk.ext fun _ => rfl
  have ht : TateDisk.restrict (p := p) (rd_le p) TateDisk.T = TateDisk.T :=
    TateDisk.ext fun _ => rfl
  rw [theta, hd, D_raw p hp, map_mul, map_sub, map_smul, map_smul, map_pow, ht]

private def logVal (x : ℂ_[p]) :=
  ∑' m : ℕ, dworkACoeff p (m+1) * x ^ (p ^ (m+1))

private lemma neg_cancel (hp : 64 < p) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    padicExp (logVal p x) * padicExp (-logVal p x) = 1 := by
  have hx' : ‖x‖ ≤ (p:ℝ) ^ rho p := hx.trans (rd_gt p).le
  have ht : ‖logVal p x‖ < ‖dworkGamma p‖ := by
    have h0 := (norm_eval_le (fun _ : Fin 1 => x) (fun _ => hx')
      (potential p (rho p) 0)).trans_lt (norm_potential_lt hp (rho_le p) 0)
    rw [eval_potential hp (rho_le p)] at h0
    exact h0
  rw [← padicExp_add ht (by rwa [norm_neg]), add_neg_cancel, padicExp_zero]

private lemma eval_exp_pos (hp : 64 < p) {b : ℝ} (hb : b ≤ 3/4)
    (x : ℂ_[p]) (hx : ‖x‖ ≤ (p:ℝ)^b) :
    eval (fun _ : Fin 1 => x) (fun _ => hx) (expD (potential p b 0)) =
      padicExp (logVal p x) := by
  rw [eval_expD (norm_potential_lt hp hb 0), eval_potential hp hb]
  rfl

private lemma eval_exp_neg (hp : 64 < p) {b : ℝ} (hb : b ≤ 3/4)
    (x : ℂ_[p]) (hx : ‖x‖ ≤ (p:ℝ)^b) :
    eval (fun _ : Fin 1 => x) (fun _ => hx) (expD (-potential p b 0)) =
      padicExp (-logVal p x) := by
  rw [eval_expD (by rw [norm_neg]; exact norm_potential_lt hp hb 0), map_neg,
    eval_potential hp hb]
  rfl

private lemma eval_thetaSpace (hp : 64 < p) (x : ℂ_[p]) (hx : ‖x‖ ≤ (p:ℝ) ^ rho p) :
    eval (fun _ : Fin 1 => x) (fun _ => hx) (thetaSpace p) =
      dworkTheta p x * padicExp (logVal p (x ^ p)) * padicExp (-logVal p x) := by
  rw [thetaSpace, map_mul, map_mul, eval_dworkThetaSeries, Fintype.prod_unique,
      dworkThetaSigned_one, eval_dworkFrob, eval_exp_pos p hp (rho_big_le p),
      eval_exp_neg p hp (rho_le p)]

private lemma eval_res {r s : PosReal} (hs : r.1 ≤ s.1)
    (x : ℂ_[p]) (hx : ‖x‖ ≤ r.1) (f : TateDisk p s) :
    TateDisk.eval x hx (TateDisk.restrict hs f) = TateDisk.eval x (hx.trans hs) f := by
  change (∑' k : ℕ, (TateDisk.restrict hs f).coeff k * x ^ k) =
    ∑' k : ℕ, f.coeff k * x ^ k
  simp only [TateDisk.coeff_restrict]

private lemma eval_theta (hp : 64 < p) (x : ℂ_[p]) (hx : ‖x‖ ≤ (rd p).1) :
    TateDisk.eval x hx (theta p hp) =
      dworkTheta p x * padicExp (logVal p (x ^ p)) * padicExp (-logVal p x) := by
  have hx' : ‖x‖ ≤ (p:ℝ) ^ rho p := hx
  rw [theta, eval_res, eval_oneDisk _ x hx', eval_thetaSpace p hp]

theorem theta_zero (hp : 64 < p) : TateDisk.evalZero (theta p hp) = 1 := by
  rw [TateDisk.evalZero, eval_theta, dworkTheta_zero, one_mul,
    zero_pow (Fact.out : p.Prime).ne_zero, neg_cancel p hp 0 (by simp)]

theorem theta_coeff_zero (hp : 64 < p) : (theta p hp).coeff 0 = 1 :=
  (TateDisk.evalZero_apply _).symm.trans (theta_zero p hp)

private lemma cyclic_prod (f : ℕ → ℂ_[p]) (n : ℕ) (h : f n = f 0) :
    ∏ j ∈ Finset.range n, f (j+1) = ∏ j ∈ Finset.range n, f j := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Finset.prod_range_succ (fun j => f (j+1)), Finset.prod_range_succ' f, h]

private lemma orbit_product (hp : 64 < p) (x : ℂ_[p]) (hx : ‖x‖ ≤ 1)
    (n : ℕ) (h : x ^ (p ^ n) = x) :
    (∏ j ∈ Finset.range n, TateDisk.eval (x ^ (p ^ j)) (by
      rw [norm_pow]
      exact (pow_le_one₀ (norm_nonneg _) hx).trans (rd_gt p).le) (theta p hp)) =
      ∏ j ∈ Finset.range n, dworkTheta p (x ^ (p ^ j)) := by
  let f := fun j : ℕ => padicExp (logVal p (x ^ (p ^ j)))
  have hf : f n = f 0 := by simp only [f, h, pow_zero, pow_one]
  have hg (j : ℕ) : padicExp (logVal p ((x ^ (p ^ j)) ^ p)) = f (j+1) := by
    rw [← pow_mul, ← pow_succ]
  simp only [eval_theta, hg, Finset.prod_mul_distrib]
  rw [cyclic_prod p f n hf, mul_assoc, ← Finset.prod_mul_distrib]
  have hp' : (∏ j ∈ Finset.range n,
      f j * padicExp (-logVal p (x ^ (p ^ j)))) = 1 := by
    refine Finset.prod_eq_one fun j _ => neg_cancel p hp _ ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  rw [hp', mul_one]

theorem prod_theta (hp : 64 < p) {r : ℕ} (hr : 1 ≤ r) (x : FqSubfield p 1 r) :
    ∏ j ∈ Finset.range r,
      TateDisk.eval ((teichLift p x.1) ^ (p ^ j)) (by
        rw [norm_pow]
        exact (pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)).trans (rd_gt p).le)
        (theta p hp) =
      canonicalAddChar p 1 r (dworkTheta p 1) (dworkTheta_one_pow_p (p := p)) x := by
  have hx := (mem_fqSubfield_of_pos le_rfl hr).mp x.2
  rw [one_mul] at hx
  rw [orbit_product p hp _ (norm_teichLift_le_one _) r (teichLift_pow_eq_self hr hx)]
  simpa only [one_mul] using (prod_dworkTheta_teichLift_eq_canonicalAddChar le_rfl hr x)

end Theta
end Dwork.Birch.AH
