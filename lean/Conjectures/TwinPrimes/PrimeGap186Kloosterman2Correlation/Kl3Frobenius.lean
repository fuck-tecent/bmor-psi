import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Connection
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.Kl3Frobenius.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Change of basis for the Frobenius matrix on the smaller disk.
We differentiate the intertwining equation, so that no derivative of an inverse
is required. -/

noncomputable section
namespace Dwork.Birch.Kl3
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

lemma krPow_le_rad (p : ℕ) [Fact p.Prime] : (PosReal.pow (rk p) p).1 ≤ (rad p).1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : (0 : ℝ) < p := one_pos.trans hp
  rw [PosReal.pow_val, rk_val, ← Real.rpow_natCast, ← Real.rpow_mul h.le,
    ← div_div, div_mul_cancel₀ _ h.ne', dworkRadius_val]
  apply Real.rpow_le_rpow_of_exponent_le hp.le
  norm_num [dworkB]
  linarith [inv_pos.mpr (sub_pos.mpr hp)]

lemma kr_le_rad (p : ℕ) [Fact p.Prime] : (rk p).1 ≤ (rad p).1 :=
  (PosReal.le_pow (rk_gt p).le (Fact.out : p.Prime).one_le).trans (krPow_le_rad p)

lemma kr_le_orig (p : ℕ) [Fact p.Prime] : (rk p).1 ≤ (dworkRadius p 3 (dworkC p)).1 := by
  apply (pow_le_pow_iff_left₀ (rk p).2.le (dworkRadius p 3 (dworkC p)).2.le
    (Fact.out : p.Prime).ne_zero).mp
  exact (krPow_le_rad p).trans ((dworkRadius_mono dworkB_le_p_mul_dworkC).trans_eq
    (dworkRadius_mul p 3 (dworkC p)))

def baseRes (p : ℕ) [Fact p.Prime] : TateDisk p (rad p) →ₐ[ℂ_[p]] TateDisk p (rk p) :=
  TateDisk.restrict (kr_le_rad p)

def pull (p : ℕ) [Fact p.Prime] : TateDisk p (rad p) →ₐ[ℂ_[p]] TateDisk p (rk p) :=
  tateFrobRes p (Fact.out : p.Prime).pos (krPow_le_rad p)

def orig (p : ℕ) [Fact p.Prime] : Mat p (rk p) :=
  (dworkFrobMatrixP p 2 1).map (TateDisk.restrict (kr_le_orig p))

def frobH (h : Space p) : Mat p (rk p) := (H h).map (pull p)
def baseH (h : Space p) : Mat p (rk p) := (H h).map (baseRes p)

def mat (h : Space p) : Mat p (rk p) :=
  ((H h)⁻¹).map (pull p) * orig p * baseH h

lemma H_inv (h : Space p) (hs : ‖h - 1‖ < 1) : H h * (H h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit h hs))

lemma inv_H (h : Space p) (hs : ‖h - 1‖ < 1) : (H h)⁻¹ * H h = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit h hs))

lemma intertwine (h : Space p) (hs : ‖h - 1‖ < 1) :
    frobH h * mat h = orig p * baseH h := by
  rw [frobH, mat, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, H_inv h hs,
    Matrix.map_one _ (map_zero (pull p)) (map_one (pull p)), one_mul]

private def dm (Y : Mat p (rk p)) : Mat p (rk p) := Y.map TateDisk.D

private lemma dm_mul (X Y : Mat p (rk p)) : dm (X * Y) = dm X * Y + X * dm Y := by
  apply Matrix.ext
  intro i j
  simp only [dm, Matrix.map_apply, Matrix.mul_apply, map_sum, TateDisk.D_mul,
    Finset.sum_add_distrib, Matrix.add_apply]

private lemma transport {U V Y A L G L' G' : Mat p (rk p)}
    (hU : IsUnit U) (he : U * Y = A * V)
    (hu : dm U + L * U = U * L') (hv : dm V + G * V = V * G')
    (ha : dm A + L * A = A * G) :
    dm Y + L' * Y = Y * G' := by
  apply hU.mul_left_cancel
  calc
    _ = (dm U + L * U) * Y + U * dm Y := by rw [hu, mul_add, mul_assoc, add_comm]
    _ = dm (U * Y) + L * (U * Y) := by rw [dm_mul, add_mul, mul_assoc]; abel
    _ = dm (A * V) + L * (A * V) := by rw [he]
    _ = (dm A + L * A) * V + A * dm V := by rw [dm_mul, add_mul, mul_assoc]; abel
    _ = A * (dm V + G * V) := by rw [ha, mul_add, mul_assoc, add_comm]
    _ = _ := by rw [hv, ← mul_assoc, ← he, mul_assoc]

private lemma D_res {r s : PosReal} (h : r.1 ≤ s.1) (f : TateDisk p s) :
    TateDisk.D (TateDisk.restrict h f) = TateDisk.restrict h (TateDisk.D f) :=
  TateDisk.ext fun _ => rfl

private lemma baseH_ode {h : Space p} (hh : Gauge h) :
    dm (baseH h) + (old p).map (baseRes p) * baseH h =
      baseH h * (conn p (rad p)).map (baseRes p) := by
  apply Matrix.ext
  intro i j
  simpa only [baseH, baseRes, dm, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, D_res,
    map_add, map_sum, map_mul] using congrArg (baseRes p) (H_ode hh i j)

private lemma frobH_ode {h : Space p} (hh : Gauge h) :
    dm (frobH h) + ((p : ℂ_[p]) • (old p).map (pull p)) * frobH h =
      frobH h * ((p : ℂ_[p]) • (conn p (rad p)).map (pull p)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  simpa only [frobH, pull, dm, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, D_tateFrobRes, map_add, map_sum, map_mul, smul_add] using
      congrArg (fun x => (p : ℂ_[p]) • pull p x) (H_ode hh i j)

private lemma pull_aux {r s t : PosReal} {k : ℕ} (hk : 0 < k)
    (h₁ : (PosReal.pow s k).1 ≤ t.1) (h₂ : t.1 ≤ (PosReal.pow r k).1) (h₃ : s.1 ≤ r.1)
    (f : TateDisk p (PosReal.pow r k)) :
    tateFrobRes k hk h₁ (TateDisk.restrict h₂ f) =
      TateDisk.restrict h₃ (TateDisk.frob k hk f) := by
  apply TateDisk.ext
  intro n
  simp only [coeff_tateFrobRes, TateDisk.coeff_restrict, TateDisk.coeff_frob]

private lemma base_aux {r s t u : PosReal} (h₁ : s.1 ≤ t.1) (h₂ : t.1 ≤ u.1)
    (h₃ : s.1 ≤ r.1) (h₄ : r.1 ≤ u.1) (f : TateDisk p u) :
    TateDisk.restrict h₁ (TateDisk.restrict h₂ f) =
      TateDisk.restrict h₃ (TateDisk.restrict h₄ f) := by
  apply TateDisk.ext
  intro n
  simp only [TateDisk.coeff_restrict]

private lemma aux_rad (p : ℕ) [Fact p.Prime] :
    (rad p).1 ≤ (PosReal.pow (dworkRadius p 3 (dworkC p)) p).1 :=
  (dworkRadius_mono dworkB_le_p_mul_dworkC).trans_eq (dworkRadius_mul p 3 (dworkC p))

private lemma pull_old (i j : Fin 3) :
    pull p (old p i j) = TateDisk.restrict (kr_le_orig p)
      (TateDisk.frob p (Fact.out : p.Prime).pos (dworkConnMatrixAtPow p 2 1 i j)) :=
  (congrArg (pull p) (dworkConnMatrixAtPow_restrict_dworkB p 2 1 i j).symm).trans
    (pull_aux (Fact.out : p.Prime).pos (krPow_le_rad p) (aux_rad p) (kr_le_orig p)
      (dworkConnMatrixAtPow p 2 1 i j))

private lemma base_old (i j : Fin 3) :
    baseRes p (old p i j) = TateDisk.restrict (kr_le_orig p)
      (TateDisk.restrict (dworkRadius_dworkC_le_pow p 2) (dworkConnMatrixAtPow p 2 1 i j)) :=
  (congrArg (baseRes p) (dworkConnMatrixAtPow_restrict_dworkB p 2 1 i j).symm).trans
    (base_aux (kr_le_rad p) (aux_rad p) (kr_le_orig p) (dworkRadius_dworkC_le_pow p 2)
      (dworkConnMatrixAtPow p 2 1 i j))

private lemma orig_ode (p : ℕ) [Fact p.Prime] :
    dm (orig p) + ((p : ℂ_[p]) • (old p).map (pull p)) * orig p =
      orig p * (old p).map (baseRes p) := by
  rw [Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  have ht := congrArg (TateDisk.restrict (kr_le_orig p)) (dworkFrobMatrixP_ode p 2 1 i j)
  simp only [map_add, map_smul, map_sum, map_mul] at ht
  simp only [dm, orig, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    D_res, pull_old, base_old]
  exact ht

private lemma restrict_conn (p : ℕ) [Fact p.Prime] (i j : Fin 3) :
    TateDisk.restrict (krPow_le_rad p) (conn p (rad p) i j) = G3 p i j := by
  have ht : TateDisk.restrict (krPow_le_rad p) (TateDisk.T : TateDisk p (rad p)) =
      TateDisk.T := TateDisk.ext fun _ => rfl
  simp only [G3, conn, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, nil3_apply, top3_apply,
    map_add, map_mul, map_smul, ht, apply_ite (TateDisk.restrict _), map_zero, map_one]

theorem mat_ode {h : Space p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) (i j : Fin 3) :
    TateDisk.D (mat h i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G3 p i k) * mat h k j =
      ∑ k, mat h i k *
        TateDisk.restrict (PosReal.le_pow (rk_gt p).le (Fact.out : p.Prime).one_le) (G3 p k j) := by
  have hu : IsUnit (frobH h) := (H_unit h hs).map (pull p).mapMatrix
  have he := transport hu (intertwine h hs) (frobH_ode hh) (baseH_ode hh) (orig_ode p)
  rw [Matrix.smul_mul] at he
  simp only [← restrict_conn]
  exact congrArg (fun x => x i j) he

end Dwork.Birch.Kl3
