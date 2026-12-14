import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairData
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Kl3Connection
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JRadius

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairODE.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# The two compatible Frobenius equations for the twisted tensor product
-/

noncomputable section
namespace Dwork.Birch.Pair
open PowerSeries
open scoped Kronecker

section Formal

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

def line (d : ℕ) (U V : Matrix ι ι R) : Matrix ι ι (PowerSeries R) :=
  U.map C + (X : PowerSeries R) ^ d • V.map C

theorem coeff_left_line (d : ℕ) (U V : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (n : ℕ) :
    (line d U V * A).map (coeff n) = U * A.map (coeff n) +
      if d ≤ n then V * A.map (coeff (n-d)) else 0 := by
  classical
  ext i j
  by_cases h : d ≤ n <;>
    simp only [line, add_mul, smul_mul_assoc, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_add, map_sum,
      coeff_X_pow_mul', coeff_C_mul, h, ite_true, ite_false, add_zero, Matrix.zero_apply]

theorem coeff_right_line (d : ℕ) (U V : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (n : ℕ) :
    (A * line d U V).map (coeff n) = A.map (coeff n) * U +
      if d ≤ n then A.map (coeff (n-d)) * V else 0 := by
  classical
  ext i j
  by_cases h : d ≤ n <;>
    simp only [line, mul_add, mul_smul_comm, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, map_add, map_sum,
      coeff_X_pow_mul', coeff_mul_C, h, ite_true, ite_false, add_zero, Matrix.zero_apply]

theorem coeff_equation (δ : PowerSeries R → PowerSeries R) (p n : ℕ)
    (U V W : Matrix ι ι R) (A : Matrix ι ι (PowerSeries R))
    (h : Equation δ (p : PowerSeries R) A (line p U W) (line 1 U V)) :
    (A.map δ).map (coeff n) + (p : R) • (U * A.map (coeff n) +
        if p ≤ n then W * A.map (coeff (n-p)) else 0) =
      A.map (coeff n) * U + if 0 < n then A.map (coeff (n-1)) * V else 0 := by
  have e := congrArg (fun Z : Matrix ι ι (PowerSeries R) => Z.map (coeff n)) h
  change (A.map δ + (p : PowerSeries R) • (line p U W * A)).map (coeff n) = _ at e
  have e' (Z : Matrix ι ι (PowerSeries R)) :
      ((p : PowerSeries R) • Z).map (coeff n) = (p : R) • Z.map (coeff n) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [Matrix.map_add _ (map_add _), e', coeff_left_line, coeff_right_line] at e
  exact e

end Formal

variable {p : ℕ} [Fact p.Prime]

theorem restrict_T {r s : PosReal} (h : r.1 ≤ s.1) :
    TateDisk.restrict h (TateDisk.T : TateDisk p s) = TateDisk.T :=
  TateDisk.ext fun _ => rfl

/-- Literal companion ODE on the input matrix. -/
def Input (K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p))) : Prop :=
  ∀ i j : Fin 3, TateDisk.D (K i j) +
    (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G3 p i k) * K k j =
    ∑ k, K i k * TateDisk.restrict
      (PosReal.le_pow (rk_gt p).le (Fact.out : p.Prime).one_le) (G3 p k j)

def TwistInput (θ : TateDisk p (rd p)) : Prop :=
  TateDisk.D θ = (dworkGamma p • TateDisk.T -
    ((p : ℂ_[p]) * dworkGamma p) • TateDisk.T ^ p) * θ

def cπ (p : ℕ) [Fact p.Prime] : TateDisk p (rc p) :=
  algebraMap ℂ_[p] _ (dworkGamma p)

def symb (d : ℕ) (x : TateDisk p (rc p)) :
    Matrix (Fin 3) (Fin 3) (PowerSeries (TateDisk p (rc p))) :=
  nil3 + ((C (cπ p) * X ^ d) * C x) • top3

set_option maxHeartbeats 900000 in
theorem scaled_ode {K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p))} (hK : Input K)
    (z : TateDisk p (rc p)) :
    Equation dj (p : PowerSeries (TateDisk p (rc p))) (K.map (scaled z))
      (symb p (cπ p ^ 2 * z ^ p)) (symb 1 (cπ p ^ 2 * z)) := by
  apply Matrix.ext
  intro i j
  have h := congrArg (scaled z) (hK i j)
  have h1 : C (cπ p) * X ^ p * C (cπ p ^ 2 * z ^ p) =
      C (cπ p) ^ 3 * (C z * X) ^ p := by simp only [map_mul, map_pow, mul_pow]; ring
  have h2 : C (cπ p) * X ^ 1 * C (cπ p ^ 2 * z) =
      C (cπ p) ^ 3 * (C z * X) := by simp only [map_mul, map_pow, pow_one]; ring
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, symb,
    dj_scaled, smul_eq_mul, h1, h2, nil3_apply, top3_apply]
  simpa only [map_add, scaled_smul, map_natCast, map_sum, map_mul, G3, Kl3.conn, Matrix.add_apply,
    Matrix.smul_apply, nil3_apply, top3_apply, map_smul, map_pow, TateDisk.frob_T,
    restrict_T, scaled_T, smul_eq_mul, apply_ite, map_one, map_zero, cπ] using h

theorem twist_ode {θ : TateDisk p (rd p)} (hθ : TwistInput θ) :
    dj (scaled (r := rc p) 1 θ) +
      (p : PowerSeries (TateDisk p (rc p))) * (C (cπ p) * X ^ p * scaled 1 θ) =
      scaled 1 θ * (C (cπ p) * X ^ 1) := by
  rw [dj_scaled, hθ, map_mul, map_sub, scaled_smul, scaled_smul, scaled_T, map_pow,
    scaled_T, map_one, one_mul, map_mul, map_natCast, map_mul, map_natCast, cπ]
  ring


theorem L9_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (L9 : Matrix I9 I9 R).map f = L9 := by
  ext i j
  simp [L9, N1, N2, Matrix.kroneckerMap_apply, nil3_apply, Matrix.one_apply, apply_ite f, map_ofNat f]

theorem lift_smul {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : R) (A : Matrix I9 I9 R) :
    (c • A).map f = (f c) • A.map f := by
  ext i j
  exact map_mul f c (A i j)

theorem R9_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    (R9 x y).map f = R9 (f x) (f y) := by
  simp only [R9, Matrix.map_add _ (map_add f), lift_smul, JDisk.E1_map, JDisk.E2_map,
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem F9_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    (F9 x y).map f = F9 (f x) (f y) := by
  simp only [F9, Matrix.map_add _ (map_add f), lift_smul, JDisk.E1_map, JDisk.E2_map,
    map_mul, map_ofNat]

theorem line_j (d : ℕ) (x y : TateDisk p (rc p)) :
    (C (cπ p) * X ^ d) • (1 : Matrix I9 I9 (PowerSeries (TateDisk p (rc p)))) +
        (symb d x ⊗ₖ 1 + 1 ⊗ₖ symb d y) = line d N9 (cπ p • R9 x y) := by
  rw [line, JDisk.N9_map, lift_smul, R9_map]
  simp only [N9, N1, N2, symb, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.smul_kronecker,
    Matrix.kronecker_smul, R9, E1, E2, smul_add, smul_smul, mul_comm (X ^ d : PowerSeries (TateDisk p (rc p))) _,
    mul_assoc]
  abel

theorem line_s (d : ℕ) (x y : TateDisk p (rc p)) :
    (0 : PowerSeries (TateDisk p (rc p))) • (1 : Matrix I9 I9 (PowerSeries (TateDisk p (rc p)))) +
        (((3 : PowerSeries (TateDisk p (rc p))) • symb d x) ⊗ₖ 1 + 1 ⊗ₖ symb d y) =
      line d L9 (cπ p • F9 x y) := by
  rw [line, L9_map, lift_smul, F9_map]
  simp only [zero_smul, zero_add, L9, N1, N2, symb, Matrix.add_kronecker, Matrix.kronecker_add,
    Matrix.smul_kronecker, Matrix.kronecker_smul, F9, E1, E2, smul_add, smul_smul,
    mul_left_comm, mul_comm]
  abel

variable {θ : TateDisk p (rd p)} {K : Matrix (Fin 3) (Fin 3) (TateDisk p (rk p))}
  (a b : ℂ_[p])

theorem form_j (hθ : TwistInput θ) (hK : Input K) :
    Equation dj (p : PowerSeries (TateDisk p (rc p))) (series θ K a b)
      (line p N9 (cπ p • R9 (cπ p ^ 2 * (a • TateDisk.T ^ 3) ^ p)
        (cπ p ^ 2 * (b • TateDisk.T) ^ p)))
      (line 1 N9 (cπ p • R9 (cπ p ^ 2 * (a • TateDisk.T ^ 3))
        (cπ p ^ 2 * (b • TateDisk.T)))) := by
  rw [← line_j, ← line_j]
  exact Equation.twist dj_mul (twist_ode hθ)
    (Equation.tensor dj_mul (scaled_ode hK _) (scaled_ode hK _))

theorem form_s (hK : Input K) (θ : TateDisk p (rd p)) :
    Equation ds (p : PowerSeries (TateDisk p (rc p))) (series θ K a b)
      (line p L9 (cπ p • F9 (cπ p ^ 2 * (a • TateDisk.T ^ 3) ^ p)
        (cπ p ^ 2 * (b • TateDisk.T) ^ p)))
      (line 1 L9 (cπ p • F9 (cπ p ^ 2 * (a • TateDisk.T ^ 3))
        (cπ p ^ 2 * (b • TateDisk.T)))) := by
  rw [← line_s, ← line_s]
  refine Equation.twist ds_mul ?_ (Equation.tensor ds_mul
    (Equation.scale (scaled_ode hK _) ?_) ?_)
  · have h0 : TateDisk.D (1 : TateDisk p (rc p)) = (0 : ℂ_[p]) • 1 := by simp
    simp [ds_scaled h0]
  · intro i j
    have h3 : TateDisk.D (a • (TateDisk.T : TateDisk p (rc p)) ^ 3) =
        (3 : ℂ_[p]) • (a • TateDisk.T ^ 3) := by
      rw [map_smul, TateDisk.D_pow _ 2, TateDisk.D_T, ← pow_succ, smul_comm]; norm_num
    simp only [Matrix.map_apply, ds_scaled h3, dj_scaled, map_ofNat]
  · have h1 : TateDisk.D (b • (TateDisk.T : TateDisk p (rc p))) =
        (1 : ℂ_[p]) • (b • TateDisk.T) := by simp
    have h := (scaled_ode hK (b • (TateDisk.T : TateDisk p (rc p)))).scale
      (δ' := ds) (a := 1) (by
        intro i j
        simp only [Matrix.map_apply, ds_scaled h1, dj_scaled, map_one])
    simpa only [one_smul] using h

def fp (p : ℕ) [Fact p.Prime] : TateDisk p (rb p) →+* TateDisk p (rc p) :=
  (TateDisk.frob p (Fact.out : p.Prime).pos).toRingHom

def rp (p : ℕ) [Fact p.Prime] : TateDisk p (rb p) →+* TateDisk p (rc p) :=
  (TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)).toRingHom

theorem fp_x {a : ℂ_[p]} (ha : a ^ p = a) :
    fp p (xVar (rb p) a) = cπ p ^ 2 * (a • TateDisk.T ^ 3) ^ p := by
  change TateDisk.frob p (Fact.out : p.Prime).pos (xVar (rb p) a) = _
  unfold rb
  rw [xVar, map_smul, map_pow, TateDisk.frob_T, smul_pow, ha, ← pow_mul,
    Nat.mul_comm p 3, pow_mul]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

theorem fp_y {b : ℂ_[p]} (hb : b ^ p = b) :
    fp p (yVar (rb p) b) = cπ p ^ 2 * (b • TateDisk.T) ^ p := by
  change TateDisk.frob p (Fact.out : p.Prime).pos (yVar (rb p) b) = _
  unfold rb
  rw [yVar, map_smul, TateDisk.frob_T, smul_pow, hb]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

theorem rp_x (a : ℂ_[p]) :
    rp p (xVar (rb p) a) = cπ p ^ 2 * (a • TateDisk.T ^ 3) := by
  change TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)
    (xVar (rb p) a) = _
  unfold rb
  rw [xVar, map_smul, map_pow, restrict_T]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

theorem rp_y (b : ℂ_[p]) :
    rp p (yVar (rb p) b) = cπ p ^ 2 * (b • TateDisk.T) := by
  change TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)
    (yVar (rb p) b) = _
  unfold rb
  rw [yVar, map_smul, restrict_T]
  simp only [Algebra.smul_def, cπ, map_mul, map_pow, mul_assoc]

theorem eq_j {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b)
    (hθ : TwistInput θ) (hK : Input K) (n : ℕ) :
    let R := R9 (xVar (rb p) a) (yVar (rb p) b)
    let M := m θ K a b
    (n : TateDisk p (rc p)) • M n + (p : TateDisk p (rc p)) •
      (N9 * M n + if p ≤ n then (cπ p • R.map (fp p)) * M (n-p) else 0) =
      M n * N9 + if 0 < n then M (n-1) * (cπ p • R.map (rp p)) else 0 := by
  dsimp only
  rw [R9_map, R9_map, fp_x ha, fp_y hb, rp_x, rp_y]
  have hD : ((series θ K a b).map dj).map (coeff n) =
      (n : TateDisk p (rc p)) • m θ K a b n := by
    apply Matrix.ext
    intro i j
    simp only [m, Matrix.map_apply, Matrix.smul_apply, coeff_dj, Nat.cast_smul_eq_nsmul]
  rw [← hD]
  exact coeff_equation _ p n _ _ _ _ (form_j a b hθ hK)

theorem eq_s {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b)
    (θ : TateDisk p (rd p)) (hK : Input K) (n : ℕ) :
    let F := F9 (xVar (rb p) a) (yVar (rb p) b)
    let M := m θ K a b
    (M n).map TateDisk.D + (p : TateDisk p (rc p)) •
      (L9 * M n + if p ≤ n then (cπ p • F.map (fp p)) * M (n-p) else 0) =
      M n * L9 + if 0 < n then M (n-1) * (cπ p • F.map (rp p)) else 0 := by
  dsimp only
  rw [F9_map, F9_map, fp_x ha, fp_y hb, rp_x, rp_y]
  have hD : ((series θ K a b).map ds).map (coeff n) = (m θ K a b n).map TateDisk.D := by
    apply Matrix.ext
    intro i j
    exact coeff_ds _ _
  rw [← hD]
  exact coeff_equation _ p n _ _ _ _ (form_s a b hK θ)

theorem atD_fp {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b)
    {s : ℂ_[p]} (hs : ‖s‖ ≤ 1) :
    (cπ p • (R9 (xVar (rb p) a) (yVar (rb p) b)).map (fp p)).map
        (TateDisk.eval s (hs.trans (rc_gt p).le)).toRingHom = Iter.atD a b (s ^ p) := by
  rw [lift_smul, R9_map, R9_map, fp_x ha, fp_y hb]
  simp only [cπ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, map_smul, TateDisk.eval_T,
    smul_eq_mul, mul_pow, ha, hb, Iter.atD, mul_assoc]
  rw [← pow_mul, Nat.mul_comm 3 p, pow_mul]

theorem atD_rp (a b : ℂ_[p]) {s : ℂ_[p]} (hs : ‖s‖ ≤ 1) :
    (cπ p • (R9 (xVar (rb p) a) (yVar (rb p) b)).map (rp p)).map
        (TateDisk.eval s (hs.trans (rc_gt p).le)).toRingHom = Iter.atD a b s := by
  rw [lift_smul, R9_map, R9_map, rp_x, rp_y]
  simp only [cπ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow, map_smul, TateDisk.eval_T,
    smul_eq_mul, Iter.atD, mul_assoc]

theorem step {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b)
    (hθ : TwistInput θ) (hK : Input K) : Iter.Step (m θ K a b) a b := by
  intro s hs n
  let e := (TateDisk.eval s (hs.trans (rc_gt p).le)).toRingHom
  have h := congrArg (fun Z : Matrix I9 I9 (TateDisk p (rc p)) => Z.map e)
    (eq_j ha hb hθ hK n)
  have hfp := atD_fp ha hb hs
  have hrp := atD_rp a b hs
  rw [lift_smul] at hfp hrp
  simp only [Matrix.map_add _ (map_add e), lift_smul, map_natCast,
    apply_ite (fun Z : Matrix I9 I9 (TateDisk p (rc p)) => Z.map e),
    Matrix.map_mul, Matrix.map_zero _ (map_zero e), JDisk.N9_map] at h
  dsimp only [e] at h
  rw [hfp, hrp] at h
  rw [add_comm] at h
  exact h.symm

end Dwork.Birch.Pair
