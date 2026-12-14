import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PairFrob

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PairBoundary.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# The boundary term in the logarithmic connection
At every index divisible by p, the two logarithmic equations combine
to give the difference of consecutive boundary terms.
-/

noncomputable section
namespace Dwork.Birch.Pair
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime]

def prev (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (k : ℕ) :=
  if p ≤ p*k then m (p*k-p) else 0

def tailCoeff (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (k : ℕ) :=
  if 0 < p*k then m (p*k-1) else 0

variable (p : ℕ) [Fact p.Prime] (hp : 64 < p)

def boundary (a b : ℂ_[p]) (k : ℕ) :=
  let x := xVar (rb p) a
  let y := yVar (rb p) b
  let X := prev (pairCoeff p hp a b) k
  p • (P a b k * ((cπ p • (F9 x y).map (fp p)) * X -
    (cπ p • (R9 x y).map (fp p)) * X * (Q9 x y).map (rp p)))

theorem boundary_zero (a b : ℂ_[p]) : boundary p hp a b 0 = 0 := by
  simp [boundary, prev, (Fact.out : p.Prime).pos.ne']

theorem boundary_succ (a b : ℂ_[p]) (k : ℕ) :
    let Q := Q9 (xVar (rb p) a) (yVar (rb p) b)
    let M := pairCoeff p hp a b (p*k)
    boundary p hp a b (k+1) = p •
      (P a b k * JDisk.K N9 k * (M * Q.map (rp p) - Q.map (fp p) * M)) := by
  have hprev : prev (pairCoeff p hp a b) (k+1) = pairCoeff p hp a b (p*k) := by
    simp only [prev, mul_add, mul_one, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
  dsimp only [boundary]
  rw [hprev, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    ← smul_sub, Matrix.mul_smul, ← Matrix.smul_mul, P_succ]
  have hJ (x y : TateDisk p (rb p)) :
      (J9 x y).map (fp p) * (R9 x y).map (fp p) = 1 := by
    rw [← Matrix.map_mul, J9_mul_R9, Matrix.map_one _ (map_zero (fp p)) (map_one (fp p))]
  have hQ (x y : TateDisk p (rb p)) :
      (J9 x y).map (fp p) * (F9 x y).map (fp p) = (Q9 x y).map (fp p) := by
    rw [← Matrix.map_mul, Q9]
  rw [neg_mul, mul_assoc, mul_sub, ← mul_assoc, hQ, ← mul_assoc _ _ ((Q9 _ _).map (rp p)),
    ← mul_assoc _ _ (pairCoeff _ _ _ _ _), hJ, one_mul, ← mul_neg, neg_sub]

theorem prev_j {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b) (k : ℕ) :
    let R := R9 (xVar (rb p) a) (yVar (rb p) b)
    let M := pairCoeff p hp a b
    p • (JDisk.K N9 k * M (p*k) + (cπ p • R.map (fp p)) * prev M k) =
      M (p*k) * N9 + tailCoeff M k * (cπ p • R.map (rp p)) := by
  have h := eq_j ha hb (θ := AH.theta p hp) (K := KMat p hp)
    (AH.D_theta p hp) (KMat_ode p hp) (p*k)
  dsimp only
  rw [prev, tailCoeff, mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [JDisk.K, add_mul, ← nsmul_eq_mul, smul_add]
  simp only [Nat.cast_smul_eq_nsmul, smul_add, ← add_assoc, mul_smul] at h
  exact h

theorem prev_s {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b) (k : ℕ) :
    let x := xVar (rb p) a
    let y := yVar (rb p) b
    let M := pairCoeff p hp a b
    (M (p*k)).map TateDisk.D + p • (L9 * M (p*k) +
      (cπ p • (F9 x y).map (fp p)) * prev M k) =
    M (p*k) * L9 + tailCoeff M k *
      ((cπ p • (R9 x y).map (rp p)) * (Q9 x y).map (rp p)) := by
  dsimp only
  rw [prev, tailCoeff, mul_ite, ite_mul, mul_zero, zero_mul,
    Matrix.smul_mul _ ((R9 _ _).map (rp p)), ← Matrix.map_mul, Q9, ← mul_assoc (R9 _ _), R9_mul_J9, one_mul]
  have h := eq_s ha hb (K := KMat p hp) (AH.theta p hp) (KMat_ode p hp) (p*k)
  simp only [Nat.cast_smul_eq_nsmul] at h
  exact h

theorem term_difference {a b : ℂ_[p]} (ha : a ^ p = a) (hb : b ^ p = b) (k : ℕ) :
    let G := G9 (xVar (rb p) a) (yVar (rb p) b)
    let U := A9Term p hp a b k
    U.map TateDisk.D + p • (G.map (fp p) * U) - U * G.map (rp p) =
      boundary p hp a b (k+1) - boundary p hp a b k := by
  let x := xVar (rb p) a
  let y := yVar (rb p) b
  let M := pairCoeff p hp a b
  have hu := D_P a b k
  simp only [Nat.cast_smul_eq_nsmul] at hu
  have hG : (G9 x y).map (rp p) = L9 - N9 * (Q9 x y).map (rp p) := by
    rw [G9, Matrix.map_sub _ (map_sub (rp p)), L9_map, Matrix.map_mul, JDisk.N9_map]
  change ((P a b k * M (p*k)).map TateDisk.D +
    p • ((G9 x y).map (fp p) * (P a b k * M (p*k))) -
    (P a b k * M (p*k)) * (G9 x y).map (rp p)) = _
  rw [JDisk.D_mat_mul, hG, boundary_succ]
  exact project_identity p (P a b k) ((P a b k).map TateDisk.D) ((G9 x y).map (fp p))
    L9 (JDisk.K N9 k) ((Q9 x y).map (fp p)) (M (p*k)) ((M (p*k)).map TateDisk.D)
    (cπ p • (R9 x y).map (fp p)) (cπ p • (F9 x y).map (fp p)) (tailCoeff M k)
    (cπ p • (R9 x y).map (rp p)) N9 ((Q9 x y).map (rp p)) (prev M k)
    hu (prev_s p hp ha hb k) (prev_j p hp ha hb k)

theorem norm_boundary_succ (a b : ℂ_[p]) (k : ℕ) :
    let Q := Q9 (xVar (rb p) a) (yVar (rb p) b)
    ‖boundary p hp a b (k+1)‖ ≤
      (‖P a b k‖ * ‖pairCoeff p hp a b (p*k)‖) *
        ((p : ℝ) * (‖Q.map (rp p)‖ + ‖Q.map (fp p)‖)) := by
  let Q := Q9 (xVar (rb p) a) (yVar (rb p) b)
  let M := pairCoeff p hp a b (p*k)
  have hl : ‖P a b k * JDisk.K N9 k‖ ≤ ‖P a b k‖ :=
    (JDisk.norm_mat_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (JDisk.norm_K (JDisk.norm_N9_le _) _))
  have hr : ‖M * Q.map (rp p) - Q.map (fp p) * M‖ ≤
      ‖M‖ * ‖Q.map (rp p)‖ + ‖Q.map (fp p)‖ * ‖M‖ :=
    (norm_sub_le _ _).trans (add_le_add (JDisk.norm_mat_mul_le _ _) (JDisk.norm_mat_mul_le _ _))
  rw [boundary_succ]
  refine norm_nsmul_le.trans (mul_le_mul_of_nonneg_left
    ((JDisk.norm_mat_mul_le _ _).trans (mul_le_mul hl hr (norm_nonneg _) (norm_nonneg _)))
    (Nat.cast_nonneg p)) |>.trans ?_
  dsimp only [M, Q]
  exact le_of_eq (by ring)

theorem boundary_tends {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (boundary p hp a b) atTop (𝓝 0) := by
  let Q := Q9 (xVar (rb p) a) (yVar (rb p) b)
  have h := (term_tends hp ha hb (pairCoeff_bound p hp ha hb)).mul_const
    ((p : ℝ) * (‖Q.map (rp p)‖ + ‖Q.map (fp p)‖))
  rw [zero_mul] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (norm_boundary_succ p hp a b) h

end Dwork.Birch.Pair
