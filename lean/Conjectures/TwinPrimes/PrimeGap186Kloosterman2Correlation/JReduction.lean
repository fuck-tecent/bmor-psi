import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JRadius
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.MatrixRelations
import Mathlib.Tactic.NoncommRing

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JReduction.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The row matrices intertwine the logarithmic connection on the parameter disk.
The calculation uses the two-sided inverse of R and does not invert an Euler block. -/

noncomputable section
namespace Dwork.Birch.JDisk

section Algebra

private theorem inverse_comm {A : Type*} [Ring A] {J R F : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F) : F * J = J * F := by
  calc
    _ = J * (R * F) * J := by rw [← mul_assoc, hl, one_mul]
    _ = J * F := by rw [← hf, mul_assoc, mul_assoc, hr, mul_one]

private theorem flat_step {A : Type*} [Ring A] {J R F L H : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F)
    (hc : R * L - L * R + (H * F - F * H) = 0) (hh : H * L = L * H) :
    (L - H * (J * F)) * H * J + H * -(J * F * J) =
      H * J * (L - (H + 1) * (J * F)) := by
  have hj := inverse_comm hl hr hf
  have h : L * J - J * F * H * J = J * L - J * H * (J * F) := by
    have h0 : L * J - J * L + (J * H * (J * F) - J * F * H * J) = 0 := by
      calc
        _ = (J * R) * L * J - J * L * (R * J) + (J * H * (F * J) - J * F * H * J) := by
          rw [hl, hr, hj, one_mul, mul_one]
        _ = J * (R * L - L * R + (H * F - F * H)) * J := by noncomm_ring
        _ = 0 := by rw [hc, mul_zero, zero_mul]
    apply sub_eq_zero.mp
    rw [← h0]
    abel
  calc
    _ = H * (L * J - J * F * H * J - J * F * J) := by
      rw [sub_mul, ← hh]
      noncomm_ring
    _ = _ := by rw [h, mul_assoc J F J, hj]; noncomm_ring

private theorem ode_step {A : Type*} [Ring A] {J R F L H G B B' : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F)
    (hc : R * L - L * R + (H * F - F * H) = 0) (hh : H * L = L * H)
    (hB : B' + G * B = B * (L - H * (J * F))) :
    B' * H * J + B * H * -(J * F * J) + G * (B * H * J) =
      B * H * J * (L - (H + 1) * (J * F)) := by
  calc
    _ = (B' + G * B) * H * J + B * H * -(J * F * J) := by noncomm_ring
    _ = B * ((L - H * (J * F)) * H * J + H * -(J * F * J)) := by rw [hB]; noncomm_ring
    _ = _ := by rw [flat_step hl hr hf hc hh]; simp only [mul_assoc]

variable {R : Type*} [CommRing R]

theorem F9_mul_R9 (x y : R) : F9 x y * R9 x y = R9 x y * F9 x y := by
  simp only [F9, R9, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, E1_mul_E2]
  module

theorem K_mul_L9 (R : Type*) [CommRing R] (i : ℕ) :
    K (N9 : Matrix I9 I9 R) i * L9 = L9 * K N9 i := by
  rw [K, add_mul, mul_add, Nat.cast_comm, N9_L9_comm]

theorem K_mul_F9 (x y : R) (i : ℕ) :
    R9 x y * L9 - L9 * R9 x y + (K N9 i * F9 x y - F9 x y * K N9 i) = 0 := by
  rw [K, add_mul, mul_add, Nat.cast_comm, add_sub_add_left_eq_sub]
  exact R9_L9_comm x y

end Algebra

section Derivatives

variable {p : ℕ} [Fact p.Prime] {r : PosReal} {ι : Type*}

theorem D_mat_mul [Fintype ι] (A B : Matrix ι ι (TateDisk p r)) :
    (A * B).map TateDisk.D = A.map TateDisk.D * B + A * B.map TateDisk.D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    TateDisk.D_mul, Finset.sum_add_distrib]

theorem D_mat_one [DecidableEq ι] :
    (1 : Matrix ι ι (TateDisk p r)).map TateDisk.D = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem D_mat_scale (x : TateDisk p r) (A : Matrix ι ι (TateDisk p r)) :
    (x • A).map TateDisk.D = TateDisk.D x • A + x • A.map TateDisk.D := by
  ext i j
  exact TateDisk.D_mul x (A i j)

theorem D_nat (n : ℕ) : TateDisk.D (n : TateDisk p r) = 0 := by
  simpa using (TateDisk.D_algebraMap (r := r) (n : ℂ_[p]))

theorem D_N9 : (N9 : Matrix I9 I9 (TateDisk p r)).map TateDisk.D = 0 := by
  ext i j
  simp [N9, N1, N2, Matrix.kroneckerMap_apply, nil3_apply, Matrix.one_apply,
    apply_ite TateDisk.D]

theorem D_L9 : (L9 : Matrix I9 I9 (TateDisk p r)).map TateDisk.D = 0 := by
  have h : TateDisk.D (3 : TateDisk p r) = 0 := D_nat 3
  ext i j
  simp [L9, N1, N2, Matrix.kroneckerMap_apply, nil3_apply, Matrix.one_apply,
    apply_ite TateDisk.D, h]

theorem D_K9 (n : ℕ) :
    (K (N9 : Matrix I9 I9 (TateDisk p r)) n).map TateDisk.D = 0 := by
  rw [K, Matrix.map_add _ (map_add TateDisk.D), D_N9, add_zero]
  ext i j
  rw [Matrix.map_apply, Matrix.natCast_apply, D_nat, Matrix.zero_apply]

theorem D_E1 : (E1 : Matrix I9 I9 (TateDisk p r)).map TateDisk.D = 0 := by
  ext i j
  simp [E1, Matrix.kroneckerMap_apply, top3_apply, Matrix.one_apply,
    apply_ite TateDisk.D]

theorem D_E2 : (E2 : Matrix I9 I9 (TateDisk p r)).map TateDisk.D = 0 := by
  ext i j
  simp [E2, Matrix.kroneckerMap_apply, top3_apply, Matrix.one_apply,
    apply_ite TateDisk.D]

theorem D_R9 (r : PosReal) (a b : ℂ_[p]) :
    (R9 (xVar r a) (yVar r b)).map TateDisk.D = F9 (xVar r a) (yVar r b) := by
  have h : (3 : ℂ_[p]) • xVar r a = 3 * xVar r a := by
    rw [Algebra.smul_def, map_ofNat]
  simp only [R9, F9, Matrix.map_add _ (map_add TateDisk.D), D_mat_one, D_mat_scale,
    D_xVar, D_yVar, h, D_E1, D_E2, smul_zero, add_zero, zero_add]

theorem D_J9 (r : PosReal) (a b : ℂ_[p]) :
    let x := xVar r a
    let y := yVar r b
    (J9 x y).map TateDisk.D = -(J9 x y * F9 x y * J9 x y) := by
  dsimp only
  have h := D_mat_mul (J9 (xVar r a) (yVar r b)) (R9 (xVar r a) (yVar r b))
  rw [J9_mul_R9, D_mat_one, D_R9] at h
  have hh := congrArg (· * J9 (xVar r a) (yVar r b)) h.symm
  rw [add_mul, mul_assoc _ (R9 _ _), R9_mul_J9, mul_one, zero_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem D_C9 (a b : ℂ_[p]) (k : ℕ) :
    let x := xVar (rb p) a
    let y := yVar (rb p) b
    (C9 a b k).map TateDisk.D + G9 x y * C9 a b k = C9 a b k * (L9 - K N9 k * Q9 x y) := by
  dsimp only
  induction k with
  | zero => rw [C9_zero, D_mat_one, mul_one, zero_add, K_zero, one_mul, G9]
  | succ k ih =>
    rw [C9_succ, Matrix.map_neg _ (map_neg TateDisk.D),
      Matrix.map_smul _ _ (map_smul TateDisk.D _), D_mat_mul, D_mat_mul, D_K9,
      mul_zero, add_zero, D_J9, mul_neg (G9 _ _), neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← neg_add, ← smul_add, K_succ]
    have hs := ode_step (J9_mul_R9 (xVar (rb p) a) (yVar (rb p) b))
      (R9_mul_J9 _ _) (F9_mul_R9 _ _) (K_mul_F9 _ _ k) (K_mul_L9 _ k) ih
    rw [hs]
    rfl

end Derivatives
end Dwork.Birch.JDisk
