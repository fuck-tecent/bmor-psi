import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixMap
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Family

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.SixConnection.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Restriction of the explicit connection to the image of the tensor residue. -/
noncomputable section
namespace Dwork.Birch.Split

variable {R : Type*} [CommRing R]

private theorem pair_twist (x y : R) :
    Q9 x y = (3*x) • E1 + y • E2 - (4*x*y) • (E1 * E2) := by
  have he : (E1 : Matrix I9 I9 R) * E2 * E1 = 0 := by
    rw [E1_mul_E2, mul_assoc, E1_mul_E1, mul_zero]
  have h : (E1 : Matrix I9 I9 R) * E2 * E2 = 0 := by
    rw [mul_assoc, E2_mul_E2, mul_zero]
  simp only [Q9, J9, F9, add_mul, sub_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm,
    he, h, E1_mul_E1, E2_mul_E2, smul_zero]
  simp only [E1_mul_E2]
  module

variable {κ : Type*}

private theorem N1_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((N1 : Matrix I9 I9 R) * M) i j = ![0, M (0,i.2) j, M (1,i.2) j] i.1 := by
  rcases i with ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, N1, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases a <;> simp [Fin.sum_univ_three, nil3]

private theorem N2_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((N2 : Matrix I9 I9 R) * M) i j = ![0, M (i.1,0) j, M (i.1,1) j] i.2 := by
  rcases i with ⟨a,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [N2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases b <;> simp [Fin.sum_univ_three, nil3]

private theorem E1_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((E1 : Matrix I9 I9 R) * M) i j = ![M (2,i.2) j, 0, 0] i.1 := by
  rcases i with ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, E1, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases a <;> simp [Fin.sum_univ_three, top3]

private theorem E2_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((E2 : Matrix I9 I9 R) * M) i j = ![M (i.1,2) j, 0, 0] i.2 := by
  rcases i with ⟨a,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [E2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases b <;> simp [Fin.sum_univ_three, top3]

set_option maxHeartbeats 6000000 in
theorem connection_inc (x y : R) : G9 x y * inc = inc * G6 x y := by
  rw [G9, pair_twist, N9, L9]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    N1_mul, N2_mul, E1_mul, E2_mul]
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [inc, G6, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma cut6_of_intertwine {M : Matrix I9 I9 R} {A : Matrix (Fin 6) (Fin 6) R}
    (h : M * inc = inc * A) : cut6 M = A := by
  rw [cut6, Matrix.mul_assoc, h, ← Matrix.mul_assoc, pr_inc, Matrix.one_mul]

lemma connection_map {S : Type*} [CommRing S] (f : R →+* S) (x y : R) :
    (G9 x y).map f * inc = inc * (G6 x y).map f := by
  have h := congrArg (fun M => M.map f) (connection_inc x y)
  simpa only [Matrix.map_mul, inc_map] using h

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private lemma D_product {ι δ : Type*} [Fintype κ]
    (A : Matrix ι κ (TateDisk p r)) (B : Matrix κ δ (TateDisk p r)) :
    (A * B).map TateDisk.D = A.map TateDisk.D * B + A * B.map TateDisk.D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_sum,
    TateDisk.D_mul, Finset.sum_add_distrib]

lemma D_cut6 (M : Matrix I9 I9 (TateDisk p r)) :
    (cut6 M).map TateDisk.D = cut6 (M.map TateDisk.D) := by
  have hi : (inc : Matrix I9 (Fin 6) (TateDisk p r)).map TateDisk.D = 0 := by
    rw [← inc_map (Int.castRingHom (TateDisk p r))]
    ext i j
    simpa only [Matrix.map_apply, Int.coe_castRingHom, Matrix.zero_apply, map_intCast]
      using (TateDisk.D_algebraMap (r := r) ((inc (R := ℤ) i j : ℤ) : ℂ_[p]))
  have hpr : (pr : Matrix (Fin 6) I9 (TateDisk p r)).map TateDisk.D = 0 := by
    rw [← pr_map (Int.castRingHom (TateDisk p r))]
    ext i j
    simpa only [Matrix.map_apply, Int.coe_castRingHom, Matrix.zero_apply, map_intCast]
      using (TateDisk.D_algebraMap (r := r) ((pr (R := ℤ) i j : ℤ) : ℂ_[p]))
  simp only [cut6, D_product, hi, hpr, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma origin (a b : ℂ_[p]) (i j : Fin 6) :
    TateDisk.evalZero (G6 (xVar (rb p) a) (yVar (rb p) b) i j) = L6 i j := by
  fin_cases i <;> fin_cases j <;> simp [L6, G6, xVar, yVar, TateDisk.evalZero, map_ofNat]

lemma ode_cut6 (x y : TateDisk p (rb p)) (M : Matrix I9 I9 (TateDisk p (rc p)))
    (hm : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) (TateDisk p (rc p))))
    (h : ∀ i j, TateDisk.D (M i j) +
        (p : ℂ_[p]) • ∑ l, TateDisk.frob p (Fact.out : p.Prime).pos (G9 x y i l) * M l j =
      ∑ l, M i l * TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)
        (G9 x y l j)) (i j : Fin 6) :
    TateDisk.D (cut6 M i j) +
        (p : ℂ_[p]) • ∑ l, TateDisk.frob p (Fact.out : p.Prime).pos (G6 x y i l) * cut6 M l j =
      ∑ l, cut6 M i l * TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)
        (G6 x y l j) := by
  let f : TateDisk p (rb p) →+* TateDisk p (rc p) :=
    (TateDisk.frob p (Fact.out : p.Prime).pos).toRingHom
  let g : TateDisk p (rb p) →+* TateDisk p (rc p) :=
    (TateDisk.restrict (PosReal.le_pow (rc_gt p).le (Fact.out : p.Prime).one_le)).toRingHom
  have hmat : M.map TateDisk.D + (p : ℂ_[p]) • ((G9 x y).map f * M) =
      M * (G9 x y).map g := Matrix.ext fun i j => h i j
  have h' := congrArg cut6 hmat
  have hplus (A B : Matrix I9 I9 (TateDisk p (rc p))) :
      cut6 (A + (p : ℂ_[p]) • B) = cut6 A + (p : ℂ_[p]) • cut6 B := by
    simp only [cut6, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hplus, ← D_cut6, cut6_mul hm, cut6_of_intertwine (connection_map f x y),
    cut6_mul (show quotient * (G9 x y).map g * inc = 0 by
      rw [Matrix.mul_assoc, connection_map, ← Matrix.mul_assoc, quotient_inc, Matrix.zero_mul]),
    cut6_of_intertwine (connection_map g x y)] at h'
  exact congrFun (congrFun h' i) j

end Dwork.Birch.Split
