import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JDisk

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.JRadius.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! The nine-dimensional quotient row as a matrix on the parameter disk.
At the radii used here the ordinary entrywise supremum is enough. -/

noncomputable section
namespace Dwork.Birch.JDisk
open scoped Matrix.Norms.Elementwise

section Constants
variable {R S : Type*} [CommRing R] [CommRing S]

theorem N9_map (f : R →+* S) : (N9 : Matrix I9 I9 R).map f = N9 := by
  ext i j
  simp [N9, N1, N2, Matrix.kroneckerMap_apply, nil3_apply, Matrix.one_apply, apply_ite f]

theorem E1_map (f : R →+* S) : (E1 : Matrix I9 I9 R).map f = E1 := by
  ext i j
  simp [E1, Matrix.kroneckerMap_apply, top3_apply, Matrix.one_apply, apply_ite f]

theorem E2_map (f : R →+* S) : (E2 : Matrix I9 I9 R).map f = E2 := by
  ext i j
  simp [E2, Matrix.kroneckerMap_apply, top3_apply, Matrix.one_apply, apply_ite f]

private theorem map_smul_mat (f : R →+* S) (c : R) (A : Matrix I9 I9 R) :
    (c • A).map f = (f c) • A.map f := by
  ext i j
  exact map_mul f c (A i j)

theorem J9_map (f : R →+* S) (x y : R) : (J9 x y).map f = J9 (f x) (f y) := by
  simp only [J9, Matrix.map_add _ (map_add f), Matrix.map_mul,
    Matrix.map_sub _ (map_sub f), map_smul_mat, E1_map, E2_map, map_mul, map_ofNat,
    Matrix.map_one _ (map_zero f) (map_one f)]

theorem J9_split (x y : R) :
    J9 x y = (1 - x • E1) * (1 - y • E2) + (x*y) • (E1 * E2) := by
  rw [J9, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, two_mul, add_mul, add_smul]
  abel

end Constants

variable {p : ℕ} [Fact p.Prime]

def C9 (a b : ℂ_[p]) (k : ℕ) : Matrix I9 I9 (TateDisk p (rb p)) :=
  C N9 ((dworkGamma p)⁻¹ • J9 (xVar (rb p) a) (yVar (rb p) b)) k

@[simp] theorem C9_zero (a b : ℂ_[p]) : C9 a b 0 = 1 := rfl

theorem C9_succ (a b : ℂ_[p]) (k : ℕ) :
    C9 a b (k+1) = - ((dworkGamma p)⁻¹ •
      (C9 a b k * K N9 k * J9 (xVar (rb p) a) (yVar (rb p) b))) := by
  rw [C9, C_succ, Matrix.mul_smul, C9]

theorem C9_succ_factor (a b : ℂ_[p]) (k : ℕ) :
    ∃ H, C9 a b (k+1) = N9 * H := C_succ_factor _ _ _

theorem invJ9_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ (rb p).1) :
    ((dworkGamma p)⁻¹ • J9 (xVar (rb p) a) (yVar (rb p) b)).map (TateDisk.eval z hz) =
      (dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ 3) (dworkGamma p ^ 2 * b * z) := by
  let f := TateDisk.eval z hz
  rw [Matrix.map_smul _ _ (map_smul f _)]
  congr 1
  have h := J9_map f.toRingHom (xVar (rb p) a) (yVar (rb p) b)
  simpa [f,xVar,yVar] using h

theorem C9_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ (rb p).1) (k : ℕ) :
    (C9 a b k).map (TateDisk.eval z hz) =
      C N9 ((dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ 3)
        (dworkGamma p ^ 2 * b * z)) k := by
  let f := TateDisk.eval z hz
  have he := C_map f.toRingHom N9 ((dworkGamma p)⁻¹ • J9 (xVar (rb p) a) (yVar (rb p) b)) k
  rw [N9_map] at he
  exact he.trans (congrArg (fun B => C N9 B k) (invJ9_eval a b z hz))

section Norms

theorem norm_N9_le (R : Type*) [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] :
    ‖(N9 : Matrix I9 I9 R)‖ ≤ 1 := by
  refine (norm_mat_add_le _ _).trans (max_le ?_ ?_) <;>
    refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_ <;>
    simp only [N1, N2, Matrix.kroneckerMap_apply, Matrix.one_apply, nil3_apply] <;>
    split_ifs <;> simp

private theorem norm_E_le {R : Type*} [NormedCommRing R] [NormOneClass R] :
    ‖(E1 : Matrix I9 I9 R)‖ ≤ 1 ∧ ‖(E2 : Matrix I9 I9 R)‖ ≤ 1 := by
  constructor <;> refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_ <;>
    simp only [E1,E2, Matrix.kroneckerMap_apply, Matrix.one_apply, top3_apply] <;>
    split_ifs <;> simp

private theorem norm_extra_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] {x y : R} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) :
    ‖(x*y) • (E1 * E2 : Matrix I9 I9 R)‖ ≤ u*v := by
  have hu := (norm_nonneg _).trans hx
  have hv := (norm_nonneg _).trans hy
  have h : ‖(E1 * E2 : Matrix I9 I9 R)‖ ≤ 1 :=
    (norm_mat_mul_le _ _).trans ((mul_le_mul norm_E_le.1 norm_E_le.2
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (norm_smul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hu)) h
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

private theorem norm_factor_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] {E : Matrix I9 I9 R} (hE : ‖E‖ ≤ 1) {x : R} {c : ℝ}
    (h1 : 1 ≤ c) (hx : ‖x‖ ≤ c) : ‖1 - x • E‖ ≤ c := by
  rw [sub_eq_add_neg]
  refine (norm_mat_add_le _ _).trans (max_le (norm_mat_one_le.trans h1) ?_)
  rw [norm_neg]
  exact (norm_smul_le _ _).trans ((mul_le_mul hx hE (norm_nonneg _)
    (zero_le_one.trans h1)).trans_eq (mul_one _))

theorem gamma_pos (p : ℕ) [Fact p.Prime] : 0 < ‖dworkGamma p‖ := by
  rw [norm_dworkGamma]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

theorem gamma_ne (p : ℕ) [Fact p.Prime] : dworkGamma p ≠ 0 :=
  norm_pos_iff.mp (gamma_pos p)

private theorem gamma_rb (hp : 64 < p) : 1 ≤ ‖dworkGamma p‖ ^ 2 * (rb p).1 := by
  have hh : (64 : ℝ) < p := by exact_mod_cast hp
  have h : (1 : ℝ) < p := by linarith
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans h
  rw [norm_dworkGamma, rb_val, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0]
  apply Real.one_le_rpow h.le
  norm_num
  field_simp
  linarith

private theorem rb_four (p : ℕ) [Fact p.Prime] : (rb p).1 ^ 4 = (re p).1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [rb_val, re_val, ← Real.rpow_mul_natCast hp0.le]
  norm_num

theorem norm_invJ9_lt (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(dworkGamma p)⁻¹ • J9 (xVar (rb p) a) (yVar (rb p) b)‖ < (re p).1 := by
  have h₁ := gamma_rb hp
  have h₂ : 1 ≤ ‖dworkGamma p‖ ^ 2 * (rb p).1 ^ 3 :=
    h₁.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (rb_gt p).le (by decide : 3 ≠ 0)) (sq_nonneg _))
  have hx : ‖xVar (rb p) a‖ ≤ ‖dworkGamma p‖ ^ 2 * (rb p).1 ^ 3 := by
    rw [xVar, norm_smul, norm_mul, norm_pow, ha, mul_one]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp
  have hy : ‖yVar (rb p) b‖ ≤ ‖dworkGamma p‖ ^ 2 * (rb p).1 := by
    rw [yVar, norm_smul, norm_mul, norm_pow, hb, mul_one, TateDisk.norm_T]
  have hg := gamma_pos p
  have hlt := norm_dworkGamma_lt_one (p := p)
  rw [norm_smul, norm_inv, J9_split]
  calc
    _ ≤ ‖dworkGamma p‖⁻¹ * ((‖dworkGamma p‖ ^ 2 * (rb p).1 ^ 3) *
        (‖dworkGamma p‖ ^ 2 * (rb p).1)) :=
      mul_le_mul_of_nonneg_left ((norm_mat_add_le _ _).trans (max_le
        ((norm_mat_mul_le _ _).trans (mul_le_mul (norm_factor_le norm_E_le.1 h₂ hx)
          (norm_factor_le norm_E_le.2 h₁ hy) (norm_nonneg _) (zero_le_one.trans h₂)))
        (norm_extra_le hx hy))) (by positivity)
    _ = ‖dworkGamma p‖ ^ 3 * (re p).1 := by
      rw [← rb_four]
      field_simp
    _ < _ := mul_lt_of_lt_one_left (re p).2 (pow_lt_one₀ hg.le hlt (by decide))

theorem norm_C9 (hp : 64 < p) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖C9 a b k‖ ≤ (re p).1 ^ k :=
  norm_C (norm_N9_le _) (norm_invJ9_lt hp ha hb).le k

theorem norm_invJ9_eval_lt (hp : 64 < p) {a b z : ℂ_[p]} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖(dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ 3) (dworkGamma p ^ 2 * b * z)‖ <
      (re p).1 := by
  rw [← invJ9_eval a b z (hz.trans (rb_gt p).le)]
  refine lt_of_le_of_lt ((Matrix.norm_le_iff (norm_nonneg _)).mpr ?_) (norm_invJ9_lt hp ha hb)
  intro i j
  exact (TateDisk.norm_eval_le z (hz.trans (rb_gt p).le) _).trans (Matrix.norm_apply_le_norm _)

end Norms

theorem N9_zero_of_wt {R : Type*} [CommRing R] {i j : I9}
    (h : i.1.val + i.2.val ≤ j.1.val + j.2.val) : (N9 : Matrix I9 I9 R) i j = 0 := by
  simp only [N9, N1, N2, Matrix.add_apply, Matrix.kroneckerMap_apply, nil3_apply,
    Matrix.one_apply]
  split_ifs <;> simp
  all_goals omega

private theorem C_origin {R : Type*} [CommRing R] (z : R) (k : ℕ) {i j : I9}
    (h : i.1.val + i.2.val ≤ j.1.val + j.2.val) :
    C N9 (z • (1 : Matrix I9 I9 R)) (k+1) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    simp [C_succ, N9_zero_of_wt h]
  | succ k ih =>
    rw [C_succ, Matrix.mul_smul, mul_one, Matrix.neg_apply, Matrix.smul_apply]
    suffices (C N9 (z • (1 : Matrix I9 I9 R)) (k+1) * K (N9 : Matrix I9 I9 R) (k+1)) i j = 0 by
      rw [this, smul_zero, neg_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hh : i.1.val + i.2.val ≤ l.1.val + l.2.val
    · rw [ih hh, zero_mul]
    have hl : l.1.val + l.2.val < j.1.val + j.2.val := by omega
    have hne : l ≠ j := by intro he; subst l; omega
    simp [K, Matrix.natCast_apply, hne, N9_zero_of_wt hl.le]

theorem C9_succ_evalZero (a b : ℂ_[p]) (k : ℕ) {i j : I9}
    (h : i.1.val + i.2.val ≤ j.1.val + j.2.val) :
    TateDisk.evalZero (C9 a b (k+1) i j) = 0 := by
  change (C9 a b (k+1)).map (TateDisk.eval 0 (by simp [(rb p).2.le])) i j = 0
  rw [C9_eval]
  simp only [J9, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_smul, sub_zero, add_zero]
  exact C_origin _ k h

end Dwork.Birch.JDisk
