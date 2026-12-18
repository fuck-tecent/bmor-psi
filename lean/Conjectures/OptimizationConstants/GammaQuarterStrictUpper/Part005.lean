import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part002
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part003
import Conjectures.OptimizationConstants.GammaQuarterStrictUpper.Part004

-- 来源单元：GammaSquareJets
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
namespace GammaMeasure
open Finset PowerSeries
noncomputable section


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def jetMass (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) := ∑ i ∈ range n, ‖coeff i F‖ / R^i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (F : ℂ⟦X⟧) : 0 ≤ jetMass R n F :=
  sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hR _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_mul {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F*G) ≤ jetMass R n F * jetMass R n G := by
  let w (F : ℂ⟦X⟧) (i : ℕ) := ‖coeff i F‖ / R^i
  change (∑ i ∈ range n, w (F*G) i) ≤ _
  calc
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (i+1), w F k * w G (i-k) := by
      apply sum_le_sum; intro i _
      unfold w
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR.le i)).trans_eq
      rw [sum_div]
      apply sum_congr rfl; intro k hk
      rw [norm_mul,← mul_div_mul_comm,← pow_add,Nat.add_sub_of_le (by simpa using hk : k ≤ i)]
    _ = ∑ i ∈ range n, ∑ k ∈ range (n-i), w F i * w G k := by
      simpa using sum_range_diag_flip n (fun k l ↦ w F k * w G l)
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range n, w F i * w G k := by
      apply sum_le_sum; intro i _
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      intros; dsimp [w]; positivity
    _ = _ := by simp only [jetMass,w,← mul_sum,← sum_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_add {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F+G) ≤ jetMass R n F + jetMass R n G := by
  unfold jetMass
  rw [← sum_add_distrib]
  apply sum_le_sum; intro i _
  rw [map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR.le _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_C_mul (R : ℝ) (n : ℕ) (c : ℂ) (F : ℂ⟦X⟧) :
    jetMass R n (C c * F) = ‖c‖ * jetMass R n F := by
  simp only [jetMass, coeff_C_mul, norm_mul, mul_div_assoc, mul_sum]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_C (R : ℝ) (n : ℕ) (c : ℂ) :
    jetMass R n (C c) ≤ ‖c‖ := by
  cases n with
  | zero => simp [jetMass]
  | succ n => simp [jetMass,coeff_C, sum_range_succ']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_X_mul (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) (X*F) = jetMass R n F / R := by
  simp [jetMass,sum_range_succ',coeff_succ_X_mul,pow_succ, ← sum_div,
    div_mul_eq_div_div]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_X_sq {R : ℝ} (hR : 0 < R) (n : ℕ) :
    jetMass R n (X^2) ≤ 1/R^2 := by
  cases n with
  | zero => simp only [jetMass, range_zero, coeff_X_pow, sum_empty, one_div, inv_nonneg]; positivity
  | succ n =>
    rw [pow_two,jetMass_X_mul]
    cases n with
    | zero => simp only [jetMass, range_zero, sum_empty, zero_div, one_div, inv_nonneg]; positivity
    | succ n =>
      rw [show (X:ℂ⟦X⟧) = X* C 1 by simp,jetMass_X_mul]
      have h := jetMass_C R n 1
      simp only [norm_one] at h
      rw [← div_mul_eq_div_div, ← pow_two]
      exact div_le_div_of_nonneg_right h (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_mul_prev {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧)
    (hF : constantCoeff F = 0) :
    jetMass R (n+1) (F*G) ≤ jetMass R (n+1) F * jetMass R n G := by
  obtain ⟨U,rfl⟩ := X_dvd_iff.mpr hF
  rw [mul_assoc,jetMass_X_mul,jetMass_X_mul]
  exact (div_le_div_of_nonneg_right (jetMass_mul hR n U G) hR.le).trans_eq (by ring)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_branch_mass (T : ℂ⟦X⟧) (hz : constantCoeff T = 0)
    (eqn : T * (1 - T) * (1 - 2 * T) = X ^ 2) (n : ℕ) : jetMass 4 n T ≤ 1 / 8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have rep : T = X^2 + T * (C 3*T + C (-2)*T^2) := by
      simp only [map_neg,map_ofNat]
      linear_combination eqn
    have ln := jetMass_nonneg (by norm_num : (0:ℝ) ≤ 4) n T
    have upper : jetMass 4 n (C 3*T+C (-2)*T^2) ≤ 3*(1/8)+2*(1/8)^2 := by
      apply (jetMass_add (by norm_num) _ _ _).trans
      rw [jetMass_C_mul,jetMass_C_mul,pow_two]
      norm_num
      have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n T T).trans (mul_le_mul ih ih ln (by
          norm_num))
      linarith
    have h := jetMass_add (by norm_num : (0:ℝ)<4) (n+1) (X^2) (T*(C 3*T+C (-2)*T^2))
    rw [← rep] at h
    have hp := (jetMass_mul_prev (by norm_num : (0:ℝ)<4) n T _ hz).trans
      (mul_le_mul_of_nonneg_left upper (jetMass_nonneg (by norm_num) _ _))
    linarith [jetMass_X_sq (by norm_num : (0:ℝ)<4) (n+1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareCubic : ℤ⟦X⟧ := X * (1-X) * (1-2*X)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem squareCubic_linear : coeff 1 squareCubic = 1 := by
  rw [squareCubic,mul_assoc,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff]; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareBranch : ℤ⟦X⟧ :=
  subst (X^2 : ℤ⟦X⟧) (squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareHorizontal : ℤ⟦X⟧ := 1-2*squareBranch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareJacobian : ℤ⟦X⟧ := 1-6*squareBranch+6*squareBranch^2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareRate : ℤ⟦X⟧ := squareJacobian.invOfUnit 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_branch_origin : constantCoeff squareBranch = 0 := by
  simp [squareBranch,constantCoeff_subst_X_pow (by decide : 2 ≠ 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_branch_cubic : squareBranch*(1-squareBranch)*(1-2*squareBranch) = X^2 := by
  let Q := squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one)
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit ..
  have h := subst_substInvOfIsUnit_right squareCubic (by simp [squareCubic]) (squareCubic_linear
      ▸ isUnit_one)
  change subst Q squareCubic = X at h
  rw [squareCubic,← coe_substAlgHom hQ,map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,
    coe_substAlgHom,subst_X hQ] at h
  have hh := congrArg (substAlgHom (R:=ℤ) (HasSubst.X_pow (by decide : 2 ≠ 0)
    (R:=ℤ))) h
  rw [map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,coe_substAlgHom,
      subst_X (HasSubst.X_pow (by decide : 2 ≠ 0))] at hh
  exact hh

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_rate_inverse : squareJacobian * squareRate = 1 := by
  apply mul_invOfUnit
  simp [squareJacobian,square_branch_origin]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareVertical {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) : K⟦X⟧ :=
  PowerSeries.mk fun t ↦ match t with
    | 0 => -2*(row:K)*x
    | n+1 => -((coeff n (squareHorizontal*squareRate):ℤ) + y*(coeff n squareRate:ℤ))/(n+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def squareRawJet {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) (i j t : ℕ) : K :=
  coeff t ((squareHorizontal.map (Int.castRingHom K))^i*(squareVertical row x y)^j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_primitive_ode {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) :
    derivative (squareVertical row x y) =
      -((squareHorizontal.map (Int.castRingHom K) + C y)*squareRate.map (Int.castRingHom K)) := by
  ext n
  rw [coeff_derivative, map_neg,add_mul,map_add,coeff_C_mul,← map_mul,coeff_map,coeff_map]
  simp only [squareVertical,coeff_mk,Int.coe_castRingHom]
  field_simp


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_horizontal_rate (n : ℕ) :
    jetMass 4 n (squareHorizontal.map (Int.castRingHom ℂ)) ≤ 5/4 ∧ jetMass 4 n (squareRate.map (Int.castRingHom ℂ)) ≤ 32/5 := by
  have z : constantCoeff (squareBranch.map (Int.castRingHom ℂ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  have ht := square_branch_mass (squareBranch.map (Int.castRingHom ℂ)) z cubic n
  have eqX : (squareHorizontal.map (Int.castRingHom ℂ)) = C 1 + C (-2)*(squareBranch.map (Int.castRingHom ℂ)) := by
    simp only [squareHorizontal,map_sub,map_mul,map_one,map_neg,map_ofNat]; ring
  have boundX := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) (C (-2)*(squareBranch.map (Int.castRingHom ℂ)))
  rw [← eqX,jetMass_C_mul] at boundX
  have c1 := jetMass_C 4 n 1
  norm_num at boundX c1
  refine ⟨by linarith, ?_⟩
  have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
  simp only [squareJacobian,map_mul,map_one,map_add,map_sub,map_ofNat,map_pow] at inv
  have rep : (squareRate.map (Int.castRingHom ℂ)) = C 1 + (C 6*(squareBranch.map (Int.castRingHom ℂ)) + C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)*(squareRate.map (Int.castRingHom ℂ)) := by
    simp only [map_one,map_ofNat,map_neg]
    linear_combination inv
  have hpos := jetMass_nonneg (by norm_num : (0:ℝ)≤4) n (squareBranch.map (Int.castRingHom ℂ))
  have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n (squareBranch.map (Int.castRingHom ℂ)) (squareBranch.map (Int.castRingHom ℂ))).trans (mul_le_mul ht ht hpos (by
      norm_num))
  have sum := jetMass_add (by norm_num : (0:ℝ)<4) n (C 6*(squareBranch.map (Int.castRingHom ℂ))) (C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)
  rw [jetMass_C_mul,jetMass_C_mul,pow_two] at sum
  norm_num at sum
  have ku : jetMass 4 n (C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2) ≤ 27/32 := by
    simp only [pow_two,map_neg,neg_mul]; linarith
  have pr := (jetMass_mul (by norm_num : (0:ℝ)<4) n (C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2) (squareRate.map (Int.castRingHom ℂ))).trans
    (mul_le_mul_of_nonneg_right ku (jetMass_nonneg (by norm_num) _ _))
  have e := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) ((C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)*(squareRate.map (Int.castRingHom ℂ)))
  rw [← rep,map_one] at e
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_neg (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R n (-F) = jetMass R n F := by simp [jetMass]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_primitive {R : ℝ} (hR : 0 < R) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) F ≤ ‖coeff 0 F‖ + jetMass R n (derivative F) / R := by
  simp only [jetMass,sum_range_succ',pow_zero,div_one]
  rw [add_comm,add_le_add_iff_left,sum_div]
  apply sum_le_sum; intro k _
  rw [coeff_derivative,norm_mul,← div_mul_eq_div_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (norm_nonneg _)
  have ek : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
  rw [ek]; linarith [Nat.cast_nonneg (α:=ℝ) k]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_vertical_mass (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (n : ℕ) :
    jetMass 4 n (squareVertical row x y) ≤ (M+4)*A := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have ha := zero_le_one.trans hA
  cases n with
  | zero => simp only [jetMass, range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have bound := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y)
    rw [square_primitive_ode,jetMass_neg] at bound
    have z : ‖coeff 0 (squareVertical row x y)‖ ≤ M*A := by
      simp only [squareVertical,coeff_mk,norm_mul,norm_neg,Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr hx (norm_nonneg _) hm
    obtain ⟨hxg,hbg⟩ := square_horizontal_rate n
    have h1 := (jetMass_add (by norm_num : (0:ℝ)<4) n (squareHorizontal.map (Int.castRingHom ℂ)) (C y)).trans
      (add_le_add hxg ((jetMass_C _ n y).trans hy))
    have h2 := (jetMass_mul (by norm_num : (0:ℝ)<4) n ((squareHorizontal.map (Int.castRingHom ℂ))+C y) (squareRate.map (Int.castRingHom ℂ))).trans
      (mul_le_mul h1 hbg (jetMass_nonneg (by norm_num) _ _) (by positivity))
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_pow {R U : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (n : ℕ) (F : ℂ⟦X⟧)
    (hF : jetMass R n F ≤ U) (j : ℕ) : jetMass R n (F^j) ≤ U^j := by
  induction j with
  | zero => simpa using jetMass_C R n 1
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (jetMass_mul hR _ _ _).trans
      (mul_le_mul ih hF (jetMass_nonneg hR.le _ _) (pow_nonneg (zero_le_one.trans hU) _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_coeff {R : ℝ} (hR : 0 < R) (F : ℂ⟦X⟧) (t : ℕ) :
    ‖coeff t F‖ ≤ R^t * jetMass R (t+1) F := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos hR t)]
  exact single_le_sum (fun i _ ↦ div_nonneg (norm_nonneg (coeff i F)) (pow_nonneg hR.le i))
    (mem_range.mpr (Nat.lt_succ_self t))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_raw_arch (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (i j t : ℕ) :
    ‖squareRawJet row x y i j t‖ ≤ 4^t * ((5/4)^i * ((M+4)*A)^j) := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (jetMass_mul (by norm_num : (0:ℝ)<4) _ _ _).trans
  exact mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
    (jetMass_pow (by norm_num) h1 _ _ (square_vertical_mass row x y M A hA hx hy hr _) j)
    (jetMass_nonneg (by norm_num) _ _) (by positivity)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_raw_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (e : K →+* L) (row : ℤ) (x y : K) (i j t : ℕ) :
    e (squareRawJet row x y i j t) = squareRawJet row (e x) (e y) i j t := by
  have vert : (squareVertical row x y).map e = squareVertical row (e x) (e y) := by
    ext n
    cases n with
    | zero => norm_num [squareVertical,map_ofNat]
    | succ n => simp [squareVertical]
  have hor : (squareHorizontal.map (Int.castRingHom K)).map e =
      squareHorizontal.map (Int.castRingHom L) := by ext n; simp
  simp only [squareRawJet,← coeff_map,map_mul,map_pow,vert,hor]

open NumberField in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_raw_finite {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    (row : ℤ) (x y : K) (A : ℝ) (hA : 1 ≤ A) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) : v ((jetDen b t : K)*squareRawJet row x y i j t) ≤ A^b := by
  have ha := zero_le_one.trans hA
  have hc (l : ℕ) : v (((3 * max 1 l : ℕ) : K) * coeff l (squareVertical row x y)) ≤ A := by
    cases l with
    | zero =>
      have eq : (((3*max 1 0 : ℕ):K)*coeff 0 (squareVertical row x y)) =
          ((-6*row:ℤ):K)*x := by simp [squareVertical]; ring
      rw [eq,map_mul]
      exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
    | succ n =>
      let u := coeff n (squareHorizontal*squareRate)
      let z := coeff n squareRate
      have eq : (((3*max 1 (n+1) : ℕ):K)*coeff (n+1) (squareVertical row x y)) =
          ((-3:ℤ):K)*((u:K)+y*(z:K)) := by
        simp [squareVertical,u,z]; field_simp; ring
      rw [eq,map_mul]
      have h2 : v (y*(z:K)) ≤ A := by
        rw [map_mul]; exact (mul_le_mul hy (finite_integer v _) (apply_nonneg v.val _)
            ha).trans_eq (mul_one _)
      have sum := (FinitePlace.add_le v (u:K) (y*(z:K))).trans (max_le ((finite_integer v
          u).trans hA) h2)
      exact (mul_le_mul (finite_integer v _) sum (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
  rw [squareRawJet,← map_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply finitePlace_finset_sum_le v _ _ _ (pow_nonneg ha b)
  intro k _
  rw [coeff_map,mul_left_comm,map_mul]
  exact (mul_le_mul (finite_integer v _) (jetDen_power v _ A hA hc j b _ t hj (Nat.sub_le _ _))
    (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)

open NumberField in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_column_height {K : Type*} [Field K] [NumberField K] (row : ℤ) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (1.03883:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+1.03883*(1+Real.log b)) + a*Real.log (5/4) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ squareRawJet row (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(5/4)^a*(M+4)^b := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by linarith))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    change v (squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq,square_raw_map]
    apply (square_raw_arch row _ _ M A hA
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1) hr _ _
          t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hu := mul_le_mul (pow_le_pow_right₀ (by norm_num : 1 ≤ (5/4:ℝ)) (Nat.le_of_lt_succ
        ij.1.isLt))
      (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ ij.2.isLt)) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4:ℝ)^t)).trans_eq (by
      rw [mul_pow]; ring)
  · intro v ij
    exact square_raw_finite v row _ _ _ (one_le_iSup_affineLift v.val p)
        (apply_le_iSup_affineLift v.val p 0)
      (apply_le_iSup_affineLift v.val p 1) ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_vertical_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (n : ℕ) :
    jetMass 4 n (squareVertical row x y - squareVertical row x' y') ≤ (M+4)*δ := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  cases n with
  | zero => simp only [jetMass, range_zero, map_sub, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have deriv : derivative (squareVertical row x y - squareVertical row x' y') = -(C (y-y')*(squareRate.map (Int.castRingHom ℂ)))
        := by
      rw [map_sub,square_primitive_ode,square_primitive_ode,map_sub]; ring
    have z : ‖coeff 0 (squareVertical row x y-squareVertical row x' y')‖ ≤ M*δ := by
      simp only [map_sub,squareVertical,coeff_mk, ← mul_sub,norm_mul,norm_neg]
      rw [Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr dx (norm_nonneg _) hm
    have h := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y-squareVertical
        row x' y')
    rw [deriv,jetMass_neg,jetMass_C_mul] at h
    have hdv := mul_le_mul dy (square_horizontal_rate n).2 (jetMass_nonneg (by norm_num) _ _) hd
    linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMass_pow_sub {R U δ : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (n : ℕ)
    (F G : ℂ⟦X⟧) (hf : jetMass R n F ≤ U) (hg : jetMass R n G ≤ U)
    (hd : jetMass R n (F - G) ≤ U * δ) (j : ℕ) :
    jetMass R n (F^j-G^j) ≤ j*U^j*δ := by
  induction j with
  | zero => simp [jetMass]
  | succ j ih =>
    rw [show F^(j+1)-G^(j+1) = (F^j-G^j)*F + G^j*(F-G) by ring]
    apply (jetMass_add hR _ _ _).trans
    apply (add_le_add ((jetMass_mul hR _ _ _).trans (mul_le_mul ih hf (jetMass_nonneg hR.le _ _)
        (by positivity)))
      ((jetMass_mul hR _ _ _).trans (mul_le_mul (jetMass_pow hR hU _ _ hg j) hd
        (jetMass_nonneg hR.le _ _) (by positivity)))).trans_eq
    push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_raw_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ)| ≤ M)
    (i j a b t : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖squareRawJet row x y i j t - squareRawJet row x' y' i j t‖ ≤
      4^t * ((5/4)^a*b*(4*(M+4))^b)*δ := by
  let U := (M+4)*4
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  have hU : 1 ≤ U := by dsimp [U]; linarith
  let n := t+1
  have m₁ := square_vertical_mass row x y M 4 (by norm_num) hx hy hr n
  have m₂ := square_vertical_mass row x' y' M 4 (by norm_num) hx' hy' hr n
  have diff := (square_vertical_error row x y x' y' M δ hr dx dy n).trans
    (mul_le_mul_of_nonneg_right (show M+4 ≤ U by dsimp [U]; linarith) hd)
  have power := jetMass_pow_sub (by norm_num : (0:ℝ)<4) hU hd n _ _ m₁ m₂ diff j
  have hb := (jetMass_mul (by norm_num : (0:ℝ)<4) n ((squareHorizontal.map (Int.castRingHom ℂ))^i) _).trans
    (mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
      power (jetMass_nonneg (by norm_num) _ _) (by positivity))
  simp only [squareRawJet,← map_sub,← mul_sub]
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4:ℝ)^t)).trans
  rw [mul_comm 4 (M+4)]
  change _ ≤ 4^t*((5/4)^a*b*U^b)*δ
  calc
    _ = 4^t * ((5/4)^i*j*U^j)*δ := by ring
    _ ≤ _ := by gcongr; norm_num



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_parameter_mass (H V : ℂ⟦X⟧) (hz : coeff 0 H = 0) (vz : coeff 0 V = 0)
    (eqH : derivative H = C (4 * Complex.I) * V)
    (eqV : derivative V = C (-Complex.I) * (C 1 + C 3 * H + C (3 / 2) * H ^ 2)) (n : ℕ) :
    jetMass 16 n H ≤ 1/8 ∧ jetMass 16 n V ≤ 1/8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have h := jetMass_primitive (by norm_num : (0:ℝ)<16) n H
    rw [hz,eqH,jetMass_C_mul] at h
    norm_num [norm_mul] at h
    have v := jetMass_primitive (by norm_num : (0:ℝ)<16) n V
    rw [vz,eqV,jetMass_C_mul] at v
    norm_num at v
    have ha := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1) (C 3*H)
    have hb := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1 + C 3*H) (C (3/2)*H^2)
    rw [jetMass_C_mul] at ha hb
    have one := jetMass_C 16 n 1
    have hs := (jetMass_mul (by norm_num : (0:ℝ)<16) n H H).trans
      (mul_le_mul ih.1 ih.1 (jetMass_nonneg (by norm_num) _ _) (by norm_num))
    simp only [pow_two] at hb
    norm_num [norm_div] at one ha hb v
    simp only [pow_two] at v
    constructor <;> linarith [ih.1,ih.2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_composed_error (row : ℤ) (x y x' y' : ℂ) (M δ W : ℝ)
    (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ)| ≤ M)
    (S H V : ℂ⟦X⟧) (hW : 0 ≤ W) (sigma : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (hz : coeff 0 H = 0) (vz : coeff 0 V = 0) (eqH : derivative H = C (4 * Complex.I) * V)
    (eqV : derivative V = C (-Complex.I) * (C 1 + C 3 * H + C (3 / 2) * H ^ 2))
    (i j a b t : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖coeff t (S*subst V ((squareHorizontal.map (Int.castRingHom ℂ))^i*(squareVertical row x y)^j)) -
       ∑ l ∈ range (t+1), coeff t (S*V^l)*squareRawJet row x' y' i j l‖ ≤
      (8/7)*64^t*W*((5/4)^a*b*(4*(M+4))^b)*δ := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  rw [scaled_jet_subst _ _ _ vz, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ hW (by positivity) ((norm_nonneg _).trans dx)
  · intro l _
    exact scaled_power_coeff S V W hW sigma (fun n ↦ (square_parameter_mass H V hz vz eqH eqV
        (n+1)).2) l t
  · intro l _; exact square_raw_error row x y x' y' M δ hx hy hx' hy' dx dy hr i j a b l hi hj



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_branch_unique {K : Type*} [Field K] [CharZero K] (T : K⟦X⟧)
    (hz : constantCoeff T = 0) (h : T * (1 - T) * (1 - 2 * T) = X ^ 2) :
    T = squareBranch.map (Int.castRingHom K) := by
  let U := squareBranch.map (Int.castRingHom K)
  have hu : constantCoeff U = 0 := by
    dsimp only [U]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom K)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  change U*(1-U)*(1-2*U) = X^2 at cubic
  let d := 1-3*(T+U)+2*(T^2+T*U+U^2)
  have hd : (T-U)*d = 0 := by dsimp [d]; linear_combination h-cubic
  have nz : d ≠ 0 := by
    intro z
    have v := congrArg (constantCoeff (R:=K)) z
    simp [d,hz,hu] at v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right nz)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_vertical_identification {K : Type*} [Field K] [CharZero K]
    (row : ℤ) (x y : K) (T B Z : K⟦X⟧) (hz : constantCoeff T = 0)
    (cubic : T * (1 - T) * (1 - 2 * T) = X ^ 2) (jac : (1 - 6 * T + 6 * T ^ 2) * B = 1)
    (rowValue : coeff 0 Z = -2 * (row : K) * x)
    (ode : derivative Z = -((1 - 2 * T + C y) * B)) :
    Z = squareVertical row x y := by
  obtain rfl := square_branch_unique T hz cubic
  have inv := congrArg (PowerSeries.map (Int.castRingHom K)) square_rate_inverse
  simp only [squareJacobian,map_mul,map_one,map_add,map_sub,map_ofNat,map_pow] at inv
  have hb : B = squareRate.map (Int.castRingHom K) := by
    apply mul_left_cancel₀ _ (jac.trans inv.symm)
    intro h; rw [h,zero_mul] at jac; exact zero_ne_one jac
  rw [hb] at ode
  apply series_eq_of_derivative _ (rowValue.trans (by simp [squareVertical]))
  rw [square_primitive_ode,ode]
  simp only [squareHorizontal,map_sub,map_one,map_mul,map_ofNat]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_distinct_rows {K : Type*} [Field K] [CharZero K] (x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (squareVertical row x y)) := by
  intro row row' he
  simp only [squareVertical,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi

end
end GammaMeasure

end
end

-- 来源单元：GammaTorsionJets
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
section
open PowerSeries Finset
namespace GammaMeasure



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem translated_jet_rank {K ι κ : Type*} [Field K] [Fintype ι] [Finite κ]
    (F : κ → ι → K⟦X⟧) (S V : κ → K⟦X⟧) (T : ℕ)
    (vz : ∀ k, coeff 0 (V k) = 0) (v1 : ∀ k, coeff 1 (V k) ≠ 0)
    (s0 : ∀ k, coeff 0 (S k) ≠ 0) :
    (Matrix.of fun (n : κ × Fin T) i ↦
        coeff n.2 (S n.1 * subst (V n.1) (F n.1 i))).rank =
      (Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (F n.1 i)).rank := by
  classical
  let A := Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (S n.1 * subst (V n.1) (F n.1 i))
  let B := Matrix.of fun (n : κ × Fin T) i ↦ coeff n.2 (F n.1 i)
  have kernels : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin := by
    ext c
    let G (k : κ) := ∑ i, C (c i) * F k i
    have ag (k : κ) (n : Fin T) :
        (A.mulVecLin c) (k,n) = coeff n (S k * subst (V k) (G k)) := by
      have hv := HasSubst.of_constantCoeff_zero' (show constantCoeff (V k) = 0 by
        simpa only [coeff_zero_eq_constantCoeff] using vz k)
      dsimp only [G]
      rw [← coe_substAlgHom hv,map_sum,mul_sum,map_sum]
      change (∑ i, coeff n (S k * subst (V k) (F k i)) * c i) = _
      apply sum_congr rfl; intro i _
      rw [map_mul (substAlgHom hv),show (substAlgHom hv) (C (c i)) = C (c i) from (substAlgHom
          hv).commutes _,
        coe_substAlgHom,mul_left_comm,coeff_C_mul,mul_comm]
    have bg (k : κ) (n : Fin T) : (B.mulVecLin c) (k,n) = coeff n (G k) := by
      change (∑ i, coeff n (F k i) * c i) = coeff n (∑ i, C (c i) * F k i)
      rw [map_sum]
      apply sum_congr rfl; intro i _
      rw [coeff_C_mul,mul_comm]
    simp only [LinearMap.mem_ker]
    constructor
    · intro h; funext n
      rw [show n=(n.1,n.2) by rfl,bg]
      apply (scaled_jet_kernel _ _ _ (vz n.1) (v1 n.1) (s0 n.1) T).mp _ n.2 n.2.isLt
      intro l hl
      exact (ag n.1 ⟨l,hl⟩).symm.trans (congrFun h (n.1,⟨l,hl⟩))
    · intro h; funext n
      rw [show n=(n.1,n.2) by rfl,ag]
      apply (scaled_jet_kernel _ _ _ (vz n.1) (v1 n.1) (s0 n.1) T).mpr _ n.2 n.2.isLt
      intro l hl
      exact (bg n.1 ⟨l,hl⟩).symm.trans (congrFun h (n.1,⟨l,hl⟩))
  have a := A.mulVecLin.finrank_range_add_finrank_ker
  have b := B.mulVecLin.finrank_range_add_finrank_ker
  rw [kernels] at a
  change A.rank = B.rank
  unfold Matrix.rank
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_monomial_bound (σ σ₁ σ₂ θ z : ℂ) (W R : ℝ) (hW : 1 ≤ W) (hR : 0 ≤ R)
    (hσ : ‖σ‖ ≤ W) (h₁ : ‖σ₁‖ ≤ W) (h₂ : ‖σ₂‖ ≤ 2 * W) (hθ : ‖θ‖ ≤ 2) (hz : ‖z‖ ≤ R)
    (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖σ^(2*a+b-2*i-j)*(σ₁^2-σ*σ₂)^i*((σ₁-θ*z*σ)/Complex.I)^j‖ ≤
      W^(2*a+b)*3^a*(1+2*R)^b := by
  have wpos := zero_le_one.trans hW
  have u : ‖σ₁^2-σ*σ₂‖ ≤ 3*W^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_mul]
    have hu := mul_le_mul hσ h₂ (norm_nonneg _) wpos
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h₁ 2]
  have v : ‖(σ₁-θ*z*σ)/Complex.I‖ ≤ (1+2*R)*W := by
    rw [norm_div,Complex.norm_I,div_one]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    have pr := mul_le_mul (mul_le_mul hθ hz (norm_nonneg _) (by norm_num)) hσ
      (norm_nonneg _) (by positivity)
    linarith
  simp only [norm_mul,norm_pow]
  apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hσ _)
    (pow_le_pow_left₀ (norm_nonneg _) u i) (by positivity) (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) v j) (by positivity) (by positivity)).trans
  rw [mul_pow,mul_pow,← pow_mul]
  have ep : 2*a+b-2*i-j+2*i+j=2*a+b := by omega
  calc
    _ = W^(2*a+b-2*i-j+2*i+j)*3^i*(1+2*R)^j := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by rw [ep]; gcongr <;> linarith



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_outer_bound (f : ℂ → ℂ) (θ : ℂ) (W R : ℝ) (hW : 1 ≤ W)
    (hR : 0 ≤ R) (hθ : ‖θ‖ ≤ 2) (analytic : Differentiable ℂ f)
    (bound : ∀ w : ℂ, ‖w‖ ≤ R+1 → ‖f w‖ ≤ W) (z : ℂ) (hz : ‖z‖ ≤ R)
    (a b i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖(f z)^(2*a+b-2*i-j)*((deriv f z)^2-f z*iteratedDeriv 2 f z)^i*
       (((deriv f z)-θ*z*f z)/Complex.I)^j‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  have h (n : ℕ) := normalized_jet_at_node n analytic.diffContOnCl
    (show ‖z‖ + 1 ≤ R + 1 by linarith) bound
  apply sigma_monomial_bound _ _ _ _ _ _ _ hW hR (bound z (by linarith)) _ _ hθ hz a b i j hi hj
  · simpa using h 1
  · have h₂ := h 2
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)] at h₂
    norm_num [Nat.factorial] at h₂
    linarith

end GammaMeasure

end
end

-- 来源单元：GammaFormalContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure.EllipticModel
open Polynomial
open scoped Differential
variable (L : PeriodPair)
abbrev Series := PowerSeries ℂ
abbrev CC := PowerSeries.C (R := ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def formalChart (x y : Series)
    (curve : y ^ 2 = x ^ 3 + CC (-L.g₂ / 4) * x + CC (-L.g₃ / 4)) : R L →ₐ[ℂ] Series :=
  AdjoinRoot.liftAlgHom (S := ℂ) (model L).polynomial (aeval x) y (by
    simp [model,WeierstrassCurve.Affine.polynomial,curve]
    ; simp [eval₂_pow,eval₂_C] )

private abbrev rateDifferential (r : Series) : Differential Series := by
  let : Algebra ℤ Series := Ring.toIntAlgebra Series
  exact ⟨Derivation.mk' (((r • PowerSeries.derivative (R := ℂ)).toAddMonoidHom).toIntLinearMap)
      (fun a b => (r • PowerSeries.derivative (R := ℂ)).leibniz a b)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chain_at_chart (φ : R L →ₐ[ℂ] Series) (x y r Z : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative x * r = 2 * y)
    (zd : PowerSeries.derivative Z * r = -x - CC α)
    (Q : Polynomial (Polynomial ℂ)) :
    ((leaf L Q α).map φ.toRingHom).eval Z =
      PowerSeries.derivative (((Q.map (coord L)).map φ.toRingHom).eval Z) * r := by
  let : Differential Series := rateDifferential r
  let p := (Q.map (coord L)).map φ.toRingHom
  have rate (s : Series) : s′ = PowerSeries.derivative s * r := by
    change r * PowerSeries.derivative s = _
    ring
  have Z' : Z′ = -x - CC α := (rate Z).trans zd
  have id (a : Polynomial ℂ) : (aeval x a)′ = (2*y) * aeval x a.derivative := by
    rw [rate,Derivation.comp_aeval_eq]
    change aeval x a.derivative * PowerSeries.derivative x * r = _
    rw [mul_assoc,xd,mul_comm]
  have eqn : (leaf L Q α).map φ.toRingHom = leafDeriv (-x-CC α) p := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    simp only [coeff_map,leaf_coeff,derivativeCoeff,map_add,map_mul,map_natCast,map_ofNat,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe,hx,hy,leafDeriv_coeff,p,id]
    simp
  rw [eqn,← rate]
  exact (Differential.deriv_aeval_eq_implicitDeriv Z (C (-x-CC α)) (by simpa using Z') p).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem contact_at_chart (φ : R L →ₐ[ℂ] Series) (x y r : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative x * r = 2 * y) (u : R L) (hu : φ u = PowerSeries.X)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ i, (Q.coeff i).natDegree ≤ a)
    (Z : Fin M → Series) (e : Fin M → ℕ)
    (distinct : Function.Injective fun i => PowerSeries.constantCoeff (Z i))
    (zd : ∀ i, PowerSeries.derivative (Z i) * r = -x - CC α)
    (hit : ∀ i, PowerSeries.X ^ (e i) ∣ (((Q.map (coord L)).map φ.toRingHom).eval (Z i))) :
    ∑ i, e i ≤ 4*a*Q.natDegree+2*Q.natDegree+min M Q.natDegree := by
  apply elliptic_factor_contact (model L) φ u hu _ (leaf L Q α) a Q.natDegree M
    natDegree_map_le _ (fun i => by rw [coeff_map]; exact coord_pole L _ _ (ha i))
    (leaf_pole L Q α a · ha) (coordinate_resultant_ne L α Q irr hb) Z e (fun _ => r) distinct _ hit
    (fun i => chain_at_chart L φ x y r (Z i) α hx hy xd (zd i) Q)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [leaf_coeff,derivativeCoeff,Q.coeff_eq_zero_of_natDegree_lt hn,
      Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n+1 by omega)]
  · have ident : (PowerSeries.constantCoeff (R := ℂ)).comp (φ.toRingHom.comp (coord L)) =
        evalRingHom (PowerSeries.constantCoeff x) := by
      ext a
      · simp [hx]
      · simp [hx]
    rw [Polynomial.map_map,Polynomial.map_map]
    change Q.map (PowerSeries.constantCoeff.comp (φ.toRingHom.comp (coord L))) ≠ 0
    rw [ident]
    exact primitive_fibre_ne Q irr hb _

end GammaMeasure.EllipticModel

end
end

-- 来源单元：GammaChartContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open PowerSeries Complex
namespace GammaMeasure.EllipticModel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chart_coord (L : PeriodPair) {x y : Series} (h) (p : Polynomial ℂ) :
    formalChart L x y h (coord L p) = Polynomial.aeval x p := by unfold formalChart coord; simp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chart_ordinate (L : PeriodPair) {x y : Series} (h) :
    formalChart L x y h (ordinate L) = y := by unfold formalChart ordinate; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_factor_orders (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂ (Polynomial.eval₂RingHom CC X)
      (CC I * hexVertical (rows j) ε β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.equianharmonic
  let B := hexKernel ℂ
  let A : Series := 1-CC 4*X^3
  let r := CC (I*ε)*A*B
  let y := CC (1/2)*r
  have H : A*B^2=1 := hex_kernel_square
  have const : CC (I*ε)^2 = -1 := by rw [← map_pow,mul_pow,I_sq,hε]; simp
  have half : (CC (1/2))^2 * 4 = 1 := by
    simpa only [map_mul,map_pow,map_ofNat,map_one] using
      congrArg CC (show (1/2:ℂ)^2*4=1 by norm_num)
  have hcurve : y^2 = X^3+CC (-L.g₂/4)*X+CC (-L.g₃/4) := by
    dsimp only [L]
    simp only [CM.hex_invariants.1,CM.hex_invariants.2,neg_zero,zero_div,map_zero,zero_mul,add_zero]
    change (CC (1/2)*(CC (I*ε)*A*B))^2 = _
    rw [mul_pow,mul_pow,mul_pow,const]
    have hc : CC (-1/4) = -(CC (1/2)^2) := by rw [← map_pow,← map_neg]; congr 1; norm_num
    rw [hc]
    dsimp only [A] at H ⊢
    simp only [map_ofNat] at H ⊢
    linear_combination -(CC (1/2))^2*(1-4*X^3)*H + X^3 * half
  let φ := formalChart L X y hcurve
  have φx := chart_coord L hcurve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC X) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * hexVertical (rows i) ε β α
  apply contact_at_chart L φ X y r α φx (chart_ordinate L hcurve) _ (coord L Polynomial.X)
    (by rw [φx,Polynomial.aeval_X]) Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply hex_distinct_rows ε β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    change derivative (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,hex_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (CC (I*ε)*A*B) = _
    rw [map_mul]
    have K : (CC I)^2 * (CC ε)^2 = -1 := by rw [← map_pow,← map_pow,I_sq,hε]; simp
    linear_combination (X+CC α)*A*B^2*K - (X+CC α)*H
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i
  · rw [derivative_X,one_mul]
    change r = 2*(CC (1/2)*r)
    rw [← mul_assoc,show (2:Series)*CC (1/2)=1 from by
      simpa only [map_mul,map_ofNat,map_one] using congrArg CC (show (2:ℂ)*(1/2)=1 by
        norm_num),one_mul]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_factor_orders (α β : ℂ) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂
      (Polynomial.eval₂RingHom CC (squareHorizontal.map (Int.castRingHom ℂ)))
      (CC I * squareVertical (rows j) β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.lemniscatic
  let T := squareBranch.map (Int.castRingHom ℂ)
  let x := squareHorizontal.map (Int.castRingHom ℂ)
  let y : Series := 2 * CC I * X
  let J : Series := 1-6*T+6*T^2
  let r := -CC I * J
  have hi : (CC I)^2 = -1 := by rw [← map_pow,I_sq]; simp
  have H := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at H
  change T*(1-T)*(1-2*T) = X^2 at H
  have hx : x=1-2*T := by simp only [x,T,squareHorizontal,map_sub,map_one,map_mul,map_ofNat]
  have curve : y^2=x^3+CC (-L.g₂/4)*x+CC (-L.g₃/4) := by
    dsimp only [L]
    rw [CM.square_invariants.1,CM.square_invariants.2,hx]
    norm_num
    dsimp only [y]
    linear_combination 4*H+4*X^2*hi
  let φ := formalChart L x y curve
  have φx := chart_coord L curve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC x) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * squareVertical (rows i) β α
  let u := coord L (Polynomial.C (1/(2*I))) * ordinate L
  have param : φ u = X := by
    simp only [φ, u, map_mul, chart_coord, chart_ordinate, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply, y]
    have h : CC (1/(2*I))*2*CC I=1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg CC (show 1/(2*I)*2*I=1 by field_simp)
    linear_combination X*h
  have xd : derivative x*r=2*y := by
    have H' := congrArg (PowerSeries.derivative (R:=ℂ)) H
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, zero_sub,
        neg_add_rev, mul_neg, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
        derivative_X, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at H'
    rw [hx]
    simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, zero_sub,
        neg_add_rev, neg_mul, mul_neg, r, J, y]
    have h₂ : derivative (2:Series) = 0 := by simpa only [map_ofNat] using (derivative_C :
        derivative (PowerSeries.C (2:ℂ)) = 0)
    rw [h₂] at H' ⊢
    linear_combination 2*CC I * H'
  apply contact_at_chart L φ x y r α φx (chart_ordinate L curve) xd u param Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply square_distinct_rows β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
    simp only [squareJacobian,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat] at inv
    change J * squareRate.map (Int.castRingHom ℂ)=1 at inv
    change derivative (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,square_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (-CC I*J) = -x-CC α
    linear_combination (x+CC α)*J*(squareRate.map (Int.castRingHom ℂ))*hi -
      (x+CC α)*inv
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i

end GammaMeasure.EllipticModel

end
end

-- 来源单元：GammaFullContact
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Polynomial
abbrev BiPoly := Polynomial (Polynomial ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem swap_coefficients (Q : BiPoly) (i j : ℕ) :
    ((Bivariate.swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add,ha,hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add] using congrArg₂ (·+·) ha hb
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n=i <;> by_cases hm : m=j <;> simp [hn,hm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem horizontal_degree (Q : BiPoly) (a : ℕ) :
    (Bivariate.swap Q).natDegree ≤ a ↔ ∀ i, (Q.coeff i).natDegree ≤ a := by
  constructor
  · intro h i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [← swap_coefficients,natDegree_le_iff_coeff_eq_zero.mp h n hn,coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [swap_coefficients,coeff_zero,natDegree_le_iff_coeff_eq_zero.mp (h i) n hn]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_contact {M K : ℕ} (f : Fin M → PowerSeries ℂ)
    (h : ∀ e : Fin M → ℕ, (∀ i, PowerSeries.X^(e i) ∣ f i) → ∑ i, e i ≤ K) :
    (∀ i, f i ≠ 0) ∧ ∑ i, (f i).order.toNat ≤ K := by
  constructor
  · intro i hi
    let e (j : Fin M) := if i=j then K+1 else 0
    have he (j : Fin M) : PowerSeries.X^(e j) ∣ f j := by
      by_cases hj : i=j
      · subst j
        simp [e,hi]
      · simp [e,hj]
    have bound := h e he
    simp [e] at bound
  · exact h _ fun i => PowerSeries.X_pow_order_dvd



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem product_contact {M b : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (hp : P ≠ 0) (hy : P.natDegree ≤ b) :
    (∀ i, E i P ≠ 0) ∧ ∑ i, (E i P).order.toNat ≤
      4*b*(Bivariate.swap P).natDegree + 3*P.natDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit P u =>
    refine ⟨fun i => (u.map (E i)).ne_zero,?_⟩
    simp [PowerSeries.order_zero_of_isUnit (u.map (E _))]
  | mul P Q hp₀ hq ih =>
    rw [Polynomial.natDegree_mul hq.ne_zero hp₀] at hy
    obtain ⟨pn,pb⟩ := ih hp₀ (by omega)
    obtain ⟨qn,qb⟩ := fac Q hq (by omega)
    refine ⟨fun i => by rw [map_mul]; exact mul_ne_zero (qn i) (pn i),?_⟩
    simp only [map_mul,PowerSeries.order_mul,Polynomial.natDegree_mul hq.ne_zero hp₀,
      Polynomial.natDegree_mul (fun h => hq.ne_zero (Bivariate.swap.injective (h.trans (map_zero
          _).symm)))
        (fun h => hp₀ (Bivariate.swap.injective (h.trans (map_zero _).symm)))]
    simp only [ENat.toNat_add (PowerSeries.order_eq_top.not.mpr (qn _))
      (PowerSeries.order_eq_top.not.mpr (pn _)),Finset.sum_add_distrib]
    nlinarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem polynomial_rank_test {M a b T : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T) (jets : ∀ i, PowerSeries.X^T ∣ E i P) : P = 0 := by
  by_contra hn
  obtain ⟨nz,budget⟩ := product_contact E fac P hn byDeg
  have lower (i : Fin M) : T ≤ (E i P).order.toNat := by
    have ho := PowerSeries.nat_le_order_iff.mpr (PowerSeries.X_pow_dvd_iff.mp (jets i))
    rw [← ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr (nz i))] at ho
    exact_mod_cast ho
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hh := (horizontal_degree P a).mpr ax
  nlinarith [Nat.mul_le_mul_left (4*b) hh]

open PowerSeries in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chart_kernel {M a b T ν : ℕ} (x : ℂ⟦X⟧) (z : Fin M → ℂ⟦X⟧) (u : ℂ)
    (hx : constantCoeff x = u) (hν : (x - PowerSeries.C u).order = ν)
    (horizontal : ν * M ≤ 4 * b)
    (factor : ∀ (Q : BiPoly), Irreducible Q → Q.natDegree ≠ 0 → ∀ e : Fin M → ℕ,
      (∀ i, PowerSeries.X^(e i) ∣ Q.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) →
        ∑ i, e i ≤ 4*(Bivariate.swap Q).natDegree*Q.natDegree + 2*Q.natDegree + min M Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T)
    (jets : ∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) : P = 0 := by
  let E (i : Fin M) := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom PowerSeries.C x) (z i)
  apply polynomial_rank_test E _ P ax byDeg cutoff jets
  intro Q irr hQ
  by_cases ho : Q.natDegree=0
  · obtain ⟨p,hp⟩ : ∃ p : Polynomial ℂ, Q = Polynomial.C p := ⟨_,eq_C_of_natDegree_eq_zero ho⟩
    have pn : p ≠ 0 := by intro hh; exact irr.ne_zero (by simp [hp,hh])
    have ord (i : Fin M) : (E i Q).order = (p.rootMultiplicity u * ν : ℕ) := by
      rw [hp]; change (Polynomial.eval₂ (eval₂RingHom PowerSeries.C x) (z i) (Polynomial.C
          p)).order = _
      rw [Polynomial.eval₂_C]
      exact horizontal_contact x u ν hx hν p pn
    refine ⟨fun i h => ?_,?_⟩
    · have hh := ord i
      rw [h,PowerSeries.order_zero] at hh
      exact (ENat.natCast_ne_top _ hh.symm).elim
    simp_rw [ord]
    simp only [ENat.toNat_natCast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ho,mul_zero,add_zero]
    rw [hp,Bivariate.swap_C,Polynomial.natDegree_map_eq_of_injective
        (Polynomial.C_injective (R:=ℂ))]
    have hm : p.rootMultiplicity u ≤ p.natDegree := by
      simpa using Polynomial.natDegree_le_of_dvd ((p.pow_rootMultiplicity_dvd u)) pn
    calc M*(p.rootMultiplicity u*ν) = (ν*M)*p.rootMultiplicity u := by ring
         _ ≤ _ := Nat.mul_le_mul horizontal hm
  · apply finite_contact (fun i => E i Q)
    intro e he
    have v := factor Q irr ho e he
    have deg := Nat.mul_le_mul_left (4*(Bivariate.swap Q).natDegree) hQ
    nlinarith [min_le_right M Q.natDegree]

open PowerSeries in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_kernel_trivial {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C PowerSeries.X)
        (PowerSeries.C Complex.I * hexVertical (rows i) ε β α)) : P = 0 := by
  apply chart_kernel (ν:=1) _ _ 0 (by simp) (by simp) (by omega) _ P ax byDeg cutoff jets
  intro Q ir hb e he
  exact EllipticModel.hex_factor_orders α β ε hε hβ Q ir hb _ M
    ((horizontal_degree Q _).mp le_rfl) rows hr e he

open PowerSeries in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_kernel_trivial {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β : ℂ) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C (squareHorizontal.map (Int.castRingHom ℂ)))
        (PowerSeries.C Complex.I * squareVertical (rows i) β α)) : P = 0 := by
  let F := PowerSeries.map (Int.castRingHom ℂ)
  let V := F squareBranch
  have h₀ : constantCoeff V=0 := by
    change PowerSeries.constantCoeff (PowerSeries.map _ squareBranch)=0
    rw [← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply,
      square_branch_origin,map_zero]
  have curve := congrArg F square_branch_cubic
  simp only [map_mul,map_pow,map_one,map_sub,map_ofNat] at curve
  rw [show F PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at curve
  change V*(1-V)*(1-2*V)=PowerSeries.X^2 at curve
  have ord (s : ℂ⟦X⟧) (h : constantCoeff s≠0) : s.order=0 :=
    order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  have hv := congrArg PowerSeries.order curve
  rw [order_mul,order_mul,ord (1-V) (by simp [h₀]),ord (1-2*V) (by simp [h₀]),
    /- 字段或引理 -/ add_zero,add_zero,order_X_pow] at hv
  have hX : F squareHorizontal = 1 - 2 * V := by
    simp only [F, V, squareHorizontal, map_sub, map_mul, map_ofNat, map_one]
  apply chart_kernel (ν:=2) (F squareHorizontal) _ 1 (by simp [hX,h₀]) _ (by omega) _ P ax byDeg
      cutoff jets
  · rw [hX,map_one,show 1-2*V-1=(-2)*V by ring,order_mul,ord (-2) (by
      simp only [map_neg,map_ofNat]; norm_num),zero_add]
    exact hv
  · intro Q ir hb e he
    exact EllipticModel.square_factor_orders α β hβ Q ir hb _ M
      ((horizontal_degree Q _).mp le_rfl) rows hr e he

end GammaMeasure

end
end

-- 来源单元：GammaRawRank
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Polynomial PowerSeries Finset
abbrev JetBox (a b : ℕ) := Fin (a+1) × Fin (b+1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def boxPolynomial {a b : ℕ} (c : JetBox a b → ℂ) : BiPoly :=
  ∑ k, Polynomial.monomial k.2.val (Polynomial.monomial k.1.val (c k / Complex.I^k.2.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem box_degree {a b : ℕ} (c : JetBox a b → ℂ) :
    (∀ n, ((boxPolynomial c).coeff n).natDegree ≤ a) ∧ (boxPolynomial c).natDegree ≤ b := by
  constructor
  · intro n
    rw [boxPolynomial,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro k _
    rw [coeff_monomial_apply]
    split
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_monomial_le _).trans (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem box_inj {a b : ℕ} (c : JetBox a b → ℂ) (hp : boxPolynomial c = 0) : c=0 := by
  funext k
  have h := congrArg (fun q : BiPoly => (q.coeff k.2.val).coeff k.1.val) hp
  simp only [boxPolynomial,finsetSum_coeff,Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single k] at h
  · simpa only [Polynomial.coeff_monomial_same,div_eq_zero_iff,pow_eq_zero_iff',
      Complex.I_ne_zero,false_and,or_false,Pi.zero_apply] using h
  · intro l _ hne
    by_cases h₂ : l.2=k.2
    · have h₁ : l.1≠k.1 := fun he => hne (Prod.ext he h₂)
      simp only [Polynomial.coeff_monomial_apply,Fin.val_inj,h₂,ite_true,h₁,ite_false]
    · simp only [Polynomial.coeff_monomial_apply,Fin.val_inj,h₂,ite_false,Polynomial.coeff_zero]
  · simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem box_eval {a b : ℕ} (c : JetBox a b → ℂ) (x z : PowerSeries ℂ) :
    (boxPolynomial c).eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*z) =
      ∑ k, PowerSeries.C (c k)*x^k.1.val*z^k.2.val := by
  change eval₂RingHom _ _ _ = _
  rw [boxPolynomial,map_sum]
  apply sum_congr rfl
  intro k _
  change (Polynomial.monomial k.2.val _).eval₂ _ _ = _
  rw [eval₂_monomial]
  change (Polynomial.monomial k.1.val _).eval₂ PowerSeries.C x * _ = _
  rw [eval₂_monomial,mul_pow]
  have hc : PowerSeries.C (c k / Complex.I^k.2.val) * PowerSeries.C Complex.I^k.2.val =
      PowerSeries.C (c k) := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ Complex.I_ne_zero)]
  linear_combination (x^k.1.val*z^k.2.val)*hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem raw_matrix_rank {a b M T : ℕ} {K : Type*} [Field K] (emb : K →+* ℂ)
    (x : PowerSeries ℂ) (Z : Fin M → PowerSeries ℂ)
    (mat : Matrix (Fin M × Fin T) (JetBox a b) K)
    (entries : ∀ j k, emb (mat j k) = PowerSeries.coeff j.2 (x ^ k.1.val * (Z j.1) ^ k.2.val))
    (kernel : ∀ P : BiPoly, (∀ i, (P.coeff i).natDegree ≤ a) → P.natDegree ≤ b →
      (∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*Z
          i)) → P=0) :
    mat.rank = (a+1)*(b+1) := by
  classical
  have ker : LinearMap.ker mat.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    let C' (i : JetBox a b) := emb (c i)
    obtain ⟨hx,hy⟩ := box_degree C'
    have allZero := kernel (boxPolynomial C') hx hy (by
      intro i
      rw [box_eval,PowerSeries.X_pow_dvd_iff]
      intro n hn
      obtain h := congrArg emb (congrFun hc (i,⟨n,hn⟩))
      change emb (∑ j, mat (i,⟨n,hn⟩) j*c j)=emb 0 at h
      simp only [map_sum,map_mul,map_zero,entries] at h
      simp only [map_sum]
      convert h using 1
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,PowerSeries.coeff_C_mul,mul_comm])
    have hz := box_inj C' allZero
    funext i
    exact emb.injective ((congrFun hz i).trans emb.map_zero.symm)
  have h := mat.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  simpa [Matrix.rank,Module.finrank_fintype_fun_eq_card,JetBox] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_raw_rank {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β : K) (hβ : β ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      squareRawJet (rows j.1) β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb (squareHorizontal.map (Int.castRingHom ℂ))
    (fun i => squareVertical (rows i) (emb β) (emb α)) _
    (fun j k => square_raw_map emb (rows j.1) β α k.1 k.2 j.2)
    (fun P => square_kernel_trivial rows hr _ _ ((map_ne_zero emb).mpr hβ) hm cutoff P)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_raw_rank {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β ε : K)
    (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      hexRawJet (rows j.1) ε β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb PowerSeries.X
    (fun i => hexVertical (rows i) (emb ε) (emb β) (emb α)) _
    (fun j k => hex_raw_map emb (rows j.1) ε β α k.1 k.2 j.2)
    (fun P => hex_kernel_trivial rows hr (emb α) (emb β) (emb ε) (by rw [← map_pow,hε,map_one])
      ((map_ne_zero emb).mpr hβ) hm cutoff P)

end GammaMeasure

end
end

-- 来源单元：GammaRowDimensions
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def initialOrder (τ H : ℝ) : ℕ := ⌈τ*H⌉₊
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def horizontalDegree (R : ℝ) (M b t : ℕ) : ℕ := ⌈R*M*t/(b+1)⌉₊
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def finalOrder (M a b : ℕ) : ℕ := (4*a*b+3*b)/M+1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_rank_cutoff {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    4*a*b+3*b < M*finalOrder M a b := by
  have h := Nat.mod_lt (4*a*b+3*b) hM
  have id := Nat.div_add_mod (4*a*b+3*b) M
  unfold finalOrder; rw [Nat.mul_add,Nat.mul_one]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_capacity (R : ℝ) (M b t : ℕ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) (ht : 0 < t) :
    let a := horizontalDegree R M b t
    R*M*t < ((a+1)*(b+1):ℕ) ∧ M*t < (a+1)*(b+1) ∧ t < finalOrder M a b := by
  intro a
  have hb : 0 < (b:ℝ)+1 := by positivity
  have ca := (div_le_iff₀ hb).mp (Nat.le_ceil (R*M*t/(b+1)))
  change R*M*t ≤ (a:ℝ)*(b+1) at ca
  have mt : (M:ℝ)*t < R*M*t := by
    nlinarith [mul_pos (sub_pos.mpr hR) (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr ht))]
  have cap : R*M*t < ((a+1)*(b+1):ℕ) := by push_cast; nlinarith
  refine ⟨cap,?_,?_⟩
  · exact_mod_cast (mt.trans cap : (M:ℝ)*t < ((a+1)*(b+1):ℕ))
  · have lb : 1≤b := hM.trans_le hm
    have upper : M*t ≤ a*(b+1) := by exact_mod_cast (mt.le.trans ca)
    have f := row_rank_cutoff hM a b
    have : a*(b+1) ≤ 4*a*b+3*b := by nlinarith [Nat.mul_le_mul_left a lb]
    exact (Nat.mul_lt_mul_left hM).mp (upper.trans_lt (this.trans_lt f))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_rounding (H H₀ τ R : ℝ) (M b : ℕ)
    (h₀ : 0 < H₀) (hh : H₀ ≤ H) (hτ : 0 < τ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) :
    let t := initialOrder τ H
    let a := horizontalDegree R M b t
    let T := finalOrder M a b
    let Tmin := τ*H₀
    let abar := R*M/(b+1)+1/Tmin
    Tmin ≤ t ∧ (t:ℝ) ≤ (τ+1/H₀)*H ∧ (a:ℝ) ≤ abar*t ∧
      (T:ℝ) ≤ ((4*abar*b+3*b/Tmin)/M+1/Tmin)*t ∧
      ((M*t:ℕ):ℝ)/(((a+1)*(b+1):ℕ)-(M*t:ℕ):ℝ) ≤ 1/(R-1) := by
  intro t a T Tmin abar
  have hp := h₀.trans_le hh
  have tpos : 0<Tmin := mul_pos hτ h₀
  have th : τ*H≤(t:ℝ) := Nat.le_ceil _
  have tl : Tmin ≤ t := (mul_le_mul_of_nonneg_left hh hτ.le).trans th
  have tu : (t:ℝ) < τ*H+1 := Nat.ceil_lt_add_one (mul_nonneg hτ.le hp.le)
  have hra : 0≤R := le_trans zero_le_one hR.le
  have av := Nat.ceil_lt_add_one (show 0≤R*M*t/(b+1) by positivity)
  change (a:ℝ)<R*M*t/(b+1)+1 at av
  have one : 1 ≤ 1/Tmin*t := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ tpos).mpr (by linarith)
  have af : (a:ℝ)≤abar*t := by
    dsimp only [abar]; rw [add_mul]; linarith only [av,one,show R*M*t/(b+1)=R*M/(b+1)*t by ring]
  have mpos : 0<(M:ℝ) := by exact_mod_cast hM
  have hti : 0<t := by exact_mod_cast tpos.trans_le tl
  obtain ⟨cap,cap',_⟩ := row_capacity R M b t hR hM hm hti
  change R*M*t < ((a+1)*(b+1):ℕ) at cap
  change M*t < (a+1)*(b+1) at cap'
  refine ⟨tl,?_,af,?_,?_⟩
  · rw [add_mul,div_mul_eq_mul_div]
    linarith only [tu,show 1≤1*H/H₀ by rw [one_mul]; exact (one_le_div h₀).mpr hh]
  · have de := Nat.div_mul_le_self (4*a*b+3*b) M
    have dreal : ((T:ℝ)-1)*M ≤ 4*(a:ℝ)*b+3*b := by
      dsimp only [T,finalOrder]; push_cast; simp only [add_sub_cancel_right]; exact_mod_cast de
    have bpos : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
    have x := mul_le_mul_of_nonneg_right af (mul_nonneg (by norm_num : (0:ℝ)≤4) bpos)
    have y := mul_le_mul_of_nonneg_right one (mul_nonneg (by norm_num : (0:ℝ)≤3) bpos)
    rw [add_mul,div_mul_eq_mul_div]
    apply (mul_le_mul_iff_left₀ mpos).mp
    rw [add_mul,div_mul_cancel₀ _ mpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right one mpos.le,
      show 3*(b:ℝ)/Tmin*t=1/Tmin*t*(3*b) by ring]
  · have dc : (0:ℝ) < ((a+1)*(b+1):ℕ) - ((M*t:ℕ):ℝ) := by
      exact_mod_cast (sub_pos.mpr (show ((M*t:ℕ):ℤ) < ((a+1)*(b+1):ℕ) by exact_mod_cast cap'))
    rw [div_le_div_iff₀ dc (sub_pos.mpr hR),one_mul]
    push_cast at *; nlinarith only [cap]

end GammaMeasure

end
end

-- 来源单元：GammaPivotJets
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Finset Submodule

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def embeddedJet {K : Type*} [Field K] {L : ℕ} (φ : K →+* ℂ) :
    (Fin L → K) →ₛₗ[φ] EuclideanSpace ℂ (Fin L) where
  toFun v := WithLp.toLp 2 (fun i => φ (v i))
  map_add' a b := by ext i; exact map_add φ _ _
  map_smul' a b := by ext i; exact map_mul φ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered_embedded_minor {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (full : A.rank = L) :
    ∃ e : Fin L ↪o Fin N,
      (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin N), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  classical
  have allCols : span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank_eq_finrank_span_cols] using full
  have pivot := ordered_jet_basis A.col allCols
  rw [show Module.finrank K (Fin L → K) = L by simp] at pivot
  obtain ⟨e,b,basis,prefixes⟩ := pivot
  refine ⟨e,?_,?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    convert b.linearIndependent using 1
    exact funext (fun j => (basis j).symm)
  · intro q i hq
    let S := span ℂ ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q})
    change A.col i ∈ S.comap (embeddedJet φ)
    have inc : span K (A.col '' {u : Fin N | u.val < q}) ≤ S.comap (embeddedJet φ) := by
      rw [← prefixes q]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      exact subset_span ⟨j,hj,rfl⟩
    exact inc (subset_span ⟨i,hq,rfl⟩)



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pivot_prefix_sum {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (v : EuclideanSpace ℂ (Fin L))
    (hv : v ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j})) :
    ∃ c : Fin L → ℂ, ∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i)) = v := by
  apply (Submodule.mem_span_image_finset_iff_exists_fun' ..).mp
  refine (Submodule.span_le.mpr ?_ : span ℂ _ ≤ span ℂ _) hv
  rintro _ ⟨i,hi,rfl⟩
  have h := prefixes (e j).val i hi
  simpa [Set.Iio_def] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pivot_initial_card {L N : ℕ} (e : Fin L ↪o Fin N) (cut : ℕ) :
    (univ.filter (fun j => (e j).val < cut)).card ≤ cut := by
  classical
  let S := univ.filter (fun j => (e j).val < cut)
  let f (j : S) : Fin cut := ⟨e j.val, (mem_filter.mp j.prop).2⟩
  have inj : Function.Injective f := by
    intro a b eqn
    apply Subtype.ext
    apply e.injective
    exact Fin.ext (congrArg (fun k : Fin cut => k.val) eqn)
  change S.card ≤ cut
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower_order_before {M T : ℕ} (r r' : Fin M) {l t : Fin T} (h : l < t) :
    finProdFinEquiv (l,r) < finProdFinEquiv (t,r') := by
  change r.val + M*l.val < r'.val + M*t.val
  have step := Nat.mul_le_mul_left M (show l.val+1 ≤ t.val from h)
  rw [Nat.mul_add,Nat.mul_one] at step
  omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem embedded_jet_error {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (raw : ℕ → Fin N) (weight : ℕ → ℂ)
    (t : ℕ) (v : EuclideanSpace ℂ (Fin L)) {B : ℝ} (hB : 0 ≤ B)
    (entry : ∀ i, ‖v i - ∑ l ∈ range (t + 1), weight l * φ (A i (raw l))‖ ≤ B) :
    ‖v - ∑ l ∈ range (t+1), weight l • embeddedJet φ (A.col (raw l))‖ ≤ Real.sqrt L * B := by
  apply (euclidean_norm_of_component_bounds _ hB ?_).trans_eq (by simp)
  intro i
  change ‖EuclideanSpace.projₗ i (v - _)‖ ≤ B
  simp only [map_sub,map_sum,map_smul]
  exact entry i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem initial_jet_representation {L N : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin L))
    (e : Fin L ↪o Fin N) (cut t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ)
    (prefixes : ∀ i : Fin N, i.val < cut → f i ∈ span ℂ
      ((f ∘ e) '' {j | (e j).val < cut})) (lower : ∀ l ≤ t, (idx l).val < cut)
    (v : EuclideanSpace ℂ (Fin L)) {B : ℝ}
    (err : ‖v - ∑ l ∈ range (t+1), weight l • f (idx l)‖ ≤ B) :
    ∃ w ∈ span ℂ ((f ∘ e) '' {j | (e j).val < cut}), ‖v-w‖ ≤ B := by
  refine ⟨_,Submodule.sum_mem _ ?_,err⟩
  exact fun l hl => Submodule.smul_mem _ _ (prefixes _ (lower _ (by simpa using hl)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem late_jet_representation {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ) (v : EuclideanSpace ℂ (Fin L))
    {B : ℝ} (pivot : idx t = e j) (lower : ∀ l < t, idx l < e j)
    (err : ‖v - ∑ l ∈ range (t + 1), weight l • embeddedJet φ (A.col (idx l))‖ ≤ B) :
    ∃ c : Fin L → ℂ, ∃ residual : EuclideanSpace ℂ (Fin L), ‖residual‖ ≤ B ∧
      v = (∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i))) +
        weight t • embeddedJet φ (A.col (e j)) + residual := by
  let w := ∑ l ∈ range t, weight l • embeddedJet φ (A.col (idx l))
  have hw : w ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j}) := by
    apply Submodule.sum_mem
    exact fun l hl => Submodule.smul_mem _ _ (subset_span ⟨_,lower _ (mem_range.mp hl),rfl⟩)
  obtain ⟨c,dec⟩ := pivot_prefix_sum φ A e prefixes j w hw
  refine ⟨c,_,err,?_⟩
  rw [dec,Finset.sum_range_succ,pivot]
  abel



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def jetMatrixByOrder {K : Type*} {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  A.transpose.submatrix finProdFinEquiv.symm (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem jetMatrixByOrder_rank {K : Type*} [Field K] {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    (jetMatrixByOrder A).rank = A.rank := by
  rw [jetMatrixByOrder,Matrix.rank_submatrix,Matrix.rank_transpose]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_pivot_columns {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β : K) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    let A := jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
      squareRawJet (rows j.1) β α k.1 k.2 (j.2 : Fin T)))
    ∃ e : Fin ((a+1)*(b+1)) ↪o Fin (T*M), (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin (T*M)), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  intro A
  apply ordered_embedded_minor
  exact (jetMatrixByOrder_rank _).trans (square_raw_rank φ rows hr α β hβ hm cutoff)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_pivot_columns {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β ε : K) (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    let A := jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
      hexRawJet (rows j.1) ε β α k.1 k.2 (j.2 : Fin T)))
    ∃ e : Fin ((a+1)*(b+1)) ↪o Fin (T*M), (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin (T*M)), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  intro A
  apply ordered_embedded_minor
  exact (jetMatrixByOrder_rank _).trans (hex_raw_rank φ rows hr α β ε hε hβ hm cutoff)

end GammaMeasure

end
end

-- 来源单元：GammaRowMargins
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Real



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem normalized_log_growth {x t u v s : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hs : 0 ≤ s)
    (growth : log v ≤ log u + s * log (t / x)) (small : s ≤ log u) :
    log v / t ≤ log u / x := by
  have ht := hx.trans_le hxt
  have ratio : 1 ≤ t / x := (one_le_div hx).mpr hxt
  have tangent := log_le_sub_one_of_pos (div_pos ht hx)
  have bound : log v ≤ log u + log u * (t / x - 1) :=
    growth.trans (add_le_add_right ((mul_le_mul_of_nonneg_left tangent hs).trans
      (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr ratio))) _)
  rw [div_le_div_iff₀ ht hx]
  have id : (log u + log u * (t/x-1))*x = log u*t := by field_simp; ring
  exact (mul_le_mul_of_nonneg_right bound hx.le).trans_eq id


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_log_dimension {x t A a b : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 < b + 1) (rounded : a ≤ A * t)
    (small : 1 ≤ log ((A * x + 1) * (b + 1))) :
    log ((a+1)*(b+1)) / t ≤ log ((A*x+1)*(b+1)) / x := by
  have ht := hx.trans_le hxt
  have hu : 0 < (A*x+1)*(b+1) := mul_pos (by positivity) hb
  have hv : 0 < (a+1)*(b+1) := mul_pos (by positivity) hb
  apply normalized_log_growth hx hxt zero_le_one _ small
  rw [one_mul, ← log_mul hu.ne' (div_pos ht hx).ne']
  apply log_le_log hv
  rw [← mul_div_assoc, le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rounded hx.le) hb.le,
    mul_le_mul_of_nonneg_right hxt hb.le]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_log_hermite {x t N : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hN : 0 < N)
    (small : 2 ≤ log (2 * N * x ^ 2)) :
    log (2*N*t^2) / t ≤ log (2*N*x^2) / x := by
  have ht := hx.trans_le hxt
  apply normalized_log_growth hx hxt (by norm_num : (0:ℝ) ≤ 2) _ small
  rw [log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 ht.ne'),
    log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 hx.ne'), log_pow, log_pow,
    log_div ht.ne' hx.ne']
  push_cast
  linarith



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_column_cost {x t τ H h b a A k z ell lx lc : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (htH : τ * H ≤ t)
    (hh : h ≤ H) (hb : 0 ≤ b) (hk : k ≤ t * z) (ha : a ≤ A * t)
    (hl : 0 ≤ ell) (hX : 0 ≤ lx) (hlc : 0 ≤ lc) :
    k*ell + a*lx + b*(h+lc) ≤ t*(z*ell + A*lx + b/τ + b*lc/x) := by
  have bh : b*h ≤ t*(b/τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh hτ.le).trans htH) hb]
  have last : b*lc ≤ t*(b*lc/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (mul_nonneg hb hlc)]
  nlinarith only [bh,last,mul_le_mul_of_nonneg_right hk hl,mul_le_mul_of_nonneg_right ha hX]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_determinant_cost {t d q Q Φ Φ₀ ρ h h₀ i L v : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hq : 0 ≤ q) (hcap : q ≤ Q)
    (positive₀ : 0 ≤ h₀) (positiveI : 0 ≤ i) (positiveV : 0 ≤ v)
    (late : Φ ≤ t * h) (early : Φ₀ ≤ t * h₀) (initial : ρ ≤ t * i) (dimension : log L ≤ t * v) :
    d*(Φ+q*Φ₀) + q*ρ + (1+q)*(d+1)/2*log L ≤
      t*(d*(h+Q*h₀) + Q*i + (1+Q)*(d+1)*v/2) := by
  have e := mul_le_mul_of_nonneg_left early hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positive₀))
  have a := mul_le_mul_of_nonneg_left initial hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positiveI))
  have b := mul_le_mul_of_nonneg_left dimension (by positivity : 0 ≤ (1+q)*(d+1)/2) |>.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hcap (by positivity :
        0 ≤ d+1)] :
      (1+q)*(d+1)/2 ≤ (1+Q)*(d+1)/2) (mul_nonneg ht positiveV))
  nlinarith only [a,b,mul_le_mul_of_nonneg_left (add_le_add late e) hd]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uniform_diskG0 {ι : Type*} (I : Finset ι) (nodes : ι → ℂ)
    (r R₀ R₁ L S₁ S₂ x : ℝ) (t : ℕ)
    (hI : I.Nonempty) (hx : 0 < x) (hxt : x ≤ t) (ht : 0 < t)
    (small : 2 ≤ log (2 * (I.card : ℝ) * x ^ 2)) :
    log (diskG0 I nodes r R₀ R₁ L S₁ S₂ t) ≤
      t*(max (diskCardX I nodes r L R₀) (diskCardX I nodes r L R₁-diskGain I nodes r R₀ R₁) +
        S₁/2 + S₂/4 + log (2*(I.card:ℝ)*x^2)/x) := by
  classical
  rw [log_diskG0 _ _ _ _ _ _ _ _ _ hI ht]
  conv_rhs => rw [mul_add]
  apply add_le_add_right
  have bound := row_log_hermite hx hxt (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)) small
  have hpos : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  simpa [mul_comm] using (div_le_iff₀ hpos).mp bound



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem separation_from_disk_margins
    {t x H c S δ P cost gain growth err₀ err₁ M G E₀ E₁ : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hc : 0 < c) (height : t ≤ c * H) (hS : 0 ≤ S)
    (distance : 0 ≤ δ)
    (det : exp (-P) ≤ exp (-gain * t) * M + δ * (G * E₀ + E₁))
    (hP : P ≤ t * cost) (outer : M ≤ exp (t * growth))
    (early : G * E₀ ≤ exp (t * err₀)) (late : E₁ ≤ exp (t * err₁))
    (margin₁ : cost + growth + log 3 / x < gain)
    (margin₂ : cost + max err₀ err₁ + log 3 / x < S / c) :
    exp (-S*H) < δ := by
  by_contra! close
  have ht := hx.trans_le hxt
  have reserve : log 3 ≤ t*(log 3/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]
  have scaled : t*(S/c) ≤ S*H := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right height hS]
  have third {v : ℝ} (hv : v < -P-log 3) : exp v < exp (-P)/3 := by
    calc exp v < exp (-P - log 3) := exp_lt_exp.mpr hv
         _ = exp (-P)/3 := by rw [exp_sub, exp_log (by norm_num : (0:ℝ)<3)]
  have out : exp (-gain*t)*M < exp (-P)/3 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left outer (exp_pos _).le)
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₁ ht]
  have errors {y e : ℝ} (up : y ≤ exp (t*e)) (lemax : e ≤ max err₀ err₁) :
      δ*y < exp (-P)/3 := by
    apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left up distance).trans
      (mul_le_mul_of_nonneg_right close (exp_pos _).le))
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₂ ht, mul_le_mul_of_nonneg_left lemax ht.le]
  have a := errors early (le_max_left _ _)
  have b := errors late (le_max_right _ _)
  rw [mul_add] at det
  linarith

end GammaMeasure

end
end

-- 来源单元：GammaRawExtrapolation
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open scoped ContDiff
namespace GammaMeasure
open Finset NumberField



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def diskJetIndex (M T : ℕ) [NeZero M] [NeZero T] (i : ℤ × ℤ) (l : ℕ) : Fin (T*M) :=
  finProdFinEquiv (Fin.ofNat T l, Fin.ofNat M (i.2+(M/2:ℕ)).toNat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem index_before_cut {M T t₀ : ℕ} [NeZero M] [NeZero T] (ord : t₀ ≤ T)
    (s : ℤ × ℤ) {l : ℕ} (hl : l < t₀) : (diskJetIndex M T s l).val < M*t₀ := by
  change (Fin.ofNat M _).val + M*(l % T) < M*t₀
  rw [Nat.mod_eq_of_lt (hl.trans_le ord)]
  have h := Nat.mul_le_mul_left M (show l+1 ≤ t₀ from hl)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_supplies_later_pivots (hex : Bool) {M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W)
    (i : Fin (T * M)) (afterCut : M * t₀ ≤ i.val) :
    ∃ s ∈ diskColumns hex M W, ∃ t < T, t₀ ≤ t ∧ diskJetIndex M T s t = i ∧
      ∀ l < t, diskJetIndex M T s l < i := by
  obtain ⟨⟨t,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  let n : ℤ := (r.val:ℤ)-(M/2:ℕ)
  have hi : n ≤ (M/2:ℕ) := by dsimp [n]; omega
  have lo : -(↑(M/2):ℤ) ≤ n := by dsimp [n]; omega
  obtain ⟨s,hs⟩ := disk_has_row hex odd size width n lo hi
  have rr : Fin.ofNat M (n+(M/2:ℕ)).toNat = r := by
    apply Fin.ext
    dsimp only [n]
    simp [Fin.ofNat,Nat.mod_eq_of_lt r.isLt]
  have eqn : diskJetIndex M T (s,n) t.val = finProdFinEquiv (t,r) := by
    unfold diskJetIndex
    rw [rr]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
  refine ⟨(s,n),hs,t.val,t.isLt,?_,eqn,?_⟩
  · by_contra! lt
    have h := Nat.mul_le_mul_left M (show t.val+1 ≤ t₀ from lt)
    rw [Nat.mul_add,Nat.mul_one] at h
    change M*t₀ ≤ r.val + M*t.val at afterCut
    omega
  · intro l hl
    unfold diskJetIndex
    rw [rr]
    apply lower_order_before
    exact (Nat.mod_eq_of_lt (hl.trans t.isLt)).trans_lt hl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem disk_determinant_from_raw_matrix {K ι : Type*} [Field K] [NumberField K] [DecidableEq ι]
    {L N cap T t₀ : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K)
    (full : A.rank = L) (hcap : cap < L) (orders : t₀ ≤ T)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ i : Fin N, i.val < cap → absAffLogHeight (A.col i) ≤ Φ₀)
    (height₁ : ∀ i : Fin N, cap ≤ i.val → absAffLogHeight (A.col i) ≤ Φ)
    (earlyNorm : ∀ (i : Fin N), i.val < cap → ∀ k, ‖φ (A k i)‖ ≤ Real.exp ρ)
    (I : Finset ι) (nodes : ι → ℂ) (r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ r) (inner : r+1 ≤ R₀) (radii : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ r)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s-nodes a‖)
    (logs : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s-nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s-nodes a‖⁻¹ ≤ S₁/2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s-nodes a‖⁻¹)^2 ≤ S₂/4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ∀ k, ‖F z k‖ ≤ M₁)
    (idx : ι → ℕ → Fin N) (weight : ι → ℕ → ℕ → ℂ)
    (earlyIdx : ∀ s ∈ I, ∀ l < t₀, (idx s l).val < cap)
    (laterIdx : ∀ i : Fin N, cap ≤ i.val → ∃ s ∈ I, ∃ t < T, t₀ ≤ t ∧
      idx s t = i ∧ ∀ l < t, idx s l < i)
    (diag : ∀ s ∈ I, ∀ t < T, 1 ≤ ‖weight s t t‖)
    (entries : ∀ s ∈ I, ∀ t < T, ∀ k,
      ‖(((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s)) : EuclideanSpace ℂ (Fin L)) k -
        ∑ l ∈ range (t+1), weight s t l * φ (A k (idx s l))‖ ≤ δ*(if t < t₀ then E₀ else E₁)) :
    let q := (cap:ℝ)/((L:ℝ)-cap)
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁ +
        δ*(diskG0 I nodes r R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁) := by
  classical
  obtain ⟨e,nonzero,prefixes⟩ := ordered_embedded_minor φ A full
  let cut := univ.filter (fun j => (e j).val < cap)
  let P := A.submatrix id e
  have low (j : Fin L) : j ∈ cut ↔ (e j).val < cap := by simp [cut]
  have later (j : Fin L) (hj : j ∉ cut) : cap ≤ (e j).val := Nat.le_of_not_gt (mt (low j).mpr hj)
  have emb (j : Fin L) : embeddedJet φ (A.col (e j)) = WithLp.toLp 2 (fun i => φ (P i j)) := rfl
  have vjet (s : ι) (hs : s ∈ I) (t : ℕ) (ht : t < T) :=
    embedded_jet_error φ A (idx s) (weight s t) t
      ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s))
      (mul_nonneg hδ (show 0 ≤ if t < t₀ then E₀ else E₁ by
        split <;> assumption)) (entries s hs t ht)
  have ordered : ∀ j ∉ cut, ∀ i ∈ cut, i < j := by
    intro j hj i hi
    exact e.lt_iff_lt.mp ((low i).mp hi |>.trans_le (later j hj) : (e i).val < (e j).val)
  apply determinant_of_disk_jets_at_embedding φ P nonzero cut hcap (pivot_initial_card e cap)
    d Φ₀ Φ ρ hd hΦ₀ hρ (fun j hj => height₀ (e j) ((low j).mp hj))
    (fun j hj => height₁ (e j) (later j hj)) ordered I nodes r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁
    t₀ hN hr inner radii hδ hE₀ hE₁ hM inside sep logs sum₁ sum₂ F smooth
    (fun z hz => by simpa using euclidean_norm_of_component_bounds (F z) hM.le (outer z hz))
  · intro j hj
    simpa only [emb,Fintype.card_fin] using euclidean_norm_of_component_bounds (embeddedJet φ
        (A.col (e j))) (Real.exp_pos _).le
      (earlyNorm (e j) ((low j).mp hj))
  · intro s hs l hl
    have est := vjet s hs l (hl.trans_le orders)
    rw [ite_eq_left hl,← mul_assoc] at est
    have rep := initial_jet_representation (fun i => embeddedJet φ (A.col i)) e cap l (idx s)
      (weight s l) (prefixes cap) (fun i hi => earlyIdx s hs i (hi.trans_lt hl)) _ est
    simpa [cut,emb] using rep
  · intro j hj
    obtain ⟨s,hs,t,ht,h₀,eqn,lt⟩ := laterIdx (e j) (later j hj)
    have est := vjet s hs t ht
    rw [ite_eq_right (Nat.not_lt.mpr h₀),← mul_assoc] at est
    obtain ⟨c,v,hv,rep⟩ := late_jet_representation φ A e prefixes j t (idx s) (weight s t) _
      eqn lt est
    exact ⟨s,hs,t,c,weight s t t,v,diag s hs t ht,hv,rep⟩

end GammaMeasure

end
end

-- 来源单元：GammaAnalyticTaylor
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries Finset
open scoped Topology
namespace GammaMeasure

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def analyticJet (f : ℂ → ℂ) (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f z / (n.factorial : ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem coeff_analyticJet (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    coeff n (analyticJet f z) = iteratedDeriv n f z / (n.factorial : ℂ) := coeff_mk _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    analyticJet f z = analyticJet g z := by
  ext n
  rw [coeff_analyticJet,coeff_analyticJet,h.iteratedDeriv_eq n]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_deriv (f : ℂ → ℂ) (z : ℂ) :
    derivative (analyticJet f z) = analyticJet (deriv f) z := by
  ext n
  simp only [coeff_derivative,coeff_analyticJet,Nat.factorial_succ,Nat.cast_mul,
    iteratedDeriv_succ']
  field_simp ; push_cast ; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_mul {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) : analyticJet (f*g) z = analyticJet f z * analyticJet g z := by
  ext n
  simp only [coeff_analyticJet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_const_mul (f : ℂ → ℂ) (c z : ℂ) :
    analyticJet (fun w => c*f w) z = C c * analyticJet f z := by
  ext n
  simp only [coeff_C_mul,coeff_analyticJet,iteratedDeriv_const_mul_field]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_add {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    analyticJet (f+g) z = analyticJet f z + analyticJet g z := by
  ext n
  simp [coeff_analyticJet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
@[simp] theorem analyticJet_const (c z : ℂ) : analyticJet (fun _ => c) z = C c := by
  ext n
  cases n <;> simp [coeff_analyticJet,iteratedDeriv_succ']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_hex_displacement (s : ℂ) (hs : s ∈ CM.equianharmonic.lattice) (t : ℕ) :
    let z := CM.hexNode+s
    let V := analyticJet CM.equianharmonic.weierstrassP z
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  let L := CM.equianharmonic
  let z := CM.hexNode+s
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  apply hex_parameter_mass
  · simp [CM.equianharmonic.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      ]
    change ‖deriv L.weierstrassP (CM.hexNode+s)‖ ≤ 1
    rw [L.deriv_weierstrassP,L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]
  · rw [analyticJet_deriv,analyticJet_deriv,L.deriv_weierstrassP]
    have eqn : deriv L.derivWeierstrassP =ᶠ[𝓝 z] fun w =>
      6 * ((L.weierstrassP*L.weierstrassP) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [(hasDerivAt_derivWeierstrassP L hw).deriv,CM.hex_invariants.1]
      simp [sq]
    rw [analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_mul (L.analyticOnNhd_weierstrassP z hz) (L.analyticOnNhd_weierstrassP z hz),sq]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_square_displacement (s : ℂ) (hs : s ∈ CM.lemniscatic.lattice) (t : ℕ) :
    let z := CM.lemniscatic.ω₁/2+s
    let H := analyticJet (fun w => CM.lemniscatic.weierstrassP w-1) z
    let V := analyticJet (fun w => -I/4 * CM.lemniscatic.derivWeierstrassP w) z
    jetMass 16 t H ≤ 1/8 ∧ jetMass 16 t V ≤ 1/8 := by
  let L := CM.lemniscatic
  let z := L.ω₁/2+s
  let x := L.weierstrassP
  let y := L.derivWeierstrassP
  let h : ℂ → ℂ := fun w => x w-1
  let v : ℂ → ℂ := fun w => -I/4*y w
  have hz : z ∉ L.lattice := fun H => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem H hs)
  have hx : x z = 1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : y z = 0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.2
  have hh : AnalyticAt ℂ h z := (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  change jetMass 16 t (analyticJet h z) ≤ 1/8 ∧ jetMass 16 t (analyticJet v z) ≤ 1/8
  apply square_parameter_mass
  · simp [h,hx]
  · simp [v,hy]
  · rw [analyticJet_deriv,← analyticJet_const_mul]
    apply analyticJet_congr
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [((hasDerivAt_weierstrassP L hw).sub_const 1).deriv]
    unfold v y
    linear_combination (L.derivWeierstrassP w)*I_sq
  · have eqn : deriv v =ᶠ[𝓝 z] fun w => -I *
        (((fun _ : ℂ => (1:ℂ)) + (fun w => 3*h w) + (fun w => (3/2:ℂ)*(h*h) w)) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [((hasDerivAt_derivWeierstrassP L hw).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp [h,x]
      ring
    have h₀ : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z := analyticAt_const
    have h₁ : AnalyticAt ℂ (fun w => 3*h w) z := analyticAt_const.mul hh
    have h₂ : AnalyticAt ℂ (fun w => (3/2:ℂ)*(h*h) w) z := analyticAt_const.mul (hh.mul hh)
    rw [analyticJet_deriv,analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_add (h₀.add h₁) h₂,analyticJet_add h₀ h₁,analyticJet_const,
      analyticJet_const_mul,analyticJet_const_mul,analyticJet_mul hh hh,sq]

end GammaMeasure

end
end

-- 来源单元：GammaAnalyticIdentification
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
namespace GammaMeasure
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped Topology

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analyticJet_pow {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    analyticJet (f^n) z = analyticJet f z ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; change analyticJet (fun _ => (1:ℂ)) z = 1
    rw [analyticJet_const,map_one]
  | succ n ih => rw [pow_succ,pow_succ,analyticJet_mul (hf.pow n) hf,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem analytic_vertical_derivative (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice) :
    derivative (analyticJet (fun w => (zeta L w-θ*w)/I) z) =
      C I * (C θ + analyticJet L.weierstrassP z) := by
  rw [analyticJet_deriv]
  have h : deriv (fun w => (zeta L w-θ*w)/I) =ᶠ[𝓝 z]
      fun w => I * (((fun _ : ℂ => θ) + L.weierstrassP) w) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    have eqd : HasDerivAt (fun v => (zeta L v-θ*v)/I) ((-L.weierstrassP w-θ*1)/I) w :=
      (((hasDerivAt_zeta L hw).sub ((hasDerivAt_id' w).const_mul θ)).div_const I)
    rw [eqd.deriv]
    simp only [Pi.add_apply,mul_one]
    field_simp
    linear_combination -(θ+L.weierstrassP w)*I_sq
  rw [analyticJet_congr h,analyticJet_const_mul,
    analyticJet_add analyticAt_const (L.analyticOnNhd_weierstrassP z hz),analyticJet_const]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hex_curve_jet {z : ℂ} (hz : z ∉ CM.equianharmonic.lattice) :
    let V := analyticJet CM.equianharmonic.weierstrassP z
    (derivative V)^2 = 4*V^3-1 := by
  let L := CM.equianharmonic
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have h : (L.derivWeierstrassP^2) =ᶠ[𝓝 z] fun w =>
      ((fun w => (4:ℂ)*(L.weierstrassP^3) w) + (fun _ : ℂ => (-1:ℂ))) w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    simpa [CM.hex_invariants.1,CM.hex_invariants.2,L,sub_eq_add_neg] using
        L.derivWeierstrassP_sq w hw
  change (derivative (analyticJet L.weierstrassP z))^2 = _
  have h4 : AnalyticAt ℂ (fun w => (4:ℂ)*(L.weierstrassP^3) w) z := analyticAt_const.mul (hx.pow 3)
  rw [analyticJet_deriv,L.deriv_weierstrassP,← analyticJet_pow hy,analyticJet_congr h,
    analyticJet_add h4 (analyticAt_const (v:=(-1:ℂ))),analyticJet_const_mul,
    analyticJet_pow hx,analyticJet_const,map_ofNat,map_neg,map_one]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem hex_chain_factor (V : ℂ⟦X⟧) (ε : ℂ) (hε : ε ^ 2 = 1)
    (hV : constantCoeff V = 0) (hW : constantCoeff (derivative V) = ε * I)
    (curve : (derivative V) ^ 2 = 4 * V ^ 3 - 1) :
    subst V (hexKernel ℂ) * derivative V = C (ε*I) := by
  let φ := substAlgHom (R:=ℂ) (HasSubst.of_constantCoeff_zero' hV)
  have H := congrArg φ (hex_kernel_square (K:=ℂ))
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat] at H
  have x : φ X = V := by dsimp only [φ]; rw [coe_substAlgHom,subst_X
      (HasSubst.of_constantCoeff_zero' hV)]
  rw [x] at H
  simp only [φ,coe_substAlgHom] at H
  have hi : (C (ε*I) : ℂ⟦X⟧)^2 = -1 := by rw [← map_pow,mul_pow,hε,I_sq,one_mul,map_neg,map_one]
  have e : (subst V (hexKernel ℂ)*derivative V)^2=(C (ε*I))^2 := by
    rw [mul_pow,curve,hi]; linear_combination -H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  · have c := congrArg constantCoeff h
    rw [map_mul,hW,show constantCoeff (subst V (hexKernel ℂ)) = constantCoeff (hexKernel ℂ) from
        constantCoeff_subst_of_constantCoeff_zero hV _,
      map_neg,constantCoeff_C] at c
    have : (hexKernel ℂ).constantCoeff=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; norm_num [hexKernel,hexKernelCoeff]
    rw [this,one_mul] at c
    exfalso
    have : ε*I=0 := by linear_combination c/2
    rcases mul_eq_zero.mp this with h|h
    · simp [h] at hε
    · exact I_ne_zero h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_actual_vertical (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1) :
    let L := CM.equianharmonic
    let z := CM.hexNode+((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [V,z,L.weierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,CM.hex_torsion.1,L]
  have hw : constantCoeff (derivative V)=ε*I := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,analyticJet_deriv,L.deriv_weierstrassP,z,L.derivWeierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,hsign,L]
  have h := HasSubst.of_constantCoeff_zero' hv
  apply series_eq_of_derivative
  · rw [analytic_vertical_derivative L θ z hz,derivative_subst h,hex_primitive_ode]
    change C I*(C θ+V) = subst V (C ε*(C θ+X)*hexKernel ℂ)*derivative V
    rw [← coe_substAlgHom (R:=ℂ) h]
    have hc (u : ℂ) : (substAlgHom (R:=ℂ) h) (C u) = C u := (substAlgHom h).commutes u
    rw [map_mul,map_mul,map_add,hc,hc,show (substAlgHom (R:=ℂ) h) X = V by
      rw [coe_substAlgHom,subst_X h]]
    rw [coe_substAlgHom,mul_assoc,hex_chain_factor V ε hε hv hw (hex_curve_jet hz)]
    rw [show C (ε*I) = C ε*C I from map_mul _ _ _]
    have he := congrArg (PowerSeries.C (R:=ℂ)) hε
    rw [map_pow,map_one] at he
    linear_combination -(C I*(C θ+V))*he
  · have cs : constantCoeff (subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ)) =
        constantCoeff (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,hexVertical,hexLinear] using CM.hex_row_value m n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem square_curve_jet {z : ℂ} (hz : z ∉ CM.lemniscatic.lattice) :
    let L := CM.lemniscatic
    let x := analyticJet L.weierstrassP z
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    4*V^2=x-x^3 ∧ 2*derivative V= -C I*(3*x^2-1) := by
  intro L x V
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have he : (L.derivWeierstrassP^2) =ᶠ[𝓝 z]
      (fun u => (4:ℂ)*(L.weierstrassP^3) u) + (fun u => (-4:ℂ)*L.weierstrassP u) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    simpa [L,CM.square_invariants.1,CM.square_invariants.2,sub_eq_add_neg] using
        L.derivWeierstrassP_sq u hu
  have h4 : AnalyticAt ℂ (fun u => (4:ℂ)*(L.weierstrassP^3) u) z := analyticAt_const.mul (hx.pow 3)
  have hn : AnalyticAt ℂ (fun u => (-4:ℂ)*L.weierstrassP u) z := analyticAt_const.mul hx
  have hc : C (-I/4)^2 = (C (-1/16):ℂ⟦X⟧) := by
    rw [← map_pow]; congr 1; linear_combination I_sq / 16
  constructor
  · dsimp only [V,x]; rw [analyticJet_const_mul,mul_pow,hc,← analyticJet_pow
      hy,analyticJet_congr he,
      analyticJet_add h4 hn,analyticJet_const_mul,analyticJet_const_mul,analyticJet_pow hx]
    have h16 : (C (-1/16:ℂ) : ℂ⟦X⟧) * 16 = -1 := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 16,← map_mul]; norm_num
    simp only [map_neg,map_ofNat]
    linear_combination ((analyticJet L.weierstrassP z)^3-analyticJet L.weierstrassP z)*h16
  · have hd : deriv (fun u => -I/4 * L.derivWeierstrassP u) =ᶠ[𝓝 z]
        fun u => (-I/4)*(((fun u => (6:ℂ)*(L.weierstrassP^2) u) + fun _ : ℂ => (-2:ℂ)) u) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      rw [((hasDerivAt_derivWeierstrassP L hu).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp; ring
    have h6 : AnalyticAt ℂ (fun u => (6:ℂ)*(L.weierstrassP^2) u) z :=
      analyticAt_const.mul (hx.pow 2)
    dsimp only [V,x]; rw [analyticJet_deriv,analyticJet_congr hd,analyticJet_const_mul,
      analyticJet_add h6 (analyticAt_const (v:=(-2:ℂ))),analyticJet_const_mul,analyticJet_pow
          hx,analyticJet_const]
    have hI : C (-I/4) * 4 = (-C I : ℂ⟦X⟧) := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 4,← map_mul,← map_neg]; congr 1; ring
    simp only [map_neg,map_ofNat]
    linear_combination (3*x^2-1)*hI

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem square_substitute (V x : ℂ⟦X⟧) (hV : constantCoeff V = 0)
    (hx : constantCoeff x = 1) (hc : 4 * V ^ 2 = x - x ^ 3)
    (hd : 2 * derivative V = -C I * (3 * x ^ 2 - 1)) :
    subst V (squareHorizontal.map (Int.castRingHom ℂ))=x ∧
    subst V (squareRate.map (Int.castRingHom ℂ))*derivative V= -C I := by
  let h := HasSubst.of_constantCoeff_zero' hV
  let φ := (substAlgHom (R:=ℂ) h).toRingHom.comp (PowerSeries.map (Int.castRingHom ℂ))
  have app (v : ℤ⟦X⟧) : φ v = subst V (v.map (Int.castRingHom ℂ)) := by
    simp only [φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,coe_substAlgHom]
  let T := φ squareBranch
  have h₀ : constantCoeff T=0 := by
    rw [show T = _ from app squareBranch,
      show constantCoeff (subst V (squareBranch.map (Int.castRingHom ℂ))) =
        constantCoeff (squareBranch.map (Int.castRingHom ℂ)) from
            constantCoeff_subst_of_constantCoeff_zero hV _,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          square_branch_origin, map_zero]
  have hX : φ X = V := by rw [app,map_X,subst_X h]
  have cubic := congrArg φ square_branch_cubic
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,hX] at cubic
  change T*(1-T)*(1-2*T)=V^2 at cubic
  let y := 1-2*T
  have key : (x-y)*(x^2+x*y+y^2-1)=0 := by dsimp only [y]; linear_combination hc + 4*cubic
  have nz : x^2+x*y+y^2-1 ≠ 0 := by
    intro he
    have contra := congrArg (constantCoeff (R:=ℂ)) he
    norm_num [y,hx,h₀] at contra
  have xy := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right nz)
  have jac := congrArg φ square_rate_inverse
  simp only [squareJacobian,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow] at jac
  rw [← app,← app,xy]
  constructor
  · simp only [y,T,squareHorizontal,map_sub,map_mul,map_one,map_ofNat]
  · rw [xy] at hd
    change (1-6*T+6*T^2)*φ squareRate=1 at jac
    dsimp only [y] at hd
    apply mul_left_cancel₀ (show (2:ℂ⟦X⟧)≠0 by
      intro eq
      have bad := congrArg (constantCoeff (R:=ℂ)) eq
      simp only [map_ofNat,map_zero] at bad
      norm_num at bad)
    linear_combination (φ squareRate)*hd - 2*C I*jac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_actual_vertical (m n : ℤ) :
    let L := CM.lemniscatic
    let z := L.ω₁/2 + ((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4*L.derivWeierstrassP u) z
    analyticJet L.weierstrassP z = subst V (squareHorizontal.map (Int.castRingHom ℂ)) ∧
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.2,L]
  have hx : constantCoeff (analyticJet L.weierstrassP z)=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [z,L.weierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.1,L]
  obtain ⟨sq,der⟩ := square_curve_jet hz
  obtain ⟨hor,jac⟩ := square_substitute V _ hv hx sq der
  refine ⟨hor.symm,series_eq_of_derivative ?_ ?_⟩
  · have h := HasSubst.of_constantCoeff_zero' hv
    rw [analytic_vertical_derivative L θ z hz,derivative_subst h,square_primitive_ode,
      ← coe_substAlgHom (R:=ℂ) h,map_neg,map_mul,map_add,
      show (substAlgHom (R:=ℂ) h) (C θ)=C θ from (substAlgHom h).commutes θ]
    simp only [coe_substAlgHom,hor,neg_mul,mul_assoc,jac]
    ring
  · have cs : constantCoeff (subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ)) =
        constantCoeff (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,squareVertical] using CM.square_row_value m n



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem entire_monomial_jet (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    coeff t (analyticJet (entireMonomial L θ a b i j) z) =
      ∑ l ∈ Finset.range (t+1), coeff t (S*V^l) * coeff l (x^i*Z^j) := by
  intro S
  let f : ℂ → ℂ := fun w => (zeta L w-θ*w)/I
  have hs := (differentiable_sigma L).analyticAt z
  have hp := L.analyticOnNhd_weierstrassP z hz
  have hf : AnalyticAt ℂ f z := by
    have hζ := (differentiableOn_zeta L).analyticAt ((isOpen_compl_lattice L).mem_nhds hz)
    exact (hζ.sub (analyticAt_const.mul analyticAt_id)).div analyticAt_const I_ne_zero
  have eqn : entireMonomial L θ a b i j =ᶠ[𝓝 z] (sigma L)^(2*a+b)*L.weierstrassP^i*f^j := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    exact entireMonomial_eq L θ hi hj hw
  have hc : constantCoeff V=0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have h := HasSubst.of_constantCoeff_zero' hc
  rw [analyticJet_congr eqn,analyticJet_mul ((hs.pow _).mul (hp.pow _)) (hf.pow _),
    analyticJet_mul (hs.pow _) (hp.pow _),analyticJet_pow hs,analyticJet_pow hp,analyticJet_pow
        hf,hx]
  change coeff t (S*subst V x^i*analyticJet (fun w => (zeta L w-θ*w)/I) z^j) = _
  rw [hZ,mul_assoc,← scaled_jet_subst S V _ hv,← coe_substAlgHom (R:=ℂ) h,
    map_mul (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h)]

end GammaMeasure

end
end

-- 来源单元：GammaSigmaDuplication
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable section
noncomputable section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology Real
namespace GammaMeasure
variable (L : PeriodPair)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sigma_double {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L (2*z) = -(℘'[L] z) * sigma L z ^ 4 := by
  obtain ⟨C, _, key⟩ := sigma_identity L hz
  have atZero := eq_of_eventuallyEq_nhdsNE (u := 0)
    (F₁ := fun u ↦ ((L.weierstrassPExcept 0 u - ℘[L] z)*u^2+1) * sigmaProd L u ^ 2)
    (F₂ := fun u ↦ C * (sigma L (u-z) * sigma L (u+z)))
    (((((continuousAt_weierstrassPExcept_zero L).sub continuousAt_const).mul
        (continuousAt_id.pow 2)).add continuousAt_const).mul
        ((differentiable_sigmaProd L).continuous.continuousAt.pow 2))
    (by have hs := continuous_sigma L; fun_prop) (by
      filter_upwards [discr_add L 0 0, self_mem_nhdsWithin] with u hu hne
      have hu' : u ∉ L.lattice := by simpa using hu
      have hn : u ≠ 0 := hne
      rw [← key u hu', weierstrassP_eq_except_zero L u, sigma_eq_mul_sigmaProd L u]
      field_simp
      ; ring)
  simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero, zero_add, sigmaProd_zero, one_pow, mul_one, zero_sub, sigma_neg] at atZero
  have hs := differentiable_sigma L
  have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
      (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
      z := by
    have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
    convert this using 1
  have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
      (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
        sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
    have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
      (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
    have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
      (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
    exact (h1.mul h2).const_mul C
  have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
      fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact key u hu
  have := hL.unique (hR.congr_of_eventuallyEq heq)
  simp only [sub_self, zero_mul, add_zero, deriv_sigma_zero, sigma_zero,
    one_mul, mul_one] at this
  rw [two_mul]
  linear_combination (sigma L (z + z)) * atZero + (sigma L z)^2 * this

end GammaMeasure

namespace GammaMeasure.CM
open LSG.LemniscateIndep


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_sigma_fourth :
    sigma lemniscatic (lemniscatic.ω₁ / 2) ^ 4 = Complex.exp (Real.pi / 2) / 2 := by
  let L := lemniscatic
  let z := L.ω₁ / 2
  have hz : z ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hL := ((differentiable_sigma L (2*z)).hasDerivAt).comp z
    (h := fun w : ℂ => 2*w) ((hasDerivAt_id' z).const_mul 2)
  have hR := (hasDerivAt_derivWeierstrassP L hz).neg.mul
    (((differentiable_sigma L z).hasDerivAt).pow 4)
  have eqn : (fun u : ℂ => sigma L (2*u)) =ᶠ[𝓝 z] fun u =>
      -℘'[L] u * sigma L u ^ 4 := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    exact GammaMeasure.sigma_double L hu
  have h := hL.unique (hR.congr_of_eventuallyEq eqn)
  have hd : 2*z = L.ω₁ := by dsimp [z]; ring
  simp only [Pi.neg_apply,Pi.pow_apply] at h
  rw [hd, deriv_sigma_of_mem L L.ω₁_mem_lattice,
    sigmaSign_of_half_notMem L L.ω₁_div_two_notMem_lattice,
    square_torsion.1, square_torsion.2, square_invariants.1, eta_varpi] at h
  have he : (((Real.pi / varpi : ℝ) : ℂ) * (L.ω₁ / 2)) = (Real.pi : ℂ) / 2 := by
    change _ * ((varpi : ℂ) / 2) = _
    push_cast
    field_simp [varpi_ne_zero'] ; exact div_self (ofReal_ne_zero.mpr varpi_pos.ne')
  rw [he] at h
  change sigma L z ^ 4 = _
  linear_combination h / 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem square_sigma_gt_one : 1 < ‖sigma lemniscatic (lemniscatic.ω₁ / 2)‖ := by
  have h := congrArg norm square_sigma_fourth
  rw [norm_pow,norm_div,Complex.norm_exp] at h
  norm_num at h
  have he := Real.add_one_le_exp (Real.pi / 2)
  have hp := Real.pi_gt_three
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 4
  norm_num at hpw
  linarith


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_sigma_cube :
    ‖sigma equianharmonic hexNode‖ ^ 3 = Real.exp (Real.pi / Real.sqrt 3) := by
  let L := equianharmonic
  let w := 2 * L.ω₁ + L.ω₂
  have hw : w ∈ L.lattice := PeriodPair.mem_lattice.mpr ⟨2,1,by simp [w]⟩
  have hη : eta L w = (2 + rhoBar) * etaRho := by
    simpa [etaR,w,L] using eta_rho 2 1
  have h : 2 * hexNode = -hexNode + w := by unfold hexNode w L; ring
  have harg : eta L w * (-hexNode + w / 2) = ((Real.pi / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [hη,etaRho]
    change (2 + rhoBar) * _ * (-((2 * (omegaRho : ℂ) + rho * omegaRho) / 3) +
      (2 * (omegaRho : ℂ) + rho * omegaRho) / 2) = _
    have hprod : (2 + rhoBar) * (2 + rho) = 3 := by rw [rhoBar_eq]; linear_combination -rho_sq
    rw [ofReal_div]
    change _ = (Real.pi : ℂ) / r3
    calc
      _ = ((2+rhoBar)*(2+rho)) * ((Real.pi : ℂ) / r3) / 3 := by
        field_simp [r3_ne_zero,omegaRho_ne_zero']
        have hi := mul_inv_cancel₀ omegaRho_ne_zero'
        grind
      _ = _ := by rw [hprod]; ring
  have hd := GammaMeasure.sigma_double L hex_node_regular
  rw [h,sigma_add L hw,harg,sigma_neg] at hd
  have hn := congrArg norm hd
  have hs : ‖sigmaSign L w‖ = 1 := by unfold sigmaSign; split <;> simp
  have hp : ‖℘'[L] hexNode‖ = 1 := by rcases hex_torsion.2 with h|h <;> simp [L,h]
  simp only [norm_mul,norm_pow,norm_neg,Complex.norm_exp,Complex.ofReal_re,hs,hp,one_mul] at hn
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (sigma_ne_zero L hex_node_regular))
  rw [← pow_succ]
  exact hn.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hex_sigma_gt_one : 1 < ‖sigma equianharmonic hexNode‖ := by
  have h := hex_sigma_cube
  have hpos : 0 < Real.pi / Real.sqrt 3 := by positivity
  by_contra! hn
  have hpw := pow_le_pow_left₀ (norm_nonneg _) hn 3
  norm_num at hpw
  linarith [Real.one_lt_exp_iff.mpr hpos]

end GammaMeasure.CM

end
end

