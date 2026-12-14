import Conjectures.Goldbach.Ogp14SecondUnion13.Dbl

-- Adapted from Conjectures.Goldbach.Ogp14FirstUnion13.Part3Saturation
-- at 25b08373e. The transformation, trace coefficients and dyadic
-- intervals below were recomputed for the six points of the second curve.
noncomputable section
namespace SecondUnion.Dbl
open Matrix Real WeierstrassCurve Affine

abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ

-- Rounded inverse Cholesky factor of the estimated Gram matrix, scaled by 100.
def T : Mat :=
  !![67,0,0,0,0,0;
     22,71,0,0,0,0;
     0,7,68,0,0,0;
     -50,-44,44,101,0,0;
     51,15,-2,-50,86,0;
     -71,-71,37,137,-45,112]

lemma detT : T.det = 314687804032 := by
  have hl : T.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  rw [det_of_isLowerTriangular T hl]
  norm_num [Fin.prod_univ_succ,T]

lemma det_trace (M : Mat) (hm : M.PosSemidef) :
    M.det ≤ (M.trace / 6)^6 := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1)
    hm.isHermitian.eigenvalues (fun _ _ => le_rfl.trans zero_le_one)
      (by simp) (fun i _ => hm.eigenvalues_nonneg i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  have hd : M.det = ∏ i, hm.isHermitian.eigenvalues i := hm.isHermitian.det_eq_prod_eigenvalues
  have ht : M.trace = ∑ i, hm.isHermitian.eigenvalues i := hm.isHermitian.trace_eq_sum_eigenvalues
  rw [← hd, ← ht] at h
  have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hm.det_nonneg _) h 6
  rw [Real.rpow_inv_natCast_pow hm.det_nonneg (by decide : (6:ℕ) ≠ 0)] at h6
  simpa using h6

lemma scalar_bound (z : ℝ)
    (h : 314687804032 * z * 314687804032 ≤ (60100/6)^6) : z < 10.25 := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 314687804032 by norm_num)
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 314687804032 by norm_num)
  exact h.trans_lt (by norm_num)

lemma det_bound (M : Mat) (hm : M.PosSemidef) (ht : (T * M * Tᴴ).trace ≤ 60100) :
    314687804032 * M.det * 314687804032 ≤ (60100/6)^6 := by
  have hp := hm.mul_mul_conjTranspose_same T
  have h := (det_trace _ hp).trans (pow_le_pow_left₀
    (div_nonneg hp.trace_nonneg (by norm_num)) (div_le_div_of_nonneg_right ht
      (show (0:ℝ) ≤ 6 by norm_num)) 6)
  rw [det_mul, det_mul, det_conjTranspose, star_trivial, detT] at h
  exact h

def interval (Q : E.Point) (k : ℕ) : Prop :=
  k * 0.69314718 / 2 - 37/60 ≤ 4096*height Q ∧
  4096*height Q ≤ ((k:ℝ)+1) * 0.69314719 / 2 + 13/5

def checkBits (x : ℚ) (k : ℕ) : Bool :=
  let m := size (iter 6 (x.num,(x.den:ℤ)))
  decide (2^k ≤ m ∧ m ≤ 2^(k+1))

lemma given_x (Q : E.Point) (x : ℚ) (hx : ab Q = (x.num,(x.den:ℤ)))
    (k : ℕ) (hk : checkBits x k) : interval Q k := by
  let m := size (iter 6 (ab Q))
  have hc : 2^k ≤ m ∧ m ≤ 2^(k+1) := by
    unfold m
    rw [hx]
    exact of_decide_eq_true hk
  have hlo : (2:ℝ)^k ≤ m := by exact_mod_cast hc.1
  have hhi : (m:ℝ) ≤ 2^(k+1) := by exact_mod_cast hc.2
  have h1 := log_le_log (by positivity) hlo
  have h2 := log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
  rw [log_pow] at h1 h2
  push_cast at h2
  have hb : log (m:ℝ) / 2 - 37/60 ≤ 4^6 * height Q ∧
      4^6 * height Q ≤ log (m:ℝ) / 2 + 13/5 := bracket Q 6
  have hl := mul_le_mul_of_nonneg_left (show 0.69314718 ≤ log 2 by linarith [log_two_gt_d9])
    (show (0:ℝ) ≤ k by positivity)
  have hu := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.69314719 by linarith [log_two_lt_d9])
    (show (0:ℝ) ≤ (k:ℝ)+1 by positivity)
  constructor <;> linarith only [hl,hu,h1,h2,hb.1,hb.2]

def sumX (i j : Fin 6) : ℚ :=
  (((xy i).2 - (xy j).2) / ((xy i).1 - (xy j).1))^2 - (xy i).1 - (xy j).1

lemma given_point {P : Fin 6 → E.Point} (hP : coords P) (i : Fin 6) (k : ℕ)
    (hk : checkBits (xy i).1 k) : interval (P i) k := by
  obtain ⟨h,e⟩ := hP i
  exact given_x _ _ (by rw [e]; rfl) k hk

lemma given_sum {P : Fin 6 → E.Point} (hP : coords P) (i j : Fin 6) (k : ℕ)
    (hne : (xy i).1 ≠ (xy j).1) (hk : checkBits (sumX i j) k) :
    interval (P i + P j) k := by
  obtain ⟨h,e⟩ := hP i
  obtain ⟨h',e'⟩ := hP j
  apply given_x _ _ _ k hk
  rw [e,e',Point.add_some (fun t => hne t.1)]
  simp only [ab,slope_of_X_ne hne, addX]
  norm_num [E,W,WeierstrassCurve.map,toAffine,sumX]


-- Trace expansion, with the 21 independent entries grouped by height.
def U : Mat :=
  !![15115,9568,-4929,-17327,7581,-7952;
     9568,12292,-4117,-14921,4485,-7952;
     -4929,-4117,7933,9613,-1837,4144;
     -17327,-14921,9613,31470,-10465,15344;
     7581,4485,-1837,-10465,9421,-5040;
     -7952,-7952,4144,15344,-5040,12544]

set_option maxHeartbeats 2000000 in
lemma factor : Tᴴ * T = U := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_succ, T, U]

-- Contract with the positive matrix Tᴴ T before applying scalar interval bounds.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma trace_formula (P : Fin 6 → E.Point) : (T * gram P * Tᴴ).trace =
    28174*height (P 0) + 25229*height (P 1) + 5059*height (P 2)
    + 49226*height (P 3) + 14697*height (P 4) + 14000*height (P 5)
    + 9568*height (P 0 + P 1) - 4929*height (P 0 + P 2) - 17327*height (P 0 + P 3)
    + 7581*height (P 0 + P 4) - 7952*height (P 0 + P 5) - 4117*height (P 1 + P 2)
    - 14921*height (P 1 + P 3) + 4485*height (P 1 + P 4) - 7952*height (P 1 + P 5)
    + 9613*height (P 2 + P 3) - 1837*height (P 2 + P 4) + 4144*height (P 2 + P 5)
    - 10465*height (P 3 + P 4) + 15344*height (P 3 + P 5) - 5040*height (P 4 + P 5) := by
  rw [trace_mul_cycle, factor]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_succ]
  norm_num [U]
  simp only [gram, of_apply, twice]
  rw [add_comm (P 1) (P 0)]
  rw [add_comm (P 2) (P 0)]
  rw [add_comm (P 3) (P 0)]
  rw [add_comm (P 4) (P 0)]
  rw [add_comm (P 5) (P 0)]
  rw [add_comm (P 2) (P 1)]
  rw [add_comm (P 3) (P 1)]
  rw [add_comm (P 4) (P 1)]
  rw [add_comm (P 5) (P 1)]
  rw [add_comm (P 3) (P 2)]
  rw [add_comm (P 4) (P 2)]
  rw [add_comm (P 5) (P 2)]
  rw [add_comm (P 4) (P 3)]
  rw [add_comm (P 5) (P 3)]
  rw [add_comm (P 5) (P 4)]
  ring

-- Each exponent gives the lower endpoint of a dyadic interval after six doublings.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma trace_bound (P : Fin 6 → E.Point) (hP : coords P) :
    (T * gram P * Tᴴ).trace ≤ 60100 := by
  rw [trace_formula]
  have h00 := (given_point hP 0 25953 (by decide +kernel)).2
  have h11 := (given_point hP 1 25899 (by decide +kernel)).2
  have h22 := (given_point hP 2 25818 (by decide +kernel)).2
  have h33 := (given_point hP 3 25024 (by decide +kernel)).2
  have h44 := (given_point hP 4 24395 (by decide +kernel)).2
  have h55 := (given_point hP 5 24417 (by decide +kernel)).2
  have h01 := (given_sum hP 0 1 35990 (by decide) (by decide +kernel)).2
  have h02 := (given_sum hP 0 2 53364 (by decide) (by decide +kernel)).1
  have h03 := (given_sum hP 0 3 69185 (by decide) (by decide +kernel)).1
  have h04 := (given_sum hP 0 4 33200 (by decide) (by decide +kernel)).2
  have h05 := (given_sum hP 0 5 43639 (by decide) (by decide +kernel)).1
  have h12 := (given_sum hP 1 2 46144 (by decide) (by decide +kernel)).1
  have h13 := (given_sum hP 1 3 67951 (by decide) (by decide +kernel)).1
  have h14 := (given_sum hP 1 4 60248 (by decide) (by decide +kernel)).2
  have h15 := (given_sum hP 1 5 58008 (by decide) (by decide +kernel)).1
  have h23 := (given_sum hP 2 3 26832 (by decide) (by decide +kernel)).2
  have h24 := (given_sum hP 2 4 37663 (by decide) (by decide +kernel)).1
  have h25 := (given_sum hP 2 5 54760 (by decide) (by decide +kernel)).2
  have h34 := (given_sum hP 3 4 64243 (by decide) (by decide +kernel)).1
  have h35 := (given_sum hP 3 5 24626 (by decide) (by decide +kernel)).2
  have h45 := (given_sum hP 4 5 50081 (by decide) (by decide +kernel)).1
  push_cast at h00 h11 h22 h33 h44 h55 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  linarith only [h00, h11, h22, h33, h44, h55, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

end SecondUnion.Dbl
end

noncomputable section
open Matrix MeasureTheory Finset Module Filter Topology
open scoped MatrixOrder
namespace SecondUnion
namespace Saturation

theorem parallelogram (P Q : E.Point) :
    height (P+Q) + height (P-Q) = 2 * (height P + height Q) := by
  let := Dbl.curve
  exact SixEnergy.ht_law P Q

theorem ht_zero : height 0 = 0 := by
  have h := parallelogram 0 0
  rw [zero_add,sub_zero] at h
  linarith

def pair (P : E.Point) : E.Point →+ ℝ where
  toFun Q := (height (P + Q) - height P - height Q) / 2
  map_zero' := by rw [add_zero, ht_zero]; ring
  map_add' Q R := by
    have h₁ := parallelogram (P + Q) R
    have h₂ := parallelogram (P + R) Q
    have h₃ := parallelogram P (Q - R)
    rw [add_assoc, add_sub_assoc] at h₁
    rw [add_assoc, add_comm R Q, show P + R - Q = P - (Q - R) by abel] at h₂
    linarith only [h₁,h₂,h₃,parallelogram Q R]

lemma pair_comm (P Q : E.Point) : pair P Q = pair Q P := by
  change (height (P + Q) - height P - height Q) / 2 =
    (height (Q + P) - height Q - height P) / 2
  rw [add_comm P Q]; ring

lemma pair_self (P : E.Point) : pair P P = height P := by
  have h := parallelogram P P
  rw [sub_self, ht_zero] at h
  change (height (P + P) - height P - height P) / 2 = _
  linarith

lemma height_smul (P : E.Point) (l : ℕ) : height (l • P) = (l : ℝ)^2 * height P := by
  rw [← pair_self, map_nsmul, pair_comm, map_nsmul, pair_self, nsmul_eq_mul, nsmul_eq_mul]
  ring

abbrev V := Fin 6 → ℝ
abbrev Z := Fin 6 → ℤ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ
def vec (a : Z) : V := fun i => a i

lemma gram_sum (P : Fin 6 → E.Point) (a : Z) :
    vec a ⬝ᵥ (gram P *ᵥ vec a) = height (∑ i, a i • P i) := by
  rw [← pair_self, map_sum]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, pair_comm, map_sum]
  congr 1
  change ∑ j, gram P i j * (a j : ℝ) = _
  simp only [map_zsmul, zsmul_eq_mul]
  refine sum_congr rfl fun j _ => mul_comm _ _

lemma height_nonnegative (Q : E.Point) : 0 ≤ height Q := by
  let := Dbl.curve
  obtain ⟨K,h⟩ := SixEnergy.converges (W.map (Int.castRingHom ℚ))
  refine ge_of_tendsto' (h Q).1 fun n => div_nonneg ?_ (by positivity)
  apply Real.sSup_nonneg
  rintro _ ⟨x,y,he,_,rfl⟩
  exact Real.log_nonneg (le_max_of_le_right (by exact_mod_cast x.den_pos))

-- Clear the denominators on rational vectors and use density for the real form.
lemma psd_of_z (A : Mat) (hs : A.IsHermitian)
    (hz : ∀ z : Z, 0 ≤ vec z ⬝ᵥ (A *ᵥ vec z)) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hs,fun x => ?_⟩
  simp only [star_trivial]
  have hd : DenseRange (fun y : Fin 6 → ℚ => fun i => (y i : ℝ)) :=
    DenseRange.piMap (X := fun _ => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  refine hd.induction_on (p := fun v => 0 ≤ v ⬝ᵥ (A *ᵥ v)) x
    (isClosed_le continuous_const ?_) ?_
  · simp only [mulVec,dotProduct]
    fun_prop
  intro y
  let D := ∏ i, (y i).den
  have hD : 0 < D := prod_pos fun i _ => (y i).den_pos
  have h (i : Fin 6) : ∃ a : ℤ, (D : ℝ) * (y i : ℝ) = a := by
    obtain ⟨k,hk⟩ := dvd_prod_of_mem (fun j => (y j).den) (mem_univ i)
    refine ⟨k * (y i).num,?_⟩
    have hi : ((y i).den : ℝ) * (y i : ℝ) = (y i).num := by
      exact_mod_cast (y i).den_mul_eq_num
    unfold D
    rw [hk]
    push_cast
    rw [← hi]
    ring
  choose z hz' using h
  have he : vec z = (D : ℝ) • (fun i => (y i : ℝ)) := funext fun i => (hz' i).symm
  have hb := hz z
  rw [he, mulVec_smul, smul_dotProduct, dotProduct_smul,smul_eq_mul,smul_eq_mul] at hb
  have hp : 0 < (D : ℝ) := by exact_mod_cast hD
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hb hp) hp

end Saturation
open Saturation in
theorem gram_psd (P : Fin 6 → E.Point) : (gram P).PosSemidef := by
  refine psd_of_z _ ?_ (fun z => by rw [gram_sum]; exact height_nonnegative _)
  ext i j
  simp only [conjTranspose_apply, star_trivial]
  exact pair_comm _ _

-- The transformed trace bounds the geometric mean of the six eigenvalues.
theorem regulator_bound (P : Fin 6 → E.Point) (hP : coords P) : regulator P < 10.25 := by
  rw [regulator_eq]
  have h := Dbl.det_bound (gram P) (gram_psd P) (Dbl.trace_bound P hP)
  generalize (gram P).det = z at h ⊢
  exact Dbl.scalar_bound z h

end SecondUnion
end
