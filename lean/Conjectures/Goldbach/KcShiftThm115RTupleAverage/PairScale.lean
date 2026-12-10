import Conjectures.Goldbach.KcShiftThm115RTupleAverage.PairBV

open Finset Filter KcShiftP71.TypeI

namespace KcShiftTuple

theorem vaughan_index_bound {x : ℝ} (hx : 1 ≤ x) {i : ℕ ⊕ (ℕ × ℕ)}
    (hi : i ∈ I12 (x ^ (1 / 10 : ℝ))) : (hS i : ℝ) ≤ x ^ (1 / 5 : ℝ) := by
  let U := x ^ (1 / 10 : ℝ)
  have hU : 1 ≤ U := Real.one_le_rpow hx (by norm_num)
  have hfloor : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hsq : U * U = x ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hx)]
    norm_num
  rw [← hsq]
  change i ∈ I12 U at hi
  cases i with
  | inl d =>
    simp only [I12, inl_mem_disjSum, mem_Icc] at hi
    change (d : ℝ) ≤ U * U
    exact ((by exact_mod_cast hi.2 : (d : ℝ) ≤ ⌊U⌋₊).trans hfloor).trans
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ U by linarith)])
  | inr u =>
    simp only [I12, inr_mem_disjSum, mem_product, mem_Icc] at hi
    change ((u.1 * u.2 : ℕ) : ℝ) ≤ U * U
    push_cast
    exact mul_le_mul ((by exact_mod_cast hi.1.2 : (u.1 : ℝ) ≤ ⌊U⌋₊).trans hfloor)
      ((by exact_mod_cast hi.2.2 : (u.2 : ℝ) ≤ ⌊U⌋₊).trans hfloor) (by positivity) (by linarith)

/-- Every truncated squarefree sieve divisor fits the double Vaughan modulus,
including the extra layer needed by the Brun remainder. -/
theorem pair_modulus_scale {x Y z : ℝ} (hx : 1 ≤ x) (hY : x ^ (9 / 10 : ℝ) ≤ Y)
    (hz : 1 ≤ z) {R P : ℕ} (hP : Squarefree P)
    (hpr : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ z)
    (hcut : z ^ (R + 1) ≤ x ^ (1 / 200 : ℝ))
    {i j : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 (x ^ (1 / 10 : ℝ)))
    (hj : j ∈ I12 (x ^ (1 / 10 : ℝ)))
    {e : ℕ} (he : e ∣ P) (hcount : e.primeFactors.card ≤ R + 1) :
    hS i * hS j * e ∈ Icc 1 ⌊Y ^ (9 / 20 : ℝ)⌋₊ := by
  have he0 : e ≠ 0 := by rintro rfl; exact hP.ne_zero (by simpa using he)
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have heprod := Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd he)
  have hez : (e : ℝ) ≤ z ^ (R + 1) := calc
    (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by rw [← Nat.cast_prod, heprod]
    _ ≤ ∏ _p ∈ e.primeFactors, z := prod_le_prod₀ (by intros; positivity)
      (fun p hp => hpr p (Nat.primeFactors_mono he hP.ne_zero hp))
    _ ≤ z ^ (R + 1) := by rw [prod_const]; exact pow_le_pow_right₀ hz hcount
  refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (hS_ne_zero _ _ hi) (hS_ne_zero _ _ hj)) he0), Nat.le_floor ?_⟩
  push_cast
  calc (hS i : ℝ) * (hS j : ℝ) * (e : ℝ)
      ≤ (x ^ (1 / 5 : ℝ) * x ^ (1 / 5 : ℝ)) * x ^ (1 / 200 : ℝ) :=
        mul_le_mul (mul_le_mul (vaughan_index_bound hx hi) (vaughan_index_bound hx hj)
          (by positivity) (by positivity)) (hez.trans hcut) (by positivity) (by positivity)
    _ = (x ^ (9 / 10 : ℝ)) ^ (9 / 20 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)

/-- The truncation levels used for the sieve fit every fixed positive power of x. -/
theorem brun_cutoff_scale {ζ c ε : ℝ} (hζ : ζ < 1) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (Real.exp ((Real.log x) ^ ζ)) ^
      (⌈c * Real.log (Real.log x)⌉₊ + 1) ≤ x ^ ε := by
  have hc2 : 0 < c + 2 := by linarith
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr hζ)).bound (div_pos hε hc2)
  filter_upwards [Real.tendsto_log_atTop.eventually hlog,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    eventually_gt_atTop (0 : ℝ)] with x h hL hx
  let L := Real.log x
  have hLpos : 0 < L := (Real.exp_pos 1).trans_le hL
  have hll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hLpos).mpr hL
  change ‖Real.log L‖ ≤ ε / (c+2) * ‖L ^ (1-ζ)‖ at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at h
  have h1 : (c+2) * Real.log L ≤ ε * L ^ (1-ζ) := by
    calc _ ≤ (c+2) * (ε / (c+2) * L ^ (1-ζ)) := mul_le_mul_of_nonneg_left h hc2.le
         _ = _ := by field_simp
  have hn := Nat.ceil_lt_add_one (mul_nonneg hc (by linarith : 0 ≤ Real.log L))
  have hn' : ((⌈c * Real.log L⌉₊ : ℝ) + 1) ≤ (c+2) * Real.log L := by linarith
  have h2 := mul_le_mul_of_nonneg_right (hn'.trans h1) (Real.rpow_nonneg hLpos.le ζ)
  rw [mul_assoc ε, ← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h2
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  push_cast
  exact h2.trans_eq (mul_comm _ _)


/-- All three remainders in the pair estimate save an arbitrary power of
the logarithm after division by the number of prime cofactors. -/
theorem pair_remainder_scale {ζ D : ℝ} (hζ : 0 < ζ) (hD : 0 < D)
    (C T : ℝ) (hC : 0 ≤ C) (hT : D+16 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
    let L := Real.log x
    let z := Real.exp (L^ζ)
    let R := ⌈T*Real.log L⌉₊
    let H := (1+Real.log ⌊x^(1/10:ℝ)⌋₊)^2
    ∀ s Y : ℝ, 0 ≤ s → 0 < Y → Y ≤ 8*s*L → L/2 ≤ Real.log Y → ∀ E : ℝ, |E| ≤ 1 →
    4*L^2*L^2*(C*Y*(Real.log Y)^(-(D+16))) +
      3*Real.exp (-((R:ℝ)+1))*L^2*L^2*s*(H+H^2)^2 +
      |E| *s*((L^2)^2*(H+H^2)*(L/Real.log 2)*(2/z)*(H+2*H^2)) ≤ s*(K*L^(-D)) := by
  let J := D+16
  have hJ : 0 < J := by dsimp [J]; linarith
  let B := (2:ℝ)^J
  let K := 32*C*B+1200+1440/Real.log 2
  have hb : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have hsl := (isLittleO_log_rpow_atTop hζ).bound (inv_pos.mpr hJ)
  filter_upwards [Real.tendsto_log_atTop.eventually hsl,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop (2:ℝ)] with x hsl hL hx
  intro L z R H s Y hs _ hY hlog E hE
  let t := L^(-J)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have ht : 0 ≤ t := Real.rpow_nonneg hLp.le _
  have hfinish : L^16*t=L^(-D) := by
    rw [show (16:ℕ) = 16 from rfl,←Real.rpow_natCast,show t=L^(-J) from rfl,←Real.rpow_add hLp]
    congr 1; dsimp [J]; norm_num
  have hp (n : ℕ) (hn : n ≤ 16) : L^n*t ≤ L^(-D) := by
    rw [←hfinish]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hn) ht
  have hrate : (Real.log Y)^(-J) ≤ B*t := by
    apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < L/2) hlog (neg_nonpos.mpr hJ.le)).trans_eq
    rw [Real.div_rpow hLp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  have hcut : Real.exp (-((R:ℝ)+1)) ≤ t := by
    rw [show t=L^(-J) from rfl,Real.rpow_def_of_pos hLp]
    apply Real.exp_le_exp.mpr
    have hh : T*Real.log L ≤ (R:ℝ) := Nat.le_ceil _
    nlinarith [mul_le_mul_of_nonneg_right hT hl]
  have hz : 1/z ≤ t := by
    rw [show 1/z=Real.exp (-(L^ζ)) by simp [z,Real.exp_neg],show t=Real.exp (Real.log L*(-J)) from Real.rpow_def_of_pos hLp _]
    apply Real.exp_le_exp.mpr
    change ‖Real.log L‖ ≤ J⁻¹ * ‖L^ζ‖ at hsl
    rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hLp.le _)] at hsl
    have h := mul_le_mul_of_nonneg_left hsl hJ.le
    rw [←mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul] at h
    linarith
  let U := x^(1/10:ℝ)
  have hx1 : 1 ≤ x := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1/10:ℝ) ≤ 1)
  have hfloor : 1 ≤ (⌊U⌋₊:ℝ) := by exact_mod_cast (Nat.le_floor hU : 1 ≤ ⌊U⌋₊)
  have hf : 0 ≤ Real.log (⌊U⌋₊:ℝ) := Real.log_nonneg hfloor
  have hlf : Real.log (⌊U⌋₊:ℝ) ≤ L := Real.log_le_log (by linarith) ((Nat.floor_le (by linarith)).trans hUx)
  have hH : 0 ≤ H := sq_nonneg _
  have hH' : H ≤ 4*L^2 := by
    change (1+Real.log (⌊U⌋₊:ℝ))^2 ≤ _
    nlinarith [sq_le_sq' (by linarith : -(2*L) ≤ 1+Real.log (⌊U⌋₊:ℝ)) (by linarith : 1+Real.log (⌊U⌋₊:ℝ) ≤ 2*L)]
  have hsH := pow_le_pow_left₀ hH hH' 2
  have h24 := pow_le_pow_right₀ hL (by decide : 2 ≤ 4)
  have h₁ : H+H^2 ≤ 20*L^4 := by nlinarith
  have h₂ : H+2*H^2 ≤ 36*L^4 := by nlinarith
  have hrate0 : 0 ≤ (Real.log Y)^(-J) := Real.rpow_nonneg (by linarith) _
  have first : 4*L^2*L^2*(C*Y*(Real.log Y)^(-J)) ≤ (32*C*B*s)*L^(-D) := by
    calc _ ≤ 4*L^2*L^2*(C*(8*s*L)*(B*t)) := by gcongr
         _ = (32*C*B*s)*(L^5*t) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hp 5 (by decide)) (by positivity)
  have second : 3*Real.exp (-((R:ℝ)+1))*L^2*L^2*s*(H+H^2)^2 ≤ (1200*s)*L^(-D) := by
    calc _ ≤ 3*t*L^2*L^2*s*(20*L^4)^2 := by gcongr
         _ = (1200*s)*(L^12*t) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hp 12 (by decide)) (by positivity)
  have hz2 : 2/z ≤ 2*t := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)
  have third : |E| *s*((L^2)^2*(H+H^2)*(L/Real.log 2)*(2/z)*(H+2*H^2)) ≤ (1440/Real.log 2*s)*L^(-D) := by
    calc _ ≤ 1*s*((L^2)^2*(20*L^4)*(L/Real.log 2)*(2*t)*(36*L^4)) := by gcongr
         _ = (1440/Real.log 2*s)*(L^13*t) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hp 13 (by decide)) (by positivity)
  exact (add_le_add (add_le_add first second) third).trans_eq (by dsimp [K]; ring)

end KcShiftTuple
