import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedPay.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Cost of the smoothed left frequency on the fixed shift

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 019 and 050
(Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90). The fixed shift
allows the fourth root of the left frequency to be removed from the
exceptional spectral factor. With the exponent 55/100 for the modulus,
the resulting bounds hold on both ranges of the shorter variable.
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace HBFixedSieve.Price

def amount (H R C : ℕ) : ℝ :=
  (H:ℝ)^(1/1000:ℝ) * ((C:ℝ)^2/(R:ℝ)^2)^(1/4:ℝ)

def rate (H R C m : ℕ) : ℝ := amount H R C * (m:ℝ)^(-(1/4):ℝ)

def budget (H N R e C : ℕ) : ℝ :=
  rate H R C (r6DispM N e C (r5WSize (!(r5DispShort H N)) R) (r6BoxU H))

def sharp (x : R6Axis) : Prop := x.r ≤ 55/100 - hbSplit x.n

def fourth (x : R6Axis) : ℝ := 1/1000 + 2*(x.n+x.w-x.r)/4 + 2*r6ι

theorem rate_nonneg (H R C m : ℕ) : 0 ≤ rate H R C m := by
  unfold rate amount
  positivity

theorem budget_nonneg (H N R e C : ℕ) : 0 ≤ budget H N R e C :=
  rate_nonneg _ _ _ _

theorem rate_sqrt (H R C m : ℕ) :
    rate H R C m * Real.sqrt m = amount H R C * (m:ℝ)^(1/4:ℝ) := by
  rw [rate, mul_assoc, Real.sqrt_eq_rpow]
  by_cases hm : m = 0
  · norm_num [hm]
  rw [← Real.rpow_add (by positivity : (0:ℝ) < m)]
  norm_num

theorem exponent_cost {x : R6Axis} (hx : sharp x) :
    x.n+x.r-x.a+x.y/4+x.r+x.t+fourth x+x.f/2+x.b+x.r+x.t+50*r6ι ≤ x.z-1600*r6ι := by
  have hq := x.q1
  have hd := x.d1
  have hn := x.nr.1
  unfold sharp at hx
  rcases x.cut with ⟨h,hw,ht,ha,hu⟩|⟨h,hw,ht,ha,hu⟩
  · rw [hbSplit, ite_eq_left h] at hq hx
    unfold fourth R6Axis.f R6Axis.b R6Axis.y R6Axis.z
    unfold r6ι r6η at *
    linarith
  · rw [hbSplit, ite_eq_right (not_lt.mpr h)] at hq hx
    unfold fourth R6Axis.f R6Axis.b R6Axis.y R6Axis.z
    unfold r6ι r6η at *
    linarith

theorem low_frequency (x : R6Axis) : x.y + 2*x.r + 3*r6ι ≤ 2*(x.n+x.w) := by
  have hr := x.r1
  have hn := x.nr.1
  rcases x.cut with ⟨h,hw,ht,ha,_⟩|⟨h,hw,ht,ha,_⟩
  · rw [hbSplit, ite_eq_left h] at hr
    unfold R6Axis.y
    unfold r6ι r6η at *
    linarith
  · rw [hbSplit, ite_eq_right (not_lt.mpr h)] at hr
    unfold R6Axis.y
    unfold r6ι r6η at *
    linarith

theorem exponent_row (x : R6Axis) : x.a + 2*r6ι < x.r := by
  have hh := x.high
  have ha := x.a1
  have hn := x.nr.2
  have hd := x.d1
  have hq := x.q1
  unfold hbSplit at hq
  unfold r6ι r6η at *
  split at hq <;> linarith

variable {H M N Q D R F B k J e C m : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem sharp_fit (h : R6Fit H M N Q D R s x)
    (hr : (R:ℝ) ≤ (H:ℝ)^(55/100 - r4X H N)) : sharp x := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have hn' : x.n = r6Log H N := by
    apply le_antisymm
    · exact r6_exp_le (h.n.trans (r6_log_eq hn).symm).le
    · exact r6_exp_le ((r6_log_eq hn).trans h.n.symm).le
  unfold sharp
  rw [hn']
  exact r6_exp_le (h.r.le.trans hr)

theorem e_lt_r (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N) : e < R := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  exact (r6_fit_e h he).2.le.trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hh.large (exponent_row x)).trans_eq h.r)

theorem freq_max (h : R6Fit H M N Q D R s x)
    (hc : N*r5WSize s R ≤ 4*C) (hm : R6Up H m x.y) :
    2*(m:ℝ) ≤ (C:ℝ)^2 / (R:ℝ)^2 := by
  have hr : (0:ℝ) < R := (Real.rpow_pos_of_pos r6_pos _).trans_eq h.r
  have hn : (N:ℝ)*r5WSize s R ≤ 4*(C:ℝ) := by exact_mod_cast hc
  have ht := r6_lower_mul h.n.le h.w.le
  have hlow : (H:ℝ)^(x.n+x.w-r6ι) ≤ C := by
    rw [Real.rpow_sub r6_pos, div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)]
    exact (ht.trans hn).trans (by rw [mul_comm]; gcongr; exact (by norm_num : (4:ℝ) ≤ 64).trans hh.small)
  have hs := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num)).times hm).times ((r6_from_eq h.r).power 2)
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (R:ℝ)^2), sq (C:ℝ)]
  exact (hs.raise (by norm_num; linarith only [low_frequency x])).le.trans (r6_lower_mul hlow hlow)

theorem amount_fit (h : R6Fit H M N Q D R s x) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (amount H R C) (fourth x) := by
  have hR : (H:ℝ)^(x.r*2) ≤ (R:ℝ)^2 := by
    rw [mul_two,Real.rpow_add r6_pos,h.r,sq]
  have hv := (r6_exact H (1/1000)).times
    ((((r6_fit_C h hc).power 2).over hR).realPower (by norm_num : (0:ℝ) ≤ 1/4))
  exact hv.raise (by unfold fourth r6ι; norm_num; linarith)

theorem price_bound {U Z : ℝ} (hu : 0 < U) (hz : 0 ≤ Z)
    (hum : U ≤ 2*(m:ℝ)) :
    (H:ℝ)^(1/2000:ℝ) * Real.sqrt U * (Z/U)^(1/4:ℝ) ≤
      (H:ℝ)^(1/1000:ℝ) * Z^(1/4:ℝ) * (m:ℝ)^(1/4:ℝ) := by
  have hroot : Real.sqrt U = U^(1/4:ℝ) * U^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu]
    norm_num
  have h2 : (2:ℝ)^(1/4:ℝ) ≤ (H:ℝ)^(1/2000:ℝ) := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/4:ℝ) ≤ 1)
    rw [Real.rpow_one] at h₁
    exact h₁.trans (((by norm_num : (2:ℝ) ≤ 64).trans hh.small).trans
      (r6_mono (by norm_num [r6ι])))
  have h₃ := Real.rpow_le_rpow hu.le hum (by norm_num : 0 ≤ (1/4:ℝ))
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ (m:ℝ)^(1/4:ℝ)))
  have h₅ : U^(1/4:ℝ) * (Z/U)^(1/4:ℝ) = Z^(1/4:ℝ) := by
    rw [← Real.mul_rpow hu.le (div_nonneg hz hu.le), mul_div_cancel₀ _ hu.ne']
  rw [hroot, mul_assoc, mul_assoc, h₅]
  calc
    _ ≤ (H:ℝ)^(1/2000:ℝ) * (((H:ℝ)^(1/2000:ℝ) * (m:ℝ)^(1/4:ℝ)) * Z^(1/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄ (by positivity))
        (by positivity)
    _ = _ := by
      rw [show (H:ℝ)^(1/1000:ℝ) = (H:ℝ)^(1/2000:ℝ) * (H:ℝ)^(1/2000:ℝ) by
        rw [← Real.rpow_add r6_pos]; norm_num]
      ring

theorem spectral_cost {ρ z : ℕ} {U : ℝ} (hr : 0 < R) (hρ : R^2 ≤ ρ)
    (hz : 0 < z) (hu : 0 < U) (hum : U ≤ 2*(m:ℝ))
    (hm : 2*(m:ℝ) ≤ (C:ℝ)^2/(R:ℝ)^2) :
    (H:ℝ)^(1/2000:ℝ) * Real.sqrt U *
      (max 1 (((C:ℝ)/z)^2 / ((ρ:ℝ)*U)))^(1/4:ℝ) ≤
      rate H R C m * Real.sqrt m := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hρ' : (R:ℝ)^2 ≤ ρ := by exact_mod_cast hρ
  have hmax : max 1 (((C:ℝ)/z)^2/((ρ:ℝ)*U)) ≤ ((C:ℝ)^2/(R:ℝ)^2)/U := by
    refine max_le ((one_le_div hu).mpr (hum.trans hm)) ?_
    rw [div_mul_eq_div_div]
    have hcz := div_le_self (Nat.cast_nonneg (α := ℝ) C) hz'
    gcongr
  rw [rate_sqrt, amount]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmax
    (by norm_num : 0 ≤ (1/4:ℝ))) (by positivity)).trans ?_
  exact price_bound hu (by positivity) hum

set_option maxHeartbeats 900000 in
theorem cost_off (hx : sharp x) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) N (1/(H:ℝ)^2)
      (2*rate H R C (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η))))
      (x.z-1598*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hE := (r6_fit_e h he).1
  have hX := r6_real_height hf hb hR hT hW
  have hY : R6Up H (2^k:ℕ) 1 := by rw [← hk];exact ⟨by positivity,by simp⟩
  have hτ := hl.tau (2^k*r3Height B F R (r5WSize (!s) R) (r5WSize s R))
    (by rw [Nat.cast_mul];exact (hY.times hX).raise (by norm_num))
  have hc₆ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 64) le_rfl
  have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
    (((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
  have h₂ := h₁.raise (b := x.z-1600*r6ι) (by norm_num;linarith only [x.zero,r6_ιpos])
  have h₃ := r6_energy hl hf hb h.r h.t hW
  have h₄ :
      R6Up H (2 * rate H R C (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) *
        Real.sqrt (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)))
        (r6ι + (fourth x + x.y*(1/4))) := by
    rw [mul_assoc, rate_sqrt]
    exact (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      ((amount_fit h hc).times ((r6_fit_M' h he hc).realPower (by norm_num)))
  have h₅ := hl.index.of_le (by positivity : (0:ℝ) ≤ k+1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h₆ := ((((hN.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).over hE).times
    ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₅.power 2)).times h₄)).times ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hR).times hT)).times h₃
  have h₇ := h₆.raise (b := x.z-1600*r6ι) (by norm_num; linarith only [exponent_cost hx,r6_ιpos])
  have h₈ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₉ := h₈.plus h₇ (by unfold r6ι;linarith [x.z0]) le_rfl
  exact (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)


set_option maxHeartbeats 900000 in
theorem cost_geo (hx : sharp x) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3*(N*r5WSize s R)) :
    R6Up H (r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2)
      (2*rate H R C (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η))))
      (x.z-1596*r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hE := (r6_fit_e h he).1
  have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hR)).times (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hT)
  have hτ := hl.tau (B * (2*R) * (2*r5WSize (!s) R))
    (by push_cast; exact hX.raise (by unfold r6ι;linarith [x.b2,x.r2,x.wt,x.w0]))
  have h₁ := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_fit_C h hc)).plus (r6_unit H) le_rfl
    (by linarith [x.w0,x.nr.1,r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3*N)/e))
    (by refine Nat.cast_div_le.trans ?_;push_cast;exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1,r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2*C+1)*((3*N)/e+1):ℕ):ℝ) (x.n+x.w+x.n-x.a+5*r6ι) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
  have h₁₀ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (cost_off hx hk hl h hf hb he hc)
  exact (h₉.plus h₁₀ (by norm_num;linarith only [x.diag,r6_ιpos]) le_rfl).raise (by linarith)

theorem cost_square (hx : sharp x) (hk : H = 2^k) (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N*r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)) (1/(H:ℝ)^2)
      (2*rate H R C (r6DispM N e C (r5WSize (!s) R) ((H:ℝ)^r6η)))))
      (x.z-1591*r6ι) := by
  unfold r5SquareBound
  rw [show x.z-1591*r6ι = r6ι+(4*r6ι+(x.z-1596*r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost hk hl h e).times
    (cost_geo hx hk hl h hf hb he (r5_centers_range hn hc).2.2)

set_option maxHeartbeats 700000 in
theorem cost_total (hx : sharp x) (hk : H = 2^k) (hl : R6Slow H k J)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hg : R6DispRanges H M N Q D R (r6BoxU H)) :
    R6Up H (r6DispCost H M N Q D R J k 2 (r6BoxU H) (budget H N R))
      (x.v-740*r6ι) := by
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE := (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times h.e').of_le (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card)
    (by exact_mod_cast r5_bad_aux_card H N)
  have hf := r6_fit_F h hg
  have hb := r6_fit_B h
  unfold r6DispCost
  dsimp only
  apply R6Up.raise (a := x.d+((r6ι+(x.a+r6ι))+(x.v-x.d-x.a-750*r6ι)))
  · exact r6_sum_up hD fun d hd => r6_sum_up hE fun e he =>
      r6_cost_phys hl h hf hd (cost_square hx hk hl h hf hb hg.nlarge he)
  · linarith only [r6_ιpos]

end HBFixedSieve.Price
