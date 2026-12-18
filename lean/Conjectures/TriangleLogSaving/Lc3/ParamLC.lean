import Conjectures.TriangleLogSaving.Lc3.BaseLC
import Conjectures.TriangleLogSaving.Lc3.BadAP

open Finset Filter
namespace LC3
namespace ParamAux

theorem term1 {m z Q A L : ℝ}
    (hm : 10000 ≤ m) (hz : 0 < z) (hq0 : 0 ≤ Q)
    (hq : Q ≤ 200 * (z / m^1000)) (ha : 1 ≤ A) (ha' : A ≤ m)
    (hl : 0 < L) (hl' : L ≤ m^2) :
    129 * Real.sqrt Q * Real.sqrt z * (A * L^4)^43 ≤ z / m^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  have ha0 : 0 < A := by linarith only [ha]
  have hab : (A * L^4)^43 ≤ (m * (m^2)^4)^43 := by gcongr
  have hqz : Real.sqrt Q * Real.sqrt z ≤ 15 * z / m^500 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hz.le]
    calc
      Q * z ≤ 200 * (z / m^1000) * z := by gcongr
      _ ≤ 225 * (z / m^1000) * z := by gcongr; norm_num
      _ = _ := by rw [div_pow]; ring
  calc
    _ = 129 * (Real.sqrt Q * Real.sqrt z) * (A * L^4)^43 := by rw [mul_assoc 129]
    _ ≤ 129 * (15*z/m^500) * (m * (m^2)^4)^43 := by gcongr
    _ = 1935 * z / m^113 := by field_simp; ring
    _ ≤ m^110 * z / m^113 := by
      have h : 1935 ≤ m^110 := (show 1935 ≤ m by linarith only [hm]).trans
        (le_self_pow₀ hm1 (by decide))
      gcongr
    _ = _ := by field_simp

theorem term2 {m z : ℝ}
    (hm : 10000 ≤ m) (hz : m^10000 ≤ z) :
    2 ≤ z^((23:ℝ)/1000) ∧ 2*z / z^((23:ℝ)/1000) ≤ z/m^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have h : m^4 ≤ z^((23:ℝ)/1000) := by
    calc
      _ ≤ m^230 := pow_le_pow_right₀ hm1 (by decide)
      _ = (m^10000)^((23:ℝ)/1000) := by
        rw [← Real.rpow_natCast_mul hm0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hz (by norm_num)
  refine ⟨(show 2 ≤ m by linarith only [hm]).trans
    ((le_self_pow₀ hm1 (by decide : (4:ℕ) ≠ 0)).trans h), ?_⟩
  calc
    _ ≤ m*z / m^4 := by gcongr; linarith only [hm]
    _ = _ := by field_simp

theorem term3 {m z K : ℝ} (hm : 10000 ≤ m) (hz : 0 < z)
    (hk : K ≤ 3*z / m^6000) : 300 * K * m^3000 ≤ z/m^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  calc
    _ ≤ 300 * (3*z / m^6000) * m^3000 := by gcongr
    _ = 900 * z / m^3000 := by field_simp; ring
    _ ≤ m^2997 * z / m^3000 := by
      have h : 900 ≤ m^2997 := (show 900 ≤ m by linarith only [hm]).trans
        (le_self_pow₀ hm1 (by decide))
      gcongr
    _ = _ := by field_simp

theorem term4 {m z t : ℝ} (hm : 10000 ≤ m) (hz : m^10000 ≤ z) (ht : m^4 ≤ t) :
    (2*z)*(4*m^3000/z + 600*(1/t)^398) ≤ z/m^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have ht1 : 1 ≤ t := (one_le_pow₀ hm1).trans ht
  have h1 : 4*m^3000 / z ≤ 4 / m^4 := by
    rw [div_le_div_iff₀ hz0 (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm1 (by decide)).trans hz) (by norm_num)
  have h2 : (1/t)^398 ≤ 1/m^4 := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) (ht.trans (le_self_pow₀ ht1 (by decide)))
  calc
    _ ≤ (2*z) * (4 / m^4 + 600 * (1/m^4)) := by gcongr
    _ = 1208 * z / m^4 := by ring
    _ ≤ m * z / m^4 := by gcongr; linarith only [hm]
    _ = _ := by field_simp

theorem term5 {m z t : ℝ} (hm : 10000 ≤ m) (hz : m^10000 ≤ z) (ht : z ≤ t^2) :
    z^43 * Real.sqrt z * 200 * (1/t)^398 ≤ z/m^3 := by
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  have hmz : m ≤ z := (le_self_pow₀ hm1 (by decide)).trans hz
  have hz1 : 1 ≤ z := hm1.trans hmz
  have hz0 : 0 < z := hm0.trans_le hmz
  have hs : Real.sqrt z ≤ z := (Real.sqrt_le_left hz0.le).mpr (le_self_pow₀ hz1 (by decide))
  have hu : 200 ≤ z := (show 200 ≤ m by linarith only [hm]).trans hmz
  have ht' : z^199 ≤ t^398 := by
    rw [show (398:ℕ) = 2*199 by decide, pow_mul]
    exact pow_le_pow_left₀ hz0.le ht _
  calc
    _ ≤ z^43 * z * z * (1 / z^199) := by
      rw [div_pow, one_pow]
      exact mul_le_mul (by gcongr)
        (one_div_le_one_div_of_le (by positivity : 0 < z^199) ht')
        (by rw [show (398:ℕ) = 199*2 by decide, pow_mul]; positivity) (by positivity)
    _ ≤ z / z^3 := by
      rw [← pow_succ, ← pow_succ, ← mul_div_assoc, mul_one,
        div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_succ']
      exact pow_le_pow_right₀ hz1 (by decide)
    _ ≤ _ := by gcongr

theorem budget {m z L t : ℝ} (hm : 10000 ≤ m) (hz : m^10000 ≤ z)
    (hl : 0 < L) (hl' : L ≤ m^2) (ht0 : 0 < t) (ht : z ≤ t * m^1001) :
    let d := m^2000 / z
    let e := 1 / (1000 * L)
    0 < d ∧ d ≤ e ∧ 400*z*d*L ≤ m^3000 ∧ m^4 ≤ t*d ∧ z ≤ (t*e)^2 := by
  intro d e
  have hm0 : 0 < m := by linarith only [hm]
  have hm1 : 1 ≤ m := by linarith only [hm]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have he' : 1000 * L ≤ m^3 := by
    calc
      _ ≤ m * m^2 := by gcongr; linarith only [hm]
      _ = _ := by ring
  refine ⟨by unfold d; positivity, ?_, ?_, ?_, ?_⟩
  · unfold d e
    rw [div_le_div_iff₀ hz0 (by positivity), one_mul]
    calc
      _ ≤ m^2000 * m^3 := by gcongr
      _ = m^2003 := by rw [← pow_add]
      _ ≤ _ := (pow_le_pow_right₀ hm1 (by decide)).trans hz
  · calc
      _ = m^2000 * (400 * L) := by unfold d; field_simp
      _ ≤ m^2000 * (1000 * L) := by gcongr; norm_num
      _ ≤ m^2000 * m^3 := by gcongr
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hm1 (by decide)
  · unfold d
    rw [← mul_div_assoc, le_div_iff₀ hz0]
    calc
      _ ≤ m^4 * (t * m^1001) := by gcongr
      _ = t * m^1005 := by ring
      _ ≤ _ := by gcongr; decide
  · have h : z / m^1004 ≤ t * e := by
      unfold e
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (t * m^1001) * m^3 := by gcongr
        _ = _ := by rw [mul_assoc, ← pow_add]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
    rw [div_pow, ← pow_mul, le_div_iff₀ (by positivity), sq]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hm1 (by decide)).trans hz) hz0.le

theorem ratio {M x : ℕ} (hM : 10000 ≤ M) (hx : M^10000 ≤ x) :
    let T := x / M^1000
    let Q := 200 * T
    1 ≤ T ∧ Q ≤ x ∧
    (Q:ℝ) ≤ 200 * ((x:ℝ) / (M:ℝ)^1000) ∧
    (x:ℝ) ≤ (T:ℝ) * (M:ℝ)^1001 := by
  intro T Q
  have hM1 : 1 ≤ M := (by decide : 1 ≤ (10000:ℕ)).trans hM
  have ht : 1 ≤ T := Nat.div_pos ((pow_le_pow_right₀ hM1 (by decide)).trans hx)
    (by positivity)
  refine ⟨ht, ?_, ?_, ?_⟩
  · have h : 200 ≤ M^1000 := (show 200 ≤ M by omega).trans (le_self_pow₀ hM1 (by decide))
    exact (Nat.mul_le_mul_right T h).trans (Nat.mul_div_le _ _)
  · unfold Q T
    have hc : ((x/M^1000:ℕ):ℝ) ≤ (x:ℝ) / ((M^1000:ℕ):ℝ) := Nat.cast_div_le
    push_cast at hc ⊢
    exact mul_le_mul_of_nonneg_left hc (by norm_num)
  · have h : x ≤ T * M^1001 := by
      calc
        _ ≤ M^1000 * (T+1) := (Nat.lt_mul_div_succ x (by positivity : 0 < M^1000)).le
        _ ≤ M^1000 * (T*M) := by
          apply Nat.mul_le_mul_left
          exact (show T + 1 ≤ T * 2 by omega).trans
            (Nat.mul_le_mul_left T (by omega))
        _ = _ := by rw [pow_succ M 1000, mul_left_comm]
    exact_mod_cast h

theorem k_bound {M x : ℕ} (hM : 10000 ≤ M) (hx : M^10000 ≤ x) :
    let r := Nat.log 2 (M^6000)
    ((x / 2^r + 1 : ℕ):ℝ) ≤ 3*(x:ℝ)/(M:ℝ)^6000 := by
  intro r
  have hM1 : 1 ≤ M := (by decide : 1 ≤ (10000:ℕ)).trans hM
  have hr : M^6000 ≤ 2^r * 2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) _).le
  have hh : (x / 2^r + 1) * M^6000 ≤ 3*x := by
    rw [Nat.add_mul, one_mul]
    calc
      _ ≤ x / 2^r * (2^r * 2) + x :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hr) ((pow_le_pow_right₀ hM1 (by decide)).trans hx)
      _ ≤ x * 2 + x := by
        rw [← mul_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul_right 2 (Nat.div_mul_le_self _ _)) (le_refl _)
      _ = _ := by omega
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hh

theorem block {M : ℕ} (hM : 10000 ≤ M) :
    let L := Real.log (N M)
    2 ≤ L → 1 ≤ Real.log L → 1000 ≤ L^((9:ℝ)/10) →
      Real.log L ≤ (1:ℝ)/100000 * L^((1:ℝ)/20) →
    L ≤ (M:ℝ)^2 ∧ B M ≤ M ∧ 1 ≤ B M ∧ 2 * Nat.log 2 (M^6000) ≤ B M := by
  intro L hl hl' hl9 hlo
  have hM0 : (10000:ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : 1 ≤ M := by omega
  have hM2 : 0 ≤ (M:ℝ) := by positivity
  have hL : L = 2 * Real.log 2 + (M:ℝ) * Real.log 2 := by
    unfold L N H
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  have hh : (M:ℝ) * Real.log 2 ≤ L := by linarith only [hL,Real.log_two_gt_d9]
  have h2 : L ≤ 2 * (M:ℝ) := by nlinarith only [hL, hM0, Real.log_two_lt_d9, hM2]
  obtain ⟨hb,hb',hlo'⟩ := BadAux.block_bounds hl hl9
  change 0 < B M at hb
  change (B M:ℝ) * Real.log 2 ≤ 1/1000 * L at hb'
  change L^((1:ℝ)/20) ≤ 2 * Real.sqrt (B M) at hlo'
  have hb0 : (1:ℝ) ≤ B M := by exact_mod_cast hb
  refine ⟨by nlinarith only [h2,hM0], ?_, hb, ?_⟩
  · have hbM : (B M : ℝ) ≤ M := by
      nlinarith only [hb0,hb',h2,hM2, Real.log_two_gt_d9]
    exact_mod_cast hbM
  · have hr := BadAux.log_bits hM1 hl hl' hh
    have hs : Real.sqrt (B M) ≤ (B M:ℝ) :=
      (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ hb0 (by decide))
    have hfinal : 2 * (Nat.log 2 (M^6000) : ℝ) ≤ (B M:ℝ) := by
      linarith only [hr,hlo,hlo',hs,hb0]
    exact_mod_cast hfinal

theorem join {a b c d e f : Prop} (h : a ∧ b ∧ c ∧ d) (h' : e) (h'' : f) :
    a ∧ b ∧ c ∧ e ∧ f := ⟨h.1,h.2.1,h.2.2.1,h',h''⟩

theorem pack {m z ε L a b c d e : ℝ} (hm : 10000 ≤ m) (hz : 0 < z)
    (he : 0 < ε) (he' : 5/ε ≤ m) (hl : 0 < L) (hl' : L ≤ m^2)
    (ha : a ≤ z/m^3) (hb : b ≤ z/m^3) (hc : c ≤ z/m^3)
    (hd : d ≤ z/m^3) (he5 : e ≤ z/m^3) : a+b+c+d+e ≤ ε*z/L := by
  have hm0 : 0 < m := by linarith
  have h5 : 5 ≤ m*ε := (div_le_iff₀ he).mp he'
  apply (add_le_add (add_le_add (add_le_add (add_le_add ha hb) hc) hd) he5).trans
  calc
    _ = 5 * z / m^3 := by ring
    _ ≤ (m*ε) * z / m^3 := by gcongr
    _ = ε * z / m^2 := by field_simp
    _ ≤ _ := by gcongr

theorem combined {m z A ε L t Q K : ℝ} (hm : 10000 ≤ m) (hz : m^10000 ≤ z)
    (ha : 1 ≤ A) (ha' : A ≤ m) (he : 0 < ε) (he' : 5/ε ≤ m)
    (hl : 0 < L) (hl' : L ≤ m^2) (ht0 : 0 < t) (ht : z ≤ t*m^1001)
    (hq0 : 0 ≤ Q) (hq : Q ≤ 200 * (z / m^1000))
    (hk : K ≤ 3*z/m^6000) :
    let d := m^2000 / z
    let e := 1 / (1000*L)
    0 < d ∧ d ≤ e ∧ 400*z*d*L ≤ m^3000 ∧ 2 ≤ z^((23:ℝ)/1000) ∧
    129*Real.sqrt Q*Real.sqrt z*(A*L^4)^43 + 2*z/(z^((23:ℝ)/1000)) +
      300*K*m^3000 + (2*z)*(4*m^3000/z + 600*(1/(t*d))^398) +
      z^43*Real.sqrt z*200*(1/(t*e))^398 ≤ ε*z/L := by
  have hm0 : 0 < m := by linarith only [hm]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hb := budget hm hz hl hl' ht0 ht
  have h2 := term2 hm hz
  have hs := pack hm hz0 he he' hl hl' (term1 hm hz0 hq0 hq ha ha' hl hl') h2.2
    (term3 hm hz0 hk) (term4 hm hz hb.2.2.2.1) (term5 hm hz hb.2.2.2.2)
  exact join hb h2.1 hs

theorem ev : ∀ᶠ M : ℕ in atTop, M^10000 ≤ N M ∧
    0 < Real.log (N M) ∧ Real.log (N M) ≤ (M:ℝ)^2 ∧
    B M ≤ M ∧ 1 ≤ B M ∧ 2 * Nat.log 2 (M^6000) ≤ B M := by
  have hn : Tendsto N atTop atTop := by
    exact tendsto_atTop_mono (f := fun M : ℕ => (2:ℕ)^M)
      (fun M => by unfold N H; omega) (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have hu : Tendsto (fun M : ℕ => (N M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hL := Real.tendsto_log_atTop.comp hu
  have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/20)).bound
    (show 0 < (1:ℝ) / 100000 by norm_num)
  have hz := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 10000
    (by norm_num : (1:ℝ) < 2)).bound (show (0:ℝ) < 4 by norm_num)
  filter_upwards [eventually_ge_atTop 10000, hz, hL.eventually (eventually_ge_atTop 2),
    (Real.tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/10)).comp hL).eventually
      (eventually_ge_atTop 1000), hL.eventually hlo] with M hM hx hL2 hL1 hL9 hs
  let L := Real.log (N M:ℝ)
  change 2 ≤ L at hL2
  change 1 ≤ Real.log L at hL1
  change 1000 ≤ L^((9:ℝ)/10) at hL9
  change ‖Real.log L‖ ≤ 1 / 100000 * ‖L^((1:ℝ)/20)‖ at hs
  have hlp : 0 < L := by linarith only [hL2]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hL1] : 0 ≤ Real.log L),
    abs_of_nonneg (by positivity : 0 ≤ L^((1:ℝ)/20))] at hs
  refine ⟨?_, hlp, block hM hL2 hL1 hL9 hs⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)^10000),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^M)] at hx
  unfold N H
  exact_mod_cast hx

end ParamAux

open ParamAux in
theorem param (A ε : ℝ) (hA : 1 ≤ A) (he : 0 < ε) :
    ∀ᶠ M : ℕ in Filter.atTop,
      let x := N M
      let z := (x:ℝ)
      let r := Nat.log 2 (M^6000)
      let D := M^3000
      let T := x / M^1000
      let Q := 200*T
      let d := (M:ℝ)^2000/z
      let e := 1/(1000*Real.log z)
      100 ≤ M ∧ 100 ≤ x ∧ B M ≤ M ∧ 1 ≤ B M ∧ 2*r ≤ B M ∧
      1 ≤ D ∧ 1 ≤ T ∧ Q ≤ x ∧ 0 < d ∧ d ≤ e ∧
      400*z*d*Real.log z ≤ D ∧ 2 ≤ z^((23:ℝ)/1000) ∧
      (129*Real.sqrt Q*Real.sqrt z*(A*Real.log z^4)^43 +
        2*z/(z^((23:ℝ)/1000)) + 300*((x/2^r+1:ℕ):ℝ)*D +
        (2*z)*(4*D/z + 600*(1/(T*d))^398) + z^43*Real.sqrt z*200*(1/(T*e))^398)
        ≤ ε*z/Real.log z := by
  have hu : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ev, eventually_ge_atTop 10000, hu.eventually (eventually_ge_atTop A),
    hu.eventually (eventually_ge_atTop (5/ε))] with M h hM ha he'
  dsimp only
  let x := N M
  let z := (x:ℝ)
  let T := x / M^1000
  let Q := 200 * T
  obtain ⟨hx,hl,hl',hb,hb1,hbr⟩ := h
  obtain ⟨ht,hq,hq',ht'⟩ := ratio hM hx
  have hm1 : 1 ≤ M := by omega
  have hm : (10000:ℝ) ≤ M := by exact_mod_cast hM
  have hz : (M:ℝ)^10000 ≤ z := by unfold z x; exact_mod_cast hx
  have h100 : 100 ≤ x := (show 100 ≤ M by omega).trans
    ((le_self_pow₀ hm1 (by decide)).trans hx)
  have htc : 0 < (T:ℝ) := by exact_mod_cast ht
  have hqc : 0 ≤ (Q:ℝ) := by positivity
  have hk := k_bound hM hx
  have hsum := combined hm hz hA ha he he' hl hl' htc ht' hqc hq' hk
  refine ⟨by omega,h100,hb,hb1,hbr,one_le_pow₀ hm1,ht,hq,?_⟩
  rw [Nat.cast_pow M 3000]
  exact hsum

end LC3
