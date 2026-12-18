import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval0
import Conjectures.TriangleLogSaving.Y032.PrimeGap186.StepInterval1

import Mathlib
import Conjectures.TriangleLogSaving.Y052

section
namespace WaveY.Beta
noncomputable section
open Finset

def w (u : ℝ) : ℂ := 1/2 + Complex.I*(u:ℂ)
def H (t : ℝ) : ℝ := t*(1-t)
def K (u v t : ℝ) : ℂ := (t:ℂ)^(w u-1) * (1-(t:ℂ))^(w v-1)

def f (N : ℕ) (u v : ℝ) : ℂ :=
  (Real.exp (-(u+v)/(N:ℝ)^4) : ℂ) * quotient u v *
    Complex.exp (Complex.I * ((u + v : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))

def Upper : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (N : ℕ) (T L c : ℝ),
    0 < N → 1 ≤ T → 0 < L → 2*T ≤ c → c ≤ 4*T →
    ((A.card:ℝ) ≤ 10*T*L) → ((B.card:ℝ) ≤ 10*T*L) →
    (∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ i ∈ A, 0 < u i ∧ u i ≤ 4*T) → (∀ i ∈ B, 0 < u i ∧ u i ≤ 4*T) →
    ((∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) →
    ‖∑ i ∈ A, ∑ j ∈ B, if c ≤ u i + u j then f N (u i) (u j) else 0‖ ≤ 10^50*L^2

def Slant : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (N : ℕ) (T L : ℝ),
    0 < N → 1 ≤ T → 0 < L →
    ((A.card:ℝ) ≤ 10*T*L) → ((B.card:ℝ) ≤ 10*T*L) →
    (∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ i ∈ A, T/2 ≤ u i ∧ u i ≤ 4*T) → (∀ i ∈ B, T/2 ≤ u i ∧ u i ≤ 4*T) →
    ‖∑ i ∈ A, ∑ j ∈ B, if 3*u i < u j then f N (u i) (u j) else 0‖ ≤ 10^50*L^2

def Target2 : Prop :=
RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (T : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      Real.rpow (N : ℝ) (1 / 3 : ℝ) ≤ T → T ≤ Real.rpow (N : ℝ) (2 / 3 : ℝ) →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 4 * T ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      |2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n =>
            T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T ∧
            Real.sqrt T < min (γ p.1) (γ p.2) ∧
            min (γ p.1) (γ p.2) < (γ p.1 + γ p.2) / 4),
        let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
        let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
        (Real.exp (-(γ p.1 + γ p.2) / U) : ℂ) * G ρ ρ' *
          Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re|
        ≤ C * (Real.log (N : ℝ)) ^ 2

end
end WaveY.Beta
end

section
namespace WaveY.Beta
noncomputable section

def w' (u v : ℝ) : ℂ := -(w u + w v)
def d (u v t : ℝ) : ℂ := w u + (t:ℂ) * w' u v
def G (u v t : ℝ) : ℂ := ((H t:ℝ):ℂ) * K u v t
def R (T : ℝ) : ℂ := (10*Real.sqrt T:ℝ)
def D (u v T t : ℝ) : ℂ := d u v t + R T

def smooth (u v : ℝ) : ℂ := ∫ t in (1/32:ℝ)..(1/4:ℝ), K u v t
def correction (u v T : ℝ) : ℂ := G u v (1/4) / D u v T (1/4)

def edge_bound : Prop :=
  ∀ T u v : ℝ, 1 ≤ T → (T/2 ≤ u ∧ u ≤ 4*T) → (T/2 ≤ v ∧ v ≤ 4*T) →
    ‖(if 3*u < v then (∫ t in (0:ℝ)..1, K u v t) else 0) -
      (smooth u v - correction u v T)‖ ≤
      10^15 * (Real.sqrt T / (Real.sqrt T + |3*u-v|)^2 + 1/T)

def Mask : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (T L : ℝ),
    1 ≤ T → 0 < L →
    ((A.card:ℝ) ≤ 10*T*L) → ((B.card:ℝ) ≤ 10*T*L) →
    (∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ i ∈ A, T/2 ≤ u i ∧ u i ≤ 4*T) → (∀ i ∈ B, T/2 ≤ u i ∧ u i ≤ 4*T) →
    Fits A B (fun i j => if 3*u i < u j then (∫ t in (0:ℝ)..1, K (u i) (u j) t) else 0)
      (10^35*T*L^2)

end
end WaveY.Beta
end

section
open MeasureTheory Set

namespace WaveY.Beta
noncomputable section

private theorem w_re (u : ℝ) : (w u).re = 1/2 := by
  norm_num [w,Complex.mul_re]

theorem integral (u v : ℝ) :
    (∫ t in (0:ℝ)..1, K u v t) = (1+Complex.I*((u+v:ℝ):ℂ))*quotient u v := by
  have hu : 0 < (w u).re := by rw [w_re]; norm_num
  have hv : 0 < (w v).re := by rw [w_re]; norm_num
  let s := w u + w v
  have hs : 0 < s.re := by change 0 < (w u).re + (w v).re; linarith
  have hn : s ≠ 0 := by
    intro hn
    rw [hn,Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  have hS : s = 1 + Complex.I*((u+v:ℝ):ℂ) := by
    dsimp [s,w]
    push_cast
    ring
  change Complex.betaIntegral (w u) (w v) =
    (1+Complex.I*((u+v:ℝ):ℂ))*(Complex.Gamma (w u)*Complex.Gamma (w v)/Complex.Gamma (s+1))
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv,Complex.Gamma_add_one _ hn,← hS]
  change Complex.Gamma (w u) * Complex.Gamma (w v)/Complex.Gamma s = _
  field_simp

theorem integrable (u v : ℝ) : IntervalIntegrable (K u v) volume 0 1 :=
  Complex.betaIntegral_convergent (by rw [w_re]; norm_num) (by rw [w_re]; norm_num)

private theorem oneFactor (u : ℝ) {t : ℝ} (ht : 0 < t) :
    (t:ℂ)^(w u-1) = (((Real.sqrt t)⁻¹:ℝ):ℂ)*osc (-u) t := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : w u-1 = ((-(1/2:ℝ):ℝ):ℂ)+Complex.I*(u:ℂ) := by
    unfold w
    push_cast
    ring
  have hphase : (t:ℂ)^(Complex.I*(u:ℂ)) = osc (-u) t := by
    rw [Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_log ht.le]
    unfold osc
    push_cast
    ring_nf
  have hr : (t:ℂ)^((-(1/2:ℝ):ℝ):ℂ) = (((Real.sqrt t)⁻¹:ℝ):ℂ) := by
    rw [← Complex.ofReal_cpow ht.le,Real.rpow_neg ht.le,Real.sqrt_eq_rpow]
  rw [he,Complex.cpow_add _ _ hn,hr,hphase]

theorem K_eq (u v : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    K u v t = ((1/Real.sqrt (H t):ℝ):ℂ) * osc (-u) t * osc (-v) (1-t) := by
  have hsub : 0 < 1-t := by linarith
  have htC : 1-(t:ℂ) = ((1-t:ℝ):ℂ) := by push_cast; rfl
  unfold K
  rw [htC,oneFactor u ht,oneFactor v hsub]
  unfold H
  rw [Real.sqrt_mul ht.le,one_div,mul_inv,Complex.ofReal_mul]
  ring

private theorem norm_osc (u t : ℝ) : ‖osc u t‖ = 1 := by
  unfold osc
  simp [Complex.norm_exp,Complex.mul_re]

theorem K_norm (u v : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖K u v t‖ = 1/Real.sqrt (H t) := by
  have hp : 0 < H t := by unfold H; exact mul_pos ht (by linarith)
  simp only [K_eq u v ht ht',norm_mul,norm_osc,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/Real.sqrt (H t))]

private theorem integral_zero :
    (∫ t in (0:ℝ)..1, K 0 0 t) = (Real.pi:ℂ) := by
  change Complex.betaIntegral (w 0) (w 0) = (Real.pi:ℂ)
  have hw : w 0 = (1/2:ℂ) := by simp [w]
  rw [hw,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
    show (1/2:ℂ)+(1/2:ℂ) = 1 by norm_num,Complex.Gamma_one,div_one,
    Complex.Gamma_one_half_eq]
  have h : ((Real.sqrt Real.pi:ℝ):ℂ) = (Real.pi:ℂ) ^ (1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [← h,← Complex.ofReal_mul,← sq,Real.sq_sqrt Real.pi_pos.le]

theorem total_bound (u v : ℝ) : (∫ t in (0:ℝ)..1, ‖K u v t‖) ≤ 10 := by
  have h : (∫ t in (0:ℝ)..1, ‖K u v t‖) = ∫ t in (0:ℝ)..1, (K 0 0 t).re := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change ‖K u v t‖ = (K 0 0 t).re
    rw [K_norm u v ht.1 ht.2,K_eq 0 0 ht.1 ht.2]
    simp [osc]
  have hr : ((∫ t in Ioc (0:ℝ) 1, K 0 0 t):ℂ).re =
      ∫ t in Ioc (0:ℝ) 1, (K 0 0 t).re := (integral_re ((integrable 0 0).1)).symm
  rw [h,intervalIntegral.integral_of_le zero_le_one,← hr,
    ← intervalIntegral.integral_of_le zero_le_one,integral_zero,Complex.ofReal_re]
  linarith [Real.pi_lt_four]

end
end WaveY.Beta
end

section
open MeasureTheory Set

namespace WaveY.Beta
noncomputable section

private theorem w_re_pos (u : ℝ) : 0 < (w u).re := by
  norm_num [w,Complex.mul_re]

private theorem w_ne_zero (u : ℝ) : w u ≠ 0 := fun hz => by
  simpa [hz] using w_re_pos u

private theorem cpow_step {z : ℂ} (hz : z ≠ 0) (q : ℂ) :
    z^q = z * z^(q-1) := by
  conv_lhs => rw [← sub_add_cancel q 1,Complex.cpow_add _ _ hz,Complex.cpow_one,mul_comm]

private theorem G_powers (u v t : ℝ) :
    G u v t = (t:ℂ)^(w u)*((1-t:ℝ):ℂ)^(w v) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [G,H,Complex.zero_cpow (w_ne_zero u)]
  rcases eq_or_ne t 1 with rfl | ht'
  · simp [G,H,Complex.zero_cpow (w_ne_zero v)]
  have hu : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hv : ((1-t:ℝ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr ht'.symm
  rw [cpow_step hu,cpow_step hv]
  unfold G H K
  push_cast
  ring

theorem G_cont (u v : ℝ) : ContinuousOn (G u v) (Icc 0 1) := by
  rw [funext (G_powers u v)]
  have hu := Complex.continuous_ofReal_cpow_const (w_re_pos u)
  have hv := Complex.continuous_ofReal_cpow_const (w_re_pos v)
  exact (hu.mul (hv.comp (continuous_const.sub continuous_id))).continuousOn

theorem G_deriv (u v : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (G u v) (K u v t * d u v t) t := by
  have ht1 : (1-t:ℝ) ≠ 0 := (sub_pos.mpr ht').ne'
  have hd : HasDerivAt (fun x : ℝ => 1-x) (-1) t := by
    exact (hasDerivAt_id' t).const_sub (1:ℝ)
  have ha := hasDerivAt_ofReal_cpow_const ht.ne' (w_ne_zero u)
  have hb := (hasDerivAt_ofReal_cpow_const ht1 (w_ne_zero v)).scomp t hd
  rw [funext (G_powers u v)]
  convert ha.mul hb using 1
  · ext x
    rfl
  · have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have htc' : ((1-t:ℝ):ℂ) ≠ 0 := by exact_mod_cast ht1
    simp only [Function.comp_apply,neg_smul,one_smul]
    rw [cpow_step htc (w u),cpow_step htc' (w v)]
    unfold K d w'
    push_cast
    ring

theorem G_norm_le_one (u v : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖G u v t‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp [G,H]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simp [G,H]
  have hH : 0 < H t := by unfold H; exact mul_pos h0 (by linarith)
  have hH1 : H t ≤ 1 := by
    unfold H
    calc t*(1-t) ≤ 1*(1-t) := mul_le_mul_of_nonneg_right ht.2 (by linarith)
         _ ≤ 1 := by linarith
  have he : H t * (1/Real.sqrt (H t)) = Real.sqrt (H t) := by
    field_simp [Real.sqrt_pos.mpr hH |>.ne']
    exact (Real.sq_sqrt hH.le).symm
  rw [G,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hH,K_norm u v h0 h1,he]
  simpa using Real.sqrt_le_sqrt hH1

theorem left_tail {u v T : ℝ} (ht : 1 ≤ T) (hu : T/2 ≤ u ∧ u ≤ 4*T)
    (hv : T/2 ≤ v ∧ v ≤ 4*T) :
    ‖∫ x in (0:ℝ)..(1/32:ℝ), K u v x‖ ≤ 10^5/T := by
  let c : ℝ := 1/32
  let E (x : ℝ) := G u v x * w' u v / (d u v x)^2
  let J (x : ℝ) := G u v x / d u v x
  have h0 : 0 ≤ c := by dsimp [c]; positivity
  have h1 : c ≤ 1 := by norm_num [c]
  have hT : 0 < T := by linarith
  have hsub : Icc 0 c ⊆ Icc 0 1 := fun _ hx => ⟨hx.1,hx.2.trans h1⟩
  have hdm (x : ℝ) (hx : x ∈ Icc 0 c) : T/4 ≤ ‖d u v x‖ := by
    have hi : (d u v x).im = u-(u+v)*x := by simp [d,w',w,Complex.mul_im]; ring
    have hsum : u+v ≤ 8*T := by linarith [hu.2,hv.2]
    have hprod := mul_le_mul hsum hx.2 hx.1 (by positivity : 0 ≤ 8*T)
    exact (show T/4 ≤ (d u v x).im by rw [hi]; dsimp [c] at hprod; linarith [hu.1]).trans
      (Complex.im_le_norm _)
  have hdn (x : ℝ) (hx : x ∈ Icc 0 c) : d u v x ≠ 0 := by
    intro hz
    have h := hdm x hx
    rw [hz,norm_zero] at h
    linarith
  have hdcont : Continuous (d u v) := by unfold d; fun_prop
  have hJ : ContinuousOn J (Icc 0 c) :=
    ((G_cont u v).mono hsub).div hdcont.continuousOn hdn
  have hE : ContinuousOn E (Icc 0 c) :=
    (((G_cont u v).mono hsub).mul continuousOn_const).div
      (hdcont.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hdn x hx))
  have hiE : IntervalIntegrable E volume 0 c := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le h0]
  have hiK : IntervalIntegrable (K u v) volume 0 c := by
    apply (integrable u v).mono_set
    simpa only [uIcc_of_le h0,uIcc_of_le zero_le_one] using hsub
  have hderiv (x : ℝ) (hx : x ∈ Ioo 0 c) :
      HasDerivAt J (K u v x-E x) x := by
    have hx' : x ∈ Icc 0 c := ⟨hx.1.le,hx.2.le⟩
    have hd : HasDerivAt (d u v) (w' u v) x := by
      unfold d
      simpa using (((hasDerivAt_id x).ofReal_comp).mul_const (w' u v)).const_add (w u)
    convert (G_deriv u v hx.1 (hx.2.trans_le h1)).div hd (hdn x hx') using 1
    unfold E
    field_simp [hdn x hx']
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hJ hderiv (hiK.sub hiE)
  rw [intervalIntegral.integral_sub hiK hiE] at hFTC
  have hJ0 : J 0 = 0 := by simp [J,G,H]
  rw [hJ0,sub_zero,sub_eq_iff_eq_add] at hFTC
  have hJc : ‖J c‖ ≤ 4/T := by
    have hc : c ∈ Icc 0 c := ⟨h0,le_rfl⟩
    rw [show 4/T = 1/(T/4) by ring]
    exact (show ‖J c‖ = ‖G u v c‖/‖d u v c‖ from norm_div ..).le.trans
      (div_le_div₀ (by positivity) (G_norm_le_one u v (hsub hc)) (by positivity) (hdm c hc))
  have hw' : ‖w' u v‖ ≤ 9*T := by
    have he : w' u v = -(1+Complex.I*((u+v:ℝ):ℂ)) := by
      unfold w' w
      push_cast
      ring
    rw [he,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hu.1,hv.1] : 0 ≤ u+v)]
    linarith [hu.2,hv.2]
  have hEb : ‖∫ x in (0:ℝ)..c, E x‖ ≤ (150/T)*c := by
    have hlim (x : ℝ) (hx : x ∈ Icc 0 c) : ‖E x‖ ≤ 150/T := by
      have hlow := hdm x hx
      have hden : (T/4)^2 ≤ ‖d u v x‖^2 := by gcongr
      have hnum : ‖G u v x‖*‖w' u v‖ ≤ 9*T :=
        (mul_le_mul (G_norm_le_one u v (hsub hx)) hw' (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have he : (9*T)/((T/4)^2) ≤ 150/T := by
        have hnt := hT.ne'
        field_simp
        nlinarith
      exact (show ‖E x‖ = ‖G u v x‖*‖w' u v‖/‖d u v x‖^2 by
        simp [E,norm_pow]).le.trans
        ((div_le_div₀ (by positivity) hnum (by positivity) hden).trans he)
    have hh : ‖∫ x in (0:ℝ)..c, E x‖ ≤ (150/T)*|c-0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x hx => hlim x ⟨(uIoc_of_le h0 ▸ hx).1.le,(uIoc_of_le h0 ▸ hx).2⟩)
    simpa only [sub_zero,abs_of_nonneg h0] using hh
  rw [hFTC]
  calc ‖J c + ∫ x in (0:ℝ)..c, E x‖ ≤ ‖J c‖ + ‖∫ x in (0:ℝ)..c, E x‖ := norm_add_le _ _
       _ ≤ 4/T + (150/T)*c := add_le_add hJc hEb
       _ ≤ 10^5/T := by
          dsimp [c]
          field_simp
          norm_num

theorem right_tail {u v T : ℝ} (ht : 1 ≤ T) (hu : T/2 ≤ u ∧ u ≤ 4*T)
    (hv : T/2 ≤ v ∧ v ≤ 4*T) :
    ‖∫ x in (31/32:ℝ)..1, K u v x‖ ≤ 10^5/T := by
  have he (x : ℝ) : K v u x = K u v (1-x) := by
    unfold K
    push_cast
    rw [sub_sub_cancel]
    exact mul_comm _ _
  have hi : (∫ x in (0:ℝ)..(1/32:ℝ), K v u x) =
      ∫ x in (31/32:ℝ)..1, K u v x := by
    simp_rw [he]
    rw [intervalIntegral.integral_comp_sub_left (K u v)]
    norm_num
  rw [← hi]
  exact left_tail ht hv hu

end
end WaveY.Beta
end

section
namespace WaveY.Beta
noncomputable section
open Set

def J (t : ℝ) : ℂ := ((1-2*t:ℝ):ℂ)
def Q (u v T t : ℝ) : ℂ := (R T)^2 + ((H t):ℂ) * w' u v

def P (u v T t : ℝ) : ℂ :=
  G u v t / D u v T t + R T * G u v t / D u v T t ^ 2 +
    G u v t * Q u v T t / D u v T t ^ 3

def E (u v T t : ℝ) : ℂ :=
  (G u v t*w' u v*(J t-3*R T) - K u v t*R T^3) / D u v T t ^ 3 -
    3*(G u v t*Q u v T t)*w' u v / D u v T t ^ 4

private theorem alg (k d w r t j : ℂ) (h : d ≠ 0) :
    (k*(d-r)*d-(t*k)*w)/d^2 +
      (r*(k*(d-r))*d^2-r*(t*k)*(2*d^(2-1)*w))/(d^2)^2 +
      ((k*(d-r)*(r^2+t*w) + (t*k)*(j*w))*d^3-(t*k)*(r^2+t*w)*(3*d^(3-1)*w))/(d^3)^2 =
    k + (((t*k)*w*(j-3*r) - k*r^3) / d^3 - 3*((t*k)*(r^2+t*w))*w/d^4) := by
  norm_num
  field_simp
  ring

theorem P_deriv {u v T t : ℝ} (ht : 0 < t) (ht' : t < 1) (hd : D u v T t ≠ 0) :
    HasDerivAt (P u v T) (K u v t + E u v T t) t := by
  have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hh : HasDerivAt H (1-2*t) t := by
    have h := hasDerivAt_id' t
    exact (h.mul (h.const_sub (1:ℝ))).congr_deriv (by ring)
  have e : HasDerivAt (D u v T) (w' u v) t := by
    unfold D d
    simpa only [one_mul] using
      (((hc.mul_const (w' u v)).const_add (w u)).add_const (R T))
  have q : HasDerivAt (Q u v T) (J t*w' u v) t := by
    exact (hh.ofReal_comp.mul_const (w' u v)).const_add ((R T)^2)
  have g := G_deriv u v ht ht'
  rw [show d u v t = D u v T t-R T by rw [D, add_sub_cancel_right]] at g
  have hp := ((g.div e hd).add ((g.const_mul (R T)).div (e.pow 2) (pow_ne_zero 2 hd))).add
    ((g.mul q).div (e.pow 3) (pow_ne_zero 3 hd))
  have ha := alg (K u v t) (D u v T t) (w' u v) (R T) (H t) (J t) hd
  simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Q, G] at hp
  rw [ha] at hp
  exact hp

theorem R_norm (T : ℝ) : ‖R T‖ = 10 * Real.sqrt T := by
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))

theorem w_norm {u v T : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T) :
    ‖w' u v‖ ≤ 9*T := by
  have hp : 0 ≤ u+v := by linarith [hu.1,hv.1]
  rw [w',norm_neg,show w u+w v = 1+Complex.I*((u+v:ℝ):ℂ) by unfold w; push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_one, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hp]
  linarith [hu.2,hv.2]

theorem D_size {T t : ℝ} (hT : 1 ≤ T) (u v : ℝ) (ht : t ≤ 1) :
    Real.sqrt T ≤ ‖D u v T t‖ ∧ Real.sqrt T + |(u+v)*t-u| ≤ 2*‖D u v T t‖ := by
  have him : |(u+v)*t-u| ≤ ‖D u v T t‖ := by
    have h : (D u v T t).im = -((u+v)*t-u) := by
      simp [D,d,R,w,w',Complex.mul_im]
      ring
    simpa only [h,abs_neg] using Complex.abs_im_le_norm (D u v T t)
  have hre := Complex.re_le_norm (D u v T t)
  have re : (D u v T t).re = 1/2-t+10*Real.sqrt T := by
    norm_num [D,d,R,w,w',Complex.mul_re]
    ring
  rw [re] at hre
  constructor <;> linarith [Real.one_le_sqrt.mpr hT]

theorem D_ne {T t : ℝ} (hT : 1 ≤ T) (u v : ℝ) (ht : t ≤ 1) : D u v T t ≠ 0 :=
  norm_pos_iff.mp ((Real.sqrt_pos.2 (by linarith)).trans_le (D_size hT u v ht).1)

theorem J_norm {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖J t‖ ≤ 1 := by
  rw [J, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem K_bound (u v : ℝ) {t : ℝ} (ht : t ∈ Icc (1/32:ℝ) (31/32:ℝ)) :
    ‖K u v t‖ ≤ 32 := by
  rw [K_norm u v (by linarith [ht.1]) (by linarith [ht.2])]
  have hh : 1/32 * (1/32) ≤ H t :=
    mul_le_mul ht.1 (by linarith [ht.2]) (by norm_num) (by linarith [ht.1])
  have hl : 1/32 ≤ Real.sqrt (H t) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    simpa [sq] using hh
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem Q_bound {T u v t : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖G u v t * Q u v T t‖ ≤ 109*T := by
  have h0 : 0 < T := by linarith
  have hp : 0 ≤ H t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hh : H t ≤ 1 := by unfold H; nlinarith [ht.1,ht.2]
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (G_norm_le_one u v ht)).trans ?_
  unfold Q
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, R_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp,
    mul_pow, Real.sq_sqrt h0.le]
  linarith only [mul_le_mul hh (w_norm hT hu hv) (norm_nonneg _) zero_le_one]
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Set
noncomputable section

private theorem cubic {r q d : ℝ} (hr : 0 < r) (hq : 0 < q) (hd : r ≤ d)
    (he : q ≤ 2*d) :
    33000*r^3/d^3 + 3000*r^4/d^4 ≤ 10^6*r^3/q^3 := by
  have hd0 := hr.trans_le hd
  calc
    _ ≤ 33000*r^3/d^3 + 3000*r^3/d^3 := by
      apply add_le_add le_rfl
      rw [show 3000*r^4/d^4 = (3000*r^3/d^3)*(r/d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd0).mpr hd)
    _ = 36000*r^3/d^3 := by ring
    _ = 288000*r^3/(2*d)^3 := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem quadratic {r q d : ℝ} (hr : 0 < r) (hq : 0 < q) (hd : r ≤ d)
    (he : q ≤ 2*d) :
    10*r/d^2 + 109*r^2/d^3 ≤ 10^5*r/q^2 := by
  have hd0 := hr.trans_le hd
  calc
    _ ≤ 10*r/d^2 + 109*r/d^2 := by
      apply add_le_add le_rfl
      rw [show 109*r^2/d^3 = (109*r/d^2)*(r/d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd0).mpr hd)
    _ = 119*r/d^2 := by ring
    _ = 476*r/(2*d)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem E_le {T u v t : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T)
    (ht : t ∈ Icc (1/32:ℝ) (31/32:ℝ)) :
    ‖E u v T t‖ ≤ 10^6*Real.sqrt T^3/(Real.sqrt T + |(u+v)*t-u|)^3 := by
  have h0 : 0 < T := by linarith
  have hr := Real.sqrt_pos.mpr h0
  have hr2 := Real.sq_sqrt h0.le
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ha : ‖G u v t*w' u v*(J t-3*R T) - K u v t*R T^3‖ ≤ 33000 * Real.sqrt T^3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, R_norm]
    have hb : ‖J t-3*R T‖ ≤ 31 * Real.sqrt T := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, R_norm, show ‖(3:ℂ)‖ = 3 by norm_num]
      linarith [Real.one_le_sqrt.mpr hT, J_norm ht']
    have hw : ‖w' u v‖ ≤ 9*Real.sqrt T^2 := by rw [hr2]; exact w_norm hT hu hv
    calc
      _ ≤ 1*(9*Real.sqrt T^2)*(31*Real.sqrt T)+32*(10*Real.sqrt T)^3 :=
        (add_le_add (mul_le_mul (mul_le_mul (G_norm_le_one u v ht') hw (norm_nonneg _) (by norm_num))
          hb (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (K_bound u v ht) (by positivity)))
      _ ≤ _ := by nlinarith only [pow_nonneg hr.le 3]
  have hb : ‖3*(G u v t*Q u v T t)*w' u v‖ ≤ 3000*Real.sqrt T^4 := by
    rw [norm_mul,norm_mul,show ‖(3:ℂ)‖ = 3 by norm_num]
    calc
      _ ≤ 3*(109*T)*(9*T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Q_bound hT hu hv ht') (by norm_num)) (w_norm hT hu hv)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show Real.sqrt T^4 = (Real.sqrt T^2)^2 by ring, hr2]
        nlinarith only [sq_nonneg T]
  obtain ⟨hd,he⟩ := D_size hT u v ht'.2
  unfold E
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, norm_pow]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right hb (by positivity))) (cubic hr (by positivity) hd he)

theorem P_le {T u v t : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ‖P u v T t - G u v t / D u v T t‖ ≤
      10^5 * (Real.sqrt T / (Real.sqrt T + |(u+v)*t-u|)^2) := by
  have h0 : 0 < T := by linarith
  have hr := Real.sqrt_pos.mpr h0
  obtain ⟨hd,he⟩ := D_size hT u v ht.2
  rw [P, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, R_norm, norm_pow, norm_pow, ← mul_div_assoc]
  have ha : 10*Real.sqrt T*‖G u v t‖ ≤ 10*Real.sqrt T :=
    mul_le_of_le_one_right (by positivity) (G_norm_le_one u v ht)
  have hb : ‖G u v t*Q u v T t‖ ≤ 109*Real.sqrt T^2 := by
    rw [Real.sq_sqrt h0.le]
    exact Q_bound hT hu hv ht
  exact le_trans (add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right hb (by positivity))) (quadratic hr (by positivity) hd he)

end
end WaveY.Beta
end

section
namespace WaveY.Beta
noncomputable section
open Set MeasureTheory

theorem bound_integrable {T : ℝ} (hT : 0 < T) (u v a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => 10^6 * Real.sqrt T^3/(Real.sqrt T + |(u+v)*t-u|)^3)
      volume a b := by
  have hd : Continuous (fun t : ℝ => (Real.sqrt T + |(u+v)*t-u|)^3) := by fun_prop
  have hr := Real.sqrt_pos.mpr hT
  exact (continuous_const.div hd (fun t => pow_ne_zero 3
    (add_pos_of_pos_of_nonneg hr (abs_nonneg ((u+v)*t-u))).ne')).intervalIntegrable _ _

theorem side {T u v a b : ℝ} (hT : 1 ≤ T) (hu : T/2 ≤ u ∧ u ≤ 4*T)
    (hv : T/2 ≤ v ∧ v ≤ 4*T) (hab : a ≤ b)
    (h : (3*u < v ∧ a=1/4) ∨ (v ≤ 3*u ∧ b=1/4)) :
    (∫ t in a..b, 10^6 * Real.sqrt T^3/(Real.sqrt T + |(u+v)*t-u|)^3) ≤
      10^11 * (Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by
  have ht : 0 < T := by linarith
  have hs : T ≤ u+v := by linarith [hu.1,hv.1]
  have hq : (u ≤ (u+v)*a ∧ |3*u-v|/4 = (u+v)*a-u) ∨
      ((u+v)*b ≤ u ∧ |3*u-v|/4 = u-(u+v)*b) := by
    rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · rw [abs_of_neg (sub_neg.mpr h)]
      left; constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      right; constructor <;> linarith
  have h₁ := Real.sqrt_pos.mpr ht
  have h₂ := Real.sqrt_le_sqrt hs
  have h₃ := h₁.trans_le h₂
  have h₄ : Real.sqrt (u+v) ≤ 3*Real.sqrt T := by
    nlinarith [Real.sq_sqrt ht.le, Real.sq_sqrt (ht.le.trans hs),hu.2,hv.2]
  have first := bound_integrable ht u v a b
  have second := bound_integrable (ht.trans_le hs) u v a b
  refine (intervalIntegral.integral_mono_on hab first second ?_).trans
    ((Taper.side (hT.trans hs) hab hq).trans ?_)
  · intro t _
    have aux : Real.sqrt T/(Real.sqrt T + |(u+v)*t-u|) ≤
        Real.sqrt (u+v)/(Real.sqrt (u+v) + |(u+v)*t-u|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg ((u+v)*t-u))]
    rw [mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) aux _) (by norm_num)
  · calc
      _ ≤ 10^6 * (3*Real.sqrt T) / ((Real.sqrt T + |3*u-v|)/4)^2 := by
        gcongr
        linarith
      _ = (48*10^6)*(Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num

end
end WaveY.Beta
end

section
namespace WaveY.Beta
noncomputable section
open Set MeasureTheory

private theorem K_cont (u v : ℝ) : ContinuousOn (K u v) (Ioo 0 1) := by
  have h₁ : ContinuousOn Real.log (Ioo (0:ℝ) 1) :=
    Real.continuousOn_log.mono fun t ht => ht.1.ne'
  have h₂ : ContinuousOn (fun t => Real.log (1-t)) (Ioo (0:ℝ) 1) :=
    Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun t ht =>
      (sub_pos.mpr ht.2).ne'
  have hH : ContinuousOn (fun t => 1/Real.sqrt (H t)) (Ioo (0:ℝ) 1) := by
    refine continuousOn_const.div ((show Continuous H by unfold H; fun_prop).sqrt.continuousOn) ?_
    intro t ht
    exact (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
  refine ContinuousOn.congr
    (f := fun t => ((1/Real.sqrt (H t):ℝ):ℂ) * osc (-u) t * osc (-v) (1-t)) ?_
    (fun t ht => K_eq u v ht.1 ht.2)
  unfold osc
  exact ((Complex.continuous_ofReal.comp_continuousOn hH).mul
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul h₁))).cexp).mul
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul h₂))).cexp

private theorem PE_cont {T : ℝ} (hT : 1 ≤ T) (u v : ℝ) :
    ContinuousOn (P u v T) (Ioo 0 1) ∧ ContinuousOn (E u v T) (Ioo 0 1) := by
  have h := (G_cont u v).mono Ioo_subset_Icc_self
  have hg : ContinuousOn (D u v T) (Ioo 0 1) := by unfold D d; fun_prop
  have hq : ContinuousOn (Q u v T) (Ioo 0 1) := by unfold Q H; fun_prop
  have hj : ContinuousOn (fun t => J t - 3*R T) (Ioo 0 1) := by unfold J; fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := D_ne hT u v ht.2.le
  constructor
  · exact ((h.div hg hd).add
      ((continuousOn_const.mul h).div (hg.pow 2) (fun t ht => pow_ne_zero _ (hd t ht)))).add
      ((h.mul hq).div (hg.pow 3) (fun t ht => pow_ne_zero _ (hd t ht)))
  exact ((((h.mul continuousOn_const).mul hj).sub
    ((K_cont u v).mul continuousOn_const)).div (hg.pow 3)
    (fun t ht => pow_ne_zero _ (hd t ht))).sub
    (((continuousOn_const.mul (h.mul hq)).mul continuousOn_const).div (hg.pow 4)
    (fun t ht => pow_ne_zero _ (hd t ht)))

theorem subtract_bound {T u v a b : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T)
    (ha : 1/32 ≤ a) (hb : b ≤ 31/32) (hab : a ≤ b)
    (h : (3*u < v ∧ a = 1/4) ∨ (v ≤ 3*u ∧ b = 1/4)) :
    ‖(∫ t in a..b, K u v t) - (P u v T b - P u v T a)‖ ≤
    10^11 * (Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by
  have hsub : Icc a b ⊆ Ioo (0:ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hc,he⟩ := PE_cont hT u v
  have hk : IntervalIntegrable (K u v) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (K_cont u v).mono hsub
  have hg : IntervalIntegrable (E u v T) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact he.mono hsub
  have hf : (∫ t in a..b, K u v t + E u v T t) = P u v T b - P u v T a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hc.mono hsub)
      (fun t ht => by
        have hm := hsub (Ioo_subset_Icc_self ht)
        exact P_deriv hm.1 hm.2 (D_ne hT u v hm.2.le)) (hk.add hg)
  rw [intervalIntegral.integral_add hk hg] at hf
  rw [← hf, sub_add_cancel_left, norm_neg]
  refine le_trans ?_ (side hT hu hv hab h)
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (bound_integrable (by linarith) u v a b)
  exact Filter.Eventually.of_forall (fun t ht => E_le hT hu hv ⟨ha.trans ht.1.le, ht.2.trans hb⟩)

theorem enclosure {T u v a b : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T)
    (ha : 1/32 ≤ a) (hb : b ≤ 31/32) (hab : a ≤ b)
    (h : (3*u < v ∧ a = 1/4) ∨ (v ≤ 3*u ∧ b = 1/4)) :
    ‖(∫ t in a..b, K u v t) - (G u v b / D u v T b - G u v a / D u v T a)‖ ≤
      10^12 * (Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by
  have ht : 0 < T := by linarith
  have hs : 0 ≤ u+v := by linarith [hu.1,hv.1]
  have hr := Real.sqrt_pos.mpr ht
  have hp (t : ℝ) (hm : t ∈ Icc a b) :
      ‖P u v T t - G u v t / D u v T t‖ ≤ 10^8 * (Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by
    have hqt : |3*u-v|/4 ≤ |(u+v)*t-u| := by
      rcases h with ⟨hl,rfl⟩|⟨hl,rfl⟩
      · rw [abs_of_neg (sub_neg.mpr hl)]
        refine le_trans ?_ (le_abs_self _)
        linarith [mul_le_mul_of_nonneg_left hm.1 hs]
      · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
        refine le_trans ?_ (neg_le_abs ((u+v)*t-u))
        linarith [mul_le_mul_of_nonneg_left hm.2 hs]
    refine (P_le hT hu hv ⟨by linarith [hm.1],by linarith [hm.2]⟩).trans ?_
    calc
      _ ≤ 10^5*(Real.sqrt T/((Real.sqrt T + |3*u-v|)/4)^2) := by gcongr; linarith
      _ = (16*10^5)*(Real.sqrt T / (Real.sqrt T + |3*u-v|)^2) := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have hw := subtract_bound hT hu hv ha hb hab h
  rw [show (∫ t in a..b, K u v t) - (G u v b / D u v T b - G u v a / D u v T a) =
    ((∫ t in a..b, K u v t) - (P u v T b - P u v T a)) +
      ((P u v T b - G u v b / D u v T b) - (P u v T a - G u v a / D u v T a)) by abel]
  refine (norm_add_le _ _).trans
    ((add_le_add hw ((norm_sub_le _ _).trans
      (add_le_add (hp b (right_mem_Icc.mpr hab)) (hp a (left_mem_Icc.mpr hab))))).trans ?_)
  rw [← add_mul,← add_mul]
  gcongr; norm_num
end
end WaveY.Beta
end

section
namespace WaveY.Beta
noncomputable section
open MeasureTheory Set

private theorem small {T u v t : ℝ} (hT : 1 ≤ T)
    (hu : T/2 ≤ u ∧ u ≤ 4*T) (hv : T/2 ≤ v ∧ v ≤ 4*T)
    (h : t = 1/32 ∨ t = 31/32) :
    ‖G u v t / D u v T t‖ ≤ 4/T := by
  have ht : 0 < T := by linarith
  have hx : t ∈ Icc (0:ℝ) 1 := by rcases h with rfl|rfl <;> constructor <;> norm_num
  have hi : (D u v T t).im = u-(u+v)*t := by
    simp [D,d,w,w',R,Complex.mul_im]
    ring
  have hb : T/4 ≤ ‖D u v T t‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [hi]
    rcases h with rfl|rfl
    · refine le_trans ?_ (le_abs_self _)
      linarith [hu.1,hu.2,hv.2]
    · refine le_trans ?_ (neg_le_abs _)
      linarith [hu.2,hv.2,hv.1]
  rw [norm_div]
  calc
    _ ≤ 1/(T/4) := by
      exact div_le_div₀ zero_le_one (G_norm_le_one u v hx) (by positivity) hb
    _ = _ := by ring

theorem edge : edge_bound := by
  intro T u v hT hu hv
  have ht : 0 < T := by linarith
  let x := Real.sqrt T / (Real.sqrt T + |3*u-v|)^2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hti : 0 ≤ 1/T := by positivity
  have hk {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable (K u v) volume a b := by
    apply (integrable u v).mono_set
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hl := left_tail hT hu hv
  have hr := right_tail hT hu hv
  have h01 : (∫ t in (0:ℝ)..1, K u v t) =
      (∫ t in (0:ℝ)..1/4, K u v t) + ∫ t in (1/4:ℝ)..1, K u v t := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hk le_rfl (by norm_num) (by norm_num)) (hk (by norm_num) le_rfl (by norm_num))).symm
  have h02 : (∫ t in (0:ℝ)..1/4, K u v t) =
      (∫ t in (0:ℝ)..1/32, K u v t) + smooth u v :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hk le_rfl (by norm_num) (by norm_num)) (hk (by norm_num) (by norm_num) (by norm_num))).symm
  have h03 : (∫ t in (1/4:ℝ)..1, K u v t) =
      (∫ t in (1/4:ℝ)..31/32, K u v t) + ∫ t in (31/32:ℝ)..1, K u v t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hk (by norm_num) (by norm_num) (by norm_num)) (hk (by norm_num) le_rfl (by norm_num))).symm
  by_cases h : 3*u < v
  · rw [ite_eq_left h,h01,h02,h03]
    have he := enclosure (a:=1/4) (b:=31/32) hT hu hv (by norm_num) le_rfl (by norm_num)
      (.inl ⟨h,rfl⟩)
    have hs := small (t:=31/32) hT hu hv (.inr rfl)
    rw [show (∫ t in (0:ℝ)..1/32, K u v t) + smooth u v + ((∫ t in (1/4:ℝ)..31/32, K u v t) +
          ∫ t in (31/32:ℝ)..1, K u v t) - (smooth u v - correction u v T) =
        ((∫ t in (0:ℝ)..1/32, K u v t) + (∫ t in (31/32:ℝ)..1, K u v t)) +
        (((∫ t in (1/4:ℝ)..31/32, K u v t) -
         (G u v (31/32) / D u v T (31/32) - G u v (1/4) / D u v T (1/4))) +
           G u v (31/32) / D u v T (31/32)) by
          unfold correction
          abel]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hl hr))
      ((norm_add_le _ _).trans (add_le_add he hs))).trans ?_)
    change 10^5/T + 10^5/T + (10^12*x + 4/T) ≤ 10^15*(x+1/T)
    simp only [div_eq_mul_inv] at hti ⊢
    nlinarith only [hx,hti]
  · rw [ite_eq_right h,zero_sub,norm_neg]
    have he := enclosure (a:=1/32) (b:=1/4) hT hu hv le_rfl (by norm_num) (by norm_num)
      (.inr ⟨le_of_not_gt h,rfl⟩)
    have hs := small (t:=1/32) hT hu hv (.inl rfl)
    rw [show smooth u v - correction u v T =
        ((∫ t in (1/32:ℝ)..1/4, K u v t) -
          (G u v (1/4) / D u v T (1/4) - G u v (1/32) / D u v T (1/32))) -
          G u v (1/32) / D u v T (1/32) by unfold smooth correction; abel]
    refine (norm_sub_le _ _).trans ((add_le_add he hs).trans ?_)
    change 10^12*x + 4/T ≤ 10^15*(x+1/T)
    simp only [div_eq_mul_inv] at hti ⊢
    nlinarith only [hx,hti]
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*}

lemma rect_integral (A B : Finset ι) (a b : ι → ℂ)
    (K : ι → ι → ℝ → ℂ) (μ : Measure ℝ)
    (hi : ∀ i j : ι, Integrable (K i j) μ) :
    (∑ i ∈ A, ∑ j ∈ B, a i*b j*(∫ t, K i j t ∂μ)) =
      ∫ t, ∑ i ∈ A, ∑ j ∈ B, a i*b j*K i j t ∂μ := by
  let D (i j : ι) (t : ℝ) := a i*b j*K i j t
  have h (i j : ι) : Integrable (D i j) μ := (hi i j).const_mul _
  have hs (i : ι) : Integrable (fun t => ∑ j ∈ B, D i j t) μ :=
    integrable_finsetSum B fun j _ => h i j
  rw [integral_finsetSum A (f:=fun i t => ∑ j ∈ B, D i j t) (fun i _ => hs i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum B (f:=D i) (fun j _ => h i j)]
  exact sum_congr rfl fun i _ => (integral_const_mul _ _).symm

lemma rect_eq (A B : Finset ι) (a b F G : ι → ℂ) (c : ℂ) (K : ι → ι → ℂ)
    (e : ∀ i j, K i j = c*F i*G j) :
    (∑ i ∈ A, ∑ j ∈ B, a i*b j*K i j) =
      c * (∑ i ∈ A, a i * F i) * (∑ j ∈ B, b j * G j) := by
  rw [mul_sum A _ c,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [e];ring

def sqweight (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (t : ℝ) : ℝ :=
  Real.exp (-t)*‖signal A u (fun i => conj (a i)) t‖^2

theorem sqweight_int (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) : IntegrableOn (sqweight A u a) (Set.Ioi 0) := by
  exact signal_integrable A u _ fun i hi => by simpa using ha i hi

theorem sqweight_cost (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (L : ℝ)
    (hl : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    (∫ t in x..y, sqweight A u a t) ≤ 10^6 * A.card * L := by
  rw [intervalIntegral.integral_of_le hy]
  refine le_trans ?_ (large_sieve L A u (fun i => conj (a i)) hl dens
    (fun i hi => by simpa using ha i hi))
  apply setIntegral_mono_set (sqweight_int A u a ha)
  · exact Filter.Eventually.of_forall fun _ => by simp only [Pi.zero_apply,sqweight];positivity
  · exact Filter.Eventually.of_forall fun _ ht => hx.trans_lt ht.1

theorem sqweight_lower (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (x : ℝ) (hx : x ≤ 1) :
    ‖∑ i ∈ A, a i * osc (-u i) x‖^2 ≤ 3 * sqweight A u a x := by
  have h : ‖∑ i ∈ A, a i * osc (-u i) x‖ =
      ‖signal A u (fun i => conj (a i)) x‖ := by
    rw [← Complex.norm_conj]
    simp only [signal,map_sum,osc,map_mul,← Complex.exp_conj,Complex.conj_I,
      Complex.conj_ofReal,neg_neg,neg_mul,Complex.ofReal_neg,mul_neg]
  have h3 : 1 ≤ 3 * Real.exp (-x) := by
    rw [Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le
  rw [h,sqweight,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) h3
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset MeasureTheory
noncomputable section

variable {ι : Type*}

private lemma smooth_weight {t : ℝ} (h : t ∈ Set.Ioc (1/32:ℝ) (1/4)) :
    ‖((1/Real.sqrt (H t):ℝ):ℂ)‖ ≤ 8 := by
  have h0 : 1/64 ≤ H t := by
    unfold H
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2),h.1,h.2]
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hx : 1/8 ≤ Real.sqrt (H t) := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  exact (div_le_iff₀ (by linarith : 0 < Real.sqrt (H t))).mpr (by linarith)

private lemma weight_second (B : Finset ι) (u : ι → ℝ) (b : ι → ℂ)
    (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    IntegrableOn (fun t => sqweight B u b (1-t)) (Set.Ioc (1/32:ℝ) (1/4)) := by
  have hi : IntervalIntegrable (sqweight B u b) volume (1-1/4) (1-1/32) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    exact (sqweight_int B u b hb).mono_set fun t h => by
      exact lt_trans (by norm_num : (0:ℝ) < 1-1/4) h.1
  have he := (hi.comp_sub_left 1).symm
  rw [sub_sub_cancel,sub_sub_cancel] at he
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1/32:ℝ) ≤ 1/4)).mp he

lemma smooth_block (L : ℝ) (A B : Finset ι) (u : ι → ℝ) (a b : ι → ℂ)
    (hl : 0 < L)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (dB : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*smooth (u i) (u j)‖ ≤
      12*(10^6*A.card*L + 10^6*B.card*L) := by
  let I := Set.Ioc (1/32:ℝ) (1/4)
  have hI : (1/32:ℝ) ≤ 1/4 := by norm_num
  let μ := volume.restrict I
  have hi (i j : ι) : Integrable (K (u i) (u j)) μ := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).mp
      (integrable (u i) (u j))
    exact h.mono_set (Set.Ioc_subset_Ioc (by norm_num) (by norm_num))
  simp_rw [smooth,intervalIntegral.integral_of_le hI]
  rw [rect_integral A B a b (fun i j => K (u i) (u j)) μ hi]
  have ha' : Integrable (sqweight A u a) μ :=
    (sqweight_int A u a ha).mono_set fun t h => lt_trans (by norm_num : (0:ℝ) < 1/32) h.1
  have hb' : Integrable (fun t => sqweight B u b (1-t)) μ := weight_second B u b hb
  refine (norm_integral_le_of_norm_le ((ha'.add hb').const_mul 12) ?_).trans ?_
  · unfold μ I
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by norm_num)
    rw [rect_eq A B a b (fun i => osc (-u i) t) (fun j => osc (-u j) (1-t))
      ((1/Real.sqrt (H t):ℝ):ℂ) (fun i j => K (u i) (u j) t) (fun i j => K_eq _ _ ht0 ht1)]
    simp only [norm_mul,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (smooth_weight ht)
      (norm_nonneg _)) (norm_nonneg _)).trans ?_
    linarith [sqweight_lower A u a t ht1.le,sqweight_lower B u b (1-t) (by linarith),
      sq_nonneg (‖∑ i ∈ A, a i * osc (-u i) t‖ - ‖∑ j ∈ B, b j * osc (-u j) (1-t)‖)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add ha' hb']
    change 12*((∫ t in Set.Ioc (1/32:ℝ) (1/4), sqweight A u a t) +
       ∫ t in Set.Ioc (1/32:ℝ) (1/4), sqweight B u b (1-t)) ≤ _
    rw [← intervalIntegral.integral_of_le hI,← intervalIntegral.integral_of_le hI,
      intervalIntegral.integral_comp_sub_left]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (sqweight_cost A u a L hl dA ha (by norm_num) hI)
      (sqweight_cost B u b L hl dB hb (by norm_num) (by norm_num))) (by norm_num)
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*}

def scale (T : ℝ) : ℝ := 1+40*Real.sqrt T
def coeff : ℂ := ((4*H (1/4)*(1/Real.sqrt (H (1/4))):ℝ):ℂ)
def leaf (s t : ℝ) : ℂ := Complex.exp (Complex.I*((s*t:ℝ):ℂ))
def kern (u v T t : ℝ) : ℂ :=
  Complex.exp ((-((scale T:ℂ)+Complex.I*((3*u-v:ℝ):ℂ)))*(t:ℂ))

lemma scale_pos (T : ℝ) : 1 ≤ scale T := by
  unfold scale;linarith [Real.sqrt_nonneg T]

lemma coeff_bound : ‖coeff‖ ≤ 4 := by
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (by unfold H;norm_num;positivity)]
  have hp : 0 < H (1/4) := by norm_num [H]
  have he : H (1/4) ≤ Real.sqrt (H (1/4)) :=
    (Real.le_sqrt hp.le hp.le).mpr (by norm_num [H])
  field_simp
  linarith

theorem kern_integral (u v T : ℝ) :
    IntegrableOn (kern u v T) (Set.Ioi 0) ∧
    correction u v T = (osc (-u) (1/4) * osc (-v) (1-1/4)) *
      (coeff*(∫ t in Set.Ioi (0:ℝ), kern u v T t)) := by
  have hr : (-((scale T:ℂ)+Complex.I*((3*u-v:ℝ):ℂ))).re < 0 := by
    simp; linarith [scale_pos T]
  unfold kern
  refine ⟨integrableOn_exp_mul_complex_Ioi hr 0,?_⟩
  have ed : D u v T (1/4) = ((scale T:ℂ)+Complex.I*((3*u-v:ℝ):ℂ))/4 := by
    unfold D d R scale w' w
    push_cast;ring
  rw [correction,G,K_eq u v (by norm_num : (0:ℝ)<1/4) (by norm_num),ed,
    integral_exp_mul_complex_Ioi hr,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,
    coeff,Complex.ofReal_mul,Complex.ofReal_mul,div_div_eq_mul_div]
  norm_num only [map_ofNat,Complex.ofReal_ofNat]
  ring

theorem kern_eq (u v T t : ℝ) :
    kern u v T t = (Real.exp (-scale T*t):ℂ)*leaf (-(3*u)) t*leaf v t := by
  unfold kern leaf
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast;ring

theorem dens_three (L : ℝ) (A : Finset ι) (u : ι → ℝ)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) (x : ℝ) :
    ((A.filter fun i => x ≤ 3*u i ∧ 3*u i < x+1).card:ℝ) ≤ L := by
  apply le_trans _ (dA (x/3))
  apply Nat.cast_le.mpr
  exact card_le_card fun i hi => by
    obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by linarith,by linarith⟩

lemma freq_neg (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (t : ℝ) :
    ‖∑ i∈A, a i*leaf (-u i) t‖ = ‖harmonic A u (fun i => conj (a i)) t‖ := by
  rw [← Complex.norm_conj]
  simp only [harmonic,map_sum,leaf,map_mul,map_neg,← Complex.exp_conj,Complex.conj_I,
    Complex.conj_ofReal,neg_neg,neg_mul,Complex.ofReal_neg,mul_neg]

end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*}

private lemma kern_block (T L : ℝ) (A B : Finset ι) (u : ι → ℝ) (a b : ι → ℂ)
    (hl : 0 < L)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (dB : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*(∫ t in Set.Ioi (0:ℝ), kern (u i) (u j) T t)‖ ≤
      24*A.card*L + 24*B.card*L := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let w (t : ℝ) := Real.exp (-scale T*|t|)
  let v (i : ι) := 3*u i
  let a' (i : ι) := conj (a i)
  have ha' : ∀ i ∈ A, ‖a' i‖ ≤ 1 := fun i hi => by simpa [a'] using ha i hi
  have hd := dens_three L A u dA
  have hf := res_core L A v a' hl hd ha' (scale T) (scale_pos T)
  have hg := res_core L B u b hl dB hb (scale T) (scale_pos T)
  have hf' : Integrable (fun t => w t * ‖harmonic A v a' t‖^2) μ := hf.1.integrableOn
  have hg' : Integrable (fun t => w t * ‖harmonic B u b t‖^2) μ := hg.1.integrableOn
  rw [rect_integral A B a b (fun i j => kern (u i) (u j) T) μ
      (fun i j => (kern_integral (u i) (u j) T).1)]
  refine (norm_integral_le_of_norm_le (hf'.add hg') ?_).trans ?_
  · unfold μ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [rect_eq A B a b (fun i => leaf (-v i) t) (fun j => leaf (u j) t)
      (Real.exp (-scale T*t):ℂ) _ (fun i j => kern_eq (u i) (u j) T t),
      norm_mul,norm_mul,freq_neg,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    change Real.exp (-scale T*t) * ‖harmonic A v a' t‖ * ‖harmonic B u b t‖ ≤
      w t * ‖harmonic A v a' t‖^2 + w t * ‖harmonic B u b t‖^2
    rw [show Real.exp (-scale T*t) = w t by unfold w;rw [abs_of_pos ht],mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    nlinarith [sq_nonneg (‖harmonic A v a' t‖ - ‖harmonic B u b t‖)]
  · simp only [Pi.add_apply]
    rw [integral_add hf' hg']
    exact add_le_add (res_restrict L A v a' hl hd ha' _ (scale_pos T))
      (res_restrict L B u b hl dB hb _ (scale_pos T))

lemma correction_block (T L : ℝ) (A B : Finset ι) (u : ι → ℝ) (a b : ι → ℂ)
    (hl : 0 < L)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (dB : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*correction (u i) (u j) T‖ ≤
      4*(24*A.card*L + 24*B.card*L) := by
  let a' (i : ι) := a i*osc (-u i) (1/4)
  let b' (j : ι) := b j*osc (-u j) (1-1/4)
  have ha' (i) (hi : i ∈ A) : ‖a' i‖ ≤ 1 := by
    unfold a';rw [norm_mul,osc_norm,mul_one];exact ha i hi
  have hb' (j) (hj : j ∈ B) : ‖b' j‖ ≤ 1 := by
    unfold b';rw [norm_mul,osc_norm,mul_one];exact hb j hj
  have he : (∑ i ∈ A, ∑ j ∈ B, a i*b j*correction (u i) (u j) T) =
      coeff * (∑ i ∈ A, ∑ j ∈ B, a' i*b' j*(∫ t in Set.Ioi (0:ℝ), kern (u i) (u j) T t)) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [(kern_integral (u i) (u j) T).2]
      unfold a' b';ring
  rw [he,norm_mul]
  exact mul_le_mul coeff_bound (kern_block T L A B u a' b' hl dA dB ha' hb')
    (norm_nonneg _) (by norm_num)
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset
noncomputable section

def ratioError (T u v : ℝ) : ℂ :=
  (if 3*u < v then (∫ t in (0:ℝ)..1, K u v t) else 0) -
      (smooth u v - correction u v T)

theorem mask_ratio (he : edge_bound) : Mask := by
  intro n A B u T L ht hl hA hB dA dB hu hv a b ha hb
  have ht' : 0 < T := by linarith
  have hs := Real.one_le_sqrt.mpr ht
  have hrow (i : Fin n) (hi : i ∈ A) :
      ‖∑ j ∈ B, a i*b j*ratioError T (u i) (u j)‖ ≤ 10^15*(6*L+10*L) := by
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ j ∈ B, 10^15 * (Real.sqrt T/(Real.sqrt T+|u j-3*u i|)^2+1/T) := by
        refine sum_le_sum fun j hj => ?_
        rw [norm_mul,norm_mul,abs_sub_comm]
        refine (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left
          (norm_nonneg _) (ha i hi)).trans (hb j hj))).trans ?_
        exact he T (u i) (u j) ht (hu i hi) (hv j hj)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_left
          (add_le_add (poisson_core L B u hl dB (Real.sqrt T) (3*u i) hs) ?_) (by norm_num)
        rw [← mul_div_assoc,mul_one,div_le_iff₀ ht']
        linarith
  have herr : ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*ratioError T (u i) (u j)‖ ≤
      10^15*(6*L+10*L)*(10*T*L) := by
    apply le_trans (norm_sum_le _ _)
    refine (sum_le_sum hrow).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have e (x y : ℝ) :
      (if 3*x < y then (∫ t in (0:ℝ)..1, K x y t) else 0) =
      ratioError T x y + (smooth x y - correction x y T) := by
    rw [ratioError,sub_add_cancel]
  simp_rw [e,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add herr
    ((norm_sub_le _ _).trans (add_le_add (smooth_block L A B u a b hl dA dB ha hb)
      (correction_block T L A B u a b hl dA dB ha hb)))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hA hl.le,mul_le_mul_of_nonneg_right hB hl.le,
      mul_nonneg ht'.le (sq_nonneg L)]
end
end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset

noncomputable def phase (N : ℕ) (u : ℝ) : ℂ :=
  (Real.exp (-u / (N:ℝ)^4) : ℂ) * Complex.exp (Complex.I * (u:ℂ) * (Real.log (N:ℝ):ℂ))

theorem phase_norm (N : ℕ) (u : ℝ) (hu : 0 ≤ u) : ‖phase N u‖ ≤ 1 := by
  unfold phase
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_assoc Complex.I, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (by positivity)

theorem phase_eq (N : ℕ) (u v : ℝ) :
    f N u v = phase N u * phase N v * quotient u v := by
  have he : -(u+v)/(N:ℝ)^4 = -u/(N:ℝ)^4 + -v/(N:ℝ)^4 := by ring
  have hq : Complex.I * ((u+v:ℝ):ℂ) * (Real.log (N:ℝ):ℂ) =
      Complex.I * (u:ℂ) * (Real.log (N:ℝ):ℂ) +
      Complex.I * (v:ℂ) * (Real.log (N:ℝ):ℂ) := by push_cast; ring
  unfold f phase
  rw [he, Real.exp_add, Complex.ofReal_mul, hq, Complex.exp_add]
  ring

theorem unit_ne (s : ℝ) : 1 + Complex.I*(s:ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [Complex.mul_re] at he

theorem slant (hm : Mask) : Slant := by
  intro n A B u N T L _ hT hL hA hB hd he ha hb
  have ht : 0 < T := by linarith
  have ha' (i : Fin n) (hi : i ∈ A) : 0 < u i := by linarith [(ha i hi).1]
  have hb' (j : Fin n) (hj : j ∈ B) : 0 < u j := by linarith [(hb j hj).1]
  have hk := hm A B u T L hT hL hA hB hd he ha hb
  have hf := (fits_divide hk ht ha' hb' (.inl fun i hi => (ha i hi).1)).2
    (fun i => phase N (u i)) (fun j => phase N (u j))
    (fun i hi => phase_norm N _ (ha' i hi).le)
    (fun j hj => phase_norm N _ (hb' j hj).le)
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) (hf.trans ?_)
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : 3*u i < u j
    · simp only [h, ↓reduceIte, integral, phase_eq]
      have hn := unit_ne (u i+u j)
      field_simp
    · simp [h]
  · calc
      _ = 2*10^35*L^2 := by field_simp
      _ ≤ _ := by gcongr; norm_num

end WaveY.Beta
end

section
namespace WaveY.Beta
open Finset

private theorem dyad {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (N : ℕ)
    (T L V l : ℝ) (hT : 1 ≤ T) (hL : 0 < L) (hv : 2*T ≤ V) (hv' : V ≤ 4*T)
    (hl : V ≤ l) (hr : l ≤ 2*V)
    (hA : (A.card:ℝ) ≤ 10*T*L) (hB : (B.card:ℝ) ≤ 10*T*L)
    (hAd : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (hBd : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (hAu : ∀ i ∈ A, 0 < u i ∧ u i ≤ 4*T) (hBu : ∀ i ∈ B, 0 < u i ∧ u i ≤ 4*T)
    (hside : (∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) :
    ‖∑ i ∈ A, ∑ j ∈ B, if l < u i + u j ∧ u i + u j ≤ 2*V then f N (u i) (u j) else 0‖ ≤
      10^40*L^2 := by
  have ht : 0 < T := by linarith
  have hV : 1 ≤ V := by linarith
  have hA' (i : Fin n) (hi : i ∈ A) : 0 < u i ∧ u i ≤ 2*V :=
    ⟨(hAu i hi).1, by linarith [(hAu i hi).2]⟩
  have hB' (j : Fin n) (hj : j ∈ B) : 0 < u j ∧ u j ≤ 2*V :=
    ⟨(hBu j hj).1, by linarith [(hBu j hj).2]⟩
  let key (i j : Fin n) := band V l (2*V) (u i+u j)
  let M := 10^25*V*L^2
  have hK : Fits A B key M := mask Taper.edge A B u V L l (2*V) hV hL hl hr le_rfl
    (hA.trans (by gcongr; linarith)) (hB.trans (by gcongr; linarith)) hAd hBd hA' hB'
  have h₁ := (fits_divide hK ht (fun i hi => (hAu i hi).1) (fun j hj => (hBu j hj).1) hside).2
  have h₂ := (fits_divide h₁ ht (fun i hi => (hAu i hi).1) (fun j hj => (hBu j hj).1) hside).1
  obtain ⟨a,b,D,hD,hf,hreflect⟩ := WaveY.reflect V hV
  let g := fun i => a (u i) * phase N (u i)
  let g' := fun i => b (u i) * phase N (u i)
  have hf' (i : Fin n) (hi : 0 < u i ∧ u i ≤ 2*V) : ‖g i‖ ≤ 10000 ∧ ‖g' i‖ ≤ 10000 := by
    obtain ⟨h₁',h₂'⟩ := hf _ hi.1 hi.2
    have hp := phase_norm N _ hi.1.le
    simp only [g, g', norm_mul]
    exact ⟨(mul_le_of_le_one_right (norm_nonneg _) hp).trans h₁',
      (mul_le_of_le_one_right (norm_nonneg _) hp).trans h₂'⟩
  let S (v : Fin n → ℂ) := ∑ i ∈ A, ∑ j ∈ B, v i * v j *
      (1/((u i+u j:ℝ):ℂ) * (1/(1+Complex.I*((u i+u j:ℝ):ℂ))*key i j))
  have hs : ‖S g‖ ≤ 10^8*(2*(2*M/T)/T) := fits_scale h₂ g
    (fun i hi => (hf' i (hA' i hi)).1) (fun j hj => (hf' j (hB' j hj)).1)
  have hs' : ‖S g'‖ ≤ 10^8*(2*(2*M/T)/T) := fits_scale h₂ g'
    (fun i hi => (hf' i (hA' i hi)).2) (fun j hj => (hf' j (hB' j hj)).2)
  have he : (∑ i ∈ A, ∑ j ∈ B, if l < u i + u j ∧ u i + u j ≤ 2*V
        then f N (u i) (u j) else 0) = D*(S g-S g') := by
    unfold S
    simp only [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases h : l < u i+u j ∧ u i+u j ≤ 2*V
    · simp only [key, band, ite_eq_left h, phase_eq,
        hreflect _ _ (hAu i hi).1 (hBu j hj).1, g, g', div_eq_mul_inv, mul_inv]
      ring
    · simp [key, band, h]
  rw [he,norm_mul]
  refine (mul_le_mul hD ((norm_sub_le _ _).trans (add_le_add hs hs'))
      (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (8*10^34)*(V/T)^2*L^2 := by dsimp [M]; field_simp; ring
    _ ≤ (8*10^34)*4^2*L^2 := by gcongr; exact (div_le_iff₀ ht).mpr hv'
    _ ≤ _ := by gcongr; norm_num

private theorem boundary {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (N : ℕ)
    (T L c : ℝ) (hT : 1 ≤ T) (hL : 0 < L) (hc : 2*T ≤ c)
    (hA : (A.card:ℝ) ≤ 10*T*L)
    (hBd : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (hAu : ∀ i ∈ A, 0 < u i ∧ u i ≤ 4*T) (hBu : ∀ i ∈ B, 0 < u i ∧ u i ≤ 4*T) :
    ‖∑ i ∈ A, ∑ j ∈ B, if c = u i + u j then f N (u i) (u j) else 0‖ ≤
      100*L^2 := by
  have ht : 0 < T := by linarith
  have hs (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ B) (h : c = u i + u j) :
      ‖f N (u i) (u j)‖ ≤ 10/T := by
    have he : T ≤ ‖1+Complex.I*((u i+u j:ℝ):ℂ)‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact le_trans (by linarith : T ≤ u i + u j) (le_abs_self _)
    have hn := (intervalIntegral.norm_integral_le_integral_norm (f := K (u i) (u j))
      zero_le_one).trans (total_bound _ _)
    rw [integral, norm_mul] at hn
    rw [phase_eq, norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (phase_norm N _ (hBu _ hj).1.le)).trans
        (phase_norm N _ (hAu _ hi).1.le))).trans ?_
    rw [le_div_iff₀ ht, mul_comm]
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans hn
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ A, L*(10/T) := by
      apply sum_le_sum
      intro i hi
      let S := B.filter (fun j => c = u i + u j)
      have h' : S ⊆ B.filter (fun j => c-u i ≤ u j ∧ u j < c-u i+1) := by
        intro j hj
        obtain ⟨hj', he⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨hj', by linarith, by linarith⟩
      have hS : (S.card:ℝ) ≤ L :=
        (Nat.cast_le.mpr (card_le_card h')).trans (hBd _)
      rw [← sum_filter]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ S, 10/T :=
          sum_le_sum (fun j hj =>
            hs i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2)
        _ = (S.card:ℝ)*(10/T) := by simp
        _ ≤ _ := by gcongr
    _ = (A.card:ℝ)*(L*(10/T)) := by simp
    _ ≤ 10*T*L*(L*(10/T)) := by gcongr
    _ = _ := by field_simp; norm_num

theorem upper : Upper := by
  intro n A B u N T L c _ hT hL hc hc' hA hB hAd hBd hAu hBu hside
  have he := boundary A B u N T L c hT hL hc hA hBd hAu hBu
  have ha := dyad A B u N T L (2*T) c hT hL le_rfl (by linarith) hc
    (by linarith) hA hB hAd hBd hAu hBu hside
  have hb := dyad A B u N T L (4*T) (4*T) hT hL (by linarith) le_rfl le_rfl
    (by linarith) hA hB hAd hBd hAu hBu hside
  rw [show 2*(2*T) = 4*T by ring] at ha
  have hs := (norm_add_le _ _).trans (add_le_add he
    ((norm_add_le _ _).trans (add_le_add ha hb)))
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) (hs.trans ?_)
  · simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hx : u i + u j ≤ 2*(4*T) := by linarith [(hAu i hi).2,(hBu j hj).2]
    rcases lt_trichotomy c (u i + u j) with hl|hl|hl
    · rcases le_or_gt (u i + u j) (4*T) with hh|hh
      · simp [hl.le, hl.ne, hl, hh, not_lt.mpr hh]
      · simp [hl.le, hl.ne, hl, hh, not_le.mpr hh, hx]
    · simp only [hl, le_refl, ↓reduceIte, lt_self_iff_false, false_and,
        not_lt.mpr (show u i + u j ≤ 4*T by linarith), add_zero]
    · simp [not_le.mpr hl, hl.ne', not_lt.mpr hl.le,
        not_lt.mpr (show u i + u j ≤ 4*T by linarith)]
  · linarith [sq_nonneg L]

end WaveY.Beta
end

section
namespace WaveY.Beta

private theorem split_cut {ι : Type*} (A : Finset ι) (γ : ι → ℝ)
    (f : ι → ι → ℂ) (H : ℝ) :
    (∑ i ∈ A, ∑ j ∈ A,
      if H ≤ γ i + γ j ∧ 3*γ i < γ j then f i j else 0) =
    (∑ i ∈ A.filter (fun i => H/4 ≤ γ i), ∑ j ∈ A.filter (fun j => 3*H/4 ≤ γ j),
      if 3*γ i < γ j then f i j else 0) +
    (∑ i ∈ A.filter (fun i => γ i < H/4), ∑ j ∈ A.filter (fun j => 3*H/4 ≤ γ j),
      if H ≤ γ i + γ j then f i j else 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => H/4 ≤ γ i)]
  simp only [not_le]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hv : 3*γ i < γ j
    · have hu : H ≤ γ i + γ j := by linarith
      have hw : 3*H/4 ≤ γ j := by linarith
      simp [hu, hw, hv]
    · simp [hv]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hu : H ≤ γ i + γ j
    · have hv : 3*γ i < γ j := by linarith
      have hw : 3*H/4 ≤ γ j := by linarith
      simp [hu, hw, hv]
    · simp [hu]

private theorem count_points4 {n : ℕ} {T L : ℝ} (γ : Fin n → ℝ) (A : Finset (Fin n))
    (ht : 1 ≤ T) (hl : 0 ≤ L)
    (hc : ∀ x : ℝ, ((A.filter fun i => x ≤ γ i ∧ γ i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, 0 < γ i ∧ γ i ≤ 4*T) :
    (A.card:ℝ) ≤ 10*T*L := by
  let S := Finset.range (⌊4*T⌋₊+1)
  let F := fun j : ℕ => A.filter (fun i => (j:ℝ) ≤ γ i ∧ γ i < (j:ℝ)+1)
  have hs : A ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := ha i hi
    refine Finset.mem_biUnion.mpr ⟨⌊γ i⌋₊, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono hi₂)), Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    exact ⟨Nat.floor_le hi₁.le, Nat.lt_floor_add_one _⟩
  have hcard : A.card ≤ ∑ j ∈ S, (F j).card :=
    (Finset.card_le_card hs).trans Finset.card_biUnion_le
  calc (A.card:ℝ) ≤ ∑ j ∈ S, ((F j).card:ℝ) := by exact_mod_cast hcard
       _ ≤ ∑ _j ∈ S, L := Finset.sum_le_sum (fun j _ => hc j)
       _ = (S.card:ℝ)*L := by simp
       _ ≤ 10*T*L := by
         apply mul_le_mul_of_nonneg_right _ hl
         simp only [S, Finset.card_range, Nat.cast_add, Nat.cast_one]
         linarith [Nat.floor_le (by linarith : 0 ≤ 4*T)]

private theorem split_all {ι : Type*} (A : Finset ι) (γ : ι → ℝ)
    (f : ι → ι → ℂ) (H : ℝ) :
    (∑ i ∈ A, ∑ j ∈ A,
      if H ≤ γ i + γ j then f i j else 0) =
    (∑ i ∈ A.filter (fun i => H/4 ≤ γ i), ∑ j ∈ A,
      if H ≤ γ i + γ j then f i j else 0) +
    (∑ i ∈ A.filter (fun i => γ i < H/4), ∑ j ∈ A.filter (fun j => 3*H/4 ≤ γ j),
      if H ≤ γ i + γ j then f i j else 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => H/4 ≤ γ i)]
  simp only [not_le]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hu : H ≤ γ i + γ j
  · have hw : 3*H/4 ≤ γ j := by linarith
    simp [hu, hw]
  · simp [hu]

theorem input_bounds {n N : ℕ} {T : ℝ} {γ : Fin n → ℝ}
    (hN : 16 ≤ N) (ht : 1 ≤ T) (hu : T ≤ Real.rpow (N:ℝ) (2/3:ℝ))
    (hg : ∀ i, 0 < γ i ∧ γ i ≤ 4*T)
    (hd : ∀ x : ℝ, ((Finset.univ.filter (fun i => x ≤ γ i ∧ γ i < x+1)).card:ℝ) ≤
       10 * Real.log (|x|+3)) (A : Finset (Fin n)) :
    let L := 20 * Real.log N
    (A.card:ℝ) ≤ 10*T*L ∧
    (∀ x : ℝ, ((A.filter fun i => x ≤ γ i ∧ γ i < x+1).card:ℝ) ≤ L) := by
  intro L
  have hn : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  have h' : T ≤ (N:ℝ) := by
    simpa using hu.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (N:ℝ)) (show (2/3:ℝ) ≤ 1 by norm_num))
  have hl : 0 ≤ L := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hx (x : ℝ) : ((A.filter fun i => x ≤ γ i ∧ γ i < x+1).card:ℝ) ≤ L := by
    by_cases hh : (A.filter fun i => x ≤ γ i ∧ γ i < x+1).Nonempty
    · obtain ⟨i, hi⟩ := hh
      obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hi
      have hlt : |x| ≤ 4*T := abs_le.mpr ⟨by linarith [(hg i).1], h₁.trans (hg i).2⟩
      have hlt' : |x|+3 ≤ (N:ℝ)^2 := by nlinarith
      have hlg := Real.log_le_log (by positivity) hlt'
      rw [Real.log_pow] at hlg
      norm_num at hlg
      have hL : 10*Real.log (|x|+3) ≤ L := by dsimp [L]; linarith
      refine le_trans ?_ ((hd x).trans hL)
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (fun i => x ≤ γ i ∧ γ i < x+1) (Finset.subset_univ A))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.card_empty, Nat.cast_zero]
      exact hl
  exact ⟨count_points4 γ A ht hl hx (fun i _ => hg i), hx⟩


theorem tails {n N : ℕ} {γ : Fin n → ℝ} {T c : ℝ}
    (hu : Upper) (hs : Slant)
    (hN : 16 ≤ N) (ht : 1 ≤ T) (hu' : T ≤ Real.rpow (N:ℝ) (2/3:ℝ))
    (hg : ∀ i, 0 < γ i ∧ γ i ≤ 4*T)
    (hd : ∀ x : ℝ, ((Finset.univ.filter (fun i => x ≤ γ i ∧ γ i < x+1)).card:ℝ) ≤
       10 * Real.log (|x|+3)) (A : Finset (Fin n)) (hc : 2*T ≤ c) (hc' : c ≤ 4*T) :
    let M := 10^50 * (20 * Real.log N)^2
    ‖∑ i ∈ A, ∑ j ∈ A, if c ≤ γ i + γ j then f N (γ i) (γ j) else 0‖ ≤ 2*M ∧
    ‖∑ i ∈ A, ∑ j ∈ A, if c ≤ γ i + γ j ∧ 3*γ i < γ j then f N (γ i) (γ j) else 0‖ ≤ 2*M := by
  intro M
  let L := 20*Real.log N
  have hl : 0 < L := mul_pos (by norm_num)
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  have e := input_bounds hN ht hu' hg hd
  let H := A.filter (fun i => c/4 ≤ γ i)
  let D := A.filter (fun i => γ i < c/4)
  let B := A.filter (fun j => 3*c/4 ≤ γ j)
  have hH (i : Fin n) (hi : i ∈ H) : T/2 ≤ γ i := by linarith [(Finset.mem_filter.mp hi).2]
  have hB (j : Fin n) (hj : j ∈ B) : T/2 ≤ γ j := by linarith [(Finset.mem_filter.mp hj).2]
  have u₁ := hu H A γ N T L c (by omega) ht hl hc hc' (e H).1 (e A).1 (e H).2 (e A).2
    (fun i _ => hg i) (fun j _ => hg j) (.inl hH)
  have u₂ := hu D B γ N T L c (by omega) ht hl hc hc' (e D).1 (e B).1 (e D).2 (e B).2
    (fun i _ => hg i) (fun j _ => hg j) (.inr hB)
  have u₃ := hs H B γ N T L (by omega) ht hl (e H).1 (e B).1 (e H).2 (e B).2
    (fun i hi => ⟨hH i hi, (hg i).2⟩) (fun j hj => ⟨hB j hj, (hg j).2⟩)
  rw [split_all A γ (fun i j => f N (γ i) (γ j)) c,
    split_cut A γ (fun i j => f N (γ i) (γ j)) c]
  exact ⟨(norm_add_le _ _).trans ((add_le_add u₁ u₂).trans (le_of_eq (two_mul M).symm)),
    (norm_add_le _ _).trans ((add_le_add u₃ u₂).trans (le_of_eq (two_mul M).symm))⟩

theorem far_tail {n N : ℕ} {γ : Fin n → ℝ} {T c : ℝ}
    (hu : Upper) (hs : Slant)
    (hN : 16 ≤ N) (ht : 1 ≤ T) (hu' : T ≤ Real.rpow (N:ℝ) (2/3:ℝ))
    (hg : ∀ i, 0 < γ i ∧ γ i ≤ 4*T)
    (hd : ∀ x : ℝ, ((Finset.univ.filter (fun i => x ≤ γ i ∧ γ i < x+1)).card:ℝ) ≤
       10 * Real.log (|x|+3)) (A : Finset (Fin n)) (hc : 2*T ≤ c) (hc' : c ≤ 4*T) :
    ‖∑ i ∈ A, ∑ j ∈ A,
        if c ≤ γ i + γ j ∧ min (γ i) (γ j) < (γ i + γ j)/4 then f N (γ i) (γ j) else 0‖ ≤
      4*(10^50*(20*Real.log N)^2) := by
  let F := fun i j => if c ≤ γ i + γ j ∧ 3*γ i < γ j then f N (γ i) (γ j) else 0
  have he (i j : Fin n) :
      (if c ≤ γ i + γ j ∧ min (γ i) (γ j) < (γ i + γ j)/4 then f N (γ i) (γ j) else 0) =
        F i j + F j i := by
    have hsym : f N (γ j) (γ i) = f N (γ i) (γ j) := by
      dsimp only [f, quotient]
      rw [add_comm (γ j) (γ i), mul_comm (Complex.Gamma _) (Complex.Gamma _), add_comm ((1/2:ℂ)+Complex.I*(γ j:ℂ)) ((1/2:ℂ)+Complex.I*(γ i:ℂ))]
    unfold F
    simp only [hsym, add_comm (γ j) (γ i), min_lt_iff]
    by_cases h : c ≤ γ i + γ j
    · simp only [h, true_and]
      by_cases h₁ : 3*γ i < γ j
      · simp [h₁, show γ i < (γ i + γ j)/4 by linarith, show ¬ 3*γ j < γ i by linarith [ (hg i).1]]
      · by_cases h₂ : 3*γ j < γ i
        · simp [h₁, h₂, show γ j < (γ i + γ j)/4 by linarith]
        · simp [h₁, h₂, show ¬ γ i < (γ i + γ j)/4 by linarith,
            show ¬ γ j < (γ i + γ j)/4 by linarith]
    · simp [h]
  simp_rw [he, Finset.sum_add_distrib]
  have ht' : ‖∑ i ∈ A, ∑ j ∈ A, F i j‖ ≤ 2*(10^50*(20*Real.log N)^2) :=
    (tails hu hs hN ht hu' hg hd A hc hc').2
  rw [Finset.sum_comm (s := A) (t := A) (f := fun i j => F j i)]
  exact (norm_add_le _ _).trans ((add_le_add ht' ht').trans (by linarith))

theorem full_band {n N : ℕ} {γ : Fin n → ℝ} {T M : ℝ} (A : Finset (Fin n))
    (P : Fin n → Fin n → Prop) [DecidableRel P]
    (htail : ∀ c : ℝ, 2*T ≤ c → c ≤ 4*T →
      ‖∑ i ∈ A, ∑ j ∈ A,
        if c ≤ γ i + γ j ∧ P i j then f N (γ i) (γ j) else 0‖ ≤ M) (ht : 1 ≤ T) :
    ‖∑ i ∈ A, ∑ j ∈ A,
      if T ≤ (γ i+γ j)/2 ∧ (γ i + γ j)/2 < 2*T ∧ P i j then f N (γ i) (γ j) else 0‖ ≤ 2*M := by
  have h := (norm_sub_le _ _).trans (add_le_add (htail (2*T) le_rfl (by linarith))
    (htail (4*T) (by linarith) le_rfl))
  rw [two_mul M]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x‖) ?_)) h
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hv : P i j
  · by_cases h₁ : 4*T ≤ γ i + γ j
    · simp [h₁, hv, show 2*T ≤ γ i + γ j by linarith,
        show ¬ (γ i + γ j)/2 < 2*T by linarith]
    · simp [h₁, hv, show (γ i + γ j)/2 < 2*T by linarith,
        show T ≤ (γ i + γ j)/2 ↔ 2*T ≤ γ i + γ j by constructor <;> intro h' <;> linarith]
  · simp [hv]

theorem offcenter (hu : Upper) (hs : Slant) : Target2 := by
  intro _
  refine ⟨16 * 10^50 * 20^2, by positivity, ?_⟩
  intro N T n γ hN ht₁ ht₂ hg hd
  have ht : 1 ≤ T := (Real.one_le_rpow
    (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
    (by norm_num : (0:ℝ) ≤ 1/3)).trans ht₁
  have hg' (i : Fin n) : 0 < γ i ∧ γ i ≤ 4*T := ⟨(hg i).1, (hg i).2.1⟩
  let A := Finset.univ.filter (fun i => Real.sqrt T < γ i)
  let P := fun i j => min (γ i) (γ j) < (γ i + γ j)/4
  let M := 10^50 * (20 * Real.log N)^2
  let S := ∑ i ∈ A, ∑ j ∈ A,
    if T ≤ (γ i+γ j)/2 ∧ (γ i + γ j)/2 < 2*T ∧ P i j then f N (γ i) (γ j) else 0
  have hS : ‖S‖ ≤ 2*(4*M) :=
    full_band (γ := γ) (T := T) (N := N) A P
      (fun _ hc hc' => far_tail hu hs hN ht ht₂ hg' hd A hc hc') ht
  let U := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
    T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2*T ∧
    Real.sqrt T < min (γ p.1) (γ p.2) ∧ P p.1 p.2)
  have he : ∑ p ∈ U, f N (γ p.1) (γ p.2) = S := by
    unfold U S A
    rw [Finset.sum_filter, Finset.sum_product]
    simp only [Finset.sum_filter, lt_min_iff]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Real.sqrt T < γ i
    · simp only [hi, true_and, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : Real.sqrt T < γ j <;> simp [hj]
    · simp [hi]
  change |2*(∑ p ∈ U, f N (γ p.1) (γ p.2)).re| ≤ _
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hS)
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  exact le_of_eq (by dsimp [M]; ring)

end WaveY.Beta
end

theorem Conjectures.TriangleLogSaving.Y032 : (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (T : ℝ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      Real.rpow (N : ℝ) (1 / 3 : ℝ) ≤ T → T ≤ Real.rpow (N : ℝ) (2 / 3 : ℝ) →
      (∀ j : Fin n, 0 < γ j ∧ γ j ≤ 4 * T ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      |2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n =>
            T ≤ (γ p.1 + γ p.2) / 2 ∧ (γ p.1 + γ p.2) / 2 < 2 * T ∧
            Real.sqrt T < min (γ p.1) (γ p.2) ∧
            min (γ p.1) (γ p.2) < (γ p.1 + γ p.2) / 4),
        let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
        let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
        (Real.exp (-(γ p.1 + γ p.2) / U) : ℂ) * G ρ ρ' *
          Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re|
        ≤ C * (Real.log (N : ℝ)) ^ 2) := by
  exact WaveY.Beta.offcenter WaveY.Beta.upper (WaveY.Beta.slant (WaveY.Beta.mask_ratio WaveY.Beta.edge))
