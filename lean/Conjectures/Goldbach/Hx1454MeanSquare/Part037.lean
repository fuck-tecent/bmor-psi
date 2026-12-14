import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Conjectures.Goldbach.Hx1454MeanSquare.Part027
import Conjectures.Goldbach.Hx1454MeanSquare.Part030
import Conjectures.Goldbach.Hx1454MeanSquare.Part032
import Conjectures.Goldbach.Hx1454MeanSquare.Part036

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.LiftGraphScale -/
section
namespace HXMS19.LiftGraph

open EndpointPowers

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem pruned_scales {Q u c W V₀ V Rc μ : ℝ} {k : ℕ}
    (hQ : 1 < Q) (hu : 0 ≤ u) (hc : 0 ≤ c) (hk : 49 ≤ k) (hW : 0 < W)
    (hbase : 2^(k+20) * Q^(c-u) ≤ V₀ / W) (hkeep : V₀ / 2 ≤ V) (hcap : V ≤ 128 * W)
    (hr : Rc = W / V) (hm : μ = 2^20 * W / V₀) :
    0 < V ∧ 1 / 128 ≤ Rc ∧ Rc ≤ Q^(u-c) / 2^(k+19) ∧
    max 0 (Real.logb Q Rc) ≤ u ∧ μ ≤ Q^(u-c) / 2^k ∧ μ ≤ Q^u / 2^49 := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hx : 0 < Q^(u-c) := Real.rpow_pos_of_pos hq _
  have ht : 2^(k+20) * W ≤ V₀ * Q^(u-c) := by
    have h := (le_div_iff₀ hW).mp hbase
    rw [show c-u = -(u-c) by ring, Real.rpow_neg hq.le, ← div_eq_mul_inv, div_mul_eq_mul_div] at h
    exact (div_le_iff₀ hx).mp h
  have hV₀ : 0 < V₀ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) hx.le
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hkeep
  have hlo : 1 / 128 ≤ Rc := by
    rw [hr]
    exact (div_le_div_iff₀ (by norm_num) hV).mpr (by linarith only [hcap])
  have hhi : Rc ≤ Q^(u-c) / 2^(k+19) := by
    rw [hr]
    apply (div_le_div_iff₀ hV (by positivity)).mpr
    calc
      W * 2^(k+19) = 2^(k+20) * W / 2 := by
        rw [show k+20 = k+19+1 by omega, pow_succ (2:ℝ) (k+19)]
        ring
      _ ≤ V₀ * Q^(u-c) / 2 := div_le_div_of_nonneg_right ht (by norm_num)
      _ = Q^(u-c) * (V₀ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkeep hx.le
  have hmu : μ ≤ Q^(u-c) / 2^k := by
    rw [hm]
    apply (div_le_div_iff₀ hV₀ (by positivity)).mpr
    calc
      2^20 * W * 2^k = 2^(k+20) * W := by rw [pow_add]; ring
      _ ≤ V₀ * Q^(u-c) := ht
      _ = _ := mul_comm _ _
  have hxu : Q^(u-c) ≤ Q^u := Real.rpow_le_rpow_of_exponent_le hQ.le (sub_le_self _ hc)
  have hrp : 0 < Rc := lt_of_lt_of_le (by norm_num) hlo
  refine ⟨hV, hlo, hhi, max_le hu ((Real.logb_le_iff_le_rpow hQ hrp).mpr ?_), hmu, ?_⟩
  · exact hhi.trans ((div_le_self hx.le (one_le_pow₀ (by norm_num))).trans hxu)
  · have hpow : (2:ℝ)^49 ≤ 2^k := pow_le_pow_right₀ (by norm_num) hk
    exact hmu.trans ((div_le_div_of_nonneg_left hx.le (by positivity) hpow).trans
      (div_le_div_of_nonneg_right hxu (by positivity)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem density_powers {Q Rc σ : ℝ} (hQ : 1 < Q) (hlo : 1 / 128 ≤ Rc)
    (hs : σ = max 0 (Real.logb Q Rc)) :
    Rc ≤ Q^σ ∧ 1 / Rc ≤ 128 / Q^σ := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hr : 0 < Rc := lt_of_lt_of_le (by norm_num) hlo
  constructor
  · apply (Real.logb_le_iff_le_rpow hQ hr).mp
    rw [hs]
    exact le_max_right _ _
  · apply (div_le_div_iff₀ hr (Real.rpow_pos_of_pos hq σ)).mpr
    rw [one_mul, hs]
    rcases le_total (Real.logb Q Rc) 0 with h | h
    · rw [max_eq_left h, Real.rpow_zero]
      linarith only [hlo]
    · rw [max_eq_right h, Real.rpow_logb hq hQ.ne' hr]
      linarith only [hr]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem band_power (p : Params) {Q S : ℝ} (hQ : 0 < Q) (hS : S = Q^p.a) :
    Q^2 / S = Q^p.b := by
  rw [Params.b, Real.rpow_sub hQ, Real.rpow_two, hS]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem fejer_scale (p : Params) {Q P N S B V Rc : ℝ}
    (hQ : 1 < Q) (hP : 0 ≤ P) (hPQ : P ≤ Q) (hV : 0 < V)
    (hN : N = Q^(p.ν-p.u)) (hS : S = Q^p.a) (hB : B = Q^p.b)
    (hr : Rc = N * S^2 / V) (hrec : 1 / Rc ≤ 128 / Q^p.σ) :
    (P / Q)^2 + V / (B * S) ≤ 2^8 * Q^p.lam := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  have hn : 0 < N := by rw [hN]; positivity
  have hs : 0 < S := by rw [hS]; positivity
  have hb : 0 < B := by rw [hB]; positivity
  have h1 : (P / Q)^2 ≤ 1 := pow_le_one₀ (div_nonneg hP hq.le) ((div_le_one₀ hq).mpr hPQ)
  have h2 : N * S / (B * Q^p.σ) ≤ Q^p.lam := by
    rw [hN, hS, hB, ← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_sub hq]
    apply Real.rpow_le_rpow_of_exponent_le hQ.le
    have hl : p.ν - 2*p.σ + p.a - p.b ≤ p.lam := by
      rw [p.fejer_tests.1]
      exact le_max_right _ _
    linarith only [hl, p.shi]
  have h3 : V / (B * S) ≤ 128 * Q^p.lam := by
    calc
      V / (B * S) = (N * S / B) * (1 / Rc) := by rw [hr]; field_simp
      _ ≤ (N * S / B) * (128 / Q^p.σ) := mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = 128 * (N * S / (B * Q^p.σ)) := by rw [div_mul_div_comm]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith only [h1, h3, Real.one_le_rpow hQ.le p.lam_bounds.1]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem graph_exponents (p : Params) (he : p.e₀ = p.u - p.σ) (hp : p.π₀ = 0) (hx : p.ξ = 0) :
    p.H = 4*p.σ + p.lam ∧ p.zStar = p.ν - p.u + 7*p.σ + 2*p.lam := by
  constructor
  · unfold Params.H Params.r₀
    rw [he, hp, hx]
    ring
  · rw [p.zStar_eq, he, hp, hx]
    ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem dstar_lower {N S V Rc F T R Dstar : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hV : 0 < V) (hT : 0 < T)
    (hr : Rc = N * S^2 / V) (hR : R = V^3 / (8 * N^2 * S))
    (hcost : T ≤ 2^28 * S^3 * V * F) (hd : Dstar = R^2 / (4 * S * T * V)) :
    S^2 / (2^36 * Rc^4 * F) ≤ Dstar := by
  have hf : 0 < F := pos_of_mul_pos_right (hT.trans_le hcost) (by positivity)
  calc
    S^2 / (2^36 * Rc^4 * F) = R^2 / (4 * S * (2^28 * S^3 * V * F) * V) := by
      rw [hr, hR]
      field_simp
      ring
    _ ≤ R^2 / (4 * S * T * V) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by positivity)) hV.le)
    _ = _ := hd.symm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem joint_degree {N S V Rc F Dstar v D : ℝ}
    (hN : 0 < N) (hS : 0 < S) (hV : 0 < V) (hF : 0 < F) (hr : Rc = N * S^2 / V)
    (hfloor : S^2 / (2^36 * Rc^4 * F) ≤ Dstar) (hv : 0 ≤ v)
    (hD : Dstar * (1 + S * Real.sqrt (v / V)) ≤ D) :
    Dstar ≤ D ∧ 0 < D ∧ S^4 * v / D^2 ≤ 2^72 * N * Rc^7 * F^2 := by
  have hrp : 0 < Rc := by rw [hr]; positivity
  have hd : 0 < Dstar := lt_of_lt_of_le (by positivity) hfloor
  have hw : 0 ≤ S * Real.sqrt (v / V) := mul_nonneg hS.le (Real.sqrt_nonneg _)
  have hle : Dstar ≤ D := (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right hw)).trans hD
  have hpos := hd.trans_le hle
  have hsmall : S^2 / (2^36 * Rc^4 * F) * (S * Real.sqrt (v / V)) ≤ D :=
    (mul_le_mul hfloor (le_add_of_nonneg_left zero_le_one) hw hd.le).trans hD
  have hsq := pow_le_pow_left₀ (by positivity) hsmall 2
  rw [mul_pow, mul_pow S, Real.sq_sqrt (div_nonneg hv hV.le)] at hsq
  refine ⟨hle, hpos, (div_le_iff₀ (pow_pos hpos 2)).mpr ?_⟩
  calc
    S^4 * v = 2^72 * N * Rc^7 * F^2 *
        ((S^2 / (2^36 * Rc^4 * F))^2 * (S^2 * (v / V))) := by
      rw [hr]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
private theorem power_as_rpow {Q : ℝ} (hQ : 0 < Q) (x : ℝ) (n : ℕ) :
    (Q^x)^n = Q^((n:ℝ) * x) := by
  rw [← Real.rpow_mul_natCast hQ.le, mul_comm x]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem graph_scales (p : Params) {Q N S V Rc F T R Dstar μ : ℝ}
    (he : p.e₀ = p.u - p.σ) (hp : p.π₀ = 0) (hx : p.ξ = 0)
    (hQ : 1 ≤ Q) (hN : N = Q^(p.ν-p.u)) (hS : S = Q^p.a) (hV : 0 < V) (hT : 0 < T)
    (hr : Rc = N * S^2 / V) (hrQ : Rc ≤ Q^p.σ) (hm : μ ≤ Q^p.u / 2^49)
    (hF : F ≤ 2^8 * Q^p.lam) (hcost : T ≤ 2^28 * S^3 * V * F)
    (hR : R = V^3 / (8 * N^2 * S)) (hd : Dstar = R^2 / (4 * S * T * V)) :
    24 * μ * S ≤ Dstar ∧ Q^(2*p.a-p.H) / 2^44 ≤ Dstar ∧
    ∀ {v D : ℝ}, 0 ≤ v → Dstar * (1 + S * Real.sqrt (v / V)) ≤ D →
      Dstar ≤ D ∧ 0 < D ∧ S^4 * v / D^2 ≤ 2^72 * N * Rc^7 * F^2 ∧
      2^72 * N * Rc^7 * F^2 ≤ 2^88 * Q^p.zStar := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hn : 0 < N := by rw [hN]; positivity
  have hs : 0 < S := by rw [hS]; positivity
  have hrp : 0 < Rc := by rw [hr]; positivity
  have hf : 0 < F := pos_of_mul_pos_right (hT.trans_le hcost) (by positivity)
  obtain ⟨hH, hz⟩ := graph_exponents p he hp hx
  have hfloor := dstar_lower hn hs hV hT hr hR hcost hd
  have hdeg : Q^(2*p.a-p.H) / 2^44 ≤ Dstar := by
    calc
      Q^(2*p.a-p.H) / 2^44 = S^2 / (2^36 * (Q^p.σ)^4 * (2^8 * Q^p.lam)) := by
        rw [hS, power_as_rpow hq p.a 2, power_as_rpow hq p.σ 4, hH, Real.rpow_sub hq,
          Real.rpow_add hq (4*p.σ) p.lam, ← div_mul_eq_div_div]
        push_cast
        congr 1
        ring
      _ ≤ S^2 / (2^36 * Rc^4 * F) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hrQ 4) (by positivity))
          hF hf.le (by positivity))
      _ ≤ _ := hfloor
  refine ⟨?_, hdeg, ?_⟩
  · have hu : p.u + p.a ≤ 2*p.a-p.H := by
      linarith only [p.H_bounds.1, p.scales.2.2.1, p.budget, p.hw]
    calc
      24 * μ * S ≤ 24 * (Q^p.u / 2^49) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hs.le
      _ = (24 / 2^49) * Q^(p.u + p.a) := by rw [hS, Real.rpow_add hq]; ring
      _ ≤ (1 / 2^44) * Q^(2*p.a-p.H) := mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_le hQ hu) (by positivity) (by positivity)
      _ = Q^(2*p.a-p.H) / 2^44 := by ring
      _ ≤ _ := hdeg
  · intro v D hv hD
    obtain ⟨hle, hpos, hratio⟩ := joint_degree hn hs hV hf hr hfloor hv hD
    refine ⟨hle, hpos, hratio, ?_⟩
    calc
      2^72 * N * Rc^7 * F^2 ≤ 2^72 * N * (Q^p.σ)^7 * (2^8 * Q^p.lam)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hrQ 7) (by positivity))
          (pow_le_pow_left₀ hf.le hF 2) (sq_nonneg _) (by positivity)
      _ = 2^88 * Q^p.zStar := by
        rw [hN, power_as_rpow hq p.σ 7, mul_pow (2^8:ℝ) (Q^p.lam), power_as_rpow hq p.lam 2,
          hz, Real.rpow_add hq (p.ν-p.u + 7*p.σ) (2*p.lam), Real.rpow_add hq (p.ν-p.u) (7*p.σ)]
        push_cast
        ring

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem base_of_gap (p : Params) {Q : ℝ} {k : ℕ} (hQ : 1 < Q) (hg : 2^k < Q^p.gap) :
    2^(k*20) < Q := by
  have hq : 0 < Q := zero_lt_one.trans hQ
  calc
    (2:ℝ)^(k*20) = ((2:ℝ)^k)^20 := pow_mul _ _ _
    _ < (Q^p.gap)^20 :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (20:ℕ) ≠ 0)).mpr hg
    _ ≤ Q^(1:ℝ) := by
      rw [power_as_rpow hq]
      apply Real.rpow_le_rpow_of_exponent_le hQ.le
      unfold Params.gap
      push_cast
      linarith only [p.hu, p.hw]
    _ = Q := Real.rpow_one _

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem height_power {Q : ℝ} {n : ℕ} (hQ : 2^n < Q) (hn : 120 * 12 ≤ n) :
    1 < Q ∧ 2^120 < Q^(1/12:ℝ) := by
  have h2 : (1:ℝ) ≤ 2 := by norm_num
  have h1 : 1 < Q := (one_le_pow₀ h2).trans_lt hQ
  have hq : 0 < Q := zero_lt_one.trans h1
  refine ⟨h1, ?_⟩
  apply (pow_lt_pow_iff_left₀ (by positivity : (0:ℝ) ≤ 2^120)
    (Real.rpow_pos_of_pos hq (1/12)).le (by decide : (12:ℕ) ≠ 0)).mp
  rw [← pow_mul, ← Real.rpow_mul_natCast hq.le, show (1/12:ℝ) * ↑(12:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact (pow_le_pow_right₀ h2 hn).trans_lt hQ

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem moment_scales (p : Params) {Q S N V Rc Rb : ℝ} (h1 : 1 < Q) (hlarge : 2^120 < Q^(1/12:ℝ))
    (hS : S = Q^p.a) (hN : 0 < N) (hV : 0 < V) (hr : Rc = N * S^2 / V)
    (hrQ : Rc ≤ Q^p.σ) (hb : Rb ≤ 128 * S) :
    2 * Rb * N ≤ V ∧ 2^27 * S^5 * N^3 ≤ V^3 := by
  have hq : 0 < Q := zero_lt_one.trans h1
  have hs : 0 < S := by rw [hS]; positivity
  have hrp : 0 < Rc := by rw [hr]; positivity
  have h27 : (2:ℝ)^27 ≤ Q^(1/12:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : (27:ℕ) ≤ 120)).trans hlarge.le
  have hpow (i : ℕ) (hi : (i:ℝ) * p.σ ≤ 3 * p.σ) : 2^27 * Rc^i ≤ S := by
    calc
      2^27 * Rc^i ≤ Q^(1/12:ℝ) * (Q^p.σ)^i :=
        mul_le_mul h27 (pow_le_pow_left₀ hrp.le hrQ i) (by positivity) (by positivity)
      _ ≤ S := by
        rw [power_as_rpow hq, ← Real.rpow_add hq, hS]
        apply Real.rpow_le_rpow_of_exponent_le h1.le
        linarith only [hi, p.shi, p.budget, p.hw, p.scales.2.2.1]
  have hlin := hpow 1 (by push_cast; linarith only [p.slo])
  rw [pow_one] at hlin
  have hc : 256 * Rc ≤ S :=
    (mul_le_mul_of_nonneg_right (by norm_num : (256:ℝ) ≤ 2^27) hrp.le).trans hlin
  constructor
  · apply le_of_mul_le_mul_right _ hrp
    calc
      2 * Rb * N * Rc ≤ 2 * (128 * S) * N * Rc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hN.le) hrp.le
      _ = 256 * Rc * (S * N) := by ring
      _ ≤ S * (S * N) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = V * Rc := by rw [hr]; field_simp
  · apply le_of_mul_le_mul_right _ (pow_pos hrp 3)
    calc
      2^27 * S^5 * N^3 * Rc^3 = 2^27 * Rc^3 * (S^5 * N^3) := by ring
      _ ≤ S * (S^5 * N^3) := mul_le_mul_of_nonneg_right (hpow 3 (by norm_num)) (by positivity)
      _ = V^3 * Rc^3 := by rw [hr]; field_simp

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
theorem path_scales (p : Params) {Q S B v D K Z Fp : ℝ}
    (h1 : 1 < Q) (hlarge : 2^120 < Q^(1/12:ℝ))
    (hS : S = Q^p.a) (hB : B = Q^p.b) (hv : 0 < v) (hD : 0 < D)
    (hratio : S^4 * v / D^2 ≤ 2^88 * Q^p.zStar)
    (hK : K = D^2 / (4 * v)) (hZ : Z = S^4 / K) (hFp : Fp = 2^22 * Z) :
    Z ≤ 2^90 * Q^p.zStar ∧ Fp ≤ 2^112 * Q^p.zStar ∧
    Q^(1/12:ℝ) / 2^90 ≤ K ∧ 2^22 < Q^(1/12:ℝ) / 2^90 ∧
    2^28 < K ∧ 256 * Fp < min B (S^4) := by
  have hq : 0 < Q := zero_lt_one.trans h1
  have hkp : 0 < K := by rw [hK]; positivity
  have hz : Z ≤ 2^90 * Q^p.zStar := by
    calc
      Z = 4 * (S^4 * v / D^2) := by rw [hZ, hK, div_div_eq_mul_div]; ring
      _ ≤ 4 * (2^88 * Q^p.zStar) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = _ := by ring
  have hf : Fp ≤ 2^112 * Q^p.zStar := by
    rw [hFp]
    exact (mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ 2^22)).trans_eq (by ring)
  have hs : Q^(1/12:ℝ) * Q^p.zStar ≤ S^4 := by
    rw [← Real.rpow_add hq, hS, power_as_rpow hq]
    apply Real.rpow_le_rpow_of_exponent_le h1.le
    push_cast
    linarith only [p.plane_gaps.1]
  have hb : Q^(1/12:ℝ) * Q^p.zStar ≤ B := by
    rw [← Real.rpow_add hq, hB]
    apply Real.rpow_le_rpow_of_exponent_le h1.le
    linarith only [p.plane_gaps.2]
  have hk : Q^(1/12:ℝ) / 2^90 ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^90 * Q^p.zStar by positivity)
    calc
      Q^(1/12:ℝ) / 2^90 * (2^90 * Q^p.zStar) = Q^(1/12:ℝ) * Q^p.zStar := by ring
      _ ≤ S^4 := hs
      _ ≤ 2^90 * Q^p.zStar * K := (div_le_iff₀ hkp).mp (hZ.symm.le.trans hz)
      _ = _ := mul_comm _ _
  have h28 : 2^28 < Q^(1/12:ℝ) / 2^90 :=
    (lt_div_iff₀ (by positivity)).mpr (lt_trans (by norm_num : (2:ℝ)^28 * 2^90 < 2^120) hlarge)
  have htop : 256 * Fp < Q^(1/12:ℝ) * Q^p.zStar := by
    calc
      256 * Fp ≤ 256 * (2^112 * Q^p.zStar) := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ = 2^120 * Q^p.zStar := by ring
      _ < _ := mul_lt_mul_of_pos_right hlarge (by positivity)
  exact ⟨hz, hf, hk, lt_trans (by norm_num : (2:ℝ)^22 < 2^28) h28,
    h28.trans_le hk, lt_min (htop.trans_le hb) (htop.trans_le hs)⟩

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraphBudget -/
section
namespace HXMS19.LiftGraph

open EndpointPowers

structure Budget (p : Params) (Q B S v D : ℝ) : Prop where
  vpos : 0 < v
  dpos : 0 < D
  lower : Q^(2*p.a-p.H) / 2^44 ≤ D
  joint : S^4 * v / D^2 ≤ 2^88 * Q^p.zStar
  zbound : S^4 / (D^2 / (4*v)) ≤ 2^90 * Q^p.zStar
  fbound : 2^22 * (S^4 / (D^2 / (4*v))) ≤ 2^112 * Q^p.zStar
  many : 2^28 < D^2 / (4*v)
  narrow : 256 * (2^22 * (S^4 / (D^2 / (4*v)))) < min B (S^4)

theorem Budget.rich {p : Params} {Q B S v D : ℝ} (h : Budget p Q B S v D) :
    76896 ≤ D^2 / (4*v) := le_trans (by norm_num : (76896:ℝ) ≤ 2^28) h.many.le

set_option maxRecDepth 16384 in

theorem budget_of_weight (p : Params) {Q N S V B F μ : ℝ}
    (he : p.e₀ = p.u - p.σ) (hpi : p.π₀ = 0) (hxi : p.ξ = 0)
    (hQ : 1 < Q) (hgap : 2^629 < Q^p.gap) (hN : N = Q^(p.ν-p.u))
    (hS : S = Q^p.a) (hB : B = Q^p.b) (hV : 0 < V) (hFp : 0 < F)
    (hR : N*S^2/V ≤ Q^p.σ) (hμ : μ ≤ Q^p.u / 2^49) (hF : F ≤ 2^8 * Q^p.lam) :
    let R := V^3 / (8*N^2*S)
    let T := 2^28 * S^3 * V * F
    let D₀ := R^2 / (4*S*T*V)
    24*μ*S ≤ D₀ ∧ ∀ {v D : ℝ}, 0 < v → D₀ * (1 + S * Real.sqrt (v/V)) ≤ D →
      Budget p Q B S v D := by
  intro R T D₀
  have hs : 0 < S := hS.symm ▸ Real.rpow_pos_of_pos (zero_lt_one.trans hQ) _
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨hl, hd, hjoint⟩ := graph_scales p (R := R) (Dstar := D₀) he hpi hxi
    hQ.le hN hS hV ht rfl hR hμ hF le_rfl rfl rfl
  refine ⟨hl, ?_⟩
  intro v D hv hD
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hjoint hv.le hD
  have hlarge : 2^120 < Q^(1/12:ℝ) := by
    have hg : p.gap ≤ 1/12 := by unfold Params.gap; linarith only [p.hu, p.hw]
    exact ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 120 ≤ 629)).trans_lt
      hgap).trans_le (Real.rpow_le_rpow_of_exponent_le hQ.le hg)
  obtain ⟨hz, hf, _, _, hk, hsm⟩ := path_scales p hQ hlarge hS hB hv h₂
    (h₃.trans h₄) rfl rfl rfl
  exact ⟨hv, h₂, hd.trans h₁, h₃.trans h₄, hz, hf, hk, hsm⟩

end HXMS19.LiftGraph
end

/- Goldbach19.ActualBudget -/
section
namespace HXMS19.Actual

open EndpointPowers Finset LiftGraph Sample

variable {X S M : ℕ} {ψ : ℝ → ℝ} {δ V P Q : ℝ} {t : AddCircle (1 : ℝ)}
  {J : Finset ℕ} {I : Finset (ℕ × ℕ)} {st : ℕ × ℕ} {R : Finset ContactPath} {p : Params}

theorem of_budget (hx : 0 < X) (hb : ArcChoice.Block ψ X δ t J V P)
    (hc : ArcChoice.Critical X δ t J V P)
    (hs : FiniteScales p Q S J.card (V ^ 2 / (4 * (X : ℝ) ^ (δ / 4))) P)
    (hX : Q ^ 2 = 4 * (X : ℝ)) (hM : M = ⌈1024 * (4 * (X : ℝ) / S)⌉₊)
    (hI : I ⊆ table J S) (hst : st ∈ band S ×ˢ band S) (hne : st.1 ≠ st.2)
    (hr : LiftGraph.Rich J (band S) (range M) I (bin X M t) st R)
    (hbud : Budget p Q (4 * (X : ℝ) / S) S (order J I (bin X M t) st)
      (degree J (band S) (range M) I (bin X M t) st)) :
    ∃ g : HXMS19.Rich.RichGraph (ℕ × ℕ), g.Selected R ∧ 0 < g.E ∧
      g.S = Q ^ p.a ∧ g.Y = Q ^ 2 ∧ g.G = Q ^ (-p.g) ∧ Q ^ (1 - p.u) ≤ g.H ∧
      Q ^ (2 + p.a) ≤ g.A ∧ Q ^ (2 * p.a - p.H) / 2 ^ 44 ≤ g.D ∧
      g.Z ≤ 2 ^ 90 * Q ^ p.zStar ∧ g.F ≤ 2 ^ 112 * Q ^ p.zStar := by
  obtain ⟨hgrid, hf⟩ := grid_scales hs hX rfl
  obtain ⟨g, hsel, _, _, hS, _, hY, _, hG, hF, hK, hH, hD⟩ :=
    realize hx hb hc hI hgrid hf (TablePower.grid_lower hM) hst hne hr
      rfl rfl hbud.rich hbud.narrow (folding_density hs hX)
  have hS' := hS.trans hs.width
  have hY' := hY.trans hX.symm
  refine ⟨g, hsel, ?_, hS', hY', hG, hs.lower.trans_eq hH.symm, ?_,
    hbud.lower.trans_eq hD.symm, ?_, hF.le.trans hbud.fbound⟩
  · have hd : 0 < g.D := hbud.dpos.trans_eq hD.symm
    by_contra! hE
    exact hd.not_ge (div_nonpos_of_nonpos_of_nonneg hE (Nat.cast_nonneg _))
  · rw [Real.rpow_add (zero_lt_one.trans hs.base), Real.rpow_two, ← hY', ← hS']
    exact g.shift.le
  · rw [HXMS19.Rich.RichGraph.Z, hS, hK]
    exact hbud.zbound

end HXMS19.Actual
end

/- Goldbach19.LiftGraphKernel -/
section
namespace HXMS19.LiftGraph

open AddCircle Sample Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def spanLen (K S : ℕ) : ℕ := ⌈((K:ℝ) / (4*S)) / 16⌉₊

noncomputable def wave (K : ℕ) (w : ℕ → ℝ) (s : ℕ) (a : ℕ × ℕ) : ℂ :=
  ∑ i ∈ range K, (w i : ℂ) * fourier ((a.1:ℤ) - a.2) (s • center K i)

noncomputable def specCost (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) : ℝ :=
  (4 / (L:ℝ)^2) * ∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2

theorem specCost_nonneg (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) : 0 ≤ specCost K L w s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

end HXMS19.LiftGraph
end

/- Goldbach19.LiftGraphSpectrum -/
section
namespace HXMS19.LiftGraph

open AddCircle Finset Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def centerMass (K : ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ‖∑ i ∈ range K, (w i : ℂ) * fourier (d:ℤ) (center K i)‖ ^ 2

private theorem centerMass_parseval {K : ℕ} (hK : 0 < K) (w : ℕ → ℝ) :
    (∑ d ∈ range K, centerMass K w d) = (K:ℝ) * ∑ i ∈ range K, (w i)^2 := by
  have hv := Boxes.parseval hK (fun i => (w i : ℂ)) 0
  simp only [zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hv
  rw [← hv]
  refine sum_congr rfl fun d _ => ?_
  let z : AddCircle (1:ℝ) := (((d:ℝ) / K : ℝ) : AddCircle (1:ℝ))
  have hc (i : ℕ) : d • center K i = d • center K 0 + i • z := by
    unfold center z
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul,
      ← AddCircle.coe_add, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
    apply congrArg (fun x : ℝ => (x : AddCircle (1:ℝ)))
    ring
  have he (i : ℕ) : (w i : ℂ) * fourier (d:ℤ) (center K i) =
      fourier (d:ℤ) (center K 0) * ((w i : ℂ) * fourier (i:ℤ) z) := by
    simp only [fourier_apply, natCast_zsmul, hc i, toCircle_add, Circle.coe_mul]
    exact mul_left_comm _ _ _
  simp only [centerMass, he, ← mul_sum, norm_mul,
    show ‖fourier (d:ℤ) (center K 0)‖ = 1 from Circle.norm_coe _, one_mul, z]

private theorem wave_gap (K : ℕ) (w : ℕ → ℝ) (s h k : ℕ) :
    ‖wave K w s (h,k)‖^2 = centerMass K w (Nat.dist h k * s) := by
  have he (d i : ℕ) : fourier (d:ℤ) (s • center K i) =
      fourier ((d*s:ℕ):ℤ) (center K i) := by
    rw [fourier_apply, fourier_apply, natCast_zsmul, natCast_zsmul, mul_smul]
  simp only [wave, centerMass]
  rcases le_total k h with hh | hh
  · rw [Nat.dist_eq_sub_of_le_right hh, ← Nat.cast_sub hh]
    simp_rw [he]
  · rw [Nat.dist_eq_sub_of_le hh, show (h:ℤ)-k = -((k-h:ℕ):ℤ) by omega]
    conv_rhs => rw [← Complex.norm_conj]
    simp only [fourier_neg, he, map_sum, map_mul, Complex.conj_ofReal]

private theorem wave_sum_le (K L : ℕ) (w : ℕ → ℝ) (s : ℕ) :
    (∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2) ≤
      (L:ℝ) * ((∑ i ∈ range K, w i)^2 + 2 * ∑ d ∈ (range L).erase 0, centerMass K w (d*s)) := by
  rw [sum_product]
  simp_rw [wave_gap]
  let f (d : ℕ) := centerMass K w (d*s)
  have hzero : f 0 = (∑ i ∈ range K, w i)^2 := by
    simp only [f, centerMass, zero_mul, Nat.cast_zero, fourier_zero, mul_one,
      ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrow (h : ℕ) (hh : h ∈ range L) :
      (∑ k ∈ range L, f (Nat.dist h k)) ≤ f 0 + 2 * ∑ d ∈ (range L).erase 0, f d := by
    rw [← add_sum_erase _ _ hh, Nat.dist_eq_zero rfl]
    apply add_le_add le_rfl
    apply Collision.sum_repeated f _ _ (fun _ _ => sq_nonneg _)
    · intro k hk
      obtain ⟨hne,hk'⟩ := mem_erase.mp hk
      have h₁ := mem_range.mp hh
      have h₂ := mem_range.mp hk'
      rw [mem_erase, mem_range, Nat.dist]
      omega
    · intro d _
      have hs : (((range L).erase h).filter fun k => Nat.dist h k = d) ⊆ {h-d,h+d} := by
        intro k hk
        have hk' := (mem_filter.mp hk).2
        rw [Nat.dist] at hk'
        rw [mem_insert, mem_singleton]
        omega
      exact_mod_cast (card_le_card hs).trans card_le_two
  simpa only [hzero, sum_const, card_range, nsmul_eq_mul] using sum_le_sum hrow

private theorem wave_sum_band {K S L : ℕ} (hK : 0 < K) (hKS : K < S^6)
    (hcut : ∀ d ∈ range L, ∀ s ∈ band S, d*s < K) (w : ℕ → ℝ) :
    (∑ s ∈ band S, ∑ a ∈ range L ×ˢ range L, ‖wave K w s a‖^2) ≤
      (L:ℝ) * (S * (∑ i ∈ range K, w i)^2 + 10 * (K:ℝ) * ∑ i ∈ range K, (w i)^2) := by
  have hm := band_gap_sum hKS hcut (centerMass K w) (fun _ => sq_nonneg _)
  rw [centerMass_parseval hK w] at hm
  apply (sum_le_sum (s := band S) fun s _ => wave_sum_le K L w s).trans
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_band_le S)) (sq_nonneg _))
    (by linarith only [hm])

theorem specCost_band {K S : ℕ} (hK : 0 < K) (hS : 0 < S) (hKS : K < S^6) (w : ℕ → ℝ) :
    (∑ s ∈ band S, specCost K (spanLen K S) w s) ≤ 256 * (S:ℝ) / K *
      (S * (∑ i ∈ range K, w i)^2 + 10 * (K:ℝ) * ∑ i ∈ range K, (w i)^2) := by
  let L := spanLen K S
  have hl : (K:ℝ) / (4*S) / 16 ≤ (L:ℝ) := Nat.le_ceil _
  have hlp : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hscale : 4 / (L:ℝ)^2 * L ≤ 256 * (S:ℝ) / K := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)] at hl
    linarith only [mul_le_mul_of_nonneg_right hl hlp.le]
  have hcut (d : ℕ) (hd : d ∈ range L) (s : ℕ) (hs : s ∈ band S) : d*s < K := by
    have hd' : (d:ℝ) < (K:ℝ) / (4*S) / 16 := Nat.lt_ceil.mp (mem_range.mp hd)
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)] at hd'
    have hs' : (s:ℝ) < 2*S := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hs).1).2
    have he : (d:ℝ) * s < K := calc
      _ ≤ (d:ℝ) * (2*S) := mul_le_mul_of_nonneg_left hs'.le (Nat.cast_nonneg _)
      _ < K := by linarith only [hd', mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg S)]
    exact_mod_cast he
  unfold specCost
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (wave_sum_band hK hKS hcut w)
    (by positivity : 0 ≤ 4 / (L:ℝ)^2)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hscale (by positivity)

end HXMS19.LiftGraph
end
