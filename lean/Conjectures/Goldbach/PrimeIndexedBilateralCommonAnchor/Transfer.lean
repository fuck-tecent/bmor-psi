import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MajorArcs

open Filter
namespace BilateralAnchor
noncomputable section

def longDepth (N : ℕ) := ⌊Real.sqrt (Real.log N) / 8⌋₊

def arcBudget (N : ℕ) := Real.exp ((Real.log N) ^ (1/4 : ℝ))

theorem longDepth_bounds : ∀ᶠ N : ℕ in atTop,
    let M := longCut N
    let k := longDepth N
    (M : ℝ)^k ≤ (N : ℝ)^(1/300 : ℝ) ∧
      (100000 : ℝ) * (M : ℝ)^3 * arcBudget N ≤ (2 : ℝ)^k := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp ht
  filter_upwards [eventually_ge_atTop 1, longCut_size, hq.eventually_ge_atTop 10000]
    with N hn hs hlarge
  let M := longCut N
  let k := longDepth N
  let X := Real.sqrt (Real.log N)
  let Y := (Real.log N) ^ (1/4 : ℝ)
  change 10000 ≤ Y at hlarge
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hN : (0 : ℝ) < N := zero_lt_one.trans_le hn'
  have hl := Real.log_nonneg hn'
  have hM : (0 : ℝ) < M := by
    have h := hs.1
    exact_mod_cast (show 0 < longCut N by omega)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hXsq : X^2 = Real.log N := Real.sq_sqrt hl
  have hYsq : Y^2 = X := by
    unfold Y X
    rw [← Real.rpow_mul_natCast hl, Real.sqrt_eq_rpow]
    norm_num
  have hMlog : Real.log M ≤ X / 40 :=
    (Real.log_le_log hM (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hkhi : (k : ℝ) ≤ X / 8 := Nat.floor_le (by positivity)
  have hklo : X / 8 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  change (M : ℝ)^k ≤ (N : ℝ)^(1/300 : ℝ) ∧
    (100000 : ℝ) * (M : ℝ)^3 * Real.exp Y ≤ (2 : ℝ)^k
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_rpow hN]
    calc
      _ ≤ X / 8 * (X / 40) := (mul_le_mul_of_nonneg_left hMlog (Nat.cast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right hkhi (by positivity))
      _ ≤ _ := by nlinarith
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp, Real.log_pow, Real.log_pow]
    push_cast
    have h2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hc := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000)
    have hxy : 100000 + Y ≤ X / 120 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (show 0 ≤ Y by linarith)]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)]

def arcScale (N : ℕ) := (N : ℝ)^(1/1000 : ℝ)

def arcWidth (N : ℕ) := ⌊(N : ℝ)^(1/20 : ℝ)⌋₊

theorem scale_tendsto : Tendsto arcScale atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem scale_floor {x : ℝ} (hx : 2 ≤ x) (r s : ℕ) (hr : r + 1 ≤ s) :
    x^r ≤ (⌊x^s⌋₊ : ℝ) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : 1 ≤ x^r := one_le_pow₀ h1
  have h3 : x^r * 2 ≤ x^s := by
    calc
      _ ≤ x^r * x := mul_le_mul_of_nonneg_left hx (by linarith)
      _ = x^(r+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 hr
  linarith [Nat.lt_floor_add_one (x^s)]

theorem scale_bounds : ∀ᶠ N : ℕ in atTop,
    let T := arcScale N
    let j := arcWidth N
    let M := longCut N
    let k := longDepth N
    2 ≤ N ∧ 1 ≤ j ∧ j ≤ N ∧ 1 ≤ Real.log N ∧ Real.log N ≤ T ∧
      1 ≤ arcBudget N ∧ arcBudget N ≤ T ∧ (M : ℝ) ≤ T ∧ (M : ℝ)^k ≤ T^4 ∧
      M^k ≤ N ∧ T^99 ≤ H N ∧ T^24 ≤ Real.sqrt j ∧ (j : ℝ) ≤ T^50 ∧
      ((N / H N + 1 : ℕ) : ℝ) * (H N : ℝ) ≤ 2 * N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_height, longDepth_bounds, scale_tendsto.eventually_ge_atTop 2,
    ht.eventually_ge_atTop 1000000, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hsmall]
    with N hheight hd hT hlarge hlog
  let T := arcScale N
  let j := arcWidth N
  let M := longCut N
  let k := longDepth N
  obtain ⟨hh, hn, _⟩ := hheight
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN : (0 : ℝ) < N := zero_lt_one.trans_le hn'
  have hl : 1 ≤ Real.log N := by linarith
  have hl' : 0 ≤ Real.log N := zero_le_one.trans hl
  have hT0 : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 2).trans hT
  have hlogT : Real.log N ≤ T := by
    unfold T arcScale
    simpa only [Real.norm_of_nonneg hl', one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hN.le (1/1000 : ℝ))] using hlog
  have hroot : Real.sqrt (Real.log N) ≤ 1 / 1000 * Real.log N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hlarge hl']
  have hExp : Real.exp (Real.sqrt (Real.log N)) ≤ T := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (by linarith : 0 < T)).mp
    rw [Real.log_exp, show T = (N : ℝ)^(1/1000 : ℝ) from rfl, Real.log_rpow hN]
    exact hroot
  have hB : arcBudget N ≤ T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hExp
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hM : (M : ℝ) ≤ T := by
    refine (Nat.floor_le (Real.exp_pos _).le).trans (le_trans (Real.exp_le_exp.mpr ?_) hExp)
    linarith [Real.sqrt_nonneg (Real.log N)]
  have hmk : (M : ℝ)^k ≤ (N : ℝ)^(1/300 : ℝ) := hd.1
  have ht50 : T ^ 50 = (N : ℝ)^(1/20 : ℝ) := by
    unfold T arcScale
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have ht100 : T ^ 100 = (N : ℝ)^(1/10 : ℝ) := by
    unfold T arcScale
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hj : (j : ℝ) ≤ (N : ℝ)^(1/20 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hN.le _)
  have hjN : (j : ℝ) ≤ N := hj.trans (Real.rpow_le_self_of_one_le hn' (by norm_num))
  refine ⟨hn, Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hn' (by norm_num)),
    by exact_mod_cast hjN, hl, hlogT, Real.one_le_exp (by positivity), hB, hM, ?_, ?_,
    ?_, ?_, hj.trans_eq ht50.symm, ?_⟩
  · refine hmk.trans ?_
    unfold arcScale
    rw [← Real.rpow_mul_natCast hN.le]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  · exact_mod_cast hmk.trans (Real.rpow_le_self_of_one_le hn' (by norm_num))
  · have h := scale_floor hT 99 100 (by norm_num)
    rw [ht100] at h
    exact h
  · have h := scale_floor hT 48 50 (by norm_num)
    rw [ht50] at h
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul]
    exact h
  · have h : (N / H N + 1) * H N ≤ 2 * N := by
      rw [add_mul, one_mul]
      have := Nat.div_mul_le_self N (H N)
      omega
    exact_mod_cast h

end
end BilateralAnchor

namespace BilateralAnchor
noncomputable section

lemma pay_packet {T V N H D Q X j C : ℝ}
    (ht : 1000 ≤ T) (hn : H ≤ N) (hh : T^99 ≤ H)
    (hd : 0 ≤ D) (hd' : D ≤ T^4)
    (hq : 0 ≤ Q) (hqn : Q * H ≤ 2 * N)
    (hx : 1 ≤ X) (hx' : X ≤ T) (hj : 0 < j) (hj' : j ≤ T^50)
    (hs : T^24 ≤ Real.sqrt j) (hc : 130 * Real.sqrt C ≤ T)
    (_hv : 1 ≤ V) (hv' : V ≤ T) :
    V * (D + 65 * H * (T^8 / H)) *
        (D^2 * (130 * Real.sqrt C * N * X^2 / Real.sqrt j) + Q * (2 * j * (X + 1))) ≤ N/16 := by
  have ht' : 1 ≤ T := by linarith
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hn' := hp.trans_le hn
  have h₁ : D + 65 * H * (T^8 / H) ≤ T^9 := by
    rw [show 65 * H * (T^8 / H) = 65 * T^8 by field_simp]
    have hd₁ : D ≤ T^8 := hd'.trans (pow_le_pow_right₀ ht' (by decide))
    nlinarith only [hd₁, mul_le_mul_of_nonneg_right (show 66 ≤ T by linarith)
      (by positivity : 0 ≤ T^8)]
  have h₂ : V * (D + 65 * H * (T^8 / H)) ≤ T^10 := by
    exact (mul_le_mul hv' h₁ (by positivity) (by positivity)).trans_eq (by ring)
  rw [mul_add]
  suffices a : V * (D + 65 * H * (T^8 / H)) *
      (D^2 * (130 * Real.sqrt C * N * X^2 / Real.sqrt j)) ≤ N/32 by
    have b : V * (D + 65 * H * (T^8 / H)) * (Q * (2 * j * (X+1))) ≤ N/32 := by
      calc
        _ ≤ T^10 * (Q * (2 * T^50 * (T + T))) := by gcongr
        _ = Q * (4 * T^61) := by ring
        _ ≤ Q * (H / 64) := by
          apply mul_le_mul_of_nonneg_left _ hq
          have h₃ : T^62 ≤ H := (pow_le_pow_right₀ ht' (by decide : 62 ≤ 99)).trans hh
          have h₄ : 256 * T^61 ≤ T*T^61 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith only [h₃, h₄]
        _ ≤ N/32 := by linarith only [hqn]
    linarith only [a,b]
  calc
    _ ≤ T^10 * ((T^4)^2 * (T * N * T^2 / T^24)) := by gcongr
    _ = N / T^3 := by field_simp
    _ ≤ N/32 := by
      exact div_le_div_of_nonneg_left hn'.le (by norm_num)
        (le_trans (by linarith : (32:ℝ) ≤ T) (le_self_pow₀ ht' (by decide)))

lemma pay_fixed {T V N H D Q M g s : ℝ}
    (ht : 1000 ≤ T) (hn : H ≤ N) (hh : T^99 ≤ H)
    (hd : 1 ≤ D) (hd' : D ≤ T^4)
    (hq : 0 ≤ Q) (hqn : Q * H ≤ 2 * N)
    (hm : 1 ≤ M) (hm' : M ≤ T) (hs : 0 ≤ s) (hs' : s ≤ M)
    (hg : 0 ≤ g) (hg' : V * g ≤ 1/100000) (hv : 1 ≤ V) (hv' : V ≤ T) :
    V * (Q * ((D + 65 * H * (T^8 / H)) * (D * M + g) +
       65 * H * g + D * Real.log D + D * s * (2 / (T^8 / H))) +
       130 * (D * M + 2 * N * g)) ≤ N/4 := by
  have ht' : 1 ≤ T := by linarith
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hn' := hp.trans_le hn
  have hd₁ : D ≤ T^8 := hd'.trans (pow_le_pow_right₀ ht' (by decide))
  have h₁ : D + 65 * H * (T^8 / H) ≤ T^9 := by
    rw [show 65 * H * (T^8 / H) = 65 * T^8 by field_simp]
    nlinarith only [hd₁, mul_le_mul_of_nonneg_right (show 66 ≤ T by linarith)
      (by positivity : 0 ≤ T^8)]
  have hg₁ : g ≤ 1 := by nlinarith only [hg', mul_le_mul_of_nonneg_right hv hg]
  have hdm : D * M ≤ T^5 :=
    (mul_le_mul hd' hm' (by positivity) (by positivity)).trans_eq (by ring)
  have hdm' : D*M + g ≤ T^6 := by
    have hu : 1 ≤ T^5 := one_le_pow₀ ht'
    nlinarith only [hdm,hg₁,hu,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^5)]
  have hleft : V * Q * ((D + 65 * H * (T^8 / H)) * (D * M + g) + D * Real.log D) ≤ N/32 := by
    have hz : 0 ≤ Real.log D := Real.log_nonneg hd
    have hlog : Real.log D ≤ T^4 := by linarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < D),hd']
    calc
      _ ≤ T * Q * (T^9 * T^6 + T^4 * T^4) := by gcongr
      _ = Q * (T^16 + T^9) := by ring
      _ ≤ Q * (H/64) := by
        apply mul_le_mul_of_nonneg_left _ hq
        have h₃ : T^17 ≤ H := (pow_le_pow_right₀ ht' (by decide : 17 ≤ 99)).trans hh
        linarith only [h₃, pow_le_pow_right₀ ht' (by decide : 9 ≤ 16), (by positivity : 0 ≤ T^16),
          mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ T^16)]
      _ ≤ _ := by linarith only [hqn]
  have hright : V * Q * (D * s * (2 / (T^8 / H))) ≤ N/32 := by
    calc
      _ ≤ T * Q * (T^4 * T * (2 / (T^8 / H))) := by
        have := hs'.trans hm'
        gcongr
      _ = 2 * (Q*H) / T^2 := by field_simp
      _ ≤ 2 * (2*N) / 128 := by
        have ht₂ : 128 ≤ T^2 := by nlinarith only [ht]
        gcongr
      _ = _ := by ring
  have hconst : V * (130 * (D*M)) ≤ N/32 := by
    calc
      _ ≤ T * (130 * T^5) := by gcongr
      _ ≤ N/32 := by
        have h₃ : T^8 ≤ N := (pow_le_pow_right₀ ht' (by decide : 8 ≤ 99)).trans (hh.trans hn)
        linarith only [h₃, mul_le_mul_of_nonneg_right (show 4160 ≤ T^2 by nlinarith)
          (by positivity : 0 ≤ T^6)]
  have herr : V * (Q * (65 * H * g) + 130 * (2 * N * g)) ≤ N/32 := by
    linarith only [mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ Q*H),
      mul_le_mul_of_nonneg_left hg' hn'.le, hqn, hn'.le]
  linarith only [hleft,hright,hconst,herr,hn'.le]

end
end BilateralAnchor

open Filter Finset
namespace BilateralAnchor
noncomputable section

/-- Cost of all the terms other than prime sums at nonresonant frequencies. -/
def overhead (N H M D Q X C j s g δ : ℝ) : ℝ :=
  (D + 65 * H * δ) *
    (D^2 * (130 * Real.sqrt C * N * X^2 / Real.sqrt j) + Q * (2 * j * (X+1))) +
  (Q * ((D + 65 * H * δ) * (D*M + g) + 65*H*g + D*Real.log D + D*s*(2/δ)) +
     130 * (D*M + 2*N*g))

set_option maxHeartbeats 1000000 in
theorem block_minor_bound (N L M k j : ℕ) [NeZero L] (hL : 25 * H N < L)
    (hu : L ≤ 50 * H N) (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (he : Even N)
    (hM : 3 ≤ M) (hD : M^k ≤ N) (hj : 1 ≤ j) (hj' : j ≤ N)
    (C : ℝ) (hc : 0 < C) (hms : WindowMS C) (δ : ℝ) (hδ : 0 < δ)
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hf : ∀ t ∈ range (N / H N + 1), ∀ r : ZMod L, Far M k r δ →
      ∀ a b, Icc a b ⊆ windows N L t → ‖arcSum r w a b‖ ≤ F t) :
    primeDFT N M L ≤ (∑ t ∈ range (N / H N + 1), F t) +
      overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N) C j
        (scaleM M) ((M : ℝ)^3 / 2^k) δ := by
  let D := M^k
  let Q := N / H N + 1
  let g := (M : ℝ)^3 / 2^k
  let e := fun n => |roughWeight M n - truncWeight M k n|
  let A := (D : ℝ) + 65 * H N * δ
  let G := fun t => A * (apCost N L D j t + (D : ℝ) * M + g) +
      65 * H N * g + (∑ n ∈ windows N L t, e n) + D * Real.log D
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hd)
  have hA : 0 ≤ A := by unfold A; positivity
  have hG (t) : 0 ≤ G t := by
    have := apCost_nonneg N L D j t
    have hg : 0 ≤ g := by unfold g; positivity
    have he' : 0 ≤ ∑ n ∈ windows N L t, e n := sum_nonneg fun _ _ => abs_nonneg _
    unfold G
    positivity
  have hs := split_arcs N L M k hL hu hn hh he hM δ hδ F G hF hG hf
    (fun t _ r hr a b hsub => near_block N L M k j t hM (by omega) hh hu hj r δ hδ hr a b hsub)
  have hap := sum_apCost N L D j hu hh (by omega) hD hj hj' C hc hms
  have hw := sum_windows N L hu hh e (fun _ => abs_nonneg _)
  have ht : ∑ n ∈ Icc 0 N, e n ≤ (D : ℝ) * M + 2 * N * g := by
    refine (trunc_closed M k N hM).trans_eq ?_
    unfold D g
    push_cast
    ring
  have hid : ∑ t ∈ range Q, G t =
      A * (∑ t ∈ range Q, apCost N L D j t) +
      (Q : ℝ) * (A * ((D : ℝ) * M + g) + 65 * H N * g + D * Real.log D) +
      ∑ t ∈ range Q, ∑ n ∈ windows N L t, e n := by
    unfold G
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  refine hs.trans ?_
  unfold overhead
  rw [hid]
  change (∑ t ∈ range Q, F t) + _ + (Q : ℝ) * ((M : ℝ)^k * scaleM M * (2/δ)) +
      65 * ∑ n ∈ Icc 0 N, e n ≤ _
  have hD' : (M : ℝ)^k = D := by unfold D; push_cast; rfl
  rw [hD']
  dsimp only [Q,D,e,A,g] at *
  linarith only [mul_le_mul_of_nonneg_left hap hA, hw, ht]

def arcRadius (N : ℕ) : ℝ := (arcScale N)^8 / H N

theorem overhead_small (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let M := longCut N
      let k := longDepth N
      arcBudget N * overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N)
        C (arcWidth N) (scaleM M) ((M : ℝ)^3 / 2^k) (arcRadius N) ≤ (N : ℝ) / 2 := by
  filter_upwards [eventually_height, longCut_size, longDepth_bounds, scale_bounds,
    scale_tendsto.eventually_ge_atTop 1000, scale_tendsto.eventually_ge_atTop (130 * Real.sqrt C)]
    with N hn hs hl hb ht hc
  let T := arcScale N
  let M := longCut N
  let k := longDepth N
  let j := arcWidth N
  let D := M^k
  obtain ⟨_, hj, _, hx, hx', hv, hv', hm', hd', _, hh, hs', hj', hqn⟩ := hb
  have hm : 3 ≤ M := hs.1
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from Nat.one_le_pow _ _ (by omega))
  have hd₂ : (D : ℝ) ≤ T^4 := by unfold D; rw [Nat.cast_pow]; exact hd'
  have hhm : (H N : ℝ) ≤ N := by exact_mod_cast (show H N ≤ N by have := hn.1; omega)
  have hmp : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h₁ := pay_packet ht hhm hh (zero_le_one.trans hd) hd₂ (by positivity) hqn hx hx'
    (Nat.cast_pos.mpr hj) hj' hs' hc hv hv'
  have hg : arcBudget N * ((M : ℝ)^3 / 2^k) ≤ 1/100000 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have he : 100000 * (M : ℝ)^3 * arcBudget N ≤ (2 : ℝ)^k := hl.2
    linarith only [he]
  have h₂ := pay_fixed ht hhm hh hd hd₂ (by positivity) hqn hmp hm'
    (zero_le_one.trans (scaleM_bound M hm).1) (scaleM_bound M hm).2 (by positivity) hg hv hv'
  dsimp only [overhead, arcRadius]
  rw [mul_add (arcBudget N), ← mul_assoc (arcBudget N)]
  exact (add_le_add h₁ h₂).trans (by linarith [Nat.cast_nonneg (α := ℝ) N])

end
end BilateralAnchor

open Filter Finset

namespace BilateralAnchor
noncomputable section

/-- The frequencies outside the sieve resonances may be chosen independently
in each interval. The estimate concerns the unmodified prime weight alone. -/
def MinorEstimate : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∃ (L : ℕ) (_ : Fact L.Prime),
    25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ F : ℕ → ℝ, (∀ t, 0 ≤ F t) ∧
        arcBudget N * (∑ t ∈ range (N / H N + 1), F t) ≤ (N : ℝ) / 2 ∧
        ∀ t ∈ range (N / H N + 1), ∀ r : ZMod L,
          Far (longCut N) (longDepth N) r (arcRadius N) →
            ∀ a b, Icc a b ⊆ windows N L t → ‖arcSum r w a b‖ ≤ F t

theorem minor_to_linear {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (hmin : MinorEstimate) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ (L : ℕ) (_ : Fact L.Prime),
      25 * H N < L ∧ L ≤ 50 * H N ∧
      Real.exp ((Real.log N)^(1/4 : ℝ)) * primeDFT N (longCut N) L ≤ N := by
  filter_upwards [hmin, overhead_small C, scale_bounds, longCut_size,
    eventually_height, scale_tendsto.eventually_gt_atTop 0] with N h ho hb hs hh ht
  intro he
  obtain ⟨L, hp, hL, hu, F, hF, htotal, hf⟩ := h he
  obtain ⟨_, hj, hj', _, _, _, _, _, _, hd, _⟩ := hb
  have hδ : 0 < arcRadius N := div_pos (pow_pos ht _) (Nat.cast_pos.mpr hh.2.2)
  have hsum := block_minor_bound N L (longCut N) (longDepth N) (arcWidth N) hL hu
    hh.1 hh.2.2 he hs.1 hd hj hj' C hc hms (arcRadius N) hδ F hF hf
  refine ⟨L, hp, hL, hu, ?_⟩
  refine (mul_le_mul_of_nonneg_left hsum (show 0 ≤ arcBudget N from (Real.exp_pos _).le)).trans ?_
  rw [mul_add]
  exact (add_le_add htotal ho).trans_eq (by ring)

end
end BilateralAnchor
