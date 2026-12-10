import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarPrimes
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PrimeMinorMoment

namespace KcSqrtLogFar

open Filter Real Finset KcSqrtLogWeyl KcSqrtLogArcs OAI.Problem337.Vaughan
open scoped Topology

def BlockEstimate (d : ℕ) (κ α : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ (U V : ℕ) (θ : ℝ),
    (N : ℝ)^α ≤ U → (N : ℝ)^α ≤ V →
    offBoxes θ ((N : ℝ)^κ) (2*(N : ℝ)^(κ-d)) →
    ∀ j < Nat.log 2 N + 1,
      ‖typeIIBlock N U V j (fun n => phase (θ*(n : ℝ)^d))‖ ≤ (N : ℝ)^(1-δ)

private theorem log_factor_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 1+log N/log 2 ≤ (N : ℝ)^η := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hv := ((isLittleO_log_rpow_atTop hη).comp_tendsto tendsto_natCast_atTop_atTop).bound
    (c := log 2/2) (by positivity)
  have hlarge := ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hv,hlarge,eventually_ge_atTop 1] with N h hlarge hN
  have hNr : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  change ‖log (N : ℝ)‖ ≤ _*‖(N : ℝ)^η‖ at h
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hNr),Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (by positivity) _)] at h
  have hl : log (N : ℝ) / log 2 ≤ (N : ℝ)^η/2 := (div_le_iff₀ h₂).mpr (by linarith)
  change 2 ≤ (N : ℝ)^η at hlarge
  linarith

theorem prime_log_initial_saving {d : ℕ} (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hblocks : ∀ α : ℝ, 0 < α → α ≤ 1 → BlockEstimate d κ α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ᶠ N : ℕ in atTop, ∀ θ : ℝ,
      offBoxes θ ((N : ℝ)^κ) (2*(N : ℝ)^(κ-d)) →
      ‖primeLogSum N (fun n => phase (θ*(n : ℝ)^d))‖ ≤ (N : ℝ)^(1-δ) := by
  obtain ⟨β,σ,hβ,hβ8,hσ,hσ8,hpref⟩ := far_initial d hd κ hκ hκ1
  obtain ⟨τ,hτ,H⟩ := hblocks (β/2) (by linarith) (by linarith)
  let δ := min (τ/4) (σ/2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδτ : δ ≤ τ/4 := min_le_left _ _
  have hδσ : δ ≤ σ/2 := min_le_right _ _
  have hlarge (z : ℝ) (hz : 0 < z) := ((tendsto_rpow_atTop hz).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  refine ⟨δ,hδ,by linarith,?_⟩
  filter_upwards [hpref,H,hlarge (β/2) (by positivity),log_factor_small hδ,
    hlarge δ hδ,eventually_ge_atTop 1] with N hP hB hcut hlog htwo hN θ hfar
  let x : ℝ := N
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hfloor : x^(β/2) ≤ (⌊x^β⌋₊ : ℝ) := by
    have hid : x^β = x^(β/2)*x^(β/2) := by rw [← rpow_add hx0]; congr 1; ring
    have hf := Nat.lt_floor_add_one (x^β)
    change 2 ≤ x^(β/2) at hcut
    nlinarith only [hf,hcut,hid,sq_nonneg (x^(β/2)-1)]
  have hbb := hB _ _ θ hfloor hfloor hfar
  have h := hP θ (x^(1-τ)) (by positivity) hfar hbb
  apply h.trans
  have hs := rpow_le_rpow_of_exponent_le hx (by linarith : 1-σ ≤ 1-2*δ)
  have hl : (1+log x/log 2)*x^(1-τ) ≤ x^(1-2*δ) := by
    calc _ ≤ x^δ*x^(1-τ) := mul_le_mul_of_nonneg_right hlog (by positivity)
         _ ≤ _ := by rw [← rpow_add hx0]; exact rpow_le_rpow_of_exponent_le hx (by linarith)
  calc _ ≤ 2*x^(1-2*δ) := by linarith only [hl,hs]
       _ ≤ x^δ*x^(1-2*δ) := mul_le_mul_of_nonneg_right htwo (by positivity)
       _ = _ := by rw [← rpow_add hx0]; congr 1; ring

private theorem exclude_boxes {Y x ρ κ : ℝ} {d N : ℕ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hY : 1 ≤ Y) (hN : 1 ≤ (N : ℝ)) (hlo : Y/2 ≤ N) (hhi : (N : ℝ) ≤ 2*Y)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hscale : (2 + 4*(2:ℝ)^d)*Y^κ ≤ Y^ρ)
    (hfar : ∀ a q : ℕ, 1 ≤ q → a ≤ 2*q → Y^ρ < psi (Y^d) x a q) :
    offBoxes (2*x) ((N : ℝ)^κ) (2*(N : ℝ)^(κ-d)) := by
  intro q hq hqN j
  by_contra! hnear
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  have hv : 0 ≤ (q : ℝ)*(2*x) := mul_nonneg (by positivity) (by linarith [hx.1])
  have hu : (q : ℝ)*(2*x) ≤ (2*q : ℕ) := by
    push_cast; nlinarith [mul_le_mul_of_nonneg_left hx.2 (q.cast_nonneg (α := ℝ))]
  let a := min j.toNat (2*q)
  have hc : |(q : ℝ)*(2*x)-(a : ℝ)| ≤ |(q : ℝ)*(2*x)-(j : ℝ)| := by
    by_cases hj : j < 0
    · have hzero : a = 0 := by simp [a,Int.toNat_eq_zero.mpr hj.le]
      have hjr : (j : ℝ) < 0 := by exact_mod_cast hj
      rw [hzero,Nat.cast_zero,sub_zero,abs_of_nonneg hv,abs_of_nonneg (by linarith)]
      linarith
    · have hcast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (le_of_not_gt hj)
      by_cases ha : j.toNat ≤ 2*q
      · simp only [a,min_eq_left ha,hcast,le_refl]
      · have hge : (((2*q : ℕ) : ℝ)) ≤ j.toNat := by exact_mod_cast (le_of_not_ge ha)
        rw [hcast] at hge
        rw [show a=2*q from min_eq_right (le_of_not_ge ha),abs_of_nonpos (sub_nonpos.mpr hu),
          abs_of_nonpos (sub_nonpos.mpr (hu.trans hge))]
        linarith
  have hnκ : (N : ℝ)^κ ≤ 2*Y^κ := by
    calc _ ≤ (2*Y)^κ := rpow_le_rpow hN0.le hhi hκ.le
         _ = (2:ℝ)^κ*Y^κ := mul_rpow (by norm_num) hY0.le
         _ ≤ _ := mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hκ1).trans_eq (rpow_one 2)) (by positivity)
  have hratio : Y^d*(N : ℝ)^(κ-d) ≤ (2:ℝ)^d*((N : ℝ)^κ) := by
    rw [rpow_sub hN0, rpow_natCast]
    have hpos : 0 < (N : ℝ)^d := pow_pos hN0 _
    rw [mul_div_assoc',div_le_iff₀ hpos]
    have hc' : Y^d ≤ (2*(N : ℝ))^d := pow_le_pow_left₀ hY0.le (by linarith) _
    rw [mul_pow] at hc'
    nlinarith only [mul_le_mul_of_nonneg_right hc' (rpow_nonneg hN0.le κ)]
  have hpsi := hfar a q hq (min_le_right _ _)
  unfold psi at hpsi
  have hp := mul_le_mul_of_nonneg_left (hc.trans hnear) (pow_nonneg hY0.le d)
  have hstep := mul_le_mul_of_nonneg_left hnκ (show 0 ≤ (2:ℝ)^d by positivity)
  nlinarith only [hp,hpsi,hqN,hnκ,hratio,hstep,hscale]

theorem prime_sum_far {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hblocks : ∀ α : ℝ, 0 < α → α ≤ 1 → BlockEstimate d (ρ/2) α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc (0:ℝ) 1,
      (∀ a q : ℕ, 1 ≤ q → a ≤ 2*q → Y^ρ < psi (Y^d) x a q) →
      ‖primeSum Y d x‖ ≤ 8*(Y/log Y)*Y^(-δ) := by
  let κ := ρ/2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκ1 : κ ≤ 1 := by dsimp [κ]; linarith
  obtain ⟨δ,hδ,hδ8,H⟩ := prime_log_initial_saving hd hκ hκ1 hblocks
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp H
  refine ⟨δ,hδ,hδ8,?_⟩
  have hev := (tendsto_rpow_atTop hκ).eventually_ge_atTop (2+4*(2:ℝ)^d)
  filter_upwards [hev,eventually_ge_atTop (4:ℝ),
    eventually_ge_atTop (2*((N₀:ℝ)+1))] with Y hC hY hN x hx hfar
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hlog : 0 < log Y := log_pos (by linarith)
  have hscale : (2+4*(2:ℝ)^d)*Y^κ ≤ Y^ρ := by
    calc _ ≤ Y^κ*Y^κ := mul_le_mul_of_nonneg_right hC (by positivity)
         _ = _ := by rw [← rpow_add hY0]; congr 1; dsimp [κ]; ring
  let u := ⌊Y⌋₊
  let v := ⌊2*Y⌋₊
  have huf : Y < (u : ℝ)+1 := Nat.lt_floor_add_one Y
  have hu : 2 ≤ u := Nat.le_floor (by norm_num; linarith)
  have hu0 : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have huv : u ≤ v := Nat.floor_mono (by linarith : Y ≤ 2*Y)
  have hlo : Y/2 ≤ (u : ℝ) := by linarith
  have hhi : (v : ℝ) ≤ 2*Y := Nat.floor_le (by positivity)
  have hstart : N₀ ≤ u := by
    have h' : (N₀ : ℝ) ≤ u := by linarith
    exact_mod_cast h'
  have hpos : 0 ≤ 1-δ := by linarith
  have hp (t : ℕ) (ht : t ∈ Icc u v) :
      ‖primeLogSum t (fun n => phase ((2*x)*(n : ℝ)^d))‖ ≤ (2*Y)^(1-δ) := by
    obtain ⟨hu',hv'⟩ := mem_Icc.mp ht
    have huR : (u : ℝ) ≤ t := by exact_mod_cast hu'
    have hvR : (t : ℝ) ≤ v := by exact_mod_cast hv'
    have hb := exclude_boxes hx hY1 (by linarith : (1:ℝ) ≤ t) (hlo.trans huR) (hvR.trans hhi)
      hκ hκ1 hscale hfar
    exact (hN₀ t (hstart.trans hu') _ hb).trans (rpow_le_rpow (by positivity) (hvR.trans hhi) hpos)
  have hbound := remove_log hu huv (by positivity : 0 ≤ (2*Y)^(1-δ)) _ hp
  have heq : primeSum Y d x = ∑ n ∈ (Ioc u v).filter Nat.Prime, phase ((2*x)*(n:ℝ)^d) := by
    apply sum_congr rfl
    intro n _
    dsimp only [phase]
    congr 2
    push_cast
    ring
  rw [heq]
  have hulog : log Y/2 ≤ log (u : ℝ) := by
    have hyu : Y ≤ (u : ℝ)^2 := by nlinarith [show (2:ℝ) ≤ u by exact_mod_cast hu]
    have h' := log_le_log hY0 hyu
    rw [log_pow] at h'
    norm_num at h'
    linarith
  have hpow : (2*Y)^(1-δ) ≤ 2*Y^(1-δ) := by
    rw [mul_rpow (by norm_num) hY0.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1-δ ≤ 1)).trans_eq (rpow_one _)
  calc
    _ ≤ 2*(2*Y)^(1-δ)/log (u : ℝ) := hbound
    _ ≤ (2*(2*Y^(1-δ)))/(log Y/2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity) hulog
    _ = _ := by rw [rpow_sub hY0,rpow_one,rpow_neg hY0.le]; ring

end KcSqrtLogFar
