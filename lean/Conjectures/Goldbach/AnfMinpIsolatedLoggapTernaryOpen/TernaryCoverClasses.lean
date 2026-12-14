import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.TernaryCoverScale

namespace Goldbach.IsolatedLoggap

open Filter
open scoped BigOperators Topology

private theorem eventually_log_square_lt_sqrt : ∀ᶠ N : ℕ in atTop,
    12 * Real.log (N : ℝ)^2 + 2 < Real.sqrt (N : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/8 : ℝ))).bound zero_lt_one
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually hlog, hcast.eventually
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).eventually_ge_atTop 16),
    eventually_ge_atTop (2 : ℕ)] with N hlog hz hN
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog₀ := Real.log_nonneg (show 1 ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega))
  change ‖Real.log (N : ℝ)‖ ≤ 1 * ‖(N : ℝ) ^ (1/8 : ℝ)‖ at hlog
  rw [one_mul, Real.norm_of_nonneg hlog₀, Real.norm_of_nonneg (Real.rpow_nonneg hN₀.le _)] at hlog
  have hz₁ : Real.log (N : ℝ)^2 ≤ (N : ℝ)^(1/4 : ℝ) := by
    convert pow_le_pow_left₀ hlog₀ hlog 2 using 1
    rw [pow_two, ← Real.rpow_add hN₀]
    norm_num
  have hz₂ : Real.sqrt (N : ℝ) = ((N : ℝ)^(1/4 : ℝ))^2 := by
    rw [Real.sqrt_eq_rpow, pow_two, ← Real.rpow_add hN₀]
    norm_num
  change 16 ≤ (N : ℝ)^(1/4 : ℝ) at hz
  rw [hz₂]
  nlinarith only [hz₁, hz, sq_nonneg ((N : ℝ)^(1/4 : ℝ) - 16)]

def HasTernaryCoverClasses (K κ : ℝ) : Prop :=
    ∀ᶠ N : ℕ in atTop, Odd N → ∃ (M : ℕ) (a c : ℤ) (r : ℕ) (B : ℝ),
      0 < M ∧ 2 ∣ M ∧ (M : ℝ) ≤ (N : ℝ)^κ ∧
      Int.gcd a M = 1 ∧ Int.gcd c M = 1 ∧ 2*a+c=N ∧
      K * Real.log (N : ℝ) ≤ (r : ℝ) ∧ B + (r : ℝ) ≤ (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ∧
      ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ r → j ≠ 0 →
        (∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ B ∧ p ∣ M ∧ (p : ℤ) ∣ a+j) ∧
        (∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ B ∧ p ∣ M ∧ (p : ℤ) ∣ c+j)


def HasPuncturedDoubleCovers (L : ℝ) (radius : ℝ → ℕ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ N : ℤ, Even N → Real.exp (x/L) ≤ (N : ℝ) →
    (N : ℝ) ≤ Real.exp (L*x) → ∃ (U : Finset ℕ) (b : ℤ),
      (∀ p ∈ U, p.Prime ∧ (p : ℝ) ≤ 2*x^2) ∧
      let W := ∏ p ∈ U, p
      0 < W ∧ Real.log (W : ℝ) ≤ (Real.log 4+3)*x ∧
      Int.gcd b W = 1 ∧ Int.gcd (N-b) W = 1 ∧
      ∀ j : ℤ, -(radius x : ℤ) ≤ j → j ≤ radius x → j ≠ 0 →
        1 < Int.gcd (b+j) W ∧ 1 < Int.gcd (N-b+j) W



theorem eventually_ternary_cover_classes_of_puncture {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hinput : ∀ L : ℝ, 1 ≤ L → ∃ radius : ℝ → ℕ, HasPuncturedDoubleCovers L radius ∧
      ∀ᶠ x : ℝ in atTop, 4*(K*L*x+1) ≤ (radius x : ℝ) ∧ (radius x : ℝ) ≤ x^2) :
    HasTernaryCoverClasses K κ := by
  let C : ℝ := Real.log 4+3
  let L : ℝ := max 1 (2*C/κ)
  have hL₁ : 1 ≤ L := le_max_left ..
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hCL : 2*C ≤ L*κ := (div_le_iff₀ hκ).mp (le_max_right ..)
  let x (N : ℕ) : ℝ := Real.log (2*(N : ℝ))/L
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hxlim : Tendsto x atTop atTop := (Real.tendsto_log_atTop.comp
    (hcast.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_div_const hL
  obtain ⟨radius,hcover,hscale⟩ := hinput L hL₁
  unfold HasTernaryCoverClasses
  filter_upwards [hxlim.eventually hcover, hxlim.eventually_ge_atTop 2, hxlim.eventually hscale,
    eventually_ge_atTop (2 : ℕ), eventually_log_square_lt_sqrt,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop
      (2*(Real.log 2+(κ/2)*Real.log 2)/κ)] with N hcover hx hscale hN hsize hlogN
  intro hNodd
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hx₀ : 0 ≤ x N := by linarith
  have hxlog : L * x N = Real.log (2*(N : ℝ)) := by dsimp [x]; field_simp
  have hlog₂ : Real.log (2*(N : ℝ)) = Real.log 2+Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) hN₀.ne'
  have hxupper : x N ≤ Real.log (2*(N : ℝ)) := by
    rw [← hxlog]
    exact le_mul_of_one_le_left hx₀ hL₁
  have hexp : Real.exp (L * x N) = 2*(N : ℝ) := by rw [hxlog, Real.exp_log (by positivity)]
  have henv : Real.exp (x N / L) ≤ 2*(N : ℝ) := by
    rw [← hexp]
    exact Real.exp_le_exp.mpr ((div_le_self hx₀ hL₁).trans (by rw [hxlog]; exact hxupper))
  let h : ℕ := radius (x N)
  let r : ℕ := h/4
  have hNatodd : Odd (N : ℤ) := by exact_mod_cast hNodd
  obtain ⟨U,b,hU,hW,hWlog,hb,hc,hoff⟩ := hcover (2*(N : ℤ))
    ⟨(N : ℤ), by ring⟩ (by exact_mod_cast henv) (by exact_mod_cast hexp.ge)
  obtain ⟨M,a,c,hM,hMe,hMW,hga,hgc,hsum,hoff⟩ := exists_scaled_ternary_cover hNatodd U h
    (fun p hp => (hU p hp).1) hb hc hoff
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hWpos : 0 < ((∏ p ∈ U, p : ℕ) : ℝ) := by exact_mod_cast hW
  have hMlog : Real.log (M : ℝ) ≤ κ*Real.log (N : ℝ) := calc
    _ ≤ Real.log (2*((∏ p ∈ U, p : ℕ) : ℝ)) := Real.log_le_log hMpos (by exact_mod_cast hMW)
    _ = Real.log 2+Real.log ((∏ p ∈ U, p : ℕ) : ℝ) := Real.log_mul (by norm_num) hWpos.ne'
    _ ≤ Real.log 2+C*x N := add_le_add (le_refl _) hWlog
    _ ≤ κ*Real.log (N : ℝ) := by
      have h₁ := mul_le_mul_of_nonneg_right hCL hx₀
      rw [mul_right_comm L κ, hxlog, hlog₂] at h₁
      have h₂ : 2*(Real.log 2+(κ/2)*Real.log 2) ≤ Real.log (N : ℝ)*κ :=
        (div_le_iff₀ hκ).mp hlogN
      nlinarith only [h₁,h₂]
  have hMbound : (M : ℝ) ≤ (N : ℝ)^κ := by
    rw [Real.rpow_def_of_pos hN₀, mul_comm]
    exact (Real.log_le_iff_le_exp hMpos).mp hMlog
  refine ⟨M,a,c,r,2*(x N)^2,hM,hMe,hMbound,hga,hgc,hsum,?_,?_,?_⟩
  · have h₁ : 4*(K*L*x N+1) ≤ (h : ℝ) := hscale.1
    have h₂ : (h : ℝ) ≤ 4*(r : ℝ)+3 := by
      exact_mod_cast (show h ≤ 4*r+3 by dsimp [r]; omega)
    have h₃ : Real.log (N : ℝ) ≤ L*x N := by
      rw [hxlog,hlog₂]
      exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    nlinarith only [h₁.trans h₂, mul_le_mul_of_nonneg_left h₃ hK.le, hx]
  · have hloglo := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
    have hxlog₂ : x N ≤ 2*Real.log (N : ℝ) := by rw [hlog₂] at hxupper; linarith
    have hrle : (r : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast (show r ≤ h by dsimp [r]; omega)
    have hh : (h : ℝ) ≤ (x N)^2 := hscale.2
    have hsquare := pow_le_pow_left₀ hx₀ hxlog₂ 2
    have hfloor := Nat.lt_floor_add_one (Real.sqrt (N : ℝ))
    nlinarith only [hsize, hh, hrle, hsquare, hfloor]
  · intro j hj h'j hj₀
    obtain ⟨⟨p,hp,hpM,hpa⟩,⟨q,hq,hqM,hqc⟩⟩ := hoff j hj h'j hj₀
    exact ⟨⟨p,(hU p hp).1,(hU p hp).2,hpM,hpa⟩,⟨q,(hU q hq).1,(hU q hq).2,hqM,hqc⟩⟩

end Goldbach.IsolatedLoggap
