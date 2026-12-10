import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.RawAssembly
open scoped Topology
open Real Set Filter
open GouInductionError
namespace GouGrowth
noncomputable section

theorem log_power (k:ℕ) {δ:ℝ} (hδ:0<δ):∃C:ℝ,0<C ∧ ∀x:ℝ,1≤x → (1+Real.log x)^k≤C*x^δ := by
  obtain ⟨C,hC,hb⟩:=GouExpEnvelope.power_bound k hδ
  refine ⟨C,hC,?_⟩
  intro x hx
  have hh:=hb (Real.log x) (Real.log_nonneg hx)
  rw [Real.rpow_def_of_pos (by linarith),mul_comm (Real.log x) δ]
  exact hh

theorem elementary {N K:ℝ} (hN:32≤N) (hK:0<K):
    0≤omission N ∧ omission N≤(Real.log 2)⁻¹*(1+Real.log N)^3 ∧
    0≤envelope K N ∧ envelope K N≤K*(Real.log 4+2)*N^(1/2:ℝ)*(1+Real.log N)^3 ∧
    Real.log N*(Real.log N/Real.log 2*Real.log N)≤(Real.log 2)⁻¹*(1+Real.log N)^3 := by
  have hN0:0<N:=by linarith
  have hl:0≤Real.log N:=Real.log_nonneg (by linarith)
  have h20:0≤Real.log (N/20):=Real.log_nonneg (by linarith)
  have h20le:Real.log (N/20)≤Real.log N:=Real.log_le_log (by positivity) (by linarith)
  have h2:0<Real.log 2:=by positivity
  have h4:0≤Real.log 4:=by positivity
  have hL:1≤1+Real.log N:=by linarith
  have hL23:(1+Real.log N)^2≤(1+Real.log N)^3:=pow_le_pow_right₀ hL (by norm_num)
  have hL13:1+Real.log N≤(1+Real.log N)^3:=by simpa using pow_le_pow_right₀ hL (show 1≤3 by omega)
  have hD:omission N≤(Real.log 2)⁻¹*(1+Real.log N)^3:=by
    calc
      _ ≤ (Real.log 2)⁻¹*(1+Real.log N)^2:=by
        unfold omission
        rw [div_eq_mul_inv]
        have hh:Real.log N*(Real.log (N/20)+1)≤(1+Real.log N)^2:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h2.le)]
      _ ≤ _:=mul_le_mul_of_nonneg_left hL23 (by positivity)
  have hE:envelope K N≤K*(Real.log 4+2)*N^(1/2:ℝ)*(1+Real.log N)^3:=by
    unfold envelope
    rw [Real.log_mul (by norm_num) hN0.ne']
    have hh:Real.log 4+Real.log N+2≤(Real.log 4+2)*(1+Real.log N):=by nlinarith
    calc
      _ ≤ K*N^(1/2:ℝ)*((Real.log 4+2)*(1+Real.log N)):=mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ K*N^(1/2:ℝ)*((Real.log 4+2)*(1+Real.log N)^3):=by gcongr
      _ = _:=by ring
  refine ⟨?_,hD,?_,hE,?_⟩
  · unfold omission; positivity
  · have hh:0≤Real.log (4*N):=Real.log_nonneg (by linarith)
    unfold envelope; positivity
  · rw [div_eq_mul_inv]
    have hh:(Real.log N)^3≤(1+Real.log N)^3:=by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr h2.le)]

theorem basic_bounds {δ K:ℝ} (hδ:0<δ) (hK:0<K):∃C:ℝ,1≤C ∧ ∀N:ℕ,32≤N →
    0≤omission N ∧ omission N≤C*(N:ℝ)^δ ∧
    0≤envelope K N ∧ envelope K N≤C*(N:ℝ)^(1/2+δ) ∧
    Real.log N*(Real.log N/Real.log 2*Real.log N)≤C*(N:ℝ)^δ ∧
    (N:ℝ)/(N.totient:ℝ)≤C*(N:ℝ)^δ ∧ (N.divisors.card:ℝ)≤C*(N:ℝ)^δ := by
  obtain ⟨L,hL,hlog⟩:=log_power 3 hδ
  obtain ⟨R,hR,hr⟩:=GouEulerSmall.totient_ratio hδ
  obtain ⟨T,hT,ht⟩:=GouDivisorBound.count_bound hδ
  let a:ℝ:=(Real.log 2)⁻¹*L
  let b:ℝ:=K*(Real.log 4+2)*L
  have ha:0<a:=by dsimp [a]; positivity
  have hb:0<b:=by dsimp [b]; positivity
  let C:=1+a+b+R+T
  have hC:1≤C:=by dsimp [C]; linarith
  have hac:a≤C:=by dsimp [C]; linarith
  have hbc:b≤C:=by dsimp [C]; linarith
  have hRc:R≤C:=by dsimp [C]; linarith
  have hTc:T≤C:=by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro N hN
  have hNR:32≤(N:ℝ):=by exact_mod_cast hN
  have hN0:0<N:=by omega
  obtain ⟨hD0,hD,hE0,hE,hbad⟩:=elementary hNR hK
  have hlogN:=hlog N (by linarith)
  have hDa:omission N≤a*(N:ℝ)^δ:=hD.trans (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hlogN (by positivity : 0≤(Real.log 2)⁻¹)])
  have hEa:envelope K N≤b*(N:ℝ)^(1/2+δ):=by
    calc
      _ ≤ K*(Real.log 4+2)*(N:ℝ)^(1/2:ℝ)*(L*(N:ℝ)^δ):=hE.trans (by gcongr)
      _ = _:=by dsimp [b]; rw [Real.rpow_add (by exact_mod_cast hN0)]; ring
  have hbadA:Real.log N*(Real.log N/Real.log 2*Real.log N)≤a*(N:ℝ)^δ:=hbad.trans (by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left hlogN (by positivity : 0≤(Real.log 2)⁻¹)])
  exact ⟨hD0,hDa.trans (by gcongr),hE0,hEa.trans (by gcongr),hbadA.trans (by gcongr),
    (hr N hN0).trans (by gcongr),(ht N hN0).trans (by gcongr)⟩

end
end GouGrowth
