import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part043
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Set Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralProbe Erdos287.BesselTransform
noncomputable section

/-- Cancellation of the exponential Gamma factor by the spectral weight. -/
theorem gamma_cosh_envelope {t : ℝ} (ht : 0 < t) :
    Real.cosh (Real.pi*t)*Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*(2*t)))/(2*t)) ≤
      Real.sqrt (2*Real.pi)/Real.sqrt t := by
  let x := Real.pi*t
  have hx : 0 ≤ x := mul_nonneg Real.pi_pos.le ht.le
  have hcos : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
  have hex : Real.exp (-(Real.pi*(2*t))) = (Real.exp (-x))^2 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [x]; push_cast; ring
  rw [hex]
  have hr : 4*Real.pi*Real.exp (-x)^2/(2*t) = ((2*Real.pi)*Real.exp (-x)^2)/t := by ring
  rw [hr,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Real.exp_pos _).le]
  calc _ ≤ Real.exp x*(Real.sqrt (2*Real.pi)*Real.exp (-x)/Real.sqrt t) := by
            apply mul_le_mul_of_nonneg_right hcos; positivity
       _ = _ := by rw [Real.exp_neg]; field_simp

/-- Algebraic conversion from the two physical asymptotics and a sixth-
derivative budget to the exact soft weight in the level-one large sieve.
Here the central bound changes at 8 times the physical modulation scale. -/
theorem multiplier_cubic_envelope {r Y A : ℝ} (hY : 1 ≤ Y) (hA : 0 ≤ A) (f : ℝ → ℂ)
    (hcenter : tpar r ≤ Y → Real.cosh (Real.pi*tpar r)*‖multOpp f r‖*Y ≤ A)
    (hnear : Y < tpar r → (Real.cosh (Real.pi*tpar r)*‖multOpp f r‖)^2*(tpar r)^5 ≤ A^2)
    (hfar : Y < tpar r → Real.cosh (Real.pi*tpar r)*‖multOpp f r‖*(tpar r)^4 ≤ A*Y^6) :
    ‖multOpp f r‖ ≤ (A/Y)*rho Y r := by
  let L := Real.cosh (Real.pi*tpar r)
  have hL : 0 < L := Real.cosh_pos _
  have h := uniform_cubic_envelope (t:=tpar r) (Real.sqrt_nonneg _) (lt_of_lt_of_le zero_lt_one hY) hA
    (mul_nonneg hL.le (norm_nonneg (multOpp f r))) hcenter hnear hfar
  rw [rho]
  calc ‖multOpp f r‖ ≤ ((A/Y)*wdec Y (tpar r))/L := (le_div_iff₀ hL).2 (by simpa [mul_comm] using h)
       _ = _ := by dsimp [L]; ring
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Complex Set BlueMod.Exc.LeafMellin BlueMod.CRK
open scoped ContDiff
noncomputable section

def logModulation (v u : ℝ) : ℂ := Complex.exp (Complex.I*(v:ℂ)*(Real.exp u:ℂ))

theorem modulation_jets (v u : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (logModulation v) u‖ ≤ (j.factorial:ℝ)*(1+|v| *Real.exp u)^j := by
  have hgc : ContDiff ℝ ∞ (fun y : ℝ => Complex.exp (Complex.I*y)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hfc : ContDiff ℝ ∞ (fun u : ℝ => v*Real.exp u) := contDiff_const.mul Real.contDiff_exp
  have he : logModulation v = (fun y : ℝ => Complex.exp (Complex.I*y)) ∘ (fun u : ℝ => v*Real.exp u) := by
    funext u; dsimp [logModulation]; push_cast; rw [mul_assoc]
  let D := 1+|v| *Real.exp u
  have hD : 1 ≤ D := by dsimp [D]; linarith [mul_nonneg (abs_nonneg v) (Real.exp_pos u).le]
  have hbound := norm_iteratedFDeriv_comp_le (𝕜:=ℝ) (n:=j) (f:=fun u : ℝ => v*Real.exp u)
    hgc hfc (mod_cast le_top) u (C:=(1:ℝ)) (D:=D)
    (fun k _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedDeriv_cexp_mul_real Complex.I (by simp)]
      simp)
    (fun k hk _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul_exp,Real.norm_eq_abs,
        abs_mul,abs_of_pos (Real.exp_pos u)]
      apply le_trans _ (le_self_pow₀ hD (by omega))
      dsimp [D]; linarith)
  rw [he,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa only [mul_one] using hbound

/-- Each of the first six log derivatives of the full modulated window has
at most sixth-order cost in the normalized modulation |v|τ. -/
theorem window_modulation_jets {τ v u M : ℝ} (g : WinTest τ (8*τ)) (hτ : 0 < τ)
    (hx : Real.exp u ≤ 8*τ) (hM : ∀ j ≤ 6, ‖iteratedDeriv j g.profile u‖ ≤ M)
    {j : ℕ} (hj : j ≤ 6) :
    ‖iteratedDeriv j (modulateWindow g v).profile u‖ ≤
       (2:ℝ)^6*(Nat.factorial 6:ℝ)*(1+8*|v*τ|)^6*M := by
  have hd : ContDiff ℝ ∞ (logModulation v) := by
    unfold logModulation
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp)).cexp
  have hpos : 1 ≤ 1+8*|v*τ| := by linarith [abs_nonneg (v*τ)]
  have hA (k : ℕ) (hk : k ≤ j) : ‖iteratedDeriv k (logModulation v) u‖ ≤
      (Nat.factorial 6:ℝ)*(1+8*|v*τ|)^6 := by
    refine (modulation_jets v u k).trans ?_
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact_mod_cast Nat.factorial_le (hk.trans hj)
    · calc (1+|v| *Real.exp u)^k ≤ (1+8*|v*τ|)^k := by
              apply pow_le_pow_left₀ (by positivity)
              rw [abs_mul,abs_of_pos hτ]
              nlinarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg v)]
           _ ≤ _ := pow_le_pow_right₀ hpos (hk.trans hj)
  have h := norm_iteratedDeriv_mul_le' hd g.smooth j u hA (fun i hi => hM i (hi.trans hj))
  exact h.trans (by
    have hM0 := (norm_nonneg _).trans (hM 0 (by decide))
    have hp : (2:ℝ)^j ≤ 2^6 := pow_le_pow_right₀ (by norm_num) hj
    calc _ ≤ (2:ℝ)^6*((Nat.factorial 6:ℝ)*(1+8*|v*τ|)^6)*M := by gcongr
         _ = _ := by ring)
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set MeasureTheory Complex BlueMod.FI BlueMod.CRK BlueMod.Exc.LeafMellin Erdos287.BesselTransform
noncomputable section

theorem modulated_derivative_budget {τ v M : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (g : WinTest τ (8*τ)) (hM : ∀ u ∈ Icc (Real.log τ) (Real.log (8*τ)),
      ∀ j ≤ 6, ‖iteratedDeriv j g.profile u‖ ≤ M) :
    derivativeBudget (smallWindowLogTest hτ hcut (modulateWindow g v)) ≤
      7*(2:ℝ)^6*(Nat.factorial 6:ℝ)*(1+8*|v*τ|)^6*M*Real.log 8 := by
  let m := modulateWindow g v
  let C := (2:ℝ)^6*(Nat.factorial 6:ℝ)*(1+8*|v*τ|)^6*M
  have hab : Real.log τ ≤ Real.log (8*τ) := Real.log_le_log hτ (by linarith)
  have hi (j : ℕ) (hj : j ≤ 6) : (∫ u : ℝ, ‖iteratedDeriv j m.profile u‖) ≤ C*Real.log 8 := by
    have hh := integral_norm_le_of_bound (g:=iteratedDeriv j m.profile) (c:=C) hab
      (fun u hu => window_modulation_jets g hτ (by
        rw [← Real.exp_log (show 0 < 8*τ by positivity)]
        exact Real.exp_le_exp.mpr hu.2) (hM u hu) hj)
      (fun u hu => by
        by_contra hn
        have hsup := m.window_on_tsupport (m.tsupport_iteratedDeriv_subset j (subset_tsupport _ hn))
        apply hu
        constructor
        · simpa using Real.log_le_log hτ hsup.1
        · simpa using Real.log_le_log (Real.exp_pos u) hsup.2)
    rwa [Real.log_mul (by norm_num) hτ.ne',add_sub_cancel_right] at hh
  unfold derivativeBudget
  calc _ ≤ ∑ _j ∈ Finset.range 7,C*Real.log 8 := Finset.sum_le_sum (fun j hj => hi j (by
            have := Finset.mem_range.mp hj; omega))
       _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; dsimp [C]; norm_num; ring
end
end DiAdditiveResearch.Signed
end
