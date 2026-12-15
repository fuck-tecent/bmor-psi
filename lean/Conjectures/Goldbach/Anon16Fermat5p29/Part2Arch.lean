import Conjectures.Goldbach.Anon16Fermat5p29.Part2Euler
import Conjectures.Erdos.Beal55SplitPrimeEstimate.StripGrowth

noncomputable section
namespace Fermat529.HalfPlane
open NumberField InfinitePlace Complex Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical

variable {K : Type} [Field K] [NumberField K]

lemma gamma_real {x : ℝ} (hx : 0 < x) :
    logDeriv Complex.Gamma (x : ℂ) = ↑(deriv (Real.log ∘ Real.Gamma) x) := by
  have hr := (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt.hasDerivAt
  have hc := (Complex.hasDerivAt_Gamma_of_re_pos (s := (x:ℂ)) hx).differentiableAt.hasDerivAt
  have hder : deriv Complex.Gamma (x : ℂ) = ↑(deriv Real.Gamma x) := by
    apply hc.comp_ofReal.unique
    simpa only [Complex.Gamma_ofReal] using hr.ofReal_comp
  rw [logDeriv_apply,hder,Complex.Gamma_ofReal,Function.comp_def,
    (hr.log (Real.Gamma_pos_of_pos hx).ne').deriv,ofReal_div]

lemma power_log {a : ℝ} (ha : 0 < a) {f : ℂ → ℂ} {d z : ℂ}
    (hd : HasDerivAt f d z) :
    logDeriv (fun w => (a:ℂ) ^ f w) z = (Real.log a:ℂ) * d := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [logDeriv_apply, (hd.const_cpow (Or.inl hn)).deriv, ofReal_log ha.le,
    div_eq_iff (Complex.cpow_ne_zero_iff.mpr (Or.inl hn))]
  ring

set_option maxHeartbeats 800000 in
lemma gammaR_real {x : ℝ} (hx : 0 < x) :
    logDeriv Complex.Gammaℝ (x:ℂ) =
      ↑((deriv (Real.log ∘ Real.Gamma) (x/2) - Real.log π)/2) := by
  have hd : HasDerivAt (fun z : ℂ => -z/2) (-1/2) (x:ℂ) := (hasDerivAt_id' (x:ℂ)).neg.div_const 2
  have he := (hasDerivAt_id' (x:ℂ)).div_const 2
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha := Complex.hasDerivAt_Gamma_of_re_pos (s:=(x:ℂ)/2) (by simp; positivity)
  have hg : Complex.Gamma ((x:ℂ)/2) ≠ 0 := by
    rw [← ofReal_ofNat (n:=2), ← ofReal_div, Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold Complex.Gammaℝ
  rw [logDeriv_fun_mul (f := fun s : ℂ => (π:ℂ) ^ (-s/2)) (g := fun s => Complex.Gamma (s/2)) (x:ℂ) (cpow_ne_zero_iff.mpr (Or.inl hp)) hg
    (hd.const_cpow (Or.inl hp)).differentiableAt (DifferentiableAt.comp (f := fun s : ℂ => s/2) (g := Complex.Gamma) (x:ℂ) ha.differentiableAt he.differentiableAt),
    power_log Real.pi_pos hd, logDeriv_fun_comp (f := Complex.Gamma) (g := fun s : ℂ => s/2) ha.differentiableAt he.differentiableAt,
    he.deriv, ← ofReal_ofNat (n:=2), ← ofReal_div, gamma_real (by positivity)]
  push_cast
  ring

lemma gammaC_real {x : ℝ} (hx : 0 < x) :
    logDeriv Complex.Gammaℂ (x:ℂ) =
      ↑(deriv (Real.log ∘ Real.Gamma) x - Real.log (2*π)) := by
  have hd : HasDerivAt (fun z : ℂ => -z) (-1) (x:ℂ) := (hasDerivAt_id' (x:ℂ)).neg
  have hp : ((↑(2*π:ℝ)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have ha := Complex.hasDerivAt_Gamma_of_re_pos (s:=(x:ℂ)) hx
  have hg : Complex.Gamma (x:ℂ) ≠ 0 := by
    rw [Gamma_ofReal]
    exact ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
  unfold Complex.Gammaℂ
  simp only [mul_assoc, ← ofReal_ofNat (n:=2), ← ofReal_mul]
  rw [logDeriv_const_mul _ _ (by norm_num),
    logDeriv_fun_mul (f := fun s : ℂ => ((↑(2*π:ℝ)):ℂ) ^ (-s)) (g := Complex.Gamma) (x:ℂ) (cpow_ne_zero_iff.mpr (Or.inl hp)) hg
      (hd.const_cpow (Or.inl hp)).differentiableAt ha.differentiableAt,
    power_log (by positivity) hd, gamma_real hx, ofReal_sub]
  ring

def archTerm (w : InfinitePlace K) (x : ℝ) : ℝ :=
  if w.IsReal then (deriv (Real.log ∘ Real.Gamma) (x/2) - Real.log π)/2
  else deriv (Real.log ∘ Real.Gamma) x - Real.log (2*π)

lemma gammaFactor_real (ψ : CFT.Hecke K) (hp : ∀ w, ψ.parityBit w = 0)
    (w : InfinitePlace K) {x : ℝ} (hx : 0 < x) :
    logDeriv (fun z => (ψ.gammaFactor w z)⁻¹) (x:ℂ) = -↑(archTerm w x) := by
  have hn := ψ.gammaFactor_ne w (s := (x:ℂ)) hx
  have hd : DifferentiableAt ℂ (ψ.gammaFactor w) (x:ℂ) := by
    have hdi : DifferentiableAt ℂ ((ψ.gammaFactor w)⁻¹) (x:ℂ) := ψ.differentiable_gammaFactor_inv w _
    simpa only [inv_inv] using hdi.inv (inv_ne_zero hn)
  rw [logDeriv_fun_comp (differentiableAt_inv hn) hd, logDeriv_inv]
  have he : logDeriv (ψ.gammaFactor w) (x:ℂ) = ↑(archTerm w x) := by
    unfold CFT.Hecke.gammaFactor archTerm
    by_cases h : w.IsReal
    · simp only [ite_eq_left h, hp, Nat.cast_zero, add_zero, gammaR_real hx]
    · simp only [ite_eq_right h]
      rw [logDeriv_const_mul _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero),gammaC_real hx]
  rw [← he,logDeriv_apply]
  ring

lemma invArch_log (ψ : CFT.Hecke K) (hp : ∀ w, ψ.parityBit w = 0)
    {x : ℝ} (hx : 0 < x) :
    logDeriv ψ.invArch (x:ℂ) = -↑(∑ w : InfinitePlace K, archTerm w x) := by
  unfold CFT.Hecke.invArch
  rw [logDeriv_fun_prod (f := fun w z => (ψ.gammaFactor w z)⁻¹)
    (fun w _ => inv_ne_zero (ψ.gammaFactor_ne w (s:=(x:ℂ)) hx))
    (fun w _ => ψ.differentiable_gammaFactor_inv w _)]
  simp only [gammaFactor_real ψ hp _ hx, Finset.sum_neg_distrib, ofReal_sum]

def commonArch (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  Real.log |(discr K:ℝ)| / 2 + 1/x + (∑ w : InfinitePlace K, archTerm w x) + 1/10

lemma commonArch_le : commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 + 10/11 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(1/10) := by
    unfold archTerm
    split
    · have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (11/10/2)/π)
      rw [Real.log_div (by norm_num) Real.pi_ne_zero] at h₁
      have h₂ : (11/10/2:ℝ)/π ≤ 1/2 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      linarith [psi_le (by norm_num : (0:ℝ) < 11/10/2)]
    · have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (11/10)/(2*π))
      rw [Real.log_div (by norm_num) (by positivity)] at h₁
      have h₂ : (11/10:ℝ)/(2*π) ≤ 1/2 :=
        (div_le_iff₀ (by positivity : (0:ℝ) < 2*π)).mpr (by linarith [Real.pi_gt_three])
      linarith [psi_le (by norm_num : (0:ℝ) < 11/10)]
  let w : InfinitePlace K := Classical.arbitrary _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hn : (1:ℝ) ≤ Fintype.card (InfinitePlace K) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨w⟩
  unfold commonArch
  linarith

end Fermat529.HalfPlane
end
