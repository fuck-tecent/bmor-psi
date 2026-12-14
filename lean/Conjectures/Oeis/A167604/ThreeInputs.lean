import Conjectures.Oeis.A167604.FinalAxis
/-!
A local derivation of the zeta anchor at 3/2 by reflection at -1/2.
Append after HadamardShift.lean.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
-/

namespace ChuaHad
open Complex Filter Topology
noncomputable section

theorem gammaR_log {s : ℂ} (hs : ∀ n : ℕ, s/2 ≠ -(n:ℂ)) :
    Gammaℝ s ≠ 0 ∧ DifferentiableAt ℂ Gammaℝ s ∧
      logDeriv Gammaℝ s = (G (s/2) - (Real.log Real.pi : ℂ))/2 := by
  let f : ℂ → ℂ := fun x => (Real.pi:ℂ) ^ (-x/2)
  let g : ℂ → ℂ := fun x => Gamma (x/2)
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : f s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  have hg : g s ≠ 0 := Complex.Gamma_ne_zero hs
  have hdf : HasDerivAt f (f s * Complex.log Real.pi * (-1/2)) s :=
    (((hasDerivAt_id' s).neg).div_const 2).const_cpow (Or.inl hp)
  have hdg : HasDerivAt g (deriv Gamma (s/2) * (1/2)) s :=
    (Complex.differentiableAt_Gamma (s/2) hs).hasDerivAt.comp s
        ((hasDerivAt_id' s).div_const 2)
  refine ⟨mul_ne_zero hf hg, (hdf.mul hdg).differentiableAt, ?_⟩
  change logDeriv (f*g) s = _
  rw [logDeriv_mul s hf hg hdf.differentiableAt hdg.differentiableAt,
    logDeriv_apply,logDeriv_apply,hdf.deriv,hdg.deriv,Complex.ofReal_log Real.pi_pos.le]
  change _ = (deriv Gamma (s / 2) / g s - _) / 2
  field_simp
  ring

theorem completed_log {s : ℂ} (hs : ∀ n : ℕ, s/2 ≠ -(n:ℂ)) (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ completedRiemannZeta s ∧
    logDeriv completedRiemannZeta s =
      DZ s + (G (s/2) - (Real.log Real.pi : ℂ))/2 := by
  obtain ⟨hg,hdg,he⟩ := gammaR_log hs
  have h0 : s ≠ 0 := by intro e; apply hs 0; simp [e]
  have heq : riemannZeta * Gammaℝ =ᶠ[𝓝 s] completedRiemannZeta := by
    filter_upwards [eventually_ne_nhds h0,hdg.continuousAt.eventually_ne hg] with t ht ht'
    rw [Pi.mul_apply,riemannZeta_def_of_ne_zero ht,div_mul_cancel₀ _ ht']
  have hd := differentiableAt_riemannZeta h1
  refine ⟨(hd.mul hdg).congr_of_eventuallyEq heq.symm, ?_⟩
  rw [logDeriv_apply,← heq.deriv_eq,← heq.eq_of_nhds,← logDeriv_apply,
    logDeriv_mul s hz hg hd hdg,he]
  rfl

theorem half_neg_gamma (n : ℕ) : (-1/2:ℂ)/2 ≠ -(n:ℂ) := by
  intro hn
  have he := congrArg Complex.re hn
  norm_num at he
  cases n with
  | zero => norm_num at he
  | succ n =>
    push_cast at he
    linarith only [he, Nat.cast_nonneg (α := ℝ) n]

theorem half_pos_gamma (n : ℕ) : (3/2:ℂ)/2 ≠ -(n:ℂ) := by
  intro hn
  have he := congrArg Complex.re hn
  norm_num at he
  linarith only [he, Nat.cast_nonneg (α := ℝ) n]

theorem zeta_neg_ne : riemannZeta (-1/2) ≠ 0 := by
  have h := riemannZeta_ne_zero_of_one_lt_re (s:=3/2) (by norm_num)
  rw [riemannZeta_def_of_ne_zero (by norm_num : (3/2:ℂ) ≠ 0)] at h
  rw [riemannZeta_def_of_ne_zero (by norm_num : (-1/2:ℂ) ≠ 0)]
  apply div_ne_zero _ (gammaR_log half_neg_gamma).1
  rw [show (-1/2:ℂ) = 1 - 3/2 by ring,completedRiemannZeta_one_sub]
  intro e
  simp [e] at h

theorem zeta_reflected :
    DZ (3/2) + DZ (-1/2) =
      -2 - G (3/2/2) + (Real.log Real.pi : ℂ) := by
  have h := riemannZeta_ne_zero_of_one_lt_re (s:=3/2) (by norm_num)
  obtain ⟨_,hx⟩ := completed_log half_pos_gamma (by norm_num) h
  obtain ⟨hd,hy⟩ := completed_log half_neg_gamma (by norm_num) zeta_neg_ne
  have he : completedRiemannZeta ∘ (fun s : ℂ => 1-s) = completedRiemannZeta := by
    funext s
    exact completedRiemannZeta_one_sub s
  have hc : (1 - 3/2 : ℂ) = -1/2 := by norm_num
  have hh := logDeriv_comp (f:=completedRiemannZeta) (g:=fun s : ℂ => 1-s)
    (x:=3/2) (by rw [hc]; exact hd)
    (((hasDerivAt_id' (3/2:ℂ)).const_sub 1).differentiableAt)
  rw [he,hc,((hasDerivAt_id' (3/2:ℂ)).const_sub 1).deriv,hx,hy] at hh
  have hg : G (3/2/2) = G (-1/2/2) - 4 := by
    change Complex.digamma (3/2/2) = Complex.digamma (-1/2/2) - 4
    rw [show (3/2/2:ℂ) = -1/2/2 + 1 by ring,
      Complex.digamma_apply_add_one _ half_neg_gamma]
    norm_num
    ring
  linear_combination hh + hg/2

private theorem centerZ_negative {ρ : ℕ → ℂ} (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) (s : ℂ) (hs : s.re < 0)
    (hi : s.im = 0) : Summable (fun n => centerZ (ρ n) s) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hρ.mul_left ‖s‖)
  intro n
  have hp : ρ n ≠ 0 := by
    intro h
    have hh := hr n
    rw [h] at hh
    norm_num at hh
  have hq : s - ρ n ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,hr] at hs
    norm_num at hs
  have he : centerZ (ρ n) s = s/((s-ρ n)*ρ n) := by
    unfold centerZ
    field_simp
    ring
  have hn : ‖ρ n‖ ≤ ‖s-ρ n‖ := by
    have h : ‖ρ n‖^2 ≤ ‖s-ρ n‖^2 := by
      rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,hr,hi]
      nlinarith
    nlinarith [norm_nonneg (s-ρ n)]
  rw [he,norm_div,norm_mul,Real.rpow_neg (norm_nonneg _)]
  norm_num
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)


theorem centerZ_real {ρ : ℂ} (hr : ρ.re = 1/2) :
    (centerZ ρ (3/2) - centerZ ρ (-1/2)).re = 2 * (1 / (1 + ρ.im^2)) := by
  rw [centerZ,centerZ,add_sub_add_right_eq_sub]
  norm_num [one_div,Complex.inv_re,Complex.normSq_apply,hr]
  ring

theorem zeta_anchor {ρ : ℕ → ℂ} {B : ℂ}
    (h : ZetaFractions ρ B) (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) : ZetaAnchor ρ := by
  have hp := centerZ_summable hr hρ (3/2) (by norm_num) (by norm_num)
  have hn := centerZ_negative hr hρ (-1/2) (by norm_num) (by norm_num)
  have hs := (Complex.hasSum_re (hp.hasSum.sub hn.hasSum)).mul_left (1/2:ℝ)
  have hs' := hs.tsum_eq
  simp_rw [fun n => centerZ_real (hr n), ←mul_assoc, one_div_mul_cancel (by norm_num : (2:ℝ) ≠ 0), one_mul] at hs'
  have he := zeta_fractions h (3/2) (by norm_num)
  have he' := h (-1/2) (by
    intro n h1
    exact half_neg_gamma n (by linear_combination h1 / 2)) (by norm_num) zeta_neg_ne
  have hg : G (3/2/2 + 1) = G (3/2/2) + 4/3 := by
    change Complex.digamma (3/2/2 + 1) = Complex.digamma (3/2/2) + 4/3
    rw [Complex.digamma_apply_add_one _ half_pos_gamma]
    norm_num
  rw [show (-1/2/2 + 1:ℂ) = 3/2/2 by ring] at he'
  have hc :
      (∑' n : ℕ, centerZ (ρ n) (3/2)) - (∑' n : ℕ, centerZ (ρ n) (-1/2)) =
        16/3 + 2*DZ (3/2) + G (3/2/2) - (Real.log Real.pi : ℂ) := by
    linear_combination -he + he' - zeta_reflected + hg / 2
  unfold ZetaAnchor
  rw [hs',hc]
  norm_num
  ring

theorem zeta_zero_row_of_fractions {ρ : ℕ → ℂ} {B : ℂ}
    (h : ZetaFractions ρ B) (hr : ∀ n, (ρ n).re = 1/2)
    (hρ : Summable (fun n => ‖ρ n‖ ^ (-2:ℝ))) :
    Summable (fun n : ℕ => 1 / (1 + (ρ n).im^2)) ∧
      (∑' n : ℕ, 1 / (1 + (ρ n).im^2)) ≤ 8/3 :=
  zeta_zero_row hr hρ (zeta_anchor h hr hρ)


def stripZ : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- Signature of the public Lixiang theorem exists_logDeriv_riemannZeta_partial_fractions.
No implementation of that theorem is imported in this private file. -/
def ZetaOfficial : Prop := ∃ (ρ : ℕ → ℂ) (B : ℂ),
    (∀ n, ρ n ∈ stripZ) ∧
    (∀ R : ℝ, ({n : ℕ | ‖ρ n‖ ≤ R}).Finite) ∧
    (∀ w ∈ stripZ, ({n : ℕ | ρ n = w}).ncard = analyticOrderNatAt riemannZeta w) ∧
    Summable (fun n : ℕ => ‖ρ n‖ ^ (-2:ℝ)) ∧ ZetaFractions ρ B

theorem zeta_of_official (h : ZetaOfficial) (hr : CriticalLine) :
    ∃ ρ : ℕ → ℂ,
      Summable (fun n : ℕ => 1 / (1 + (ρ n).im^2)) ∧
      (∑' n : ℕ, 1 / (1 + (ρ n).im^2)) ≤ 8/3 ∧
      ∀ m : ℕ, Summable (fun j : ℕ => moment m (shift 2 j)) ∧
        Summable (zterm ρ m) ∧
        DZ (1/2 + z m) - DZ (3/2) =
          (∑' n : ℕ, zterm ρ m n) + (∑' j : ℕ, moment m (shift 2 j))
            - moment m (-1/2) := by
  obtain ⟨ρ,B,hz,_,_,hρ,he⟩ := h
  have hh (n : ℕ) : (ρ n).re = 1/2 := by
    have hk : riemannZeta (ρ n) = 0 ∧ 0 < (ρ n).re ∧ (ρ n).re < 1 := hz n
    apply hr 1 (1 : DirichletCharacter ℂ 1) (ρ n) hk.2.1 hk.2.2
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hk.1
  obtain ⟨hs,ht⟩ := zeta_zero_row_of_fractions he hh hρ
  exact ⟨ρ,hs,ht,infinite_zeta he hh hρ⟩


end
end ChuaHad


/- Private. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   The final entry point supplies these three named inputs. -/
namespace ChuaFinal
open ChuaHad

theorem original_of_three (hL : Official) (hZ : ZetaOfficial) (hg : CriticalLine) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  obtain ⟨ρ,B,hz,_,_,hρ,he⟩ := hZ
  have hh (n : ℕ) : (ρ n).re = 1/2 := by
    have hk : riemannZeta (ρ n) = 0 ∧ 0 < (ρ n).re ∧ (ρ n).re < 1 := hz n
    apply hg 1 (1 : DirichletCharacter ℂ 1) (ρ n) hk.2.1 hk.2.2
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact hk.1
  exact ChuaRows.original_of_partial_fractions hL hg he hh hρ (zeta_anchor he hh hρ)

end ChuaFinal
