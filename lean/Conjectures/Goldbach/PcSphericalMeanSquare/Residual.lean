import Conjectures.Goldbach.PcSphericalMeanSquare.Spherical

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real Filter PCSphere PCDist

variable {h b d K : ℕ}

theorem norm_late (t : Tune) (grh : SingleN2sSelberg.GRHProp) (hb : 100 ≤ b) :
    ∀ᶠ h : ℕ in atTop, ∀ F, (F = f0 b h ∨ F = f0_w b h) → t.Normal b h F := by
  have hc : 0 < t.κ/8 := by have := t.pos; positivity
  obtain ⟨B,hB,hbound⟩ := endpoint_exp_bound b hb hc
  obtain ⟨H,hH,hfour⟩ := residual_grid_fourier_bound grh b hb
  filter_upwards [eventually_ge_atTop H,absorb B hc] with h hh hbh
  intro F hf
  have hn : 1 ≤ t.norm h := one_le_exp (by have := t.pos; positivity)
  have hn' := zero_lt_one.trans_le hn
  constructor
  · intro x _
    rw [abs_div,abs_of_pos hn',div_le_one hn']
    refine (hbound h x (by omega) F (by rcases hf with he|he <;> simp [he])).trans ?_
    refine (mul_le_mul_of_nonneg_right hbh (exp_pos _).le).trans_eq ?_
    rw [← exp_add,Tune.norm]; congr 1; ring
  · intro j hj
    let X := b^h
    have he : (∑ x ∈ range X, ((F x / t.norm h:ℝ):ℂ) * eFn ((j:ℝ)*x/X)) =
        (∑ x ∈ range X, (F x:ℂ) * eFn ((j:ℝ)*x/X)) / (t.norm h:ℂ) := by
      simp only [sum_div,Complex.ofReal_div,div_mul_eq_mul_div]
    rw [he,← mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn']
    exact (div_le_self (norm_nonneg _) hn).trans (hfour h hh F hf j hj)

structure Inputs (b d h : ℕ) (t : Tune) : Prop where
  big : 4000000 ≤ h
  enough : 2*t.k^2 ≤ h
  early : t.early b d h
  pp : ∀ p, Estimate b h (cellCost (Pc4.inflation b)) (primeF b h p)
  mm : ∀ p, Estimate b h (cellCost (Pc4.inflation b)) (modelF b h p)
  norm : ∀ F, (F = f0 b h ∨ F = f0_w b h) → t.Normal b h F

theorem inputs (grh : SingleN2sSelberg.GRHProp) :
    ∃ t : Tune, ∀ (b d K : ℕ), Cases b d K → ∀ᶠ h : ℕ in atTop, Inputs b d h t := by
  obtain ⟨t,ht⟩ := tune
  refine ⟨t,fun b d K hc => ?_⟩
  have hb := base_large hc
  filter_upwards [eventually_ge_atTop 4000000,eventually_ge_atTop (2*t.k^2),ht b d K hc,
    prime_est grh hb,model_est hb,norm_late t grh hb] with h hh h1 h2 h3 h4 h5
  exact ⟨hh,h1,h2,h3,h4,h5⟩

def resid (b d : ℕ) (σ : Fin h → ℤ) (l : Fin h → ℕ) (e : ℤ) (p : Bool) (r : Fin h → ℕ) :=
  if N_of b d σ l r e = 0 then (0:ℝ)
  else (if p then D_w_of b d σ l r e else D_of b d σ l r e)^2

theorem resid_nn (b d) (σ : Fin h → ℤ) (l e p r) : 0 ≤ resid b d σ l e p r := by
  unfold resid
  split; exact le_rfl; exact sq_nonneg _

def pref (b K : ℕ) (t : Tune) (M : ℝ) :=
  Cfg.cost (cellCost (Pc4.inflation b)) M (Cfg.decay b K t)

theorem pref_pos (b K t) {M} (hm : 0 < M) : 0 < pref b K t M :=
  Cfg.cost_pos _ hm (Cfg.decay_pos ..)

theorem residual_mean {t : Tune} {M : ℝ} (hI : Inputs b d h t)
    (hc : Cases b d K) (hm : 0 < M) (hP : ∃ B, Suitable b d K B ∧ Prices B M)
    {s : ℕ} {J : Finset (Fin h)} {σ : Fin h → ℤ} {l o : Fin h → ℕ} {e : ℤ}
    (hJ : (1-delta)*h ≤ J.card)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (ho : ∀ i, o i ≤ K) (hl : ∀ i, Caps b d K (l i))
    (he : e = -1 ∨ e = 1) (hs : 1 ≤ s) (hj : 2*s ≤ J.card) (p : Bool) :
    mean (shell K J o s) (resid b d σ l e p) ≤
      pref b K t M * exp (-Cfg.decay b K t * s) := by
  obtain ⟨h1,h2,h3⟩ := probability hs hj
  let a : Cfg h := ⟨t.T,b,d,K,J,l,o,(s:ℝ)/J.card,hc,hl,ho,h1,h2⟩
  have hf : t.Normal b h (fun x => primeF b h p x - modelF b h p x) := by
    apply hI.norm
    cases p
    · left
      funext x
      simp [primeF,modelF,weights,f0]
    · right; rfl
  have ha : a.Pay M := ⟨hm,hP⟩
  refine le_trans (le_of_eq (mean_eq ?_)) (a.shell_estimate t rfl hI.early hI.enough hI.big hJ
    hσ he (hI.pp p) (hI.mm p) ha hf hs (by change s ≤ J.card; omega) h3)
  intro r hr
  have hv : r ∈ grid a.mdl.plans := (mem_filter.mp hr).1
  rw [Cfg.lossSq,a.B_box_eq hσ he hv,a.B_box_eq hσ he hv]
  cases p
  · have hpp : primeF b h false = P0 b h := by funext u; simp [primeF,weights]
    have hmm : modelF b h false = M0 b h := by funext u; simp [modelF,weights]
    rw [hpp,hmm]
    rfl
  · rfl

end
end SphMS.SpherePC
