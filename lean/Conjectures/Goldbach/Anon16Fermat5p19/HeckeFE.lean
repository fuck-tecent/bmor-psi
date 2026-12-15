import Mathlib.NumberTheory.LSeries.AbstractFuncEq

namespace Fermat519.Hecke
noncomputable section
open Real Complex Filter Asymptotics Set MeasureTheory

theorem norm_mellin_bound {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (A B : ℝ) : ∃ C : ℝ, ∀ s : ℂ, A ≤ s.re → s.re ≤ B → ‖P.Λ s‖ ≤ C := by
  let G (a t : ℝ) := ‖(t : ℂ)^((a : ℂ) - 1) • P.f t‖
  have hG (a : ℝ) : IntegrableOn (G a) (Ioi 0) :=
    Integrable.norm (hP.hasMellin (a:ℂ)).1
  refine ⟨∫ t in Ioi (0:ℝ), (G A + G B) t, fun s ha hb => ?_⟩
  rw [hP.Λ_eq, mellin]
  refine norm_integral_le_of_norm_le (Integrable.add (hG A) (hG B)) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  change 0 < t at ht
  dsimp only [G, Pi.add_apply]
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ofReal_re]
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_or_gt 1 t with h|h
  · exact le_add_of_nonneg_of_le (rpow_pos_of_pos ht _).le
      (rpow_le_rpow_of_exponent_le h (sub_le_sub hb le_rfl))
  · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge ht h.le
      (sub_le_sub ha le_rfl)) (rpow_pos_of_pos ht _).le

variable {ι : Type*} [Fintype ι]

structure ThetaData (ι : Type*) where
  θ : ι → ℝ → ℂ
  τ : ι ≃ ι
  cont : ∀ i, ContinuousOn (θ i) (Ioi 0)
  decay : ∀ (i : ι) (r : ℝ), (fun x => θ i x - 1) =O[atTop] (· ^ r)
  recur : ∀ (i : ι) (x : ℝ), 0 < x → θ i (1/x) = ↑x * θ (τ i) x

namespace ThetaData

variable (t : ThetaData ι)

def partialPair (i : ι) : WeakFEPair ℂ where
  f := t.θ i
  g := t.θ (t.τ i)
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (t.cont i).locallyIntegrableOn measurableSet_Ioi
  hg_int := (t.cont (t.τ i)).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq x hx := by simpa only [smul_eq_mul, rpow_one, one_mul] using t.recur i x hx
  hf_top := t.decay i
  hg_top := t.decay (t.τ i)

variable (χ : ι → ℂ)
def thetaSum (x : ℝ) : ℂ := ∑ i, χ i * t.θ i x

theorem thetaSum_cont : ContinuousOn (t.thetaSum χ) (Ioi 0) :=
  continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (t.cont i))

theorem thetaSum_sub (hc : ∑ i, χ i = 0) (x : ℝ) :
    t.thetaSum χ x = ∑ i, χ i * (t.θ i x - 1) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hc, sub_zero, thetaSum]

theorem thetaSum_decay (hc : ∑ i, χ i = 0) (r : ℝ) :
    t.thetaSum χ =O[atTop] (· ^ r) := by
  rw [show t.thetaSum χ = ∑ i, (fun x => χ i * (t.θ i x - 1)) by
        funext x; rw [Finset.sum_apply, t.thetaSum_sub χ hc x]]
  exact IsBigO.sum fun i _ => (t.decay i r).const_mul_left (χ i)

variable {ε : ℂ}

theorem thetaSum_recur (hd : ∀ i, χ i = ε * χ (t.τ i)) (x : ℝ) (hx : 0 < x) :
    t.thetaSum χ (1/x) = (ε * ↑x) * t.thetaSum χ x := by
  rw [thetaSum,thetaSum, Finset.mul_sum]
  apply Fintype.sum_equiv t.τ
  intro i
  rw [t.recur i x hx,hd i]
  ring

def pair (hc : ∑ i, χ i = 0) (hn : ε ≠ 0) (hd : ∀ i, χ i = ε * χ (t.τ i)) :
    WeakFEPair ℂ where
  f := t.thetaSum χ
  g := t.thetaSum χ
  k := 1
  ε := ε
  f₀ := 0
  g₀ := 0
  hf_int := (t.thetaSum_cont χ).locallyIntegrableOn measurableSet_Ioi
  hg_int := (t.thetaSum_cont χ).locallyIntegrableOn measurableSet_Ioi
  hk := zero_lt_one
  hε := hn
  h_feq x hx := by simpa only [smul_eq_mul, rpow_one] using t.thetaSum_recur χ hd x hx
  hf_top r := by simp only [sub_zero]; exact t.thetaSum_decay χ hc r
  hg_top r := by simp only [sub_zero]; exact t.thetaSum_decay χ hc r

theorem mellin_sum (hc : ∑ i, χ i = 0) {s : ℂ} (hs : 1 < s.re) :
    mellin (t.thetaSum χ) s = ∑ i, χ i * mellin (fun y => t.θ i y - 1) s := by
  have hI (i : ι) : MellinConvergent (fun y => t.θ i y - 1) s :=
    ((t.partialPair i).hasMellin hs).1
  rw [mellin]
  simp_rw [t.thetaSum_sub χ hc, Finset.smul_sum]
  rw [integral_finsetSum (f := fun (i : ι) (y : ℝ) => (y:ℂ)^(s-1) • (χ i * (t.θ i y - 1))) Finset.univ (fun i _ => (hasMellin_const_smul (hI i) (χ i)).1)]
  exact Finset.sum_congr rfl (fun i _ => (hasMellin_const_smul (hI i) (χ i)).2)

theorem complete (hc : ∑ i, χ i = 0) (hn : ‖ε‖ = 1) (hd : ∀ i, χ i = ε * χ (t.τ i)) :
    ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = ∑ i, χ i * mellin (fun y => t.θ i y - 1) s) ∧
      (∀ s : ℂ, F (1 - s) = ε * F s) ∧
      (∀ s : ℂ, ‖F (1 - s)‖ = ‖F s‖) ∧
      (∀ A B : ℝ, ∃ C : ℝ, ∀ s : ℂ, A ≤ s.re → s.re ≤ B → ‖F s‖ ≤ C) := by
  have hε : ε ≠ 0 := norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)
  let P := t.pair χ hc hε hd
  have hP : IsStrongFEPair P := ⟨rfl,rfl⟩
  have hfe (s : ℂ) : P.Λ (1 - s) = ε * P.Λ s := by
    have h := P.functional_equation s
    rw [show P.k = 1 from rfl, ofReal_one, hP.symm_Λ_eq, show P.g = P.f from rfl,
      ← hP.Λ_eq] at h
    exact h
  refine ⟨P.Λ,hP.differentiable_Λ,?_,hfe,?_,norm_mellin_bound hP⟩
  · intro s hs
    rw [hP.Λ_eq]
    exact t.mellin_sum χ hc hs
  · intro s
    rw [hfe, norm_mul, hn, one_mul]

end ThetaData
end
end Fermat519.Hecke
