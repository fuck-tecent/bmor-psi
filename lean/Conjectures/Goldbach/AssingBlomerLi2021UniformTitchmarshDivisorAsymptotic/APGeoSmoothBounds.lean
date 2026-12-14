import Mathlib

/-! Uniform fourth order derivative estimates on compact pieces of open sets. -/
noncomputable section
open Set Finset
namespace TDAP.Geo.Smooth

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U V : Set X} {f g : X → ℂ} {A B Λ : ℝ}

structure Bound (U V : Set X) (f : X → ℂ) (A Λ : ℝ) : Prop where
  smooth : ContDiffOn ℝ 4 f U
  nonneg : 0 ≤ A
  deriv : ∀ x ∈ V, ∀ j : ℕ, j ≤ 4 →
    ‖iteratedFDerivWithin ℝ j f U x‖ ≤ A * Λ ^ j

theorem Bound.mul (hf : Bound U V f A Λ) (hg : Bound U V g B Λ)
    (hu : IsOpen U) (hv : V ⊆ U) (hΛ : 1 ≤ Λ) :
    Bound U V (fun x => f x * g x) (16 * A * B) Λ := by
  have hA := hf.nonneg
  have hB := hg.nonneg
  refine ⟨hf.smooth.mul hg.smooth, by positivity, ?_⟩
  intro x hx n hn
  have hn' : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
  refine (norm_iteratedFDerivWithin_mul_le hf.smooth hg.smooth hu.uniqueDiffOn (hv hx) hn').trans ?_
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ) * (A * B * Λ ^ n) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have ha := hf.deriv x hx i (hi'.trans hn)
      have hb := hg.deriv x hx (n-i) ((Nat.sub_le _ _).trans hn)
      calc
        _ ≤ (n.choose i : ℝ) * (A * Λ ^ i) * (B * Λ ^ (n-i)) := by gcongr
        _ = _ := by
          have hw : Λ ^ i * Λ ^ (n-i) = Λ ^ n := by rw [← pow_add, Nat.add_sub_of_le hi']
          rw [← hw]
          ring
    _ = (2:ℝ)^n * (A * B * Λ ^ n) := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 16 * A * B * Λ ^ n := by
      have h2 : (2:ℝ)^n ≤ 16 := by
        have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
        norm_num at h
        exact h
      rw [show (16:ℝ) * A * B * Λ ^ n = 16 * (A * B * Λ ^ n) by ring]
      gcongr

private theorem finite_bound {f : X → ℝ} (hu : IsOpen U) (hv : V ⊆ U) (hk : IsCompact V)
    (hf : ContDiffOn ℝ 4 f U) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ V, ∀ i : ℕ, i ≤ 4 → ‖iteratedFDerivWithin ℝ i f U x‖ ≤ D := by
  have h : ∀ i : Fin 5, ∃ c : ℝ, ∀ x ∈ V, ‖iteratedFDerivWithin ℝ i.val f U x‖ ≤ c := by
    intro i
    have hi : (i.val : WithTop ℕ∞) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    obtain ⟨c, hc⟩ := hk.bddAbove_image
      ((hf.continuousOn_iteratedFDerivWithin hi hu.uniqueDiffOn).norm.mono hv)
    exact ⟨c, fun x hx => hc (mem_image_of_mem _ hx)⟩
  choose c hc using h
  obtain ⟨D, hD⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 D, le_max_left _ _, ?_⟩
  intro x hx i hi
  exact (hc ⟨i, Nat.lt_succ_iff.mpr hi⟩ x hx).trans
    ((hD (Set.mem_range_self _)).trans (le_max_right _ _))

theorem comp {f : X → ℝ} (hu : IsOpen U) (hv : V ⊆ U) (hk : IsCompact V)
    (hf : ContDiffOn ℝ 4 f U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : ℝ → ℂ} {A Λ : ℝ}, 0 ≤ A → 1 ≤ Λ →
      ContDiff ℝ 4 g → (∀ x : ℝ, ∀ i : ℕ, i ≤ 4 → ‖iteratedDeriv i g x‖ ≤ A * Λ ^ i) →
      Bound U V (g ∘ f) (C * A) Λ := by
  obtain ⟨D, hD, hDf⟩ := finite_bound hu hv hk hf
  refine ⟨24 * D^4, by positivity, ?_⟩
  intro g A Λ hA hΛ hg h
  refine ⟨hg.comp_contDiffOn hf, by positivity, ?_⟩
  intro x hx n hn
  have hn' : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
  have hc : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g univ (f x)‖ ≤ A * Λ ^ n := by
    intro i hi
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (h _ i (hi.trans hn)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hi) hA)
  have hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f U x‖ ≤ D ^ i := by
    intro i hi hin
    exact (hDf x hx i (hin.trans hn)).trans (le_self_pow₀ hD (by omega))
  refine (norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf hn' uniqueDiffOn_univ
    hu.uniqueDiffOn (fun _ _ => mem_univ _) (hv hx) hc hd).trans ?_
  have hfac : (n.factorial : ℝ) ≤ 24 := by
    exact_mod_cast (Nat.factorial_le hn : n.factorial ≤ 24)
  calc
    _ ≤ (24 : ℝ) * (A * Λ ^ n) * D ^ 4 := by gcongr
    _ = _ := by ring

end TDAP.Geo.Smooth
end
