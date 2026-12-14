import Conjectures.EmberEdisonNumberTheory.OaiElliottFiniteDefect
import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain

namespace EmberElliottDistanceAdaptation

noncomputable def twist (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def distanceSquared
    (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  Finset.sum ((Finset.range (N + 1)).filter Nat.Prime)
    (fun p => (1 - (f p * star (g p)).re) / (p : ℝ))

def uniformlyNonpretentious (f : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (K : ℝ),
    Filter.Eventually (fun N : ℕ => ∀ t : ℝ, |t| ≤ (N : ℝ) →
      K ≤ distanceSquared f (twist q χ t) N) Filter.atTop

theorem primeIcc_eq (N : ℕ) :
    (Finset.Icc 2 N).filter Nat.Prime = (Finset.range (N + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpN⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hpN, hp⟩
  · rintro ⟨hpN, hp⟩
    exact ⟨⟨hp.two_le, Nat.le_of_lt_succ hpN⟩, hp⟩

theorem distanceSquared_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) :
    0 ≤ distanceSquared f (twist q χ t) N := by
  unfold distanceSquared
  refine Finset.sum_nonneg fun p _ => div_nonneg (sub_nonneg.mpr ?_) (Nat.cast_nonneg p)
  refine (Complex.re_le_norm _).trans ?_
  have ht : ‖twist q χ t p‖ ≤ 1 := by
    unfold twist
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact χ.norm_le_one _
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (hf p) (norm_nonneg _) ht

end EmberElliottDistanceAdaptation

open EmberElliottDistanceAdaptation in
theorem Conjectures.EmberEdisonNumberTheory.OaiElliottBinary :
    (by
  classical
  exact
    let mult := fun f : ℕ → ℂ => ∀ m n : ℕ,
      0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n
    let dist := fun (f : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t X : ℝ) =>
      Real.sqrt (Finset.sum ((Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime)
        (fun p => (1 - (f p * star (χ (p : ZMod q) *
          Complex.exp ((t * Real.log (p : ℝ) : ℝ) * Complex.I))).re) / (p : ℝ)))
    let nonpretentious := fun f : ℕ → ℂ =>
      ∀ (q : ℕ), 0 < q → ∀ χ : DirichletCharacter ℂ q,
        Filter.Tendsto (fun N : ℕ => sInf ((fun t : ℝ => dist f q χ t (N : ℝ)) ''
          Set.Icc (-(N : ℝ)) (N : ℝ))) Filter.atTop Filter.atTop
    ∀ (f g : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      mult f → mult g → (nonpretentious f ∨ nonpretentious g) →
      ∀ h₁ h₂ : ℕ, h₁ ≠ h₂ →
        Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
          Finset.sum (Finset.Icc 1 N) (fun n => f (n + h₁) * g (n + h₂)))
          Filter.atTop (nhds 0)) := by
  intro mult dist nonpretentious f g hf hg hmf hmg hnp h₁ h₂ hne
  have adapt (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
      (hnpw : nonpretentious w) : uniformlyNonpretentious w := by
    intro q hq χ K
    have eventuallyLarge := (Filter.tendsto_atTop.1 (hnpw q hq χ)) (Real.sqrt K)
    filter_upwards [eventuallyLarge] with N hN
    intro t ht
    have bounded : BddBelow ((fun r : ℝ => dist w q χ r (N : ℝ)) ''
        Set.Icc (-(N : ℝ)) (N : ℝ)) := by
      refine ⟨0, ?_⟩
      rintro v ⟨r, _, rfl⟩
      exact Real.sqrt_nonneg _
    have ht' : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := abs_le.mp ht
    have hbound : Real.sqrt K ≤ dist w q χ t (N : ℝ) :=
      hN.trans (csInf_le bounded ⟨t, ht', rfl⟩)
    have hdist : dist w q χ t (N : ℝ) =
        Real.sqrt (distanceSquared w (twist q χ t) N) := by
      change Real.sqrt (Finset.sum ((Finset.Icc 2 ⌊(N : ℝ)⌋₊).filter Nat.Prime) _) = _
      rw [Nat.floor_natCast, primeIcc_eq]
      rfl
    rw [hdist] at hbound
    exact (Real.sqrt_le_sqrt_iff (distanceSquared_nonneg χ t hw N)).mp hbound
  have hw : uniformlyNonpretentious f ∨ uniformlyNonpretentious g :=
    hnp.imp (adapt f hf) (adapt g hg)
  have hcorr := Conjectures.EmberEdisonNumberTheory.OaiTwoPointMain.2.1 f g hmf hmg
    (fun n _ => hf n) (fun n _ => hg n) hw h₁ h₂ hne
  simpa only [div_eq_mul_inv, mul_comm] using hcorr
