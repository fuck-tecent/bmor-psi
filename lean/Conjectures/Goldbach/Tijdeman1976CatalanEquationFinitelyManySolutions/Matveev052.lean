import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev018
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev051

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.HalfField -/
section
open Real Finset IntermediateField Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

structure HalfData (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) where
  r : ℕ
  e : Fin r → ι → ℝ
  hr : r ≤ Fintype.card ι
  he : ∀ j, e j ∈ fracMult σ α ℓ
  hspan : ∀ t ∈ fracMult σ α ℓ, ∃ μ : Fin r → ℤ, t = ∑ j, μ j • e j

lemma HalfData.exists (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) : Nonempty (HalfData σ α ℓ) := by
  obtain ⟨r, e, hr, he, hspan⟩ := exists_lat_basis (fracMult σ α ℓ) hN
  exact ⟨⟨r, e, hr, he, hspan⟩⟩

namespace HalfData

variable {σ : K →+* ℂ} {α : ι → K} {ℓ : ι → ℂ} (B : HalfData σ α ℓ)

noncomputable def ω (j : Fin B.r) : ℂ := halfRoot ℓ (B.e j)

noncomputable def ϑ (j : Fin B.r) : K := expPart σ α ℓ (B.he j)

lemma ω_sq (j : Fin B.r) : B.ω j ^ 2 = σ (B.ϑ j) := by
  unfold ω ϑ
  rw [halfRoot_sq, expPart_exp (B.he j)]

noncomputable abbrev halfField : IntermediateField ℚ ℂ := rootField σ B.ω

instance numberField_halfField : NumberField B.halfField :=
  numberField_rootField σ B.ω (by norm_num : (0 : ℕ) < 2) B.ω_sq

lemma finrank_halfField_le : finrank ℚ B.halfField ≤ 2 ^ B.r * finrank ℚ K :=
  finrank_rootField_le_two_pow σ B.ω B.ω_sq

omit [NumberField K] [DecidableEq ι] in
 
lemma halfRoot_sum (μ : Fin B.r → ℤ) :
    halfRoot ℓ (∑ j, μ j • B.e j) = ∏ j, B.ω j ^ μ j := by
  unfold ω halfRoot
  have : ∀ j, Complex.exp ((1 / 2 : ℂ) * ∑ i, (B.e j i : ℂ) * ℓ i) ^ μ j =
      Complex.exp ((μ j : ℂ) * ((1 / 2 : ℂ) * ∑ i, (B.e j i : ℂ) * ℓ i)) := by
    intro j; rw [← Complex.exp_int_mul]
  simp_rw [this]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

theorem exists_half {t : ι → ℝ} (ht : t ∈ fracMult σ α ℓ) :
    ∃ h : B.halfField, (h : ℂ) = halfRoot ℓ t ∧
      h ^ 2 = rootFieldι σ B.ω (expPart σ α ℓ ht) := by
  obtain ⟨μ, hμ⟩ := B.hspan t ht
  refine ⟨∏ j, rootFieldω σ B.ω j ^ μ j, ?_, ?_⟩
  · have : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = ∏ j, B.ω j ^ μ j := by
      rw [show ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) =
        B.halfField.val (∏ j, rootFieldω σ B.ω j ^ μ j) from rfl, map_prod]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [map_zpow₀]; rfl
    rw [this, hμ, B.halfRoot_sum]
  · apply Subtype.ext
    have hc : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = halfRoot ℓ t := by
      have : ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) = ∏ j, B.ω j ^ μ j := by
        rw [show ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) =
          B.halfField.val (∏ j, rootFieldω σ B.ω j ^ μ j) from rfl, map_prod]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [map_zpow₀]; rfl
      rw [this, hμ, B.halfRoot_sum]
    change ((∏ j, rootFieldω σ B.ω j ^ μ j : B.halfField) : ℂ) ^ 2 = σ (expPart σ α ℓ ht)
    rw [hc, halfRoot_sq, expPart_exp ht]

omit [DecidableEq ι] in

theorem log_half {t : ι → ℝ} (ht : t ∈ fracMult σ α ℓ) {h : B.halfField}
    (hsq : h ^ 2 = rootFieldι σ B.ω (expPart σ α ℓ ht)) (w : AbsoluteValue B.halfField ℝ) :
    Real.log (w h) = (1 / 2) * ∑ i, t i * Real.log (w (rootFieldι σ B.ω (α i))) := by
  set v : AbsoluteValue K ℝ := w.comp (rootFieldι σ B.ω).injective
  have hv : ∀ x : K, v x = w (rootFieldι σ B.ω x) := fun x ↦ rfl
  have h1 := expPart_log ht v
  rw [hv, ← hsq, map_pow, Real.log_pow] at h1
  simp only [hv] at h1
  push_cast at h1
  linarith

end HalfData

end Matveev
end

/- Matveev.KummerSplit -/
section
open Real Finset

namespace Matveev

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

omit [NumberField K] in
 
lemma halfRoot_eq_mul (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) (t t' : ι → ℝ)
    (h : (1 / 2 : ℝ) • (t - t') ∈ fracMult σ α ℓ) :
    halfRoot ℓ t = σ (expPart σ α ℓ h) * halfRoot ℓ t' := by
  rw [← expPart_exp h]
  unfold halfRoot
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  push_cast; ring

open Classical in
 
theorem kummer_split (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ) {U : Type*} [Fintype U]
    (t : U → ι → ℝ) (ht : ∀ u, t u ∈ fracMult σ α ℓ) (a : U → K)
    (hrel : ∑ u, σ (a u) * halfRoot ℓ (t u) = 0) :
    ∑ u, (if h : (1 / 2 : ℝ) • t u ∈ fracMult σ α ℓ then a u * expPart σ α ℓ h else 0) = 0 := by
  classical
  set G := fracMult σ α ℓ with hG
  let r : Setoid U :=
    { r := fun u u' ↦ (1 / 2 : ℝ) • (t u - t u') ∈ G
      iseqv := ⟨fun u ↦ by simp only [sub_self, smul_zero]; exact zero_mem G,
        fun {u u'} h ↦ by
          have := neg_mem h; rwa [← smul_neg, neg_sub] at this,
        fun {u u' u''} h h' ↦ by
          have := add_mem h h'; rwa [← smul_add, sub_add_sub_cancel] at this⟩ }
  have hr : ∀ u u', u ≈ u' ↔ (1 / 2 : ℝ) • (t u - t u') ∈ G := fun _ _ ↦ Iff.rfl
  
  have hμ : ∀ u, (1 / 2 : ℝ) • (t u - t (⟦u⟧ : Quotient r).out) ∈ G := fun u ↦
    (hr _ _).mp (Setoid.symm (Quotient.mk_out u))
  set Acoef : Quotient r → K := fun c ↦
    ∑ u ∈ univ.filter (fun u ↦ (⟦u⟧ : Quotient r) = c), a u * expPart σ α ℓ (hμ u) with hAdef
  set β : Quotient r → ℂ := fun c ↦ halfRoot ℓ (t c.out) with hβdef
  
  have hrel' : ∑ c ∈ (univ : Finset (Quotient r)), σ (Acoef c) * β c = 0 := by
    rw [← hrel, ← sum_fiberwise univ (fun u ↦ (⟦u⟧ : Quotient r))]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hAdef, map_sum, sum_mul]
    refine sum_congr rfl fun u hu ↦ ?_
    have hu' : (⟦u⟧ : Quotient r) = c := (mem_filter.mp hu).2
    subst hu'
    rw [map_mul, mul_assoc, ← halfRoot_eq_mul σ α ℓ (t u) _ (hμ u)]
  
  have hK := kummer_sqrt_indep σ β (fun c ↦ halfRoot_ne_zero ℓ _)
    (fun c ↦ ⟨expPart σ α ℓ (ht c.out), by rw [hβdef]; simp only; rw [halfRoot_sq, expPart_exp (ht c.out)]⟩)
    (fun c c' hcc' γ hγ ↦ hcc' (by
      have h := half_mem_of_ratio σ α ℓ (ht c.out) (ht c'.out) hγ
      have := Quotient.sound ((hr _ _).mpr h)
      rwa [Quotient.out_eq, Quotient.out_eq] at this))
    univ Acoef hrel'
  
  by_cases h0 : ∃ u₀, (1 / 2 : ℝ) • t u₀ ∈ G
  · obtain ⟨u₀, hu₀⟩ := h0
    set c₀ : Quotient r := ⟦u₀⟧ with hc₀
    set v := c₀.out with hvdef
    have hv : (1 / 2 : ℝ) • t v ∈ G := by
      have h1 : (1 / 2 : ℝ) • (t v - t u₀) ∈ G := (hr _ _).mp (Quotient.mk_out u₀)
      have := add_mem hu₀ h1
      rwa [← smul_add, add_sub_cancel] at this
    have hiff : ∀ u, (1 / 2 : ℝ) • t u ∈ G ↔ (⟦u⟧ : Quotient r) = c₀ := by
      intro u
      constructor
      · intro hu
        apply Quotient.sound
        rw [hr]
        have := sub_mem hu hu₀
        rwa [← smul_sub] at this
      · intro hu
        have h1 : (1 / 2 : ℝ) • (t u - t u₀) ∈ G := (hr _ _).mp (Quotient.exact hu)
        have := add_mem h1 hu₀
        rwa [← smul_add, sub_add_cancel] at this
    have hA0 := hK c₀ (mem_univ _)
    calc ∑ u, (if h : (1 / 2 : ℝ) • t u ∈ G then a u * expPart σ α ℓ h else 0)
        = ∑ u, (if (⟦u⟧ : Quotient r) = c₀ then
            a u * expPart σ α ℓ (hμ u) * expPart σ α ℓ hv else 0) := by
          refine sum_congr rfl fun u _ ↦ ?_
          by_cases hu : (1 / 2 : ℝ) • t u ∈ G
          · have hu' := (hiff u).mp hu
            rw [dif_pos hu, if_pos hu', mul_assoc]
            congr 1
            apply σ.injective
            rw [map_mul, ← expPart_exp, ← expPart_exp, ← expPart_exp, ← Complex.exp_add]
            congr 1
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ ↦ ?_
            have e : (⟦u⟧ : Quotient r).out = v := by rw [hu']
            rw [e]
            simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            push_cast; ring
          · rw [dif_neg hu, if_neg (fun h ↦ hu ((hiff u).mpr h))]
      _ = Acoef c₀ * expPart σ α ℓ hv := by
          rw [← sum_filter, hAdef, sum_mul]
      _ = 0 := by rw [hA0, zero_mul]
  · push Not at h0
    exact sum_eq_zero fun u _ ↦ by rw [dif_neg (h0 u)]

end Matveev
end
