import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Points
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Param
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Cov

/-!
Field-level fibre integrals over embeddings of a function field (AR2).
-/

open MeasureTheory
open scoped ENNReal

namespace ArakDeg

noncomputable section

variable {E K : Type} [Field E] [Field K] [Algebra E K]

/-- the value of a transcendental element under an embedding over `σ` is generic -/
theorem br_gen (σ : E →+* ℂ) (t : K) (ht : Transcendental E t) (τ : K →+* ℂ)
    (hτ : τ.comp (algebraMap E K) = σ) : Gen σ (τ t) := by
  intro g hg h0
  apply ht
  refine ⟨g, hg, ?_⟩
  have h1 : τ (Polynomial.aeval t g) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hτ, ← Polynomial.eval_map]
    exact h0
  exact (map_eq_zero_iff τ τ.injective).1 h1

/-- the generic values form a Borel set when `E` is countable -/
theorem br_gen_meas [Countable E] (σ : E →+* ℂ) : MeasurableSet {T : ℂ | Gen σ T} := by
  have : Countable σ.fieldRange := by
    have : Function.Surjective (fun e : E => (⟨σ e, e, rfl⟩ : σ.fieldRange)) := by
      rintro ⟨x, e, rfl⟩; exact ⟨e, rfl⟩
    exact this.countable
  have hc := Algebraic.countable σ.fieldRange ℂ
  have hsub : {T : ℂ | Gen σ T}ᶜ ⊆ {x : ℂ | IsAlgebraic σ.fieldRange x} := by
    intro T hT
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Gen, not_forall] at hT
    obtain ⟨g, hg, hT⟩ := hT
    simp only [not_not] at hT
    refine ⟨g.map σ.rangeRestrictField, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (RingHom.injective _)).2 hg
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      convert hT using 1
      rw [Polynomial.eval_map]
      rfl
  have := (hc.mono hsub).measurableSet.compl
  rwa [compl_compl] at this

/-- the integrand `|∑ c_j R_j|^p`, cut off outside the common domain -/
def brPsi {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℂ × ℂ → ℂ) (W : Fin n → Set (ℂ × ℂ)) (p : ℝ) :
    ℂ × ℂ → ℝ≥0∞ :=
  (⋂ j, W j).indicator fun q => ‖∑ j, c j * R j q‖ₑ ^ p

theorem br_psi_meas {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℂ × ℂ → ℂ) (W : Fin n → Set (ℂ × ℂ))
    (p : ℝ) (hW : ∀ j, IsOpen (W j)) (hR : ∀ j, ContDiffOn ℂ 1 (R j) (W j)) :
    Measurable (brPsi c R W p) := by
  classical
  have ho : IsOpen (⋂ j, W j) := isOpen_iInter_of_finite hW
  have hsum : ContinuousOn (fun q => ∑ j, c j * R j q) (⋂ j, W j) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact continuousOn_const.mul ((hR j).continuousOn.mono (Set.iInter_subset _ j))
  have hf : ContinuousOn (fun q => ‖∑ j, c j * R j q‖ₑ ^ p) (⋂ j, W j) :=
    (ENNReal.continuous_rpow_const.comp continuous_eNorm).comp_continuousOn hsum
  unfold brPsi
  rw [← Set.piecewise_eq_indicator]
  exact hf.measurable_piecewise continuousOn_const ho.measurableSet

/-- rearranging the fibre over `t = T` along `τ ↦ τ y` -/
theorem br_fiber_fst (σ : E →+* ℂ) (t y : K) (S : Set (ℂ × ℂ))
    (hin : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → (τ t, τ y) ∈ S)
    (hsurj : ∀ q ∈ S, ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = q.1 ∧ τ y = q.2)
    (hinj : ∀ τ τ' : K →+* ℂ, τ.comp (algebraMap E K) = σ → τ'.comp (algebraMap E K) = σ →
      τ t = τ' t → τ y = τ' y → τ = τ')
    (g : (K →+* ℂ) → ℝ≥0∞) (Φ : ℂ × ℂ → ℝ≥0∞)
    (hg : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → g τ = Φ (τ t, τ y)) (T : ℂ) :
    ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T}, g τ.1 =
      ∑' Y : {Y : ℂ // (T, Y) ∈ S}, Φ (T, Y) := by
  let e : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T} → {Y : ℂ // (T, Y) ∈ S} :=
    fun τ => ⟨τ.1 y, by have h := hin τ.1 τ.2.1; rwa [τ.2.2] at h⟩
  have hbij : Function.Bijective e := by
    constructor
    · intro τ τ' h
      apply Subtype.ext
      exact hinj τ.1 τ'.1 τ.2.1 τ'.2.1 (by rw [τ.2.2, τ'.2.2]) (congrArg Subtype.val h)
    · rintro ⟨Y, hY⟩
      obtain ⟨τ, h1, h2, h3⟩ := hsurj _ hY
      exact ⟨⟨τ, h1, h2⟩, Subtype.ext h3⟩
  refine (tsum_congr ?_).trans
    ((Equiv.ofBijective e hbij).tsum_eq fun Y : {Y : ℂ // (T, Y) ∈ S} => Φ (T, Y.1))
  intro τ
  rw [hg τ.1 τ.2.1, τ.2.2]
  rfl

/-- rearranging the fibre over `a = z` along `τ ↦ (τ t, τ y)` -/
theorem br_fiber_pt (σ : E →+* ℂ) (t y a : K) (S : Set (ℂ × ℂ)) (Q : ℂ × ℂ → ℂ)
    (hin : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → (τ t, τ y) ∈ S)
    (hsurj : ∀ q ∈ S, ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = q.1 ∧ τ y = q.2)
    (hinj : ∀ τ τ' : K →+* ℂ, τ.comp (algebraMap E K) = σ → τ'.comp (algebraMap E K) = σ →
      τ t = τ' t → τ y = τ' y → τ = τ')
    (hQ : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → Q (τ t, τ y) = τ a)
    (g : (K →+* ℂ) → ℝ≥0∞) (Φ : ℂ × ℂ → ℝ≥0∞)
    (hg : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → g τ = Φ (τ t, τ y)) (z : ℂ) :
    ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ a = z}, g τ.1 =
      ∑' q : {q : ℂ × ℂ // q ∈ S ∧ Q q = z}, Φ q := by
  let e : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ a = z} →
      {q : ℂ × ℂ // q ∈ S ∧ Q q = z} :=
    fun τ => ⟨(τ.1 t, τ.1 y), hin τ.1 τ.2.1, by rw [hQ τ.1 τ.2.1, τ.2.2]⟩
  have hbij : Function.Bijective e := by
    constructor
    · intro τ τ' h
      apply Subtype.ext
      have h' := Prod.mk_inj.1 (congrArg Subtype.val h)
      exact hinj τ.1 τ'.1 τ.2.1 τ'.2.1 h'.1 h'.2
    · rintro ⟨q, hq, hz⟩
      obtain ⟨τ, h1, h2, h3⟩ := hsurj _ hq
      have hq' : (τ t, τ y) = q := Prod.ext h2 h3
      refine ⟨⟨τ, h1, ?_⟩, Subtype.ext hq'⟩
      rw [← hQ τ h1, hq']
      exact hz
  refine (tsum_congr ?_).trans
    ((Equiv.ofBijective e hbij).tsum_eq fun q : {q : ℂ × ℂ // q ∈ S ∧ Q q = z} => Φ q.1)
  intro τ
  rw [hg τ.1 τ.2.1]
  rfl

theorem B_meas [CharZero E] [Countable E] (hK : PluriRank.FFHyp E K) (σ : E →+* ℂ) (t : K)
    (ht : Transcendental E t)
    {n : ℕ} (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ) (hp : 0 ≤ p) :
    Measurable (fun T : ℂ => ∑' τ : {τ : K →+* ℂ // τ.comp (algebraMap E K) = σ ∧ τ t = T},
      lin c s p τ.1) := by
  obtain ⟨y, F, hF, hP1, hP2, hP3, hP4⟩ := param hK σ t ht
  obtain ⟨-, -, hcoord⟩ := coord_of_transcendental hK t ht
  choose v hv using fun j => hcoord (KaehlerDifferential.D E K (s j))
  choose R W hWo hR hRτ using fun j => hP4 (s j) (v j) (hv j)
  set S : Set (ℂ × ℂ) := {q | Gen σ q.1 ∧ F q = 0} with hSdef
  have hS : MeasurableSet S :=
    ((br_gen_meas σ).preimage measurable_fst).inter
      (hF.continuous.measurable (measurableSet_singleton 0))
  have hin : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → (τ t, τ y) ∈ S :=
    fun τ hτ => ⟨br_gen σ t ht τ hτ, (hP1 τ hτ).1⟩
  have hsurj : ∀ q ∈ S, ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = q.1 ∧ τ y = q.2 :=
    fun q hq => hP2 q.1 q.2 hq.1 hq.2
  have hFy : ∀ q ∈ S, fderiv ℂ F q (0, 1) ≠ 0 := by
    intro q hq
    obtain ⟨τ, h1, h2, h3⟩ := hsurj q hq
    have hq' : (τ t, τ y) = q := Prod.ext h2 h3
    rw [← hq']; exact (hP1 τ h1).2
  have hg : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
      lin c s p τ = brPsi c R W p (τ t, τ y) := by
    intro τ hτ
    have hmem : (τ t, τ y) ∈ ⋂ j, W j := Set.mem_iInter.2 fun j => (hRτ j τ hτ).1
    rw [brPsi, Set.indicator_of_mem hmem, lin]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [(hRτ j τ hτ).2.1]
  have heq := br_fiber_fst σ t y S hin hsurj hP3 (lin c s p) (brPsi c R W p) hg
  rw [funext heq]
  exact fiber_measurable F hF S hS (fun q hq => hq.2) hFy _ (br_psi_meas c R W p hWo hR)

theorem B_cov [CharZero E] [Countable E] (hK : PluriRank.FFHyp E K) (σ : E →+* ℂ) (t t' : K)
    (ht : Transcendental E t) (ht' : Transcendental E t') (u : K)
    (hu : KaehlerDifferential.D E K t = u • KaehlerDifferential.D E K t')
    {n : ℕ} (c : Fin n → ℂ) (s : Fin n → K) (p : ℝ) (hp : 0 ≤ p) :
    Igen σ t (lin c s p) = Igen σ t' (fun τ => lin c s p τ * ‖τ u‖ₑ ^ 2) := by
  obtain ⟨y, F, hF, hP1, hP2, hP3, hP4⟩ := param hK σ t ht
  obtain ⟨-, hDt, hcoord⟩ := coord_of_transcendental hK t ht
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hu
    exact hDt hu
  have hv' : KaehlerDifferential.D E K t' = u⁻¹ • KaehlerDifferential.D E K t := by
    rw [hu, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  obtain ⟨R0, W0, hW0o, hR0, hR0τ⟩ := hP4 t' u⁻¹ hv'
  choose v hv using fun j => hcoord (KaehlerDifferential.D E K (s j))
  choose R W hWo hR hRτ using fun j => hP4 (s j) (v j) (hv j)
  set S : Set (ℂ × ℂ) := {q | Gen σ q.1 ∧ F q = 0} with hSdef
  have hS : MeasurableSet S :=
    ((br_gen_meas σ).preimage measurable_fst).inter
      (hF.continuous.measurable (measurableSet_singleton 0))
  have hin : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → (τ t, τ y) ∈ S :=
    fun τ hτ => ⟨br_gen σ t ht τ hτ, (hP1 τ hτ).1⟩
  have hsurj : ∀ q ∈ S, ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ τ t = q.1 ∧ τ y = q.2 :=
    fun q hq => hP2 q.1 q.2 hq.1 hq.2
  have hpt : ∀ q ∈ S, ∃ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ ∧ (τ t, τ y) = q := by
    intro q hq
    obtain ⟨τ, h1, h2, h3⟩ := hsurj q hq
    exact ⟨τ, h1, Prod.ext h2 h3⟩
  have hFy : ∀ q ∈ S, fderiv ℂ F q (0, 1) ≠ 0 := by
    intro q hq
    obtain ⟨τ, h1, rfl⟩ := hpt q hq
    exact (hP1 τ h1).2
  have hSW : S ⊆ W0 := by
    intro q hq
    obtain ⟨τ, h1, rfl⟩ := hpt q hq
    exact (hR0τ τ h1).1
  set Dz : ℂ × ℂ → ℂ := fun q => fderiv ℂ R0 q (1, 0) - fderiv ℂ R0 q (0, 1) *
    fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1) with hDzdef
  have hDzτ : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ → Dz (τ t, τ y) = (τ u)⁻¹ := by
    intro τ hτ
    rw [← map_inv₀]
    exact (hR0τ τ hτ).2.2
  have hJ : ∀ q ∈ S, (Dz q)⁻¹ * (fderiv ℂ R0 q (1, 0) - fderiv ℂ R0 q (0, 1) *
      fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1)) = 1 := by
    intro q hq
    obtain ⟨τ, h1, rfl⟩ := hpt q hq
    apply inv_mul_cancel₀
    show Dz (τ t, τ y) ≠ 0
    rw [hDzτ τ h1]
    exact inv_ne_zero ((map_ne_zero τ).2 hu0)
  have hg : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
      lin c s p τ = brPsi c R W p (τ t, τ y) := by
    intro τ hτ
    have hmem : (τ t, τ y) ∈ ⋂ j, W j := Set.mem_iInter.2 fun j => (hRτ j τ hτ).1
    rw [brPsi, Set.indicator_of_mem hmem, lin]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [(hRτ j τ hτ).2.1]
  have hg' : ∀ τ : K →+* ℂ, τ.comp (algebraMap E K) = σ →
      lin c s p τ * ‖τ u‖ₑ ^ 2 =
        (fun q => brPsi c R W p q * ‖(Dz q)⁻¹‖ₑ ^ 2) (τ t, τ y) := by
    intro τ hτ
    show _ = brPsi c R W p (τ t, τ y) * ‖(Dz (τ t, τ y))⁻¹‖ₑ ^ 2
    rw [hg τ hτ, hDzτ τ hτ, inv_inv]
  have hcov := curve_cov F R0 (fun q => (Dz q)⁻¹) W0 hW0o hF hR0 S hS hSW (fun q hq => hq.2)
    hFy hJ (brPsi c R W p) (br_psi_meas c R W p hWo hR)
  unfold Igen
  rw [funext (br_fiber_fst σ t y S hin hsurj hP3 (lin c s p) (brPsi c R W p) hg),
    funext (br_fiber_pt σ t y t' S R0 hin hsurj hP3 (fun τ hτ => ((hR0τ τ hτ).2.1).symm)
      (fun τ => lin c s p τ * ‖τ u‖ₑ ^ 2) (fun q => brPsi c R W p q * ‖(Dz q)⁻¹‖ₑ ^ 2) hg')]
  exact hcov

end

end ArakDeg
