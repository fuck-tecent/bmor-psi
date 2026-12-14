import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.SiegelLattice
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HeckeDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ShapeBounds

/- Sum the archimedean partition first over generators of each ideal and
then over ideals of a fixed norm. This identifies the continued function
with the original Dirichlet series in its domain of absolute convergence. -/

open NumberField Finset
open scoped ContDiff Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]
variable {ξ : Ideal (𝓞 K) →*₀ ℂ} {d : 𝓞 K} {χ : QChar d}

private lemma tsum_ideal_norm (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (n : ℕ) :
    ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      ξ I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) =
      LSeries.term (qDirCoeff ξ) s n := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) fun I => ?_).trans tsum_zero
    have hI : I.val = 0 := Ideal.absNorm_eq_zero_iff.mp I.property
    rw [hI, map_zero, zero_mul]
  have he : {I : Ideal (𝓞 K) | Ideal.absNorm I = n} =
      (idealLayer K n : Set (Ideal (𝓞 K))) := by
    ext I
    rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_idealLayer]
    refine ⟨fun h => ⟨?_,h⟩, And.right⟩
    rintro rfl
    exact hn (h.symm.trans (map_zero _))
  let f : Ideal (𝓞 K) → ℂ := fun I => ξ I * (Ideal.absNorm I : ℂ) ^ (-s)
  change ∑' I : {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, f I.val = _
  rw [he]
  change ∑' I : ↥(idealLayer K n), f I.val = _
  rw [Finset.tsum_subtype (idealLayer K n) f, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
    ← Complex.cpow_neg, qDirCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [f, (mem_idealLayer.mp hI).2]

variable [IsPrincipalIdealRing (𝓞 K)]

private def unitOrbitEquiv {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K),
    spanI_eq_iff_exists_unit.mpr ⟨u,rfl⟩⟩) (by
      constructor
      · intro u v h
        exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
      · intro z
        obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp z.property
        exact ⟨u, Subtype.ext hu.symm⟩)

/-- In a principal ideal ring, equality of squares of ideals implies equality
by integral closure applied to their generators. -/
lemma ideal_square_injective (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    Function.Injective (fun I : Ideal (𝓞 K) => I ^ 2) := by
  intro I J h
  have he (A : Ideal (𝓞 K)) : Ideal.span {gen A ^ 2} = A ^ 2 := by
    rw [← Ideal.span_singleton_pow]
    exact congrArg (· ^ 2) (spanI_gen A)
  have ha : Associated (gen I ^ 2) (gen J ^ 2) :=
    Ideal.span_singleton_eq_span_singleton.mp ((he I).trans (h.trans (he J).symm))
  have ha' : Associated (gen I) (gen J) := associated_of_dvd_dvd
    ((IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp ha.dvd)
    ((IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp ha.symm.dvd)
  exact (spanI_gen I).symm.trans
    ((Ideal.span_singleton_eq_span_singleton.mpr ha').trans (spanI_gen J))

lemma ideal_quadratic_values (hχ2 : χ ^ 2 = 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (I : Ideal (𝓞 K)) : ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1 := by
  by_cases hI : I = 0
  · exact Or.inl (by rw [hI,map_zero])
  rw [← spanI_gen I, hχξ _ (gen_ne_zero hI)]
  exact MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (qModMk d (gen I))

variable [IsTotallyComplex K]

private lemma tsum_ideal_generators
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {s : ℂ} {g : Arch K → ℂ} (hzero : g 0 = 0)
    (hg : ∀ z : 𝓞 K, z ≠ 0 → g (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ) ^ (-s))
    (I : Ideal (𝓞 K)) :
    ∑' z : {z : 𝓞 K // spanI z = I}, qCharEval χ z.val * g (emb z.val) =
      ξ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  by_cases hI : I = 0
  · subst I
    rw [map_zero, zero_mul]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) fun z => ?_).trans tsum_zero
    rw [spanI_eq_zero.mp z.property, emb_zero, hzero, mul_zero]
  rw [← (unitOrbitEquiv hI).tsum_eq]
  have he (u : (𝓞 K)ˣ) : qCharEval χ (gen I * (u : 𝓞 K)) *
      g (emb (gen I * (u : 𝓞 K))) =
      ξ I * ((shape (emb (u : 𝓞 K) * emb (gen I)) : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)) := by
    have hz := mul_ne_zero (gen_ne_zero hI) u.ne_zero
    have hspan : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u,rfl⟩
    rw [← hχξ _ hz, hg _ hz, ← absNorm_spanI, hspan, emb_mul, mul_comm (emb (gen I))]
  change ∑' u : (𝓞 K)ˣ, qCharEval χ (gen I * (u : 𝓞 K)) * g (emb (gen I * (u : 𝓞 K))) = _
  simp_rw [he]
  rw [tsum_mul_left, tsum_mul_right, ← Complex.ofReal_tsum, (shape_hasSum (gen_ne_zero hI)).tsum_eq,
    Complex.ofReal_one, one_mul]

lemma lattice_sum_eq_LSeries (hd : d ≠ 0)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {s : ℂ} {g : Arch K → ℂ} (hzero : g 0 = 0)
    (hg : ∀ z : 𝓞 K, z ≠ 0 → g (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ) ^ (-s))
    (hsum : Summable (fun z : 𝓞 K => g (emb z))) :
    ∑' z : 𝓞 K, qCharEval χ z * g (emb z) = LSeries (qDirCoeff ξ) s := by
  have hf : Summable (fun z : 𝓞 K => qCharEval χ z * g (emb z)) := by
    refine Summable.of_norm_bounded hsum.norm fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)
  have h₁ := hf.hasSum.tsum_fiberwise spanI
  change HasSum (fun I : Ideal (𝓞 K) => ∑' z : {z : 𝓞 K // spanI z = I},
    qCharEval χ z.val * g (emb z.val)) _ at h₁
  simp_rw [tsum_ideal_generators hχξ hzero hg] at h₁
  have h₂ := h₁.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
    ξ I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) _ at h₂
  simp_rw [tsum_ideal_norm ξ s] at h₂
  exact h₂.tsum_eq.symm

private lemma summable_shapeKernel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun z : 𝓞 K => shapeKernel s (emb z)) := by
  obtain ⟨C,_,hb⟩ := shapeKernel_deriv_bound K 0 ‖s‖
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have hr : -((deg K : ℝ) * s.re) < -(deg K : ℝ) := by nlinarith
  refine Summable.of_norm_bounded ((summable_one_add_norm_emb_rpow K hr).mul_left C) fun z => ?_
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
    hb s (zero_lt_one.trans hs) le_rfl (emb z)

/-- The ideal character induced by a nontrivial finite character has
a Dirichlet series extending holomorphically to the right half-plane. -/
theorem analytic_ideal_character (hd : d ≠ 0) (hχ : χ ≠ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = LSeries (qDirCoeff ξ) s := by
  obtain ⟨Lext,hdiff,he⟩ := analytic_lattice_sum hd hχ shapeKernel
    differentiable_shapeKernel contDiff_shapeKernel (shapeKernel_deriv_compact K)
    (summable_shapeKernel K)
  refine ⟨Lext,hdiff,fun s hs => (he s hs).trans ?_⟩
  exact lattice_sum_eq_LSeries hd hχξ (shapeKernel_zero s) (fun _ => shapeKernel_emb s)
    (summable_shapeKernel K s hs)

end CMGoldNine
end
