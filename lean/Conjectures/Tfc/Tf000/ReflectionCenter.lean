import Conjectures.Tfc.Tf000.ReflectionMass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# One common center for the actual reflection symmetries

Claim TfcTf000-F029, the common-center step of the pinned Lemma 2.8 proof.
The mass-balanced coordinate planes are composed as actual Euclidean
reflections. Their finite composition is central inversion. It balances
every plane through that center, so one-sided order yields all the a.e.
centered reflection symmetries. No barycenter, first moment, known center,
pointwise symmetry, or radial representative is assumed.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Classical Topology

namespace TfcTf000.ReflectionCenter

open HalfspacePolarization PolarizationTransform GroundPolarization ReflectionMass

def axis {N : ℕ} (i : Fin N) : Space N := PiLp.single 2 i 1

def flipSubset {N : ℕ} (a : Space N) (s : Finset (Fin N))
    (x : Space N) : Space N := WithLp.toLp 2 (fun i => if i ∈ s then 2 * a i - x i else x i)

def centralInversion {N : ℕ} (a x : Space N) : Space N := (2 : ℝ) • a - x

theorem axis_norm {N : ℕ} (i : Fin N) : ‖axis i‖ = 1 := by
  simp [axis]

theorem inner_axis {N : ℕ} (i : Fin N) (x : Space N) : ⟪axis i, x⟫_ℝ = x i := by
  simpa only [axis, map_one, one_mul] using EuclideanSpace.inner_single_left i (1 : ℝ) x

theorem reflection_axis_apply {N : ℕ} (i : Fin N) (t : ℝ)
    (x : Space N) (j : Fin N) :
    reflection (axis i) t x j = if j = i then 2 * t - x i else x j := by
  rw [reflection_apply (axis_norm i), inner_axis]
  simp only [PiLp.sub_apply, PiLp.smul_apply, axis, PiLp.single_apply, smul_eq_mul]
  split_ifs with h
  · subst j
    ring
  · ring

theorem flipSubset_empty {N : ℕ} (a x : Space N) : flipSubset a ∅ x = x := by
  ext i
  simp [flipSubset, PiLp.toLp_apply]

theorem flipSubset_insert {N : ℕ} (a : Space N) {s : Finset (Fin N)}
    {i : Fin N} (hi : i ∉ s) (x : Space N) :
    flipSubset a (insert i s) x = reflection (axis i) (a i) (flipSubset a s x) := by
  ext j
  rw [reflection_axis_apply]
  by_cases hji : j = i
  · subst j
    simp [flipSubset, PiLp.toLp_apply, hi]
  · simp [flipSubset, PiLp.toLp_apply, hji]

theorem flipSubset_univ {N : ℕ} (a x : Space N) :
    flipSubset a Finset.univ x = centralInversion a x := by
  ext i
  simp [flipSubset, PiLp.toLp_apply, centralInversion, smul_eq_mul]

theorem flipSubset_measurePreserving {N : ℕ} (a : Space N) (s : Finset (Fin N)) :
    MeasurePreserving (flipSubset a s) (lebesgue N) (lebesgue N) := by
  induction s using Finset.induction_on with
  | empty =>
    have hfun : flipSubset a ∅ = id := funext fun x => flipSubset_empty a x
    rw [hfun]
    exact MeasurePreserving.id (lebesgue N)
  | @insert i s hi ih =>
    have hfun : flipSubset a (insert i s) =
        reflection (axis i) (a i) ∘ flipSubset a s :=
      funext fun x => flipSubset_insert a hi x
    rw [hfun]
    exact (reflection_measurePreserving (axis i) (a i)).comp ih

theorem flipSubset_measurableEmbedding {N : ℕ} (a : Space N) (s : Finset (Fin N)) :
    MeasurableEmbedding (flipSubset a s) := by
  induction s using Finset.induction_on with
  | empty =>
    have hfun : flipSubset a ∅ = id := funext fun x => flipSubset_empty a x
    rw [hfun]
    exact MeasurableEmbedding.id
  | @insert i s hi ih =>
    have hfun : flipSubset a (insert i s) =
        reflection (axis i) (a i) ∘ flipSubset a s :=
      funext fun x => flipSubset_insert a hi x
    rw [hfun]
    exact (reflection_measurableEmbedding (axis i) (a i)).comp ih

theorem ae_flipSubset_of_axes {N : ℕ} {g : Profile N} (a : Space N)
    (haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i))
    (s : Finset (Fin N)) : g =ᵐ[lebesgue N] g ∘ flipSubset a s := by
  induction s using Finset.induction_on with
  | empty =>
    exact Eventually.of_forall fun x => by
      change g x = g (flipSubset a ∅ x)
      rw [flipSubset_empty]
  | @insert i s hi ih =>
    have href := (flipSubset_measurePreserving a s).quasiMeasurePreserving.ae (haxes i)
    filter_upwards [ih, href] with x hx hsx
    change g x = g (flipSubset a (insert i s) x)
    rw [flipSubset_insert a hi x]
    exact hx.trans hsx

theorem centralInversion_measurePreserving {N : ℕ} (a : Space N) :
    MeasurePreserving (centralInversion a) (lebesgue N) (lebesgue N) := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact flipSubset_measurePreserving a Finset.univ

theorem centralInversion_measurableEmbedding {N : ℕ} (a : Space N) :
    MeasurableEmbedding (centralInversion a) := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact flipSubset_measurableEmbedding a Finset.univ

theorem ae_centralInversion_of_axes {N : ℕ} {g : Profile N} (a : Space N)
    (haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i)) :
    g =ᵐ[lebesgue N] g ∘ centralInversion a := by
  have hfun : flipSubset a Finset.univ = centralInversion a :=
    funext fun x => flipSubset_univ a x
  rw [← hfun]
  exact ae_flipSubset_of_axes a haxes Finset.univ

theorem centralInversion_height {N : ℕ} (a n x : Space N) :
    ⟪n, centralInversion a x⟫_ℝ = 2 * ⟪n, a⟫_ℝ - ⟪n, x⟫_ℝ := by
  simp only [centralInversion, inner_sub_right, real_inner_smul_right]

theorem centered_plane_balanced_of_centralInversion {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (a : Space N)
    (ha : g =ᵐ[lebesgue N] g ∘ centralInversion a)
    {n : Space N} (hn : ‖n‖ = 1) :
    halfspaceMass g n ⟪n, a⟫_ℝ = (∫ x, g x ∂lebesgue N) / 2 := by
  have hset : side n ⟪n, a⟫_ℝ =ᵐ[lebesgue N]
      centralInversion a ⁻¹' (side n ⟪n, a⟫_ℝ)ᶜ := by
    filter_upwards [ae_height_ne hn ⟪n, a⟫_ℝ] with x hx
    change (⟪n, a⟫_ℝ < ⟪n, x⟫_ℝ) ↔
      (¬ ⟪n, a⟫_ℝ < ⟪n, centralInversion a x⟫_ℝ)
    rw [centralInversion_height]
    constructor
    · intro h hh
      linarith
    · intro h
      have hle : 2 * ⟪n, a⟫_ℝ - ⟪n, x⟫_ℝ ≤ ⟪n, a⟫_ℝ := le_of_not_gt h
      have hxa : ⟪n, a⟫_ℝ ≤ ⟪n, x⟫_ℝ := by linarith
      exact lt_of_le_of_ne hxa (fun heq => hx heq.symm)
  have heq : (∫ x in side n ⟪n, a⟫_ℝ, g x ∂lebesgue N) =
      ∫ x in side n ⟪n, a⟫_ℝ, g (centralInversion a x) ∂lebesgue N :=
    setIntegral_congr_ae (side_measurable n _) (ha.mono fun _ h _ => h)
  have hpull : (∫ x in side n ⟪n, a⟫_ℝ, g (centralInversion a x) ∂lebesgue N) =
      ∫ x in (side n ⟪n, a⟫_ℝ)ᶜ, g x ∂lebesgue N := by
    rw [setIntegral_congr_set hset]
    exact (centralInversion_measurePreserving a).setIntegral_preimage_emb
      (centralInversion_measurableEmbedding a) g ((side n ⟪n, a⟫_ℝ)ᶜ)
  rw [hpull, setIntegral_compl (side_measurable n _) hg] at heq
  change halfspaceMass g n ⟪n, a⟫_ℝ = _
  change halfspaceMass g n ⟪n, a⟫_ℝ =
    (∫ x, g x ∂lebesgue N) - halfspaceMass g n ⟪n, a⟫_ℝ at heq
  linarith

theorem exists_common_reflection_center {N : ℕ} {g : Profile N}
    (hg : Integrable g (lebesgue N)) (hpos : 0 < ∫ x, g x ∂lebesgue N)
    (horder : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ,
      OneSidedOrder (reflection n t) (side n t) g) :
    ∃ a : Space N, ∀ n : Space N, ‖n‖ = 1 →
      g =ᵐ[lebesgue N] g ∘ reflection n ⟪n, a⟫_ℝ := by
  have hplanes : ∀ i : Fin N, ∃ t : ℝ,
      g =ᵐ[lebesgue N] g ∘ reflection (axis i) t := by
    intro i
    obtain ⟨t, ht⟩ := exists_balanced_plane hg hpos (axis_norm i)
    exact ⟨t, ae_reflection_of_balanced_oneSidedOrder hg (axis_norm i) t
      (horder (axis i) (axis_norm i) t) ht⟩
  choose c hc using hplanes
  let a : Space N := WithLp.toLp 2 c
  have haxes : ∀ i : Fin N, g =ᵐ[lebesgue N] g ∘ reflection (axis i) (a i) :=
    fun i => by simpa only [a, PiLp.toLp_apply] using hc i
  have ha := ae_centralInversion_of_axes a haxes
  exact ⟨a, fun n hn => ae_reflection_of_balanced_oneSidedOrder hg hn ⟪n, a⟫_ℝ
    (horder n hn _) (centered_plane_balanced_of_centralInversion hg a ha hn)⟩

theorem original_ground_exists_common_reflection_center {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    ∃ a : Space params.N, ∀ n : Space params.N, ‖n‖ = 1 →
      boundedProfile u =ᵐ[lebesgue params.N]
        boundedProfile u ∘ reflection n ⟪n, a⟫_ℝ :=
  exists_common_reflection_center (boundedProfile_integrable hu.isSolution.1)
    (boundedProfile_integral_pos hu.isSolution.1 hu.isSolution.2.2.1)
    (fun _ hn t => original_ground_bounded_oneSidedOrder hu hn t)

end TfcTf000.ReflectionCenter
