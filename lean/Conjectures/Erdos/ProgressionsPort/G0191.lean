import Conjectures.Erdos.ProgressionsPort.G0188

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Dynamics.UnconditionedRootBudgetAbsoluteFamily
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

namespace BooleanCubeKernel

theorem exists_unconditioned_rootBudget_productive_family
    {K X : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (P : K → ℕ) [∀ k, NeZero (P k)]
    (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := K) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive, a + σ / 2 ≤ 𝔼 u : ∀ k, ZMod (P k),
        f (jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
  let W := trimmedSpatialWidths (K := K) B τ N
  let R := spatialTrimMargin τ N
  have hB : 0 ≤ B :=
    (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _) :
      0 ≤ unconditionedResidueSiteBound P).trans hBP
  obtain ⟨_, _, hW, hscale, hwidth, hR, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := K) hB hσ hσ1 N hN
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hσ hσ1).1
  have hsite : Function.Injective (residueBoxIntegerPoint P) := by
    intro u v he
    funext k
    apply ZMod.val_injective
    have hk := congrFun he k
    change ((u k).val : ℤ) = ((v k).val : ℤ) at hk
    exact_mod_cast hk
  have hfit (u : ∀ k, ZMod (P k)) (j : X) : physicalSiteWidth (residueBoxIntegerPoint P u) W j ≤ (R j : ℝ) :=
    spatialTrimMargin_fits hB hτ.le (residueBoxIntegerPoint P u)
      ((residueBoxIntegerPoint_sum_abs_le P u).trans hBP) N j
  obtain ⟨hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_unconditioned_productive_family N R hR (residueBoxIntegerPoint P) hsite i
      (fun _ : X => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _) W hW hscale
      (unconditionedCollisionWidth_pos P hσ) (fun k => hwidth (some k, i)) hfit ha hσ hboundary
      (by simpa only [Nat.cast_one, mul_one] using (unconditionedCollisionWidth_collision P hσ).le)
      f hf hmean
  exact ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩

theorem exists_unconditioned_rootBudget_productive_family_equiv
    {K J X : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (P : J → ℕ) [∀ k, NeZero (P k)] (e : K ≃ J)
    (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := K) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive, a + σ / 2 ≤ 𝔼 u : ∀ k, ZMod (P k),
        f (jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val))) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1, ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val) ∈ integerBox N := by
  let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
  let W := trimmedSpatialWidths (K := K) B τ N
  let R := spatialTrimMargin τ N
  have hB : 0 ≤ B :=
    (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _) :
      0 ≤ unconditionedResidueSiteBound P).trans hBP
  obtain ⟨_, _, hW, hscale, hwidth, hR, hboundary⟩ :=
    unconditionedSpatialWidthBudget (K := K) hB hσ hσ1 N hN
  have hτ : 0 < τ := (unconditionedSpatialTrimFraction_bounds (Fintype.card X) hσ hσ1).1
  have hsite : Function.Injective (fun (u : ∀ j, ZMod (P j)) (k : K) =>
      residueBoxIntegerPoint P u (e k)) := by
    intro u v he
    funext j
    apply ZMod.val_injective
    have hj := congrFun he (e.symm j)
    simp only [Equiv.apply_symm_apply] at hj
    change ((u j).val : ℤ) = ((v j).val : ℤ) at hj
    exact_mod_cast hj
  have hroot (u : ∀ j, ZMod (P j)) :
      (∑ k : K, |(residueBoxIntegerPoint P u (e k) : ℝ)|) ≤ B := by
    rw [e.sum_comp (fun j => |(residueBoxIntegerPoint P u j : ℝ)|)]
    exact (residueBoxIntegerPoint_sum_abs_le P u).trans hBP
  have hfit (u : ∀ j, ZMod (P j)) (j : X) :
      physicalSiteWidth (fun k => residueBoxIntegerPoint P u (e k)) W j ≤ (R j : ℝ) :=
    spatialTrimMargin_fits hB hτ.le (fun k => residueBoxIntegerPoint P u (e k))
      (hroot u) N j
  obtain ⟨hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_unconditioned_productive_family N R hR (fun u k => residueBoxIntegerPoint P u (e k)) hsite i
      (fun _ : X => 1) (fun _ => by decide) {0} (Finset.singleton_nonempty _) W hW hscale
      (unconditionedCollisionWidth_pos P hσ) (fun k => hwidth (some k, i)) hfit ha hσ hboundary
      (by simpa only [Nat.cast_one, mul_one] using (unconditionedCollisionWidth_collision P hσ).le)
      f hf hmean
  exact ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

namespace BooleanCubeKernel

theorem jointIntegerPhysicalSite_comp_equiv
    {K J X : Type*} [Fintype K] [Fintype J]
    (e : K ≃ J) (x : J → ℤ)
    (z : (X → ℤ) × (Option K × X → ℤ)) :
    jointIntegerPhysicalSite (fun k => x (e k)) z =
      jointIntegerPhysicalSite x
        (z.1, fun w => z.2 (Option.map e.symm w.1, w.2)) := by
  funext i
  simp only [jointIntegerPhysicalSite, integerPhysicalSite, Pi.add_apply,
    Option.map_none, Option.map_some]
  congr 2
  apply Fintype.sum_equiv e
  intro k
  simp only [Equiv.symm_apply_apply]

theorem exists_unconditioned_rootBudget_absolute_family
    (s n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)]
    (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := Fin n₀) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  let f₀ := fun x => if x ∈ integerBox N then f x else 0
  have hf₀ : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ integerBox N
    · simpa only [f₀, ite_eq_left hx] using hf x hx
    · simp only [f₀, ite_eq_right hx, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have hmean₀ : a + σ ≤ 𝔼 x ∈ integerBox N, f₀ x := by
    have he : (𝔼 x ∈ integerBox N, f₀ x) = 𝔼 x ∈ integerBox N, f x :=
      Finset.expect_congr rfl (fun x hx => ite_eq_left hx)
    rwa [he]
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_unconditioned_rootBudget_productive_family P B hBP i ha hσ hσ1 N hN f₀ hf₀ hmean₀
  refine ⟨hW, hR, hZ, productive, hmass, hinj, ?_, hinside⟩
  intro z hz
  have hlocal' : a ≤ 𝔼 u : ∀ k, ZMod (P k),
      f (jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val)) := by
    have h := hlocal z hz
    simp only [f₀, ite_eq_left (hinside z _)] at h
    linarith
  obtain ⟨hbound, hAP, hmean⟩ := unconditionedAbsoluteSample_input
    s N P (z.1.val,z.2.val) f hf hfree (hinj z hz) (hinside z) hlocal'
  exact habsolute P hprime hdistinct hcomparable hcutoff
    (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) hbound hAP hmean

theorem exists_unconditioned_rootBudget_absolute_family_of_zero_score
    (s n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)]
    (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (A : PolynomialPatch X s 0)
    (hscore : σ ≤ relativePatchBoxScore N f a A) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := Fin n₀) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  have hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x :=
    zero_slot_score_mean_lower_bound A N hbox f hσ hscore
  have hσ1 : σ ≤ 1 := by
    have hcap : (𝔼 x ∈ integerBox N, f x) ≤ 1 :=
      Finset.expect_le hbox (fun x hx => (hf x hx).2)
    linarith
  exact exists_unconditioned_rootBudget_absolute_family s n₀ P B hBP i ha hσ hσ1 d₀ habsolute
    hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean

theorem exists_unconditioned_rootBudget_absolute_family_equiv
    (s n₀ : ℕ) {K X : Type*} [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)]
    (e : K ≃ Fin n₀) (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := K) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite (fun k => x (e k)) (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val) ∈ integerBox N := by
  let f₀ := fun x => if x ∈ integerBox N then f x else 0
  have hf₀ : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ integerBox N
    · simpa only [f₀, ite_eq_left hx] using hf x hx
    · simp only [f₀, ite_eq_right hx, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have hmean₀ : a + σ ≤ 𝔼 x ∈ integerBox N, f₀ x := by
    have he : (𝔼 x ∈ integerBox N, f₀ x) = 𝔼 x ∈ integerBox N, f x :=
      Finset.expect_congr rfl (fun x hx => ite_eq_left hx)
    rwa [he]
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_unconditioned_rootBudget_productive_family_equiv P e B hBP i ha hσ hσ1 N hN f₀ hf₀ hmean₀
  refine ⟨hW, hR, hZ, productive, hmass, hinj, ?_, hinside⟩
  intro z hz
  have hlocal' : a ≤ 𝔼 u : ∀ k, ZMod (P k),
      f (jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val)) := by
    have h := hlocal z hz
    simp only [f₀, ite_eq_left (hinside z _)] at h
    linarith
  let zP : (X → ℤ) × (Option (Fin n₀) × X → ℤ) :=
    (z.1.val, fun w => z.2.val (Option.map e.symm w.1, w.2))
  have hphysical (x : Fin n₀ → ℤ) :
      jointIntegerPhysicalSite (fun k => x (e k)) (z.1.val,z.2.val) =
        jointIntegerPhysicalSite x zP :=
    jointIntegerPhysicalSite_comp_equiv e x (z.1.val,z.2.val)
  obtain ⟨hbound, hAP, hmean⟩ := unconditionedAbsoluteSample_input
    s N P zP f hf hfree
      (by simpa only [hphysical] using hinj z hz)
      (by simpa only [hphysical] using hinside z)
      (by simpa only [hphysical] using hlocal')
  simpa only [hphysical] using habsolute P hprime hdistinct hcomparable hcutoff
    (fun x => f (jointIntegerPhysicalSite x zP)) hbound hAP hmean

theorem exists_unconditioned_rootBudget_absolute_family_equiv_of_zero_score
    (s n₀ : ℕ) {K X : Type*} [Fintype K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)]
    (e : K ≃ Fin n₀) (B : ℝ) (hBP : unconditionedResidueSiteBound P ≤ B) (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (hN : ∀ j, unconditionedSpatialWidthCutoff B
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (A : PolynomialPatch X s 0)
    (hscore : σ ≤ relativePatchBoxScore N f a A) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := K) B τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite (fun k => x (e k)) (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (fun k => residueBoxIntegerPoint P u (e k)) (z.1.val,z.2.val) ∈ integerBox N := by
  have hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x :=
    zero_slot_score_mean_lower_bound A N hbox f hσ hscore
  have hσ1 : σ ≤ 1 := by
    have hcap : (𝔼 x ∈ integerBox N, f x) ≤ 1 :=
      Finset.expect_le hbox (fun x hx => (hf x hx).2)
    linarith
  exact exists_unconditioned_rootBudget_absolute_family_equiv s n₀ P e B hBP i ha hσ hσ1 d₀ habsolute
    hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedSourceSlicedForecastNumerics
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
noncomputable def preparedActualSlicedForecastSetupOfSourceGeometry {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)),
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    {Cdetect : ℕ} {Bstruct Pscale Dgeometry target Pk Prho pDetect aDetect detectionGain : ℝ}
    (hInverseBound : ∀ j, inverse j ≤ Real.exp Bstruct)
    (hgeometry : PreparedUniformDegreeGeometryAt
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S 0 Cdetect nX
      Bstruct Pscale Dgeometry target Pk Prho Qstride pDetect pRadius aDetect detectionGain) :
    ActualFixedSpatialForecastSetup (X := Fin nX) (Eout := Eout)
      (G := EnlargedPreparedCommonKernel m Jalloc)
      (I := PreparedSamplerContinuous L) (n := preparedSamplerTransverse L)
      (A := PreparedActualForecastShortIndex (G := EnlargedPreparedCommonKernel m Jalloc)
        (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S)
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S (nX + m * M)
      (preparedActualForecastShortSelection (G := EnlargedPreparedCommonKernel m Jalloc)
        (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S)
      (Real.exp (-(gainLog + (nX : ℝ) + 8))) (Real.exp (-cost) / 2) := by
  let geometry := Classical.choice hgeometry.1
  exact preparedActualSlicedForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
    hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound geometry.siteRadius geometry.T
    (fun j => by
      have h := geometry.hsource j
      norm_num only [Fintype.card_fin, Nat.cast_one, pow_one] at h
      exact h) geometry.hradius
    inverse hinverse hchart (fun j => by
      simpa only [mul_assoc] using (geometry.hbudgets inverse hinverse hInverseBound).2.2 j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]

theorem preparedActualSlicedForecastSetupOfSourceGeometry_comparison_data {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)),
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    {Cdetect : ℕ} {Bstruct Pscale Dgeometry target Pk Prho pDetect aDetect detectionGain : ℝ}
    (hInverseBound : ∀ j, inverse j ≤ Real.exp Bstruct)
    (hgeometry : PreparedUniformDegreeGeometryAt
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S 0 Cdetect nX
      Bstruct Pscale Dgeometry target Pk Prho Qstride pDetect pRadius aDetect detectionGain)
    (d : ℕ) (Ptest V E : ℝ) (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let s := preparedActualSlicedForecastSetupOfSourceGeometry (nX := nX)
      L Jalloc U b o S bW hb hm hCoord Pdim hpRadius hGain hQstride hPF hChart
      hcost hratio hR hRone hRinv hσone forward hforward hforwardBound
      inverse hinverse hchart hInverseBound hgeometry
    s.pcap = preparedSlicedForecastPrimitiveCap ∧
    s.slicedComparisonSourceLog Ptest = preparedSlicedForecastSourceLog m M Jalloc Ptest ∧
    ActualFixedSpatialSlicedForecastPath.comparisonGridLog s
        (s.slicedComparisonSourceLog Ptest) =
      preparedSlicedForecastGridLog m M nX Jalloc Pdim cost gainLog Qstride Ptest ∧
    (ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s d
        (s.slicedComparisonSourceLog Ptest) V E : ℝ) ≤
      Real.exp (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
        Pdim cost pRadius gainLog Qstride Ptest V E) ∧
    fixedPathSlicedPerturbationLog s.D (s.D + s.slicedComparisonSourceLog Ptest + 4)
        (cost + 1) (2 * s.slicedComparisonSourceLog Ptest + (E + 4) + 14) m =
      preparedSlicedForecastPerturbationLog m M Jalloc cost Ptest E ∧
    ∀ periodLog childLog : ℝ,
      ActualFixedSpatialSlicedForecastPath.comparisonPrecisionFloor s d
          (s.slicedComparisonSourceLog Ptest) V E ≤
        preparedSlicedForecastCommonFloor periodLog childLog cost
          (preparedSlicedForecastComparisonFloorLog m M nX Jalloc d
            Pdim cost pRadius gainLog Qstride Ptest V E) := by
  let geometry := Classical.choice hgeometry.1
  have hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
        (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
        (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ geometry.T j := by
    intro j
    have h := geometry.hsource j
    norm_num only [Fintype.card_fin, Nat.cast_one, pow_one] at h
    exact h
  have hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) *
          (2 * (geometry.siteRadius : ℝ) * R j))) ≤ 1 / 4 := by
    intro j
    simpa only [mul_assoc] using
      (geometry.hbudgets inverse hinverse hInverseBound).2.2 j
  obtain ⟨hpcap, hsource⟩ :=
    preparedActualSlicedForecastSetup_comparison_logs (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound geometry.siteRadius geometry.T hT geometry.hradius
      inverse hinverse hchart hsourceBudget Ptest
  have hcomparison :=
    preparedActualSlicedForecastSetup_comparison_floor (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound geometry.siteRadius geometry.T hT geometry.hradius
      inverse hinverse hchart hsourceBudget d Ptest V E hV hE
  exact ⟨hpcap, hsource, hcomparison⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
theorem exists_preparedSourceSlicedForecastNumerics {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)),
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    {Cdetect : ℕ} {Bstruct Pscale Dgeometry target Pk Prho pDetect aDetect detectionGain : ℝ}
    (hInverseBound : ∀ j, inverse j ≤ Real.exp Bstruct)
    (hgeometry : PreparedUniformDegreeGeometryAt
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S 0 Cdetect nX
      Bstruct Pscale Dgeometry target Pk Prho Qstride pDetect pRadius aDetect detectionGain)
    (childLog E : ℝ) (hchildLog : 0 ≤ childLog) (hE : 0 ≤ E) :
    let s := preparedActualSlicedForecastSetupOfSourceGeometry (nX := nX)
      L Jalloc U b o S bW hb hm hCoord Pdim hpRadius hGain hQstride hPF hChart
      hcost hratio hR hRone hRinv hσone forward hforward hforwardBound
      inverse hinverse hchart hInverseBound hgeometry
    ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
      q.δ = preparedSlicedForecastDensity cost ∧
      q.Hchild = preparedSlicedForecastChildSize childLog ∧ q.v = cost + 1 ∧
      q.Ptail = preparedSlicedForecastTailCap cost ∧ q.E = E ∧
      q.Pnative = preparedConcreteSlicedForecastNativeLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride PF Pchart childLog E ∧
      q.massLog = preparedConcreteSlicedForecastMassLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E ∧
      q.capLog = preparedConcreteSlicedForecastCapLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog ∧
      q.Ctail = Real.exp (preparedConcreteSlicedForecastTailSiteLog m M nX Jalloc
        Pdim cost pRadius childLog) ∧
      (q.T : ℝ) ≤ Real.exp (preparedConcreteSlicedForecastPeriodLog m M nX Jalloc
        Pdim cost pRadius gainLog Qstride Pchart childLog E) ∧
      0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧ 0 ≤ q.Pnative := by
  let geometry := Classical.choice hgeometry.1
  exact preparedConcreteSlicedForecastEarlyLogs (nX := nX) L Jalloc U b o S bW hb hm hCoord Pdim
    hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
    forward hforward hforwardBound geometry.siteRadius geometry.T
    (fun j => by
      have h := geometry.hsource j
      norm_num only [Fintype.card_fin, Nat.cast_one, pow_one] at h
      exact h) geometry.hradius
    inverse hinverse hchart (fun j => by
      simpa only [mul_assoc] using (geometry.hbudgets inverse hinverse hInverseBound).2.2 j)
    childLog E hchildLog hE

theorem preparedActualSlicedForecastSetupOfSourceGeometry_scalar_values {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)),
      ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    {Cdetect : ℕ} {Bstruct Pscale Dgeometry target Pk Prho pDetect aDetect detectionGain : ℝ}
    (hInverseBound : ∀ j, inverse j ≤ Real.exp Bstruct)
    (hgeometry : PreparedUniformDegreeGeometryAt
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S 0 Cdetect nX
      Bstruct Pscale Dgeometry target Pk Prho Qstride pDetect pRadius aDetect detectionGain)
 :
    let s := preparedActualSlicedForecastSetupOfSourceGeometry (nX := nX)
      L Jalloc U b o S bW hb hm hCoord Pdim hpRadius hGain hQstride hPF hChart
      hcost hratio hR hRone hRinv hσone forward hforward hforwardBound
      inverse hinverse hchart hInverseBound hgeometry
    s.P = preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost ∧
    s.Pscale = allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1 ∧
    s.Pbad = preparedSlicedForecastBadLog m nX Qstride gainLog ∧
    s.Ppres = cost + 1 ∧
    s.Pκ = preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart ∧
    s.κ = forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous L) U b R S.value
      (preparedForecastGridVolume L Jalloc U b S) (Real.exp (-(gainLog + (nX : ℝ) + 8))) ∧
    s.Pcap = preparedSlicedForecastPrimitiveCap ∧
    s.Pτ = gainLog + nX + 8 ∧ s.PK = pRadius ∧ s.PF = PF ∧
    s.D = allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) := by
  let geometry := Classical.choice hgeometry.1
  have hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
        (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
        (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ geometry.T j := by
    intro j
    have h := geometry.hsource j
    norm_num only [Fintype.card_fin, Nat.cast_one, pow_one] at h
    exact h
  have hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) *
          (2 * (geometry.siteRadius : ℝ) * R j))) ≤ 1 / 4 := by
    intro j
    simpa only [mul_assoc] using
      (geometry.hbudgets inverse hinverse hInverseBound).2.2 j
  obtain ⟨hP, hscale, hbad, hpres, hκ, hJac, hcap⟩ :=
    preparedActualSlicedForecastSetup_scalar_values (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound geometry.siteRadius geometry.T hT geometry.hradius
      inverse hinverse hchart hsourceBudget
  obtain ⟨hτ, hK, hF, hD⟩ :=
    preparedActualSlicedForecastSetup_scalar_values_extended (nX := nX) L Jalloc U b o S bW hb
      hm hCoord Pdim hpRadius hGain hQstride hPF hChart hcost hratio hR hRone hRinv hσone
      forward hforward hforwardBound geometry.siteRadius geometry.T hT geometry.hradius
      inverse hinverse hchart hsourceBudget
  exact ⟨hP, hscale, hbad, hpres, hκ, hJac, hcap, hτ, hK, hF, hD⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RelativePatchAmplificationIteration
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem LowDensityRelativeAbsoluteRule.iterate
    {s n₀ E D₀ D : ℕ} [NeZero n₀] {τ p H₀ : ℝ}
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hp : 2 ≤ p) (hD : 1 ≤ D) (hn : (n₀ : ℝ) ≤ (2 + p) ^ D)
    (hκ : 0 < (1 - τ) ^ (s + 1)) (hκ1 : (1 - τ) ^ (s + 1) < 1)
    (hH : 1 < H₀) (hκH : 1 ≤ ((1 - τ) ^ (s + 1)) ^ 2 * H₀)
    (hbase : LowDensityRelativeAbsoluteRule s n₀ p H₀ D₀ ((2 + p) ^ D)) :
    ∀ j : ℕ, LowDensityRelativeAbsoluteRule s n₀ p
      (amplificationGain ((1 - τ) ^ (s + 1)) H₀ j)
      ((s + 1) ^ j * D₀) (amplificationResource p D (E + 1) j) := by
  intro j
  induction j with
  | zero => simpa only [amplificationGain, amplificationResource, pow_zero, one_mul] using hbase
  | succ j ih =>
    obtain ⟨hgain, hdiscount⟩ := amplificationGain_low_density_parameters hκ hκ1 hH hκH j
    have hparam := amplificationResource_parameter_le hp hD (by omega : 1 ≤ E + 1) j
    have hdim := hn.trans (amplificationResource_zero_le hp hD (by omega : 1 ≤ E + 1) j)
    have hstep := LowDensityRelativeAbsoluteRule.amplify_power hrelative ih
      (amplificationResource_ge_two hp hD (by omega) j) hdim hparam hgain hdiscount
    simpa only [amplificationGain, amplificationResource, pow_succ, Nat.mul_assoc,
      Nat.mul_left_comm, Nat.mul_comm] using hstep

theorem exists_recursive_low_density_absolute_rules (n₀ : ℕ) [NeZero n₀]
    (k : ℕ) (hk : 3 ≤ k)
    (hlifting : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      ∃ E : ℕ, 2 ≤ E ∧ RelativePatchPowerInductionRule (k - 2) n₀ (k - 2) τ E) :
    ∃ (C E : ℕ) (τ H₀ : ℝ), 2 ≤ C ∧ 2 ≤ E ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧ 1 < H₀ ∧
      let κ := (1 - τ) ^ (k - 2 + 1)
      0 < κ ∧ κ < 1 ∧ 1 < κ * H₀ ∧ 1 ≤ κ ^ 2 * H₀ ∧
      ∀ p : ℝ, 2 ≤ p → (n₀ : ℝ) ≤ p → ∀ j : ℕ,
        LowDensityRelativeAbsoluteRule (k - 2) n₀ p (amplificationGain κ H₀ j)
          (((k - 2) + 1) ^ j * ⌊(p + 2) ^ C⌋₊)
          (amplificationResource p (C + 1) (E + 1) j) := by
  obtain ⟨C, hC, xi, hxi, hinitial⟩ := exists_initial_relative_absolute_rule n₀ k hk
  have hH : 1 < 1 + xi := by linarith
  obtain ⟨τ, hτ, hτhalf, hκ, hκ1, hκgain, hκH⟩ :=
    exists_relative_amplification_discount (k - 2) hH
  obtain ⟨E, hE, hrelative⟩ := hlifting τ hτ hτhalf
  refine ⟨C, E, τ, 1 + xi, hC, hE, hτ, hτhalf, hH, hκ, hκ1, hκgain, hκH, ?_⟩
  intro p hp hn j
  apply LowDensityRelativeAbsoluteRule.iterate hrelative hp (by omega)
    (hn.trans (amplificationResource_parameter_le_zero (K := E + 1) hp (by omega)))
    hκ hκ1 hH hκH _ j
  intro a ha _hlow
  simpa only [add_comm (2 : ℝ) p] using hinitial hp ha

theorem lowDensityRelativeAbsoluteRule_eventually_selected
    {s n₀ : ℕ} {κ H₀ K : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 2 ≤ K)
    (rank : ℝ → ℕ → ℕ) (resource : ℝ → ℕ → ℝ)
    (hfamily : ∀ p : ℝ, 2 ≤ p → (n₀ : ℝ) ≤ p → ∀ j : ℕ,
      LowDensityRelativeAbsoluteRule s n₀ p (amplificationGain κ H₀ j)
        (rank p j) (resource p j)) :
    ∀ᶠ p : ℝ in Filter.atTop,
      let j := ⌊levelCoefficient K * Real.log p⌋₊
      RelativePatchAbsoluteRule s n₀ (resource p j) (Real.exp (-p))
        (amplificationGain κ H₀ j * Real.exp (-p)) (rank p j) := by
  filter_upwards [eventually_low_density_at_selected_level hκ hκ1 hH hK,
    Filter.eventually_ge_atTop (2 : ℝ), Filter.eventually_ge_atTop (n₀ : ℝ)]
    with p hlow hp hn
  exact hfamily p hp hn _ _ le_rfl hlow

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntervalIntegerVectorAPFree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem APFree.integer_nonnegative_pullback {A : Set ℕ} {k : ℕ}
    (hA : APFree A k) (hk : 0 < k) :
    IntegerVectorAPFree {x : Unit → ℤ | 0 ≤ x () ∧ (x ()).toNat ∈ A} k := by
  classical
  intro a d hd
  by_contra h
  have hall (i : ℕ) (hi : i < k) :
      0 ≤ a () + (i : ℤ) * d () ∧ (a () + (i : ℤ) * d ()).toNat ∈ A := by
    have hp : a + (i : ℤ) • d ∈ {x : Unit → ℤ | 0 ≤ x () ∧ (x ()).toNat ∈ A} := by
      by_contra hn
      exact h ⟨⟨i, hi⟩, hn⟩
    simpa only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hp
  have hd0 : d () ≠ 0 := by
    intro he
    apply hd
    funext j
    cases j
    exact he
  apply hA
  rcases lt_or_gt_of_ne hd0 with hdneg | hdpos
  · let b := a () + ((k - 1 : ℕ) : ℤ) * d ()
    have hb : 0 ≤ b := (hall (k - 1) (by omega)).1
    refine ⟨b.toNat, (-d ()).toNat, by omega, ?_⟩
    intro i hi
    have hj : k - 1 - i < k := by omega
    have he : (b.toNat + i * (-d ()).toNat : ℕ) =
        (a () + ((k - 1 - i : ℕ) : ℤ) * d ()).toNat := by
      have hindex : ((k - 1 - i : ℕ) : ℤ) + (i : ℤ) = ((k - 1 : ℕ) : ℤ) := by omega
      have hecast : ((b.toNat + i * (-d ()).toNat : ℕ) : ℤ) =
          a () + ((k - 1 - i : ℕ) : ℤ) * d () := by
        push_cast
        rw [Int.toNat_of_nonneg hb, Int.toNat_of_nonneg (by omega : 0 ≤ -d ())]
        dsimp only [b]
        nlinarith [hindex]
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hecast
    rw [he]
    exact (hall _ hj).2
  · have ha : 0 ≤ a () := by simpa using (hall 0 hk).1
    refine ⟨(a ()).toNat, (d ()).toNat, by omega, ?_⟩
    intro i hi
    have he : (a ()).toNat + i * (d ()).toNat = (a () + (i : ℤ) * d ()).toNat := by
      have hecast : (((a ()).toNat + i * (d ()).toNat : ℕ) : ℤ) =
          a () + (i : ℤ) * d () := by
        push_cast
        rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hdpos.le]
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hecast
    rw [he]
    exact (hall i hi).2

theorem integerBox_unit_expect (N : ℕ) (f : (Unit → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox (fun _ : Unit => N), f x) =
      𝔼 n : Fin N, f (fun _ => (n.val : ℤ)) := by
  classical
  symm
  apply Finset.expect_bij (fun (n : Fin N) _ (_ : Unit) => (n.val : ℤ))
  · intro n _
    exact (mem_integerBox _ _).mpr (fun _ => ⟨Int.natCast_nonneg _, by exact_mod_cast n.isLt⟩)
  · intro n _
    rfl
  · intro n _ m _ he
    apply Fin.ext
    exact_mod_cast congrFun he ()
  · intro x hx
    have hx' := (mem_integerBox _ _).mp hx ()
    refine ⟨⟨(x ()).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    funext j
    cases j
    exact Int.toNat_of_nonneg hx'.1

namespace APFreeInterval

noncomputable def integerIndicator {k : ℕ} (S : APFreeInterval k) (x : Unit → ℤ) : ℝ :=
  intervalIndicator S.points (x ()).toNat

@[simp] theorem integerIndicator_nat {k : ℕ} (S : APFreeInterval k) (n : ℕ) :
    S.integerIndicator (fun _ => (n : ℤ)) = intervalIndicator S.points n := by
  simp [integerIndicator]

theorem integerIndicator_mem_Icc {k : ℕ} (S : APFreeInterval k) (x : Unit → ℤ) :
    S.integerIndicator x ∈ Set.Icc (0 : ℝ) 1 :=
  intervalIndicator_mem_Icc _ _

theorem integerIndicator_mean {k : ℕ} (S : APFreeInterval k) :
    (𝔼 x ∈ integerBox (fun _ : Unit => S.length), S.integerIndicator x) = S.density := by
  rw [integerBox_unit_expect]
  simp only [integerIndicator_nat]
  exact mean_intervalIndicator S.subset

theorem integerIndicator_apFree {k : ℕ} (S : APFreeInterval k) (hk : 0 < k) :
    IntegerVectorAPFree {x | x ∈ integerBox (fun _ : Unit => S.length) ∧
      S.integerIndicator x ≠ 0} k := by
  intro a d hd
  obtain ⟨i, hi⟩ := S.free.integer_nonnegative_pullback hk a d hd
  refine ⟨i, ?_⟩
  rintro ⟨hbox, hnonzero⟩
  apply hi
  refine ⟨((mem_integerBox _ _).mp hbox ()).1, ?_⟩
  by_contra hmem
  exact hnonzero (ite_eq_right hmem)

end APFreeInterval

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformRelativePatchSource
noncomputable section
namespace OAI

section

open Filter
open scoped Topology

namespace Erdos3

theorem eventually_exp_loglog_rpow_le {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (B : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-c * (Real.log (Real.log x)) ^ (1 + η)) ≤
        ((Real.log x) ^ B)⁻¹ := by
  have hloglog : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpow := (tendsto_rpow_atTop hη).comp hloglog
  filter_upwards [hpow.eventually (eventually_ge_atTop (B / c)),
    hloglog.eventually (eventually_gt_atTop 0), eventually_gt_atTop (1 : ℝ)] with
    x hlarge hz hx
  have hBc : B ≤ c * (Real.log (Real.log x)) ^ η := by
    exact (div_le_iff₀ hc).mp hlarge |>.trans_eq (mul_comm _ _)
  have hmul := mul_le_mul_of_nonneg_left hBc hz.le
  have hpower : (Real.log (Real.log x)) ^ (1 + η) =
      Real.log (Real.log x) * (Real.log (Real.log x)) ^ η := by
    rw [Real.rpow_add hz, Real.rpow_one]
  rw [Real.rpow_def_of_pos (Real.log_pos hx), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [hpower]
  nlinarith

theorem QuantitativeDensityBound.eventually_logarithmic {k : ℕ}
    (h : QuantitativeDensityBound k) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
  obtain ⟨C, c, η, hC, hc, hη, hbound⟩ := h
  refine ⟨C, hC, ?_⟩
  have htail := tendsto_natCast_atTop_atTop.eventually
    (eventually_exp_loglog_rpow_le hc hη B)
  filter_upwards [htail, eventually_ge_atTop 3] with N hN hN3
  apply (hbound N hN3).trans
  simpa only [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hN (show 0 ≤ C * (N : ℝ) by positivity)

theorem QuantitativeDensityBound.logarithmic {k : ℕ}
    (h : QuantitativeDensityBound k) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B := by
  obtain ⟨C, hC, htail⟩ := h.eventually_logarithmic B
  obtain ⟨N₀, htail⟩ := eventually_atTop.mp htail
  let M := max 3 N₀
  let C' := max C ((Real.log M) ^ B)
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨C', hC.trans_le hCC', fun N hN ↦ ?_⟩
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hNreal
  have hden : 0 < (Real.log N) ^ B := Real.rpow_pos_of_pos hlogN B
  by_cases hlarge : N₀ ≤ N
  · apply (htail N hlarge).trans
    apply div_le_div_of_nonneg_right _ hden.le
    exact mul_le_mul_of_nonneg_right hCC' (by positivity)
  · have hNM : N ≤ M := by dsimp [M]; omega
    have hlogNM : Real.log N ≤ Real.log M :=
      Real.log_le_log (by positivity) (by exact_mod_cast hNM)
    have hpNM := Real.rpow_le_rpow hlogN.le hlogNM hB.le
    have hpow : (Real.log N) ^ B ≤ C' := hpNM.trans (le_max_right _ _)
    have hcard : (extremalNumber k N : ℝ) ≤ N :=
      by exact_mod_cast extremalNumber_le k N
    apply hcard.trans
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ N by positivity)]

theorem summable_dyadic_of_eventually_logarithmic {k : ℕ} {C B : ℝ}
    (hB : 1 < B)
    (hbound : ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ B) :
    Summable (fun m : ℕ ↦ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : Summable (fun m : ℕ ↦ (C / (Real.log 2) ^ B) * ((m : ℝ) ^ B)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hB).mul_left _
  apply hsum.of_norm_bounded_eventually_nat
  have hpow : Tendsto (fun m : ℕ ↦ (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hpow.eventually hbound] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hden : (0 : ℝ) < 2 ^ m := by positivity
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
  rw [hcast, Real.log_pow, Real.mul_rpow (by positivity) hlog2.le] at hm
  calc
    (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m
        ≤ (C * 2 ^ m / ((m : ℝ) ^ B * (Real.log 2) ^ B)) / 2 ^ m :=
      div_le_div_of_nonneg_right hm hden.le
    _ = (C / (Real.log 2) ^ B) * ((m : ℝ) ^ B)⁻¹ := by
      field_simp

theorem QuantitativeDensityBound.summable_dyadic {k : ℕ}
    (h : QuantitativeDensityBound k) :
    Summable (fun m : ℕ ↦ (extremalNumber k (2 ^ m) : ℝ) / 2 ^ m) := by
  obtain ⟨C, _hC, htail⟩ := h.eventually_logarithmic 2
  exact summable_dyadic_of_eventually_logarithmic (by norm_num) htail

theorem hasAP_of_eventually_logarithmic_bound {k : ℕ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ᶠ N : ℕ in atTop,
      (extremalNumber k N : ℝ) ≤ C * N / (Real.log N) ^ (1 + δ))
    {A : Set ℕ} (hA : ¬ Summable (reciprocalTerm A)) : HasAP A k :=
  hasAP_of_not_summable_reciprocal
    (summable_dyadic_of_eventually_logarithmic (by linarith) hbound) hA

theorem QuantitativeDensityBound.hasAP {k : ℕ} (h : QuantitativeDensityBound k)
    {A : Set ℕ} (hA : ¬ Summable (reciprocalTerm A)) : HasAP A k :=
  hasAP_of_not_summable_reciprocal h.summable_dyadic hA

theorem reciprocalProgressionTheorem_of_quantitativeDensityTheorem
    (h : QuantitativeDensityTheorem) : ReciprocalProgressionTheorem := by
  intro A hA k
  by_cases hk : 3 ≤ k
  · exact (h k hk).hasAP hA
  · exact ((h 3 le_rfl).hasAP hA).of_le (by omega)

end Erdos3

end

section

namespace Erdos3
open Filter

theorem eventually_quarter_resource_paid {β A D : ℝ}
    (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
    ∀ᶠ p : ℝ in atTop, D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ A * p ^ β := by
  rcases eq_or_lt_of_le hD with hD | hD
  · have hD0 : D = 0 := hD.symm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
    rw [hD0, zero_mul, zero_mul]
    exact mul_nonneg hA.le (Real.rpow_nonneg hp β)
  · exact eventually_rpow_log_le hβ hA hD

theorem source_scaled_exponential_room {U N L C factor : ℝ}
    (hU : 0 < U) (hN : 1 < N) (hfactor : 0 < factor)
    (hlogU : Real.log U ≤ L) (hroom : L + C ≤ Real.log (Real.log N))
    (hreserve : Real.log factor ≤ C) :
    factor * U ≤ Real.log N ∧ Real.exp (factor * U) ≤ N := by
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hbound : factor * U ≤ Real.log N := by
    apply (Real.log_le_log_iff (mul_pos hfactor hU) hlogN).mp
    rw [Real.log_mul hfactor.ne' hU.ne']
    linarith
  exact ⟨hbound, (Real.exp_le_exp.mpr hbound).trans_eq (Real.exp_log (by linarith))⟩

theorem source_exponential_room {U N L C : ℝ}
    (hU : 0 < U) (hN : 1 < N) (hlogU : Real.log U ≤ L)
    (hroom : L + C ≤ Real.log (Real.log N)) (hreserve : 0 ≤ C) :
    U ≤ Real.log N ∧ Real.exp U ≤ N := by
  simpa only [one_mul] using source_scaled_exponential_room hU hN zero_lt_one
    hlogU hroom (by simpa only [Real.log_one] using hreserve)

theorem source_half_log_room {U N L C : ℝ}
    (hU : 0 < U) (hN : 1 < N) (hlogU : Real.log U ≤ L)
    (hroom : L + C ≤ Real.log (Real.log N)) (hreserve : Real.log 2 ≤ C) :
    2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
  obtain ⟨hbound, _hexp⟩ := source_scaled_exponential_room hU hN (by norm_num : (0 : ℝ) < 2)
    hlogU hroom hreserve
  refine ⟨hbound, ?_, by linarith⟩
  exact (Real.exp_le_exp.mpr (show U ≤ Real.log N by linarith)).trans_eq
    (Real.exp_log (by linarith))

theorem eventually_source_exponential_room {β A D : ℝ}
    (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
    ∀ᶠ p : ℝ in atTop, ∀ U N C : ℝ,
      0 < U → 1 < N → Real.log 2 ≤ C →
      Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) →
      A * p ^ β + C ≤ Real.log (Real.log N) →
      2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
  filter_upwards [eventually_quarter_resource_paid hβ hA hD] with p hpaid
  intro U N C hU hN hreserve hlogU hinvariant
  exact source_half_log_room hU hN (hlogU.trans hpaid) hinvariant hreserve

end Erdos3

end

section

namespace Erdos3

open Filter
open scoped BigOperators

theorem subquadratic_patch_descent (s : ℕ) {κ H₀ K q A₀ B D : ℝ}
    (hκ : 0 < κ) (hH : 1 < κ * H₀) (hK : 2 ≤ K) (hq : 1 ≤ q) (hq2 : q < 2)
    (hA : 0 < A₀) (hB : 0 < B) (hD : 0 < D) :
    let μ := levelCoefficient K * Real.log q
    let ν := gainExponent K
    let β := 1 - (ν - μ) / 2
    ∃ c p₀ Cmin : ℝ, 0 < c ∧ 0 ≤ Cmin ∧
      ∀ C₀ : ℝ, Cmin ≤ C₀ → ∀ p : ℝ, p₀ ≤ p → ∀ (d N M a₀ q₀ : ℕ) (U : ℝ)
        (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        1 < N → 0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        Real.log ((d : ℝ) + 1) ≤ B * p ^ μ * Real.log (2 + p) →
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) →
        A₀ * p ^ β + C₀ ≤ Real.log (Real.log N) →
        let α := 𝔼 n : Fin N, f n.val
        let G := κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊ / 2
        0 < α → densityParameter α = p →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - G * α) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q' a len : ℕ, 0 < q' ∧ 1 < len ∧ (∀ n < len, a + q' * n < N) ∧
          0 < (𝔼 n : Fin len, f (a + q' * n.val)) ∧
          let p' := densityParameter (𝔼 n : Fin len, f (a + q' * n.val))
          p' ≤ p - c * p ^ ν ∧ p' + 1 ≤ p ∧
            A₀ * p' ^ β + C₀ ≤ Real.log (Real.log len) := by
  intro μ ν β
  obtain ⟨C, P, hC, hP, hstep⟩ := scored_patch_density_step s
  obtain ⟨c, hc, hdrop⟩ := exists_selected_density_drop hκ hH hK
  let Cmin := max 0 (Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)))
  have hCmin : 0 ≤ Cmin := le_max_left _ _
  have hbase : Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) ≤ Cmin := le_max_right _ _
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hL : 0 ≤ Real.log (4 * (P : ℝ)) := Real.log_nonneg (by linarith)
  have hbudgets := subquadratic_patch_iteration_budgets hK hq hq2 hA hc hB hD hL (2 * s * s)
  have hν : 0 < ν := (gainExponent_pos_le_quarter hK).1
  have hlarge := (tendsto_rpow_atTop hν).eventually_ge_atTop (1 / c)
  have hall : ∀ᶠ p : ℝ in atTop, 1 ≤ p ∧
      ((2 * s * s + 1 : ℕ) * B * p ^ μ * Real.log (2 + p) +
        D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ A₀ * p ^ β) ∧
      (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * B * p ^ μ * Real.log (2 + p) ≤
        A₀ * (β * c * p ^ (β + ν - 1))) ∧
      (c * p ^ ν ≤ Real.log (κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊ / 2)) ∧
      2 ≤ p - c * p ^ ν ∧ 1 ≤ c * p ^ ν := by
    filter_upwards [hbudgets, hdrop, hlarge, eventually_ge_atTop (1 : ℝ)] with p hbud hd hu hp
    refine ⟨hp, hbud.1, hbud.2, hd.1, hd.2, ?_⟩
    have h := (div_le_iff₀ hc).mp hu
    simpa only [mul_comm] using h
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp hall
  refine ⟨c, p₀, Cmin, hc, hCmin, ?_⟩
  intro C₀ hreserve p hp d N M a₀ q₀ U A f hN hq₀ hslice hf hU hM hLip hRank hResource hinvariant α G hα hpα hscore
  obtain ⟨hp1, hfit, hpaid, hgain, hroom, hunit⟩ := hp₀ p hp
  have hp0 : 0 < p := by linarith
  let R := B * p ^ μ * Real.log (2 + p)
  let V := D * p ^ (1 / 4 : ℝ) * Real.log (2 + p)
  have hsize : Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) +
      (2 * s * s + 1 : ℕ) * R + V ≤ Real.log (Real.log N) := by
    have hfit' : (2 * s * s + 1 : ℕ) * R + V ≤ A₀ * p ^ β := by
      simpa only [R, V, mul_assoc] using hfit
    linarith
  have hH0 : 0 < H₀ := by nlinarith
  have hG : 0 < G := div_pos (mul_pos hκ (amplificationGain_pos hκ hH0 _)) (by norm_num)
  have hpmean : densityParameter (𝔼 n : Fin N, f n.val) = p := hpα
  obtain ⟨q', a, len, hq', hlen, hin, hloss, hdense, hparam⟩ :=
    hstep d N M a₀ q₀ U R V G (c * p ^ ν) A f hN hq₀ hslice hf hU hM hLip
      hRank hResource hsize hα hG hgain (by simpa only [hpmean] using hroom) hscore
  rw [hpmean] at hparam
  refine ⟨q', a, len, hq', hlen, hin, (mul_pos hG hα).trans hdense, hparam, by linarith, ?_⟩
  obtain ⟨_, _, _, _, hβ, hβ1, _⟩ := subquadratic_rank_exponents hK hq hq2
  apply density_invariant_with_general_loss hp0
    ((by norm_num : (0 : ℝ) ≤ 2).trans (densityParameter_ge_two _))
    (by linarith) hβ1.le hA.le hinvariant hparam hloss
  simpa only [R, mul_assoc] using hpaid

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def SubquadraticPatchSource (k s : ℕ) (κ H₀ K q A₀ B D pmin Csrc : ℝ) : Prop :=
  let μ := levelCoefficient K * Real.log q
  let β := 1 - (gainExponent K - μ) / 2
  ∀ S : APFreeInterval k, pmin ≤ S.parameter →
    A₀ * S.parameter ^ β + Csrc ≤ Real.log (Real.log S.length) →
    ∃ (d M a q₀ : ℕ) (U : ℝ) (A : PolynomialPatch Unit s d),
      0 < q₀ ∧ (∀ n < M, a + q₀ * n < S.length) ∧ 1 ≤ U ∧
      Real.log S.length - U ≤ Real.log M ∧ (A.kernel.lip : ℝ) + 1 ≤ Real.exp U ∧
      Real.log ((d : ℝ) + 1) ≤ B * S.parameter ^ μ * Real.log (2 + S.parameter) ∧
      Real.log U ≤ D * S.parameter ^ (1 / 4 : ℝ) * Real.log (2 + S.parameter) ∧
      let G := κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log S.parameter⌋₊ / 2
      Real.exp (-U) ≤ (𝔼 n : Fin M,
        (intervalIndicator S.points (a + q₀ * n.val) - G * S.density) *
          A.value (fun _ => (n.val : ℝ)))

theorem quantitative_density_of_patch_source {k s : ℕ} (hk : 0 < k)
    {κ H₀ K q A₀ B D pmin Csrc : ℝ}
    (hκ : 0 < κ) (hH : 1 < κ * H₀) (hK : 2 ≤ K) (hq : 1 ≤ q) (hq2 : q < 2)
    (hA : 0 < A₀) (hB : 0 < B) (hD : 0 < D)
    (hsource : SubquadraticPatchSource k s κ H₀ K q A₀ B D pmin Csrc) :
    QuantitativeDensityBound k := by
  let μ := levelCoefficient K * Real.log q
  let ν := gainExponent K
  let β := 1 - (ν - μ) / 2
  obtain ⟨c, p₀, Cdesc, _, _, hdesc⟩ := subquadratic_patch_descent s hκ hH hK hq hq2 hA hB hD
  let T := max pmin p₀
  obtain ⟨C₀, hC₀, _, hclosed⟩ := no_interval_invariant_of_descent k T (max Csrc Cdesc)
  have hCsrc : Csrc ≤ C₀ := (le_max_left _ _).trans hC₀
  have hCdesc : Cdesc ≤ C₀ := (le_max_right _ _).trans hC₀
  obtain ⟨_, _, _, _, hβ, hβ1, _⟩ := subquadratic_rank_exponents hK hq hq2
  apply quantitative_density_of_no_invariant hk hA (by dsimp [β, ν, μ]; linarith : 0 < β) hβ1
  apply hclosed A₀ β hA.le
  intro S hinvariant hlarge
  have hpmin : pmin ≤ S.parameter := (le_max_left _ _).trans hlarge.le
  have hp₀ : p₀ ≤ S.parameter := (le_max_right _ _).trans hlarge.le
  have hsourceSize : A₀ * S.parameter ^ β + Csrc ≤ Real.log (Real.log S.length) := by linarith
  obtain ⟨d, M, a, q₀, U, A, hq₀, hslice, hU, hM, hLip, hRank, hResource, hscore⟩ :=
    hsource S hpmin hsourceSize
  have hmean : (𝔼 n : Fin S.length, intervalIndicator S.points n.val) = S.density :=
    mean_intervalIndicator S.subset
  have hpositive : 0 < (𝔼 n : Fin S.length, intervalIndicator S.points n.val) := by
    rw [hmean]
    exact S.density_pos
  have hpmean : densityParameter (𝔼 n : Fin S.length, intervalIndicator S.points n.val) = S.parameter :=
    congrArg densityParameter hmean
  have hscore' : Real.exp (-U) ≤ (𝔼 n : Fin M,
      (intervalIndicator S.points (a + q₀ * n.val) -
        (κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log S.parameter⌋₊ / 2) *
          (𝔼 j : Fin S.length, intervalIndicator S.points j.val)) * A.value (fun _ => (n.val : ℝ))) := by
    simpa only [hmean] using hscore
  obtain ⟨q', a', len, hq', hlen, _, hnewpos, _, hunit, hnewinv⟩ :=
    hdesc C₀ hCdesc S.parameter hp₀ d S.length M a q₀ U A (intervalIndicator S.points)
      S.length_gt_one hq₀ hslice (fun n _ => intervalIndicator_mem_Icc S.points n)
      hU hM hLip hRank hResource hinvariant hpositive hpmean hscore'
  have hnewmean := mean_progression_indicator S.points a' q' len
  have hpos : 0 < intervalDensity len (progressionPreimage S.points a' q' len) := by
    rw [← hnewmean]
    exact hnewpos
  let S' := S.reindex a' q' len hq' hlen hpos
  refine ⟨S', ?_, ?_⟩
  · change A₀ * densityParameter (intervalDensity len (progressionPreimage S.points a' q' len)) ^ β + C₀ ≤
      Real.log (Real.log len)
    rw [← hnewmean]
    exact hnewinv
  · change densityParameter (intervalDensity len (progressionPreimage S.points a' q' len)) + 1 ≤ S.parameter
    rw [← hnewmean]
    exact hunit

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem relativePatchSliceScore_interval {k s d q : ℕ} (S : APFreeInterval k)
    (slice : ResidueBoxSlice (fun _ : Unit => S.length) q)
    (A : PolynomialPatch Unit s d) (target : ℝ) :
    relativePatchSliceScore slice S.integerIndicator target A =
      𝔼 n : Fin (slice.length ()),
        (intervalIndicator S.points (slice.start () + q * n.val) - target) *
          A.value (fun _ => (n.val : ℝ)) := by
  unfold relativePatchSliceScore
  let : DecidableEq Unit := Classical.decEq _
  apply Fintype.expect_equiv (Equiv.piUnique (fun i => Fin (slice.length i)))
  intro u
  simp only [APFreeInterval.integerIndicator, ResidueBoxSlice.point, Int.toNat_natCast]
  congr 2

theorem APFreeInterval.patch_of_relative_absolute {s n₀ E d₀ : ℕ} {τ p Λ : ℝ}
    (S : APFreeInterval (s + 2))
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hp : 2 ≤ p) (ha : Real.exp (-p) ≤ S.density / 2)
    (haΛ : S.density / 2 ≤ Λ) (hΛ : Λ ≤ 1)
    (habsolute : RelativePatchAbsoluteRule s n₀ p (S.density / 2) Λ d₀)
    (hN : Real.exp ((p + 2) ^ E) ≤ (S.length : ℝ)) :
    ∃ (d M a q : ℕ) (A : PolynomialPatch Unit s d),
      0 < q ∧ (∀ n < M, a + q * n < S.length) ∧ 0 < M ∧ d ≤ d₀ ∧
      Real.log S.length - (p + 2) ^ E ≤ Real.log M ∧
      (A.kernel.lip : ℝ) + 1 ≤ Real.exp ((p + 2) ^ E) ∧
      Real.exp (-((p + 2) ^ E)) ≤
        𝔼 n : Fin M,
          (intervalIndicator S.points (a + q * n.val) - (1 - τ) ^ (s + 1) * Λ) *
            A.value (fun _ => (n.val : ℝ)) := by
  have hmean : 2 * (S.density / 2) ≤
      𝔼 x ∈ integerBox (fun _ : Unit => S.length), S.integerIndicator x := by
    rw [S.integerIndicator_mean]
    linarith
  obtain ⟨q, hq, slice, d, A, hlength, hd, hcomplexity, hscore⟩ :=
    hrelative.of_mean_increment hp ha haΛ hΛ habsolute Unit
      (by simpa using (by linarith : (1 : ℝ) ≤ p)) (fun _ => S.length) (fun _ => hN)
      S.integerIndicator (fun x _ => S.integerIndicator_mem_Icc x)
      (S.integerIndicator_apFree (by omega)) hmean
  obtain ⟨hM, hlog⟩ := log_length_lower_of_exp_slice (N := S.length) (M := slice.length ())
    (by have := S.length_gt_one; omega)
    (hlength ())
  refine ⟨d, slice.length (), slice.start (), q, A, hq, slice.inside (), hM, hd, hlog,
    relativePatchComplexity_kernel_bound A hcomplexity, ?_⟩
  rwa [relativePatchSliceScore_interval] at hscore

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open Filter

theorem subquadratic_patch_source_of_relative_family
    {s n₀ C E : ℕ} {τ H₀ : ℝ}
    (hC : 1 ≤ C) (hE : 2 ≤ E)
    (hrelative : RelativePatchPowerInductionRule s n₀ s τ E)
    (hκ : 0 < (1 - τ) ^ (s + 1)) (hκ1 : (1 - τ) ^ (s + 1) < 1)
    (hH : 1 < H₀) (hκH : 1 ≤ ((1 - τ) ^ (s + 1)) ^ 2 * H₀)
    (hfamily : ∀ p : ℝ, 2 ≤ p → (n₀ : ℝ) ≤ p → ∀ j : ℕ,
      LowDensityRelativeAbsoluteRule s n₀ p
        (amplificationGain ((1 - τ) ^ (s + 1)) H₀ j)
        ((s + 1) ^ j * ⌊(p + 2) ^ C⌋₊)
        (amplificationResource p (C + 1) (E + 1) j)) :
    ∃ pmin : ℝ, SubquadraticPatchSource (s + 2) s
      ((1 - τ) ^ (s + 1)) H₀ (E + 1) 1 1
      (amplificationSourceRankLogConstant (s + 1) C (E + 1))
      (amplificationSourceLogCoefficient (C + 1) E) pmin (Real.log 2) := by
  let κ := (1 - τ) ^ (s + 1)
  let K : ℝ := E + 1
  let B := amplificationSourceRankLogConstant (s + 1) C K
  let D := amplificationSourceLogCoefficient (C + 1) E
  have hK : 2 ≤ K := by dsimp [K]; exact_mod_cast (show 2 ≤ E + 1 by omega)
  have hD : 0 < D := amplificationSourceLogCoefficient_pos _ (by omega)
  have hβ : (1 / 4 : ℝ) < potentialExponent K := (potentialExponent_bounds hK).1
  have hlow := eventually_low_density_at_selected_level hκ hκ1.le hH.le hK
  have hroom := eventually_source_exponential_room hβ (by norm_num : (0 : ℝ) < 1) hD.le
  have hev : ∀ᶠ p : ℝ in atTop,
      LowDensityThreshold (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊)
        (Real.exp (-p)) ∧ 3 ≤ p ∧ (n₀ : ℝ) ≤ p ∧
      ∀ U N Csrc : ℝ, 0 < U → 1 < N → Real.log 2 ≤ Csrc →
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) →
        1 * p ^ potentialExponent K + Csrc ≤ Real.log (Real.log N) →
        2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
    filter_upwards [hlow, hroom, eventually_ge_atTop (3 : ℝ),
      eventually_ge_atTop (n₀ : ℝ)] with p hl hr hp hn
    exact ⟨hl, hp, hn, hr⟩
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp hev
  refine ⟨pmin, ?_⟩
  intro S hlarge hinvariant
  let p := S.parameter
  let j := ⌊levelCoefficient K * Real.log p⌋₊
  let Pj := amplificationResource p (C + 1) (E + 1) j
  let U := (2 + Pj) ^ E
  obtain ⟨hl, hp3, hn, hr⟩ := hpmin p hlarge
  have hp : 2 ≤ p := by linarith
  have hparam : p ≤ Pj := amplificationResource_parameter_le hp (by omega) (by omega) j
  have hP : 2 ≤ Pj := hp.trans hparam
  have hα : Real.exp (-p) = S.density / 2 :=
    S.exp_neg_parameter_eq_half (by dsimp only [p] at hp3; linarith)
  have hU : 1 ≤ U ∧ Pj ≤ U ∧ 0 < U ∧
      Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
    by
      simpa only [Nat.cast_add, Nat.cast_one, U, Pj, j, K, D] using
        amplificationSource_final_cost_spec (D := C + 1) (K := E + 1) (E := E)
          hp (by omega) (by omega) (by omega)
  have hinvariant' : 1 * p ^ potentialExponent K + Real.log 2 ≤
      Real.log (Real.log (S.length : ℝ)) := by
    simpa only [Real.log_one, mul_zero, sub_zero, potentialExponent] using hinvariant
  have hN : Real.exp U ≤ (S.length : ℝ) :=
    (hr U S.length (Real.log 2) hU.2.2.1
      (by exact_mod_cast S.length_gt_one) le_rfl hU.2.2.2 hinvariant').2.1
  have hgain := (amplificationGain_low_density_parameters hκ hκ1 hH hκH j).1
  have habsolute := hfamily p hp hn j (Real.exp (-p)) le_rfl hl
  rw [hα] at habsolute
  have hraw : amplificationGain κ H₀ j * (S.density / 2) ≤ 1 := by
    simpa only [hα] using (hl.raw_target_lt_one hgain).le
  have haΛ : S.density / 2 ≤ amplificationGain κ H₀ j * (S.density / 2) := by
    nlinarith [S.density_pos]
  obtain ⟨d, M, a, q, A, hq, hinside, _hM, hd, hlength, hLip, hscore⟩ :=
    S.patch_of_relative_absolute hrelative hP
      ((Real.exp_le_exp.mpr (neg_le_neg hparam)).trans_eq hα)
      haΛ hraw habsolute (by simpa only [add_comm Pj 2] using hN)
  refine ⟨d, M, a, q, U, A, hq, hinside, hU.1, ?_, ?_, ?_, hU.2.2.2, ?_⟩
  · simpa only [U, add_comm Pj 2] using hlength
  · simpa only [U, add_comm Pj 2] using hLip
  · apply log_linear_amplification_rank_source (by omega : 1 ≤ s + 1)
      (by linarith : 1 < K) hp
    simpa only [j, add_comm p 2] using hd
  · have htarget : κ * amplificationGain κ H₀ j * (S.density / 2) =
        (κ * amplificationGain κ H₀ j / 2) * S.density := by ring
    have hscore' : Real.exp (-U) ≤ 𝔼 n : Fin M,
        (intervalIndicator S.points (a + q * n.val) -
          κ * amplificationGain κ H₀ j * (S.density / 2)) *
          A.value (fun _ => (n.val : ℝ)) := by
      simpa only [U, add_comm Pj 2, mul_assoc] using hscore
    rw [htarget] at hscore'
    exact hscore'

theorem exists_subquadratic_patch_source_of_uniform_relative_lifting
    (s n₀ : ℕ) [NeZero n₀] (hs : 1 ≤ s)
    (hlifting : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      ∃ E : ℕ, 2 ≤ E ∧ RelativePatchPowerInductionRule s n₀ s τ E) :
    ∃ κ H₀ K B D pmin : ℝ,
      0 < κ ∧ 1 < κ * H₀ ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
      SubquadraticPatchSource (s + 2) s κ H₀ K 1 1 B D pmin (Real.log 2) := by
  obtain ⟨C, hC, xi, hxi, hinitial⟩ :=
    exists_initial_relative_absolute_rule n₀ (s + 2) (by omega)
  have hH : 1 < 1 + xi := by linarith
  obtain ⟨τ, hτ, hτhalf, hκ, hκ1, hκgain, hκH⟩ :=
    exists_relative_amplification_discount s hH
  obtain ⟨E, hE, hrelative⟩ := hlifting τ hτ hτhalf
  have hfamily : ∀ p : ℝ, 2 ≤ p → (n₀ : ℝ) ≤ p → ∀ j : ℕ,
      LowDensityRelativeAbsoluteRule s n₀ p
        (amplificationGain ((1 - τ) ^ (s + 1)) (1 + xi) j)
        ((s + 1) ^ j * ⌊(p + 2) ^ C⌋₊)
        (amplificationResource p (C + 1) (E + 1) j) := by
    intro p hp hn j
    apply LowDensityRelativeAbsoluteRule.iterate hrelative hp (by omega)
      (hn.trans (amplificationResource_parameter_le_zero (K := E + 1) hp (by omega)))
      hκ hκ1 hH hκH _ j
    intro a ha _
    simpa only [Nat.add_sub_cancel, add_comm (2 : ℝ) p] using hinitial hp ha
  obtain ⟨pmin, hsource⟩ := subquadratic_patch_source_of_relative_family
    (by omega : 1 ≤ C) hE hrelative hκ hκ1 hH hκH hfamily
  refine ⟨(1 - τ) ^ (s + 1), 1 + xi, (E + 1 : ℕ),
    amplificationSourceRankLogConstant (s + 1) C (E + 1),
    amplificationSourceLogCoefficient (C + 1) E, pmin, hκ, hκgain,
    ?_, ?_, amplificationSourceLogCoefficient_pos _ (by omega), ?_⟩
  · exact_mod_cast (show 2 ≤ E + 1 by omega)
  · exact amplificationSourceRankLogConstant_pos (by omega) (by exact_mod_cast (show 1 < E + 1 by omega))
  · simpa only [Nat.cast_add, Nat.cast_one] using hsource

theorem quantitative_density_bound_of_uniform_relative_lifting
    (k n₀ : ℕ) [NeZero n₀] (hk : 3 ≤ k)
    (hlifting : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      ∃ E : ℕ, 2 ≤ E ∧ RelativePatchPowerInductionRule (k - 2) n₀ (k - 2) τ E) :
    QuantitativeDensityBound k := by
  obtain ⟨κ, H₀, K, B, D, pmin, hκ, hgain, hK, hB, hD, hsource⟩ :=
    exists_subquadratic_patch_source_of_uniform_relative_lifting (k - 2) n₀ (by omega) hlifting
  have hresult := quantitative_density_of_patch_source (by omega : 0 < (k - 2) + 2)
    hκ hgain hK (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hB hD hsource
  simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using hresult

theorem manuscript_targets_of_uniform_relative_lifting
    (hlifting : ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
        ∃ E : ℕ, 2 ≤ E ∧ RelativePatchPowerInductionRule (k - 2) n₀ (k - 2) τ E) :
    QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem := by
  have hquant : QuantitativeDensityTheorem := by
    intro k hk
    obtain ⟨n₀, hn₀, hrelative⟩ := hlifting k hk
    let : NeZero n₀ := ⟨Nat.ne_of_gt hn₀⟩
    exact quantitative_density_bound_of_uniform_relative_lifting k n₀ hk hrelative
  exact ⟨hquant, reciprocalProgressionTheorem_of_quantitativeDensityTheorem hquant⟩

end Erdos3

end

end OAI
end

