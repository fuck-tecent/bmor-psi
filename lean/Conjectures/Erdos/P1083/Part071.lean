import Mathlib
import Conjectures.Erdos.P1083.Part062
import Conjectures.Erdos.P1083.Part066

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.FlatCaps
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
private theorem card_le_two_mul_image_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β)
    (hf : ∀ y ∈ S.image f, (S.filter fun x => f x = y).card ≤ 2) :
    S.card ≤ 2 * (S.image f).card := by
  classical
  let T := S.image f
  have hsum : (∑ y ∈ T, (S.filter fun x => f x = y).card) = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    apply Finset.filter_eq_self.mpr
    intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  calc
    S.card = ∑ y ∈ T, (S.filter fun x => f x = y).card := hsum.symm
    _ ≤ ∑ y ∈ T, (2 : ℕ) := Finset.sum_le_sum fun y hy => hf y hy
    _ = 2 * T.card := by simp [T, mul_comm]
private theorem affineSpan_pair_eq_of_mem_of_mem_of_finrank_le_one
    (L : AffineSubspace ℝ (RPoint d))
    (hL : Module.finrank ℝ L.direction ≤ 1) {x y : RPoint d}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    affineSpan ℝ ({x, y} : Set (RPoint d)) = L := by
  let K := affineSpan ℝ ({x, y} : Set (RPoint d))
  have hKL : K ≤ L := affineSpan_pair_le_of_mem_of_mem hx hy
  have hv : (x -ᵥ y : RPoint d) ≠ 0 := by
    intro h
    exact hxy (vsub_eq_zero_iff_eq.mp h)
  have hKdim : Module.finrank ℝ K.direction = 1 := by
    dsimp [K]
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton hv
  have hdir : K.direction ≤ L.direction := AffineSubspace.direction_le hKL
  have hLdim : Module.finrank ℝ L.direction = 1 := by
    apply le_antisymm hL
    calc
      1 = Module.finrank ℝ K.direction := hKdim.symm
      _ ≤ Module.finrank ℝ L.direction := Submodule.finrank_mono hdir
  have hdirEq : K.direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir (hKdim.trans hLdim.symm)
  have hKeq : K = L :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq
      ⟨x, left_mem_affineSpan_pair ℝ x y⟩ hKL
  exact hKeq
private theorem card_line_dist_fiber_le_two (L : AffineSubspace ℝ (RPoint d))
    (hL : Module.finrank ℝ L.direction ≤ 1) (S : Finset (RPoint d))
    (hSL : ∀ x ∈ S, x ∈ L) (p : RPoint d) (ρ : ℝ) :
    (S.filter fun x => dist x p = ρ).card ≤ 2 := by
  classical
  let T := S.filter fun x => dist x p = ρ
  by_cases hT : T.card ≤ 1
  · exact hT.trans (by omega)
  · have hlarge : 1 < T.card := Nat.lt_of_not_ge hT
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlarge
    have hxS := (Finset.mem_filter.mp hx).1
    have hyS := (Finset.mem_filter.mp hy).1
    have hxs : x ∈ (⟨p, ρ⟩ : EuclideanGeometry.Sphere (RPoint d)) := by
      change dist x p = ρ
      exact (Finset.mem_filter.mp hx).2
    have hys : y ∈ (⟨p, ρ⟩ : EuclideanGeometry.Sphere (RPoint d)) := by
      change dist y p = ρ
      exact (Finset.mem_filter.mp hy).2
    have hlineeq := affineSpan_pair_eq_of_mem_of_mem_of_finrank_le_one L hL
      (hSL x hxS) (hSL y hyS) hxy
    have hsubset : T ⊆ {x, ((⟨p, ρ⟩ : EuclideanGeometry.Sphere (RPoint d)).secondInter x (y -ᵥ x))} := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hzL := hSL z hzS
      have hzline : z ∈ affineSpan ℝ ({x, y} : Set (RPoint d)) := by
        exact hlineeq ▸ hzL
      have hzSphere : z ∈ (⟨p, ρ⟩ : EuclideanGeometry.Sphere (RPoint d)) := by
        change dist z p = ρ
        exact (Finset.mem_filter.mp hz).2
      rcases (EuclideanGeometry.Sphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
          hxs hzline).2 hzSphere with h | h
      · simp [h]
      · simp [h]
    exact (Finset.card_le_card hsubset).trans (by
      simpa using (Finset.card_le_two (a := x)
        (b := (⟨p, ρ⟩ : EuclideanGeometry.Sphere (RPoint d)).secondInter x (y -ᵥ x))))
private theorem card_circle_dist_fiber_le_two (H : AffineSubspace ℝ (RPoint d))
    (hH : Module.finrank ℝ H.direction = 2) (c : RPoint d) (r : ℝ)
    (hc : c ∈ H) (p : RPoint d) (hp : p ∈ H) (hpc : p ≠ c)
    (S : Finset (RPoint d))
    (hS : ∀ x ∈ S, x ∈ H ∧ dist x c = r) (ρ : ℝ) :
    (S.filter fun x => dist x p = ρ).card ≤ 2 := by
  classical
  let T := S.filter fun x => dist x p = ρ
  by_cases hT : T.card ≤ 1
  · exact hT.trans (by omega)
  · have hlarge : 1 < T.card := Nat.lt_of_not_ge hT
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlarge
    let s₁ : EuclideanGeometry.Sphere (RPoint d) := ⟨c, r⟩
    let s₂ : EuclideanGeometry.Sphere (RPoint d) := ⟨p, ρ⟩
    have hsne : s₁ ≠ s₂ := by
      intro h
      have hcent := congrArg EuclideanGeometry.Sphere.center h
      exact hpc hcent.symm
    have hxs₁ : x ∈ s₁ := by
      change dist x c = r
      exact (hS x ((Finset.mem_filter.mp hx).1)).2
    have hys₁ : y ∈ s₁ := by
      change dist y c = r
      exact (hS y ((Finset.mem_filter.mp hy).1)).2
    have hxs₂ : x ∈ s₂ := by
      change dist x p = ρ
      exact (Finset.mem_filter.mp hx).2
    have hys₂ : y ∈ s₂ := by
      change dist y p = ρ
      exact (Finset.mem_filter.mp hy).2
    have hsubset : T ⊆ {x, y} := by
      intro z hz
      have hzS := (Finset.mem_filter.mp hz).1
      have hzH := (hS z hzS).1
      have hzs₁ : z ∈ s₁ := by
        change dist z c = r
        exact (hS z hzS).2
      have hzs₂ : z ∈ s₂ := by
        change dist z p = ρ
        exact (Finset.mem_filter.mp hz).2
      have hresult : z = x ∨ z = y := by
        letI : FiniteDimensional ℝ H.direction := inferInstance
        exact EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_mem_of_finrank_eq_two
          hH (by simpa [s₁] using hc) (by simpa [s₂] using hp)
          (hS x ((Finset.mem_filter.mp hx).1)).1
          (hS y ((Finset.mem_filter.mp hy).1)).1 hzH hsne hxy
          (by simpa [s₁] using hxs₁) (by simpa [s₁] using hys₁)
          (by simpa [s₁] using hzs₁)
          (by simpa [s₂] using hxs₂) (by simpa [s₂] using hys₂)
          (by simpa [s₂] using hzs₂)
      rcases hresult with h | h <;> simp [h]
    exact (Finset.card_le_card hsubset).trans (by
      simpa using (Finset.card_le_two (a := x) (b := y)))
open Classical in
theorem card_inter_line_le (P : Finset (RPoint d)) (L : AffineSubspace ℝ (RPoint d))
    (hL : Module.finrank ℝ L.direction ≤ 1) :
    ((P.filter (· ∈ L)).card : ℝ) ≤ 2 * Mcount P - 1 := by
  classical
  let S := P.filter (· ∈ L)
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    let T := S.erase p
    let f : RPoint d → ℝ := fun x => dist x p
    have hfib : ∀ ρ ∈ T.image f, (T.filter fun x => f x = ρ).card ≤ 2 := by
      intro ρ hρ
      exact card_line_dist_fiber_le_two L hL T
        (by intro x hx; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2)
        p ρ
    have himage : T.image f ⊆ distanceSet P := by
      intro ρ hρ
      rcases Finset.mem_image.mp hρ with ⟨x, hx, rfl⟩
      have hxP := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
      have hpP := (Finset.mem_filter.mp hp).1
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hxP, hpP, hxp⟩,
        rfl⟩
    have hcardT : T.card ≤ 2 * distinctDistances P := by
      calc
        T.card ≤ 2 * (T.image f).card := card_le_two_mul_image_card T f hfib
        _ ≤ 2 * distinctDistances P := by
          exact Nat.mul_le_mul_left 2 (by simpa [distinctDistances] using Finset.card_le_card himage)
    have hcardS : S.card = T.card + 1 := (Finset.card_erase_add_one hp).symm
    have hrealT : (T.card : ℝ) ≤ 2 * (distinctDistances P : ℝ) := by exact_mod_cast hcardT
    rw [hcardS]
    unfold Mcount
    push_cast
    linarith
  · have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS)
    rw [hS0]
    norm_num only [Nat.cast_ofNat]
    unfold Mcount
    have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
    linarith
open Classical in
theorem card_inter_circle_le (P : Finset (RPoint d)) (H : AffineSubspace ℝ (RPoint d))
    (hH : Module.finrank ℝ H.direction = 2) (c : RPoint d) (hc : c ∈ H) (r : ℝ) :
    ((P.filter fun x => x ∈ H ∧ dist x c = r).card : ℝ) ≤ 2 * Mcount P - 1 := by
  classical
  let S := P.filter fun x => x ∈ H ∧ dist x c = r
  by_cases hr : r = 0
  · have hsub : S ⊆ {c} := by
      intro x hx
      apply Finset.mem_singleton.mpr
      have hdist := (Finset.mem_filter.mp hx).2.2
      have hzero : dist x c = 0 := by simpa [hr] using hdist
      exact dist_eq_zero.mp hzero
    have hcard : S.card ≤ 1 := by
      calc
        S.card ≤ ({c} : Finset (RPoint d)).card := Finset.card_le_card hsub
        _ = 1 := by simp
    have hM : (1 : ℝ) ≤ Mcount P := by
      unfold Mcount
      have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
      linarith
    have hreal : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    change (S.card : ℝ) ≤ 2 * Mcount P - 1
    linarith
  · obtain hS | hS := S.eq_empty_or_nonempty
    · have hM : (1 : ℝ) ≤ Mcount P := by
        unfold Mcount
        have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
        linarith
      change (S.card : ℝ) ≤ 2 * Mcount P - 1
      have hScast : (S.card : ℝ) = 0 := by simp [hS]
      rw [hScast]
      have hM' : (1 : ℝ) ≤ (distinctDistances P : ℝ) + 1 := by
        simpa [Mcount] using hM
      unfold Mcount
      nlinarith [hM']
    obtain ⟨p, hp⟩ := hS
    have hpH : p ∈ H := (Finset.mem_filter.mp hp).2.1
    have hpc : p ≠ c := by
      intro h
      have hdist := (Finset.mem_filter.mp hp).2.2
      have : (0 : ℝ) = r := by simpa [h] using hdist
      exact hr this.symm
    let T := S.erase p
    let f : RPoint d → ℝ := fun x => dist x p
    have hfib : ∀ ρ ∈ T.image f, (T.filter fun x => f x = ρ).card ≤ 2 := by
      intro ρ hρ
      exact card_circle_dist_fiber_le_two H hH c r hc p hpH hpc T
        (by intro x hx; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2) ρ
    have himage : T.image f ⊆ distanceSet P := by
      intro ρ hρ
      rcases Finset.mem_image.mp hρ with ⟨x, hx, rfl⟩
      have hxP := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
      have hpP := (Finset.mem_filter.mp hp).1
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_offDiag.mpr ⟨hxP, hpP, hxp⟩,
        rfl⟩
    have hcardT : T.card ≤ 2 * distinctDistances P := by
      calc
        T.card ≤ 2 * (T.image f).card := card_le_two_mul_image_card T f hfib
        _ ≤ 2 * distinctDistances P := by
          exact Nat.mul_le_mul_left 2 (by simpa [distinctDistances] using Finset.card_le_card himage)
    have hcardS : S.card = T.card + 1 := (Finset.card_erase_add_one hp).symm
    have hrealT : (T.card : ℝ) ≤ 2 * (distinctDistances P : ℝ) := by exact_mod_cast hcardT
    change (S.card : ℝ) ≤ 2 * Mcount P - 1
    rw [hcardS]
    unfold Mcount
    push_cast
    linarith
open Classical in
theorem exists_isometric_copy (P : Finset (RPoint d)) (F : AffineSubspace ℝ (RPoint d)) (u : ℕ)
    (hF : Module.finrank ℝ F.direction = u) :
    ∃ Q : Finset (RPoint u), Q.card = (P.filter (· ∈ F)).card ∧
      distanceSet Q ⊆ distanceSet P := by
  classical
  let S := P.filter (· ∈ F)
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hpF : p ∈ F := (Finset.mem_filter.mp hp).2
    let base : F := ⟨p, hpF⟩
    haveI : Nonempty F := ⟨base⟩
    let bF : OrthonormalBasis (Fin (Module.finrank ℝ F.direction)) ℝ F.direction :=
      stdOrthonormalBasis ℝ F.direction
    let bU : OrthonormalBasis (Fin u) ℝ (RPoint u) := EuclideanSpace.basisFun (Fin u) ℝ
    let eDir : F.direction ≃ₗᵢ[ℝ] RPoint u := bF.equiv bU (finCongr hF)
    let E : F ≃ᵃⁱ[ℝ] RPoint u :=
      AffineIsometryEquiv.mk' (fun x : F => eDir (x -ᵥ base)) eDir base (by
        intro x
        simp)
    let g : {x // x ∈ S} → RPoint u := fun x => E ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    let Q := S.attach.image g
    have hg : Function.Injective g := by
      intro x y hxy
      have hE : (E ⟨(x : RPoint d), (Finset.mem_filter.mp x.2).2⟩ : RPoint u) =
          E ⟨(y : RPoint d), (Finset.mem_filter.mp y.2).2⟩ := hxy
      have hFxy : (⟨(x : RPoint d), (Finset.mem_filter.mp x.2).2⟩ : F) =
          ⟨(y : RPoint d), (Finset.mem_filter.mp y.2).2⟩ := E.injective hE
      apply Subtype.ext
      exact congrArg (fun z : F => (z : RPoint d)) hFxy
    have hQcard : Q.card = S.card := by
      calc
        Q.card = S.attach.card := by
          dsimp [Q]
          rw [Finset.card_image_iff]
          intro x hx y hy hxy
          exact hg hxy
        _ = S.card := Finset.card_attach
    have hdist (x y : {z // z ∈ S}) :
        dist (g x) (g y) = dist (x : RPoint d) (y : RPoint d) := by
      have hxF : (x : RPoint d) ∈ F := (Finset.mem_filter.mp x.2).2
      have hyF : (y : RPoint d) ∈ F := (Finset.mem_filter.mp y.2).2
      change dist (E (⟨x, hxF⟩ : F)) (E ⟨y, hyF⟩) =
        dist (⟨x, hxF⟩ : F) (⟨y, hyF⟩ : F)
      exact E.dist_map _ _
    refine ⟨Q, ?_, ?_⟩
    · simpa [S] using hQcard
    · intro ρ hρ
      rcases Finset.mem_image.mp hρ with ⟨pair, hpair, rfl⟩
      rcases pair with ⟨q₁, q₂⟩
      rcases Finset.mem_offDiag.mp hpair with ⟨hq₁, hq₂, hqne⟩
      rcases Finset.mem_image.mp hq₁ with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨y, hy, rfl⟩
      have hxy : (x : RPoint d) ≠ y := by
        intro h
        apply hqne
        exact congrArg g (Subtype.ext h)
      have hxP : (x : RPoint d) ∈ P := (Finset.mem_filter.mp x.2).1
      have hyP : (y : RPoint d) ∈ P := (Finset.mem_filter.mp y.2).1
      have hpairP : ((x : RPoint d), (y : RPoint d)) ∈ P.offDiag :=
        Finset.mem_offDiag.mpr ⟨hxP, hyP, hxy⟩
      change dist (g x) (g y) ∈ P.offDiag.image fun pair => dist pair.1 pair.2
      exact Finset.mem_image.mpr ⟨((x : RPoint d), (y : RPoint d)), hpairP, (hdist x y).symm⟩
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨∅, ?_, ?_⟩
    · simp [S, hS0]
    · simp [distanceSet]
open Classical in
theorem card_inter_flat_le_of_IH (hIH : IH d) (u : ℕ) (hu3 : 3 ≤ u) (hud : u < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)) (F : AffineSubspace ℝ (RPoint d)),
      Module.finrank ℝ F.direction = u →
        ((P.filter (· ∈ F)).card : ℝ) ≤ C * Mcount P ^ ((u : ℝ) / 2) := by
  classical
  obtain ⟨c, hc, hLower⟩ := hIH u hu3 hud
  let α : ℝ := (u : ℝ) / 2
  let β : ℝ := 2 / (u : ℝ)
  let K : ℝ := (c ^ α)⁻¹
  let C : ℝ := max 1 K
  have hu0 : (u : ℝ) ≠ 0 := by
    exact_mod_cast (show u ≠ 0 by omega)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβα : β * α = 1 := by
    dsimp [α, β]
    field_simp
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro P F hF
  let S := P.filter (· ∈ F)
  obtain ⟨Q, hQcard, hQdist⟩ := exists_isometric_copy P F u hF
  have hMge : (1 : ℝ) ≤ Mcount P := by
    unfold Mcount
    have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
    linarith
  have hMnonneg : 0 ≤ Mcount P := le_trans (by norm_num) hMge
  have hMpow : 0 ≤ Mcount P ^ α := Real.rpow_nonneg hMnonneg α
  by_cases hQsmall : Q.card ≤ 1
  · have hQsmallReal : (Q.card : ℝ) ≤ 1 := by exact_mod_cast hQsmall
    have hMpowOne : 1 ≤ Mcount P ^ α := Real.one_le_rpow hMge hα
    have hCOne : 1 ≤ C := le_max_left _ _
    have hprod : 1 ≤ C * Mcount P ^ α := by
      calc
        1 ≤ Mcount P ^ α := hMpowOne
        _ ≤ C * Mcount P ^ α := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hCOne hMpow
    change (S.card : ℝ) ≤ C * Mcount P ^ α
    rw [← hQcard]
    exact hQsmallReal.trans hprod
  · have hQtwo : 2 ≤ Q.card := by omega
    have hLB := hLower Q hQtwo
    have hdistCard : distinctDistances Q ≤ distinctDistances P := by
      unfold distinctDistances
      exact Finset.card_le_card hQdist
    have hdistReal : (distinctDistances Q : ℝ) ≤ (distinctDistances P : ℝ) := by
      exact_mod_cast hdistCard
    have hMdist : (distinctDistances P : ℝ) ≤ Mcount P := by
      unfold Mcount
      linarith
    have hraw : c * (Q.card : ℝ) ^ β ≤ Mcount P := hLB.trans (hdistReal.trans hMdist)
    have hQpow : (Q.card : ℝ) ^ β ≤ Mcount P / c := by
      apply (le_div_iff₀ hc).2
      nlinarith [hraw]
    have hQnonneg : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
    have hroot : (Q.card : ℝ) ≤ (Mcount P / c) ^ α := by
      calc
        (Q.card : ℝ) = ((Q.card : ℝ) ^ β) ^ α := by
          rw [← Real.rpow_mul hQnonneg β α, hβα, Real.rpow_one]
        _ ≤ (Mcount P / c) ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg hQnonneg β) hQpow hα
    have hcoef : (Mcount P / c) ^ α = K * Mcount P ^ α := by
      rw [Real.div_rpow hMnonneg hc.le α]
      dsimp [K]
      rw [div_eq_mul_inv]
      ring
    have hKleC : K ≤ C := le_max_right _ _
    have hcoefle : K * Mcount P ^ α ≤ C * Mcount P ^ α :=
      mul_le_mul_of_nonneg_right hKleC hMpow
    change (S.card : ℝ) ≤ C * Mcount P ^ α
    rw [← hQcard]
    exact hroot.trans (hcoef ▸ hcoefle)
open Classical in
theorem card_inter_plane_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)) (H : AffineSubspace ℝ (RPoint d)),
      Module.finrank ℝ H.direction = 2 →
        ((P.filter (· ∈ H)).card : ℝ) ≤ C * Mcount P ^ ((4 : ℝ) / 3) := by
  classical
  obtain ⟨C, hC, hplanar⟩ := TrackC.ci_planar_occupancy
  refine ⟨C, hC, ?_⟩
  intro P H hH
  have hM : (1 : ℝ) ≤ Mcount P := by
    unfold Mcount
    have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
    linarith
  have hMpos : 0 < Mcount P := lt_of_lt_of_le zero_lt_one hM
  by_cases hHne : (H : Set (RPoint d)).Nonempty
  · have hpos : TrackC.positiveDistances P = distanceSet P := by rfl
    have hdist : ((TrackC.positiveDistances P).card : ℝ) ≤ Mcount P := by
      rw [hpos]
      change (distinctDistances P : ℝ) ≤ Mcount P
      unfold Mcount
      linarith
    let plane : TrackC.Plane d := ⟨H, hHne, hH⟩
    have hcap := hplanar d P (Mcount P) hM hdist plane
    simpa [TrackC.pointsOn, plane] using hcap
  · have hfilter : P.filter (· ∈ H) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxH
      exact hHne ⟨x, hxH⟩
    have hcard : ((P.filter (· ∈ H)).card : ℝ) = 0 := by simp [hfilter]
    rw [hcard]
    positivity
open Classical in
theorem card_inter_proper_flat_le (hd : 3 ≤ d) (hIH : IH d) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ, ∀ P : Finset (RPoint d), N₀ ≤ P.card →
      Mcount P ≤ ε₀ * Ascale d P.card →
      ∀ F : AffineSubspace ℝ (RPoint d), F ≠ ⊤ →
        ((P.filter (· ∈ F)).card : ℝ) ≤ P.card * Bscale d P.card ^ (-(1 / 3 : ℝ)) := by
  classical
  obtain ⟨Cplane, hCplane, hplane⟩ := card_inter_plane_le
  let flatConstant : ℕ → ℝ := fun v =>
    if hv : 3 ≤ v then
      if hvd : v < d then
        Classical.choose (card_inter_flat_le_of_IH hIH v hv hvd)
      else 0
    else 0
  have hflatConstantSpec : ∀ v, 3 ≤ v → v < d →
      0 < flatConstant v ∧
        ∀ P : Finset (RPoint d), ∀ F : AffineSubspace ℝ (RPoint d),
          Module.finrank ℝ F.direction = v →
            ((P.filter (· ∈ F)).card : ℝ) ≤ flatConstant v * Mcount P ^ ((v : ℝ) / 2) := by
    intro v hv hvd
    have hspec := Classical.choose_spec (card_inter_flat_le_of_IH hIH v hv hvd)
    simpa [flatConstant, hv, hvd] using hspec
  have hflatConstant_nonneg : ∀ v, 0 ≤ flatConstant v := by
    intro v
    by_cases hv : 3 ≤ v
    · by_cases hvd : v < d
      · exact (hflatConstantSpec v hv hvd).1.le
      · simp [flatConstant, hv, hvd]
    · simp [flatConstant, hv]
  let Cflat : ℝ := 1 + ∑ v ∈ Finset.range d, flatConstant v
  have hCflat : 0 < Cflat := by
    dsimp [Cflat]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun v hv => hflatConstant_nonneg v)
  have hflatConstant_le (v : ℕ) (hvd : v < d) : flatConstant v ≤ Cflat := by
    dsimp [Cflat]
    have hsum : flatConstant v ≤ ∑ w ∈ Finset.range d, flatConstant w :=
      Finset.single_le_sum (fun w hw => hflatConstant_nonneg w)
        (Finset.mem_range.mpr hvd)
    linarith
  let ε₀ : ℝ := min (1 / 2) (min (1 / (Cplane + 1)) (1 / (Cflat + 1)))
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  have hεhalf : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hεone : ε₀ ≤ 1 := le_trans hεhalf (by norm_num)
  have hεplane : ε₀ ≤ 1 / (Cplane + 1) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεflat : ε₀ ≤ 1 / (Cflat + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hεpow : ε₀ ^ ((4 : ℝ) / 3) ≤ ε₀ := by
    calc
      ε₀ ^ ((4 : ℝ) / 3) ≤ ε₀ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε₀ hεone (by norm_num)
      _ = ε₀ := Real.rpow_one _
  have hCεpow : Cplane * ε₀ ^ ((4 : ℝ) / 3) ≤ 1 := by
    calc
      Cplane * ε₀ ^ ((4 : ℝ) / 3) ≤ Cplane * ε₀ :=
        mul_le_mul_of_nonneg_left hεpow hCplane.le
      _ ≤ Cplane * (1 / (Cplane + 1)) :=
        mul_le_mul_of_nonneg_left hεplane hCplane.le
      _ = Cplane / (Cplane + 1) := by ring
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hCflatε : Cflat * ε₀ ≤ 1 := by
    calc
      Cflat * ε₀ ≤ Cflat * (1 / (Cflat + 1)) :=
        mul_le_mul_of_nonneg_left hεflat hCflat.le
      _ = Cflat / (Cflat + 1) := by ring
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  let N₀ : ℕ := 1
  refine ⟨ε₀, hε₀, N₀, ?_⟩
  intro P hPN hM F hF
  have hPone : 1 ≤ P.card := by simpa [N₀] using hPN
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast (show 0 < P.card by omega)
  have hPge : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hPone
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdinv : 0 ≤ 1 / (d : ℝ) := by positivity
  have hAnonneg : 0 ≤ Ascale d P.card := by
    unfold Ascale
    positivity
  have hAeq : Ascale d P.card = Bscale d P.card ^ 2 := by
    unfold Ascale Bscale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg P.card)]
    congr 1
    push_cast
    ring
  have hBpos : 0 < Bscale d P.card := by
    unfold Bscale
    exact Real.rpow_pos_of_pos hPpos _
  have hBnonneg : 0 ≤ Bscale d P.card := hBpos.le
  have hBge : 1 ≤ Bscale d P.card := by
    unfold Bscale
    exact Real.one_le_rpow hPge hdinv
  have hBpowd : Bscale d P.card ^ (d : ℝ) = (P.card : ℝ) := by
    rw [Bscale, ← Real.rpow_mul hPpos.le]
    have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := by
      field_simp
    rw [hmul, Real.rpow_one]
  have htarget : (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) =
      Bscale d P.card ^ ((d : ℝ) - 1 / 3) := by
    calc
      (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) =
          Bscale d P.card ^ (d : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) := by
        rw [hBpowd]
      _ = Bscale d P.card ^ ((d : ℝ) - 1 / 3) := by
        rw [← Real.rpow_add hBpos]
        rw [sub_eq_add_neg]
  have hAtoTarget : Ascale d P.card ≤
      (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) := by
    rw [hAeq]
    calc
      Bscale d P.card ^ 2 = Bscale d P.card ^ (2 : ℝ) := by
        exact (Real.rpow_natCast (Bscale d P.card) 2).symm
      _ ≤ Bscale d P.card ^ ((d : ℝ) - 1 / 3) :=
        Real.rpow_le_rpow_of_exponent_le hBge (by
          have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith)
      _ = (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) := htarget.symm
  have hMnonneg : 0 ≤ Mcount P := by
    unfold Mcount
    positivity
  have h2MleA : 2 * Mcount P ≤ Ascale d P.card := by
    have hMhalf : Mcount P ≤ (1 / 2) * Ascale d P.card :=
      le_trans hM (mul_le_mul_of_nonneg_right hεhalf hAnonneg)
    nlinarith
  have hMleA : Mcount P ≤ Ascale d P.card := by
    calc
      Mcount P ≤ ε₀ * Ascale d P.card := hM
      _ ≤ 1 * Ascale d P.card := mul_le_mul_of_nonneg_right hεone hAnonneg
      _ = Ascale d P.card := one_mul _
  let u : ℕ := Module.finrank ℝ F.direction
  have hu_le : u ≤ d := by
    dsimp [u]
    calc
      Module.finrank ℝ F.direction ≤ Module.finrank ℝ (RPoint d) := Submodule.finrank_le _
      _ = d := by simp [RPoint]
  have hu_lt : u < d := by
    rcases AffineSubspace.eq_bot_or_nonempty F with hbot | hFne
    · dsimp [u]
      rw [hbot, AffineSubspace.direction_bot, finrank_bot]
      omega
    · by_contra hnot
      have hu_eq : u = d := Nat.le_antisymm hu_le (Nat.le_of_not_lt hnot)
      have hdir : F.direction = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        simpa [u, RPoint] using hu_eq
      exact hF ((AffineSubspace.direction_eq_top_iff_of_nonempty hFne).mp hdir)
  by_cases hu_line : u ≤ 1
  · have hline := card_inter_line_le P F (by simpa [u] using hu_line)
    have hcapA : ((P.filter (· ∈ F)).card : ℝ) ≤ Ascale d P.card := by
      linarith
    exact hcapA.trans hAtoTarget
  · by_cases hu_plane : u = 2
    · have hplane' := hplane P F (by simpa [u] using hu_plane)
      have hβ : 0 ≤ (4 : ℝ) / 3 := by positivity
      have hMβ : Mcount P ^ ((4 : ℝ) / 3) ≤
          (ε₀ * Ascale d P.card) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hMnonneg hM hβ
      have hplaneA : ((P.filter (· ∈ F)).card : ℝ) ≤ Ascale d P.card ^ ((4 : ℝ) / 3) := by
        calc
          ((P.filter (· ∈ F)).card : ℝ) ≤ Cplane * Mcount P ^ ((4 : ℝ) / 3) := hplane'
          _ ≤ Cplane * (ε₀ * Ascale d P.card) ^ ((4 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hMβ hCplane.le
          _ = (Cplane * ε₀ ^ ((4 : ℝ) / 3)) *
                Ascale d P.card ^ ((4 : ℝ) / 3) := by
            rw [Real.mul_rpow (le_of_lt hε₀) hAnonneg]
            ring
          _ ≤ Ascale d P.card ^ ((4 : ℝ) / 3) := by
            calc
              (Cplane * ε₀ ^ ((4 : ℝ) / 3)) * Ascale d P.card ^ ((4 : ℝ) / 3) ≤
                  1 * Ascale d P.card ^ ((4 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right hCεpow (Real.rpow_nonneg hAnonneg _)
              _ = Ascale d P.card ^ ((4 : ℝ) / 3) := one_mul _
      have hAplane : Ascale d P.card ^ ((4 : ℝ) / 3) =
          Bscale d P.card ^ ((8 : ℝ) / 3) := by
        rw [hAeq, ← Real.rpow_natCast, ← Real.rpow_mul hBnonneg]
        congr 1
        norm_num
      have hExponent : (8 : ℝ) / 3 ≤ (d : ℝ) - 1 / 3 := by
        have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      calc
        ((P.filter (· ∈ F)).card : ℝ) ≤ Ascale d P.card ^ ((4 : ℝ) / 3) := hplaneA
        _ = Bscale d P.card ^ ((8 : ℝ) / 3) := hAplane
        _ ≤ Bscale d P.card ^ ((d : ℝ) - 1 / 3) :=
          Real.rpow_le_rpow_of_exponent_le hBge hExponent
        _ = (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) := htarget.symm
    · have hu3 : 3 ≤ u := by omega
      let α : ℝ := (u : ℝ) / 2
      have hα : 0 ≤ α := by dsimp [α]; positivity
      have hαone : 1 ≤ α := by
        dsimp [α]
        have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
        linarith
      have hεα : ε₀ ^ α ≤ ε₀ := by
        calc
          ε₀ ^ α ≤ ε₀ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hε₀ hεone hαone
          _ = ε₀ := Real.rpow_one _
      have hCεα : Cflat * ε₀ ^ α ≤ 1 := by
        calc
          Cflat * ε₀ ^ α ≤ Cflat * ε₀ :=
            mul_le_mul_of_nonneg_left hεα hCflat.le
          _ ≤ 1 := hCflatε
      have hMα : Mcount P ^ α ≤ (ε₀ * Ascale d P.card) ^ α :=
        Real.rpow_le_rpow hMnonneg hM hα
      have hflat := (hflatConstantSpec u hu3 hu_lt).2 P F rfl
      have hAalpha : Ascale d P.card ^ α = Bscale d P.card ^ (u : ℝ) := by
        rw [hAeq, ← Real.rpow_natCast, ← Real.rpow_mul hBnonneg]
        congr 1
        dsimp [α]
        ring
      have hcapB : ((P.filter (· ∈ F)).card : ℝ) ≤ Bscale d P.card ^ (u : ℝ) := by
        calc
          ((P.filter (· ∈ F)).card : ℝ) ≤ flatConstant u * Mcount P ^ α := by
            simpa [α] using hflat
          _ ≤ Cflat * Mcount P ^ α :=
            mul_le_mul_of_nonneg_right (hflatConstant_le u hu_lt)
              (Real.rpow_nonneg hMnonneg α)
          _ ≤ Cflat * (ε₀ * Ascale d P.card) ^ α :=
            mul_le_mul_of_nonneg_left hMα hCflat.le
          _ = (Cflat * ε₀ ^ α) * Ascale d P.card ^ α := by
            rw [Real.mul_rpow (le_of_lt hε₀) hAnonneg]
            ring
          _ ≤ Ascale d P.card ^ α := by
            calc
              (Cflat * ε₀ ^ α) * Ascale d P.card ^ α ≤
                  1 * Ascale d P.card ^ α :=
                mul_le_mul_of_nonneg_right hCεα (Real.rpow_nonneg hAnonneg α)
              _ = Ascale d P.card ^ α := one_mul _
          _ = Bscale d P.card ^ (u : ℝ) := hAalpha
      have hExponent : (u : ℝ) ≤ (d : ℝ) - 1 / 3 := by
        have huNat : u + 1 ≤ d := by omega
        have huCast : (u : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast huNat
        linarith
      calc
        ((P.filter (· ∈ F)).card : ℝ) ≤ Bscale d P.card ^ (u : ℝ) := hcapB
        _ ≤ Bscale d P.card ^ ((d : ℝ) - 1 / 3) :=
          Real.rpow_le_rpow_of_exponent_le hBge hExponent
        _ = (P.card : ℝ) * Bscale d P.card ^ (-(1 / 3 : ℝ)) := htarget.symm
open Classical in
open Classical Filter in
theorem card_inter_flat_le_rpow (hd : 3 ≤ d) (hIH : IH d) (u : ℕ) (hu3 : 3 ≤ u)
    (hud : u < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ Ascale d P.card →
      ∀ F : AffineSubspace ℝ (RPoint d), Module.finrank ℝ F.direction = u →
        ((P.filter (· ∈ F)).card : ℝ) ≤ Bscale d P.card ^ ((u : ℝ) + ε) := by
  classical
  obtain ⟨C, hC, hcap⟩ := card_inter_flat_le_of_IH hIH u hu3 hud
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  let γ : ℝ := (1 / (d : ℝ)) * ε
  have hγ : 0 < γ := by
    dsimp [γ]
    positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop atTop := by
    exact (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hCeventually : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ γ :=
    htend.eventually (eventually_ge_atTop C)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hCeventually
  let N₁ : ℕ := max N₀ 1
  refine ⟨N₁, ?_⟩
  intro P hPN hMP F hF
  let α : ℝ := (u : ℝ) / 2
  have hα : 0 ≤ α := by
    dsimp [α]
    positivity
  have hNcard : (N₁ : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hPN
  have hPone : 1 ≤ P.card := le_trans (le_max_right N₀ 1) hPN
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    exact_mod_cast (show 0 < P.card by omega)
  have hCscale : C ≤ Bscale d P.card ^ ε := by
    unfold Bscale
    rw [← Real.rpow_mul (Nat.cast_nonneg P.card)]
    calc
      C ≤ (N₁ : ℝ) ^ γ := hN₀ N₁ (le_max_left N₀ 1)
      _ ≤ (P.card : ℝ) ^ γ :=
        Real.rpow_le_rpow (Nat.cast_nonneg N₁) hNcard hγ.le
  have hAeq : Ascale d P.card = Bscale d P.card ^ 2 := by
    unfold Ascale Bscale
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg P.card)]
    congr 1
    push_cast
    ring
  have hBpos : 0 < Bscale d P.card := by
    unfold Bscale
    exact Real.rpow_pos_of_pos hPpos _
  have hBnonneg : 0 ≤ Bscale d P.card := hBpos.le
  have hAalpha : Ascale d P.card ^ α = Bscale d P.card ^ (u : ℝ) := by
    rw [hAeq, ← Real.rpow_natCast, ← Real.rpow_mul hBnonneg]
    congr 1
    dsimp [α]
    ring
  have hMge : (1 : ℝ) ≤ Mcount P := by
    unfold Mcount
    have hD : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
    linarith
  have hMnonneg : 0 ≤ Mcount P := le_trans (by norm_num) hMge
  have hMpow : Mcount P ^ α ≤ Ascale d P.card ^ α :=
    Real.rpow_le_rpow hMnonneg hMP hα
  have hMpowNonneg : 0 ≤ Mcount P ^ α := Real.rpow_nonneg hMnonneg α
  have hBpowNonneg : 0 ≤ Bscale d P.card ^ ε := Real.rpow_nonneg hBnonneg ε
  calc
    ((P.filter (· ∈ F)).card : ℝ) ≤ C * Mcount P ^ α := by
      simpa [α] using hcap P F hF
    _ ≤ Bscale d P.card ^ ε * Mcount P ^ α :=
      mul_le_mul_of_nonneg_right hCscale hMpowNonneg
    _ ≤ Bscale d P.card ^ ε * Ascale d P.card ^ α :=
      mul_le_mul_of_nonneg_left hMpow hBpowNonneg
    _ = Bscale d P.card ^ ε * Bscale d P.card ^ (u : ℝ) := by rw [hAalpha]
    _ = Bscale d P.card ^ ((u : ℝ) + ε) := by
      rw [← Real.rpow_add hBpos]
      ring
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.RadiusFibers
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem card_le_image_card_mul_of_real_fiber_bound {α β : Type*}
    (S : Finset α) (f : α → β) (K : ℝ)
    (hfiber : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ (S.image f).card * K := by
  classical
  calc
    (S.card : ℝ) = ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _ ∈ S.image f, K := Finset.sum_le_sum hfiber
    _ = (S.image f).card * K := by simp
open Classical in
theorem card_le_two_mul_sq_mul_of_sparse_projections {α β γ : Type*}
    (S : Finset α) (f : α → β) (g : α → γ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hfirst : ((S.image f).card : ℝ) ≤ M)
    (hsecond : ∀ b ∈ S.image f, (((S.filter fun a => f a = b).image g).card : ℝ) ≤ 2 * M)
    (hjoint : ∀ b ∈ S.image f, ∀ c,
      ((S.filter fun a => f a = b ∧ g a = c).card : ℝ) ≤ K) :
    (S.card : ℝ) ≤ 2 * M ^ 2 * K := by
  classical
  have hfiber : ∀ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) ≤ 2 * M * K := by
    intro b hb
    have h := card_le_image_card_mul_of_real_fiber_bound (S.filter fun a => f a = b) g K (by
      intro c _
      have heq : ((S.filter fun a => f a = b).filter fun a => g a = c) =
          (S.filter fun a => f a = b ∧ g a = c) := by
        ext a
        simp only [Finset.mem_filter]
        tauto
      rw [heq]
      exact hjoint b hb c)
    exact h.trans (mul_le_mul_of_nonneg_right (hsecond b hb) hK)
  calc
    (S.card : ℝ) ≤ (S.image f).card * (2 * M * K) :=
      card_le_image_card_mul_of_real_fiber_bound S f (2 * M * K) hfiber
    _ ≤ M * (2 * M * K) := by gcongr
    _ = 2 * M ^ 2 * K := by ring
open Classical in
theorem card_radius_values_le (P : Finset (RPoint d)) (p : RPoint d) (hp : p ∈ P) :
    ((P.image fun z => dist z p).card : ℝ) ≤ Mcount P := by
  classical
  have hsubset : (P.image fun z => dist z p) ⊆ insert 0 (distanceSet P) := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
    by_cases hzp : z = p
    · simp [hzp]
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(z, p), Finset.mem_offDiag.mpr ⟨hz, hp, hzp⟩, rfl⟩
  have hcard : (P.image fun z => dist z p).card ≤ (distanceSet P).card + 1 :=
    (Finset.card_le_card hsubset).trans (Finset.card_insert_le _ _)
  simpa only [Mcount, distinctDistances, Nat.cast_add, Nat.cast_one] using
    (Nat.cast_le.mpr hcard : ((P.image fun z => dist z p).card : ℝ) ≤
      ((distanceSet P).card + 1 : ℕ))
open Classical in
def radiusProjectionFiber (P : Finset (RPoint d)) (p : RPoint d)
    (U : Submodule ℝ (RPoint d)) (r : ℝ) (v : U) : Finset (RPoint d) :=
  P.filter fun z => dist z p = r ∧ U.orthogonalProjectionOnto z = v
open Classical in
theorem radiusProjectionFiber_sphere (P : Finset (RPoint d)) (p : RPoint d)
    (U : Submodule ℝ (RPoint d)) (r : ℝ) (v : U)
    (hne : (radiusProjectionFiber P p U r v).Nonempty) :
    ∃ (F : AffineSubspace ℝ (RPoint d)) (c : RPoint d) (s : ℝ),
      F.direction = Uᗮ ∧ c ∈ F ∧
      radiusProjectionFiber P p U r v ⊆ P.filter fun z => z ∈ F ∧ dist z c = s := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨_, hrad₀, hproj₀⟩ := Finset.mem_filter.mp hz₀
  let F := AffineSubspace.mk' z₀ Uᗮ
  let c : RPoint d := EuclideanGeometry.orthogonalProjection F p
  have hz₀F : z₀ ∈ F := AffineSubspace.self_mem_mk' _ _
  have hmem : ∀ z ∈ radiusProjectionFiber P p U r v, z ∈ F := by
    intro z hz
    obtain ⟨_, _, hproj⟩ := Finset.mem_filter.mp hz
    apply AffineSubspace.mem_mk'.mpr
    change z - z₀ ∈ Uᗮ
    apply U.orthogonalProjectionOnto_eq_zero_iff.mp
    rw [map_sub, hproj, hproj₀, sub_self]
  refine ⟨F, c, dist z₀ c, AffineSubspace.direction_mk' _ _,
    (EuclideanGeometry.orthogonalProjection F p).property, ?_⟩
  intro z hz
  obtain ⟨hzP, hrad, _⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨hzP, hmem z hz, ?_⟩
  have h₀ := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
    p hz₀F
  have h := EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq
    p (hmem z hz)
  change dist z₀ p * dist z₀ p = dist z₀ c * dist z₀ c + dist p c * dist p c at h₀
  change dist z p * dist z p = dist z c * dist z c + dist p c * dist p c at h
  have heq : dist z c ^ 2 = dist z₀ c ^ 2 := by rw [hrad₀] at h₀; rw [hrad] at h; nlinarith
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp heq
open Classical in
theorem card_sphere_inter_flat_le_two (P : Finset (RPoint d))
    (F : AffineSubspace ℝ (RPoint d)) (p : RPoint d) (r : ℝ)
    (hF : Module.finrank ℝ F.direction ≤ 1) :
    (P.filter fun z => z ∈ F ∧ dist z p = r).card ≤ 2 := by
  classical
  let T := P.filter fun z => z ∈ F ∧ dist z p = r
  by_cases hT : T.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hT
    obtain ⟨_, hz₀F, hz₀r⟩ := Finset.mem_filter.mp hz₀
    obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := F.direction)).mp hF
    let sphere : EuclideanGeometry.Sphere (RPoint d) := ⟨p, r⟩
    have hz₀s : z₀ ∈ sphere := by
      simpa [EuclideanGeometry.mem_sphere, sphere, dist_comm] using hz₀r
    have hsubset : T ⊆ {z₀, sphere.secondInter z₀ (v : RPoint d)} := by
      intro z hz
      obtain ⟨_, hzF, hzr⟩ := Finset.mem_filter.mp hz
      have hdiff : z - z₀ ∈ F.direction := by
        simpa only [vsub_eq_sub] using F.vsub_mem_direction hzF hz₀F
      obtain ⟨t, ht⟩ := hv ⟨z - z₀, hdiff⟩
      have hzline : z ∈ AffineSubspace.mk' z₀ (ℝ ∙ (v : RPoint d)) := by
        apply AffineSubspace.mem_mk'.mpr
        change z - z₀ ∈ ℝ ∙ (v : RPoint d)
        exact Submodule.mem_span_singleton.mpr ⟨t, congrArg Subtype.val ht⟩
      have hzs : z ∈ sphere := by
        simpa [EuclideanGeometry.mem_sphere, sphere, dist_comm] using hzr
      have heq := (sphere.eq_or_eq_secondInter_of_mem_mk'_span_singleton_iff_mem hz₀s hzline).mpr hzs
      simpa only [Finset.mem_insert, Finset.mem_singleton] using heq
    exact (Finset.card_le_card hsubset).trans (by simp only [Finset.card_le_two])
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hT
    change T.card ≤ 2
    rw [hempty, Finset.card_empty]
    omega
open Classical in
theorem card_radiusProjectionFiber_le_two (P : Finset (RPoint d)) (p : RPoint d)
    (U : Submodule ℝ (RPoint d)) (r : ℝ) (v : U)
    (hU : Module.finrank ℝ Uᗮ ≤ 1) :
    (radiusProjectionFiber P p U r v).card ≤ 2 := by
  classical
  by_cases hne : (radiusProjectionFiber P p U r v).Nonempty
  · obtain ⟨F, c, s, hdir, _, hsubset⟩ := radiusProjectionFiber_sphere P p U r v hne
    exact (Finset.card_le_card hsubset).trans
      (card_sphere_inter_flat_le_two P F c s (by rw [hdir]; exact hU))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega
open Classical in
theorem card_radiusProjectionFiber_le_circle (P : Finset (RPoint d)) (p : RPoint d)
    (U : Submodule ℝ (RPoint d)) (r : ℝ) (v : U)
    (hU : Module.finrank ℝ Uᗮ = 2) :
    ((radiusProjectionFiber P p U r v).card : ℝ) ≤ 2 * Mcount P - 1 := by
  classical
  by_cases hne : (radiusProjectionFiber P p U r v).Nonempty
  · obtain ⟨F, c, s, hdir, hc, hsubset⟩ := radiusProjectionFiber_sphere P p U r v hne
    exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
      (card_inter_circle_le P F (by rw [hdir]; exact hU) c hc s)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    dsimp [Mcount]
    have h := Nat.cast_nonneg (α := ℝ) (distinctDistances P)
    linarith
open Classical in
theorem exists_radiusProjectionFiber_bound (hIH : IH d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)) (p : RPoint d)
      (U : Submodule ℝ (RPoint d)), 4 ≤ Module.finrank ℝ U → ∀ (r : ℝ) (v : U),
        ((radiusProjectionFiber P p U r v).card : ℝ) ≤
          C * Mcount P ^ ((d : ℝ) / 2 - 2) := by
  classical
  let constant : Fin d → ℝ := fun i => if h : 3 ≤ i.val then
    (card_inter_flat_le_of_IH hIH i.val h i.isLt).choose else 2
  have hpositive : ∀ i : Fin d, 0 < constant i := by
    intro i
    dsimp [constant]
    split_ifs with hi
    · exact (card_inter_flat_le_of_IH hIH i.val hi i.isLt).choose_spec.1
    · norm_num
  have hlocal : ∀ i : Fin d, 3 ≤ i.val →
      ∀ (P : Finset (RPoint d)) (F : AffineSubspace ℝ (RPoint d)),
        Module.finrank ℝ F.direction = i.val →
        ((P.filter (· ∈ F)).card : ℝ) ≤ constant i * Mcount P ^ ((i.val : ℝ) / 2) := by
    intro i hi P F hF
    simpa only [constant, dif_pos hi] using
      (card_inter_flat_le_of_IH hIH i.val hi i.isLt).choose_spec.2 P F hF
  let C : ℝ := 2 + ∑ i : Fin d, constant i
  have hsum : 0 ≤ ∑ i : Fin d, constant i :=
    Finset.sum_nonneg fun i _ => (hpositive i).le
  have hC2 : 2 ≤ C := by dsimp [C]; linarith
  have hCi : ∀ i : Fin d, constant i ≤ C := by
    intro i
    have hi : constant i ≤ ∑ j : Fin d, constant j :=
      Finset.single_le_sum (fun j _ => (hpositive j).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ⟨C, by linarith, ?_⟩
  intro P p U hU r v
  let u := Module.finrank ℝ Uᗮ
  have hdim : Module.finrank ℝ U + u = d := by
    simpa only [u, RPoint, finrank_euclideanSpace_fin] using U.finrank_add_finrank_orthogonal
  have hdimR : (Module.finrank ℝ U : ℝ) + (u : ℝ) = (d : ℝ) := by exact_mod_cast hdim
  have hUR : (4 : ℝ) ≤ Module.finrank ℝ U := by exact_mod_cast hU
  have hM : 1 ≤ Mcount P := by
    dsimp [Mcount]
    have h := Nat.cast_nonneg (α := ℝ) (distinctDistances P)
    linarith
  have hM0 : 0 < Mcount P := by linarith
  have hexp0 : 0 ≤ (d : ℝ) / 2 - 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  by_cases hu1 : u ≤ 1
  · have hfiber : ((radiusProjectionFiber P p U r v).card : ℝ) ≤ 2 := by
      exact_mod_cast card_radiusProjectionFiber_le_two P p U r v hu1
    have hpow := Real.one_le_rpow hM hexp0
    calc
      _ ≤ 2 := hfiber
      _ ≤ 2 * Mcount P ^ ((d : ℝ) / 2 - 2) := by linarith
      _ ≤ C * Mcount P ^ ((d : ℝ) / 2 - 2) :=
        mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hM0.le _)
  · by_cases hu2 : u = 2
    · have huR : (u : ℝ) = 2 := by exact_mod_cast hu2
      have hexp1 : 1 ≤ (d : ℝ) / 2 - 2 := by linarith
      calc
        _ ≤ 2 * Mcount P - 1 := card_radiusProjectionFiber_le_circle P p U r v hu2
        _ ≤ 2 * Mcount P := by linarith
        _ = 2 * Mcount P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ ≤ 2 * Mcount P ^ ((d : ℝ) / 2 - 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM hexp1) (by norm_num)
        _ ≤ C * Mcount P ^ ((d : ℝ) / 2 - 2) :=
          mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hM0.le _)
    · have hu3 : 3 ≤ u := by omega
      have hud : u < d := by omega
      have hexp : (u : ℝ) / 2 ≤ (d : ℝ) / 2 - 2 := by linarith
      by_cases hne : (radiusProjectionFiber P p U r v).Nonempty
      · obtain ⟨F, c, s, hdir, _, hsubset⟩ := radiusProjectionFiber_sphere P p U r v hne
        have hflat : radiusProjectionFiber P p U r v ⊆ P.filter (· ∈ F) := by
          intro z hz
          obtain ⟨hzP, hzF, _⟩ := Finset.mem_filter.mp (hsubset hz)
          exact Finset.mem_filter.mpr ⟨hzP, hzF⟩
        calc
          _ ≤ ((P.filter (· ∈ F)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hflat)
          _ ≤ constant ⟨u, hud⟩ * Mcount P ^ ((u : ℝ) / 2) :=
            hlocal ⟨u, hud⟩ hu3 P F (by rw [hdir])
          _ ≤ C * Mcount P ^ ((d : ℝ) / 2 - 2) :=
            mul_le_mul (hCi ⟨u, hud⟩)
              (Real.rpow_le_rpow_of_exponent_le hM hexp)
              (Real.rpow_nonneg hM0.le _) (by linarith)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
open Classical in
theorem exists_rich_radius_of_large_card (hIH : IH d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)) (p : RPoint d), p ∈ P →
      ∀ U : Submodule ℝ (RPoint d), 4 ≤ Module.finrank ℝ U →
      2 * C * Mcount P ^ ((d : ℝ) / 2) < P.card →
      ∃ r ∈ P.image (fun z => dist z p),
        2 * Mcount P ≤ (((P.filter fun z => dist z p = r).image
          U.orthogonalProjectionOnto).card : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_radiusProjectionFiber_bound hIH
  refine ⟨C, hC, ?_⟩
  intro P p hp U hU hcard
  by_contra! hsparse
  have hM : 0 < Mcount P := by
    dsimp [Mcount]
    positivity
  have h := card_le_two_mul_sq_mul_of_sparse_projections P (fun z => dist z p)
    U.orthogonalProjectionOnto (Mcount P) (C * Mcount P ^ ((d : ℝ) / 2 - 2))
    hM.le (by positivity) (card_radius_values_le P p hp)
    (fun r hr => by
      convert (hsparse r hr).le using 1
      congr 2
      ext w
      simp only [Finset.mem_image, Finset.mem_filter])
    (fun r _ v => by
      convert hbound P p U hU r v using 1
      unfold radiusProjectionFiber
      congr 2
      ext z
      simp only [Finset.mem_filter])
  have hpow : Mcount P ^ (2 : ℕ) * Mcount P ^ ((d : ℝ) / 2 - 2) =
      Mcount P ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hM]
    congr 1
    push_cast
    ring
  have hupper : (P.card : ℝ) ≤ 2 * C * Mcount P ^ ((d : ℝ) / 2) := by
    calc
      _ ≤ 2 * Mcount P ^ 2 * (C * Mcount P ^ ((d : ℝ) / 2 - 2)) := h
      _ = 2 * C * (Mcount P ^ 2 * Mcount P ^ ((d : ℝ) / 2 - 2)) := by ring
      _ = _ := by rw [hpow]
  exact not_lt_of_ge hupper hcard
theorem exists_small_ratio_for_radius_bound (hd : 3 ≤ d) (C : ℝ) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Finset (RPoint d), 0 < P.card →
      Mcount P ≤ ε * Ascale d P.card →
        2 * C * Mcount P ^ ((d : ℝ) / 2) < P.card := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : (2 : ℝ) / d * ((d : ℝ) / 2) = 1 := by
    field_simp [ne_of_gt hd0]
  let ε : ℝ := (1 / (4 * C)) ^ ((2 : ℝ) / d)
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεpow : ε ^ ((d : ℝ) / 2) = 1 / (4 * C) := by
    dsimp [ε]
    rw [← Real.rpow_mul (by positivity), he, Real.rpow_one]
  refine ⟨ε, hε, ?_⟩
  intro P hP hMP
  have hN : (0 : ℝ) < P.card := by exact_mod_cast hP
  have hA : 0 < Ascale d P.card := Real.rpow_pos_of_pos hN _
  have hApow : Ascale d P.card ^ ((d : ℝ) / 2) = (P.card : ℝ) := by
    dsimp [Ascale]
    rw [← Real.rpow_mul hN.le, he, Real.rpow_one]
  have hM : 0 < Mcount P := by dsimp [Mcount]; positivity
  calc
    _ ≤ 2 * C * (ε * Ascale d P.card) ^ ((d : ℝ) / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hM.le hMP (by positivity)
    _ = (P.card : ℝ) / 2 := by
      rw [Real.mul_rpow hε.le hA.le, hεpow, hApow]
      field_simp [ne_of_gt hC] <;> ring
    _ < (P.card : ℝ) := by linarith
open Classical in
theorem exists_rich_radius_of_small_ratio (hd : 3 ≤ d) (hIH : IH d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Finset (RPoint d)) (p : RPoint d), p ∈ P →
      Mcount P ≤ ε * Ascale d P.card →
      ∀ U : Submodule ℝ (RPoint d), 4 ≤ Module.finrank ℝ U →
      ∃ r ∈ P.image (fun z => dist z p),
        2 * Mcount P ≤ (((P.filter fun z => dist z p = r).image
          U.orthogonalProjectionOnto).card : ℝ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_rich_radius_of_large_card hIH
  obtain ⟨ε, hε, hsmall⟩ := exists_small_ratio_for_radius_bound hd C hC
  refine ⟨ε, hε, ?_⟩
  intro P p hp hMP U hU
  exact hbound P p hp U hU (hsmall P (Finset.card_pos.mpr ⟨p, hp⟩) hMP)
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.SmallSpan
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem exists_small_flat_quadratic_bound (hd : 3 ≤ d) (hIH : IH d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)), 1 ≤ P.card →
      Mcount P ≤ Ascale d P.card → ∀ F : AffineSubspace ℝ (RPoint d),
      Module.finrank ℝ F.direction ≤ 3 →
        ((P.filter (· ∈ F)).card : ℝ) ≤ C * Ascale d P.card ^ (2 : ℕ) := by
  classical
  obtain ⟨C₂, hC₂, hplane⟩ := card_inter_plane_le (d := d)
  let C₃ : ℝ := if h : 3 < d then (card_inter_flat_le_of_IH hIH 3 (by omega) h).choose else 1
  have hC₃ : 0 < C₃ := by
    dsimp [C₃]
    split_ifs with h
    · exact (card_inter_flat_le_of_IH hIH 3 (by omega) h).choose_spec.1
    · norm_num
  let C := 2 + C₂ + C₃
  have hC2 : 2 ≤ C := by dsimp [C]; linarith
  have hCplane : C₂ ≤ C := by dsimp [C]; linarith
  have hCthree : C₃ ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro P hP hMA F hF
  have hN : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hA : 1 ≤ Ascale d P.card := Real.one_le_rpow hN (by positivity)
  have hA₀ : 0 ≤ Ascale d P.card := by linarith
  have hM₀ : 0 ≤ Mcount P := by dsimp [Mcount]; positivity
  by_cases hline : Module.finrank ℝ F.direction ≤ 1
  · calc
      _ ≤ 2 * Mcount P - 1 := card_inter_line_le P F hline
      _ ≤ 2 * Ascale d P.card := by linarith
      _ ≤ 2 * Ascale d P.card ^ (2 : ℕ) := by nlinarith
      _ ≤ C * Ascale d P.card ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
  · by_cases hdim2 : Module.finrank ℝ F.direction = 2
    · calc
        _ ≤ C₂ * Mcount P ^ ((4 : ℝ) / 3) := hplane P F hdim2
        _ ≤ C₂ * Ascale d P.card ^ ((4 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM₀ hMA (by norm_num)) hC₂.le
        _ ≤ C₂ * Ascale d P.card ^ (2 : ℕ) := by
          apply mul_le_mul_of_nonneg_left _ hC₂.le
          simpa only [Real.rpow_two] using
            Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (4 : ℝ) / 3 ≤ 2)
        _ ≤ C * Ascale d P.card ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right hCplane (sq_nonneg _)
    · have hdim3 : Module.finrank ℝ F.direction = 3 := by omega
      by_cases h3d : 3 < d
      · have hflat : ((P.filter (· ∈ F)).card : ℝ) ≤ C₃ * Mcount P ^ ((3 : ℝ) / 2) := by
          simpa only [C₃, dif_pos h3d, Nat.cast_ofNat] using
            (card_inter_flat_le_of_IH hIH 3 (by omega) h3d).choose_spec.2 P F hdim3
        calc
          _ ≤ C₃ * Mcount P ^ ((3 : ℝ) / 2) := hflat
          _ ≤ C₃ * Ascale d P.card ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM₀ hMA (by norm_num)) hC₃.le
          _ ≤ C₃ * Ascale d P.card ^ (2 : ℕ) := by
            apply mul_le_mul_of_nonneg_left _ hC₃.le
            simpa only [Real.rpow_two] using
              Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (3 : ℝ) / 2 ≤ 2)
          _ ≤ C * Ascale d P.card ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right hCthree (sq_nonneg _)
      · have hd3 : d = 3 := by omega
        have hNcap : (P.card : ℝ) ≤ Ascale d P.card ^ (2 : ℕ) := by
          have hexp : (2 : ℝ) / d * 2 = 4 / 3 := by rw [hd3]; norm_num
          rw [Ascale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg P.card)]
          norm_num only [Nat.cast_ofNat]
          rw [hexp]
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1 : ℝ) ≤ 4 / 3)
        calc
          _ ≤ (P.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
          _ ≤ Ascale d P.card ^ (2 : ℕ) := hNcap
          _ ≤ C * Ascale d P.card ^ (2 : ℕ) := by
            have hC1 : 1 ≤ C := by linarith
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hC1
              (sq_nonneg (Ascale d P.card))
open Classical in
theorem exists_small_span_quadratic_bound (hd : 3 ≤ d) (hIH : IH d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)), 1 ≤ P.card →
      Mcount P ≤ Ascale d P.card → ∀ (p : RPoint d) (T : Finset (RPoint d)),
      T ⊆ P → ∀ U : Submodule ℝ (RPoint d), Module.finrank ℝ U ≤ 3 →
      (∀ q ∈ T, q - p ∈ U) → (T.card : ℝ) ≤ C * Ascale d P.card ^ (2 : ℕ) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_small_flat_quadratic_bound hd hIH
  refine ⟨C, hC, ?_⟩
  intro P hP hMA p T hTP U hU hTU
  let F := AffineSubspace.mk' p U
  have hsubset : T ⊆ P.filter (· ∈ F) := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨hTP hq,
      AffineSubspace.mem_mk'.mpr (by simpa only [vsub_eq_sub] using hTU q hq)⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
    (hbound P hP hMA F (by rw [AffineSubspace.direction_mk']; exact hU))
theorem direction_bound_of_quadratic_bound (T : Finset (RPoint d)) (C A degree : ℝ)
    (a : ℕ) (hC : 0 ≤ C) (hA : 1 ≤ A) (hdegree : 1 ≤ degree) (ha : 2 ≤ a)
    (hT : (T.card : ℝ) ≤ C * A ^ (2 : ℕ)) :
    (T.card : ℝ) ≤ C * degree * A ^ a := by
  calc
    _ ≤ C * A ^ (2 : ℕ) := hT
    _ ≤ C * A ^ a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA ha) hC
    _ ≤ C * degree * A ^ a := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith : 0 ≤ A) _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdegree hC
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.RadiusRepresentatives
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Reduction
open Classical in
theorem exists_injective_representatives {α β : Type*} (S : Finset α) (f : α → β) :
    ∃ T : Finset α, T ⊆ S ∧ (T : Set α).InjOn f ∧ T.image f = S.image f := by
  classical
  let pick : S.image f → α := fun v => (Finset.mem_image.mp v.property).choose
  have hpick : ∀ v : S.image f, pick v ∈ S ∧ f (pick v) = v.val := by
    intro v
    exact (Finset.mem_image.mp v.property).choose_spec
  let T := Finset.univ.image pick
  have hsubset : T ⊆ S := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick v).1
  have hinj : (T : Set α).InjOn f := by
    intro x hx y hy hxy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    have hvw : v = w := Subtype.ext (by rwa [(hpick v).2, (hpick w).2] at hxy)
    exact congrArg pick hvw
  refine ⟨T, hsubset, hinj, ?_⟩
  apply Finset.Subset.antisymm
  · exact Finset.image_subset_image hsubset
  · intro v hv
    refine Finset.mem_image.mpr ⟨pick ⟨v, hv⟩, ?_, (hpick ⟨v, hv⟩).2⟩
    exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
open Classical in
theorem exists_radius_representatives {d : ℕ} (P : Finset (RPoint d)) (p : RPoint d)
    (U : Submodule ℝ (RPoint d)) (r : ℝ) :
    ∃ Z : Finset (RPoint d), Z ⊆ P.filter (fun z => dist z p = r) ∧
      Z.card = ((P.filter fun z => dist z p = r).image U.orthogonalProjectionOnto).card ∧
      ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
        U.orthogonalProjectionOnto z ≠ U.orthogonalProjectionOnto z' := by
  classical
  obtain ⟨Z, hZ, hinj, himage⟩ := exists_injective_representatives
    (P.filter fun z => dist z p = r) U.orthogonalProjectionOnto
  refine ⟨Z, hZ, ?_, ?_⟩
  · calc
      Z.card = (Z.image U.orthogonalProjectionOnto).card :=
        (Finset.card_image_iff.mpr hinj).symm
      _ = _ := by
        convert congrArg Finset.card himage using 1 <;>
          congr 1 <;> ext w <;> simp only [Finset.mem_image, Finset.mem_filter]
  · intro z hz z' hz' hne heq
    exact hne (hinj hz hz' heq)
theorem mem_pair_of_mem_star {d : ℕ} {G : Finset (RPoint d × RPoint d)}
    {p q : RPoint d} (hq : q ∈ star G p) : (p, q) ∈ G := by
  classical
  obtain ⟨e, he, hq⟩ := Finset.mem_image.mp hq
  obtain ⟨heG, hep⟩ := Finset.mem_filter.mp he
  have heq : e = (p, q) := Prod.ext hep hq
  rwa [heq] at heG
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.RichRadius
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem exists_rich_span_direction_bound (hd : 3 ≤ d) (hIH : IH d)
    (hsections : Request.DirectionHyperplaneSections d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : Finset (RPoint d)) (p : RPoint d), p ∈ P →
      Mcount P ≤ ε * Ascale d P.card → ∀ (T : Finset (RPoint d)), T ⊆ P →
      4 ≤ Module.finrank ℝ (Submodule.span ℝ
        ((fun q => q - p) '' (T : Set (RPoint d)))) →
      ∀ (Y : ProjectiveVariety d), Y.IsIrreducible → 1 ≤ Y.dimension →
        0 ≤ (Y.degree : ℝ) → (∀ q ∈ T, DirMem Y p q) → ∀ (C : ℝ), 0 ≤ C →
      (∀ V : ProjectiveVariety d, V.IsIrreducible → V.dimension + 1 = Y.dimension →
        ((T.filter fun q => DirMem V p q).card : ℝ) ≤
          C * (V.degree : ℝ) * Ascale d P.card ^ (Y.dimension - 1)) →
      (T.card : ℝ) ≤ 2 * C * (Y.degree : ℝ) * Ascale d P.card ^ Y.dimension := by
  classical
  obtain ⟨εr, hεr, hradius⟩ := exists_rich_radius_of_small_ratio hd hIH
  refine ⟨min 1 εr, lt_min (by norm_num) hεr, ?_⟩
  intro P p hp hMP T hTP hspan Y hY ha hdegree hdir C hC hcap
  let U := Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))
  have hA : 0 ≤ Ascale d P.card := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM : 0 < Mcount P := by dsimp [Mcount]; positivity
  have hMA : Mcount P ≤ Ascale d P.card := hMP.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 εr) hA)
  have hMr : Mcount P ≤ εr * Ascale d P.card :=
    hMP.trans (mul_le_mul_of_nonneg_right (min_le_right 1 εr) hA)
  obtain ⟨r, _, hlarge⟩ := hradius P p hp hMr U hspan
  obtain ⟨Z, hZ, hcard, hproj⟩ := exists_radius_representatives P p U r
  have hlargeZ : 2 * Mcount P ≤ (Z.card : ℝ) := by
    rw [hcard]
    exact hlarge
  have hZP : Z ⊆ P := hZ.trans (Finset.filter_subset _ _)
  have hZne : Z.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < Z.card := lt_of_lt_of_le (by positivity) hlargeZ
    exact_mod_cast hpos
  apply direction_count_of_rich_radius_sections p T Z Y (Ascale d P.card) (Mcount P) C
    hA hM hMA hC hdegree ha hdir hZne
  · intro z hz z' hz'
    exact (Finset.mem_filter.mp (hZ hz)).2.trans (Finset.mem_filter.mp (hZ hz')).2.symm
  · exact hproj
  · intro q hq
    simpa only [pointDistancePairs, dist_comm] using
      pointDistancePairs_lower_bound P Z q hZP (hTP hq) hlargeZ
  · intro n hn
    obtain ⟨F, hF, hdegreeF, hcover⟩ := hsections Y hY ha n hn
    exact ⟨F, hF, hdegreeF, fun q hq hinner => hcover p q (hdir q hq) hinner⟩
  · exact hcap
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.DirectionInduction
noncomputable section
namespace DistinctDistances
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
theorem direction_caps_core (hd : 3 ≤ d) (hIH : IH d)
    (hbasics : Request.DirectionVarietyBasics d) (hzero : Request.ZeroDimDirectionLocus d)
    (hsections : Request.DirectionHyperplaneSections d) (hcurves : Request.CurveLinearSections d)
    (H K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ P : Finset (RPoint d), 1 ≤ P.card → Mcount P ≤ ε * Ascale d P.card →
      ∀ G : Finset (RPoint d × RPoint d), IsSymmSelection P G →
        (∀ e ∈ G, ((P.filter (· ∈ affineSpan ℝ {e.1, e.2})).card : ℝ) ≤ H) →
        (∀ p : RPoint d, ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = 1 →
          SpansAtMostPlane Y →
          (((star G p).filter fun q => DirMem Y p q).card : ℝ) ≤
            K * Ascale d P.card * (Y.degree : ℝ)) →
        ∀ p : RPoint d, ∀ Y : ProjectiveVariety d, Y.IsIrreducible →
          (((star G p).filter fun q => DirMem Y p q).card : ℝ) ≤
            C * (Y.degree : ℝ) * Ascale d P.card ^ Y.dimension := by
  classical
  obtain ⟨Csmall, hCsmall, hsmall⟩ := exists_small_span_quadratic_bound hd hIH
  obtain ⟨εr, hεr, hrich⟩ := exists_rich_span_direction_bound hd hIH hsections
  let base : ℝ := Csmall + 1 + |H| + |K|
  have hbase : 0 < base := by dsimp [base]; positivity
  have hbaseSmall : Csmall ≤ base := by dsimp [base]; nlinarith [abs_nonneg H, abs_nonneg K]
  have hbaseH : |H| ≤ base := by dsimp [base]; nlinarith [abs_nonneg K]
  have hbaseCurve : 1 + |H| + |K| ≤ base := by dsimp [base]; linarith
  refine ⟨(2 : ℝ) ^ d * base, by positivity, min 1 εr, lt_min (by norm_num) hεr, ?_⟩
  intro P hP hMP G hG hlight hgreedy p
  let A := Ascale d P.card
  have hN : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
  have hA : 1 ≤ A := Real.one_le_rpow hN (by positivity)
  have hA₀ : 0 ≤ A := by linarith
  have hMA : Mcount P ≤ A := hMP.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 εr) hA₀)
  have hMr : Mcount P ≤ εr * A :=
    hMP.trans (mul_le_mul_of_nonneg_right (min_le_right 1 εr) hA₀)
  have hstarP : star G p ⊆ P := by
    intro q hq
    exact (Finset.mem_offDiag.mp (hG.1 (mem_pair_of_mem_star hq))).2.1
  have hline : ∀ q ∈ star G p,
      ((P.filter (· ∈ affineSpan ℝ {p, q})).card : ℝ) ≤ H := by
    intro q hq
    exact hlight (p, q) (mem_pair_of_mem_star hq)
  have hind : ∀ a : ℕ, ∀ Y : ProjectiveVariety d, Y.IsIrreducible → Y.dimension = a →
      (((star G p).filter fun q => DirMem Y p q).card : ℝ) ≤
        (2 : ℝ) ^ a * base * (Y.degree : ℝ) * A ^ a := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro Y hY hdim
      let T := (star G p).filter fun q => DirMem Y p q
      have hTstar : T ⊆ star G p := Finset.filter_subset _ _
      have hTP : T ⊆ P := hTstar.trans hstarP
      have hdir : ∀ q ∈ T, DirMem Y p q := fun q hq => (Finset.mem_filter.mp hq).2
      have hdegree₁ : 1 ≤ (Y.degree : ℝ) := (hbasics Y hY).1
      have hdegree : 0 ≤ (Y.degree : ℝ) := by linarith
      change (T.card : ℝ) ≤ (2 : ℝ) ^ a * base * (Y.degree : ℝ) * A ^ a
      by_cases hempty : T = ∅
      · rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
      · by_cases ha0 : a = 0
        · obtain ⟨F, hFY, hFdegree⟩ := hzero Y hY (hdim.trans ha0)
          have hcover : ∀ q ∈ T, ∃ h : cplx q ≠ cplx p,
              radialProjection (cplx p) (cplx q) h ∈ F := by
            intro q hq
            obtain ⟨hc, hqY⟩ := hdir q hq
            exact ⟨hc, hFY hqY⟩
          have hcount := card_partners_on_finite_directions_le_degree P T p F |H|
            (Y.degree : ℝ) (abs_nonneg H) hTP
            (fun q hq => (hline q (hTstar hq)).trans (le_abs_self H)) hcover hFdegree
          simpa only [ha0, pow_zero, one_mul, mul_one] using
            hcount.trans (mul_le_mul_of_nonneg_right hbaseH hdegree)
        · have ha : 1 ≤ a := by omega
          let U := Submodule.span ℝ ((fun q => q - p) '' (T : Set (RPoint d)))
          have hTU : ∀ q ∈ T, q - p ∈ U := by
            intro q hq
            exact Submodule.subset_span ⟨q, hq, rfl⟩
          have hbasepow : base ≤ (2 : ℝ) ^ a * base := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := a)) hbase.le
          by_cases hU : Module.finrank ℝ U ≤ 3
          · have hlow : (T.card : ℝ) ≤ base * (Y.degree : ℝ) * A ^ a := by
              by_cases ha1 : a = 1
              · have hcurve := curve_direction_count_of_small_span hcurves P T p Y hY
                  (hdim.trans ha1) hTP hdir U hU hTU H K A hA hdegree
                  (fun q hq => hline q (hTstar hq))
                  (fun hplane => hgreedy p Y hY (hdim.trans ha1) hplane)
                have hbound : (T.card : ℝ) ≤ base * (Y.degree : ℝ) * A := by
                  calc
                    _ ≤ (1 + |H| + |K|) * (Y.degree : ℝ) * A := hcurve
                    _ ≤ base * (Y.degree : ℝ) * A := by
                      apply mul_le_mul_of_nonneg_right _ hA₀
                      exact mul_le_mul_of_nonneg_right hbaseCurve hdegree
                simpa only [ha1, pow_one] using hbound
              · have ha2 : 2 ≤ a := by omega
                have hquad := hsmall P hP hMA p T hTP U hU hTU
                have hcount := direction_bound_of_quadratic_bound T Csmall A (Y.degree : ℝ)
                  a hCsmall.le hA hdegree₁ ha2 hquad
                exact hcount.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hbaseSmall hdegree) (pow_nonneg hA₀ _))
            exact hlow.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbasepow hdegree) (pow_nonneg hA₀ _))
          · have hU4 : 4 ≤ Module.finrank ℝ U := by omega
            obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
            have hp : p ∈ P :=
              (Finset.mem_offDiag.mp (hG.1 (mem_pair_of_mem_star (hTstar hq)))).1
            have hprior : 0 ≤ (2 : ℝ) ^ (a - 1) * base := by positivity
            have hcap : ∀ V : ProjectiveVariety d, V.IsIrreducible →
                V.dimension + 1 = Y.dimension →
                ((T.filter fun q => DirMem V p q).card : ℝ) ≤
                  ((2 : ℝ) ^ (a - 1) * base) * (V.degree : ℝ) * A ^ (Y.dimension - 1) := by
              intro V hV hVdim
              have hVa : V.dimension < a := by omega
              have hVeq : V.dimension = a - 1 := by omega
              have hsub : (T.filter fun q => DirMem V p q) ⊆
                  ((star G p).filter fun q => DirMem V p q) := by
                intro q hq
                obtain ⟨hqT, hqV⟩ := Finset.mem_filter.mp hq
                exact Finset.mem_filter.mpr ⟨hTstar hqT, hqV⟩
              have hprevious := ih V.dimension hVa V hV rfl
              have hcount := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hprevious
              simpa only [hVeq, hdim] using hcount
            have hcount := hrich P p hp hMr T hTP hU4 Y hY
              (by omega : 1 ≤ Y.dimension) hdegree hdir
              ((2 : ℝ) ^ (a - 1) * base) hprior hcap
            have hpow : (2 : ℝ) ^ (a - 1) * 2 = (2 : ℝ) ^ a := by
              rw [← pow_succ, Nat.sub_add_cancel ha]
            calc
              _ ≤ 2 * ((2 : ℝ) ^ (a - 1) * base) * (Y.degree : ℝ) * A ^ a := by
                simpa only [hdim] using hcount
              _ = ((2 : ℝ) ^ (a - 1) * 2) * base * (Y.degree : ℝ) * A ^ a := by ring
              _ = _ := by rw [hpow]
  intro Y hY
  have hdim : Y.dimension ≤ d := (hbasics Y hY).2.le
  have hdegree : 0 ≤ (Y.degree : ℝ) := by have := (hbasics Y hY).1; linarith
  calc
    _ ≤ (2 : ℝ) ^ Y.dimension * base * (Y.degree : ℝ) * A ^ Y.dimension :=
      hind Y.dimension Y hY rfl
    _ ≤ (2 : ℝ) ^ d * base * (Y.degree : ℝ) * A ^ Y.dimension := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hA₀ _)
      apply mul_le_mul_of_nonneg_right _ hdegree
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdim) hbase.le
end Reduction
end
end DistinctDistances
end
