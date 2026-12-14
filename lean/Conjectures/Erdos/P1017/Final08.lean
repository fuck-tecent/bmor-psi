import Conjectures.Erdos.P1017.Final07
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- ThinnedHypergraphMeans
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def chartMean (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (α : ℝ) (v : Coordinate (2 + u) A) : ℝ :=
  let H := G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1)
  BernoulliFamily.mean (extensions H (edgeChart v).2) (support (edgeChart v).2)
    (partProbability (normalizedProbability H α))
def atypicalEdges (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (γ : ℝ) (X : Coordinate (2 + u) A → Bool) : Finset (Coordinate (2 + u) A) :=
  (graphEdges (thinned G X)).filter (fun v => (edgeChart v).2 ∉
    typicalBases (G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1)) γ)
theorem mem_retainedBases_iff (B : Finset (Fin 2 → A)) (x : Fin 2 → A)
    (Y : Coordinate (2 + u) A → Bool) :
    x ∈ retainedBases B Y ↔ x ∈ B ∧ BaseRetained x Y := by
  simp only [retainedBases, BernoulliFamily.retained, Finset.mem_filter,
    baseSupport_two, Finset.mem_singleton, forall_eq, baseRetained_two_iff]
theorem chartMean_le [Nonempty A]
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (2 + u), i < j → δ ≤ pairDensity G (i, j))
    (v : Coordinate (2 + u) A) :
    chartMean G α v ≤ (1 + (δ ^ (SharedBasePattern.extensionEdges 2 u).card)⁻¹) *
      degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges 2 u).card α := by
  apply mean_le_uniform_multiplier _ hα hδ
  intro i j hij
  exact MultipartiteCounting.role_density G (edgeChart v).1 δ hd i j hij
theorem chartMean_close (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ γ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (2 + u), i < j → δ ≤ pairDensity G (i, j))
    (v : Coordinate (2 + u) A)
    (hv : (edgeChart v).2 ∈ typicalBases (G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1)) γ) :
    |chartMean G α v - degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges 2 u).card α| ≤
      γ * degreeScale (Fintype.card A) u (SharedBasePattern.extensionEdges 2 u).card α := by
  apply typical_mean_close _ α γ hα _ _ hv
  intro i j hij
  exact hδ.trans_le (MultipartiteCounting.role_density G (edgeChart v).1 δ hd i j hij)
theorem degree_squared_error_le
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (α : ℝ) (X : Coordinate (2 + u) A → Bool) :
    (∑ v ∈ graphEdges (thinned G X),
      ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v) ^ 2) ≤
      ∑ σ : Equiv.Perm (Fin (2 + u)),
        retainedSquaredError (extensions (G.comap (MultipartiteCounting.roleEquiv σ)))
          (partProbability (normalizedProbability (G.comap (MultipartiteCounting.roleEquiv σ)) α))
          (fun v => X (roleCoordinateEquiv σ v)) := by
  let f (σ : Equiv.Perm (Fin (2 + u))) (x : Fin 2 → A) : ℝ :=
    let H := G.comap (MultipartiteCounting.roleEquiv σ)
    let Y := fun v => X (roleCoordinateEquiv σ v)
    BernoulliPresence.present Y (baseSupport x) *
      (((BernoulliFamily.retained (extensions H x) (support x) Y).card : ℝ) -
        BernoulliFamily.mean (extensions H x) (support x) (partProbability (normalizedProbability H α))) ^ 2
  have hpoint (v : Coordinate (2 + u) A) (hv : v ∈ graphEdges (thinned G X)) :
      ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v) ^ 2 =
        f (edgeChart v).1 (edgeChart v).2 := by
    have hbase := edgeChart_base_retained G X v hv
    have hpres : BernoulliPresence.present (fun w => X (roleCoordinateEquiv (edgeChart v).1 w))
        (baseSupport (edgeChart v).2) = 1 := by rw [present_baseSupport, ite_eq_left hbase]
    dsimp only [f, chartMean]
    rw [hpres, one_mul]
    rw [← extensions_thinned _ _ _ hbase, degree_edgeChart G X v (Finset.mem_filter.mp hv).2.1]
  rw [Finset.sum_congr rfl hpoint]
  apply sum_chart_le _ (fun v hv => (Finset.mem_filter.mp hv).2.1) f
  intro σ x
  dsimp only [f]
  apply mul_nonneg _ (sq_nonneg _)
  unfold BernoulliPresence.present
  split_ifs <;> norm_num
theorem atypicalEdges_card_le
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (γ : ℝ) (X : Coordinate (2 + u) A → Bool) :
    ((atypicalEdges G γ X).card : ℝ) ≤
      ∑ σ : Equiv.Perm (Fin (2 + u)),
        ((retainedBases ((MultipartiteExtension.bases (t := 2)
          (G.comap (MultipartiteCounting.roleEquiv σ))) \
            typicalBases (G.comap (MultipartiteCounting.roleEquiv σ)) γ)
          (fun v => X (roleCoordinateEquiv σ v))).card : ℝ) := by
  let f (σ : Equiv.Perm (Fin (2 + u))) (x : Fin 2 → A) : ℝ :=
    if x ∈ retainedBases ((MultipartiteExtension.bases (t := 2)
      (G.comap (MultipartiteCounting.roleEquiv σ))) \
        typicalBases (G.comap (MultipartiteCounting.roleEquiv σ)) γ)
      (fun v => X (roleCoordinateEquiv σ v)) then 1 else 0
  have hpoint (v : Coordinate (2 + u) A) (hv : v ∈ atypicalEdges G γ X) :
      f (edgeChart v).1 (edgeChart v).2 = 1 := by
    obtain ⟨hvG, hvbad⟩ := Finset.mem_filter.mp hv
    have hvOriginal : v ∈ graphEdges G := by
      obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hvG).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (thinned_le G X) hadj⟩
    apply ite_eq_left
    apply (mem_retainedBases_iff _ _ _).mpr
    exact ⟨Finset.mem_sdiff.mpr ⟨edgeChart_mem_bases G v hvOriginal, hvbad⟩,
      edgeChart_base_retained G X v hvG⟩
  have hsum := sum_chart_le (atypicalEdges G γ X)
    (fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1) f
    (fun σ x => by dsimp only [f]; split_ifs <;> norm_num)
  have hleft : (∑ v ∈ atypicalEdges G γ X, f (edgeChart v).1 (edgeChart v).2) =
      ((atypicalEdges G γ X).card : ℝ) := by simp only [Finset.sum_congr rfl hpoint, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hleft] at hsum
  simpa only [f, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum
end Erdos1017.TransversalClique
end
end
-- ThinnedGraphMatching
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem retainedBases_card_le_graphEdges
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (X : Coordinate (2 + u) A → Bool) :
    (retainedBases (MultipartiteExtension.bases (t := 2) G) X).card ≤ (graphEdges (thinned G X)).card := by
  have hsub : (retainedBases (MultipartiteExtension.bases (t := 2) G) X).image (baseEdge (u := u)) ⊆
      graphEdges (thinned G X) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hx, hret⟩ := (mem_retainedBases_iff _ _ _).mp hx
    have hbase := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, by change (0 : ℕ) < 1; omega, ?_⟩
    apply (thinned_adj_iff G X (by change (0 : ℕ) < 1; omega) _ _).mpr
    exact ⟨hbase 0 1 (by decide), (baseRetained_two_iff _ _).mp hret⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ baseEdge_injective] at hcard
theorem degree_deviation_count
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (α t : ℝ) (ht : 0 ≤ t) (X : Coordinate (2 + u) A → Bool) :
    t ^ 2 * (((graphEdges (thinned G X)).filter (fun v => t ≤
      |(HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v|)).card : ℝ) ≤
      ∑ v ∈ graphEdges (thinned G X),
        ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v) ^ 2 := by
  let U := graphEdges (thinned G X)
  let B := U.filter (fun v => t ≤ |(HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v|)
  change t ^ 2 * (B.card : ℝ) ≤ _
  calc
    _ = ∑ _ ∈ B, t ^ 2 := by simp [mul_comm]
    _ ≤ ∑ v ∈ B, ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v) ^ 2 := by
      apply Finset.sum_le_sum
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      nlinarith [sq_abs ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - chartMean G α v)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
theorem packing_of_role_control (u : ℕ) (hu : 0 < u) (δ₀ ρ : ℝ)
    (hδ₀ : 0 < δ₀) (hρ : 0 < ρ) :
    ∃ η D₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < D₀ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (G : SimpleGraph (Fin (2 + u) × Fin n)) [DecidableRel G.Adj]
          (α : ℝ), 0 < α →
          (∀ i j : Fin (2 + u), i < j → δ₀ ≤ pairDensity G (i, j)) →
          let D := degreeScale n u (SharedBasePattern.extensionEdges 2 u).card α
          let L : ℝ := Fintype.card (Equiv.Perm (Fin (2 + u)))
          D₀ ≤ D → (n : ℝ) ^ (u - 1) ≤ η * D →
          ∀ X : Coordinate (2 + u) (Fin n) → Bool,
            (∀ σ : Equiv.Perm (Fin (2 + u)),
              let H := G.comap (MultipartiteCounting.roleEquiv σ)
              let Y := fun v => X (roleCoordinateEquiv σ v)
              |((retainedBases (MultipartiteExtension.bases (t := 2) H) Y).card : ℝ) - α * (n : ℝ) ^ 2| < α * (n : ℝ) ^ 2 / 2 ∧
              ((retainedBases ((MultipartiteExtension.bases (t := 2) H) \ typicalBases H (η / 4)) Y).card : ℝ) <
                η * α * (n : ℝ) ^ 2 / (16 * L) ∧
              retainedSquaredError (extensions H) (partProbability (normalizedProbability H α)) Y <
                η ^ 3 * α * (n : ℝ) ^ 2 * D ^ 2 / (128 * L)) →
            ∃ T : Finset (Fin (2 + u) → Fin n), T ⊆ assignments (thinned G X) ∧
              (T : Set (Fin (2 + u) → Fin n)).PairwiseDisjoint edges ∧
                (1 - ρ) * (graphEdges (thinned G X)).card / (2 + u).choose 2 ≤ (T.card : ℝ) := by
  let C₀ := 1 + (δ₀ ^ (SharedBasePattern.extensionEdges 2 u).card)⁻¹
  have hC₀ : 1 ≤ C₀ := by
    have hnonneg : 0 ≤ (δ₀ ^ (SharedBasePattern.extensionEdges 2 u).card)⁻¹ := by positivity
    dsimp only [C₀]
    linarith
  obtain ⟨η₀, D₀, hη₀, hD₀, hmatch⟩ := exists_matching_of_squared_error (2 + u) (by omega) C₀ ρ hC₀ hρ
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  refine ⟨η, D₀, hη, hη1, hD₀, ?_⟩
  intro n hn G _ α hα hd D L hD hcodeg X hcontrol
  let : NeZero n := ⟨by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDpos : 0 < D := by dsimp [D, degreeScale]; positivity
  have hL : 0 < L := by dsimp [L]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin (2 + u))))
  let U := graphEdges (thinned G X)
  let N : ℝ := U.card
  let μ := chartMean G α
  let S : ℝ := ∑ v ∈ U, ((HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - μ v) ^ 2
  let W₀ := atypicalEdges G (η / 4) X
  let W₁ := U.filter (fun v => η * D / 4 ≤ |(HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - μ v|)
  have hidentity := hcontrol (Equiv.refl (Fin (2 + u)))
  simp only [MultipartiteCounting.roleEquiv_refl, Equiv.coe_refl, SimpleGraph.comap_id,
    roleCoordinateEquiv_refl] at hidentity
  have hN : α * (n : ℝ) ^ 2 ≤ 2 * N := by
    have hcard : ((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) ≤ N := by
      dsimp only [N, U]
      exact_mod_cast retainedBases_card_le_graphEdges G X
    have hlower := (abs_lt.mp hidentity.1).1
    nlinarith
  have hS : S ≤ η ^ 3 * α * (n : ℝ) ^ 2 * D ^ 2 / 128 := by
    have hraw := degree_squared_error_le G α X
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (hcontrol σ).2.2.le)
    have heq : (∑ _ : Equiv.Perm (Fin (2 + u)), η ^ 3 * α * (n : ℝ) ^ 2 * D ^ 2 / (128 * L)) =
        η ^ 3 * α * (n : ℝ) ^ 2 * D ^ 2 / 128 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change L * _ = _
      field_simp
    rw [heq] at hsum
    exact hraw.trans hsum
  have hW₀ : (W₀.card : ℝ) ≤ η * α * (n : ℝ) ^ 2 / 16 := by
    have hraw := atypicalEdges_card_le G (η / 4) X
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => (hcontrol σ).2.1.le)
    have heq : (∑ _ : Equiv.Perm (Fin (2 + u)), η * α * (n : ℝ) ^ 2 / (16 * L)) = η * α * (n : ℝ) ^ 2 / 16 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change L * _ = _
      field_simp
    rw [heq] at hsum
    exact hraw.trans hsum
  have hW₁ : (W₁.card : ℝ) ≤ η * α * (n : ℝ) ^ 2 / 8 := by
    have hraw := (degree_deviation_count G α (η * D / 4) (by positivity) X).trans hS
    apply le_of_mul_le_mul_left (a := (η * D / 4) ^ 2) ?_ (by positivity)
    dsimp only [W₁, S, μ, U] at *
    nlinarith
  have hW : (((W₀ ∪ W₁) ∩ U).card : ℝ) ≤ η₀ * N := by
    have hcard : (((W₀ ∪ W₁) ∩ U).card : ℝ) ≤ W₀.card + W₁.card := by
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_left)).trans (Finset.card_union_le W₀ W₁)
    have hscale := mul_le_mul_of_nonneg_left hN hη.le
    have hN0 : 0 ≤ N := by dsimp [N]; positivity
    nlinarith
  have hS' : S ≤ η₀ * N * D ^ 2 := by
    have hηcube : η ^ 3 ≤ η := by nlinarith [sq_nonneg η]
    have hbound := mul_le_mul_of_nonneg_right hηcube (by positivity : 0 ≤ α * (n : ℝ) ^ 2 * D ^ 2)
    have horder := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ η * D ^ 2)
    have htol := mul_le_mul_of_nonneg_right hη₀' (by positivity : 0 ≤ N * D ^ 2)
    nlinarith
  apply hmatch n hn (thinned G X) μ (W₀ ∪ W₁) D hD
  · intro v _
    simpa only [Fintype.card_fin] using chartMean_le G hα.le hδ₀ hd v
  · have hpow : 2 + u - 3 = u - 1 := by omega
    rw [hpow]
    exact hcodeg.trans (mul_le_mul_of_nonneg_right hη₀' hDpos.le)
  · intro v hv hvW
    have hv₀ : v ∉ W₀ := fun h => hvW (Finset.mem_union_left W₁ h)
    have hv₁ : v ∉ W₁ := fun h => hvW (Finset.mem_union_right W₀ h)
    have htyp : (edgeChart v).2 ∈ typicalBases (G.comap (MultipartiteCounting.roleEquiv (edgeChart v).1)) (η / 4) := by
      by_contra h
      exact hv₀ (Finset.mem_filter.mpr ⟨hv, h⟩)
    have hmean := abs_le.mp (chartMean_close G hα.le hδ₀ hd v htyp)
    have herr : |(HypergraphNibble.degree (hypergraph (thinned G X)) v : ℝ) - μ v| < η * D / 4 := by
      by_contra h
      exact hv₁ (Finset.mem_filter.mpr ⟨hv, le_of_not_gt h⟩)
    obtain ⟨hlow, hupp⟩ := abs_lt.mp herr
    simp only [Fintype.card_fin] at hmean
    change -(η / 4 * D) ≤ μ v - D ∧ μ v - D ≤ η / 4 * D at hmean
    have htol := mul_le_mul_of_nonneg_right hη₀' hDpos.le
    constructor <;> nlinarith only [hmean.1, hmean.2, hlow, hupp, htol]
  · exact hW
  · exact hS'
end Erdos1017.TransversalClique
end
end
-- ThinningBudget
section
noncomputable section
namespace Erdos1017.TransversalThinning
theorem baseSamplingBudget_normalized (n u m : ℕ) (hn : 0 < n) (hu : 0 < u)
    (α δ η L ζ θ : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) :
    L * baseSamplingBudget n u α δ ζ (θ * α * (n : ℝ) ^ 2)
      (η * α * (n : ℝ) ^ 2 / (16 * L))
      (η ^ 3 * α * (n : ℝ) ^ 2 * (degreeScale n u m α) ^ 2 / (128 * L)) =
      L / (θ ^ 2 * α ^ 2 * (n : ℝ) ^ 2) + 16 * L ^ 2 * ζ / (η * δ) +
        128 * L ^ 2 * u / (δ * η ^ 3 * (α ^ m) ^ 2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  unfold baseSamplingBudget degreeScale
  rw [hpow]
  field_simp
theorem exists_thinning_size_threshold (u m : ℕ) (hu : 0 < u)
    (δ η L D₀ α₀ θ : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < L)
    (hD₀ : 0 < D₀) (hα₀ : 0 < α₀) (hθ : 0 < θ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ α : ℝ, α₀ ≤ α →
      D₀ ≤ degreeScale n u m α ∧
      (n : ℝ) ^ (u - 1) ≤ η * degreeScale n u m α ∧
      L * baseSamplingBudget n u α δ (η * δ / (128 * L ^ 2))
        (θ * α * (n : ℝ) ^ 2) (η * α * (n : ℝ) ^ 2 / (16 * L))
        (η ^ 3 * α * (n : ℝ) ^ 2 * (degreeScale n u m α) ^ 2 / (128 * L)) < 1 := by
  let a₀ := α₀ ^ m
  have ha₀ : 0 < a₀ := pow_pos hα₀ _
  let C₁ := 8 * L / (θ ^ 2 * α₀ ^ 2)
  let C₂ := 1024 * L ^ 2 * u / (δ * η ^ 3 * a₀ ^ 2)
  let C₃ := D₀ / a₀
  let C₄ := 1 / (η * a₀)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp [C₄]; positivity
  let R := 1 + C₁ + C₂ + C₃ + C₄
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt R
  have hn₀pos : 0 < n₀ := by
    have h : (0 : ℝ) < n₀ := by dsimp only [R] at hn₀; linarith
    exact_mod_cast h
  refine ⟨n₀, hn₀pos, ?_⟩
  intro n hn α hα
  have hnR : R < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hn1 : 1 < (n : ℝ) := by dsimp only [R] at hnR; linarith
  have hn' : (0 : ℝ) < n := by linarith
  have hnpos : 0 < n := by exact_mod_cast hn'
  have hnC₁ : C₁ < (n : ℝ) := by dsimp only [R] at hnR; linarith
  have hnC₂ : C₂ < (n : ℝ) := by dsimp only [R] at hnR; linarith
  have hnC₃ : C₃ < (n : ℝ) := by dsimp only [R] at hnR; linarith
  have hnC₄ : C₄ < (n : ℝ) := by dsimp only [R] at hnR; linarith
  have hαpos := hα₀.trans_le hα
  have hαm : a₀ ≤ α ^ m := pow_le_pow_left₀ hα₀.le hα m
  have hαmpos : 0 < α ^ m := pow_pos hαpos _
  have hpow : (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have hnpred : 1 ≤ (n : ℝ) ^ (u - 1) := one_le_pow₀ hn1.le
  have hnpow : (n : ℝ) ≤ (n : ℝ) ^ u := by rw [hpow]; nlinarith
  have hdegree : D₀ ≤ degreeScale n u m α := by
    have hscale : D₀ < (n : ℝ) * a₀ := (div_lt_iff₀ ha₀).mp hnC₃
    have hprod := mul_le_mul hnpow hαm ha₀.le (pow_nonneg hn'.le u)
    dsimp only [degreeScale]
    exact hscale.le.trans hprod
  have hcodegree : (n : ℝ) ^ (u - 1) ≤ η * degreeScale n u m α := by
    have hscale : 1 < (n : ℝ) * (η * a₀) := (div_lt_iff₀ (mul_pos hη ha₀)).mp hnC₄
    have hmono := mul_le_mul_of_nonneg_left hαm (mul_nonneg hη.le hn'.le)
    have hlow : 1 ≤ η * n * α ^ m := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlow (pow_nonneg hn'.le (u - 1))
    dsimp only [degreeScale]
    rw [hpow]
    nlinarith
  have hterm₁ : L / (θ ^ 2 * α ^ 2 * (n : ℝ) ^ 2) < 1 / 8 := by
    have hscale : 8 * L < (n : ℝ) * (θ ^ 2 * α₀ ^ 2) :=
      (div_lt_iff₀ (by positivity : 0 < θ ^ 2 * α₀ ^ 2)).mp hnC₁
    have hsq : α₀ ^ 2 ≤ α ^ 2 := by nlinarith
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hprod := mul_le_mul hsq hn2 hn'.le (sq_nonneg α)
    have hprod' := mul_le_mul_of_nonneg_left hprod (sq_nonneg θ)
    apply (div_lt_iff₀ (by positivity : 0 < θ ^ 2 * α ^ 2 * (n : ℝ) ^ 2)).mpr
    nlinarith only [hscale, hprod']
  have hterm₂ : 16 * L ^ 2 * (η * δ / (128 * L ^ 2)) / (η * δ) = 1 / 8 := by
    field_simp
    all_goals ring
  have hterm₃ : 128 * L ^ 2 * u / (δ * η ^ 3 * (α ^ m) ^ 2 * n) < 1 / 8 := by
    have hscale : 1024 * L ^ 2 * u < (n : ℝ) * (δ * η ^ 3 * a₀ ^ 2) :=
      (div_lt_iff₀ (by positivity : 0 < δ * η ^ 3 * a₀ ^ 2)).mp hnC₂
    have hsq : a₀ ^ 2 ≤ (α ^ m) ^ 2 := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (n : ℝ) * δ * η ^ 3)
    apply (div_lt_iff₀ (by positivity : 0 < δ * η ^ 3 * (α ^ m) ^ 2 * n)).mpr
    nlinarith only [hscale, hprod]
  refine ⟨hdegree, hcodegree, ?_⟩
  rw [baseSamplingBudget_normalized n u m hnpos hu α δ η L _ θ hαpos hδ hη hL hθ, hterm₂]
  linarith
end Erdos1017.TransversalThinning
end
end
-- FiniteCategoricalSampling
section
noncomputable section
namespace Erdos1017.CategoricalSampling
open scoped BigOperators
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
def weight (q : V → J → ℝ) (X : V → J) : ℝ := ∏ v, q v (X v)
abbrev projection (j : J) (X : V → J) (v : V) : Bool := decide (X v = j)
omit [DecidableEq J] in
theorem product_expectation (q : V → J → ℝ) (h : V → J → ℝ) :
    (∑ X, weight q X * ∏ v, h v (X v)) = ∏ v, ∑ a, q v a * h v a := by
  simp only [weight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun v a => q v a * h v a)).symm
omit [DecidableEq J] in
theorem total (q : V → J → ℝ) (hq : ∀ v, ∑ a, q v a = 1) :
    ∑ X, weight q X = 1 := by
  simpa only [mul_one, Finset.prod_const_one, hq] using product_expectation q (fun _ _ => 1)
omit [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem weight_nonneg (q : V → J → ℝ) (hq : ∀ v a, 0 ≤ q v a) (X : V → J) :
    0 ≤ weight q X := Finset.prod_nonneg (fun v _ => hq v (X v))
theorem projection_mass (q : V → J → ℝ) (hq : ∀ v, ∑ a, q v a = 1)
    (j : J) (B : V → Bool) :
    (∑ X, weight q X * if projection j X = B then (1 : ℝ) else 0) =
      CliqueSampling.weight (fun v => q v j) B := by
  classical
  have hprod (X : V → J) :
      (∏ v, if projection j X v = B v then (1 : ℝ) else 0) =
        if projection j X = B then 1 else 0 := by
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_true_left, funext_iff]
  have hfactor (v : V) :
      (∑ a, q v a * if decide (a = j) = B v then (1 : ℝ) else 0) =
        if B v then q v j else 1 - q v j := by
    cases hB : B v
    · have hpoint (a : J) : q v a * (if decide (a = j) = false then (1 : ℝ) else 0) =
          q v a - if a = j then q v j else 0 := by
        by_cases h : a = j <;> simp [h]
      simp only [hpoint, Finset.sum_sub_distrib]
      simp [hq]
    · simp
  calc
    _ = ∑ X, weight q X * ∏ v, if projection j X v = B v then (1 : ℝ) else 0 := by
      simp only [hprod]
    _ = _ := by
      rw [product_expectation q (fun v a => if decide (a = j) = B v then 1 else 0)]
      simp only [hfactor, CliqueSampling.weight]
theorem projection_expectation (q : V → J → ℝ) (hq : ∀ v, ∑ a, q v a = 1)
    (j : J) (f : (V → Bool) → ℝ) :
    (∑ X, weight q X * f (projection j X)) =
      ∑ B, CliqueSampling.weight (fun v => q v j) B * f B := by
  classical
  have hexpand (X : V → J) : f (projection j X) =
      ∑ B : V → Bool, (if projection j X = B then (1 : ℝ) else 0) * f B := by simp
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  simp only [← mul_assoc, ← Finset.sum_mul, projection_mass q hq]
omit [DecidableEq V] [Fintype J] in
theorem projections_disjoint (X : V → J) {i j : J} (hij : i ≠ j) :
    Disjoint (Finset.univ.filter (fun v => projection i X v = true))
      (Finset.univ.filter (fun v => projection j X v = true)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have hi : X v = i := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
    projection, decide_eq_true_eq] using hi
  have hj : X v = j := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
    projection, decide_eq_true_eq] using hj
  exact hij (hi.symm.trans hj)
end Erdos1017.CategoricalSampling
end
end
-- BernoulliRestriction
section
noncomputable section
namespace Erdos1017.CliqueSampling
open scoped BigOperators
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U]
theorem expectation_inl (p : V ⊕ U → ℝ) (f : (V → Bool) → ℝ) :
    (∑ X : V ⊕ U → Bool, weight p X * f (fun v => X (Sum.inl v))) =
      ∑ Y : V → Bool, weight (fun v => p (Sum.inl v)) Y * f Y := by
  let E := Equiv.sumArrowEquivProdArrow V U Bool
  have hsplit : (∑ X : V ⊕ U → Bool, weight p X * f (fun v => X (Sum.inl v))) =
      ∑ c : (V → Bool) × (U → Bool),
        weight (fun v => p (Sum.inl v)) c.1 * weight (fun v => p (Sum.inr v)) c.2 * f c.1 := by
    apply Fintype.sum_equiv E
    intro X
    simp only [weight, Fintype.prod_sum_type]
    rfl
  rw [hsplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro Y _
  calc
    _ = (weight (fun v => p (Sum.inl v)) Y * f Y) * ∑ Z : U → Bool, weight (fun v => p (Sum.inr v)) Z := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Z _
      ring
    _ = _ := by rw [bernoulli_total, mul_one]
theorem expectation_embedding (e : V ↪ W) (p : W → ℝ) (f : (V → Bool) → ℝ) :
    (∑ X : W → Bool, weight p X * f (fun v => X (e v))) =
      ∑ Y : V → Bool, weight (fun v => p (e v)) Y * f Y := by
  classical
  let C := (Set.range e)ᶜ
  let E : (V ⊕ C) ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl C)).trans
      (Equiv.Set.sumCompl (Set.range e))
  have hE (v : V) : E (Sum.inl v) = e v := by
    simp only [E, Equiv.trans_apply, Equiv.sumCongr_apply]
    rfl
  calc
    _ = ∑ Z : V ⊕ C → Bool, weight (fun v => p (E v)) Z * f (fun v => Z (Sum.inl v)) := by
      simpa only [hE] using expectation_reindex E p (fun Z => f (fun v => Z (Sum.inl v)))
    _ = _ := by simpa only [hE] using expectation_inl (fun v => p (E v)) f
end Erdos1017.CliqueSampling
end
end
-- CenteredThinningScore
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
def retainedBaseMean (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (B : Finset (Fin 2 → A)) (α : ℝ) : ℝ :=
  B.card * baseProbability (t := 2) (normalizedProbability G α)
def centeredSamplingScore (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (B : Finset (Fin 2 → A)) (α a b c : ℝ) (X : Coordinate (2 + u) A → Bool) : ℝ :=
  (((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) -
      α * (Fintype.card A : ℝ) ^ 2) ^ 2 / a ^ 2 +
    (((retainedBases B X).card : ℝ) - retainedBaseMean G B α) ^ 2 / b ^ 2 +
    retainedSquaredError (extensions G) (partProbability (normalizedProbability G α)) X / c
def centeredSamplingBudget (n u : ℕ) (α δ a b c : ℝ) : ℝ :=
  (n : ℝ) ^ 2 / a ^ 2 + (n : ℝ) ^ 2 / b ^ 2 +
    ((α / δ) * (n : ℝ) ^ 2 * ((n : ℝ) ^ u * ((u : ℝ) * (n : ℝ) ^ (u - 1)))) / c
theorem centeredSamplingScore_expectation
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    {α δ : ℝ} (hα : 0 ≤ α) (hαδ : α ≤ δ) (hδ : 0 < δ)
    (hd : ∀ i j : Fin (2 + u), i < j → δ ≤ pairDensity G (i, j))
    (B : Finset (Fin 2 → A)) (a b c : ℝ) (hc : 0 < c) :
    (∑ X, CliqueSampling.weight (partProbability (normalizedProbability G α)) X *
      centeredSamplingScore G B α a b c X) ≤
      centeredSamplingBudget (Fintype.card A) u α δ a b c := by
  let q := normalizedProbability G α
  let p : Coordinate (2 + u) A → ℝ := partProbability q
  let n : ℝ := Fintype.card A
  let Q := MultipartiteExtension.bases (t := 2) G
  have hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1 := fun v => normalizedProbability_bounds G hα hαδ hδ hd _
  have hQcard : (Q.card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]
    exact_mod_cast family_card_le Q
  have hBcard : (B.card : ℝ) ≤ n ^ 2 := by
    dsimp only [n]
    exact_mod_cast family_card_le B
  have hmeanQ : BernoulliFamily.mean Q (baseSupport (u := u)) p = α * n ^ 2 := by
    rw [← BernoulliFamily.expectation]
    exact normalized_retainedBases_expectation G α (hδ.trans_le (hd _ _ (by change (0 : ℕ) < 1; omega)))
  have hmeanB : BernoulliFamily.mean B (baseSupport (u := u)) p = retainedBaseMean G B α := by
    simp only [BernoulliFamily.mean, p, q, baseSupport_probability, Finset.sum_const, nsmul_eq_mul, retainedBaseMean]
  have horder := (retainedBases_variance_le Q p hp).trans hQcard
  rw [hmeanQ] at horder
  have hbad := (retainedBases_variance_le B p hp).trans hBcard
  rw [hmeanB] at hbad
  have hpbase := normalized_baseProbability_le G hα hδ (hd _ _ (by change (0 : ℕ) < 1; omega))
  have hsquare := retainedSquaredError_expectation_le (extensions G) q
    (fun e => normalizedProbability_bounds G hα hαδ hδ hd e)
  have hsquare' : (∑ X, CliqueSampling.weight p X * retainedSquaredError (extensions G) p X) ≤
      (α / δ) * n ^ 2 * (n ^ u * ((u : ℝ) * n ^ (u - 1))) := by
    apply hsquare.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpbase (by positivity)) (by positivity)
  have h1 := div_le_div_of_nonneg_right horder (sq_nonneg a)
  have h2 := div_le_div_of_nonneg_right hbad (sq_nonneg b)
  have h3 := div_le_div_of_nonneg_right hsquare' hc.le
  have hexpand : (∑ X, CliqueSampling.weight p X * centeredSamplingScore G B α a b c X) =
      (∑ X, CliqueSampling.weight p X * (((retainedBases Q X).card : ℝ) - α * n ^ 2) ^ 2) / a ^ 2 +
      (∑ X, CliqueSampling.weight p X * (((retainedBases B X).card : ℝ) - retainedBaseMean G B α) ^ 2) / b ^ 2 +
      (∑ X, CliqueSampling.weight p X * retainedSquaredError (extensions G) p X) / c := by
    simp only [centeredSamplingScore, mul_add, mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rfl
  rw [hexpand]
  exact add_le_add (add_le_add h1 h2) h3
omit [Nonempty A] in
theorem centeredSamplingScore_nonneg
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (B : Finset (Fin 2 → A)) (α a b c : ℝ) (hc : 0 ≤ c)
    (X : Coordinate (2 + u) A → Bool) : 0 ≤ centeredSamplingScore G B α a b c X := by
  apply add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply div_nonneg _ hc
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg _ (sq_nonneg _)
  unfold BernoulliPresence.present
  split_ifs <;> norm_num
omit [Nonempty A] in
theorem centeredSamplingScore_controls
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (B : Finset (Fin 2 → A)) (α a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X : Coordinate (2 + u) A → Bool) (hscore : centeredSamplingScore G B α a b c X < 1) :
    |((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) -
      α * (Fintype.card A : ℝ) ^ 2| < a ∧
    ((retainedBases B X).card : ℝ) < retainedBaseMean G B α + b ∧
    retainedSquaredError (extensions G) (partProbability (normalizedProbability G α)) X < c := by
  let z := (((retainedBases (MultipartiteExtension.bases (t := 2) G) X).card : ℝ) - α * (Fintype.card A : ℝ) ^ 2)
  let y := (((retainedBases B X).card : ℝ) - retainedBaseMean G B α)
  have h0 : 0 ≤ z ^ 2 / a ^ 2 := by positivity
  have h1 : 0 ≤ y ^ 2 / b ^ 2 := by positivity
  have h2 : 0 ≤ retainedSquaredError (extensions G) (partProbability (normalizedProbability G α)) X / c := by
    apply div_nonneg _ hc.le
    apply Finset.sum_nonneg
    intro x _
    apply mul_nonneg _ (sq_nonneg _)
    unfold BernoulliPresence.present
    split_ifs <;> norm_num
  change z ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + _ < 1 at hscore
  have hz : z ^ 2 < a ^ 2 := (div_lt_one (sq_pos_of_pos ha)).mp (by linarith)
  have hy : y ^ 2 < b ^ 2 := (div_lt_one (sq_pos_of_pos hb)).mp (by linarith)
  refine ⟨?_, ?_, (div_lt_one hc).mp (by linarith)⟩
  · change |z| < a
    nlinarith [sq_abs z, abs_nonneg z]
  · have hylt : y < b := by nlinarith [sq_abs y, abs_nonneg y]
    dsimp only [y] at hylt
    linarith only [hylt]
end Erdos1017.TransversalThinning
end
end
-- FinitePositiveSelection
section
noncomputable section
namespace Erdos1017.FiniteSampling
open scoped BigOperators
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
theorem exists_positive_all_scores_lt_one (w : Ω → ℝ) (hw : ∀ X, 0 ≤ w X)
    (htotal : ∑ X, w X = 1) (Z : I → Ω → ℝ) (hZ : ∀ i X, 0 ≤ Z i X)
    (b : I → ℝ) (hmean : ∀ i, (∑ X, w X * Z i X) ≤ b i)
    (hbudget : ∑ i, b i < 1) : ∃ X, 0 < w X ∧ ∀ i, Z i X < 1 := by
  have hsum : (∑ X, w X * ∑ i, Z i X) < 1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum (fun i _ => hmean i)).trans_lt hbudget
  obtain ⟨X, hwX, hX⟩ : ∃ X, 0 < w X ∧ (∑ i, Z i X) < 1 := by
    by_contra h
    push Not at h
    have hlarge : 1 ≤ ∑ X, w X * ∑ i, Z i X := by
      calc
        1 = ∑ X, w X := htotal.symm
        _ ≤ _ := Finset.sum_le_sum (fun X _ => by
          by_cases hz : w X = 0
          · simp only [hz, zero_mul, le_refl]
          · have hp : 0 < w X := (hw X).lt_of_ne' hz
            simpa using mul_le_mul_of_nonneg_left (h X hp) (hw X))
    exact (not_lt_of_ge hlarge) hsum
  refine ⟨X, hwX, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hZ j X) (Finset.mem_univ i)).trans_lt hX
end Erdos1017.FiniteSampling
end
end
-- CategoricalThinning
section
noncomputable section
namespace Erdos1017.CategoricalSampling
open scoped BigOperators
variable {V W J : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype J] [DecidableEq J]
theorem projection_embedding_expectation (q : W → J → ℝ) (hq : ∀ w, ∑ j, q w j = 1)
    (j : J) (e : V ↪ W) (f : (V → Bool) → ℝ) :
    (∑ X : W → J, weight q X * f (fun v => projection j X (e v))) =
      ∑ Y : V → Bool, CliqueSampling.weight (fun v => q (e v) j) Y * f Y := by
  calc
    _ = ∑ B : W → Bool, CliqueSampling.weight (fun w => q w j) B * f (fun v => B (e v)) :=
      projection_expectation q hq j (fun B => f (fun v => B (e v)))
    _ = _ := CliqueSampling.expectation_embedding e (fun w => q w j) f
theorem exists_embedded_controls {I : Type*} [Fintype I]
    (n : ℕ) (hn : 0 < n) (u : I → ℕ)
    (G : ∀ i, SimpleGraph (Fin (2 + u i) × Fin n)) [∀ i, DecidableRel (G i).Adj]
    (q : W → J → ℝ) (hq : ∀ w j, 0 ≤ q w j) (htotal : ∀ w, ∑ j, q w j = 1)
    (label : I → J) (e : ∀ i, TransversalThinning.Coordinate (2 + u i) (Fin n) ↪ W)
    (α δ : I → ℝ) (hα : ∀ i, 0 ≤ α i) (hαδ : ∀ i, α i ≤ δ i) (hδ : ∀ i, 0 < δ i)
    (hd : ∀ i j l, j < l → δ i ≤ TransversalThinning.pairDensity (G i) (j, l))
    (hprob : ∀ i v, q (e i v) (label i) =
      TransversalThinning.partProbability (TransversalThinning.normalizedProbability (G i) (α i)) v)
    (B : I → Finset (Fin 2 → Fin n)) (a b c : I → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (hbudget : (∑ i, TransversalThinning.centeredSamplingBudget n (u i) (α i) (δ i) (a i) (b i) (c i)) < 1) :
    ∃ X : W → J, 0 < weight q X ∧ ∀ i,
      let Y := fun v => projection (label i) X (e i v)
      |((TransversalThinning.retainedBases (MultipartiteExtension.bases (t := 2) (G i)) Y).card : ℝ) -
        α i * (n : ℝ) ^ 2| < a i ∧
      ((TransversalThinning.retainedBases (B i) Y).card : ℝ) <
        TransversalThinning.retainedBaseMean (G i) (B i) (α i) + b i ∧
      TransversalThinning.retainedSquaredError (TransversalThinning.extensions (G i))
        (TransversalThinning.partProbability (TransversalThinning.normalizedProbability (G i) (α i))) Y < c i := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨X, hwX, hX⟩ := FiniteSampling.exists_positive_all_scores_lt_one (weight q)
    (weight_nonneg q hq) (total q htotal)
    (fun i X => TransversalThinning.centeredSamplingScore (G i) (B i) (α i) (a i) (b i) (c i)
      (fun v => projection (label i) X (e i v)))
    (fun i X => TransversalThinning.centeredSamplingScore_nonneg (G i) (B i) (α i) (a i) (b i) (c i) (hc i).le _)
    (fun i => TransversalThinning.centeredSamplingBudget n (u i) (α i) (δ i) (a i) (b i) (c i))
    (by
      intro i
      rw [projection_embedding_expectation q htotal (label i) (e i)]
      have hfun : (fun v => q (e i v) (label i)) =
          TransversalThinning.partProbability (TransversalThinning.normalizedProbability (G i) (α i)) := funext (hprob i)
      rw [hfun]
      simpa only [Fintype.card_fin] using TransversalThinning.centeredSamplingScore_expectation (G i)
        (hα i) (hαδ i) (hδ i) (hd i) (B i) (a i) (b i) (c i) (hc i)) hbudget
  exact ⟨X, hwX, fun i => by
    simpa only [Fintype.card_fin] using TransversalThinning.centeredSamplingScore_controls (G i)
      (B i) (α i) (a i) (b i) (c i) (ha i) (hb i) (hc i) _ (hX i)⟩
end Erdos1017.CategoricalSampling
end
end
-- CenteredThinningBudget
section
noncomputable section
namespace Erdos1017.TransversalThinning
theorem centeredSamplingBudget_normalized (n u m : ℕ) (hn : 0 < n) (hu : 0 < u)
    (α δ η L θ : ℝ) (hα : 0 < α) (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) :
    L * centeredSamplingBudget n u α δ (θ * α * (n : ℝ) ^ 2)
      (η * α * (n : ℝ) ^ 2 / (32 * L))
      (η ^ 3 * α * (n : ℝ) ^ 2 * (degreeScale n u m α) ^ 2 / (128 * L)) =
      L / (θ ^ 2 * α ^ 2 * (n : ℝ) ^ 2) + 1024 * L ^ 3 / (η ^ 2 * α ^ 2 * (n : ℝ) ^ 2) +
        128 * L ^ 2 * u / (δ * η ^ 3 * (α ^ m) ^ 2 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ u = (n : ℝ) ^ (u - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  unfold centeredSamplingBudget degreeScale
  rw [hpow]
  field_simp
  ring
def centeredBudgetCoefficient (u m : ℕ) (δ η L θ α₀ : ℝ) : ℝ :=
  L / (θ ^ 2 * α₀ ^ 2) + 1024 * L ^ 3 / (η ^ 2 * α₀ ^ 2) +
    128 * L ^ 2 * u / (δ * η ^ 3 * (α₀ ^ m) ^ 2)
theorem centeredSamplingBudget_le (n u m : ℕ) (hn : 0 < n) (hu : 0 < u)
    (α α₀ δ η L θ : ℝ) (hα₀ : 0 < α₀) (hα : α₀ ≤ α)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 < L) (hθ : 0 < θ) :
    L * centeredSamplingBudget n u α δ (θ * α * (n : ℝ) ^ 2)
      (η * α * (n : ℝ) ^ 2 / (32 * L))
      (η ^ 3 * α * (n : ℝ) ^ 2 * (degreeScale n u m α) ^ 2 / (128 * L)) ≤
      centeredBudgetCoefficient u m δ η L θ α₀ / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hαpos := hα₀.trans_le hα
  have hα2 : α₀ ^ 2 ≤ α ^ 2 := by nlinarith only [hα₀, hα]
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hprod := mul_le_mul hα2 hn2 hn'.le (sq_nonneg α)
  have hpow := pow_le_pow_left₀ hα₀.le hα m
  have hpowsq : (α₀ ^ m) ^ 2 ≤ (α ^ m) ^ 2 := by
    nlinarith only [hpow, pow_pos hα₀ m, pow_pos hαpos m]
  have h1 : L / (θ ^ 2 * α ^ 2 * (n : ℝ) ^ 2) ≤ L / (θ ^ 2 * α₀ ^ 2 * n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hden := mul_le_mul_of_nonneg_left hprod (sq_nonneg θ)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hden]) hL.le
  have h2 : 1024 * L ^ 3 / (η ^ 2 * α ^ 2 * (n : ℝ) ^ 2) ≤
      1024 * L ^ 3 / (η ^ 2 * α₀ ^ 2 * n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hden := mul_le_mul_of_nonneg_left hprod (sq_nonneg η)
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hden]) (by positivity)
  have h3 : 128 * L ^ 2 * u / (δ * η ^ 3 * (α ^ m) ^ 2 * n) ≤
      128 * L ^ 2 * u / (δ * η ^ 3 * (α₀ ^ m) ^ 2 * n) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hden := mul_le_mul_of_nonneg_left hpowsq (by positivity : 0 ≤ δ * η ^ 3 * (n : ℝ))
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hden]) (by positivity)
  rw [centeredSamplingBudget_normalized n u m hn hu α δ η L θ hαpos hδ hη hL hθ]
  calc
    _ ≤ L / (θ ^ 2 * α₀ ^ 2 * n) + 1024 * L ^ 3 / (η ^ 2 * α₀ ^ 2 * n) +
        128 * L ^ 2 * u / (δ * η ^ 3 * (α₀ ^ m) ^ 2 * n) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by unfold centeredBudgetCoefficient; simp only [div_mul_eq_div_div, add_div]
end Erdos1017.TransversalThinning
end
end
-- CoupledCliqueMatching
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
theorem exists_coupled_clique_matchings (r : ℕ) (hr : 0 < r) (δ ρ : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (M : ℕ) (α₀ : ℝ), 0 < α₀ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∀ (I : Type*) [Fintype I], Fintype.card I ≤ M →
          ∀ (rank : I → Fin r)
            (G : ∀ i, SimpleGraph (Fin (2 + ((rank i).val + 1)) × Fin n))
            [∀ i, DecidableRel (G i).Adj] (ε : ℝ), 0 ≤ ε → ε < ε₀ →
            (∀ i j k, j < k → (G i).IsUniform ε (MultipartiteCounting.part j) (MultipartiteCounting.part k)) →
            (∀ i j k, j < k → δ ≤ pairDensity (G i) (j, k)) →
            ∀ (W J : Type*) [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
              (q : W → J → ℝ), (∀ v j, 0 ≤ q v j) → (∀ v, ∑ j, q v j = 1) →
              ∀ (Z : (W → J) → ℝ), (∀ X, 0 ≤ Z X) →
                (∑ X, CategoricalSampling.weight q X * Z X) ≤ 1 - min ρ (1 / 2) →
              ∀ (label : I → J)
                (e : ∀ i, Coordinate (2 + ((rank i).val + 1)) (Fin n) ↪ W)
                (α : I → ℝ), (∀ i, α₀ ≤ α i) → (∀ i, α i ≤ δ) →
                (∀ i v, q (e i v) (label i) = partProbability (normalizedProbability (G i) (α i)) v) →
                ∃ X : W → J, 0 < CategoricalSampling.weight q X ∧ Z X < 1 ∧ ∀ i,
                  let Y := fun v => CategoricalSampling.projection (label i) X (e i v)
                  ∃ T : Finset (Fin (2 + ((rank i).val + 1)) → Fin n),
                    T ⊆ assignments (thinned (G i) Y) ∧
                    (T : Set (Fin (2 + ((rank i).val + 1)) → Fin n)).PairwiseDisjoint edges ∧
                    (1 - ρ) * (graphEdges (thinned (G i) Y)).card /
                      (2 + ((rank i).val + 1)).choose 2 ≤ (T.card : ℝ) ∧
                    ∀ σ : Equiv.Perm (Fin (2 + ((rank i).val + 1))),
                      let H := (G i).comap (MultipartiteCounting.roleEquiv σ)
                      |((retainedBases (MultipartiteExtension.bases (t := 2) H)
                          (fun v => Y (roleCoordinateEquiv σ v))).card : ℝ) - α i * (n : ℝ) ^ 2| <
                        ρ * α i * (n : ℝ) ^ 2 := by
  classical
  have hparameters : ∀ j : Fin r, ∃ η D₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < D₀ ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (G : SimpleGraph (Fin (2 + (j.val + 1)) × Fin n)) [DecidableRel G.Adj] (α : ℝ),
          0 < α → (∀ i k, i < k → δ ≤ pairDensity G (i, k)) →
          let D := degreeScale n (j.val + 1) (SharedBasePattern.extensionEdges 2 (j.val + 1)).card α
          let L : ℝ := Fintype.card (Equiv.Perm (Fin (2 + (j.val + 1))))
          D₀ ≤ D → (n : ℝ) ^ (j.val + 1 - 1) ≤ η * D →
          ∀ X : Coordinate (2 + (j.val + 1)) (Fin n) → Bool,
            (∀ σ : Equiv.Perm (Fin (2 + (j.val + 1))),
              let H := G.comap (MultipartiteCounting.roleEquiv σ)
              let Y := fun v => X (roleCoordinateEquiv σ v)
              |((retainedBases (MultipartiteExtension.bases (t := 2) H) Y).card : ℝ) - α * (n : ℝ) ^ 2| < α * (n : ℝ) ^ 2 / 2 ∧
              ((retainedBases ((MultipartiteExtension.bases (t := 2) H) \ typicalBases H (η / 4)) Y).card : ℝ) <
                η * α * (n : ℝ) ^ 2 / (16 * L) ∧
              retainedSquaredError (extensions H) (partProbability (normalizedProbability H α)) Y <
                η ^ 3 * α * (n : ℝ) ^ 2 * D ^ 2 / (128 * L)) →
            ∃ T : Finset (Fin (2 + (j.val + 1)) → Fin n), T ⊆ assignments (thinned G X) ∧
              (T : Set (Fin (2 + (j.val + 1)) → Fin n)).PairwiseDisjoint edges ∧
              (1 - ρ) * (graphEdges (thinned G X)).card / (2 + (j.val + 1)).choose 2 ≤ (T.card : ℝ) := by
    intro j
    exact packing_of_role_control (j.val + 1) (by omega) δ ρ hδ hρ
  choose η D₀ hη hη1 hD₀ hpack using hparameters
  let L (j : Fin r) : ℝ := Fintype.card (Equiv.Perm (Fin (2 + (j.val + 1))))
  have hL (j : Fin r) : 0 < L j := by
    dsimp only [L]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin (2 + (j.val + 1)))))
  let ζ (j : Fin r) := η j * δ / (32 * L j)
  have hζ (j : Fin r) : 0 < ζ j := by
    have hηj := hη j
    have hLj := hL j
    dsimp only [ζ]
    positivity
  have htolerances := fun j : Fin r => MultipartiteExtension.exists_extension_tolerance 2 (j.val + 1)
    δ (η j / 4) (ζ j) hδ (div_pos (hη j) (by norm_num)) (hζ j)
  choose ε₁ hε₁ hconcentration using htolerances
  let E := Finset.univ.image ε₁
  have hE : E.Nonempty := ⟨ε₁ ⟨0, hr⟩, Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩⟩
  let ε₀ := E.min' hE
  have hε₀ : 0 < ε₀ := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem E hE)
    change 0 < E.min' hE
    rw [← hj]
    exact hε₁ j
  have hεsmall (j : Fin r) : ε₀ ≤ ε₁ j := Finset.min'_le E (ε₁ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let θ := min ρ (1 / 2)
  have hθ : 0 < θ := lt_min hρ (by norm_num)
  have hθρ : θ ≤ ρ := min_le_left _ _
  have hθhalf : θ ≤ 1 / 2 := min_le_right _ _
  refine ⟨ε₀, hε₀, ?_⟩
  intro M α₀ hα₀
  have hsizes := fun j : Fin r => exists_thinning_size_threshold (j.val + 1)
    (SharedBasePattern.extensionEdges 2 (j.val + 1)).card (by omega) δ (η j) (L j) (D₀ j) α₀ θ
    hδ (hη j) (hL j) (hD₀ j) hα₀ hθ
  choose N hN hsize using hsizes
  let K (j : Fin r) := centeredBudgetCoefficient (j.val + 1) (SharedBasePattern.extensionEdges 2 (j.val + 1)).card δ (η j) (L j) θ α₀
  have hK (j : Fin r) : 0 ≤ K j := by
    have hηj := hη j
    have hLj := hL j
    dsimp only [K, centeredBudgetCoefficient]
    positivity
  let K₀ := 1 + ∑ j : Fin r, K j
  have hK₀ : 0 < K₀ := by
    have hsum : 0 ≤ ∑ j : Fin r, K j := Finset.sum_nonneg (fun j _ => hK j)
    dsimp only [K₀]
    linarith
  have hKbound (j : Fin r) : K j ≤ K₀ := by
    have h := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ j)
    dsimp only [K₀]
    linarith
  let R := 4 * (M : ℝ) * K₀ / θ
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (((∑ j : Fin r, N j : ℕ) : ℝ) + R + 1)
  have hn₀pos : 0 < n₀ := by
    have hNsum : 0 ≤ (((∑ j : Fin r, N j : ℕ)) : ℝ) := by positivity
    exact_mod_cast (show (0 : ℝ) < n₀ by linarith)
  refine ⟨n₀, hn₀pos, ?_⟩
  intro n hn I _ hI rank G _ ε hε hsmall hregular hd W J _ _ _ _ q hq htotal Z hZ hZmean label e α hα hαδ hprob
  let : NeZero n := ⟨by omega⟩
  have hnpos : 0 < n := hn₀pos.trans_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hnlarge : (((∑ j : Fin r, N j : ℕ)) : ℝ) + R + 1 < n := hn₀.trans_le (by exact_mod_cast hn)
  have hNR : R < n := by
    have hNsum : 0 ≤ (((∑ j : Fin r, N j : ℕ)) : ℝ) := by positivity
    linarith
  have hNrank (j : Fin r) : N j ≤ n := by
    have hsum : (∑ j : Fin r, N j : ℕ) ≤ n := by
      exact_mod_cast (show (((∑ j : Fin r, N j : ℕ)) : ℝ) ≤ n by linarith)
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum
  let D (i : I) := degreeScale n ((rank i).val + 1) (SharedBasePattern.extensionEdges 2 ((rank i).val + 1)).card (α i)
  let F := (i : I) × Equiv.Perm (Fin (2 + ((rank i).val + 1)))
  let H (s : F) := (G s.1).comap (MultipartiteCounting.roleEquiv s.2)
  let B (s : F) := MultipartiteExtension.bases (t := 2) (H s) \ typicalBases (H s) (η (rank s.1) / 4)
  let a (s : F) := θ * α s.1 * (n : ℝ) ^ 2
  let b (s : F) := η (rank s.1) * α s.1 * (n : ℝ) ^ 2 / (32 * L (rank s.1))
  let c (s : F) := η (rank s.1) ^ 3 * α s.1 * (n : ℝ) ^ 2 * (D s.1) ^ 2 / (128 * L (rank s.1))
  have hαpos (i : I) : 0 < α i := hα₀.trans_le (hα i)
  have hDpos (i : I) : 0 < D i := by
    have hαi := hαpos i
    dsimp only [D, degreeScale]
    positivity
  have hfloor (s : F) (j k : Fin (2 + ((rank s.1).val + 1))) (hjk : j < k) :
      δ ≤ pairDensity (H s) (j, k) := MultipartiteCounting.role_density (G s.1) s.2 δ (hd s.1) j k hjk
  have hbad (s : F) : ((B s).card : ℝ) ≤ ζ (rank s.1) * (n : ℝ) ^ 2 := by
    have h := hconcentration (rank s.1) n hnpos (H s) ε hε (hsmall.trans_le (hεsmall _))
      (MultipartiteCounting.role_regular (G s.1) s.2 ε (hregular s.1)) (hfloor s)
    have heq : B s = (MultipartiteExtension.bases (t := 2) (H s)).filter (fun x =>
        η (rank s.1) / 4 * MultipartiteExtension.prediction (H s) ≤
          |CliqueExtension.count (MultipartiteExtension.extensionRelation (H s)) x - MultipartiteExtension.prediction (H s)|) := by
      ext x
      simp only [B, typicalBases, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt]
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    rw [heq]
    exact h
  have hbudget : (∑ s : F, centeredSamplingBudget n ((rank s.1).val + 1) (α s.1) δ (a s) (b s) (c s)) < θ / 4 := by
    rw [Fintype.sum_sigma]
    have hinner (i : I) : (∑ σ : Equiv.Perm (Fin (2 + ((rank i).val + 1))),
        centeredSamplingBudget n ((rank i).val + 1) (α i) δ (a ⟨i, σ⟩) (b ⟨i, σ⟩) (c ⟨i, σ⟩)) ≤ K₀ / n := by
      simp only [a, b, c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h := centeredSamplingBudget_le n ((rank i).val + 1)
        (SharedBasePattern.extensionEdges 2 ((rank i).val + 1)).card hnpos (by omega)
        (α i) α₀ δ (η (rank i)) (L (rank i)) θ hα₀ (hα i) hδ (hη _) (hL _) hθ
      exact h.trans (div_le_div_of_nonneg_right (hKbound (rank i)) hn'.le)
    calc
      _ ≤ ∑ _ : I, K₀ / n := Finset.sum_le_sum (fun i _ => hinner i)
      _ = (Fintype.card I : ℝ) * K₀ / n := by simp; ring
      _ ≤ (M : ℝ) * K₀ / n := by
        apply div_le_div_of_nonneg_right _ hn'.le
        apply mul_le_mul_of_nonneg_right _ hK₀.le
        exact_mod_cast hI
      _ < θ / 4 := by
        apply (div_lt_iff₀ hn').mpr
        have hmul := (div_lt_iff₀ hθ).mp hNR
        nlinarith only [hmul]
  let emb (s : F) := (roleCoordinateEquiv s.2).toEmbedding.trans (e s.1)
  let localScore (s : F) (X : W → J) := centeredSamplingScore (H s) (B s) (α s.1) (a s) (b s) (c s)
    (fun v => CategoricalSampling.projection (label s.1) X (emb s v))
  let localBudget (s : F) := centeredSamplingBudget n ((rank s.1).val + 1) (α s.1) δ (a s) (b s) (c s)
  have ha (s : F) : 0 < a s := by have hαs := hαpos s.1; dsimp only [a]; positivity
  have hb (s : F) : 0 < b s := by
    have hαs := hαpos s.1
    have hηs := hη (rank s.1)
    have hLs := hL (rank s.1)
    dsimp only [b]
    positivity
  have hc (s : F) : 0 < c s := by
    have hαs := hαpos s.1
    have hηs := hη (rank s.1)
    have hLs := hL (rank s.1)
    have hDs := hDpos s.1
    dsimp only [c]
    positivity
  have hprob' (s : F) (v : Coordinate (2 + ((rank s.1).val + 1)) (Fin n)) :
      q (emb s v) (label s.1) = partProbability (normalizedProbability (H s) (α s.1)) v := by
    change q (e s.1 (roleCoordinateEquiv s.2 v)) (label s.1) = _
    rw [hprob]
    exact normalizedProbability_role (G s.1) (α s.1) s.2 v
  have hmeanScore (s : F) : (∑ X, CategoricalSampling.weight q X * localScore s X) ≤ localBudget s := by
    rw [CategoricalSampling.projection_embedding_expectation q htotal (label s.1) (emb s)]
    have hfun : (fun v => q (emb s v) (label s.1)) = partProbability (normalizedProbability (H s) (α s.1)) := funext (hprob' s)
    rw [hfun]
    simpa only [Fintype.card_fin] using centeredSamplingScore_expectation (H s) (hαpos s.1).le
      (hαδ s.1) hδ (hfloor s) (B s) (a s) (b s) (c s) (hc s)
  obtain ⟨X, hwX, hXall⟩ := FiniteSampling.exists_positive_all_scores_lt_one (CategoricalSampling.weight q)
    (CategoricalSampling.weight_nonneg q hq) (CategoricalSampling.total q htotal)
    (fun (o : Option F) X => match o with | none => Z X | some s => localScore s X)
    (fun o X => by
      cases o with
      | none => exact hZ X
      | some s => exact centeredSamplingScore_nonneg (H s) (B s) (α s.1) (a s) (b s) (c s) (hc s).le _)
    (fun (o : Option F) => match o with | none => 1 - θ | some s => localBudget s)
    (fun o => by cases o with | none => exact hZmean | some s => exact hmeanScore s)
    (by
      rw [Fintype.sum_option]
      change 1 - θ + (∑ s : F, localBudget s) < 1
      dsimp only [localBudget]
      linarith only [hbudget, hθ])
  have hX := fun s : F => centeredSamplingScore_controls (H s) (B s) (α s.1) (a s) (b s) (c s)
    (ha s) (hb s) (hc s) (fun v => CategoricalSampling.projection (label s.1) X (emb s v)) (hXall (some s))
  simp only [Fintype.card_fin] at hX
  refine ⟨X, hwX, hXall none, ?_⟩
  intro i
  let Y := fun v => CategoricalSampling.projection (label i) X (e i v)
  have hcontrol : ∀ σ : Equiv.Perm (Fin (2 + ((rank i).val + 1))),
      let H := (G i).comap (MultipartiteCounting.roleEquiv σ)
      let Z := fun v => Y (roleCoordinateEquiv σ v)
      |((retainedBases (MultipartiteExtension.bases (t := 2) H) Z).card : ℝ) - α i * (n : ℝ) ^ 2| < α i * (n : ℝ) ^ 2 / 2 ∧
      ((retainedBases ((MultipartiteExtension.bases (t := 2) H) \ typicalBases H (η (rank i) / 4)) Z).card : ℝ) <
        η (rank i) * α i * (n : ℝ) ^ 2 / (16 * L (rank i)) ∧
      retainedSquaredError (extensions H) (partProbability (normalizedProbability H (α i))) Z < c ⟨i, σ⟩ := by
    intro σ
    have hs := hX ⟨i, σ⟩
    have hmean : retainedBaseMean (H ⟨i, σ⟩) (B ⟨i, σ⟩) (α i) ≤ b ⟨i, σ⟩ := by
      have hp := normalized_baseProbability_le (H ⟨i, σ⟩) (hαpos i).le hδ
        (hfloor ⟨i, σ⟩ _ _ (by change (0 : ℕ) < 1; omega))
      have hp0 : 0 ≤ baseProbability (t := 2) (normalizedProbability (H ⟨i, σ⟩) (α i)) := by
        apply Finset.prod_nonneg
        intro d _
        exact (normalizedProbability_bounds (H ⟨i, σ⟩) (hαpos i).le (hαδ i) hδ (hfloor ⟨i, σ⟩)
          (Fin.castAdd ((rank i).val + 1) d.1, Fin.castAdd ((rank i).val + 1) d.2)).1
      have hζi := hζ (rank i)
      have hmul := mul_le_mul (hbad ⟨i, σ⟩) hp hp0
        (by positivity : 0 ≤ ζ (rank i) * (n : ℝ) ^ 2)
      dsimp only [retainedBaseMean]
      apply hmul.trans_eq
      dsimp only [ζ, b]
      field_simp [hδ.ne', (hL (rank i)).ne']
    refine ⟨hs.1.trans_le ?_, lt_of_lt_of_le hs.2.1 ?_, hs.2.2⟩
    · dsimp only [a]
      have h := mul_le_mul_of_nonneg_right hθhalf (mul_nonneg (hαpos i).le (sq_nonneg (n : ℝ)))
      nlinarith only [h]
    · calc
        _ ≤ b ⟨i, σ⟩ + b ⟨i, σ⟩ := add_le_add hmean (le_refl _)
        _ = _ := by
          dsimp only [b]
          field_simp [(hL (rank i)).ne']
          ring
  obtain ⟨hDi, hcodegi, _⟩ := hsize (rank i) n (hNrank _) (α i) (hα i)
  obtain ⟨T, hT, hdisj, hcard⟩ := hpack (rank i) n hnpos (G i) (α i) (hαpos i) (hd i) hDi hcodegi Y hcontrol
  refine ⟨T, hT, hdisj, hcard, ?_⟩
  intro σ
  have hs := (hX ⟨i, σ⟩).1
  apply hs.trans_le
  dsimp only [a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθρ (hαpos i).le) (sq_nonneg (n : ℝ))
end Erdos1017.TransversalClique
end
end
-- MultipartiteTypeMass
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def profile (S : Finset (Fin ℓ × A)) : Finset (Fin ℓ) := S.image Prod.fst
def fibre (S : Finset (Fin ℓ × A)) (i : Fin ℓ) : Finset A :=
  Finset.univ.filter (fun a => (i, a) ∈ S)
omit [Fintype A] in
theorem profile_injOn (G : SimpleGraph (Fin ℓ × A))
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (S : Finset (Fin ℓ × A)) (hS : G.IsClique (S : Set (Fin ℓ × A))) :
    Set.InjOn Prod.fst (S : Set (Fin ℓ × A)) := by
  rintro ⟨i, a⟩ hv ⟨j, b⟩ hw hrole
  change i = j at hrole
  subst j
  by_contra hne
  exact hparts i a b (hS hv hw hne)
omit [Fintype A] [DecidableEq A] in
theorem profile_card (S : Finset (Fin ℓ × A)) (hS : Set.InjOn Prod.fst (S : Set (Fin ℓ × A))) :
    (profile S).card = S.card := Finset.card_image_of_injOn hS
theorem fibre_card (S : Finset (Fin ℓ × A)) (hS : Set.InjOn Prod.fst (S : Set (Fin ℓ × A))) (i : Fin ℓ) :
    (fibre S i).card = if i ∈ profile S then 1 else 0 := by
  by_cases hi : i ∈ profile S
  · obtain ⟨⟨j, a⟩, ha, hja⟩ := Finset.mem_image.mp hi
    change j = i at hja
    subst j
    have heq : fibre S i = {a} := by
      ext b
      simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hb
        exact congrArg Prod.snd (hS hb ha rfl)
      · rintro rfl
        exact ha
    simp only [heq, Finset.card_singleton, ite_eq_left hi]
  · have heq : fibre S i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hi (Finset.mem_image.mpr ⟨(i, a), (Finset.mem_filter.mp ha).2, rfl⟩)
    simp only [heq, Finset.card_empty, ite_eq_right hi]
def typeMass (w : Finset (Fin ℓ × A) → ℝ) (K : Finset (Fin ℓ)) : ℝ :=
  ∑ S, if profile S = K then w S else 0
omit [DecidableEq A] in
theorem sum_typeMass (w : Finset (Fin ℓ × A) → ℝ) (f : Finset (Fin ℓ) → ℝ) :
    (∑ K, typeMass w K * f K) = ∑ S, w S * f (profile S) := by
  simp only [typeMass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp
omit [DecidableEq A] in
theorem typeMass_nonneg (w : Finset (Fin ℓ × A) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (K : Finset (Fin ℓ)) : 0 ≤ typeMass w K := by
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · exact hw S
  · exact le_rfl
theorem transversal_pair_sum (S : Finset (Fin ℓ × A)) (hS : Set.InjOn Prod.fst (S : Set (Fin ℓ × A)))
    (i j : Fin ℓ) (z : ℝ) :
    (∑ a : A, ∑ b : A, if (i, a) ∈ S ∧ (j, b) ∈ S then z else 0) =
      if i ∈ profile S ∧ j ∈ profile S then z else 0 := by
  have heq : (∑ a : A, ∑ b : A, if (i, a) ∈ S ∧ (j, b) ∈ S then z else 0) =
      ∑ a ∈ fibre S i, ∑ b ∈ fibre S j, z := by
    simp only [fibre, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : (i, a) ∈ S <;> simp [ha]
  rw [heq]
  simp only [Finset.sum_const, nsmul_eq_mul, fibre_card S hS]
  by_cases hi : i ∈ profile S <;> by_cases hj : j ∈ profile S <;> simp [hi, hj]
def pairLoad (w : Finset (Fin ℓ × A) → ℝ) (v z : Fin ℓ × A) : ℝ :=
  ∑ S, if v ∈ S ∧ z ∈ S then w S else 0
theorem typeMass_pair_sum (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → Set.InjOn Prod.fst (S : Set (Fin ℓ × A))) (i j : Fin ℓ) :
    (∑ K, if i ∈ K ∧ j ∈ K then typeMass w K else 0) =
      ∑ a : A, ∑ b : A, pairLoad w (i, a) (j, b) := by
  have hpush := sum_typeMass w (fun K => if i ∈ K ∧ j ∈ K then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hpush
  rw [hpush]
  have hrhs : (∑ a : A, ∑ b : A, pairLoad w (i, a) (j, b)) =
      ∑ S : Finset (Fin ℓ × A), ∑ a : A, ∑ b : A,
        if (i, a) ∈ S ∧ (j, b) ∈ S then w S else 0 := by
    simp only [pairLoad]
    calc
      _ = ∑ a : A, ∑ S : Finset (Fin ℓ × A), ∑ b : A,
          if (i, a) ∈ S ∧ (j, b) ∈ S then w S else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  rw [hrhs]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · exact (transversal_pair_sum S (hsupport S hz) i j (w S)).symm
end Erdos1017.MultipartiteAllocation
end
end
-- MultipartiteFractionalAllocation
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def pairEdgeCount (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj] (i j : Fin ℓ) : ℕ :=
  (Finset.univ.filter (fun p : A × A => G.Adj (i, p.1) (j, p.2))).card
theorem pairLoad_eq_bit (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (i j : Fin ℓ) (hij : i ≠ j) (a b : A) :
    pairLoad w (i, a) (j, b) = if G.Adj (i, a) (j, b) then 1 else 0 := by
  by_cases hadj : G.Adj (i, a) (j, b)
  · exact (hbalance _ _ hadj).trans (ite_eq_left hadj).symm
  · rw [ite_eq_right hadj]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hz : w S = 0
    · simp [hz]
    · apply ite_eq_right
      rintro ⟨ha, hb⟩
      exact hadj (hsupport S hz ha hb (fun h => hij (congrArg Prod.fst h)))
omit [DecidableEq A] in
theorem pairEdgeCount_eq_sum (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (i j : Fin ℓ) :
    (pairEdgeCount G i j : ℝ) = ∑ a : A, ∑ b : A, if G.Adj (i, a) (j, b) then (1 : ℝ) else 0 := by
  rw [pairEdgeCount, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_filter, Fintype.sum_prod_type]
theorem typeMass_pair_balance (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (i j : Fin ℓ) (hij : i ≠ j) :
    (∑ K, if i ∈ K ∧ j ∈ K then typeMass w K else 0) = (pairEdgeCount G i j : ℝ) := by
  rw [typeMass_pair_sum w (fun S hS => profile_injOn G hparts S (hsupport S hS)), pairEdgeCount_eq_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  exact pairLoad_eq_bit G w hsupport hbalance i j hij a b
theorem typeMass_le_pairEdgeCount (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (K : Finset (Fin ℓ)) (i j : Fin ℓ) (hij : i ≠ j) (hi : i ∈ K) (hj : j ∈ K) :
    typeMass w K ≤ (pairEdgeCount G i j : ℝ) := by
  rw [← typeMass_pair_balance G hparts w hsupport hbalance i j hij]
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun K => if i ∈ K ∧ j ∈ K then typeMass w K else 0)
    (fun K _ => by split_ifs; exact typeMass_nonneg w hw K; exact le_rfl) (Finset.mem_univ K)
  simpa only [ite_eq_left (show i ∈ K ∧ j ∈ K from ⟨hi, hj⟩)] using h
omit [DecidableEq A] in
theorem typeMass_witness (w : Finset (Fin ℓ × A) → ℝ) (K : Finset (Fin ℓ))
    (hK : typeMass w K ≠ 0) : ∃ S, profile S = K ∧ w S ≠ 0 := by
  by_contra h
  push Not at h
  apply hK
  apply Finset.sum_eq_zero
  intro S _
  by_cases hs : profile S = K
  · simp only [ite_eq_left hs, h S hs]
  · exact ite_eq_right hs
omit [DecidableEq A] in
theorem sum_typeMass_eq (w : Finset (Fin ℓ × A) → ℝ) :
    (∑ K, typeMass w K) = ∑ S, w S := by simpa using sum_typeMass w (fun _ => 1)
end Erdos1017.MultipartiteAllocation
end
end
-- MultipartiteAllocationLaw
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
abbrev AllocationLabel (ℓ C : ℕ) := Option (Finset (Fin ℓ) × Fin C)
def ActivePair (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (v : TransversalThinning.Coordinate ℓ A) : Prop :=
  v.1.1 ≠ v.2.1 ∧ 0 < pairEdgeCount G v.1.1 v.2.1
deriving Decidable
def allocationProbability (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (mass : Finset (Fin ℓ) → ℝ) (C : ℕ) (v : TransversalThinning.Coordinate ℓ A) :
    AllocationLabel ℓ C → ℝ
  | none => if ActivePair G v then 0 else 1
  | some (K, _) => if ActivePair G v ∧ v.1.1 ∈ K ∧ v.2.1 ∈ K then
      mass K / ((C : ℝ) * pairEdgeCount G v.1.1 v.2.1) else 0
omit [DecidableEq A] in
theorem allocationProbability_nonneg (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K) (C : ℕ)
    (v : TransversalThinning.Coordinate ℓ A) (j : AllocationLabel ℓ C) :
    0 ≤ allocationProbability G mass C v j := by
  cases j with
  | none => simp only [allocationProbability]; split_ifs <;> norm_num
  | some j =>
    simp only [allocationProbability]
    split_ifs
    · exact div_nonneg (hmass _) (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _))
    · exact le_rfl
omit [DecidableEq A] in
theorem allocationProbability_total (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (mass : Finset (Fin ℓ) → ℝ) (C : ℕ) (hC : 0 < C)
    (hbalance : ∀ i j : Fin ℓ, i ≠ j →
      (∑ K, if i ∈ K ∧ j ∈ K then mass K else 0) = pairEdgeCount G i j)
    (v : TransversalThinning.Coordinate ℓ A) :
    ∑ j : AllocationLabel ℓ C, allocationProbability G mass C v j = 1 := by
  classical
  by_cases hv : ActivePair G v
  · have hCp : (0 : ℝ) < C := by exact_mod_cast hC
    have hpair : (0 : ℝ) < pairEdgeCount G v.1.1 v.2.1 := by exact_mod_cast hv.2
    have hinner (K : Finset (Fin ℓ)) :
        (∑ c : Fin C, allocationProbability G mass C v (some (K, c))) =
          (if v.1.1 ∈ K ∧ v.2.1 ∈ K then mass K else 0) / pairEdgeCount G v.1.1 v.2.1 := by
      by_cases hK : v.1.1 ∈ K ∧ v.2.1 ∈ K
      · simp only [allocationProbability, hv, hK.1, hK.2, and_self, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · simp only [allocationProbability, hv, true_and, ite_eq_right hK, Finset.sum_const_zero, zero_div]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp_rw [hinner]
    simp only [allocationProbability, ite_eq_left hv, zero_add, ← Finset.sum_div,
      hbalance _ _ hv.1, div_self hpair.ne']
  · simp only [Fintype.sum_option, allocationProbability, hv, false_and, ite_false,
      Finset.sum_const_zero, add_zero]
theorem typeMass_allocationProbability_total
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (C : ℕ) (hC : 0 < C) (v : TransversalThinning.Coordinate ℓ A) :
    ∑ j : AllocationLabel ℓ C, allocationProbability G (typeMass w) C v j = 1 :=
  allocationProbability_total G (typeMass w) C hC
    (typeMass_pair_balance G hparts w hsupport hbalance) v
omit [DecidableEq A] in
theorem allocation_coordinate_positive (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K) (C : ℕ)
    (X : TransversalThinning.Coordinate ℓ A → AllocationLabel ℓ C)
    (hX : 0 < CategoricalSampling.weight (allocationProbability G mass C) X)
    (v : TransversalThinning.Coordinate ℓ A) : 0 < allocationProbability G mass C v (X v) := by
  have hnonneg := allocationProbability_nonneg G mass hmass C v (X v)
  apply hnonneg.lt_of_ne'
  intro hz
  have hzero : CategoricalSampling.weight (allocationProbability G mass C) X = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ v) hz
  exact hX.ne' hzero
omit [DecidableEq A] in
theorem activePair_of_adj (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (v : TransversalThinning.Coordinate ℓ A) (hv : G.Adj v.1 v.2) : ActivePair G v := by
  constructor
  · intro hrole
    rcases v with ⟨⟨i, a⟩, ⟨j, b⟩⟩
    change i = j at hrole
    subst j
    exact hparts i a b hv
  · apply Finset.card_pos.mpr
    exact ⟨(v.1.2, v.2.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
omit [DecidableEq A] in
theorem actual_edge_assigned (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K) (C : ℕ)
    (X : TransversalThinning.Coordinate ℓ A → AllocationLabel ℓ C)
    (hX : 0 < CategoricalSampling.weight (allocationProbability G mass C) X)
    (v : TransversalThinning.Coordinate ℓ A) (hv : G.Adj v.1 v.2) :
    ∃ K c, X v = some (K, c) ∧ v.1.1 ∈ K ∧ v.2.1 ∈ K ∧ 0 < mass K := by
  have hp := allocation_coordinate_positive G mass hmass C X hX v
  have hactive := activePair_of_adj G hparts v hv
  cases hlabel : X v with
  | none => simp only [hlabel, allocationProbability, ite_eq_left hactive, lt_self_iff_false] at hp
  | some j =>
    rcases j with ⟨K, c⟩
    have hK : v.1.1 ∈ K ∧ v.2.1 ∈ K := by
      by_contra h
      simp only [hlabel, allocationProbability, hactive, true_and, ite_eq_right h, lt_self_iff_false] at hp
    refine ⟨K, c, rfl, hK.1, hK.2, ?_⟩
    by_contra h
    have hz : mass K = 0 := le_antisymm (le_of_not_gt h) (hmass K)
    simp only [hlabel, allocationProbability, hactive, hK.1, hK.2, and_self, ite_true, hz,
      zero_div, lt_self_iff_false] at hp
end Erdos1017.MultipartiteAllocation
end
end
-- GraphEmbeddingRegularity
section
noncomputable section
namespace Erdos1017.GraphEmbedding
variable {V W : Type*}
theorem edgeDensity_comap (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : V ↪ W) (s t : Finset V) :
    (G.comap e).edgeDensity s t = G.edgeDensity (s.map e) (t.map e) := by
  have hinter : ((G.comap e).interedges s t).map (e.prodMap e) = G.interedges (s.map e) (t.map e) := by
    ext v
    simp only [Finset.mem_map, SimpleGraph.mem_interedges_iff, SimpleGraph.comap_adj]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab⟩
    · rintro ⟨⟨a, ha, hleft⟩, ⟨b, hb, hright⟩, hab⟩
      refine ⟨(a, b), ⟨ha, hb, ?_⟩, ?_⟩
      · rw [hleft, hright]
        exact hab
      · exact Prod.ext hleft hright
  have hcard := congrArg Finset.card hinter
  simp only [Finset.card_map, SimpleGraph.interedges] at hcard
  simp only [SimpleGraph.edgeDensity, Rel.edgeDensity, hcard, Finset.card_map]
theorem isUniform_comap (G : SimpleGraph W) [DecidableRel G.Adj]
    (e : V ↪ W) (s t : Finset V) (ε : ℝ) (h : G.IsUniform ε (s.map e) (t.map e)) :
    (G.comap e).IsUniform ε s t := by
  intro s' hs t' ht hs' ht'
  have hreg := h (Finset.map_subset_map.mpr hs) (Finset.map_subset_map.mpr ht)
    (by simpa only [Finset.card_map] using hs') (by simpa only [Finset.card_map] using ht')
  simpa only [edgeDensity_comap] using hreg
end Erdos1017.GraphEmbedding
namespace Erdos1017.MultipartiteCounting
variable {k ℓ : ℕ} {A : Type*} [Fintype A]
def partVertexEmbedding (φ : Fin k ↪ Fin ℓ) : (Fin k × A) ↪ (Fin ℓ × A) :=
  φ.prodMap (Function.Embedding.refl A)
theorem part_map_embedding (φ : Fin k ↪ Fin ℓ) (i : Fin k) :
    (part (A := A) i).map (partVertexEmbedding φ) = part (φ i) := by
  rw [part, Finset.map_map]
  rfl
theorem part_density_embedding (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (φ : Fin k ↪ Fin ℓ) (i j : Fin k) :
    (G.comap (partVertexEmbedding φ)).edgeDensity (part i) (part j) = G.edgeDensity (part (φ i)) (part (φ j)) := by
  rw [GraphEmbedding.edgeDensity_comap, part_map_embedding, part_map_embedding]
theorem part_regular_embedding (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (φ : Fin k ↪ Fin ℓ) (i j : Fin k) (ε : ℝ)
    (h : G.IsUniform ε (part (φ i)) (part (φ j))) :
    (G.comap (partVertexEmbedding φ)).IsUniform ε (part i) (part j) := by
  apply GraphEmbedding.isUniform_comap
  simpa only [part_map_embedding] using h
end Erdos1017.MultipartiteCounting
end
end
-- MultipartiteProfileGraphs
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ k C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def pairCoordinateEmbedding (i j : Fin ℓ) : (A × A) ↪ ((Fin ℓ × A) × (Fin ℓ × A)) where
  toFun p := ((i, p.1), (j, p.2))
  inj' := by intro p q h; exact Prod.ext (congrArg (fun v => v.1.2) h) (congrArg (fun v => v.2.2) h)
omit [DecidableEq A] in
theorem pairEdgeCount_interedges (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (i j : Fin ℓ) :
    pairEdgeCount G i j = (G.interedges (MultipartiteCounting.part i) (MultipartiteCounting.part j)).card := by
  have heq : (Finset.univ.filter (fun p : A × A => G.Adj (i, p.1) (j, p.2))).map
      (pairCoordinateEmbedding i j) = G.interedges (MultipartiteCounting.part i) (MultipartiteCounting.part j) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_interedges_iff]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨(TransversalThinning.mem_part_iff _ _).mpr rfl,
        (TransversalThinning.mem_part_iff _ _).mpr rfl, hab⟩
    · rintro ⟨hleft, hright, hadj⟩
      have hleft := (TransversalThinning.mem_part_iff _ _).mp hleft
      have hright := (TransversalThinning.mem_part_iff _ _).mp hright
      refine ⟨(v.1.2, v.2.2), ?_, Prod.ext (Prod.ext hleft.symm rfl) (Prod.ext hright.symm rfl)⟩
      convert hadj using 1
      · exact Prod.ext hleft.symm rfl
      · exact Prod.ext hright.symm rfl
  have h := congrArg Finset.card heq
  simpa only [Finset.card_map, pairEdgeCount] using h
omit [DecidableEq A] in
theorem pair_density_eq [Nonempty A] (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (i j : Fin ℓ) :
    (G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j) : ℝ) =
      (pairEdgeCount G i j : ℝ) / (Fintype.card A : ℝ) ^ 2 := by
  rw [pairEdgeCount_interedges]
  simp only [SimpleGraph.edgeDensity, Rel.edgeDensity, MultipartiteCounting.part, Finset.card_map,
    Finset.card_univ, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, SimpleGraph.interedges, pow_two]
omit [DecidableEq A] in
theorem typeMass_pair_positive (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (K : Finset (Fin ℓ)) (hK : typeMass w K ≠ 0)
    (i j : Fin ℓ) (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) : 0 < pairEdgeCount G i j := by
  obtain ⟨S, hprofile, hw⟩ := typeMass_witness w K hK
  rw [← hprofile] at hi hj
  obtain ⟨⟨i', a⟩, ha, hia⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨j', b⟩, hb, hjb⟩ := Finset.mem_image.mp hj
  change i' = i at hia
  change j' = j at hjb
  subst i'
  subst j'
  have hadj := hsupport S hw ha hb (fun h => hij (congrArg Prod.fst h))
  exact Finset.card_pos.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
def profileCoordinateEmbedding (φ : Fin k ↪ Fin ℓ) :
    TransversalThinning.Coordinate k A ↪ TransversalThinning.Coordinate ℓ A :=
  (MultipartiteCounting.partVertexEmbedding φ).prodMap (MultipartiteCounting.partVertexEmbedding φ)
def allocationDensity (n C : ℕ) (mass : ℝ) : ℝ := mass / ((C : ℝ) * (n : ℝ) ^ 2)
omit [DecidableEq A] in
theorem allocationProbability_profile [Nonempty A]
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (mass : Finset (Fin ℓ) → ℝ) (C : ℕ) (hC : 0 < C)
    (K : Finset (Fin ℓ)) (c : Fin C) (φ : Fin k ↪ Fin ℓ)
    (hφ : ∀ i, φ i ∈ K)
    (hpair : ∀ i j : Fin k, i ≠ j → 0 < pairEdgeCount G (φ i) (φ j))
    (v : TransversalThinning.Coordinate k A) :
    allocationProbability G mass C (profileCoordinateEmbedding φ v) (some (K, c)) =
      TransversalThinning.partProbability (t := k) (u := 0)
        (TransversalThinning.normalizedProbability (t := k) (u := 0) (G.comap (MultipartiteCounting.partVertexEmbedding φ))
          (allocationDensity (Fintype.card A) C (mass K))) v := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hCp : (0 : ℝ) < C := by exact_mod_cast hC
  by_cases hv : v.1.1 = v.2.1
  · have hsame : ¬ActivePair G (profileCoordinateEmbedding φ v) := by
      intro h
      exact h.1 (congrArg φ hv)
    simp only [allocationProbability, hsame, false_and, ite_false, TransversalThinning.partProbability,
      TransversalThinning.normalizedProbability, ite_eq_left hv]
  · have hpositive := hpair v.1.1 v.2.1 hv
    have hactive : ActivePair G (profileCoordinateEmbedding φ v) := ⟨φ.injective.ne hv, hpositive⟩
    have hcount : (0 : ℝ) < pairEdgeCount G (φ v.1.1) (φ v.2.1) := by exact_mod_cast hpositive
    have hleft : ((profileCoordinateEmbedding φ) v).1.1 ∈ K := hφ v.1.1
    have hright : ((profileCoordinateEmbedding φ) v).2.1 ∈ K := hφ v.2.1
    simp only [allocationProbability, hactive, hleft, hright, and_self, ite_true, TransversalThinning.partProbability,
      TransversalThinning.normalizedProbability, ite_eq_right hv, TransversalThinning.pairDensity,
      MultipartiteCounting.part_density_embedding, pair_density_eq, allocationDensity]
    change mass K / ((C : ℝ) * pairEdgeCount G (φ v.1.1) (φ v.2.1)) =
      (mass K / ((C : ℝ) * (Fintype.card A : ℝ) ^ 2)) /
        ((pairEdgeCount G (φ v.1.1) (φ v.2.1) : ℝ) / (Fintype.card A : ℝ) ^ 2)
    field_simp
end Erdos1017.MultipartiteAllocation
end
end
-- MultipartiteEdgeSums
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def coordinatePairEquiv : TransversalThinning.Coordinate ℓ A ≃ (Fin ℓ × Fin ℓ) × (A × A) where
  toFun v := ((v.1.1, v.2.1), (v.1.2, v.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv := by rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩; rfl
  right_inv := by rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩; rfl
omit [DecidableEq A] in
theorem sum_coordinates (f : TransversalThinning.Coordinate ℓ A → ℝ) :
    (∑ v, f v) = ∑ e : Fin ℓ × Fin ℓ, ∑ p : A × A, f ((e.1, p.1), (e.2, p.2)) := by
  have h := Fintype.sum_equiv (coordinatePairEquiv (ℓ := ℓ) (A := A)) f
    (fun p => f ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun v => rfl)
  rw [h, Fintype.sum_prod_type]
omit [DecidableEq A] in
theorem sum_graphEdges (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (f : TransversalThinning.Coordinate ℓ A → ℝ) :
    (∑ v ∈ TransversalClique.graphEdges G, f v) =
      ∑ e ∈ MultipartiteExtension.completeEdges ℓ, ∑ p : A × A,
        if G.Adj (e.1, p.1) (e.2, p.2) then f ((e.1, p.1), (e.2, p.2)) else 0 := by
  simp only [TransversalClique.graphEdges, Finset.sum_filter]
  rw [sum_coordinates]
  simp only [MultipartiteExtension.completeEdges, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.1 < e.2
  · simp only [he, true_and, ite_true]
  · simp only [he, false_and, ite_false, Finset.sum_const_zero]
omit [DecidableEq A] in
theorem graphEdges_card (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj] :
    ((TransversalClique.graphEdges G).card : ℝ) =
      ∑ e ∈ MultipartiteExtension.completeEdges ℓ, (pairEdgeCount G e.1 e.2 : ℝ) := by
  have h := sum_graphEdges G (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro e _
  rw [pairEdgeCount, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
omit [DecidableEq A] in
theorem graphEdges_card_le (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (D : ℝ) (hD : ∀ i j : Fin ℓ, i < j → (pairEdgeCount G i j : ℝ) ≤ D) :
    ((TransversalClique.graphEdges G).card : ℝ) ≤ ℓ.choose 2 * D := by
  rw [graphEdges_card]
  calc
    _ ≤ ∑ _ ∈ MultipartiteExtension.completeEdges ℓ, D := Finset.sum_le_sum (fun e he => hD _ _ (Finset.mem_filter.mp he).2)
    _ = _ := by simp only [Finset.sum_const, TransversalClique.completeEdges_card, nsmul_eq_mul]
end Erdos1017.MultipartiteAllocation
end
end
-- AllocatedEdgeCounts
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def allocatedEdges {J : Type*} [DecidableEq J]
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (X : TransversalThinning.Coordinate ℓ A → J) (j : J) : Finset (TransversalThinning.Coordinate ℓ A) :=
  (TransversalClique.graphEdges G).filter (fun v => X v = j)
theorem allocatedEdges_expectation {J : Type*} [Fintype J] [DecidableEq J]
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (q : TransversalThinning.Coordinate ℓ A → J → ℝ)
    (hq : ∀ v, ∑ j, q v j = 1) (j : J) :
    (∑ X, CategoricalSampling.weight q X * ((allocatedEdges G X j).card : ℝ)) =
      ∑ v ∈ TransversalClique.graphEdges G, q v j := by
  have hcard (X : TransversalThinning.Coordinate ℓ A → J) :
      ((allocatedEdges G X j).card : ℝ) =
        ∑ v ∈ TransversalClique.graphEdges G, if X v = j then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones]
    simp only [allocatedEdges, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hfirst (v : TransversalThinning.Coordinate ℓ A) :
      (∑ X, CategoricalSampling.weight q X * (if X v = j then (1 : ℝ) else 0)) = q v j := by
    have h := CategoricalSampling.projection_expectation q hq j (fun B => Selector.bit (B v))
    rw [CliqueSampling.bernoulli_first_moment] at h
    simpa only [CategoricalSampling.projection, Selector.bit, decide_eq_true_eq] using h
  simp only [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => hfirst v)
omit [DecidableEq A] in
theorem sum_pair_charge (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (i j : Fin ℓ) (z : ℝ) :
    (∑ p : A × A, if G.Adj (i, p.1) (j, p.2) then z else 0) = pairEdgeCount G i j * z := by
  rw [pairEdgeCount, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
theorem sum_profile_pairs (K : Finset (Fin ℓ)) (z : ℝ) :
    (∑ e ∈ MultipartiteExtension.completeEdges ℓ, if e.1 ∈ K ∧ e.2 ∈ K then z else 0) =
      K.card.choose 2 * z := by
  rw [← Finset.sum_filter]
  have heq : (MultipartiteExtension.completeEdges ℓ).filter (fun e => e.1 ∈ K ∧ e.2 ∈ K) =
      (K ×ˢ K).filter (fun e => e.1 < e.2) := by
    ext e
    simp only [MultipartiteExtension.completeEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product]
    tauto
  rw [heq, Finset.sum_const, Finset.card_product_filter_lt, nsmul_eq_mul]
theorem allocated_profile_expectation
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (C : ℕ) (hC : 0 < C) (K : Finset (Fin ℓ)) (c : Fin C) :
    (∑ X, CategoricalSampling.weight (allocationProbability G (typeMass w) C) X *
      ((allocatedEdges G X (some (K, c))).card : ℝ)) =
      K.card.choose 2 * typeMass w K / C := by
  rw [allocatedEdges_expectation G _ (typeMass_allocationProbability_total G hparts w hsupport hbalance C hC), sum_graphEdges]
  have hCp : (0 : ℝ) < C := by exact_mod_cast hC
  have hinner (e : Fin ℓ × Fin ℓ) (he : e ∈ MultipartiteExtension.completeEdges ℓ) :
      (∑ p : A × A, if G.Adj (e.1, p.1) (e.2, p.2) then
        allocationProbability G (typeMass w) C ((e.1, p.1), (e.2, p.2)) (some (K, c)) else 0) =
      if e.1 ∈ K ∧ e.2 ∈ K then typeMass w K / C else 0 := by
    have hlt := (Finset.mem_filter.mp he).2
    by_cases hK : e.1 ∈ K ∧ e.2 ∈ K
    · by_cases hz : typeMass w K = 0
      · simp only [allocationProbability, hz, zero_div, ite_self, Finset.sum_const_zero]
      · have hpositive := typeMass_pair_positive G w hsupport K hz e.1 e.2 hK.1 hK.2 hlt.ne
        have hcount : (0 : ℝ) < pairEdgeCount G e.1 e.2 := by exact_mod_cast hpositive
        have hactive (p : A × A) : ActivePair G ((e.1, p.1), (e.2, p.2)) := ⟨hlt.ne, hpositive⟩
        simp only [allocationProbability, hactive, hK.1, hK.2, and_self, ite_true]
        rw [sum_pair_charge]
        field_simp
    · have hpoint (p : A × A) : allocationProbability G (typeMass w) C ((e.1, p.1), (e.2, p.2)) (some (K, c)) = 0 := by
        change (if ActivePair G ((e.1, p.1), (e.2, p.2)) ∧ e.1 ∈ K ∧ e.2 ∈ K then
          typeMass w K / ((C : ℝ) * pairEdgeCount G e.1 e.2) else 0) = 0
        exact ite_eq_right (fun h => hK h.2)
      simp only [hpoint, ite_self, Finset.sum_const_zero, ite_eq_right hK]
  rw [Finset.sum_congr rfl hinner, sum_profile_pairs]
  ring
end Erdos1017.MultipartiteAllocation
end
end
-- EmbeddedCliqueGeometry
section
noncomputable section
namespace Erdos1017.TransversalClique
open TransversalThinning MultipartiteAllocation
variable {k ℓ : ℕ} {A : Type*} [DecidableEq A]
def embeddedVertices (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) : Finset (Fin ℓ × A) :=
  (vertices x).map (MultipartiteCounting.partVertexEmbedding φ.toEmbedding)
def embeddedEdges (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) : Finset (Coordinate ℓ A) :=
  (edges x).map (profileCoordinateEmbedding φ.toEmbedding)
theorem embeddedVertices_card (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) :
    (embeddedVertices φ x).card = k := by
  rw [embeddedVertices, Finset.card_map, vertices_card]
theorem embeddedEdges_card (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) :
    (embeddedEdges φ x).card = k.choose 2 := by
  rw [embeddedEdges, Finset.card_map, edges_card]
theorem mem_embeddedVertices (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) (v : Fin ℓ × A) :
    v ∈ embeddedVertices φ x ↔ ∃ i, (φ i, x i) = v := by
  simp only [embeddedVertices, vertices, Finset.mem_map, Finset.mem_image, Finset.mem_univ,
    true_and, exists_exists_eq_and]
  rfl
theorem mem_embeddedEdges (φ : Fin k ↪o Fin ℓ) (x : Fin k → A) (v : Coordinate ℓ A) :
    v ∈ embeddedEdges φ x ↔ v.1.1 < v.2.1 ∧
      v.1 ∈ embeddedVertices φ x ∧ v.2 ∈ embeddedVertices φ x := by
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hij, ha, hb⟩ := (mem_edges_iff x w).mp hw
    refine ⟨φ.strictMono hij, (mem_embeddedVertices φ x _).mpr ?_, (mem_embeddedVertices φ x _).mpr ?_⟩
    · exact ⟨w.1.1, Prod.ext rfl ha⟩
    · exact ⟨w.2.1, Prod.ext rfl hb⟩
  · rintro ⟨hlt, ha, hb⟩
    obtain ⟨i, hi⟩ := (mem_embeddedVertices φ x _).mp ha
    obtain ⟨j, hj⟩ := (mem_embeddedVertices φ x _).mp hb
    have hij : i < j := φ.lt_iff_lt.mp (by simpa only [← hi, ← hj] using hlt)
    refine Finset.mem_map.mpr ⟨((i, x i), (j, x j)), (mem_edges_iff x _).mpr ⟨hij, rfl, rfl⟩, ?_⟩
    exact Prod.ext hi hj
theorem embeddedVertices_role_ne (φ : Fin k ↪o Fin ℓ) (x : Fin k → A)
    {v w : Fin ℓ × A} (hv : v ∈ embeddedVertices φ x) (hw : w ∈ embeddedVertices φ x)
    (hvw : v ≠ w) : v.1 ≠ w.1 := by
  obtain ⟨i, rfl⟩ := (mem_embeddedVertices φ x _).mp hv
  obtain ⟨j, rfl⟩ := (mem_embeddedVertices φ x _).mp hw
  intro h
  exact hvw (by rw [φ.injective h])
theorem embeddedVertices_injective (φ : Fin k ↪o Fin ℓ) :
    Function.Injective (embeddedVertices (A := A) φ) := by
  intro x y h
  funext i
  have hi : (φ i, x i) ∈ embeddedVertices φ y := by
    rw [← h]
    exact (mem_embeddedVertices φ x _).mpr ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := (mem_embeddedVertices φ y _).mp hi
  have hij : j = i := φ.injective (congrArg Prod.fst hj)
  simpa only [hij] using (congrArg Prod.snd hj).symm
variable [Fintype A]
theorem embeddedVertices_isClique (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (φ : Fin k ↪o Fin ℓ) (x : Fin k → A)
    (hx : x ∈ assignments (G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding))) :
    G.IsClique (embeddedVertices φ x : Set (Fin ℓ × A)) := by
  intro v hv w hw hvw
  obtain ⟨i, rfl⟩ := (mem_embeddedVertices φ x _).mp hv
  obtain ⟨j, rfl⟩ := (mem_embeddedVertices φ x _).mp hw
  exact vertices_isClique _ x hx
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    (fun h => hvw (congrArg (MultipartiteCounting.partVertexEmbedding φ.toEmbedding) h))
end Erdos1017.TransversalClique
end
end
-- MultipartiteProfileRegularity
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
variable {ℓ C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def profileRoleEmbedding (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) :
    Fin (2 + (K.card - 2)) ↪o Fin ℓ := K.orderEmbOfFin (by omega)
theorem profileRoleEmbedding_mem (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card)
    (i : Fin (2 + (K.card - 2))) : profileRoleEmbedding K hK i ∈ K :=
  K.orderEmbOfFin_mem _ i
def profileGraph (G : SimpleGraph (Fin ℓ × A)) (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) :
    SimpleGraph (Fin (2 + (K.card - 2)) × A) :=
  G.comap (MultipartiteCounting.partVertexEmbedding (profileRoleEmbedding K hK).toEmbedding)
instance (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) : DecidableRel (profileGraph G K hK).Adj :=
  inferInstanceAs (DecidableRel (G.comap _).Adj)
omit [DecidableEq A] in
theorem profileGraph_regular_density [Nonempty A]
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (w : Finset (Fin ℓ × A) → ℝ)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (ε δ : ℝ)
    (hclean : ∀ i j : Fin ℓ, i < j →
      (∀ a b : A, ¬G.Adj (i, a) (j, b)) ∨
        (G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
          δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j)))
    (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) (hmass : typeMass w K ≠ 0)
    (i j : Fin (2 + (K.card - 2))) (hij : i < j) :
    (profileGraph G K hK).IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
      δ ≤ TransversalThinning.pairDensity (t := 2) (u := K.card - 2) (profileGraph G K hK) (i, j) := by
  let φ := profileRoleEmbedding K hK
  have hlt := φ.strictMono hij
  have hpos := typeMass_pair_positive G w hsupport K hmass (φ i) (φ j)
    (profileRoleEmbedding_mem K hK i) (profileRoleEmbedding_mem K hK j) hlt.ne
  rcases hclean (φ i) (φ j) hlt with hempty | hregular
  · have hzero : pairEdgeCount G (φ i) (φ j) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hempty p.1 p.2 (Finset.mem_filter.mp hp).2
    omega
  · constructor
    · exact MultipartiteCounting.part_regular_embedding G φ.toEmbedding i j ε hregular.1
    · change δ ≤ ((G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding)).edgeDensity
        (MultipartiteCounting.part i) (MultipartiteCounting.part j) : ℝ)
      rw [MultipartiteCounting.part_density_embedding]
      exact hregular.2
omit [DecidableEq A] in
theorem pairEdgeCount_le (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj] (i j : Fin ℓ) :
    pairEdgeCount G i j ≤ Fintype.card A ^ 2 := by
  have h := Finset.card_le_card (Finset.filter_subset (fun p : A × A => G.Adj (i, p.1) (j, p.2)) Finset.univ)
  simpa only [pairEdgeCount, Finset.card_univ, Fintype.card_prod, pow_two] using h
theorem typeMass_le_part_square
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) : typeMass w K ≤ (Fintype.card A : ℝ) ^ 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := (Finset.one_lt_card (s := K)).mp (by omega)
  have h := typeMass_le_pairEdgeCount G hparts w hw hsupport hbalance K i j hij hi hj
  have hcard : (pairEdgeCount G i j : ℝ) ≤ (Fintype.card A : ℝ) ^ 2 := by exact_mod_cast pairEdgeCount_le G i j
  exact h.trans hcard
theorem allocationDensity_bounds [Nonempty A]
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (w : Finset (Fin ℓ × A) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hsupport : ∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × A)))
    (hbalance : ∀ v z, G.Adj v z → pairLoad w v z = 1)
    (δ : ℝ) (C : ℕ) (hC : 0 < C) (hscale : 1 ≤ (C : ℝ) * δ)
    (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card) (hmass : 0 < typeMass w K) :
    0 < allocationDensity (Fintype.card A) C (typeMass w K) ∧
      allocationDensity (Fintype.card A) C (typeMass w K) ≤ δ := by
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hCp : (0 : ℝ) < C := by exact_mod_cast hC
  constructor
  · exact div_pos hmass (mul_pos hCp (sq_pos_of_pos hn))
  · apply (div_le_iff₀ (mul_pos hCp (sq_pos_of_pos hn))).mpr
    have hmass := typeMass_le_part_square G hparts w hw hsupport hbalance K hK
    have hmul := mul_le_mul_of_nonneg_right hscale (sq_nonneg (Fintype.card A : ℝ))
    nlinarith only [hmass, hmul]
end Erdos1017.MultipartiteAllocation
end
end
-- ThinnedPairCounts
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning MultipartiteAllocation
variable {u : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
theorem pairEdgeCount_thinned (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (X : Coordinate (2 + u) A → Bool) (i j : Fin (2 + u)) (hij : i < j) :
    pairEdgeCount (thinned G X) i j =
      (retainedBases (MultipartiteExtension.bases (t := 2)
        (G.comap (MultipartiteCounting.roleEquiv (pairRoleEquiv i j))))
          (fun v => X (roleCoordinateEquiv (pairRoleEquiv i j) v))).card := by
  symm
  let σ := pairRoleEquiv i j
  have hmem (x : Fin 2 → A) :
      x ∈ retainedBases (MultipartiteExtension.bases (t := 2)
        (G.comap (MultipartiteCounting.roleEquiv σ))) (fun v => X (roleCoordinateEquiv σ v)) ↔
        (thinned G X).Adj (i, x 0) (j, x 1) := by
    rw [mem_retainedBases_iff, baseRetained_two_iff, thinned_adj_iff G X hij]
    have hedge : roleCoordinateEquiv σ (baseEdge x) = ((i, x 0), (j, x 1)) := by
      rw [show roleCoordinateEquiv σ (baseEdge x) = roleCoordinate σ (baseEdge x) from rfl,
        roleCoordinate_of_lt _ _ (by change (0 : ℕ) < 1; omega)]
      simp only [σ, baseEdge, pairRoleEquiv_first _ _ hij.ne, pairRoleEquiv_second, hij, ite_true]
    rw [hedge]
    apply and_congr ?_ Iff.rfl
    simp only [MultipartiteExtension.bases, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h := h 0 1 (by decide)
      simpa only [SimpleGraph.comap_adj, MultipartiteCounting.roleEquiv, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, σ, pairRoleEquiv_first _ _ hij.ne, pairRoleEquiv_second] using h
    · intro h a b hab
      have hAdj : (G.comap (MultipartiteCounting.roleEquiv σ)).Adj
          (Fin.castAdd u 0, x 0) (Fin.castAdd u 1, x 1) := by
        simpa only [SimpleGraph.comap_adj, MultipartiteCounting.roleEquiv, Equiv.prodCongr_apply,
          Equiv.refl_apply, Prod.map_apply, σ, pairRoleEquiv_first _ _ hij.ne, pairRoleEquiv_second] using h
      fin_cases a <;> fin_cases b
      all_goals first | exact hAdj | (simp only [Fin.lt_def] at hab; omega)
  apply Finset.card_bij (fun x _ => (x 0, x 1))
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem x).mp hx⟩
  · intro x _ y _ hxy
    funext a
    fin_cases a
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  · intro p hp
    let x : Fin 2 → A := ![p.1, p.2]
    refine ⟨x, (hmem x).mpr ?_, ?_⟩
    · exact (Finset.mem_filter.mp hp).2
    · rfl
theorem graphEdges_card_le_of_role_control
    (G : SimpleGraph (Fin (2 + u) × A)) [DecidableRel G.Adj]
    (X : Coordinate (2 + u) A → Bool) (α ρ : ℝ)
    (h : ∀ σ : Equiv.Perm (Fin (2 + u)),
      |((retainedBases (MultipartiteExtension.bases (t := 2) (G.comap (MultipartiteCounting.roleEquiv σ)))
        (fun v => X (roleCoordinateEquiv σ v))).card : ℝ) - α * (Fintype.card A : ℝ) ^ 2| <
          ρ * α * (Fintype.card A : ℝ) ^ 2) :
    ((graphEdges (thinned G X)).card : ℝ) ≤
      (2 + u).choose 2 * ((1 + ρ) * α * (Fintype.card A : ℝ) ^ 2) := by
  apply graphEdges_card_le
  intro i j hij
  rw [pairEdgeCount_thinned G X i j hij]
  have hupper := (abs_lt.mp (h (pairRoleEquiv i j))).2
  linarith
end Erdos1017.TransversalClique
end
end
-- AllocatedProfileEdgeTransport
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open TransversalThinning TransversalClique
variable {ℓ k C : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [DecidableEq A] in
theorem map_graphEdges_eq_allocated
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (K : Finset (Fin ℓ)) (c : Fin C) (φ : Fin k ↪o Fin ℓ)
    (hφ : ∀ i ∈ K, ∃ j, φ j = i)
    (X : Coordinate ℓ A → AllocationLabel ℓ C)
    (hsupport : ∀ v ∈ allocatedEdges G X (some (K, c)), v.1.1 ∈ K ∧ v.2.1 ∈ K) :
    (graphEdges (thinned (G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding))
      (fun v => CategoricalSampling.projection (some (K, c)) X (profileCoordinateEmbedding φ.toEmbedding v)))).map
        (profileCoordinateEmbedding φ.toEmbedding) = allocatedEdges G X (some (K, c)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hw).2
    have h := (thinned_adj_iff _ _ hlt w.1.2 w.2.2).mp hadj
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.strictMono hlt, h.1⟩
    · simpa only [CategoricalSampling.projection, decide_eq_true_eq] using h.2
  · intro hv
    obtain ⟨hi, hj⟩ := hsupport v hv
    obtain ⟨i, hi⟩ := hφ v.1.1 hi
    obtain ⟨j, hj⟩ := hφ v.2.1 hj
    obtain ⟨hG, hlabel⟩ := Finset.mem_filter.mp hv
    obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hG).2
    have hij : i < j := φ.lt_iff_lt.mp (by simpa only [hi, hj] using hlt)
    let w : Coordinate k A := ((i, v.1.2), (j, v.2.2))
    have heq : profileCoordinateEmbedding φ.toEmbedding w = v := Prod.ext (Prod.ext hi rfl) (Prod.ext hj rfl)
    refine Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ?_⟩, heq⟩
    apply (thinned_adj_iff _ _ hij _ _).mpr
    constructor
    · change G.Adj (φ i, v.1.2) (φ j, v.2.2)
      simpa only [hi, hj] using hadj
    · change decide (X (profileCoordinateEmbedding φ.toEmbedding w) = some (K, c)) = true
      exact decide_eq_true (heq ▸ hlabel)
omit [DecidableEq A] in
theorem allocatedEdges_roles
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b))
    (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K)
    (X : Coordinate ℓ A → AllocationLabel ℓ C)
    (hX : 0 < CategoricalSampling.weight (allocationProbability G mass C) X)
    (K : Finset (Fin ℓ)) (c : Fin C) (v : Coordinate ℓ A)
    (hv : v ∈ allocatedEdges G X (some (K, c))) : v.1.1 ∈ K ∧ v.2.1 ∈ K := by
  obtain ⟨hvG, hvlabel⟩ := Finset.mem_filter.mp hv
  obtain ⟨K', c', hlabel, hi, hj, _⟩ := actual_edge_assigned G hparts mass hmass C X hX v (Finset.mem_filter.mp hvG).2.2
  have h := Option.some.inj (hvlabel.symm.trans hlabel)
  have hK : K = K' := congrArg Prod.fst h
  simpa only [hK] using And.intro hi hj
theorem profileRoleEmbedding_surjective (K : Finset (Fin ℓ)) (hK : 2 ≤ K.card)
    (i : Fin ℓ) (hi : i ∈ K) : ∃ j, profileRoleEmbedding K hK j = i := by
  change i ∈ Set.range (profileRoleEmbedding K hK)
  rw [show Set.range (profileRoleEmbedding K hK) = K from K.range_orderEmbOfFin (by omega)]
  exact hi
end Erdos1017.MultipartiteAllocation
end
end
-- IndexedCliquePacking
section
noncomputable section
namespace Erdos1017
open scoped BigOperators
variable {n : ℕ} {I : Type*} [Fintype I]
omit [Fintype I] in
theorem indexedCliques_injective (S : I → Finset (Fin n))
    (hsize : ∀ i, 2 ≤ (S i).card)
    (hedge : ∀ i j u v, u ≠ v → u ∈ S i → v ∈ S i → u ∈ S j → v ∈ S j → i = j) :
    Function.Injective S := by
  intro i j h
  obtain ⟨u, hu, v, hv, huv⟩ := (Finset.one_lt_card (s := S i)).mp (by have := hsize i; omega)
  exact hedge i j u v huv hu hv (h ▸ hu) (h ▸ hv)
theorem indexedCliques_packing (G : SimpleGraph (Fin n)) (S : I → Finset (Fin n))
    (hsize : ∀ i, 2 ≤ (S i).card) (hclique : ∀ i, G.IsClique (S i : Set (Fin n)))
    (hedge : ∀ i j u v, u ≠ v → u ∈ S i → v ∈ S i → u ∈ S j → v ∈ S j → i = j) :
    IsCliqueEdgePacking G (Finset.univ.image S) := by
  classical
  constructor
  · intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨hsize i, hclique i⟩
  · intro u v huv U hU hu hv V hV hu' hv'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg S (hedge i j u v huv hu hv hu' hv')
theorem cliquePartitionNumber_le_indexed_savings (G : SimpleGraph (Fin n))
    (S : I → Finset (Fin n)) (hsize : ∀ i, 2 ≤ (S i).card)
    (hclique : ∀ i, G.IsClique (S i : Set (Fin n)))
    (hedge : ∀ i j u v, u ≠ v → u ∈ S i → v ∈ S i → u ∈ S j → v ∈ S j → i = j) :
    (cliquePartitionNumber G : ℝ) ≤ (G.edgeSet.ncard : ℝ) -
      ∑ i, (((S i).card.choose 2 : ℝ) - 1) := by
  classical
  have h := cliquePartitionNumber_le_edge_savings G (Finset.univ.image S)
    (indexedCliques_packing G S hsize hclique hedge)
  rw [Finset.sum_image (indexedCliques_injective S hsize hedge).injOn] at h
  exact h
end Erdos1017
end
end
-- EmbeddedCliquePacking
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning MultipartiteAllocation
variable {ℓ : ℕ} {A J : Type*} [Fintype A] [DecidableEq A] [DecidableEq J]
theorem embeddedEdges_selected (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    {k : ℕ} (φ : Fin k ↪o Fin ℓ) (X : Coordinate ℓ A → J) (label : J)
    (x : Fin k → A)
    (hx : x ∈ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding))
      (fun v => CategoricalSampling.projection label X (profileCoordinateEmbedding φ.toEmbedding v))))
    (v : Coordinate ℓ A) (hv : v ∈ embeddedEdges φ x) : X v = label := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  have h := (mem_edges_iff x w).mp hw
  have hreal := (Finset.mem_filter.mp hx).2
  have hadj := hreal (w.1.1, w.2.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
  have hsel := ((thinned_adj_iff _ _ h.1 _ _).mp hadj).2
  rw [h.2.1, h.2.2] at hsel
  simpa only [CategoricalSampling.projection, decide_eq_true_eq] using hsel
theorem embeddedVertices_selected_isClique (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    {k : ℕ} (φ : Fin k ↪o Fin ℓ) (X : Coordinate ℓ A → J) (label : J)
    (x : Fin k → A)
    (hx : x ∈ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding))
      (fun v => CategoricalSampling.projection label X (profileCoordinateEmbedding φ.toEmbedding v)))) :
    G.IsClique (embeddedVertices φ x : Set (Fin ℓ × A)) := by
  apply embeddedVertices_isClique G φ x
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro e he
  exact ((Finset.mem_filter.mp hx).2 e he).1
theorem embeddedEdges_disjoint_of_label_ne (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    {k m : ℕ} (φ : Fin k ↪o Fin ℓ) (ψ : Fin m ↪o Fin ℓ)
    (X : Coordinate ℓ A → J) (a b : J) (hab : a ≠ b)
    (x : Fin k → A) (y : Fin m → A)
    (hx : x ∈ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding φ.toEmbedding))
      (fun v => CategoricalSampling.projection a X (profileCoordinateEmbedding φ.toEmbedding v))))
    (hy : y ∈ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding ψ.toEmbedding))
      (fun v => CategoricalSampling.projection b X (profileCoordinateEmbedding ψ.toEmbedding v)))) :
    Disjoint (embeddedEdges φ x) (embeddedEdges ψ y) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hab ((embeddedEdges_selected G φ X a x hx v hv).symm.trans
    (embeddedEdges_selected G ψ X b y hy v hw))
omit [Fintype A] in
theorem embeddedEdges_disjoint {k : ℕ} (φ : Fin k ↪o Fin ℓ) (x y : Fin k → A)
    (hxy : Disjoint (edges x) (edges y)) :
    Disjoint (embeddedEdges φ x) (embeddedEdges φ y) := by
  exact (Finset.disjoint_map _).mpr hxy
omit [Fintype A] in
theorem embeddedEdges_common {k m : ℕ} (φ : Fin k ↪o Fin ℓ) (ψ : Fin m ↪o Fin ℓ)
    (x : Fin k → A) (y : Fin m → A) {v w : Fin ℓ × A} (hvw : v ≠ w)
    (hvx : v ∈ embeddedVertices φ x) (hwx : w ∈ embeddedVertices φ x)
    (hvy : v ∈ embeddedVertices ψ y) (hwy : w ∈ embeddedVertices ψ y) :
    ∃ c, c ∈ embeddedEdges φ x ∧ c ∈ embeddedEdges ψ y := by
  have hroles := embeddedVertices_role_ne φ x hvx hwx hvw
  rcases lt_or_gt_of_ne hroles with hlt | hlt
  · exact ⟨(v, w), (mem_embeddedEdges φ x _).mpr ⟨hlt, hvx, hwx⟩,
      (mem_embeddedEdges ψ y _).mpr ⟨hlt, hvy, hwy⟩⟩
  · exact ⟨(w, v), (mem_embeddedEdges φ x _).mpr ⟨hlt, hwx, hvx⟩,
      (mem_embeddedEdges ψ y _).mpr ⟨hlt, hwy, hvy⟩⟩
theorem taggedEmbeddedEdges_disjoint {I : Type*}
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (k : I → ℕ) (φ : ∀ i, Fin (k i) ↪o Fin ℓ)
    (X : Coordinate ℓ A → J) (label : I → J) (hlabel : Function.Injective label)
    (T : ∀ i, Finset (Fin (k i) → A))
    (hT : ∀ i, T i ⊆ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding (φ i).toEmbedding))
      (fun v => CategoricalSampling.projection (label i) X (profileCoordinateEmbedding (φ i).toEmbedding v))))
    (hdisjoint : ∀ i, (T i : Set (Fin (k i) → A)).PairwiseDisjoint edges)
    (a b : (i : I) × T i) (hab : a ≠ b) :
    Disjoint (embeddedEdges (φ a.1) a.2.val) (embeddedEdges (φ b.1) b.2.val) := by
  classical
  rcases a with ⟨i, x, hx⟩
  rcases b with ⟨j, y, hy⟩
  by_cases hij : i = j
  · subst j
    apply embeddedEdges_disjoint
    apply hdisjoint i hx hy
    intro hxy
    subst y
    exact hab rfl
  · exact embeddedEdges_disjoint_of_label_ne G (φ i) (φ j) X (label i) (label j)
      (hlabel.ne hij) x y (hT i hx) (hT j hy)
theorem cliquePartitionNumber_le_embedded_matchings {I : Type*} [Fintype I] {n : ℕ}
    (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin n)) (f : (Fin ℓ × A) ↪ Fin n)
    (hf : ∀ v w, G.Adj v w → H.Adj (f v) (f w))
    (k : I → ℕ) (hk : ∀ i, 2 ≤ k i) (φ : ∀ i, Fin (k i) ↪o Fin ℓ)
    (X : Coordinate ℓ A → J) (label : I → J) (hlabel : Function.Injective label)
    (T : ∀ i, Finset (Fin (k i) → A))
    (hT : ∀ i, T i ⊆ assignments (thinned (G.comap (MultipartiteCounting.partVertexEmbedding (φ i).toEmbedding))
      (fun v => CategoricalSampling.projection (label i) X (profileCoordinateEmbedding (φ i).toEmbedding v))))
    (hdisjoint : ∀ i, (T i : Set (Fin (k i) → A)).PairwiseDisjoint edges) :
    (cliquePartitionNumber H : ℝ) ≤ (H.edgeSet.ncard : ℝ) -
      ∑ i, (T i).card * (((k i).choose 2 : ℝ) - 1) := by
  classical
  let S (a : (i : I) × T i) := (embeddedVertices (φ a.1) a.2.val).map f
  have hsize (a : (i : I) × T i) : 2 ≤ (S a).card := by
    simpa only [S, Finset.card_map, embeddedVertices_card] using hk a.1
  have hclique (a : (i : I) × T i) : H.IsClique (S a : Set (Fin n)) := by
    intro v hv w hw hvw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    apply hf
    exact embeddedVertices_selected_isClique G (φ a.1) X (label a.1) a.2.val (hT a.1 a.2.property)
      hv' hw' (fun h => hvw (congrArg f h))
  have hedge (a b : (i : I) × T i) (u v : Fin n) (huv : u ≠ v)
      (hua : u ∈ S a) (hva : v ∈ S a) (hub : u ∈ S b) (hvb : v ∈ S b) : a = b := by
    by_contra hab
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hua
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hva
    have hub' : u' ∈ embeddedVertices (φ b.1) b.2.val := by simpa only [S, Finset.mem_map, f.injective.eq_iff, exists_eq_right] using hub
    have hvb' : v' ∈ embeddedVertices (φ b.1) b.2.val := by simpa only [S, Finset.mem_map, f.injective.eq_iff, exists_eq_right] using hvb
    obtain ⟨c, hca, hcb⟩ := embeddedEdges_common (φ a.1) (φ b.1) a.2.val b.2.val
      (fun h => huv (congrArg f h)) hu' hv' hub' hvb'
    exact Finset.disjoint_left.mp (taggedEmbeddedEdges_disjoint G k φ X label hlabel T hT hdisjoint a b hab) hca hcb
  have h := cliquePartitionNumber_le_indexed_savings H S hsize hclique hedge
  simp only [S, Finset.card_map, embeddedVertices_card, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h
  exact h
end Erdos1017.TransversalClique
end
end
-- CoupledProfilePacking
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
open TransversalThinning TransversalClique
def layerRank {ℓ C b : ℕ} (L : Finset (Finset (Fin ℓ) × Fin C))
    (hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b) (i : L) : Fin (b - 2) :=
  ⟨i.val.1.card - 3, by have := hL i.val i.property; omega⟩
def layerEmbedding {ℓ C b : ℕ} (L : Finset (Finset (Fin ℓ) × Fin C))
    (hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b) (i : L) :
    Fin (2 + ((layerRank L hL i).val + 1)) ↪o Fin ℓ :=
  i.val.1.orderEmbOfFin (by have := hL i.val i.property; dsimp only [layerRank]; omega)
theorem layerEmbedding_mem {ℓ C b : ℕ} (L : Finset (Finset (Fin ℓ) × Fin C))
    (hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b) (i : L)
    (j : Fin (2 + ((layerRank L hL i).val + 1))) : layerEmbedding L hL i j ∈ i.val.1 :=
  i.val.1.orderEmbOfFin_mem _ j
theorem exists_coupled_profile_matchings (b : ℕ) (hb : 3 ≤ b) (δ ρ : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (M : ℕ) (α₀ : ℝ), 0 < α₀ →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ (ℓ C : ℕ), 0 < C → 1 ≤ (C : ℝ) * δ →
        ∀ (G : SimpleGraph (Fin ℓ × Fin n)) [DecidableRel G.Adj]
          (_hparts : ∀ i (a z : Fin n), ¬G.Adj (i, a) (i, z))
          (w : Finset (Fin ℓ × Fin n) → ℝ),
          (∀ S, 0 ≤ w S) →
          (∀ S, w S ≠ 0 → G.IsClique (S : Set (Fin ℓ × Fin n))) →
          (∀ v z, G.Adj v z → pairLoad w v z = 1) →
          ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
          (∀ i j : Fin ℓ, i < j → (∀ a z : Fin n, ¬G.Adj (i, a) (j, z)) ∨
            (G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j) ∧
              δ ≤ G.edgeDensity (MultipartiteCounting.part i) (MultipartiteCounting.part j))) →
          ∀ (L : Finset (Finset (Fin ℓ) × Fin C))
            (hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b), L.card ≤ M →
            (∀ s ∈ L, α₀ ≤ allocationDensity n C (typeMass w s.1)) →
            ∀ (Z : (Coordinate ℓ (Fin n) → AllocationLabel ℓ C) → ℝ), (∀ X, 0 ≤ Z X) →
              (∑ X, CategoricalSampling.weight (allocationProbability G (typeMass w) C) X * Z X) ≤
                1 - min ρ (1 / 2) →
            ∃ X : Coordinate ℓ (Fin n) → AllocationLabel ℓ C,
              0 < CategoricalSampling.weight (allocationProbability G (typeMass w) C) X ∧ Z X < 1 ∧
              ∃ T : ∀ i : L, Finset (Fin (2 + ((layerRank L hL i).val + 1)) → Fin n),
                (∀ i : L, T i ⊆ assignments (thinned
                  (G.comap (MultipartiteCounting.partVertexEmbedding (layerEmbedding L hL i).toEmbedding))
                  (fun v => CategoricalSampling.projection (some i.val) X
                    (profileCoordinateEmbedding (layerEmbedding L hL i).toEmbedding v)))) ∧
                (∀ i : L, (T i : Set (Fin (2 + ((layerRank L hL i).val + 1)) → Fin n)).PairwiseDisjoint edges) ∧
                (∀ i : L, (1 - ρ) * ((allocatedEdges G X (some i.val)).card : ℝ) /
                  (2 + ((layerRank L hL i).val + 1)).choose 2 ≤ (T i).card) ∧
                (∀ i : L, ((allocatedEdges G X (some i.val)).card : ℝ) ≤
                  i.val.1.card.choose 2 * ((1 + ρ) * typeMass w i.val.1 / C)) := by
  classical
  obtain ⟨ε₀, hε₀, hmaster⟩ := exists_coupled_clique_matchings (b - 2) (by omega) δ ρ hδ hρ
  refine ⟨ε₀, hε₀, ?_⟩
  intro M α₀ hα₀
  obtain ⟨n₀, hn₀, hsize⟩ := hmaster M α₀ hα₀
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn ℓ C hC hscale G _ hparts w hw hsupport hbalance ε hε hsmall hclean L hL hLM hfloor Z hZ hZmean
  let : NeZero n := ⟨by omega⟩
  let rank := layerRank L hL
  let φ := layerEmbedding L hL
  let H (i : L) := G.comap (MultipartiteCounting.partVertexEmbedding (φ i).toEmbedding)
  let α (i : L) := allocationDensity n C (typeMass w i.val.1)
  have hα (i : L) : α₀ ≤ α i := hfloor i.val i.property
  have hmass (i : L) : 0 < typeMass w i.val.1 := by
    have hpos : 0 < α i := hα₀.trans_le (hα i)
    have hden : 0 < (C : ℝ) * (n : ℝ) ^ 2 :=
      mul_pos (by exact_mod_cast hC) (sq_pos_of_pos (by exact_mod_cast (show 0 < n by omega)))
    exact (div_pos_iff_of_pos_right hden).mp hpos
  have hαδ (i : L) : α i ≤ δ := by
    have h := (allocationDensity_bounds G hparts w hw hsupport hbalance δ C hC hscale i.val.1
      (by have := (hL i.val i.property).1; omega) (hmass i)).2
    simpa only [α, Fintype.card_fin] using h
  have hregular (i : L) (j k : Fin (2 + ((rank i).val + 1))) (hjk : j < k) :
      (H i).IsUniform ε (MultipartiteCounting.part j) (MultipartiteCounting.part k) ∧
        δ ≤ pairDensity (H i) (j, k) := by
    have hlt := (φ i).strictMono hjk
    have hpos := typeMass_pair_positive G w hsupport i.val.1 (hmass i).ne'
      (φ i j) (φ i k) (layerEmbedding_mem L hL i j) (layerEmbedding_mem L hL i k) hlt.ne
    rcases hclean (φ i j) (φ i k) hlt with hempty | hreg
    · have hz : pairEdgeCount G (φ i j) (φ i k) = 0 := by
        apply Finset.card_eq_zero.mpr
        exact Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => hempty p.1 p.2 (Finset.mem_filter.mp hp).2)
      omega
    · constructor
      · exact MultipartiteCounting.part_regular_embedding G (φ i).toEmbedding j k ε hreg.1
      · change δ ≤ ((G.comap (MultipartiteCounting.partVertexEmbedding (φ i).toEmbedding)).edgeDensity
          (MultipartiteCounting.part j) (MultipartiteCounting.part k) : ℝ)
        rw [MultipartiteCounting.part_density_embedding]
        exact hreg.2
  have hprob (i : L) (v : Coordinate (2 + ((rank i).val + 1)) (Fin n)) :
      allocationProbability G (typeMass w) C (profileCoordinateEmbedding (φ i).toEmbedding v) (some i.val) =
        partProbability (normalizedProbability (H i) (α i)) v := by
    simpa only [H, α, Fintype.card_fin, Prod.eta, partProbability, normalizedProbability, pairDensity] using allocationProbability_profile G (typeMass w) C hC
      i.val.1 i.val.2 (φ i).toEmbedding (layerEmbedding_mem L hL i)
      (fun j k hjk => typeMass_pair_positive G w hsupport _ (hmass i).ne' _ _
        (layerEmbedding_mem L hL i j) (layerEmbedding_mem L hL i k) ((φ i).injective.ne hjk)) v
  obtain ⟨X, hX, hZX, hT⟩ := hsize n hn L (by simpa only [Fintype.card_coe] using hLM) rank H ε hε hsmall
    (fun i j k h => (hregular i j k h).1) (fun i j k h => (hregular i j k h).2)
    (Coordinate ℓ (Fin n)) (AllocationLabel ℓ C) (allocationProbability G (typeMass w) C)
    (allocationProbability_nonneg G (typeMass w) (typeMass_nonneg w hw) C)
    (typeMass_allocationProbability_total G hparts w hsupport hbalance C hC)
    Z hZ hZmean (fun i => some i.val) (fun i => profileCoordinateEmbedding (φ i).toEmbedding) α hα hαδ hprob
  choose T hsub hdisjoint hmatching horder using hT
  have heq (i : L) :
      (graphEdges (thinned (H i) (fun v => CategoricalSampling.projection (some i.val) X
        (profileCoordinateEmbedding (φ i).toEmbedding v)))).card = (allocatedEdges G X (some i.val)).card := by
    have hmap := map_graphEdges_eq_allocated G i.val.1 i.val.2 (φ i)
      (fun j hj => by
        change j ∈ Set.range (φ i)
        rw [show Set.range (φ i) = i.val.1 from i.val.1.range_orderEmbOfFin (by have := hL i.val i.property; dsimp only [rank, layerRank]; omega)]
        exact hj) X
      (allocatedEdges_roles G hparts (typeMass w) (typeMass_nonneg w hw) X hX i.val.1 i.val.2)
    simpa only [Finset.card_map] using congrArg Finset.card hmap
  refine ⟨X, hX, hZX, T, hsub, hdisjoint, ?_, ?_⟩
  · intro i
    have h := hmatching i
    rw [heq i] at h
    exact h
  · intro i
    have h := graphEdges_card_le_of_role_control (H i)
      (fun v => CategoricalSampling.projection (some i.val) X (profileCoordinateEmbedding (φ i).toEmbedding v))
      (α i) ρ (by simpa only [Fintype.card_fin] using horder i)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hCp : (0 : ℝ) < C := by exact_mod_cast hC
    have hk : 2 + ((rank i).val + 1) = i.val.1.card := by have := hL i.val i.property; dsimp only [rank, layerRank]; omega
    rw [heq i, Fintype.card_fin, hk] at h
    convert h using 1
    dsimp only [α, allocationDensity]
    congr 1
    field_simp
end Erdos1017.MultipartiteAllocation
end
end
-- AllocationResidualCost
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
variable {ℓ : ℕ} {A J I : Type*} [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J] [Fintype I]
def residualAllocatedEdges (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (X : TransversalThinning.Coordinate ℓ A → J) (label : I → J) :
    Finset (TransversalThinning.Coordinate ℓ A) :=
  (TransversalClique.graphEdges G).filter (fun v => X v ∉ Set.range label)
omit [DecidableEq A] [Fintype J] in
theorem allocatedEdges_card_decomposition (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (X : TransversalThinning.Coordinate ℓ A → J) (label : I → J)
    (hinj : Function.Injective label) :
    ((residualAllocatedEdges G X label).card : ℝ) +
      ∑ i, ((allocatedEdges G X (label i)).card : ℝ) =
        (TransversalClique.graphEdges G).card := by
  classical
  have hcard (j : J) : ((allocatedEdges G X j).card : ℝ) =
      ∑ v ∈ TransversalClique.graphEdges G, if X v = j then (1 : ℝ) else 0 := by
    simp only [allocatedEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hres : ((residualAllocatedEdges G X label).card : ℝ) =
      ∑ v ∈ TransversalClique.graphEdges G, if X v ∉ Set.range label then (1 : ℝ) else 0 := by
    simp only [residualAllocatedEdges, Finset.card_eq_sum_ones, Finset.sum_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hres]
  simp_rw [hcard]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : X v ∈ Set.range label
  · obtain ⟨i, hi⟩ := hv
    have hsingle : (∑ j : I, if X v = label j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp only [hi, ite_true]
      · intro j _ hji
        exact ite_eq_right (fun h => hji (hinj (h.symm.trans hi.symm)))
      · simp
    have hv' : X v ∈ Set.range label := ⟨i, hi⟩
    simp only [hv', not_true_eq_false, ite_false, hsingle, zero_add]
  · have hzero : (∑ j : I, if X v = label j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (fun h => hv ⟨j, h.symm⟩)
    simp only [hv, not_false_eq_true, ite_true, hzero, add_zero]
theorem matching_cost_le {E m r mass ρ : ℝ} (hE : 0 ≤ E) (hr : 1 ≤ r)
    (hρ : 0 ≤ ρ)
    (hmatching : (1 - ρ) * E / r ≤ m)
    (horder : E ≤ r * ((1 + ρ) * mass)) :
    E - (r - 1) * m ≤ (1 + ρ * r) * (1 + ρ) * mass := by
  have hrpos : 0 < r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmatching (sub_nonneg.mpr hr)
  have hupper := mul_le_mul_of_nonneg_left horder
    (show 0 ≤ (1 + ρ * r) / r from div_nonneg (by positivity) hrpos.le)
  have hid : E - (r - 1) * ((1 - ρ) * E / r) = ((1 + ρ * (r - 1)) / r) * E := by field_simp; ring
  have hcoef : ((1 + ρ * (r - 1)) / r) * E ≤ ((1 + ρ * r) / r) * E := by
    apply mul_le_mul_of_nonneg_right _ hE
    apply div_le_div_of_nonneg_right _ hrpos.le
    nlinarith only [hρ]
  calc
    E - (r - 1) * m ≤ E - (r - 1) * ((1 - ρ) * E / r) := sub_le_sub_left hmul E
    _ = _ := hid
    _ ≤ ((1 + ρ * r) / r) * E := hcoef
    _ ≤ (1 + ρ * r) * (1 + ρ) * mass := by
      convert hupper using 1
      field_simp
end Erdos1017.MultipartiteAllocation
end
end
-- MultipartiteGraphEdges
section
noncomputable section
namespace Erdos1017.TransversalClique
variable {ℓ : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
omit [DecidableEq A] in
theorem graphEdges_card_eq_edgeFinset (G : SimpleGraph (Fin ℓ × A)) [DecidableRel G.Adj]
    (hparts : ∀ i (a b : A), ¬G.Adj (i, a) (i, b)) :
    (graphEdges G).card = G.edgeFinset.card := by
  apply Finset.card_bij (fun v _ => s(v.1, v.2))
  · intro v hv
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hv).2.2
  · intro v hv w hw heq
    rcases Sym2.mk_eq_mk_iff.mp heq with heq | heq
    · exact heq
    · have hvlt := (Finset.mem_filter.mp hv).2.1
      have hwlt := (Finset.mem_filter.mp hw).2.1
      rw [heq] at hvlt
      exact (not_lt_of_ge hwlt.le hvlt).elim
  · intro e he
    induction e using Sym2.ind with
    | h v w =>
      have hadj : G.Adj v w := by simpa using he
      have hroles : v.1 ≠ w.1 := by
        intro h
        apply hparts v.1 v.2 w.2
        convert hadj using 1
        exact Prod.ext h rfl
      rcases lt_or_gt_of_ne hroles with hlt | hlt
      · exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩
      · exact ⟨(w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj.symm⟩, Sym2.eq_swap⟩
end Erdos1017.TransversalClique
end
end
-- ProfilePackingCost
section
noncomputable section
namespace Erdos1017.MultipartiteAllocation
open scoped BigOperators
open TransversalThinning TransversalClique
variable {ℓ C b n N : ℕ}
theorem cliquePartitionNumber_map_le_profile_cost
    (G : SimpleGraph (Fin ℓ × Fin n)) [DecidableRel G.Adj]
    (hparts : ∀ i (a z : Fin n), ¬G.Adj (i, a) (i, z))
    (f : (Fin ℓ × Fin n) ↪ Fin N)
    (mass : Finset (Fin ℓ) → ℝ) (hmass : ∀ K, 0 ≤ mass K)
    (L : Finset (Finset (Fin ℓ) × Fin C))
    (hL : ∀ s ∈ L, 3 ≤ s.1.card ∧ s.1.card ≤ b)
    (X : Coordinate ℓ (Fin n) → AllocationLabel ℓ C)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (T : ∀ i : L, Finset (Fin (2 + ((layerRank L hL i).val + 1)) → Fin n))
    (hsub : ∀ i : L, T i ⊆ assignments (thinned
      (G.comap (MultipartiteCounting.partVertexEmbedding (layerEmbedding L hL i).toEmbedding))
      (fun v => CategoricalSampling.projection (some i.val) X
        (profileCoordinateEmbedding (layerEmbedding L hL i).toEmbedding v))))
    (hdisjoint : ∀ i : L, (T i : Set (Fin (2 + ((layerRank L hL i).val + 1)) → Fin n)).PairwiseDisjoint edges)
    (hmatching : ∀ i : L, (1 - ρ) * ((allocatedEdges G X (some i.val)).card : ℝ) /
      (2 + ((layerRank L hL i).val + 1)).choose 2 ≤ (T i).card)
    (horder : ∀ i : L, ((allocatedEdges G X (some i.val)).card : ℝ) ≤
      i.val.1.card.choose 2 * ((1 + ρ) * mass i.val.1 / C)) :
    (cliquePartitionNumber (G.map f) : ℝ) ≤
      ((residualAllocatedEdges G X (fun i : L => some i.val)).card : ℝ) +
        (1 + ρ * (b.choose 2 : ℝ)) * (1 + ρ) * ∑ i : L, mass i.val.1 / C := by
  classical
  let k (i : L) := 2 + ((layerRank L hL i).val + 1)
  have hk (i : L) : k i = i.val.1.card := by
    have := hL i.val i.property
    dsimp only [k, layerRank]
    omega
  have hinj : Function.Injective (fun i : L => (some i.val : AllocationLabel ℓ C)) := by
    intro i j h
    exact Subtype.ext (Option.some.inj h)
  have hpack := cliquePartitionNumber_le_embedded_matchings G (G.map f) f
    (fun _ _ h => SimpleGraph.map_adj_apply.mpr h) k (fun i => by dsimp only [k]; omega)
    (layerEmbedding L hL) X (fun i : L => some i.val) hinj T hsub hdisjoint
  have hedge : (G.map f).edgeSet.ncard = (TransversalClique.graphEdges G).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_map,
      graphEdges_card_eq_edgeFinset G hparts]
  rw [hedge] at hpack
  have hdecomp := allocatedEdges_card_decomposition G X (fun i : L => some i.val) hinj
  have hcost (i : L) :
      ((allocatedEdges G X (some i.val)).card : ℝ) - ((k i).choose 2 - 1 : ℝ) * (T i).card ≤
        (1 + ρ * (b.choose 2 : ℝ)) * (1 + ρ) * (mass i.val.1 / C) := by
    have hr : (1 : ℝ) ≤ (k i).choose 2 := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ k i by dsimp only [k]; omega)
    have h := matching_cost_le (mass := mass i.val.1 / C) (Nat.cast_nonneg _) hr hρ (hmatching i)
      (by simpa only [hk i, mul_div_assoc] using horder i)
    have hchoose : ((k i).choose 2 : ℝ) ≤ b.choose 2 := by
      exact_mod_cast Nat.choose_le_choose 2 ((hk i).trans_le (hL i.val i.property).2)
    have hcoef : (1 + ρ * ((k i).choose 2 : ℝ)) ≤ 1 + ρ * (b.choose 2 : ℝ) := add_le_add_right (mul_le_mul_of_nonneg_left hchoose hρ) 1
    have hnonneg : 0 ≤ (1 + ρ) * (mass i.val.1 / C) :=
      mul_nonneg (by linarith) (div_nonneg (hmass _) (Nat.cast_nonneg C))
    calc
      _ ≤ (1 + ρ * ((k i).choose 2 : ℝ)) * (1 + ρ) * (mass i.val.1 / C) := h
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hnonneg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset L)) => hcost i)
  simp only [Finset.sum_sub_distrib, mul_comm ((k _).choose 2 - 1 : ℝ), ← Finset.mul_sum] at hsum
  linarith only [hpack, hdecomp, hsum]
end Erdos1017.MultipartiteAllocation
end
end
