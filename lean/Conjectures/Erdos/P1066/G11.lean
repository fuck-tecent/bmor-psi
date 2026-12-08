
import Conjectures.Erdos.P1066.Pollack
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

section

/-!
# Pfender's 11-Vertex 4-Chromatic Penny Graph `G₁₁`

We formalize Flo Pfender's (2012) 11-vertex 4-chromatic penny graph `G₁₁` in exact real
coordinates over `ℚ(√3, √11)` (scaled by `12`), proving with zero `sorri`:
1. All `55` pairs satisfy `dist (g11Pt i) (g11Pt j) ≥ 1`.
2. All `19` edges of `G₁₁` have exact unit Euclidean length `dist = 1`.
3. Every independent set of `G₁₁` has size `≤ 4` (hence `g 11 ≤ 4`).
4. `G₁₁` admits no proper `3`-coloring (`χ(G₁₁) ≥ 4`, via `IsEmpty (Coloring (Fin 3))`).
-/

open SimpleGraph

namespace Erdos1066

/-- Exact integer-scaled coordinates of `G₁₁` (factor `1/12`):
`x = (xa + xd * √33) / 12`, `y = (yb * √3 + yc * √11) / 12`. -/
def g11Coord (i : Fin 11) : ℤ × ℤ × ℤ × ℤ :=
  match i with
  | 0  => (0,   0, 0, 6)  -- v0
  | 1  => (-3, -1, 1, 3)  -- v4 (left fan center)
  | 2  => (0,  -2, 2, 6)  -- u0
  | 3  => (-3, -3, 3, 3)  -- u1
  | 4  => (-6, -2, 2, 0)  -- u2
  | 5  => (-6,  0, 0, 0)  -- v3
  | 6  => (3,   1, 1, 3)  -- v1 (right fan center)
  | 7  => (0,   2, 2, 6)  -- w0
  | 8  => (3,   3, 3, 3)  -- w1
  | 9  => (6,   2, 2, 0)  -- w2
  | 10 => (6,   0, 0, 0)  -- v2

/-- Exact Euclidean embedding `Fin 11 → Plane` of Pfender's `G₁₁`. -/
noncomputable def g11Pt (i : Fin 11) : Plane :=
  let (xa, xd, yb, yc) := g11Coord i
  !₂[((xa : ℝ) + (xd : ℝ) * Real.sqrt 33) / 12,
     ((yb : ℝ) * Real.sqrt 3 + (yc : ℝ) * Real.sqrt 11) / 12]

/-- Exact algebraic form of `144 * dist²(g11Pt i, g11Pt j) = A + B * √33`. -/
def g11DistSqCoeff (i j : Fin 11) : ℤ × ℤ :=
  let (xa₁, xd₁, yb₁, yc₁) := g11Coord i
  let (xa₂, xd₂, yb₂, yc₂) := g11Coord j
  let da := xa₁ - xa₂
  let dd := xd₁ - xd₂
  let db := yb₁ - yb₂
  let dc := yc₁ - yc₂
  (da * da + 33 * dd * dd + 3 * db * db + 11 * dc * dc,
   2 * da * dd + 2 * db * dc)

private lemma sqrt3_mul_sqrt11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma g11_dist_sq_eq (i j : Fin 11) :
    144 * dist (g11Pt i) (g11Pt j) ^ 2 =
      ((g11DistSqCoeff i j).1 : ℝ) + ((g11DistSqCoeff i j).2 : ℝ) * Real.sqrt 33 := by
  rw [plane_dist_sq]
  dsimp only [g11Pt, g11DistSqCoeff]
  set c₁ := g11Coord i
  set c₂ := g11Coord j
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h311 := sqrt3_mul_sqrt11
  change 144 *
    ((((c₁.1 : ℝ) + (c₁.2.1 : ℝ) * Real.sqrt 33) / 12 -
      ((c₂.1 : ℝ) + (c₂.2.1 : ℝ) * Real.sqrt 33) / 12) ^ 2 +
     (((c₁.2.2.1 : ℝ) * Real.sqrt 3 + (c₁.2.2.2 : ℝ) * Real.sqrt 11) / 12 -
      ((c₂.2.2.1 : ℝ) * Real.sqrt 3 + (c₂.2.2.2 : ℝ) * Real.sqrt 11) / 12) ^ 2) = _
  push_cast
  linear_combination
    ((c₁.2.1 : ℝ) - c₂.2.1) ^ 2 * h33 +
    ((c₁.2.2.1 : ℝ) - c₂.2.2.1) ^ 2 * h3 +
    ((c₁.2.2.2 : ℝ) - c₂.2.2.2) ^ 2 * h11 +
    2 * ((c₁.2.2.1 : ℝ) - c₂.2.2.1) * ((c₁.2.2.2 : ℝ) - c₂.2.2.2) * h311

private lemma sqrt33_bounds : (5744 : ℝ) / 1000 < Real.sqrt 33 ∧ Real.sqrt 33 < (5745 : ℝ) / 1000 := by
  have hpos : 0 ≤ Real.sqrt 33 := Real.sqrt_nonneg 33
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- Decidable certificate that `144 * dist²(i, j) ≥ 144` via `5744/1000 < √33 < 5745/1000`. -/
def g11PairGeOneCert (i j : Fin 11) : Bool :=
  let (A, B) := g11DistSqCoeff i j
  let lb := 1000 * (A - 144) + (if 0 ≤ B then 5744 * B else 5745 * B)
  decide (0 ≤ lb)

private lemma g11_all_pairs_ge_one_cert :
    ∀ i j : Fin 11, i ≠ j → g11PairGeOneCert i j = true := by
  decide

/-- Every distinct pair of vertices in `G₁₁` has Euclidean distance at least `1`. -/
theorem g11_dist_ge_one {i j : Fin 11} (hij : i ≠ j) :
    1 ≤ dist (g11Pt i) (g11Pt j) := by
  have hcert := g11_all_pairs_ge_one_cert i j hij
  simp only [g11PairGeOneCert, decide_eq_true_eq] at hcert
  have heq := g11_dist_sq_eq i j
  obtain ⟨hlo, hhi⟩ := sqrt33_bounds
  set A := (g11DistSqCoeff i j).1
  set B := (g11DistSqCoeff i j).2
  have h144 : (144 : ℝ) ≤ (A : ℝ) + (B : ℝ) * Real.sqrt 33 := by
    by_cases hB : 0 ≤ B
    · rw [ite_eq_left hB] at hcert
      have hcr : (0 : ℝ) ≤ 1000 * ((A : ℝ) - 144) + 5744 * (B : ℝ) := by exact_mod_cast hcert
      have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith
    · rw [ite_eq_right hB] at hcert
      have hcr : (0 : ℝ) ≤ 1000 * ((A : ℝ) - 144) + 5745 * (B : ℝ) := by exact_mod_cast hcert
      have hBr : (B : ℝ) < 0 := by exact_mod_cast (not_le.mp hB)
      nlinarith
  have hsq : 1 ≤ dist (g11Pt i) (g11Pt j) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := g11Pt i) (y := g11Pt j)]

lemma g11Pt_injective : Function.Injective g11Pt := by
  intro i j hij
  by_contra hne
  have h := g11_dist_ge_one hne
  rw [hij, dist_self] at h
  linarith

/-- Helper: exact unit-distance verification via `g11DistSqCoeff i j = (144, 0)`. -/
lemma g11_dist_eq_one_of_coeff {i j : Fin 11} (h : g11DistSqCoeff i j = (144, 0)) :
    dist (g11Pt i) (g11Pt j) = 1 := by
  have heq := g11_dist_sq_eq i j
  rw [h] at heq
  norm_num at heq
  rcases heq with h1 | h1
  · exact h1
  · linarith [dist_nonneg (x := g11Pt i) (y := g11Pt j)]

/-- The 11-point Finset of `G₁₁` in `Plane`. -/
noncomputable def G11Finset : Finset Plane :=
  Finset.univ.image g11Pt

lemma G11Finset_card : G11Finset.card = 11 := by
  rw [G11Finset, Finset.card_image_of_injective _ g11Pt_injective, Finset.card_fin]

lemma G11Finset_pairwise : (G11Finset : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, G11Finset, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact g11_dist_ge_one (fun h => hxy (congrArg g11Pt h))

/-- Every edge in the 19-edge list of `G₁₁` has exact unit distance. -/
private lemma g11_edge_check (i j : Fin 11)
    (h : g11DistSqCoeff i j = (144, 0) := by decide) :
    dist (g11Pt i) (g11Pt j) = 1 :=
  g11_dist_eq_one_of_coeff h

/-- **Pfender's Theorem (4-Chromaticity):** `G₁₁` admits no proper `3`-coloring (`χ(G₁₁) ≥ 4`). -/
theorem g11_not_three_colorable :
    IsEmpty ((UnitDistancePlaneGraph (G11Finset : Set Plane)).Coloring (Fin 3)) := by
  refine ⟨fun col => ?_⟩
  let f : Fin 11 → Fin 3 := fun i => col ⟨g11Pt i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hadj : ∀ (i j : Fin 11), g11DistSqCoeff i j = (144, 0) → f i ≠ f j := by
    intro i j hij
    exact col.valid (g11_dist_eq_one_of_coeff hij)
  -- Left 4-triangle fan around vertex 1: edges (1,0),(1,2),(1,3),(1,4),(1,5) and rim 0-2-3-4-5
  have h10 : f 1 ≠ f 0 := hadj 1 0 (by decide)
  have h12 : f 1 ≠ f 2 := hadj 1 2 (by decide)
  have h13 : f 1 ≠ f 3 := hadj 1 3 (by decide)
  have h14 : f 1 ≠ f 4 := hadj 1 4 (by decide)
  have h15 : f 1 ≠ f 5 := hadj 1 5 (by decide)
  have h02 : f 0 ≠ f 2 := hadj 0 2 (by decide)
  have h23 : f 2 ≠ f 3 := hadj 2 3 (by decide)
  have h34 : f 3 ≠ f 4 := hadj 3 4 (by decide)
  have h45 : f 4 ≠ f 5 := hadj 4 5 (by decide)
  -- Right 4-triangle fan around vertex 6: edges (6,0),(6,7),(6,8),(6,9),(6,10) and rim 0-7-8-9-10
  have h60 : f 6 ≠ f 0 := hadj 6 0 (by decide)
  have h67 : f 6 ≠ f 7 := hadj 6 7 (by decide)
  have h68 : f 6 ≠ f 8 := hadj 6 8 (by decide)
  have h69 : f 6 ≠ f 9 := hadj 6 9 (by decide)
  have h6a : f 6 ≠ f 10 := hadj 6 10 (by decide)
  have h07 : f 0 ≠ f 7 := hadj 0 7 (by decide)
  have h78 : f 7 ≠ f 8 := hadj 7 8 (by decide)
  have h89 : f 8 ≠ f 9 := hadj 8 9 (by decide)
  have h9a : f 9 ≠ f 10 := hadj 9 10 (by decide)
  -- Closing bottom edge (5, 10)
  have h5a : f 5 ≠ f 10 := hadj 5 10 (by decide)
  -- In Fin 3, any 2 distinct vertices both ≠ a force the 3rd distinct vertex ≠ a to equal the 1st
  have tri : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ d : Fin 3, a ≠ d → c ≠ d → d = b := by
    decide
  have h30 : f 3 = f 0 := tri (f 1) (f 0) (f 2) h10 h12 h02 (f 3) h13 h23
  have h42 : f 4 = f 2 := tri (f 1) (f 2) (f 3) h12 h13 h23 (f 4) h14 h34
  have h53 : f 5 = f 3 := tri (f 1) (f 3) (f 4) h13 h14 h34 (f 5) h15 h45
  have h80 : f 8 = f 0 := tri (f 6) (f 0) (f 7) h60 h67 h07 (f 8) h68 h78
  have h97 : f 9 = f 7 := tri (f 6) (f 7) (f 8) h67 h68 h78 (f 9) h69 h89
  have ha8 : f 10 = f 8 := tri (f 6) (f 8) (f 9) h68 h69 h89 (f 10) h6a h9a
  exact h5a (by rw [h53, h30, ha8, h80])

/-- Every independent set of `G₁₁` has size at most `4`. -/
theorem g11_indepNum_le_four :
    (UnitDistancePlaneGraph (G11Finset : Set Plane)).indepNum ≤ 4 := by
  classical
  refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
  rintro k ⟨s, hs⟩
  rw [← hs.2]
  let idx : Finset (Fin 11) := Finset.univ.filter (fun i =>
    (⟨g11Pt i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : (G11Finset : Set Plane)) ∈ s)
  have hcard : s.card = idx.card := by
    refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp x.2)) ?_ ?_ ?_
    · intro x hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      convert hx
      exact Subtype.ext hspec.2
    · intro x₁ _ x₂ _ heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp x₁.2)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp x₂.2)).2
      exact Subtype.ext (by rw [← h1, heq, h2])
    · intro i hi
      have hmem := (Finset.mem_filter.mp hi).2
      have hiG : g11Pt i ∈ G11Finset := Finset.mem_image_of_mem g11Pt (Finset.mem_univ i)
      refine ⟨⟨g11Pt i, hiG⟩, hmem, ?_⟩
      exact g11Pt_injective (Classical.choose_spec (Finset.mem_image.mp hiG)).2
  rw [hcard]
  have hind : ∀ i ∈ idx, ∀ j ∈ idx, g11DistSqCoeff i j ≠ (144, 0) := by
    intro i hi j hj hcoeff
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hne : (⟨g11Pt i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : (G11Finset : Set Plane)) ≠
        ⟨g11Pt j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ := by
      intro heq
      have hdist := g11_dist_eq_one_of_coeff hcoeff
      have hpt : g11Pt i = g11Pt j := congrArg Subtype.val heq
      rw [hpt, dist_self] at hdist; linarith
    exact hs.1 hi' hj' hne (g11_dist_eq_one_of_coeff hcoeff)
  have not_both : ∀ i j : Fin 11, g11DistSqCoeff i j = (144, 0) → ¬ (i ∈ idx ∧ j ∈ idx) := by
    intro i j hc ⟨hi, hj⟩
    exact hind i hi j hj hc
  have edge_card : ∀ a b : Fin 11, g11DistSqCoeff a b = (144, 0) →
      (idx ∩ ({a, b} : Finset (Fin 11))).card ≤ 1 := by
    intro a b hc
    by_cases ha : a ∈ idx
    · have hb : b ∉ idx := fun hb => not_both a b hc ⟨ha, hb⟩
      have hsub : idx ∩ {a, b} ⊆ {a} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa]; exact Finset.mem_singleton_self a
        · rw [Finset.mem_singleton.mp hx2] at hx
          exact (hb (Finset.mem_inter.mp hx).1).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : idx ∩ {a, b} ⊆ {b} := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa] at hx; exact (ha (Finset.mem_inter.mp hx).1).elim
        · exact hx2
      exact (Finset.card_le_card hsub).trans (by simp)
  have tri_card : ∀ a b c : Fin 11,
      g11DistSqCoeff a b = (144, 0) → g11DistSqCoeff a c = (144, 0) → g11DistSqCoeff b c = (144, 0) →
      (idx ∩ ({a, b, c} : Finset (Fin 11))).card ≤ 1 := by
    intro a b c hab hac hbc
    by_cases ha : a ∈ idx
    · have hb : b ∉ idx := fun hb => not_both a b hab ⟨ha, hb⟩
      have hc : c ∉ idx := fun hc => not_both a c hac ⟨ha, hc⟩
      have hsub : idx ∩ {a, b, c} ⊆ {a} := by
        intro x hx
        have hxi := (Finset.mem_inter.mp hx).1
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa]; exact Finset.mem_singleton_self a
        · rcases Finset.mem_insert.mp hx2 with hxb | hx3
          · rw [hxb] at hxi; exact (hb hxi).elim
          · rw [Finset.mem_singleton.mp hx3] at hxi; exact (hc hxi).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : idx ∩ {a, b, c} ⊆ idx ∩ {b, c} := by
        intro x hx
        have hxi := (Finset.mem_inter.mp hx).1
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa] at hxi; exact (ha hxi).elim
        · exact Finset.mem_inter.mpr ⟨hxi, hx2⟩
      exact (Finset.card_le_card hsub).trans (edge_card b c hbc)
  by_cases h0 : (0 : Fin 11) ∈ idx
  · -- When 0 ∈ idx, its neighbors {1, 2, 6, 7} are excluded; remaining 6 vertices are covered by 3 edges:
    -- {3, 4}, {5, 10}, {8, 9}
    have h1 : (1 : Fin 11) ∉ idx := fun h => not_both 0 1 (by decide) ⟨h0, h⟩
    have h2 : (2 : Fin 11) ∉ idx := fun h => not_both 0 2 (by decide) ⟨h0, h⟩
    have h6 : (6 : Fin 11) ∉ idx := fun h => not_both 0 6 (by decide) ⟨h0, h⟩
    have h7 : (7 : Fin 11) ∉ idx := fun h => not_both 0 7 (by decide) ⟨h0, h⟩
    have hcov : idx ⊆ ({0} : Finset (Fin 11)) ∪ (idx ∩ {3, 4}) ∪ (idx ∩ {5, 10}) ∪ (idx ∩ {8, 9}) := by
      intro i hi
      fin_cases i <;> simp_all
    have hc1 := edge_card 3 4 (by decide)
    have hc2 := edge_card 5 10 (by decide)
    have hc3 := edge_card 8 9 (by decide)
    calc idx.card
        ≤ (({0} : Finset (Fin 11)) ∪ (idx ∩ {3, 4}) ∪ (idx ∩ {5, 10}) ∪ (idx ∩ {8, 9})).card :=
          Finset.card_le_card hcov
      _ ≤ 1 + (idx ∩ {3, 4}).card + (idx ∩ {5, 10}).card + (idx ∩ {8, 9}).card := by
          have := Finset.card_union_le ({0} ∪ (idx ∩ {3, 4}) ∪ (idx ∩ {5, 10})) (idx ∩ {8, 9})
          have := Finset.card_union_le ({0} ∪ (idx ∩ {3, 4})) (idx ∩ {5, 10})
          have := Finset.card_union_le ({0} : Finset (Fin 11)) (idx ∩ {3, 4})
          simp only [Finset.card_singleton] at *
          omega
      _ ≤ 4 := by omega
  · -- When 0 ∉ idx, remaining 10 vertices are covered by 2 triangles + 2 edges:
    -- {1, 2, 3}, {4, 5}, {6, 7, 8}, {9, 10}
    have hcov : idx ⊆ (idx ∩ {1, 2, 3}) ∪ (idx ∩ {4, 5}) ∪ (idx ∩ {6, 7, 8}) ∪ (idx ∩ {9, 10}) := by
      intro i hi
      fin_cases i <;> simp_all
    have hc1 := tri_card 1 2 3 (by decide) (by decide) (by decide)
    have hc2 := edge_card 4 5 (by decide)
    have hc3 := tri_card 6 7 8 (by decide) (by decide) (by decide)
    have hc4 := edge_card 9 10 (by decide)
    calc idx.card
        ≤ ((idx ∩ {1, 2, 3}) ∪ (idx ∩ {4, 5}) ∪ (idx ∩ {6, 7, 8}) ∪ (idx ∩ {9, 10})).card :=
          Finset.card_le_card hcov
      _ ≤ (idx ∩ {1, 2, 3}).card + (idx ∩ {4, 5}).card + (idx ∩ {6, 7, 8}).card + (idx ∩ {9, 10}).card := by
          have := Finset.card_union_le ((idx ∩ {1, 2, 3}) ∪ (idx ∩ {4, 5}) ∪ (idx ∩ {6, 7, 8})) (idx ∩ {9, 10})
          have := Finset.card_union_le ((idx ∩ {1, 2, 3}) ∪ (idx ∩ {4, 5})) (idx ∩ {6, 7, 8})
          have := Finset.card_union_le (idx ∩ {1, 2, 3}) (idx ∩ {4, 5})
          omega
      _ ≤ 4 := by omega

/-- Consequently, `g 11 ≤ 4` (and combined with `pollack_lower 11`, `g 11 ∈ {3, 4}`). -/
theorem g_eleven_le_four : g 11 ≤ 4 := by
  have h := g_le G11Finset G11Finset_pairwise
  rw [G11Finset_card] at h
  exact le_trans h g11_indepNum_le_four

end Erdos1066
