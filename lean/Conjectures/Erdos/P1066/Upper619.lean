
import Conjectures.Erdos.P1066.Pollack
import Mathlib.Order.Filter.AtTopBot.Basic

section

/-!
# The `6 / 19` Upper Bound via Disjoint Copies of `G₁₉`

We formalize the 19-vertex penny graph `G₁₉` (Chung–Graham / Pach) in exact real
coordinates over `ℚ(√2, √3)` (scaled by `6`), proving completely `sorri`-free:
1. All `171` pairs satisfy `dist (g19Pt i) (g19Pt j) ≥ 1` (via the single irrational `√6`).
2. `α(G₁₉) ≤ 6` (via explicit 6-triangle cover of `G₁₉ \ {q}` and 5-triangle cover of `G₁₉ \ N[q]`).
3. Disjoint horizontal translates give `∀ k, g (19 * k) ≤ 6 * k`,
   `∀ n, g n ≤ 6 * (n / 19) + n % 19`, and `∀ ε > 0, ∀ᶠ n in Filter.atTop, (g n : ℝ) ≤ (6 / 19 + ε) * n`.
-/

open SimpleGraph Filter

namespace Erdos1066

/-- Exact integer-scaled coordinates of `G₁₉` (factor `1/6`):
`x = (xa + xd * √6) / 6`, `y = (yb * √2 + yc * √3) / 6`. -/
def g19Coord (i : Fin 19) : ℤ × ℤ × ℤ × ℤ :=
  match i.1 with
  | 0  => (-6,  0, 0, -6)  -- A1
  | 1  => (0,   0, 0, -6)  -- A2
  | 2  => (6,   0, 0, -6)  -- A3
  | 3  => (-9,  0, 0, -3)  -- B1
  | 4  => (-3,  0, 0, -3)  -- B2
  | 5  => (3,   0, 0, -3)  -- B3
  | 6  => (9,   0, 0, -3)  -- B4
  | 7  => (-12, 0, 0,  0)  -- C1
  | 8  => (-6,  0, 0,  0)  -- C2
  | 9  => (6,   0, 0,  0)  -- C3
  | 10 => (12,  0, 0,  0)  -- C4
  | 11 => (-9,  0, 0,  3)  -- D1
  | 12 => (9,   0, 0,  3)  -- D2
  | 13 => (-3,  0, 6,  3)  -- p
  | 14 => (3,   0, 6,  3)  -- q
  | 15 => (-6, -1, 3,  4)  -- L_out
  | 16 => (-6,  1, 3,  2)  -- L_in
  | 17 => (6,   1, 3,  4)  -- R_out
  | _  => (6,  -1, 3,  2)  -- R_in (18)

/-- Exact Euclidean embedding `Fin 19 → Plane` of `G₁₉`. -/
noncomputable def g19Pt (i : Fin 19) : Plane :=
  let (xa, xd, yb, yc) := g19Coord i
  !₂[((xa : ℝ) + (xd : ℝ) * Real.sqrt 6) / 6,
     ((yb : ℝ) * Real.sqrt 2 + (yc : ℝ) * Real.sqrt 3) / 6]

/-- Exact algebraic form of `36 * dist²(g19Pt i, g19Pt j) = A + B * √6`. -/
def g19DistSqCoeff (i j : Fin 19) : ℤ × ℤ :=
  let (xa₁, xd₁, yb₁, yc₁) := g19Coord i
  let (xa₂, xd₂, yb₂, yc₂) := g19Coord j
  let da := xa₁ - xa₂
  let dd := xd₁ - xd₂
  let db := yb₁ - yb₂
  let dc := yc₁ - yc₂
  (da * da + 6 * dd * dd + 2 * db * db + 3 * dc * dc,
   2 * da * dd + 2 * db * dc)

private lemma sqrt2_mul_sqrt3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma g19_dist_sq_eq (i j : Fin 19) :
    36 * dist (g19Pt i) (g19Pt j) ^ 2 =
      ((g19DistSqCoeff i j).1 : ℝ) + ((g19DistSqCoeff i j).2 : ℝ) * Real.sqrt 6 := by
  rw [plane_dist_sq]
  dsimp only [g19Pt, g19DistSqCoeff]
  set c₁ := g19Coord i
  set c₂ := g19Coord j
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 := sqrt2_mul_sqrt3
  change 36 *
    ((((c₁.1 : ℝ) + (c₁.2.1 : ℝ) * Real.sqrt 6) / 6 -
      ((c₂.1 : ℝ) + (c₂.2.1 : ℝ) * Real.sqrt 6) / 6) ^ 2 +
     (((c₁.2.2.1 : ℝ) * Real.sqrt 2 + (c₁.2.2.2 : ℝ) * Real.sqrt 3) / 6 -
      ((c₂.2.2.1 : ℝ) * Real.sqrt 2 + (c₂.2.2.2 : ℝ) * Real.sqrt 3) / 6) ^ 2) = _
  push_cast
  linear_combination
    ((c₁.2.1 : ℝ) - c₂.2.1) ^ 2 * h6 +
    ((c₁.2.2.1 : ℝ) - c₂.2.2.1) ^ 2 * h2 +
    ((c₁.2.2.2 : ℝ) - c₂.2.2.2) ^ 2 * h3 +
    2 * ((c₁.2.2.1 : ℝ) - c₂.2.2.1) * ((c₁.2.2.2 : ℝ) - c₂.2.2.2) * h23

private lemma sqrt6_bounds : (2449 : ℝ) / 1000 < Real.sqrt 6 ∧ Real.sqrt 6 < (2450 : ℝ) / 1000 := by
  have hpos : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

def g19PairGeOneCert (i j : Fin 19) : Bool :=
  let (A, B) := g19DistSqCoeff i j
  let lb := 1000 * (A - 36) + (if 0 ≤ B then 2449 * B else 2450 * B)
  decide (0 ≤ lb)

private lemma g19_all_pairs_ge_one_cert :
    ∀ i j : Fin 19, i ≠ j → g19PairGeOneCert i j = true := by
  decide

theorem g19_dist_ge_one {i j : Fin 19} (hij : i ≠ j) :
    1 ≤ dist (g19Pt i) (g19Pt j) := by
  have hcert := g19_all_pairs_ge_one_cert i j hij
  simp only [g19PairGeOneCert, decide_eq_true_eq] at hcert
  have heq := g19_dist_sq_eq i j
  obtain ⟨hlo, hhi⟩ := sqrt6_bounds
  set A := (g19DistSqCoeff i j).1
  set B := (g19DistSqCoeff i j).2
  have h36 : (36 : ℝ) ≤ (A : ℝ) + (B : ℝ) * Real.sqrt 6 := by
    by_cases hB : 0 ≤ B
    · rw [ite_eq_left hB] at hcert
      have hcr : (0 : ℝ) ≤ 1000 * ((A : ℝ) - 36) + 2449 * (B : ℝ) := by exact_mod_cast hcert
      have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith
    · rw [ite_eq_right hB] at hcert
      have hcr : (0 : ℝ) ≤ 1000 * ((A : ℝ) - 36) + 2450 * (B : ℝ) := by exact_mod_cast hcert
      have hBr : (B : ℝ) < 0 := by exact_mod_cast (not_le.mp hB)
      nlinarith
  have hsq : 1 ≤ dist (g19Pt i) (g19Pt j) ^ 2 := by linarith
  nlinarith [dist_nonneg (x := g19Pt i) (y := g19Pt j)]

lemma g19_dist_eq_one_of_coeff {i j : Fin 19} (h : g19DistSqCoeff i j = (36, 0)) :
    dist (g19Pt i) (g19Pt j) = 1 := by
  have heq := g19_dist_sq_eq i j
  rw [h] at heq
  norm_num at heq
  rcases heq with h1 | h1
  · exact h1
  · linarith [dist_nonneg (x := g19Pt i) (y := g19Pt j)]

/-- Every vertex of `G₁₉` has `|x| ≤ 3`. -/
lemma g19Pt_x_bound (i : Fin 19) : |g19Pt i 0| ≤ 3 := by
  have hxa : |(g19Coord i).1| ≤ 12 := by revert i; decide
  have hxd : |(g19Coord i).2.1| ≤ 1 := by revert i; decide
  obtain ⟨hlo, hhi⟩ := sqrt6_bounds
  have hxa_r : |((g19Coord i).1 : ℝ)| ≤ 12 := by exact_mod_cast hxa
  have hxd_r : |((g19Coord i).2.1 : ℝ)| ≤ 1 := by exact_mod_cast hxd
  have h0 : g19Pt i 0 = ((g19Coord i).1 : ℝ) / 6 + ((g19Coord i).2.1 : ℝ) * Real.sqrt 6 / 6 := by
    change (((g19Coord i).1 : ℝ) + ((g19Coord i).2.1 : ℝ) * Real.sqrt 6) / 6 = _
    ring
  rw [h0, abs_le]
  rw [abs_le] at hxa_r hxd_r
  constructor <;> nlinarith

/-- Any independent subset of indices of `G₁₉` has cardinality at most `6`. -/
lemma g19_idx_indep_le_six (idx : Finset (Fin 19))
    (hind : ∀ i ∈ idx, ∀ j ∈ idx, g19DistSqCoeff i j ≠ (36, 0)) :
    idx.card ≤ 6 := by
  classical
  have not_both : ∀ i j : Fin 19, g19DistSqCoeff i j = (36, 0) → ¬ (i ∈ idx ∧ j ∈ idx) :=
    fun i j hc ⟨hi, hj⟩ => hind i hi j hj hc
  have tri_card : ∀ a b c : Fin 19,
      g19DistSqCoeff a b = (36, 0) → g19DistSqCoeff a c = (36, 0) → g19DistSqCoeff b c = (36, 0) →
      (idx ∩ ({a, b, c} : Finset (Fin 19))).card ≤ 1 := by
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
    · by_cases hb : b ∈ idx
      · have hc : c ∉ idx := fun hc => not_both b c hbc ⟨hb, hc⟩
        have hsub : idx ∩ {a, b, c} ⊆ {b} := by
          intro x hx
          have hxi := (Finset.mem_inter.mp hx).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
          · rw [hxa] at hxi; exact (ha hxi).elim
          · rcases Finset.mem_insert.mp hx2 with hxb | hx3
            · rw [hxb]; exact Finset.mem_singleton_self b
            · rw [Finset.mem_singleton.mp hx3] at hxi; exact (hc hxi).elim
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : idx ∩ {a, b, c} ⊆ {c} := by
          intro x hx
          have hxi := (Finset.mem_inter.mp hx).1
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
          · rw [hxa] at hxi; exact (ha hxi).elim
          · rcases Finset.mem_insert.mp hx2 with hxb | hx3
            · rw [hxb] at hxi; exact (hb hxi).elim
            · exact hx3
        exact (Finset.card_le_card hsub).trans (by simp)
  by_cases h14 : (14 : Fin 19) ∈ idx
  · -- q = 14 ∈ idx excludes N(14) = {13, 17, 18}; remaining 15 vertices are 5 disjoint triangles:
    -- {0,1,4}, {2,5,6}, {3,7,8}, {9,10,12}, {11,15,16}
    have h13 : (13 : Fin 19) ∉ idx := fun h => not_both 14 13 (by decide) ⟨h14, h⟩
    have h17 : (17 : Fin 19) ∉ idx := fun h => not_both 14 17 (by decide) ⟨h14, h⟩
    have h18 : (18 : Fin 19) ∉ idx := fun h => not_both 14 18 (by decide) ⟨h14, h⟩
    set S1 := idx ∩ ({0, 1, 4} : Finset (Fin 19))
    set S2 := idx ∩ ({2, 5, 6} : Finset (Fin 19))
    set S3 := idx ∩ ({3, 7, 8} : Finset (Fin 19))
    set S4 := idx ∩ ({9, 10, 12} : Finset (Fin 19))
    set S5 := idx ∩ ({11, 15, 16} : Finset (Fin 19))
    have hcov : idx ⊆ ({14} : Finset (Fin 19)) ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
      have hall : ∀ i : Fin 19, i = 14 ∨ i = 13 ∨ i = 17 ∨ i = 18 ∨
          i ∈ ({0, 1, 4} : Finset (Fin 19)) ∨ i ∈ ({2, 5, 6} : Finset (Fin 19)) ∨
          i ∈ ({3, 7, 8} : Finset (Fin 19)) ∨ i ∈ ({9, 10, 12} : Finset (Fin 19)) ∨
          i ∈ ({11, 15, 16} : Finset (Fin 19)) := by decide
      intro i hi
      rcases hall i with rfl | rfl | rfl | rfl | h | h | h | h | h
      · simp
      · exact (h13 hi).elim
      · exact (h17 hi).elim
      · exact (h18 hi).elim
      · simp [S1, hi, h]
      · simp [S2, hi, h]
      · simp [S3, hi, h]
      · simp [S4, hi, h]
      · simp [S5, hi, h]
    have c1 : S1.card ≤ 1 := tri_card 0 1 4 (by decide) (by decide) (by decide)
    have c2 : S2.card ≤ 1 := tri_card 2 5 6 (by decide) (by decide) (by decide)
    have c3 : S3.card ≤ 1 := tri_card 3 7 8 (by decide) (by decide) (by decide)
    have c4 : S4.card ≤ 1 := tri_card 9 10 12 (by decide) (by decide) (by decide)
    have c5 : S5.card ≤ 1 := tri_card 11 15 16 (by decide) (by decide) (by decide)
    have u5 := Finset.card_union_le (({14} : Finset (Fin 19)) ∪ S1 ∪ S2 ∪ S3 ∪ S4) S5
    have u4 := Finset.card_union_le (({14} : Finset (Fin 19)) ∪ S1 ∪ S2 ∪ S3) S4
    have u3 := Finset.card_union_le (({14} : Finset (Fin 19)) ∪ S1 ∪ S2) S3
    have u2 := Finset.card_union_le (({14} : Finset (Fin 19)) ∪ S1) S2
    have u1 := Finset.card_union_le ({14} : Finset (Fin 19)) S1
    have hc := Finset.card_le_card hcov
    simp only [Finset.card_singleton] at u1
    omega
  · -- q = 14 ∉ idx; remaining 18 vertices are 6 disjoint triangles:
    -- {13,15,16}, {7,8,11}, {0,3,4}, {1,2,5}, {6,9,10}, {12,17,18}
    set T1 := idx ∩ ({13, 15, 16} : Finset (Fin 19))
    set T2 := idx ∩ ({7, 8, 11} : Finset (Fin 19))
    set T3 := idx ∩ ({0, 3, 4} : Finset (Fin 19))
    set T4 := idx ∩ ({1, 2, 5} : Finset (Fin 19))
    set T5 := idx ∩ ({6, 9, 10} : Finset (Fin 19))
    set T6 := idx ∩ ({12, 17, 18} : Finset (Fin 19))
    have hcov : idx ⊆ T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 ∪ T6 := by
      have hall : ∀ i : Fin 19, i = 14 ∨
          i ∈ ({13, 15, 16} : Finset (Fin 19)) ∨ i ∈ ({7, 8, 11} : Finset (Fin 19)) ∨
          i ∈ ({0, 3, 4} : Finset (Fin 19)) ∨ i ∈ ({1, 2, 5} : Finset (Fin 19)) ∨
          i ∈ ({6, 9, 10} : Finset (Fin 19)) ∨ i ∈ ({12, 17, 18} : Finset (Fin 19)) := by decide
      intro i hi
      rcases hall i with rfl | h | h | h | h | h | h
      · exact (h14 hi).elim
      · simp [T1, hi, h]
      · simp [T2, hi, h]
      · simp [T3, hi, h]
      · simp [T4, hi, h]
      · simp [T5, hi, h]
      · simp [T6, hi, h]
    have c1 : T1.card ≤ 1 := tri_card 13 15 16 (by decide) (by decide) (by decide)
    have c2 : T2.card ≤ 1 := tri_card 7 8 11 (by decide) (by decide) (by decide)
    have c3 : T3.card ≤ 1 := tri_card 0 3 4 (by decide) (by decide) (by decide)
    have c4 : T4.card ≤ 1 := tri_card 1 2 5 (by decide) (by decide) (by decide)
    have c5 : T5.card ≤ 1 := tri_card 6 9 10 (by decide) (by decide) (by decide)
    have c6 : T6.card ≤ 1 := tri_card 12 17 18 (by decide) (by decide) (by decide)
    have u5 := Finset.card_union_le (T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5) T6
    have u4 := Finset.card_union_le (T1 ∪ T2 ∪ T3 ∪ T4) T5
    have u3 := Finset.card_union_le (T1 ∪ T2 ∪ T3) T4
    have u2 := Finset.card_union_le (T1 ∪ T2) T3
    have u1 := Finset.card_union_le T1 T2
    have hc := Finset.card_le_card hcov
    omega

/-- Shift a point horizontally by `(s, 0)`. -/
noncomputable def hshift (s : ℝ) (p : Plane) : Plane :=
  !₂[p 0 + s, p 1]

private lemma dist_hshift_same (s : ℝ) (p q : Plane) :
    dist (hshift s p) (hshift s q) = dist p q := by
  have hsq : dist (hshift s p) (hshift s q) ^ 2 = dist p q ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (p 0 + s - (q 0 + s)) ^ 2 + (p 1 - q 1) ^ 2 = _
    ring
  nlinarith [dist_nonneg (x := hshift s p) (y := hshift s q), dist_nonneg (x := p) (y := q)]

private lemma dist_ge_of_x_sep {p q : Plane} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  have hsq : 1 ≤ dist p q ^ 2 := by
    rw [plane_dist_sq]
    have : 1 ≤ (p 0 - q 0) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 1 - q 1)]
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- **Exact `6 / 19` Upper Bound for Every `n : ℕ`:**
`g n ≤ 6 * (n / 19) + n % 19` (via `n / 19` disjoint copies of `G₁₉` plus `n % 19` isolated points). -/
theorem upper_6_19 (n : ℕ) : g n ≤ 6 * (n / 19) + n % 19 := by
  classical
  set q := n / 19
  set r := n % 19
  have hqr : 19 * q + r = n := by omega
  -- Construct `q` copies of `G₁₉` centered at `x = 10 * b` plus `r` isolated points at `x = 10 * q + 10 + 2 * t`
  let pt : (Fin q × Fin 19) ⊕ Fin r → Plane := fun
    | Sum.inl (b, i) => hshift (10 * (b : ℝ)) (g19Pt i)
    | Sum.inr t      => !₂[10 * (q : ℝ) + 10 + 2 * (t : ℝ), 0]
  have hdist : ∀ a b, a ≠ b → 1 ≤ dist (pt a) (pt b) := by
    rintro (⟨b₁, i₁⟩ | t₁) (⟨b₂, i₂⟩ | t₂) hne
    · by_cases hb : b₁ = b₂
      · subst hb
        have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
        simp only [pt, dist_hshift_same]
        exact g19_dist_ge_one hi
      · apply dist_ge_of_x_sep
        have h1 := g19Pt_x_bound i₁
        have h2 := g19Pt_x_bound i₂
        have hbdiff : (1 : ℝ) ≤ |(b₁ : ℝ) - (b₂ : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with hlt | hgt
          · have : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (b₂ : ℝ) + 1 ≤ (b₁ : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        change 1 ≤ |(g19Pt i₁ 0 + 10 * (b₁ : ℝ)) - (g19Pt i₂ 0 + 10 * (b₂ : ℝ))|
        rw [abs_le] at h1 h2
        rcases le_or_gt (b₁ : ℝ) (b₂ : ℝ) with hle | hgt
        · rw [abs_of_nonpos (by linarith)] at hbdiff
          rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)] at hbdiff
          rw [abs_of_pos (by linarith)]; linarith
    · apply dist_ge_of_x_sep
      have h1 := g19Pt_x_bound i₁
      have hbq : (b₁ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast b₁.isLt
      have ht : (0 : ℝ) ≤ (t₂ : ℝ) := Nat.cast_nonneg _
      change 1 ≤ |(g19Pt i₁ 0 + 10 * (b₁ : ℝ)) - (10 * (q : ℝ) + 10 + 2 * (t₂ : ℝ))|
      rw [abs_le] at h1
      rw [abs_of_neg (by linarith)]; linarith
    · rw [dist_comm]
      apply dist_ge_of_x_sep
      have h2 := g19Pt_x_bound i₂
      have hbq : (b₂ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast b₂.isLt
      have ht : (0 : ℝ) ≤ (t₁ : ℝ) := Nat.cast_nonneg _
      change 1 ≤ |(g19Pt i₂ 0 + 10 * (b₂ : ℝ)) - (10 * (q : ℝ) + 10 + 2 * (t₁ : ℝ))|
      rw [abs_le] at h2
      rw [abs_of_neg (by linarith)]; linarith
    · apply dist_ge_of_x_sep
      have htn : (t₁ : ℕ) ≠ (t₂ : ℕ) := fun h => hne (congrArg Sum.inr (Fin.ext h))
      change 1 ≤ |(10 * (q : ℝ) + 10 + 2 * (t₁ : ℝ)) - (10 * (q : ℝ) + 10 + 2 * (t₂ : ℝ))|
      rcases lt_or_gt_of_ne htn with hlt | hgt
      · have : (t₁ : ℝ) + 1 ≤ (t₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (t₂ : ℝ) + 1 ≤ (t₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
  have hinj : Function.Injective pt := by
    intro a b hab
    by_contra hne
    have h := hdist a b hne
    rw [hab, dist_self] at h
    linarith
  let X : Finset Plane := Finset.univ.image pt
  have hXcard : X.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  have hXpw : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, X, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact hdist a b (fun h => hxy (congrArg pt h))
  have hgle := g_le X hXpw
  rw [hXcard] at hgle
  refine le_trans hgle ?_
  refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
  rintro k ⟨s, hs⟩
  rw [← hs.2]
  -- Pull `s` back to the index type `(Fin q × Fin 19) ⊕ Fin r`
  let idx : Finset ((Fin q × Fin 19) ⊕ Fin r) := Finset.univ.filter (fun a =>
    (⟨pt a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : (X : Set Plane)) ∈ s)
  have hscard : s.card = idx.card := by
    refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp x.2)) ?_ ?_ ?_
    · intro x hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨pt (Classical.choose (Finset.mem_image.mp x.2)),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (X : Set Plane)) = x := Subtype.ext hspec.2
      rw [heq]
      exact hx
    · intro x₁ _ x₂ _ heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp x₁.2)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp x₂.2)).2
      exact Subtype.ext (by rw [← h1, heq, h2])
    · intro a ha
      have hmem := (Finset.mem_filter.mp ha).2
      have haX : pt a ∈ X := Finset.mem_image_of_mem pt (Finset.mem_univ a)
      refine ⟨⟨pt a, haX⟩, hmem, ?_⟩
      exact hinj (Classical.choose_spec (Finset.mem_image.mp haX)).2
  rw [hscard]
  -- Partition `idx` into the `q` copies of `G₁₉` plus the `r` isolated vertices
  let blk (b : Fin q) : Finset (Fin 19) := Finset.univ.filter (fun i => Sum.inl (b, i) ∈ idx)
  let rem : Finset (Fin r) := Finset.univ.filter (fun t => Sum.inr t ∈ idx)
  have hblk_le : ∀ b : Fin q, (blk b).card ≤ 6 := by
    intro b
    apply g19_idx_indep_le_six
    intro i hi j hj hc
    have hi' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
    have hdist1 : dist (pt (Sum.inl (b, i))) (pt (Sum.inl (b, j))) = 1 := by
      simp only [pt, dist_hshift_same]
      exact g19_dist_eq_one_of_coeff hc
    have hne : (⟨pt (Sum.inl (b, i)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (X : Set Plane)) ≠
        ⟨pt (Sum.inl (b, j)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
      intro heq
      have hpt : pt (Sum.inl (b, i)) = pt (Sum.inl (b, j)) := congrArg Subtype.val heq
      rw [hpt, dist_self] at hdist1; linarith
    exact hs.1 hi' hj' hne hdist1
  have hrem_le : rem.card ≤ r := by
    calc rem.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Finset.card_fin r
  let U : Finset ((Fin q × Fin 19) ⊕ Fin r) :=
    (Finset.univ.biUnion (fun b : Fin q => (blk b).image (fun i => Sum.inl (b, i)))) ∪
    (rem.image Sum.inr)
  have hsub : idx ⊆ U := by
    rintro (⟨b, i⟩ | t) hmem
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩, rfl⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩, rfl⟩
  calc idx.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion (fun b : Fin q => (blk b).image (fun i => Sum.inl (b, i)))).card +
        (rem.image Sum.inr).card := Finset.card_union_le _ _
    _ ≤ (∑ b : Fin q, ((blk b).image (fun i => Sum.inl (b, i))).card) + rem.card := by
        gcongr
        · exact Finset.card_biUnion_le
        · exact Finset.card_image_le
    _ ≤ (∑ b : Fin q, (blk b).card) + r := by
        gcongr with b
        exact Finset.card_image_le
    _ ≤ (∑ _b : Fin q, 6) + r := by
        gcongr with b
        exact hblk_le b
    _ = 6 * q + r := by simp [mul_comm]

/-- Exact multiple form: `g (19 * k) ≤ 6 * k` for every `k : ℕ`. -/
theorem upper_6_19_mul (k : ℕ) : g (19 * k) ≤ 6 * k := by
  have h := upper_6_19 (19 * k)
  have h1 : 19 * k / 19 = k := Nat.mul_div_right k (by omega)
  have h2 : 19 * k % 19 = 0 := Nat.mul_mod_right 19 k
  omega

/-- Asymptotic form: for every `ε > 0`, eventually `(g n : ℝ) ≤ (6 / 19 + ε) * n`. -/
theorem upper_6_19_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (6 / 19 + ε) * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (19 / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hle := upper_6_19 n
  have hmod : n % 19 < 19 := Nat.mod_lt n (by omega)
  have hdiv : 19 * (n / 19) ≤ n := Nat.mul_div_le n 19
  have hle_r : (g n : ℝ) ≤ 6 * ((n / 19 : ℕ) : ℝ) + ((n % 19 : ℕ) : ℝ) := by exact_mod_cast hle
  have hdiv_r : 19 * ((n / 19 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
  have hmod_r : ((n % 19 : ℕ) : ℝ) < 19 := by exact_mod_cast hmod
  have hn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h19 : 19 < ε * (n : ℝ) := by
    have h1 : 19 / ε < (n : ℝ) := lt_of_lt_of_le hN hn_r
    linarith [(div_lt_iff₀ hε).mp h1]
  linarith

end Erdos1066
