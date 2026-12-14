import Conjectures.Erdos.P1017.Final05
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MultipartiteCounting
section
noncomputable section
namespace Erdos1017.MultipartiteCounting
open scoped BigOperators
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def part (i : Fin k) : Finset (Fin k × A) :=
  Finset.univ.map ⟨fun a => (i, a), Prod.mk_right_injective i⟩
omit [DecidableEq A] in
theorem part_discrepancy (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    {i j : Fin k} {ε : ℝ} (h : G.IsUniform ε (part i) (part j))
    (X Y : A → Bool) :
    |∑ a, ∑ b, Selector.bit (X a) * Selector.bit (Y b) *
      ((if G.Adj (i, a) (j, b) then (1 : ℝ) else 0) - G.edgeDensity (part i) (part j))|
      ≤ ε * (Fintype.card A : ℝ) ^ 2 := by
  let a := (Finset.univ.filter (fun a => X a = true)).map
    ⟨fun a => (i, a), Prod.mk_right_injective i⟩
  let b := (Finset.univ.filter (fun b => Y b = true)).map
    ⟨fun b => (j, b), Prod.mk_right_injective j⟩
  have ha : a ⊆ part i := Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hb : b ⊆ part j := Finset.map_subset_map.mpr (Finset.filter_subset _ _)
  have hc := RegularPair.rectangle_sum_discrepancy G h ha hb
  rw [WeightedRectangle.indicator_sum_eq]
  simpa only [a, b, part, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.card_map, Finset.card_univ, pow_two, mul_assoc] using hc
theorem graph_pattern_discrepancy (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (E : Finset (Fin k × Fin k)) {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ e ∈ E, e.1 < e.2)
    (hreg : ∀ e ∈ E, G.IsUniform ε (part e.1) (part e.2)) :
    (Fintype.card A : ℝ) ^ 2 *
      |(∑ X : Fin k → A, ∏ e ∈ E, if G.Adj (e.1, X e.1) (e.2, X e.2) then (1 : ℝ) else 0) -
        Fintype.card (Fin k → A) * ∏ e ∈ E, (G.edgeDensity (part e.1) (part e.2) : ℝ)| ≤
      E.card * Fintype.card (Fin k → A) * (ε * (Fintype.card A : ℝ) ^ 2) := by
  apply CliqueCounting.pattern_discrepancy E
    (fun e a b => if G.Adj (e.1, a) (e.2, b) then 1 else 0)
    (fun e => (G.edgeDensity (part e.1) (part e.2) : ℝ))
    (ε * (Fintype.card A : ℝ) ^ 2) (by positivity) horder
  · intro e _ a b
    split_ifs <;> constructor <;> norm_num
  · intro e _
    constructor
    · exact_mod_cast G.edgeDensity_nonneg (part e.1) (part e.2)
    · exact_mod_cast G.edgeDensity_le_one (part e.1) (part e.2)
  · intro e he X Y
    exact part_discrepancy G (hreg e he) X Y
def assignments (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (E : Finset (Fin k × Fin k)) : Finset (Fin k → A) :=
  Finset.univ.filter (fun X => ∀ e ∈ E, G.Adj (e.1, X e.1) (e.2, X e.2))
omit [DecidableEq A] in
theorem assignments_card (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (E : Finset (Fin k × Fin k)) :
    ((assignments G E).card : ℝ) =
      ∑ X : Fin k → A, ∏ e ∈ E,
        if G.Adj (e.1, X e.1) (e.2, X e.2) then (1 : ℝ) else 0 := by
  simp only [Finset.prod_boole, assignments, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro X _
  split_ifs <;> rfl
theorem assignments_error [Nonempty A]
    (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (E : Finset (Fin k × Fin k)) {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ e ∈ E, e.1 < e.2)
    (hreg : ∀ e ∈ E, G.IsUniform ε (part e.1) (part e.2)) :
    |((assignments G E).card : ℝ) -
      (Fintype.card A : ℝ) ^ k * ∏ e ∈ E, (G.edgeDensity (part e.1) (part e.2) : ℝ)| ≤
      E.card * ε * (Fintype.card A : ℝ) ^ k := by
  have h := graph_pattern_discrepancy G E hε horder hreg
  rw [← assignments_card] at h
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card A : ℝ) ^ 2) ?_ (sq_pos_of_pos hn)
  calc
    _ ≤ _ := h
    _ = _ := by ring
theorem assignments_relative_error [Nonempty A]
    (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (E : Finset (Fin k × Fin k)) {ε δ γ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (htolerance : E.card * ε ≤ γ * δ ^ E.card)
    (horder : ∀ e ∈ E, e.1 < e.2)
    (hreg : ∀ e ∈ E, G.IsUniform ε (part e.1) (part e.2))
    (hdensity : ∀ e ∈ E, δ ≤ G.edgeDensity (part e.1) (part e.2)) :
    |((assignments G E).card : ℝ) -
      (Fintype.card A : ℝ) ^ k * ∏ e ∈ E, (G.edgeDensity (part e.1) (part e.2) : ℝ)| ≤
      γ * ((Fintype.card A : ℝ) ^ k * ∏ e ∈ E,
        (G.edgeDensity (part e.1) (part e.2) : ℝ)) := by
  have hprod : δ ^ E.card ≤ ∏ e ∈ E, (G.edgeDensity (part e.1) (part e.2) : ℝ) := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun e (_ : e ∈ E) => hδ) hdensity
  have he := assignments_error G E hε horder hreg
  have hmul := mul_le_mul_of_nonneg_right htolerance
    (pow_nonneg (Nat.cast_nonneg (Fintype.card A)) k)
  have hmul' := mul_le_mul_of_nonneg_left hprod
    (mul_nonneg hγ (pow_nonneg (Nat.cast_nonneg (Fintype.card A)) k))
  nlinarith
end Erdos1017.MultipartiteCounting
end
end
-- MultipartitePatternLift
section
noncomputable section
namespace Erdos1017.MultipartiteCounting
open scoped BigOperators
variable {k m : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
theorem labelled_pattern_error (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (label : Fin m → Fin k) (E : Finset (Fin m × Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ e ∈ E, e.1 < e.2)
    (hreg : ∀ e ∈ E, G.IsUniform ε (part (label e.1)) (part (label e.2))) :
    |(∑ X : Fin m → A, ∏ e ∈ E,
        if G.Adj (label e.1, X e.1) (label e.2, X e.2) then (1 : ℝ) else 0) -
      (Fintype.card A : ℝ) ^ m * ∏ e ∈ E,
        (G.edgeDensity (part (label e.1)) (part (label e.2)) : ℝ)| ≤
      E.card * ε * (Fintype.card A : ℝ) ^ m := by
  have h := CliqueCounting.pattern_discrepancy E
    (fun e a b => if G.Adj (label e.1, a) (label e.2, b) then 1 else 0)
    (fun e => (G.edgeDensity (part (label e.1)) (part (label e.2)) : ℝ))
    (ε * (Fintype.card A : ℝ) ^ 2) (by positivity) horder
    (by intro e _ a b; split_ifs <;> constructor <;> norm_num)
    (by
      intro e _
      constructor
      · exact_mod_cast G.edgeDensity_nonneg (part (label e.1)) (part (label e.2))
      · exact_mod_cast G.edgeDensity_le_one (part (label e.1)) (part (label e.2)))
    (fun e he X Y => part_discrepancy G (hreg e he) X Y)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left (a := (Fintype.card A : ℝ) ^ 2) ?_ (sq_pos_of_pos hn)
  calc
    _ ≤ _ := h
    _ = _ := by ring
end Erdos1017.MultipartiteCounting
end
end
-- CliqueExtensionMoments
section
noncomputable section
namespace Erdos1017.CliqueExtension
open scoped BigOperators
variable {B C : Type*} [Fintype C]
def count (R : B → C → Prop) [DecidableRel R] (x : B) : ℝ :=
  ((Finset.univ.filter (R x)).card : ℝ)
theorem count_eq_sum (R : B → C → Prop) [DecidableRel R] (x : B) :
    count R x = ∑ y, if R x y then (1 : ℝ) else 0 := by
  simp only [count, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
theorem count_sq (R : B → C → Prop) [DecidableRel R] (x : B) :
    count R x ^ 2 = ∑ y, ∑ z, if R x y ∧ R x z then (1 : ℝ) else 0 := by
  rw [pow_two, count_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hy : R x y <;> by_cases hz : R x z <;> simp [hy, hz]
theorem centered_moment (R : B → C → Prop) [DecidableRel R] (S : Finset B) (μ : ℝ) :
    (∑ x ∈ S, (count R x - μ) ^ 2) =
      (∑ x ∈ S, ∑ y, ∑ z, if R x y ∧ R x z then (1 : ℝ) else 0) -
        2 * μ * (∑ x ∈ S, count R x) + S.card * μ ^ 2 := by
  have hexpand : ∀ x, (count R x - μ) ^ 2 = count R x ^ 2 - 2 * μ * count R x + μ ^ 2 := by
    intro x
    ring
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, count_sq]
theorem exceptional_bases_le (R : B → C → Prop) [DecidableRel R]
    (S : Finset B) (μ τ e₁ e₂ : ℝ) (hμ : 0 ≤ μ) (hτ : 0 ≤ τ)
    (hfirst : S.card * μ - e₁ ≤ ∑ x ∈ S, count R x)
    (hsecond : (∑ x ∈ S, ∑ y, ∑ z, if R x y ∧ R x z then (1 : ℝ) else 0) ≤
      S.card * μ ^ 2 + e₂) :
    τ ^ 2 * ((S.filter (fun x => τ ≤ |count R x - μ|)).card : ℝ) ≤ e₂ + 2 * μ * e₁ := by
  let T := S.filter (fun x => τ ≤ |count R x - μ|)
  have hbad : τ ^ 2 * (T.card : ℝ) ≤ ∑ x ∈ T, (count R x - μ) ^ 2 := by
    calc
      _ = ∑ _x ∈ T, τ ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (by
        intro x hx
        have hx := (Finset.mem_filter.mp hx).2
        nlinarith [sq_abs (count R x - μ)])
  have hsubset : (∑ x ∈ T, (count R x - μ) ^ 2) ≤ ∑ x ∈ S, (count R x - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcenter := centered_moment R S μ
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ)
  change τ ^ 2 * (T.card : ℝ) ≤ _
  nlinarith
end Erdos1017.CliqueExtension
end
end
-- SharedBasePattern
section
noncomputable section
namespace Erdos1017.SharedBasePattern
variable (t u : ℕ)
def label (i : Fin (t + u + u)) : Fin (t + u) :=
  if h : i.val < t + u then ⟨i.val, h⟩ else ⟨i.val - u, by omega⟩
def left (i : Fin (t + u)) : Fin (t + u + u) := Fin.castAdd u i
def right (i : Fin (t + u)) : Fin (t + u + u) :=
  if h : i.val < t then ⟨i.val, by omega⟩ else ⟨i.val + u, by omega⟩
def edges : Finset (Fin (t + u + u) × Fin (t + u + u)) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧
    ((e.1.val < t + u ∧ e.2.val < t + u) ∨
      ((e.1.val < t ∨ t + u ≤ e.1.val) ∧ (e.2.val < t ∨ t + u ≤ e.2.val))))
@[simp] theorem label_left (i : Fin (t + u)) : label t u (left t u i) = i := by
  apply Fin.ext
  simp [label, left, i.isLt]
@[simp] theorem label_right (i : Fin (t + u)) : label t u (right t u i) = i := by
  by_cases hi : i.val < t
  · simp [right, hi, label, i.isLt]
  · have htotal : ¬ i.val + u < t + u := by omega
    simp [right, hi, label, htotal]
theorem left_strictMono : StrictMono (left t u) := by
  intro i j hij
  exact hij
theorem right_strictMono : StrictMono (right t u) := by
  intro i j hij
  simp only [right]
  split_ifs <;> simp_all <;> omega
theorem label_lt_of_mem {e : Fin (t + u + u) × Fin (t + u + u)}
    (he : e ∈ edges t u) : label t u e.1 < label t u e.2 := by
  have he := (Finset.mem_filter.mp he).2
  change (label t u e.1).val < (label t u e.2).val
  simp only [label]
  split_ifs <;> dsimp only at * <;> omega
theorem left_edge_mem {i j : Fin (t + u)} (hij : i < j) :
    (left t u i, left t u j) ∈ edges t u := by
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, left, Fin.val_castAdd]
  exact ⟨hij, Or.inl ⟨i.isLt, j.isLt⟩⟩
theorem right_edge_mem {i j : Fin (t + u)} (hij : i < j) :
    (right t u i, right t u j) ∈ edges t u := by
  have hmono := right_strictMono t u hij
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hmono, Or.inr ?_⟩
  constructor <;> simp only [right] <;> split_ifs <;> simp_all
theorem left_label_of_lt (i : Fin (t + u + u)) (hi : i.val < t + u) :
    left t u (label t u i) = i := by
  apply Fin.ext
  simp [left, label, hi]
theorem right_label_of_right (i : Fin (t + u + u))
    (hi : i.val < t ∨ t + u ≤ i.val) : right t u (label t u i) = i := by
  apply Fin.ext
  simp only [right, label]
  split_ifs <;> dsimp only at * <;> omega
theorem edge_copies {e : Fin (t + u + u) × Fin (t + u + u)} (he : e ∈ edges t u) :
    (left t u (label t u e.1) = e.1 ∧ left t u (label t u e.2) = e.2) ∨
      (right t u (label t u e.1) = e.1 ∧ right t u (label t u e.2) = e.2) := by
  rcases (Finset.mem_filter.mp he).2.2 with hleft | hright
  · exact Or.inl ⟨left_label_of_lt t u e.1 hleft.1, left_label_of_lt t u e.2 hleft.2⟩
  · exact Or.inr ⟨right_label_of_right t u e.1 hright.1,
      right_label_of_right t u e.2 hright.2⟩
theorem realizes_iff {A : Type*} (G : SimpleGraph (Fin (t + u) × A))
    (X : Fin (t + u + u) → A) :
    (∀ e ∈ edges t u, G.Adj (label t u e.1, X e.1) (label t u e.2, X e.2)) ↔
      (∀ i j : Fin (t + u), i < j → G.Adj (i, X (left t u i)) (j, X (left t u j))) ∧
      (∀ i j : Fin (t + u), i < j → G.Adj (i, X (right t u i)) (j, X (right t u j))) := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa only [label_left] using h _ (left_edge_mem t u hij)
    · intro i j hij
      simpa only [label_right] using h _ (right_edge_mem t u hij)
  · rintro ⟨hl, hr⟩ e he
    have hlt := label_lt_of_mem t u he
    rcases edge_copies t u he with hcopy | hcopy
    · simpa only [hcopy.1, hcopy.2] using hl _ _ hlt
    · simpa only [hcopy.1, hcopy.2] using hr _ _ hlt
end Erdos1017.SharedBasePattern
end
end
-- SharedBaseAssignments
section
noncomputable section
namespace Erdos1017.SharedBasePattern
open scoped BigOperators
variable {A : Type*} (t u : ℕ)
def splitAssignment : (Fin (t + u) → A) ≃ (Fin t → A) × (Fin u → A) where
  toFun X := (fun i => X (Fin.castAdd u i), fun i => X (Fin.natAdd t i))
  invFun X := Fin.addCases X.1 X.2
  left_inv X := by
    funext i
    exact Fin.addCases (fun i => by simp) (fun i => by simp) i
  right_inv X := by
    apply Prod.ext <;> funext i <;> simp
theorem sum_split [Fintype A] (f : (Fin (t + u) → A) → ℝ) :
    (∑ X, f X) = ∑ x : Fin t → A, ∑ y : Fin u → A, f (Fin.addCases x y) := by
  have h := (splitAssignment (A := A) t u).symm.sum_comp f
  simpa only [splitAssignment, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type] using h.symm
theorem right_castAdd (i : Fin t) :
    right t u (Fin.castAdd u i) = Fin.castAdd u (Fin.castAdd u i) := by
  apply Fin.ext
  simp [right, i.isLt]
theorem right_natAdd (i : Fin u) :
    right t u (Fin.natAdd t i) = Fin.natAdd (t + u) i := by
  apply Fin.ext
  have hi : ¬ t + i.val < t := by omega
  simp [right, hi]
  omega
theorem addCases_left (x : Fin t → A) (y z : Fin u → A) (i : Fin (t + u)) :
    (Fin.addCases (Fin.addCases x y) z : Fin (t + u + u) → A) (left t u i) =
      (Fin.addCases x y : Fin (t + u) → A) i := by
  simp [left]
theorem addCases_right (x : Fin t → A) (y z : Fin u → A) (i : Fin (t + u)) :
    (Fin.addCases (Fin.addCases x y) z : Fin (t + u + u) → A) (right t u i) =
      (Fin.addCases x z : Fin (t + u) → A) i := by
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [right_castAdd]
    simp
  · intro i
    rw [right_natAdd]
    simp
end Erdos1017.SharedBasePattern
end
end
-- MultipartiteExtensionMoments
section
noncomputable section
namespace Erdos1017.MultipartiteExtension
open scoped BigOperators
variable {A : Type*} [Fintype A] {t u : ℕ}
def Realizes (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (X : Fin (t + u) → A) : Prop :=
  ∀ i j : Fin (t + u), i < j → G.Adj (i, X i) (j, X j)
deriving Decidable
def extensionRelation (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) (y : Fin u → A) : Prop := Realizes G (Fin.addCases x y)
deriving Decidable
def completeEdges (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun e => e.1 < e.2)
theorem first_moment (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] :
    (∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x) =
      ∑ X : Fin (t + u) → A, ∏ e ∈ completeEdges (t + u),
        if G.Adj (e.1, X e.1) (e.2, X e.2) then (1 : ℝ) else 0 := by
  rw [SharedBasePattern.sum_split t u]
  simp only [CliqueExtension.count_eq_sum, Finset.prod_boole]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have heq : (∀ e ∈ completeEdges (t + u),
      G.Adj (e.1, (Fin.addCases x y : Fin (t + u) → A) e.1)
        (e.2, (Fin.addCases x y : Fin (t + u) → A) e.2)) ↔ extensionRelation G x y := by
    simp [completeEdges, extensionRelation, Realizes]
  simp only [heq]
theorem second_moment (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj] :
    (∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x ^ 2) =
      ∑ X : Fin (t + u + u) → A, ∏ e ∈ SharedBasePattern.edges t u,
        if G.Adj (SharedBasePattern.label t u e.1, X e.1)
          (SharedBasePattern.label t u e.2, X e.2) then (1 : ℝ) else 0 := by
  rw [SharedBasePattern.sum_split (t + u) u, SharedBasePattern.sum_split t u]
  simp only [CliqueExtension.count_sq, Finset.prod_boole]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  have heq := SharedBasePattern.realizes_iff t u G
    (Fin.addCases (Fin.addCases x y) z)
  simp only [SharedBasePattern.addCases_left, SharedBasePattern.addCases_right] at heq
  change (if extensionRelation G x y ∧ extensionRelation G x z then (1 : ℝ) else 0) = _
  change _ ↔ extensionRelation G x y ∧ extensionRelation G x z at heq
  by_cases h : extensionRelation G x y ∧ extensionRelation G x z
  · simp only [ite_eq_left h, ite_eq_left (heq.mpr h)]
  · simp only [ite_eq_right h, ite_eq_right (fun hr => h (heq.mp hr))]
theorem first_moment_error [DecidableEq A] [Nonempty A]
    (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∀ i j : Fin (t + u), i < j →
      G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    |(∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x) -
      (Fintype.card A : ℝ) ^ (t + u) * ∏ e ∈ completeEdges (t + u),
        (G.edgeDensity (MultipartiteCounting.part e.1) (MultipartiteCounting.part e.2) : ℝ)| ≤
      (completeEdges (t + u)).card * ε * (Fintype.card A : ℝ) ^ (t + u) := by
  rw [first_moment]
  exact MultipartiteCounting.labelled_pattern_error G id (completeEdges (t + u)) hε
    (fun _ he => (Finset.mem_filter.mp he).2)
    (fun _ he => hreg _ _ (Finset.mem_filter.mp he).2)
theorem second_moment_error [DecidableEq A] [Nonempty A]
    (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∀ i j : Fin (t + u), i < j →
      G.IsUniform ε (MultipartiteCounting.part i) (MultipartiteCounting.part j)) :
    |(∑ x : Fin t → A, CliqueExtension.count (extensionRelation G) x ^ 2) -
      (Fintype.card A : ℝ) ^ (t + u + u) * ∏ e ∈ SharedBasePattern.edges t u,
        (G.edgeDensity (MultipartiteCounting.part (SharedBasePattern.label t u e.1))
          (MultipartiteCounting.part (SharedBasePattern.label t u e.2)) : ℝ)| ≤
      (SharedBasePattern.edges t u).card * ε * (Fintype.card A : ℝ) ^ (t + u + u) := by
  rw [second_moment]
  exact MultipartiteCounting.labelled_pattern_error G (SharedBasePattern.label t u)
    (SharedBasePattern.edges t u) hε (fun _ he => (Finset.mem_filter.mp he).2.1)
    (fun _ he => hreg _ _ (SharedBasePattern.label_lt_of_mem t u he))
end Erdos1017.MultipartiteExtension
end
end
-- SharedBaseProducts
section
noncomputable section
namespace Erdos1017.SharedBasePattern
open scoped BigOperators
open MultipartiteExtension
variable (t u : ℕ)
def leftPair : (Fin (t + u) × Fin (t + u)) ↪ (Fin (t + u + u) × Fin (t + u + u)) where
  toFun e := (left t u e.1, left t u e.2)
  inj' := by
    intro e f h
    exact Prod.ext ((left_strictMono t u).injective (congrArg Prod.fst h))
      ((left_strictMono t u).injective (congrArg Prod.snd h))
def rightPair : (Fin (t + u) × Fin (t + u)) ↪ (Fin (t + u + u) × Fin (t + u + u)) where
  toFun e := (right t u e.1, right t u e.2)
  inj' := by
    intro e f h
    exact Prod.ext ((right_strictMono t u).injective (congrArg Prod.fst h))
      ((right_strictMono t u).injective (congrArg Prod.snd h))
def extensionEdges : Finset (Fin (t + u) × Fin (t + u)) :=
  (completeEdges (t + u)).filter (fun e => t ≤ e.2.val)
theorem right_eq_left_of_lt (i : Fin (t + u)) (hi : i.val < t) :
    right t u i = left t u i := by
  apply Fin.ext
  simp [right, left, hi]
theorem edges_decomposition : edges t u =
    (completeEdges (t + u)).map (leftPair t u) ∪ (extensionEdges t u).map (rightPair t u) := by
  ext e
  constructor
  · intro he
    have hord := label_lt_of_mem t u he
    have hfull : (label t u e.1, label t u e.2) ∈ completeEdges (t + u) := by
      simp only [completeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hord
    rcases edge_copies t u he with hc | hc
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨(label t u e.1, label t u e.2), hfull, Prod.ext hc.1 hc.2⟩)
    · by_cases hbase : (label t u e.2).val < t
      · have hbase' : (label t u e.1).val < t := by omega
        have hl1 := right_eq_left_of_lt t u (label t u e.1) hbase'
        have hl2 := right_eq_left_of_lt t u (label t u e.2) hbase
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨(label t u e.1, label t u e.2), hfull,
            Prod.ext (hl1.symm.trans hc.1) (hl2.symm.trans hc.2)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨(label t u e.1, label t u e.2), Finset.mem_filter.mpr ⟨hfull, Nat.le_of_not_gt hbase⟩,
            Prod.ext hc.1 hc.2⟩)
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      exact left_edge_mem t u (Finset.mem_filter.mp hf).2
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      exact right_edge_mem t u (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
theorem copies_disjoint : Disjoint ((completeEdges (t + u)).map (leftPair t u))
    ((extensionEdges t u).map (rightPair t u)) := by
  apply Finset.disjoint_left.mpr
  intro e hl hr
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hl
  obtain ⟨b, hb, hb'⟩ := Finset.mem_map.mp hr
  have hbase := (Finset.mem_filter.mp hb).2
  have hn : ¬ b.2.val < t := by omega
  have heq := congrArg (fun e => e.2.val) (ha.trans hb'.symm)
  simp only [leftPair, rightPair, Function.Embedding.coeFn_mk, left, right, hn,
    ↓reduceDIte, Fin.val_castAdd] at heq
  have hlt := a.2.isLt
  omega
theorem product_double (D : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ e ∈ edges t u, D (label t u e.1, label t u e.2)) =
      (∏ e ∈ completeEdges (t + u), D e) * (∏ e ∈ extensionEdges t u, D e) := by
  rw [edges_decomposition, Finset.prod_union (copies_disjoint t u)]
  rw [Finset.prod_map, Finset.prod_map]
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl ?_
    intro e he
    change D (label t u (left t u e.1), label t u (left t u e.2)) = D e
    rw [label_left, label_left]
  · refine Finset.prod_congr rfl ?_
    intro e he
    change D (label t u (right t u e.1), label t u (right t u e.2)) = D e
    rw [label_right, label_right]
def baseEdges : Finset (Fin (t + u) × Fin (t + u)) :=
  (completeEdges (t + u)).filter (fun e => e.2.val < t)
def basePair : (Fin t × Fin t) ↪ (Fin (t + u) × Fin (t + u)) where
  toFun e := (Fin.castAdd u e.1, Fin.castAdd u e.2)
  inj' := by
    intro e f h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun e => e.1.val) h
    · apply Fin.ext
      exact congrArg (fun e => e.2.val) h
theorem baseEdges_eq_map : baseEdges t u = (completeEdges t).map (basePair t u) := by
  ext e
  constructor
  · intro he
    obtain ⟨hfull, hbase⟩ := Finset.mem_filter.mp he
    have hlt := (Finset.mem_filter.mp hfull).2
    have hi : e.1.val < t := by omega
    refine Finset.mem_map.mpr ⟨(⟨e.1.val, hi⟩, ⟨e.2.val, hbase⟩), ?_, ?_⟩
    · simp only [completeEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    · apply Prod.ext <;> apply Fin.ext <;> rfl
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    have hlt := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, f.2.isLt⟩
theorem product_complete (D : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ e ∈ completeEdges (t + u), D e) =
      (∏ e ∈ baseEdges t u, D e) * (∏ e ∈ extensionEdges t u, D e) := by
  simpa only [baseEdges, extensionEdges, not_lt] using
    (Finset.prod_filter_mul_prod_filter_not (completeEdges (t + u))
      (fun e => e.2.val < t) D).symm
theorem product_double_factor (D : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ e ∈ edges t u, D (label t u e.1, label t u e.2)) =
      (∏ e ∈ baseEdges t u, D e) * (∏ e ∈ extensionEdges t u, D e) ^ 2 := by
  rw [product_double, product_complete]
  ring
theorem product_base (D : Fin (t + u) × Fin (t + u) → ℝ) :
    (∏ e ∈ baseEdges t u, D e) =
      ∏ e ∈ completeEdges t, D (Fin.castAdd u e.1, Fin.castAdd u e.2) := by
  rw [baseEdges_eq_map, Finset.prod_map]
  rfl
end Erdos1017.SharedBasePattern
end
end
-- TransversalThinning
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u : ℕ}
abbrev Coordinate (k : ℕ) (A : Type*) := (Fin k × A) × (Fin k × A)
def coordinate (X : Fin (t + u) → A) (e : Fin (t + u) × Fin (t + u)) :
    Coordinate (t + u) A := ((e.1, X e.1), (e.2, X e.2))
def support (x : Fin t → A) (y : Fin u → A) : Finset (Coordinate (t + u) A) :=
  (SharedBasePattern.extensionEdges t u).image (coordinate (Fin.addCases x y))
omit [Fintype A] [DecidableEq A] in
theorem coordinate_injective (X : Fin (t + u) → A) : Function.Injective (coordinate X) := by
  intro e f h
  exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
omit [Fintype A] in
theorem support_card (x : Fin t → A) (y : Fin u → A) :
    (support x y).card = (SharedBasePattern.extensionEdges t u).card := by
  exact Finset.card_image_of_injective _ (coordinate_injective _)
omit [Fintype A] in
theorem agreement_of_not_disjoint (x : Fin t → A) (y z : Fin u → A)
    (h : ¬Disjoint (support x y) (support x z)) : ∃ i, y i = z i := by
  obtain ⟨v, hvy, hvz⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨e, he, hey⟩ := Finset.mem_image.mp hvy
  obtain ⟨f, _, hfz⟩ := Finset.mem_image.mp hvz
  have hef : e = f := by
    apply Prod.ext
    · exact (congrArg (fun q => q.1.1) hey).trans (congrArg (fun q => q.1.1) hfz).symm
    · exact (congrArg (fun q => q.2.1) hey).trans (congrArg (fun q => q.2.1) hfz).symm
  subst f
  have hedge := (Finset.mem_filter.mp he).2
  have hvalue := (congrArg (fun q => q.2.2) hey).trans (congrArg (fun q => q.2.2) hfz).symm
  have hext : t ≤ e.2.val := by
    have horder := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    omega
  let i : Fin u := ⟨e.2.val - t, by omega⟩
  have hi : Fin.natAdd t i = e.2 := by apply Fin.ext; dsimp [i]; omega
  refine ⟨i, ?_⟩
  change (Fin.addCases x y : Fin (t + u) → A) e.2 =
    (Fin.addCases x z : Fin (t + u) → A) e.2 at hvalue
  simp only [← hi, Fin.addCases_right] at hvalue
  exact hvalue
theorem agreement_fibre_card (i : Fin u) (a : A) :
    (Finset.univ.filter (fun z : Fin u → A => z i = a)).card = Fintype.card A ^ (u - 1) := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin] using
    Fintype.card_filter_piFinset_const_eq_of_mem (ι := Fin u) Finset.univ i (Finset.mem_univ a)
theorem overlap_card_le (F : Finset (Fin u → A)) (x : Fin t → A) (y : Fin u → A) :
    (F.filter (fun z => ¬Disjoint (support x y) (support x z))).card ≤
      u * Fintype.card A ^ (u - 1) := by
  have hsub : F.filter (fun z => ¬Disjoint (support x y) (support x z)) ⊆
      Finset.univ.biUnion (fun i : Fin u => Finset.univ.filter (fun z : Fin u → A => z i = y i)) := by
    intro z hz
    obtain ⟨i, hi⟩ := agreement_of_not_disjoint x y z (Finset.mem_filter.mp hz).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin u, (Finset.univ.filter (fun z : Fin u → A => z i = y i)).card :=
      Finset.card_biUnion_le
    _ = _ := by simp only [agreement_fibre_card, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
theorem variance_le (F : Finset (Fin u → A)) (x : Fin t → A)
    (p : Coordinate (t + u) A → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    (∑ X, CliqueSampling.weight p X *
      (((BernoulliFamily.retained F (support x) X).card : ℝ) - BernoulliFamily.mean F (support x) p) ^ 2) ≤
      F.card * ((u : ℝ) * (Fintype.card A : ℝ) ^ (u - 1)) := by
  apply BernoulliFamily.variance_le F (support x) p hp
  intro y _
  exact_mod_cast overlap_card_le F x y
end Erdos1017.TransversalThinning
end
end
-- ThinnedGraph
section
noncomputable section
namespace Erdos1017.TransversalThinning
open scoped BigOperators
variable {A : Type*} [Fintype A] [DecidableEq A] {t u k : ℕ}
def thinned (G : SimpleGraph (Fin k × A)) (X : Coordinate k A → Bool) :
    SimpleGraph (Fin k × A) where
  Adj v w := G.Adj v w ∧
    ((v.1 < w.1 ∧ X (v, w) = true) ∨ (w.1 < v.1 ∧ X (w, v) = true))
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := G.irrefl h.1
instance (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj] (X : Coordinate k A → Bool) :
    DecidableRel (thinned G X).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
omit [Fintype A] [DecidableEq A] in
theorem thinned_le (G : SimpleGraph (Fin k × A)) (X : Coordinate k A → Bool) : thinned G X ≤ G :=
  fun _ _ h => h.1
omit [Fintype A] [DecidableEq A] in
theorem thinned_adj_iff (G : SimpleGraph (Fin k × A)) (X : Coordinate k A → Bool)
    {i j : Fin k} (hij : i < j) (a b : A) :
    (thinned G X).Adj (i, a) (j, b) ↔ G.Adj (i, a) (j, b) ∧ X ((i, a), (j, b)) = true := by
  simp only [thinned, hij, (not_lt_of_ge hij.le), true_and, false_and, or_false]
def extensions (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) : Finset (Fin u → A) :=
  Finset.univ.filter (MultipartiteExtension.extensionRelation G x)
def BaseRetained (x : Fin t → A) (X : Coordinate (t + u) A → Bool) : Prop :=
  ∀ i j : Fin t, i < j → X ((Fin.castAdd u i, x i), (Fin.castAdd u j, x j)) = true
instance (x : Fin t → A) (X : Coordinate (t + u) A → Bool) : Decidable (BaseRetained x X) :=
  inferInstanceAs (Decidable (∀ i j : Fin t, i < j → _))
theorem extensions_thinned (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) (X : Coordinate (t + u) A → Bool) (hbase : BaseRetained x X) :
    extensions (thinned G X) x = BernoulliFamily.retained (extensions G x) (support x) X := by
  ext y
  simp only [extensions, BernoulliFamily.retained, Finset.mem_filter, Finset.mem_univ,
    true_and, MultipartiteExtension.extensionRelation, MultipartiteExtension.Realizes]
  constructor
  · intro h
    refine ⟨fun i j hij => (h i j hij).1, ?_⟩
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    have hij := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    exact ((thinned_adj_iff G X hij _ _).mp (h e.1 e.2 hij)).2
  · rintro ⟨hG, hX⟩ i j hij
    apply (thinned_adj_iff G X hij _ _).mpr
    refine ⟨hG i j hij, ?_⟩
    by_cases hj : j.val < t
    · have hi : i.val < t := by omega
      let a : Fin t := ⟨i.val, hi⟩
      let b : Fin t := ⟨j.val, hj⟩
      have ha : Fin.castAdd u a = i := by rfl
      have hb : Fin.castAdd u b = j := by rfl
      have hab : a < b := hij
      have h := hbase a b hab
      simpa only [← ha, ← hb, Fin.addCases_left] using h
    · apply hX
      apply Finset.mem_image.mpr
      refine ⟨(i, j), ?_, rfl⟩
      simp only [SharedBasePattern.extensionEdges, MultipartiteExtension.completeEdges,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hij, by omega⟩
omit [DecidableEq A] in
theorem extensions_card (G : SimpleGraph (Fin (t + u) × A)) [DecidableRel G.Adj]
    (x : Fin t → A) :
    ((extensions G x).card : ℝ) = CliqueExtension.count (MultipartiteExtension.extensionRelation G) x := by
  rfl
end Erdos1017.TransversalThinning
end
end
-- TransversalCliqueEdges
section
noncomputable section
namespace Erdos1017.TransversalClique
open scoped BigOperators
open TransversalThinning
variable {k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
def vertices (X : Fin k → A) : Finset (Fin k × A) :=
  Finset.univ.image (fun i => (i, X i))
def edges (X : Fin k → A) : Finset (Coordinate k A) :=
  (MultipartiteExtension.completeEdges k).image (coordinate (t := k) (u := 0) X)
omit [Fintype A] in
theorem vertices_card (X : Fin k → A) : (vertices X).card = k := by
  rw [vertices, Finset.card_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h)]
  simp
omit [Fintype A] [DecidableEq A] in
theorem completeEdges_card (k : ℕ) : (MultipartiteExtension.completeEdges k).card = k.choose 2 := by
  simpa only [MultipartiteExtension.completeEdges, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
    Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k)))
omit [Fintype A] in
theorem edges_card (X : Fin k → A) : (edges X).card = k.choose 2 := by
  rw [edges, Finset.card_image_of_injective _ (coordinate_injective (t := k) (u := 0) X), completeEdges_card]
omit [Fintype A] in
theorem mem_edges_iff (X : Fin k → A) (v : Coordinate k A) :
    v ∈ edges X ↔ v.1.1 < v.2.1 ∧ X v.1.1 = v.1.2 ∧ X v.2.1 = v.2.2 := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_filter.mp he).2, rfl, rfl⟩
  · rintro ⟨hlt, hleft, hright⟩
    apply Finset.mem_image.mpr
    refine ⟨(v.1.1, v.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
    exact Prod.ext (Prod.ext rfl hleft) (Prod.ext rfl hright)
omit [Fintype A] in
theorem edges_injective (hk : 2 ≤ k) : Function.Injective (edges (k := k) (A := A)) := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  intro X Y h
  funext i
  obtain ⟨j, hj⟩ := exists_ne i
  rcases lt_or_gt_of_ne hj.symm with hij | hji
  · have hmem : ((i, X i), (j, X j)) ∈ edges X := (mem_edges_iff X _).mpr ⟨hij, rfl, rfl⟩
    rw [h] at hmem
    exact ((mem_edges_iff Y _).mp hmem).2.1.symm
  · have hmem : ((j, X j), (i, X i)) ∈ edges X := (mem_edges_iff X _).mpr ⟨hji, rfl, rfl⟩
    rw [h] at hmem
    exact ((mem_edges_iff Y _).mp hmem).2.2.symm
def assignments (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj] : Finset (Fin k → A) :=
  MultipartiteCounting.assignments G (MultipartiteExtension.completeEdges k)
def hypergraph (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj] :
    Finset (Finset (Coordinate k A)) := (assignments G).image edges
theorem vertices_isClique (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (X : Fin k → A) (hX : X ∈ assignments G) : G.IsClique (vertices X : Set (Fin k × A)) := by
  intro v hv w hw hvw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
  have hij : i ≠ j := fun h => hvw (by rw [h])
  have hreal := (Finset.mem_filter.mp hX).2
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hreal (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  · exact (hreal (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩)).symm
theorem hypergraph_uniform (G : SimpleGraph (Fin k × A)) [DecidableRel G.Adj]
    (e : Finset (Coordinate k A)) (he : e ∈ hypergraph G) : e.card = k.choose 2 := by
  obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp he
  exact edges_card X
def fixed (S : Finset (Fin k)) (X : Fin k → A) : Finset (Fin k → A) :=
  Fintype.piFinset (fun i => if i ∈ S then {X i} else Finset.univ)
omit [DecidableEq A] in
theorem mem_fixed (S : Finset (Fin k)) (X Y : Fin k → A) :
    Y ∈ fixed S X ↔ ∀ i ∈ S, Y i = X i := by
  simp only [fixed, Fintype.mem_piFinset]
  constructor
  · intro h i hi
    simpa only [ite_eq_left hi, Finset.mem_singleton] using h i
  · intro h i
    by_cases hi : i ∈ S <;> simp [hi, h]
omit [DecidableEq A] in
theorem fixed_card (S : Finset (Fin k)) (X : Fin k → A) :
    (fixed S X).card = Fintype.card A ^ (k - S.card) := by
  rw [fixed, Fintype.card_piFinset]
  have hcard (i : Fin k) : (if i ∈ S then ({X i} : Finset A) else Finset.univ).card =
      if i ∈ S then 1 else Fintype.card A := by split_ifs <;> simp
  simp only [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hset : Finset.univ.filter (fun i : Fin k => i ∉ S) = Finset.univ \ S := by ext i; simp
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
end Erdos1017.TransversalClique
end
end
-- HypergraphNibble
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def incident (H : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  H.filter (fun e => (e ∩ U).Nonempty)
def degree (H : Finset (Finset V)) (v : V) : ℕ := (H.filter (fun e => v ∈ e)).card
def codegree (H : Finset (Finset V)) (u v : V) : ℕ :=
  (H.filter (fun e => u ∈ e ∧ v ∈ e)).card
def untouched (H : Finset (Finset V)) (X : Finset V → Bool) (U : Finset V) : ℝ :=
  if ∀ e ∈ incident H U, X e = false then 1 else 0
def residual (H : Finset (Finset V)) (X : Finset V → Bool) : Finset (Finset V) :=
  H.filter (fun e => ∀ f ∈ incident H e, X f = false)
private def miss (b : Bool) : ℝ := if b then 0 else 1
private theorem avoidance_product {α : Type*} [DecidableEq α] (A : Finset α) (X : α → Bool) :
    (∏ e ∈ A, miss (X e)) = if ∀ e ∈ A, X e = false then 1 else 0 := by
  classical
  by_cases h : ∀ e ∈ A, X e = false
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one (fun e he => by rw [h e he]; rfl)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e, he, hX⟩ := h
    apply Finset.prod_eq_zero he
    cases hval : X e <;> simp_all [miss]
theorem untouched_expectation (H : Finset (Finset V)) (p : Finset V → ℝ) (U : Finset V) :
    (∑ X, CliqueSampling.weight p X * untouched H X U) =
      ∏ e ∈ incident H U, (1 - p e) := by
  classical
  have h := CliqueSampling.bernoulli_product_expectation p
    (fun e b => if e ∈ incident H U then miss b else 1)
  have hfactor (e : Finset V) :
      (1 - p e) * (if e ∈ incident H U then miss false else 1) +
        p e * (if e ∈ incident H U then miss true else 1) =
        if e ∈ incident H U then 1 - p e else 1 := by
    by_cases he : e ∈ incident H U <;> simp [he, miss]
  simp only [hfactor, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] at h
  calc
    _ = ∑ X, CliqueSampling.weight p X * ∏ e ∈ incident H U, miss (X e) := by
      apply Finset.sum_congr rfl
      intro X _
      rw [avoidance_product]
      unfold untouched
      split_ifs <;> rfl
    _ = _ := h
theorem untouched_expectation_const (H : Finset (Finset V)) (p : ℝ) (U : Finset V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * untouched H X U) =
      (1 - p) ^ (incident H U).card := by
  rw [untouched_expectation, Finset.prod_const]
theorem residual_degree_expectation (H : Finset (Finset V)) (p : ℝ) (v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * (degree (residual H X) v : ℝ)) =
      ∑ e ∈ H, if v ∈ e then (1 - p) ^ (incident H e).card else 0 := by
  classical
  have hdegree (X : Finset V → Bool) :
      (degree (residual H X) v : ℝ) = ∑ e ∈ H, if v ∈ e then untouched H X e else 0 := by
    simp only [degree, residual, Finset.filter_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
      Finset.sum_filter, untouched]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp_all
  simp_rw [hdegree, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : v ∈ e
  · simp only [hv, ↓reduceIte]
    exact untouched_expectation_const H p e
  · simp [hv]
omit [Fintype V] in
theorem incident_singleton (H : Finset (Finset V)) (v : V) :
    incident H {v} = H.filter (fun e => v ∈ e) := by
  ext e
  by_cases hv : v ∈ e <;> simp [incident, Finset.inter_singleton, hv]
omit [Fintype V] in
theorem incident_union (H : Finset (Finset V)) (U W : Finset V) :
    incident H (U ∪ W) = incident H U ∪ incident H W := by
  ext e
  simp only [incident, Finset.mem_filter, Finset.mem_union,
    Finset.inter_union_distrib_left, Finset.union_nonempty]
  tauto
theorem untouched_mul (H : Finset (Finset V)) (X : Finset V → Bool) (U W : Finset V) :
    untouched H X U * untouched H X W = untouched H X (U ∪ W) := by
  simp only [untouched, incident_union, Finset.forall_mem_union]
  split_ifs <;> simp_all
omit [Fintype V] in
theorem incident_pair_card (H : Finset (Finset V)) (u v : V) :
    (incident H ({u} ∪ {v})).card + codegree H u v = degree H u + degree H v := by
  have hinter : H.filter (fun e => u ∈ e) ∩ H.filter (fun e => v ∈ e) =
      H.filter (fun e => u ∈ e ∧ v ∈ e) := by ext e; simp; tauto
  simpa only [incident_union, incident_singleton, hinter, degree, codegree] using
    Finset.card_union_add_card_inter (H.filter (fun e => u ∈ e)) (H.filter (fun e => v ∈ e))
theorem survival_covariance_le (H : Finset (Finset V)) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (u v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      (untouched H X {u} * untouched H X {v})) -
      (1 - p) ^ degree H u * (1 - p) ^ degree H v ≤ p * codegree H u v := by
  simp_rw [untouched_mul]
  rw [untouched_expectation_const, ← pow_add, ← incident_pair_card H u v, pow_add]
  have hbase : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow : (1 - p) ^ (incident H ({u} ∪ {v})).card ≤ 1 :=
    pow_le_one₀ hbase (by linarith)
  have hcode : (1 - p) ^ codegree H u v ≤ 1 := pow_le_one₀ hbase (by linarith)
  have hbern : 1 - (codegree H u v : ℝ) * p ≤ (1 - p) ^ codegree H u v := by
    induction codegree H u v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have hmul := mul_le_mul_of_nonneg_right ih hbase
      have hkp : 0 ≤ (k : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hcode)
  nlinarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleVariance
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def survivorCount (H : Finset (Finset V)) (X : Finset V → Bool) : ℝ :=
  ∑ v, untouched H X {v}
theorem survivorCount_eq_card (H : Finset (Finset V)) (X : Finset V → Bool) :
    survivorCount H X = ((Finset.univ.filter (fun v =>
      ∀ e ∈ incident H {v}, X e = false)).card : ℝ) := by
  simp only [survivorCount, untouched, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> norm_num
theorem survivorCount_expectation (H : Finset (Finset V)) (p : ℝ) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * survivorCount H X) =
      ∑ v, (1 - p) ^ degree H v := by
  simp only [survivorCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simpa only [incident_singleton, degree] using untouched_expectation_const H p {v}
theorem survivorCount_variance_le (H : Finset (Finset V)) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2) ≤
      p * ∑ u : V, ∑ v : V, (codegree H u v : ℝ) := by
  have hmean (v : V) :
      (∑ X, CliqueSampling.weight (fun _ => p) X * untouched H X {v}) =
        (1 - p) ^ degree H v := by
    simpa only [incident_singleton, degree] using untouched_expectation_const H p {v}
  have hcov (u v : V) :
      (∑ X, CliqueSampling.weight (fun _ => p) X *
        ((untouched H X {u} - (1 - p) ^ degree H u) *
          (untouched H X {v} - (1 - p) ^ degree H v))) =
      (∑ X, CliqueSampling.weight (fun _ => p) X *
        (untouched H X {u} * untouched H X {v})) -
        (1 - p) ^ degree H u * (1 - p) ^ degree H v := by
    have hterm (X : Finset V → Bool) :
        CliqueSampling.weight (fun _ => p) X *
          ((untouched H X {u} - (1 - p) ^ degree H u) *
            (untouched H X {v} - (1 - p) ^ degree H v)) =
        CliqueSampling.weight (fun _ => p) X * (untouched H X {u} * untouched H X {v}) -
          (CliqueSampling.weight (fun _ => p) X * untouched H X {u}) * (1 - p) ^ degree H v -
          (CliqueSampling.weight (fun _ => p) X * untouched H X {v}) * (1 - p) ^ degree H u +
          CliqueSampling.weight (fun _ => p) X * ((1 - p) ^ degree H u * (1 - p) ^ degree H v) := by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, hmean, CliqueSampling.bernoulli_total, one_mul]
    ring
  have hexpand (X : Finset V → Bool) :
      (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 =
      ∑ u : V, ∑ v : V, (untouched H X {u} - (1 - p) ^ degree H u) *
        (untouched H X {v} - (1 - p) ^ degree H v) := by
    simp only [survivorCount, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  rw [hcov]
  exact survival_covariance_le H p hp hp1 u v
theorem survivorCount_variance_le_degree_codegree (H : Finset (Finset V)) (p D c : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (hdegree : ∀ v, (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u v, u ≠ v → (codegree H u v : ℝ) ≤ c) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2) ≤
      p * Fintype.card V * (D + Fintype.card V * c) := by
  have hpair (u v : V) : (codegree H u v : ℝ) ≤ (if v = u then D else 0) + c := by
    by_cases huv : u = v
    · subst v
      have heq : codegree H u u = degree H u := by simp [codegree, degree]
      simp only [↓reduceIte, heq]
      linarith [hdegree u]
    · simpa [Ne.symm huv] using hcodegree u v huv
  have hsum : (∑ u : V, ∑ v : V, (codegree H u v : ℝ)) ≤
      (Fintype.card V : ℝ) * (D + Fintype.card V * c) := by
    calc
      _ ≤ ∑ u : V, ∑ v : V, ((if v = u then D else 0) + c) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpair u v))
      _ = _ := by simp [Finset.sum_add_distrib]; ring
  have h := (survivorCount_variance_le H p hp hp1).trans (mul_le_mul_of_nonneg_left hsum hp)
  simpa only [mul_assoc] using h
theorem survivorCount_deviation_mass (H : Finset (Finset V)) (p t : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    t ^ 2 * (∑ X, if t ≤ |survivorCount H X - ∑ v, (1 - p) ^ degree H v| then
      CliqueSampling.weight (fun _ => p) X else 0) ≤
      p * ∑ u : V, ∑ v : V, (codegree H u v : ℝ) := by
  classical
  calc
    _ ≤ ∑ X, CliqueSampling.weight (fun _ => p) X *
        (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro X _
      have hw := CliqueSampling.weight_nonneg (fun _ : Finset V => p) (fun _ => ⟨hp, hp1⟩) X
      split_ifs with h
      · have hs : t ^ 2 ≤ (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 := by
          nlinarith [sq_abs (survivorCount H X - ∑ v, (1 - p) ^ degree H v)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs hw
      · simp only [mul_zero]
        exact mul_nonneg hw (sq_nonneg _)
    _ ≤ _ := survivorCount_variance_le H p hp hp1
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleMatching
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def retained (H : Finset (Finset V)) (X : Finset V → Bool) : Finset (Finset V) :=
  H.filter (fun e => X e = true ∧ ∀ f ∈ (incident H e).erase e, X f = false)
theorem retained_pairwise_disjoint (H : Finset (Finset V)) (X : Finset V → Bool) :
    (retained H X : Set (Finset V)).PairwiseDisjoint id := by
  intro e he f hf hef
  apply Finset.disjoint_left.mpr
  intro v hve hvf
  have hinc : f ∈ incident H e := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hf).1, ⟨v, Finset.mem_inter.mpr ⟨hvf, hve⟩⟩⟩
  have hfalse := (Finset.mem_filter.mp he).2.2 f (Finset.mem_erase.mpr ⟨Ne.symm hef, hinc⟩)
  have htrue := (Finset.mem_filter.mp hf).2.1
  simp_all
theorem retained_disjoint_residual (H : Finset (Finset V)) (X : Finset V → Bool)
    (e f : Finset V) (he : e ∈ retained H X) (hf : f ∈ residual H X) : Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro v hve hvf
  have hinc : e ∈ incident H f := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp he).1, ⟨v, Finset.mem_inter.mpr ⟨hve, hvf⟩⟩⟩
  have hfalse := (Finset.mem_filter.mp hf).2 e hinc
  have htrue := (Finset.mem_filter.mp he).2.1
  simp_all
private theorem product_moment {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (h : α → Bool → ℝ) (A : Finset α) :
    (∑ X, CliqueSampling.weight p X * ∏ e ∈ A, h e (X e)) =
      ∏ e ∈ A, ((1 - p e) * h e false + p e * h e true) := by
  have hm := CliqueSampling.bernoulli_product_expectation p
    (fun e b => if e ∈ A then h e b else 1)
  have hfactor (e : α) :
      (1 - p e) * (if e ∈ A then h e false else 1) +
        p e * (if e ∈ A then h e true else 1) =
      if e ∈ A then (1 - p e) * h e false + p e * h e true else 1 := by
    by_cases he : e ∈ A <;> simp [he]
  simp only [hfactor, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] at hm
  exact hm
private theorem isolated_indicator (H : Finset (Finset V)) (X : Finset V → Bool)
    (e : Finset V) (he : e ∈ H) :
    (if e ∈ retained H X then (1 : ℝ) else 0) =
      ∏ f ∈ insert e ((incident H e).erase e),
        (if f = e then Selector.bit (X f) else if X f then 0 else 1) := by
  classical
  rw [Finset.prod_insert (Finset.notMem_erase _ _)]
  simp only [↓reduceIte]
  by_cases hkeep : e ∈ retained H X
  · have hx := (Finset.mem_filter.mp hkeep).2.1
    have hall := (Finset.mem_filter.mp hkeep).2.2
    rw [ite_eq_left hkeep]
    have hprod : (∏ f ∈ (incident H e).erase e,
        if f = e then Selector.bit (X f) else if X f then (0 : ℝ) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro f hf
      simp [(Finset.mem_erase.mp hf).1, hall f hf]
    rw [hprod]
    simp [hx, Selector.bit]
  · rw [ite_eq_right hkeep]
    by_cases hx : X e = true
    · have hnot : ¬∀ f ∈ (incident H e).erase e, X f = false := by
        intro hall
        exact hkeep (Finset.mem_filter.mpr ⟨he, hx, hall⟩)
      push Not at hnot
      obtain ⟨f, hf, hxf⟩ := hnot
      have hz : (∏ f ∈ (incident H e).erase e,
          if f = e then Selector.bit (X f) else if X f then (0 : ℝ) else 1) = 0 := by
        apply Finset.prod_eq_zero hf
        simp only [(Finset.mem_erase.mp hf).1, ↓reduceIte]
        cases hval : X f <;> simp_all
      simp [hz]
    · simp [Selector.bit, hx]
theorem retained_count_expectation (H : Finset (Finset V)) (p : ℝ) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * ((retained H X).card : ℝ)) =
      ∑ e ∈ H, p * (1 - p) ^ ((incident H e).erase e).card := by
  classical
  have hcard (X : Finset V → Bool) :
      ((retained H X).card : ℝ) = ∑ e ∈ H, if e ∈ retained H X then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have hfilter : H.filter (fun e => e ∈ retained H X) = retained H X := by
      ext e
      simp [retained]
    simp [hfilter]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  simp_rw [isolated_indicator H _ e he]
  rw [product_moment (fun _ => p)
    (fun f b => if f = e then Selector.bit b else if b then 0 else 1),
    Finset.prod_insert (Finset.notMem_erase _ _)]
  simp only [↓reduceIte, Selector.bit, Bool.false_eq_true, mul_zero, mul_one, zero_add]
  congr 1
  calc
    _ = ∏ f ∈ (incident H e).erase e, (1 - p) := by
      apply Finset.prod_congr rfl
      intro f hf
      simp [(Finset.mem_erase.mp hf).1]
    _ = _ := Finset.prod_const _
omit [Fintype V] in
theorem incident_card_le_rank_degree (H : Finset (Finset V)) (e : Finset V)
    (r : ℕ) (D : ℝ) (hD : 0 ≤ D) (he : e.card ≤ r)
    (hdegree : ∀ v, (degree H v : ℝ) ≤ D) :
    ((incident H e).card : ℝ) ≤ r * D := by
  classical
  have hunion : incident H e = e.biUnion (fun v => H.filter (fun f => v ∈ f)) := by
    ext f
    simp only [incident, Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty,
      Finset.mem_inter]
    aesop
  have hcard : (incident H e).card ≤ ∑ v ∈ e, degree H v := by
    rw [hunion]
    exact Finset.card_biUnion_le
  calc
    ((incident H e).card : ℝ) ≤ ∑ v ∈ e, (degree H v : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ v ∈ e, D := Finset.sum_le_sum (fun v _ => hdegree v)
    _ = (e.card : ℝ) * D := by simp
    _ ≤ r * D := mul_le_mul_of_nonneg_right (by exact_mod_cast he) hD
theorem retained_count_expectation_lower (H : Finset (Finset V)) (p D : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D)
    (hrank : ∀ e ∈ H, e.card ≤ r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D) :
    p * (1 - p * (r * D)) * H.card ≤
      ∑ X, CliqueSampling.weight (fun _ => p) X * ((retained H X).card : ℝ) := by
  rw [retained_count_expectation]
  calc
    _ = ∑ e ∈ H, p * (1 - p * (r * D)) := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e he
      have hbound := incident_card_le_rank_degree H e r D hD (hrank e he) hdegree
      have herase : (((incident H e).erase e).card : ℝ) ≤ (incident H e).card := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset e (incident H e))
      have hbern : 1 - (((incident H e).erase e).card : ℝ) * p ≤
          (1 - p) ^ ((incident H e).erase e).card := by
        have h := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p)
          ((incident H e).erase e).card
        convert h using 1
        ring
      have hmul := mul_le_mul_of_nonneg_left (herase.trans hbound) hp
      apply mul_le_mul_of_nonneg_left _ hp
      nlinarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleDegrees
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def blockers (H : Finset (Finset V)) (v : V) (e : Finset V) : Finset (Finset V) :=
  incident H e \ incident H {v}
def prospectiveDegree (H : Finset (Finset V)) (X : Finset V → Bool) (v : V) : ℝ :=
  ∑ e ∈ H, if v ∈ e then (if ∀ f ∈ blockers H v e, X f = false then 1 else 0) else 0
theorem residual_degree_eq_survival_mul (H : Finset (Finset V))
    (X : Finset V → Bool) (v : V) :
    (degree (residual H X) v : ℝ) = untouched H X {v} * prospectiveDegree H X v := by
  classical
  have hsubset (e : Finset V) (hv : v ∈ e) : incident H {v} ⊆ incident H e := by
    intro f hf
    rw [incident_singleton] at hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
      ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hf).2, hv⟩⟩⟩
  have hsplit (e : Finset V) (hv : v ∈ e) :
      (∀ f ∈ incident H e, X f = false) ↔
      (∀ f ∈ incident H {v}, X f = false) ∧ (∀ f ∈ blockers H v e, X f = false) := by
    constructor
    · intro h
      exact ⟨fun f hf => h f (hsubset e hv hf), fun f hf => h f (Finset.mem_sdiff.mp hf).1⟩
    · rintro ⟨hstar, hblock⟩ f hf
      by_cases hfv : f ∈ incident H {v}
      · exact hstar f hfv
      · exact hblock f (Finset.mem_sdiff.mpr ⟨hf, hfv⟩)
  simp only [degree, residual, Finset.filter_filter, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, prospectiveDegree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : v ∈ e
  · simp only [hv, and_true, ↓reduceIte, hsplit e hv, untouched]
    split_ifs <;> norm_num <;> tauto
  · simp [hv]
theorem residual_codegree_le (H : Finset (Finset V)) (X : Finset V → Bool) (u v : V) :
    codegree (residual H X) u v ≤ codegree H u v := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
    (Finset.mem_filter.mp he).2⟩
omit [Fintype V] in
theorem blockers_eq_incident (H : Finset (Finset V)) (v : V) (e : Finset V) :
    blockers H v e = incident (H \ incident H {v}) e := by
  ext f
  simp only [blockers, incident, Finset.mem_sdiff, Finset.mem_filter]
  tauto
theorem prospectiveDegree_expectation (H : Finset (Finset V)) (p : ℝ) (v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) =
      ∑ e ∈ H, if v ∈ e then (1 - p) ^ (blockers H v e).card else 0 := by
  simp only [prospectiveDegree, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : v ∈ e
  · simp only [hv, ↓reduceIte, blockers_eq_incident]
    exact untouched_expectation_const (H \ incident H {v}) p e
  · simp [hv]
theorem residual_degree_expectation_factor (H : Finset (Finset V)) (p : ℝ) (v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * (degree (residual H X) v : ℝ)) =
      (1 - p) ^ degree H v *
        (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) := by
  rw [residual_degree_expectation, prospectiveDegree_expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : v ∈ e
  · simp only [hv, ↓reduceIte]
    have hsub : incident H {v} ⊆ incident H e := by
      intro f hf
      rw [incident_singleton] at hf
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hf).2, hv⟩⟩⟩
    have hcard : (incident H e).card = degree H v + (blockers H v e).card := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      simpa only [blockers, incident_singleton, degree, Nat.add_comm] using h.symm
    rw [hcard, pow_add]
  · simp [hv]
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleExposure
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem untouched_covariance_le (H : Finset (Finset V)) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (U W : Finset V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * (untouched H X U * untouched H X W)) -
      (1 - p) ^ (incident H U).card * (1 - p) ^ (incident H W).card ≤
        p * (incident H U ∩ incident H W).card := by
  simp_rw [untouched_mul]
  rw [untouched_expectation_const, incident_union, ← pow_add,
    ← Finset.card_union_add_card_inter, pow_add]
  have hbase : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow : (1 - p) ^ (incident H U ∪ incident H W).card ≤ 1 :=
    pow_le_one₀ hbase (by linarith)
  have hcode : (1 - p) ^ (incident H U ∩ incident H W).card ≤ 1 :=
    pow_le_one₀ hbase (by linarith)
  have hbern : 1 - ((incident H U ∩ incident H W).card : ℝ) * p ≤
      (1 - p) ^ (incident H U ∩ incident H W).card := by
    have h := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p)
      (incident H U ∩ incident H W).card
    convert h using 1
    ring
  have hmul := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hcode)
  nlinarith
theorem exposure_variance_le {I : Type*} [DecidableEq I]
    (H : Finset (Finset V)) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (P : Finset I) (A : I → Finset V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      ((∑ i ∈ P, untouched H X (A i)) - ∑ i ∈ P, (1 - p) ^ (incident H (A i)).card) ^ 2) ≤
      p * ∑ i ∈ P, ∑ j ∈ P, ((incident H (A i) ∩ incident H (A j)).card : ℝ) := by
  have hmean (i : I) := untouched_expectation_const H p (A i)
  have hcov (i j : I) :
      (∑ X, CliqueSampling.weight (fun _ => p) X *
        ((untouched H X (A i) - (1 - p) ^ (incident H (A i)).card) *
          (untouched H X (A j) - (1 - p) ^ (incident H (A j)).card))) =
      (∑ X, CliqueSampling.weight (fun _ => p) X * (untouched H X (A i) * untouched H X (A j))) -
        (1 - p) ^ (incident H (A i)).card * (1 - p) ^ (incident H (A j)).card := by
    have hterm (X : Finset V → Bool) :
        CliqueSampling.weight (fun _ => p) X *
          ((untouched H X (A i) - (1 - p) ^ (incident H (A i)).card) *
            (untouched H X (A j) - (1 - p) ^ (incident H (A j)).card)) =
        CliqueSampling.weight (fun _ => p) X * (untouched H X (A i) * untouched H X (A j)) -
          (CliqueSampling.weight (fun _ => p) X * untouched H X (A i)) *
            (1 - p) ^ (incident H (A j)).card -
          (CliqueSampling.weight (fun _ => p) X * untouched H X (A j)) *
            (1 - p) ^ (incident H (A i)).card +
          CliqueSampling.weight (fun _ => p) X *
            ((1 - p) ^ (incident H (A i)).card * (1 - p) ^ (incident H (A j)).card) := by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.sum_mul, hmean, CliqueSampling.bernoulli_total, one_mul]
    ring
  have hexpand (X : Finset V → Bool) :
      ((∑ i ∈ P, untouched H X (A i)) - ∑ i ∈ P, (1 - p) ^ (incident H (A i)).card) ^ 2 =
      ∑ i ∈ P, ∑ j ∈ P,
        (untouched H X (A i) - (1 - p) ^ (incident H (A i)).card) *
        (untouched H X (A j) - (1 - p) ^ (incident H (A j)).card) := by
    simp only [← Finset.sum_sub_distrib, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [hcov]
  exact untouched_covariance_le H p hp hp1 (A i) (A j)
theorem prospectiveDegree_variance_le (H : Finset (Finset V)) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      (prospectiveDegree H X v -
        ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card) ^ 2) ≤
      p * ∑ e ∈ H.filter (fun e => v ∈ e), ∑ f ∈ H.filter (fun f => v ∈ f),
        ((blockers H v e ∩ blockers H v f).card : ℝ) := by
  have h := exposure_variance_le (H \ incident H {v}) p hp hp1 (H.filter (fun e => v ∈ e)) id
  have hsum (X : Finset V → Bool) :
      (∑ e ∈ H.filter (fun e => v ∈ e), untouched (H \ incident H {v}) X e) =
        prospectiveDegree H X v := by
    simp only [Finset.sum_filter, prospectiveDegree, untouched, blockers_eq_incident]
  simp only [id_eq, ← blockers_eq_incident, hsum] at h
  exact h
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleDegreeBounds
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem blocker_column_bound (H : Finset (Finset V)) (v : V) (f : Finset V)
    (r : ℕ) (c : ℝ) (hc : 0 ≤ c) (hrank : ∀ e ∈ H, e.card ≤ r)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) :
    ((H.filter (fun e => v ∈ e ∧ f ∈ blockers H v e)).card : ℝ) ≤ r * c := by
  classical
  by_cases hf : f ∈ H
  · by_cases hv : v ∈ f
    · have hempty : H.filter (fun e => v ∈ e ∧ f ∈ blockers H v e) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        have hnot := (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2).2
        exact hnot (by rw [incident_singleton]; exact Finset.mem_filter.mpr ⟨hf, hv⟩)
      simp [hempty, mul_nonneg (Nat.cast_nonneg r) hc]
    · have hsub : H.filter (fun e => v ∈ e ∧ f ∈ blockers H v e) ⊆
          f.biUnion (fun u => H.filter (fun e => v ∈ e ∧ u ∈ e)) := by
        intro e he
        obtain ⟨heH, hve, hblock⟩ := Finset.mem_filter.mp he
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hblock).1).2
        obtain ⟨huf, hue⟩ := Finset.mem_inter.mp hu
        exact Finset.mem_biUnion.mpr ⟨u, huf, Finset.mem_filter.mpr ⟨heH, hve, hue⟩⟩
      have hcard : (H.filter (fun e => v ∈ e ∧ f ∈ blockers H v e)).card ≤
          ∑ u ∈ f, codegree H v u :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc
        _ ≤ ∑ u ∈ f, (codegree H v u : ℝ) := by exact_mod_cast hcard
        _ ≤ ∑ u ∈ f, c := Finset.sum_le_sum (fun u hu => hcodegree v u (by intro h; subst u; exact hv hu))
        _ = (f.card : ℝ) * c := by simp
        _ ≤ r * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hrank f hf) hc
  · have hempty : H.filter (fun e => v ∈ e ∧ f ∈ blockers H v e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      exact hf (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2.2).1).1
    simp [hempty, mul_nonneg (Nat.cast_nonneg r) hc]
private theorem intersection_sum_bound {I A : Type*} [DecidableEq I] [DecidableEq A]
    (P : Finset I) (B : I → Finset A) (L M : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i ∈ P, ((B i).card : ℝ) ≤ M)
    (hcol : ∀ a, ((P.filter (fun i => a ∈ B i)).card : ℝ) ≤ L) :
    (∑ i ∈ P, ∑ j ∈ P, ((B i ∩ B j).card : ℝ)) ≤ L * M * P.card := by
  have hinner (i : I) (hi : i ∈ P) : (∑ j ∈ P, ((B i ∩ B j).card : ℝ)) ≤ L * M := by
    have hcard (j : I) : ((B i ∩ B j).card : ℝ) =
        ∑ a ∈ B i, if a ∈ B j then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      simp
    simp_rw [hcard]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ a ∈ B i, L := by
        apply Finset.sum_le_sum
        intro a _
        simpa only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcol a
      _ = L * (B i).card := by simp [mul_comm]
      _ ≤ L * M := mul_le_mul_of_nonneg_left (hrow i hi) hL
  calc
    _ ≤ ∑ i ∈ P, L * M := Finset.sum_le_sum hinner
    _ = _ := by simp [mul_comm]
theorem prospectiveDegree_variance_le_parameters (H : Finset (Finset V)) (p D c : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hrank : ∀ e ∈ H, e.card ≤ r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) (v : V) :
    (∑ X, CliqueSampling.weight (fun _ => p) X *
      (prospectiveDegree H X v -
        ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card) ^ 2) ≤
      p * (r * c) * (r * D) * degree H v := by
  have hoverlap := intersection_sum_bound (H.filter (fun e => v ∈ e)) (blockers H v)
    (r * c) (r * D) (mul_nonneg (Nat.cast_nonneg _) hc) ?_ ?_
  · have h := (prospectiveDegree_variance_le H p hp hp1 v).trans
      (mul_le_mul_of_nonneg_left hoverlap hp)
    simpa only [degree, mul_assoc] using h
  · intro e he
    have hsub : blockers H v e ⊆ incident H e := Finset.sdiff_subset
    have hcast : ((blockers H v e).card : ℝ) ≤ (incident H e).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcast.trans (incident_card_le_rank_degree H e r D hD
      (hrank e (Finset.mem_filter.mp he).1) hdegree)
  · intro f
    simpa only [Finset.filter_filter] using blocker_column_bound H v f r c hc hrank hcodegree
theorem prospectiveDegree_deviation_mass (H : Finset (Finset V)) (p D c t : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hrank : ∀ e ∈ H, e.card ≤ r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) (v : V) :
    t ^ 2 * (∑ X, if t ≤ |prospectiveDegree H X v -
      ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card| then
      CliqueSampling.weight (fun _ => p) X else 0) ≤
      p * (r * c) * (r * D) * degree H v := by
  classical
  calc
    _ ≤ ∑ X, CliqueSampling.weight (fun _ => p) X *
        (prospectiveDegree H X v -
          ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro X _
      have hw := CliqueSampling.weight_nonneg (fun _ : Finset V => p) (fun _ => ⟨hp, hp1⟩) X
      split_ifs with h
      · have hs : t ^ 2 ≤ (prospectiveDegree H X v -
            ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card) ^ 2 := by
          nlinarith [sq_abs (prospectiveDegree H X v -
            ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card)]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hs hw
      · simp only [mul_zero]
        exact mul_nonneg hw (sq_nonneg _)
    _ ≤ _ := prospectiveDegree_variance_le_parameters H p D c r hp hp1 hD hc hrank hdegree hcodegree v
theorem expected_bad_degree_count (H : Finset (Finset V)) (p D c t : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hrank : ∀ e ∈ H, e.card ≤ r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) :
    t ^ 2 * (∑ X, CliqueSampling.weight (fun _ => p) X *
      ((Finset.univ.filter (fun v => t ≤ |prospectiveDegree H X v -
        ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card|)).card : ℝ)) ≤
      p * (r * c) * (r * D) * D * Fintype.card V := by
  classical
  have hindicator (X : Finset V → Bool) :
      ((Finset.univ.filter (fun v => t ≤ |prospectiveDegree H X v -
        ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card|)).card : ℝ) =
      ∑ v : V, if t ≤ |prospectiveDegree H X v -
        ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card| then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hcoef : 0 ≤ p * (r * c) * (r * D) := by positivity
  simp_rw [hindicator, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ v : V, p * (r * c) * (r * D) * degree H v := by
      apply Finset.sum_le_sum
      intro v _
      have h := prospectiveDegree_deviation_mass H p D c t r hp hp1 hD hc ht hrank hdegree hcodegree v
      simpa only [Finset.mul_sum, mul_ite, mul_one, mul_zero] using h
    _ ≤ ∑ v : V, p * (r * c) * (r * D) * D :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hdegree v) hcoef)
    _ = _ := by simp [mul_comm]
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleMeans
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
theorem sum_card_le_union_add_overlap {I A : Type*} [DecidableEq I] [DecidableEq A]
    (P : Finset I) (B : I → Finset A) (c : ℝ) (hc : 0 ≤ c)
    (hpair : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ((B i ∩ B j).card : ℝ) ≤ c) :
    (∑ i ∈ P, ((B i).card : ℝ)) ≤ ((P.biUnion B).card : ℝ) + P.card ^ 2 * c := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have hpairs : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ((B i ∩ B j).card : ℝ) ≤ c :=
      fun i hi j hj hij => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hprior := ih hpairs
    have hinter : B a ∩ P.biUnion B = P.biUnion (fun i => B a ∩ B i) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      aesop
    have hinter_bound : ((B a ∩ P.biUnion B).card : ℝ) ≤ P.card * c := by
      calc
        _ ≤ ∑ i ∈ P, ((B a ∩ B i).card : ℝ) := by
          rw [hinter]
          exact_mod_cast (Finset.card_biUnion_le (s := P) (t := fun i => B a ∩ B i))
        _ ≤ ∑ i ∈ P, c := Finset.sum_le_sum (fun i hi =>
          hpair a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
            (by intro h; subst i; exact ha hi))
        _ = _ := by simp
    have hcard : ((B a ∪ P.biUnion B).card : ℝ) + ((B a ∩ P.biUnion B).card : ℝ) =
        ((B a).card : ℝ) + ((P.biUnion B).card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter (B a) (P.biUnion B)
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hk : 0 ≤ (P.card : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
    nlinarith
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem blockers_eq_union_stars (H : Finset (Finset V)) (v : V) (e : Finset V) :
    blockers H v e = (e.erase v).biUnion (fun u => incident H {u} \ incident H {v}) := by
  simp only [blockers, incident_singleton]
  ext f
  simp only [incident, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hfH, u, hu⟩, hnot⟩
    obtain ⟨huf, hue⟩ := Finset.mem_inter.mp hu
    have hvf : v ∉ f := by intro hv; exact hnot ⟨hfH, hv⟩
    exact ⟨u, ⟨by intro h; subst u; exact hvf huf, hue⟩, ⟨hfH, huf⟩, hnot⟩
  · rintro ⟨u, ⟨_, hue⟩, ⟨hfH, huf⟩, hnot⟩
    exact ⟨⟨hfH, u, Finset.mem_inter.mpr ⟨huf, hue⟩⟩, hnot⟩
omit [Fintype V] in
private theorem star_inter_card (H : Finset (Finset V)) (u v : V) :
    (incident H {u} ∩ incident H {v}).card = codegree H u v := by
  congr 1
  ext f
  simp only [incident_singleton, Finset.mem_inter, Finset.mem_filter]
  tauto
omit [Fintype V] in
theorem blockers_card_bounds (H : Finset (Finset V)) (v : V) (e : Finset V)
    (L D c : ℝ) (hc : 0 ≤ c)
    (hdegree : ∀ u ∈ e.erase v, L ≤ (degree H u : ℝ) ∧ (degree H u : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) :
    ((e.erase v).card : ℝ) * (L - c) - (e.erase v).card ^ 2 * c ≤ (blockers H v e).card ∧
      ((blockers H v e).card : ℝ) ≤ (e.erase v).card * D := by
  classical
  let B (u : V) := incident H {u} \ incident H {v}
  have hrow (u : V) (hu : u ∈ e.erase v) : L - c ≤ ((B u).card : ℝ) ∧ ((B u).card : ℝ) ≤ D := by
    have hcount : ((B u).card : ℝ) + (codegree H u v : ℝ) = degree H u := by
      have h := Finset.card_sdiff_add_card_inter (incident H {u}) (incident H {v})
      rw [star_inter_card] at h
      have hnat : (B u).card + codegree H u v = degree H u := by
        simpa only [B, degree, incident_singleton] using h
      exact_mod_cast hnat
    have hcode := hcodegree u v (Finset.mem_erase.mp hu).1
    have hdeg := hdegree u hu
    have hnonneg : 0 ≤ (codegree H u v : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hpair : ∀ u ∈ e.erase v, ∀ w ∈ e.erase v, u ≠ w → ((B u ∩ B w).card : ℝ) ≤ c := by
    intro u _ w _ huw
    have hsub : B u ∩ B w ⊆ incident H {u} ∩ incident H {w} := by
      intro f hf
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hf).1).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hf).2).1⟩
    have hcount := Finset.card_le_card hsub
    rw [star_inter_card] at hcount
    have hcast : ((B u ∩ B w).card : ℝ) ≤ codegree H u w := by exact_mod_cast hcount
    exact hcast.trans (hcodegree u w huw)
  have hlow := sum_card_le_union_add_overlap (e.erase v) B c hc hpair
  have hsumlow : ((e.erase v).card : ℝ) * (L - c) ≤ ∑ u ∈ e.erase v, ((B u).card : ℝ) := by
    calc
      _ = ∑ u ∈ e.erase v, (L - c) := by simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum (fun u hu => (hrow u hu).1)
  have hunion : (e.erase v).biUnion B = blockers H v e := (blockers_eq_union_stars H v e).symm
  rw [hunion] at hlow
  refine ⟨by linarith, ?_⟩
  calc
    ((blockers H v e).card : ℝ) ≤ ∑ u ∈ e.erase v, ((B u).card : ℝ) := by
      rw [← hunion]
      exact_mod_cast (Finset.card_biUnion_le (s := e.erase v) (t := B))
    _ ≤ ∑ u ∈ e.erase v, D := Finset.sum_le_sum (fun u hu => (hrow u hu).2)
    _ = _ := by simp
theorem survival_power_bounds (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k ∧
      (1 - p) ^ k ≤ 1 - (k : ℝ) * p + (k : ℝ) ^ 2 * p ^ 2 := by
  constructor
  · have h := one_add_mul_le_pow (a := -p) (by linarith : -2 ≤ -p) k
    convert h using 1
    ring
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hp1)
      have hthird : 0 ≤ (k : ℝ) ^ 2 * p ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hp _)
      have hsecond : 0 ≤ ((k : ℝ) + 1) * p ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      nlinarith
theorem prospectiveDegree_mean_bounds (H : Finset (Finset V)) (p L D c : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 ≤ c)
    (huniform : ∀ e ∈ H, e.card = r)
    (hdegree : ∀ u, L ≤ (degree H u : ℝ) ∧ (degree H u : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) (v : V) :
    (degree H v : ℝ) * (1 - p * ((r - 1 : ℕ) * D)) ≤
        (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) ∧
      (∑ X, CliqueSampling.weight (fun _ => p) X * prospectiveDegree H X v) ≤
        (degree H v : ℝ) * (1 - p * ((r - 1 : ℕ) * (L - c) - (r - 1 : ℕ) ^ 2 * c) +
          ((r - 1 : ℕ) * D) ^ 2 * p ^ 2) := by
  classical
  rw [prospectiveDegree_expectation, ← Finset.sum_filter]
  have hterm (e : Finset V) (he : e ∈ H.filter (fun e => v ∈ e)) :
      1 - p * ((r - 1 : ℕ) * D) ≤ (1 - p) ^ (blockers H v e).card ∧
      (1 - p) ^ (blockers H v e).card ≤
        1 - p * ((r - 1 : ℕ) * (L - c) - (r - 1 : ℕ) ^ 2 * c) +
          ((r - 1 : ℕ) * D) ^ 2 * p ^ 2 := by
    obtain ⟨heH, hev⟩ := Finset.mem_filter.mp he
    have hk : (e.erase v).card = r - 1 := by
      rw [Finset.card_erase_of_mem hev, huniform e heH]
    have hb := blockers_card_bounds H v e L D c hc (fun u _ => hdegree u) hcodegree
    rw [hk] at hb
    have hpow := survival_power_bounds p hp hp1 (blockers H v e).card
    have hmulhi := mul_le_mul_of_nonneg_left hb.2 hp
    have hmullow := mul_le_mul_of_nonneg_left hb.1 hp
    have hsq : ((blockers H v e).card : ℝ) ^ 2 ≤ ((r - 1 : ℕ) * D) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (blockers H v e).card from Nat.cast_nonneg _]
    have hsqp := mul_le_mul_of_nonneg_right hsq (sq_nonneg p)
    constructor <;> nlinarith
  constructor
  · calc
      _ = ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p * ((r - 1 : ℕ) * D)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, degree]
      _ ≤ _ := Finset.sum_le_sum (fun e he => (hterm e he).1)
  · calc
      _ ≤ ∑ e ∈ H.filter (fun e => v ∈ e),
          (1 - p * ((r - 1 : ℕ) * (L - c) - (r - 1 : ℕ) ^ 2 * c) +
            ((r - 1 : ℕ) * D) ^ 2 * p ^ 2) := Finset.sum_le_sum (fun e he => (hterm e he).2)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, degree]
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleWaste
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def survivors (H : Finset (Finset V)) (X : Finset V → Bool) (U : Finset V) : Finset V :=
  U.filter (fun v => ∀ e ∈ incident H {v}, X e = false)
def covered (H : Finset (Finset V)) (X : Finset V → Bool) : Finset V :=
  (retained H X).biUnion id
def wasted (H : Finset (Finset V)) (X : Finset V → Bool) (U : Finset V) : Finset V :=
  U \ (survivors H X U ∪ covered H X)
theorem survivors_disjoint_covered (H : Finset (Finset V)) (X : Finset V → Bool) (U : Finset V) :
    Disjoint (survivors H X U) (covered H X) := by
  apply Finset.disjoint_left.mpr
  intro v hv hc
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hc
  have hinc : e ∈ incident H {v} := by
    rw [incident_singleton]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, hve⟩
  have hfalse := (Finset.mem_filter.mp hv).2 e hinc
  have htrue := (Finset.mem_filter.mp he).2.1
  simp_all
theorem covered_card (H : Finset (Finset V)) (X : Finset V → Bool) (r : ℕ)
    (huniform : ∀ e ∈ H, e.card = r) :
    (covered H X).card = r * (retained H X).card := by
  rw [covered, Finset.card_biUnion (retained_pairwise_disjoint H X)]
  calc
    _ = ∑ e ∈ retained H X, r := Finset.sum_congr rfl
      (fun e he => huniform e (Finset.mem_filter.mp he).1)
    _ = _ := by simp [Nat.mul_comm]
theorem round_vertex_accounting (H : Finset (Finset V)) (X : Finset V → Bool)
    (U : Finset V) (r : ℕ) (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r) :
    (survivors H X U).card + r * (retained H X).card + (wasted H X U).card = U.card := by
  have hsub : survivors H X U ∪ covered H X ⊆ U := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_filter.mp hv).1
    · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
      exact hsupport e (Finset.mem_filter.mp he).1 hve
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint (survivors_disjoint_covered H X U),
    covered_card H X r huniform] at h
  simpa only [wasted, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
theorem sum_degrees (H : Finset (Finset V)) (r : ℕ) (huniform : ∀ e ∈ H, e.card = r) :
    (∑ v : V, degree H v) = r * H.card := by
  have hterm (v : V) : degree H v = ∑ e ∈ H, if v ∈ e then 1 else 0 := by
    simp only [degree, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ H, e.card := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ e ∈ H, r := Finset.sum_congr rfl (fun e he => huniform e he)
    _ = _ := by simp [Nat.mul_comm]
theorem expected_waste_bound (H : Finset (Finset V)) (p D : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D)
    (huniform : ∀ e ∈ H, e.card = r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D) :
    (∑ X, CliqueSampling.weight (fun _ => p) X * ((wasted H X Finset.univ).card : ℝ)) ≤
      p ^ 2 * r ^ 2 * D * H.card := by
  have haccount (X : Finset V → Bool) :
      ((wasted H X Finset.univ).card : ℝ) =
        Fintype.card V - survivorCount H X - r * ((retained H X).card : ℝ) := by
    have h := round_vertex_accounting H X Finset.univ r (fun _ _ => Finset.subset_univ _) huniform
    have hreal : ((survivors H X Finset.univ).card : ℝ) + r * ((retained H X).card : ℝ) +
        ((wasted H X Finset.univ).card : ℝ) = Fintype.card V := by exact_mod_cast h
    rw [survivorCount_eq_card]
    change ((wasted H X Finset.univ).card : ℝ) =
      Fintype.card V - ((survivors H X Finset.univ).card : ℝ) - r * ((retained H X).card : ℝ)
    linarith
  have hlive : (Fintype.card V : ℝ) - p * r * H.card ≤
      ∑ X, CliqueSampling.weight (fun _ => p) X * survivorCount H X := by
    rw [survivorCount_expectation]
    have h := Finset.sum_le_sum (fun (v : V) (_ : v ∈ Finset.univ) =>
      (survival_power_bounds p hp hp1 (degree H v)).1)
    have hdeg : (∑ v : V, (degree H v : ℝ)) = r * (H.card : ℝ) := by
      exact_mod_cast sum_degrees H r huniform
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, hdeg] at h
    nlinarith
  have hmatch := retained_count_expectation_lower H p D r hp hp1 hD
    (fun e he => (huniform e he).le) hdegree
  have hmatchmul := mul_le_mul_of_nonneg_left hmatch (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  simp_rw [haccount, mul_sub]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, CliqueSampling.bernoulli_total, one_mul]
  have hfactor : (∑ X, CliqueSampling.weight (fun _ : Finset V => p) X *
      ((r : ℝ) * ((retained H X).card : ℝ))) =
      r * ∑ X, CliqueSampling.weight (fun _ : Finset V => p) X * ((retained H X).card : ℝ) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    ring
  rw [hfactor]
  nlinarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleGoodRound
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def badDegrees (H : Finset (Finset V)) (X : Finset V → Bool) (p t : ℝ) : Finset V :=
  Finset.univ.filter (fun v => t ≤ |prospectiveDegree H X v -
    ∑ e ∈ H.filter (fun e => v ∈ e), (1 - p) ^ (blockers H v e).card|)
theorem exists_good_round (H : Finset (Finset V)) (p D c t s A B : ℝ) (r : ℕ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (ht : 0 < t) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (huniform : ∀ e ∈ H, e.card = r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c)
    (hbudget : p * Fintype.card V * (D + Fintype.card V * c) / s ^ 2 +
      (p * (r * c) * (r * D) * D * Fintype.card V / t ^ 2) / B +
      (p ^ 2 * r ^ 2 * D * H.card) / A < 1) :
    ∃ X : Finset V → Bool,
      |survivorCount H X - ∑ v, (1 - p) ^ degree H v| < s ∧
      ((badDegrees H X p t).card : ℝ) < B ∧
      ((wasted H X Finset.univ).card : ℝ) < A := by
  classical
  let Z (X : Finset V → Bool) : ℝ :=
    (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 / s ^ 2 +
      ((badDegrees H X p t).card : ℝ) / B + ((wasted H X Finset.univ).card : ℝ) / A
  have hlive := survivorCount_variance_le_degree_codegree H p D c hp hp1 hc hdegree hcodegree
  have hbad := expected_bad_degree_count H p D c t r hp hp1 hD hc ht.le
    (fun e he => (huniform e he).le) hdegree hcodegree
  have hwaste := expected_waste_bound H p D r hp hp1 hD huniform hdegree
  have hbad' : (∑ X, CliqueSampling.weight (fun _ => p) X * ((badDegrees H X p t).card : ℝ)) ≤
      p * (r * c) * (r * D) * D * Fintype.card V / t ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    simpa only [badDegrees, mul_comm (t ^ 2)] using hbad
  have hEZ : (∑ X, CliqueSampling.weight (fun _ => p) X * Z X) < 1 := by
    have hl := div_le_div_of_nonneg_right hlive (sq_nonneg s)
    have hb := div_le_div_of_nonneg_right hbad' hB.le
    have hw := div_le_div_of_nonneg_right hwaste hA.le
    have hexpand : (∑ X, CliqueSampling.weight (fun _ => p) X * Z X) =
        (∑ X, CliqueSampling.weight (fun _ => p) X *
          (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2) / s ^ 2 +
        (∑ X, CliqueSampling.weight (fun _ => p) X * ((badDegrees H X p t).card : ℝ)) / B +
        (∑ X, CliqueSampling.weight (fun _ => p) X * ((wasted H X Finset.univ).card : ℝ)) / A := by
      simp only [Z, mul_add, mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hexpand]
    linarith
  have hexists : ∃ X, Z X < 1 := by
    by_contra h
    push Not at h
    have hsum : 1 ≤ ∑ X, CliqueSampling.weight (fun _ => p) X * Z X := by
      calc
        1 = ∑ X : Finset V → Bool, CliqueSampling.weight (fun _ => p) X :=
          (CliqueSampling.bernoulli_total (fun _ => p)).symm
        _ ≤ _ := Finset.sum_le_sum (fun X _ => by
          have hw := CliqueSampling.weight_nonneg (fun _ : Finset V => p) (fun _ => ⟨hp, hp1⟩) X
          simpa using mul_le_mul_of_nonneg_left (h X) hw)
    linarith
  obtain ⟨X, hX⟩ := hexists
  have h0 : 0 ≤ (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 / s ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1 : 0 ≤ ((badDegrees H X p t).card : ℝ) / B := div_nonneg (Nat.cast_nonneg _) hB.le
  have h2 : 0 ≤ ((wasted H X Finset.univ).card : ℝ) / A := div_nonneg (Nat.cast_nonneg _) hA.le
  change _ + _ + _ < 1 at hX
  refine ⟨X, ?_, ?_, ?_⟩
  · have hsq : (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 < s ^ 2 := by
      have hratio : (survivorCount H X - ∑ v, (1 - p) ^ degree H v) ^ 2 / s ^ 2 < 1 := by linarith
      exact (div_lt_one (sq_pos_of_pos hs)).mp hratio
    nlinarith [sq_abs (survivorCount H X - ∑ v, (1 - p) ^ degree H v),
      abs_nonneg (survivorCount H X - ∑ v, (1 - p) ^ degree H v)]
  · exact (div_lt_one hB).mp (by linarith)
  · exact (div_lt_one hA).mp (by linarith)
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleExceptions
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def removeVertices (H : Finset (Finset V)) (W : Finset V) : Finset (Finset V) :=
  H.filter (fun e => Disjoint e W)
omit [Fintype V] in
theorem removeVertices_edge_loss (H : Finset (Finset V)) (W : Finset V) :
    H.card - (removeVertices H W).card ≤ ∑ v ∈ W, degree H v := by
  classical
  have hremove : H \ removeVertices H W = incident H W := by
    ext e
    simp only [removeVertices, incident, Finset.mem_sdiff, Finset.mem_filter]
    rw [← Finset.not_disjoint_iff_nonempty_inter]
    tauto
  have hunion : incident H W = W.biUnion (fun v => H.filter (fun e => v ∈ e)) := by
    ext e
    simp only [incident, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter, Finset.mem_biUnion]
    aesop
  have hsub : removeVertices H W ⊆ H := Finset.filter_subset _ H
  rw [← Finset.card_sdiff_of_subset hsub, hremove, hunion]
  exact Finset.card_biUnion_le
omit [Fintype V] in
theorem removeVertices_degree_le (H : Finset (Finset V)) (W : Finset V) (v : V) :
    degree (removeVertices H W) v ≤ degree H v := by
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
    (Finset.mem_filter.mp he).2⟩
omit [Fintype V] in
theorem removeVertices_degree_loss (H : Finset (Finset V)) (W : Finset V) (v : V) :
    degree H v - degree (removeVertices H W) v ≤ ∑ u ∈ W, codegree H v u := by
  classical
  have hsub : (removeVertices H W).filter (fun e => v ∈ e) ⊆ H.filter (fun e => v ∈ e) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1,
      (Finset.mem_filter.mp he).2⟩
  have hcover : H.filter (fun e => v ∈ e) \ (removeVertices H W).filter (fun e => v ∈ e) ⊆
      W.biUnion (fun u => H.filter (fun e => v ∈ e ∧ u ∈ e)) := by
    intro e he
    obtain ⟨heH, hev⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1
    have hn : ¬Disjoint e W := by
      intro h
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨heH, h⟩, hev⟩)
    obtain ⟨u, hu⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hn
    obtain ⟨hue, huW⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_biUnion.mpr ⟨u, huW, Finset.mem_filter.mpr ⟨heH, hev, hue⟩⟩
  change (H.filter (fun e => v ∈ e)).card - ((removeVertices H W).filter (fun e => v ∈ e)).card ≤ _
  rw [← Finset.card_sdiff_of_subset hsub]
  exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
theorem removeVertices_total_degree_loss (H : Finset (Finset V)) (W : Finset V)
    (r : ℕ) (D : ℝ) (huniform : ∀ e ∈ H, e.card = r)
    (hdegree : ∀ v, (degree H v : ℝ) ≤ D) :
    (∑ v : V, ((degree H v : ℝ) - degree (removeVertices H W) v)) ≤ r * D * W.card := by
  have huniform' : ∀ e ∈ removeVertices H W, e.card = r :=
    fun e he => huniform e (Finset.mem_filter.mp he).1
  have hsum : (∑ v : V, (degree H v : ℝ)) = r * (H.card : ℝ) := by
    exact_mod_cast sum_degrees H r huniform
  have hsum' : (∑ v : V, (degree (removeVertices H W) v : ℝ)) = r * ((removeVertices H W).card : ℝ) := by
    exact_mod_cast sum_degrees (removeVertices H W) r huniform'
  have hcard := removeVertices_edge_loss H W
  have hsubset : removeVertices H W ⊆ H := Finset.filter_subset _ _
  have hcast : (H.card : ℝ) - (removeVertices H W).card ≤ ∑ v ∈ W, (degree H v : ℝ) := by
    have hcast0 : ((H.card - (removeVertices H W).card : ℕ) : ℝ) ≤ ∑ v ∈ W, (degree H v : ℝ) := by
      exact_mod_cast hcard
    rwa [Nat.cast_sub (Finset.card_le_card hsubset)] at hcast0
  have hmax : (∑ v ∈ W, (degree H v : ℝ)) ≤ (W.card : ℝ) * D := by
    calc
      _ ≤ ∑ v ∈ W, D := Finset.sum_le_sum (fun v _ => hdegree v)
      _ = _ := by simp
  rw [Finset.sum_sub_distrib, hsum, hsum']
  have hmul := mul_le_mul_of_nonneg_left (hcast.trans hmax) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  nlinarith
def damaged (H : Finset (Finset V)) (W : Finset V) (a : ℝ) : Finset V :=
  Finset.univ.filter (fun v => a ≤ (degree H v : ℝ) - degree (removeVertices H W) v)
theorem damaged_count_bound (H : Finset (Finset V)) (W : Finset V) (a D : ℝ) (r : ℕ)
    (huniform : ∀ e ∈ H, e.card = r) (hdegree : ∀ v, (degree H v : ℝ) ≤ D) :
    a * (damaged H W a).card ≤ r * D * W.card := by
  classical
  have hnonneg (v : V) : 0 ≤ (degree H v : ℝ) - degree (removeVertices H W) v := by
    have h : (degree (removeVertices H W) v : ℝ) ≤ degree H v := by
      exact_mod_cast removeVertices_degree_le H W v
    linarith
  calc
    _ = ∑ v ∈ damaged H W a, a := by simp [mul_comm]
    _ ≤ ∑ v ∈ damaged H W a, ((degree H v : ℝ) - degree (removeVertices H W) v) :=
      Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v : V, ((degree H v : ℝ) - degree (removeVertices H W) v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun v _ _ => hnonneg v)
    _ ≤ _ := removeVertices_total_degree_loss H W r D huniform hdegree
theorem removeVertices_regular_outside_exceptions (H : Finset (Finset V))
    (U W : Finset V) (L D a : ℝ)
    (hsupport : ∀ e ∈ H, e ⊆ U)
    (hlower : ∀ v ∈ U, v ∉ W → L ≤ (degree H v : ℝ))
    (hupper : ∀ v, (degree H v : ℝ) ≤ D) :
    (∀ e ∈ removeVertices H W, e ⊆ U \ W) ∧
      ∀ v ∈ U \ W, v ∉ damaged H W a →
        L - a ≤ (degree (removeVertices H W) v : ℝ) ∧
          (degree (removeVertices H W) v : ℝ) ≤ D := by
  constructor
  · intro e he v hv
    obtain ⟨heH, heW⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨hsupport e heH hv, fun h => Finset.disjoint_left.mp heW hv h⟩
  · intro v hv hgood
    have hlow := hlower v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
    have hsmall : (degree H v : ℝ) - degree (removeVertices H W) v < a := by
      apply lt_of_not_ge
      intro h
      exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hmono : (degree (removeVertices H W) v : ℝ) ≤ degree H v := by
      exact_mod_cast removeVertices_degree_le H W v
    exact ⟨by linarith, hmono.trans (hupper v)⟩
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleRegularRound
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
def nextExceptions (H : Finset (Finset V)) (X : Finset V → Bool) (U W : Finset V)
    (p t a : ℝ) : Finset V :=
  survivors H X U ∩ (W ∪ damaged H W a ∪ badDegrees H X p t)
theorem nextExceptions_card_bound (H : Finset (Finset V)) (X : Finset V → Bool)
    (U W : Finset V) (p t a M : ℝ) (r : ℕ) (ha : 0 < a)
    (huniform : ∀ e ∈ H, e.card = r) (hdegree : ∀ v, (degree H v : ℝ) ≤ M) :
    ((nextExceptions H X U W p t a).card : ℝ) ≤
      W.card + r * M * W.card / a + (badDegrees H X p t).card := by
  have hdamage := damaged_count_bound H W a M r huniform hdegree
  have hdamage' : ((damaged H W a).card : ℝ) ≤ r * M * W.card / a := by
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_comm a] using hdamage
  have hcard : (nextExceptions H X U W p t a).card ≤
      W.card + (damaged H W a).card + (badDegrees H X p t).card := by
    exact (Finset.card_le_card Finset.inter_subset_right).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcast : ((nextExceptions H X U W p t a).card : ℝ) ≤
      W.card + (damaged H W a).card + (badDegrees H X p t).card := by exact_mod_cast hcard
  linarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleActive
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
private theorem sum_active (U : Finset V) (f : V → ℝ) (hf : ∀ v ∉ U, f v = 1) :
    (∑ v, f v) = (∑ v ∈ U, f v) + (Fintype.card V - (U.card : ℝ)) := by
  have hsplit : (∑ v, f v) = (∑ v ∈ U, f v) + ∑ v ∈ Finset.univ \ U, f v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  rw [hsplit]
  congr 1
  calc
    _ = ∑ v ∈ Finset.univ \ U, (1 : ℝ) := Finset.sum_congr rfl
      (fun v hv => hf v (Finset.mem_sdiff.mp hv).2)
    _ = _ := by
      have hcard : U.card ≤ Fintype.card V := by
        simpa using Finset.card_le_card (Finset.subset_univ U)
      simp [Finset.card_sdiff_of_subset (Finset.subset_univ U), Nat.cast_sub hcard]
omit [Fintype V] in
theorem incident_empty_outside_support (H : Finset (Finset V)) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) (v : V) (hv : v ∉ U) : incident H {v} = ∅ := by
  rw [incident_singleton]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  exact hv (hsupport e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
theorem survivorCount_active (H : Finset (Finset V)) (X : Finset V → Bool) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) :
    survivorCount H X = ((survivors H X U).card : ℝ) + (Fintype.card V - (U.card : ℝ)) := by
  have h := sum_active U (fun v => untouched H X {v}) (fun v hv => by
    simp [untouched, incident_empty_outside_support H U hsupport v hv])
  have hcount : (∑ v ∈ U, untouched H X {v}) = ((survivors H X U).card : ℝ) := by
    simp only [survivors, untouched, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> norm_num
  simpa only [survivorCount, hcount] using h
theorem survivor_mean_active (H : Finset (Finset V)) (p : ℝ) (U : Finset V)
    (hsupport : ∀ e ∈ H, e ⊆ U) :
    (∑ v, (1 - p) ^ degree H v) = (∑ v ∈ U, (1 - p) ^ degree H v) +
      (Fintype.card V - (U.card : ℝ)) := by
  apply sum_active
  intro v hv
  have h := incident_empty_outside_support H U hsupport v hv
  have hdegree : degree H v = 0 := by
    rw [incident_singleton] at h
    simp [degree, h]
  simp [hdegree]
theorem residual_supported_on_survivors (H : Finset (Finset V)) (X : Finset V → Bool)
    (U : Finset V) (hsupport : ∀ e ∈ H, e ⊆ U) :
    ∀ e ∈ residual H X, e ⊆ survivors H X U := by
  intro e he v hv
  obtain ⟨heH, havoid⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨hsupport e heH hv, ?_⟩
  intro f hf
  rw [incident_singleton] at hf
  exact havoid f (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
    ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hf).2, hv⟩⟩⟩)
omit [Fintype V] in
theorem active_survivor_mean_upper (H : Finset (Finset V)) (U W : Finset V)
    (p L M : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hdegree : ∀ v, (degree H v : ℝ) ≤ M)
    (hlower : ∀ v ∈ U, v ∉ W → L ≤ (degree H v : ℝ))
    (hfactor : 0 ≤ 1 - p * L + p ^ 2 * M ^ 2) :
    (∑ v ∈ U, (1 - p) ^ degree H v) ≤
      U.card * (1 - p * L + p ^ 2 * M ^ 2) + W.card := by
  classical
  have hterm (v : V) (hv : v ∈ U) :
      (1 - p) ^ degree H v ≤ (1 - p * L + p ^ 2 * M ^ 2) + (if v ∈ W then 1 else 0) := by
    by_cases hW : v ∈ W
    · simp only [hW, ↓reduceIte]
      have hpow : (1 - p) ^ degree H v ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
      linarith
    · simp only [hW, ↓reduceIte, add_zero]
      have hpow := (survival_power_bounds p hp hp1 (degree H v)).2
      have hlow := mul_le_mul_of_nonneg_left (hlower v hv hW) hp
      have hsq : (degree H v : ℝ) ^ 2 ≤ M ^ 2 := by
        nlinarith [hdegree v, show (0 : ℝ) ≤ degree H v from Nat.cast_nonneg _]
      have hsqmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg p)
      nlinarith
  have hcount : (∑ v ∈ U, if v ∈ W then (1 : ℝ) else 0) ≤ W.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simpa using (show ((U ∩ W).card : ℝ) ≤ W.card from by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleIteration
section
noncomputable section
namespace Erdos1017.HypergraphNibble
variable {V : Type*} [Fintype V] [DecidableEq V]
def matchingRounds (H : Finset (Finset V)) : List (Finset V → Bool) → Finset (Finset V)
  | [] => ∅
  | X :: xs => retained H X ∪ matchingRounds (residual H X) xs
def activeRounds (H : Finset (Finset V)) (U : Finset V) : List (Finset V → Bool) → Finset V
  | [] => U
  | X :: xs => activeRounds (residual H X) (survivors H X U) xs
def wasteRounds (H : Finset (Finset V)) (U : Finset V) : List (Finset V → Bool) → ℕ
  | [] => 0
  | X :: xs => (wasted H X U).card + wasteRounds (residual H X) (survivors H X U) xs
theorem matchingRounds_subset (H : Finset (Finset V)) (xs : List (Finset V → Bool)) :
    matchingRounds H xs ⊆ H := by
  induction xs generalizing H with
  | nil => simp [matchingRounds]
  | cons X xs ih =>
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (Finset.mem_filter.mp he).1
    · exact (Finset.mem_filter.mp (ih (residual H X) he)).1
theorem matchingRounds_pairwise_disjoint (H : Finset (Finset V)) (xs : List (Finset V → Bool)) :
    (matchingRounds H xs : Set (Finset V)).PairwiseDisjoint id := by
  induction xs generalizing H with
  | nil => simp [matchingRounds]
  | cons X xs ih =>
    intro e he f hf hef
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact retained_pairwise_disjoint H X he hf hef
    · exact retained_disjoint_residual H X e f he (matchingRounds_subset (residual H X) xs hf)
    · exact (retained_disjoint_residual H X f e hf (matchingRounds_subset (residual H X) xs he)).symm
    · exact ih (residual H X) he hf hef
theorem matchingRounds_accounting (H : Finset (Finset V)) (U : Finset V)
    (xs : List (Finset V → Bool)) (r : ℕ) (hr : 0 < r)
    (hsupport : ∀ e ∈ H, e ⊆ U) (huniform : ∀ e ∈ H, e.card = r) :
    r * (matchingRounds H xs).card + (activeRounds H U xs).card + wasteRounds H U xs = U.card := by
  induction xs generalizing H U with
  | nil => simp [matchingRounds, activeRounds, wasteRounds]
  | cons X xs ih =>
    have hsupport' := residual_supported_on_survivors H X U hsupport
    have huniform' : ∀ e ∈ residual H X, e.card = r :=
      fun e he => huniform e (Finset.mem_filter.mp he).1
    have hrest := ih (residual H X) (survivors H X U) hsupport' huniform'
    have hround := round_vertex_accounting H X U r hsupport huniform
    have hdisjoint : Disjoint (retained H X) (matchingRounds (residual H X) xs) := by
      apply Finset.disjoint_left.mpr
      intro e he hrest
      have hself := retained_disjoint_residual H X e e he
        (matchingRounds_subset (residual H X) xs hrest)
      have hempty : e = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun v hv => Finset.disjoint_left.mp hself hv hv)
      have hcard := huniform e (Finset.mem_filter.mp he).1
      simp [hempty] at hcard
      omega
    simp only [matchingRounds, activeRounds, wasteRounds, Finset.card_union_of_disjoint hdisjoint,
      Nat.mul_add]
    omega
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleSurvivalLimit
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped Topology
open Filter
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] in
theorem edge_exposure_rpow_bounds (H : Finset (Finset V)) (v : V) (e : Finset V)
    (p L D c : ℝ) (r : ℕ) (hp : 0 ≤ p) (hp1 : p < 1) (hc : 0 ≤ c)
    (hev : v ∈ e) (her : e.card = r)
    (hdegree : ∀ u ∈ e.erase v, L ≤ (degree H u : ℝ) ∧ (degree H u : ℝ) ≤ D)
    (hcodegree : ∀ u w, u ≠ w → (codegree H u w : ℝ) ≤ c) :
    (1 - p) ^ (((r - 1 : ℕ) : ℝ) * D) ≤ (1 - p) ^ (blockers H v e).card ∧
      (1 - p) ^ (blockers H v e).card ≤
        (1 - p) ^ (((r - 1 : ℕ) : ℝ) * (L - c) - ((r - 1 : ℕ) : ℝ) ^ 2 * c) := by
  have hk : (e.erase v).card = r - 1 := by rw [Finset.card_erase_of_mem hev, her]
  have hb := blockers_card_bounds H v e L D c hc hdegree hcodegree
  rw [hk] at hb
  rw [← Real.rpow_natCast]
  exact ⟨Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hb.2,
    Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hb.1⟩
theorem survival_factor_limit (θ z : ℝ) (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun D : ℝ => (1 - θ / D) ^ (D * f D)) atTop (𝓝 (Real.exp (-θ * z))) := by
  have hlog := Real.tendsto_mul_log_one_add_div_atTop (-θ)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hlog.mul hf)
  apply hexp.congr'
  filter_upwards [eventually_gt_atTop (max θ 0)] with D hD
  have hDpos : 0 < D := lt_of_le_of_lt (le_max_right _ _) hD
  have hθ : θ < D := lt_of_le_of_lt (le_max_left _ _) hD
  have hbase : 0 < 1 - θ / D := by
    have hdiv := (div_lt_one hDpos).mpr hθ
    linarith
  change Real.exp (D * Real.log (1 + -θ / D) * f D) = (1 - θ / D) ^ (D * f D)
  rw [Real.rpow_def_of_pos hbase]
  apply congrArg Real.exp
  simp only [neg_div, sub_eq_add_neg]
  ring
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleIdealSchedule
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped Topology BigOperators
open Filter
theorem exists_ideal_schedule (r : ℕ) (C δ : ℝ) (hδ : 0 < δ) :
    ∃ (h : ℝ) (T : ℕ), 0 < h ∧ 0 < T ∧ h / T < 1 / 2 ∧ Real.exp (-h) < δ / 4 ∧
      (∑ i : Fin T, 4 * (h / T) ^ 2 * (r : ℝ) ^ 2 * C ^ 2 *
        Real.exp (2 * ((r - 1 : ℕ) : ℝ) * (h / T) * (i : ℕ))) < δ / 4 := by
  have hexp : Tendsto (fun h : ℝ => Real.exp (-h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hevent := (eventually_gt_atTop (0 : ℝ)).and
    (hexp.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))
  obtain ⟨h, hh, hsmall⟩ := hevent.exists
  let K : ℝ := 4 * h ^ 2 * (r : ℝ) ^ 2 * C ^ 2 * Real.exp (2 * ((r - 1 : ℕ) : ℝ) * h)
  have hlimit : Tendsto (fun T : ℕ => K / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ T : ℕ in atTop, 2 * h < (T : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * h))
  obtain ⟨T, hTlarge, hTcost⟩ := (hlarge.and
    (hlimit.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)))).exists
  have hTpos : (0 : ℝ) < T := by linarith
  have hT : 0 < T := by exact_mod_cast hTpos
  have hθ : 0 ≤ h / (T : ℝ) := div_nonneg hh.le hTpos.le
  have hhalf : h / (T : ℝ) < 1 / 2 := by
    apply (div_lt_iff₀ hTpos).mpr
    linarith
  refine ⟨h, T, hh, hT, hhalf, hsmall, ?_⟩
  calc
    _ ≤ ∑ _i : Fin T, 4 * (h / T) ^ 2 * (r : ℝ) ^ 2 * C ^ 2 *
        Real.exp (2 * ((r - 1 : ℕ) : ℝ) * h) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (i : ℝ) ≤ T := by exact_mod_cast i.isLt.le
      have hprod : h / (T : ℝ) * (i : ℝ) ≤ h := by
        have hmul := mul_le_mul_of_nonneg_left hi hθ
        simpa [hTpos.ne'] using hmul
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hk : 0 ≤ 2 * ((r - 1 : ℕ) : ℝ) := by positivity
      nlinarith
    _ = K / T := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [K]
      field_simp
    _ < _ := hTcost
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleExceptionSchedule
section
noncomputable section
namespace Erdos1017.HypergraphNibble
theorem exception_envelope_step (ε R : ℝ) (T i : ℕ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : 0 ≤ R) (hi : i < T) :
    ((R + 2) ^ i * ε ^ (T + 2 - i)) * (1 + R / ε) + ε ^ (T + 2) ≤
      (R + 2) ^ (i + 1) * ε ^ (T + 2 - (i + 1)) := by
  have hm : T + 2 - i = (T + 2 - (i + 1)) + 1 := by omega
  have hbase : 1 ≤ R + 2 := by linarith
  have hpow : 1 ≤ (R + 2) ^ i := one_le_pow₀ hbase
  have hsmall : ε ^ (T + 2) ≤ ε ^ (T + 2 - (i + 1)) :=
    pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hnew : ε ^ (T + 2) ≤ (R + 2) ^ i * ε ^ (T + 2 - (i + 1)) := by
    have h := mul_le_mul_of_nonneg_right hpow (pow_nonneg hε.le (T + 2 - (i + 1)))
    exact hsmall.trans (by simpa using h)
  have hcoef : 0 ≤ (R + 2) ^ i * ε ^ (T + 2 - (i + 1)) := by positivity
  have hmain : ((R + 2) ^ i * ε ^ (T + 2 - i)) * (1 + R / ε) =
      ((R + 2) ^ i * ε ^ (T + 2 - (i + 1))) * (ε + R) := by
    rw [hm, pow_succ]
    field_simp
  rw [hmain, pow_succ (R + 2) i]
  have hmul := mul_le_mul_of_nonneg_left hε1 hcoef
  nlinarith
theorem initial_exception_envelope (ε : ℝ) (T : ℕ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ (2 * T + 6) ≤ ε ^ (T + 2) :=
  pow_le_pow_of_le_one hε hε1 (by omega)
theorem exception_envelope_limit (R : ℝ) (T i : ℕ) (hi : i ≤ T) :
    Filter.Tendsto (fun ε : ℝ => (R + 2) ^ i * ε ^ (T + 2 - i)) (nhds 0) (nhds 0) := by
  have hpos : T + 2 - i ≠ 0 := by omega
  have hcont : Continuous (fun ε : ℝ => (R + 2) ^ i * ε ^ (T + 2 - i)) := by fun_prop
  simpa [hpos] using hcont.tendsto (0 : ℝ)
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleScheduleLimit
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped Topology
open Filter
theorem survival_factor_limit_along {α : Type*} (F : Filter α) (θ z : ℝ)
    (D f : α → ℝ) (hD : Tendsto D F atTop) (hf : Tendsto f F (𝓝 z)) :
    Tendsto (fun x => (1 - θ / D x) ^ (D x * f x)) F (𝓝 (Real.exp (-θ * z))) := by
  have hlog := (Real.tendsto_mul_log_one_add_div_atTop (-θ)).comp hD
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hlog.mul hf)
  apply hexp.congr'
  filter_upwards [hD.eventually (eventually_gt_atTop (max θ 0))] with x hx
  have hDpos : 0 < D x := lt_of_le_of_lt (le_max_right _ _) hx
  have hθ : θ < D x := lt_of_le_of_lt (le_max_left _ _) hx
  have hbase : 0 < 1 - θ / D x := by
    have hdiv := (div_lt_one hDpos).mpr hθ
    linarith
  change Real.exp (D x * Real.log (1 + -θ / D x) * f x) = (1 - θ / D x) ^ (D x * f x)
  rw [Real.rpow_def_of_pos hbase]
  apply congrArg Real.exp
  simp only [neg_div, sub_eq_add_neg]
  ring
def idealDegree (r : ℕ) (θ : ℝ) (i : ℕ) : ℝ := Real.exp (-((r - 1 : ℕ) : ℝ) * θ * i)
def degreeEnvelopes (r T : ℕ) (θ ε D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1 - ε ^ (2 * T + 6), 1 + ε ^ (2 * T + 6))
  | i + 1 =>
    let z := degreeEnvelopes r T θ ε D i
    let q := 1 - (θ / idealDegree r θ i) / D
    let k : ℝ := (r - 1 : ℕ)
    ((z.1 - ε) * q ^ (D * (k * z.2)) - ε,
      z.2 * q ^ (D * (k * (z.1 - ε ^ (2 * T + 6)) - k ^ 2 * ε ^ (2 * T + 6))) + 2 * ε)
theorem degreeEnvelopes_limit (r T : ℕ) (θ : ℝ) (i : ℕ) :
    Tendsto (fun x : ℝ × ℝ => (degreeEnvelopes r T θ x.1 x.2 i).1)
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (idealDegree r θ i)) ∧
    Tendsto (fun x : ℝ × ℝ => (degreeEnvelopes r T θ x.1 x.2 i).2)
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (idealDegree r θ i)) := by
  have hε : Tendsto (fun x : ℝ × ℝ => x.1) ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (0 : ℝ)) := tendsto_fst
  have hD : Tendsto (fun x : ℝ × ℝ => x.2) ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  have hγ : Tendsto (fun x : ℝ × ℝ => x.1 ^ (2 * T + 6))
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hε.pow (2 * T + 6)
  induction i with
  | zero =>
    constructor
    · simpa [degreeEnvelopes, idealDegree] using tendsto_const_nhds.sub hγ
    · simpa [degreeEnvelopes, idealDegree] using tendsto_const_nhds.add hγ
  | succ i ih =>
    let d := idealDegree r θ i
    let k : ℝ := (r - 1 : ℕ)
    have hd : d ≠ 0 := (Real.exp_pos _).ne'
    have hloexp := survival_factor_limit_along ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (θ / d) (k * d)
      (fun x : ℝ × ℝ => x.2) (fun x => k * (degreeEnvelopes r T θ x.1 x.2 i).2)
      hD (ih.2.const_mul k)
    have hhiexp := survival_factor_limit_along ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (θ / d) (k * d)
      (fun x : ℝ × ℝ => x.2)
      (fun x => k * ((degreeEnvelopes r T θ x.1 x.2 i).1 - x.1 ^ (2 * T + 6)) -
        k ^ 2 * x.1 ^ (2 * T + 6)) hD
      (by simpa using ((ih.1.sub hγ).const_mul k).sub (hγ.const_mul (k ^ 2)))
    have hid : d * Real.exp (-(θ / d) * (k * d)) = idealDegree r θ (i + 1) := by
      have hexponent : -(θ / d) * (k * d) = -k * θ := by field_simp
      rw [hexponent]
      dsimp [d, k, idealDegree]
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    constructor
    · have h := ((ih.1.sub hε).mul hloexp).sub hε
      simpa only [degreeEnvelopes, sub_zero, d, k, hid] using h
    · have h := (ih.2.mul hhiexp).add (hε.const_mul 2)
      simpa only [degreeEnvelopes, mul_zero, add_zero, d, k, hid] using h
def activeEnvelope (r T : ℕ) (θ R ε D : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 =>
    activeEnvelope r T θ R ε D i *
      (1 - (θ / idealDegree r θ i) / D) ^ (D * (degreeEnvelopes r T θ ε D i).1) +
      (R + 2) ^ i * ε ^ (T + 2 - i) + ε
theorem activeEnvelope_limit (r T : ℕ) (θ R : ℝ) (i : ℕ) (hi : i ≤ T) :
    Tendsto (fun x : ℝ × ℝ => activeEnvelope r T θ R x.1 x.2 i)
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (Real.exp (-θ * i))) := by
  have hε : Tendsto (fun x : ℝ × ℝ => x.1)
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) (𝓝 (0 : ℝ)) := tendsto_fst
  have hD : Tendsto (fun x : ℝ × ℝ => x.2)
      ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ)) atTop := tendsto_snd
  induction i with
  | zero => simp [activeEnvelope]
  | succ i ih =>
    have hi' : i ≤ T := by omega
    have hprior := ih hi'
    have hdegree := (degreeEnvelopes_limit r T θ i).1
    have hsurvive := survival_factor_limit_along ((𝓝 (0 : ℝ)) ×ˢ (atTop : Filter ℝ))
      (θ / idealDegree r θ i) (idealDegree r θ i) (fun x : ℝ × ℝ => x.2)
      (fun x => (degreeEnvelopes r T θ x.1 x.2 i).1) hD hdegree
    have hd : idealDegree r θ i ≠ 0 := (Real.exp_pos _).ne'
    have hθ : -(θ / idealDegree r θ i) * idealDegree r θ i = -θ := by field_simp
    rw [hθ] at hsurvive
    have hexceptions := (exception_envelope_limit R T i hi').comp hε
    have h := ((hprior.mul hsurvive).add hexceptions).add hε
    have hexp : Real.exp (-θ * i) * Real.exp (-θ) = Real.exp (-θ * (i + 1 : ℕ)) := by
      rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    simpa only [activeEnvelope, Function.comp_apply, add_zero, hexp] using h
end Erdos1017.HypergraphNibble
end
end
-- HypergraphNibbleThresholds
section
noncomputable section
namespace Erdos1017.HypergraphNibble
open scoped Topology
open Filter
def smallErrorBudget (r T : ℕ) (θ C ε : ℝ) (i : ℕ) : ℝ :=
  (θ / idealDegree r θ i) * ε ^ (2 * T + 4) +
    (θ / idealDegree r θ i) * (r : ℝ) ^ 2 * C ^ 2 * ε ^ (T + 2)
theorem exists_schedule_thresholds (r T : ℕ) (θ C β : ℝ) (hθ : 0 < θ)
    (hβ : Real.exp (-θ * T) < β) :
    ∃ ε D₀ N₀ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < D₀ ∧ 0 < N₀ ∧
      ∀ D ≥ D₀, ∀ N ≥ N₀,
        (∀ i : Fin (T + 1), 0 < (degreeEnvelopes r T θ ε D i).1 ∧
          0 < (degreeEnvelopes r T θ ε D i).2) ∧
        (∀ i : Fin T, 0 < (θ / idealDegree r θ i) / D ∧
          (θ / idealDegree r θ i) / D < 1 ∧
          smallErrorBudget r T θ C ε i < 1 / 4 ∧
          (θ / idealDegree r θ i) * C / (ε ^ 2 * N) < 1 / 4) ∧
        activeEnvelope r T θ (r * C) ε D T < β := by
  let F : Filter (ℝ × ℝ) := (𝓝 (0 : ℝ)) ×ˢ atTop
  have hε : Tendsto (fun x : ℝ × ℝ => x.1) F (𝓝 (0 : ℝ)) := tendsto_fst
  have hD : Tendsto (fun x : ℝ × ℝ => x.2) F atTop := tendsto_snd
  have hdeg : ∀ᶠ x : ℝ × ℝ in F, ∀ i : Fin (T + 1),
      0 < (degreeEnvelopes r T θ x.1 x.2 i).1 ∧ 0 < (degreeEnvelopes r T θ x.1 x.2 i).2 := by
    apply eventually_all.mpr
    intro i
    have hd : 0 < idealDegree r θ i := Real.exp_pos _
    exact ((degreeEnvelopes_limit r T θ i).1.eventually (lt_mem_nhds hd)).and
      ((degreeEnvelopes_limit r T θ i).2.eventually (lt_mem_nhds hd))
  have hprob : ∀ᶠ x : ℝ × ℝ in F, ∀ i : Fin T, (θ / idealDegree r θ i) / x.2 < 1 := by
    apply eventually_all.mpr
    intro i
    have hlim : Tendsto (fun x : ℝ × ℝ => (θ / idealDegree r θ i) / x.2) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop hD
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbudget : ∀ᶠ x : ℝ × ℝ in F, ∀ i : Fin T, smallErrorBudget r T θ C x.1 i < 1 / 4 := by
    apply eventually_all.mpr
    intro i
    have hcont : Continuous (fun ε : ℝ => smallErrorBudget r T θ C ε i) := by
      unfold smallErrorBudget
      fun_prop
    have hlim : Tendsto (fun x : ℝ × ℝ => smallErrorBudget r T θ C x.1 i) F (𝓝 0) := by
      simpa [smallErrorBudget, Function.comp_def] using (hcont.tendsto 0).comp hε
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hactive : ∀ᶠ x : ℝ × ℝ in F, activeEnvelope r T θ (r * C) x.1 x.2 T < β :=
    (activeEnvelope_limit r T θ (r * C) T le_rfl).eventually (gt_mem_nhds hβ)
  have hsmall : ∀ᶠ x : ℝ × ℝ in F, x.1 < 1 := hε.eventually (gt_mem_nhds (by norm_num))
  have hall := hdeg.and (hprob.and (hbudget.and (hactive.and hsmall)))
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.mp hall
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hpa
  let ε := ρ / 2
  have hεpos : 0 < ε := by dsimp [ε]; positivity
  have hpaε : pa ε := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hεpos]
    dsimp [ε]
    linarith)
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp hpb
  let D₀ := max D₁ 1
  have hD₀ : 0 < D₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have horder : ∀ᶠ N : ℝ in atTop, ∀ i : Fin T,
      (θ / idealDegree r θ i) * C / (ε ^ 2 * N) < 1 / 4 := by
    apply eventually_all.mpr
    intro i
    have hlim : Tendsto (fun N : ℝ => ((θ / idealDegree r θ i) * C / ε ^ 2) / N)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hlim' : Tendsto (fun N : ℝ => (θ / idealDegree r θ i) * C / (ε ^ 2 * N))
        atTop (𝓝 0) := by simpa only [div_div] using hlim
    exact hlim'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp horder
  let N₀ := max N₁ 1
  have hN₀ : 0 < N₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hεlt : ε < 1 := (hpab hpaε (hD₁ D₀ (le_max_left _ _))).2.2.2.2
  refine ⟨ε, D₀, N₀, hεpos, hεlt, hD₀, hN₀, ?_⟩
  intro D hDmin N hNmin
  have hresult := hpab hpaε (hD₁ D ((le_max_left _ _).trans hDmin))
  refine ⟨hresult.1, ?_, hresult.2.2.2.1⟩
  intro i
  exact ⟨div_pos (div_pos hθ (Real.exp_pos _)) (hD₀.trans_le hDmin),
    hresult.2.1 i, hresult.2.2.1 i, hN₁ N ((le_max_left _ _).trans hNmin) i⟩
end Erdos1017.HypergraphNibble
end
end
