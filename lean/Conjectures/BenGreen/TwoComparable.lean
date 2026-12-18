import Mathlib

/-!
# Proof of Ben Green's Open Problem 88 (`L-ben-green-two-comparable`)

We prove that every pairwise 2-comparable subset `S ⊆ [N]³` satisfies
`|S| ≤ N ^ (99 / 50) = N ^ (2 - 1 / 50)`.

## Attribution
This proof formalizes Proposition 6 (the median-cut bound `G(n) ≤ n ^ (99 / 50)`)
from Shuma Sato, *Monotone Sections and an Entropy Formula for 2-Comparable Triples*,
Hexagon preprint `hexagon:2612.00688v1` (December 2026, CC BY 4.0), resolving
Ben Green's 100 Open Problems, Problem 88 (Gowers–Long 2021, Problem 1.9).
-/

namespace Conjectures.BenGreen.TwoComparableProof

noncomputable section

open scoped BigOperators
open Filter Topology

private abbrev θ : ℝ := 33 / 50
private abbrev pExp : ℝ := 50 / 33
private abbrev rParam : ℝ := 17 / 33
private abbrev kExp : ℝ := 99 / 100

/-! ### 1. Basic real power inequalities -/

private lemma rpow_le_tangent {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x ^ α ≤ 1 + α * (x - 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1) hx zero_le_one
    (add_sub_cancel α 1)
  simp only [Real.one_rpow, mul_one] at h
  linarith

private lemma avg_rpow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ i ∈ s, (a i) ^ α) / (s.card : ℝ) ≤ ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ α := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  set A : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ)
  have hA_nonneg : 0 ≤ A := div_nonneg (Finset.sum_nonneg ha) hcard.le
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
  · have hsum0 : ∑ i ∈ s, a i = 0 := by
      have : A * (s.card : ℝ) = 0 := by rw [← hA0, zero_mul]
      simpa [A, div_mul_cancel₀ _ hcard.ne'] using this
    have hall0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hsum0
    have hzero : ∑ i ∈ s, (a i) ^ α = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hall0 i hi, Real.zero_rpow hα0.ne']
    rw [hzero, zero_div, ← hA0]
    exact Real.rpow_nonneg le_rfl α
  · have hstep : ∀ i ∈ s, (a i / A) ^ α ≤ 1 + α * (a i / A - 1) := fun i hi =>
      rpow_le_tangent (div_nonneg (ha i hi) hApos.le) hα0.le hα1
    have hsum := Finset.sum_le_sum hstep
    have hrhs : ∑ i ∈ s, (1 + α * (a i / A - 1)) = (s.card : ℝ) := by
      calc ∑ i ∈ s, (1 + α * (a i / A - 1))
          = (s.card : ℝ) + α * ((∑ i ∈ s, a i) / A - (s.card : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
              ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = (s.card : ℝ) := by
            have hdiv : (∑ i ∈ s, a i) / A = (s.card : ℝ) := by
              rw [show ∑ i ∈ s, a i = A * (s.card : ℝ) from by
                dsimp [A]; field_simp [hcard.ne']]
              exact mul_div_cancel_left₀ _ hApos.ne'
            rw [hdiv, sub_self, mul_zero, add_zero]
    rw [hrhs] at hsum
    have hlhs : ∑ i ∈ s, (a i / A) ^ α = (∑ i ∈ s, (a i) ^ α) / A ^ α := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Real.div_rpow (ha i hi) hApos.le α
    rw [hlhs, div_le_iff₀ (Real.rpow_pos_of_pos hApos α)] at hsum
    exact (div_le_iff₀ hcard).mpr (by linarith)

private lemma nonneg_on_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc 0 b, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))
  intro t ht
  rw [← h0]; exact hmono ⟨le_rfl, hb⟩ ht ht.1

private lemma nonneg_on_Icc_neg_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ} (ha : a ≤ 0)
    (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc a 0, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Icc a 0, f' t ≤ 0) :
    ∀ t ∈ Set.Icc a 0, 0 ≤ f t := by
  have hanti : AntitoneOn f (Set.Icc a 0) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hnp t (interior_subset ht))
  intro t ht
  rw [← h0]; exact hanti ht ⟨ha, le_rfl⟩ ht.2

private lemma nonpos_on_Icc_neg_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ} (ha : a ≤ 0)
    (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc a 0, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc a 0, 0 ≤ f' t) :
    ∀ t ∈ Set.Icc a 0, f t ≤ 0 := by
  have hmono : MonotoneOn f (Set.Icc a 0) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))
  intro t ht
  rw [← h0]; exact hmono ht ⟨ha, le_rfl⟩ ht.2

private lemma hasDerivAt_one_add_rpow {t q : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun u : ℝ => (1 + u) ^ q) (q * (1 + t) ^ (q - 1)) t := by
  have h0 := (hasDerivAt_id t).const_add (1 : ℝ)
  simpa [one_mul, mul_one] using h0.rpow_const (p := q) (Or.inl ht.ne')

private lemma rpow_pExp_upper_nonneg {x : ℝ} (hxn : 0 ≤ x) (hxhi : x ≤ 1 / 2) :
    (1 + x) ^ pExp ≤ 1 + pExp * x + (pExp * (pExp - 1) / 2) * x ^ 2 + 2 * x ^ 3 := by
  have h1x : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < 1 + t := fun t ht => by linarith [ht.1]
  let f : ℝ → ℝ := fun t => 1 + pExp * t + (pExp * (pExp - 1) / 2) * t ^ 2 + 2 * t ^ 3 - (1 + t) ^ pExp
  let f1 : ℝ → ℝ := fun t => pExp + pExp * (pExp - 1) * t + 6 * t ^ 2 - pExp * (1 + t) ^ (pExp - 1)
  let f2 : ℝ → ℝ := fun t => pExp * (pExp - 1) + 12 * t - pExp * (pExp - 1) * (1 + t) ^ (pExp - 2)
  have hf2_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f2 t := by
    refine nonneg_on_Icc_of_hasDerivAt
      (f' := fun t => 12 - pExp * (pExp - 1) * ((pExp - 2) * (1 + t) ^ (pExp - 2 - 1)))
      (by norm_num) (by simp [f2]) (fun t ht => ?_) (fun t ht => ?_)
    · have ha : HasDerivAt (fun u : ℝ => pExp * (pExp - 1) + 12 * u) 12 t := by
        simpa using ((hasDerivAt_id t).const_mul (12 : ℝ)).const_add (pExp * (pExp - 1))
      have hb := (hasDerivAt_one_add_rpow (q := pExp - 2) (h1x t ht)).const_mul (pExp * (pExp - 1))
      exact ha.sub hb
    · have hpos : 0 < (1 + t) ^ (pExp - 2 - 1) := Real.rpow_pos_of_pos (h1x t ht) _
      have hc : pExp * (pExp - 1) * (pExp - 2) < 0 := by norm_num [pExp]
      nlinarith only [hpos, hc]
  have hf1_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f1 t := by
    refine nonneg_on_Icc_of_hasDerivAt (f' := f2) (by norm_num) (by simp [f1]) (fun t ht => ?_) hf2_nn
    have ha : HasDerivAt (fun u : ℝ => pExp + pExp * (pExp - 1) * u + 6 * u ^ 2)
        (pExp * (pExp - 1) + 12 * t) t := by
      have h1 := ((hasDerivAt_id t).const_mul (pExp * (pExp - 1))).const_add pExp
      have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
      convert h1.add h2 using 1
      · ext u; simp
      · ring
    have hb : HasDerivAt (fun u : ℝ => pExp * (1 + u) ^ (pExp - 1))
        (pExp * (pExp - 1) * (1 + t) ^ (pExp - 2)) t := by
      have h0 := (hasDerivAt_one_add_rpow (q := pExp - 1) (h1x t ht)).const_mul pExp
      convert h0 using 1
      have hexp : pExp - 1 - 1 = pExp - 2 := by ring
      rw [hexp]; ring
    exact ha.sub hb
  have hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f t := by
    refine nonneg_on_Icc_of_hasDerivAt (f' := f1) (by norm_num) (by simp [f]) (fun t ht => ?_) hf1_nn
    have ha : HasDerivAt (fun u : ℝ => 1 + pExp * u + (pExp * (pExp - 1) / 2) * u ^ 2 + 2 * u ^ 3)
        (pExp + pExp * (pExp - 1) * t + 6 * t ^ 2) t := by
      have h1 := ((hasDerivAt_id t).const_mul pExp).const_add 1
      have h2 := (hasDerivAt_pow 2 t).const_mul (pExp * (pExp - 1) / 2)
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      convert (h1.add h2).add h3 using 1
      · ext u; simp
      · ring
    exact ha.sub (hasDerivAt_one_add_rpow (q := pExp) (h1x t ht))
  have hfx := hf_nn x ⟨hxn, hxhi⟩
  dsimp [f] at hfx
  linarith

private lemma rpow_pExp_upper_nonpos {x : ℝ} (hxlo : -(1 / 2 : ℝ) ≤ x) (hxn : x ≤ 0) :
    (1 + x) ^ pExp ≤ 1 + pExp * x + (pExp * (pExp - 1) / 2) * x ^ 2 - 2 * x ^ 3 := by
  have h1x : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0, 0 < 1 + t := fun t ht => by linarith [ht.1]
  let g : ℝ → ℝ := fun t => 1 + pExp * t + (pExp * (pExp - 1) / 2) * t ^ 2 - 2 * t ^ 3 - (1 + t) ^ pExp
  let g1 : ℝ → ℝ := fun t => pExp + pExp * (pExp - 1) * t - 6 * t ^ 2 - pExp * (1 + t) ^ (pExp - 1)
  let g2 : ℝ → ℝ := fun t => pExp * (pExp - 1) - 12 * t - pExp * (pExp - 1) * (1 + t) ^ (pExp - 2)
  have hg2_nn : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0, 0 ≤ g2 t := by
    refine nonneg_on_Icc_neg_of_hasDerivAt
      (f' := fun t => -12 - pExp * (pExp - 1) * ((pExp - 2) * (1 + t) ^ (pExp - 2 - 1)))
      (by norm_num) (by simp [g2]) (fun t ht => ?_) (fun t ht => ?_)
    · have ha : HasDerivAt (fun u : ℝ => pExp * (pExp - 1) - 12 * u) (-12) t := by
        have h1 := (hasDerivAt_id t).const_mul (12 : ℝ)
        convert (hasDerivAt_const t (pExp * (pExp - 1))).sub h1 using 1
        · ext u; simp
        · ring
      have hb := (hasDerivAt_one_add_rpow (q := pExp - 2) (h1x t ht)).const_mul (pExp * (pExp - 1))
      exact ha.sub hb
    · have hle1 : 1 / 2 ≤ 1 + t := by linarith [ht.1]
      have hpow_le : (1 + t) ^ (pExp - 2 - 1) ≤ 4 := by
        calc (1 + t) ^ (pExp - 2 - 1)
            ≤ (1 / 2 : ℝ) ^ (pExp - 2 - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hle1 (by norm_num [pExp])
          _ ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num [pExp])
          _ = 4 := by norm_num
      have hc : 0 < -(pExp * (pExp - 1) * (pExp - 2)) := by norm_num [pExp]
      have hnum : -(pExp * (pExp - 1) * (pExp - 2)) * 4 ≤ 12 := by norm_num [pExp]
      nlinarith only [hpow_le, hc, hnum]
  have hg1_np : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0, g1 t ≤ 0 := by
    refine nonpos_on_Icc_neg_of_hasDerivAt (f' := g2) (by norm_num) (by simp [g1]) (fun t ht => ?_) hg2_nn
    have ha : HasDerivAt (fun u : ℝ => pExp + pExp * (pExp - 1) * u - 6 * u ^ 2)
        (pExp * (pExp - 1) - 12 * t) t := by
      have h1 := ((hasDerivAt_id t).const_mul (pExp * (pExp - 1))).const_add pExp
      have h2 := (hasDerivAt_pow 2 t).const_mul (6 : ℝ)
      convert h1.sub h2 using 1
      · ext u; simp
      · ring
    have hb : HasDerivAt (fun u : ℝ => pExp * (1 + u) ^ (pExp - 1))
        (pExp * (pExp - 1) * (1 + t) ^ (pExp - 2)) t := by
      have h0 := (hasDerivAt_one_add_rpow (q := pExp - 1) (h1x t ht)).const_mul pExp
      convert h0 using 1
      have hexp : pExp - 1 - 1 = pExp - 2 := by ring
      rw [hexp]; ring
    exact ha.sub hb
  have hg_nn : ∀ t ∈ Set.Icc (-(1 / 2 : ℝ)) 0, 0 ≤ g t := by
    refine nonneg_on_Icc_neg_of_hasDerivAt (f' := g1) (by norm_num) (by simp [g]) (fun t ht => ?_) hg1_np
    have ha : HasDerivAt (fun u : ℝ => 1 + pExp * u + (pExp * (pExp - 1) / 2) * u ^ 2 - 2 * u ^ 3)
        (pExp + pExp * (pExp - 1) * t - 6 * t ^ 2) t := by
      have h1 := ((hasDerivAt_id t).const_mul pExp).const_add 1
      have h2 := (hasDerivAt_pow 2 t).const_mul (pExp * (pExp - 1) / 2)
      have h3 := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      convert (h1.add h2).sub h3 using 1
      · ext u; simp
      · ring
    exact ha.sub (hasDerivAt_one_add_rpow (q := pExp) (h1x t ht))
  have hgx := hg_nn x ⟨hxlo, hxn⟩
  dsimp [g] at hgx
  linarith

private lemma rpow_pExp_upper {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (1 + x) ^ pExp ≤ 1 + pExp * x + (pExp * (pExp - 1) / 2) * x ^ 2 + 2 * |x| ^ 3 := by
  by_cases hxn : 0 ≤ x
  · rw [abs_of_nonneg hxn]
    exact rpow_pExp_upper_nonneg hxn (abs_le.mp hx).2
  · push Not at hxn
    rw [abs_of_neg hxn]
    have h := rpow_pExp_upper_nonpos (abs_le.mp hx).1 hxn.le
    have hneg3 : (-x) ^ 3 = -x ^ 3 := by ring
    linarith

/-! ### 2. 2-comparability and slice strictness -/

private def R3 {α : Type*} [LT α] (x y : Fin 3 → α) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ x i < y i ∧ x j < y j

private def TwoComp {α : Type*} [LT α] (S : Finset (Fin 3 → α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R3 x y ∨ R3 y x

private lemma fin3_other_two (i a b : Fin 3) (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    (a = i + 1 ∧ b = i + 2) ∨ (a = i + 2 ∧ b = i + 1) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma twoComp_slice_strict {α : Type*} [LinearOrder α] {S : Finset (Fin 3 → α)}
    (hS : TwoComp S) {x y : Fin 3 → α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    {i : Fin 3} (heq : x i = y i) :
    (x (i + 1) < y (i + 1) ∧ x (i + 2) < y (i + 2)) ∨
    (y (i + 1) < x (i + 1) ∧ y (i + 2) < x (i + 2)) := by
  rcases hS x hx y hy hxy with ⟨a, b, hab, hxa, hxb⟩ | ⟨a, b, hab, hya, hyb⟩
  · have hai : a ≠ i := fun h => by subst h; exact lt_irrefl _ (heq ▸ hxa)
    have hbi : b ≠ i := fun h => by subst h; exact lt_irrefl _ (heq ▸ hxb)
    rcases fin3_other_two i a b hab hai hbi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hxa, hxb⟩
    · exact Or.inl ⟨hxb, hxa⟩
  · have hai : a ≠ i := fun h => by subst h; exact lt_irrefl _ (heq ▸ hya)
    have hbi : b ≠ i := fun h => by subst h; exact lt_irrefl _ (heq ▸ hyb)
    rcases fin3_other_two i a b hab hai hbi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨hya, hyb⟩
    · exact Or.inr ⟨hyb, hya⟩

/-! ### 3. Gibbs maximizer, Brascamp–Lieb inequality (10), and non-atomic marginals -/

private def Simplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {u | (∀ a, 0 ≤ u a) ∧ ∑ a, u a = 1}

private def Simplex3 (α : Type*) [Fintype α] : Set (Fin 3 → α → ℝ) :=
  {u | ∀ i, u i ∈ Simplex α}

private lemma isCompact_simplex (α : Type*) [Fintype α] : IsCompact (Simplex α) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {u : α → ℝ | ∀ a, 0 ≤ u a} := by
      rw [show {u : α → ℝ | ∀ a, 0 ≤ u a} = ⋂ a : α, {u : α → ℝ | 0 ≤ u a} by ext; simp]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {u : α → ℝ | ∑ a : α, u a = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  · intro u hu a _
    refine ⟨hu.1 a, ?_⟩
    calc u a ≤ ∑ b : α, u b :=
          Finset.single_le_sum (fun b _ => hu.1 b) (Finset.mem_univ a)
      _ = 1 := hu.2

private lemma isCompact_simplex3 (α : Type*) [Fintype α] : IsCompact (Simplex3 α) := by
  have heq : Simplex3 α = Set.pi Set.univ (fun _ : Fin 3 => Simplex α) := by
    ext u; simp [Simplex3]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_simplex α

private def Ksum {α : Type*} (S : Finset (Fin 3 → α)) (u : Fin 3 → α → ℝ) : ℝ :=
  ∑ x ∈ S, ∏ i : Fin 3, (u i (x i)) ^ θ

private def SatisfiesBL {α : Type*} [Fintype α] (μ : (Fin 3 → α) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧
  ∀ f : Fin 3 → α → ℝ, (∀ i a, 0 ≤ f i a) →
    ∑ x, μ x * ∏ i : Fin 3, f i (x i) ≤
      ∏ i : Fin 3, (∑ x, μ x * (f i (x i)) ^ pExp) ^ θ

private def marg {α : Type*} [Fintype α] [DecidableEq α]
    (μ : (Fin 3 → α) → ℝ) (i : Fin 3) (a : α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin 3 → α => x i = a), μ x

private lemma sum_mul_coord {α : Type*} [Fintype α] [DecidableEq α]
    (μ : (Fin 3 → α) → ℝ) (i : Fin 3) (g : α → ℝ) :
    ∑ x : Fin 3 → α, μ x * g (x i) = ∑ a : α, marg μ i a * g a := by
  simp only [marg, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin 3 → α => x i)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

private lemma sum_marg {α : Type*} [Fintype α] [DecidableEq α]
    (μ : (Fin 3 → α) → ℝ) (i : Fin 3) :
    ∑ a : α, marg μ i a = ∑ x : Fin 3 → α, μ x := by
  simpa using (sum_mul_coord μ i (fun _ => 1)).symm

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      ext n; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun n => ∏ i ∈ insert a s, f i n) = fun n => f a n * ∏ i ∈ s, f i n := by
      ext n; exact Finset.prod_insert ha
    rw [h1, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma gibbs_from_violation {α : Type*} [Fintype α] [LinearOrder α]
    {S : Finset (Fin 3 → α)} (hS : TwoComp S)
    {u0 : Fin 3 → α → ℝ} (hu0 : u0 ∈ Simplex3 α) (hgt : 1 < Ksum S u0) :
    ∃ (μ : (Fin 3 → α) → ℝ) (m : ℝ),
      SatisfiesBL μ ∧ (∀ x, x ∉ S → μ x = 0) ∧
      0 ≤ m ∧ m < 1 ∧ (∀ i a, marg μ i a ≤ m) := by
  have hcont : Continuous (Ksum S) := by
    unfold Ksum
    refine continuous_sum_finset S _ fun x _ => continuous_prod_finset Finset.univ _ fun i _ => ?_
    exact ((continuous_apply (x i)).comp (continuous_apply i)).rpow_const
      (fun _ => Or.inr (by norm_num [θ]))
  obtain ⟨u, hu, hmax⟩ := (isCompact_simplex3 α).exists_isMaxOn ⟨u0, hu0⟩ hcont.continuousOn
  have hKu : 1 < Ksum S u := lt_of_lt_of_le hgt (hmax hu0)
  have hKu_pos : 0 < Ksum S u := by linarith
  let μ : (Fin 3 → α) → ℝ := fun x =>
    if x ∈ S then (∏ i : Fin 3, (u i (x i)) ^ θ) / Ksum S u else 0
  have hμ_nonneg : ∀ x, 0 ≤ μ x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [μ, hx, ite_true]
      exact div_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((hu i).1 _) _) hKu_pos.le
    · simp [μ, hx]
  have hμ_supp : ∀ x, x ∉ S → μ x = 0 := fun x hx => by simp [μ, hx]
  have hμ_sum : ∑ x, μ x = 1 := by
    have h1 : ∑ x : Fin 3 → α, μ x = ∑ x ∈ S, (∏ i : Fin 3, (u i (x i)) ^ θ) / Ksum S u := by
      simp only [μ, Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_div, show (∑ x ∈ S, ∏ i : Fin 3, (u i (x i)) ^ θ) = Ksum S u from rfl,
      div_self hKu_pos.ne']
  -- Step A: Show marg μ i = u i using KL divergence via `Real.log_le_sub_one_of_pos`.
  let v : Fin 3 → α → ℝ := fun i a => marg μ i a
  have hv_mem : v ∈ Simplex3 α := fun i =>
    ⟨fun a => Finset.sum_nonneg fun x _ => hμ_nonneg x,
     by dsimp [v]; rw [sum_marg, hμ_sum]⟩
  have hKv_le : Ksum S v ≤ Ksum S u := hmax hv_mem
  let T : Finset (Fin 3 → α) := Finset.univ.filter (fun x => 0 < μ x)
  have hT_sub : T ⊆ S := fun x hx => by
    by_contra hns
    have hpos := (Finset.mem_filter.mp hx).2
    rw [hμ_supp x hns] at hpos
    exact lt_irrefl 0 hpos
  have hT_sum : ∑ x ∈ T, μ x = 1 := by
    rw [← hμ_sum]
    refine Finset.sum_subset (Finset.subset_univ T) fun x _ hxT => ?_
    have hle : μ x ≤ 0 := by simp [T] at hxT; exact hxT
    exact le_antisymm hle (hμ_nonneg x)
  have hT_u_pos : ∀ x ∈ T, ∀ i : Fin 3, 0 < u i (x i) := by
    intro x hx i
    have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
    have hxS : x ∈ S := hT_sub hx
    simp only [μ, hxS, ite_true] at hpos
    have hprod_pos : 0 < ∏ j : Fin 3, (u j (x j)) ^ θ := (div_pos_iff_of_pos_right hKu_pos).mp hpos
    by_contra hle
    have h0 : u i (x i) = 0 := le_antisymm (not_lt.mp hle) ((hu i).1 _)
    have hpow0 : (u i (x i)) ^ θ = 0 := by rw [h0]; exact Real.zero_rpow (by norm_num [θ])
    have hprod0 : ∏ j : Fin 3, (u j (x j)) ^ θ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hpow0
    linarith
  have hT_v_pos : ∀ x ∈ T, ∀ i : Fin 3, 0 < v i (x i) := by
    intro x hx i
    have hpos : 0 < μ x := (Finset.mem_filter.mp hx).2
    have hle : μ x ≤ v i (x i) :=
      Finset.single_le_sum (fun y _ => hμ_nonneg y) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩)
    linarith
  have h_log_upper : ∑ x ∈ T, μ x * Real.log (∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) ≤ 0 := by
    have h1 : ∀ x ∈ T,
        μ x * Real.log (∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) ≤
        μ x * ((∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) - 1) := by
      intro x hx
      have hrpos : 0 < ∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ :=
        Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos (hT_v_pos x hx i) (hT_u_pos x hx i)) _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrpos) (hμ_nonneg x)
    have hsum1 := Finset.sum_le_sum h1
    have h2 : ∑ x ∈ T, μ x * ((∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) - 1) =
        (∑ x ∈ T, ∏ i : Fin 3, (v i (x i)) ^ θ) / Ksum S u - 1 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hT_sum]
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S := hT_sub hx
      simp only [μ, hxS, ite_true, div_mul_eq_mul_div]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hui := hT_u_pos x hx i
      have hvi := hT_v_pos x hx i
      rw [Real.div_rpow hvi.le hui.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hui _).ne']
    have h3 : ∑ x ∈ T, ∏ i : Fin 3, (v i (x i)) ^ θ ≤ Ksum S v :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun x _ _ =>
        Finset.prod_nonneg fun i _ => Real.rpow_nonneg ((hv_mem i).1 _) _
    have h4 : (∑ x ∈ T, ∏ i : Fin 3, (v i (x i)) ^ θ) / Ksum S u - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hKu_pos]
      exact h3.trans hKv_le
    linarith
  have h_log_expand :
      ∑ x ∈ T, μ x * Real.log (∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) =
      θ * ∑ i : Fin 3, ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a),
        v i a * Real.log (v i a / u i a) := by
    have hpt : ∀ x ∈ T,
        μ x * Real.log (∏ i : Fin 3, (v i (x i) / u i (x i)) ^ θ) =
        ∑ i : Fin 3, θ * (μ x * Real.log (v i (x i) / u i (x i))) := by
      intro x hx
      rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (div_pos (hT_v_pos x hx i) (hT_u_pos x hx i)) _).ne')]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_rpow (div_pos (hT_v_pos x hx i) (hT_u_pos x hx i))]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Regroup over `x ∈ T` by `x i = a`
    have hall : ∑ x ∈ T, μ x * Real.log (v i (x i) / u i (x i)) =
        ∑ x : Fin 3 → α, μ x * (if 0 < v i (x i) then Real.log (v i (x i) / u i (x i)) else 0) := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        simp only [hT_v_pos x hx i, ite_true]
      · intro x _ hxT
        have h0 : μ x = 0 := le_antisymm (not_lt.mp (by simpa [T] using hxT)) (hμ_nonneg x)
        simp [h0]
    rw [hall, sum_mul_coord μ i (fun a => if 0 < v i a then Real.log (v i a / u i a) else 0)]
    simp only [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rfl
  -- For each i and a with v i a > 0, u i a > 0!
  have hv_imp_u : ∀ i a, 0 < v i a → 0 < u i a := by
    intro i a hva
    have hex : ∃ x ∈ Finset.univ.filter (fun x : Fin 3 → α => x i = a), 0 < μ x := by
      by_contra h
      push Not at h
      have h0 : v i a = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (h x hx) (hμ_nonneg x)
      linarith
    obtain ⟨x, hx, hμx⟩ := hex
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hμx⟩
    rw [← (Finset.mem_filter.mp hx).2]
    exact hT_u_pos x hxT i
  have hterm_ge : ∀ i : Fin 3, ∀ a ∈ Finset.univ.filter (fun a : α => 0 < v i a),
      v i a - u i a ≤ v i a * Real.log (v i a / u i a) := by
    intro i a ha
    have hva : 0 < v i a := (Finset.mem_filter.mp ha).2
    have hua : 0 < u i a := hv_imp_u i a hva
    have hlog := Real.log_le_sub_one_of_pos (div_pos hua hva)
    have hneg : Real.log (v i a / u i a) = -Real.log (u i a / v i a) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg]
    have hmul := mul_le_mul_of_nonneg_left hlog hva.le
    rw [mul_sub, mul_div_cancel₀ _ hva.ne', mul_one] at hmul
    linarith
  have hsum_i_ge : ∀ i : Fin 3,
      0 ≤ ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), (v i a - u i a) := by
    intro i
    rw [Finset.sum_sub_distrib]
    have hv1 : ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), v i a = 1 := by
      rw [← (hv_mem i).2]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      exact le_antisymm (not_lt.mp (by simpa using ha)) ((hv_mem i).1 a)
    have hu1 : ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), u i a ≤ 1 := by
      rw [← (hu i).2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => (hu i).1 a
    linarith
  have hvu : ∀ i a, v i a = u i a := by
    -- First show equality for every a with v i a > 0
    have hkl_zero : ∀ i : Fin 3,
        ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), v i a * Real.log (v i a / u i a) = 0 := by
      have hall_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          0 ≤ ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), v i a * Real.log (v i a / u i a) :=
        fun i _ => (hsum_i_ge i).trans (Finset.sum_le_sum (hterm_ge i))
      have htot_le : ∑ i : Fin 3,
          ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), v i a * Real.log (v i a / u i a) ≤ 0 := by
        have hθ : (0 : ℝ) < θ := by norm_num [θ]
        rw [h_log_expand] at h_log_upper
        nlinarith
      have htot_eq : ∑ i : Fin 3,
          ∑ a ∈ Finset.univ.filter (fun a : α => 0 < v i a), v i a * Real.log (v i a / u i a) = 0 :=
        le_antisymm htot_le (Finset.sum_nonneg hall_nonneg)
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg hall_nonneg).mp htot_eq i (Finset.mem_univ i)
    have hpos_eq : ∀ i a, 0 < v i a → v i a = u i a := by
      intro i a hva
      have ha : a ∈ Finset.univ.filter (fun a : α => 0 < v i a) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva⟩
      have hdiff_nonneg : ∀ b ∈ Finset.univ.filter (fun b : α => 0 < v i b),
          0 ≤ v i b * Real.log (v i b / u i b) - (v i b - u i b) :=
        fun b hb => sub_nonneg.mpr (hterm_ge i b hb)
      have hdiff_sum_le : ∑ b ∈ Finset.univ.filter (fun b : α => 0 < v i b),
          (v i b * Real.log (v i b / u i b) - (v i b - u i b)) ≤ 0 := by
        rw [Finset.sum_sub_distrib, hkl_zero i]
        linarith [hsum_i_ge i]
      have hdiff_sum_eq : ∑ b ∈ Finset.univ.filter (fun b : α => 0 < v i b),
          (v i b * Real.log (v i b / u i b) - (v i b - u i b)) = 0 :=
        le_antisymm hdiff_sum_le (Finset.sum_nonneg hdiff_nonneg)
      have hterm_eq : v i a * Real.log (v i a / u i a) = v i a - u i a :=
        sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum_eq a ha)
      by_contra hne
      have hua : 0 < u i a := hv_imp_u i a hva
      have hratio_ne : u i a / v i a ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hva.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hua hva) hratio_ne
      have hneg : Real.log (v i a / u i a) = -Real.log (u i a / v i a) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hterm_eq
      have hmul := mul_lt_mul_of_pos_left hlt hva
      rw [mul_sub, mul_div_cancel₀ _ hva.ne', mul_one] at hmul
      linarith
    intro i a
    by_cases hva : 0 < v i a
    · exact hpos_eq i a hva
    · have hv0 : v i a = 0 := le_antisymm (not_lt.mp hva) ((hv_mem i).1 a)
      -- Sum of u over {v > 0} is already 1!
      have hu_pos_sum : ∑ b ∈ Finset.univ.filter (fun b : α => 0 < v i b), u i b = 1 := by
        have h1 : ∑ b ∈ Finset.univ.filter (fun b : α => 0 < v i b), u i b =
            ∑ b ∈ Finset.univ.filter (fun b : α => 0 < v i b), v i b :=
          Finset.sum_congr rfl fun b hb => (hpos_eq i b (Finset.mem_filter.mp hb).2).symm
        rw [h1, ← (hv_mem i).2]
        refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
        exact le_antisymm (not_lt.mp (by simpa using hb)) ((hv_mem i).1 b)
      have ha_not : a ∉ Finset.univ.filter (fun b : α => 0 < v i b) := by simpa using hva
      have hu0_le : u i a + 1 ≤ 1 := by
        have hsub : insert a (Finset.univ.filter (fun b : α => 0 < v i b)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => (hu i).1 b
        rw [Finset.sum_insert ha_not, hu_pos_sum, (hu i).2] at hle
        exact hle
      have hu0 : u i a = 0 := le_antisymm (by linarith) ((hu i).1 a)
      rw [hv0, hu0]
  -- Step B: Prove SatisfiesBL μ
  have hBL : SatisfiesBL μ := by
    refine ⟨hμ_nonneg, hμ_sum, ?_⟩
    intro f hf
    let Z : Fin 3 → ℝ := fun i => ∑ x, μ x * (f i (x i)) ^ pExp
    have hZ_eq : ∀ i, Z i = ∑ a : α, u i a * (f i a) ^ pExp := by
      intro i
      dsimp [Z]
      rw [sum_mul_coord μ i (fun a => (f i a) ^ pExp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show marg μ i a = v i a from rfl, hvu i a]
    have hZ_nonneg : ∀ i, 0 ≤ Z i := fun i =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hμ_nonneg x) (Real.rpow_nonneg (hf i _) _)
    by_cases hzero : ∃ i : Fin 3, Z i = 0
    · obtain ⟨i0, hi0⟩ := hzero
      have hterm0 : ∀ x, μ x * ∏ i : Fin 3, f i (x i) = 0 := by
        intro x
        by_cases hμx : μ x = 0
        · simp [hμx]
        · have hμpos : 0 < μ x := lt_of_le_of_ne (hμ_nonneg x) (Ne.symm hμx)
          have hfx0 : μ x * (f i0 (x i0)) ^ pExp = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
              mul_nonneg (hμ_nonneg y) (Real.rpow_nonneg (hf i0 _) _)).mp hi0 x (Finset.mem_univ x)
          have hpow0 : (f i0 (x i0)) ^ pExp = 0 := (mul_eq_zero.mp hfx0).resolve_left hμx
          have hf0 : f i0 (x i0) = 0 := by
            by_contra hne
            have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (hf i0 _) (Ne.symm hne)) pExp
            linarith
          rw [Finset.prod_eq_zero (Finset.mem_univ i0) hf0, mul_zero]
      rw [Finset.sum_eq_zero fun x _ => hterm0 x]
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hZ_nonneg i) _
    · push Not at hzero
      have hZ_pos : ∀ i, 0 < Z i := fun i => lt_of_le_of_ne (hZ_nonneg i) (Ne.symm (hzero i))
      let w : Fin 3 → α → ℝ := fun i a => u i a * (f i a) ^ pExp / Z i
      have hw_mem : w ∈ Simplex3 α := by
        intro i
        refine ⟨fun a => div_nonneg (mul_nonneg ((hu i).1 a) (Real.rpow_nonneg (hf i a) _)) (hZ_pos i).le, ?_⟩
        dsimp [w]
        rw [← Finset.sum_div, ← hZ_eq i, div_self (hZ_pos i).ne']
      have hKw_le : Ksum S w ≤ Ksum S u := hmax hw_mem
      have hKw_eq : Ksum S w =
          (Ksum S u / ∏ i : Fin 3, (Z i) ^ θ) * ∑ x, μ x * ∏ i : Fin 3, f i (x i) := by
        have hsum_eq : ∑ x, μ x * ∏ i : Fin 3, f i (x i) =
            ∑ x ∈ S, ((∏ i : Fin 3, (u i (x i)) ^ θ) / Ksum S u) * ∏ i : Fin 3, f i (x i) := by
          simp only [μ, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum_eq, Finset.mul_sum]
        conv_lhs => unfold Ksum
        refine Finset.sum_congr rfl fun x _ => ?_
        have hprod_w : ∏ i : Fin 3, (w i (x i)) ^ θ =
            (∏ i : Fin 3, (u i (x i)) ^ θ * f i (x i)) / ∏ i : Fin 3, (Z i) ^ θ := by
          rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp [w]
          rw [Real.div_rpow (mul_nonneg ((hu i).1 _) (Real.rpow_nonneg (hf i _) _)) (hZ_pos i).le,
            Real.mul_rpow ((hu i).1 _) (Real.rpow_nonneg (hf i _) _),
            ← Real.rpow_mul (hf i _), show pExp * θ = 1 by norm_num [pExp, θ], Real.rpow_one]
        rw [hprod_w, Finset.prod_mul_distrib]
        have hZprod_ne : (∏ i : Fin 3, (Z i) ^ θ) ≠ 0 :=
          (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hZ_pos i) _).ne'
        have hKu_ne : Ksum S u ≠ 0 := hKu_pos.ne'
        field_simp [hKu_ne, hZprod_ne]
      rw [hKw_eq] at hKw_le
      have hZprod_pos : 0 < ∏ i : Fin 3, (Z i) ^ θ :=
        Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hZ_pos i) _
      have hdiv_pos : 0 < Ksum S u / ∏ i : Fin 3, (Z i) ^ θ := div_pos hKu_pos hZprod_pos
      have hle2 : ∑ x, μ x * ∏ i : Fin 3, f i (x i) ≤ ∏ i : Fin 3, (Z i) ^ θ := by
        have h1 : (∑ x, μ x * ∏ i : Fin 3, f i (x i)) * (Ksum S u / ∏ i : Fin 3, (Z i) ^ θ) ≤ Ksum S u := by
          linarith
        have h2 := (le_div_iff₀ hdiv_pos).mpr h1
        have hsimp : Ksum S u / (Ksum S u / ∏ i : Fin 3, (Z i) ^ θ) = ∏ i : Fin 3, (Z i) ^ θ := by
          field_simp [hKu_pos.ne', hZprod_pos.ne']
        rwa [hsimp] at h2
      exact hle2
  -- Step C: Show every marginal atom u i a < 1 (hence max atom m < 1).
  have hlt1 : ∀ i : Fin 3, ∀ a : α, v i a < 1 := by
    intro i a
    rw [hvu i a]
    by_contra hge
    push Not at hge
    have hua1 : u i a = 1 := le_antisymm
      (by calc u i a ≤ ∑ b, u i b := Finset.single_le_sum (fun b _ => (hu i).1 b) (Finset.mem_univ a)
            _ = 1 := (hu i).2) hge
    have hu_other : ∀ b : α, b ≠ a → u i b = 0 := by
      intro b hba
      have hle : u i a + u i b ≤ 1 := by
        rw [← (hu i).2]
        have hsub : ({a, b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => (hu i).1 c
        rwa [Finset.sum_pair hba.symm] at hs
      linarith [(hu i).1 b]
    -- Ksum S u reduces to slice x i = a
    let Sa : Finset (Fin 3 → α) := S.filter (fun x => x i = a)
    have hK_slice : Ksum S u = ∑ x ∈ Sa, (u (i + 1) (x (i + 1))) ^ θ * (u (i + 2) (x (i + 2))) ^ θ := by
      unfold Ksum
      rw [← Finset.sum_subset (Finset.filter_subset (fun x : Fin 3 → α => x i = a) S)]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hxi : x i = a := (Finset.mem_filter.mp hx).2
        have h3 : ∏ j : Fin 3, (u j (x j)) ^ θ =
            (u i (x i)) ^ θ * (u (i + 1) (x (i + 1))) ^ θ * (u (i + 2) (x (i + 2))) ^ θ := by
          fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
        rw [h3, hxi, hua1, Real.one_rpow, one_mul]
      · intro x hxS hxSa
        have hne : x i ≠ a := by simpa [Sa, hxS] using hxSa
        have h0 : (u i (x i)) ^ θ = 0 := by rw [hu_other (x i) hne]; exact Real.zero_rpow (by norm_num [θ])
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have hterm_le : ∀ x ∈ Sa,
        (u (i + 1) (x (i + 1))) ^ θ * (u (i + 2) (x (i + 2))) ^ θ ≤
        (1 / 2 : ℝ) * u (i + 1) (x (i + 1)) + (1 / 2 : ℝ) * u (i + 2) (x (i + 2)) := by
      intro x _
      have h1_nn := (hu (i + 1)).1 (x (i + 1))
      have h2_nn := (hu (i + 2)).1 (x (i + 2))
      have h1_le1 : u (i + 1) (x (i + 1)) ≤ 1 := by
        calc u (i + 1) (x (i + 1)) ≤ ∑ b, u (i + 1) b :=
              Finset.single_le_sum (fun b _ => (hu (i + 1)).1 b) (Finset.mem_univ _)
          _ = 1 := (hu (i + 1)).2
      have h2_le1 : u (i + 2) (x (i + 2)) ≤ 1 := by
        calc u (i + 2) (x (i + 2)) ≤ ∑ b, u (i + 2) b :=
              Finset.single_le_sum (fun b _ => (hu (i + 2)).1 b) (Finset.mem_univ _)
          _ = 1 := (hu (i + 2)).2
      have hp1 : (u (i + 1) (x (i + 1))) ^ θ ≤ (u (i + 1) (x (i + 1))) ^ (1 / 2 : ℝ) := by
        by_cases hz : u (i + 1) (x (i + 1)) = 0
        · rw [hz, Real.zero_rpow (by norm_num [θ]), Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne h1_nn (Ne.symm hz)) h1_le1 (by norm_num [θ])
      have hp2 : (u (i + 2) (x (i + 2))) ^ θ ≤ (u (i + 2) (x (i + 2))) ^ (1 / 2 : ℝ) := by
        by_cases hz : u (i + 2) (x (i + 2)) = 0
        · rw [hz, Real.zero_rpow (by norm_num [θ]), Real.zero_rpow (by norm_num)]
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne h2_nn (Ne.symm hz)) h2_le1 (by norm_num [θ])
      have hprod := mul_le_mul hp1 hp2 (Real.rpow_nonneg h2_nn _) (Real.rpow_nonneg h1_nn _)
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) h1_nn h2_nn (by norm_num)
      linarith
    have hinj1 : Set.InjOn (fun x : Fin 3 → α => x (i + 1)) (Sa : Set (Fin 3 → α)) := by
      intro x hx y hy heq
      dsimp only at heq
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      rcases twoComp_slice_strict hS hx'.1 hy'.1 hne (hx'.2.trans hy'.2.symm) with ⟨h, _⟩ | ⟨h, _⟩
      · exact lt_irrefl _ (heq ▸ h)
      · exact lt_irrefl _ (heq ▸ h)
    have hinj2 : Set.InjOn (fun x : Fin 3 → α => x (i + 2)) (Sa : Set (Fin 3 → α)) := by
      intro x hx y hy heq
      dsimp only at heq
      by_contra hne
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      rcases twoComp_slice_strict hS hx'.1 hy'.1 hne (hx'.2.trans hy'.2.symm) with ⟨_, h⟩ | ⟨_, h⟩
      · exact lt_irrefl _ (heq ▸ h)
      · exact lt_irrefl _ (heq ▸ h)
    have hs1 : ∑ x ∈ Sa, u (i + 1) (x (i + 1)) ≤ 1 := by
      rw [← (hu (i + 1)).2, ← Finset.sum_image (fun x hx y hy h => hinj1 hx hy h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => (hu (i + 1)).1 b
    have hs2 : ∑ x ∈ Sa, u (i + 2) (x (i + 2)) ≤ 1 := by
      rw [← (hu (i + 2)).2, ← Finset.sum_image (fun x hx y hy h => hinj2 hx hy h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => (hu (i + 2)).1 b
    have hK_le : Ksum S u ≤ 1 := by
      rw [hK_slice]
      calc ∑ x ∈ Sa, (u (i + 1) (x (i + 1))) ^ θ * (u (i + 2) (x (i + 2))) ^ θ
          ≤ ∑ x ∈ Sa, ((1 / 2 : ℝ) * u (i + 1) (x (i + 1)) + (1 / 2 : ℝ) * u (i + 2) (x (i + 2))) :=
            Finset.sum_le_sum hterm_le
        _ = (1 / 2 : ℝ) * (∑ x ∈ Sa, u (i + 1) (x (i + 1))) +
            (1 / 2 : ℝ) * (∑ x ∈ Sa, u (i + 2) (x (i + 2))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 1 := by linarith
    linarith
  -- Since α is nonempty (as ∑ a, u 0 a = 1), take m = max_{i, a} v i a
  have hne : (Finset.univ : Finset (Fin 3 × α)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hα_empty : (Finset.univ : Finset α) = ∅ := by
      ext a
      simp only [Finset.notMem_empty, iff_false]
      intro ha
      have : ((0 : Fin 3), a) ∈ (Finset.univ : Finset (Fin 3 × α)) := Finset.mem_univ _
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    have h0 := (hu 0).2
    rw [hα_empty, Finset.sum_empty] at h0
    norm_num at h0
  let m : ℝ := Finset.univ.sup' hne (fun p : Fin 3 × α => v p.1 p.2)
  refine ⟨μ, m, hBL, hμ_supp, ?_, ?_, ?_⟩
  · obtain ⟨p0, hp0⟩ := hne
    exact le_trans ((hv_mem p0.1).1 p0.2) (Finset.le_sup' (f := fun p : Fin 3 × α => v p.1 p.2) hp0)
  · exact (Finset.sup'_lt_iff hne).mpr fun p _ => hlt1 p.1 p.2
  · intro i a
    exact Finset.le_sup' (f := fun p : Fin 3 × α => v p.1 p.2) (Finset.mem_univ (i, a))

/-! ### 4. Lexicographic tensorization -/

private def prodTriple {α β : Type*} (x : Fin 3 → α) (y : Fin 3 → β) : Fin 3 → α ×ₗ β :=
  fun i => toLex (x i, y i)

private def splitTriple {α β : Type*} (z : Fin 3 → α ×ₗ β) : (Fin 3 → α) × (Fin 3 → β) :=
  (fun i => (ofLex (z i)).1, fun i => (ofLex (z i)).2)

private def tripleEquiv (α β : Type*) : ((Fin 3 → α) × (Fin 3 → β)) ≃ (Fin 3 → α ×ₗ β) where
  toFun p := prodTriple p.1 p.2
  invFun z := splitTriple z
  left_inv p := by ext i <;> rfl
  right_inv z := by ext i; rfl

private lemma prod_twoComp {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    {S : Finset (Fin 3 → α)} {T : Finset (Fin 3 → β)}
    (hS : TwoComp S) (hT : TwoComp T) :
    TwoComp ((S ×ˢ T).map (tripleEquiv α β).toEmbedding) := by
  intro u hu v hv huv
  rcases Finset.mem_map.mp hu with ⟨⟨x, y⟩, hxy, rfl⟩
  rcases Finset.mem_map.mp hv with ⟨⟨x', y'⟩, hxy', rfl⟩
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
  by_cases hxx : x = x'
  · subst hxx
    have hyy : y ≠ y' := fun h => huv (by subst h; rfl)
    rcases hT y hy y' hy' hyy with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · exact Or.inl ⟨i, j, hij, Prod.Lex.right _ hi, Prod.Lex.right _ hj⟩
    · exact Or.inr ⟨i, j, hij, Prod.Lex.right _ hi, Prod.Lex.right _ hj⟩
  · rcases hS x hx x' hx' hxx with ⟨i, j, hij, hi, hj⟩ | ⟨i, j, hij, hi, hj⟩
    · exact Or.inl ⟨i, j, hij, Prod.Lex.left _ _ hi, Prod.Lex.left _ _ hj⟩
    · exact Or.inr ⟨i, j, hij, Prod.Lex.left _ _ hi, Prod.Lex.left _ _ hj⟩

private lemma prod_BL {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {μ₁ : (Fin 3 → α) → ℝ} {μ₂ : (Fin 3 → β) → ℝ}
    (h₁ : SatisfiesBL μ₁) (h₂ : SatisfiesBL μ₂)
    {m₁ m₂ : ℝ} (hm₁ : ∀ i a, marg μ₁ i a ≤ m₁) (hm₂ : ∀ i b, marg μ₂ i b ≤ m₂)
    (hm₁_nn : 0 ≤ m₁) (_hm₂_nn : 0 ≤ m₂) :
    let μ : (Fin 3 → α ×ₗ β) → ℝ := fun z => μ₁ (splitTriple z).1 * μ₂ (splitTriple z).2
    SatisfiesBL μ ∧ (∀ i w, marg μ i w ≤ m₁ * m₂) := by
  intro μ
  have hμ_nn : ∀ z, 0 ≤ μ z := fun z => mul_nonneg (h₁.1 _) (h₂.1 _)
  have hsum_split : ∀ (g : (Fin 3 → α ×ₗ β) → ℝ),
      ∑ z : Fin 3 → α ×ₗ β, g z =
      ∑ x : Fin 3 → α, ∑ y : Fin 3 → β, g (prodTriple x y) := by
    intro g
    rw [← Equiv.sum_comp (tripleEquiv α β) g, Fintype.sum_prod_type]
    rfl
  have hμ_sum : ∑ z, μ z = 1 := by
    rw [hsum_split]
    have h1 : ∀ x, ∑ y : Fin 3 → β, μ (prodTriple x y) = μ₁ x * ∑ y, μ₂ y := fun x => by
      simp only [μ, splitTriple, prodTriple, ofLex_toLex, ← Finset.mul_sum]
    simp_rw [h1, h₂.2.1, mul_one, h₁.2.1]
  have hBL : SatisfiesBL μ := by
    refine ⟨hμ_nn, hμ_sum, ?_⟩
    intro f hf
    rw [hsum_split]
    have hinner : ∀ x : Fin 3 → α,
        ∑ y : Fin 3 → β, μ (prodTriple x y) * ∏ i : Fin 3, f i (prodTriple x y i) ≤
        μ₁ x * ∏ i : Fin 3, (∑ y : Fin 3 → β, μ₂ y * (f i (toLex (x i, y i))) ^ pExp) ^ θ := by
      intro x
      have hfact : ∑ y : Fin 3 → β, μ (prodTriple x y) * ∏ i : Fin 3, f i (prodTriple x y i) =
          μ₁ x * ∑ y : Fin 3 → β, μ₂ y * ∏ i : Fin 3, f i (toLex (x i, y i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [μ, splitTriple, prodTriple, mul_assoc]
      rw [hfact]
      exact mul_le_mul_of_nonneg_left
        (h₂.2.2 (fun i b => f i (toLex (x i, b))) (fun i b => hf i _)) (h₁.1 x)
    have hstep1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hinner x
    let g : Fin 3 → α → ℝ := fun i a => (∑ y : Fin 3 → β, μ₂ y * (f i (toLex (a, y i))) ^ pExp) ^ θ
    have hg_nn : ∀ i a, 0 ≤ g i a := fun i a =>
      Real.rpow_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (h₂.1 y) (Real.rpow_nonneg (hf i _) _)) _
    have hstep2 := h₁.2.2 g hg_nn
    refine hstep1.trans (hstep2.trans (le_of_eq ?_))
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    rw [hsum_split]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgp : (g i (x i)) ^ pExp = ∑ y : Fin 3 → β, μ₂ y * (f i (toLex (x i, y i))) ^ pExp := by
      dsimp [g]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun y _ => mul_nonneg (h₂.1 y) (Real.rpow_nonneg (hf i _) _)),
        show θ * pExp = 1 by norm_num [θ, pExp], Real.rpow_one]
    rw [hgp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [μ, splitTriple, prodTriple, mul_assoc]
  have hmarg : ∀ i w, marg μ i w ≤ m₁ * m₂ := by
    intro i w
    rcases hw_of : ofLex w with ⟨a, b⟩
    have hw : w = toLex (a, b) := by rw [← hw_of, toLex_ofLex]
    rw [hw]
    unfold marg
    have heq : ∑ z ∈ Finset.univ.filter (fun z : Fin 3 → α ×ₗ β => z i = toLex (a, b)), μ z =
        marg μ₁ i a * marg μ₂ i b := by
      have hrew : ∀ (P : (Fin 3 → α ×ₗ β) → Prop) [DecidablePred P],
          ∑ z ∈ Finset.univ.filter P, μ z = ∑ z, if P z then μ z else 0 := fun P _ => by
        rw [Finset.sum_filter]
      rw [hrew, hsum_split]
      unfold marg
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hx : x i = a <;> by_cases hy : y i = b <;>
        simp [μ, splitTriple, prodTriple, hx, hy]
    rw [heq]
    have hm1_nn' : 0 ≤ marg μ₁ i a := Finset.sum_nonneg fun x _ => h₁.1 x
    have hm2_nn' : 0 ≤ marg μ₂ i b := Finset.sum_nonneg fun y _ => h₂.1 y
    exact mul_le_mul (hm₁ i a) (hm₂ i b) hm2_nn' hm₁_nn
  exact ⟨hBL, hmarg⟩

/-! ### 5. Median cut and pushforward to `Bool × Bool` -/

private def bSign (b : Bool) : ℝ := if b then 1 else -1

private lemma bSign_sq (b : Bool) : (bSign b) ^ 2 = 1 := by cases b <;> norm_num [bSign]

private abbrev State := Bool × Bool
private abbrev Omega := Fin 3 → State

private def Admissible (ω : Omega) : Prop :=
  ∀ i : Fin 3,
    bSign (ω i).2 * (bSign (ω (i + 1)).1 - bSign (ω (i + 2)).1) =
      1 - bSign (ω (i + 1)).1 * bSign (ω (i + 2)).1

private lemma admissible_agree {ω : Omega} (hω : Admissible ω)
    (ho : (ω 0).2 = (ω 1).2 ∧ (ω 1).2 = (ω 2).2) :
    (ω 0).1 = (ω 1).1 ∧ (ω 1).1 = (ω 2).1 := by
  have h0 := hω 0
  have h1 := hω 1
  have h2 := hω 2
  rcases ho with ⟨ho01, ho12⟩
  cases hb0 : (ω 0).1 <;> cases hb1 : (ω 1).1 <;> cases hb2 : (ω 2).1 <;>
    cases ho0 : (ω 0).2 <;>
    simp only [Fin.reduceAdd, hb0, hb1, hb2, ← ho12, ← ho01, ho0, bSign,
      Bool.false_eq_true, ite_true, ite_false] at h0 h1 h2 ⊢ <;>
    first | exact ⟨trivial, trivial⟩ |
      (norm_num at h0; done) | (norm_num at h1; done) | (norm_num at h2)

private lemma median_pushforward {α : Type*} [Fintype α] [LinearOrder α]
    {S : Finset (Fin 3 → α)} (hS : TwoComp S)
    {μ : (Fin 3 → α) → ℝ} (hBL : SatisfiesBL μ) (hsupp : ∀ x, x ∉ S → μ x = 0)
    {ε : ℝ} (hε : ∀ i a, marg μ i a ≤ ε) :
    ∃ ν : Omega → ℝ,
      SatisfiesBL ν ∧ (∀ ω, ¬ Admissible ω → ν ω = 0) ∧
      (∀ i : Fin 3, |∑ ω : Omega, ν ω * bSign (ω i).1| ≤ 2 * ε) := by
  have hne_α : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := sum_marg μ 0
    rw [hBL.2.1, hemp, Finset.sum_empty] at h0
    norm_num at h0
  -- Choose median threshold k i on each axis
  have hk_ex : ∀ i : Fin 3, ∃ k : α,
      (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (· ≤ k), marg μ i a ∧
      ∑ a ∈ Finset.univ.filter (· ≤ k), marg μ i a ≤ 1 / 2 + ε := by
    intro i
    let F : Finset α := Finset.univ.filter (fun b => (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (· ≤ b), marg μ i a)
    have hF_ne : F.Nonempty := by
      let top := Finset.univ.max' hne_α
      refine ⟨top, Finset.mem_filter.mpr ⟨Finset.mem_univ top, ?_⟩⟩
      have hall : Finset.univ.filter (· ≤ top) = Finset.univ := by
        ext a; simp [top, Finset.le_max']
      rw [hall, sum_marg, hBL.2.1]
      norm_num
    let k := F.min' hF_ne
    have hk_mem : k ∈ F := Finset.min'_mem F hF_ne
    have hge : (1 / 2 : ℝ) ≤ ∑ a ∈ Finset.univ.filter (· ≤ k), marg μ i a :=
      (Finset.mem_filter.mp hk_mem).2
    have hlt_sum : ∑ a ∈ Finset.univ.filter (· < k), marg μ i a ≤ 1 / 2 := by
      by_cases hlt_ne : (Finset.univ.filter (· < k)).Nonempty
      · let prev := (Finset.univ.filter (· < k)).max' hlt_ne
        have hprev_lt : prev < k := (Finset.mem_filter.mp (Finset.max'_mem _ hlt_ne)).2
        have hprev_notF : prev ∉ F := fun h => not_lt.mpr (Finset.min'_le F prev h) hprev_lt
        have hprev_lt_half : ∑ a ∈ Finset.univ.filter (· ≤ prev), marg μ i a < 1 / 2 := by
          simpa [F] using hprev_notF
        have hset_eq : Finset.univ.filter (· < k) = Finset.univ.filter (· ≤ prev) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ha => Finset.le_max' _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩),
                 fun ha => lt_of_le_of_lt ha hprev_lt⟩
        rw [hset_eq]
        exact hprev_lt_half.le
      · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
        rw [hlt_ne, Finset.sum_empty]
        norm_num
    have hsplit : ∑ a ∈ Finset.univ.filter (· ≤ k), marg μ i a =
        marg μ i k + ∑ a ∈ Finset.univ.filter (· < k), marg μ i a := by
      have hdisj : k ∉ Finset.univ.filter (· < k) := by simp
      have hset : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
      rw [hset, Finset.sum_insert hdisj]
    exact ⟨k, hge, by linarith [hε i k]⟩
  choose k hk_lo hk_hi using hk_ex
  let B : Fin 3 → α → Bool := fun i a => decide (k i < a)
  let O : Fin 3 → α → Bool := fun i a =>
    decide (∃ x ∈ S, x i = a ∧ B (i + 1) (x (i + 1)) = true ∧ B (i + 2) (x (i + 2)) = false)
  let φ : (Fin 3 → α) → Omega := fun x i => (B i (x i), O i (x i))
  have hφ_adm : ∀ x ∈ S, Admissible (φ x) := by
    intro x hx i
    dsimp [φ]
    by_cases h1 : B (i + 1) (x (i + 1)) = true <;> by_cases h2 : B (i + 2) (x (i + 2)) = true
    · simp [h1, h2, bSign]
    · have h2f : B (i + 2) (x (i + 2)) = false := Bool.eq_false_iff.mpr h2
      have ho : O i (x i) = true := by
        simp only [O, decide_eq_true_eq]
        exact ⟨x, hx, rfl, h1, h2f⟩
      simp [h1, h2f, ho, bSign]
    · have h1f : B (i + 1) (x (i + 1)) = false := Bool.eq_false_iff.mpr h1
      have ho : O i (x i) = false := by
        simp only [O, decide_eq_false_iff_not]
        rintro ⟨y, hy, hyi, hy1, hy2⟩
        have hx1 : x (i + 1) ≤ k (i + 1) := by simpa [B] using h1f
        have hx2 : k (i + 2) < x (i + 2) := by simpa [B] using h2
        have hy1' : k (i + 1) < y (i + 1) := by simpa [B] using hy1
        have hy2' : y (i + 2) ≤ k (i + 2) := by simpa [B] using hy2
        have hlt1 : x (i + 1) < y (i + 1) := lt_of_le_of_lt hx1 hy1'
        have hlt2 : y (i + 2) < x (i + 2) := lt_of_le_of_lt hy2' hx2
        have hxy : x ≠ y := fun h => by subst h; exact lt_irrefl _ hlt1
        rcases twoComp_slice_strict hS hx hy hxy hyi.symm with ⟨_, hc⟩ | ⟨hc, _⟩
        · exact lt_asymm hlt2 hc
        · exact lt_asymm hlt1 hc
      simp [h1f, h2, ho, bSign]
    · have h1f : B (i + 1) (x (i + 1)) = false := Bool.eq_false_iff.mpr h1
      have h2f : B (i + 2) (x (i + 2)) = false := Bool.eq_false_iff.mpr h2
      simp [h1f, h2f, bSign]
  let ν : Omega → ℝ := fun ω => ∑ x ∈ Finset.univ.filter (fun x => φ x = ω), μ x
  have hpush : ∀ g : Omega → ℝ, ∑ ω : Omega, ν ω * g ω = ∑ x : Fin 3 → α, μ x * g (φ x) := by
    intro g
    simp only [ν, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine ⟨fun ω => Finset.sum_nonneg fun x _ => hBL.1 x, ?_, ?_⟩
    · simpa using (hpush (fun _ => 1)).trans (by simpa using hBL.2.1)
    · intro f hf
      rw [hpush]
      have hle := hBL.2.2 (fun i a => f i (B i a, O i a)) (fun i a => hf i _)
      refine hle.trans (le_of_eq ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      exact (hpush (fun ω => (f i (ω i)) ^ pExp)).symm
  · intro ω hnot
    apply Finset.sum_eq_zero
    intro x hx
    have hfx : φ x = ω := (Finset.mem_filter.mp hx).2
    by_cases hxS : x ∈ S
    · exact absurd (hfx ▸ hφ_adm x hxS) hnot
    · exact hsupp x hxS
  · intro i
    rw [hpush, sum_mul_coord μ i (fun a => bSign (B i a))]
    have hsplit : ∑ a : α, marg μ i a * bSign (B i a) =
        1 - 2 * ∑ a ∈ Finset.univ.filter (· ≤ k i), marg μ i a := by
      have h1 : ∀ a : α, marg μ i a * bSign (B i a) =
          marg μ i a - 2 * (if a ≤ k i then marg μ i a else 0) := by
        intro a
        by_cases hle : a ≤ k i
        · have hBf : B i a = false := by simp [B, not_lt.mpr hle]
          simp [hle, hBf, bSign]; ring
        · have hBt : B i a = true := by simp [B, lt_of_not_ge hle]
          simp [hle, hBt, bSign]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, sum_marg, hBL.2.1]
    rw [hsplit, abs_le]
    constructor <;> linarith [hk_lo i, hk_hi i]

/-! ### 6. Limit distribution on `Omega` with exact balanced marginals -/

private lemma exists_balanced_law {N : ℕ} {S : Finset (Fin 3 → Fin N)} (hS : TwoComp S)
    {u0 : Fin 3 → Fin N → ℝ} (hu0 : u0 ∈ Simplex3 (Fin N)) (hgt : 1 < Ksum S u0) :
    ∃ ν : Omega → ℝ,
      SatisfiesBL ν ∧ (∀ ω, ¬ Admissible ω → ν ω = 0) ∧
      (∀ i : Fin 3, ∑ ω : Omega, ν ω * bSign (ω i).1 = 0) := by
  obtain ⟨μ0, m, hBL0, hsupp0, hm0, hm1, hmarg0⟩ := gibbs_from_violation hS hu0 hgt
  -- Build a sequence of laws ν_h on Omega with |E[B_i]| ≤ 2 * m^(h+1)
  have hseq : ∀ h : ℕ, ∃ ν : Omega → ℝ,
      SatisfiesBL ν ∧ (∀ ω, ¬ Admissible ω → ν ω = 0) ∧
      (∀ i : Fin 3, |∑ ω : Omega, ν ω * bSign (ω i).1| ≤ 2 * m ^ (h + 1)) := by
    have hpow : ∀ h : ℕ, ∃ (α : Type) (_ : Fintype α) (_ : LinearOrder α)
        (Sh : Finset (Fin 3 → α)) (μh : (Fin 3 → α) → ℝ),
        TwoComp Sh ∧ SatisfiesBL μh ∧ (∀ x, x ∉ Sh → μh x = 0) ∧
        (∀ i a, marg μh i a ≤ m ^ (h + 1)) := by
      intro h
      induction h with
      | zero =>
        exact ⟨Fin N, inferInstance, inferInstance, S, μ0, hS, hBL0, hsupp0,
          by simpa using hmarg0⟩
      | succ h ih =>
        obtain ⟨α, instF, instL, Sh, μh, hSh, hBLh, hsupph, hmargh⟩ := ih
        let _ : Fintype α := instF
        let _ : LinearOrder α := instL
        let _ : DecidableEq α := inferInstance
        have hcomp := prod_twoComp hSh hS
        have hprod := prod_BL hBLh hBL0 hmargh hmarg0 (pow_nonneg hm0 _) hm0
        refine ⟨α ×ₗ Fin N, inferInstance, inferInstance,
          (Sh ×ˢ S).map (tripleEquiv α (Fin N)).toEmbedding,
          fun z => μh (splitTriple z).1 * μ0 (splitTriple z).2,
          hcomp, hprod.1, ?_, ?_⟩
        · intro z hz
          have hnot : splitTriple z ∉ Sh ×ˢ S := by
            intro hmem
            apply hz
            exact Finset.mem_map.mpr ⟨splitTriple z, hmem, (tripleEquiv α (Fin N)).right_inv z⟩
          rcases not_and_or.mp (by simpa [Finset.mem_product] using hnot) with h1 | h2
          · dsimp only; rw [hsupph _ h1, zero_mul]
          · dsimp only; rw [hsupp0 _ h2, mul_zero]
        · intro i w
          simpa [pow_succ] using hprod.2 i w
    intro h
    obtain ⟨α, instF, instL, Sh, μh, hSh, hBLh, hsupph, hmargh⟩ := hpow h
    let _ : Fintype α := instF
    let _ : LinearOrder α := instL
    exact median_pushforward hSh hBLh hsupph hmargh
  choose νseq hBLseq hsuppseq hbalseq using hseq
  -- Extract convergent subsequence in compact box [0, 1]^Omega
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Omega => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem_box : ∀ h, νseq h ∈ Set.pi Set.univ (fun _ : Omega => Set.Icc (0 : ℝ) 1) := by
    intro h ω _
    refine ⟨(hBLseq h).1 ω, ?_⟩
    calc νseq h ω ≤ ∑ ω', νseq h ω' :=
          Finset.single_le_sum (fun ω' _ => (hBLseq h).1 ω') (Finset.mem_univ ω)
      _ = 1 := (hBLseq h).2.1
  obtain ⟨ν, _, φ, hφ_mono, hφ_tend⟩ := hcomp_box.tendsto_subseq hmem_box
  have hpt_tend : ∀ ω : Omega, Tendsto (fun n => νseq (φ n) ω) atTop (nhds (ν ω)) :=
    fun ω => (tendsto_pi_nhds.mp hφ_tend) ω
  refine ⟨ν, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ω
      exact ge_of_tendsto (hpt_tend ω) (Eventually.of_forall fun n => (hBLseq (φ n)).1 ω)
    · have hsum_t : Tendsto (fun n => ∑ ω : Omega, νseq (φ n) ω) atTop (nhds (∑ ω : Omega, ν ω)) :=
        tendsto_sum_finset Finset.univ (fun ω n => νseq (φ n) ω) ν fun ω _ => hpt_tend ω
      have hconst : (fun n => ∑ ω : Omega, νseq (φ n) ω) = fun _ => (1 : ℝ) := by
        ext n; exact (hBLseq (φ n)).2.1
      rw [hconst] at hsum_t
      exact tendsto_nhds_unique hsum_t tendsto_const_nhds
    · intro f hf
      have hlhs_t : Tendsto (fun n => ∑ ω : Omega, νseq (φ n) ω * ∏ i : Fin 3, f i (ω i))
          atTop (nhds (∑ ω : Omega, ν ω * ∏ i : Fin 3, f i (ω i))) :=
        tendsto_sum_finset Finset.univ (fun ω n => νseq (φ n) ω * ∏ i : Fin 3, f i (ω i)) _
          fun ω _ => (hpt_tend ω).mul_const _
      have hrhs_t : Tendsto (fun n => ∏ i : Fin 3, (∑ ω : Omega, νseq (φ n) ω * (f i (ω i)) ^ pExp) ^ θ)
          atTop (nhds (∏ i : Fin 3, (∑ ω : Omega, ν ω * (f i (ω i)) ^ pExp) ^ θ)) := by
        refine tendsto_prod_finset Finset.univ
          (fun i n => (∑ ω : Omega, νseq (φ n) ω * (f i (ω i)) ^ pExp) ^ θ) _ fun i _ => ?_
        have hinner : Tendsto (fun n => ∑ ω : Omega, νseq (φ n) ω * (f i (ω i)) ^ pExp)
            atTop (nhds (∑ ω : Omega, ν ω * (f i (ω i)) ^ pExp)) :=
          tendsto_sum_finset Finset.univ (fun ω n => νseq (φ n) ω * (f i (ω i)) ^ pExp) _
            fun ω _ => (hpt_tend ω).mul_const _
        exact hinner.rpow_const (Or.inr (by norm_num [θ]))
      exact le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall fun n => (hBLseq (φ n)).2.2 f hf)
  · intro ω hnot
    have hconst : (fun n => νseq (φ n) ω) = fun _ => (0 : ℝ) := by
      ext n; exact hsuppseq (φ n) ω hnot
    have ht := hpt_tend ω
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · intro i
    have hsum_t : Tendsto (fun n => |∑ ω : Omega, νseq (φ n) ω * bSign (ω i).1|)
        atTop (nhds |∑ ω : Omega, ν ω * bSign (ω i).1|) :=
      (tendsto_sum_finset Finset.univ (fun ω n => νseq (φ n) ω * bSign (ω i).1) _
        fun ω _ => (hpt_tend ω).mul_const _).abs
    have hrhs_t : Tendsto (fun n => 2 * m ^ (φ n + 1)) atTop (nhds 0) := by
      have hm_t : Tendsto (fun k : ℕ => m ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1
      have hcomp : Tendsto (fun n => m ^ (φ n + 1)) atTop (nhds 0) :=
        hm_t.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      simpa using hcomp.const_mul (2 : ℝ)
    have hle0 : |∑ ω : Omega, ν ω * bSign (ω i).1| ≤ 0 :=
      le_of_tendsto_of_tendsto hsum_t hrhs_t (Eventually.of_forall fun n => hbalseq (φ n) i)
    exact abs_nonpos_iff.mp hle0

/-! ### 7. Variance inequality (11) from Brascamp–Lieb (10) -/

private lemma variance_ineq {ν : Omega → ℝ} (hBL : SatisfiesBL ν)
    (g : Fin 3 → State → ℝ)
    (hmean : ∀ i : Fin 3, ∑ ω : Omega, ν ω * g i (ω i) = 0) :
    2 * ∑ i : Fin 3, (∑ ω : Omega, ν ω * (g i (ω i) * g (i + 1) (ω (i + 1)))) ≤
      rParam * ∑ i : Fin 3, (∑ ω : Omega, ν ω * (g i (ω i)) ^ 2) := by
  let M : ℝ := 1 + ∑ i : Fin 3, ∑ s : State, |g i s|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin 3, ∑ s : State, |g i s| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => abs_nonneg _
    linarith
  have hg_le : ∀ i s, |g i s| ≤ M := by
    intro i s
    have h1 : |g i s| ≤ ∑ s' : State, |g i s'| :=
      Finset.single_le_sum (f := fun s' : State => |g i s'|) (fun s' _ => abs_nonneg _) (Finset.mem_univ s)
    have h2 : ∑ s' : State, |g i s'| ≤ ∑ j : Fin 3, ∑ s' : State, |g j s'| :=
      Finset.single_le_sum (f := fun j : Fin 3 => ∑ s' : State, |g j s'|)
        (fun j _ => Finset.sum_nonneg fun s' _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  let E2 : Fin 3 → ℝ := fun i => ∑ ω : Omega, ν ω * (g i (ω i)) ^ 2
  let E3 : Fin 3 → ℝ := fun i => ∑ ω : Omega, ν ω * |g i (ω i)| ^ 3
  let C2 : ℝ := ∑ i : Fin 3, (∑ ω : Omega, ν ω * (g i (ω i) * g (i + 1) (ω (i + 1))))
  let C3 : ℝ := ∑ ω : Omega, ν ω * (g 0 (ω 0) * g 1 (ω 1) * g 2 (ω 2))
  -- For 0 < t ≤ 1 / (2M), apply hBL to f i s = 1 + t * g i s
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 / (2 * M) →
      C2 + t * C3 ≤
      (rParam / 2) * (E2 0 + E2 1 + E2 2) +
      t * ((2 / pExp) * (E3 0 + E3 1 + E3 2) +
        ((rParam / 2) * E2 0 + (2 / pExp) * t * E3 0) * ((rParam / 2) * E2 1 + (2 / pExp) * t * E3 1) * t +
        ((rParam / 2) * E2 1 + (2 / pExp) * t * E3 1) * ((rParam / 2) * E2 2 + (2 / pExp) * t * E3 2) * t +
        ((rParam / 2) * E2 2 + (2 / pExp) * t * E3 2) * ((rParam / 2) * E2 0 + (2 / pExp) * t * E3 0) * t +
        ((rParam / 2) * E2 0 + (2 / pExp) * t * E3 0) * ((rParam / 2) * E2 1 + (2 / pExp) * t * E3 1) *
          ((rParam / 2) * E2 2 + (2 / pExp) * t * E3 2) * t ^ 3) := by
    intro t ht htM
    have htg : ∀ i s, |t * g i s| ≤ 1 / 2 := by
      intro i s
      rw [abs_mul, abs_of_pos ht]
      calc t * |g i s| ≤ (1 / (2 * M)) * M := mul_le_mul htM (hg_le i s) (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    have hf_nn : ∀ i s, 0 ≤ 1 + t * g i s := fun i s => by linarith [(abs_le.mp (htg i s)).1]
    have hbl := hBL.2.2 (fun i s => 1 + t * g i s) hf_nn
    -- Expand LHS
    have hlhs : ∑ ω : Omega, ν ω * ∏ i : Fin 3, (1 + t * g i (ω i)) =
        1 + t ^ 2 * C2 + t ^ 3 * C3 := by
      have hexp : ∀ ω : Omega,
          ν ω * ∏ i : Fin 3, (1 + t * g i (ω i)) =
          ν ω + t * (ν ω * g 0 (ω 0) + ν ω * g 1 (ω 1) + ν ω * g 2 (ω 2)) +
          t ^ 2 * (ν ω * (g 0 (ω 0) * g 1 (ω 1)) + ν ω * (g 1 (ω 1) * g 2 (ω 2)) +
            ν ω * (g 2 (ω 2) * g 0 (ω 0))) +
          t ^ 3 * (ν ω * (g 0 (ω 0) * g 1 (ω 1) * g 2 (ω 2))) := by
        intro ω; simp [Fin.prod_univ_three]; ring
      simp_rw [hexp]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hBL.2.1, hmean 0, hmean 1, hmean 2]
      have hC2 : C2 = (∑ ω : Omega, ν ω * (g 0 (ω 0) * g 1 (ω 1))) +
          (∑ ω : Omega, ν ω * (g 1 (ω 1) * g 2 (ω 2))) +
          (∑ ω : Omega, ν ω * (g 2 (ω 2) * g 0 (ω 0))) := by
        simp [C2, Fin.sum_univ_three]
      rw [hC2]; ring
    -- Bound each factor on RHS
    let B : Fin 3 → ℝ := fun i => (rParam / 2) * E2 i + (2 / pExp) * t * E3 i
    have hfac : ∀ i : Fin 3,
        (∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp) ^ θ ≤ 1 + t ^ 2 * B i := by
      intro i
      have hsum_nn : 0 ≤ ∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp :=
        Finset.sum_nonneg fun ω _ => mul_nonneg (hBL.1 ω) (Real.rpow_nonneg (hf_nn i _) _)
      have htan := rpow_le_tangent hsum_nn (by norm_num [θ] : (0 : ℝ) ≤ θ) (by norm_num [θ] : θ ≤ 1)
      have hsum_le : ∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp ≤
          1 + (pExp * (pExp - 1) / 2) * t ^ 2 * E2 i + 2 * t ^ 3 * E3 i := by
        have hpt : ∀ ω : Omega,
            ν ω * (1 + t * g i (ω i)) ^ pExp ≤
            ν ω + pExp * t * (ν ω * g i (ω i)) +
            (pExp * (pExp - 1) / 2) * t ^ 2 * (ν ω * (g i (ω i)) ^ 2) +
            2 * t ^ 3 * (ν ω * |g i (ω i)| ^ 3) := by
          intro ω
          have h1 := rpow_pExp_upper (htg i (ω i))
          rw [abs_mul, abs_of_pos ht] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (hBL.1 ω)
          linarith [show ν ω * (1 + pExp * (t * g i (ω i)) +
              pExp * (pExp - 1) / 2 * (t * g i (ω i)) ^ 2 + 2 * (t * |g i (ω i)|) ^ 3) =
              ν ω + pExp * t * (ν ω * g i (ω i)) +
              (pExp * (pExp - 1) / 2) * t ^ 2 * (ν ω * (g i (ω i)) ^ 2) +
              2 * t ^ 3 * (ν ω * |g i (ω i)| ^ 3) by ring]
        calc ∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp
            ≤ ∑ ω : Omega, (ν ω + pExp * t * (ν ω * g i (ω i)) +
                (pExp * (pExp - 1) / 2) * t ^ 2 * (ν ω * (g i (ω i)) ^ 2) +
                2 * t ^ 3 * (ν ω * |g i (ω i)| ^ 3)) := Finset.sum_le_sum fun ω _ => hpt ω
          _ = 1 + (pExp * (pExp - 1) / 2) * t ^ 2 * E2 i + 2 * t ^ 3 * E3 i := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hBL.2.1, hmean i, E2, E3]
              ring
      have hθ_eq : θ * (pExp * (pExp - 1) / 2) = rParam / 2 := by norm_num [θ, pExp, rParam]
      have hθ_eq2 : θ * 2 = 2 / pExp := by norm_num [θ, pExp]
      calc (∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp) ^ θ
          ≤ 1 + θ * ((∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp) - 1) := htan
        _ ≤ 1 + θ * ((pExp * (pExp - 1) / 2) * t ^ 2 * E2 i + 2 * t ^ 3 * E3 i) := by
            have hθpos : (0 : ℝ) < θ := by norm_num [θ]
            nlinarith
        _ = 1 + t ^ 2 * B i := by
            dsimp [B]
            have : θ * ((pExp * (pExp - 1) / 2) * t ^ 2 * E2 i + 2 * t ^ 3 * E3 i) =
                (θ * (pExp * (pExp - 1) / 2)) * t ^ 2 * E2 i + (θ * 2) * t ^ 3 * E3 i := by ring
            rw [this, hθ_eq, hθ_eq2]; ring
    have hprod_le : ∏ i : Fin 3, (∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp) ^ θ ≤
        (1 + t ^ 2 * B 0) * (1 + t ^ 2 * B 1) * (1 + t ^ 2 * B 2) := by
      rw [Fin.prod_univ_three]
      have hnn : ∀ i : Fin 3, 0 ≤ (∑ ω : Omega, ν ω * (1 + t * g i (ω i)) ^ pExp) ^ θ := fun i =>
        Real.rpow_nonneg (Finset.sum_nonneg fun ω _ => mul_nonneg (hBL.1 ω) (Real.rpow_nonneg (hf_nn i _) _)) _
      have hBnn : ∀ i : Fin 3, 0 ≤ 1 + t ^ 2 * B i := fun i => (hnn i).trans (hfac i)
      exact mul_le_mul (mul_le_mul (hfac 0) (hfac 1) (hnn 1) (hBnn 0)) (hfac 2) (hnn 2)
        (mul_nonneg (hBnn 0) (hBnn 1))
    rw [hlhs] at hbl
    have hcomb := hbl.trans hprod_le
    have hsub : t ^ 2 * (C2 + t * C3) ≤
        t ^ 2 * ((rParam / 2) * (E2 0 + E2 1 + E2 2) +
          t * ((2 / pExp) * (E3 0 + E3 1 + E3 2) +
            B 0 * B 1 * t + B 1 * B 2 * t + B 2 * B 0 * t + B 0 * B 1 * B 2 * t ^ 3)) := by
      have hexpR : (1 + t ^ 2 * B 0) * (1 + t ^ 2 * B 1) * (1 + t ^ 2 * B 2) =
          1 + t ^ 2 * ((rParam / 2) * (E2 0 + E2 1 + E2 2) +
            t * ((2 / pExp) * (E3 0 + E3 1 + E3 2) +
              B 0 * B 1 * t + B 1 * B 2 * t + B 2 * B 0 * t + B 0 * B 1 * B 2 * t ^ 3)) := by
        dsimp [B]; ring
      linarith
    exact le_of_mul_le_mul_left hsub (sq_pos_of_pos ht)
  -- Take limit as t → 0⁺ along t_n = 1 / (2 * M * (n + 1))
  let tseq : ℕ → ℝ := fun n => 1 / (2 * M * ((n : ℝ) + 1))
  have ht_tend : Tendsto tseq atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ => 2 * M * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) h1
    have ht_eq : tseq = (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => 2 * M * ((n : ℝ) + 1)) := by
      ext n; simp [tseq]
    rw [ht_eq]
    exact tendsto_inv_atTop_zero.comp h2
  have hlhs_t : Tendsto (fun n => C2 + tseq n * C3) atTop (nhds C2) := by
    simpa using tendsto_const_nhds.add (ht_tend.mul_const C3)
  let Bf : Fin 3 → ℝ → ℝ := fun i t => (rParam / 2) * E2 i + (2 / pExp) * t * E3 i
  have hBf_cont : ∀ i : Fin 3, Continuous (Bf i) := fun i =>
    continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
  let Rfun : ℝ → ℝ := fun t =>
    (rParam / 2) * (E2 0 + E2 1 + E2 2) +
    t * ((2 / pExp) * (E3 0 + E3 1 + E3 2) +
      Bf 0 t * Bf 1 t * t + Bf 1 t * Bf 2 t * t + Bf 2 t * Bf 0 t * t +
      Bf 0 t * Bf 1 t * Bf 2 t * t ^ 3)
  have hR_cont : Continuous Rfun :=
    continuous_const.add (continuous_id.mul
      ((((continuous_const.add (((hBf_cont 0).mul (hBf_cont 1)).mul continuous_id)).add
        (((hBf_cont 1).mul (hBf_cont 2)).mul continuous_id)).add
        (((hBf_cont 2).mul (hBf_cont 0)).mul continuous_id)).add
        ((((hBf_cont 0).mul (hBf_cont 1)).mul (hBf_cont 2)).mul (continuous_pow 3))))
  have hrhs_t : Tendsto (fun n => Rfun (tseq n)) atTop (nhds ((rParam / 2) * (E2 0 + E2 1 + E2 2))) := by
    have h0 : Rfun 0 = (rParam / 2) * (E2 0 + E2 1 + E2 2) := by simp [Rfun]
    rw [← h0]
    exact hR_cont.continuousAt.tendsto.comp ht_tend
  have hlim : C2 ≤ (rParam / 2) * (E2 0 + E2 1 + E2 2) := by
    refine le_of_tendsto_of_tendsto hlhs_t hrhs_t (Eventually.of_forall fun n => ?_)
    have hpos : 0 < tseq n := by dsimp [tseq]; positivity
    have hleM : tseq n ≤ 1 / (2 * M) := by
      dsimp [tseq]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdenom : 2 * M ≤ 2 * M * ((n : ℝ) + 1) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hdenom
    exact hstep (tseq n) hpos hleM
  have hsumE2 : ∑ i : Fin 3, (∑ ω : Omega, ν ω * (g i (ω i)) ^ 2) = E2 0 + E2 1 + E2 2 := by
    simp [E2, Fin.sum_univ_three]
  change 2 * C2 ≤ rParam * ∑ i : Fin 3, (∑ ω : Omega, ν ω * (g i (ω i)) ^ 2)
  rw [hsumE2]
  have h2 : 2 * ((rParam / 2) * (E2 0 + E2 1 + E2 2)) = rParam * (E2 0 + E2 1 + E2 2) := by ring
  rw [← h2]
  linarith only [hlim]

/-! ### 8. Proposition 6 contradiction on balanced admissible laws -/

private lemma quad2_det_nonneg {a b c : ℝ}
    (hq : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using hq 1 0
  have hc : 0 ≤ c := by simpa using hq 0 1
  refine ⟨ha, hc, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hne
      have hneg := hq (-((c + 1) / (2 * b))) 1
      have hcalc : 0 * (-((c + 1) / (2 * b))) ^ 2 + 2 * b * (-((c + 1) / (2 * b))) * 1 + c * 1 ^ 2 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hb0]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hq (-b) a
    have hcalc : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [hcalc] at h
    nlinarith

private lemma quad3_det_nonneg {a b d c : ℝ}
    (hq : ∀ x y z : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + 2 * d * x * z + c * (y ^ 2 + z ^ 2)) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 + d ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using hq 1 0 0
  have hc : 0 ≤ c := by simpa using hq 0 1 0
  refine ⟨ha, hc, ?_⟩
  by_cases hc0 : c = 0
  · subst hc0
    have hb0 : b = 0 := by
      have h2 := quad2_det_nonneg (a := a) (b := b) (c := 0) (fun x y => by simpa using hq x y 0)
      nlinarith [h2.2.2]
    have hd0 : d = 0 := by
      have h2 := quad2_det_nonneg (a := a) (b := d) (c := 0) (fun x z => by simpa using hq x 0 z)
      nlinarith [h2.2.2]
    simp [hb0, hd0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h := hq c (-b) (-d)
    have hcalc : a * c ^ 2 + 2 * b * c * (-b) + 2 * d * c * (-d) + c * ((-b) ^ 2 + (-d) ^ 2) =
        c * (a * c - (b ^ 2 + d ^ 2)) := by ring
    rw [hcalc] at h
    nlinarith

private lemma osc_cyclic_sum_eq (r x y z s3 : ℝ) (hs3 : s3 ^ 2 = 3)
    (f0 f1 f2 V0 V1 V2 B01 B12 B20 O01 O12 O20 Mp0 Mp1 Mp2 Mm0 Mm1 Mm2 : ℝ) :
    let q := fun (a0 a1 a2 b0 b1 b2 : ℝ) =>
      r * ((a0 ^ 2 + 2 * f0 * a0 * b0 + b0 ^ 2 * V0) +
           (a1 ^ 2 + 2 * f1 * a1 * b1 + b1 ^ 2 * V1) +
           (a2 ^ 2 + 2 * f2 * a2 * b2 + b2 ^ 2 * V2)) -
      2 * ((a0 * a1 * B01 + a0 * b1 * Mp0 + a1 * b0 * Mm0 + b0 * b1 * O01) +
           (a1 * a2 * B12 + a1 * b2 * Mp1 + a2 * b1 * Mm1 + b1 * b2 * O12) +
           (a2 * a0 * B20 + a2 * b0 * Mp2 + a0 * b2 * Mm2 + b2 * b0 * O20))
    let C := (B01 + B12 + B20) / 3
    let V := (V0 + V1 + V2) / 3
    let D := (O01 + O12 + O20) / 3
    let F := (f0 + f1 + f2) / 3
    let Mplus := (Mp0 + Mp1 + Mp2) / 3
    let Mminus := (Mm0 + Mm1 + Mm2) / 3
    let U := (Mplus + Mminus) / 2
    let h := (Mminus - Mplus) / 2
    q x (-x / 2) (-x / 2) y (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2) +
    q (-x / 2) (-x / 2) x (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2) y +
    q (-x / 2) x (-x / 2) (-y / 2 + s3 * z / 2) y (-y / 2 - s3 * z / 2) +
    q 0 (s3 * x / 2) (-s3 * x / 2) z (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2) +
    q (s3 * x / 2) (-s3 * x / 2) 0 (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2) z +
    q (-s3 * x / 2) 0 (s3 * x / 2) (-s3 * y / 2 - z / 2) z (s3 * y / 2 - z / 2) =
    9 * ((r + C) * x ^ 2 + 2 * (r * F + U) * x * y + 2 * (-s3 * h) * x * z +
      (r * V + D) * (y ^ 2 + z ^ 2)) := by
  intro q C V D F Mplus Mminus U h
  dsimp only [q, C, V, D, F, Mplus, Mminus, U, h]
  ring_nf
  simp only [hs3]
  ring

private lemma prop6_algebra {r C V D F U h ex fx uProb : ℝ}
    (hr_val : r = 17 / 33)
    (hh : h = (1 - C) / 2)
    (hA0_1 : 0 ≤ r - 2 * C)
    (hA0_2 : 0 ≤ r * V - 2 * D)
    (hdetA0 : (r * F - 2 * U) ^ 2 ≤ (r - 2 * C) * (r * V - 2 * D))
    (_hA1_1 : 0 ≤ r + C)
    (hA1_2 : 0 ≤ r * V + D)
    (hdetA1 : (r * F + U) ^ 2 + 3 * h ^ 2 ≤ (r + C) * (r * V + D))
    (hV_le1 : V ≤ 1)
    (hex_ge : -(1 - V) / 2 ≤ ex)
    (hfx_le : fx ≤ F ^ 2)
    (hD_eq : D = (4 * uProb - 1) / 3 - ex)
    (hu_le : uProb ≤ (4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx))) : False := by
  have hk_val : kExp = 99 / 100 := rfl
  have hr_pos : 0 < r := by rw [hr_val]; norm_num
  have hC_le : C ≤ r / 2 := by linarith only [hA0_1]
  have hD_le_rV : D ≤ r * V / 2 := by linarith only [hA0_2]
  have hC_pos : 0 < C := by
    by_contra hCle
    push Not at hCle
    have hh_ge : (1 / 2 : ℝ) ≤ h := by linarith only [hh, hCle]
    have h3h2 : 3 / 4 ≤ 3 * h ^ 2 := by nlinarith only [hh_ge]
    have h1 : r + C ≤ r := by linarith only [hCle]
    have h2 : r * V + D ≤ 3 * r / 2 := by nlinarith only [hD_le_rV, hV_le1, hr_pos]
    have hprod_le : (r + C) * (r * V + D) ≤ 3 * r ^ 2 / 2 := by
      have hm := mul_le_mul h1 h2 hA1_2 hr_pos.le
      have hrew : r * (3 * r / 2) = 3 * r ^ 2 / 2 := by ring
      linarith only [hm, hrew]
    have hnum : 3 * r ^ 2 / 2 < 3 / 4 := by rw [hr_val]; norm_num
    have hsq := sq_nonneg (r * F + U)
    linarith only [hdetA1, h3h2, hprod_le, hnum, hsq]
  have hcov : (1 - C) ^ 2 / 2 ≤ r ^ 2 * (V - F ^ 2) + 2 * C * D := by
    have hcomb : (r * F - 2 * U) ^ 2 + 2 * ((r * F + U) ^ 2 + 3 * h ^ 2) ≤
        (r - 2 * C) * (r * V - 2 * D) + 2 * ((r + C) * (r * V + D)) := by
      linarith only [hdetA0, hdetA1]
    have hcancel : (r - 2 * C) * (r * V - 2 * D) + 2 * ((r + C) * (r * V + D)) -
        ((r * F - 2 * U) ^ 2 + 2 * ((r * F + U) ^ 2 + 3 * h ^ 2)) =
        3 * (r ^ 2 * (V - F ^ 2) + 2 * C * D - 2 * U ^ 2 - 2 * h ^ 2) := by ring
    have h2h2 : 2 * h ^ 2 = (1 - C) ^ 2 / 2 := by rw [hh]; ring
    have hU2 := sq_nonneg U
    linarith only [hcomb, hcancel, h2h2, hU2]
  set γ : ℝ := (4 : ℝ) ^ (2 - 2 * kExp)
  set β : ℝ := kExp * γ / 3
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  have hγ_lt : γ < 26 / 25 := by
    have hpow25 : γ ^ (25 : ℕ) = 2 := by
      dsimp [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have heq : (2 - 2 * kExp) * (25 : ℕ) = (1 / 2 : ℝ) := by rw [hk_val]; norm_num
      rw [heq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h26 : (2 : ℝ) < (26 / 25 : ℝ) ^ (25 : ℕ) := by norm_num
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 26 / 25) hge 25
    linarith only [hpow25, h26, hpow]
  have h4u : 4 * uProb ≤ γ + 3 * β * (ex + fx) := by
    have h4mul : (4 : ℝ) * (4 : ℝ) ^ (1 - 2 * kExp) = γ := by
      dsimp [γ]
      rw [show (4 : ℝ) * (4 : ℝ) ^ (1 - 2 * kExp) = (4 : ℝ) ^ (1 : ℝ) * (4 : ℝ) ^ (1 - 2 * kExp) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hu_le (by norm_num : (0 : ℝ) ≤ 4)
    have hrew : 4 * ((4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx))) =
        γ + 3 * β * (ex + fx) := by
      rw [← mul_assoc, h4mul]; dsimp [β]; ring
    linarith only [hmul, hrew]
  have hβ_pos : 0 < β := by dsimp [β]; rw [hk_val]; positivity
  have hβ_lt_r : β < r := by dsimp [β]; rw [hk_val, hr_val]; linarith only [hγ_lt]
  have hβ_lt1 : β < 1 := by rw [hr_val] at hβ_lt_r; linarith only [hβ_lt_r]
  have hD_upper : D ≤ 1 / 75 + (1 - V) / 2 + r * F ^ 2 := by
    have h1 : D ≤ (γ - 1) / 3 - (1 - β) * ex + β * fx := by
      rw [hD_eq]; linarith only [h4u]
    have h2 : -(1 - β) * ex ≤ (1 - β) * ((1 - V) / 2) := by nlinarith only [hex_ge, hβ_lt1]
    have h3 : (1 - β) * ((1 - V) / 2) ≤ (1 - V) / 2 := by nlinarith only [hβ_pos, hV_le1]
    have h4 : β * fx ≤ r * F ^ 2 := by
      have h4a : β * fx ≤ β * F ^ 2 := mul_le_mul_of_nonneg_left hfx_le hβ_pos.le
      have h4b : β * F ^ 2 ≤ r * F ^ 2 := mul_le_mul_of_nonneg_right hβ_lt_r.le (sq_nonneg F)
      exact h4a.trans h4b
    linarith only [h1, h2, h3, h4, hγ_lt]
  have hL : (1 - r / 2) ^ 2 / 2 ≤ (1 - C) ^ 2 / 2 := by
    have h1 : 0 ≤ 1 - r / 2 := by rw [hr_val]; norm_num
    nlinarith only [hC_le, h1]
  have hR : r ^ 2 * (V - F ^ 2) + 2 * C * D ≤ r ^ 2 + r / 75 := by
    have h1 : 2 * C * D ≤ 2 * C * (1 / 75 + (1 - V) / 2 + r * F ^ 2) :=
      mul_le_mul_of_nonneg_left hD_upper (by linarith only [hC_pos])
    have h2 : 2 * C * (1 / 75) ≤ r / 75 := by linarith only [hC_le]
    have h3 : 2 * C * ((1 - V) / 2) ≤ r ^ 2 * (1 - V) := by
      have hr2 : r / 2 ≤ r ^ 2 := by rw [hr_val]; norm_num
      have hCr2 : C ≤ r ^ 2 := le_trans hC_le hr2
      nlinarith only [hCr2, hV_le1]
    have h4 : 2 * C * (r * F ^ 2) ≤ r ^ 2 * F ^ 2 := by
      have h2Cr : 2 * C * r ≤ r ^ 2 := by nlinarith only [hC_le, hr_pos]
      nlinarith only [h2Cr, sq_nonneg F]
    have hexp : 2 * C * (1 / 75 + (1 - V) / 2 + r * F ^ 2) =
        2 * C * (1 / 75) + 2 * C * ((1 - V) / 2) + 2 * C * (r * F ^ 2) := by ring
    have hsum : r ^ 2 * (V - F ^ 2) + (r / 75 + r ^ 2 * (1 - V) + r ^ 2 * F ^ 2) =
        r ^ 2 + r / 75 := by ring
    linarith only [h1, h2, h3, h4, hexp, hsum]
  have hcontra : r ^ 2 + r / 75 < (1 - r / 2) ^ 2 / 2 := by rw [hr_val]; norm_num
  linarith only [hL, hcov, hR, hcontra]

private lemma agreement_bound {ν : Omega → ℝ}
    (hBL : SatisfiesBL ν) (hsupp : ∀ ω, ¬ Admissible ω → ν ω = 0)
    (hbal : ∀ i : Fin 3, ∑ ω : Omega, ν ω * bSign (ω i).1 = 0) :
    let e : Fin 3 → ℝ := fun i => ∑ ω : Omega, ν ω * bSign (ω i).2
    let f : Fin 3 → ℝ := fun i => ∑ ω : Omega, ν ω * (bSign (ω i).1 * bSign (ω i).2)
    let ex : ℝ := (e 0 * e 1 + e 1 * e 2 + e 2 * e 0) / 3
    let fx : ℝ := (f 0 * f 1 + f 1 * f 2 + f 2 * f 0) / 3
    let uProb : ℝ := ∑ ω : Omega, ν ω * (if (ω 0).2 = (ω 1).2 ∧ (ω 1).2 = (ω 2).2 then 1 else 0)
    uProb ≤ (4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx)) := by
  intro e f ex fx uProb
  let mProb : Fin 3 → State → ℝ := fun i s => ∑ ω : Omega, ν ω * (if ω i = s then 1 else 0)
  have hmProb_nn : ∀ i s, 0 ≤ mProb i s := fun i s =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (hBL.1 ω) (by split_ifs <;> norm_num)
  have hmProb_formula : ∀ i s,
      mProb i s = (1 + bSign s.2 * e i + bSign s.1 * bSign s.2 * f i) / 4 := by
    intro i s
    have hpt : ∀ ω : Omega,
        ν ω * (if ω i = s then (1 : ℝ) else 0) =
        (ν ω + bSign s.1 * (ν ω * bSign (ω i).1) + bSign s.2 * (ν ω * bSign (ω i).2) +
          bSign s.1 * bSign s.2 * (ν ω * (bSign (ω i).1 * bSign (ω i).2))) / 4 := by
      intro ω
      have h1 : (if ω i = s then (1 : ℝ) else 0) =
          (1 + bSign s.1 * bSign (ω i).1 + bSign s.2 * bSign (ω i).2 +
            bSign s.1 * bSign s.2 * (bSign (ω i).1 * bSign (ω i).2)) / 4 := by
        rcases s with ⟨sb, so⟩
        rcases hω : ω i with ⟨wb, wo⟩
        cases sb <;> cases so <;> cases wb <;> cases wo <;> simp [bSign] <;> norm_num
      rw [h1]; ring
    dsimp [mProb]
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hBL.2.1, hbal i]
    dsimp [e, f]; ring
  have hu_bl : uProb ≤ ∑ s : State, (∏ i : Fin 3, mProb i s) ^ θ := by
    have hdecomp : uProb = ∑ s : State, ∑ ω : Omega, ν ω * (if (∀ i : Fin 3, ω i = s) then 1 else 0) := by
      dsimp [uProb]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ha : Admissible ω
      · rw [← Finset.mul_sum]
        congr 1
        by_cases ho : (ω 0).2 = (ω 1).2 ∧ (ω 1).2 = (ω 2).2
        · have hb := admissible_agree ha ho
          have hall : ∀ i : Fin 3, ω i = ω 0 := by
            intro i; fin_cases i
            · rfl
            · exact Prod.ext hb.1.symm ho.1.symm
            · exact Prod.ext (hb.1.trans hb.2).symm (ho.1.trans ho.2).symm
          have huniq : ∀ s : State, (∀ i : Fin 3, ω i = s) ↔ s = ω 0 := fun s =>
            ⟨fun h => (h 0).symm, fun h i => h ▸ hall i⟩
          simp [ho, huniq]
        · simp only [ho, ite_false]
          symm
          apply Finset.sum_eq_zero
          intro s _
          have hnot : ¬ ∀ i : Fin 3, ω i = s := fun h =>
            ho ⟨congrArg Prod.snd ((h 0).trans (h 1).symm), congrArg Prod.snd ((h 1).trans (h 2).symm)⟩
          simp [hnot]
      · simp [hsupp ω ha]
    rw [hdecomp]
    refine Finset.sum_le_sum fun s _ => ?_
    let ind : Fin 3 → State → ℝ := fun _ t => if t = s then 1 else 0
    have hind_nn : ∀ i t, 0 ≤ ind i t := fun _ _ => by dsimp [ind]; split_ifs <;> norm_num
    have hbl := hBL.2.2 ind hind_nn
    have hlhs : ∑ ω : Omega, ν ω * ∏ i : Fin 3, ind i (ω i) =
        ∑ ω : Omega, ν ω * (if (∀ i : Fin 3, ω i = s) then 1 else 0) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      congr 1
      by_cases hall : ∀ i : Fin 3, ω i = s
      · simp only [hall]
        exact Finset.prod_eq_one fun i _ => by simp [ind]
      · simp only [hall, ite_false]
        push Not at hall
        obtain ⟨i0, hi0⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [ind, hi0])
    have hrhs : ∏ i : Fin 3, (∑ ω : Omega, ν ω * (ind i (ω i)) ^ pExp) ^ θ =
        (∏ i : Fin 3, mProb i s) ^ θ := by
      have hfac : ∀ i : Fin 3, ∑ ω : Omega, ν ω * (ind i (ω i)) ^ pExp = mProb i s := by
        intro i
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp [ind]
        by_cases h : ω i = s
        · simp [h]
        · simp [h, Real.zero_rpow (by norm_num [pExp] : pExp ≠ 0)]
      simp_rw [hfac]
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      rw [Real.mul_rpow (mul_nonneg (hmProb_nn 0 s) (hmProb_nn 1 s)) (hmProb_nn 2 s),
        Real.mul_rpow (hmProb_nn 0 s) (hmProb_nn 1 s)]
    rwa [hlhs, hrhs] at hbl
  have hu_amgm : ∑ s : State, (∏ i : Fin 3, mProb i s) ^ θ ≤
      (1 / 3 : ℝ) * ∑ p : Fin 3 × State, (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp := by
    have hpt : ∀ s : State, (∏ i : Fin 3, mProb i s) ^ θ ≤
        (1 / 3 : ℝ) * ∑ i : Fin 3, (mProb i s * mProb (i + 1) s) ^ kExp := by
      intro s
      have h0 := hmProb_nn 0 s
      have h1 := hmProb_nn 1 s
      have h2 := hmProb_nn 2 s
      have ham := Real.geom_mean_le_arith_mean3_weighted
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (Real.rpow_nonneg (mul_nonneg h0 h1) kExp)
        (Real.rpow_nonneg (mul_nonneg h1 h2) kExp)
        (Real.rpow_nonneg (mul_nonneg h2 h0) kExp)
        (by norm_num)
      have hlhs : ((mProb 0 s * mProb 1 s) ^ kExp) ^ (1 / 3 : ℝ) *
          ((mProb 1 s * mProb 2 s) ^ kExp) ^ (1 / 3 : ℝ) *
          ((mProb 2 s * mProb 0 s) ^ kExp) ^ (1 / 3 : ℝ) =
          (∏ i : Fin 3, mProb i s) ^ θ := by
        rw [← Real.rpow_mul (mul_nonneg h0 h1), ← Real.rpow_mul (mul_nonneg h1 h2),
          ← Real.rpow_mul (mul_nonneg h2 h0),
          ← Real.mul_rpow (mul_nonneg h0 h1) (mul_nonneg h1 h2),
          ← Real.mul_rpow (mul_nonneg (mul_nonneg h0 h1) (mul_nonneg h1 h2)) (mul_nonneg h2 h0)]
        have hsq : mProb 0 s * mProb 1 s * (mProb 1 s * mProb 2 s) * (mProb 2 s * mProb 0 s) =
            (∏ i : Fin 3, mProb i s) ^ (2 : ℝ) := by
          rw [Fin.prod_univ_three, Real.rpow_two]; ring
        rw [hsq, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => hmProb_nn i s)]
        congr 1; norm_num [kExp, θ]
      rw [hlhs] at ham
      simp only [Fin.sum_univ_three, Fin.reduceAdd]
      linarith only [ham]
    calc ∑ s : State, (∏ i : Fin 3, mProb i s) ^ θ
        ≤ ∑ s : State, (1 / 3 : ℝ) * ∑ i : Fin 3, (mProb i s * mProb (i + 1) s) ^ kExp :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = (1 / 3 : ℝ) * ∑ p : Fin 3 × State, (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp := by
          rw [← Finset.mul_sum]
          congr 1
          exact (Fintype.sum_prod_type_right
            (fun p : Fin 3 × State => (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp)).symm
  have hsum12 : ∑ p : Fin 3 × State, mProb p.1 p.2 * mProb (p.1 + 1) p.2 =
      3 * (1 + ex + fx) / 4 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin 3, ∑ s : State, mProb i s * mProb (i + 1) s =
        (1 + e i * e (i + 1) + f i * f (i + 1)) / 4 := by
      intro i
      simp_rw [hmProb_formula]
      simp only [State, Fintype.sum_prod_type, Fintype.sum_bool, bSign,
        Bool.false_eq_true, ite_true, ite_false]
      ring
    simp_rw [hinner]
    simp only [Fin.sum_univ_three, Fin.reduceAdd]
    dsimp [ex, fx]; ring
  have h1exfx_nn : 0 ≤ 1 + ex + fx := by
    have hnn : 0 ≤ ∑ p : Fin 3 × State, mProb p.1 p.2 * mProb (p.1 + 1) p.2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hmProb_nn _ _) (hmProb_nn _ _)
    linarith only [hnn, hsum12]
  have hu_conc : (1 / 3 : ℝ) * ∑ p : Fin 3 × State, (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp ≤
      (4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx)) := by
    have hcard12 : ((Finset.univ : Finset (Fin 3 × State)).card : ℝ) = 12 := by
      simp [State]
    have havg := avg_rpow_le (Finset.univ : Finset (Fin 3 × State)) Finset.univ_nonempty
      (fun p => mProb p.1 p.2 * mProb (p.1 + 1) p.2)
      (fun p _ => mul_nonneg (hmProb_nn _ _) (hmProb_nn _ _))
      (by norm_num [kExp] : (0 : ℝ) < kExp) (by norm_num [kExp] : kExp ≤ 1)
    rw [hcard12, hsum12] at havg
    have hmul4 : (1 / 3 : ℝ) * ∑ p : Fin 3 × State, (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp ≤
        4 * ((1 + ex + fx) / 16) ^ kExp := by
      have h16 : (3 * (1 + ex + fx) / 4) / 12 = (1 + ex + fx) / 16 := by ring
      rw [h16] at havg
      linarith only [havg]
    have h4pow : 4 * ((1 + ex + fx) / 16) ^ kExp = (4 : ℝ) ^ (1 - 2 * kExp) * (1 + ex + fx) ^ kExp := by
      rw [Real.div_rpow h1exfx_nn (by norm_num : (0 : ℝ) ≤ 16)]
      have h16 : (16 : ℝ) ^ kExp = (4 : ℝ) ^ (2 * kExp) := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [h16, Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
      ring
    have htan : (1 + ex + fx) ^ kExp ≤ 1 + kExp * (ex + fx) := by
      have h := rpow_le_tangent (α := kExp) h1exfx_nn (by norm_num [kExp]) (by norm_num [kExp])
      linarith only [h]
    calc (1 / 3 : ℝ) * ∑ p : Fin 3 × State, (mProb p.1 p.2 * mProb (p.1 + 1) p.2) ^ kExp
        ≤ 4 * ((1 + ex + fx) / 16) ^ kExp := hmul4
      _ = (4 : ℝ) ^ (1 - 2 * kExp) * (1 + ex + fx) ^ kExp := h4pow
      _ ≤ (4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx)) :=
          mul_le_mul_of_nonneg_left htan (Real.rpow_nonneg (by norm_num) _)
  exact hu_bl.trans (hu_amgm.trans hu_conc)

private lemma balanced_law_contradiction {ν : Omega → ℝ}
    (hBL : SatisfiesBL ν) (hsupp : ∀ ω, ¬ Admissible ω → ν ω = 0)
    (hbal : ∀ i : Fin 3, ∑ ω : Omega, ν ω * bSign (ω i).1 = 0) : False := by
  let E : (Omega → ℝ) → ℝ := fun X => ∑ ω : Omega, ν ω * X ω
  have hE_add : ∀ X Y, E (fun ω => X ω + Y ω) = E X + E Y := fun X Y => by
    simp only [E, mul_add, Finset.sum_add_distrib]
  have hE_sub : ∀ X Y, E (fun ω => X ω - Y ω) = E X - E Y := fun X Y => by
    simp only [E, mul_sub, Finset.sum_sub_distrib]
  have hE_const : ∀ c : ℝ, E (fun _ => c) = c := fun c => by
    simp only [E, ← Finset.sum_mul, hBL.2.1, one_mul]
  have hE_smul : ∀ (c : ℝ) X, E (fun ω => c * X ω) = c * E X := fun c X => by
    simp only [E, Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
  let B : Fin 3 → Omega → ℝ := fun i ω => bSign (ω i).1
  let O : Fin 3 → Omega → ℝ := fun i ω => bSign (ω i).2
  let e : Fin 3 → ℝ := fun i => E (O i)
  let Otilde : Fin 3 → Omega → ℝ := fun i ω => O i ω - e i
  let f : Fin 3 → ℝ := fun i => E (fun ω => B i ω * O i ω)
  have hEB : ∀ i, E (B i) = 0 := hbal
  have hEOt : ∀ i, E (Otilde i) = 0 := fun i => by
    dsimp [Otilde]; rw [hE_sub, hE_const]; ring
  have hBsq : ∀ i, E (fun ω => (B i ω) ^ 2) = 1 := fun i => by
    have : (fun ω => (B i ω) ^ 2) = fun _ => (1 : ℝ) := by ext ω; exact bSign_sq _
    rw [this, hE_const]
  have hBOt : ∀ i j, E (fun ω => B i ω * Otilde j ω) = E (fun ω => B i ω * O j ω) := fun i j => by
    have : (fun ω => B i ω * Otilde j ω) = fun ω => B i ω * O j ω - e j * B i ω := by
      ext ω; dsimp [Otilde]; ring
    rw [this, hE_sub, hE_smul, hEB i, mul_zero, sub_zero]
  have hOt_sq : ∀ i, E (fun ω => (Otilde i ω) ^ 2) = 1 - (e i) ^ 2 := fun i => by
    have : (fun ω => (Otilde i ω) ^ 2) = fun ω => 1 - 2 * e i * O i ω + (e i) ^ 2 := by
      ext ω; dsimp [Otilde]
      have hsq : (O i ω) ^ 2 = 1 := bSign_sq _
      nlinarith
    rw [this, hE_add, hE_sub, hE_const, hE_smul, hE_const]
    dsimp [e]; ring
  have hOt_prod : ∀ i j, E (fun ω => Otilde i ω * Otilde j ω) = E (fun ω => O i ω * O j ω) - e i * e j := by
    intro i j
    have : (fun ω => Otilde i ω * Otilde j ω) =
        fun ω => O i ω * O j ω - e j * O i ω - e i * O j ω + e i * e j := by
      ext ω; dsimp [Otilde]; ring
    rw [this, hE_add, hE_sub, hE_sub, hE_smul, hE_smul, hE_const]
    dsimp [e]; ring
  -- Cyclic averages
  let C : ℝ := (E (fun ω => B 0 ω * B 1 ω) + E (fun ω => B 1 ω * B 2 ω) + E (fun ω => B 2 ω * B 0 ω)) / 3
  let V : ℝ := (E (fun ω => (Otilde 0 ω) ^ 2) + E (fun ω => (Otilde 1 ω) ^ 2) + E (fun ω => (Otilde 2 ω) ^ 2)) / 3
  let D : ℝ := (E (fun ω => Otilde 0 ω * Otilde 1 ω) + E (fun ω => Otilde 1 ω * Otilde 2 ω) +
      E (fun ω => Otilde 2 ω * Otilde 0 ω)) / 3
  let F : ℝ := (f 0 + f 1 + f 2) / 3
  let Mplus : ℝ := (E (fun ω => B 0 ω * O 1 ω) + E (fun ω => B 1 ω * O 2 ω) + E (fun ω => B 2 ω * O 0 ω)) / 3
  let Mminus : ℝ := (E (fun ω => B 1 ω * O 0 ω) + E (fun ω => B 2 ω * O 1 ω) + E (fun ω => B 0 ω * O 2 ω)) / 3
  let U : ℝ := (Mplus + Mminus) / 2
  let h : ℝ := (1 - C) / 2
  -- Admissibility identity gives Mminus - Mplus = 2 * h
  have hMdiff : Mminus - Mplus = 2 * h := by
    have hadm_eq : ∀ i : Fin 3,
        E (fun ω => O i ω * B (i + 1) ω - O i ω * B (i + 2) ω) =
        1 - E (fun ω => B (i + 1) ω * B (i + 2) ω) := by
      intro i
      rw [← hE_const 1, ← hE_sub]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases ha : Admissible ω
      · congr 1
        have hi := ha i
        dsimp [O, B]
        linarith
      · rw [hsupp ω ha]; ring
    have h0 := hadm_eq 0
    have h1 := hadm_eq 1
    have h2 := hadm_eq 2
    rw [hE_sub] at h0 h1 h2
    have hcomm : ∀ i j, E (fun ω => O i ω * B j ω) = E (fun ω => B j ω * O i ω) := fun i j =>
      Finset.sum_congr rfl fun ω _ => by ring
    simp only [Fin.reduceAdd, hcomm] at h0 h1 h2
    dsimp [Mminus, Mplus, h, C]
    linarith
  have hMplus_eq : Mplus = U - h := by dsimp [U]; linarith
  have hMminus_eq : Mminus = U + h := by dsimp [U]; linarith
  -- Apply variance_ineq to linear combinations α_i B_i + β_i Otilde_i
  have hvar : ∀ (α β : Fin 3 → ℝ),
      0 ≤ rParam * ∑ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) ^ 2) -
          2 * ∑ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) *
            (α (i + 1) * B (i + 1) ω + β (i + 1) * Otilde (i + 1) ω)) := by
    intro α β
    let g : Fin 3 → State → ℝ := fun i s => α i * bSign s.1 + β i * (bSign s.2 - e i)
    have hgm : ∀ i, ∑ ω : Omega, ν ω * g i (ω i) = 0 := by
      intro i
      have : (fun ω : Omega => ν ω * g i (ω i)) =
          fun ω => α i * (ν ω * B i ω) + β i * (ν ω * Otilde i ω) := by
        ext ω; dsimp [g, B, Otilde, O]; ring
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change α i * E (B i) + β i * E (Otilde i) = 0
      rw [hEB i, hEOt i]; ring
    have hv := variance_ineq hBL g hgm
    linarith
  -- Cyclic-averaged bilinear expansion: Q(α, β) ≥ 0
  -- 1. Constant mode A₀: α = (x, x, x), β = (y, y, y)
  have hA0_quad : ∀ x y : ℝ, 0 ≤ (rParam - 2 * C) * x ^ 2 + 2 * (rParam * F - 2 * U) * x * y +
      (rParam * V - 2 * D) * y ^ 2 := by
    intro x y
    have hv := hvar (fun _ => x) (fun _ => y)
    have hdiag : ∑ i : Fin 3, E (fun ω => (x * B i ω + y * Otilde i ω) ^ 2) =
        3 * (x ^ 2 + 2 * F * x * y + V * y ^ 2) := by
      have hterm : ∀ i : Fin 3, E (fun ω => (x * B i ω + y * Otilde i ω) ^ 2) =
          x ^ 2 + 2 * f i * x * y + E (fun ω => (Otilde i ω) ^ 2) * y ^ 2 := by
        intro i
        have : (fun ω => (x * B i ω + y * Otilde i ω) ^ 2) =
            fun ω => x ^ 2 * (B i ω) ^ 2 + (2 * x * y) * (B i ω * Otilde i ω) +
              y ^ 2 * (Otilde i ω) ^ 2 := by ext ω; ring
        rw [this, hE_add, hE_add, hE_smul, hE_smul, hE_smul, hBsq i, hBOt i i]
        dsimp [f]; ring
      simp only [Fin.sum_univ_three, hterm]
      dsimp [F, V]; ring
    have hoff : ∑ i : Fin 3, E (fun ω => (x * B i ω + y * Otilde i ω) *
        (x * B (i + 1) ω + y * Otilde (i + 1) ω)) =
        3 * (C * x ^ 2 + 2 * U * x * y + D * y ^ 2) := by
      have hterm : ∀ i : Fin 3, E (fun ω => (x * B i ω + y * Otilde i ω) *
          (x * B (i + 1) ω + y * Otilde (i + 1) ω)) =
          x ^ 2 * E (fun ω => B i ω * B (i + 1) ω) +
          x * y * (E (fun ω => B i ω * O (i + 1) ω) + E (fun ω => B (i + 1) ω * O i ω)) +
          y ^ 2 * E (fun ω => Otilde i ω * Otilde (i + 1) ω) := by
        intro i
        have : (fun ω => (x * B i ω + y * Otilde i ω) * (x * B (i + 1) ω + y * Otilde (i + 1) ω)) =
            fun ω => x ^ 2 * (B i ω * B (i + 1) ω) +
              x * y * (B i ω * Otilde (i + 1) ω) +
              x * y * (B (i + 1) ω * Otilde i ω) +
              y ^ 2 * (Otilde i ω * Otilde (i + 1) ω) := by ext ω; ring
        rw [this, hE_add, hE_add, hE_add, hE_smul, hE_smul, hE_smul, hE_smul, hBOt, hBOt]
        ring
      simp only [Fin.sum_univ_three, hterm]
      dsimp [C, U, Mplus, Mminus, D]; ring
    rw [hdiag, hoff] at hv
    linarith
  have hA0 := quad2_det_nonneg hA0_quad
  -- 2. Oscillating mode A₁: sum 6 cyclic real combinations matching Re((v, ωv, ω²v)) and Im(...)
  have hA1_quad : ∀ x y z : ℝ,
      0 ≤ (rParam + C) * x ^ 2 + 2 * (rParam * F + U) * x * y +
        2 * (-Real.sqrt 3 * h) * x * z + (rParam * V + D) * (y ^ 2 + z ^ 2) := by
    intro x y z
    set s3 : ℝ := Real.sqrt 3
    have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let V0 := E (fun ω => (Otilde 0 ω) ^ 2)
    let V1 := E (fun ω => (Otilde 1 ω) ^ 2)
    let V2 := E (fun ω => (Otilde 2 ω) ^ 2)
    let B01 := E (fun ω => B 0 ω * B 1 ω)
    let B12 := E (fun ω => B 1 ω * B 2 ω)
    let B20 := E (fun ω => B 2 ω * B 0 ω)
    let O01 := E (fun ω => Otilde 0 ω * Otilde 1 ω)
    let O12 := E (fun ω => Otilde 1 ω * Otilde 2 ω)
    let O20 := E (fun ω => Otilde 2 ω * Otilde 0 ω)
    let Mp0 := E (fun ω => B 0 ω * O 1 ω)
    let Mp1 := E (fun ω => B 1 ω * O 2 ω)
    let Mp2 := E (fun ω => B 2 ω * O 0 ω)
    let Mm0 := E (fun ω => B 1 ω * O 0 ω)
    let Mm1 := E (fun ω => B 2 ω * O 1 ω)
    let Mm2 := E (fun ω => B 0 ω * O 2 ω)
    let q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a0 a1 a2 b0 b1 b2 =>
      rParam * ((a0 ^ 2 + 2 * f 0 * a0 * b0 + b0 ^ 2 * V0) +
                (a1 ^ 2 + 2 * f 1 * a1 * b1 + b1 ^ 2 * V1) +
                (a2 ^ 2 + 2 * f 2 * a2 * b2 + b2 ^ 2 * V2)) -
      2 * ((a0 * a1 * B01 + a0 * b1 * Mp0 + a1 * b0 * Mm0 + b0 * b1 * O01) +
           (a1 * a2 * B12 + a1 * b2 * Mp1 + a2 * b1 * Mm1 + b1 * b2 * O12) +
           (a2 * a0 * B20 + a2 * b0 * Mp2 + a0 * b2 * Mm2 + b2 * b0 * O20))
    have hq_nn : ∀ a0 a1 a2 b0 b1 b2 : ℝ, 0 ≤ q a0 a1 a2 b0 b1 b2 := by
      intro a0 a1 a2 b0 b1 b2
      let α : Fin 3 → ℝ := fun | 0 => a0 | 1 => a1 | 2 => a2
      let β : Fin 3 → ℝ := fun | 0 => b0 | 1 => b1 | 2 => b2
      have hv := hvar α β
      have hd : ∑ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) ^ 2) =
          (a0 ^ 2 + 2 * f 0 * a0 * b0 + b0 ^ 2 * V0) +
          (a1 ^ 2 + 2 * f 1 * a1 * b1 + b1 ^ 2 * V1) +
          (a2 ^ 2 + 2 * f 2 * a2 * b2 + b2 ^ 2 * V2) := by
        have hterm : ∀ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) ^ 2) =
            (α i) ^ 2 + 2 * f i * α i * β i + (β i) ^ 2 * E (fun ω => (Otilde i ω) ^ 2) := by
          intro i
          have : (fun ω => (α i * B i ω + β i * Otilde i ω) ^ 2) =
              fun ω => (α i) ^ 2 * (B i ω) ^ 2 + (2 * α i * β i) * (B i ω * Otilde i ω) +
                (β i) ^ 2 * (Otilde i ω) ^ 2 := by ext ω; ring
          rw [this, hE_add, hE_add, hE_smul, hE_smul, hE_smul, hBsq i, hBOt i i]
          dsimp [f]; ring
        simp only [Fin.sum_univ_three, hterm, α, β, V0, V1, V2]
      have ho : ∑ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) *
          (α (i + 1) * B (i + 1) ω + β (i + 1) * Otilde (i + 1) ω)) =
          (a0 * a1 * B01 + a0 * b1 * Mp0 + a1 * b0 * Mm0 + b0 * b1 * O01) +
          (a1 * a2 * B12 + a1 * b2 * Mp1 + a2 * b1 * Mm1 + b1 * b2 * O12) +
          (a2 * a0 * B20 + a2 * b0 * Mp2 + a0 * b2 * Mm2 + b2 * b0 * O20) := by
        have hterm : ∀ i : Fin 3, E (fun ω => (α i * B i ω + β i * Otilde i ω) *
            (α (i + 1) * B (i + 1) ω + β (i + 1) * Otilde (i + 1) ω)) =
            α i * α (i + 1) * E (fun ω => B i ω * B (i + 1) ω) +
            α i * β (i + 1) * E (fun ω => B i ω * O (i + 1) ω) +
            α (i + 1) * β i * E (fun ω => B (i + 1) ω * O i ω) +
            β i * β (i + 1) * E (fun ω => Otilde i ω * Otilde (i + 1) ω) := by
          intro i
          have : (fun ω => (α i * B i ω + β i * Otilde i ω) *
              (α (i + 1) * B (i + 1) ω + β (i + 1) * Otilde (i + 1) ω)) =
              fun ω => (α i * α (i + 1)) * (B i ω * B (i + 1) ω) +
                (α i * β (i + 1)) * (B i ω * Otilde (i + 1) ω) +
                (α (i + 1) * β i) * (B (i + 1) ω * Otilde i ω) +
                (β i * β (i + 1)) * (Otilde i ω * Otilde (i + 1) ω) := by ext ω; ring
          rw [this, hE_add, hE_add, hE_add, hE_smul, hE_smul, hE_smul, hE_smul, hBOt, hBOt]
        simp only [Fin.sum_univ_three, hterm, Fin.reduceAdd, α, β,
          B01, B12, B20, O01, O12, O20, Mp0, Mp1, Mp2, Mm0, Mm1, Mm2]
      rw [hd, ho] at hv
      exact hv
    have h1 := hq_nn x (-x / 2) (-x / 2) y (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2)
    have h2 := hq_nn (-x / 2) (-x / 2) x (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2) y
    have h3 := hq_nn (-x / 2) x (-x / 2) (-y / 2 + s3 * z / 2) y (-y / 2 - s3 * z / 2)
    have h4 := hq_nn 0 (s3 * x / 2) (-s3 * x / 2) z (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2)
    have h5 := hq_nn (s3 * x / 2) (-s3 * x / 2) 0 (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2) z
    have h6 := hq_nn (-s3 * x / 2) 0 (s3 * x / 2) (-s3 * y / 2 - z / 2) z (s3 * y / 2 - z / 2)
    have hid := osc_cyclic_sum_eq rParam x y z s3 hs3 (f 0) (f 1) (f 2) V0 V1 V2
      B01 B12 B20 O01 O12 O20 Mp0 Mp1 Mp2 Mm0 Mm1 Mm2
    have hheq : (Mminus - Mplus) / 2 = h := by linarith only [hMdiff]
    change q x (-x / 2) (-x / 2) y (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2) +
      q (-x / 2) (-x / 2) x (-y / 2 - s3 * z / 2) (-y / 2 + s3 * z / 2) y +
      q (-x / 2) x (-x / 2) (-y / 2 + s3 * z / 2) y (-y / 2 - s3 * z / 2) +
      q 0 (s3 * x / 2) (-s3 * x / 2) z (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2) +
      q (s3 * x / 2) (-s3 * x / 2) 0 (s3 * y / 2 - z / 2) (-s3 * y / 2 - z / 2) z +
      q (-s3 * x / 2) 0 (s3 * x / 2) (-s3 * y / 2 - z / 2) z (s3 * y / 2 - z / 2) =
      9 * ((rParam + C) * x ^ 2 + 2 * (rParam * F + U) * x * y +
        2 * (-s3 * ((Mminus - Mplus) / 2)) * x * z + (rParam * V + D) * (y ^ 2 + z ^ 2)) at hid
    rw [hheq] at hid
    have h9 : 0 ≤ 9 * ((rParam + C) * x ^ 2 + 2 * (rParam * F + U) * x * y +
        2 * (-s3 * h) * x * z + (rParam * V + D) * (y ^ 2 + z ^ 2)) := by
      rw [← hid]; linarith only [h1, h2, h3, h4, h5, h6]
    linarith only [h9]
  have hA1 := quad3_det_nonneg hA1_quad
  have hdetA0 : (rParam * F - 2 * U) ^ 2 ≤ (rParam - 2 * C) * (rParam * V - 2 * D) := hA0.2.2
  have hdetA1 : (rParam * F + U) ^ 2 + 3 * h ^ 2 ≤ (rParam + C) * (rParam * V + D) := by
    have := hA1.2.2
    have hsq3 : (-Real.sqrt 3 * h) ^ 2 = 3 * h ^ 2 := by
      rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num)]
    linarith only [this, hsq3]
  -- Bound V ≤ 1
  have hV_le1 : V ≤ 1 := by
    dsimp [V]
    rw [hOt_sq 0, hOt_sq 1, hOt_sq 2]
    nlinarith only [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
  -- Agreement bound
  let ex : ℝ := (e 0 * e 1 + e 1 * e 2 + e 2 * e 0) / 3
  let fx : ℝ := (f 0 * f 1 + f 1 * f 2 + f 2 * f 0) / 3
  have hex_ge : -(1 - V) / 2 ≤ ex := by
    have hVeq : 3 * (1 - V) = (e 0) ^ 2 + (e 1) ^ 2 + (e 2) ^ 2 := by
      dsimp [V]; rw [hOt_sq 0, hOt_sq 1, hOt_sq 2]; ring
    dsimp [ex]
    nlinarith only [hVeq, sq_nonneg (e 0 + e 1 + e 2)]
  have hfx_le : fx ≤ F ^ 2 := by
    dsimp [fx, F]
    nlinarith only [sq_nonneg (f 0 - f 1), sq_nonneg (f 1 - f 2), sq_nonneg (f 2 - f 0)]
  let uProb : ℝ := E (fun ω => if (ω 0).2 = (ω 1).2 ∧ (ω 1).2 = (ω 2).2 then 1 else 0)
  have hD_eq : D = (4 * uProb - 1) / 3 - ex := by
    have hsumO : E (fun ω => O 0 ω * O 1 ω + O 1 ω * O 2 ω + O 2 ω * O 0 ω) = 4 * uProb - 1 := by
      have hpt : ∀ ω : Omega,
          O 0 ω * O 1 ω + O 1 ω * O 2 ω + O 2 ω * O 0 ω =
          4 * (if (ω 0).2 = (ω 1).2 ∧ (ω 1).2 = (ω 2).2 then (1 : ℝ) else 0) - 1 := by
        intro ω
        dsimp [O]
        cases (ω 0).2 <;> cases (ω 1).2 <;> cases (ω 2).2 <;> norm_num [bSign]
      simp_rw [hpt]
      rw [hE_sub, hE_smul, hE_const]
    dsimp [D, ex]
    rw [hOt_prod 0 1, hOt_prod 1 2, hOt_prod 2 0]
    rw [hE_add, hE_add] at hsumO
    linarith only [hsumO]
  have hu_le : uProb ≤ (4 : ℝ) ^ (1 - 2 * kExp) * (1 + kExp * (ex + fx)) :=
    agreement_bound hBL hsupp hbal
  exact prop6_algebra rfl rfl hA0.1 hA0.2.1 hdetA0 hA1.1 hA1.2.1 hdetA1 hV_le1 hex_ge hfx_le hD_eq hu_le

end

end Conjectures.BenGreen.TwoComparableProof

open Conjectures.BenGreen.TwoComparableProof in
theorem Conjectures.BenGreen.TwoComparable : (by
  classical
  exact
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∀ S : Finset (Fin 3 → Fin N),
    let R := fun x y : Fin 3 → Fin N => ∃ i j : Fin 3, i ≠ j ∧ x i < y i ∧ x j < y j
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y ∨ R y x) → (S.card : ℝ) ≤ (N : ℝ)^(2-δ)) := by
  classical
  refine ⟨1 / 50, by norm_num, ?_⟩
  intro N S R hS
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hSe : S = ∅ := by
      ext x
      exact absurd (x 0).isLt (Nat.not_lt_zero _)
    rw [hSe, Finset.card_empty, Nat.cast_zero, Real.zero_rpow (by norm_num)]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    let u0 : Fin 3 → Fin N → ℝ := fun _ _ => 1 / (N : ℝ)
    have hu0 : u0 ∈ Simplex3 (Fin N) := fun i =>
      ⟨fun _ => by positivity, by
        simp [u0, Finset.sum_const, nsmul_eq_mul, hN_pos.ne']⟩
    have hK_le : Ksum S u0 ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨ν, hBL, hsupp, hbal⟩ := exists_balanced_law hS hu0 hgt
      exact balanced_law_contradiction hBL hsupp hbal
    have hK_eq : Ksum S u0 = (S.card : ℝ) / (N : ℝ) ^ (2 - (1 / 50 : ℝ)) := by
      unfold Ksum
      have hterm : ∀ x ∈ S, ∏ i : Fin 3, (u0 i (x i)) ^ θ = 1 / (N : ℝ) ^ (2 - (1 / 50 : ℝ)) := by
        intro x _
        simp only [u0, Fin.prod_univ_three]
        rw [Real.div_rpow zero_le_one hN_pos.le, Real.one_rpow,
          one_div_mul_one_div, one_div_mul_one_div, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 2; norm_num [θ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hK_eq, div_le_one (Real.rpow_pos_of_pos hN_pos _)] at hK_le
    exact hK_le
