import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV1

/-!
# Bilinear Bombieri-Vinogradov on `𝓞 K7` - Part 2

3D logarithmic fine-box separation of `kShiftedBilinSum` into separable `(m', k')` box sums
plus a 6-face thin boundary strip, lattice-point count of the 6-face boundary strip via
`card_embBox_approx`, and total boundary-strip bound via `linear_large_sieve_box`.
-/

namespace Shanks7

open NumberField Finset Complex Real
open scoped BigOperators Classical

noncomputable section

lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [Real.sq_sqrt (by linarith only [ha, hb]), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    linarith only [hnn]
  have hl : 0 ≤ Real.sqrt (a + b) := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.sqrt a + Real.sqrt b := by
    have h1 := Real.sqrt_nonneg a; have h2 := Real.sqrt_nonneg b; linarith only [h1, h2]
  nlinarith [sq_nonneg (Real.sqrt (a + b) - (Real.sqrt a + Real.sqrt b))]

/-! ### Section 1: 3D logarithmic fine-box decomposition -/

/-- Lower scale for `realVal m' v` when `m' ∈ kShiftedBoxM S δ g`. -/
def mLo (S δ : ℝ) (g : 𝓞 K7) : ℝ :=
  (cmin7 / cmax7) * S ^ δ / (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))

lemma mLo_pos {S δ : ℝ} (hS : 0 < S) {g : 𝓞 K7} (hg : g ≠ 0) : 0 < mLo S δ g := by
  unfold mLo
  have hc1 := cmin7_pos
  have hc2 := cmax7_pos
  have hgpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg
  positivity

/-- 3D logarithmic cell for `m' ∈ kShiftedBoxM S δ g` indexed by `j : InfinitePlace K7 → ℕ`. -/
def kBoxM (S δ : ℝ) (g : 𝓞 K7) (R : ℝ) (j : InfinitePlace K7 → ℕ) : Finset (𝓞 K7) :=
  (kShiftedBoxM S δ g).filter (fun m' =>
    ∀ v, mLo S δ g * R ^ (j v) ≤ realVal m' v ∧ realVal m' v < mLo S δ g * R ^ (j v + 1))

/-- Lower bound for `k'` in cell `j` guaranteeing `m' * k' ∈ embBox (L / (g * h)) (U / (g * h))`. -/
def kBoxKLo (L : InfinitePlace K7 → ℝ) (S δ : ℝ) (g h : 𝓞 K7) (R : ℝ)
    (j : InfinitePlace K7 → ℕ) (v : InfinitePlace K7) : ℝ :=
  L v / (realVal g v * (mLo S δ g * R ^ (j v)) * realVal h v)

/-- Upper bound for `k'` in cell `j` guaranteeing `m' * k' ∈ embBox (L / (g * h)) (U / (g * h))`. -/
def kBoxKHi (U : InfinitePlace K7 → ℝ) (S δ : ℝ) (g h : 𝓞 K7) (R : ℝ)
    (j : InfinitePlace K7 → ℕ) (v : InfinitePlace K7) : ℝ :=
  U v / (realVal g v * (mLo S δ g * R ^ (j v + 1)) * realVal h v)

/-- Inner `k'` box for cell `j`. -/
def kBoxK (L U : InfinitePlace K7 → ℝ) (S δ : ℝ) (g h : 𝓞 K7) (R : ℝ)
    (j : InfinitePlace K7 → ℕ) : Finset (𝓞 K7) :=
  embBox (kBoxKLo L S δ g h R j) (kBoxKHi U S δ g h R j)

/-- Rescaled box lower endpoint `L v / (realVal g v * realVal h v)`. -/
def kDivBoxL (L : InfinitePlace K7 → ℝ) (g h : 𝓞 K7) (v : InfinitePlace K7) : ℝ :=
  L v / (realVal g v * realVal h v)

/-- Rescaled box upper endpoint `U v / (realVal g v * realVal h v)`. -/
def kDivBoxU (U : InfinitePlace K7 → ℝ) (g h : 𝓞 K7) (v : InfinitePlace K7) : ℝ :=
  U v / (realVal g v * realVal h v)

/-- 6-face thin boundary strip of `embBox (kDivBoxL L g h) (kDivBoxU U g h)` of relative width `R`. -/
def kBoundarySet (L U : InfinitePlace K7 → ℝ) (g h : 𝓞 K7) (R : ℝ) : Finset (𝓞 K7) :=
  (embBox (kDivBoxL L g h) (kDivBoxU U g h)).filter (fun z' =>
    ∃ v : InfinitePlace K7,
      realVal z' v < R * kDivBoxL L g h v ∨ kDivBoxU U g h v / R < realVal z' v)

/-- Pairs `(m', k')` in `kShiftedBilinSum` that fall outside every separated cell `kBoxM j × kBoxK j`. -/
def kBoundaryPairs (L U : InfinitePlace K7 → ℝ) (S δ : ℝ) (g h : 𝓞 K7) (R : ℝ) (J : ℕ) :
    Finset (𝓞 K7 × 𝓞 K7) :=
  ((kShiftedBoxM S δ g).biUnion (fun m' =>
    (embBox (fun v => L v / (realVal g v * realVal m' v * realVal h v))
            (fun v => U v / (realVal g v * realVal m' v * realVal h v))).image
      (fun k' => (m', k')))).filter (fun p =>
    ¬ ∃ j ∈ gridIdx J, p.1 ∈ kBoxM S δ g R j ∧ p.2 ∈ kBoxK L U S δ g h R j)

/-- Boundary coefficient at `z' = m' * k'`. -/
def kBoundaryCoeff (L U : InfinitePlace K7 → ℝ) (S δ : ℝ) (α β : 𝓞 K7 → ℂ)
    (g h : 𝓞 K7) (R : ℝ) (J : ℕ) (z' : 𝓞 K7) : ℂ :=
  ∑ p ∈ (kBoundaryPairs L U S δ g h R J).filter (fun p => p.1 * p.2 = z'),
    α (g * p.1) * β (h * p.2)

lemma kBoxM_disjoint {S δ : ℝ} (hS : 0 < S) {g : 𝓞 K7} (hg : g ≠ 0)
    {R : ℝ} (hR : 1 < R) {j1 j2 : InfinitePlace K7 → ℕ} (hne : j1 ≠ j2) :
    Disjoint (kBoxM S δ g R j1) (kBoxM S δ g R j2) := by
  rw [Finset.disjoint_left]
  intro m' hm1 hm2
  have h1 := (Finset.mem_filter.1 hm1).2
  have h2 := (Finset.mem_filter.1 hm2).2
  have hmLo : 0 < mLo S δ g := mLo_pos hS hg
  obtain ⟨v, hv⟩ : ∃ v, j1 v ≠ j2 v := Function.ne_iff.1 hne
  rcases Nat.lt_or_gt_of_ne hv with hlt | hgt
  · have hpow : R ^ (j1 v + 1) ≤ R ^ (j2 v) := pow_le_pow_right₀ hR.le hlt
    have hmul : mLo S δ g * R ^ (j1 v + 1) ≤ mLo S δ g * R ^ (j2 v) :=
      mul_le_mul_of_nonneg_left hpow hmLo.le
    linarith [(h1 v).2, (h2 v).1]
  · have hpow : R ^ (j2 v + 1) ≤ R ^ (j1 v) := pow_le_pow_right₀ hR.le hgt
    have hmul : mLo S δ g * R ^ (j2 v + 1) ≤ mLo S δ g * R ^ (j1 v) :=
      mul_le_mul_of_nonneg_left hpow hmLo.le
    linarith [(h2 v).2, (h1 v).1]

lemma kShiftedBoxM_realVal_bounds {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    {g : 𝓞 K7} (hg : IsPrimary g) {m' : 𝓞 K7} (hm' : m' ∈ kShiftedBoxM S δ g)
    (v : InfinitePlace K7) :
    mLo S δ g ≤ realVal m' v ∧
      realVal m' v ≤ mLo S δ g * ((cmax7 / cmin7) ^ 2 * S) := by
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  rcases (mem_kShiftedBoxM hS hδ2 hg0).1 hm' with ⟨hgp, hge, hle⟩
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hgpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hgv_pos : 0 < realVal g v := realVal_pos_of_isPrimary hg v
  have hgb := realVal_bounds_of_isPrimary hg v
  have hmb := realVal_bounds_of_isPrimary hgp v
  have hmul_eq : realVal (g * m') v = realVal g v * realVal m' v := realVal_mul g m' v
  have hrpow_ge : S ^ δ ≤ (CMGold.nrm (g * m') : ℝ) ^ (1 / (3 : ℝ)) := by
    have h1 : (S ^ (3 * δ)) ^ (1 / (3 : ℝ)) ≤ (CMGold.nrm (g * m') : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hge (by norm_num)
    rw [← Real.rpow_mul hSpos.le, show (3 * δ) * (1 / (3 : ℝ)) = δ by ring] at h1
    exact h1
  have hrpow_le : (CMGold.nrm (g * m') : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 - δ) := by
    have h1 : (CMGold.nrm (g * m') : ℝ) ^ (1 / (3 : ℝ)) ≤ (S ^ (3 * (1 - δ))) ^ (1 / (3 : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num)
    rw [← Real.rpow_mul hSpos.le, show (3 * (1 - δ)) * (1 / (3 : ℝ)) = 1 - δ by ring] at h1
    exact h1
  have hcmin := cmin7_pos
  have hcmax := cmax7_pos
  constructor
  · unfold mLo
    rw [div_le_iff₀ (by positivity)]
    have h1 : cmin7 * S ^ δ ≤ realVal g v * realVal m' v := by
      rw [← hmul_eq]
      exact (mul_le_mul_of_nonneg_left hrpow_ge hcmin.le).trans hmb.1
    have h2 : realVal g v * realVal m' v ≤
        (cmax7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) * realVal m' v :=
      mul_le_mul_of_nonneg_right hgb.2 (kShiftedBoxM_realVal_pos hS hδ2 hg hm' v).le
    have h3 : cmin7 * S ^ δ ≤ cmax7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * realVal m' v :=
      h1.trans h2
    calc (cmin7 / cmax7) * S ^ δ
        = (cmin7 * S ^ δ) / cmax7 := by ring
      _ ≤ (cmax7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * realVal m' v) / cmax7 :=
          div_le_div_of_nonneg_right h3 hcmax.le
      _ = realVal m' v * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) := by
          field_simp [hcmax.ne']
  · have h1 : realVal g v * realVal m' v ≤ cmax7 * S ^ (1 - δ) := by
      rw [← hmul_eq]
      exact hmb.2.trans (mul_le_mul_of_nonneg_left hrpow_le hcmax.le)
    have h2 : (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) * realVal m' v ≤
        realVal g v * realVal m' v :=
      mul_le_mul_of_nonneg_right hgb.1 (kShiftedBoxM_realVal_pos hS hδ2 hg hm' v).le
    have h3 : realVal m' v ≤ (cmax7 / cmin7) * S ^ (1 - δ) / (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 := h2.trans h1
      calc realVal m' v * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))
          = (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * realVal m' v) / cmin7 := by
              field_simp [hcmin.ne']
        _ ≤ (cmax7 * S ^ (1 - δ)) / cmin7 := div_le_div_of_nonneg_right h4 hcmin.le
        _ = (cmax7 / cmin7) * S ^ (1 - δ) := by ring
    have hS12 : S ^ (1 - δ) ≤ S ^ δ * S := by
      have hr : S ^ δ * S = S ^ (δ + 1) := by
        conv_lhs => arg 2; rw [← Real.rpow_one S]
        rw [← Real.rpow_add hSpos]
      rw [hr]
      exact Real.rpow_le_rpow_of_exponent_le hS (by linarith)
    refine h3.trans ?_
    unfold mLo
    have h4 : (cmax7 / cmin7) * S ^ (1 - δ) / (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) ≤
        (cmax7 / cmin7) * (S ^ δ * S) / (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS12 (by positivity)) (by positivity)
    refine h4.trans_eq ?_
    field_simp [hcmin.ne', hcmax.ne']

/-- Exact separation identity for `kShiftedBilinSum` into 3D logarithmic boxes plus a 6-face
boundary strip. -/
lemma kShiftedBilinSum_split {L U : InfinitePlace K7 → ℝ} (hL : ∀ v, 0 < L v)
    (hLU : ∀ v, L v ≤ U v)
    {S δ : ℝ} (hS : 1 ≤ S) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    {α β : 𝓞 K7 → ℂ} {g h : 𝓞 K7} (hg : IsPrimary g) (hh : IsPrimary h)
    {c : 𝓞 K7} (χ : CMGold.QChar c)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (J : ℕ) (hJ : (cmax7 / cmin7) ^ 2 * S < (1 + Δ) ^ J) :
    let R := 1 + Δ
    kShiftedBilinSum L U S δ α β g h χ =
      (∑ j ∈ gridIdx J,
        (∑ m' ∈ kBoxM S δ g R j, α (g * m') * CMGold.qCharEval χ m') *
        (∑ k' ∈ kBoxK L U S δ g h R j, β (h * k') * CMGold.qCharEval χ k')) +
      ∑ z' ∈ kBoundarySet L U g h R,
        kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z' := by
  intro R
  have hR1 : 1 < R := by dsimp only [R]; linarith
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  have hmLo_pos : 0 < mLo S δ g := mLo_pos hSpos hg0
  let AllP : Finset (𝓞 K7 × 𝓞 K7) :=
    (kShiftedBoxM S δ g).biUnion (fun m' =>
      (embBox (fun v => L v / (realVal g v * realVal m' v * realVal h v))
              (fun v => U v / (realVal g v * realVal m' v * realVal h v))).image
        (fun k' => (m', k')))
  have hmem_AllP : ∀ p : 𝓞 K7 × 𝓞 K7, p ∈ AllP ↔
      p.1 ∈ kShiftedBoxM S δ g ∧
      p.2 ∈ embBox (fun v => L v / (realVal g v * realVal p.1 v * realVal h v))
                   (fun v => U v / (realVal g v * realVal p.1 v * realVal h v)) := by
    intro p
    simp only [AllP, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨m', hm', k', hk', hmk⟩
      have h1 : m' = p.1 := congrArg Prod.fst hmk
      have h2 : k' = p.2 := congrArg Prod.snd hmk
      subst h1; subst h2
      exact ⟨hm', hk'⟩
    · rintro ⟨hm', hk'⟩
      exact ⟨p.1, hm', p.2, hk', Prod.mk.eta⟩
  have hlhs_eq : kShiftedBilinSum L U S δ α β g h χ =
      ∑ p ∈ AllP, α (g * p.1) * β (h * p.2) *
        CMGold.qCharEval χ p.1 * CMGold.qCharEval χ p.2 := by
    unfold kShiftedBilinSum
    have hdisj : Set.PairwiseDisjoint (kShiftedBoxM S δ g : Set (𝓞 K7)) (fun m' =>
        (embBox (fun v => L v / (realVal g v * realVal m' v * realVal h v))
                (fun v => U v / (realVal g v * realVal m' v * realVal h v))).image
          (fun k' => (m', k'))) := by
      intro m1 _ m2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_image]
    intro k1 _ k2 _ heq
    exact congrArg Prod.snd heq
  let GoodP : Finset (𝓞 K7 × 𝓞 K7) :=
    (gridIdx J).biUnion (fun j => kBoxM S δ g R j ×ˢ kBoxK L U S δ g h R j)
  have hGood_sub : GoodP ⊆ AllP := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨j, _, hpk⟩
    rcases Finset.mem_product.1 hpk with ⟨hm', hk'⟩
    rcases Finset.mem_filter.1 hm' with ⟨hmS, hmb⟩
    refine (hmem_AllP p).2 ⟨hmS, mem_embBox.2 fun v => ?_⟩
    have hgv := realVal_pos_of_isPrimary hg v
    have hhv := realVal_pos_of_isPrimary hh v
    have hm'v := kShiftedBoxM_realVal_pos hS hδ2 hg hmS v
    have hkb := (mem_embBox.1 hk') v
    have hUv : 0 < U v := (hL v).trans_le (hLU v)
    constructor
    · have h1 : L v / (realVal g v * realVal p.1 v * realVal h v) ≤
          kBoxKLo L S δ g h R j v := by
        unfold kBoxKLo
        refine div_le_div_of_nonneg_left (hL v).le (by positivity) ?_
        have := (hmb v).1
        nlinarith [mul_pos hgv hhv]
      exact h1.trans hkb.1
    · have h2 : kBoxKHi U S δ g h R j v ≤
          U v / (realVal g v * realVal p.1 v * realVal h v) := by
        unfold kBoxKHi
        refine div_le_div_of_nonneg_left hUv.le (by positivity) ?_
        have := (hmb v).2
        nlinarith [mul_pos hgv hhv]
      exact hkb.2.trans h2
  have hGood_disj : Set.PairwiseDisjoint (gridIdx J : Set (InfinitePlace K7 → ℕ))
      (fun j => kBoxM S δ g R j ×ˢ kBoxK L U S δ g h R j) := by
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.1 (kBoxM_disjoint hSpos hg0 hR1 hne)
      (Finset.mem_product.1 hp1).1 (Finset.mem_product.1 hp2).1
  have hAll_eq : AllP = GoodP ∪ kBoundaryPairs L U S δ g h R J := by
    ext p
    rw [Finset.mem_union]
    unfold kBoundaryPairs
    simp only [Finset.mem_filter]
    constructor
    · intro hp
      by_cases hgood : ∃ j ∈ gridIdx J, p.1 ∈ kBoxM S δ g R j ∧ p.2 ∈ kBoxK L U S δ g h R j
      · left
        rcases hgood with ⟨j, hj, hm', hk'⟩
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_product.2 ⟨hm', hk'⟩⟩
      · right; exact ⟨hp, hgood⟩
    · rintro (hp | ⟨hp, _⟩)
      · exact hGood_sub hp
      · exact hp
  have hDisj_GB : Disjoint GoodP (kBoundaryPairs L U S δ g h R J) := by
    rw [Finset.disjoint_left]
    intro p hpG hpB
    rcases Finset.mem_biUnion.1 hpG with ⟨j, hj, hpk⟩
    exact (Finset.mem_filter.1 hpB).2 ⟨j, hj, Finset.mem_product.1 hpk⟩
  rw [hlhs_eq, hAll_eq, Finset.sum_union hDisj_GB]
  congr 1
  · rw [Finset.sum_biUnion hGood_disj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun k' _ => by ring
  · have hmaps : ∀ p ∈ kBoundaryPairs L U S δ g h R J, p.1 * p.2 ∈ kBoundarySet L U g h R := by
      intro p hpB
      rcases Finset.mem_filter.1 hpB with ⟨hpAll, hnot⟩
      rcases (hmem_AllP p).1 hpAll with ⟨hmS, hkB⟩
      have hbox : p.1 * p.2 ∈ embBox (kDivBoxL L g h) (kDivBoxU U g h) := by
        refine mem_embBox.2 fun v => ?_
        have hgv := realVal_pos_of_isPrimary hg v
        have hhv := realVal_pos_of_isPrimary hh v
        have hm'v := kShiftedBoxM_realVal_pos hS hδ2 hg hmS v
        have hkb := (mem_embBox.1 hkB) v
        unfold kDivBoxL kDivBoxU
        rw [realVal_mul, le_div_iff₀ (mul_pos hgv hhv), div_le_iff₀ (mul_pos hgv hhv)]
        rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hkb
        constructor <;> linarith
      refine Finset.mem_filter.2 ⟨hbox, ?_⟩
      let j0 : InfinitePlace K7 → ℕ :=
        fun v => ⌊Real.log (realVal p.1 v / mLo S δ g) / Real.log R⌋₊
      have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
      have hj0_mem : j0 ∈ gridIdx J := by
        unfold gridIdx
        rw [Fintype.mem_piFinset]
        intro v
        rw [Finset.mem_range]
        have hb := kShiftedBoxM_realVal_bounds hS hδ hδ2 hg hmS v
        have hdiv_lt : realVal p.1 v / mLo S δ g < R ^ J := by
          rw [div_lt_iff₀ hmLo_pos]
          calc realVal p.1 v ≤ mLo S δ g * ((cmax7 / cmin7) ^ 2 * S) := hb.2
            _ < mLo S δ g * R ^ J := mul_lt_mul_of_pos_left hJ hmLo_pos
            _ = R ^ J * mLo S δ g := mul_comm _ _
        have hdiv_pos : 0 < realVal p.1 v / mLo S δ g :=
          div_pos (kShiftedBoxM_realVal_pos hS hδ2 hg hmS v) hmLo_pos
        have hlog_lt : Real.log (realVal p.1 v / mLo S δ g) < (J : ℝ) * Real.log R := by
          have := Real.log_lt_log hdiv_pos hdiv_lt
          rwa [Real.log_pow] at this
        have hq_lt : Real.log (realVal p.1 v / mLo S δ g) / Real.log R < (J : ℝ) :=
          (div_lt_iff₀ hlogR_pos).2 hlog_lt
        have hq_nn : 0 ≤ Real.log (realVal p.1 v / mLo S δ g) / Real.log R := by
          have hge1 : 1 ≤ realVal p.1 v / mLo S δ g := (one_le_div hmLo_pos).2 hb.1
          exact div_nonneg (Real.log_nonneg hge1) hlogR_pos.le
        exact (Nat.floor_lt hq_nn).2 hq_lt
      have hm'_j0 : p.1 ∈ kBoxM S δ g R j0 := by
        refine Finset.mem_filter.2 ⟨hmS, fun v => ?_⟩
        have hb := kShiftedBoxM_realVal_bounds hS hδ hδ2 hg hmS v
        have hge1 : 1 ≤ realVal p.1 v / mLo S δ g := (one_le_div hmLo_pos).2 hb.1
        have hq_nn : 0 ≤ Real.log (realVal p.1 v / mLo S δ g) / Real.log R :=
          div_nonneg (Real.log_nonneg hge1) hlogR_pos.le
        have hfl_le : (j0 v : ℝ) ≤ Real.log (realVal p.1 v / mLo S δ g) / Real.log R :=
          Nat.floor_le hq_nn
        have hfl_lt : Real.log (realVal p.1 v / mLo S δ g) / Real.log R < (j0 v : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [le_div_iff₀ hlogR_pos] at hfl_le
        rw [div_lt_iff₀ hlogR_pos] at hfl_lt
        have hdiv_pos : 0 < realVal p.1 v / mLo S δ g :=
          div_pos (kShiftedBoxM_realVal_pos hS hδ2 hg hmS v) hmLo_pos
        constructor
        · have hexp := Real.exp_le_exp.2 hfl_le
          rw [Real.exp_log hdiv_pos, ← Real.log_pow, Real.exp_log (pow_pos (by linarith) _)] at hexp
          have h' := (le_div_iff₀ hmLo_pos).1 hexp
          linarith
        · have hexp := Real.exp_lt_exp.2 hfl_lt
          have hpow_log : ((j0 v : ℝ) + 1) * Real.log R = Real.log (R ^ (j0 v + 1)) := by
            rw [Real.log_pow]; push_cast; ring
          rw [Real.exp_log hdiv_pos, hpow_log, Real.exp_log (pow_pos (by linarith) _)] at hexp
          have h' := (div_lt_iff₀ hmLo_pos).1 hexp
          linarith
      have hnot_k : p.2 ∉ kBoxK L U S δ g h R j0 :=
        fun hk => hnot ⟨j0, hj0_mem, hm'_j0, hk⟩
      unfold kBoxK at hnot_k
      rw [mem_embBox] at hnot_k
      push Not at hnot_k
      rcases hnot_k with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have hgv := realVal_pos_of_isPrimary hg v
      have hhv := realVal_pos_of_isPrimary hh v
      have hm'b := (Finset.mem_filter.1 hm'_j0).2 v
      have hk'v_pos : 0 < realVal p.2 v := by
        have hkb := (mem_embBox.1 hkB) v
        have hm'v := kShiftedBoxM_realVal_pos hS hδ2 hg hmS v
        exact (div_pos (hL v) (by positivity)).trans_le hkb.1
      by_cases hlt : realVal p.2 v < kBoxKLo L S δ g h R j0 v
      · left
        rw [realVal_mul]
        calc realVal p.1 v * realVal p.2 v
            < (mLo S δ g * R ^ (j0 v + 1)) * kBoxKLo L S δ g h R j0 v := by
              exact mul_lt_mul'' hm'b.2 hlt (kShiftedBoxM_realVal_pos hS hδ2 hg hmS v).le
                hk'v_pos.le
          _ = R * kDivBoxL L g h v := by
              unfold kBoxKLo kDivBoxL
              rw [pow_succ]
              have hRpow : R ^ (j0 v) ≠ 0 := (pow_pos (by linarith) _).ne'
              field_simp [hgv.ne', hhv.ne', hmLo_pos.ne', hRpow]
      · right
        have hgt : kBoxKHi U S δ g h R j0 v < realVal p.2 v := hv (not_lt.1 hlt)
        rw [realVal_mul]
        calc kDivBoxU U g h v / R
            = (mLo S δ g * R ^ (j0 v)) * kBoxKHi U S δ g h R j0 v := by
              unfold kBoxKHi kDivBoxU
              rw [pow_succ]
              have hRpow : R ^ (j0 v) ≠ 0 := (pow_pos (by linarith) _).ne'
              have hR0 : R ≠ 0 := by linarith
              field_simp [hgv.ne', hhv.ne', hmLo_pos.ne', hRpow, hR0]
          _ < realVal p.1 v * realVal p.2 v := by
              have hKpos : 0 < kBoxKHi U S δ g h R j0 v := by
                unfold kBoxKHi
                have hUv : 0 < U v := (hL v).trans_le (hLU v)
                positivity
              have hp1_pos : 0 < realVal p.1 v :=
                lt_of_lt_of_le (mul_pos hmLo_pos (pow_pos (by linarith) _)) hm'b.1
              exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm'b.1 hKpos.le)
                (mul_lt_mul_of_pos_left hgt hp1_pos)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.1 * p.2) hmaps]
    refine Finset.sum_congr rfl fun z' _ => ?_
    unfold kBoundaryCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have heq : p.1 * p.2 = z' := (Finset.mem_filter.1 hp).2
    rw [← heq, CMGold.qCharEval_mul]
    ring

/-! ### Section 2: Cardinality bound for the 6-face boundary strip -/

lemma card_kBoundarySet_le {L U : InfinitePlace K7 → ℝ} {S c_lo c_hi Δ : ℝ}
    (hS : 0 < S) (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (hΔ : 0 < Δ) (_hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S)
    {g h : 𝓞 K7} (hg : IsPrimary g) (hh : IsPrimary h) :
    let S' := S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))
    ((kBoundarySet L U g h (1 + Δ)).card : ℝ) ≤
      (6000 * (c_hi / cmin7 ^ 2) ^ 3) * (Δ * S' ^ 3 + S' ^ 2) := by
  intro S'
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  have hh0 : h ≠ 0 := isPrimary_ne_zero hh
  have hgpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hhpos : (0 : ℝ) < (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have hS'_pos : 0 < S' := div_pos hS (by positivity)
  have hcmin := cmin7_pos
  have hc1 : (1 : ℝ) ≤ c_hi / cmin7 ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hcmin)]
    have hcm1 : cmin7 ^ 2 ≤ 1 := by nlinarith [cmin7_le_one, hcmin]
    linarith
  by_cases hemp : kBoundarySet L U g h (1 + Δ) = ∅
  · rw [hemp]; simp; positivity
  obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  have hz0_box : z0 ∈ embBox (kDivBoxL L g h) (kDivBoxU U g h) := (Finset.mem_filter.1 hz0).1
  let L' := kDivBoxL L g h
  let U' := kDivBoxU U g h
  let S_face := (c_hi / cmin7 ^ 2) * S'
  have hL'_pos : ∀ v, 0 < L' v := fun v =>
    div_pos (lt_of_lt_of_le (mul_pos hlo hS) (hLU v).1)
      (mul_pos (realVal_pos_of_isPrimary hg v) (realVal_pos_of_isPrimary hh v))
  have hU'_le : ∀ v, U' v ≤ S_face := by
    intro v
    unfold U' kDivBoxU S_face S'
    have hgb := (realVal_bounds_of_isPrimary hg v).1
    have hhb := (realVal_bounds_of_isPrimary hh v).1
    have hmul_ge : cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ)) ≤
        realVal g v * realVal h v := by
      rw [Real.mul_rpow hgpos.le hhpos.le]
      calc cmin7 ^ 2 * ((CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ)))
          = (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) *
            (cmin7 * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ))) := by ring
        _ ≤ realVal g v * realVal h v :=
            mul_le_mul hgb hhb (by positivity) (realVal_pos_of_isPrimary hg v).le
    calc U v / (realVal g v * realVal h v)
        ≤ (c_hi * S) / (cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) :=
          div_le_div₀ (by positivity) (hLU v).2.2 (by positivity) hmul_ge
      _ = (c_hi / cmin7 ^ 2) * (S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) := by
          ring
  have hLU' : ∀ v, L' v ≤ U' v := fun v =>
    div_le_div_of_nonneg_right (hLU v).2.1
      (mul_pos (realVal_pos_of_isPrimary hg v) (realVal_pos_of_isPrimary hh v)).le
  have hS_face_ge1 : 1 ≤ S_face := by
    have hz0_ne : z0 ≠ 0 := embBox_ne_zero hL'_pos hz0_box
    have hn1 : (1 : ℝ) ≤ (CMGold.nrm z0 : ℝ) := by exact_mod_cast (nrm_pos_iff z0).2 hz0_ne
    have hnb := (embBox_nrm_bounds hL'_pos hz0_box).2
    have hprod : ∏ v : InfinitePlace K7, U' v ≤ S_face ^ 3 := by
      rw [← prod_const_infinitePlace]
      exact Finset.prod_le_prod₀ (fun v _ => (hL'_pos v).le.trans (hLU' v)) (fun v _ => hU'_le v)
    have h3 : (1 : ℝ) ^ 3 ≤ S_face ^ 3 := by linarith [hn1.trans (hnb.trans hprod)]
    by_contra hlt
    push Not at hlt
    have hsf_nn : 0 ≤ S_face := by dsimp only [S_face]; positivity
    have : S_face ^ 3 < 1 := by nlinarith [sq_nonneg S_face]
    linarith
  let FL (v : InfinitePlace K7) : Finset (𝓞 K7) :=
    embBox L' (Function.update U' v (min (U' v) ((1 + Δ) * L' v)))
  let FR (v : InfinitePlace K7) : Finset (𝓞 K7) :=
    embBox (Function.update L' v (max (L' v) (U' v / (1 + Δ)))) U'
  have hsub : kBoundarySet L U g h (1 + Δ) ⊆
      (Finset.univ : Finset (InfinitePlace K7)).biUnion (fun v => FL v ∪ FR v) := by
    intro z' hz'
    rcases Finset.mem_filter.1 hz' with ⟨hzB, v, hcond⟩
    refine Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, Finset.mem_union.2 ?_⟩
    rcases hcond with hlt | hgt
    · left
      refine mem_embBox.2 fun w => ?_
      have hbw := (mem_embBox.1 hzB) w
      by_cases hw : w = v
      · subst hw; simp only [Function.update_self]
        exact ⟨hbw.1, le_min hbw.2 hlt.le⟩
      · simp only [Function.update_of_ne hw]; exact hbw
    · right
      refine mem_embBox.2 fun w => ?_
      have hbw := (mem_embBox.1 hzB) w
      by_cases hw : w = v
      · subst hw; simp only [Function.update_self]
        exact ⟨max_le hbw.1 hgt.le, hbw.2⟩
      · simp only [Function.update_of_ne hw]; exact hbw
  have hFL_card : ∀ v : InfinitePlace K7, ((FL v).card : ℝ) ≤ Δ * S_face ^ 3 + 1000 * S_face ^ 2 := by
    intro v
    let Uf := Function.update U' v (min (U' v) ((1 + Δ) * L' v))
    have hLUf : ∀ w, L' w ≤ Uf w ∧ Uf w - L' w ≤ S_face := by
      intro w
      by_cases hw : w = v
      · subst hw; simp only [Uf, Function.update_self]
        refine ⟨le_min (hLU' w) (by nlinarith [hL'_pos w]), ?_⟩
        linarith [min_le_left (U' w) ((1 + Δ) * L' w), hU'_le w, hL'_pos w]
      · simp only [Uf, Function.update_of_ne hw]
        exact ⟨hLU' w, by linarith [hU'_le w, hL'_pos w]⟩
    have happ := (abs_le.1 (card_embBox_approx (zero_le_one.trans hS_face_ge1) hLUf)).2
    have hvol : ∏ w : InfinitePlace K7, (Uf w - L' w) ≤ Δ * S_face ^ 3 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
      have hv_w : Uf v - L' v ≤ Δ * S_face := by
        simp only [Uf, Function.update_self]
        have h1 : min (U' v) ((1 + Δ) * L' v) - L' v ≤ Δ * L' v := by
          linarith [min_le_right (U' v) ((1 + Δ) * L' v)]
        exact h1.trans (mul_le_mul_of_nonneg_left ((hLU' v).trans (hU'_le v)) hΔ.le)
      have hrest : ∏ w ∈ Finset.univ.erase v, (Uf w - L' w) ≤ S_face ^ 2 := by
        calc ∏ w ∈ Finset.univ.erase v, (Uf w - L' w)
            ≤ ∏ _w ∈ Finset.univ.erase v, S_face :=
              Finset.prod_le_prod₀ (fun w _ => sub_nonneg.2 (hLUf w).1) (fun w _ => (hLUf w).2)
          _ = S_face ^ (Finset.univ.erase v).card := Finset.prod_const _
          _ = S_face ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, card_infinitePlace_K7]
      calc (Uf v - L' v) * ∏ w ∈ Finset.univ.erase v, (Uf w - L' w)
          ≤ (Δ * S_face) * S_face ^ 2 :=
            mul_le_mul hv_w hrest (Finset.prod_nonneg fun w _ => sub_nonneg.2 (hLUf w).1)
              (by positivity)
        _ = Δ * S_face ^ 3 := by ring
    have hS2 : 1 + S_face ^ 2 ≤ 2 * S_face ^ 2 := by nlinarith [hS_face_ge1]
    have hvol_nn : 0 ≤ Δ * S_face ^ 3 := by positivity
    linarith [div_le_self hvol_nn (by norm_num : (1 : ℝ) ≤ 7)]
  have hFR_card : ∀ v : InfinitePlace K7, ((FR v).card : ℝ) ≤ Δ * S_face ^ 3 + 1000 * S_face ^ 2 := by
    intro v
    let Lf := Function.update L' v (max (L' v) (U' v / (1 + Δ)))
    have hLUf : ∀ w, Lf w ≤ U' w ∧ U' w - Lf w ≤ S_face := by
      intro w
      by_cases hw : w = v
      · subst hw; simp only [Lf, Function.update_self]
        have hdiv_le : U' w / (1 + Δ) ≤ U' w :=
          div_le_self ((hL'_pos w).le.trans (hLU' w)) (by linarith)
        refine ⟨max_le (hLU' w) hdiv_le, ?_⟩
        linarith [le_max_left (L' w) (U' w / (1 + Δ)), hU'_le w, hL'_pos w]
      · simp only [Lf, Function.update_of_ne hw]
        exact ⟨hLU' w, by linarith [hU'_le w, hL'_pos w]⟩
    have happ := (abs_le.1 (card_embBox_approx (zero_le_one.trans hS_face_ge1) hLUf)).2
    have hvol : ∏ w : InfinitePlace K7, (U' w - Lf w) ≤ Δ * S_face ^ 3 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
      have hv_w : U' v - Lf v ≤ Δ * S_face := by
        simp only [Lf, Function.update_self]
        have h1 : U' v - max (L' v) (U' v / (1 + Δ)) ≤ U' v - U' v / (1 + Δ) := by
          linarith [le_max_right (L' v) (U' v / (1 + Δ))]
        have h2 : U' v - U' v / (1 + Δ) = (Δ / (1 + Δ)) * U' v := by
          field_simp [(show (0 : ℝ) < 1 + Δ by linarith).ne']; ring
        have h3 : (Δ / (1 + Δ)) * U' v ≤ Δ * S_face := by
          calc (Δ / (1 + Δ)) * U' v ≤ Δ * U' v :=
                mul_le_mul_of_nonneg_right (div_le_self hΔ.le (by linarith))
                  ((hL'_pos v).le.trans (hLU' v))
            _ ≤ Δ * S_face := mul_le_mul_of_nonneg_left (hU'_le v) hΔ.le
        exact h1.trans (h2.le.trans h3)
      have hrest : ∏ w ∈ Finset.univ.erase v, (U' w - Lf w) ≤ S_face ^ 2 := by
        calc ∏ w ∈ Finset.univ.erase v, (U' w - Lf w)
            ≤ ∏ _w ∈ Finset.univ.erase v, S_face :=
              Finset.prod_le_prod₀ (fun w _ => sub_nonneg.2 (hLUf w).1) (fun w _ => (hLUf w).2)
          _ = S_face ^ (Finset.univ.erase v).card := Finset.prod_const _
          _ = S_face ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, card_infinitePlace_K7]
      calc (U' v - Lf v) * ∏ w ∈ Finset.univ.erase v, (U' w - Lf w)
          ≤ (Δ * S_face) * S_face ^ 2 :=
            mul_le_mul hv_w hrest (Finset.prod_nonneg fun w _ => sub_nonneg.2 (hLUf w).1)
              (by positivity)
        _ = Δ * S_face ^ 3 := by ring
    have hS2 : 1 + S_face ^ 2 ≤ 2 * S_face ^ 2 := by nlinarith [hS_face_ge1]
    have hvol_nn : 0 ≤ Δ * S_face ^ 3 := by positivity
    linarith [div_le_self hvol_nn (by norm_num : (1 : ℝ) ≤ 7)]
  have hcard_le : ((kBoundarySet L U g h (1 + Δ)).card : ℝ) ≤
      6 * (Δ * S_face ^ 3 + 1000 * S_face ^ 2) := by
    have h1 : (kBoundarySet L U g h (1 + Δ)).card ≤
        ∑ v : InfinitePlace K7, ((FL v).card + (FR v).card) := by
      calc (kBoundarySet L U g h (1 + Δ)).card
          ≤ ((Finset.univ : Finset (InfinitePlace K7)).biUnion (fun v => FL v ∪ FR v)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v : InfinitePlace K7, (FL v ∪ FR v).card := Finset.card_biUnion_le
        _ ≤ ∑ v : InfinitePlace K7, ((FL v).card + (FR v).card) :=
            Finset.sum_le_sum fun v _ => Finset.card_union_le _ _
    have h2 : ((kBoundarySet L U g h (1 + Δ)).card : ℝ) ≤
        ∑ v : InfinitePlace K7, (((FL v).card : ℝ) + ((FR v).card : ℝ)) := by
      exact_mod_cast h1
    refine h2.trans ?_
    calc ∑ v : InfinitePlace K7, (((FL v).card : ℝ) + ((FR v).card : ℝ))
        ≤ ∑ _v : InfinitePlace K7, (2 * (Δ * S_face ^ 3 + 1000 * S_face ^ 2)) :=
          Finset.sum_le_sum fun v _ => by linarith [hFL_card v, hFR_card v]
      _ = 6 * (Δ * S_face ^ 3 + 1000 * S_face ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, card_infinitePlace_K7, nsmul_eq_mul]; ring
  refine hcard_le.trans ?_
  have hc23 : (c_hi / cmin7 ^ 2) ^ 2 ≤ (c_hi / cmin7 ^ 2) ^ 3 := by
    have hsq : 0 ≤ (c_hi / cmin7 ^ 2) ^ 2 := by positivity
    nlinarith
  dsimp only [S_face]
  rw [mul_pow, mul_pow]
  have hA : 6 * (Δ * ((c_hi / cmin7 ^ 2) ^ 3 * S' ^ 3)) ≤
      6000 * (c_hi / cmin7 ^ 2) ^ 3 * (Δ * S' ^ 3) := by
    have : 0 ≤ (c_hi / cmin7 ^ 2) ^ 3 * (Δ * S' ^ 3) := by positivity
    linarith
  have hB : 6 * (1000 * ((c_hi / cmin7 ^ 2) ^ 2 * S' ^ 2)) ≤
      6000 * (c_hi / cmin7 ^ 2) ^ 3 * S' ^ 2 := by
    have : 0 ≤ S' ^ 2 := by positivity
    nlinarith
  linarith

/-! ### Section 3: Total boundary-strip bound via one-shot linear large sieve -/

lemma norm_kBoundaryCoeff_le {L U : InfinitePlace K7 → ℝ} {S δ C_α C_β : ℝ}
    (hS : 1 ≤ S) (hδ2 : δ ≤ 1 / 2) (hCα : 0 ≤ C_α) (hCβ : 0 ≤ C_β)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    {g h : 𝓞 K7} (hg : IsPrimary g) (R : ℝ) (J : ℕ) {z' : 𝓞 K7} (hz' : z' ≠ 0) :
    ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ≤
      C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ) ^ 2 := by
  unfold kBoundaryCoeff
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  have hlog_nn : 0 ≤ Real.log S + 1 := by linarith [Real.log_nonneg hS]
  let F := (kBoundaryPairs L U S δ g h R J).filter (fun p => p.1 * p.2 = z')
  have hterm : ∀ p ∈ F, ‖α (g * p.1) * β (h * p.2)‖ ≤
      C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
    have hp1S : p.1 ∈ kShiftedBoxM S δ g := by
      have hpAll := (Finset.mem_filter.1 hpB).1
      rcases Finset.mem_biUnion.1 hpAll with ⟨m', hm', hk'⟩
      rcases Finset.mem_image.1 hk' with ⟨_, _, heq⟩
      rwa [← congrArg Prod.fst heq]
    have hp1_ne : p.1 ≠ 0 := kShiftedBoxM_ne_zero hS hδ2 hg0 hp1S
    have htau_mul : kTau (g * p.1) ≤ kTau g * kTau p.1 := kTau_mul_le hg0 hp1_ne
    have htau_dvd : kTau p.1 ≤ kTau z' := kTau_le_of_dvd hz' ⟨p.2, hpz.symm⟩
    have htau_le : (kTau (g * p.1) : ℝ) ≤ (kTau g : ℝ) * (kTau z' : ℝ) := by
      exact_mod_cast htau_mul.trans (Nat.mul_le_mul_left (kTau g) htau_dvd)
    rw [norm_mul]
    calc ‖α (g * p.1)‖ * ‖β (h * p.2)‖
        ≤ (C_α * (kTau (g * p.1) : ℝ)) * (C_β * (Real.log S + 1)) :=
          mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
      _ ≤ (C_α * ((kTau g : ℝ) * (kTau z' : ℝ))) * (C_β * (Real.log S + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htau_le hCα) (by positivity)
      _ = C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ) := by ring
  have hcard : F.card ≤ kTau z' := by
    unfold kTau
    refine Finset.card_le_card_of_injOn (fun p => primary p.1) ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpB, hpz⟩
      have hp1S : p.1 ∈ kShiftedBoxM S δ g := by
        rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hpB).1 with ⟨m', hm', hk'⟩
        rcases Finset.mem_image.1 hk' with ⟨_, _, heq⟩
        rwa [← congrArg Prod.fst heq]
      have hp1_ne : p.1 ≠ 0 := kShiftedBoxM_ne_zero hS hδ2 hg0 hp1S
      exact mem_kDivisors.2 ⟨hz', isPrimary_primary hp1_ne,
        (primary_associated p.1).dvd.trans ⟨p.2, hpz.symm⟩⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_filter.1 hp1 with ⟨hp1B, hp1z⟩
      rcases Finset.mem_filter.1 hp2 with ⟨hp2B, hp2z⟩
      have hp1S : p1.1 ∈ kShiftedBoxM S δ g := by
        rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hp1B).1 with ⟨m', hm', hk'⟩
        rcases Finset.mem_image.1 hk' with ⟨_, _, h'⟩
        rwa [← congrArg Prod.fst h']
      have hp2S : p2.1 ∈ kShiftedBoxM S δ g := by
        rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hp2B).1 with ⟨m', hm', hk'⟩
        rcases Finset.mem_image.1 hk' with ⟨_, _, h'⟩
        rwa [← congrArg Prod.fst h']
      have h1 : p1.1 = p2.1 := primary_injOn_kShiftedBoxM hS hδ2 hg0 hp1S hp2S heq
      have hp1_ne : p1.1 ≠ 0 := kShiftedBoxM_ne_zero hS hδ2 hg0 hp1S
      have h2 : p1.2 = p2.2 := mul_left_cancel₀ hp1_ne (by rw [hp1z, ← hp2z, h1])
      exact Prod.ext h1 h2
  calc ‖∑ p ∈ F, α (g * p.1) * β (h * p.2)‖
      ≤ ∑ p ∈ F, ‖α (g * p.1) * β (h * p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ F, (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (kTau z' : ℝ) * (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ) ^ 2 := by ring

def kBdryK (c_hi : ℝ) : ℝ := c_hi / cmin7 ^ 2

def kBdryBase (c_hi : ℝ) : ℝ := 6 * kBallConst * (3 * Real.log (kBdryK c_hi) + 3)

def kBdryConst (c_hi : ℝ) : ℝ :=
  10 ^ 4 * (kBdryK c_hi) ^ 4 * ((kBdryBase c_hi) ^ 8) ^ 9 * Real.sqrt kLSBoxC

lemma one_le_kBdryK {c_hi : ℝ} (hhi : 1 ≤ c_hi) : (1 : ℝ) ≤ kBdryK c_hi := by
  unfold kBdryK
  rw [one_le_div (sq_pos_of_pos cmin7_pos)]
  have : cmin7 ^ 2 ≤ 1 := by nlinarith only [cmin7_le_one, cmin7_pos]
  linarith only [hhi, this]

lemma one_le_kBdryBase {c_hi : ℝ} (hhi : 1 ≤ c_hi) : (1 : ℝ) ≤ kBdryBase c_hi := by
  unfold kBdryBase
  have h1 := one_le_kBallConst
  have h2 := Real.log_nonneg (one_le_kBdryK hhi)
  nlinarith only [h1, h2]

lemma kBdryConst_pos {c_hi : ℝ} (hhi : 1 ≤ c_hi) : 0 < kBdryConst c_hi := by
  unfold kBdryConst
  have h10 : (0 : ℝ) < 10 ^ 4 := by norm_num
  have hK : 0 < kBdryK c_hi := zero_lt_one.trans_le (one_le_kBdryK hhi)
  have hB : 0 < kBdryBase c_hi := zero_lt_one.trans_le (one_le_kBdryBase hhi)
  have hls : 0 < Real.sqrt kLSBoxC := Real.sqrt_pos.2 kLSBoxC_pos
  exact mul_pos (mul_pos (mul_pos h10 (pow_pos hK 4)) (pow_pos (pow_pos hB 8) 9)) hls

private lemma sqrt_sqrt_pow_256 {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (x ^ (2 ^ 8))) = x ^ 64 := by
  have h1 : x ^ (2 ^ 8) = ((x ^ 64) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
  rw [h1, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (pow_nonneg hx 64)]

private lemma boundary_strip_L2_sqrt {L U : InfinitePlace K7 → ℝ}
    {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ2 : δ ≤ 1 / 2) (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    {g h : 𝓞 K7} (hgp : IsPrimary g) (hhp : IsPrimary h)
    (hR'_ge1 : 1 ≤ kBdryK c_hi * (S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))))
    (J : ℕ) :
    let R := 1 + Δ
    let S' := S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))
    Real.sqrt (∑ z' ∈ kBoundarySet L U g h R,
      ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2) ≤
    (10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 64 * C_α * C_β *
      (Real.log S + 1) ^ 65 * (kTau g : ℝ)) *
      (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ))) := by
  intro R S'
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hS]
  have hSpos : 0 < S := by linarith only [hS]
  have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hHpos : (0 : ℝ) < (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have hG1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hH1 : (1 : ℝ) ≤ (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have hS'_pos : 0 < S' := div_pos hSpos (Real.rpow_pos_of_pos (mul_pos hGpos hHpos) _)
  have hKhi1 : (1 : ℝ) ≤ kBdryK c_hi := one_le_kBdryK hhi
  have hKhi_pos : 0 < kBdryK c_hi := zero_lt_one.trans_le hKhi1
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith only [Real.log_nonneg hS1]
  have hL_nn : 0 ≤ Real.log S + 1 := by linarith only [hL1]
  have hB1 : (1 : ℝ) ≤ kBdryBase c_hi := one_le_kBdryBase hhi
  have hB_nn : 0 ≤ kBdryBase c_hi := by linarith only [hB1]
  have hBL_nn : 0 ≤ kBdryBase c_hi * (Real.log S + 1) := mul_nonneg hB_nn hL_nn
  set R' : ℝ := kBdryK c_hi * S'
  have hR'_pos : 0 < R' := mul_pos hKhi_pos hS'_pos
  have hL'_pos : ∀ v, 0 < kDivBoxL L g h v := fun v =>
    div_pos (lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1)
      (mul_pos (realVal_pos_of_isPrimary hgp v) (realVal_pos_of_isPrimary hhp v))
  have hU'_lt2 : ∀ v, kDivBoxU U g h v < 2 * kDivBoxL L g h v := fun v => by
    unfold kDivBoxU kDivBoxL
    have hpos := mul_pos (realVal_pos_of_isPrimary hgp v) (realVal_pos_of_isPrimary hhp v)
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hpos]
    have hLv : 0 < L v := lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1
    linarith only [(hLU v).2.2.1, hLv]
  have hU'_le : ∀ v, kDivBoxU U g h v ≤ R' := fun v => by
    dsimp only [R', S', kDivBoxU]; unfold kBdryK
    have hgb := (realVal_bounds_of_isPrimary hgp v).1
    have hhb := (realVal_bounds_of_isPrimary hhp v).1
    have hcmin := cmin7_pos
    have hmul_ge : cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ)) ≤
        realVal g v * realVal h v := by
      rw [Real.mul_rpow hGpos.le hHpos.le]
      calc cmin7 ^ 2 * ((CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ)))
          = (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) *
            (cmin7 * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ))) := by ring
        _ ≤ realVal g v * realVal h v :=
            mul_le_mul hgb hhb (mul_nonneg hcmin.le (Real.rpow_nonneg hHpos.le _))
              (realVal_pos_of_isPrimary hgp v).le
    calc U v / (realVal g v * realVal h v)
        ≤ (c_hi * S) / (cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) :=
          div_le_div₀ (mul_nonneg (by linarith only [hhi]) hSpos.le) (hLU v).2.2.2
            (mul_pos (sq_pos_of_pos hcmin) (Real.rpow_pos_of_pos (mul_pos hGpos hHpos) _)) hmul_ge
      _ = (c_hi / cmin7 ^ 2) * (S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) := by
          ring
  have htau8 : ∑ z' ∈ kBoundarySet L U g h R, ((kTau z' : ℝ) ^ 4) ^ 2 ≤
      R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8) := by
    have hpow8 : ∑ z' ∈ kBoundarySet L U g h R, ((kTau z' : ℝ) ^ 4) ^ 2 =
        ∑ z' ∈ kBoundarySet L U g h R, (kTau (primary z') : ℝ) ^ 8 := by
      refine Finset.sum_congr rfl fun z' _ => by rw [kTau_primary]; ring
    rw [hpow8]
    let N_R := ⌊R' ^ 3⌋₊
    have hNR1 : 1 ≤ N_R := Nat.le_floor (by simpa using one_le_pow₀ hR'_ge1)
    have hmaps : ∀ z' ∈ kBoundarySet L U g h R, primary z' ∈ kPrimaryBall N_R := by
      intro z' hz'
      have hzB := (Finset.mem_filter.1 hz').1
      have hz'0 : z' ≠ 0 := embBox_ne_zero hL'_pos hzB
      refine mem_kPrimaryBall.2 ⟨isPrimary_primary hz'0, ?_⟩
      rw [nrm_primary]
      refine Nat.le_floor ?_
      have hnb := (embBox_nrm_bounds hL'_pos hzB).2
      have hprod : ∏ v : InfinitePlace K7, kDivBoxU U g h v ≤ R' ^ 3 := by
        rw [← prod_const_infinitePlace]
        exact Finset.prod_le_prod₀ (fun v _ => (hL'_pos v).le.trans
          (div_le_div_of_nonneg_right (hLU v).2.1
            (mul_pos (realVal_pos_of_isPrimary hgp v) (realVal_pos_of_isPrimary hhp v)).le))
          (fun v _ => hU'_le v)
      exact hnb.trans hprod
    have hinj : ∀ z1 ∈ kBoundarySet L U g h R, ∀ z2 ∈ kBoundarySet L U g h R,
        primary z1 = primary z2 → z1 = z2 := fun z1 hz1 z2 hz2 heq =>
      primary_injOn_embBox hL'_pos hU'_lt2
        (Finset.mem_filter.1 hz1).1 (Finset.mem_filter.1 hz2).1 heq
    have hsum_le := sum_le_sum_of_injOn_nonneg primary hmaps hinj
      (fun _ _ => pow_nonneg (Nat.cast_nonneg _) 8) (f := fun z => (kTau z : ℝ) ^ 8)
    refine hsum_le.trans ?_
    have hmom := sum_kTau_pow_le 8 hNR1
    have hNR_le : (N_R : ℝ) ≤ R' ^ 3 := Nat.floor_le (pow_nonneg hR'_pos.le 3)
    have hS'3_eq : S' ^ 3 = S ^ 3 / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
      dsimp only [S']; rw [div_pow]
      have hGH3 : (((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) ^ 3 =
          (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hGpos hHpos).le]; norm_num
      rw [hGH3]
    have hR'3_le : R' ^ 3 ≤ (kBdryK c_hi) ^ 3 * S ^ 3 := by
      dsimp only [R']; rw [mul_pow, hS'3_eq]
      have hgh1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) := by nlinarith only [hG1, hH1]
      exact mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg hSpos.le 3) hgh1) (pow_nonneg hKhi_pos.le 3)
    have hlogNR : Real.log (N_R : ℝ) + 1 ≤ (3 * Real.log (kBdryK c_hi) + 3) * (Real.log S + 1) := by
      have hNRpos : (0 : ℝ) < (N_R : ℝ) := by exact_mod_cast hNR1
      have hlog1 : Real.log (N_R : ℝ) ≤ Real.log ((kBdryK c_hi) ^ 3 * S ^ 3) :=
        Real.log_le_log hNRpos (hNR_le.trans hR'3_le)
      rw [Real.log_mul (pow_pos hKhi_pos 3).ne' (pow_pos hSpos 3).ne',
        Real.log_pow, Real.log_pow] at hlog1
      push_cast at hlog1
      have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg hS1
      have hlogK_nn : 0 ≤ Real.log (kBdryK c_hi) := Real.log_nonneg hKhi1
      nlinarith only [hlog1, hlogS_nn, hlogK_nn]
    have hbase_le : 2 * kBallConst * (Real.log (N_R : ℝ) + 1) ≤ kBdryBase c_hi * (Real.log S + 1) := by
      unfold kBdryBase
      have hkb := kBallConst_pos; have hlk := Real.log_nonneg hKhi1
      have h1 : 2 * kBallConst * (Real.log (N_R : ℝ) + 1) ≤
          2 * kBallConst * ((3 * Real.log (kBdryK c_hi) + 3) * (Real.log S + 1)) :=
        mul_le_mul_of_nonneg_left hlogNR (by linarith only [hkb])
      have h2 : 0 ≤ kBallConst * (3 * Real.log (kBdryK c_hi) + 3) * (Real.log S + 1) :=
        mul_nonneg (mul_nonneg hkb.le (by linarith only [hlk])) hL_nn
      linarith only [h1, h2]
    have hbase_nn : 0 ≤ 2 * kBallConst * (Real.log (N_R : ℝ) + 1) := by
      have hNRge1 : (1 : ℝ) ≤ (N_R : ℝ) := by exact_mod_cast hNR1
      exact mul_nonneg (mul_nonneg zero_le_two kBallConst_pos.le)
        (by linarith only [Real.log_nonneg hNRge1])
    exact hmom.trans (mul_le_mul hNR_le (pow_le_pow_left₀ hbase_nn hbase_le (2 ^ 8))
      (pow_nonneg hbase_nn (2 ^ 8)) (pow_nonneg hR'_pos.le 3))
  have hL2_le : ∑ z' ∈ kBoundarySet L U g h R,
        ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2 ≤
      (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 *
        Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
        Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8)) := by
    have h1 : ∑ z' ∈ kBoundarySet L U g h R, ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2 ≤
        (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 *
          ∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z' hz' => ?_
      have hz'0 : z' ≠ 0 := embBox_ne_zero hL'_pos (Finset.mem_filter.1 hz').1
      have hnb := norm_kBoundaryCoeff_le (L := L) (U := U) (h := h) hS1 hδ2
        (by linarith only [hCα]) (by linarith only [hCβ]) hα hβ hgp R J hz'0
      calc ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2
          ≤ (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) * (kTau z' : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnb 2
        _ = (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 * (kTau z' : ℝ) ^ 4 := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (kBoundarySet L U g h R)
      (fun _ => (1 : ℝ)) (fun z' => (kTau z' : ℝ) ^ 4)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have htau4_le : ∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4 ≤
        Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
        Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8)) := by
      have hlhs_nn : 0 ≤ ∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4 :=
        Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) 4
      have hrhs_nn : 0 ≤ Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
          Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8)) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq : (∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4) ^ 2 ≤
          (Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
            Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (mul_nonneg (pow_nonneg hR'_pos.le 3) (pow_nonneg hBL_nn (2 ^ 8)))]
        exact hcs.trans (mul_le_mul_of_nonneg_left htau8 (Nat.cast_nonneg _))
      nlinarith only [hlhs_nn, hrhs_nn, hsq,
        sq_nonneg ((∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4) -
          Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
            Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8)))]
    calc ∑ z' ∈ kBoundarySet L U g h R, ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2
        ≤ (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 *
            ∑ z' ∈ kBoundarySet L U g h R, (kTau z' : ℝ) ^ 4 := h1
      _ ≤ (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 *
            (Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
              Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8))) :=
          mul_le_mul_of_nonneg_left htau4_le (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hcard_bd : ((kBoundarySet L U g h R).card : ℝ) ≤
      (6000 * (kBdryK c_hi) ^ 3) * (Δ * S' ^ 3 + S' ^ 2) :=
    card_kBoundarySet_le hSpos hlo hhi hΔ hΔ1
      (fun v => ⟨(hLU v).1, (hLU v).2.1, (hLU v).2.2.2⟩) hgp hhp
  have hcard4 : Real.sqrt (Real.sqrt ((kBoundarySet L U g h R).card : ℝ)) ≤
      10 * (kBdryK c_hi) ^ (3 / (4 : ℝ)) *
        (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) + S' ^ (1 / (2 : ℝ))) := by
    have h1 : Real.sqrt ((kBoundarySet L U g h R).card : ℝ) ≤
        Real.sqrt (6000 * (kBdryK c_hi) ^ 3) * (Real.sqrt (Δ * S' ^ 3) + Real.sqrt (S' ^ 2)) := by
      calc Real.sqrt ((kBoundarySet L U g h R).card : ℝ)
          ≤ Real.sqrt ((6000 * (kBdryK c_hi) ^ 3) * (Δ * S' ^ 3 + S' ^ 2)) :=
            Real.sqrt_le_sqrt hcard_bd
        _ = Real.sqrt (6000 * (kBdryK c_hi) ^ 3) * Real.sqrt (Δ * S' ^ 3 + S' ^ 2) :=
            Real.sqrt_mul (mul_nonneg (by norm_num) (pow_nonneg hKhi_pos.le 3)) _
        _ ≤ Real.sqrt (6000 * (kBdryK c_hi) ^ 3) * (Real.sqrt (Δ * S' ^ 3) + Real.sqrt (S' ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (sqrt_add_le_add_sqrt (mul_nonneg hΔ.le (pow_nonneg hS'_pos.le 3)) (sq_nonneg S'))
              (Real.sqrt_nonneg _)
    have h6000 : Real.sqrt (Real.sqrt (6000 : ℝ)) ≤ 10 := by
      have hsq1 : Real.sqrt 6000 ≤ 10 ^ 2 := by
        calc Real.sqrt 6000 ≤ Real.sqrt ((10 ^ 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 10 ^ 2 := Real.sqrt_sq (by norm_num)
      calc Real.sqrt (Real.sqrt 6000) ≤ Real.sqrt (10 ^ 2) := Real.sqrt_le_sqrt hsq1
        _ = 10 := Real.sqrt_sq (by norm_num)
    have hK4 : Real.sqrt (Real.sqrt ((kBdryK c_hi) ^ 3)) = (kBdryK c_hi) ^ (3 / (4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (kBdryK c_hi) 3,
        ← Real.rpow_mul hKhi_pos.le, ← Real.rpow_mul hKhi_pos.le]; norm_num
    have hT1 : Real.sqrt (Real.sqrt (Δ * S' ^ 3)) = Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) := by
      rw [Real.sqrt_mul hΔ.le, Real.sqrt_mul (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast S' 3, ← Real.rpow_mul hΔ.le, ← Real.rpow_mul hS'_pos.le,
        ← Real.rpow_mul hS'_pos.le]; norm_num
    have hT2 : Real.sqrt (Real.sqrt (S' ^ 2)) = S' ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_sq hS'_pos.le, Real.sqrt_eq_rpow]
    calc Real.sqrt (Real.sqrt ((kBoundarySet L U g h R).card : ℝ))
        ≤ Real.sqrt (Real.sqrt (6000 * (kBdryK c_hi) ^ 3) *
            (Real.sqrt (Δ * S' ^ 3) + Real.sqrt (S' ^ 2))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Real.sqrt (6000 * (kBdryK c_hi) ^ 3)) *
          Real.sqrt (Real.sqrt (Δ * S' ^ 3) + Real.sqrt (S' ^ 2)) :=
          Real.sqrt_mul (Real.sqrt_nonneg _) _
      _ ≤ (Real.sqrt (Real.sqrt 6000) * Real.sqrt (Real.sqrt ((kBdryK c_hi) ^ 3))) *
          (Real.sqrt (Real.sqrt (Δ * S' ^ 3)) + Real.sqrt (Real.sqrt (S' ^ 2))) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6000), Real.sqrt_mul (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_left
            (sqrt_add_le_add_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ (10 * (kBdryK c_hi) ^ (3 / (4 : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) + S' ^ (1 / (2 : ℝ))) := by
          rw [hK4, hT1, hT2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h6000 (Real.rpow_nonneg hKhi_pos.le _))
            (by positivity)
      _ = 10 * (kBdryK c_hi) ^ (3 / (4 : ℝ)) *
          (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) + S' ^ (1 / (2 : ℝ))) := by ring
  have hmom4 : Real.sqrt (Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8))) =
      (kBdryK c_hi) ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) *
        (kBdryBase c_hi) ^ 64 * (Real.log S + 1) ^ 64 := by
    rw [Real.sqrt_mul (pow_nonneg hR'_pos.le 3), Real.sqrt_mul (Real.sqrt_nonneg _),
      sqrt_sqrt_pow_256 hBL_nn]
    have hR4 : Real.sqrt (Real.sqrt (R' ^ 3)) =
        (kBdryK c_hi) ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) := by
      dsimp only [R']
      rw [mul_pow, Real.sqrt_mul (pow_nonneg hKhi_pos.le 3), Real.sqrt_mul (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (kBdryK c_hi) 3, ← Real.rpow_natCast S' 3,
        ← Real.rpow_mul hKhi_pos.le, ← Real.rpow_mul hKhi_pos.le,
        ← Real.rpow_mul hS'_pos.le, ← Real.rpow_mul hS'_pos.le]; norm_num
    rw [hR4, mul_pow]
    exact (mul_assoc _ _ _).symm
  have hpref_nn : 0 ≤ C_α * C_β * (Real.log S + 1) * (kTau g : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCα]) (by linarith only [hCβ])) hL_nn)
      (Nat.cast_nonneg _)
  have hmom4_nn : 0 ≤ (kBdryK c_hi) ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) *
      (kBdryBase c_hi) ^ 64 * (Real.log S + 1) ^ 64 :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hKhi_pos.le _)
      (Real.rpow_nonneg hS'_pos.le _)) (pow_nonneg hB_nn 64)) (pow_nonneg hL_nn 64)
  have hL65 : (Real.log S + 1) * (Real.log S + 1) ^ 64 = (Real.log S + 1) ^ 65 := by
    rw [← pow_succ']
  have hK32 : (kBdryK c_hi) ^ (3 / (4 : ℝ)) * (kBdryK c_hi) ^ (3 / (4 : ℝ)) =
      (kBdryK c_hi) ^ (3 / (2 : ℝ)) := by
    rw [← Real.rpow_add hKhi_pos]; norm_num
  have hS32 : S' ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) = S' ^ (3 / (2 : ℝ)) := by
    rw [← Real.rpow_add hS'_pos]; norm_num
  have hS54 : S' ^ (1 / (2 : ℝ)) * S' ^ (3 / (4 : ℝ)) = S' ^ (5 / (4 : ℝ)) := by
    rw [← Real.rpow_add hS'_pos]; norm_num
  have hrearr : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ),
      (a1 * a2 * a3 * a4) * (10 * a5 * (a6 * a7 + a8)) * (a5 * a7 * a9 * a10) =
      (10 * (a5 * a5) * a9 * a1 * a2 * (a3 * a10) * a4) * (a6 * (a7 * a7) + a8 * a7) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10; ring
  calc Real.sqrt (∑ z' ∈ kBoundarySet L U g h R, ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2)
      ≤ Real.sqrt ((C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) ^ 2 *
          Real.sqrt ((kBoundarySet L U g h R).card : ℝ) *
          Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8))) :=
        Real.sqrt_le_sqrt hL2_le
    _ = (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) *
        Real.sqrt (Real.sqrt ((kBoundarySet L U g h R).card : ℝ)) *
        Real.sqrt (Real.sqrt (R' ^ 3 * (kBdryBase c_hi * (Real.log S + 1)) ^ (2 ^ 8))) := by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpref_nn]
    _ ≤ (C_α * C_β * (Real.log S + 1) * (kTau g : ℝ)) *
        (10 * (kBdryK c_hi) ^ (3 / (4 : ℝ)) *
          (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) + S' ^ (1 / (2 : ℝ)))) *
        ((kBdryK c_hi) ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ)) *
          (kBdryBase c_hi) ^ 64 * (Real.log S + 1) ^ 64) := by
        rw [hmom4]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard4 hpref_nn) hmom4_nn
    _ = (10 * ((kBdryK c_hi) ^ (3 / (4 : ℝ)) * (kBdryK c_hi) ^ (3 / (4 : ℝ))) *
          (kBdryBase c_hi) ^ 64 * C_α * C_β * ((Real.log S + 1) * (Real.log S + 1) ^ 64) *
          (kTau g : ℝ)) *
        (Δ ^ (1 / (4 : ℝ)) * (S' ^ (3 / (4 : ℝ)) * S' ^ (3 / (4 : ℝ))) +
          S' ^ (1 / (2 : ℝ)) * S' ^ (3 / (4 : ℝ))) :=
        hrearr _ _ _ _ _ _ _ _ _ _
    _ = (10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 64 * C_α * C_β *
          (Real.log S + 1) ^ 65 * (kTau g : ℝ)) *
        (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ))) := by
        rw [hK32, hL65, hS32, hS54]

private lemma boundary_strip_per_gh {L U : InfinitePlace K7 → ℝ} {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ2 : δ ≤ 1 / 2) (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q : ℕ} (hQ : 1 ≤ Q) (hQS : (Q : ℝ) ≤ S ^ 3)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (J : ℕ) {g h : 𝓞 K7} (hgB : g ∈ kPrimaryBall Q) (hhB : h ∈ kPrimaryBall Q) :
    let R := 1 + Δ
    (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
      ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
          (fun c => 1 < CMGold.nrm c),
        (1 / (kPhi c : ℝ)) *
          (if hc : c = 0 then 0 else
            letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
            ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
              ‖∑ z' ∈ kBoundarySet L U g h R,
                kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖) ≤
    (10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC * C_α * C_β *
      (Real.log S + 1) ^ 66) *
    (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
    (Δ ^ (1 / (4 : ℝ)) * S ^ 3 +
     Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
     S ^ (11 / (4 : ℝ)) +
     (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
  intro R
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hS]
  have hSpos : 0 < S := by linarith only [hS]
  have hKhi1 : (1 : ℝ) ≤ kBdryK c_hi := one_le_kBdryK hhi
  have hKhi_pos : 0 < kBdryK c_hi := zero_lt_one.trans_le hKhi1
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith only [Real.log_nonneg hS1]
  have hL_nn : 0 ≤ Real.log S + 1 := by linarith only [hL1]
  have hB1 : (1 : ℝ) ≤ kBdryBase c_hi := one_le_kBdryBase hhi
  have hB_nn : 0 ≤ kBdryBase c_hi := by linarith only [hB1]
  have hgp : IsPrimary g := (mem_kPrimaryBall.1 hgB).1
  have hhp : IsPrimary h := (mem_kPrimaryBall.1 hhB).1
  have hg0 : g ≠ 0 := isPrimary_ne_zero hgp
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hl0 : kPrimaryLcm g h ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
  set Qgh := Q / CMGold.nrm (kPrimaryLcm g h)
  have hGpos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hHpos : (0 : ℝ) < (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have hG1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
  have hH1 : (1 : ℝ) ≤ (CMGold.nrm h : ℝ) := by exact_mod_cast (nrm_pos_iff h).2 hh0
  have htaug1 : (1 : ℝ) ≤ (kTau g : ℝ) := by
    have : 1 ∈ kDivisors g := mem_kDivisors.2 ⟨hg0, isPrimary_one, one_dvd g⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have htauh1 : (1 : ℝ) ≤ (kTau h : ℝ) := by
    have : 1 ∈ kDivisors h := mem_kDivisors.2 ⟨hh0, isPrimary_one, one_dvd h⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, this⟩
  have htail_nn : 0 ≤ Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
      S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)) := by positivity
  have hrhs_nn : 0 ≤ (10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC *
      C_α * C_β * (Real.log S + 1) ^ 66) *
      (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
      (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
        S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (pow_nonneg hKhi_pos.le 4)) (pow_nonneg hB_nn 66))
      (Real.sqrt_nonneg _)) (by linarith only [hCα])) (by linarith only [hCβ]))
      (pow_nonneg hL_nn 66))
      (mul_nonneg (div_nonneg (sq_nonneg _) hGpos.le) (div_nonneg (Nat.cast_nonneg _) hHpos.le)))
      htail_nn
  by_cases hQgh0 : Qgh = 0
  · have hemp : (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c) = ∅ := by
      ext c; simp only [hQgh0, Finset.mem_filter, mem_kPrimaryBall, Finset.notMem_empty, iff_false]
      intro ⟨⟨_, hc0⟩, hgt⟩; omega
    rw [hemp, Finset.sum_empty, mul_zero]; exact hrhs_nn
  by_cases hEemp : kBoundarySet L U g h R = ∅
  · have hzero : ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c),
        (1 / (kPhi c : ℝ)) * (if hc : c = 0 then 0 else
          letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
          ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
            ‖∑ z' ∈ kBoundarySet L U g h R,
              kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      split_ifs <;> simp [hEemp]
    rw [hzero, mul_zero]; exact hrhs_nn
  have hQgh1 : 1 ≤ Qgh := Nat.pos_of_ne_zero hQgh0
  obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.2 hEemp
  set S' : ℝ := S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))
  have hS'_pos : 0 < S' := div_pos hSpos (Real.rpow_pos_of_pos (mul_pos hGpos hHpos) _)
  set R' : ℝ := kBdryK c_hi * S'
  have hL'_pos : ∀ v, 0 < kDivBoxL L g h v := fun v =>
    div_pos (lt_of_lt_of_le (mul_pos hlo hSpos) (hLU v).1)
      (mul_pos (realVal_pos_of_isPrimary hgp v) (realVal_pos_of_isPrimary hhp v))
  have hU'_le : ∀ v, kDivBoxU U g h v ≤ R' := fun v => by
    dsimp only [R', S', kDivBoxU]; unfold kBdryK
    have hcmin := cmin7_pos
    have hmul_ge : cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ)) ≤
        realVal g v * realVal h v := by
      rw [Real.mul_rpow hGpos.le hHpos.le]
      calc cmin7 ^ 2 * ((CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ)) * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ)))
          = (cmin7 * (CMGold.nrm g : ℝ) ^ (1 / (3 : ℝ))) *
            (cmin7 * (CMGold.nrm h : ℝ) ^ (1 / (3 : ℝ))) := by ring
        _ ≤ realVal g v * realVal h v :=
            mul_le_mul (realVal_bounds_of_isPrimary hgp v).1 (realVal_bounds_of_isPrimary hhp v).1
              (mul_nonneg hcmin.le (Real.rpow_nonneg hHpos.le _))
              (realVal_pos_of_isPrimary hgp v).le
    calc U v / (realVal g v * realVal h v)
        ≤ (c_hi * S) / (cmin7 ^ 2 * ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) :=
          div_le_div₀ (mul_nonneg (by linarith only [hhi]) hSpos.le) (hLU v).2.2.2
            (mul_pos (sq_pos_of_pos hcmin) (Real.rpow_pos_of_pos (mul_pos hGpos hHpos) _)) hmul_ge
      _ = (c_hi / cmin7 ^ 2) * (S / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) := by
          ring
  have hR'_ge1 : 1 ≤ R' := by
    have hz0_box : z0 ∈ embBox (kDivBoxL L g h) (kDivBoxU U g h) := (Finset.mem_filter.1 hz0).1
    have hz0_ne : z0 ≠ 0 := embBox_ne_zero hL'_pos hz0_box
    have hn1 : (1 : ℝ) ≤ (CMGold.nrm z0 : ℝ) := by exact_mod_cast (nrm_pos_iff z0).2 hz0_ne
    have hnb := (embBox_nrm_bounds hL'_pos hz0_box).2
    have hprod : ∏ v : InfinitePlace K7, kDivBoxU U g h v ≤ R' ^ 3 := by
      rw [← prod_const_infinitePlace]
      exact Finset.prod_le_prod₀ (fun v _ => (hL'_pos v).le.trans
        (div_le_div_of_nonneg_right (hLU v).2.1
          (mul_pos (realVal_pos_of_isPrimary hgp v) (realVal_pos_of_isPrimary hhp v)).le))
        (fun v _ => hU'_le v)
    have h3 : (1 : ℝ) ^ 3 ≤ R' ^ 3 := by linarith only [hn1, hnb, hprod]
    by_contra hlt
    push Not at hlt
    have hR'_nn : 0 ≤ R' := mul_nonneg hKhi_pos.le hS'_pos.le
    have : R' ^ 3 < 1 := by nlinarith only [hlt, hR'_nn, sq_nonneg R']
    linarith only [h3, this]
  have hs_box : ∀ z' ∈ kBoundarySet L U g h R, ∀ v, |realVal z' v| ≤ R' := fun z' hz' v => by
    have hbv := (mem_embBox.1 (Finset.mem_filter.1 hz').1) v
    rw [abs_of_pos ((hL'_pos v).trans_le hbv.1)]
    exact hbv.2.trans (hU'_le v)
  have hls := linear_large_sieve_box Qgh hQgh1 R' hR'_ge1 (kBoundarySet L U g h R) hs_box
    (kBoundaryCoeff L U S δ α β g h R J)
  have hsqrt_L2 := boundary_strip_L2_sqrt hS hδ2 hlo hhi hCα hCβ hΔ hΔ1 hLU hα hβ hgp hhp hR'_ge1 J
  have hlogQgh : Real.sqrt (2 * kBallConst * (Real.log (Qgh : ℝ) + 1)) ≤
      kBdryBase c_hi * (Real.log S + 1) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hQgh_le : (Qgh : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.div_le_self Q _
    have hQgh_pos : (0 : ℝ) < (Qgh : ℝ) := by exact_mod_cast hQgh1
    have hlogQ : Real.log (Q : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
      have hlog := Real.log_le_log hQpos hQS
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
    have h1 : Real.log (Qgh : ℝ) + 1 ≤ 3 * (Real.log S + 1) :=
      (add_le_add (Real.log_le_log hQgh_pos hQgh_le) le_rfl).trans hlogQ
    have h2 : 2 * kBallConst * (Real.log (Qgh : ℝ) + 1) ≤ kBdryBase c_hi * (Real.log S + 1) := by
      unfold kBdryBase
      have hkb := kBallConst_pos; have hlk := Real.log_nonneg hKhi1
      have ha : 2 * kBallConst * (Real.log (Qgh : ℝ) + 1) ≤ 2 * kBallConst * (3 * (Real.log S + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith only [hkb])
      have hb : 0 ≤ kBallConst * Real.log (kBdryK c_hi) * (Real.log S + 1) :=
        mul_nonneg (mul_nonneg hkb.le hlk) hL_nn
      have hc : 0 ≤ kBallConst * (Real.log S + 1) := mul_nonneg hkb.le hL_nn
      linarith only [ha, hb, hc]
    have hBL1 : (1 : ℝ) ≤ kBdryBase c_hi * (Real.log S + 1) := by nlinarith only [hB1, hL1]
    calc Real.sqrt (2 * kBallConst * (Real.log (Qgh : ℝ) + 1))
        ≤ Real.sqrt (kBdryBase c_hi * (Real.log S + 1)) := Real.sqrt_le_sqrt h2
      _ ≤ kBdryBase c_hi * (Real.log S + 1) := by
          have := Real.sqrt_le_sqrt
            (show kBdryBase c_hi * (Real.log S + 1) ≤ (kBdryBase c_hi * (Real.log S + 1)) ^ 2 by
              nlinarith only [hBL1])
          rwa [Real.sqrt_sq (by linarith only [hBL1])] at this
  have hsqrt_QR : Real.sqrt ((Qgh : ℝ) ^ 2 + R' ^ 3) ≤
      (Qgh : ℝ) + (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ)) := by
    have h1 := sqrt_add_le_add_sqrt (sq_nonneg (Qgh : ℝ)) (pow_nonneg (mul_nonneg hKhi_pos.le hS'_pos.le) 3)
    rw [Real.sqrt_sq (Nat.cast_nonneg Qgh)] at h1
    have hR32 : Real.sqrt (R' ^ 3) = (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ)) := by
      dsimp only [R']
      rw [mul_pow, Real.sqrt_mul (pow_nonneg hKhi_pos.le 3), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (kBdryK c_hi) 3, ← Real.rpow_natCast S' 3,
        ← Real.rpow_mul hKhi_pos.le, ← Real.rpow_mul hS'_pos.le]; norm_num
    rwa [hR32] at h1
  have hsqrt_ls : Real.sqrt (kLSBoxC * ((Qgh : ℝ) ^ 2 + R' ^ 3) *
        ∑ z' ∈ kBoundarySet L U g h R, ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2) ≤
      Real.sqrt kLSBoxC * ((Qgh : ℝ) + (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
        ((10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 64 * C_α * C_β *
          (Real.log S + 1) ^ 65 * (kTau g : ℝ)) *
        (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ)))) := by
    have hqr_nn : 0 ≤ (Qgh : ℝ) ^ 2 + R' ^ 3 := by positivity
    rw [Real.sqrt_mul (mul_nonneg kLSBoxC_pos.le hqr_nn), Real.sqrt_mul kLSBoxC_pos.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_QR (Real.sqrt_nonneg _)) hsqrt_L2
      (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hl_nrm_pos : (0 : ℝ) < (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
    exact_mod_cast (nrm_pos_iff _).2 hl0
  have hphi_l_pos : (0 : ℝ) < (kPhi (kPrimaryLcm g h) : ℝ) := by exact_mod_cast kPhi_pos hl0
  have hphi_l_ge1 : (1 : ℝ) ≤ (kPhi (kPrimaryLcm g h) : ℝ) := by exact_mod_cast kPhi_pos hl0
  have hGH_pos : 0 < (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) := mul_pos hGpos hHpos
  have hGH_ge1 : (1 : ℝ) ≤ (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) := by nlinarith only [hG1, hH1]
  have hQgh_bound : (Qgh : ℝ) ≤ (Q : ℝ) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
    have h1 : (Qgh : ℝ) ≤ (Q : ℝ) / (CMGold.nrm (kPrimaryLcm g h) : ℝ) := by
      rw [le_div_iff₀ hl_nrm_pos]; exact_mod_cast Nat.div_mul_le_self Q (CMGold.nrm (kPrimaryLcm g h))
    exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg Q)
      (Real.sqrt_pos.2 hGH_pos) (sqrt_nrm_mul_le_nrm_kPrimaryLcm hg0 hh0))
  have hinv_phi_l : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤
      ((kTau g : ℝ) * (kTau h : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
    have h1 : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤ 1 / Real.sqrt ((kPhi g : ℝ) * (kPhi h : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast kPhi_pos hg0)
        (by exact_mod_cast kPhi_pos hh0))) (sqrt_kPhi_mul_le_kPhi_kPrimaryLcm hg0 hh0)
    refine h1.trans ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul hGpos.le]
    calc 1 / (Real.sqrt (kPhi g : ℝ) * Real.sqrt (kPhi h : ℝ))
        = (1 / Real.sqrt (kPhi g : ℝ)) * (1 / Real.sqrt (kPhi h : ℝ)) := by ring
      _ ≤ ((kTau g : ℝ) / Real.sqrt (CMGold.nrm g : ℝ)) *
          ((kTau h : ℝ) / Real.sqrt (CMGold.nrm h : ℝ)) :=
          mul_le_mul (inv_sqrt_kPhi_le hg0) (inv_sqrt_kPhi_le hh0)
            (div_nonneg zero_le_one (Real.sqrt_nonneg _))
            (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      _ = ((kTau g : ℝ) * (kTau h : ℝ)) /
          (Real.sqrt (CMGold.nrm g : ℝ) * Real.sqrt (CMGold.nrm h : ℝ)) := by ring
  have hS'3 : S' ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ)) =
      S ^ 3 / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
    rw [← Real.rpow_add hS'_pos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    dsimp only [S']; rw [div_pow,
      ← Real.rpow_natCast (((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (1 / (3 : ℝ))) 3,
      ← Real.rpow_mul hGH_pos.le]; norm_num
  have hS'32 : S' ^ (3 / (2 : ℝ)) = S ^ (3 / (2 : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) := by
    dsimp only [S']
    rw [Real.div_rpow hSpos.le (Real.rpow_nonneg hGH_pos.le _), ← Real.rpow_mul hGH_pos.le,
      Real.sqrt_eq_rpow]; norm_num
  have hS'54 : S' ^ (5 / (4 : ℝ)) = S ^ (5 / (4 : ℝ)) / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (5 / (12 : ℝ)) := by
    dsimp only [S']
    rw [Real.div_rpow hSpos.le (Real.rpow_nonneg hGH_pos.le _), ← Real.rpow_mul hGH_pos.le]; norm_num
  have hS'114 : S' ^ (3 / (2 : ℝ)) * S' ^ (5 / (4 : ℝ)) =
      S ^ (11 / (4 : ℝ)) / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (11 / (12 : ℝ)) := by
    rw [← Real.rpow_add hS'_pos, show (3 / (2 : ℝ)) + (5 / (4 : ℝ)) = 11 / (4 : ℝ) by norm_num]
    dsimp only [S']
    rw [Real.div_rpow hSpos.le (Real.rpow_nonneg hGH_pos.le _), ← Real.rpow_mul hGH_pos.le]; norm_num
  have h4terms :
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
        ((Qgh : ℝ) + (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
        (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ))) ≤
      (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
    have hK32_ge1 : (1 : ℝ) ≤ (kBdryK c_hi) ^ (3 / (2 : ℝ)) := Real.one_le_rpow hKhi1 (by norm_num)
    have h1phi : 1 / (kPhi (kPrimaryLcm g h) : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_l_ge1 hphi_l_pos.le
    have ht : (kTau g : ℝ) ≤ (kTau g : ℝ) ^ 2 * (kTau h : ℝ) := by nlinarith only [htaug1, htauh1]
    have hterm1 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ))) ≤
        (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S ^ 3) := by
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
            ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
            (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)))
          = (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
            Δ ^ (1 / (4 : ℝ)) * (S' ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) := by ring
        _ ≤ 1 * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ)) * (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
            Δ ^ (1 / (4 : ℝ)) * (S ^ 3 / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) := by
            rw [hS'3]; gcongr
        _ = _ := by ring
    have hterm2 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          (Qgh : ℝ) * (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ))) ≤
        (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ))) := by
      have hsne : Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.2 hGH_pos).ne'
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
            (Qgh : ℝ) * (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)))
          ≤ 1 * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ)) *
            ((Q : ℝ) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
            (Δ ^ (1 / (4 : ℝ)) * (S ^ (3 / (2 : ℝ)) /
              Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)))) := by
            rw [← hS'32]; gcongr
        _ = 1 * (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
            (Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ))) := by
            field_simp [hGpos.ne', hHpos.ne', hsne]
            exact (Real.sq_sqrt hGH_pos.le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK32_ge1 (mul_nonneg (div_nonneg (sq_nonneg _) hGpos.le)
              (div_nonneg (Nat.cast_nonneg _) hHpos.le)))
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hΔ.le _) (Nat.cast_nonneg Q))
              (Real.rpow_nonneg hSpos.le _))
    have hterm3 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) * S' ^ (5 / (4 : ℝ)) ≤
        (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          S ^ (11 / (4 : ℝ)) := by
      have hdenom : (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) ≤
          Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) *
          ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (11 / (12 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hGH_pos]
        conv_lhs => rw [← Real.rpow_one ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))]
        exact Real.rpow_le_rpow_of_exponent_le hGH_ge1 (by norm_num)
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
            ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) * S' ^ (5 / (4 : ℝ))
          = (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) * (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
            (S' ^ (3 / (2 : ℝ)) * S' ^ (5 / (4 : ℝ))) := by ring
        _ ≤ (((kTau g : ℝ) * (kTau h : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
            (kTau g : ℝ) * (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
            (S ^ (11 / (4 : ℝ)) / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (11 / (12 : ℝ))) := by
            rw [hS'114]; gcongr
        _ = (kBdryK c_hi) ^ (3 / (2 : ℝ)) * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ) * S ^ (11 / (4 : ℝ))) /
            (Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) *
              ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (11 / (12 : ℝ))) := by ring
        _ ≤ (kBdryK c_hi) ^ (3 / (2 : ℝ)) * ((kTau g : ℝ) ^ 2 * (kTau h : ℝ) * S ^ (11 / (4 : ℝ))) /
            ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hKhi_pos.le _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                (Real.rpow_nonneg hSpos.le _))) hGH_pos hdenom
        _ = _ := by ring
    have hterm4 : (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          (Qgh : ℝ) * S' ^ (5 / (4 : ℝ)) ≤
        (kBdryK c_hi) ^ (3 / (2 : ℝ)) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          ((Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
      have hdenom : (CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ) ≤
          (Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) *
            Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
          ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (5 / (12 : ℝ)) := by
        rw [Real.mul_self_sqrt hGH_pos.le]
        exact le_mul_of_one_le_right hGH_pos.le (Real.one_le_rpow hGH_ge1 (by norm_num))
      calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
            (Qgh : ℝ) * S' ^ (5 / (4 : ℝ))
          ≤ (((kTau g : ℝ) * (kTau h : ℝ)) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
            (kTau g : ℝ) *
            ((Q : ℝ) / Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
            (S ^ (5 / (4 : ℝ)) / ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (5 / (12 : ℝ))) := by
            rw [hS'54]; gcongr
        _ = ((kTau g : ℝ) ^ 2 * (kTau h : ℝ) * ((Q : ℝ) * S ^ (5 / (4 : ℝ)))) /
            ((Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) *
              Real.sqrt ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ))) *
              ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) ^ (5 / (12 : ℝ))) := by ring
        _ ≤ ((kTau g : ℝ) ^ 2 * (kTau h : ℝ) * ((Q : ℝ) * S ^ (5 / (4 : ℝ)))) /
            ((CMGold.nrm g : ℝ) * (CMGold.nrm h : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg Q) (Real.rpow_nonneg hSpos.le _))) hGH_pos hdenom
        _ = 1 * (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
            ((Q : ℝ) * S ^ (5 / (4 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK32_ge1 (mul_nonneg (div_nonneg (sq_nonneg _) hGpos.le)
              (div_nonneg (Nat.cast_nonneg _) hHpos.le)))
            (mul_nonneg (Nat.cast_nonneg Q) (Real.rpow_nonneg hSpos.le _))
    linarith only [hterm1, hterm2, hterm3, hterm4]
  have hK3_le : (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryK c_hi) ^ (3 / (2 : ℝ)) ≤ (kBdryK c_hi) ^ 4 := by
    rw [← Real.rpow_add hKhi_pos, show (3 / (2 : ℝ)) + (3 / (2 : ℝ)) = (3 : ℕ) by norm_num,
      Real.rpow_natCast]
    have hK3nn : 0 ≤ (kBdryK c_hi) ^ 3 := pow_nonneg hKhi_pos.le 3
    nlinarith only [hKhi1, hK3nn]
  have hB65_le : (kBdryBase c_hi) ^ 65 ≤ (kBdryBase c_hi) ^ 66 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB65_eq : kBdryBase c_hi * (kBdryBase c_hi) ^ 64 = (kBdryBase c_hi) ^ 65 := by rw [← pow_succ']
  have hL66_eq : (Real.log S + 1) * (Real.log S + 1) ^ 65 = (Real.log S + 1) ^ 66 := by rw [← pow_succ']
  have hpref1_nn : 0 ≤ 10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 65 *
      Real.sqrt kLSBoxC * C_α * C_β * (Real.log S + 1) ^ 66 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg hKhi_pos.le _)) (pow_nonneg hB_nn 65)) (Real.sqrt_nonneg _))
      (by linarith only [hCα])) (by linarith only [hCβ])) (pow_nonneg hL_nn 66)
  have hrearr1 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ),
      a1 * ((a2 * a3) * (a4 * a5 * (10 * a6 * a7 * a8 * a9 * a10 * a11 * a12))) =
      (10 * a6 * (a2 * a7) * a4 * a8 * a9 * (a3 * a10)) * (a1 * a11 * a5 * a12) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12; ring
  have hrearr2 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 : ℝ),
      (10 * a1 * a2 * a3 * a4 * a5 * a6) * (a1 * a7 * a8) =
      (10 * (a1 * a1) * a2 * a3 * a4 * a5 * a6) * a7 * a8 := by
    intro a1 a2 a3 a4 a5 a6 a7 a8; ring
  calc (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall Qgh).filter (fun c => 1 < CMGold.nrm c),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖∑ z' ∈ kBoundarySet L U g h R,
                  kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖)
      ≤ (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        (Real.sqrt (2 * kBallConst * (Real.log (Qgh : ℝ) + 1)) *
          Real.sqrt (kLSBoxC * ((Qgh : ℝ) ^ 2 + R' ^ 3) *
            ∑ z' ∈ kBoundarySet L U g h R, ‖kBoundaryCoeff L U S δ α β g h R J z'‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hls (div_nonneg zero_le_one hphi_l_pos.le)
    _ ≤ (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ((kBdryBase c_hi * (Real.log S + 1)) *
          (Real.sqrt kLSBoxC * ((Qgh : ℝ) + (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
            ((10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 64 *
              C_α * C_β * (Real.log S + 1) ^ 65 * (kTau g : ℝ)) *
            (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ)))))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hlogQgh hsqrt_ls (Real.sqrt_nonneg _) (mul_nonneg hB_nn hL_nn))
          (div_nonneg zero_le_one hphi_l_pos.le)
    _ = (10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi * (kBdryBase c_hi) ^ 64) *
          Real.sqrt kLSBoxC * C_α * C_β * ((Real.log S + 1) * (Real.log S + 1) ^ 65)) *
        ((1 / (kPhi (kPrimaryLcm g h) : ℝ)) * (kTau g : ℝ) *
          ((Qgh : ℝ) + (kBdryK c_hi) ^ (3 / (2 : ℝ)) * S' ^ (3 / (2 : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S' ^ (3 / (2 : ℝ)) + S' ^ (5 / (4 : ℝ)))) :=
        hrearr1 _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ (10 * (kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryBase c_hi) ^ 65 *
          Real.sqrt kLSBoxC * C_α * C_β * (Real.log S + 1) ^ 66) *
        ((kBdryK c_hi) ^ (3 / (2 : ℝ)) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
            S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)))) := by
        rw [hB65_eq, hL66_eq]
        exact mul_le_mul_of_nonneg_left h4terms hpref1_nn
    _ = (10 * ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryK c_hi) ^ (3 / (2 : ℝ))) *
          (kBdryBase c_hi) ^ 65 * Real.sqrt kLSBoxC * C_α * C_β * (Real.log S + 1) ^ 66) *
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) :=
        hrearr2 _ _ _ _ _ _ _ _
    _ ≤ (10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 *
          Real.sqrt kLSBoxC * C_α * C_β * (Real.log S + 1) ^ 66) *
        (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
        have h10 : (10 : ℝ) ≤ 10 ^ 4 := by norm_num
        have hstep1 : 10 * ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryK c_hi) ^ (3 / (2 : ℝ))) *
            (kBdryBase c_hi) ^ 65 ≤ 10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 :=
          mul_le_mul (mul_le_mul h10 hK3_le (mul_nonneg (Real.rpow_nonneg hKhi_pos.le _)
            (Real.rpow_nonneg hKhi_pos.le _)) (by norm_num)) hB65_le (pow_nonneg hB_nn 65)
            (mul_nonneg (by norm_num) (pow_nonneg hKhi_pos.le 4))
        have hstep2 : 10 * ((kBdryK c_hi) ^ (3 / (2 : ℝ)) * (kBdryK c_hi) ^ (3 / (2 : ℝ))) *
            (kBdryBase c_hi) ^ 65 * Real.sqrt kLSBoxC * C_α * C_β * (Real.log S + 1) ^ 66 ≤
            10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC * C_α * C_β *
              (Real.log S + 1) ^ 66 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hstep1 (Real.sqrt_nonneg _)) (by linarith only [hCα]))
            (by linarith only [hCβ])) (pow_nonneg hL_nn 66)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep2
            (mul_nonneg (div_nonneg (sq_nonneg _) hGpos.le) (div_nonneg (Nat.cast_nonneg _) hHpos.le)))
          htail_nn

/-- Total boundary-strip bound summed over all `g, h ∈ kPrimaryBall Q` and all primitive
characters of conductor norm `1 < nrm c ≤ Q / nrm (kPrimaryLcm g h)`. -/
lemma boundary_strip_total_bound {L U : InfinitePlace K7 → ℝ} {S δ c_lo c_hi C_α C_β Δ : ℝ}
    (hS : 2 ≤ S) (hδ2 : δ ≤ 1 / 2) (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hLU : ∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ (3 / 2 : ℝ) * L v ∧ U v ≤ c_hi * S)
    {Q : ℕ} (hQ : 1 ≤ Q) (hQS : (Q : ℝ) ≤ S ^ 3)
    {α β : 𝓞 K7 → ℂ}
    (hα : ∀ m, ‖α m‖ ≤ C_α * (kTau m : ℝ))
    (hβ : ∀ k, ‖β k‖ ≤ C_β * (Real.log S + 1))
    (J : ℕ) :
    let R := 1 + Δ
    ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
      (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
            (fun c => 1 < CMGold.nrm c),
          (1 / (kPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
              ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                ‖∑ z' ∈ kBoundarySet L U g h R,
                  kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖) ≤
    kBdryConst c_hi * C_α * C_β * ((Real.log S + 1) ^ 8) ^ 9 *
      (Δ ^ (1 / (4 : ℝ)) * S ^ 3 +
       Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
       S ^ (11 / (4 : ℝ)) +
       (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
  intro R
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hS]
  have hSpos : 0 < S := by linarith only [hS]
  have hL1 : (1 : ℝ) ≤ Real.log S + 1 := by linarith only [Real.log_nonneg hS1]
  have hL_nn : 0 ≤ Real.log S + 1 := by linarith only [hL1]
  have hKhi1 : (1 : ℝ) ≤ kBdryK c_hi := one_le_kBdryK hhi
  have hB1 : (1 : ℝ) ≤ kBdryBase c_hi := one_le_kBdryBase hhi
  have hB_nn : 0 ≤ kBdryBase c_hi := by linarith only [hB1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 3 * (Real.log S + 1) := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hlog := Real.log_le_log hQpos hQS
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
  have hbase : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ kBdryBase c_hi * (Real.log S + 1) := by
    unfold kBdryBase
    have hkb := kBallConst_pos; have hlk := Real.log_nonneg hKhi1
    have h1 : 2 * kBallConst * (Real.log (Q : ℝ) + 1) ≤ 2 * kBallConst * (3 * (Real.log S + 1)) :=
      mul_le_mul_of_nonneg_left hlogQ_le (by linarith only [hkb])
    have h2 : 0 ≤ kBallConst * Real.log (kBdryK c_hi) * (Real.log S + 1) :=
      mul_nonneg (mul_nonneg hkb.le hlk) hL_nn
    have h3 : 0 ≤ kBallConst * (Real.log S + 1) := mul_nonneg hkb.le hL_nn
    linarith only [h1, h2, h3]
  have hbase_nn : 0 ≤ 2 * kBallConst * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    exact mul_nonneg (mul_nonneg zero_le_two kBallConst_pos.le)
      (by linarith only [Real.log_nonneg hQ1])
  have hsum_g : ∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ) ≤
      (kBdryBase c_hi * (Real.log S + 1)) ^ 4 := by
    have h1 := sum_kTau_pow_div_nrm_le 2 hQ
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num] at h1
    exact h1.trans (pow_le_pow_left₀ hbase_nn hbase 4)
  have hsum_h : ∑ h ∈ kPrimaryBall Q, (kTau h : ℝ) / (CMGold.nrm h : ℝ) ≤
      (kBdryBase c_hi * (Real.log S + 1)) ^ 2 := by
    have h1 := sum_kTau_pow_div_nrm_le 1 hQ
    simp only [pow_one] at h1
    exact h1.trans (pow_le_pow_left₀ hbase_nn hbase 2)
  have hpref_nn : 0 ≤ 10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC *
      C_α * C_β * (Real.log S + 1) ^ 66 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (by linarith only [hKhi1]) 4)) (pow_nonneg hB_nn 66)) (Real.sqrt_nonneg _))
      (by linarith only [hCα])) (by linarith only [hCβ])) (pow_nonneg hL_nn 66)
  have htail_nn : 0 ≤ Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
      S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)) := by positivity
  have hrearr_tot : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℝ),
      (a1 * a2 * a3 * a4 * a5 * a6) * ((a7 * a8) * (a9 * a10)) * a11 =
      (a1 * (a2 * a7 * a9) * a3 * a4 * a5 * (a6 * a8 * a10)) * a11 := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; ring
  calc ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
        (1 / (kPhi (kPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (kPrimaryBall (Q / CMGold.nrm (kPrimaryLcm g h))).filter
              (fun c => 1 < CMGold.nrm c),
            (1 / (kPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (CMGold.QChar c) := CMGold.fintypeQChar hc
                ∑ χ ∈ (Finset.univ : Finset (CMGold.QChar c)).filter CMGold.qIsPrimitive,
                  ‖∑ z' ∈ kBoundarySet L U g h R,
                    kBoundaryCoeff L U S δ α β g h R J z' * CMGold.qCharEval χ z'‖)
      ≤ ∑ g ∈ kPrimaryBall Q, ∑ h ∈ kPrimaryBall Q,
          ((10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC *
            C_α * C_β * (Real.log S + 1) ^ 66) *
          (((kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) * ((kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
          (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
            S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ)))) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh =>
          boundary_strip_per_gh hS hδ2 hlo hhi hCα hCβ hΔ hΔ1 hLU hQ hQS hα hβ J hg hh
    _ = (10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC *
          C_α * C_β * (Real.log S + 1) ^ 66) *
        ((∑ g ∈ kPrimaryBall Q, (kTau g : ℝ) ^ 2 / (CMGold.nrm g : ℝ)) *
          (∑ h ∈ kPrimaryBall Q, (kTau h : ℝ) / (CMGold.nrm h : ℝ))) *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
        rw [Finset.sum_mul_sum]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (10 ^ 4 * (kBdryK c_hi) ^ 4 * (kBdryBase c_hi) ^ 66 * Real.sqrt kLSBoxC *
          C_α * C_β * (Real.log S + 1) ^ 66) *
        ((kBdryBase c_hi * (Real.log S + 1)) ^ 4 * (kBdryBase c_hi * (Real.log S + 1)) ^ 2) *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
        have hmul := mul_le_mul hsum_g hsum_h
          (Finset.sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (pow_nonneg (mul_nonneg hB_nn hL_nn) 4)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul hpref_nn) htail_nn
    _ = kBdryConst c_hi * C_α * C_β * ((Real.log S + 1) ^ 8) ^ 9 *
        (Δ ^ (1 / (4 : ℝ)) * S ^ 3 + Δ ^ (1 / (4 : ℝ)) * (Q : ℝ) * S ^ (3 / (2 : ℝ)) +
          S ^ (11 / (4 : ℝ)) + (Q : ℝ) * S ^ (5 / (4 : ℝ))) := by
        have hpow72 : ∀ x : ℝ, x ^ 66 * x ^ 4 * x ^ 2 = (x ^ 8) ^ 9 := fun x => by
          rw [← pow_add, ← pow_add, ← pow_mul]
        rw [mul_pow, mul_pow, hrearr_tot, hpow72, hpow72]
        unfold kBdryConst
        rfl

end

end Shanks7
