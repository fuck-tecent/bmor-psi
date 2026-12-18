import Conjectures.BrownianBuriedPoints.ThinSeam.Base

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Placed patches `Patch` and seam open sets `U_open`, `V_open` -/

structure Patch where
  seg : List Bool
  heven : seg.length % 2 = 0
  lo : ℝ
  hi : ℝ
  hlo : 0 < lo
  hhi : hi < 1
  hlt : lo < hi
  flip : Bool

def cylOfList (σ : List Bool) : Set Cant :=
  { x : Cant | ∀ (i : Fin σ.length), x i.1 = σ[i.1] }

lemma isOpen_cylOfList (σ : List Bool) : IsOpen (cylOfList σ) := by
  have heq : cylOfList σ = ⋂ i : Fin σ.length, (fun x : Cant => x i.1) ⁻¹' {σ[i.1]} := by
    ext x; simp [cylOfList]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.1)

lemma isClosed_cylOfList (σ : List Bool) : IsClosed (cylOfList σ) := by
  have heq : cylOfList σ = ⋂ i : Fin σ.length, (fun x : Cant => x i.1) ⁻¹' {σ[i.1]} := by
    ext x; simp [cylOfList]
  rw [heq]
  exact isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply i.1)

lemma isCompact_cylOfList (σ : List Bool) : IsCompact (cylOfList σ) :=
  isCompact_univ.of_isClosed_subset (isClosed_cylOfList σ) (Set.subset_univ _)

def patchCyl (P : Patch) : Set Cant := cylOfList P.seg

lemma isOpen_patchCyl (P : Patch) : IsOpen (patchCyl P) := isOpen_cylOfList P.seg
lemma isClosed_patchCyl (P : Patch) : IsClosed (patchCyl P) := isClosed_cylOfList P.seg

def patchDrop (P : Patch) (x : Cant) : Cant := fun n => x (n + P.seg.length)

def patchPrepend (P : Patch) (y : Cant) : Cant :=
  fun n => if h : n < P.seg.length then P.seg[n] else y (n - P.seg.length)

lemma continuous_patchDrop (P : Patch) : Continuous (patchDrop P) :=
  continuous_pi fun n => continuous_apply (n + P.seg.length)

lemma continuous_patchPrepend (P : Patch) : Continuous (patchPrepend P) := by
  refine continuous_pi fun n => ?_
  unfold patchPrepend
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

lemma patchDrop_prepend (P : Patch) (y : Cant) : patchDrop P (patchPrepend P y) = y := by
  ext n; simp [patchDrop, patchPrepend]

lemma patchPrepend_drop {P : Patch} {x : Cant} (hx : x ∈ patchCyl P) :
    patchPrepend P (patchDrop P x) = x := by
  ext n
  unfold patchPrepend patchDrop
  split_ifs with h
  · exact (hx ⟨n, h⟩).symm
  · congr 1; omega

lemma patchPrepend_mem_cyl (P : Patch) (y : Cant) : patchPrepend P y ∈ patchCyl P := by
  intro i; simp [patchPrepend, i.2]

lemma alt_add_even {L : ℕ} (hL : L % 2 = 0) (n : ℕ) : alt (n + L) = alt n := by
  simp only [alt]
  have : (n + L) % 2 = n % 2 := by omega
  rw [this]

lemma isFin_patchDrop_iff (P : Patch) (x : Cant) : isFin (patchDrop P x) ↔ isFin x := by
  unfold isFin diffSet patchDrop
  constructor
  · intro h
    have hsub : { n : ℕ | x n ≠ alt n } ⊆
        Set.Iio P.seg.length ∪ (fun k => k + P.seg.length) '' { k : ℕ | x (k + P.seg.length) ≠ alt k } := by
      intro n hn
      by_cases hlt : n < P.seg.length
      · exact Or.inl hlt
      · right
        refine ⟨n - P.seg.length, ?_, by dsimp only; omega⟩
        have h1 : n - P.seg.length + P.seg.length = n := by omega
        change x (n - P.seg.length + P.seg.length) ≠ alt (n - P.seg.length)
        rw [← alt_add_even P.heven (n - P.seg.length), h1]
        exact hn
    exact ((Set.finite_lt_nat P.seg.length).union (h.image _)).subset hsub
  · intro h
    refine (h.preimage (add_left_injective P.seg.length).injOn).subset fun k hk => ?_
    change x (k + P.seg.length) ≠ alt (k + P.seg.length)
    rw [alt_add_even P.heven k]
    exact hk

lemma isInf_patchDrop_iff (P : Patch) (x : Cant) : isInf (patchDrop P x) ↔ isInf x := by
  rw [isInf_iff_not_isFin, isInf_iff_not_isFin, isFin_patchDrop_iff]

def patchScale (P : Patch) (t : ℝ) : ℝ :=
  if P.flip then P.hi - (P.hi - P.lo) * t else P.lo + (P.hi - P.lo) * t

def patchUnscale (P : Patch) (y : ℝ) : ℝ :=
  if P.flip then (P.hi - y) / (P.hi - P.lo) else (y - P.lo) / (P.hi - P.lo)

lemma continuous_patchScale (P : Patch) : Continuous (patchScale P) := by
  unfold patchScale; split_ifs <;> fun_prop

lemma continuous_patchUnscale (P : Patch) : Continuous (patchUnscale P) := by
  unfold patchUnscale; split_ifs <;> fun_prop

lemma patchUnscale_scale (P : Patch) (t : ℝ) : patchUnscale P (patchScale P t) = t := by
  have hne : P.hi - P.lo ≠ 0 := sub_ne_zero.mpr (ne_of_gt P.hlt)
  unfold patchUnscale patchScale
  split_ifs <;> field_simp [hne] <;> ring

lemma patchScale_unscale (P : Patch) (y : ℝ) : patchScale P (patchUnscale P y) = y := by
  have hne : P.hi - P.lo ≠ 0 := sub_ne_zero.mpr (ne_of_gt P.hlt)
  unfold patchUnscale patchScale
  split_ifs <;> field_simp [hne] <;> ring

def patchMap (P : Patch) (p : Cant × ℝ) : Cant × ℝ := (patchDrop P p.1, patchUnscale P p.2)

lemma continuous_patchMap (P : Patch) : Continuous (patchMap P) :=
  (continuous_patchDrop P).prodMap (continuous_patchUnscale P)

def patchD (P : Patch) : Set (Cant × ℝ) :=
  { p | p.1 ∈ patchCyl P ∧ patchMap P p ∈ D_base }

def patchDplus (P : Patch) : Set (Cant × ℝ) :=
  { p | p.1 ∈ patchCyl P ∧ patchMap P p ∈ Dplus_base }

def patchS (P : Patch) : Set (Cant × ℝ) :=
  { p | p.1 ∈ patchCyl P ∧ patchMap P p ∈ S_base }

def patchJ (P : Patch) : Set (Cant × ℝ) := patchD P ∪ patchS P

lemma patchD_sub_Dplus (P : Patch) : patchD P ⊆ patchDplus P :=
  fun _ ⟨h1, h2⟩ => ⟨h1, D_base_sub_Dplus_base h2⟩

lemma patchS_sub_Dplus (P : Patch) : patchS P ⊆ patchDplus P :=
  fun _ ⟨h1, h2⟩ => ⟨h1, S_base_sub_Dplus_base h2⟩

lemma patchD_disjoint_S (P : Patch) : Disjoint (patchD P) (patchS P) :=
  Set.disjoint_left.mpr fun _ hD hS => Set.disjoint_left.mp D_base_disjoint_S_base hD.2 hS.2

lemma patchDplus_sub_box (P : Patch) :
    patchDplus P ⊆ patchCyl P ×ˢ Set.Ioo P.lo P.hi := by
  rintro ⟨x, y⟩ ⟨hx, hDp⟩
  refine ⟨hx, ?_⟩
  have hstrip := (Dplus_base_sub_strip hDp).2
  have hpos : 0 < P.hi - P.lo := sub_pos.mpr P.hlt
  have hy := (patchScale_unscale P y).symm
  dsimp only [patchMap] at hstrip
  change y ∈ Set.Ioo P.lo P.hi
  rw [hy]
  unfold patchScale
  split_ifs
  · constructor <;> nlinarith [hstrip.1, hstrip.2]
  · constructor <;> nlinarith [hstrip.1, hstrip.2]

lemma isClosed_patchD (P : Patch) : IsClosed (patchD P) :=
  ((isClosed_patchCyl P).preimage continuous_fst).inter
    (isClosed_D_base.preimage (continuous_patchMap P))

lemma isClosed_patchDplus (P : Patch) : IsClosed (patchDplus P) :=
  ((isClosed_patchCyl P).preimage continuous_fst).inter
    (isClosed_Dplus_base.preimage (continuous_patchMap P))

lemma isClosed_patchJ (P : Patch) : IsClosed (patchJ P) := by
  have heq : patchJ P = { p | p.1 ∈ patchCyl P ∧ patchMap P p ∈ J_base } := by
    ext p; simp [patchJ, patchD, patchS, J_base, and_or_left]
  rw [heq]
  exact ((isClosed_patchCyl P).preimage continuous_fst).inter
    (isClosed_J_base.preimage (continuous_patchMap P))

lemma isCompact_patchD (P : Patch) : IsCompact (patchD P) :=
  (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_patchD P) (fun p hp => by
      have hbox := patchDplus_sub_box P (patchD_sub_Dplus P hp)
      exact ⟨Set.mem_univ _, le_of_lt (lt_trans P.hlo hbox.2.1), le_of_lt (lt_trans hbox.2.2 P.hhi)⟩)

lemma isCompact_patchDplus (P : Patch) : IsCompact (patchDplus P) :=
  (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_patchDplus P) (fun p hp => by
      have hbox := patchDplus_sub_box P hp
      exact ⟨Set.mem_univ _, le_of_lt (lt_trans P.hlo hbox.2.1), le_of_lt (lt_trans hbox.2.2 P.hhi)⟩)

lemma isGδ_compl_patchDplus_diff_S (P : Patch) : IsGδ (patchDplus P \ patchS P)ᶜ := by
  have heq : (patchDplus P \ patchS P)ᶜ =
      (patchCyl P ×ˢ (Set.univ : Set ℝ))ᶜ ∪ (patchMap P) ⁻¹' (Dplus_base \ S_base)ᶜ := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_preimage]
    change ¬ ((p.1 ∈ patchCyl P ∧ patchMap P p ∈ Dplus_base) ∧
      ¬ (p.1 ∈ patchCyl P ∧ patchMap P p ∈ S_base)) ↔ _
    tauto
  rw [heq]
  have hop : IsOpen (patchCyl P ×ˢ (Set.univ : Set ℝ))ᶜ :=
    ((isClosed_patchCyl P).prod isClosed_univ).isOpen_compl
  have hgd : IsGδ ((patchMap P) ⁻¹' (Dplus_base \ S_base)ᶜ) :=
    isGδ_compl_Dplus_diff_S_base.preimage (continuous_patchMap P)
  rcases hgd with ⟨S, hS_op, hS_cnt, hSeq⟩
  rw [hSeq]
  have hu_eq : (patchCyl P ×ˢ (Set.univ : Set ℝ))ᶜ ∪ ⋂₀ S =
      ⋂ U ∈ S, ((patchCyl P ×ˢ (Set.univ : Set ℝ))ᶜ ∪ U) := by
    ext p
    simp only [Set.mem_union, Set.mem_sInter, Set.mem_iInter]
    constructor
    · rintro (hp | hp) U hU
      · exact Or.inl hp
      · exact Or.inr (hp U hU)
    · intro h
      by_cases hp : p ∈ (patchCyl P ×ˢ (Set.univ : Set ℝ))ᶜ
      · exact Or.inl hp
      · exact Or.inr fun U hU => (h U hU).resolve_left hp
  rw [hu_eq]
  exact IsGδ.biInter_of_isOpen hS_cnt (fun U hU => hop.union (hS_op U hU))

lemma patchD_hits_fiber {P : Patch} {x : Cant} (hx : x ∈ patchCyl P) :
    ∃ y ∈ Set.Ioo P.lo P.hi, (x, y) ∈ patchD P := by
  by_cases hinf : isInf (patchDrop P x)
  · refine ⟨patchScale P (hVal (patchDrop P x)), ?_, hx, ?_⟩
    · have hmem : (x, patchScale P (hVal (patchDrop P x))) ∈ patchDplus P :=
        ⟨hx, by simp [patchMap, patchUnscale_scale]; exact Or.inl ⟨hinf, rfl⟩⟩
      exact (patchDplus_sub_box P hmem).2
    · simp only [patchMap, patchUnscale_scale]
      exact Or.inl ⟨hinf, rfl⟩
  · have hfin : isFin (patchDrop P x) := not_not.mp hinf
    refine ⟨patchScale P (hVal (patchDrop P x) + nextWeight (patchDrop P x)), ?_, hx, ?_⟩
    · have hmem : (x, patchScale P (hVal (patchDrop P x) + nextWeight (patchDrop P x))) ∈ patchDplus P :=
        ⟨hx, by
          simp only [patchMap, patchUnscale_scale]
          exact D_base_sub_Dplus_base (Or.inr ⟨hfin, Or.inr rfl⟩)⟩
      exact (patchDplus_sub_box P hmem).2
    · simp only [patchMap, patchUnscale_scale]
      exact Or.inr ⟨hfin, Or.inr rfl⟩

/-! ### Seam patches `P₀`, `P₁` and open sets `U_open`, `V_open` -/

def P₀ : Patch where
  seg := []
  heven := rfl
  lo := 1 / 5
  hi := 2 / 5
  hlo := by norm_num
  hhi := by norm_num
  hlt := by norm_num
  flip := false

def P₁ : Patch where
  seg := []
  heven := rfl
  lo := 3 / 5
  hi := 4 / 5
  hlo := by norm_num
  hhi := by norm_num
  hlt := by norm_num
  flip := true

lemma patchCyl_P₀ : patchCyl P₀ = Set.univ := by ext x; simp [patchCyl, cylOfList, P₀]
lemma patchCyl_P₁ : patchCyl P₁ = Set.univ := by ext x; simp [patchCyl, cylOfList, P₁]
lemma patchDrop_P₀ (x : Cant) : patchDrop P₀ x = x := by ext n; simp [patchDrop, P₀]
lemma patchDrop_P₁ (x : Cant) : patchDrop P₁ x = x := by ext n; simp [patchDrop, P₁]

def y0Lo (x : Cant) : ℝ := patchScale P₀ (hVal x - nextWeight x)
def y0Hi (x : Cant) : ℝ := patchScale P₀ (hVal x + nextWeight x)
def y1Lo (x : Cant) : ℝ := patchScale P₁ (hVal x + nextWeight x)
def y1Hi (x : Cant) : ℝ := patchScale P₁ (hVal x - nextWeight x)

lemma y0Lo_le_y0Hi (x : Cant) : y0Lo x ≤ y0Hi x := by
  unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [nextWeight_nonneg x]

lemma y1Lo_le_y1Hi (x : Cant) : y1Lo x ≤ y1Hi x := by
  unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]
  linarith [nextWeight_nonneg x]

lemma y0Hi_lt_y1Lo (x : Cant) : y0Hi x < y1Lo x := by
  have h1 := abs_hVal_sub_half_le x
  have h2 := nextWeight_le_base x
  have h3 : ((256 : ℝ)⁻¹) ^ 2 ≤ (1 / 1000 : ℝ) := by norm_num
  unfold y0Hi y1Lo patchScale P₀ P₁; simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [abs_le.mp h1]

lemma y0Lo_gt_zero (x : Cant) : 0 < y0Lo x := by
  have h1 := abs_hVal_sub_half_le x
  have h2 := nextWeight_le_base x
  have h3 : ((256 : ℝ)⁻¹) ^ 2 ≤ (1 / 1000 : ℝ) := by norm_num
  unfold y0Lo patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [abs_le.mp h1]

lemma y1Hi_lt_one (x : Cant) : y1Hi x < 1 := by
  have h1 := abs_hVal_sub_half_le x
  have h2 := nextWeight_le_base x
  have h3 : ((256 : ℝ)⁻¹) ^ 2 ≤ (1 / 1000 : ℝ) := by norm_num
  unfold y1Hi patchScale P₁; simp only [↓reduceIte]
  linarith [abs_le.mp h1]

lemma mem_patchDplus_P₀_iff {p : Cant × ℝ} :
    p ∈ patchDplus P₀ ↔ p.2 ∈ Set.Icc (y0Lo p.1) (y0Hi p.1) := by
  change (p.1 ∈ patchCyl P₀ ∧ patchMap P₀ p ∈ Dplus_base) ↔ p.2 ∈ Set.Icc (y0Lo p.1) (y0Hi p.1)
  rw [patchCyl_P₀]
  simp only [Set.mem_univ, true_and, patchMap, y0Lo, y0Hi,
    patchScale, patchUnscale, P₀, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
  change ((isInf p.1 ∧ (p.2 - 1 / 5) / (2 / 5 - 1 / 5) = hVal p.1) ∨
    (isFin p.1 ∧ hVal p.1 - nextWeight p.1 ≤ (p.2 - 1 / 5) / (2 / 5 - 1 / 5) ∧
      (p.2 - 1 / 5) / (2 / 5 - 1 / 5) ≤ hVal p.1 + nextWeight p.1)) ↔ _
  by_cases hfin : isFin p.1
  · have hnotinf : ¬ isInf p.1 := fun h => h hfin
    simp only [hnotinf, false_and, hfin, true_and, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 / 5 - 1 / 5)] at h1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 5 - 1 / 5)] at h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 / 5 - 1 / 5),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 2 / 5 - 1 / 5)]
      constructor <;> linarith
  · have hinf : isInf p.1 := hfin
    have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hfin]
    simp only [hinf, true_and, hfin, false_and, or_false, hnw, sub_zero, add_zero]
    constructor
    · intro h
      have h' : p.2 - 1 / 5 = hVal p.1 * (2 / 5 - 1 / 5) :=
        (div_eq_iff (by norm_num : (2 / 5 : ℝ) - 1 / 5 ≠ 0)).mp h
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h' : p.2 = 1 / 5 + (2 / 5 - 1 / 5) * hVal p.1 := by linarith
      rw [h']; ring

lemma mem_patchDplus_P₁_iff {p : Cant × ℝ} :
    p ∈ patchDplus P₁ ↔ p.2 ∈ Set.Icc (y1Lo p.1) (y1Hi p.1) := by
  change (p.1 ∈ patchCyl P₁ ∧ patchMap P₁ p ∈ Dplus_base) ↔ p.2 ∈ Set.Icc (y1Lo p.1) (y1Hi p.1)
  rw [patchCyl_P₁]
  simp only [Set.mem_univ, true_and, patchMap, y1Lo, y1Hi,
    patchScale, patchUnscale, P₁, ↓reduceIte, Set.mem_Icc]
  change ((isInf p.1 ∧ (4 / 5 - p.2) / (4 / 5 - 3 / 5) = hVal p.1) ∨
    (isFin p.1 ∧ hVal p.1 - nextWeight p.1 ≤ (4 / 5 - p.2) / (4 / 5 - 3 / 5) ∧
      (4 / 5 - p.2) / (4 / 5 - 3 / 5) ≤ hVal p.1 + nextWeight p.1)) ↔ _
  by_cases hfin : isFin p.1
  · have hnotinf : ¬ isInf p.1 := fun h => h hfin
    simp only [hnotinf, false_and, hfin, true_and, false_or]
    constructor
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4 / 5 - 3 / 5)] at h1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4 / 5 - 3 / 5)] at h2
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4 / 5 - 3 / 5),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 4 / 5 - 3 / 5)]
      constructor <;> linarith
  · have hinf : isInf p.1 := hfin
    have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hfin]
    simp only [hinf, true_and, hfin, false_and, or_false, hnw, sub_zero, add_zero]
    constructor
    · intro h
      have h' : 4 / 5 - p.2 = hVal p.1 * (4 / 5 - 3 / 5) :=
        (div_eq_iff (by norm_num : (4 / 5 : ℝ) - 3 / 5 ≠ 0)).mp h
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      have h' : p.2 = 4 / 5 - (4 / 5 - 3 / 5) * hVal p.1 := by linarith
      rw [h']; ring

def U_open : Set (Cant × ℝ) := { p | y0Hi p.1 < p.2 ∧ p.2 < y1Lo p.1 }

def V_open : Set (Cant × ℝ) := { p | p.2 < y0Lo p.1 ∨ y1Hi p.1 < p.2 }

lemma disjoint_U_open_V_open : Disjoint U_open V_open := by
  refine Set.disjoint_left.mpr fun p hU hV => ?_
  have h0 := y0Lo_le_y0Hi p.1
  have h1 := y1Lo_le_y1Hi p.1
  rcases hV with hV | hV <;> linarith [hU.1, hU.2]

lemma union_U_V_eq_compl_P01 :
    U_open ∪ V_open = (patchDplus P₀ ∪ patchDplus P₁)ᶜ := by
  ext p
  simp only [Set.mem_union, Set.mem_compl_iff, mem_patchDplus_P₀_iff, mem_patchDplus_P₁_iff, Set.mem_Icc]
  change (y0Hi p.1 < p.2 ∧ p.2 < y1Lo p.1 ∨ p.2 < y0Lo p.1 ∨ y1Hi p.1 < p.2) ↔ _
  have h0 := y0Lo_le_y0Hi p.1
  have h1 := y1Lo_le_y1Hi p.1
  have h01 := y0Hi_lt_y1Lo p.1
  constructor
  · rintro (⟨ha, hb⟩ | (ha | hb)) (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩) <;> linarith
  · intro hnot
    push Not at hnot
    by_cases hlt0 : p.2 < y0Lo p.1
    · exact Or.inr (Or.inl hlt0)
    · by_cases hgt1 : y1Hi p.1 < p.2
      · exact Or.inr (Or.inr hgt1)
      · left
        have h1a : y0Lo p.1 ≤ p.2 := le_of_not_gt hlt0
        have h2b : p.2 ≤ y1Hi p.1 := le_of_not_gt hgt1
        exact ⟨hnot.1 h1a, by by_contra hge; exact not_le_of_gt (hnot.2 (le_of_not_gt hge)) h2b⟩

lemma isOpen_U_open : IsOpen U_open := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  let δ := min (y - y0Hi x) (y1Lo x - y) / 2
  have hδ : 0 < δ := by
    have ha : 0 < y - y0Hi x := sub_pos.mpr h1
    have hb : 0 < y1Lo x - y := sub_pos.mpr h2
    positivity
  have hε : 0 < 5 * δ := by positivity
  by_cases hxf : isFin x
  · obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hxf hε
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
        (Metric.ball_mem_nhds y hδ)) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    dsimp only at hx' hy'
    by_cases heq : x' = x
    · subst heq
      have hd1 : δ ≤ (y - y0Hi x') / 2 := by
        dsimp only [δ]; linarith [min_le_left (y - y0Hi x') (y1Lo x' - y)]
      have hd2 : δ ≤ (y1Lo x' - y) / 2 := by
        dsimp only [δ]; linarith [min_le_right (y - y0Hi x') (y1Lo x' - y)]
      constructor <;> linarith [(abs_lt.mp hy').1, (abs_lt.mp hy').2]
    · have hp_mem : (x', hVal x' + nextWeight x') ∈ Dplus_base := by
        by_cases h' : isFin x'
        · exact Or.inr ⟨h', by linarith [nextWeight_pos_of_isFin h'], le_rfl⟩
        · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
          rw [hnw, add_zero]; exact Or.inl ⟨h', rfl⟩
      have hupper : hVal x' + nextWeight x' < hVal x + nextWeight x + 5 * δ := by
        rcases hnear _ hp_mem hx' heq with ⟨_, hd⟩ | ⟨_, hd⟩
        · linarith [(abs_lt.mp hd).2]
        · linarith [(abs_lt.mp hd).2, nextWeight_pos_of_isFin hxf]
      have hy0_bound : y0Hi x' < y0Hi x + δ := by
        unfold y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      have hy1_bound : y1Lo x - δ < y1Lo x' := by
        unfold y1Lo patchScale P₁; simp only [↓reduceIte]; linarith
      have hd1 : δ ≤ (y - y0Hi x) / 2 := by
        dsimp only [δ]; linarith [min_le_left (y - y0Hi x) (y1Lo x - y)]
      have hd2 : δ ≤ (y1Lo x - y) / 2 := by
        dsimp only [δ]; linarith [min_le_right (y - y0Hi x) (y1Lo x - y)]
      constructor <;> linarith [(abs_lt.mp hy').1, (abs_lt.mp hy').2]
  · have hinf : isInf x := hxf
    obtain ⟨N, hnear⟩ := Dplus_near_of_isInf hinf hε
    rw [nhds_prod_eq]
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
        (Metric.ball_mem_nhds y hδ)) ?_
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    dsimp only at hx' hy'
    have hp_mem : (x', hVal x' + nextWeight x') ∈ Dplus_base := by
      by_cases h' : isFin x'
      · exact Or.inr ⟨h', by linarith [nextWeight_pos_of_isFin h'], le_rfl⟩
      · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
        rw [hnw, add_zero]; exact Or.inl ⟨h', rfl⟩
    have hupper := (abs_lt.mp (hnear _ hp_mem hx')).2
    have hnw_x : nextWeight x = 0 := by simp [nextWeight, hxf]
    have hy0_bound : y0Hi x' < y0Hi x + δ := by
      unfold y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte, hnw_x, add_zero]; linarith
    have hy1_bound : y1Lo x - δ < y1Lo x' := by
      unfold y1Lo patchScale P₁; simp only [↓reduceIte, hnw_x, add_zero]; linarith
    have hd1 : δ ≤ (y - y0Hi x) / 2 := by
      dsimp only [δ]; linarith [min_le_left (y - y0Hi x) (y1Lo x - y)]
    have hd2 : δ ≤ (y1Lo x - y) / 2 := by
      dsimp only [δ]; linarith [min_le_right (y - y0Hi x) (y1Lo x - y)]
    constructor <;> linarith [(abs_lt.mp hy').1, (abs_lt.mp hy').2]

lemma isOpen_V_open : IsOpen V_open := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hV
  rcases hV with hlt | hgt
  · dsimp only at hlt
    let δ := (y0Lo x - y) / 2
    have hδ_def : δ = (y0Lo x - y) / 2 := rfl
    have hδ : 0 < δ := by linarith
    have hε : 0 < 5 * δ := by positivity
    by_cases hxf : isFin x
    · obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hxf hε
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
          (Metric.ball_mem_nhds y hδ)) ?_
      rintro ⟨x', y'⟩ ⟨hx', hy'⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      dsimp only at hx' hy'
      left; dsimp only
      by_cases heq : x' = x
      · subst heq; linarith [(abs_lt.mp hy').2]
      · have hp_mem : (x', hVal x' - nextWeight x') ∈ Dplus_base := by
          by_cases h' : isFin x'
          · exact Or.inr ⟨h', le_rfl, by linarith [nextWeight_pos_of_isFin h']⟩
          · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
            rw [hnw, sub_zero]; exact Or.inl ⟨h', rfl⟩
        have hlower : hVal x - nextWeight x - 5 * δ < hVal x' - nextWeight x' := by
          rcases hnear _ hp_mem hx' heq with ⟨_, hd⟩ | ⟨_, hd⟩
          · linarith [(abs_lt.mp hd).1, nextWeight_pos_of_isFin hxf]
          · linarith [(abs_lt.mp hd).1]
        have hy0 : y0Lo x - δ < y0Lo x' := by
          unfold y0Lo patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        linarith [(abs_lt.mp hy').2]
    · have hinf : isInf x := hxf
      obtain ⟨N, hnear⟩ := Dplus_near_of_isInf hinf hε
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
          (Metric.ball_mem_nhds y hδ)) ?_
      rintro ⟨x', y'⟩ ⟨hx', hy'⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      dsimp only at hx' hy'
      left; dsimp only
      have hp_mem : (x', hVal x' - nextWeight x') ∈ Dplus_base := by
        by_cases h' : isFin x'
        · exact Or.inr ⟨h', le_rfl, by linarith [nextWeight_pos_of_isFin h']⟩
        · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
          rw [hnw, sub_zero]; exact Or.inl ⟨h', rfl⟩
      have hlower := (abs_lt.mp (hnear _ hp_mem hx')).1
      have hnw_x : nextWeight x = 0 := by simp [nextWeight, hxf]
      have hy0 : y0Lo x - δ < y0Lo x' := by
        unfold y0Lo patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte, hnw_x, sub_zero]; linarith
      linarith [(abs_lt.mp hy').2]
  · dsimp only at hgt
    let δ := (y - y1Hi x) / 2
    have hδ_def : δ = (y - y1Hi x) / 2 := rfl
    have hδ : 0 < δ := by linarith
    have hε : 0 < 5 * δ := by positivity
    by_cases hxf : isFin x
    · obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hxf hε
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
          (Metric.ball_mem_nhds y hδ)) ?_
      rintro ⟨x', y'⟩ ⟨hx', hy'⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      dsimp only at hx' hy'
      right; dsimp only
      by_cases heq : x' = x
      · subst heq; linarith [(abs_lt.mp hy').1]
      · have hp_mem : (x', hVal x' - nextWeight x') ∈ Dplus_base := by
          by_cases h' : isFin x'
          · exact Or.inr ⟨h', le_rfl, by linarith [nextWeight_pos_of_isFin h']⟩
          · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
            rw [hnw, sub_zero]; exact Or.inl ⟨h', rfl⟩
        have hlower : hVal x - nextWeight x - 5 * δ < hVal x' - nextWeight x' := by
          rcases hnear _ hp_mem hx' heq with ⟨_, hd⟩ | ⟨_, hd⟩
          · linarith [(abs_lt.mp hd).1, nextWeight_pos_of_isFin hxf]
          · linarith [(abs_lt.mp hd).1]
        have hy1 : y1Hi x' < y1Hi x + δ := by
          unfold y1Hi patchScale P₁; simp only [↓reduceIte]; linarith
        linarith [(abs_lt.mp hy').1]
    · have hinf : isInf x := hxf
      obtain ⟨N, hnear⟩ := Dplus_near_of_isInf hinf hε
      rw [nhds_prod_eq]
      refine Filter.mem_of_superset
        (Filter.prod_mem_prod ((isOpen_cyl x N).mem_nhds (fun _ _ => rfl))
          (Metric.ball_mem_nhds y hδ)) ?_
      rintro ⟨x', y'⟩ ⟨hx', hy'⟩
      rw [Metric.mem_ball, Real.dist_eq] at hy'
      dsimp only at hx' hy'
      right; dsimp only
      have hp_mem : (x', hVal x' - nextWeight x') ∈ Dplus_base := by
        by_cases h' : isFin x'
        · exact Or.inr ⟨h', le_rfl, by linarith [nextWeight_pos_of_isFin h']⟩
        · have hnw : nextWeight x' = 0 := by simp [nextWeight, h']
          rw [hnw, sub_zero]; exact Or.inl ⟨h', rfl⟩
      have hlower := (abs_lt.mp (hnear _ hp_mem hx')).1
      have hnw_x : nextWeight x = 0 := by simp [nextWeight, hxf]
      have hy1 : y1Hi x' < y1Hi x + δ := by
        unfold y1Hi patchScale P₁; simp only [↓reduceIte, hnw_x, sub_zero]; linarith
      linarith [(abs_lt.mp hy').1]

/-! ### Stage-indexed placement of the pairwise disjoint null-sequence of patches -/

structure Triplet where
  seg : List Bool
  heven : seg.length % 2 = 0
  r : ℚ
  s : ℚ
  hr : 0 < (r : ℝ)
  hrs : (r : ℝ) < (s : ℝ)
  hs : (s : ℝ) < 1

private lemma nonempty_triplet : Nonempty Triplet :=
  ⟨⟨[], rfl, 1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num⟩⟩

private lemma countable_triplet : Countable Triplet := by
  let f : Triplet → List Bool × ℚ × ℚ := fun t => (t.seg, t.r, t.s)
  have hf : Function.Injective f := by
    rintro ⟨p1, _, r1, s1, _, _, _⟩ ⟨p2, _, r2, s2, _, _, _⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  exact Function.Injective.countable hf

def tripletSeq : ℕ → Triplet :=
  have : Nonempty Triplet := nonempty_triplet
  have : Countable Triplet := countable_triplet
  let g := (exists_surjective_nat Triplet).choose
  fun n => g (Nat.unpair n).1

lemma tripletSeq_inf_often (tr : Triplet) (T : ℕ) :
    ∃ t ≥ T, tripletSeq t = tr := by
  have : Nonempty Triplet := nonempty_triplet
  have : Countable Triplet := countable_triplet
  have hg := (exists_surjective_nat Triplet).choose_spec
  obtain ⟨k, hk⟩ := hg tr
  refine ⟨Nat.pair k T, Nat.right_le_pair k T, ?_⟩
  simp [tripletSeq, Nat.unpair_pair, hk]

private def listExtend (σ : List Bool) (N : ℕ) : List (List Bool) :=
  (Finset.univ : Finset (Fin N → Bool)).toList.map (fun v => σ ++ List.ofFn v)

private lemma listExtend_nodup (σ : List Bool) (N : ℕ) : (listExtend σ N).Nodup := by
  refine (Finset.nodup_toList _).map fun v₁ v₂ h => ?_
  have h2 := List.append_cancel_left h
  ext i
  have h3 : (List.ofFn v₁)[i.1]'(by simp) = (List.ofFn v₂)[i.1]'(by simp) := by simp [h2]
  simpa using h3

private lemma mem_cyl_of_mem_listExtend {σ : List Bool} {N : ℕ} {τ : List Bool}
    (hτ : τ ∈ listExtend σ N) :
    τ.length = σ.length + N ∧ cylOfList τ ⊆ cylOfList σ := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hτ
  refine ⟨by simp, fun x hx i => ?_⟩
  have h1 := hx ⟨i.1, by simp; omega⟩
  simpa [List.getElem_append_left i.2] using h1

private lemma disjoint_cyl_of_ne_listExtend {σ : List Bool} {N : ℕ} {τ₁ τ₂ : List Bool}
    (h1 : τ₁ ∈ listExtend σ N) (h2 : τ₂ ∈ listExtend σ N) (hne : τ₁ ≠ τ₂) :
    Disjoint (cylOfList τ₁) (cylOfList τ₂) := by
  have hlen : τ₁.length = τ₂.length := by
    rw [(mem_cyl_of_mem_listExtend h1).1, (mem_cyl_of_mem_listExtend h2).1]
  refine Set.disjoint_left.mpr fun x hx1 hx2 => hne ?_
  apply List.ext_getElem hlen
  intro i hi1 hi2
  rw [← hx1 ⟨i, hi1⟩, hx2 ⟨i, hi2⟩]

private lemma exists_mem_listExtend_of_mem_cyl {σ : List Bool} {N : ℕ} {x : Cant}
    (hx : x ∈ cylOfList σ) :
    ∃ τ ∈ listExtend σ N, x ∈ cylOfList τ := by
  let v : Fin N → Bool := fun i => x (σ.length + i.1)
  refine ⟨σ ++ List.ofFn v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩,
    fun i => ?_⟩
  by_cases hi : i.1 < σ.length
  · rw [List.getElem_append_left hi]
    exact hx ⟨i.1, hi⟩
  · have hi2 : σ.length ≤ i.1 := le_of_not_gt hi
    rw [List.getElem_append_right hi2]
    have hlt : i.1 - σ.length < N := by
      have := i.2; simp at this; omega
    simp only [List.getElem_ofFn, v]
    congr 1; omega

-- Union of patchDplus over a list of patches
def unionPatchDplus (L : List Patch) : Set (Cant × ℝ) :=
  ⋃ (i : Fin L.length), patchDplus (L[i.1])

lemma isClosed_unionPatchDplus (L : List Patch) : IsClosed (unionPatchDplus L) :=
  isClosed_iUnion_of_finite fun _ => isClosed_patchDplus _

-- Given previous compact union K (containing P₀ and P₁), produce the new batch of patches at stage t
private lemma stage_batch_exists (t : ℕ) (K : Set (Cant × ℝ))
    (hK_cl : IsClosed K) (hP0 : patchDplus P₀ ⊆ K) (hP1 : patchDplus P₁ ⊆ K) :
    ∃ batch : List Patch,
      (∀ (i j : Fin batch.length), i ≠ j → Disjoint (patchCyl batch[i.1]) (patchCyl batch[j.1])) ∧
      (∀ (i : Fin batch.length),
        2 * t + 2 ≤ (batch[i.1]).seg.length ∧
        (batch[i.1]).hi - (batch[i.1]).lo < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
        Disjoint (patchCyl batch[i.1] ×ˢ Set.Icc (batch[i.1]).lo (batch[i.1]).hi) K ∧
        ((patchCyl batch[i.1] ×ˢ Set.Icc (batch[i.1]).lo (batch[i.1]).hi ⊆ U_open) ∨
         (patchCyl batch[i.1] ×ˢ Set.Icc (batch[i.1]).lo (batch[i.1]).hi ⊆ V_open))) ∧
      ((∀ x ∈ cylOfList (tripletSeq t).seg,
          ∃ c d : ℝ, ((tripletSeq t).r : ℝ) < c ∧ c < d ∧ d < ((tripletSeq t).s : ℝ) ∧
            Disjoint ({x} ×ˢ Set.Icc c d) K) →
        ∀ x ∈ cylOfList (tripletSeq t).seg,
          ∃ i : Fin batch.length, x ∈ patchCyl batch[i.1] ∧
            ((tripletSeq t).r : ℝ) < (batch[i.1]).lo ∧ (batch[i.1]).hi < ((tripletSeq t).s : ℝ)) := by
  let tr := tripletSeq t
  by_cases hgood : ∀ x ∈ cylOfList tr.seg,
      ∃ c d : ℝ, (tr.r : ℝ) < c ∧ c < d ∧ d < (tr.s : ℝ) ∧ Disjoint ({x} ×ˢ Set.Icc c d) K
  · have hloc : ∀ x ∈ cylOfList tr.seg,
        ∃ (N : ℕ) (c d : ℝ), tr.seg.length ≤ N ∧ N % 2 = 0 ∧ 2 * t + 2 ≤ N ∧
          (tr.r : ℝ) < c ∧ c < d ∧ d < (tr.s : ℝ) ∧
          d - c < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
          Disjoint ({ y : Cant | ∀ i < N, y i = x i } ×ˢ Set.Icc c d) K ∧
          (({ y : Cant | ∀ i < N, y i = x i } ×ˢ Set.Icc c d ⊆ U_open) ∨
           ({ y : Cant | ∀ i < N, y i = x i } ×ˢ Set.Icc c d ⊆ V_open)) := by
      intro x hx
      obtain ⟨c0, d0, hrc0, hc0d0, hd0s, hdisj0⟩ := hgood x hx
      let c := c0
      let d := min d0 (c0 + ((2 : ℝ)⁻¹) ^ (t + 5))
      have hcd : c < d := lt_min hc0d0 (by linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (t + 5) by positivity])
      have hds : d < (tr.s : ℝ) := lt_of_le_of_lt (min_le_left _ _) hd0s
      have hlen : d - c < ((2 : ℝ)⁻¹) ^ (t + 4) := by
        have h1 : d ≤ c0 + ((2 : ℝ)⁻¹) ^ (t + 5) := min_le_right _ _
        have h2 : ((2 : ℝ)⁻¹) ^ (t + 5) < ((2 : ℝ)⁻¹) ^ (t + 4) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (t + 4) by positivity]
        linarith
      have hdisj_x : Disjoint ({x} ×ˢ Set.Icc c d) K :=
        hdisj0.mono_left (Set.prod_mono_right (Set.Icc_subset_Icc_right (min_le_left _ _)))
      have hsub_UV : {x} ×ˢ Set.Icc c d ⊆ U_open ∪ V_open := by
        rw [union_U_V_eq_compl_P01]
        intro p hp hp01
        rcases hp01 with hp0 | hp1
        · exact Set.disjoint_left.mp hdisj_x hp (hP0 hp0)
        · exact Set.disjoint_left.mp hdisj_x hp (hP1 hp1)
      have hconn : IsPreconnected ({x} ×ˢ Set.Icc c d) :=
        isPreconnected_singleton.prod isPreconnected_Icc
      have hside_x : ({x} ×ˢ Set.Icc c d ⊆ U_open) ∨ ({x} ×ˢ Set.Icc c d ⊆ V_open) := by
        by_cases hU : (({x} ×ˢ Set.Icc c d) ∩ U_open).Nonempty
        · left
          by_contra hnot
          obtain ⟨p, hp, hpnotU⟩ := Set.not_subset.mp hnot
          have hpV : p ∈ V_open := (hsub_UV hp).resolve_left hpnotU
          obtain ⟨q, _, hqU, hqV⟩ := hconn U_open V_open isOpen_U_open isOpen_V_open hsub_UV hU ⟨p, hp, hpV⟩
          exact Set.disjoint_left.mp disjoint_U_open_V_open hqU hqV
        · right
          intro p hp
          exact (hsub_UV hp).resolve_left fun hpU => hU ⟨p, hp, hpU⟩
      let G : Set (Cant × ℝ) := Kᶜ ∩ (if {x} ×ˢ Set.Icc c d ⊆ U_open then U_open else V_open)
      have hG_op : IsOpen G := hK_cl.isOpen_compl.inter (by split_ifs <;> [exact isOpen_U_open; exact isOpen_V_open])
      have hG_sub : {x} ×ˢ Set.Icc c d ⊆ G := by
        refine Set.subset_inter (fun p hp => Set.disjoint_left.mp hdisj_x hp) ?_
        split_ifs with hU
        · exact hU
        · exact hside_x.resolve_left hU
      obtain ⟨W_all, O_all, hW_op, _, hxW_sub, hIcc_sub, hWO_G⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hG_op hG_sub
      obtain ⟨N0, hN0⟩ := mem_nhds_cant_cyl (hW_op.mem_nhds (hxW_sub rfl))
      let M0 := max (max N0 tr.seg.length) (2 * t + 2)
      let N := if M0 % 2 = 0 then M0 else M0 + 1
      have hN_ge0 : N0 ≤ N := by dsimp only [N, M0]; split_ifs <;> omega
      have hN_seg : tr.seg.length ≤ N := by dsimp only [N, M0]; split_ifs <;> omega
      have hN_t : 2 * t + 2 ≤ N := by dsimp only [N, M0]; split_ifs <;> omega
      have hN_even : N % 2 = 0 := by dsimp only [N]; split_ifs <;> omega
      have hbox_G : { y : Cant | ∀ i < N, y i = x i } ×ˢ Set.Icc c d ⊆ G := by
        rintro ⟨z, y⟩ ⟨hz, hy⟩
        exact hWO_G ⟨hN0 fun i hi => hz i (lt_of_lt_of_le hi hN_ge0), hIcc_sub hy⟩
      refine ⟨N, c, d, hN_seg, hN_even, hN_t, hrc0, hcd, hds, hlen, ?_, ?_⟩
      · exact Set.disjoint_left.mpr fun p hp => (hbox_G hp).1
      · by_cases hU : {x} ×ˢ Set.Icc c d ⊆ U_open
        · left; intro p hp; simpa [G, hU] using (hbox_G hp).2
        · right; intro p hp; simpa [G, hU] using (hbox_G hp).2
    let U_cov : Cant → Set Cant := fun x =>
      if hx : x ∈ cylOfList tr.seg then
        { y : Cant | ∀ i < (hloc x hx).choose, y i = x i }
      else Set.univ
    obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
      (isCompact_cylOfList tr.seg).elim_finite_subcover_image (c := U_cov)
        (fun x hx => by
          dsimp only [U_cov]
          simp only [hx, ↓reduceDIte]; exact isOpen_cyl x _)
        (fun x hx => Set.mem_biUnion hx (by
          dsimp only [U_cov]
          simp only [hx, ↓reduceDIte]; intro _ _; rfl))
    let Ffin : Finset Cant := hF_fin.toFinset
    let M_max : ℕ := Ffin.sup (fun x => if hx : x ∈ cylOfList tr.seg then (hloc x hx).choose else 0)
    let M1 : ℕ := max (max M_max tr.seg.length) (2 * t + 2)
    let N_all : ℕ := if M1 % 2 = 0 then M1 else M1 + 1
    have hN_all_seg : tr.seg.length ≤ N_all := by dsimp only [N_all, M1]; split_ifs <;> omega
    have hN_all_even : N_all % 2 = 0 := by dsimp only [N_all]; split_ifs <;> omega
    have hN_all_t : 2 * t + 2 ≤ N_all := by dsimp only [N_all, M1]; split_ifs <;> omega
    let stepLen : ℕ := N_all - tr.seg.length
    let taus : List (List Bool) := listExtend tr.seg stepLen
    have htau_patch : ∀ τ : List Bool, τ ∈ taus →
        ∃ P : Patch, P.seg = τ ∧ (tr.r : ℝ) < P.lo ∧ P.hi < (tr.s : ℝ) ∧
          P.hi - P.lo < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
          2 * t + 2 ≤ P.seg.length ∧
          Disjoint (patchCyl P ×ˢ Set.Icc P.lo P.hi) K ∧
          ((patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ U_open) ∨
           (patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ V_open)) := by
      intro τ hτ
      have ⟨hτ_len, hτ_sub⟩ := mem_cyl_of_mem_listExtend hτ
      have hτ_len_eq : τ.length = N_all := by omega
      let z : Cant := fun i => if h : i < τ.length then τ[i] else false
      have hz_τ : z ∈ cylOfList τ := fun i => by simp [z, i.2]
      have hz_tr : z ∈ cylOfList tr.seg := hτ_sub hz_τ
      obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hF_cov hz_tr)
      have hx_tr : x ∈ cylOfList tr.seg := hF_sub hxF
      have hzx' : ∀ i < (hloc x hx_tr).choose, z i = x i := by
        simpa [U_cov, hx_tr] using hzx
      let spec := hloc x hx_tr
      let Nx := spec.choose
      let c := spec.choose_spec.choose
      let d := spec.choose_spec.choose_spec.choose
      have hspec := spec.choose_spec.choose_spec.choose_spec
      have hNx_le : Nx ≤ N_all := by
        have hxFfin : x ∈ Ffin := hF_fin.mem_toFinset.mpr hxF
        have h1 : Nx ≤ M_max := by
          have := Finset.le_sup (f := fun y => if hy : y ∈ cylOfList tr.seg then (hloc y hy).choose else 0) hxFfin
          dsimp only [M_max, Nx, spec]
          simpa [hx_tr] using this
        dsimp only [N_all, M1]; split_ifs <;> omega
      have hcyl_sub : cylOfList τ ⊆ { y : Cant | ∀ i < Nx, y i = x i } := by
        intro y hy i hi
        have hiτ : i < τ.length := by omega
        have hyz : y i = z i := by rw [hy ⟨i, hiτ⟩]; simp [z, hiτ]
        rw [hyz]
        exact hzx' i hi
      let P : Patch :=
        { seg := τ
          heven := by rw [hτ_len_eq]; exact hN_all_even
          lo := c
          hi := d
          hlo := lt_trans tr.hr hspec.2.2.2.1
          hhi := lt_trans hspec.2.2.2.2.2.1 tr.hs
          hlt := hspec.2.2.2.2.1
          flip := false }
      have hP_cyl : patchCyl P = cylOfList τ := rfl
      refine ⟨P, rfl, hspec.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
      · change 2 * t + 2 ≤ τ.length; omega
      · exact hspec.2.2.2.2.2.2.2.1.mono_left (Set.prod_mono_left (hP_cyl ▸ hcyl_sub))
      · rcases hspec.2.2.2.2.2.2.2.2 with hU | hV
        · left; exact (Set.prod_mono_left (hP_cyl ▸ hcyl_sub)).trans hU
        · right; exact (Set.prod_mono_left (hP_cyl ▸ hcyl_sub)).trans hV
    let batch : List Patch := taus.attach.map fun ⟨τ, hτ⟩ => (htau_patch τ hτ).choose
    have hbatch_len : batch.length = taus.length := by simp [batch]
    have hbatch_spec : ∀ (i : Fin batch.length),
        let P := batch[i.1]
        let τ := taus[i.1]'(by omega)
        P.seg = τ ∧ (tr.r : ℝ) < P.lo ∧ P.hi < (tr.s : ℝ) ∧
          P.hi - P.lo < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
          2 * t + 2 ≤ P.seg.length ∧
          Disjoint (patchCyl P ×ˢ Set.Icc P.lo P.hi) K ∧
          ((patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ U_open) ∨
           (patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ V_open)) := by
      intro i
      have hiτ : i.1 < taus.length := by omega
      have hget : batch[i.1] = (htau_patch (taus[i.1]'hiτ) (List.getElem_mem hiτ)).choose := by
        simp [batch]
      dsimp only
      rw [hget]
      exact (htau_patch (taus[i.1]'hiτ) (List.getElem_mem hiτ)).choose_spec
    refine ⟨batch, ?_, ?_, ?_⟩
    · intro i j hne
      have hiτ : i.1 < taus.length := by omega
      have hjτ : j.1 < taus.length := by omega
      have hτ_ne : taus[i.1]'hiτ ≠ taus[j.1]'hjτ := by
        intro hEq
        have hnodup := listExtend_nodup tr.seg stepLen
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hEq))
      have hdisj := disjoint_cyl_of_ne_listExtend (List.getElem_mem hiτ) (List.getElem_mem hjτ) hτ_ne
      have hpi := (hbatch_spec i).1
      have hpj := (hbatch_spec j).1
      simpa [patchCyl, hpi, hpj] using hdisj
    · intro i
      have hs := hbatch_spec i
      exact ⟨hs.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
    · intro _ x hx
      obtain ⟨τ, hτ_mem, hxτ⟩ := exists_mem_listExtend_of_mem_cyl (N := stepLen) hx
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hτ_mem
      have hkb : k < batch.length := by rw [hbatch_len]; exact hk
      have hs := hbatch_spec ⟨k, hkb⟩
      refine ⟨⟨k, hkb⟩, ?_, hs.2.1, hs.2.2.1⟩
      change x ∈ cylOfList (batch[k]).seg
      rw [hs.1, hget]
      exact hxτ
  · refine ⟨[], fun i => (Nat.not_lt_zero _ i.2).elim,
      fun i => (Nat.not_lt_zero _ i.2).elim, fun hg => (hgood hg).elim⟩

private lemma patchDplus_sub_union_of_mem {P : Patch} {L : List Patch} (h : P ∈ L) :
    patchDplus P ⊆ unionPatchDplus L := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
  intro p hp
  exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hget ▸ hp⟩

private structure StageRec where
  all : List Patch
  h0 : P₀ ∈ all
  h1 : P₁ ∈ all

private def stageRec : ℕ → StageRec
  | 0 => ⟨[P₀, P₁], by simp, by simp⟩
  | t + 1 =>
    let prev := stageRec t
    let batch := (stage_batch_exists t (unionPatchDplus prev.all) (isClosed_unionPatchDplus _)
      (patchDplus_sub_union_of_mem prev.h0) (patchDplus_sub_union_of_mem prev.h1)).choose
    ⟨prev.all ++ batch, List.mem_append_left _ prev.h0, List.mem_append_left _ prev.h1⟩

private lemma exists_stage_seq :
    ∃ (sa ad : ℕ → List Patch),
      sa 0 = [P₀, P₁] ∧
      (∀ t, sa (t + 1) = sa t ++ ad t) ∧
      (∀ t,
        (∀ (i j : Fin (ad t).length), i ≠ j →
          Disjoint (patchCyl (ad t)[i.1]) (patchCyl (ad t)[j.1])) ∧
        (∀ (i : Fin (ad t).length),
          2 * t + 2 ≤ ((ad t)[i.1]).seg.length ∧
          ((ad t)[i.1]).hi - ((ad t)[i.1]).lo < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
          Disjoint (patchCyl (ad t)[i.1] ×ˢ Set.Icc ((ad t)[i.1]).lo ((ad t)[i.1]).hi)
            (unionPatchDplus (sa t)) ∧
          ((patchCyl (ad t)[i.1] ×ˢ Set.Icc ((ad t)[i.1]).lo ((ad t)[i.1]).hi ⊆ U_open) ∨
           (patchCyl (ad t)[i.1] ×ˢ Set.Icc ((ad t)[i.1]).lo ((ad t)[i.1]).hi ⊆ V_open))) ∧
        ((∀ x ∈ cylOfList (tripletSeq t).seg,
            ∃ c d : ℝ, ((tripletSeq t).r : ℝ) < c ∧ c < d ∧ d < ((tripletSeq t).s : ℝ) ∧
              Disjoint ({x} ×ˢ Set.Icc c d) (unionPatchDplus (sa t))) →
          ∀ x ∈ cylOfList (tripletSeq t).seg,
            ∃ i : Fin (ad t).length, x ∈ patchCyl (ad t)[i.1] ∧
              ((tripletSeq t).r : ℝ) < ((ad t)[i.1]).lo ∧ ((ad t)[i.1]).hi < ((tripletSeq t).s : ℝ))) := by
  let ad : ℕ → List Patch := fun t =>
    (stage_batch_exists t (unionPatchDplus (stageRec t).all) (isClosed_unionPatchDplus _)
      (patchDplus_sub_union_of_mem (stageRec t).h0)
      (patchDplus_sub_union_of_mem (stageRec t).h1)).choose
  refine ⟨fun t => (stageRec t).all, ad, rfl, fun t => rfl, fun t => ?_⟩
  exact (stage_batch_exists t (unionPatchDplus (stageRec t).all) (isClosed_unionPatchDplus _)
    (patchDplus_sub_union_of_mem (stageRec t).h0)
    (patchDplus_sub_union_of_mem (stageRec t).h1)).choose_spec

def stageAll : ℕ → List Patch := exists_stage_seq.choose

def addedAt : ℕ → List Patch := exists_stage_seq.choose_spec.choose

lemma stageAll_zero : stageAll 0 = [P₀, P₁] := exists_stage_seq.choose_spec.choose_spec.1

lemma stageAll_succ (t : ℕ) : stageAll (t + 1) = stageAll t ++ addedAt t :=
  exists_stage_seq.choose_spec.choose_spec.2.1 t

lemma addedAt_spec (t : ℕ) :
    (∀ (i j : Fin (addedAt t).length), i ≠ j →
      Disjoint (patchCyl (addedAt t)[i.1]) (patchCyl (addedAt t)[j.1])) ∧
    (∀ (i : Fin (addedAt t).length),
      2 * t + 2 ≤ ((addedAt t)[i.1]).seg.length ∧
      ((addedAt t)[i.1]).hi - ((addedAt t)[i.1]).lo < ((2 : ℝ)⁻¹) ^ (t + 4) ∧
      Disjoint (patchCyl (addedAt t)[i.1] ×ˢ Set.Icc ((addedAt t)[i.1]).lo ((addedAt t)[i.1]).hi)
        (unionPatchDplus (stageAll t)) ∧
      ((patchCyl (addedAt t)[i.1] ×ˢ Set.Icc ((addedAt t)[i.1]).lo ((addedAt t)[i.1]).hi ⊆ U_open) ∨
       (patchCyl (addedAt t)[i.1] ×ˢ Set.Icc ((addedAt t)[i.1]).lo ((addedAt t)[i.1]).hi ⊆ V_open))) ∧
    ((∀ x ∈ cylOfList (tripletSeq t).seg,
        ∃ c d : ℝ, ((tripletSeq t).r : ℝ) < c ∧ c < d ∧ d < ((tripletSeq t).s : ℝ) ∧
          Disjoint ({x} ×ˢ Set.Icc c d) (unionPatchDplus (stageAll t))) →
      ∀ x ∈ cylOfList (tripletSeq t).seg,
        ∃ i : Fin (addedAt t).length, x ∈ patchCyl (addedAt t)[i.1] ∧
          ((tripletSeq t).r : ℝ) < ((addedAt t)[i.1]).lo ∧ ((addedAt t)[i.1]).hi < ((tripletSeq t).s : ℝ)) :=
  exists_stage_seq.choose_spec.choose_spec.2.2 t

abbrev PIdx := Fin 2 ⊕ Σ t : ℕ, Fin (addedAt t).length

def getPatch : PIdx → Patch
  | Sum.inl ⟨0, _⟩ => P₀
  | Sum.inl ⟨1, _⟩ => P₁
  | Sum.inr ⟨t, k⟩ => (addedAt t)[k.1]

lemma mem_stageAll_iff (t : ℕ) (P : Patch) :
    P ∈ stageAll t ↔ P = P₀ ∨ P = P₁ ∨ ∃ s < t, P ∈ addedAt s := by
  induction t with
  | zero => simp [stageAll_zero]
  | succ t ih =>
    rw [stageAll_succ, List.mem_append, ih]
    constructor
    · rintro ((rfl | rfl | ⟨s, hs, hP⟩) | hP)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨s, Nat.lt_succ_of_lt hs, hP⟩)
      · exact Or.inr (Or.inr ⟨t, Nat.lt_succ_self t, hP⟩)
    · rintro (rfl | rfl | ⟨s, hs, hP⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · by_cases hst : s < t
        · exact Or.inl (Or.inr (Or.inr ⟨s, hst, hP⟩))
        · have heq : s = t := by omega
          subst heq
          exact Or.inr hP

lemma patchDplus_sub_union_stageAll {P : Patch} {t : ℕ} (hP : P ∈ stageAll t) :
    patchDplus P ⊆ unionPatchDplus (stageAll t) := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hP
  intro p hp
  exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hget ▸ hp⟩

lemma getPatch_disjoint {i j : PIdx} (hne : i ≠ j) :
    Disjoint (patchDplus (getPatch i)) (patchDplus (getPatch j)) := by
  rcases i with ⟨i0, hi0⟩ | ⟨t1, k1⟩ <;> rcases j with ⟨j0, hj0⟩ | ⟨t2, k2⟩
  · have hi : i0 = 0 ∨ i0 = 1 := by omega
    have hj : j0 = 0 ∨ j0 = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · refine Set.disjoint_left.mpr fun p h0 h1 => ?_
      have b0 := (patchDplus_sub_box P₀ h0).2
      have b1 := (patchDplus_sub_box P₁ h1).2
      dsimp only [P₀, P₁] at b0 b1; linarith [b0.2, b1.1]
    · refine Set.disjoint_left.mpr fun p h1 h0 => ?_
      have b0 := (patchDplus_sub_box P₀ h0).2
      have b1 := (patchDplus_sub_box P₁ h1).2
      dsimp only [P₀, P₁] at b0 b1; linarith [b0.2, b1.1]
    · exact (hne rfl).elim
  · have hmem : getPatch (Sum.inl ⟨i0, hi0⟩) ∈ stageAll t2 := by
      rw [mem_stageAll_iff]
      have hi : i0 = 0 ∨ i0 = 1 := by omega
      rcases hi with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    have hdisj := ((addedAt_spec t2).2.1 k2).2.2.1
    exact hdisj.symm.mono (patchDplus_sub_union_stageAll hmem)
      ((patchDplus_sub_box _).trans (Set.prod_mono_right Set.Ioo_subset_Icc_self))
  · have hmem : getPatch (Sum.inl ⟨j0, hj0⟩) ∈ stageAll t1 := by
      rw [mem_stageAll_iff]
      have hj : j0 = 0 ∨ j0 = 1 := by omega
      rcases hj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
    have hdisj := ((addedAt_spec t1).2.1 k1).2.2.1
    exact hdisj.mono ((patchDplus_sub_box _).trans (Set.prod_mono_right Set.Ioo_subset_Icc_self))
      (patchDplus_sub_union_stageAll hmem)
  · rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
    · have hmem : getPatch (Sum.inr ⟨t1, k1⟩) ∈ stageAll t2 := by
        rw [mem_stageAll_iff]
        exact Or.inr (Or.inr ⟨t1, hlt, List.getElem_mem k1.2⟩)
      have hdisj := ((addedAt_spec t2).2.1 k2).2.2.1
      exact hdisj.symm.mono (patchDplus_sub_union_stageAll hmem)
        ((patchDplus_sub_box _).trans (Set.prod_mono_right Set.Ioo_subset_Icc_self))
    · have hk : k1 ≠ k2 := fun h => hne (by subst h; rfl)
      have hdisj := (addedAt_spec t1).1 k1 k2 hk
      refine Set.disjoint_left.mpr fun p h1 h2 =>
        Set.disjoint_left.mp hdisj h1.1 h2.1
    · have hmem : getPatch (Sum.inr ⟨t2, k2⟩) ∈ stageAll t1 := by
        rw [mem_stageAll_iff]
        exact Or.inr (Or.inr ⟨t2, hgt, List.getElem_mem k2.2⟩)
      have hdisj := ((addedAt_spec t1).2.1 k1).2.2.1
      exact hdisj.mono ((patchDplus_sub_box _).trans (Set.prod_mono_right Set.Ioo_subset_Icc_self))
        (patchDplus_sub_union_stageAll hmem)

lemma getPatch_inr_side (t : ℕ) (k : Fin (addedAt t).length) :
    let P := getPatch (Sum.inr ⟨t, k⟩)
    (patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ U_open) ∨
    (patchCyl P ×ˢ Set.Icc P.lo P.hi ⊆ V_open) :=
  ((addedAt_spec t).2.1 k).2.2.2

lemma getPatch_inr_finite_large (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    { p : Σ t : ℕ, Fin (addedAt t).length |
      (getPatch (Sum.inr p)).seg.length < N ∨
      ε ≤ (getPatch (Sum.inr p)).hi - (getPatch (Sum.inr p)).lo }.Finite := by
  obtain ⟨S, hS⟩ := exists_nat_gt (1 / ε)
  let T := max N (S + 1)
  have hsub : { p : Σ t : ℕ, Fin (addedAt t).length |
      (getPatch (Sum.inr p)).seg.length < N ∨
      ε ≤ (getPatch (Sum.inr p)).hi - (getPatch (Sum.inr p)).lo } ⊆
      ⋃ t : Fin T, (fun k : Fin (addedAt t.1).length => (⟨t.1, k⟩ : Σ s : ℕ, Fin (addedAt s).length)) '' Set.univ := by
    rintro ⟨t, k⟩ hbig
    by_cases ht : t < T
    · exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, k, Set.mem_univ _, rfl⟩
    · have ht_ge : T ≤ t := le_of_not_gt ht
      have hsp := (addedAt_spec t).2.1 k
      have h1 : N ≤ (getPatch (Sum.inr ⟨t, k⟩)).seg.length := by
        have hlen := hsp.1
        change 2 * t + 2 ≤ (getPatch (Sum.inr ⟨t, k⟩)).seg.length at hlen
        omega
      have h2 : (getPatch (Sum.inr ⟨t, k⟩)).hi - (getPatch (Sum.inr ⟨t, k⟩)).lo < ε := by
        have hS_le : (S : ℝ) ≤ (2 : ℝ) ^ (t + 4) := by
          have : S ≤ 2 ^ S := Nat.le_of_lt Nat.lt_two_pow_self
          exact_mod_cast le_trans this (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (t + 4) := by positivity
        have hpow : ((2 : ℝ)⁻¹) ^ (t + 4) < ε := by
          rw [inv_pow, inv_lt_comm₀ hpos hε]
          have : 1 / ε < (2 : ℝ) ^ (t + 4) := lt_of_lt_of_le hS hS_le
          simpa [one_div] using this
        exact lt_trans hsp.2.1 hpow
      rcases hbig with hlt | hle <;> linarith
  exact (Set.finite_iUnion fun t : Fin T => Set.finite_univ.image _).subset hsub

/-! ### The core space `X_core`, its `G_δ`, density, and fiber-density properties -/

def X_core : Set (Cant × ℝ) :=
  (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) \
    ⋃ i : PIdx, (patchDplus (getPatch i) \ patchS (getPatch i))

lemma X_core_sub_strip : X_core ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset

lemma isGδ_X_core : IsGδ X_core := by
  have heq : X_core = (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∩
      ⋂ i : PIdx, (patchDplus (getPatch i) \ patchS (getPatch i))ᶜ := by
    ext p
    simp only [X_core, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    push Not
    rfl
  rw [heq]
  have hcl : IsClosed (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 : Set (Cant × ℝ)) :=
    isClosed_univ.prod isClosed_Icc
  exact hcl.isGδ.inter (IsGδ.iInter fun i => isGδ_compl_patchDplus_diff_S (getPatch i))

lemma patchD_disjoint_X_core (i : PIdx) : Disjoint (patchD (getPatch i)) X_core := by
  refine Set.disjoint_left.mpr fun p hD hX => ?_
  have hnot : p ∉ patchS (getPatch i) := Set.disjoint_left.mp (patchD_disjoint_S _) hD
  exact hX.2 (Set.mem_iUnion.mpr ⟨i, patchD_sub_Dplus _ hD, hnot⟩)

lemma patchS_sub_X_core (i : PIdx) : patchS (getPatch i) ⊆ X_core := by
  intro p hp
  have hbox := patchDplus_sub_box (getPatch i) (patchS_sub_Dplus _ hp)
  refine ⟨⟨Set.mem_univ _, le_of_lt (lt_trans (getPatch i).hlo hbox.2.1),
    le_of_lt (lt_trans hbox.2.2 (getPatch i).hhi)⟩, ?_⟩
  intro hmem
  obtain ⟨j, hjDp, hjnotS⟩ := Set.mem_iUnion.mp hmem
  by_cases hij : i = j
  · subst hij; exact hjnotS hp
  · exact Set.disjoint_left.mp (getPatch_disjoint hij) (patchS_sub_Dplus _ hp) hjDp

lemma boundary_sub_X_core : (Set.univ ×ˢ ({0, 1} : Set ℝ)) ⊆ X_core := by
  rintro ⟨x, y⟩ ⟨_, hy⟩
  refine ⟨⟨Set.mem_univ _, ?_⟩, ?_⟩
  · rcases hy with rfl | rfl <;> constructor <;> norm_num
  · intro hmem
    obtain ⟨i, hiDp, _⟩ := Set.mem_iUnion.mp hmem
    have hbox := (patchDplus_sub_box (getPatch i) hiDp).2
    rcases hy with rfl | rfl
    · linarith [(getPatch i).hlo, hbox.1]
    · linarith [(getPatch i).hhi, hbox.2]

-- Density of X_core ∩ (Inf × [0, 1]) in Cant × [0, 1]
lemma dense_X_core_inf_in_strip :
    ∀ x : Cant, ∀ N : ℕ, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
      ∃ p ∈ X_core, isInf p.1 ∧ (∀ i < N, p.1 i = x i) ∧ p.2 ∈ Set.Ioo u v := by
  intro x N u v hu huv hv
  obtain ⟨q, _, hq_eq, hq_alt⟩ := exists_fin_in_cyl x N
  obtain ⟨z, hz_inf, hz_eq, _⟩ := exists_inf_in_cyl_parity q N true
  have hz_x : ∀ i < N, z i = x i := fun i hi => (hz_eq i hi).trans (hq_eq i hi)
  -- On fiber {z}, each patchDplus (getPatch i) has AT MOST ONE point!
  let bad : Set ℝ := { y : ℝ | ∃ i : PIdx, (z, y) ∈ patchDplus (getPatch i) }
  have hbad_cnt : bad.Countable := by
    have hsub : bad ⊆ Set.range (fun i : PIdx =>
        patchScale (getPatch i) (hVal (patchDrop (getPatch i) z))) := by
      rintro y ⟨i, hzi, hDp⟩
      refine ⟨i, ?_⟩
      have hz_inf' : isInf (patchDrop (getPatch i) z) := (isInf_patchDrop_iff _ z).mpr hz_inf
      rcases hDp with ⟨_, hy⟩ | ⟨hfin, _⟩
      · have hy' : patchUnscale (getPatch i) y = hVal (patchDrop (getPatch i) z) := hy
        dsimp only
        rw [← hy', patchScale_unscale]
      · exact (hz_inf' hfin).elim
    exact (Set.countable_range _).mono hsub
  have hIoo_unc : ¬ (Set.Ioo u v).Countable := by
    intro hc
    have hvol0 : MeasureTheory.volume (Set.Ioo u v) = 0 := hc.measure_zero _
    rw [Real.volume_Ioo] at hvol0
    have hpos : (0 : ENNReal) < ENNReal.ofReal (v - u) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    exact ne_of_gt hpos hvol0
  have hdiff_ne : (Set.Ioo u v \ bad).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hIoo_unc (hbad_cnt.mono h)
  obtain ⟨y, hyIoo, hynotbad⟩ := hdiff_ne
  refine ⟨(z, y), ⟨⟨Set.mem_univ _, le_trans hu (le_of_lt hyIoo.1),
    le_trans (le_of_lt hyIoo.2) hv⟩, ?_⟩, hz_inf, hz_x, hyIoo⟩
  intro hmem
  obtain ⟨i, hiDp, _⟩ := Set.mem_iUnion.mp hmem
  exact hynotbad ⟨i, hiDp⟩

-- Fiber measure bound for stageAll t on any fiber y
private lemma fiber_patchDplus_vol_le (P : Patch) (y : Cant) :
    MeasureTheory.volume { t : ℝ | (y, t) ∈ patchDplus P } ≤
      ENNReal.ofReal (2 * (P.hi - P.lo) * nextWeight (patchDrop P y)) := by
  by_cases hyP : y ∈ patchCyl P
  · by_cases hfin : isFin (patchDrop P y)
    · have hsub : { t : ℝ | (y, t) ∈ patchDplus P } ⊆
          Set.Icc (min (patchScale P (hVal (patchDrop P y) - nextWeight (patchDrop P y)))
                       (patchScale P (hVal (patchDrop P y) + nextWeight (patchDrop P y))))
                  (max (patchScale P (hVal (patchDrop P y) - nextWeight (patchDrop P y)))
                       (patchScale P (hVal (patchDrop P y) + nextWeight (patchDrop P y)))) := by
        intro t ⟨_, hDp⟩
        have h1 := Dplus_base_y_near_hVal hDp
        dsimp only [patchMap] at h1
        have ht : t = patchScale P (patchUnscale P t) := (patchScale_unscale P t).symm
        rw [ht]
        have hpos : 0 < P.hi - P.lo := sub_pos.mpr P.hlt
        have habs := abs_le.mp h1
        unfold patchScale
        split_ifs
        · constructor
          · exact le_trans (min_le_right _ _) (by nlinarith)
          · exact le_trans (by nlinarith) (le_max_left _ _)
        · constructor
          · exact le_trans (min_le_left _ _) (by nlinarith)
          · exact le_trans (by nlinarith) (le_max_right _ _)
      refine le_trans (MeasureTheory.measure_mono hsub) ?_
      rw [Real.volume_Icc]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : 0 < P.hi - P.lo := sub_pos.mpr P.hlt
      have hnw := nextWeight_nonneg (patchDrop P y)
      unfold patchScale
      split_ifs
      · rw [max_eq_left (by nlinarith), min_eq_right (by nlinarith)]; ring_nf; linarith
      · rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith)]; ring_nf; linarith
    · have hinf : isInf (patchDrop P y) := hfin
      have hsub : { t : ℝ | (y, t) ∈ patchDplus P } ⊆
          { patchScale P (hVal (patchDrop P y)) } := by
        intro t ⟨_, hDp⟩
        rcases hDp with ⟨_, ht⟩ | ⟨hf, _⟩
        · dsimp only [patchMap] at ht
          rw [Set.mem_singleton_iff, ← patchScale_unscale P t, ht]
        · exact (hinf hf).elim
      calc
        MeasureTheory.volume { t : ℝ | (y, t) ∈ patchDplus P }
            ≤ MeasureTheory.volume ({ patchScale P (hVal (patchDrop P y)) } : Set ℝ) :=
              MeasureTheory.measure_mono hsub
        _ = 0 := MeasureTheory.measure_singleton _
        _ ≤ _ := bot_le
  · have hemp : { t : ℝ | (y, t) ∈ patchDplus P } = ∅ := by
      ext t; simp [patchDplus, hyP]
    rw [hemp, MeasureTheory.measure_empty]
    exact bot_le

private lemma finite_large_nextWeight (P : Patch) {ε : ℝ} (hε : 0 < ε) :
    { y : Cant | ε ≤ nextWeight (patchDrop P y) }.Finite := by
  obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 1 ε hε
  let L := P.seg.length + M
  have hsub : { y : Cant | ε ≤ nextWeight (patchDrop P y) } ⊆
      (fun v : Fin L → Bool => fun n => if h : n < L then v ⟨n, h⟩ else alt n) '' Set.univ := by
    intro y hy
    change ε ≤ nextWeight (patchDrop P y) at hy
    have hfin : isFin (patchDrop P y) := by
      by_contra hnot
      have h0 : nextWeight (patchDrop P y) = 0 := by simp [nextWeight, hnot]
      linarith
    have hall : ∀ n ≥ M, (patchDrop P y) n = alt n := by
      intro n hn
      by_contra hne
      have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hne
      have hneF : hfin.toFinset.Nonempty := ⟨n, hmem⟩
      have hle : n ≤ hfin.toFinset.max' hneF := Finset.le_max' _ n hmem
      have hnw : nextWeight (patchDrop P y) = ((256 : ℝ)⁻¹) ^ (hfin.toFinset.max' hneF + 3) := by
        simp [nextWeight, hfin, hneF]
      have hpow : ((256 : ℝ)⁻¹) ^ (hfin.toFinset.max' hneF + 3) ≤ ((256 : ℝ)⁻¹) ^ (n + 3) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hlt := hM n hn
      linarith
    refine ⟨fun i => y i.1, Set.mem_univ _, ?_⟩
    ext n
    by_cases hn : n < L
    · simp [hn]
    · simp only [hn, ↓reduceDIte]
      have hge : M ≤ n - P.seg.length := by omega
      have h1 := hall (n - P.seg.length) hge
      unfold patchDrop at h1
      have h2 : n - P.seg.length + P.seg.length = n := by omega
      rw [h2] at h1
      rw [← alt_add_even P.heven (n - P.seg.length), h2] at h1
      exact h1.symm
  exact (Set.finite_univ.image _).subset hsub

private lemma fiber_vol_stageAll_le_of_small {T : ℕ} {y : Cant} {r s : ℝ} (hrs : r < s)
    (hsmall : ∀ i : Fin (stageAll T).length,
      nextWeight (patchDrop (stageAll T)[i.1] y) < (s - r) / (8 * (((stageAll T).length : ℝ) + 1))) :
    MeasureTheory.volume { z : ℝ | z ∈ Set.Ioo r s ∧ (y, z) ∈ unionPatchDplus (stageAll T) } ≤
      ENNReal.ofReal ((s - r) / 4) := by
  let L_T := stageAll T
  let eps_T : ℝ := (s - r) / (8 * ((L_T.length : ℝ) + 1))
  have hsub_L : { z : ℝ | z ∈ Set.Ioo r s ∧ (y, z) ∈ unionPatchDplus L_T } ⊆
      ⋃ i : Fin L_T.length, { z : ℝ | (y, z) ∈ patchDplus L_T[i.1] } := by
    intro z ⟨_, hz⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have h1 : MeasureTheory.volume { z : ℝ | z ∈ Set.Ioo r s ∧ (y, z) ∈ unionPatchDplus L_T } ≤
      ∑ i : Fin L_T.length, MeasureTheory.volume { z : ℝ | (y, z) ∈ patchDplus L_T[i.1] } :=
    le_trans (MeasureTheory.measure_mono hsub_L) (MeasureTheory.measure_iUnion_fintype_le _ _)
  have h2 : ∑ i : Fin L_T.length, MeasureTheory.volume { z : ℝ | (y, z) ∈ patchDplus L_T[i.1] } ≤
      ∑ _i : Fin L_T.length, ENNReal.ofReal (2 * eps_T) := by
    refine Finset.sum_le_sum fun i _ => le_trans (fiber_patchDplus_vol_le L_T[i.1] y) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hlt_eps : nextWeight (patchDrop L_T[i.1] y) < eps_T := hsmall i
    have hlen1 : L_T[i.1].hi - L_T[i.1].lo ≤ 1 := by linarith [L_T[i.1].hlo, L_T[i.1].hhi]
    have hnw := nextWeight_nonneg (patchDrop L_T[i.1] y)
    nlinarith
  have h3 : (∑ _i : Fin L_T.length, ENNReal.ofReal (2 * eps_T)) =
      ENNReal.ofReal ((L_T.length : ℝ) * (2 * eps_T)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have h4 : (L_T.length : ℝ) * (2 * eps_T) ≤ (s - r) / 4 := by
    have hsr : 0 < s - r := sub_pos.mpr hrs
    have hL : (0 : ℝ) < (L_T.length : ℝ) + 1 := by positivity
    have heq : (L_T.length : ℝ) * (2 * ((s - r) / (8 * ((L_T.length : ℝ) + 1)))) =
        (s - r) / 4 * ((L_T.length : ℝ) / ((L_T.length : ℝ) + 1)) := by
      field_simp [hL.ne']; ring
    change (L_T.length : ℝ) * (2 * ((s - r) / (8 * ((L_T.length : ℝ) + 1)))) ≤ (s - r) / 4
    rw [heq]
    have hfrac : (L_T.length : ℝ) / ((L_T.length : ℝ) + 1) ≤ 1 := (div_le_one hL).mpr (by linarith)
    nlinarith
  exact le_trans h1 (le_trans h2 (h3 ▸ ENNReal.ofReal_le_ofReal h4))

private lemma fiber_vol_tail_le {T t : ℕ} {y : Cant} {r s : ℝ}
    (htail : ((2 : ℝ)⁻¹) ^ (T + 3) < (s - r) / 4) :
    MeasureTheory.volume (⋃ j ∈ Finset.Ico T t, { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) }) ≤
      ENNReal.ofReal ((s - r) / 4) := by
  have hstep : ∀ j ∈ Finset.Ico T t,
      MeasureTheory.volume { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) } ≤
        ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (j + 4)) := by
    intro j _
    by_cases hex : ∃ k : Fin (addedAt j).length, y ∈ patchCyl (addedAt j)[k.1]
    · obtain ⟨k, hk⟩ := hex
      have hsub_k : { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) } ⊆
          Set.Ioo ((addedAt j)[k.1]).lo ((addedAt j)[k.1]).hi := by
        intro z hz
        obtain ⟨k', hk'⟩ := Set.mem_iUnion.mp hz
        have hkk : k' = k := by
          by_contra hne
          exact Set.disjoint_left.mp ((addedAt_spec j).1 k' k hne) hk'.1 hk
        subst hkk
        exact (patchDplus_sub_box _ hk').2
      refine le_trans (MeasureTheory.measure_mono hsub_k) ?_
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal (le_of_lt ((addedAt_spec j).2.1 k).2.1)
    · push Not at hex
      have hemp : { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) } = ∅ := by
        ext z; simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
        exact hex k hk.1
      rw [hemp, MeasureTheory.measure_empty]
      exact bot_le
  have h1 := MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) (Finset.Ico T t)
    (fun j => { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) })
  have h2 := Finset.sum_le_sum hstep
  have h3 : (∑ j ∈ Finset.Ico T t, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (j + 4))) =
      ENNReal.ofReal (∑ j ∈ Finset.Ico T t, ((2 : ℝ)⁻¹) ^ (j + 4)) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
  have hgeom : ∑ j ∈ Finset.Ico T t, ((2 : ℝ)⁻¹) ^ (j + 4) ≤ ((2 : ℝ)⁻¹) ^ (T + 3) := by
    have hbij : ∑ j ∈ Finset.Ico T t, ((2 : ℝ)⁻¹) ^ (j + 4) =
        ((2 : ℝ)⁻¹) ^ (T + 4) * ∑ k ∈ Finset.range (t - T), ((2 : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - T) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega)
      · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
      · intro k hk
        exact ⟨T + k, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro j hj
        have := Finset.mem_Ico.mp hj
        have : j + 4 = (T + 4) + (j - T) := by omega
        rw [this, pow_add]
    rw [hbij]
    have hsum_le : ∑ k ∈ Finset.range (t - T), ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
      have hts := (summable_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)).sum_le_tsum
        (Finset.range (t - T)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1)] at hts
      linarith
    have hpow_eq : ((2 : ℝ)⁻¹) ^ (T + 4) * 2 = ((2 : ℝ)⁻¹) ^ (T + 3) := by
      rw [show T + 4 = (T + 3) + 1 by omega, pow_succ]; ring
    nlinarith [show (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (T + 4) by positivity]
  exact le_trans h1 (le_trans h2 (h3 ▸ ENNReal.ofReal_le_ofReal (by linarith)))

private lemma exists_gap_of_vol_lt {t : ℕ} {y : Cant} {r s : ℝ}
    (hvol_lt : MeasureTheory.volume ({ z : ℝ | (y, z) ∈ unionPatchDplus (stageAll t) } ∩ Set.Ioo r s) <
      ENNReal.ofReal (s - r)) :
    ∃ c d : ℝ, r < c ∧ c < d ∧ d < s ∧
      Disjoint ({y} ×ˢ Set.Icc c d) (unionPatchDplus (stageAll t)) := by
  let slice : Set ℝ := { z : ℝ | (y, z) ∈ unionPatchDplus (stageAll t) }
  have hslice_cl : IsClosed slice :=
    (isClosed_unionPatchDplus (stageAll t)).preimage (continuous_const.prodMk continuous_id)
  have hne_open : (Set.Ioo r s \ slice).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have h2 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) (Set.subset_inter h subset_rfl)
    rw [Real.volume_Ioo] at h2
    exact not_lt_of_ge h2 hvol_lt
  obtain ⟨z0, hz0_Ioo, hz0_not⟩ := hne_open
  have hop : IsOpen (Set.Ioo r s ∩ sliceᶜ) := isOpen_Ioo.inter hslice_cl.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hop z0 ⟨hz0_Ioo, hz0_not⟩
  refine ⟨z0 - δ / 2, z0 + δ / 2, ?_, by linarith, ?_, ?_⟩
  · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).1.1
  · exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).1.2
  · refine Set.disjoint_left.mpr fun ⟨y', z'⟩ ⟨hy', hz'⟩ hK => ?_
    rw [Set.mem_singleton_iff] at hy'
    subst hy'
    have hz_ball : z' ∈ Metric.ball z0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz'.1, hz'.2]
    exact (hball hz_ball).2 hK

-- Master fiber-density theorem: if no patchD with index Sum.inr hits {x} × (u, v),
-- AND on {x} × (u, v) every patchDplus hits at most finitely many points, contradiction!
lemma fiber_hits_added_patchD {x : Cant} {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hfin_all : ∀ i : PIdx, ({ z : ℝ | z ∈ Set.Ioo u v ∧ (x, z) ∈ patchDplus (getPatch i) }).Finite) :
    ∃ (t : ℕ) (k : Fin (addedAt t).length),
      (patchD (getPatch (Sum.inr ⟨t, k⟩)) ∩ ({x} ×ˢ Set.Ioo u v)).Nonempty := by
  by_contra hnone
  push Not at hnone
  obtain ⟨r, hur, hrv⟩ := exists_rat_btwn huv
  obtain ⟨s, hrs, hsv⟩ := exists_rat_btwn hrv
  have hr0 : 0 < (r : ℝ) := lt_trans hu hur
  have hs1 : (s : ℝ) < 1 := lt_trans hsv hv
  obtain ⟨T0, hT0⟩ := exists_nat_gt (4 / ((s : ℝ) - (r : ℝ)))
  let T := T0 + 1
  have htail_bound : ((2 : ℝ)⁻¹) ^ (T + 3) < ((s : ℝ) - (r : ℝ)) / 4 := by
    have hsr : 0 < (s : ℝ) - (r : ℝ) := sub_pos.mpr hrs
    have h1 : (T0 : ℝ) ≤ (2 : ℝ) ^ (T + 3) := by
      have : T0 ≤ 2 ^ T0 := Nat.le_of_lt Nat.lt_two_pow_self
      exact_mod_cast le_trans this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (T + 3) := by positivity
    rw [inv_pow]
    have h2 : 4 / ((s : ℝ) - (r : ℝ)) < (2 : ℝ) ^ (T + 3) := lt_of_lt_of_le hT0 h1
    rw [div_lt_iff₀ hsr] at h2
    rw [inv_lt_iff_one_lt_mul₀ hpos]
    linarith
  let eps_T : ℝ := ((s : ℝ) - (r : ℝ)) / (8 * (((stageAll T).length : ℝ) + 1))
  have heps_T : 0 < eps_T := by have : 0 < (s : ℝ) - (r : ℝ) := sub_pos.mpr hrs; positivity
  let F_bad : Set Cant := ⋃ i : Fin (stageAll T).length,
    { y : Cant | eps_T ≤ nextWeight (patchDrop (stageAll T)[i.1] y) }
  have hF_bad_fin : F_bad.Finite :=
    Set.finite_iUnion fun i => finite_large_nextWeight (stageAll T)[i.1] heps_T
  have hopen_avoid : IsOpen (F_bad \ {x})ᶜ := (hF_bad_fin.subset Set.sdiff_subset).isClosed.isOpen_compl
  obtain ⟨N0, hN0⟩ := mem_nhds_cant_cyl (hopen_avoid.mem_nhds (show x ∈ (F_bad \ {x})ᶜ by simp))
  let N := if N0 % 2 = 0 then N0 else N0 + 1
  have hN_even : N % 2 = 0 := by dsimp only [N]; split_ifs <;> omega
  have hN_ge : N0 ≤ N := by dsimp only [N]; split_ifs <;> omega
  let σ : List Bool := List.ofFn (fun i : Fin N => x i.1)
  have hσ_len : σ.length = N := by simp [σ]
  have hxσ : x ∈ cylOfList σ := fun i => by simp [σ]
  have hσ_avoid : ∀ y ∈ cylOfList σ, y ≠ x → y ∉ F_bad := by
    intro y hy hne hyF
    have hy0 : y ∈ { z : Cant | ∀ i < N0, z i = x i } := fun i hi => by
      have hiN : i < σ.length := by omega
      have := hy ⟨i, hiN⟩
      simpa [σ] using this
    exact hN0 hy0 ⟨hyF, hne⟩
  let tr : Triplet := ⟨σ, by omega, r, s, hr0, hrs, hs1⟩
  obtain ⟨t, htT, htr⟩ := tripletSeq_inf_often tr T
  have hgood_t : ∀ y ∈ cylOfList tr.seg,
      ∃ c d : ℝ, (tr.r : ℝ) < c ∧ c < d ∧ d < (tr.s : ℝ) ∧
        Disjoint ({y} ×ˢ Set.Icc c d) (unionPatchDplus (stageAll t)) := by
    intro y hy
    have hsub_u : { z : ℝ | (y, z) ∈ unionPatchDplus (stageAll t) } ∩ Set.Ioo (r : ℝ) (s : ℝ) ⊆
        { z : ℝ | z ∈ Set.Ioo (r : ℝ) (s : ℝ) ∧ (y, z) ∈ unionPatchDplus (stageAll T) } ∪
        ⋃ j ∈ Finset.Ico T t, { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) } := by
      intro z ⟨hz_sl, hz_Ioo⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz_sl
      have hmem := (mem_stageAll_iff t ((stageAll t)[k.1])).mp (List.getElem_mem k.2)
      rcases hmem with h0 | h1 | ⟨j, hjt, hjmem⟩
      · left; exact ⟨hz_Ioo, patchDplus_sub_union_stageAll ((mem_stageAll_iff T _).mpr (Or.inl h0)) hk⟩
      · left; exact ⟨hz_Ioo, patchDplus_sub_union_stageAll ((mem_stageAll_iff T _).mpr (Or.inr (Or.inl h1))) hk⟩
      · by_cases hjT : j < T
        · left; exact ⟨hz_Ioo, patchDplus_sub_union_stageAll
            ((mem_stageAll_iff T _).mpr (Or.inr (Or.inr ⟨j, hjT, hjmem⟩))) hk⟩
        · right
          refine Set.mem_biUnion (Finset.mem_Ico.mpr ⟨le_of_not_gt hjT, hjt⟩) ?_
          obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hjmem
          exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hget ▸ hk⟩
    have hvol1 : MeasureTheory.volume
        { z : ℝ | z ∈ Set.Ioo (r : ℝ) (s : ℝ) ∧ (y, z) ∈ unionPatchDplus (stageAll T) } ≤
        ENNReal.ofReal (((s : ℝ) - (r : ℝ)) / 4) := by
      by_cases hyx : y = x
      · subst hyx
        have hfin_T : ({ z : ℝ | z ∈ Set.Ioo (r : ℝ) (s : ℝ) ∧ (y, z) ∈ unionPatchDplus (stageAll T) }).Finite := by
          have hsub : { z : ℝ | z ∈ Set.Ioo (r : ℝ) (s : ℝ) ∧ (y, z) ∈ unionPatchDplus (stageAll T) } ⊆
              ⋃ i : Fin (stageAll T).length, { z : ℝ | z ∈ Set.Ioo u v ∧ (y, z) ∈ patchDplus (stageAll T)[i.1] } := by
            intro z ⟨hzI, hzU⟩
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hzU
            exact Set.mem_iUnion.mpr ⟨k, ⟨lt_trans hur hzI.1, lt_trans hzI.2 hsv⟩, hk⟩
          refine (Set.finite_iUnion fun k : Fin (stageAll T).length => ?_).subset hsub
          have hmem := (mem_stageAll_iff T (stageAll T)[k.1]).mp (List.getElem_mem k.2)
          rcases hmem with h0 | h1 | ⟨j, _, hjmem⟩
          · rw [h0]; exact hfin_all (Sum.inl 0)
          · rw [h1]; exact hfin_all (Sum.inl 1)
          · obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hjmem
            rw [← hget]; exact hfin_all (Sum.inr ⟨j, ⟨m, hm⟩⟩)
        rw [hfin_T.countable.measure_zero _]
        exact bot_le
      · refine fiber_vol_stageAll_le_of_small hrs fun i => ?_
        by_contra hge
        exact hσ_avoid y hy hyx (Set.mem_iUnion.mpr ⟨i, le_of_not_gt hge⟩)
    have hvol2 := fiber_vol_tail_le (T := T) (t := t) (y := y) htail_bound
    have hvol_lt : MeasureTheory.volume ({ z : ℝ | (y, z) ∈ unionPatchDplus (stageAll t) } ∩
        Set.Ioo (r : ℝ) (s : ℝ)) < ENNReal.ofReal ((s : ℝ) - (r : ℝ)) := by
      calc
        MeasureTheory.volume ({ z : ℝ | (y, z) ∈ unionPatchDplus (stageAll t) } ∩ Set.Ioo (r : ℝ) (s : ℝ))
            ≤ MeasureTheory.volume ({ z : ℝ | z ∈ Set.Ioo (r : ℝ) (s : ℝ) ∧ (y, z) ∈ unionPatchDplus (stageAll T) }) +
              MeasureTheory.volume (⋃ j ∈ Finset.Ico T t, { z : ℝ | (y, z) ∈ unionPatchDplus (addedAt j) }) :=
              le_trans (MeasureTheory.measure_mono hsub_u) (MeasureTheory.measure_union_le _ _)
        _ ≤ ENNReal.ofReal (((s : ℝ) - (r : ℝ)) / 4) + ENNReal.ofReal (((s : ℝ) - (r : ℝ)) / 4) := by
              exact add_le_add hvol1 hvol2
        _ = ENNReal.ofReal (((s : ℝ) - (r : ℝ)) / 2) := by
              rw [← ENNReal.ofReal_add (by linarith [hrs]) (by linarith [hrs])]; congr 1; ring
        _ < ENNReal.ofReal ((s : ℝ) - (r : ℝ)) :=
              (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr hrs)).mpr (by linarith [hrs])
    exact exists_gap_of_vol_lt hvol_lt
  have hcover := (addedAt_spec t).2.2 (by rw [htr]; exact hgood_t) x (by rw [htr]; exact hxσ)
  obtain ⟨k, hxk, hlo, hhi⟩ := hcover
  rw [htr] at hlo hhi
  obtain ⟨y_hit, hy_box, hy_D⟩ := patchD_hits_fiber hxk
  exact Set.not_nonempty_iff_eq_empty.mpr (hnone t k)
    ⟨(x, y_hit), hy_D, rfl, lt_trans hur (lt_trans hlo hy_box.1),
      lt_trans hy_box.2 (lt_trans hhi hsv)⟩

end

end BrownianBuriedPointsThinSeam
