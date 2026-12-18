import Conjectures.BrownianBuriedPoints.ThinSeam.Suslinian

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Enumeration of `isFin`, bump function, and hourglass radii -/

private lemma exists_qSeq : ∃ f : ℕ → Cant, (∀ j, isFin (f j)) ∧ ∀ x, isFin x → ∃ j, f j = x := by
  have : Nonempty { x : Cant // isFin x } := ⟨⟨alt, by simp [isFin, diffSet]⟩⟩
  have : Countable { x : Cant // isFin x } := countable_isFin.to_subtype
  obtain ⟨g, hg⟩ := exists_surjective_nat { x : Cant // isFin x }
  refine ⟨fun j => (g j).1, fun j => (g j).2, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hg ⟨x, hx⟩
  exact ⟨j, congrArg Subtype.val hj⟩

def qSeq : ℕ → Cant := exists_qSeq.choose

lemma qSeq_isFin (j : ℕ) : isFin (qSeq j) := exists_qSeq.choose_spec.1 j

lemma exists_qSeq_of_isFin {x : Cant} (hx : isFin x) : ∃ j : ℕ, qSeq j = x :=
  exists_qSeq.choose_spec.2 x hx

def epsW (j : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (j + 10)

lemma epsW_pos (j : ℕ) : 0 < epsW j := by unfold epsW; positivity

lemma summable_epsW : Summable epsW := by
  have h1 : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h2 : epsW = fun j : ℕ => ((2 : ℝ)⁻¹) ^ 10 * ((2 : ℝ)⁻¹) ^ j := by
    ext j; unfold epsW; rw [add_comm, pow_add]
  rw [h2]; exact h1.mul_left _

lemma tsum_epsW : ∑' j : ℕ, epsW j = ((2 : ℝ)⁻¹) ^ 9 := by
  have h1 : epsW = fun j : ℕ => ((2 : ℝ)⁻¹) ^ 10 * ((2 : ℝ)⁻¹) ^ j := by
    ext j; unfold epsW; rw [add_comm, pow_add]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_epsW_tail (M : ℕ) : ∑' j : ℕ, epsW (M + j) = ((2 : ℝ)⁻¹) ^ (M + 9) := by
  have h1 : (fun j : ℕ => epsW (M + j)) = fun j : ℕ => ((2 : ℝ)⁻¹) ^ (M + 10) * ((2 : ℝ)⁻¹) ^ j := by
    ext j; unfold epsW
    have : M + j + 10 = (M + 10) + j := by omega
    rw [this, pow_add]
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  have : ((2 : ℝ)⁻¹) ^ (M + 10) = ((2 : ℝ)⁻¹) ^ (M + 9) * (2 : ℝ)⁻¹ := by
    rw [show M + 10 = (M + 9) + 1 by omega, pow_succ]
  rw [this]; ring

def bump (a b t : ℝ) : ℝ :=
  max 0 (min (min (t - a) (b - t)) |t - (a + b) / 2|)

lemma continuous_bump (a b : ℝ) : Continuous (bump a b) := by
  unfold bump; fun_prop

lemma bump_nonneg (a b t : ℝ) : 0 ≤ bump a b t := le_max_left _ _

lemma bump_le_half (a b t : ℝ) (hab : a ≤ b) : bump a b t ≤ (b - a) / 2 := by
  unfold bump
  rw [max_le_iff]
  refine ⟨by linarith, le_trans (min_le_left _ _) ?_⟩
  rcases le_total (t - a) (b - t) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma bump_eq_zero_iff {a b t : ℝ} (_hab : a < b) :
    bump a b t = 0 ↔ t ≤ a ∨ b ≤ t ∨ t = (a + b) / 2 := by
  unfold bump
  rw [max_eq_left_iff, min_le_iff, min_le_iff]
  constructor
  · rintro ((h1 | h2) | h3)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith [abs_nonneg (t - (a + b) / 2), abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))]))
  · rintro (h1 | h2 | h3)
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by rw [h3, sub_self, abs_zero])

lemma abs_bump_sub_le (a b t₁ t₂ : ℝ) : |bump a b t₁ - bump a b t₂| ≤ |t₁ - t₂| := by
  have hmax : ∀ x y : ℝ, |max 0 x - max 0 y| ≤ |x - y| := by
    intro x y; rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ x₁ y₁ x₂ y₂ : ℝ, |min x₁ y₁ - min x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
    intro x₁ y₁ x₂ y₂
    rw [abs_le]
    have hx := abs_le.mp (le_max_left |x₁ - x₂| |y₁ - y₂|)
    have hy := abs_le.mp (le_max_right |x₁ - x₂| |y₁ - y₂|)
    constructor
    · rw [le_sub_iff_add_le, le_min_iff]
      exact ⟨by linarith [min_le_left x₂ y₂], by linarith [min_le_right x₂ y₂]⟩
    · rw [sub_le_iff_le_add, min_le_iff]
      rcases le_total x₂ y₂ with h | h
      · left; rw [min_eq_left h]; linarith
      · right; rw [min_eq_right h]; linarith
  refine le_trans (hmax _ _) (le_trans (hmin _ _ _ _) (max_le (le_trans (hmin _ _ _ _) (max_le ?_ ?_)) ?_))
  · have : (t₁ - a) - (t₂ - a) = t₁ - t₂ := by ring
    rw [this]
  · have : (b - t₁) - (b - t₂) = -(t₁ - t₂) := by ring
    rw [this, abs_neg]
  · refine le_trans (abs_abs_sub_abs_le _ _) ?_
    have : (t₁ - (a + b) / 2) - (t₂ - (a + b) / 2) = t₁ - t₂ := by ring
    rw [this]

def etaQ (q : Cant) (t : ℝ) : ℝ :=
  bump (y0Lo q) (y0Hi q) t + bump (y1Lo q) (y1Hi q) t

lemma continuous_etaQ (q : Cant) : Continuous (etaQ q) :=
  (continuous_bump _ _).add (continuous_bump _ _)

lemma etaQ_nonneg (q : Cant) (t : ℝ) : 0 ≤ etaQ q t := by
  exact add_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _)

private lemma y0Hi_sub_y0Lo_le (q : Cant) : y0Hi q - y0Lo q ≤ 1 / 5 := by
  unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := nextWeight_le_base q
  linarith

private lemma y1Hi_sub_y1Lo_le (q : Cant) : y1Hi q - y1Lo q ≤ 1 / 5 := by
  unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]
  have h1 := nextWeight_le_base q
  linarith

lemma etaQ_le_one (q : Cant) (t : ℝ) : etaQ q t ≤ 1 := by
  unfold etaQ
  have h0 : bump (y0Lo q) (y0Hi q) t ≤ 1 / 10 :=
    le_trans (bump_le_half _ _ t (y0Lo_le_y0Hi q)) (by linarith [y0Hi_sub_y0Lo_le q])
  have h1 : bump (y1Lo q) (y1Hi q) t ≤ 1 / 10 :=
    le_trans (bump_le_half _ _ t (y1Lo_le_y1Hi q)) (by linarith [y1Hi_sub_y1Lo_le q])
  linarith

lemma abs_etaQ_sub_le (q : Cant) (t₁ t₂ : ℝ) : |etaQ q t₁ - etaQ q t₂| ≤ 2 * |t₁ - t₂| := by
  unfold etaQ
  have heq : (bump (y0Lo q) (y0Hi q) t₁ + bump (y1Lo q) (y1Hi q) t₁) -
      (bump (y0Lo q) (y0Hi q) t₂ + bump (y1Lo q) (y1Hi q) t₂) =
      (bump (y0Lo q) (y0Hi q) t₁ - bump (y0Lo q) (y0Hi q) t₂) +
      (bump (y1Lo q) (y1Hi q) t₁ - bump (y1Lo q) (y1Hi q) t₂) := by ring
  rw [heq]
  linarith [abs_add_le (bump (y0Lo q) (y0Hi q) t₁ - bump (y0Lo q) (y0Hi q) t₂)
    (bump (y1Lo q) (y1Hi q) t₁ - bump (y1Lo q) (y1Hi q) t₂),
    abs_bump_sub_le (y0Lo q) (y0Hi q) t₁ t₂, abs_bump_sub_le (y1Lo q) (y1Hi q) t₁ t₂]

lemma y0_y1_bounds (q : Cant) :
    1 / 5 < y0Lo q ∧ y0Hi q < 2 / 5 ∧ 3 / 5 < y1Lo q ∧ y1Hi q < 4 / 5 := by
  have hbase : 1 / 3 ≤ hVal q - nextWeight q ∧ hVal q + nextWeight q ≤ 2 / 3 := by
    have h1 := abs_le.mp (abs_hVal_sub_half_le q)
    have h2 := nextWeight_le_base q
    constructor <;> linarith
  unfold y0Lo y0Hi y1Lo y1Hi patchScale P₀ P₁
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma etaQ_zero_of_outside {q : Cant} {t : ℝ} (h0 : t ≤ 1 / 5 ∨ 2 / 5 ≤ t)
    (h1 : t ≤ 3 / 5 ∨ 4 / 5 ≤ t) : etaQ q t = 0 := by
  have hb := y0_y1_bounds q
  unfold etaQ
  have hz0 : bump (y0Lo q) (y0Hi q) t = 0 := by
    unfold bump; rw [max_eq_left_iff, min_le_iff, min_le_iff]
    rcases h0 with h | h
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
  have hz1 : bump (y1Lo q) (y1Hi q) t = 0 := by
    unfold bump; rw [max_eq_left_iff, min_le_iff, min_le_iff]
    rcases h1 with h | h
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
  rw [hz0, hz1, add_zero]

lemma etaQ_eq_zero_iff_patchJ {q : Cant} (hq : isFin q) {t : ℝ}
    (hp : (q, t) ∈ patchDplus P₀ ∪ patchDplus P₁) :
    etaQ q t = 0 ↔ (q, t) ∈ patchJ P₀ ∪ patchJ P₁ := by
  have hnw : 0 < nextWeight q := nextWeight_pos_of_isFin hq
  have hlt0 : y0Lo q < y0Hi q := by
    unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  have hlt1 : y1Lo q < y1Hi q := by
    unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]; linarith
  have hmid0 : (y0Lo q + y0Hi q) / 2 = patchScale P₀ (hVal q) := by
    unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hmid1 : (y1Lo q + y1Hi q) / 2 = patchScale P₁ (hVal q) := by
    unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]; ring
  have hb := y0_y1_bounds q
  unfold etaQ
  rw [add_eq_zero_iff_of_nonneg (bump_nonneg _ _ _) (bump_nonneg _ _ _),
    bump_eq_zero_iff hlt0, bump_eq_zero_iff hlt1, hmid0, hmid1]
  have hdrop0 : patchDrop P₀ q = q := by ext n; simp [patchDrop, P₀]
  have hdrop1 : patchDrop P₁ q = q := by ext n; simp [patchDrop, P₁]
  have hp0_sc : ∀ u : ℝ, patchScale P₀ u = 1 / 5 + (1 / 5 : ℝ) * u := fun u => by
    unfold patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hp1_sc : ∀ u : ℝ, patchScale P₁ u = 4 / 5 - (1 / 5 : ℝ) * u := fun u => by
    unfold patchScale P₁; simp only [↓reduceIte]; ring
  rcases hp with h0 | h1
  · have ht_box := (patchDplus_sub_box P₀ h0).2
    dsimp only [P₀] at ht_box
    have hD_iff : (q, t) ∈ patchJ P₀ ↔ t = y0Lo q ∨ t = y0Hi q ∨ t = patchScale P₀ (hVal q) := by
      constructor
      · rintro (⟨_, hD⟩ | ⟨_, hS⟩)
        · rcases hD with ⟨hinf, _⟩ | ⟨_, heq | heq⟩
          · exact (hinf (by rw [show (patchMap P₀ (q, t)).1 = q from hdrop0]; exact hq)).elim
          · left; dsimp only [patchMap] at heq; rw [hdrop0] at heq
            unfold y0Lo; rw [← heq, patchScale_unscale]
          · right; left; dsimp only [patchMap] at heq; rw [hdrop0] at heq
            unfold y0Hi; rw [← heq, patchScale_unscale]
        · right; right; dsimp only [patchMap] at hS; have hs2 := hS.2; dsimp only at hs2; rw [hdrop0] at hs2
          rw [← hs2, patchScale_unscale]
      · rintro (rfl | rfl | rfl)
        · left; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inr ⟨by simpa [patchMap, hdrop0] using hq, Or.inl ?_⟩⟩
          change patchUnscale P₀ (y0Lo q) = hVal (patchDrop P₀ q) - nextWeight (patchDrop P₀ q)
          rw [hdrop0]; exact patchUnscale_scale P₀ _
        · left; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inr ⟨by simpa [patchMap, hdrop0] using hq, Or.inr ?_⟩⟩
          change patchUnscale P₀ (y0Hi q) = hVal (patchDrop P₀ q) + nextWeight (patchDrop P₀ q)
          rw [hdrop0]; exact patchUnscale_scale P₀ _
        · right; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, hdrop0] using hq, ?_⟩
          change patchUnscale P₀ (patchScale P₀ (hVal q)) = hVal (patchDrop P₀ q)
          rw [hdrop0]; exact patchUnscale_scale P₀ _
    have ht_not1 : (q, t) ∉ patchJ P₁ := fun h => by
      have hbox1 := (patchDplus_sub_box P₁ (by rcases h with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [P₁] at hbox1; linarith [ht_box.2, hbox1.1]
    have habs := abs_le.mp (Dplus_base_y_near_hVal h0.2)
    dsimp only [patchMap] at habs; rw [hdrop0] at habs
    have ht_Icc : y0Lo q ≤ t ∧ t ≤ y0Hi q := by
      have ht_sc : t = 1 / 5 + (1 / 5 : ℝ) * patchUnscale P₀ t := (patchScale_unscale P₀ t).symm.trans (hp0_sc _)
      have hlo_eq : y0Lo q = 1 / 5 + (1 / 5 : ℝ) * (hVal q - nextWeight q) := hp0_sc _
      have hhi_eq : y0Hi q = 1 / 5 + (1 / 5 : ℝ) * (hVal q + nextWeight q) := hp0_sc _
      constructor <;> linarith [habs.1, habs.2]
    constructor
    · rintro ⟨h0' | h0' | h0', _⟩
      · exact Or.inl (hD_iff.mpr (Or.inl (le_antisymm h0' ht_Icc.1)))
      · exact Or.inl (hD_iff.mpr (Or.inr (Or.inl (le_antisymm ht_Icc.2 h0'))))
      · exact Or.inl (hD_iff.mpr (Or.inr (Or.inr h0')))
    · intro hJ
      have hJ0 : (q, t) ∈ patchJ P₀ := hJ.resolve_right ht_not1
      refine ⟨?_, Or.inl (by linarith [ht_box.2, hb.2.2.1])⟩
      rcases hD_iff.mp hJ0 with rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr (Or.inl le_rfl)
      · exact Or.inr (Or.inr rfl)
  · have ht_box := (patchDplus_sub_box P₁ h1).2
    dsimp only [P₁] at ht_box
    have hD_iff : (q, t) ∈ patchJ P₁ ↔ t = y1Lo q ∨ t = y1Hi q ∨ t = patchScale P₁ (hVal q) := by
      constructor
      · rintro (⟨_, hD⟩ | ⟨_, hS⟩)
        · rcases hD with ⟨hinf, _⟩ | ⟨_, heq | heq⟩
          · exact (hinf (by rw [show (patchMap P₁ (q, t)).1 = q from hdrop1]; exact hq)).elim
          · right; left; dsimp only [patchMap] at heq; rw [hdrop1] at heq
            unfold y1Hi; rw [← heq, patchScale_unscale]
          · left; dsimp only [patchMap] at heq; rw [hdrop1] at heq
            unfold y1Lo; rw [← heq, patchScale_unscale]
        · right; right; dsimp only [patchMap] at hS; have hs2 := hS.2; dsimp only at hs2; rw [hdrop1] at hs2
          rw [← hs2, patchScale_unscale]
      · rintro (rfl | rfl | rfl)
        · left; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inr ⟨by simpa [patchMap, hdrop1] using hq, Or.inr ?_⟩⟩
          change patchUnscale P₁ (y1Lo q) = hVal (patchDrop P₁ q) + nextWeight (patchDrop P₁ q)
          rw [hdrop1]; exact patchUnscale_scale P₁ _
        · left; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inr ⟨by simpa [patchMap, hdrop1] using hq, Or.inl ?_⟩⟩
          change patchUnscale P₁ (y1Hi q) = hVal (patchDrop P₁ q) - nextWeight (patchDrop P₁ q)
          rw [hdrop1]; exact patchUnscale_scale P₁ _
        · right; refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, hdrop1] using hq, ?_⟩
          change patchUnscale P₁ (patchScale P₁ (hVal q)) = hVal (patchDrop P₁ q)
          rw [hdrop1]; exact patchUnscale_scale P₁ _
    have ht_not0 : (q, t) ∉ patchJ P₀ := fun h => by
      have hbox0 := (patchDplus_sub_box P₀ (by rcases h with a | a; exact patchD_sub_Dplus _ a; exact patchS_sub_Dplus _ a)).2
      dsimp only [P₀] at hbox0; linarith [ht_box.1, hbox0.2]
    have habs := abs_le.mp (Dplus_base_y_near_hVal h1.2)
    dsimp only [patchMap] at habs; rw [hdrop1] at habs
    have ht_Icc : y1Lo q ≤ t ∧ t ≤ y1Hi q := by
      have ht_sc : t = 4 / 5 - (1 / 5 : ℝ) * patchUnscale P₁ t := (patchScale_unscale P₁ t).symm.trans (hp1_sc _)
      have hlo_eq : y1Lo q = 4 / 5 - (1 / 5 : ℝ) * (hVal q + nextWeight q) := hp1_sc _
      have hhi_eq : y1Hi q = 4 / 5 - (1 / 5 : ℝ) * (hVal q - nextWeight q) := hp1_sc _
      constructor <;> linarith [habs.1, habs.2]
    constructor
    · rintro ⟨_, h1' | h1' | h1'⟩
      · exact Or.inr (hD_iff.mpr (Or.inl (le_antisymm h1' ht_Icc.1)))
      · exact Or.inr (hD_iff.mpr (Or.inr (Or.inl (le_antisymm ht_Icc.2 h1'))))
      · exact Or.inr (hD_iff.mpr (Or.inr (Or.inr h1')))
    · intro hJ
      have hJ1 : (q, t) ∈ patchJ P₁ := hJ.resolve_left ht_not0
      refine ⟨Or.inr (Or.inl (by linarith [ht_box.1, hb.2.1])), ?_⟩
      rcases hD_iff.mp hJ1 with rfl | rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inr (Or.inl le_rfl)
      · exact Or.inr (Or.inr rfl)

def rBase (x : Cant) : ℝ := 1 / 2 - (256 : ℝ)⁻¹ * cEmb x

lemma rBase_bounds (x : Cant) : 127 / 256 ≤ rBase x ∧ rBase x ≤ 1 / 2 := by
  unfold rBase
  have h1 := cEmb_nonneg x
  have h2 := cEmb_le_one x
  constructor <;> linarith

def shiftA (x : Cant) (t : ℝ) : ℝ :=
  ∑' j : ℕ, if cEmb (qSeq j) < cEmb x then epsW j * etaQ (qSeq j) t else 0

def shiftB (x : Cant) (t : ℝ) : ℝ :=
  ∑' j : ℕ, if cEmb (qSeq j) ≤ cEmb x then epsW j * etaQ (qSeq j) t else 0

lemma summable_shiftA_term (x : Cant) (t : ℝ) :
    Summable (fun j : ℕ => if cEmb (qSeq j) < cEmb x then epsW j * etaQ (qSeq j) t else 0) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_epsW
  · split_ifs
    · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    · exact le_rfl
  · split_ifs
    · exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _)
    · exact le_of_lt (epsW_pos j)

private lemma summable_shiftB_term (x : Cant) (t : ℝ) :
    Summable (fun j : ℕ => if cEmb (qSeq j) ≤ cEmb x then epsW j * etaQ (qSeq j) t else 0) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_epsW
  · split_ifs
    · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    · exact le_rfl
  · split_ifs
    · exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _)
    · exact le_of_lt (epsW_pos j)

lemma shiftA_nonneg (x : Cant) (t : ℝ) : 0 ≤ shiftA x t :=
  tsum_nonneg fun j => by
    split_ifs
    · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    · exact le_rfl

lemma shiftB_nonneg (x : Cant) (t : ℝ) : 0 ≤ shiftB x t :=
  tsum_nonneg fun j => by
    split_ifs
    · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    · exact le_rfl

lemma shiftB_le (x : Cant) (t : ℝ) : shiftB x t ≤ ((2 : ℝ)⁻¹) ^ 9 := by
  rw [← tsum_epsW]
  exact (summable_shiftB_term x t).tsum_le_tsum (fun j => by
    split_ifs
    · exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _)
    · exact le_of_lt (epsW_pos j)) summable_epsW

lemma shiftA_le_shiftB (x : Cant) (t : ℝ) : shiftA x t ≤ shiftB x t :=
  (summable_shiftA_term x t).tsum_le_tsum (fun j => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (le_of_lt h1)).elim
    · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    · exact le_rfl) (summable_shiftB_term x t)

def rA (x : Cant) (t : ℝ) : ℝ := rBase x - shiftA x t
def rB (x : Cant) (t : ℝ) : ℝ := rBase x - shiftB x t

lemma rA_bounds (x : Cant) (t : ℝ) : 1 / 4 < rA x t ∧ rA x t ≤ 1 / 2 := by
  have hb := rBase_bounds x
  have h1 := shiftA_nonneg x t
  have h2 := le_trans (shiftA_le_shiftB x t) (shiftB_le x t)
  unfold rA
  constructor <;> linarith

lemma rB_bounds (x : Cant) (t : ℝ) : 1 / 4 < rB x t ∧ rB x t ≤ 1 / 2 := by
  have hb := rBase_bounds x
  have h1 := shiftB_nonneg x t
  have h2 := shiftB_le x t
  unfold rB
  constructor <;> linarith

lemma rA_gt_rA_of_lt {x₁ x₂ : Cant} (hlt : cEmb x₁ < cEmb x₂) (t : ℝ) : rA x₂ t < rA x₁ t := by
  have hsh : shiftA x₁ t ≤ shiftA x₂ t :=
    (summable_shiftA_term x₁ t).tsum_le_tsum (fun j => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (lt_trans h1 hlt)).elim
      · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
      · exact le_rfl) (summable_shiftA_term x₂ t)
  unfold rA rBase
  linarith

lemma rB_gt_rB_of_lt {x₁ x₂ : Cant} (hlt : cEmb x₁ < cEmb x₂) (t : ℝ) : rB x₂ t < rB x₁ t := by
  have hsh : shiftB x₁ t ≤ shiftB x₂ t :=
    (summable_shiftB_term x₁ t).tsum_le_tsum (fun j => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (le_trans h1 (le_of_lt hlt))).elim
      · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
      · exact le_rfl) (summable_shiftB_term x₂ t)
  unfold rB rBase
  linarith

lemma rA_gt_rB_of_lt {x₁ x₂ : Cant} (hlt : cEmb x₁ < cEmb x₂) (t : ℝ) : rB x₂ t < rA x₁ t := by
  have hsh : shiftA x₁ t ≤ shiftB x₂ t :=
    (summable_shiftA_term x₁ t).tsum_le_tsum (fun j => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (le_of_lt (lt_trans h1 hlt))).elim
      · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
      · exact le_rfl) (summable_shiftB_term x₂ t)
  unfold rA rB rBase
  linarith

lemma rA_lt_rB_of_gt {x₁ x₂ : Cant} (hgt : cEmb x₂ < cEmb x₁) (t : ℝ) : rA x₁ t < rB x₂ t := by
  have hsh : shiftB x₂ t ≤ shiftA x₁ t :=
    (summable_shiftB_term x₂ t).tsum_le_tsum (fun j => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (lt_of_le_of_lt h1 hgt)).elim
      · exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
      · exact le_rfl) (summable_shiftA_term x₁ t)
  unfold rA rB rBase
  linarith

lemma rA_eq_rB_same_x_iff (x : Cant) (t : ℝ) :
    rA x t = rB x t ↔ (isFin x → etaQ x t = 0) := by
  have hdiff : shiftB x t - shiftA x t =
      ∑' j : ℕ, if qSeq j = x then epsW j * etaQ x t else 0 := by
    unfold shiftB shiftA
    rw [← (summable_shiftB_term x t).tsum_sub (summable_shiftA_term x t)]
    refine tsum_congr fun j => ?_
    by_cases hlt : cEmb (qSeq j) < cEmb x
    · have hle : cEmb (qSeq j) ≤ cEmb x := le_of_lt hlt
      have hne : qSeq j ≠ x := fun h => ne_of_lt hlt (congrArg cEmb h)
      simp [hlt, hle, hne]
    · by_cases heq : qSeq j = x
      · subst heq; simp
      · have hnle : ¬ cEmb (qSeq j) ≤ cEmb x := fun h => hlt (lt_of_le_of_ne h (fun hc => heq (cEmb_injective hc)))
        simp [hlt, hnle, heq]
  have hsum_eq : Summable (fun j : ℕ => if qSeq j = x then epsW j * etaQ x t else 0) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) summable_epsW
    · split_ifs; exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _); exact le_rfl
    · split_ifs; exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _); exact le_of_lt (epsW_pos j)
  constructor
  · intro heq hxf
    have h0 : shiftB x t - shiftA x t = 0 := by unfold rA rB at heq; linarith
    rw [hdiff] at h0
    obtain ⟨j, hj⟩ := exists_qSeq_of_isFin hxf
    have hle := hsum_eq.le_tsum j (fun k _ => by
      split_ifs; exact mul_nonneg (le_of_lt (epsW_pos k)) (etaQ_nonneg _ _); exact le_rfl)
    rw [h0] at hle
    simp only [hj, ↓reduceIte] at hle
    have hge : 0 ≤ epsW j * etaQ x t := mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _)
    have hmul0 : epsW j * etaQ x t = 0 := le_antisymm hle hge
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (epsW_pos j))
  · intro h
    have h0 : shiftB x t - shiftA x t = 0 := by
      rw [hdiff]
      refine (tsum_congr fun j => ?_).trans tsum_zero
      split_ifs with hj
      · subst hj; rw [h (qSeq_isFin j), mul_zero]
      · rfl
    unfold rA rB; linarith

/-! ### Polar embedding `polarUp`, `ΦA`, `ΦB` and their continuity / injectivity -/

def polarUp (r t : ℝ) : ℂ :=
  ⟨1 / 2 - r * Real.cos (Real.pi * t), r * Real.sin (Real.pi * t)⟩

lemma continuous_polarUp : Continuous (fun p : ℝ × ℝ => polarUp p.1 p.2) := by
  have hre : Continuous (fun p : ℝ × ℝ => 1 / 2 - p.1 * Real.cos (Real.pi * p.2)) :=
    continuous_const.sub (continuous_fst.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd)))
  have him : Continuous (fun p : ℝ × ℝ => p.1 * Real.sin (Real.pi * p.2)) :=
    continuous_fst.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have hc : Continuous (fun p : ℝ × ℝ =>
      ((1 / 2 - p.1 * Real.cos (Real.pi * p.2) : ℝ) : ℂ) +
      ((p.1 * Real.sin (Real.pi * p.2) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
  exact hc.congr fun ⟨r, t⟩ => by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; rfl
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]; rfl

lemma polarUp_inj {r₁ r₂ t₁ t₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : polarUp r₁ t₁ = polarUp r₂ t₂) : r₁ = r₂ ∧ t₁ = t₂ := by
  have hre : 1 / 2 - r₁ * Real.cos (Real.pi * t₁) = 1 / 2 - r₂ * Real.cos (Real.pi * t₂) :=
    congrArg Complex.re heq
  have him : r₁ * Real.sin (Real.pi * t₁) = r₂ * Real.sin (Real.pi * t₂) :=
    congrArg Complex.im heq
  have hc : r₁ * Real.cos (Real.pi * t₁) = r₂ * Real.cos (Real.pi * t₂) := by linarith
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * t₁)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * t₂)
    calc r₁ ^ 2 = (r₁ * Real.sin (Real.pi * t₁)) ^ 2 + (r₁ * Real.cos (Real.pi * t₁)) ^ 2 := by
           linear_combination -(r₁ ^ 2) * h1
      _ = (r₂ * Real.sin (Real.pi * t₂)) ^ 2 + (r₂ * Real.cos (Real.pi * t₂)) ^ 2 := by rw [him, hc]
      _ = r₂ ^ 2 := by linear_combination r₂ ^ 2 * h2
  have hr : r₁ = r₂ := by nlinarith
  subst hr
  have hcos : Real.cos (Real.pi * t₁) = Real.cos (Real.pi * t₂) :=
    mul_left_cancel₀ (ne_of_gt hr₁) hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem₁ : Real.pi * t₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
  have hmem₂ : Real.pi * t₂ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
  have hpt : Real.pi * t₁ = Real.pi * t₂ := Real.injOn_cos hmem₁ hmem₂ hcos
  exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hpi) hpt⟩

lemma polarUp_dist_le {r₁ r₂ t₁ t₂ : ℝ} (hr₂ : |r₂| ≤ 1) :
    dist (polarUp r₁ t₁) (polarUp r₂ t₂) ≤ 2 * |r₁ - r₂| + 2 * Real.pi * |t₁ - t₂| := by
  rw [Complex.dist_eq]
  have hre : (polarUp r₁ t₁ - polarUp r₂ t₂).re =
      -((r₁ - r₂) * Real.cos (Real.pi * t₁) + r₂ * (Real.cos (Real.pi * t₁) - Real.cos (Real.pi * t₂))) := by
    simp [polarUp]; ring
  have him : (polarUp r₁ t₁ - polarUp r₂ t₂).im =
      (r₁ - r₂) * Real.sin (Real.pi * t₁) + r₂ * (Real.sin (Real.pi * t₁) - Real.sin (Real.pi * t₂)) := by
    simp [polarUp]; ring
  have hcos_lip : |Real.cos (Real.pi * t₁) - Real.cos (Real.pi * t₂)| ≤ Real.pi * |t₁ - t₂| := by
    have h := Real.lipschitzWith_cos.dist_le_mul (Real.pi * t₁) (Real.pi * t₂)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
      abs_of_pos Real.pi_pos] at h
    exact h
  have hsin_lip : |Real.sin (Real.pi * t₁) - Real.sin (Real.pi * t₂)| ≤ Real.pi * |t₁ - t₂| := by
    have h := Real.lipschitzWith_sin.dist_le_mul (Real.pi * t₁) (Real.pi * t₂)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
      abs_of_pos Real.pi_pos] at h
    exact h
  have hnorm_le : ‖polarUp r₁ t₁ - polarUp r₂ t₂‖ ≤
      |(polarUp r₁ t₁ - polarUp r₂ t₂).re| + |(polarUp r₁ t₁ - polarUp r₂ t₂).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre_le : |(polarUp r₁ t₁ - polarUp r₂ t₂).re| ≤ |r₁ - r₂| + Real.pi * |t₁ - t₂| := by
    rw [hre, abs_neg]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right hr₂ (abs_nonneg _)) (by simpa using hcos_lip)
  have him_le : |(polarUp r₁ t₁ - polarUp r₂ t₂).im| ≤ |r₁ - r₂| + Real.pi * |t₁ - t₂| := by
    rw [him]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right hr₂ (abs_nonneg _)) (by simpa using hsin_lip)
  linarith

def ΦA (p : Strip) : ℂ := polarUp (rA p.1 p.2.1) p.2.1
def ΦB (p : Strip) : ℂ := polarUp (rB p.1 p.2.1) p.2.1

private lemma continuousOn_shiftA_term (j : ℕ) :
    ContinuousOn (fun p : Strip => if cEmb (qSeq j) < cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0)
      (U_strip ∪ P01_strip) := by
  intro p hp
  by_cases hne : p.1 ≠ qSeq j
  · have htr := lt_or_gt_of_ne (fun h => hne (cEmb_injective h))
    rcases htr with hlt | hgt
    · have hop : IsOpen { z : Strip | cEmb z.1 < cEmb (qSeq j) } :=
        isOpen_Iio.preimage (continuous_cEmb.comp continuous_fst)
      have hev : (fun z : Strip => if cEmb (qSeq j) < cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝 p]
          fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset (hop.mem_nhds hlt) fun z hz => ?_
        have hnot : ¬ cEmb (qSeq j) < cEmb z.1 := not_lt.mpr (le_of_lt hz)
        simp [hnot]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hop : IsOpen { z : Strip | cEmb (qSeq j) < cEmb z.1 } :=
        isOpen_Ioi.preimage (continuous_cEmb.comp continuous_fst)
      have hev : (fun z : Strip => if cEmb (qSeq j) < cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝 p]
          fun z => epsW j * etaQ (qSeq j) z.2.1 := by
        refine Filter.mem_of_superset (hop.mem_nhds hgt) fun z hz => ?_
        change cEmb (qSeq j) < cEmb z.1 at hz
        change (if cEmb (qSeq j) < cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) = epsW j * etaQ (qSeq j) z.2.1
        simp only [hz, ↓reduceIte]
      have hc : Continuous (fun z : Strip => epsW j * etaQ (qSeq j) z.2.1) :=
        continuous_const.mul ((continuous_etaQ _).comp (continuous_subtype_val.comp continuous_snd))
      exact (hc.continuousAt.congr hev.symm).continuousWithinAt
  · push Not at hne
    by_cases hη0 : etaQ (qSeq j) p.2.1 = 0
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hc : ContinuousAt (fun z : Strip => epsW j * etaQ (qSeq j) z.2.1) p :=
        (continuous_const.mul ((continuous_etaQ _).comp (continuous_subtype_val.comp continuous_snd))).continuousAt
      have hnhd := Metric.tendsto_nhds.mp hc ε hε
      refine Filter.mem_of_superset (nhdsWithin_le_nhds hnhd) fun z hz => ?_
      change dist (epsW j * etaQ (qSeq j) z.2.1) (epsW j * etaQ (qSeq j) p.2.1) < ε at hz
      change dist (if cEmb (qSeq j) < cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0)
        (if cEmb (qSeq j) < cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) < ε
      have hpval : (if cEmb (qSeq j) < cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) = 0 := by
        rw [hne]; simp
      rw [hpval, Real.dist_eq, sub_zero]
      rw [hη0, mul_zero, Real.dist_eq, sub_zero] at hz
      split_ifs
      · exact hz
      · rwa [abs_zero]
    · -- p.1 = qSeq j and etaQ (qSeq j) p.2.1 ≠ 0: so p.2.1 ∈ (y0Lo q, y0Hi q) ∪ (y1Lo q, y1Hi q)
      let q := qSeq j
      have hqf : isFin q := qSeq_isFin j
      have hlt0 : y0Lo q < y0Hi q := by
        unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [nextWeight_pos_of_isFin hqf]
      have hlt1 : y1Lo q < y1Hi q := by
        unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]; linarith [nextWeight_pos_of_isFin hqf]
      have hgap : p.2.1 ∈ Set.Ioo (y0Lo q) (y0Hi q) ∨ p.2.1 ∈ Set.Ioo (y1Lo q) (y1Hi q) := by
        by_contra hnot
        push Not at hnot
        have hz0 : bump (y0Lo q) (y0Hi q) p.2.1 = 0 := by
          rw [bump_eq_zero_iff hlt0]
          by_cases h : p.2.1 ≤ y0Lo q
          · exact Or.inl h
          · exact Or.inr (Or.inl (by by_contra hlt; exact hnot.1 ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩))
        have hz1 : bump (y1Lo q) (y1Hi q) p.2.1 = 0 := by
          rw [bump_eq_zero_iff hlt1]
          by_cases h : p.2.1 ≤ y1Lo q
          · exact Or.inl h
          · exact Or.inr (Or.inl (by by_contra hlt; exact hnot.2 ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩))
        exact hη0 (by unfold etaQ; rw [hz0, hz1, add_zero])
      have hev_within : ∀ᶠ z in 𝓝[U_strip ∪ P01_strip] p, ¬ cEmb q < cEmb z.1 := by
        rcases hgap with h0 | h1
        · let δ := (y0Hi q - p.2.1) / 2
          have hδ : 0 < δ := half_pos (sub_pos.mpr h0.2)
          obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hqf (by positivity : 0 < 5 * δ)
          let W : Set Strip := { z : Strip | (∀ i < N, z.1 i = q i) ∧ |z.2.1 - p.2.1| < δ }
          have hW_op : IsOpen W :=
            ((isOpen_cyl q N).preimage continuous_fst).inter
              ((Metric.isOpen_ball (x := p.2.1) (ε := δ)).preimage (continuous_subtype_val.comp continuous_snd) |>
                fun h => by simpa [Metric.mem_ball, Real.dist_eq] using h)
          have hpW : p ∈ W := ⟨fun i _ => by rw [hne], by simp [hδ]⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hW_op.mem_nhds hpW)) ?_
          rintro z ⟨hzUP, hzW⟩ hgt
          have hne_z : z.1 ≠ q := fun h => ne_of_lt hgt (congrArg cEmb h).symm
          have hmem_D : (z.1, hVal z.1 - nextWeight z.1) ∈ Dplus_base := by
            by_cases hzf : isFin z.1
            · exact Or.inr ⟨hzf, le_rfl, by linarith [nextWeight_pos_of_isFin hzf]⟩
            · have h0' : nextWeight z.1 = 0 := by simp [nextWeight, hzf]
              rw [h0', sub_zero]; exact Or.inl ⟨hzf, rfl⟩
          have hd : |hVal z.1 - nextWeight z.1 - (hVal q + nextWeight q)| < 5 * δ := by
            rcases hnear _ hmem_D hzW.1 hne_z with ⟨_, h⟩ | ⟨hlt, _⟩
            · exact h
            · linarith
          have hy0 : y0Hi q - δ < y0Lo z.1 := by
            unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]
            linarith [(abs_lt.mp hd).1]
          have hzV : z ∈ V_strip := Or.inl (by
            change z.2.1 < y0Lo z.1
            have hzw2 : |z.2.1 - p.2.1| < δ := hzW.2
            dsimp only [δ] at hy0 hzw2
            linarith [(abs_lt.mp hzw2).2])
          rcases hzUP with hzU | hzP
          · exact Set.disjoint_left.mp U_strip_disj_V_strip hzU hzV
          · exact ((Set.ext_iff.mp U_union_V_strip z).mp (Or.inr hzV)) hzP
        · let δ := (p.2.1 - y1Lo q) / 2
          have hδ : 0 < δ := half_pos (sub_pos.mpr h1.1)
          obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hqf (by positivity : 0 < 5 * δ)
          let W : Set Strip := { z : Strip | (∀ i < N, z.1 i = q i) ∧ |z.2.1 - p.2.1| < δ }
          have hW_op : IsOpen W :=
            ((isOpen_cyl q N).preimage continuous_fst).inter
              ((Metric.isOpen_ball (x := p.2.1) (ε := δ)).preimage (continuous_subtype_val.comp continuous_snd) |>
                fun h => by simpa [Metric.mem_ball, Real.dist_eq] using h)
          have hpW : p ∈ W := ⟨fun i _ => by rw [hne], by simp [hδ]⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hW_op.mem_nhds hpW)) ?_
          rintro z ⟨hzUP, hzW⟩ hgt
          have hne_z : z.1 ≠ q := fun h => ne_of_lt hgt (congrArg cEmb h).symm
          have hmem_D : (z.1, hVal z.1 - nextWeight z.1) ∈ Dplus_base := by
            by_cases hzf : isFin z.1
            · exact Or.inr ⟨hzf, le_rfl, by linarith [nextWeight_pos_of_isFin hzf]⟩
            · have h0' : nextWeight z.1 = 0 := by simp [nextWeight, hzf]
              rw [h0', sub_zero]; exact Or.inl ⟨hzf, rfl⟩
          have hd : |hVal z.1 - nextWeight z.1 - (hVal q + nextWeight q)| < 5 * δ := by
            rcases hnear _ hmem_D hzW.1 hne_z with ⟨_, h⟩ | ⟨hlt, _⟩
            · exact h
            · linarith
          have hy1 : y1Hi z.1 < y1Lo q + δ := by
            unfold y1Hi y1Lo patchScale P₁; simp only [↓reduceIte]
            linarith [(abs_lt.mp hd).1]
          have hzV : z ∈ V_strip := Or.inr (by
            change y1Hi z.1 < z.2.1
            have hzw2 : |z.2.1 - p.2.1| < δ := hzW.2
            dsimp only [δ] at hy1 hzw2
            linarith [(abs_lt.mp hzw2).1])
          rcases hzUP with hzU | hzP
          · exact Set.disjoint_left.mp U_strip_disj_V_strip hzU hzV
          · exact ((Set.ext_iff.mp U_union_V_strip z).mp (Or.inr hzV)) hzP
      have hev0 : (fun z : Strip => if cEmb (qSeq j) < cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝[U_strip ∪ P01_strip] p]
          fun _ => (0 : ℝ) :=
        hev_within.mono fun z hz => by simp [q] at hz; simp [hz]
      have hp0 : (if cEmb (qSeq j) < cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) = 0 := by
        rw [hne]; simp
      exact continuousWithinAt_const.congr_of_eventuallyEq hev0 hp0

private lemma continuousOn_shiftB_term (j : ℕ) :
    ContinuousOn (fun p : Strip => if cEmb (qSeq j) ≤ cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0)
      (V_strip ∪ P01_strip) := by
  intro p hp
  by_cases hne : p.1 ≠ qSeq j
  · have htr := lt_or_gt_of_ne (fun h => hne (cEmb_injective h))
    rcases htr with hlt | hgt
    · have hop : IsOpen { z : Strip | cEmb z.1 < cEmb (qSeq j) } :=
        isOpen_Iio.preimage (continuous_cEmb.comp continuous_fst)
      have hev : (fun z : Strip => if cEmb (qSeq j) ≤ cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝 p]
          fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset (hop.mem_nhds hlt) fun z hz => ?_
        have hnot : ¬ cEmb (qSeq j) ≤ cEmb z.1 := not_le.mpr hz
        simp [hnot]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have hop : IsOpen { z : Strip | cEmb (qSeq j) < cEmb z.1 } :=
        isOpen_Ioi.preimage (continuous_cEmb.comp continuous_fst)
      have hev : (fun z : Strip => if cEmb (qSeq j) ≤ cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝 p]
          fun z => epsW j * etaQ (qSeq j) z.2.1 := by
        refine Filter.mem_of_superset (hop.mem_nhds hgt) fun z hz => ?_
        have hle : cEmb (qSeq j) ≤ cEmb z.1 := le_of_lt hz
        simp [hle]
      have hc : Continuous (fun z : Strip => epsW j * etaQ (qSeq j) z.2.1) :=
        continuous_const.mul ((continuous_etaQ _).comp (continuous_subtype_val.comp continuous_snd))
      exact (hc.continuousAt.congr hev.symm).continuousWithinAt
  · push Not at hne
    by_cases hη0 : etaQ (qSeq j) p.2.1 = 0
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hc : ContinuousAt (fun z : Strip => epsW j * etaQ (qSeq j) z.2.1) p :=
        (continuous_const.mul ((continuous_etaQ _).comp (continuous_subtype_val.comp continuous_snd))).continuousAt
      have hnhd := Metric.tendsto_nhds.mp hc ε hε
      refine Filter.mem_of_superset (nhdsWithin_le_nhds hnhd) fun z hz => ?_
      change dist (epsW j * etaQ (qSeq j) z.2.1) (epsW j * etaQ (qSeq j) p.2.1) < ε at hz
      change dist (if cEmb (qSeq j) ≤ cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0)
        (if cEmb (qSeq j) ≤ cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) < ε
      have hpval : (if cEmb (qSeq j) ≤ cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) = 0 := by
        rw [hne]; simp [hη0]
      rw [hpval, Real.dist_eq, sub_zero]
      rw [hη0, mul_zero, Real.dist_eq, sub_zero] at hz
      split_ifs
      · exact hz
      · rwa [abs_zero]
    · let q := qSeq j
      have hqf : isFin q := qSeq_isFin j
      have hlt0 : y0Lo q < y0Hi q := by
        unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]; linarith [nextWeight_pos_of_isFin hqf]
      have hlt1 : y1Lo q < y1Hi q := by
        unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]; linarith [nextWeight_pos_of_isFin hqf]
      have hgap : p.2.1 ∈ Set.Ioo (y0Lo q) (y0Hi q) ∨ p.2.1 ∈ Set.Ioo (y1Lo q) (y1Hi q) := by
        by_contra hnot
        push Not at hnot
        have hz0 : bump (y0Lo q) (y0Hi q) p.2.1 = 0 := by
          rw [bump_eq_zero_iff hlt0]
          by_cases h : p.2.1 ≤ y0Lo q
          · exact Or.inl h
          · exact Or.inr (Or.inl (by by_contra hlt; exact hnot.1 ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩))
        have hz1 : bump (y1Lo q) (y1Hi q) p.2.1 = 0 := by
          rw [bump_eq_zero_iff hlt1]
          by_cases h : p.2.1 ≤ y1Lo q
          · exact Or.inl h
          · exact Or.inr (Or.inl (by by_contra hlt; exact hnot.2 ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩))
        exact hη0 (by unfold etaQ; rw [hz0, hz1, add_zero])
      have hev_within : ∀ᶠ z in 𝓝[V_strip ∪ P01_strip] p, cEmb q ≤ cEmb z.1 := by
        rcases hgap with h0 | h1
        · let δ := (p.2.1 - y0Lo q) / 2
          have hδ : 0 < δ := half_pos (sub_pos.mpr h0.1)
          obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hqf (by positivity : 0 < 5 * δ)
          let W : Set Strip := { z : Strip | (∀ i < N, z.1 i = q i) ∧ |z.2.1 - p.2.1| < δ }
          have hW_op : IsOpen W :=
            ((isOpen_cyl q N).preimage continuous_fst).inter
              ((Metric.isOpen_ball (x := p.2.1) (ε := δ)).preimage (continuous_subtype_val.comp continuous_snd) |>
                fun h => by simpa [Metric.mem_ball, Real.dist_eq] using h)
          have hpW : p ∈ W := ⟨fun i _ => by rw [hne], by simp [hδ]⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hW_op.mem_nhds hpW)) ?_
          rintro z ⟨hzVP, hzW⟩
          by_contra hnotle
          have hlt : cEmb z.1 < cEmb q := lt_of_not_ge hnotle
          have hne_z : z.1 ≠ q := fun h => ne_of_lt hlt (congrArg cEmb h)
          have hmem_D : (z.1, hVal z.1 + nextWeight z.1) ∈ Dplus_base := by
            by_cases hzf : isFin z.1
            · exact Or.inr ⟨hzf, by linarith [nextWeight_pos_of_isFin hzf], le_rfl⟩
            · have h0' : nextWeight z.1 = 0 := by simp [nextWeight, hzf]
              rw [h0', add_zero]; exact Or.inl ⟨hzf, rfl⟩
          have hd : |hVal z.1 + nextWeight z.1 - (hVal q - nextWeight q)| < 5 * δ := by
            rcases hnear _ hmem_D hzW.1 hne_z with ⟨hgt, _⟩ | ⟨_, h⟩
            · linarith
            · exact h
          have hy0 : y0Hi z.1 < y0Lo q + δ := by
            unfold y0Hi y0Lo patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte]
            linarith [(abs_lt.mp hd).2]
          have hb_z := y0_y1_bounds z.1
          have hb_q := y0_y1_bounds q
          have hzU : z ∈ U_strip := by
            have hzw2 : |z.2.1 - p.2.1| < δ := hzW.2
            dsimp only [δ] at hy0 hzw2
            exact ⟨by change y0Hi z.1 < z.2.1; linarith [(abs_lt.mp hzw2).1],
              by change z.2.1 < y1Lo z.1; linarith [(abs_lt.mp hzw2).2, h0.2, hb_q.2.1, hb_z.2.2.1]⟩
          rcases hzVP with hzV | hzP
          · exact Set.disjoint_left.mp U_strip_disj_V_strip hzU hzV
          · exact ((Set.ext_iff.mp U_union_V_strip z).mp (Or.inl hzU)) hzP
        · let δ := (y1Hi q - p.2.1) / 2
          have hδ : 0 < δ := half_pos (sub_pos.mpr h1.2)
          obtain ⟨N, _, hnear⟩ := Dplus_near_of_isFin hqf (by positivity : 0 < 5 * δ)
          let W : Set Strip := { z : Strip | (∀ i < N, z.1 i = q i) ∧ |z.2.1 - p.2.1| < δ }
          have hW_op : IsOpen W :=
            ((isOpen_cyl q N).preimage continuous_fst).inter
              ((Metric.isOpen_ball (x := p.2.1) (ε := δ)).preimage (continuous_subtype_val.comp continuous_snd) |>
                fun h => by simpa [Metric.mem_ball, Real.dist_eq] using h)
          have hpW : p ∈ W := ⟨fun i _ => by rw [hne], by simp [hδ]⟩
          refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hW_op.mem_nhds hpW)) ?_
          rintro z ⟨hzVP, hzW⟩
          by_contra hnotle
          have hlt : cEmb z.1 < cEmb q := lt_of_not_ge hnotle
          have hne_z : z.1 ≠ q := fun h => ne_of_lt hlt (congrArg cEmb h)
          have hmem_D : (z.1, hVal z.1 + nextWeight z.1) ∈ Dplus_base := by
            by_cases hzf : isFin z.1
            · exact Or.inr ⟨hzf, by linarith [nextWeight_pos_of_isFin hzf], le_rfl⟩
            · have h0' : nextWeight z.1 = 0 := by simp [nextWeight, hzf]
              rw [h0', add_zero]; exact Or.inl ⟨hzf, rfl⟩
          have hd : |hVal z.1 + nextWeight z.1 - (hVal q - nextWeight q)| < 5 * δ := by
            rcases hnear _ hmem_D hzW.1 hne_z with ⟨hgt, _⟩ | ⟨_, h⟩
            · linarith
            · exact h
          have hy1 : y1Hi q - δ < y1Lo z.1 := by
            unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte]
            linarith [(abs_lt.mp hd).2]
          have hb_z := y0_y1_bounds z.1
          have hb_q := y0_y1_bounds q
          have hzU : z ∈ U_strip := by
            have hzw2 : |z.2.1 - p.2.1| < δ := hzW.2
            dsimp only [δ] at hy1 hzw2
            exact ⟨by change y0Hi z.1 < z.2.1; linarith [(abs_lt.mp hzw2).1, h1.1, hb_q.2.2.1, hb_z.2.1],
              by change z.2.1 < y1Lo z.1; linarith [(abs_lt.mp hzw2).2]⟩
          rcases hzVP with hzV | hzP
          · exact Set.disjoint_left.mp U_strip_disj_V_strip hzU hzV
          · exact ((Set.ext_iff.mp U_union_V_strip z).mp (Or.inl hzU)) hzP
      have hev1 : (fun z : Strip => if cEmb (qSeq j) ≤ cEmb z.1 then epsW j * etaQ (qSeq j) z.2.1 else 0) =ᶠ[𝓝[V_strip ∪ P01_strip] p]
          fun z => epsW j * etaQ (qSeq j) z.2.1 :=
        hev_within.mono fun z hz => by simp [q] at hz; simp [hz]
      have hp1 : (if cEmb (qSeq j) ≤ cEmb p.1 then epsW j * etaQ (qSeq j) p.2.1 else 0) =
          epsW j * etaQ (qSeq j) p.2.1 := by rw [hne]; simp
      have hc : Continuous (fun z : Strip => epsW j * etaQ (qSeq j) z.2.1) :=
        continuous_const.mul ((continuous_etaQ _).comp (continuous_subtype_val.comp continuous_snd))
      exact hc.continuousWithinAt.congr_of_eventuallyEq hev1 hp1

private lemma continuousOn_tsum_epsW {S : Set Strip} {f : ℕ → Strip → ℝ}
    (hf_cont : ∀ j, ContinuousOn (f j) S)
    (hf_nn : ∀ j z, 0 ≤ f j z)
    (hf_le : ∀ j z, f j z ≤ epsW j) :
    ContinuousOn (fun z : Strip => ∑' j : ℕ, f j z) S := by
  intro p hp
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ((2 : ℝ)⁻¹) ^ (M + 9) < ε / 4 := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith) (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨k, lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hk⟩
  have hsum_all : ∀ z, Summable (fun j => f j z) := fun z =>
    Summable.of_nonneg_of_le (fun j => hf_nn j z) (fun j => hf_le j z) summable_epsW
  have hhead_cont : ContinuousOn (fun z : Strip => ∑ j ∈ Finset.range M, f j z) S := by
    clear hM
    induction M with
    | zero => simpa using continuousOn_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hf_cont m)
  have hnhd := Metric.tendsto_nhds.mp (hhead_cont p hp) (ε / 2) (half_pos hε)
  refine hnhd.mono fun z hz => ?_
  change dist (∑ j ∈ Finset.range M, f j z) (∑ j ∈ Finset.range M, f j p) < ε / 2 at hz
  rw [Real.dist_eq] at hz ⊢
  have hsplit_z := ((hsum_all z).sum_add_tsum_nat_add M).symm
  have hsplit_p := ((hsum_all p).sum_add_tsum_nat_add M).symm
  have htail_eps : ∑' j : ℕ, epsW (j + M) = ((2 : ℝ)⁻¹) ^ (M + 9) := by
    rw [← tsum_epsW_tail M]
    exact tsum_congr fun j => by rw [Nat.add_comm]
  have htail_le : ∀ w, 0 ≤ ∑' j, f (j + M) w ∧ ∑' j, f (j + M) w ≤ ((2 : ℝ)⁻¹) ^ (M + 9) := fun w => by
    constructor
    · exact tsum_nonneg fun j => hf_nn (j + M) w
    · rw [← htail_eps]
      exact ((summable_nat_add_iff M).mpr (hsum_all w)).tsum_le_tsum (fun j => hf_le (j + M) w)
        ((summable_nat_add_iff M).mpr summable_epsW)
  have htz := htail_le z
  have htp := htail_le p
  rw [hsplit_z, hsplit_p]
  have h1 := abs_lt.mp hz
  rw [abs_lt]; constructor <;> linarith

lemma continuousOn_ΦA : ContinuousOn ΦA (U_strip ∪ P01_strip) := by
  have hsh : ContinuousOn (fun p : Strip => shiftA p.1 p.2.1) (U_strip ∪ P01_strip) :=
    continuousOn_tsum_epsW continuousOn_shiftA_term
      (fun j p => by split_ifs; exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _); exact le_rfl)
      (fun j p => by split_ifs; exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _); exact le_of_lt (epsW_pos j))
  have hrB : Continuous (fun p : Strip => rBase p.1) :=
    continuous_const.sub (continuous_const.mul (continuous_cEmb.comp continuous_fst))
  have hrA : ContinuousOn (fun p : Strip => rA p.1 p.2.1) (U_strip ∪ P01_strip) :=
    hrB.continuousOn.sub hsh
  have hprod : ContinuousOn (fun p : Strip => (rA p.1 p.2.1, p.2.1)) (U_strip ∪ P01_strip) :=
    hrA.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn
  have hcomp : ContinuousOn ((fun q : ℝ × ℝ => polarUp q.1 q.2) ∘ fun p : Strip => (rA p.1 p.2.1, p.2.1)) (U_strip ∪ P01_strip) :=
    continuous_polarUp.comp_continuousOn hprod
  exact hcomp

lemma continuousOn_ΦB : ContinuousOn ΦB (V_strip ∪ P01_strip) := by
  have hsh : ContinuousOn (fun p : Strip => shiftB p.1 p.2.1) (V_strip ∪ P01_strip) :=
    continuousOn_tsum_epsW continuousOn_shiftB_term
      (fun j p => by split_ifs; exact mul_nonneg (le_of_lt (epsW_pos j)) (etaQ_nonneg _ _); exact le_rfl)
      (fun j p => by split_ifs; exact mul_le_of_le_one_right (le_of_lt (epsW_pos j)) (etaQ_le_one _ _); exact le_of_lt (epsW_pos j))
  have hrB : Continuous (fun p : Strip => rBase p.1) :=
    continuous_const.sub (continuous_const.mul (continuous_cEmb.comp continuous_fst))
  have hrB' : ContinuousOn (fun p : Strip => rB p.1 p.2.1) (V_strip ∪ P01_strip) :=
    hrB.continuousOn.sub hsh
  have hprod : ContinuousOn (fun p : Strip => (rB p.1 p.2.1, p.2.1)) (V_strip ∪ P01_strip) :=
    hrB'.prodMk (continuous_subtype_val.comp continuous_snd).continuousOn
  have hcomp : ContinuousOn ((fun q : ℝ × ℝ => polarUp q.1 q.2) ∘ fun p : Strip => (rB p.1 p.2.1, p.2.1)) (V_strip ∪ P01_strip) :=
    continuous_polarUp.comp_continuousOn hprod
  exact hcomp

lemma ΦA_injective : Function.Injective ΦA := by
  intro p₁ p₂ heq
  obtain ⟨hr, ht⟩ := polarUp_inj (by linarith [(rA_bounds p₁.1 p₁.2.1).1])
    (by linarith [(rA_bounds p₂.1 p₂.2.1).1]) p₁.2.2 p₂.2.2 heq
  have hr' : rA p₁.1 p₁.2.1 = rA p₂.1 p₁.2.1 := by rw [← ht] at hr; exact hr
  have hx : p₁.1 = p₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun hc => hne (cEmb_injective hc)) with hlt | hgt
    · linarith [rA_gt_rA_of_lt hlt p₁.2.1]
    · linarith [rA_gt_rA_of_lt hgt p₁.2.1]
  exact stripVal_injective (Prod.ext hx ht)

lemma ΦB_injective : Function.Injective ΦB := by
  intro p₁ p₂ heq
  obtain ⟨hr, ht⟩ := polarUp_inj (by linarith [(rB_bounds p₁.1 p₁.2.1).1])
    (by linarith [(rB_bounds p₂.1 p₂.2.1).1]) p₁.2.2 p₂.2.2 heq
  have hr' : rB p₁.1 p₁.2.1 = rB p₂.1 p₁.2.1 := by rw [← ht] at hr; exact hr
  have hx : p₁.1 = p₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun hc => hne (cEmb_injective hc)) with hlt | hgt
    · linarith [rB_gt_rB_of_lt hlt p₁.2.1]
    · linarith [rB_gt_rB_of_lt hgt p₁.2.1]
  exact stripVal_injective (Prod.ext hx ht)

lemma ΦA_eq_ΦB_iff {p₁ p₂ : Strip} (hp₁ : p₁ ∈ U_strip ∪ P01_strip) (hp₂ : p₂ ∈ V_strip ∪ P01_strip) :
    ΦA p₁ = ΦB p₂ ↔ p₁ = p₂ ∧ p₁ ∈ J01_strip := by
  constructor
  · intro heq
    obtain ⟨hr, ht⟩ := polarUp_inj (by linarith [(rA_bounds p₁.1 p₁.2.1).1])
      (by linarith [(rB_bounds p₂.1 p₂.2.1).1]) p₁.2.2 p₂.2.2 heq
    have hr' : rA p₁.1 p₁.2.1 = rB p₂.1 p₁.2.1 := by rw [← ht] at hr; exact hr
    have hx : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun hc => hne (cEmb_injective hc)) with hlt | hgt
      · linarith [rA_gt_rB_of_lt hlt p₁.2.1]
      · linarith [rA_lt_rB_of_gt hgt p₁.2.1]
    have hpeq : p₁ = p₂ := stripVal_injective (Prod.ext hx ht)
    subst hpeq
    have hpP : p₁ ∈ P01_strip := by
      rcases hp₁ with hU | hP
      · rcases hp₂ with hV | hP
        · exact (Set.disjoint_left.mp U_strip_disj_V_strip hU hV).elim
        · exact hP
      · exact hP
    refine ⟨rfl, ?_⟩
    by_cases hxf : isFin p₁.1
    · have hη0 : etaQ p₁.1 p₁.2.1 = 0 := (rA_eq_rB_same_x_iff p₁.1 p₁.2.1).mp hr hxf
      exact (etaQ_eq_zero_iff_patchJ hxf hpP).mp hη0
    · rcases hpP with h0 | h1
      · left; left
        refine ⟨h0.1, ?_⟩
        rcases h0.2 with hinf | ⟨hf, _⟩
        · exact Or.inl hinf
        · exact (hxf hf).elim
      · right; left
        refine ⟨h1.1, ?_⟩
        rcases h1.2 with hinf | ⟨hf, _⟩
        · exact Or.inl hinf
        · exact (hxf hf).elim
  · rintro ⟨rfl, hpJ⟩
    have hpP : p₁ ∈ P01_strip := by
      rcases hpJ with (h | h) | (h | h)
      · exact Or.inl (patchD_sub_Dplus _ h)
      · exact Or.inl (patchS_sub_Dplus _ h)
      · exact Or.inr (patchD_sub_Dplus _ h)
      · exact Or.inr (patchS_sub_Dplus _ h)
    have hr : rA p₁.1 p₁.2.1 = rB p₁.1 p₁.2.1 :=
      (rA_eq_rB_same_x_iff p₁.1 p₁.2.1).mpr fun hxf => (etaQ_eq_zero_iff_patchJ hxf hpP).mpr hpJ
    unfold ΦA ΦB; rw [hr]

lemma ΦA_im_pos {p : Strip} (hp : p ∈ U_strip ∪ P01_strip) : 0 < (ΦA p).im := by
  have hy01 : 0 < p.2.1 ∧ p.2.1 < 1 := by
    have hb := y0_y1_bounds p.1
    rcases hp with ⟨hU1, hU2⟩ | (h0 | h1)
    · dsimp only [stripVal] at hU1 hU2
      exact ⟨by linarith [hb.1, y0Lo_le_y0Hi p.1], by linarith [hb.2.2.2, y1Lo_le_y1Hi p.1]⟩
    · have h := (patchDplus_sub_box P₀ h0).2; dsimp only [stripVal, P₀] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · have h := (patchDplus_sub_box P₁ h1).2; dsimp only [stripVal, P₁] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  change 0 < rA p.1 p.2.1 * Real.sin (Real.pi * p.2.1)
  exact mul_pos (by linarith [(rA_bounds p.1 p.2.1).1])
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy01.1) (by nlinarith [Real.pi_pos, hy01.2]))

lemma ΦB_im_nonneg (p : Strip) : 0 ≤ (ΦB p).im := by
  change 0 ≤ rB p.1 p.2.1 * Real.sin (Real.pi * p.2.1)
  exact mul_nonneg (by linarith [(rB_bounds p.1 p.2.1).1])
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) p.2.2.1)
      (by nlinarith [Real.pi_pos, p.2.2.2]))

/-! ### Cantor coordinate shifts and lower semicircles `ψLow` -/

def consCant (b : Bool) (x : Cant) : Cant :=
  fun n => match n with | 0 => b | k + 1 => x k

lemma cEmb_consCant (b : Bool) (x : Cant) :
    cEmb (consCant b x) = (if b then 255 else 0) * (256 : ℝ)⁻¹ + (256 : ℝ)⁻¹ * cEmb x := by
  unfold cEmb
  rw [(summable_cEmb_term (consCant b x)).tsum_eq_zero_add]
  simp only [consCant, zero_add, pow_one]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [pow_succ']
  exact mul_left_comm _ _ _

lemma cEmb_consCant_false (x : Cant) : cEmb (consCant false x) = (256 : ℝ)⁻¹ * cEmb x := by
  rw [cEmb_consCant]; simp

lemma cEmb_consCant_true_bhU (x : Cant) : cEmb (consCant true (bhU x)) = 1 - (256 : ℝ)⁻¹ * cEmb x := by
  rw [cEmb_consCant]
  have hnot : cEmb (bhU x) = 1 - cEmb x := cEmb_not x
  rw [hnot]; simp; ring

lemma ΦB_at_zero (x : Cant) :
    ΦB (x, ⟨0, by norm_num, by norm_num⟩) = ((cEmb (consCant false x) : ℝ) : ℂ) := by
  have hsh : shiftB x 0 = 0 := (tsum_congr fun j => by
    split_ifs
    · rw [etaQ_zero_of_outside (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_zero]
    · rfl).trans tsum_zero
  apply Complex.ext
  · simp only [ΦB, polarUp, rB, rBase, hsh, cEmb_consCant_false, Complex.ofReal_re, mul_zero,
      Real.cos_zero, mul_one, sub_zero]; ring
  · simp only [ΦB, polarUp, Complex.ofReal_im, mul_zero, Real.sin_zero, mul_zero]

lemma ΦB_at_one (x : Cant) :
    ΦB (x, ⟨1, by norm_num, by norm_num⟩) = ((cEmb (consCant true (bhU x)) : ℝ) : ℂ) := by
  have hsh : shiftB x 1 = 0 := (tsum_congr fun j => by
    split_ifs
    · rw [etaQ_zero_of_outside (Or.inr (by norm_num)) (Or.inr (by norm_num)), mul_zero]
    · rfl).trans tsum_zero
  apply Complex.ext
  · simp only [ΦB, polarUp, rB, rBase, hsh, cEmb_consCant_true_bhU, Complex.ofReal_re, mul_one,
      Real.cos_pi, mul_neg, sub_zero]; ring
  · simp only [ΦB, polarUp, Complex.ofReal_im, mul_one, Real.sin_pi, mul_zero]

def lowerCantL (k : ℕ) (x : Cant) : Cant :=
  fun n => if n < k then false else if n = k then true else if n = k + 1 then false else x (n - (k + 2))

def lowerCantR (k : ℕ) (x : Cant) : Cant :=
  fun n => if n < k then false else if n = k then true else if n = k + 1 then true else !(x (n - (k + 2)))

lemma bhL_lowerCantL (k : ℕ) (x : Cant) : bhL (lowerCantL k x) = lowerCantR k x := by
  ext n
  unfold bhL lowerCantL lowerCantR
  by_cases h1 : n < k
  · have hno : ¬ ∃ i < n, (if i < k then false else if i = k then true else if i = k + 1 then false else x (i - (k + 2))) = true := by
      rintro ⟨i, hi, hti⟩; have hlt := lt_trans hi h1; simp only [hlt, ↓reduceIte] at hti; simp at hti
    simp only [h1, hno, ↓reduceIte]
  · by_cases h2 : n = k
    · subst h2
      have hno : ¬ ∃ i < n, (if i < n then false else if i = n then true else if i = n + 1 then false else x (i - (n + 2))) = true := by
        rintro ⟨i, hi, hti⟩; simp only [hi, ↓reduceIte] at hti; simp at hti
      simp only [h1, hno, ↓reduceIte]
    · have hex : ∃ i < n, (if i < k then false else if i = k then true else if i = k + 1 then false else x (i - (k + 2))) = true :=
        ⟨k, by omega, by simp⟩
      simp only [h1, h2, hex, ↓reduceIte]
      by_cases h3 : n = k + 1 <;> simp [h3]

lemma cEmb_lowerCantL (k : ℕ) (x : Cant) :
    cEmb (lowerCantL k x) = (255 + (256 : ℝ)⁻¹ * cEmb x) * ((256 : ℝ)⁻¹) ^ (k + 1) := by
  induction k with
  | zero =>
    have heq : lowerCantL 0 x = consCant true (consCant false x) := by
      ext n; cases n with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ r => simp [lowerCantL, consCant]
    rw [heq, cEmb_consCant, cEmb_consCant_false]
    simp; ring
  | succ m ih =>
    have heq : lowerCantL (m + 1) x = consCant false (lowerCantL m x) := by
      ext n; cases n with
      | zero => simp [lowerCantL, consCant]
      | succ r =>
        simp only [consCant, lowerCantL]
        by_cases h1 : r < m
        · have h1' : r + 1 < m + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : r = m
          · subst h2; simp
          · by_cases h3 : r = m + 1
            · subst h3; simp
            · have ha : ¬ r + 1 < m + 1 := by omega
              have hd : r + 1 - (m + 1 + 2) = r - (m + 2) := by omega
              simp [h1, h2, h3, ha, hd]
    rw [heq, cEmb_consCant_false, ih, pow_succ]
    ring

lemma cEmb_lowerCantR (k : ℕ) (x : Cant) :
    cEmb (lowerCantR k x) = (256 - (256 : ℝ)⁻¹ * cEmb x) * ((256 : ℝ)⁻¹) ^ (k + 1) := by
  induction k with
  | zero =>
    have heq : lowerCantR 0 x = consCant true (consCant true (bhU x)) := by
      ext n; cases n with
      | zero => rfl
      | succ m => cases m with | zero => rfl | succ r => simp [lowerCantR, consCant, bhU]
    rw [heq, cEmb_consCant, cEmb_consCant_true_bhU]
    simp; ring
  | succ m ih =>
    have heq : lowerCantR (m + 1) x = consCant false (lowerCantR m x) := by
      ext n; cases n with
      | zero => simp [lowerCantR, consCant]
      | succ r =>
        simp only [consCant, lowerCantR]
        by_cases h1 : r < m
        · have h1' : r + 1 < m + 1 := by omega
          simp [h1, h1']
        · by_cases h2 : r = m
          · subst h2; simp
          · by_cases h3 : r = m + 1
            · subst h3; simp
            · have ha : ¬ r + 1 < m + 1 := by omega
              have hd : r + 1 - (m + 1 + 2) = r - (m + 2) := by omega
              simp [h1, h2, h3, ha, hd]
    rw [heq, cEmb_consCant_false, ih, pow_succ]
    ring

def midK (k : ℕ) : ℝ := (511 / 2 : ℝ) * ((256 : ℝ)⁻¹) ^ (k + 1)
def radK (k : ℕ) (x : Cant) : ℝ := rBase x * ((256 : ℝ)⁻¹) ^ (k + 1)

def ψLow (k : ℕ) (p : Strip) : ℂ :=
  ⟨midK k - radK k p.1 * Real.cos (Real.pi * p.2.1),
   -(radK k p.1 * Real.sin (Real.pi * p.2.1))⟩

lemma continuous_ψLow (k : ℕ) : Continuous (ψLow k) := by
  have hr : Continuous (fun p : Strip => radK k p.1) :=
    ((continuous_const.sub (continuous_const.mul (continuous_cEmb.comp continuous_fst))).mul continuous_const)
  have ht : Continuous (fun p : Strip => p.2.1) := continuous_subtype_val.comp continuous_snd
  have hre : Continuous (fun p : Strip => midK k - radK k p.1 * Real.cos (Real.pi * p.2.1)) :=
    continuous_const.sub (hr.mul (Real.continuous_cos.comp (continuous_const.mul ht)))
  have him : Continuous (fun p : Strip => -(radK k p.1 * Real.sin (Real.pi * p.2.1))) :=
    (hr.mul (Real.continuous_sin.comp (continuous_const.mul ht))).neg
  have hc : Continuous (fun p : Strip =>
      ((midK k - radK k p.1 * Real.cos (Real.pi * p.2.1) : ℝ) : ℂ) +
      ((-(radK k p.1 * Real.sin (Real.pi * p.2.1)) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
  exact hc.congr fun p => by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]; rfl
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]; rfl

lemma ψLow_at_zero (k : ℕ) (x : Cant) :
    ψLow k (x, ⟨0, by norm_num, by norm_num⟩) = ((cEmb (lowerCantL k x) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [ψLow, Complex.ofReal_re, mul_zero, Real.cos_zero, mul_one, midK, radK, rBase, cEmb_lowerCantL]; ring
  · simp only [ψLow, Complex.ofReal_im, mul_zero, Real.sin_zero, mul_zero, neg_zero]

lemma ψLow_at_one (k : ℕ) (x : Cant) :
    ψLow k (x, ⟨1, by norm_num, by norm_num⟩) = ((cEmb (lowerCantR k x) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [ψLow, Complex.ofReal_re, mul_one, Real.cos_pi, mul_neg, midK, radK, rBase, cEmb_lowerCantR]; ring
  · simp only [ψLow, Complex.ofReal_im, mul_one, Real.sin_pi, mul_zero, neg_zero]

lemma ψLow_im_nonpos (k : ℕ) (p : Strip) : (ψLow k p).im ≤ 0 := by
  change -(radK k p.1 * Real.sin (Real.pi * p.2.1)) ≤ 0
  have hr : 0 ≤ radK k p.1 := mul_nonneg (by linarith [(rBase_bounds p.1).1]) (by positivity)
  have hs : 0 ≤ Real.sin (Real.pi * p.2.1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) p.2.2.1)
      (by nlinarith [Real.pi_pos, p.2.2.2])
  linarith [mul_nonneg hr hs]

lemma ψLow_re_bounds (k : ℕ) (p : Strip) :
    255 * ((256 : ℝ)⁻¹) ^ (k + 1) ≤ (ψLow k p).re ∧
    (ψLow k p).re ≤ 256 * ((256 : ℝ)⁻¹) ^ (k + 1) := by
  change 255 * ((256 : ℝ)⁻¹) ^ (k + 1) ≤ midK k - radK k p.1 * Real.cos (Real.pi * p.2.1) ∧
    midK k - radK k p.1 * Real.cos (Real.pi * p.2.1) ≤ 256 * ((256 : ℝ)⁻¹) ^ (k + 1)
  have hcos := abs_le.mp (Real.abs_cos_le_one (Real.pi * p.2.1))
  have hr := rBase_bounds p.1
  have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
  have hrad_le : radK k p.1 ≤ (1 / 2 : ℝ) * ((256 : ℝ)⁻¹) ^ (k + 1) :=
    mul_le_mul_of_nonneg_right hr.2 (le_of_lt hpow)
  have hrad_pos : 0 ≤ radK k p.1 := mul_nonneg (by linarith) (le_of_lt hpow)
  have h1 : -radK k p.1 ≤ radK k p.1 * Real.cos (Real.pi * p.2.1) := by nlinarith
  have h2 : radK k p.1 * Real.cos (Real.pi * p.2.1) ≤ radK k p.1 := by nlinarith
  unfold midK
  constructor <;> linarith

lemma ψLow_norm_le (k : ℕ) (p : Strip) : ‖ψLow k p‖ ≤ 2 * ((256 : ℝ)⁻¹) ^ k := by
  have hre := ψLow_re_bounds k p
  have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
  have h256 : 256 * ((256 : ℝ)⁻¹) ^ (k + 1) = ((256 : ℝ)⁻¹) ^ k := by
    rw [pow_succ']; ring
  have hre_abs : |(ψLow k p).re| ≤ ((256 : ℝ)⁻¹) ^ k := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have him_abs : |(ψLow k p).im| ≤ ((256 : ℝ)⁻¹) ^ k := by
    change |-(radK k p.1 * Real.sin (Real.pi * p.2.1))| ≤ ((256 : ℝ)⁻¹) ^ k
    have hrad_nn : 0 ≤ radK k p.1 := mul_nonneg (by linarith [(rBase_bounds p.1).1]) (le_of_lt hpow)
    rw [abs_neg, abs_mul, abs_of_nonneg hrad_nn]
    have h1 := mul_le_of_le_one_right hrad_nn (Real.abs_sin_le_one (Real.pi * p.2.1))
    have h2 : radK k p.1 ≤ (1 / 2 : ℝ) * ((256 : ℝ)⁻¹) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (rBase_bounds p.1).2 (le_of_lt hpow)
    linarith
  linarith [Complex.norm_le_abs_re_add_abs_im (ψLow k p)]

lemma ψLow_inj (k : ℕ) : Function.Injective (ψLow k) := by
  intro p₁ p₂ heq
  have hre : midK k - radK k p₁.1 * Real.cos (Real.pi * p₁.2.1) =
      midK k - radK k p₂.1 * Real.cos (Real.pi * p₂.2.1) := congrArg Complex.re heq
  have him : -(radK k p₁.1 * Real.sin (Real.pi * p₁.2.1)) =
      -(radK k p₂.1 * Real.sin (Real.pi * p₂.2.1)) := congrArg Complex.im heq
  have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
  have hpol : polarUp (radK k p₁.1) p₁.2.1 = polarUp (radK k p₂.1) p₂.2.1 := by
    apply Complex.ext <;> simp [polarUp] <;> linarith
  obtain ⟨hr, ht⟩ := polarUp_inj (mul_pos (by linarith [(rBase_bounds p₁.1).1]) hpow)
    (mul_pos (by linarith [(rBase_bounds p₂.1).1]) hpow) p₁.2.2 p₂.2.2 hpol
  have hrb : rBase p₁.1 = rBase p₂.1 := mul_right_cancel₀ (ne_of_gt hpow) hr
  have hc : cEmb p₁.1 = cEmb p₂.1 := by unfold rBase at hrb; linarith
  exact stripVal_injective (Prod.ext (cEmb_injective hc) ht)

lemma ψLow_disjoint_of_ne {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) (p₁ p₂ : Strip) :
    ψLow k₁ p₁ ≠ ψLow k₂ p₂ := by
  intro heq
  have hre1 := ψLow_re_bounds k₁ p₁
  have hre2 := ψLow_re_bounds k₂ p₂
  rw [heq] at hre1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : ((256 : ℝ)⁻¹) ^ k₂ ≤ ((256 : ℝ)⁻¹) ^ (k₁ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h256 : 256 * ((256 : ℝ)⁻¹) ^ (k₂ + 1) = ((256 : ℝ)⁻¹) ^ k₂ := by rw [pow_succ']; ring
    have hpos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k₁ + 1) := by positivity
    linarith
  · have hpow : ((256 : ℝ)⁻¹) ^ k₁ ≤ ((256 : ℝ)⁻¹) ^ (k₂ + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h256 : 256 * ((256 : ℝ)⁻¹) ^ (k₁ + 1) = ((256 : ℝ)⁻¹) ^ k₁ := by rw [pow_succ']; ring
    have hpos : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k₂ + 1) := by positivity
    linarith

def Y_low : Set ℂ := {(0 : ℂ)} ∪ ⋃ k : ℕ, ψLow k '' Set.univ

lemma isCompact_Y_low : IsCompact Y_low := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [← closure_subset_iff_isClosed]
    intro z hz
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · right
      have hpos : 0 < ‖z‖ / 2 := half_pos (norm_pos_iff.mpr hz0)
      obtain ⟨M, hM⟩ := exists_pow_inv_256_lt 2 (‖z‖ / 2) hpos
      -- Wait: hM gives 2 * 256⁻¹^(n+3) < ‖z‖ / 2 for n ≥ M, so for k ≥ M + 3, 2 * 256⁻¹^k < ‖z‖ / 2!
      let K_fin : Set ℂ := ⋃ k : Fin (M + 3), ψLow k.1 '' Set.univ
      have hK_cl : IsClosed K_fin :=
        isClosed_iUnion_of_finite fun k => (isCompact_univ.image (continuous_ψLow k.1)).isClosed
      have hball_sub : Metric.ball z (‖z‖ / 2) ∩ Y_low ⊆ K_fin := by
        rintro w ⟨hwB, hw0 | hwU⟩
        · rw [Set.mem_singleton_iff] at hw0; subst hw0
          rw [Metric.mem_ball, dist_zero_left] at hwB; linarith
        · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hwU
          by_cases hk : k < M + 3
          · exact Set.mem_iUnion.mpr ⟨⟨k, hk⟩, p, Set.mem_univ _, rfl⟩
          · exfalso
            have hkn : M ≤ k - 3 := by omega
            have hlt := hM (k - 3) hkn
            have hk3 : k - 3 + 3 = k := by omega
            rw [hk3] at hlt
            have hnorm_w : ‖ψLow k p‖ < ‖z‖ / 2 := lt_of_le_of_lt (ψLow_norm_le k p) hlt
            rw [Metric.mem_ball, Complex.dist_eq] at hwB
            have htri := norm_sub_norm_le z (ψLow k p)
            rw [norm_sub_rev] at hwB
            linarith
      have hzK : z ∈ K_fin := by
        rw [← hK_cl.closure_eq, mem_closure_iff]
        intro O hO hzO
        obtain ⟨w, ⟨hwO, hwB⟩, hwY⟩ := mem_closure_iff.mp hz (O ∩ Metric.ball z (‖z‖ / 2))
          (hO.inter Metric.isOpen_ball) ⟨hzO, Metric.mem_ball_self hpos⟩
        exact ⟨w, hwO, hball_sub ⟨hwB, hwY⟩⟩
      obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hzK
      exact Set.mem_iUnion.mpr ⟨k.1, p, Set.mem_univ _, rfl⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, ?_⟩
    rintro z (rfl | hzU)
    · simp
    · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hzU
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpow : ((256 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith [ψLow_norm_le k p]

/-! ### The planar sets `A_plan`, `B_plan`, `C_plan`, `J_plan` -/

def A_plan : Set ℂ := ΦA '' (U_strip ∪ P01_strip)
def B_plan : Set ℂ := (ΦB '' (V_strip ∪ P01_strip)) ∪ Y_low
def C_plan : Set ℂ :=
  (ΦA '' (X_strip ∩ U_strip)) ∪ (ΦB '' (X_strip ∩ V_strip)) ∪ (ΦA '' S01_strip) ∪
  {(0 : ℂ)} ∪ ⋃ k : ℕ, ψLow k '' X_strip

lemma isClosed_U_union_P01 : IsClosed (U_strip ∪ P01_strip) := by
  rw [← closure_X_inter_U_strip]; exact isClosed_closure

lemma isClosed_V_union_P01 : IsClosed (V_strip ∪ P01_strip) := by
  rw [← closure_X_inter_V_strip]; exact isClosed_closure

lemma isCompact_A_plan : IsCompact A_plan :=
  isClosed_U_union_P01.isCompact.image_of_continuousOn continuousOn_ΦA

lemma isCompact_B_plan : IsCompact B_plan :=
  (isClosed_V_union_P01.isCompact.image_of_continuousOn continuousOn_ΦB).union isCompact_Y_low

lemma A_inter_B_plan_eq : A_plan ∩ B_plan = ΦA '' J01_strip := by
  ext z
  constructor
  · rintro ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, h2⟩ | hY⟩
    · obtain ⟨rfl, hpJ⟩ := (ΦA_eq_ΦB_iff hp₁ hp₂).mp h2.symm
      exact ⟨p₁, hpJ, rfl⟩
    · exfalso
      have hpos := ΦA_im_pos hp₁
      rcases hY with h0 | hU
      · rw [Set.mem_singleton_iff] at h0; rw [h0] at hpos; simp at hpos
      · obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
        linarith [ψLow_im_nonpos k q, hq ▸ hpos]
  · rintro ⟨p, hpJ, rfl⟩
    have hpP : p ∈ P01_strip := by
      rcases hpJ with (h | h) | (h | h)
      · exact Or.inl (patchD_sub_Dplus _ h)
      · exact Or.inl (patchS_sub_Dplus _ h)
      · exact Or.inr (patchD_sub_Dplus _ h)
      · exact Or.inr (patchS_sub_Dplus _ h)
    refine ⟨⟨p, Or.inr hpP, rfl⟩, Or.inl ⟨p, Or.inr hpP, ?_⟩⟩
    exact ((ΦA_eq_ΦB_iff (Or.inr hpP) (Or.inr hpP)).mpr ⟨rfl, hpJ⟩).symm

lemma C_plan_sub_AB : C_plan ⊆ A_plan ∪ B_plan := by
  rintro z ((((⟨p, ⟨_, hpU⟩, rfl⟩ | ⟨p, ⟨_, hpV⟩, rfl⟩) | ⟨p, hpS, rfl⟩) | rfl) | hU)
  · exact Or.inl ⟨p, Or.inl hpU, rfl⟩
  · exact Or.inr (Or.inl ⟨p, Or.inl hpV, rfl⟩)
  · exact Or.inl ⟨p, Or.inr (by rcases hpS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)), rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hU
    exact Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, p, Set.mem_univ _, rfl⟩)))

lemma closure_C_plan : closure C_plan = A_plan ∪ B_plan := by
  apply Set.Subset.antisymm
  · exact closure_minimal C_plan_sub_AB (isCompact_A_plan.isClosed.union isCompact_B_plan.isClosed)
  · rintro z (⟨p, hpUP, rfl⟩ | (⟨p, hpVP, rfl⟩ | (rfl | hU)))
    · have hpcl : p ∈ closure (X_strip ∩ U_strip) := closure_X_inter_U_strip ▸ hpUP
      have h1 : ΦA p ∈ closure (ΦA '' (X_strip ∩ U_strip)) := by
        have hsub : X_strip ∩ U_strip ⊆ U_strip ∪ P01_strip := Set.inter_subset_right.trans Set.subset_union_left
        rw [mem_closure_iff]
        intro O hO hpO
        have hpre := continuousOn_ΦA p hpUP
        rw [ContinuousWithinAt, Metric.tendsto_nhds] at hpre
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (ΦA p) hpO
        have hnhd := hpre ε hε
        rw [nhdsWithin] at hnhd
        obtain ⟨W, hW_nhd, S', hS'_sub, hEq⟩ := Filter.mem_inf_iff.mp hnhd
        obtain ⟨W0, hW0_sub, hW0_op, hpW0⟩ := mem_nhds_iff.mp hW_nhd
        obtain ⟨q, hqW0, hqXU⟩ := mem_closure_iff.mp hpcl W0 hW0_op hpW0
        refine ⟨ΦA q, hball ?_, q, hqXU, rfl⟩
        change q ∈ { x | dist (ΦA x) (ΦA p) < ε }
        rw [hEq]
        exact ⟨hW0_sub hqW0, Filter.mem_principal.mp hS'_sub (hsub hqXU)⟩
      exact closure_mono (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))) h1
    · have hpcl : p ∈ closure (X_strip ∩ V_strip) := closure_X_inter_V_strip ▸ hpVP
      have h1 : ΦB p ∈ closure (ΦB '' (X_strip ∩ V_strip)) := by
        have hsub : X_strip ∩ V_strip ⊆ V_strip ∪ P01_strip := Set.inter_subset_right.trans Set.subset_union_left
        rw [mem_closure_iff]
        intro O hO hpO
        have hpre := continuousOn_ΦB p hpVP
        rw [ContinuousWithinAt, Metric.tendsto_nhds] at hpre
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (ΦB p) hpO
        have hnhd := hpre ε hε
        rw [nhdsWithin] at hnhd
        obtain ⟨W, hW_nhd, S', hS'_sub, hEq⟩ := Filter.mem_inf_iff.mp hnhd
        obtain ⟨W0, hW0_sub, hW0_op, hpW0⟩ := mem_nhds_iff.mp hW_nhd
        obtain ⟨q, hqW0, hqXV⟩ := mem_closure_iff.mp hpcl W0 hW0_op hpW0
        refine ⟨ΦB q, hball ?_, q, hqXV, rfl⟩
        change q ∈ { x | dist (ΦB x) (ΦB p) < ε }
        rw [hEq]
        exact ⟨hW0_sub hqW0, Filter.mem_principal.mp hS'_sub (hsub hqXV)⟩
      exact closure_mono (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))) h1
    · exact subset_closure (Or.inl (Or.inr rfl))
    · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hU
      have hpcl : p ∈ closure X_strip := by
        rw [mem_closure_iff]
        intro O hO hpO
        have hemb : Topology.IsEmbedding stripVal := Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
        rw [hemb.isInducing.isOpen_iff] at hO
        obtain ⟨G, hG_op, hG_eq⟩ := hO
        have hpG : stripVal p ∈ G := by rw [← Set.mem_preimage, hG_eq]; exact hpO
        have hp_clX : stripVal p ∈ closure X_core := by
          rw [closure_X_core]; exact ⟨Set.mem_univ _, p.2.2⟩
        obtain ⟨r, hrG, hrX⟩ := mem_closure_iff.mp hp_clX G hG_op hpG
        let r_st : Strip := (r.1, ⟨r.2, (X_core_sub_strip hrX).2⟩)
        exact ⟨r_st, by rw [← hG_eq]; exact hrG, hrX⟩
      have h1 : ψLow k p ∈ closure (ψLow k '' X_strip) :=
        image_closure_subset_closure_image (continuous_ψLow k) ⟨p, hpcl, rfl⟩
      exact closure_mono (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩)) h1

private lemma isGδ_compl_image_sdiff_Gδ {D E : Set Strip} {f : Strip → ℂ}
    (hD : IsCompact D) (hf : ContinuousOn f D) (hE : IsGδ E) :
    IsGδ (f '' (D \ E))ᶜ := by
  rcases hE with ⟨S, hS_op, hS_cnt, hSeq⟩
  have heq : (f '' (D \ E))ᶜ = ⋂ U ∈ S, (f '' (D \ U))ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_iInter]
    constructor
    · intro h U hU ⟨p, ⟨hpD, hpnotU⟩, hpz⟩
      exact h ⟨p, ⟨hpD, fun hpE => hpnotU ((hSeq ▸ hpE) U hU)⟩, hpz⟩
    · rintro h ⟨p, ⟨hpD, hpnotE⟩, hpz⟩
      rw [hSeq, Set.mem_sInter] at hpnotE
      push Not at hpnotE
      obtain ⟨U, hU, hpnotU⟩ := hpnotE
      exact h U hU ⟨p, ⟨hpD, hpnotU⟩, hpz⟩
  rw [heq]
  refine IsGδ.biInter_of_isOpen hS_cnt fun U hU => ?_
  have hcomp : IsCompact (D \ U) := hD.diff (hS_op U hU)
  exact (hcomp.image_of_continuousOn (hf.mono Set.sdiff_subset)).isClosed.isOpen_compl

lemma isGδ_C_plan : IsGδ C_plan := by
  have hX_Gδ : IsGδ X_strip := isGδ_X_core.preimage continuous_stripVal
  have heq : C_plan = (A_plan ∪ B_plan) ∩
      (ΦA '' ((U_strip ∪ P01_strip) \ X_strip))ᶜ ∩
      (ΦB '' ((V_strip ∪ P01_strip) \ X_strip))ᶜ ∩
      ⋂ k : ℕ, (ψLow k '' (Set.univ \ X_strip))ᶜ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iInter]
    constructor
    · intro hzC
      refine ⟨⟨⟨C_plan_sub_AB hzC, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨p, ⟨hpUP, hpnotX⟩, rfl⟩
        rcases hzC with ((((⟨q, ⟨hqX, hqU⟩, hq⟩ | ⟨q, ⟨hqX, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
        · exact hpnotX (ΦA_injective hq ▸ hqX)
        · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff hpUP (Or.inl hqV)).mp hq.symm
          exact hpnotX hqX
        · have hqX : q ∈ X_strip := by
            rcases hqS with h | h
            · exact patchS_sub_X_core (Sum.inl 0) h
            · exact patchS_sub_X_core (Sum.inl 1) h
          exact hpnotX (ΦA_injective hq ▸ hqX)
        · rw [Set.mem_singleton_iff] at h0; have hpos := ΦA_im_pos hpUP; rw [h0] at hpos; simp at hpos
        · obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
          linarith [ΦA_im_pos hpUP, ψLow_im_nonpos k q, congrArg Complex.im hq]
      · rintro ⟨p, ⟨hpVP, hpnotX⟩, rfl⟩
        rcases hzC with ((((⟨q, ⟨hqX, hqU⟩, hq⟩ | ⟨q, ⟨hqX, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
        · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inl hqU) hpVP).mp hq
          exact hpnotX hqX
        · exact hpnotX (ΦB_injective hq ▸ hqX)
        · have hqP : q ∈ P01_strip := by
            rcases hqS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
          obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inr hqP) hpVP).mp hq
          have hqX : q ∈ X_strip := by
            rcases hqS with h | h
            · exact patchS_sub_X_core (Sum.inl 0) h
            · exact patchS_sub_X_core (Sum.inl 1) h
          exact hpnotX hqX
        · rw [Set.mem_singleton_iff] at h0
          have him0 : (ΦB p).im = 0 := by rw [h0]; simp
          have hp01 : p.2.1 = 0 ∨ p.2.1 = 1 := by
            change rB p.1 p.2.1 * Real.sin (Real.pi * p.2.1) = 0 at him0
            have hsin0 : Real.sin (Real.pi * p.2.1) = 0 :=
              (mul_eq_zero.mp him0).resolve_left (by linarith [(rB_bounds p.1 p.2.1).1])
            by_contra hnot
            push Not at hnot
            have hpos := Real.sin_pos_of_pos_of_lt_pi
              (mul_pos Real.pi_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hnot.1)))
              (by nlinarith [Real.pi_pos, lt_of_le_of_ne p.2.2.2 hnot.2])
            linarith
          exact hpnotX (boundary_sub_X_core ⟨Set.mem_univ _, hp01⟩)
        · obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
          have him0 : (ΦB p).im = 0 := le_antisymm (hq ▸ ψLow_im_nonpos k q) (ΦB_im_nonneg p)
          have hp01 : p.2.1 = 0 ∨ p.2.1 = 1 := by
            change rB p.1 p.2.1 * Real.sin (Real.pi * p.2.1) = 0 at him0
            have hsin0 : Real.sin (Real.pi * p.2.1) = 0 :=
              (mul_eq_zero.mp him0).resolve_left (by linarith [(rB_bounds p.1 p.2.1).1])
            by_contra hnot
            push Not at hnot
            have hpos := Real.sin_pos_of_pos_of_lt_pi
              (mul_pos Real.pi_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hnot.1)))
              (by nlinarith [Real.pi_pos, lt_of_le_of_ne p.2.2.2 hnot.2])
            linarith
          exact hpnotX (boundary_sub_X_core ⟨Set.mem_univ _, hp01⟩)
      · intro k ⟨p, ⟨_, hpnotX⟩, hpz⟩
        subst hpz
        rcases hzC with ((((⟨q, ⟨_, hqU⟩, hq⟩ | ⟨q, ⟨_, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
        · linarith [ΦA_im_pos (Or.inl hqU), ψLow_im_nonpos k p, congrArg Complex.im hq]
        · have him0 : (ψLow k p).im = 0 := le_antisymm (ψLow_im_nonpos k p) (hq ▸ ΦB_im_nonneg q)
          have hp01 : p.2.1 = 0 ∨ p.2.1 = 1 := by
            change -(radK k p.1 * Real.sin (Real.pi * p.2.1)) = 0 at him0
            have hpow : (0 : ℝ) < ((256 : ℝ)⁻¹) ^ (k + 1) := by positivity
            have hsin0 : Real.sin (Real.pi * p.2.1) = 0 :=
              (mul_eq_zero.mp (neg_eq_zero.mp him0)).resolve_left
                (ne_of_gt (mul_pos (by linarith [(rBase_bounds p.1).1]) hpow))
            by_contra hnot; push Not at hnot
            have hpos := Real.sin_pos_of_pos_of_lt_pi
              (mul_pos Real.pi_pos (lt_of_le_of_ne p.2.2.1 (Ne.symm hnot.1)))
              (by nlinarith [Real.pi_pos, lt_of_le_of_ne p.2.2.2 hnot.2])
            linarith
          exact hpnotX (boundary_sub_X_core ⟨Set.mem_univ _, hp01⟩)
        · have hqP : q ∈ P01_strip := by
            rcases hqS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
          linarith [ΦA_im_pos (Or.inr hqP), ψLow_im_nonpos k p, congrArg Complex.im hq]
        · rw [Set.mem_singleton_iff] at h0
          have hre := (ψLow_re_bounds k p).1
          rw [h0] at hre
          have hpow : (0 : ℝ) < ((256 : ℝ) ^ (k + 1))⁻¹ := by positivity
          simp at hre; linarith
        · obtain ⟨k', q, hqX, hq⟩ := Set.mem_iUnion.mp hU
          by_cases hk : k' = k
          · subst hk; exact hpnotX (ψLow_inj k' hq ▸ hqX)
          · exact ψLow_disjoint_of_ne hk q p hq
    · rintro ⟨⟨⟨hzAB, hnotA⟩, hnotB⟩, hnotL⟩
      rcases hzAB with ⟨p, hpUP, rfl⟩ | (⟨p, hpVP, rfl⟩ | (rfl | hU))
      · have hpX : p ∈ X_strip := by by_contra h; exact hnotA ⟨p, ⟨hpUP, h⟩, rfl⟩
        rcases hpUP with hpU | hpP
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, ⟨hpX, hpU⟩, rfl⟩)))
        · have hpS : p ∈ S01_strip := by
            rcases hpP with h0 | h1
            · left; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, h⟩)
            · right; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, h⟩)
          exact Or.inl (Or.inl (Or.inr ⟨p, hpS, rfl⟩))
      · have hpX : p ∈ X_strip := by by_contra h; exact hnotB ⟨p, ⟨hpVP, h⟩, rfl⟩
        rcases hpVP with hpV | hpP
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p, ⟨hpX, hpV⟩, rfl⟩)))
        · have hpS : p ∈ S01_strip := by
            rcases hpP with h0 | h1
            · left; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, h⟩)
            · right; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, h⟩)
          have hJ : p ∈ J01_strip := by
            rcases hpS with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)
          have hAB := (ΦA_eq_ΦB_iff (Or.inr hpP) (Or.inr hpP)).mpr ⟨rfl, hJ⟩
          exact Or.inl (Or.inl (Or.inr ⟨p, hpS, hAB⟩))
      · exact Or.inl (Or.inr rfl)
      · obtain ⟨k, p, _, rfl⟩ := Set.mem_iUnion.mp hU
        have hpX : p ∈ X_strip := by by_contra h; exact hnotL k ⟨p, ⟨Set.mem_univ _, h⟩, rfl⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, p, hpX, rfl⟩)
  rw [heq]
  have h1 : IsGδ (A_plan ∪ B_plan) := (isCompact_A_plan.isClosed.union isCompact_B_plan.isClosed).isGδ
  have h2 := isGδ_compl_image_sdiff_Gδ isClosed_U_union_P01.isCompact continuousOn_ΦA hX_Gδ
  have h3 := isGδ_compl_image_sdiff_Gδ isClosed_V_union_P01.isCompact continuousOn_ΦB hX_Gδ
  have h4 : IsGδ (⋂ k : ℕ, (ψLow k '' (Set.univ \ X_strip))ᶜ) :=
    IsGδ.iInter fun k => isGδ_compl_image_sdiff_Gδ isCompact_univ (continuous_ψLow k).continuousOn hX_Gδ
  exact ((h1.inter h2).inter h3).inter h4


end

end BrownianBuriedPointsThinSeam
