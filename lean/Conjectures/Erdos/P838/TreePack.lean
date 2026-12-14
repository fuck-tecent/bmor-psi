import Conjectures.Erdos.P838.GeoDegree
import Conjectures.Erdos.P838.PosetBand

/- The sampled tree will be eliminated by a recursion on its possible leaf
sets. A cut through a chain of cells is assembled from right to left. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

structure Rules where
  cost : Pt → Pt → ℝ
  edge : Pt → Pt → Prop
  p : ℝ
  η : ℝ
  pos : 0 < p
  tol : 0 < η

variable {R : Rules} {T S W A B : Finset Pt} {μ : Pt → ℝ} {ρ : ℝ}

structure Admissible (R : Rules) (T : Finset Pt) : Prop where
  edges : ∀ i ∈ T, ∀ j ∈ T, x i < x j → R.edge i j
  degree : ∀ i ∈ T, ∀ h : ℝ, 0 ≤ h →
    ((laterWithin T R.cost i h).card : ℝ) ≤ Real.exp (R.p * (h + 8*R.η))

def capacity (R : Rules) (ρ : ℝ) (T : Finset Pt) : ℕ :=
  (T.powerset.filter (fun Y => Admissible R Y ∧ ρ * Y.card ≤ 1)).sup card

def gain (R : Rules) (ρ : ℝ) (T : Finset Pt) : ℝ := ρ * capacity R ρ T

lemma empty_admissible (R : Rules) : Admissible R ∅ := by
  constructor <;> simp

lemma alone (R : Rules) (i : Pt) : Admissible R {i} := by
  constructor
  · simp
  · intro j hj h _
    have he := mem_singleton.mp hj
    subst j
    have h0 : laterWithin {i} R.cost i h = ∅ := by ext a; simp; rintro rfl; simp
    rw [h0,card_empty,Nat.cast_zero]
    exact Real.exp_nonneg _

lemma gain_ge (hp : 0 ≤ ρ) (h : A ⊆ T) (ha : Admissible R A) (hw : ρ * A.card ≤ 1) :
    ρ * A.card ≤ gain R ρ T :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_sup (f := card)
    (mem_filter.mpr ⟨mem_powerset.mpr h,ha,hw⟩))) hp

lemma witness (R : Rules) (ρ : ℝ) (T : Finset Pt) :
    ∃ A ⊆ T, Admissible R A ∧ ρ * A.card ≤ 1 ∧ gain R ρ T = ρ * A.card := by
  let F := T.powerset.filter (fun Y => Admissible R Y ∧ ρ * Y.card ≤ 1)
  have hn : F.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_admissible _,by simp⟩⟩
  obtain ⟨A,ha,he⟩ := F.exists_max_image card hn
  have heq : F.sup card = A.card := le_antisymm (Finset.sup_le he) (Finset.le_sup ha)
  obtain ⟨hs,hg,hw⟩ := mem_filter.mp ha
  exact ⟨A,mem_powerset.mp hs,hg,hw,congrArg (fun n : ℕ => ρ * n) heq⟩

lemma gain_le (R : Rules) (ρ : ℝ) (T : Finset Pt) : gain R ρ T ≤ 1 := by
  obtain ⟨_,_,_,hw,he⟩ := witness R ρ T
  exact he.trans_le hw

lemma gain_nonneg (R : Rules) (h : 0 ≤ ρ) (T : Finset Pt) : 0 ≤ gain R ρ T :=
  mul_nonneg h (Nat.cast_nonneg _)

lemma gain_mono (R : Rules) (h : 0 ≤ ρ) (hs : A ⊆ B) : gain R ρ A ≤ gain R ρ B := by
  obtain ⟨Y,hy,ha,hw,he⟩ := witness R ρ A
  exact he.trans_le (gain_ge h (hy.trans hs) ha hw)

def mass (μ : Pt → ℝ) (T : Finset Pt) := ∑ i ∈ T, μ i

lemma mass_nonneg (h : Poset.IsLaw S μ) (ht : T ⊆ S) : 0 ≤ mass μ T :=
  sum_nonneg fun i hi => (h.pos i (ht hi)).le

lemma mass_mono (h : Poset.IsLaw S μ) (ha : A ⊆ B) (hb : B ⊆ S) : mass μ A ≤ mass μ B :=
  sum_le_sum_of_subset_of_nonneg ha (fun _ hi _ => (h.pos _ (hb hi)).le)

lemma mass_le (h : Poset.IsLaw S μ) (ht : T ⊆ S) : mass μ T ≤ 1 :=
  (mass_mono h ht Subset.rfl).trans_eq h.total

def worth (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (D W : Finset Pt) :=
  W.powerset.inf' ⟨∅,mem_powerset.mpr (empty_subset W)⟩
    (fun U => mass μ W * gain R ρ (D ∩ U) + mass μ (W \ U))

lemma worth_le (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (D : Finset Pt) (ha : A ⊆ W) :
    worth R μ ρ D W ≤ mass μ W * gain R ρ (D ∩ A) + mass μ (W \ A) :=
  inf'_le _ (mem_powerset.mpr ha)

lemma worth_upper (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (D W : Finset Pt) :
    worth R μ ρ D W ≤ mass μ W * gain R ρ (D ∩ W) := by
  simpa [mass] using worth_le R μ ρ D (Subset.rfl : W ⊆ W)

lemma worth_attained (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (D W : Finset Pt) :
    ∃ U ⊆ W, worth R μ ρ D W = mass μ W * gain R ρ (D ∩ U) + mass μ (W \ U) := by
  obtain ⟨U,hu,he⟩ := exists_mem_eq_inf'
    (show W.powerset.Nonempty from ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
    (fun U => mass μ W * gain R ρ (D ∩ U) + mass μ (W \ U))
  exact ⟨U,mem_powerset.mp hu,he⟩

lemma worth_nonneg (R : Rules) (h : Poset.IsLaw S μ) (hp : 0 ≤ ρ) (D : Finset Pt)
    (hw : W ⊆ S) : 0 ≤ worth R μ ρ D W := by
  obtain ⟨U,_,he⟩ := worth_attained R μ ρ D W
  rw [he]
  exact add_nonneg (mul_nonneg (mass_nonneg h hw) (gain_nonneg _ hp _))
    (mass_nonneg h (sdiff_subset.trans hw))

lemma worth_mass (R : Rules) (h : Poset.IsLaw S μ) (ρ : ℝ) (D : Finset Pt)
    (hw : W ⊆ S) : worth R μ ρ D W ≤ mass μ W :=
  (worth_upper _ _ _ _ _).trans (mul_le_of_le_one_right (mass_nonneg h hw) (gain_le _ _ _))

lemma worth_single (R : Rules) {D : Finset Pt} {i : Pt} (h : μ i = 1)
    (hp : 0 ≤ ρ) (hq : ρ ≤ 1) (hi : i ∈ D) : ρ ≤ worth R μ ρ D {i} := by
  obtain ⟨U,hu,he⟩ := worth_attained R μ ρ D {i}
  rw [he]
  by_cases h' : i ∈ U
  · have heq := Subset.antisymm hu (singleton_subset_iff.mpr h')
    subst U
    have hw := gain_ge hp (show ({i} : Finset Pt) ⊆ D ∩ {i} by simp [hi])
      (alone R i) (by simpa)
    simpa [mass,h] using hw
  · have heq : U = ∅ := eq_empty_of_forall_notMem fun a ha =>
      h' ((mem_singleton.mp (hu ha)) ▸ ha)
    subst U
    have hg := gain_nonneg R hp (D ∩ ∅)
    simpa [mass,h] using (hq.trans (le_add_of_nonneg_left hg))

def test (R : Rules) (μ : Pt → ℝ) (ρ : ℝ) (i : Pt) : Prop :=
  Real.exp (R.p * (Real.log (μ i) - 2 * R.η)) ≤ ρ

def clash (R : Rules) (μ : Pt → ℝ) (i j : Pt) : Prop :=
  x i < x j ∧ μ i < Real.exp (-R.cost i j - 6 * R.η)

lemma merge (hA : Admissible R A) (hB : Admissible R B)
    (hsep : ∀ i ∈ A, ∀ j ∈ B, x i < x j)
    (hpair : ∀ i ∈ A, ∀ j ∈ B, R.edge i j)
    (ht : ∀ i ∈ A, test R μ ρ i)
    (hclash : ∀ i ∈ A, ∀ j ∈ B, ¬clash R μ i j)
    (hw : ρ * (A ∪ B).card ≤ 1) :
    Admissible R (A ∪ B) := by
  constructor
  · intro i hi j hj hij
    rcases mem_union.mp hi with h1|h1 <;> rcases mem_union.mp hj with h2|h2
    · exact hA.edges i h1 j h2 hij
    · exact hpair i h1 j h2
    · exact (hij.not_ge (hsep j h2 i h1).le).elim
    · exact hB.edges i h1 j h2 hij
  · intro i hi t ht'
    rcases mem_union.mp hi with hai|hbi
    · by_cases h : ∃ j ∈ B, R.cost i j ≤ t
      · obtain ⟨j,hj,hd⟩ := h
        have hcost : Real.exp (-R.cost i j - 6*R.η) ≤ μ i :=
          le_of_not_gt fun he => hclash i hai j hj ⟨hsep i hai j hj,he⟩
        have hlog := Real.log_le_log (Real.exp_pos _) hcost
        rw [Real.log_exp] at hlog
        have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (show -(t + 8*R.η) ≤ Real.log (μ i) - 2*R.η by linarith) R.pos.le)
        have h2 := h1.trans (ht i hai)
        have hn := (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (A ∪ B).card)).trans hw
        rw [mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at hn
        apply le_trans _ hn
        apply Nat.cast_le.mpr
        exact card_le_card (fun j hj => (mem_laterWithin.mp hj).1)
      · apply le_trans _ (hA.degree i hai t ht')
        apply Nat.cast_le.mpr
        apply card_le_card
        intro j hj
        obtain ⟨hj,hx,hd⟩ := mem_laterWithin.mp hj
        exact mem_laterWithin.mpr
          ⟨(mem_union.mp hj).resolve_right (fun hb => h ⟨j,hb,hd⟩),hx,hd⟩
    · apply le_trans _ (hB.degree i hbi t ht')
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj,hx,hd⟩ := mem_laterWithin.mp hj
      exact mem_laterWithin.mpr
        ⟨(mem_union.mp hj).resolve_left (fun ha => hx.not_ge (hsep j ha i hbi).le),hx,hd⟩

end Erdos838.Tree
