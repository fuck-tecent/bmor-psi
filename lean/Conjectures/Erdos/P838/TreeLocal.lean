import Conjectures.Erdos.P838.TreeChain

/- At a fixed old record, upper bound the conditional expected value in every
new cell by a scalar. The weighted sum of the scalars on any one chain is
witnessed by a single set at the parent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree.Plan
open Poset

variable {R : Rules} {X : State} {F D U B : Finset Pt} {ρ K : ℝ} (P : Plan X)

def future (Z : Sensor X) (R : Rules) (ρ : ℝ) (D F : Finset Pt) (c : Cell) : ℝ :=
  ∑ o ∈ Z.obs, Z.pr o * worth R (Z.step o).μ (ρ / P.a c) D
    ((Z.step o).s ∩ fiber F P.f c)

def fraction (F : Finset Pt) (c : Cell) : ℝ :=
  mass X.μ (fiber F P.f c) / P.π c

lemma frac_pos (hF : F ⊆ X.s) {c : Cell} (hc : c ∈ P.cells) :
    0 ≤ P.fraction F c := div_nonneg
  (mass_nonneg X.law ((fiber_sub _ _ _).trans hF)) (P.posπ hc).le

lemma frac_mass (F : Finset Pt) {c : Cell} (hc : c ∈ P.cells) :
    P.π c * P.fraction F c = mass X.μ (fiber F P.f c) :=
  mul_div_cancel₀ _ (P.posπ hc).ne'

lemma future_le (Z : Sensor X) (h : Thin R X.s) (hp : 0 < ρ)
    (hk : 2 * Real.exp (-6*R.η) ≤ ρ * K)
    (hF : F ⊆ X.s) (U : Finset Pt) (D' : Finset Pt) {c : Cell} (hc : c ∈ P.cells)
    (hB : B ⊆ X.s) (hb : ρ * B.card ≤ 1) :
    P.future Z R ρ D' F c ≤ mass X.μ (fiber F P.f c) *
      gain R (ρ/P.a c) (D' ∩ fiber F P.f c ∩ clean R X.μ U B) +
      (mass X.μ (fiber F P.f c \ U) + K) := by
  have hs := (fiber_sub F P.f c).trans hF
  exact (Z.worth_step R (div_pos hp (P.positive hc)).le D' _ _ hs).trans
    (add_le_add_right (cost_many h hs hB hp hb hk) _)

lemma local_scores (Z : Sensor X) (h : Thin R X.s) (hp : 0 < ρ)
    (hk : 2 * Real.exp (-6*R.η) ≤ ρ * K) (hl : P.Lifts R)
    (hF : F ⊆ X.s) (U : Finset Pt) {D' : Finset Pt} (hD : D' ⊆ D)
    (htest : ∀ i ∈ D', i ∈ F → test R X.μ ρ i) :
    ∃ t : Cell → ℝ,
      (∀ c ∈ P.cells, 0 ≤ t c ∧ t c ≤ 1 ∧ P.future Z R ρ D' F c ≤
        (P.π c * P.fraction F c) * t c + (mass X.μ (fiber F P.f c \ U) + K)) ∧
      ∀ g ∈ P.paths, ∑ c ∈ g, P.a c * t c ≤ gain R ρ (D ∩ U) := by
  let b (c : Cell) := mass X.μ (fiber F P.f c)
  let d (c : Cell) := mass X.μ (fiber F P.f c \ U) + K
  let u := P.future Z R ρ D' F
  let t (c : Cell) := max 0 ((u c - d c) / b c)
  let Y (c : Cell) (B : Finset Pt) := D' ∩ fiber F P.f c ∩ clean R X.μ U B
  have aux (c : Cell) (hc : c ∈ P.cells) (B : Finset Pt) (hs : B ⊆ X.s)
      (hb : ρ * B.card ≤ 1) : t c ≤ gain R (ρ/P.a c) (Y c B) ∧
      u c ≤ b c * t c + d c := by
    have hu : u c ≤ b c * gain R (ρ/P.a c) (Y c B) + d c :=
      P.future_le Z h hp hk hF U D' hc hs hb
    have hn := gain_nonneg R (div_pos hp (P.positive hc)).le (Y c B)
    have hb' : 0 ≤ b c := mass_nonneg X.law ((fiber_sub _ _ _).trans hF)
    rcases hb'.eq_or_lt with he | he
    · rw [←he,zero_mul,zero_add] at hu
      simp only [t,←he,div_zero,max_self,zero_mul,zero_add]
      exact ⟨hn,hu⟩
    · constructor
      · apply max_le hn
        rw [div_le_iff₀ he,mul_comm,sub_le_iff_le_add]
        exact hu
      · rw [←sub_le_iff_le_add,mul_comm]
        exact (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨t, ?_, ?_⟩
  · intro c hc
    have ht := aux c hc ∅ (empty_subset _) (by simp)
    rw [P.frac_mass F hc]
    exact ⟨le_max_left _ _, ht.1.trans (gain_le _ _ _), ht.2⟩
  · intro g hg
    have hm (c : Cell) (hc : c ∈ P.cells) (B : Finset Pt) (hs : B ⊆ X.s)
        (hb : ρ * B.card ≤ 1) :
        ∃ A ⊆ P.toCell (D ∩ U) c, Admissible R A ∧
          (∀ i ∈ A, test R X.μ ρ i) ∧ (∀ i ∈ A, ∀ j ∈ B, ¬clash R X.μ i j) ∧
          P.a c * t c ≤ ρ * A.card ∧ ρ * A.card ≤ P.a c := by
      obtain ⟨A,hA,ha,hw,he⟩ := witness R (ρ/P.a c) (Y c B)
      have hh (i : Pt) (hi : i ∈ A) :
          (i ∈ D' ∧ i ∈ F ∧ P.f i = c) ∧ i ∈ U ∧ ∀ j ∈ B, ¬clash R X.μ i j := by
        simpa only [Y,mem_inter,mem_fiber,mem_clean] using hA hi
      have heq : ρ * A.card = P.a c * ((ρ / P.a c) * A.card) := by
        rw [←mul_assoc,mul_div_cancel₀ _ (P.positive hc).ne']
      refine ⟨A,?_,ha,fun i hi => htest i (hh i hi).1.1 (hh i hi).1.2.1,
        fun i hi => (hh i hi).2.2, ?_, ?_⟩
      · intro i hi
        obtain ⟨⟨hd,hf,hc⟩,hu,_⟩ := hh i hi
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hD hd,hu⟩,mem_fiber.mpr ⟨hF hf,hc⟩⟩
      · rw [heq,←he]
        exact mul_le_mul_of_nonneg_left (aux c hc B hs hb).1 (P.positive hc).le
      · rw [heq]
        exact mul_le_of_le_one_right (P.positive hc).le hw
    obtain ⟨A,hs,_,_,ha,ht,hw⟩ := P.chain_assemble hl t hm hg
    exact ht.trans (gain_ge hp.le hs ha (hw.trans (P.opt.feasible.bound _ hg)))

end Erdos838.Tree.Plan
