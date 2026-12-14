import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctState

/- The two endpoint identities for smooth's four-slot argument. At the initial
state the only active labels are the central factor and two disjoint copies of
the other seven edges. At the last state exactly eight factors are centred. -/

namespace GBDiag.Oct.Clone
open Finset
open scoped BigOperators Classical

private def central : Label := seedLabel (origin,false)
private def seeds : Finset (Edge × Bool) := univ.erase origin ×ˢ univ

private theorem central_not_image : central ∉ seeds.image seedLabel := by
  intro ha
  obtain ⟨t,ht,he⟩ := mem_image.mp ha
  have heq : t.1 = origin := congrArg shape he
  exact (mem_erase.mp (mem_product.mp ht).1).1 heq

private theorem seed_mem {a : Label} (ha : Active ∅ a) :
    a ∈ insert central (seeds.image seedLabel) := by
  obtain ⟨b,hb⟩ := seed_of_active ha
  by_cases he : shape a = origin
  · rw [he] at hb
    have heq : seedLabel (origin,b) = central := by
      funext i
      simp [central,seedLabel,origin]
    exact mem_insert.mpr (Or.inl (hb.symm.trans heq))
  · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(shape a,b),?_,hb⟩))
    exact mem_product.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,mem_univ _⟩

variable {G : Type} [AddCommGroup G]

private theorem initial_product (ρ : G → ℝ) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) (X : Table G) :
    (∏ a, factor ρ h W ∅ a (takeRow X a)) = (ρ (∑ i, X (i,false,false)) - 1) *
      ∏ t ∈ seeds, h t.1 (takeRow X (seedLabel t)) := by
  let F (a : Label) := factor ρ h W ∅ a (takeRow X a)
  have he : (∏ a ∈ insert central (seeds.image seedLabel), F a) = ∏ a, F a := by
    apply prod_subset (subset_univ _)
    intro a _ ha
    exact ite_eq_right (mt seed_mem ha)
  change (∏ a, F a) = _
  rw [← he, prod_insert central_not_image, prod_image (show Set.InjOn seedLabel
    (↑seeds : Set (Edge × Bool)) from seedLabel_inj)]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun t ht => ?_)
  · simp only [F,factor,central,active_seed,shape_seed,ite_true]
    rfl
  · have hn : t.1 ≠ origin := (mem_erase.mp (mem_product.mp ht).1).1
    have hh : ¬ Hit ∅ t.1 := by simp [Hit]
    simp only [F,factor,active_seed,shape_seed,hn,hh,ite_true,ite_false]

theorem value_empty [Fintype G] (ρ : G → ℝ) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) :
    value ρ h W ∅ = 𝔼 y, (ρ (∑ i, y i) - 1) * (dens h y) ^ 2 := by
  rw [two_averages (fun y => ρ (∑ i, y i) - 1)]
  exact expect_congr rfl fun X _ => initial_product ρ h W X

private theorem mixed {I J : Type} [Fintype I] [DecidableEq J] (u : I → J → ℝ)
    {η : ℝ} (hg : ∀ A : Finset J, |(𝔼 X, ∏ a ∈ A, u X a) - 1| ≤ η)
    (A B : Finset J) (hd : Disjoint A B) :
    |(𝔼 X, (∏ a ∈ A, u X a) * ∏ b ∈ B, (u X b - 1)) -
      (if B = ∅ then 1 else 0)| ≤ 2 ^ B.card * η := by
  induction B using Finset.induction_on generalizing A with
  | empty => simpa only [prod_empty,mul_one,ite_true,card_empty,pow_zero,one_mul] using hg A
  | @insert b B hb ih =>
    obtain ⟨ha,hd'⟩ := disjoint_insert_right.mp hd
    have h₀ := ih A hd'
    have h₁ := ih (insert b A) (disjoint_insert_left.mpr ⟨hb,hd'⟩)
    have he : (𝔼 X, (∏ a ∈ A, u X a) * ∏ c ∈ insert b B, (u X c - 1)) =
        (𝔼 X, (∏ a ∈ insert b A, u X a) * ∏ c ∈ B, (u X c - 1)) -
         𝔼 X, (∏ a ∈ A, u X a) * ∏ c ∈ B, (u X c - 1) := by
      rw [← expect_sub_distrib]
      refine expect_congr rfl fun X _ => ?_
      rw [prod_insert hb,prod_insert ha]
      ring
    rw [he,ite_eq_right (insert_ne_empty _ _),sub_zero,card_insert_of_notMem hb,pow_succ]
    rw [← sub_sub_sub_cancel_right _ _ (if B = ∅ then (1:ℝ) else 0)]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₀).trans_eq (by ring))

private def centred : Finset Label := univ.filter (fun a => shape a = origin)

private theorem card_centred : centred.card = 8 := by
  have h : centred.card = (univ : Finset Edge).card := by
    refine card_bij (fun a _ i => (a i).2) (fun _ _ => mem_univ _) ?_ ?_
    · intro a ha b hb h
      have he : shape a = shape b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact funext fun i => Prod.ext (congrFun he i) (congrFun h i)
    · intro e _
      refine ⟨fun i => (false, e i), mem_filter.mpr ⟨mem_univ _,rfl⟩, rfl⟩
  rw [h,card_univ]
  simp [Edge]

private noncomputable def plain (W : Finset Edge) : Finset Label :=
  univ.filter (fun a => Active univ a ∧ shape a ≠ origin ∧ shape a ∈ W)

private theorem final_product (ρ : G → ℝ) (h : Edge → Trip G → ℝ)
    (W : Finset Edge) (X : Table G) :
    (∏ a, factor ρ h W univ a (takeRow X a)) =
      (∏ a ∈ plain W, ρ (∑ i, X (i,a i))) *
      ∏ a ∈ centred, (ρ (∑ i, X (i,a i)) - 1) := by
  simp only [plain,centred,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun a _ => ?_
  by_cases he : shape a = origin
  · have ha : Active univ a := by
      refine ⟨false,fun i => ?_⟩
      have hf : (a i).1 = false := congrFun he i
      simp [hf]
    simp [factor,ha,he,takeRow]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have hh : Hit univ (shape a) := ⟨i,mem_univ _,Bool.eq_true_of_not_eq_false hi⟩
    simp only [factor,he,hh,ite_true,ite_false,major,mul_one,takeRow]
    by_cases ha : Active univ a <;> simp [ha,he]

private theorem mixed_eight {I J : Type} [Fintype I] [DecidableEq J] (u : I → J → ℝ)
    {η : ℝ} (hg : ∀ A : Finset J, |(𝔼 X, ∏ a ∈ A, u X a) - 1| ≤ η)
    (A B : Finset J) (hd : Disjoint A B) (hc : B.card = 8) :
    |𝔼 X, (∏ a ∈ A, u X a) * ∏ b ∈ B, (u X b - 1)| ≤ 256 * η := by
  have hm := mixed u hg A B hd
  have hn : B ≠ ∅ := (card_pos.mp (show 0 < B.card by omega)).ne_empty
  rw [ite_eq_right hn,sub_zero,hc,show (2:ℝ)^8 = 256 by norm_num] at hm
  exact hm

theorem value_full [Fintype G] {ρ : G → ℝ} {η : ℝ} (hlf : Grid ρ η)
    (h : Edge → Trip G → ℝ) (W : Finset Edge) :
    |value ρ h W univ| ≤ 256 * η := by
  have hd : Disjoint (plain W) centred := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp ha).2.2.1 (mem_filter.mp hb).2
  unfold value
  simp_rw [final_product]
  exact mixed_eight (fun (X : Table G) (a : Label) => ρ (∑ i, X (i,a i)))
    hlf.2 (plain W) centred hd card_centred

end GBDiag.Oct.Clone
