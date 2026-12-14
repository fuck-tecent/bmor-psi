import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailMeasure

/-! The elementary symmetric sums over even sizes from six onwards. -/
open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail

theorem sum_inj_le {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (j : α → β) (hj : ∀ i ∈ S, j i ∈ T) (hi : Set.InjOn j S)
    {f : α → ℝ} {g : β → ℝ} (hg : ∀ k ∈ T, 0 ≤ g k)
    (hf : ∀ i ∈ S, f i ≤ g (j i)) : ∑ i ∈ S, f i ≤ ∑ k ∈ T, g k := by
  refine (sum_le_sum hf).trans ?_
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hj) (fun k hk _ => hg k hk)

theorem sum_marked {S T : Finset (Finset ℕ)} (A : Finset ℕ → Finset ℕ)
    (h : ∀ s ∈ S, ∀ i ∈ s, s.erase i ∈ T ∧ i ∈ A (s.erase i))
    (f : Finset ℕ → ℕ → ℝ) (hf : ∀ u ∈ T, ∀ i ∈ A u, 0 ≤ f u i) :
    (∑ s ∈ S, ∑ i ∈ s, f (s.erase i) i) ≤ ∑ u ∈ T, ∑ i ∈ A u, f u i := by
  rw [sum_sigma' S (fun s => s), sum_sigma' T A]
  refine sum_inj_le (fun e => ⟨e.1.erase e.2, e.2⟩) ?_ ?_ ?_ (fun _ _ => le_rfl)
  · intro e he
    rw [mem_sigma] at he ⊢
    exact h e.1 he.1 e.2 he.2
  · rintro ⟨s,i⟩ hs ⟨t,j⟩ ht he
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    obtain ⟨he, rfl⟩ := he
    have hi : i ∈ s := (mem_sigma.mp hs).2
    have hj : i ∈ t := (mem_sigma.mp ht).2
    have hst := congrArg (insert i) he
    rw [insert_erase hi, insert_erase hj] at hst
    rw [hst]
  · intro e he
    exact hf e.1 (mem_sigma.mp he).1 e.2 (mem_sigma.mp he).2

theorem mark_card {S T : Finset (Finset ℕ)} {A : Finset ℕ} {w : ℕ → ℝ} {k : ℕ}
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (ht : ∀ u ∈ T, u ⊆ A)
    (h : ∀ s ∈ S, k ≤ s.card ∧ s ⊆ A ∧ ∀ i ∈ s, s.erase i ∈ T) :
    (k : ℝ) * (∑ s ∈ S, ∏ i ∈ s, w i) ≤
      (∑ u ∈ T, ∏ i ∈ u, w i) * ∑ i ∈ A, w i := by
  calc
    _ ≤ ∑ s ∈ S, ∑ i ∈ s, w i * ∏ j ∈ s.erase i, w j := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => ?_
      rw [sum_congr rfl fun i hi => mul_prod_erase s w hi, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h s hs).1)
        (prod_nonneg fun i hi => hw i ((h s hs).2.1 hi))
    _ ≤ ∑ u ∈ T, ∑ i ∈ A, w i * ∏ j ∈ u, w j :=
      sum_marked (fun _ => A) (fun s hs i hi => ⟨(h s hs).2.2 i hi, (h s hs).2.1 hi⟩)
        (fun u i => w i * ∏ j ∈ u, w j)
        (fun u hu i hi => mul_nonneg (hw i hi) (prod_nonneg fun j hj => hw j (ht u hu hj)))
    _ = _ := by simp_rw [← sum_mul, ← mul_sum]; ring

theorem moment_card {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i) (k : ℕ) :
    (k.factorial : ℝ) * (∑ s ∈ powersetCard k A, ∏ i ∈ s, w i) ≤ (∑ i ∈ A, w i)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := mark_card (S := powersetCard (k+1) A) (T := powersetCard k A)
      (k := k+1) hw (fun _ hu => (mem_powersetCard.mp hu).1) (by
        intro s hs
        obtain ⟨ha, hk⟩ := mem_powersetCard.mp hs
        refine ⟨hk.ge, ha, fun i hi => mem_powersetCard.mpr ⟨(erase_subset _ _).trans ha, ?_⟩⟩
        rw [card_erase_of_mem hi, hk, Nat.add_sub_cancel])
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (k.factorial : ℝ), mul_assoc, pow_succ]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ k.factorial)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih (sum_nonneg hw)

def evenTail (A : Finset ℕ) := A.powerset.filter fun s => 6 ≤ s.card ∧ Even s.card

theorem moment_even {A : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ i ∈ A, 0 ≤ w i)
    (hm : (∑ i ∈ A, w i) ≤ 2.25) :
    (∑ s ∈ evenTail A, ∏ i ∈ s, w i) ≤ 1.101 * (∑ i ∈ A, w i)^6 / 720 := by
  let E := evenTail A
  let U := E.filter (fun s => ¬ s.card = 6)
  let V := A.powerset.filter fun s => 7 ≤ s.card ∧ ¬ Even s.card
  have e_sub : ∀ s ∈ E, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have v_sub : ∀ s ∈ V, s ⊆ A := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have a := mark_card (S := U) (T := V) (k := 8) hw v_sub (by
    intro s hs
    obtain ⟨he,hn⟩ := mem_filter.mp hs
    obtain ⟨_,h6,hev⟩ := mem_filter.mp he
    rw [Nat.even_iff] at hev
    refine ⟨by omega, e_sub s he, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (e_sub s he)), ?_⟩⟩
    rw [card_erase_of_mem hi, Nat.even_iff]
    omega)
  have b := mark_card (S := V) (T := E) (k := 7) hw e_sub (by
    intro s hs
    obtain ⟨_,h7,hev⟩ := mem_filter.mp hs
    rw [Nat.even_iff] at hev
    refine ⟨h7, v_sub s hs, fun i hi => mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (v_sub s hs)), ?_⟩⟩
    rw [card_erase_of_mem hi, Nat.even_iff]
    omega)
  replace a := a.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (v_sub s hs hi)))
  replace b := b.trans (mul_le_mul_of_nonneg_left hm
    (sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (e_sub s hs hi)))
  have ep : 0 ≤ ∑ s ∈ E, ∏ i ∈ s, w i :=
    sum_nonneg fun s hs => prod_nonneg fun i hi => hw i (e_sub s hs hi)
  have mc := moment_card hw 6
  have ke : E.filter (fun s => s.card = 6) = powersetCard 6 A := by
    ext s
    simp only [E, evenTail, mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,e⟩
      exact ⟨⟨h, by rw [e]; norm_num⟩, e⟩
  have hr := sum_filter_add_sum_filter_not E (fun s => s.card = 6) (fun s => ∏ i ∈ s, w i)
  rw [ke] at hr
  change (∑ s ∈ powersetCard 6 A, ∏ i ∈ s, w i) + (∑ s ∈ U, ∏ i ∈ s, w i) =
    (∑ s ∈ E, ∏ i ∈ s, w i) at hr
  norm_num [Nat.factorial] at a b mc
  change (∑ s ∈ E, ∏ i ∈ s, w i) ≤ _
  linarith only [a, b, ep, mc, hr]

end Wang2.Tail
