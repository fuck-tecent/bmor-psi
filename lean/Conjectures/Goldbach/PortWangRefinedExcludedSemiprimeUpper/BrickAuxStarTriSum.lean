import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarGrid
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarStripe
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard

/- BrickAuxStarTriSum -/
section

/-!
Adapted from the Goldbach-Proofs contributors'
WeakChenLi2026S2SieveLower.QuadSum (Apache-2.0). The least label is given by the failure witness. Order the
remaining pair and record the original indices, even when labels coincide.
-/
open Finset
open Wang2.Tail (Measure fee fee_nonneg sum_inj_le)
open scoped Classical
noncomputable section
namespace EXBrick.Star.Tri

variable {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}

private lemma sort_pair (x : ℕ → ℝ) (s : Finset ℕ) (h : s.card = 2) :
    ∃ a b : ℕ, a ∉ ({b} : Finset ℕ) ∧ s = {a,b} ∧ x b ≤ x a := by
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp h
  rcases le_total (x b) (x a) with hba | hba
  · exact ⟨a,b,by simpa using hab,hs,hba⟩
  · exact ⟨b,a,by simpa using hab.symm,hs.trans (pair_comm _ _),hba⟩

private def marked (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ)
    (s : Finset ℕ) (a b t : ℕ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ t ∈ P ∧ s = {t,a,b} ∧ fail (x a) (x b) (x t) ∧
    F s ≤ w a * w b * (w t * fee (x t) (0.5949-x a-x b-3*x t))

private theorem mark (hm : Measure P x w 0.19829) {s : Finset ℕ}
    (h : s.card = 3 ∧ Bad P x w F s) :
    ∃ a b t : ℕ, marked P x w F s a b t := by
  obtain ⟨h₃,hP,_,t,ht,hmin,hgap⟩ := h
  obtain ⟨h₁,h₂,hbad,hF⟩ := hgap
  obtain ⟨a,b,ha,he,hba⟩ := sort_pair x (s.erase t)
    (by rw [card_erase_of_mem ht,h₃])
  have ht' : t ∉ ({a,b} : Finset ℕ) := by rw [← he]; exact notMem_erase _ _
  have hs : s = {t,a,b} := by rw [← he,insert_erase ht]
  have ha' : a ∈ s := by rw [hs]; simp
  have hb' : b ∈ s := by rw [hs]; simp
  have hsum : 0.5949 - (∑ q ∈ s, x q) - 2*x t = 0.5949 - x a - x b - 3*x t := by
    rw [hs,sum_insert ht',sum_insert ha,sum_singleton]
    ring
  rw [hsum] at h₁ h₂ hF
  refine ⟨a,b,t,hP ha',hP hb',hP ht,hs,
    ⟨hm.cap a (hP ha'),hba,hmin b hb',by linarith,h₁,h₂,?_⟩,?_⟩
  · rw [hs,insert_val_of_notMem ht',insert_val_of_notMem ha,singleton_val] at hbad
    exact hbad
  refine hF.trans_eq ?_
  rw [hs,prod_insert ht',prod_insert ha,prod_singleton]
  ring

variable {Fs : Finset (Finset ℕ)} {a b t : Finset ℕ → ℕ}

private theorem sum_ordered (hm : Measure P x w 0.19829)
    (he : ∀ s ∈ Fs, marked P x w F s (a s) (b s) (t s))
    {A B : Finset ℕ} (hA : A ⊆ P) (hB : B ⊆ P)
    (hs : ∀ s ∈ Fs, a s ∈ A ∧ b s ∈ B) :
    ∑ s ∈ Fs, F s ≤ ∑ i ∈ A, ∑ j ∈ B,
      w i * w j * ∑ l ∈ P with fail (x i) (x j) (x l),
        w l * fee (x l) (0.5949 - x i - x j - 3*x l) := by
  let S := (A ×ˢ B ×ˢ P).filter fun v => fail (x v.1) (x v.2.1) (x v.2.2)
  let g (v : ℕ × ℕ × ℕ) := w v.1 * w v.2.1 *
    (w v.2.2 * fee (x v.2.2) (0.5949-x v.1-x v.2.1-3*x v.2.2))
  calc
    _ ≤ ∑ v ∈ S, g v := by
      refine sum_inj_le (fun s => (a s,b s,t s)) ?_ ?_ ?_ ?_
      · intro s h
        obtain ⟨hi,hj⟩ := hs s h
        obtain ⟨_,_,ht,_,hreg,_⟩ := he s h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,ht⟩⟩,hreg⟩
      · intro s h u h' hsu
        simp only [Prod.mk.injEq] at hsu
        obtain ⟨hi,hj,hl⟩ := hsu
        rw [(he s h).2.2.2.1,(he u h').2.2.2.1,hi,hj,hl]
      · rintro ⟨i,j,l⟩ h
        simp only [S,mem_filter,mem_product] at h
        obtain ⟨⟨hi,hj,hl⟩,_,_,_,ht,hgap,_⟩ := h
        exact mul_nonneg (mul_nonneg (hm.nn i (hA hi)) (hm.nn j (hB hj)))
          (mul_nonneg (hm.nn l hl) (fee_nonneg (by linarith) hgap))
      exact fun s h => (he s h).2.2.2.2.2
    _ = _ := by
      simp only [S,g,sum_filter,sum_product,mul_sum,mul_ite_zero]

private theorem fold_grid {α : Type} {S : Finset α} {f : α → ℝ} {n : ℕ}
    {G : ℕ → ℕ → ℝ} (r s : α → ℕ)
    (h : ∀ y ∈ S, r y < n ∧ s y ≤ r y)
    (cell : ∀ (i j : ℕ), i < n → j ≤ i → ∀ U ⊆ S,
      (∀ y ∈ U, r y = i ∧ s y = j) → ∑ y ∈ U, f y ≤ G i j) :
    ∑ y ∈ S, f y ≤ ∑ i ∈ range n, ∑ j ∈ range (i+1), G i j := by
  rw [← sum_fiberwise_of_maps_to (fun y hy => mem_range.mpr (h y hy).1) f]
  refine sum_le_sum fun i hi => ?_
  have h₂ : ∀ y ∈ S.filter (fun y => r y = i), s y ∈ range (i+1) := by
    intro y hy
    obtain ⟨hy',rfl⟩ := mem_filter.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (h y hy').2)
  rw [← sum_fiberwise_of_maps_to h₂ f]
  refine sum_le_sum fun j hj => ?_
  exact cell i j (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hj)) _
    (fun _ h' => (mem_filter.mp (mem_filter.mp h').1).1)
    (fun _ hy => ⟨(mem_filter.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩)

theorem sum_grid {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n)
    (K : ℕ → ℕ → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hb : ∀ {P S : Finset ℕ} {x w : ℕ → ℝ}, Measure P x w 0.19829 → S ⊆ P →
      ∀ (i j : ℕ), i < n → j ≤ i → ∀ (a b : ℝ), mem lo i a → mem lo j b →
      (∀ p ∈ S, fail a b (x p)) →
      (∑ p ∈ S, w p * fee (x p) (0.5949-a-b-3*x p)) ≤ K i j) :
    Estimate 3 (∑ i ∈ range n, ∑ j ∈ range (i+1), wt lo i * wt lo j * K i j) := by
  intro P Fs x w F hm h
  choose! a b t he using fun s hs => mark hm (h s hs)
  refine fold_grid (G := fun i j => wt lo i * wt lo j * K i j)
    (fun s => box lo n (x (a s))) (fun s => box lo n (x (b s))) ?_ ?_
  · intro s hs
    obtain ⟨_,_,_,_,⟨ha,hb,_⟩,_⟩ := he s hs
    exact ⟨box_lt hg ha,box_mono lo n hb⟩
  intro i j hi hj U hU hcells
  let A := stripe lo P x i
  let B := stripe lo P x j
  have hs : ∀ s ∈ U, a s ∈ A ∧ b s ∈ B := by
    intro s h
    obtain ⟨pa,pb,_,_,⟨ha,hb,ht,ht',_⟩,_⟩ := he s (hU h)
    obtain ⟨ea,eb⟩ := hcells s h
    have ha' := box_mem hg ((ht'.trans ht).trans hb) ha
    have hb' := box_mem hg (ht'.trans ht) (hb.trans ha)
    rw [ea] at ha'
    rw [eb] at hb'
    exact ⟨mem_filter.mpr ⟨pa,ha'⟩,mem_filter.mpr ⟨pb,hb'⟩⟩
  have hw (d : ℕ) : 0 ≤ ∑ p ∈ stripe lo P x d, w p :=
    sum_nonneg fun p hp => hm.nn _ (mem_filter.mp hp).1
  refine (sum_ordered hm (fun s h => he s (hU h)) (filter_subset _ _)
    (filter_subset _ _) hs).trans ?_
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ B, w p * w q * K i j := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      refine mul_le_mul_of_nonneg_left
        (hb hm (filter_subset _ _) i j hi hj (x p) (x q)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2
          (fun _ hh => (mem_filter.mp hh).2)) ?_
      exact mul_nonneg (hm.nn _ (mem_filter.mp hp).1) (hm.nn _ (mem_filter.mp hq).1)
    _ = (∑ p ∈ A, w p) * (∑ q ∈ B, w q) * K i j := by
      simp only [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (stripe_le hg hm hi) (stripe_le hg hm (hj.trans_lt hi)) (hw j)
        ((hw i).trans (stripe_le hg hm hi))) (hK i j)

end EXBrick.Star.Tri
end

end
