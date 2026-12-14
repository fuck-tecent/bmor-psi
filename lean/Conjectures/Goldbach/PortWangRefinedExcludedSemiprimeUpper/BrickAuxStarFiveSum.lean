import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarGrid
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarStripe
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard

/- BrickAuxStarFiveSum -/
section

/-!
Adapted from the Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower
module QuadSum (Apache-2.0). We distinguish one least label, then order
the other four, keeping the original indices even when labels coincide.
-/

open Finset
open Wang2.Tail (Measure fee fee_nonneg sum_inj_le)
open scoped Classical
noncomputable section
namespace EXBrick.Star.Five

private theorem sort4 (x : ℕ → ℝ) (s : Finset ℕ) (h : s.card = 4) :
    ∃ a b c d : ℕ, a ∉ ({b,c,d} : Finset ℕ) ∧ b ∉ ({c,d} : Finset ℕ) ∧
      c ∉ ({d} : Finset ℕ) ∧ s = {a,b,c,d} ∧ x b ≤ x a ∧ x c ≤ x b ∧ x d ≤ x c := by
  obtain ⟨a,ha,hmax⟩ := s.exists_max_image x (card_pos.mp (by omega))
  have h₃ : (s.erase a).card = 3 := by rw [card_erase_of_mem ha,h]
  obtain ⟨b,hb,hmax'⟩ := (s.erase a).exists_max_image x (card_pos.mp (by omega))
  have h₂ : ((s.erase a).erase b).card = 2 := by rw [card_erase_of_mem hb,h₃]
  obtain ⟨c,hc,hmax''⟩ := ((s.erase a).erase b).exists_max_image x (card_pos.mp (by omega))
  have h₁ : (((s.erase a).erase b).erase c).card = 1 := by rw [card_erase_of_mem hc,h₂]
  obtain ⟨d,hd⟩ := card_eq_one.mp h₁
  have he : d ∈ ((s.erase a).erase b).erase c := by rw [hd]; exact mem_singleton_self d
  have hb' : (s.erase a).erase b = {c,d} := by rw [← hd,insert_erase hc]
  have ha' : s.erase a = {b,c,d} := by rw [← hb',insert_erase hb]
  refine ⟨a,b,c,d,?_,?_,?_,?_,hmax b (mem_of_mem_erase hb),
    hmax' c (mem_of_mem_erase hc),hmax'' d (mem_of_mem_erase he)⟩
  · rw [← ha']
    exact notMem_erase _ _
  · rw [← hb']
    exact notMem_erase _ _
  · rw [← hd]
    exact notMem_erase _ _
  rw [← ha',insert_erase ha]

private def marked (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ)
    (s : Finset ℕ) (a b c d t : ℕ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ d ∈ P ∧ t ∈ P ∧ s = {t,a,b,c,d} ∧
    fail (x a) (x b) (x c) (x d) (x t) ∧
    F s ≤ w a * w b * w c * w d * (w t * fee (x t) (0.5949-x a-x b-x c-x d-3*x t))

variable {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}

private theorem mark (hm : Measure P x w 0.19829) {s : Finset ℕ}
    (h : s.card = 5 ∧ Bad P x w F s) :
    ∃ a b c d t : ℕ, marked P x w F s a b c d t := by
  obtain ⟨h5,hP,_,t,ht,hmin,h₁,h₂,hbad,hF⟩ := h
  obtain ⟨a,b,c,d,ha,hb,hc,he,hba,hcb,hdc⟩ := sort4 x (s.erase t)
    (by rw [card_erase_of_mem ht,h5])
  have ht' : t ∉ ({a,b,c,d} : Finset ℕ) := by rw [← he]; exact notMem_erase _ _
  have he' : s = {t,a,b,c,d} := by rw [← he,insert_erase ht]
  have ha' : a ∈ s := by rw [he']; simp
  have hb' : b ∈ s := by rw [he']; simp
  have hc' : c ∈ s := by rw [he']; simp
  have hd' : d ∈ s := by rw [he']; simp
  have hsum : 0.5949 - (∑ q ∈ s, x q) - 2*x t = 0.5949-x a-x b-x c-x d-3*x t := by
    rw [he',sum_insert ht',sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton]
    ring
  rw [hsum] at h₁ h₂ hF
  refine ⟨a,b,c,d,t,hP ha',hP hb',hP hc',hP hd',hP ht,he',
    ⟨hm.cap a (hP ha'),hba,hcb,hdc,hmin d hd',by linarith only [h₁,h₂],h₁,h₂,?_⟩,?_⟩
  · rw [he',insert_val_of_notMem ht',insert_val_of_notMem ha,insert_val_of_notMem hb,
      insert_val_of_notMem hc,singleton_val] at hbad
    simp only [Multiset.map_cons,Multiset.map_singleton] at hbad
    exact hbad
  refine hF.trans_eq ?_
  rw [he',prod_insert ht',prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
  ring

variable {Fs : Finset (Finset ℕ)} {a b c d t : Finset ℕ → ℕ}

private theorem sum_ordered (hm : Measure P x w 0.19829)
    (he : ∀ s ∈ Fs, marked P x w F s (a s) (b s) (c s) (d s) (t s))
    {A B C D : Finset ℕ} (hA : A ⊆ P) (hB : B ⊆ P) (hC : C ⊆ P) (hD : D ⊆ P)
    (hs : ∀ s ∈ Fs, a s ∈ A ∧ b s ∈ B ∧ c s ∈ C ∧ d s ∈ D) :
    ∑ s ∈ Fs, F s ≤ ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D,
      w i * w j * w k * w l * ∑ m ∈ P with fail (x i) (x j) (x k) (x l) (x m),
        w m * fee (x m) (0.5949-x i-x j-x k-x l-3*x m) := by
  let S := (A ×ˢ B ×ˢ C ×ˢ D ×ˢ P).filter fun v =>
    fail (x v.1) (x v.2.1) (x v.2.2.1) (x v.2.2.2.1) (x v.2.2.2.2)
  let g (v : ℕ × ℕ × ℕ × ℕ × ℕ) := w v.1 * w v.2.1 * w v.2.2.1 * w v.2.2.2.1 *
    (w v.2.2.2.2 * fee (x v.2.2.2.2)
      (0.5949-x v.1-x v.2.1-x v.2.2.1-x v.2.2.2.1-3*x v.2.2.2.2))
  calc
    _ ≤ ∑ v ∈ S, g v := by
      refine sum_inj_le (fun s => (a s,b s,c s,d s,t s)) ?_ ?_ ?_ ?_
      · intro s h
        obtain ⟨hi,hj,hk,hl⟩ := hs s h
        obtain ⟨_,_,_,_,ht,_,hreg,_⟩ := he s h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr
          ⟨hj,mem_product.mpr ⟨hk,mem_product.mpr ⟨hl,ht⟩⟩⟩⟩,hreg⟩
      · intro s h u h' hsu
        simp only [Prod.mk.injEq] at hsu
        obtain ⟨hi,hj,hk,hl,ht⟩ := hsu
        rw [(he s h).2.2.2.2.2.1,(he u h').2.2.2.2.2.1,hi,hj,hk,hl,ht]
      · rintro ⟨i,j,k,l,m⟩ h
        simp only [S,mem_filter,mem_product] at h
        obtain ⟨⟨hi,hj,hk,hl,hm'⟩,_,_,_,_,_,ht,hgap,_⟩ := h
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm.nn i (hA hi))
          (hm.nn j (hB hj))) (hm.nn k (hC hk))) (hm.nn l (hD hl)))
          (mul_nonneg (hm.nn m hm') (fee_nonneg (by linarith only [ht]) hgap))
      exact fun s h => (he s h).2.2.2.2.2.2.2
    _ = _ := by simp only [S,g,sum_filter,sum_product,mul_sum,mul_ite_zero]

private theorem fold_one {α : Type} {S : Finset α} {f : α → ℝ} {n : ℕ}
    {G : ℕ → ℝ} (r : α → ℕ) (h : ∀ y ∈ S, r y < n)
    (cell : ∀ i < n, ∀ U ⊆ S, (∀ y ∈ U, r y = i) → ∑ y ∈ U, f y ≤ G i) :
    ∑ y ∈ S, f y ≤ ∑ i ∈ range n, G i := by
  rw [← sum_fiberwise_of_maps_to (fun y hy => mem_range.mpr (h y hy)) f]
  refine sum_le_sum fun i hi => cell i (mem_range.mp hi) _ (filter_subset _ _) ?_
  exact fun _ hh => (mem_filter.mp hh).2

private theorem fold_grid {α : Type} {S : Finset α} {f : α → ℝ} {n : ℕ}
    {G : ℕ → ℕ → ℕ → ℕ → ℝ} (r s t u : α → ℕ)
    (h : ∀ y ∈ S, r y < n ∧ s y ≤ r y ∧ t y ≤ s y ∧ u y ≤ t y)
    (cell : ∀ (i j k l : ℕ), i < n → j ≤ i → k ≤ j → l ≤ k → ∀ U ⊆ S,
      (∀ y ∈ U, r y = i ∧ s y = j ∧ t y = k ∧ u y = l) → ∑ y ∈ U, f y ≤ G i j k l) :
    ∑ y ∈ S, f y ≤ ∑ i ∈ range n, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1),
      ∑ l ∈ range (k+1), G i j k l := by
  refine fold_one r (fun y hy => (h y hy).1) ?_
  intro i hi A hA ea
  refine fold_one s (fun y hy => Nat.lt_succ_of_le ((h y (hA hy)).2.1.trans_eq (ea y hy))) ?_
  intro j hj B hB eb
  refine fold_one t (fun y hy => Nat.lt_succ_of_le ((h y (hA (hB hy))).2.2.1.trans_eq
    (eb y hy))) ?_
  intro k hk C hC ec
  refine fold_one u (fun y hy => Nat.lt_succ_of_le ((h y (hA (hB (hC hy)))).2.2.2.trans_eq
    (ec y hy))) ?_
  intro l hl U hU eu
  exact cell i j k l hi (Nat.le_of_lt_succ hj) (Nat.le_of_lt_succ hk) (Nat.le_of_lt_succ hl)
    U (fun _ hy => hA (hB (hC (hU hy)))) (fun y hy =>
      ⟨ea y (hB (hC (hU hy))),eb y (hC (hU hy)),ec y (hU hy),eu y hy⟩)

theorem sum_grid {lo : ℕ → ℕ} {n : ℕ} (hg : Grid lo n)
    (K : ℕ → ℕ → ℕ → ℕ → ℝ) (hK : ∀ i j k l, 0 ≤ K i j k l)
    (hb : ∀ {P S : Finset ℕ} {x w : ℕ → ℝ}, Measure P x w 0.19829 → S ⊆ P →
      ∀ (i j k l : ℕ), i < n → j ≤ i → k ≤ j → l ≤ k →
      ∀ (a b c d : ℝ), mem lo i a → mem lo j b → mem lo k c → mem lo l d →
      (∀ p ∈ S, fail a b c d (x p)) →
      (∑ p ∈ S, w p * fee (x p) (0.5949-a-b-c-d-3*x p)) ≤ K i j k l) :
    Estimate 5 (∑ i ∈ range n, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), ∑ l ∈ range (k+1),
      wt lo i * wt lo j * wt lo k * wt lo l * K i j k l) := by
  intro P Fs x w F hm h
  choose! a b c d t he using fun s hs => mark hm (h s hs)
  refine fold_grid (G := fun i j k l => wt lo i * wt lo j * wt lo k * wt lo l * K i j k l)
    (fun s => box lo n (x (a s))) (fun s => box lo n (x (b s)))
    (fun s => box lo n (x (c s))) (fun s => box lo n (x (d s))) ?_ ?_
  · intro s hs
    obtain ⟨_,_,_,_,_,_,⟨ha,hb,hc,hd,_⟩,_⟩ := he s hs
    exact ⟨box_lt hg ha,box_mono lo n hb,box_mono lo n hc,box_mono lo n hd⟩
  intro i j k l hi hj hk hl U hU hcells
  let A := stripe lo P x i
  let B := stripe lo P x j
  let C := stripe lo P x k
  let D := stripe lo P x l
  have hs : ∀ s ∈ U, a s ∈ A ∧ b s ∈ B ∧ c s ∈ C ∧ d s ∈ D := by
    intro s h
    obtain ⟨pa,pb,pc,pd,_,_,⟨ha,hb,hc,hd,ht,ht',_⟩,_⟩ := he s (hU h)
    obtain ⟨ea,eb,ec,ed⟩ := hcells s h
    have ha' := box_mem hg ((((ht'.trans ht).trans hd).trans hc).trans hb) ha
    have hb' := box_mem hg (((ht'.trans ht).trans hd).trans hc) (hb.trans ha)
    have hc' := box_mem hg ((ht'.trans ht).trans hd) (hc.trans (hb.trans ha))
    have hd' := box_mem hg (ht'.trans ht) (hd.trans (hc.trans (hb.trans ha)))
    rw [ea] at ha'
    rw [eb] at hb'
    rw [ec] at hc'
    rw [ed] at hd'
    exact ⟨mem_filter.mpr ⟨pa,ha'⟩,mem_filter.mpr ⟨pb,hb'⟩,
      mem_filter.mpr ⟨pc,hc'⟩,mem_filter.mpr ⟨pd,hd'⟩⟩
  have hw (m : ℕ) : 0 ≤ ∑ p ∈ stripe lo P x m, w p :=
    sum_nonneg fun p hp => hm.nn _ (mem_filter.mp hp).1
  refine (sum_ordered hm (fun s h => he s (hU h)) (filter_subset _ _)
    (filter_subset _ _) (filter_subset _ _) (filter_subset _ _) hs).trans ?_
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, ∑ u ∈ D, w p * w q * w r * w u * K i j k l := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr =>
        sum_le_sum fun u hu => ?_
      refine mul_le_mul_of_nonneg_left
        (hb hm (filter_subset _ _) i j k l hi hj hk hl (x p) (x q) (x r) (x u)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hr).2 (mem_filter.mp hu).2
          (fun _ hh => (mem_filter.mp hh).2)) ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (hm.nn _ (mem_filter.mp hp).1)
        (hm.nn _ (mem_filter.mp hq).1)) (hm.nn _ (mem_filter.mp hr).1))
        (hm.nn _ (mem_filter.mp hu).1)
    _ = (∑ p ∈ A, w p) * (∑ q ∈ B, w q) * (∑ r ∈ C, w r) * (∑ u ∈ D, w u) * K i j k l := by
      simp only [← sum_mul,← mul_sum]
    _ ≤ _ := by
      have bi := stripe_le hg hm hi
      have bj := stripe_le hg hm (hj.trans_lt hi)
      have bk := stripe_le hg hm (hk.trans_lt (hj.trans_lt hi))
      have bl := stripe_le hg hm (hl.trans_lt (hk.trans_lt (hj.trans_lt hi)))
      have pi := (hw i).trans bi
      have pj := (hw j).trans bj
      have pk := (hw k).trans bk
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (mul_le_mul bi bj (hw j) pi) bk (hw k) (mul_nonneg pi pj))
          bl (hw l) (mul_nonneg (mul_nonneg pi pj) pk)) (hK i j k l)

end EXBrick.Star.Five
end

end
