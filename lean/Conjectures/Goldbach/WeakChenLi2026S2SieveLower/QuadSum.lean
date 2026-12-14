import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard

/-! Give a four-element set a unique recorded order after choosing a least
element. Ties of the real labels do not identify the underlying indices. -/

open Finset
open scoped Classical
noncomputable section
namespace Wang2.Tail.Quad

private theorem sort3 (x : ℕ → ℝ) (s : Finset ℕ) (h : s.card = 3) :
    ∃ a b c : ℕ, a ∉ ({b,c} : Finset ℕ) ∧ b ≠ c ∧ s = {a,b,c} ∧ x c ≤ x b ∧ x b ≤ x a := by
  obtain ⟨a,ha,hmax⟩ := s.exists_max_image x (card_pos.mp (by omega))
  have h₂ : (s.erase a).card = 2 := by rw [card_erase_of_mem ha,h]
  obtain ⟨b,hb,hmax'⟩ := (s.erase a).exists_max_image x (card_pos.mp (by omega))
  have h₁ : ((s.erase a).erase b).card = 1 := by rw [card_erase_of_mem hb,h₂]
  obtain ⟨c,hc⟩ := card_eq_one.mp h₁
  have he : c ∈ (s.erase a).erase b := by rw [hc]; exact mem_singleton_self c
  have ha' : s.erase a = {b,c} := by rw [← hc,insert_erase hb]
  have hbc := mem_erase.mp he
  refine ⟨a,b,c,?_,hbc.1.symm,?_,hmax' c hbc.2,hmax b (mem_of_mem_erase hb)⟩
  · rw [←ha']
    exact notMem_erase _ _
  rw [←ha',insert_erase ha]

variable {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}

private theorem mark (hm : Measure P x w 0.16182) {s : Finset ℕ}
    (h : s.card = 4 ∧ Bad P x w F s) :
    ∃ a b c t : ℕ, a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ t ∈ P ∧
      s = {t,a,b,c} ∧ fail (x a) (x b) (x c) (x t) ∧
      F s ≤ w a * w b * w c * (w t * fee (x t) (0.58002-x a-x b-x c-3*x t)) := by
  obtain ⟨h4,hP,_,hpair,t,ht,hmin,_,h₁,h₂,hbad,hF⟩ := h
  obtain ⟨a,b,c,ha,hbc,he,hcb,hba⟩ := sort3 x (s.erase t)
    (by rw [card_erase_of_mem ht, h4])
  have ht' : t ∉ ({a,b,c} : Finset ℕ) := by rw [← he]; exact notMem_erase _ _
  have hbc' : b ∉ ({c} : Finset ℕ) := by simpa using hbc
  have he' : s = {t,a,b,c} := by rw [← he,insert_erase ht]
  have ha' : a ∈ s := by rw [he']; simp
  have hb' : b ∈ s := by rw [he']; simp
  have hc' : c ∈ s := by rw [he']; simp
  have hpair' := hpair a ha' b hb' (by intro e; apply ha; rw [e]; simp) hba
  have hsum : 0.58002 - (∑ q ∈ s, x q) - 2*x t = 0.58002 - x a - x b - x c - 3*x t := by
    rw [he',sum_insert ht',sum_insert ha,sum_insert hbc',sum_singleton]
    ring
  rw [hsum] at h₁ h₂ hF
  refine ⟨a,b,c,t,hP ha',hP hb', hP hc', hP ht, he',
    ⟨hm.cap a (hP ha'),hba,hcb,hmin c hc',by linarith,hpair',h₁,h₂,?_⟩,?_⟩
  · rw [he',insert_val_of_notMem ht',insert_val_of_notMem ha,insert_val_of_notMem hbc',singleton_val] at hbad
    simp only [Multiset.map_cons,Multiset.map_singleton] at hbad
    rw [Multiset.cons_swap (x c) (x t), Multiset.cons_swap (x b) (x t),
      Multiset.cons_swap (x a) (x t)]
    exact hbad
  refine hF.trans_eq ?_
  rw [he',prod_insert ht',prod_insert ha,prod_insert hbc',prod_singleton]
  ring

private def marked (P : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ)
    (s : Finset ℕ) (a b c t : ℕ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ t ∈ P ∧ s = {t,a,b,c} ∧ fail (x a) (x b) (x c) (x t) ∧
    F s ≤ w a * w b * w c * (w t * fee (x t) (0.58002-x a-x b-x c-3*x t))

variable {Fs : Finset (Finset ℕ)} {a b c t : Finset ℕ → ℕ}

private theorem sum_ordered (hm : Measure P x w 0.16182)
    (he : ∀ s ∈ Fs, marked P x w F s (a s) (b s) (c s) (t s))
    {A B C : Finset ℕ} (hA : A ⊆ P) (hB : B ⊆ P) (hC : C ⊆ P)
    (hs : ∀ s ∈ Fs, a s ∈ A ∧ b s ∈ B ∧ c s ∈ C) :
    ∑ s ∈ Fs, F s ≤ ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C,
      w i * w j * w k * ∑ l ∈ P with fail (x i) (x j) (x k) (x l),
        w l * fee (x l) (0.58002 - x i - x j - x k - 3*x l) := by
  let S := (A ×ˢ B ×ˢ C ×ˢ P).filter fun v =>
    fail (x v.1) (x v.2.1) (x v.2.2.1) (x v.2.2.2)
  let g (v : ℕ × ℕ × ℕ × ℕ) := w v.1 * w v.2.1 * w v.2.2.1 *
    (w v.2.2.2 * fee (x v.2.2.2) (0.58002-x v.1-x v.2.1-x v.2.2.1-3*x v.2.2.2))
  calc
    _ ≤ ∑ v ∈ S, g v := by
      refine sum_inj_le (fun s => (a s,b s,c s,t s)) ?_ ?_ ?_ ?_
      · intro s h
        obtain ⟨hi,hj,hk⟩ := hs s h
        obtain ⟨_,_,_,ht,_,hreg,_⟩ := he s h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr
          ⟨hj,mem_product.mpr ⟨hk,ht⟩⟩⟩,hreg⟩
      · intro s h u h' hsu
        simp only [Prod.mk.injEq] at hsu
        obtain ⟨hi,hj,hk,hl⟩ := hsu
        rw [(he s h).2.2.2.2.1,(he u h').2.2.2.2.1,hi,hj,hk,hl]
      · rintro ⟨i,j,k,l⟩ h
        simp only [S,mem_filter, mem_product] at h
        obtain ⟨⟨hi,hj,hk,hl⟩,_,_,_,_,_,ht,hgap,_⟩ := h
        exact mul_nonneg (mul_nonneg (mul_nonneg (hm.nn i (hA hi))
          (hm.nn j (hB hj))) (hm.nn k (hC hk)))
          (mul_nonneg (hm.nn l hl) (fee_nonneg (by linarith) hgap))
      exact fun s h => (he s h).2.2.2.2.2.2
    _ = _ := by
      simp only [S,g,sum_filter,sum_product,mul_sum,mul_ite_zero]

private def box (y : ℝ) := ⌊(y*10^6-17200)/3750⌋₊

private lemma box_mono : Monotone box := by
  intro u v h
  apply Nat.floor_mono
  linarith

private lemma box_lt {y : ℝ} (hy : y ≤ 0.16182) : box y < 39 := by
  rw [box,Nat.floor_lt' (by decide)]
  norm_num
  linarith

private lemma box_mem {y : ℝ} (hl : 0.0172 ≤ y) (hu : y ≤ 0.16182) : mem (box y) y := by
  have h₁ := Nat.floor_le (show 0 ≤ (y*10^6-17200)/3750 by linarith)
  have h₂ := Nat.lt_floor_add_one ((y*10^6-17200)/3750)
  change (box y : ℝ) ≤ _ at h₁
  change _ < (box y : ℝ) + 1 at h₂
  unfold mem hi lo
  push_cast
  rw [div_le_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
  exact ⟨(min_le_left _ _).trans (by linarith), le_min (by linarith) (by linarith)⟩

private def stripe (P : Finset ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  P.filter fun p => (lo i:ℝ)/10^6 ≤ x p ∧ x p ≤ (hi i:ℝ)/10^6

private lemma stripe_le (hm : Measure P x w 0.16182) (i : ℕ) :
    ∑ p ∈ stripe P x i, w p ≤ mass i := by
  have h₁ : (17200:ℝ) ≤ lo i := by exact_mod_cast (show 17200 ≤ lo i by unfold lo; omega)
  have h₂ : (lo i:ℝ) ≤ hi i := by exact_mod_cast (show lo i ≤ hi i by unfold hi lo; omega)
  have h₃ : (hi i:ℝ) ≤ 161820 := by exact_mod_cast (show hi i ≤ 161820 by unfold hi lo; omega)
  have hp : (0:ℝ) < lo i := by linarith
  have hb : (0:ℝ) < hi i := hp.trans_le h₂
  refine (hm.weights ((lo i:ℝ)/10^6) ((hi i:ℝ)/10^6)
    (by linarith) (by linarith) (by linarith)).trans ?_
  rw [div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^6 ≠ 0)]
  unfold mass
  refine add_le_add ?_ le_rfl
  refine (Real.log_le_sub_one_of_pos (div_pos hb hp)).trans ?_
  rw [sub_div,div_self hp.ne']

private theorem fold_grid {α : Type} {S : Finset α} {f : α → ℝ}
    {G : ℕ → ℕ → ℕ → ℝ} (r s t : α → ℕ)
    (h : ∀ y ∈ S, r y < 39 ∧ s y ≤ r y ∧ t y ≤ s y)
    (cell : ∀ (i j k : ℕ), i < 39 → j ≤ i → k ≤ j → ∀ U ⊆ S,
      (∀ y ∈ U, r y = i ∧ s y = j ∧ t y = k) → ∑ y ∈ U, f y ≤ G i j k) :
    ∑ y ∈ S, f y ≤ ∑ i ∈ range 39, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1), G i j k := by
  rw [← sum_fiberwise_of_maps_to (fun y hy => mem_range.mpr (h y hy).1) f]
  refine sum_le_sum fun i hi => ?_
  have H₂ : ∀ y ∈ S.filter (fun y => r y = i), s y ∈ range (i+1) := by
    intro y hy
    obtain ⟨hy',rfl⟩ := mem_filter.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (h y hy').2.1)
  rw [← sum_fiberwise_of_maps_to H₂ f]
  refine sum_le_sum fun j hj => ?_
  have H₃ : ∀ y ∈ (S.filter (fun y => r y = i)).filter (fun y => s y = j),
      t y ∈ range (j+1) := by
    intro y hy
    obtain ⟨hy',rfl⟩ := mem_filter.mp hy
    exact mem_range.mpr (Nat.lt_succ_of_le (h y (mem_filter.mp hy').1).2.2)
  rw [← sum_fiberwise_of_maps_to H₃ f]
  refine sum_le_sum fun k hk => ?_
  exact cell i j k (mem_range.mp hi) (Nat.le_of_lt_succ (mem_range.mp hj))
    (Nat.le_of_lt_succ (mem_range.mp hk)) _
    (fun _ h' => (mem_filter.mp (mem_filter.mp (mem_filter.mp h').1).1).1)
    (by
      intro y hy
      simp only [mem_filter] at hy
      exact ⟨hy.1.1.2,hy.1.2,hy.2⟩)

theorem sum_grid (K : ℕ → ℕ → ℕ → ℝ) (hK : ∀ i j k, 0 ≤ K i j k)
    (hb : ∀ {P S : Finset ℕ} {x w : ℕ → ℝ}, Measure P x w 0.16182 → S ⊆ P →
      ∀ (i j k : ℕ), i < 39 → j ≤ i → k ≤ j →
      ∀ (a b c : ℝ), mem i a → mem j b → mem k c →
      (∀ p ∈ S, fail a b c (x p)) →
      (∑ p ∈ S, w p * fee (x p) (0.58002-a-b-c-3*x p)) ≤ K i j k) :
    Estimate 4 (∑ i ∈ range 39, ∑ j ∈ range (i+1), ∑ k ∈ range (j+1),
      mass i * mass j * mass k * K i j k) := by
  intro P Fs x w F hm h
  choose! a b c t hM using fun s hs => mark hm (h s hs)
  have he : ∀ s ∈ Fs, marked P x w F s (a s) (b s) (c s) (t s) := hM
  refine fold_grid (G := fun i j k => mass i * mass j * mass k * K i j k)
    (fun s => box (x (a s))) (fun s => box (x (b s))) (fun s => box (x (c s))) ?_ ?_
  · intro s hs
    obtain ⟨_,_,_,_,_,⟨ha,hb,hc,_⟩,_⟩ := he s hs
    exact ⟨box_lt ha,box_mono hb,box_mono hc⟩
  intro i j k hi hj hk U hU hcells
  let A := stripe P x i
  let B := stripe P x j
  let C := stripe P x k
  have hs : ∀ s ∈ U, a s ∈ A ∧ b s ∈ B ∧ c s ∈ C := by
    intro s h
    obtain ⟨pa,pb,pc,_,_,⟨ha,hb,hc,ht,ht',_⟩,_⟩ := he s (hU h)
    obtain ⟨ea,eb,ec⟩ := hcells s h
    have ha' := box_mem (((ht'.trans ht).trans hc).trans hb) ha
    have hb' := box_mem ((ht'.trans ht).trans hc) (hb.trans ha)
    have hc' := box_mem (ht'.trans ht) (hc.trans (hb.trans ha))
    rw [ea] at ha'
    rw [eb] at hb'
    rw [ec] at hc'
    exact ⟨mem_filter.mpr ⟨pa,ha'⟩,mem_filter.mpr ⟨pb,hb'⟩,mem_filter.mpr ⟨pc,hc'⟩⟩
  have hw (d : ℕ) : 0 ≤ ∑ p ∈ stripe P x d, w p :=
    sum_nonneg fun p hp => hm.nn _ (mem_filter.mp hp).1
  refine (sum_ordered hm (fun s h => he s (hU h)) (filter_subset _ _)
    (filter_subset _ _) (filter_subset _ _) hs).trans ?_
  calc
    _ ≤ ∑ p ∈ A, ∑ q ∈ B, ∑ r ∈ C, w p * w q * w r * K i j k := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
      refine mul_le_mul_of_nonneg_left
        (hb hm (filter_subset _ _) i j k hi hj hk (x p) (x q) (x r)
          (mem_filter.mp hp).2 (mem_filter.mp hq).2 (mem_filter.mp hr).2
          (fun _ hh => (mem_filter.mp hh).2)) ?_
      exact mul_nonneg (mul_nonneg (hm.nn _ (mem_filter.mp hp).1)
        (hm.nn _ (mem_filter.mp hq).1)) (hm.nn _ (mem_filter.mp hr).1)
    _ = (∑ p ∈ A, w p) * (∑ q ∈ B, w q) * (∑ r ∈ C, w r) * K i j k := by
      simp only [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (stripe_le hm i) (stripe_le hm j) (hw j)
        ((hw i).trans (stripe_le hm i))) (stripe_le hm k) (hw k)
        (mul_nonneg ((hw i).trans (stripe_le hm i)) ((hw j).trans (stripe_le hm j))))
      (hK i j k)

end Wang2.Tail.Quad
end
