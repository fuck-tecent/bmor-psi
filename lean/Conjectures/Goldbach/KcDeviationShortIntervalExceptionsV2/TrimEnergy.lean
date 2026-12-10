import Mathlib

open Finset
open scoped Pointwise BigOperators
namespace ShortIntervalExceptions.TrimEnergy

/-- Mass of ordered pairs with a prescribed sum. -/
noncomputable def pairs (F : Finset ℤ) (f g : ℤ → ℝ) (s : ℤ) :=
  ∑ a ∈ F, ∑ b ∈ F, if a+b=s then f a*g b else 0

lemma pairs_comm (F : Finset ℤ) (f g : ℤ → ℝ) (s : ℤ) :
    pairs F f g s = pairs F g f s := by
  unfold pairs
  rw [Finset.sum_comm]
  simp only [add_comm, mul_comm]

lemma pairs_nonneg (F : Finset ℤ) {f g : ℤ → ℝ} (hf : ∀ a ∈ F, 0 ≤ f a)
    (hg : ∀ a ∈ F, 0 ≤ g a) (s : ℤ) : 0 ≤ pairs F f g s :=
  sum_nonneg fun a ha => sum_nonneg fun b hb => by
    split_ifs <;> simp [mul_nonneg (hf a ha) (hg b hb)]

lemma pairs_mono (F : Finset ℤ) {f g f' g' : ℤ → ℝ} (hf : ∀ a ∈ F, 0 ≤ f a)
    (hg : ∀ a ∈ F, 0 ≤ g a) (h₁ : ∀ a ∈ F, f a ≤ f' a)
    (h₂ : ∀ a ∈ F, g a ≤ g' a) (s : ℤ) :
    pairs F f g s ≤ pairs F f' g' s :=
  sum_le_sum fun a ha => sum_le_sum fun b hb => by
    split_ifs <;> first | exact le_rfl | exact mul_le_mul (h₁ a ha) (h₂ b hb) (hg b hb) ((hf a ha).trans (h₁ a ha))

lemma pairs_total (F : Finset ℤ) (f g : ℤ → ℝ) :
    ∑ s ∈ F+F, pairs F f g s = (∑ a ∈ F, f a)*(∑ b ∈ F, g b) := by
  unfold pairs
  rw [Finset.sum_comm]
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b hb => by simp [Finset.add_mem_add ha hb]

/-- At a prescribed sum, selecting the second coordinate determines the first. -/
lemma pairs_one_le (F : Finset ℤ) (g : ℤ → ℝ) (hg : ∀ b ∈ F, 0 ≤ g b) (s : ℤ) :
    pairs F (fun _ => 1) g s ≤ ∑ b ∈ F, g b := by
  unfold pairs
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro b hb
  simp only [one_mul,show ∀ a : ℤ, a+b=s ↔ a=s-b by omega,Finset.sum_ite_eq']
  split_ifs <;> simp [hg b hb]

lemma pairs_const_le (F : Finset ℤ) {f g : ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ a ∈ F, f a ≤ c) (hg : ∀ b ∈ F, 0 ≤ g b) (s : ℤ) :
    pairs F f g s ≤ c*(∑ b ∈ F, g b) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairs_one_le F g hg s) hc)
  unfold pairs
  simp only [mul_sum,one_mul,mul_ite,mul_zero]
  exact sum_le_sum fun a ha => sum_le_sum fun b hb => by
    split_ifs <;> first | exact le_rfl | exact mul_le_mul_of_nonneg_right (hcap a ha) (hg b hb)

lemma pairs_self_le (F : Finset ℤ) (f : ℤ → ℝ) (s : ℤ) :
    pairs F f f s ≤ ∑ a ∈ F, (f a)^2 := by
  let q := fun a => (f a)^2
  have hb := pairs_one_le F q (fun _ _ => sq_nonneg _) s
  have ha := hb
  rw [pairs_comm] at ha
  have h : 2*pairs F f f s ≤ pairs F (fun _ => 1) q s + pairs F q (fun _ => 1) s := by
    unfold pairs
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => by
      split_ifs
      · dsimp [q]; nlinarith [sq_nonneg (f a-f b)]
      · norm_num
  change _ ≤ ∑ a ∈ F, q a
  linarith

/-- Trimming a low coordinate costs at most its pointwise upper bound.
A high coordinate costs at most its mass times the original collision norm. -/
theorem trim_loss (F : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ a ∈ F, 0 ≤ f a)
    (hm : ∑ a ∈ F, f a = 1) {lo hi : ℝ} (hl : 0 ≤ lo) (hh : 0 < hi)
    (hlh : lo ≤ hi) :
    let π := ∑ a ∈ F, (f a)^2
    let g := fun a => if lo ≤ f a ∧ f a ≤ hi then f a else 0
    (∑ s ∈ F+F, (pairs F f f s)^2) ≤
      (∑ s ∈ F+F, (pairs F g g s)^2) + 4*lo + 4*π*(π/hi) := by
  classical
  dsimp only
  let g := fun a => if lo ≤ f a ∧ f a ≤ hi then f a else 0
  let l := fun a => if f a < lo then f a else 0
  let h := fun a => if hi < f a then f a else 0
  let π := ∑ a ∈ F, (f a)^2
  have hp : 0 ≤ π := sum_nonneg fun _ _ => sq_nonneg _
  have hg a (ha : a ∈ F) : 0 ≤ g a := by dsimp [g]; split_ifs <;> simp [hf a ha]
  have hg' a (ha : a ∈ F) : g a ≤ f a := by dsimp [g]; split_ifs <;> simp [hf a ha]
  have hs a : f a = g a+l a+h a := by dsimp [g,l,h]; split_ifs <;> grind
  have hn a (ha : a ∈ F) : 0 ≤ h a := by dsimp [h]; split_ifs <;> simp [hf a ha]
  have hlcap a (ha : a ∈ F) : l a ≤ lo := by dsimp [l]; split_ifs <;> linarith
  have hmhigh : (∑ a ∈ F, h a) ≤ π/hi := by
    apply (le_div_iff₀ hh).mpr
    rw [sum_mul]
    exact sum_le_sum fun a ha => by
      dsimp [h]; split_ifs with hlarge
      · exact mul_le_mul_of_nonneg_left hlarge.le (hf a ha) |>.trans_eq (sq (f a)).symm
      · simpa using sq_nonneg (f a)
  have hdiff s : pairs F f f s - pairs F g g s ≤
      2*(pairs F l f s + pairs F h f s) := by
    have hpoint : pairs F f f s ≤ pairs F g g s + pairs F l f s + pairs F h f s +
        pairs F f l s + pairs F f h s := by
      unfold pairs
      simp only [← sum_add_distrib]
      exact sum_le_sum fun a ha => sum_le_sum fun b hb => by
        split_ifs
        · nlinarith [mul_nonneg (sub_nonneg.mpr (hg' a ha)) (sub_nonneg.mpr (hg' b hb)),
            congrArg (fun x => x*f b) (hs a), congrArg (fun x => f a*x) (hs b)]
        · norm_num
    rw [pairs_comm F f l,pairs_comm F f h] at hpoint
    linarith
  have hstep s : (pairs F f f s)^2 ≤ (pairs F g g s)^2 +
      4*lo*pairs F f f s + 4*π*pairs F h f s := by
    let R := pairs F f f s
    let G := pairs F g g s
    have hnR : 0 ≤ R := pairs_nonneg F hf hf s
    have hnG : 0 ≤ G := pairs_nonneg F hg hg s
    have hGR : G ≤ R := pairs_mono F hg hg hg' hg' s
    have hRπ : R ≤ π := pairs_self_le F f s
    have hlow := pairs_const_le F hl hlcap hf s
    rw [hm,mul_one] at hlow
    have hH := pairs_nonneg F hn hf s
    have hd : R-G ≤ 2*(lo+pairs F h f s) := by linarith [hdiff s]
    change R^2 ≤ G^2 + 4*lo*R + 4*π*pairs F h f s
    nlinarith [mul_le_mul_of_nonneg_right hd hnR,
      mul_nonneg (sub_nonneg.mpr hRπ) hH, sq_nonneg (R-G)]
  have ht := sum_le_sum (s := F+F) (fun s _ => hstep s)
  simp only [sum_add_distrib,← mul_sum,pairs_total,hm,mul_one] at ht
  change _ ≤ (∑ s ∈ F+F, (pairs F g g s)^2) + 4*lo + 4*π*(π/hi)
  exact ht.trans (by gcongr)

def reps (U : Finset ℤ) (s : ℤ) := ((U ×ˢ U).filter (fun p => p.1+p.2=s)).card

lemma pairs_as_fiber (F : Finset ℤ) (f g : ℤ → ℝ) (s : ℤ) :
    pairs F f g s = ∑ p ∈ (F ×ˢ F).filter (fun p => p.1+p.2=s), f p.1*g p.2 := by
  rw [sum_filter,Finset.sum_product]
  rfl

lemma reps_energy (U F : Finset ℤ) (hU : U ⊆ F) :
    ∑ s ∈ F+F, (reps U s : ℝ)^2 = (U.addEnergy U : ℝ) := by
  rw [addEnergy_eq_sum_sq']
  push_cast
  symm
  apply sum_subset (Finset.add_subset_add hU hU)
  intro s _ hs
  have hn : ((U ×ˢ U).filter (fun p => p.1+p.2=s)) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro p hp he
    exact hs (he ▸ add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2)
  simp [hn]

lemma trimmed_pairs (F : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ a ∈ F, 0 ≤ f a)
    (lo hi : ℝ) (hhi : 0 ≤ hi) (s : ℤ) :
    let U := F.filter (fun a => lo ≤ f a ∧ f a ≤ hi)
    let g := fun a => if lo ≤ f a ∧ f a ≤ hi then f a else 0
    pairs F g g s ≤ hi^2 * reps U s := by
  classical
  dsimp only
  let U := F.filter (fun a => lo ≤ f a ∧ f a ≤ hi)
  let g := fun a => if lo ≤ f a ∧ f a ≤ hi then f a else 0
  change pairs F g g s ≤ hi^2 * reps U s
  rw [pairs_as_fiber]
  let W (V : Finset ℤ) := (V ×ˢ V).filter (fun p => p.1+p.2=s)
  have hsub : W U ⊆ W F := filter_subset_filter _ (product_subset_product (filter_subset ..) (filter_subset ..))
  have he : ∑ p ∈ W U, g p.1*g p.2 = ∑ p ∈ W F, g p.1*g p.2 := by
    apply sum_subset hsub
    intro p hp hn
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    simp [W,U,hs,ha,hb] at hn
    dsimp [g]
    split_ifs <;> simp_all
    grind
  rw [← he]
  calc
    _ ≤ ∑ _ ∈ W U, hi^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨hfa,ha⟩ := mem_filter.mp ha
      obtain ⟨hfb,hb⟩ := mem_filter.mp hb
      simpa [g,ha,hb,pow_two] using mul_le_mul ha.2 hb.2 (hf _ hfb) hhi
    _ = _ := by simp [reps,W,mul_comm]

/-- A distribution whose pair-sum collision probability is at least π/K
has an explicit middle layer of high unweighted additive energy. -/
theorem middle_energy (F : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ a ∈ F, 0 ≤ f a)
    (hm : ∑ a ∈ F, f a = 1) {π K : ℝ} (hp : 0 < π) (hK : 1 ≤ K)
    (hnorm : ∑ a ∈ F, (f a)^2 = π)
    (hcollision : π/K ≤ ∑ s ∈ F+F, (pairs F f f s)^2) :
    let U := F.filter (fun a => π/(64*K) ≤ f a ∧ f a ≤ 64*K*π)
    U.Nonempty ∧ U.card*(π/(64*K)) ≤ 1 ∧
      (7/8:ℝ)*(π/K) ≤ (64*K*π)^4*(U.addEnergy U : ℝ) ∧
      (U.card : ℝ)^3 ≤ (2:ℝ)^43*K^8*(U.addEnergy U : ℝ) := by
  classical
  let lo := π/(64*K)
  let hi := 64*K*π
  let U := F.filter (fun a => lo ≤ f a ∧ f a ≤ hi)
  let g := fun a => if lo ≤ f a ∧ f a ≤ hi then f a else 0
  have hk : 0 < K := by linarith
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hlh : lo ≤ hi := by
    dsimp [lo,hi]; rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hK,
      mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hK) hp.le]
  have htr := trim_loss F f hf hm hlo.le hhi hlh
  dsimp only at htr
  rw [hnorm] at htr
  have hsum : ∑ s ∈ F+F, (pairs F g g s)^2 ≤ hi^4*(U.addEnergy U : ℝ) := by
    rw [← reps_energy U F (filter_subset ..),mul_sum]
    apply sum_le_sum
    intro s _
    have hg a (ha : a ∈ F) : 0 ≤ g a := by dsimp [g]; split_ifs <;> simp [hf a ha]
    have hh := pow_le_pow_left₀ (pairs_nonneg F hg hg s) (trimmed_pairs F f hf lo hi hhi.le s) 2
    convert hh using 1; ring
  have hcost : 4*lo+4*π*(π/hi) = (1/8:ℝ)*(π/K) := by
    dsimp [lo,hi]; field_simp; ring
  have hret : (7/8:ℝ)*(π/K) ≤ hi^4*(U.addEnergy U : ℝ) := by
    change _ ≤ (∑ s ∈ F+F, (pairs F g g s)^2) + 4*lo + 4*π*(π/hi) at htr
    linarith
  have hne : U.Nonempty := by
    by_contra! he
    rw [he] at hret
    simp at hret
    linarith [div_pos hp hk]
  have hcard : U.card*lo ≤ 1 := calc
    _ = ∑ _ ∈ U, lo := by simp
    _ ≤ ∑ a ∈ U, f a := sum_le_sum fun a ha => (mem_filter.mp ha).2.1
    _ ≤ ∑ a ∈ F, f a := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun a ha _ => hf a ha
    _ = 1 := hm
  refine ⟨hne,hcard,hret,?_⟩
  have hcnt : (U.card:ℝ) ≤ 64*K/π := by
    apply (le_div_iff₀ hp).mpr
    dsimp [lo] at hcard
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hcard
    exact hcard
  change (U.card:ℝ)^3 ≤ (2:ℝ)^43*K^8*(U.addEnergy U : ℝ)
  have hcube := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ U.card) hcnt 3
  refine hcube.trans ?_
  dsimp [hi] at hret
  generalize (U.addEnergy U : ℝ) = e at hret ⊢
  field_simp at hret ⊢
  nlinarith only [hret]
end ShortIntervalExceptions.TrimEnergy
