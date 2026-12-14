import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity

/- SPDX-License-Identifier: Apache-2.0
Adapted by Tazocin from nnzphy, Goldbach-Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/acd786e73c02e7cfeba4e7cda998230a839c7413/lean/Conjectures/Goldbach/PortWangSieveS1BaseCountLowerPremise/NineFactors.lean
Use the compatible Suzuki lemmas alongside the required Chen G3 proof.
-/


section

/-!
Nine-prime exceptional prefixes.
Mark one of the first seven primes and retain a six-element subset.
All seven markings are distinct and the original set is recoverable.
-/
noncomputable section
namespace WangSieve.Nine
open Finset
open WangS1 (bad bin rightBand rightNine finalPair finalPair_unique)

def win (k : ℕ) (Q : Finset ℕ) (a b : ℝ) : Finset ℕ :=
  Q.filter fun p : ℕ => a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)

def ys (k : ℕ) (Q : Finset ℕ) := win k Q (2905/100000) (3106/100000)
def band7 (k : ℕ) (Q : Finset ℕ) :=
  win k Q (29/1000) (351/10000) ∪ win k Q (581/10000) (9/100)

def lows (k : ℕ) (Q : Finset ℕ) (q : ℕ) :=
  win k Q (581/10000 - bin k q) (bin k q)

def marks (k : ℕ) (Q : Finset ℕ) (q : ℕ) (s : Finset ℕ) :=
  win k Q (max (29/1000) (4842/10000 - bin k q - ∑ a ∈ s, bin k a))
    (min (9/100) (54633/100000 - 3*bin k q - ∑ a ∈ s, bin k a))

abbrev Code := (ℕ × Finset ℕ) × (ℕ × ℕ)
def pool (k : ℕ) (Q : Finset ℕ) : Finset Code :=
  ((ys k Q ×ˢ (band7 k Q).powersetCard 6) ×ˢ (Q ×ˢ Q)).filter fun z =>
    z.2.1 ∈ lows k Q z.1.1 ∧ z.2.2 ∈ marks k Q z.1.1 z.1.2

def recover (z : Code) : Finset ℕ :=
  insert z.2.1 (insert z.1.1 (insert z.2.2 z.1.2))

def wt (z : Code) : ℝ :=
  phiWeight z.1.1 * (∏ a ∈ z.1.2, phiWeight a) * (phiWeight z.2.1 * phiWeight z.2.2)

variable {k : ℕ} {Q s : Finset ℕ} {q p r : ℕ}

theorem win_sub {a b : ℝ} : win k Q a b ⊆ Q := filter_subset _ _
theorem seven_sub : band7 k Q ⊆ Q := union_subset win_sub win_sub

theorem wt_nonneg (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) {z : Code} (hz : z ∈ pool k Q) :
    0 ≤ wt z := by
  have h (p : ℕ) (hp : p ∈ Q) := (phiWeight_bounds (hQ p hp).2).1
  obtain ⟨hv,hw⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨hq,hs⟩ := mem_product.mp hv
  obtain ⟨hp,hr⟩ := mem_product.mp hw
  exact mul_nonneg (mul_nonneg (h _ (win_sub hq))
    (prod_nonneg (fun _ ha => h _ (seven_sub ((mem_powersetCard.mp hs).1 ha)))))
    (mul_nonneg (h _ hp) (h _ hr))

theorem seven_win {a : ℕ} (ha : a ∈ Q) (hs : (a:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ))
    (hh : rightBand (29/1000) (bin k a)) : a ∈ band7 k Q := by
  rcases hh with h | h
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,h.1,h.2,hs⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,h.1,h.2,hs⟩))

def code (s : Finset ℕ) (p q r : ℕ) : Code := ((q,((s.erase p).erase q).erase r),p,r)

theorem code_good (hs : s ∈ badSets (bad k) 2 Q)
    (hpq : finalPair s p q) (hr : r ∈ (s.erase p).erase q) :
    code s p q r ∈ pool k Q := by
  obtain ⟨hsub,hbad⟩ := mem_badSets.mp hs
  have h9 : rightNine k s := by simpa using hbad.2.2.2
  obtain ⟨p',q',hpl,hsum,hband,hq₁,hq₂,hp₁,hpq'⟩ := h9
  obtain ⟨rfl,rfl⟩ := finalPair_unique hpq hpl
  obtain ⟨a,b,hpair,hcut⟩ := hbad.2.2.1
  obtain ⟨rfl,rfl⟩ := finalPair_unique hpq hpair
  have hp := hpq.1
  have hq := hpq.2.1
  have hq' := (mem_erase.mp hq).2
  have hr' := (mem_erase.mp (mem_erase.mp hr).2).2
  have hcard : s.card = 9 := by simpa [WangS1.badDepth] using hbad.1
  have hbin := bin_mono k (hpq.2.2.1 _ hq')
  have hbr : 29/1000 ≤ bin k r ∧ bin k r ≤ 9/100 := by
    rcases hband r hr with h | h <;> constructor <;> linarith [h.1,h.2]
  have hsr : ∑ a ∈ s.erase p, bin k a =
      bin k q + (bin k r + ∑ a ∈ ((s.erase p).erase q).erase r, bin k a) := by
    rw [← add_sum_erase _ _ hq, ← add_sum_erase _ _ hr]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,
    mem_product.mpr ⟨hsub hp,hsub hr'⟩⟩,?_,?_⟩
  · exact mem_filter.mpr ⟨hsub hq',hq₁,hq₂,hbad.2.1 _ hq'⟩
  · refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro a ha
      have ha' := (mem_erase.mp ha).2
      have ha'' := (mem_erase.mp (mem_erase.mp ha').2).2
      exact seven_win (hsub ha'') (hbad.2.1 _ ha'') (hband _ ha')
    · change (((s.erase p).erase q).erase r).card = 6
      rw [card_erase_of_mem hr,card_erase_of_mem hq,card_erase_of_mem hp,hcard]
  · exact mem_filter.mpr ⟨hsub hp,sub_le_iff_le_add.mpr hpq',hbin,hbad.2.1 _ hp⟩
  · change r ∈ marks k Q q (((s.erase p).erase q).erase r)
    refine mem_filter.mpr ⟨hsub hr',max_le hbr.1 ?_,le_min hbr.2 ?_,hbad.2.1 _ hr'⟩
    · linarith only [hsum,hsr]
    · linarith only [hcut,hsr]

theorem recover_code (hpq : finalPair s p q) (hr : r ∈ (s.erase p).erase q) :
    recover (code s p q r) = s := by
  simp only [recover,code,insert_erase hr,insert_erase hpq.2.1,insert_erase hpq.1]

theorem wt_code (hpq : finalPair s p q) (hr : r ∈ (s.erase p).erase q) :
    wt (code s p q r) = ∏ p ∈ s, phiWeight p := by
  rw [← mul_prod_erase _ _ hpq.1, ← mul_prod_erase _ _ hpq.2.1, ← mul_prod_erase _ _ hr]
  unfold wt code
  dsimp
  ring

theorem seven_fiber (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (hs : s ∈ badSets (bad k) 2 Q) :
    7 * (∏ p ∈ s, phiWeight p) ≤ ∑ z ∈ (pool k Q).filter (fun z => recover z = s), wt z := by
  have hb := (mem_badSets.mp hs).2
  obtain ⟨p,q,hpq,_⟩ := hb.2.2.1
  let R := (s.erase p).erase q
  have hcard : R.card = 7 := by
    unfold R
    rw [card_erase_of_mem hpq.2.1,card_erase_of_mem hpq.1]
    simp [hb.1,WangS1.badDepth]
  have hsub : R.image (code s p q) ⊆ (pool k Q).filter (fun z => recover z = s) := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨code_good hs hpq hr,recover_code hpq hr⟩
  have hi : Set.InjOn (code s p q) (R : Set ℕ) :=
    fun _ _ _ _ h => congrArg (fun z : Code => z.2.2) h
  calc
    _ = ∑ _ ∈ R, ∏ p ∈ s, phiWeight p := by rw [sum_const,hcard,nsmul_eq_mul];norm_num
    _ = ∑ z ∈ R.image (code s p q), wt z := by
      rw [sum_image hi]
      exact sum_congr rfl fun _ hr => (wt_code hpq hr).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ hz _ => wt_nonneg hQ (mem_filter.mp hz).1

theorem seven (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) :
    7 * (∑ s ∈ badSets (bad k) 2 Q, ∏ p ∈ s, phiWeight p) ≤ ∑ z ∈ pool k Q, wt z := by
  rw [mul_sum]
  refine (sum_le_sum fun s hs => seven_fiber hQ hs).trans ?_
  exact sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (fun _ _ => sum_nonneg fun _ hz => wt_nonneg hQ (mem_filter.mp hz).1)

end WangSieve.Nine

end
end

section

/-! The width for the smallest prime increases with the penultimate bin y,
while the width for the marked prime decreases by exactly the same amount. -/
noncomputable section
namespace WangSieve.Nine
open Finset
open WangS1 (bin bad)

def Density (k : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ a b : ℝ, 27/1000 ≤ a → a ≤ b → b ≤ 1 →
    (∑ p ∈ win k Q a b, phiWeight p) ≤ Real.log (b/a) + 1/10000

variable {k : ℕ} {Q s : Finset ℕ} {q : ℕ}

theorem mass_width (h : Density k Q) {a b a₀ w : ℝ}
    (ha₀ : 27/1000 ≤ a₀) (ha : a₀ ≤ a) (hb : b ≤ 1) (hw : b-a ≤ w) (h0 : 0 ≤ w) :
    (∑ p ∈ win k Q a b, phiWeight p) ≤ w/a₀ + 1/10000 := by
  have hp : 0 < a₀ := by linarith
  have ha' := hp.trans_le ha
  by_cases hab : a ≤ b
  · refine (h _ _ (ha₀.trans ha) hab hb).trans (add_le_add ?_ le_rfl)
    refine (Real.log_le_sub_one_of_pos (div_pos (ha'.trans_le hab) ha')).trans ?_
    rw [show b/a - 1 = (b-a)/a by rw [sub_div, div_self ha'.ne']]
    exact (div_le_div_of_nonneg_right hw ha'.le).trans
      (div_le_div_of_nonneg_left h0 hp ha)
  · have he : win k Q a b = ∅ := by
      ext p
      simp only [win, mem_filter, notMem_empty, iff_false]
      exact fun h => hab (h.2.1.trans h.2.2.1)
    rw [he,sum_empty]
    positivity

theorem mass_y (h : Density k Q) : (∑ p ∈ ys k Q, phiWeight p) ≤ 7/100 :=
  (mass_width (a₀ := 2905/100000) (w := 201/100000) (a := 2905/100000) (b := 3106/100000)
    h (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

theorem log_eighth {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (h : a ≤ t^8) :
    Real.log a ≤ 8*(t-1) := by
  refine (Real.log_le_log ha h).trans ?_
  rw [Real.log_pow]
  exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht)
    (show (0:ℝ) ≤ 8 by norm_num)

theorem mass_seven (h : Density k Q) : (∑ p ∈ band7 k Q, phiWeight p) ≤ 657/1000 := by
  have hdis : Disjoint (win k Q (29/1000) (351/10000)) (win k Q (581/10000) (9/100)) := by
    rw [disjoint_left]
    intro p hp hp'
    linarith only [(mem_filter.mp hp).2.2.1,(mem_filter.mp hp').2.1]
  rw [band7,sum_union hdis]
  have ha := h (29/1000) (351/10000) (by norm_num) (by norm_num) (by norm_num)
  have hb := h (581/10000) (9/100) (by norm_num) (by norm_num) (by norm_num)
  have h₁ := log_eighth (a := (351/10000)/(29/1000)) (t := 1025/1000)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := log_eighth (a := (9/100)/(581/10000)) (t := 1057/1000)
    (by norm_num) (by norm_num) (by norm_num)
  linarith only [ha,hb,h₁,h₂]

def pairCost : ℝ := (202/100000)^2/((27/1000)*(29/1000))

theorem pairCost_nn : 0 ≤ pairCost := by unfold pairCost; positivity

theorem width_product {y : ℝ} :
    ((2*y-581/10000)/(27/1000)+1/10000) * ((6213/100000-2*y)/(29/1000)+1/10000) ≤
      pairCost := by
  unfold pairCost
  nlinarith only [sq_nonneg (2*y - 601151/10000000)]

theorem mass_pair (h : Density k Q) (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p)
    (hq : q ∈ ys k Q) (s : Finset ℕ) :
    (∑ p ∈ lows k Q q, phiWeight p) * (∑ p ∈ marks k Q q s, phiWeight p) ≤ pairCost := by
  obtain ⟨hy₁,hy₂,_⟩ := (mem_filter.mp hq).2
  have hn : 0 ≤ 2*bin k q - 581/10000 := by linarith
  have hp : (∑ p ∈ lows k Q q, phiWeight p) ≤
      (2*bin k q-581/10000)/(27/1000)+1/10000 := by
    exact mass_width h le_rfl (by linarith) (by linarith) (by linarith) hn
  have hr : (∑ p ∈ marks k Q q s, phiWeight p) ≤
      (6213/100000-2*bin k q)/(29/1000)+1/10000 := by
    unfold marks
    refine mass_width h (by norm_num) (le_max_left _ _) ((min_le_left _ _).trans (by norm_num)) ?_
      (by linarith)
    exact (sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans_eq (by ring)
  have hnn : 0 ≤ ∑ p ∈ marks k Q q s, phiWeight p :=
    sum_nonneg fun p hp => (phiWeight_bounds (hQ _ (win_sub hp)).2).1
  exact (mul_le_mul hp hr hnn (by positivity)).trans width_product

theorem pool_eq (k : ℕ) (Q : Finset ℕ) :
    (∑ z ∈ pool k Q, wt z) = ∑ q ∈ ys k Q, ∑ s ∈ (band7 k Q).powersetCard 6,
      phiWeight q * (∏ p ∈ s, phiWeight p) *
        ((∑ p ∈ lows k Q q, phiWeight p) * ∑ r ∈ marks k Q q s, phiWeight r) := by
  rw [pool,sum_filter,sum_product,sum_product]
  refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
  have he : ((Q ×ˢ Q).filter fun z => z.1 ∈ lows k Q q ∧ z.2 ∈ marks k Q q s) =
      lows k Q q ×ˢ marks k Q q s := by
    ext z
    rw [mem_filter,mem_product,mem_product]
    exact ⟨fun h => h.2,fun h => ⟨⟨win_sub h.1,win_sub h.2⟩,h⟩⟩
  rw [← sum_filter, he, sum_product]
  simp only [wt,sum_mul,mul_sum]
  exact sum_comm

theorem bound (h : Density k Q) (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p)
    (h6 : (∑ s ∈ (band7 k Q).powersetCard 6, ∏ a ∈ s, phiWeight a) ≤
      (∑ p ∈ band7 k Q, phiWeight p)^6 / (Nat.factorial 6:ℝ)) :
    (∑ s ∈ badSets (bad k) 2 Q, ∏ p ∈ s, phiWeight p) ≤ badLimit 2 := by
  have hpos (p : ℕ) (hp : p ∈ band7 k Q) := (phiWeight_bounds (hQ p (seven_sub hp)).2).1
  have hnn (s : Finset ℕ) (hs : s ∈ (band7 k Q).powersetCard 6) :
      0 ≤ ∏ p ∈ s, phiWeight p :=
    prod_nonneg fun p hp => hpos _ ((mem_powersetCard.mp hs).1 hp)
  have h6' := h6.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg hpos) (mass_seven h) 6) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 7 by norm_num)
  refine (seven hQ).trans ?_
  rw [pool_eq]
  refine (sum_le_sum fun q hq => sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (mass_pair h hQ hq s)
      (mul_nonneg (phiWeight_bounds (hQ _ (win_sub hq)).2).1 (hnn _ hs))).trans ?_
  simp only [← sum_mul, ← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (mass_y h) h6'
    (sum_nonneg hnn) (by norm_num)) pairCost_nn).trans ?_
  norm_num [pairCost,Nat.factorial,badLimit]

end WangSieve.Nine

end
end

section

noncomputable section
namespace WangSieve
open Finset Filter

theorem mark_nine :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ Odd p) →
      (∑ s ∈ badSets (WangS1.bad k) 2 Q, ∏ p ∈ s, phiWeight p) ≤ badLimit 2 := by
  filter_upwards [prime_harmonic (1/10000) (27/1000) (by norm_num) (by norm_num)] with k h Q hQ
  have hQ' : ∀ p ∈ Q, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨ht,ho⟩ := hQ p hp
    exact ⟨ht, ht.odd_iff.mp ho⟩
  have hd : Nine.Density k Q := by
    intro a b ha hab hb
    exact h _ (fun p hp => hQ' p (Nine.win_sub hp)) a b ha hab hb (fun p hp => (mem_filter.mp hp).2)
  exact Nine.bound hd hQ' (powersetCard_weight_le _ _ (fun p hp =>
    (phiWeight_bounds (hQ' p (Nine.seven_sub hp)).2).1) 6)

end WangSieve

end
end
