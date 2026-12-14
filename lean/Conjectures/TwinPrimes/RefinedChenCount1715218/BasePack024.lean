import Conjectures.TwinPrimes.RefinedChenCount1715218.BasePack001

section PartBaseStop

/-!
Pruning a Rosser branch at a negative term gives a pointwise upper
sieve.  The minimum-element argument follows the one in
Goldbach-Proofs, RedTeamSplitSwitchUpper.SieveCostShape (Apache-2.0).
Here the decision may depend on all preceding factors.
-/

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore Dyadic2k.RI
open scoped Classical

open private TwinSwitch.Sieve.desc_insert_min
  TwinSwitch.Sieve.riCond_of_append_singleton
  TwinSwitch.Sieve.riCond_append_skip
  TwinSwitch.Sieve.sum_powerset_insert
  from Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape

theorem survives_insert_min {p X j : ℕ} {S : Finset ℕ} (hp : ∀ q ∈ S, p < q) :
    survives X j (insert p S) ↔ survives X j S ∧ ¬stop X j S p := by
  have he (q : ℕ) (hq : q ∈ S) :
      (insert p S).filter (fun a => q < a) = S.filter (fun a => q < a) := by
    rw [filter_insert, ite_eq_right (hp q hq).not_gt]
  have he' : (insert p S).filter (fun a => p < a) = S := by
    rw [filter_insert, ite_eq_right (lt_irrefl p),filter_eq_self.mpr hp]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [← he q hq]
      exact h _ (mem_insert_of_mem hq)
    · have hh := h p (mem_insert_self _ _)
      rwa [he'] at hh
  · rintro ⟨h, hn⟩ q hq
    rcases mem_insert.mp hq with rfl | hq
    · rwa [he']
    · rw [he q hq]
      exact h _ hq

theorem support_of_insert_min {X j D p : ℕ} {S : Finset ℕ} (hp : ∀ q ∈ S, p < q)
    (h : support X j D (insert p S)) : support X j D S := by
  refine ⟨?_, ((survives_insert_min hp).mp h.2).1⟩
  have hD := h.1
  rw [DPlus, TwinSwitch.Sieve.desc_insert_min hp] at hD
  exact TwinSwitch.Sieve.riCond_of_append_singleton (descPrimes S) p true D 1 hD

theorem support_insert_min_of_odd {X j D p : ℕ} {S : Finset ℕ} (hp : ∀ q ∈ S, p < q)
    (hodd : Odd S.card) (h : support X j D S) : support X j D (insert p S) := by
  refine ⟨?_, (survives_insert_min hp).mpr ⟨h.2, ?_⟩⟩
  · have hlen : (descPrimes S).length = S.card := Finset.length_sort (s := S) (· ≥ ·)
    rw [DPlus, TwinSwitch.Sieve.desc_insert_min hp]
    apply TwinSwitch.Sieve.riCond_append_skip (descPrimes S) p true D 1 _ h.1
    simpa [hlen] using Nat.odd_iff.mp hodd
  · intro hs
    exact (Nat.not_even_iff_odd.mpr hodd) hs.1

 
theorem support_pointwise (X j D : ℕ) (P : Finset ℕ) :
    (if P = ∅ then (1 : ℝ) else 0) ≤
      ∑ S ∈ P.powerset.filter (support X j D), (-1 : ℝ)^S.card := by
  by_cases hp0 : P = ∅
  · subst P
    have h0 : support X j D ∅ := ⟨DPlus_empty D, by simp [survives]⟩
    rw [sum_filter]
    simp [h0]
  · have hP := Finset.nonempty_iff_ne_empty.mpr hp0
    let p := P.min' hP
    have hp : p ∈ P := Finset.min'_mem P hP
    have herase : p ∉ P.erase p := Finset.notMem_erase _ _
    rw [ite_eq_right hp0, Finset.sum_filter]
    conv_rhs => rw [← Finset.insert_erase hp, TwinSwitch.Sieve.sum_powerset_insert herase]
    apply Finset.sum_nonneg
    intro S hS
    have hSn : p ∉ S := Finset.notMem_of_mem_powerset_of_notMem hS herase
    have hmin (q : ℕ) (hq : q ∈ S) : p < q := by
      obtain ⟨hne,hqP⟩ := Finset.mem_erase.mp (Finset.mem_powerset.mp hS hq)
      exact lt_of_le_of_ne (Finset.min'_le P q hqP) hne.symm
    rw [Finset.card_insert_of_notMem hSn, pow_succ]
    by_cases ha : support X j D S
    · by_cases hb : support X j D (insert p S)
      · rw [ite_eq_left ha, ite_eq_left hb]
        simp
      · have hEven : Even S.card := by
          by_contra hn
          exact hb (support_insert_min_of_odd hmin (Nat.not_even_iff_odd.mp hn) ha)
        rw [ite_eq_left ha, ite_eq_right hb, add_zero, hEven.neg_one_pow]
        exact zero_le_one
    · have hb : ¬ support X j D (insert p S) := fun h => ha (support_of_insert_min hmin h)
      rw [ite_eq_right ha, ite_eq_right hb, add_zero]

 
def firstStop (X j : ℕ) (U : Finset ℕ) (p : ℕ) : Prop :=
  p ∈ U ∧ stop X j (U.filter fun q => p < q) p ∧
    survives X j (U.filter fun q => p < q)

theorem filter_gt_filter_gt {a b : ℕ} (h : a < b) (U : Finset ℕ) :
    (U.filter fun q => a < q).filter (fun q => b < q) = U.filter fun q => b < q := by
  ext x
  simp only [mem_filter]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,h.trans hh.2⟩,hh.2⟩⟩

theorem firstStop_anti {X j p q : ℕ} {U : Finset ℕ}
    (hp : firstStop X j U p) (hq : firstStop X j U q) (h : p < q) : False := by
  have hbad := hp.2.2 q (mem_filter.mpr ⟨hq.1,h⟩)
  rw [filter_gt_filter_gt h] at hbad
  exact hbad hq.2.1

theorem firstStop_unique {X j p q : ℕ} {U : Finset ℕ}
    (hp : firstStop X j U p) (hq : firstStop X j U q) : p = q :=
  le_antisymm (le_of_not_gt (firstStop_anti hq hp)) (le_of_not_gt (firstStop_anti hp hq))

theorem firstStop_exists {X j : ℕ} {U : Finset ℕ} (h : ¬survives X j U) :
    ∃ p, firstStop X j U p := by
  let A := U.filter fun a => stop X j (U.filter fun q => a < q) a
  have hn : A.Nonempty := by
    by_contra he
    exact h fun p hp hstop => he ⟨p, mem_filter.mpr ⟨hp,hstop⟩⟩
  let p := A.max' hn
  have hp : p ∈ A := max'_mem _ _
  refine ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2, ?_⟩
  intro q hq hstop
  obtain ⟨hm,hlt⟩ := mem_filter.mp hq
  rw [filter_gt_filter_gt hlt] at hstop
  exact hlt.not_ge (le_max' A q (mem_filter.mpr ⟨hm,hstop⟩))

theorem density_difference (X j D : ℕ) (P : Finset ℕ) :
    density X j D P - WPlus chenG D P =
      ∑ p ∈ P, ∑ U ∈ P.powerset,
        if firstStop X j U p ∧ DPlus D U then
          -((-1 : ℝ)^U.card * ∏ q ∈ U, chenG q) else 0 := by
  rw [density, WPlus, sum_filter, sum_filter, ← sum_sub_distrib, sum_comm]
  apply sum_congr rfl
  intro U hU
  by_cases hd : DPlus D U
  · by_cases hs : survives X j U
    · rw [ite_eq_left (show support X j D U from ⟨hd,hs⟩), ite_eq_left hd, sub_self]
      symm
      exact sum_eq_zero fun p _ => ite_eq_right fun hp => hs _ hp.1.1 hp.1.2.1
    · obtain ⟨p,hp⟩ := firstStop_exists hs
      rw [ite_eq_right (show ¬support X j D U from fun h => hs h.2), ite_eq_left hd, zero_sub,
        sum_eq_single_of_mem p (mem_powerset.mp hU hp.1), ite_eq_left ⟨hp,hd⟩]
      exact fun _ _ hne => ite_eq_right fun h => hne (firstStop_unique h.1 hp)
  · rw [ite_eq_right (show ¬support X j D U from fun h => hd h.1), ite_eq_right hd, sub_zero]
    symm
    exact sum_eq_zero fun _ _ => ite_eq_right fun h => hd h.2

end Chen1715.Base
end

end PartBaseStop

section PartBaseBranch

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore
open scoped Classical

theorem desc_union {A B : Finset ℕ} (h : ∀ a ∈ A, ∀ b ∈ B, b < a) :
    descPrimes (A ∪ B) = descPrimes A ++ descPrimes B := by
  have hn : (descPrimes A ++ descPrimes B).Nodup := by
    refine List.nodup_append.mpr ⟨sort_nodup _ _,sort_nodup _ _,?_⟩
    intro a ha b hb he
    subst b
    exact (lt_irrefl a) (h a ((mem_sort _).mp ha) a ((mem_sort _).mp hb))
  have hs : (descPrimes A ++ descPrimes B).Pairwise (· ≥ ·) := by
    refine List.pairwise_append.mpr ⟨pairwise_sort _ _,pairwise_sort _ _,?_⟩
    exact fun a ha b hb => (h a ((mem_sort _).mp ha) b ((mem_sort _).mp hb)).le
  have ht := (List.toFinset_sort (· ≥ ·) hn).mpr hs
  rw [List.toFinset_append] at ht
  simpa [descPrimes] using ht

theorem riCond_append (L K : List ℕ) (b : Bool) (D a : ℝ) :
    riCond b D a (L ++ K) ↔ riCond b D a L ∧
      riCond (if Even L.length then b else !b) D
        (a * (L.map fun n : ℕ => (n : ℝ)).prod) K := by
  induction L generalizing b a with
  | nil => simp [riCond]
  | cons p L ih =>
    have eh : Even (L.length+1) ↔ ¬Even L.length := by
      rw [Nat.even_iff, Nat.even_iff]
      omega
    cases b <;> by_cases h : Even L.length <;>
      simp only [List.cons_append, List.length_cons, List.map_cons, List.prod_cons,
        riCond, ↓reduceIte, Bool.false_eq_true, eh, h, not_true_eq_false, not_false_eq_true,
        Bool.not_true, Bool.not_false, ih, and_assoc, mul_assoc]

theorem desc_prod (S : Finset ℕ) :
    ((descPrimes S).map fun n : ℕ => (n : ℝ)).prod = ∏ n ∈ S, (n : ℝ) := by
  unfold descPrimes
  rw [← List.prod_toFinset (fun n : ℕ => (n : ℝ)) (sort_nodup S (· ≥ ·))]
  simp

theorem DPlus_branch {D : ℝ} {p : ℕ} {S T : Finset ℕ} (hp : 0 < p)
    (hS : ∀ a ∈ S, p < a) (hT : ∀ a ∈ T, a < p) (he : Even S.card) :
    DPlus D (S ∪ insert p T) ↔ DPlus D S ∧
      (∏ a ∈ S, (a : ℝ)) * (p : ℝ)^3 < D ∧
      DMinus (D / ((∏ a ∈ S, (a : ℝ)) * p)) T := by
  have hs (a : ℕ) (ha : a ∈ S) (q : ℕ) (hq : q ∈ insert p T) : q < a := by
    rcases mem_insert.mp hq with rfl | hq
    · exact hS a ha
    · exact (hT q hq).trans (hS a ha)
  have ev : Even (descPrimes S).length := by simpa [descPrimes] using he
  have hpos : 0 < (∏ a ∈ S, (a : ℝ)) * p := by
    exact mul_pos (prod_pos (fun a ha => Nat.cast_pos.mpr (hp.trans (hS a ha)))) (by positivity)
  rw [DPlus, desc_union hs, riCond_append, ite_eq_left ev, desc_prod, one_mul,
    descPrimes_insert hT, riCond]
  simp only [↓reduceIte, DPlus, DMinus]
  have hh := riCond_mul false D _ 1 hpos (descPrimes T)
  simpa only [mul_one] using and_congr_right fun _ => and_congr_right fun _ => hh

theorem split_filter_gt {S T : Finset ℕ} {p : ℕ} (hS : ∀ a ∈ S, p < a)
    (hT : ∀ a ∈ T, a < p) :
    (S ∪ insert p T).filter (fun q => p < q) = S := by
  ext x
  simp only [mem_filter, mem_union, mem_insert]
  constructor
  · rintro ⟨hx|rfl|hx,h⟩
    · exact hx
    · exact (lt_irrefl _ h).elim
    · exact (hT _ hx).not_gt h |>.elim
  · exact fun hx => ⟨Or.inl hx,hS _ hx⟩

theorem split_filter_lt {S T : Finset ℕ} {p : ℕ} (hS : ∀ a ∈ S, p < a)
    (hT : ∀ a ∈ T, a < p) :
    (S ∪ insert p T).filter (fun q => q < p) = T := by
  ext x
  simp only [mem_filter, mem_union, mem_insert]
  constructor
  · rintro ⟨hx|rfl|hx,h⟩
    · exact (hS _ hx).not_gt h |>.elim
    · exact (lt_irrefl _ h).elim
    · exact hx
  · exact fun hx => ⟨Or.inr (Or.inr hx),hT _ hx⟩

theorem sum_powerset_split {P : Finset ℕ} {p : ℕ} (hp : p ∈ P)
    (f : Finset ℕ → ℝ) (h0 : ∀ U, p ∉ U → f U = 0) :
    (∑ U ∈ P.powerset, f U) =
      ∑ S ∈ (P.filter fun q => p < q).powerset,
        ∑ T ∈ (P.filter fun q => q < p).powerset, f (S ∪ insert p T) := by
  have hh : (∑ U ∈ P.powerset, f U) = ∑ U ∈ P.powerset.filter (p ∈ ·), f U := by
    symm
    apply sum_subset (filter_subset ..)
    intro U hU hn
    exact h0 U fun h => hn (mem_filter.mpr ⟨hU,h⟩)
  rw [hh, ← sum_product']
  symm
  apply sum_bij (fun x _ => x.1 ∪ insert p x.2)
  · rintro ⟨S,T⟩ hx
    obtain ⟨hS,hT⟩ := mem_product.mp hx
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, mem_union.mpr (Or.inr (mem_insert_self _ _))⟩
    exact union_subset ((mem_powerset.mp hS).trans (filter_subset ..))
      (insert_subset_iff.mpr ⟨hp,(mem_powerset.mp hT).trans (filter_subset ..)⟩)
  · rintro ⟨S,T⟩ hx ⟨A,B⟩ hy h
    obtain ⟨hS,hT⟩ := mem_product.mp hx
    obtain ⟨hA,hB⟩ := mem_product.mp hy
    have hs (a) (ha : a ∈ S) := (mem_filter.mp (mem_powerset.mp hS ha)).2
    have ht (a) (ha : a ∈ T) := (mem_filter.mp (mem_powerset.mp hT ha)).2
    have ha (a) (ha : a ∈ A) := (mem_filter.mp (mem_powerset.mp hA ha)).2
    have hb (a) (ha : a ∈ B) := (mem_filter.mp (mem_powerset.mp hB ha)).2
    change S ∪ insert p T = A ∪ insert p B at h
    exact Prod.ext (by rw [← split_filter_gt hs ht, h, split_filter_gt ha hb])
      (by rw [← split_filter_lt hs ht, h, split_filter_lt ha hb])
  · intro U hU
    obtain ⟨hs,hm⟩ := mem_filter.mp hU
    have hu := mem_powerset.mp hs
    refine ⟨(U.filter fun q => p < q, U.filter fun q => q < p), mem_product.mpr
      ⟨mem_powerset.mpr (filter_subset_filter _ hu), mem_powerset.mpr (filter_subset_filter _ hu)⟩, ?_⟩
    ext x
    simp only [mem_union, mem_insert, mem_filter]
    constructor
    · rintro (h|rfl|h)
      · exact h.1
      · exact hm
      · exact h.1
    · intro hm'
      rcases lt_trichotomy x p with h|h|h
      · exact Or.inr (Or.inr ⟨hm',h⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨hm',h⟩
  · intros
    rfl

end Chen1715.Base
end

end PartBaseBranch

section PartBaseBranchPrice

noncomputable section
namespace Chen1715.Base
open Finset Real BuchstabSwitching ChenCore
open scoped Classical

def branch (X j D : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  stop X j S p ∧ survives X j S ∧ DPlus D S ∧
    (∏ a ∈ S, (a : ℝ)) * (p : ℝ)^3 < (D : ℝ)

theorem firstStop_DPlus {X j D p : ℕ} {S T : Finset ℕ} (hp : 0 < p)
    (hS : ∀ a ∈ S, p < a) (hT : ∀ a ∈ T, a < p) :
    firstStop X j (S ∪ insert p T) p ∧ DPlus D (S ∪ insert p T) ↔
      branch X j D S p ∧ DMinus ((D : ℝ) / ((∏ a ∈ S, (a : ℝ)) * p)) T := by
  rw [firstStop, split_filter_gt hS hT]
  have hpm : p ∈ S ∪ insert p T := mem_union.mpr (Or.inr (mem_insert_self ..))
  constructor
  · rintro ⟨⟨_,hs,hu⟩,hd⟩
    obtain ⟨hd',hc,hm⟩ := (DPlus_branch hp hS hT hs.1).mp hd
    exact ⟨⟨hs,hu,hd',hc⟩,hm⟩
  · rintro ⟨⟨hs,hu,hd',hc⟩,hm⟩
    exact ⟨⟨hpm,hs,hu⟩,(DPlus_branch hp hS hT hs.1).mpr ⟨hd',hc,hm⟩⟩

theorem single_branch {X j D p : ℕ} {S T : Finset ℕ} (hp : 0 < p)
    (hS : ∀ a ∈ S, p < a) (hT : ∀ a ∈ T, a < p) :
    (if firstStop X j (S ∪ insert p T) p ∧ DPlus D (S ∪ insert p T) then
          -((-1 : ℝ)^(S ∪ insert p T).card * ∏ q ∈ S ∪ insert p T, chenG q) else 0) =
      chenG p * (∏ q ∈ S, chenG q) *
        (if branch X j D S p ∧ DMinus ((D : ℝ) / ((∏ a ∈ S, (a : ℝ)) * p)) T then
          (-1:ℝ)^T.card * ∏ q ∈ T, chenG q else 0) := by
  simp only [firstStop_DPlus hp hS hT]
  split_ifs with h
  · have hdis : Disjoint S (insert p T) := by
      refine disjoint_left.mpr ?_
      intro a ha h
      rcases mem_insert.mp h with rfl|h
      · exact lt_irrefl _ (hS a ha)
      · exact (hS a ha).not_gt (hT a h)
    have hn : p ∉ T := fun h => lt_irrefl _ (hT p h)
    have he : Even S.card := h.1.1.1
    rw [card_union_of_disjoint hdis, card_insert_of_notMem hn, prod_union hdis,
      prod_insert hn, pow_add, he.neg_one_pow, pow_succ]
    ring
  · simp

theorem density_difference_eq (X j D : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    density X j D P - WPlus chenG D P =
      ∑ p ∈ P, chenG p * ∑ S ∈ (P.filter fun q => p < q).powerset,
        if branch X j D S p then (∏ q ∈ S, chenG q) *
          WMinus chenG ((D : ℝ) / ((∏ a ∈ S, (a : ℝ)) * p)) (P.filter fun q => q < p)
        else 0 := by
  rw [density_difference]
  apply sum_congr rfl
  intro p hp
  rw [sum_powerset_split hp, mul_sum]
  · apply sum_congr rfl
    intro S hs
    have hS (a) (ha : a ∈ S) : p < a := (mem_filter.mp (mem_powerset.mp hs ha)).2
    by_cases h : branch X j D S p
    · rw [ite_eq_left h, WMinus, sum_filter, ← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro T ht
      have hT (a) (ha : a ∈ T) : a < p := (mem_filter.mp (mem_powerset.mp ht ha)).2
      rw [single_branch (hP p hp) hS hT]
      simp only [h,true_and]
    · rw [ite_eq_right h, mul_zero]
      apply sum_eq_zero
      intro T ht
      have hT (a) (ha : a ∈ T) : a < p := (mem_filter.mp (mem_powerset.mp ht ha)).2
      rw [single_branch (hP p hp) hS hT]
      simp only [h,false_and, ↓reduceIte,mul_zero]
  · intro U hn
    exact ite_eq_right fun h => hn h.1.1

theorem g_nonneg (p : ℕ) : 0 ≤ chenG p := by
  unfold chenG
  split_ifs with h
  · have hp : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    exact div_nonneg zero_le_one (sub_nonneg.mpr hp.le)
  · exact le_rfl

theorem density_difference_le (X r : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (hc : ∀ p ∈ P, ∀ S ∈ (P.filter fun q => p < q).powerset,
      branch X (Nat.log 2 r) (markLevel X (Nat.log 2 r)) S p →
      costGate X r S p ∧ 2 ≤ log (residual X r S p) / log p) :
    density X (Nat.log 2 r) (markLevel X (Nat.log 2 r)) P -
      WPlus chenG (markLevel X (Nat.log 2 r)) P ≤ branchCost X r P := by
  rw [density_difference_eq _ _ _ _ hP, branchCost]
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (g_nonneg p)
  apply sum_le_sum
  intro S hs
  have hg : 0 ≤ ∏ q ∈ S, chenG q := prod_nonneg fun _ _ => g_nonneg _
  split_ifs with h h' h'
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hg
  · exact (h' (hc p hp S hs h)).elim
  · exact mul_nonneg hg (le_max_left _ _)
  · exact le_rfl

end Chen1715.Base
end

end PartBaseBranchPrice
