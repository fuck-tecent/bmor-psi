import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperDefs

/- BrickAuxUpperTail -/
section

/-!
An adaptation of WeakChenLi2026S2SieveLower.CutTail (Goldbach-Proofs,
Apache-2.0), with the Rosser definitions from logtrusoul's
Dyadic2kLitRiNarrowStripSieve via PortWangSieveS1BaseCountLowerPremise.SieveLayers
at 535756d182695a46dcc52db63def774131db933d.
The first rejected initial segment has odd cardinality, so its contribution comes
from a lower sieve on the remaining primes with the opposite sign.
-/

open Finset Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Cut
variable {P F G s t : Finset ℕ} {allow : Finset ℕ → Prop} {D p q : ℕ}

private def Begins (F s : Finset ℕ) : Prop :=
  ∃ p ∈ s, F = s.filter (p ≤ ·)

private theorem nested (s : Finset ℕ) (hpq : p ≤ q) :
    (s.filter (p ≤ ·)).filter (q ≤ ·) = s.filter (q ≤ ·) := by
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hpq.trans h.2⟩,h.2⟩⟩

private theorem unique_le (hp : p ∈ s) (hpq : p ≤ q)
    (ha : First allow D (s.filter (p ≤ ·))) (hb : First allow D (s.filter (q ≤ ·)))
    (hq : q ∈ s) : p = q := by
  by_contra hne
  apply hb.bad
  rw [← nested s hpq]
  apply ha.before q (mem_filter.mpr ⟨hq,hpq⟩)
  · rw [nested s hpq]
    exact hb.odd
  · intro he
    have h : p ∈ s.filter (p ≤ ·) := mem_filter.mpr ⟨hp,le_rfl⟩
    rw [← he] at h
    exact hne (le_antisymm hpq (mem_filter.mp h).2)

private theorem unique (ha : First allow D F) (hb : First allow D G)
    (hf : Begins F s) (hg : Begins G s) : F = G := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  have he : p = q := (le_total p q).elim
    (fun h => unique_le hp h ha hb hq) (fun h => (unique_le hq h hb ha hp).symm)
  rw [he]

private theorem exists_first (hpr : ∀ p ∈ s, p.Prime)
    (h : s.prod id < D) (hleg : UpperRosserAdmissibleSet D s)
    (hbad : ¬ Pass allow s) : ∃ F, First allow D F ∧ Begins F s := by
  let b := s.filter (fun p => Odd (s.filter (p ≤ ·)).card ∧ ¬ allow (s.filter (p ≤ ·)))
  have hb : b.Nonempty := by
    by_contra h0
    exact hbad fun p hp he => by
      by_contra hn
      exact h0 ⟨p,mem_filter.mpr ⟨hp,he,hn⟩⟩
  let p := b.max' hb
  have hp : p ∈ b := max'_mem _ _
  have hps := (mem_filter.mp hp).1
  have hf := (mem_filter.mp hp).2
  refine ⟨s.filter (p ≤ ·),?_,p,hps,rfl⟩
  refine ⟨⟨p,mem_filter.mpr ⟨hps,le_rfl⟩⟩, hf.1,?_,?_,hf.2,?_⟩
  · exact lt_of_le_of_lt (prod_le_prod_of_subset_of_one_le (filter_subset _ s)
      (fun q hq _ => (hpr q hq).pos)) h
  · intro q hq he
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    rw [nested s hpq] at he ⊢
    exact hleg q hq he
  · intro q hq he hne
    obtain ⟨hq,hpq⟩ := mem_filter.mp hq
    rw [nested s hpq] at he hne ⊢
    by_contra hn
    have hq' : q ∈ b := mem_filter.mpr ⟨hq,he,hn⟩
    exact hne (by rw [le_antisymm hpq (le_max' _ _ hq')])

private theorem sifted_diff (hss : s ⊆ P) (hp : ∀ p ∈ P, p.Prime) (D : ℕ)
    (allow : Finset ℕ → Prop) (g : Finset ℕ → ℝ) :
    (upperRosserSetWeight D s - setWeight allow D s) * g s =
      ∑ F ∈ P.powerset.filter (First allow D),
        if Begins F s then upperRosserSetWeight D s * g s else 0 := by
  by_cases ha : Pass allow s
  · rw [setWeight, ite_eq_left ha, sub_self, zero_mul]
    symm
    apply sum_eq_zero
    intro F hF
    apply ite_eq_right
    rintro ⟨p,hp,rfl⟩
    have hf := (mem_filter.mp hF).2
    exact hf.bad (ha p hp hf.odd)
  rw [setWeight, ite_eq_right ha, sub_zero]
  by_cases hleg : s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · obtain ⟨F,hF,hb⟩ := exists_first (fun p h => hp p (hss h)) hleg.1 hleg.2 ha
    have hf : F ⊆ P := by
      obtain ⟨p,_,rfl⟩ := hb
      exact (filter_subset _ s).trans hss
    rw [sum_eq_single_of_mem F (mem_filter.mpr ⟨mem_powerset.mpr hf,hF⟩)]
    · rw [ite_eq_left hb]
    · intro G hG hne
      exact ite_eq_right (fun hg => hne (unique (mem_filter.mp hG).2 hF hg hb))
  have hz : upperRosserSetWeight D s = 0 := by
    rw [upperRosserSetWeight, ite_eq_right hleg]
  simp [hz]

theorem remain_disjoint (ht : t ⊆ remain P F) : Disjoint F t := by
  exact disjoint_left.mpr fun q hq hqt => lt_irrefl q ((mem_filter.mp (ht hqt)).2 q hq)

private theorem begins_union (hF : F.Nonempty) (ht : t ⊆ remain P F) :
    Begins F (F ∪ t) := by
  refine ⟨F.min' hF,mem_union_left _ (min'_mem _ _),?_⟩
  ext p
  rw [mem_filter,mem_union]
  constructor
  · exact fun hp => ⟨Or.inl hp,min'_le _ _ hp⟩
  rintro ⟨hp | hp,hle⟩
  · exact hp
  · exact False.elim <| not_lt.mpr hle ((mem_filter.mp (ht hp)).2 _ (min'_mem _ _))

private theorem begins_subset (hb : Begins F s) : F ⊆ s := by
  obtain ⟨p,_,rfl⟩ := hb
  exact filter_subset _ _

private theorem begins_remain (hss : s ⊆ P) (hb : Begins F s) : s \ F ⊆ remain P F := by
  obtain ⟨p,hp,rfl⟩ := hb
  intro q hq
  obtain ⟨hqs,hq'⟩ := mem_sdiff.mp hq
  have hq0 : q < p := lt_of_not_ge (fun h => hq' (mem_filter.mpr ⟨hqs,h⟩))
  exact mem_filter.mpr ⟨hss hqs,fun r hr => hq0.trans_le (mem_filter.mp hr).2⟩

private theorem split_sum (hF : F ⊆ P) (hf : F.Nonempty) (g : Finset ℕ → ℝ) :
    (∑ s ∈ P.powerset, if Begins F s then g s else 0) =
      ∑ t ∈ (remain P F).powerset, g (F ∪ t) := by
  rw [← sum_filter]
  refine sum_bij' (fun s _ => s \ F) (fun t _ => F ∪ t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hss,hb⟩ := mem_filter.mp hs
    exact mem_powerset.mpr (begins_remain (mem_powerset.mp hss) hb)
  · intro t ht
    have h := mem_powerset.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hF (h.trans (filter_subset _ _))),
      begins_union hf h⟩
  · intro s hs
    exact union_sdiff_of_subset (begins_subset (mem_filter.mp hs).2)
  · intro t ht
    exact union_sdiff_cancel_left (remain_disjoint (mem_powerset.mp ht))
  · intro s hs
    rw [union_sdiff_of_subset (begins_subset (mem_filter.mp hs).2)]

theorem sum_diff (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ) (hp : ∀ p ∈ P, p.Prime)
    (g : Finset ℕ → ℝ) :
    (∑ s ∈ P.powerset, (upperRosserSetWeight D s - setWeight allow D s) * g s) =
      ∑ F ∈ P.powerset.filter (First allow D), ∑ t ∈ (remain P F).powerset,
        upperRosserSetWeight D (F ∪ t) * g (F ∪ t) := by
  rw [sum_congr rfl (fun s hs => sifted_diff (mem_powerset.mp hs) hp D allow g),sum_comm]
  refine sum_congr rfl fun F hf => ?_
  obtain ⟨hF,hf⟩ := mem_filter.mp hf
  exact split_sum (mem_powerset.mp hF) hf.nonempty (fun s => upperRosserSetWeight D s * g s)


theorem First.rest_bound (hf : First allow D F) (hF : ∀ p ∈ F, p.Prime) (a : ℕ) :
    a < restLevel D F ↔ (F.prod id) * a < D := by
  have hpos : 0 < F.prod id := prod_pos (fun p hp => (hF p hp).pos)
  have hD : 0 < D := hpos.trans hf.small
  change a < (D - 1) / (F.prod id) + 1 ↔ _
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hpos, Nat.le_sub_one_iff_lt hD, mul_comm]

theorem First.min_sq (hf : First allow D F) (hF : ∀ p ∈ F, p.Prime) :
    (F.min' hf.nonempty)^2 < restLevel D F := by
  apply (hf.rest_bound hF _).mpr
  have he :
    F.filter (F.min' hf.nonempty ≤ ·) = F := filter_eq_self.mpr (fun p hp => min'_le F p hp)
  have h := hf.legal _ (min'_mem F hf.nonempty) (by rw [he]; exact Nat.not_even_iff_odd.mpr hf.odd)
  rwa [he] at h

private theorem expand_left (ht : t ⊆ remain P F) (hp : p ∈ F) :
    (F ∪ t).filter (p ≤ ·) = F.filter (p ≤ ·) := by
  ext q
  rw [mem_filter, mem_union, mem_filter]
  constructor
  · rintro ⟨hq | hq,hle⟩
    · exact ⟨hq,hle⟩
    · exact (not_lt.mpr hle ((mem_filter.mp (ht hq)).2 p hp)).elim
  exact fun h => ⟨Or.inl h.1,h.2⟩

private theorem expand_right (ht : t ⊆ remain P F) (hp : p ∈ t) :
    (F ∪ t).filter (p ≤ ·) = F ∪ t.filter (p ≤ ·) := by
  ext q
  rw [mem_filter, mem_union, mem_union, mem_filter]
  constructor
  · rintro ⟨hq | hq,hle⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hq,hle⟩
  rintro (hq | hq)
  · exact ⟨Or.inl hq, ((mem_filter.mp (ht hp)).2 q hq).le⟩
  exact ⟨Or.inr hq.1,hq.2⟩

private theorem tail_test (hf : First allow D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) (hp : p ∈ t) :
    (¬Even ((F ∪ t).filter (p ≤ ·)).card →
      ((F ∪ t).filter (p ≤ ·)).prod id * p ^ 2 < D) ↔
      (Even (t.filter (p ≤ ·)).card →
        (t.filter (p ≤ ·)).prod id * p ^ 2 < restLevel D F) := by
  have hdis := remain_disjoint ((filter_subset (p ≤ ·) t).trans ht)
  simp only [expand_right ht hp,card_union_of_disjoint hdis,Nat.even_add,
    Nat.not_even_iff_odd.mpr hf.odd,false_iff,not_not,
    prod_union hdis,mul_assoc,hf.rest_bound hF]

theorem First.tail_legal (hf : First allow D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) :
    UpperRosserAdmissibleSet D (F ∪ t) ↔ LowerRosserAdmissibleSet (restLevel D F) t := by
  constructor
  · intro h p hp
    exact (tail_test hf hF ht hp).mp (h p (mem_union_right _ hp))
  · intro h p hp
    rcases mem_union.mp hp with hp | hp
    · rw [expand_left ht hp]
      exact hf.legal _ hp
    · exact (tail_test hf hF ht hp).mpr (h _ hp)

theorem First.tail_weight (hf : First allow D F) (hF : ∀ p ∈ F, p.Prime)
    (ht : t ⊆ remain P F) :
    upperRosserSetWeight D (F ∪ t) = -lowerRosserSetWeight (restLevel D F) t := by
  have hd := remain_disjoint ht
  simp only [upperRosserSetWeight, lowerRosserSetWeight, prod_union hd,
    card_union_of_disjoint hd, Nat.even_add, Nat.not_even_iff_odd.mpr hf.odd, false_iff,
    hf.tail_legal hF ht, hf.rest_bound hF]
  split_ifs <;> norm_num

end EXBrick.Cut
end

end
