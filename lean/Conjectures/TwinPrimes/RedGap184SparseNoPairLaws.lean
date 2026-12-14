import Mathlib

/- Adapted from OpenAI Math, OAI/Optimization/LinearProgramming/Farkas/Sparse.lean
   (Apache-2.0). Retain the finite support and omit the objective. -/
open Finset Module

private lemma thin {ι E : Type} [AddCommGroup E] [Module ℚ E]
    (v : ι → E) (s : Finset ι) (w : ι → ℚ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → ℚ), t ⊆ s ∧ LinearIndepOn ℚ v (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • v i) = ∑ i ∈ s, w i • v i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih =>
  by_cases hind : LinearIndepOn ℚ v (s : Set ι)
  · exact ⟨s,w,Subset.rfl,hind,hw,rfl⟩
  obtain ⟨u, hu, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp hind
  obtain ⟨g,hgz,hk⟩ : ∃ g : ι → ℚ, (∑ i ∈ s, g i • v i) = 0 ∧ 0 < g j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨fun i => -u i,by simp [neg_smul,hu],neg_pos.mpr h⟩
    · exact ⟨u,hu,h⟩
  let pos := s.filter fun i => 0 < g i
  obtain ⟨p, hp, hpmin⟩ := pos.exists_min_image (fun i => w i / g i)
    ⟨j, mem_filter.mpr ⟨hj, hk⟩⟩
  obtain ⟨hps, hpg⟩ := mem_filter.mp hp
  let a := w p / g p
  let w' := fun i => w i - a * g i
  have ha : 0 ≤ a := div_nonneg (hw p hps) hpg.le
  have hw' : ∀ i ∈ s, 0 ≤ w' i := by
    intro i hi
    apply sub_nonneg.mpr
    by_cases hgi : 0 < g i
    · exact (le_div_iff₀ hgi).mp (hpmin i (mem_filter.mpr ⟨hi, hgi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hgi)).trans (hw i hi)
  have hpzero : w' p = 0 := by simp [w', a, hpg.ne']
  have heq : ∑ i ∈ s.erase p, w' i • v i = ∑ i ∈ s, w i • v i := by
    rw [sum_erase (f := fun i => w' i • v i) s (by simp [hpzero])]
    simp only [w', sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hgz, smul_zero, sub_zero]
  obtain ⟨t,z,ht,hi,hz,hrep⟩ := ih (s.erase p) (erase_ssubset hps) w'
    (fun i hi => hw' i (mem_of_mem_erase hi))
  exact ⟨t,z,ht.trans (erase_subset p s),hi,hz,hrep.trans heq⟩

theorem Conjectures.TwinPrimes.RedGap184SparseNoPairLaws : (by
  classical
  exact
    ∀ H : Finset ℕ,
    let C := H.powerset.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x < y → x+184 < y
    let law := fun w : Finset ℕ → ℚ => (∀ S ∈ C, 0 ≤ w S) ∧ (∑ S ∈ C, w S) = 1
    let hit := fun (w : Finset ℕ → ℚ) (x y : ℕ) =>
      ∑ S ∈ C.filter (fun S => x ∈ S ∧ y ∈ S), w S
    ∀ w, law w → ∃ v, law v ∧
      (C.filter fun S => 0 < v S).card ≤ 1 + H.card + H.card.choose 2 ∧
      ∀ x ∈ H, ∀ y ∈ H, hit v x y = hit w x y) := by
  classical
  intro H C law hit w hw
  let F : Finset ℕ → Option ↥H.sym2 → ℚ := fun S j =>
    match j with
    | none => 1
    | some i => if i.val ∈ S.sym2 then 1 else 0
  obtain ⟨t,z,ht,hi,hz,he⟩ := thin F C w hw.1
  let v : Finset ℕ → ℚ := fun S => if S ∈ t then z S else 0
  have vs : (∑ S ∈ C, v S • F S) = ∑ S ∈ C, w S • F S := by
    rw [← he, ← sum_subset ht (f := fun S => v S • F S) (by intro S _ h; simp [v,h])]
    exact sum_congr rfl (fun S h => by simp [v,h])
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro S _
    unfold v
    split
    · exact hz _ ‹_›
    · exact le_rfl
  · have hh := congrFun vs none
    simpa [sum_apply,Pi.smul_apply,F,hw.2] using hh
  · have hs : (C.filter fun S => 0 < v S) ⊆ t := by
      intro S h
      by_contra hn
      simpa [v,hn] using (mem_filter.mp h).2
    have hc : t.card ≤ Module.finrank ℚ (Option ↥H.sym2 → ℚ) := by
      simpa using hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_option,Fintype.card_coe,Finset.card_sym2,
      Nat.choose_succ_succ,Nat.choose_one_right] at hc
    change t.card ≤ H.card + H.card.choose 2 + 1 at hc
    exact (card_le_card hs).trans (by omega)
  · intro x hx y hy
    have h := congrFun vs (some ⟨s(x,y),Finset.mk_mem_sym2_iff.mpr ⟨hx,hy⟩⟩)
    simpa [sum_apply,Pi.smul_apply,F,Finset.mk_mem_sym2_iff,hit,Finset.sum_filter] using h
