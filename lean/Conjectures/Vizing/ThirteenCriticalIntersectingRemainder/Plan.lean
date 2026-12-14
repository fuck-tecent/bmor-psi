import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.States

open Finset
open scoped Classical
namespace Vizing13Inter
theorem charge_le (p : Plan) (h : ℕ) : charge p h ≤ 4 := by
  unfold charge
  split_ifs <;> decide

theorem numFits {p : Plan} {h c : ℕ} (hf : h < 378) (hc : c < 16)
    (ha : (allowed p c).testBit h = true) : (bitSet 4 c).card ≤ charge p h := by
  have hmax := card_le_univ (bitSet 4 c)
  rw [Fintype.card_fin] at hmax
  have hfull : fullStates.testBit h = true := ones_bit.mpr hf
  rw [allowed, negBits_bit hfull, anyBits_bit] at ha
  unfold maskCard at ha
  by_contra! he
  unfold charge at he
  split_ifs at he with h₀ h₁ h₂ h₃
  · exact ha ⟨0, he, h₀⟩
  · exact ha ⟨1, he, h₁⟩
  · exact ha ⟨2, he, h₂⟩
  · exact ha ⟨3, he, h₃⟩
  · omega

noncomputable def budget (p : Plan) (S : Finset V) := if S.card < 4 then charge p (slot S) else 4
noncomputable def choices (p : Plan) (S : Finset V) : Finset (Finset Colors) :=
  if S.card < 4 then univ.filter (fun C => (atC p.acts (maskFor C)).testBit (slot S))
  else {univ}

theorem mem_choices {p : Plan} {S : Finset V} (hs : S.card < 4) {C : Finset Colors} :
    C ∈ choices p S ↔ (atC p.acts (maskFor C)).testBit (slot S) = true := by
  simp [choices,hs]

variable {G : SimpleGraph V} {R : Code} {p : Plan}

theorem supplied {S : Finset V} (hs : S.card < 4) {B : Finset Colors}
    (hG : Matches G R) (hb : uncovered G S ⊆ bitSet 13 (atC p.cells (maskFor B))) :
    (okSup R p (maskFor B)).testBit (slot S) = true := by
  have hf : fullStates.testBit (slot S) = true := ones_bit.mpr (slot_spec hs).1
  rw [okSup,allBits_bit hf]
  intro x hx
  let y : V := ⟨x,hx⟩
  split
  · exact hf
  next h =>
    have hc : ∃ z ∈ S, Cvr G z y := by
      by_contra! he
      exact h (mem_bitSet.mp (hb (mem_filter.mpr ⟨mem_univ y,he⟩)))
    obtain ⟨z,hz,he⟩ := hc
    rw [closedAt,anyBits_bit]
    refine ⟨z,z.isLt,?_⟩
    have hz' : z ∈ mark (slot S) := (slot_spec hs).2.symm ▸ hz
    rw [ite_eq_left ((hG z y).mpr he)]
    exact marked.mp hz'

theorem state_subset {S : Finset V} (hs : S.card < 4) {C : Finset Colors}
    (h : runPlan R p = true) (hc : C ∈ choices p S) :
    S ⊆ bitSet 13 (atC p.cells (maskFor C)) ∧ C.card ≤ budget p S := by
  have hf : fullStates.testBit (slot S) = true := ones_bit.mpr (slot_spec hs).1
  have hbit := (mem_choices hs).mp hc
  simp only [runPlan,Bool.and_eq_true,beq_iff_eq] at h
  have hc' : maskFor C < 16 := maskFor_lt _
  have hAll := h.1.2
  have hrow := (allBits_bit hf).mp (show (allBits fullStates 16 _).testBit (slot S) = true from
      congrArg (fun n : ℕ => n.testBit (slot S)) hAll |>.trans hf) _ hc'
  have both := and_bit.mp ((or_bit.mp hrow).resolve_left (fun hn => (negBits_bit hf).mp hn hbit))
  refine ⟨?_, ?_⟩
  · intro x hx
    apply mem_bitSet.mpr
    have hx' : x ∈ mark (slot S) := by rwa [(slot_spec hs).2]
    have he := (allBits_bit hf).mp both.1 _ x.isLt
    split at he
    · assumption
    · exact False.elim ((negBits_bit hf).mp he (marked.mp hx'))
  · have hn := numFits (slot_spec hs).1 hc' both.2
    simpa [budget,hs,bitSet_maskFor] using hn

theorem plan_options (hG : Matches G R) (h : runPlan R p = true) :
    ∃ g : PaletteGroup G, g.K = univ ∧
      ∀ S C, C ∈ g.options S → C.card ≤ budget p S := by
  have h' := h
  simp only [runPlan,monotest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at h'
  refine ⟨⟨univ,choices p,fun B => bitSet 13 (atC p.cells (maskFor B)), ?_, ?_, ?_, ?_, ?_⟩,
    rfl,?_⟩
  · intro S
    by_cases hs : S.card < 4
    · have hf : fullStates.testBit (slot S) = true := ones_bit.mpr (slot_spec hs).1
      have he := h'.1.1.2
      rw [← he,anyBits_bit] at hf
      obtain ⟨c,hc,ha⟩ := hf
      refine ⟨bitSet 4 c,(mem_choices hs).mpr ?_⟩
      rwa [maskFor_bitSet (show c < 2^4 from hc)]
    · simp [choices,hs]
  · exact fun _ _ _ => subset_univ _
  · intro S C hc
    by_cases hs : S.card < 4
    · exact (state_subset hs h hc).1
    · have hC : C = univ := by simpa [choices,hs] using hc
      have hm : maskFor (univ : Finset Colors) = 15 := by
        apply bitSet_inj (maskFor_lt _) (show 15 < 2^4 by decide)
        rw [bitSet_maskFor]
        exact (bitSet_full _).symm
      rw [hC,hm,h'.1.1.1.1,show bitSet 13 8191 = univ from bitSet_full _]
      exact subset_univ _
  · intro A B hab
    have hmono := h'.1.1.1.2 _ (show maskFor A < 16 from maskFor_lt _)
    have hsub := hmono.2 _ (show maskFor B < 16 from maskFor_lt _)
    have hx := (maskSub_iff (y := maskFor B) (maskFor_lt A)).mpr (by simpa only [bitSet_maskFor] using hab)
    simp only [hx,Bool.not_true,Bool.false_or] at hsub
    exact (maskSub_iff (n := 13) hmono.1).mp hsub
  · intro S B C _ hc hu hn
    have hs : S.card < 4 := by
      by_contra he
      have : C = univ := by simpa [choices,he] using hc
      exact hn (by simp [this])
    have hf : fullStates.testBit (slot S) = true := ones_bit.mpr (slot_spec hs).1
    have he := h'.2
    have htr : (exchangeTest R p).testBit (slot S) = true := by rw [he]; exact hf
    rw [exchangeTest,allBits_bit hf] at htr
    specialize htr _ (show maskFor C < 16 from maskFor_lt _)
    rw [allBits_bit hf] at htr
    specialize htr _ (show maskFor B < 16 from maskFor_lt _)
    split at htr
    next hbc =>
      have hh := bitSet_or 4 (maskFor B) (maskFor C)
      rw [hbc,bitSet_maskFor,bitSet_maskFor,show bitSet 4 15 = univ from bitSet_full 4] at hh
      exact (hn hh.symm).elim
    next hbc =>
      have has := supplied hs (B := B) hG hu
      have hr := (or_bit.mp htr).resolve_left (fun he' =>
        (negBits_bit hf).mp he' (and_bit.mpr ⟨has,(mem_choices hs).mp hc⟩))
      rw [replaceAct,anyBits_bit] at hr
      obtain ⟨d,hd,hact⟩ := hr
      split at hact
      next hgood =>
        refine ⟨bitSet 4 d,(mem_choices hs).mpr ?_,?_⟩
        · rwa [maskFor_bitSet (show d < 2^4 from hd)]
        · simpa only [bitSet_maskFor] using maskImprove_iff.mp hgood
      · simp at hact
  · intro S C hC
    change C ∈ choices p S at hC
    by_cases hs : S.card < 4
    · exact (state_subset hs h hC).2
    · simpa [budget,hs,Colors] using card_le_univ C

end Vizing13Inter
