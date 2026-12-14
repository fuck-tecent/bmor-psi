import Conjectures.Erdos.TuzaFourIndependentCenters.TuzaBase
import Conjectures.Erdos.TuzaTwoStarRelease

namespace Four
open Finset

theorem release {V C : Type} [DecidableEq V] [DecidableEq C]
    {E P : Finset (Finset V)} {L : V → Finset C} {p : Finset V → C}
    (h : Maximal E P L p) : Release E P L p := by
  classical
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro u
    constructor
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1, j, .refl, hj⟩
    · exact filter_subset _ _
  · rintro e he ⟨i, hi⟩
    refine Conjectures.Erdos.TuzaTwoStarRelease E P L p h.he h.hp h.hok h.maximal e he i ?_
    intro u hu
    obtain ⟨hiL, j, path, hj⟩ := mem_filter.mp (hi u hu)
    refine ⟨hiL, j, ?_, mem_filter.mp hj⟩
    unfold step Z at path
    simpa only [mem_filter] using path
  · intro e he u hu v hv huv
    constructor
    · intro hr
      obtain ⟨_, j, path, hj⟩ := mem_filter.mp hr
      rcases path.cases_head with eq | ⟨k, hs, tail⟩
      · exact ((mem_filter.mp hj).2 e he hu eq).elim
      · obtain ⟨hk, f, hf, huf, hfe, hfree⟩ := hs
        have hfe' := h.hok.2 f hf e he u huf hu hfe
        subst f
        exact ⟨k, mem_filter.mpr ⟨hk, j, tail, hj⟩, hfree v hv huv.symm⟩
    · rintro ⟨j, hj, hfree⟩
      obtain ⟨hjL, k, path, hk⟩ := mem_filter.mp hj
      have hs : step P L p u (p e) j := by
        refine ⟨hjL, e, he, hu, rfl, ?_⟩
        have heq : ({u,v} : Finset V) = e :=
          eq_of_subset_of_card_le (by simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hu hv) (by rw [h.he e (h.hp he), card_pair huv])
        intro w hw hwu
        rw [← heq, mem_insert, mem_singleton] at hw
        exact hw.resolve_left hwu ▸ hfree
      exact mem_filter.mpr ⟨h.hok.1 e he u hu, k, .head hs path, hk⟩
  · rintro u ⟨i, hi, hne⟩
    obtain ⟨_, j, path, hj⟩ := mem_filter.mp hi
    rcases path.cases_tail with eq | ⟨k, _, hs⟩
    · exact (hne (eq ▸ hj)).elim
    · obtain ⟨_, e, he, hu, _, hfree⟩ := hs
      refine ⟨e, he, hu, j, ?_⟩
      intro w hw
      by_cases hw' : w = u
      · exact hw' ▸ hj
      · exact hfree w hw hw'

end Four
