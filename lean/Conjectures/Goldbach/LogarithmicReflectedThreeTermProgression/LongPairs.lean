import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Fiber

/-! A difference fibre of a long class is a long class. -/
noncomputable section
namespace ShortAP
open Finset

theorem Long.pairs {X : ℕ} {J : Finset ℤ} (hj : Long X J) (h : ℤ) :
    Long X (Decouple.pairs J h) := by
  refine ⟨?_, le_trans (Nat.cast_le.mpr (card_le_card (Decouple.pairs_subset J h))) hj.2⟩
  obtain ⟨l,u,b,he⟩ := hj.1
  by_cases hh : (b + h % (W X:ℤ)) % (W X:ℤ) = b
  · refine ⟨max l (l-h), min u (u-h), b, ?_⟩
    ext x
    simp only [Decouple.mem_pairs, he, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨hx,hy⟩,hb⟩,⟨hz,ht⟩,_⟩
      exact ⟨⟨⟨hx,by omega⟩,hy,by omega⟩,hb⟩
    · rintro ⟨⟨⟨hx,hy⟩,hz,ht⟩,hb⟩
      exact ⟨⟨⟨hx,hz⟩,hb⟩,⟨by omega,by omega⟩,by rw [Int.add_emod,hb,hh]⟩
  · refine ⟨0,0,b,?_⟩
    simp only [Ioc_self, filter_empty, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx,hy⟩ := Decouple.mem_pairs.mp hx
    rw [he] at hx hy
    have he' := (mem_filter.mp hy).2
    rw [Int.add_emod,(mem_filter.mp hx).2] at he'
    exact hh he'

end ShortAP
