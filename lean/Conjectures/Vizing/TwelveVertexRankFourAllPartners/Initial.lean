import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialEightEarly
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedChecks0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedChecks1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedChecks2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedChecks3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.SeedCatalog
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialCatalog
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialSeven

section

namespace Vizing12

private theorem finishA_part (i : ℕ) (hi : i < 31) : finishA 8 7 (aSeedPart i) = aEndPart i := by
  interval_cases i
  · exact finishA0
  · exact finishA1
  · exact finishA2
  · exact finishA3
  · exact finishA4
  · exact finishA5
  · exact finishA6
  · exact finishA7
  · exact finishA8
  · exact finishA9
  · exact finishA10
  · exact finishA11
  · exact finishA12
  · exact finishA13
  · exact finishA14
  · exact finishA15
  · exact finishA16
  · exact finishA17
  · exact finishA18
  · exact finishA19
  · exact finishA20
  · exact finishA21
  · exact finishA22
  · exact finishA23
  · exact finishA24
  · exact finishA25
  · exact finishA26
  · exact finishA27
  · exact finishA28
  · exact finishA29
  · exact finishA30

theorem aCodes_eq_parts : aCodes 8 = (List.range 31).flatMap aEndPart := by
  change finishA 8 7 (aLevel 8 7) = _
  rw [seed8_split, finishA_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact finishA_part i (List.mem_range.mp hi)

theorem codes8 :
    aSort 28 (aCodes 8) = aSort 28 (aTable 8 ++ (orderFailures 8).map OrderFailure.code) := by
  rw [aCodes_eq_parts]
  exact codeParts8


end Vizing12

end

section

namespace Vizing12

private theorem initial_codes (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8) :
    aSort 28 (aCodes m) = aSort 28 (aTable m ++ (orderFailures m).map OrderFailure.code) := by
  interval_cases m
  · exact codes4
  · exact codes5
  · exact codes6
  · exact codes7
  · exact codes8

private theorem initial_failure (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8) :
    (orderFailures m).all (failureCheck m) = true := by
  interval_cases m
  · rfl
  · rfl
  · exact failureCheck6
  · exact failureCheck7
  · exact failureCheck8

theorem initial (G : SimpleGraph V) (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8) (hg : Good G)
    (hn : Normal G m) : ∃ a ∈ aTable m, KnownA G m a := by
  obtain ⟨L, hL, hknown⟩ := generated_rows (by omega) hn hg.1
  have ha : aCode L ∈ aCodes m := List.mem_map_of_mem hL
  have hs := (mem_aSort 28 (aCodes m)).mpr ha
  rw [initial_codes m hm hx] at hs
  have hsplit := (mem_aSort 28 (aTable m ++ (orderFailures m).map OrderFailure.code)).mp hs
  rcases List.mem_append.mp hsplit with hab | hbad
  · exact ⟨aCode L, hab, hknown.knownA hx⟩
  · obtain ⟨w, hw, he⟩ := List.mem_map.mp hbad
    have hcheck := List.all_eq_true.mp (initial_failure m hm hx) w hw
    exact (failure_excludes (by omega) hn w hcheck (he.symm ▸ hknown.knownA hx)).elim

end Vizing12

end
