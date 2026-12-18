import Mathlib
import Conjectures.OddPerfect.ZelinskyZ11.Z11First
import Conjectures.OddPerfect.ZelinskyZ11.Z11Second
import Conjectures.OddPerfect.ZelinskyZ11.Z11ThirdSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11FourthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11FifthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11SixthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11SeventhSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11EighthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11NinthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11TenthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11EleventhSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11TwelfthSet
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set13
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set14
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set15
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set16
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set17
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set18
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set19
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set20
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set21
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set22
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set23
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set24
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set25
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set26
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set27
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set28
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set29
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set30
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set31
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set32
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set33
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set34
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set35
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set36
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set37
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set38
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set39
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set40
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set41
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set42
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set43
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set44
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set45
import Conjectures.OddPerfect.ZelinskyZ11.Z11Set46

namespace Z11

set_option maxHeartbeats 1200000 in
theorem clear_all {b c d : ℕ} (ht : (b,c,d) ∈ allGroups) : cleared b c d := by
  simp only [allGroups,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
  rcases ht with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact clear_5_37_53
  · exact clear_5_23_107
  · exact clear_5_19_233
  · exact clear_5_19_227
  · exact clear_5_37_43
  · exact clear_5_23_89
  · exact clear_5_23_103
  · exact clear_5_29_67
  · exact clear_5_19_223
  · exact clear_7_13_23
  · exact clear_5_37_47
  · exact clear_5_43_47
  · exact clear_5_17_743
  · exact clear_5_17_733
  · exact clear_5_17_727
  · exact clear_5_17_719
  · exact clear_5_17_709
  · exact clear_5_17_683
  · exact clear_5_17_739
  · exact clear_5_19_199
  · exact clear_5_19_197
  · exact clear_7_11_37
  · exact clear_5_23_97
  · exact clear_5_17_677
  · exact clear_5_17_673
  · exact clear_5_17_653
  · exact clear_5_17_643
  · exact clear_5_17_619
  · exact clear_5_29_43
  · exact clear_5_17_607
  · exact clear_7_11_47
  · exact clear_7_11_41
  · exact clear_5_17_659
  · exact clear_5_17_617
  · exact clear_5_19_179
  · exact clear_5_17_599
  · exact clear_5_19_193
  · exact clear_5_17_577
  · exact clear_5_17_587
  · exact clear_5_17_563
  · exact clear_5_17_569
  · exact clear_5_19_157
  · exact clear_5_19_173
  · exact clear_5_17_557
  · exact clear_5_23_73
  · exact clear_5_17_593
  · exact clear_5_17_547
  · exact clear_7_11_31
  · exact clear_5_19_137
  · exact clear_5_17_523
  · exact clear_5_23_83
  · exact clear_5_19_167
  · exact clear_5_29_53
  · exact clear_5_29_47
  · exact clear_5_17_499
  · exact clear_5_19_139
  · exact clear_5_19_127
  · exact clear_5_17_509
  · exact clear_5_23_79
  · exact clear_5_17_433
  · exact clear_5_17_487
  · exact clear_5_19_163
  · exact clear_5_17_479
  · exact clear_5_29_37
  · exact clear_5_23_59
  · exact clear_5_19_149
  · exact clear_5_23_67
  · exact clear_5_17_463
  · exact clear_5_19_113
  · exact clear_5_17_457
  · exact clear_5_17_503
  · exact clear_5_17_449
  · exact clear_5_17_467
  · exact clear_5_17_439
  · exact clear_5_19_109
  · exact clear_5_17_419
  · exact clear_5_23_53
  · exact clear_5_19_107


end Z11

theorem Conjectures.OddPerfect.ZelinskyZ11 : (
open scoped Classical in
∀ R : ℕ, 1 < R → Odd R → Squarefree R → 3 ∣ R →
 R.primeFactors.card = 8 → R = 2*R.totient + 3 →
 let I := R.primeFactors
 let first := fun (U : Finset ℕ) (j : ℕ) =>
   U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q
 ∀ U : Finset ℕ, first U 4 →
 ((∃ p ∈ ({257,263,269,277,283,293,313,317,337,347,349,353,359,367,373,379,383,389,397} : Finset ℕ),
    U = {3,5,17,p}) ∨ U = {3,5,19,97} ∨ U = {3,5,19,103})) := by
  exact Z11.reduction (Z11.classify_all fun _ _ _ h => Z11.clear_all h)
