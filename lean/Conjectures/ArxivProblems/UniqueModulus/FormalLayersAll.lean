import Conjectures.ArxivProblems.UniqueModulus.Witness06To19
import Conjectures.ArxivProblems.UniqueModulus.Witness20To30
import Conjectures.ArxivProblems.UniqueModulus.Witness31To34
import Conjectures.ArxivProblems.UniqueModulus.Witness35To42
import Conjectures.ArxivProblems.UniqueModulus.Witness43To45
import Conjectures.ArxivProblems.UniqueModulus.Witness46To50
import Conjectures.ArxivProblems.UniqueModulus.Witness51To55
import Conjectures.ArxivProblems.UniqueModulus.Witness56To59
import Conjectures.ArxivProblems.UniqueModulus.Witness60To63
import Conjectures.ArxivProblems.UniqueModulus.Witness64To65
import Conjectures.ArxivProblems.UniqueModulus.Witness66To69
import Conjectures.ArxivProblems.UniqueModulus.Witness70To73
import Conjectures.ArxivProblems.UniqueModulus.Witness74To77
import Conjectures.ArxivProblems.UniqueModulus.Witness78To80
import Conjectures.ArxivProblems.UniqueModulus.Witness81To83
import Conjectures.ArxivProblems.UniqueModulus.Witness84To85
import Conjectures.ArxivProblems.UniqueModulus.Witness86To88
import Conjectures.ArxivProblems.UniqueModulus.Witness89To90
import Conjectures.ArxivProblems.UniqueModulus.Witness91To93
import Conjectures.ArxivProblems.UniqueModulus.Witness94To95
import Conjectures.ArxivProblems.UniqueModulus.Witness96To98
import Conjectures.ArxivProblems.UniqueModulus.Witness99To99
import Mathlib.Tactic.IntervalCases
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersHits
import Conjectures.ArxivProblems.UniqueModulus.FormalLayersLayerCombination

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalLayers.All
namespace FormalLayers

set_option maxHeartbeats 3000000 in
theorem impossible (n : ℕ) (h₁ : 6 ≤ n) (h₂ : n ≤ 99) : ∀ x, ¬Profile n x := by
  interval_cases n
  · exact case06
  · exact case07
  · exact case08
  · exact case09
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35
  · exact case36
  · exact case37
  · exact case38
  · exact case39
  · exact case40
  · exact case41
  · exact case42
  · exact case43
  · exact case44
  · exact case45
  · exact case46
  · exact case47
  · exact case48
  · exact case49
  · exact case50
  · exact case51
  · exact case52
  · exact case53
  · exact case54
  · exact case55
  · exact case56
  · exact case57
  · exact case58
  · exact case59
  · exact case60
  · exact case61
  · exact case62
  · exact case63
  · exact case64
  · exact case65
  · exact case66
  · exact case67
  · exact case68
  · exact case69
  · exact case70
  · exact case71
  · exact case72
  · exact case73
  · exact case74
  · exact case75
  · exact case76
  · exact case77
  · exact case78
  · exact case79
  · exact case80
  · exact case81
  · exact case82
  · exact case83
  · exact case84
  · exact case85
  · exact case86
  · exact case87
  · exact case88
  · exact case89
  · exact case90
  · exact case91
  · exact case92
  · exact case93
  · exact case94
  · exact case95
  · exact case96
  · exact case97
  · exact case98
  · exact case99

end FormalLayers
end

section
-- FormalLayers.Result
namespace FormalLayers
open Research.Modulus.SignedRows

theorem impossible_profiles {n : ℕ} (hn : 6 ≤ n) (hhi : n ≤ 99) {x : Var → ℝ}
    (he : ExchangeProfile n x) (hl : LengthProfile n x) (ht : TailProfile n x) : False :=
  impossible n hn hhi x (profiles_feasible x hn he hl ht)

theorem no_small {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (board : Board A) (hn : 6 ≤ A.card) (hhi : A.card ≤ 99) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A))
    (ht : TailCenters A (FormalExchange.profile A)) : False := by
  obtain ⟨he',hl,ht'⟩ := concrete_profiles board hn hm he ht
  exact impossible_profiles hn hhi he' hl ht'

end FormalLayers
end
