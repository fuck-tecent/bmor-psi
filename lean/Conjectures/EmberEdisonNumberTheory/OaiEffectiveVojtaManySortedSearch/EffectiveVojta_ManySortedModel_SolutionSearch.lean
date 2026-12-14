import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms.HerbrandSearch_Validity
import Mathlib.Computability.Partrec

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Encodable

structure Config where
  clock : Clock
  theory : Fm
  query : Fm

namespace Config

variable {I O : Type} [Primcodable I] [Primcodable O]

 

def step (cfg : Config) (i : I) (n : ℕ) : Option O :=
  (decode n).bind fun p : O × ℕ =>
    cond (check cfg.clock cfg.theory cfg.query (encode i, encode p.1) p.2) (some p.1) none

 
def solve (cfg : Config) : I →. O :=
  fun i => Nat.rfindOpt (cfg.step i)

end Config
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
