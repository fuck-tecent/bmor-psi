import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.EffectiveStatement
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.Search
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcCutoff.PrimitiveRecursion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcOptimalSearch.OptimalMultiplier

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/EffectiveBound.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective

 
theorem effective_abc_of_log_radical_bound (hB : LogRadicalBound) : EffectiveBound where
  bound _ hδ a b c ha hb hadd hcop :=
    cutoff_mem_multipliers hB hδ a b c ⟨ha, hb, hadd, hcop⟩
  strict _ hδ _ _ _ ht := ratio_lt_seed_of_cutoff_le hB hδ ht
  optimal δ hδ :=
    ⟨finite_cut δ, optimum_pos δ, isLeast_optimum hB hδ, isGreatest_optimum δ⟩
  inputs := rat_pos_num_den
  threshold_eq _ _ := threshold_eq
  comparison p _ _ hq t u _ _ := compareLE_iff p hq t u
  enumeration _ _ hp hq := ⟨winners_ne_nil hp hq, fun _ => mem_winners_global hB hp hq⟩
  value _ _ := maximumPower_spec
  effective :=
    ⟨primrec_threshold, primrec_winners, primrec_maximumPower, primrec_dyadic⟩

end OAI.NumberTheory.ABC.Effective
