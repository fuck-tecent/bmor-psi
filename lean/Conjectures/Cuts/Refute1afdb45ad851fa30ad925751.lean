import Mathlib
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Defs
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Part1
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Part2
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Part3

/-!
# Undecidability of the Post Correspondence Problem with Four Binary Pairs

Formal refutation of `L-math-encyclopedia-post-decidable-4`, following the mathematical reduction
of Vesa Halava and Ville Salo, *The Post Correspondence Problem with Four Pairs*
(`arXiv:2612.09469`), combined with an independent reduction from Mathlib's halting problem via
binary Turing machines, two-register bit-machines, 2-tag systems, and Cook's cyclic tag encoding.
-/

theorem Conjectures.Cuts.Refute1afdb45ad851fa30ad925751 : ¬ (by
  classical
  exact
    ComputablePred (fun P : List (List Bool × List Bool) => P.length = 4 ∧ ∃ I : List ℕ, I ≠ [] ∧
     (∀ i ∈ I, i < P.length) ∧ (I.flatMap fun i => (P.getD i ([],[])).1) = (I.flatMap fun i => (P.getD i ([],[])).2))) := by
  intro hdec
  let S := PCP4Refute.Part1.cyclicTagSource
  apply S.undec
  rcases hdec with ⟨_, hf⟩
  have hcomp : Computable (fun n : ℕ =>
      PCP4Refute.Part3.pcp4Instance (24 * S.p) (PCP4Refute.Part2.buildP S (S.w0 n))) :=
    ((PCP4Refute.Part3.pcp4Instance_primrec (24 * S.p)).comp
      ((PCP4Refute.Part2.buildP_primrec S).comp S.hw0_prim)).to_comp
  have hiff : ∀ n,
      PCP4Refute.HasPCP4Sol
          (PCP4Refute.Part3.pcp4Instance (24 * S.p) (PCP4Refute.Part2.buildP S (S.w0 n))) ↔
        PCP4Refute.CTReachesH (by have := S.hp; omega : 0 < S.p) S.α S.h (S.w0 n) := by
    intro n
    rw [PCP4Refute.Part3.pcp4Instance_iff _ _
        (PCP4Refute.Part2.buildP_guarded S (S.w0 n) (S.hw0_ne n)),
      PCP4Refute.Part2.buildP_halts_iff S n]
  classical
  refine ⟨inferInstance, (hf.comp hcomp).of_eq fun n => ?_⟩
  simp only [decide_eq_decide]
  exact hiff n
