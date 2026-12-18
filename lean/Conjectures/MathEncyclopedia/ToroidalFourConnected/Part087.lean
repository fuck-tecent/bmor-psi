import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part009
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part055
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part063
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part070
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part084
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part086

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusFiveDiscFinal
namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph GNW.Five

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
theorem hamiltonian_of_rewiring_final {Pm Qm : F.coverRowGraph.X}
    (h : F.coverRowGraph.RewiringPoints Pm Qm) : G.IsHamiltonian := by
  classical
  obtain ⟨Fr⟩ := F.exists_coverFrame
  obtain ⟨JRp, JRm, JDp, JDm, hxp, hyp, hxm, hym, hlop, hhip, hlom, hhim, -, -, -⟩ :=
    RowGraph.exists_discs_of_rewiring Fr h
  obtain ⟨aP, DLp, haP, hplusP, hstrP⟩ := JDp.dlinks_plus h F.h4 hxp hyp hlop hhip
  obtain ⟨bM, DLm, hbM, hminusM, hzeroM, hstrM⟩ := JDm.dlinks_minus h F.h4 hxm hym hlom hhim
  refine GlueCover.isHamiltonian_of_links JRp JRm Fr h ⟨hlop, hhip⟩ ⟨hlom, hhim⟩ DLp DLm
    (GNW.fg_two_lt_card F.h4) ?_ ?_ hplusP hminusM hzeroM hstrP hstrM
  · show JRm.q (JRm.r₁ + ((bM : ℕ) : ℤ)) = _
    rw [hbM, hym]
  · show JRp.p (JRp.r₁ + ((aP : ℕ) : ℤ)) = _
    rw [haP, hxp]

end GNW.CMap.TorusCoords.FiveData
end Source_TorusFiveDiscFinal

section Source_DiscLemma2
open Classical

namespace GNW

namespace PDisc

variable {V : Type*}

 

theorem lemma2 {k : ℕ} (hk : 2 ≤ k) (D : PDisc V (2 * k)) (Ld : D.Linkage (Pairing.direct k))
    (Lf : D.Linkage (Pairing.fold k hk)) :
    ∃ L : D.Linkage (Pairing.fold k hk), L.IsTutte ∧ L.Ctrl ⟨2 * k - 1, by omega⟩ ∧
      L.Ctrl ⟨k - 1, by omega⟩ ∧
      ∀ u ∈ D.Γ.verts \ L.S, (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨2 * k - 1, by omega⟩) →
        (∃ w ∈ D.Γ.comp L.S u, w ∈ D.seg ⟨k - 1, by omega⟩) → False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨L, hT, hC1, hC2⟩ := lemma2_aux j D Ld Lf
  exact ⟨L, hT, hC1, hC2, noCommon (by omega) D Ld L hT⟩

 

theorem cor3 {K e1 e2 s e : ℕ} (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hs : 1 ≤ s) (hse : s < e)
    (heK : e ≤ K) (D : PDisc V (2 * K + e1 + e2))
    (Lp : D.Linkage (Pairing.strip K e1 e2 he1 he2))
    (Lf : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK))
    (hsame : ∀ j : Fin (2 * K + e1 + e2), ¬ InBlock K e1 s e j → Lp.path j = Lf.path j) :
    ∃ L : D.Linkage (Pairing.stripFold K e1 e2 he1 he2 s e hs hse heK), L.IsTutte :=
  cor3_main he1 he2 hs hse heK D Lp Lf hsame

end PDisc

end GNW
end Source_DiscLemma2

section Source_TorusFiveDiscMain
namespace GNW.CMap.TorusCoords.FiveData

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ρ : G.RotationSystem} {τ : ρ.toCMap.TorusCoords} (F : FiveData ρ τ)

 
theorem hamiltonian_of_rewiring {Pm Qm : F.coverRowGraph.X}
    (h : F.coverRowGraph.RewiringPoints Pm Qm) : G.IsHamiltonian :=
  F.hamiltonian_of_rewiring_final h

end GNW.CMap.TorusCoords.FiveData
end Source_TorusFiveDiscMain
