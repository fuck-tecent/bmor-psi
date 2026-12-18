import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Sec1011
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S9To12.Glue2

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S58

namespace TruncData

open Scholz.S9_12 HiProj Sec8b Sec1011

theorem false_of_PathData {T : TruncData} {i0 : ℕ} (PD : PathData T i0)
    {C : Coords T.val PD.Rr} (H : Low T C i0) (Bd : T.TransferBounds PD.Rr)
    (hA1R : |T.val (T.A 1)| + 1 ≤ PD.Rr) (hA1 : 0 < T.val (T.A 1)) (hi02 : 2 ≤ i0)
    (V : Vec18Out (T.expData C) T.r)
    (hrc : ∀ e ∈ Hset (T.expData C) T.r, e.1 < i0 ∧ i0 ≤ e.2)
    (hcol_card : ((Hset (T.expData C) T.r).image Prod.snd).card ≤ 2 ^ 300 * K)
    (hColHyp : ∀ i, i0 ≤ i → i ≤ T.r → (0, i) ∉ Hset (T.expData C) T.r → ColHyp C i0 i) :
    False := by
  classical
  obtain ⟨HP⟩ := exists_HiProj PD H
  obtain ⟨S8⟩ := exists_Sec8Out PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
  have hB1 := bad1_props PD HP H Bd hA1R hA1 hi02 hrc hColHyp
  have hF := Ffam_props PD H Bd hA1R hA1 hi02 hrc hColHyp
  let inp : Input912 (Option (Sym2 T.r)) (Bnd PD) T.Term PD.Node PD.Ω (RL PD) (CL PD) PD.Gate PD.Node :=
    { D9 := D9Of PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
      hrowLow := fun e he => (hrc e he).1
      hcolHigh := fun e he => (hrc e he).2
      fe := S8.fe
      colOfB := S8.colOfB
      hBnd := card_Bnd_le PD
      Img := Img PD HP
      hImgFin := finiteDimensional_Img PD HP
      hImg := finrank_Img_le PD HP H Bd hA1R hA1 V hrc
      Qv := S8.Qv
      hQ1 := S8.hQ1
      hQz := S8.hQz
      hcentral := S8.hcentral
      Bad1 := Bad1 PD HP hi02
      Nv := Nv PD HP hi02
      hBad1High := hB1.1
      hN1 := hB1.2.1
      hN2 := hB1.2.2.1
      hNz := hB1.2.2.2.1
      hNimg := hB1.2.2.2.2
      Bad2 := Bad2 PD HP hi02
      Sl := Sl PD HP hi02
      colOfSlot := PD.gateCol
      hs := fun g => (PD.ht (PD.sparent g) : ℝ)
      δ := delta10 PD
      hsep := Sl_hsep PD HP H Bd hA1R hA1 hi02
      Exc := ∅
      hExc := by simp
      Xh := PD.Xh
      ht := fun x => (PD.ht x : ℝ)
      hXh := PD.hXh_card (eq22 H Bd hA1R hA1 PD V hrc)
      hBad2 := fun i hi => Or.inr (Finset.mem_filter.mp hi).2.2.2
      dp := PD.dp
      hdp := sum_dp_le PD hrc H.hi0
      GapRows := GapRows PD HP hi02
      hGap := card_GapRows_le PD HP hi02
      F := Ffam PD C hi02
      k := kVec PD C
      hFk := hF.1
      hFpos := hF.2.1
      hFbal := hF.2.2.1
      fo := foFun PD C hi02
      hfo := fun e hdom =>
        lt_of_lt_of_le (hF.2.2.2.1 e hdom.1.1 (by have := hdom.1.2.1; omega) hdom.1.2.2.2.2.2)
          (PD.nrun_le e.2)
      hfoAct := fun s i hdom => hF.2.2.2.2.1 s i hdom.1.1 hdom.1.2.2.2.2.2
      hHpos := hF.2.2.2.2.2.1
      rlab := rlabFun PD
      clab := clabFun PD
      rowOf := rowOfFun PD hi02
      colOf := colOfFun PD
      hrlab := fun i j π hπ hdom _ =>
        hrlab_proof PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπ hdom
      hclab := fun i j π hπ hdom _ =>
        hclab_proof PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp hπ hdom
      hRL := card_RL_le PD
      hCL := card_CL_le PD
      RM := mkRM PD C
      CM := mkCM PD HP H Bd hA1R hA1 hi02 V hrc hcol_card hColHyp
      hCMf := fun _ _ => rfl
      hCMk := fun _ _ => rfl
      hCMQ := fun _ _ _ _ => by unfold mkCM; ext π; simp only [Finset.mem_filter]; rfl
      hCMCmp := fun i j s hs => by
        rcases hs with ⟨e, hdom, rfl, hfo, he1⟩ | hz
        · left; refine ⟨?_, ?_⟩
          · rw [← he1]; exact hdom.1.1
          · rw [← he1]; exact hfo
        · right; exact hz }
  exact inp.false_of_input

end TruncData

end Scholz.S58
