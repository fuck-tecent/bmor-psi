import Conjectures.ArxivProblems.BayesSecurity.Cramer

/- Adapted for Goldbach from Open Math Agents PR 35697 by @paynebrowning.
   Apache License 2.0, see LICENSE. -/

namespace KintaliPolyTime

open Computability Turing StateTransition BitstringEncoding ComplexityTheory BigOperators
open Arxiv.BayesGames
open PolyTimeLib PolyTimeRatLib KintaliPolyExt KintaliPatternDefs

private abbrev Inp := GameInput × List ℚ
private abbrev Row := List ℚ × ℚ

private lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_fst

private lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  isPolyTime_comp (β := β × γ) hf isPolyTime_snd

private lemma pt_getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (d : β)
    {f : α → List β} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => (f x)[i x]?.getD d) :=
  isPolyTime_comp (β := List β × ℕ) (isPolyTime_pair hf hi) (isPolyTime_listGetD d)

private lemma pt_eqNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_eqNat

private lemma pt_addNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_addNat

private lemma pt_mulNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℕ × ℕ) (isPolyTime_pair ha hb) isPolyTime_mulNat

private lemma pt_addRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_addRat

private lemma pt_subRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x - b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_subRat

private lemma pt_mulRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_mulRat

private lemma pt_negRat {α : Type} [BitstringEncoding α] {a : α → ℚ}
    (ha : IsPolyTime a) : IsPolyTime (fun x => -(a x)) :=
  isPolyTime_comp (β := ℚ) ha isPolyTime_negRat

private lemma pt_leRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x ≤ b x)) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_leRat

private lemma pt_eqRat {α : Type} [BitstringEncoding α] {a b : α → ℚ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  isPolyTime_comp (β := ℚ × ℚ) (isPolyTime_pair ha hb) isPolyTime_eqRat

private lemma pt_not {α : Type} [BitstringEncoding α] {a : α → Bool}
    (ha : IsPolyTime a) : IsPolyTime (fun x => !(a x)) :=
  isPolyTime_comp (β := Bool) ha isPolyTime_not

private lemma pt_and {α : Type} [BitstringEncoding α] {a b : α → Bool}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x && b x) :=
  isPolyTime_comp (β := Bool × Bool) (isPolyTime_pair ha hb) isPolyTime_and

private lemma pt_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a b : α → List β} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x ++ b x) :=
  isPolyTime_comp (β := List β × List β) (isPolyTime_pair ha hb) isPolyTime_append

private lemma pt_singleton {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : α → β} (ha : IsPolyTime a) : IsPolyTime (fun x => [a x]) :=
  isPolyTime_comp (β := β) ha isPolyTime_singleton

private lemma pt_mkRow {α : Type} [BitstringEncoding α]
    {vC vS : α → List ℚ} {vL rhs : α → ℚ}
    (hC : IsPolyTime vC) (hS : IsPolyTime vS) (hL : IsPolyTime vL) (hr : IsPolyTime rhs) :
    IsPolyTime (fun x => mkRow (vC x) (vS x) (vL x) (rhs x)) :=
  isPolyTime_pair (pt_append (pt_append hC hS) (pt_singleton hL)) hr

/- ### 1. `IsPolyTime etaDef` -/

theorem isPolyTime_etaDef : IsPolyTime etaDef := by
  exact isPolyTime_comp (β := ℤ × ℕ)
    (isPolyTime_pair (isPolyTime_const (1 : ℤ)) (isPolyTime_pow2BitLenPow (α := GameInput) 5))
    isPolyTime_divIntRat

/- ### 2. `IsPolyTime decodeDef` -/

theorem isPolyTime_decodeDef : IsPolyTime decodeDef := by
  have hIdcsM : IsPolyTime (fun p : Inp => List.range p.1.2.1.length) :=
    isPolyTime_comp (β := List PayoffPair)
      (pt_fst (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listIndices
  have hIdcsN : IsPolyTime (fun p : Inp => List.range p.1.2.2.length) :=
    isPolyTime_comp (β := List (ℚ × List PayoffPair))
      (pt_snd (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listIndices
  have hLenM : IsPolyTime (fun p : Inp => p.1.2.1.length) :=
    isPolyTime_comp (β := List PayoffPair)
      (pt_fst (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listLength
  have hCov : IsPolyTime (fun p : Inp => (List.range p.1.2.1.length).map fun t => p.2[t]?.getD 0) :=
    isPolyTime_mapCtx hIdcsM
      (pt_getD (0 : ℚ) (pt_snd (isPolyTime_fst (α := Inp) (β := ℕ))) isPolyTime_snd)
  have hAtkElem : IsPolyTime (fun q : (Inp × ℕ) × ℕ =>
      q.1.1.2[q.1.1.1.2.1.length + q.1.2 * q.1.1.1.2.1.length + q.2]?.getD 0) := by
    have hQ : IsPolyTime (fun q : (Inp × ℕ) × ℕ => q) := isPolyTime_id
    have hInp := pt_fst (pt_fst hQ)
    have hM := isPolyTime_comp (β := Inp) hInp hLenM
    have hIdx := pt_addNat (pt_addNat hM (pt_mulNat (pt_snd (pt_fst hQ)) hM)) (pt_snd hQ)
    exact pt_getD (0 : ℚ) (pt_snd hInp) hIdx
  have hAtkRow : IsPolyTime (fun p : Inp × ℕ =>
      (List.range p.1.1.2.1.length).map fun t =>
        p.1.2[p.1.1.2.1.length + p.2 * p.1.1.2.1.length + t]?.getD 0) :=
    isPolyTime_mapCtx
      (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) hIdcsM)
      hAtkElem
  have hAtk : IsPolyTime (fun p : Inp =>
      (List.range p.1.2.2.length).map fun θ =>
        (List.range p.1.2.1.length).map fun t =>
          p.2[p.1.2.1.length + θ * p.1.2.1.length + t]?.getD 0) :=
    isPolyTime_mapCtx hIdcsN hAtkRow
  exact isPolyTime_pair hCov hAtk

/- ### 3. `IsPolyTime patLPDef` -/

private lemma isPolyTime_idcsM : IsPolyTime (fun p : Inp => List.range p.1.2.1.length) :=
  isPolyTime_comp (β := List PayoffPair)
    (pt_fst (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listIndices

private lemma isPolyTime_idcsN : IsPolyTime (fun p : Inp => List.range p.1.2.2.length) :=
  isPolyTime_comp (β := List (ℚ × List PayoffPair))
    (pt_snd (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listIndices

private lemma isPolyTime_lenM : IsPolyTime (fun p : Inp => p.1.2.1.length) :=
  isPolyTime_comp (β := List PayoffPair)
    (pt_fst (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listLength

private lemma isPolyTime_lenN : IsPolyTime (fun p : Inp => p.1.2.2.length) :=
  isPolyTime_comp (β := List (ℚ × List PayoffPair))
    (pt_snd (pt_snd (isPolyTime_fst (α := GameInput) (β := List ℚ)))) isPolyTime_listLength

private lemma isPolyTime_zeroM : IsPolyTime (fun p : Inp => (List.range p.1.2.1.length).map fun _ => (0 : ℚ)) :=
  isPolyTime_mapCtx isPolyTime_idcsM (isPolyTime_const (0 : ℚ))

private lemma isPolyTime_zeroNM :
    IsPolyTime (fun p : Inp =>
      (List.range p.1.2.2.length).flatMap fun _ => (List.range p.1.2.1.length).map fun _ => (0 : ℚ)) :=
  isPolyTime_flatMapCtx isPolyTime_idcsN
    (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_zeroM)

private lemma isPolyTime_basisVec :
    IsPolyTime (fun p : (List ℕ × ℕ) × ℚ => basisVec p.1.1 p.1.2 p.2) := by
  have hg : IsPolyTime (fun q : ((List ℕ × ℕ) × ℚ) × ℕ =>
      if decide (q.2 = q.1.1.2) then q.1.2 else (0 : ℚ)) :=
    isPolyTime_ite
      (pt_eqNat isPolyTime_snd (pt_snd (pt_fst (pt_fst (isPolyTime_id (α := ((List ℕ × ℕ) × ℚ) × ℕ))))))
      (pt_snd (pt_fst (isPolyTime_id (α := ((List ℕ × ℕ) × ℚ) × ℕ))))
      (isPolyTime_const (0 : ℚ))
  exact isPolyTime_mapCtx (pt_fst (pt_fst (isPolyTime_id (α := (List ℕ × ℕ) × ℚ)))) hg

private lemma pt_basisVec {α : Type} [BitstringEncoding α]
    {idcs : α → List ℕ} {idx : α → ℕ} {c : α → ℚ}
    (hi : IsPolyTime idcs) (hj : IsPolyTime idx) (hc : IsPolyTime c) :
    IsPolyTime (fun x => basisVec (idcs x) (idx x) (c x)) :=
  isPolyTime_comp (β := (List ℕ × ℕ) × ℚ) (isPolyTime_pair (isPolyTime_pair hi hj) hc)
    isPolyTime_basisVec

private lemma isPolyTime_twoPointVec :
    IsPolyTime (fun p : (List ℕ × (ℕ × ℕ)) × (ℚ × ℚ) =>
      twoPointVec p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  have hQ := pt_fst (isPolyTime_id (α := ((List ℕ × (ℕ × ℕ)) × (ℚ × ℚ)) × ℕ))
  have hEq1 := pt_eqNat isPolyTime_snd (pt_fst (pt_snd (pt_fst hQ)))
  have hEq2 := pt_eqNat isPolyTime_snd (pt_snd (pt_snd (pt_fst hQ)))
  have hg : IsPolyTime (fun q : ((List ℕ × (ℕ × ℕ)) × (ℚ × ℚ)) × ℕ =>
      if decide (q.2 = q.1.1.2.1) then (if decide (q.2 = q.1.1.2.2) then (0 : ℚ) else q.1.2.1)
      else (if decide (q.2 = q.1.1.2.2) then q.1.2.2 else (0 : ℚ))) :=
    isPolyTime_ite hEq1
      (isPolyTime_ite hEq2 (isPolyTime_const (0 : ℚ)) (pt_fst (pt_snd hQ)))
      (isPolyTime_ite hEq2 (pt_snd (pt_snd hQ)) (isPolyTime_const (0 : ℚ)))
  exact isPolyTime_mapCtx (pt_fst (pt_fst (isPolyTime_id (α := (List ℕ × (ℕ × ℕ)) × (ℚ × ℚ))))) hg

private lemma pt_twoPointVec {α : Type} [BitstringEncoding α]
    {idcs : α → List ℕ} {i1 i2 : α → ℕ} {c1 c2 : α → ℚ}
    (hi : IsPolyTime idcs) (h1 : IsPolyTime i1) (h2 : IsPolyTime i2)
    (hc1 : IsPolyTime c1) (hc2 : IsPolyTime c2) :
    IsPolyTime (fun x => twoPointVec (idcs x) (i1 x) (i2 x) (c1 x) (c2 x)) :=
  isPolyTime_comp (β := (List ℕ × (ℕ × ℕ)) × (ℚ × ℚ))
    (isPolyTime_pair (isPolyTime_pair hi (isPolyTime_pair h1 h2)) (isPolyTime_pair hc1 hc2))
    isPolyTime_twoPointVec

private lemma isPolyTime_basisNM :
    IsPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℚ) =>
      basisNM p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  let Dom := (List ℕ × List ℕ) × ((ℕ × ℕ) × ℚ)
  have hR : IsPolyTime (fun r : (Dom × ℕ) × ℕ => r) := isPolyTime_id
  have hEq1 := pt_eqNat (pt_snd (pt_fst hR)) (pt_fst (pt_fst (pt_snd (pt_fst (pt_fst hR)))))
  have hEq2 := pt_eqNat (pt_snd hR) (pt_snd (pt_fst (pt_snd (pt_fst (pt_fst hR)))))
  have hStep : IsPolyTime (fun r : (Dom × ℕ) × ℕ =>
      if decide (r.1.2 = r.1.1.2.1.1) && decide (r.2 = r.1.1.2.1.2) then r.1.1.2.2 else (0 : ℚ)) :=
    isPolyTime_ite (pt_and hEq1 hEq2) (pt_snd (pt_snd (pt_fst (pt_fst hR)))) (isPolyTime_const (0 : ℚ))
  have hMid : IsPolyTime (fun q : Dom × ℕ =>
      q.1.1.2.map fun t' =>
        if decide (q.2 = q.1.2.1.1) && decide (t' = q.1.2.1.2) then q.1.2.2 else (0 : ℚ)) :=
    isPolyTime_mapCtx (pt_snd (pt_fst (isPolyTime_fst (α := Dom) (β := ℕ)))) hStep
  exact isPolyTime_flatMapCtx (pt_fst (pt_fst (isPolyTime_id (α := Dom)))) hMid

private lemma pt_basisNM {α : Type} [BitstringEncoding α]
    {idcsN idcsM : α → List ℕ} {θ t : α → ℕ} {c : α → ℚ}
    (hN : IsPolyTime idcsN) (hM : IsPolyTime idcsM)
    (hθ : IsPolyTime θ) (ht : IsPolyTime t) (hc : IsPolyTime c) :
    IsPolyTime (fun x => basisNM (idcsN x) (idcsM x) (θ x) (t x) (c x)) :=
  isPolyTime_comp (β := (List ℕ × List ℕ) × ((ℕ × ℕ) × ℚ))
    (isPolyTime_pair (isPolyTime_pair hN hM) (isPolyTime_pair (isPolyTime_pair hθ ht) hc))
    isPolyTime_basisNM

private lemma isPolyTime_atkUtil :
    IsPolyTime (fun p : (Inp × ℕ) × ℕ => atkUtil p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hP : IsPolyTime (fun p : (Inp × ℕ) × ℕ => p) := isPolyTime_id
  have hG := pt_fst (pt_fst (pt_fst hP))
  have hX := pt_snd (pt_fst (pt_fst hP))
  have hTh := pt_snd (pt_fst hP)
  have hT := pt_snd hP
  have hC := pt_getD (0 : ℚ) hX hT
  have hPayRow := pt_snd (pt_getD ((0 : ℚ), ([] : List PayoffPair)) (pt_snd (pt_snd hG)) hTh)
  have hPair := pt_getD ((0 : ℚ), (0 : ℚ)) hPayRow hT
  exact pt_addRat
    (pt_mulRat (pt_subRat (isPolyTime_const (1 : ℚ)) hC) (pt_fst hPair))
    (pt_mulRat hC (pt_snd hPair))

private lemma pt_atkUtil {α : Type} [BitstringEncoding α]
    {inp : α → Inp} {θ t : α → ℕ}
    (hi : IsPolyTime inp) (hθ : IsPolyTime θ) (ht : IsPolyTime t) :
    IsPolyTime (fun x => atkUtil (inp x).1 (inp x).2 (θ x) (t x)) :=
  isPolyTime_comp (β := (Inp × ℕ) × ℕ) (isPolyTime_pair (isPolyTime_pair hi hθ) ht) isPolyTime_atkUtil

private lemma foldl_bestTarget_mem (f : ℕ → ℚ) (xs : List ℕ) (init : ℕ) :
    let res := xs.foldl (fun best t => if decide (f t ≤ f best) then best else t) init
    res = init ∨ res ∈ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases ih (if decide (f a ≤ f init) then init else a) with h | h
    · rw [h]; by_cases hc : f a ≤ f init <;> simp [hc]
    · exact Or.inr (List.mem_cons_of_mem a h)

private lemma isPolyTime_bestTarget :
    IsPolyTime (fun p : Inp × ℕ => bestTarget p.1.1 p.1.2 p.2) := by
  have hQ : IsPolyTime (fun q : ((Inp × ℕ) × ℕ) × ℕ => q) := isPolyTime_id
  have hCtx := pt_fst (pt_fst hQ)
  have hBest := pt_snd (pt_fst hQ)
  have hT := pt_snd hQ
  have hUt := pt_atkUtil (pt_fst hCtx) (pt_snd hCtx) hT
  have hUb := pt_atkUtil (pt_fst hCtx) (pt_snd hCtx) hBest
  have hStep : IsPolyTime (fun q : ((Inp × ℕ) × ℕ) × ℕ =>
      if decide (atkUtil q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 ≤
        atkUtil q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2) then q.1.2 else q.2) :=
    isPolyTime_ite (pt_leRat hUt hUb) hBest hT
  have hFold : IsPolyTime (fun r : (Inp × ℕ) × List ℕ =>
      r.2.foldl (fun best t =>
        if decide (atkUtil r.1.1.1 r.1.1.2 r.1.2 t ≤ atkUtil r.1.1.1 r.1.1.2 r.1.2 best)
        then best else t) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (0 : ℕ)) hStep Polynomial.X ?_
    intro ctx done rem
    let N := (bitEncode (ctx, done ++ rem)).length
    have hmem := foldl_bestTarget_mem (atkUtil ctx.1.1 ctx.1.2 ctx.2) done 0
    simp only [Polynomial.eval_X]
    rcases hmem with h0 | hm
    · rw [h0]; change (Computability.encodeNat 0).length ≤ N; simp [Computability.encodeNat, Computability.encodeNum]
    · have h1 : (bitEncode (done.foldl (fun best t =>
          if decide (atkUtil ctx.1.1 ctx.1.2 ctx.2 t ≤ atkUtil ctx.1.1 ctx.1.2 ctx.2 best)
          then best else t) 0)).length ≤ (bitEncode (done ++ rem)).length :=
        elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hm)
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
  have hPrep : IsPolyTime (fun p : Inp × ℕ => (p, List.range p.1.1.2.1.length)) :=
    isPolyTime_pair isPolyTime_id
      (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsM)
  exact isPolyTime_comp hPrep hFold

private lemma pt_bestTarget {α : Type} [BitstringEncoding α]
    {inp : α → Inp} {θ : α → ℕ} (hi : IsPolyTime inp) (hθ : IsPolyTime θ) :
    IsPolyTime (fun x => bestTarget (inp x).1 (inp x).2 (θ x)) :=
  isPolyTime_comp (β := Inp × ℕ) (isPolyTime_pair hi hθ) isPolyTime_bestTarget

private lemma pt_isMarked {α : Type} [BitstringEncoding α]
    {inp : α → Inp} {θ t : α → ℕ}
    (hi : IsPolyTime inp) (hθ : IsPolyTime θ) (ht : IsPolyTime t) :
    IsPolyTime (fun x => isMarked (inp x).1 (inp x).2 (etaDef (inp x).1) (θ x) (t x)) := by
  have hJ := pt_bestTarget hi hθ
  have hEta := isPolyTime_comp (β := GameInput) (pt_fst hi) isPolyTime_etaDef
  exact pt_leRat (pt_atkUtil hi hθ hJ) (pt_addRat (pt_atkUtil hi hθ ht) hEta)

private lemma isPolyTime_cRows :
    IsPolyTime (fun p : Inp =>
      let m := p.1.2.1.length
      let idcsM := List.range m
      let idcsN := List.range p.1.2.2.length
      let zeroNM := idcsN.flatMap fun _ => idcsM.map fun _ => (0 : ℚ)
      idcsM.flatMap fun t =>
        let xt := p.2[t]?.getD 0
        [mkRow (basisVec idcsM t (-1)) zeroNM 0 0,
         mkRow (basisVec idcsM t 1) zeroNM 0 1] ++
        (if decide (xt = 0) then [mkRow (basisVec idcsM t 1) zeroNM 0 0] else []) ++
        (if decide (xt = 1) then [mkRow (basisVec idcsM t (-1)) zeroNM 0 (-1)] else [])) := by
  have hInp : IsPolyTime (fun q : Inp × ℕ => q.1) := isPolyTime_fst
  have hT : IsPolyTime (fun q : Inp × ℕ => q.2) := isPolyTime_snd
  have hIdcsM := isPolyTime_comp (β := Inp) hInp isPolyTime_idcsM
  have hZNM := isPolyTime_comp (β := Inp) hInp isPolyTime_zeroNM
  have hXt := pt_getD (0 : ℚ) (pt_snd hInp) hT
  have hR1 := pt_mkRow (pt_basisVec hIdcsM hT (isPolyTime_const (-1 : ℚ))) hZNM (isPolyTime_const 0) (isPolyTime_const 0)
  have hR2 := pt_mkRow (pt_basisVec hIdcsM hT (isPolyTime_const 1)) hZNM (isPolyTime_const 0) (isPolyTime_const 1)
  have hR3 := pt_mkRow (pt_basisVec hIdcsM hT (isPolyTime_const 1)) hZNM (isPolyTime_const 0) (isPolyTime_const 0)
  have hR4 := pt_mkRow (pt_basisVec hIdcsM hT (isPolyTime_const (-1 : ℚ))) hZNM (isPolyTime_const 0) (isPolyTime_const (-1 : ℚ))
  have hBase := pt_append (pt_singleton hR1) (pt_singleton hR2)
  have hPin0 := isPolyTime_ite (pt_eqRat hXt (isPolyTime_const 0)) (pt_singleton hR3) (isPolyTime_const ([] : List Row))
  have hPin1 := isPolyTime_ite (pt_eqRat hXt (isPolyTime_const 1)) (pt_singleton hR4) (isPolyTime_const ([] : List Row))
  exact isPolyTime_flatMapCtx isPolyTime_idcsM (pt_append (pt_append hBase hPin0) hPin1)

private lemma isPolyTime_sumRows :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroNM := idcsN.flatMap fun _ => idcsM.map fun _ => (0 : ℚ)
      [mkRow (idcsM.map fun _ => (1 : ℚ)) zeroNM 0 (p.1.1 : ℚ),
       mkRow (idcsM.map fun _ => (-1 : ℚ)) zeroNM 0 (-((p.1.1 : ℚ)))]) := by
  have hOneM : IsPolyTime (fun p : Inp => (List.range p.1.2.1.length).map fun _ => (1 : ℚ)) :=
    isPolyTime_mapCtx isPolyTime_idcsM (isPolyTime_const (1 : ℚ))
  have hNegM : IsPolyTime (fun p : Inp => (List.range p.1.2.1.length).map fun _ => (-1 : ℚ)) :=
    isPolyTime_mapCtx isPolyTime_idcsM (isPolyTime_const (-1 : ℚ))
  have hBudget : IsPolyTime (fun p : Inp => (p.1.1 : ℚ)) :=
    isPolyTime_comp (β := ℕ) (pt_fst (isPolyTime_fst (α := GameInput) (β := List ℚ))) isPolyTime_natToRat
  have hR1 := pt_mkRow hOneM isPolyTime_zeroNM (isPolyTime_const 0) hBudget
  have hR2 := pt_mkRow hNegM isPolyTime_zeroNM (isPolyTime_const 0) (pt_negRat hBudget)
  exact pt_append (pt_singleton hR1) (pt_singleton hR2)

private lemma isPolyTime_lamRows :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroM := idcsM.map fun _ => (0 : ℚ)
      let zeroNM := idcsN.flatMap fun _ => idcsM.map fun _ => (0 : ℚ)
      [mkRow zeroM zeroNM (-1) 0]) :=
  pt_singleton (pt_mkRow isPolyTime_zeroM isPolyTime_zeroNM (isPolyTime_const (-1 : ℚ)) (isPolyTime_const 0))

private lemma isPolyTime_sBounds :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroM := idcsM.map fun _ => (0 : ℚ)
      idcsN.flatMap fun θ =>
        idcsM.flatMap fun t =>
          [mkRow zeroM (basisNM idcsN idcsM θ t (-1)) 0 0] ++
          (if !(isMarked p.1 p.2 (etaDef p.1) θ t) then [mkRow zeroM (basisNM idcsN idcsM θ t 1) 0 0] else [])) := by
  have hQ : IsPolyTime (fun q : (Inp × ℕ) × ℕ => q) := isPolyTime_id
  have hInp := pt_fst (pt_fst hQ)
  have hTh := pt_snd (pt_fst hQ)
  have hT := pt_snd hQ
  have hIdcsM := isPolyTime_comp (β := Inp) hInp isPolyTime_idcsM
  have hIdcsN := isPolyTime_comp (β := Inp) hInp isPolyTime_idcsN
  have hZM := isPolyTime_comp (β := Inp) hInp isPolyTime_zeroM
  have hR1 := pt_mkRow hZM (pt_basisNM hIdcsN hIdcsM hTh hT (isPolyTime_const (-1 : ℚ)))
    (isPolyTime_const 0) (isPolyTime_const 0)
  have hR2 := pt_mkRow hZM (pt_basisNM hIdcsN hIdcsM hTh hT (isPolyTime_const 1))
    (isPolyTime_const 0) (isPolyTime_const 0)
  have hPin := isPolyTime_ite (pt_not (pt_isMarked hInp hTh hT)) (pt_singleton hR2) (isPolyTime_const ([] : List Row))
  have hStep := pt_append (pt_singleton hR1) hPin
  have hMid := isPolyTime_flatMapCtx
    (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsM) hStep
  exact isPolyTime_flatMapCtx isPolyTime_idcsN hMid

private lemma isPolyTime_sSum :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroM := idcsM.map fun _ => (0 : ℚ)
      idcsN.flatMap fun θ =>
        let posS := idcsN.flatMap fun θ' => idcsM.map fun _ => if decide (θ' = θ) then (1 : ℚ) else 0
        let negS := idcsN.flatMap fun θ' => idcsM.map fun _ => if decide (θ' = θ) then (-1 : ℚ) else 0
        [mkRow zeroM posS 0 1, mkRow zeroM negS 0 (-1)]) := by
  have hVec (c : ℚ) : IsPolyTime (fun q : Inp × ℕ =>
      (List.range q.1.1.2.2.length).flatMap fun θ' =>
        (List.range q.1.1.2.1.length).map fun _ => if decide (θ' = q.2) then c else (0 : ℚ)) := by
    have hW : IsPolyTime (fun w : ((Inp × ℕ) × ℕ) × ℕ => w) := isPolyTime_id
    have hEq := pt_eqNat (pt_snd (pt_fst hW)) (pt_snd (pt_fst (pt_fst hW)))
    have hStep := isPolyTime_ite hEq (isPolyTime_const c) (isPolyTime_const (0 : ℚ))
    have hMid := isPolyTime_mapCtx
      (isPolyTime_comp (β := Inp) (pt_fst (pt_fst (isPolyTime_id (α := (Inp × ℕ) × ℕ)))) isPolyTime_idcsM)
      hStep
    exact isPolyTime_flatMapCtx
      (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsN) hMid
  have hZM := isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_zeroM
  have hR1 := pt_mkRow hZM (hVec 1) (isPolyTime_const 0) (isPolyTime_const 1)
  have hR2 := pt_mkRow hZM (hVec (-1)) (isPolyTime_const 0) (isPolyTime_const (-1 : ℚ))
  exact isPolyTime_flatMapCtx isPolyTime_idcsN (pt_append (pt_singleton hR1) (pt_singleton hR2))

private lemma isPolyTime_costRows :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroNM := idcsN.flatMap fun _ => idcsM.map fun _ => (0 : ℚ)
      idcsN.flatMap fun θ =>
        let j := bestTarget p.1 p.2 θ
        let payRow := (p.1.2.2[θ]?.getD ((0 : ℚ), [])).2
        let pj := payRow[j]?.getD ((0 : ℚ), (0 : ℚ))
        let refRows := idcsM.map fun s =>
          let ps := payRow[s]?.getD ((0 : ℚ), (0 : ℚ))
          mkRow (twoPointVec idcsM s j (ps.2 - ps.1) (-(pj.2 - pj.1))) zeroNM 0 (pj.1 - ps.1)
        let markRows := idcsM.flatMap fun t =>
          if isMarked p.1 p.2 (etaDef p.1) θ t then
            let pt := payRow[t]?.getD ((0 : ℚ), (0 : ℚ))
            [mkRow (twoPointVec idcsM j t (pj.2 - pj.1) (-(pt.2 - pt.1))) zeroNM 0 (pt.1 - pj.1)]
          else []
        refRows ++ markRows) := by
  have hQ : IsPolyTime (fun q : (Inp × ℕ) × ℕ => q) := isPolyTime_id
  have hInp := pt_fst (pt_fst hQ)
  have hTh := pt_snd (pt_fst hQ)
  have hS := pt_snd hQ
  have hIdcsM := isPolyTime_comp (β := Inp) hInp isPolyTime_idcsM
  have hZNM := isPolyTime_comp (β := Inp) hInp isPolyTime_zeroNM
  have hJ := pt_bestTarget hInp hTh
  have hPayRow := pt_snd (pt_getD ((0 : ℚ), ([] : List PayoffPair)) (pt_snd (pt_snd (pt_fst hInp))) hTh)
  have hPj := pt_getD ((0 : ℚ), (0 : ℚ)) hPayRow hJ
  have hPs := pt_getD ((0 : ℚ), (0 : ℚ)) hPayRow hS
  have hRefStep := pt_mkRow
    (pt_twoPointVec hIdcsM hS hJ (pt_subRat (pt_snd hPs) (pt_fst hPs))
      (pt_negRat (pt_subRat (pt_snd hPj) (pt_fst hPj))))
    hZNM (isPolyTime_const 0) (pt_subRat (pt_fst hPj) (pt_fst hPs))
  have hRefRows := isPolyTime_mapCtx
    (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsM) hRefStep
  have hMarkSingle := pt_mkRow
    (pt_twoPointVec hIdcsM hJ hS (pt_subRat (pt_snd hPj) (pt_fst hPj))
      (pt_negRat (pt_subRat (pt_snd hPs) (pt_fst hPs))))
    hZNM (isPolyTime_const 0) (pt_subRat (pt_fst hPs) (pt_fst hPj))
  have hMarkBranch := isPolyTime_ite (pt_isMarked hInp hTh hS)
    (pt_singleton hMarkSingle) (isPolyTime_const ([] : List Row))
  have hMarkRows := isPolyTime_flatMapCtx
    (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsM) hMarkBranch
  exact isPolyTime_flatMapCtx isPolyTime_idcsN (pt_append hRefRows hMarkRows)

private lemma isPolyTime_pressRows :
    IsPolyTime (fun p : Inp =>
      let idcsM := List.range p.1.2.1.length
      let idcsN := List.range p.1.2.2.length
      let zeroM := idcsM.map fun _ => (0 : ℚ)
      idcsM.flatMap fun t =>
        let xt := p.2[t]?.getD 0
        let pt := p.1.2.1[t]?.getD ((0 : ℚ), (0 : ℚ))
        let dt := pt.2 - pt.1
        let pPos := idcsN.flatMap fun θ =>
          let pr := (p.1.2.2[θ]?.getD ((0 : ℚ), [])).1
          idcsM.map fun j => if decide (j = t) then pr * dt else 0
        let pNeg := idcsN.flatMap fun θ =>
          let pr := (p.1.2.2[θ]?.getD ((0 : ℚ), [])).1
          idcsM.map fun j => if decide (j = t) then -(pr * dt) else 0
        (if !(decide (xt = 1)) then [mkRow zeroM pPos (-1) 0] else []) ++
        (if !(decide (xt = 0)) then [mkRow zeroM pNeg 1 0] else [])) := by
  have hPVec (neg : Bool) : IsPolyTime (fun q : Inp × ℕ =>
      let pt := q.1.1.2.1[q.2]?.getD ((0 : ℚ), (0 : ℚ))
      let dt := pt.2 - pt.1
      (List.range q.1.1.2.2.length).flatMap fun θ =>
        let pr := (q.1.1.2.2[θ]?.getD ((0 : ℚ), [])).1
        (List.range q.1.1.2.1.length).map fun j =>
          if decide (j = q.2) then (if neg then -(pr * dt) else pr * dt) else 0) := by
    have hW : IsPolyTime (fun w : ((Inp × ℕ) × ℕ) × ℕ => w) := isPolyTime_id
    have hInp := pt_fst (pt_fst (pt_fst hW))
    have hT := pt_snd (pt_fst (pt_fst hW))
    have hTh := pt_snd (pt_fst hW)
    have hJ := pt_snd hW
    have hPt := pt_getD ((0 : ℚ), (0 : ℚ)) (pt_fst (pt_snd (pt_fst hInp))) hT
    have hDt := pt_subRat (pt_snd hPt) (pt_fst hPt)
    have hPr := pt_fst (pt_getD ((0 : ℚ), ([] : List PayoffPair)) (pt_snd (pt_snd (pt_fst hInp))) hTh)
    have hProd := pt_mulRat hPr hDt
    have hVal : IsPolyTime (fun w : ((Inp × ℕ) × ℕ) × ℕ =>
        let pt := w.1.1.1.1.2.1[w.1.1.2]?.getD ((0 : ℚ), (0 : ℚ))
        let pr := (w.1.1.1.1.2.2[w.1.2]?.getD ((0 : ℚ), [])).1
        if neg then -(pr * (pt.2 - pt.1)) else pr * (pt.2 - pt.1)) := by
      cases neg
      · simpa using hProd
      · simpa using pt_negRat hProd
    have hStep := isPolyTime_ite (pt_eqNat hJ hT) hVal (isPolyTime_const (0 : ℚ))
    have hMid := isPolyTime_mapCtx
      (isPolyTime_comp (β := Inp) (pt_fst (pt_fst (isPolyTime_id (α := (Inp × ℕ) × ℕ)))) isPolyTime_idcsM)
      hStep
    exact isPolyTime_flatMapCtx
      (isPolyTime_comp (β := Inp) (isPolyTime_fst (α := Inp) (β := ℕ)) isPolyTime_idcsN) hMid
  have hQ : IsPolyTime (fun q : Inp × ℕ => q) := isPolyTime_id
  have hInp := pt_fst hQ
  have hT := pt_snd hQ
  have hZM := isPolyTime_comp (β := Inp) hInp isPolyTime_zeroM
  have hXt := pt_getD (0 : ℚ) (pt_snd hInp) hT
  have hPosVec : IsPolyTime (fun q : Inp × ℕ =>
      let pt := q.1.1.2.1[q.2]?.getD ((0 : ℚ), (0 : ℚ))
      let dt := pt.2 - pt.1
      (List.range q.1.1.2.2.length).flatMap fun θ =>
        let pr := (q.1.1.2.2[θ]?.getD ((0 : ℚ), [])).1
        (List.range q.1.1.2.1.length).map fun j => if decide (j = q.2) then pr * dt else 0) := by
    simpa using hPVec false
  have hNegVec : IsPolyTime (fun q : Inp × ℕ =>
      let pt := q.1.1.2.1[q.2]?.getD ((0 : ℚ), (0 : ℚ))
      let dt := pt.2 - pt.1
      (List.range q.1.1.2.2.length).flatMap fun θ =>
        let pr := (q.1.1.2.2[θ]?.getD ((0 : ℚ), [])).1
        (List.range q.1.1.2.1.length).map fun j => if decide (j = q.2) then -(pr * dt) else 0) := by
    simpa using hPVec true
  have hR1 := pt_mkRow hZM hPosVec (isPolyTime_const (-1 : ℚ)) (isPolyTime_const 0)
  have hR2 := pt_mkRow hZM hNegVec (isPolyTime_const 1) (isPolyTime_const 0)
  have hB1 := isPolyTime_ite (pt_not (pt_eqRat hXt (isPolyTime_const 1)))
    (pt_singleton hR1) (isPolyTime_const ([] : List Row))
  have hB2 := isPolyTime_ite (pt_not (pt_eqRat hXt (isPolyTime_const 0)))
    (pt_singleton hR2) (isPolyTime_const ([] : List Row))
  exact isPolyTime_flatMapCtx isPolyTime_idcsM (pt_append hB1 hB2)

theorem isPolyTime_patLPDef : IsPolyTime patLPDef := by
  have hDim : IsPolyTime (fun p : Inp => p.1.2.1.length + p.1.2.2.length * p.1.2.1.length + 1) :=
    pt_addNat (pt_addNat isPolyTime_lenM (pt_mulNat isPolyTime_lenN isPolyTime_lenM)) (isPolyTime_const 1)
  have hCons : IsPolyTime (fun p : Inp => (patLPDef p).2) :=
    pt_append (pt_append (pt_append (pt_append (pt_append (pt_append
      isPolyTime_cRows isPolyTime_sumRows) isPolyTime_lamRows) isPolyTime_sBounds)
      isPolyTime_sSum) isPolyTime_costRows) isPolyTime_pressRows
  exact isPolyTime_pair hDim hCons

end KintaliPolyTime

theorem OMA.patternRecovery : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3.H2 :=
  ⟨KintaliPatternDefs.etaDef, KintaliPatternDefs.patLPDef, KintaliPatternDefs.decodeDef,
    KintaliPolyTime.isPolyTime_etaDef, KintaliPolyTime.isPolyTime_patLPDef,
    KintaliPolyTime.isPolyTime_decodeDef, KintaliCramer.h2_correct⟩
