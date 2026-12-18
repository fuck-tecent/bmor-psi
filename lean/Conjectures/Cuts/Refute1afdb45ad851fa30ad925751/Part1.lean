import Mathlib
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Defs

namespace PCP4Refute.Part1

open Turing StateTransition

/-! ## Section 1A: Universal `Partrec` function to finite-state binary TM0 -/

/-- Universal unary `Partrec` function whose halting set is undecidable. -/
def univFn (n : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0

theorem univFn_partrec : Partrec univFn :=
  Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)

theorem univFn_undec : ¬ ComputablePred (fun n : ℕ => (univFn n).Dom) := by
  classical
  intro h
  rcases h with ⟨_, hf⟩
  have hcode : ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) := by
    refine ⟨inferInstance, (hf.comp Computable.encode).of_eq fun c => ?_⟩
    simp [univFn]
  exact ComputablePred.halting_problem 0 hcode

/-- Fixed `ToPartrec.Code` evaluating `univFn`. -/
noncomputable def univCode : Turing.ToPartrec.Code :=
  (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 univFn_partrec)).choose

theorem univCode_eval (n : ℕ) :
    univCode.eval [n] = pure <$> univFn n := by
  have h := (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 univFn_partrec)).choose_spec
  exact h ⟨[n], rfl⟩

/-- `Fintype` instance for the four stacks `PartrecToTM2.K'`. -/
def kEquivFin4 : PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | ⟨0, _⟩ => .main
    | ⟨1, _⟩ => .rev
    | ⟨2, _⟩ => .aux
    | ⟨3, _⟩ => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Binary digits of `n` (LSB first, no trailing zeros; `0 ↦ []`). -/
def natBits : ℕ → List Bool :=
  Nat.strongRec fun n ih =>
    if h : n = 0 then []
    else (decide (n % 2 = 1)) :: ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega))

theorem natBits_zero : natBits 0 = [] := by
  unfold natBits
  rw [Nat.strongRec]
  simp

theorem natBits_pos {n : ℕ} (hn : n ≠ 0) :
    natBits n = decide (n % 2 = 1) :: natBits (n / 2) := by
  conv_lhs => unfold natBits; rw [Nat.strongRec]
  simp [hn, natBits]

theorem natBits_primrec : Primrec natBits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ l =>
    if l.length = 0 then some []
    else some (decide (l.length % 2 = 1) :: l.getD (l.length / 2) [])
  have hlen : Primrec (fun p : Unit × List (List Bool) => p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hg : Primrec₂ g := by
    refine Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
      (Primrec.const (some [])) ?_
    refine Primrec.option_some.comp ?_
    refine Primrec.list_cons.comp ?_ ?_
    · refine (Primrec.ite (Primrec.eq.comp
        (Primrec.nat_mod.comp hlen (Primrec.const 2))
        (Primrec.const 1)) (Primrec.const true) (Primrec.const false)).of_eq fun p => ?_
      by_cases hm : p.2.length % 2 = 1 <;> simp [hm]
    · exact (Primrec.list_getD ([] : List Bool)).comp Primrec.snd
        (Primrec.nat_div.comp hlen (Primrec.const 2))
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) n => natBits n) hg (fun _ n => by
    simp only [g, List.length_map, List.length_range]
    by_cases hn : n = 0
    · simp [hn, natBits_zero]
    · simp only [hn, ite_false, Option.some.injEq]
      rw [natBits_pos hn]
      congr 1
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      simp)
  exact hrec.comp (Primrec.const ()) Primrec.id

theorem trPosNum_eq_natBits (p : PosNum) :
    PartrecToTM2.trPosNum p =
      (natBits (p : ℕ)).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  induction p with
  | one =>
    change [PartrecToTM2.Γ'.bit1] = (natBits 1).map _
    rw [natBits_pos (by omega)]
    simp [natBits_zero]
  | bit0 p ih =>
    have hp : (p : ℕ) ≠ 0 := by
      have := PosNum.cast_pos (α := ℕ) p
      omega
    have hval : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
      simp [PosNum.cast_bit0, two_mul]
    rw [PartrecToTM2.trPosNum, hval, natBits_pos (by omega)]
    have hmod : (2 * (p : ℕ)) % 2 = 0 := by omega
    have hdiv : (2 * (p : ℕ)) / 2 = (p : ℕ) := by omega
    simp [hmod, hdiv, ih]
  | bit1 p ih =>
    have hval : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
      simp [PosNum.cast_bit1, two_mul]
    rw [PartrecToTM2.trPosNum, hval, natBits_pos (by omega)]
    have hmod : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
    simp [hmod, hdiv, ih]

theorem trNat_eq_natBits (n : ℕ) :
    PartrecToTM2.trNat n =
      (natBits n).map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
  unfold PartrecToTM2.trNat
  cases hn : (n : Num) with
  | zero =>
    have h0 : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst h0
    simp [PartrecToTM2.trNum, natBits_zero]
  | pos p =>
    have hp : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    rw [hp]
    exact trPosNum_eq_natBits p

/-- Step function for a finite-state binary `TM0` given its transition table. -/
def finTM0StepAux {N : ℕ} (trans : Fin N → Bool → Option (Fin N × TM0.Stmt Bool))
    (cfg : Fin N × Tape Bool) : Option (Fin N × Tape Bool) :=
  match trans cfg.1 cfg.2.head with
  | none => none
  | some (q', TM0.Stmt.move d) => some (q', cfg.2.move d)
  | some (q', TM0.Stmt.write b) => some (q', cfg.2.write b)

/-- Bundled finite-state binary Post-Turing machine with undecidable halting problem on
    a primitive-recursive family of initial tapes. -/
structure FinBinaryTM0 where
  numStates : ℕ
  hPos : 0 < numStates
  initState : Fin numStates
  trans : Fin numStates → Bool → Option (Fin numStates × TM0.Stmt Bool)
  initTape : ℕ → List Bool
  hInitPrim : Primrec initTape
  hHaltsIff : ∀ n,
    (eval (finTM0StepAux trans) (initState, Tape.mk₁ (initTape n))).Dom ↔ (univFn n).Dom

/-- Step function for a `FinBinaryTM0`. -/
abbrev finTM0Step (M : FinBinaryTM0) := finTM0StepAux M.trans

/-- Build a fixed finite-state binary `TM0` simulating `univCode` using Mathlib's
    `PartrecToTM2 -> TM2to1 -> TM1to1 -> TM1to0` pipeline. -/
theorem exists_finBinaryTM0 : Nonempty FinBinaryTM0 := by
  classical
  let _ : Fintype PartrecToTM2.K' := Fintype.ofEquiv (Fin 4) kEquivFin4.symm
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal univCode PartrecToTM2.Cont'.halt⟩
  let Γ2 : PartrecToTM2.K' → Type := fun _ => PartrecToTM2.Γ'
  let M2 : PartrecToTM2.Λ' → TM2.Stmt Γ2 PartrecToTM2.Λ' (Option PartrecToTM2.Γ') :=
    PartrecToTM2.tr
  have hSupp2 : TM2.Supports M2 (PartrecToTM2.codeSupp univCode PartrecToTM2.Cont'.halt) :=
    PartrecToTM2.tr_supports univCode PartrecToTM2.Cont'.halt
  -- TM2 -> TM1 over Γ1 = TM2to1.Γ' K' Γ2
  let M1 := TM2to1.tr M2
  have hSupp1 : TM1.Supports M1 (TM2to1.trSupp M2 (PartrecToTM2.codeSupp univCode PartrecToTM2.Cont'.halt)) :=
    TM2to1.tr_supports M2 hSupp2
  -- TM1(Γ1) -> TM1(Bool)
  let Γ1 := TM2to1.Γ' PartrecToTM2.K' Γ2
  have _ : Finite Γ1 := by
    dsimp only [Γ1, TM2to1.Γ', Γ2]
    infer_instance
  obtain ⟨m, enc, dec, enc0, encdec⟩ := TM1to1.exists_enc_dec (Γ := Γ1)
  let M1b := TM1to1.tr enc dec M1
  have hSupp1b : TM1.Supports M1b
      (TM1to1.trSupp M1 (TM2to1.trSupp M2 (PartrecToTM2.codeSupp univCode PartrecToTM2.Cont'.halt))) :=
    TM1to1.tr_supports enc dec M1 hSupp1
  -- TM1(Bool) -> TM0(Bool)
  let M0 := TM1to0.tr M1b
  let S0 := TM1to0.trStmts M1b
      (TM1to1.trSupp M1 (TM2to1.trSupp M2 (PartrecToTM2.codeSupp univCode PartrecToTM2.Cont'.halt)))
  have hSupp0 : TM0.Supports M0 (S0 : Set (TM1to0.Λ' M1b)) :=
    TM1to0.tr_supports M1b hSupp1b
  -- Restrict M0 to its finite support S0 ≃ Fin S0.card
  let e : S0 ≃ Fin S0.card := Fintype.equivFinOfCardEq (Fintype.card_coe S0)
  have hCardPos : 0 < S0.card := Finset.card_pos.2 ⟨default, hSupp0.1⟩
  let q0 : Fin S0.card := e ⟨default, hSupp0.1⟩
  let transFin : Fin S0.card → Bool → Option (Fin S0.card × TM0.Stmt Bool) := fun i b =>
    match h : M0 (e.symm i).1 b with
    | none => none
    | some (q', s) => some (e ⟨q', hSupp0.2 h (e.symm i).2⟩, s)
  -- Explicit primitive-recursive initial tape formula
  let symHead : Γ1 := (true, Function.update (fun _ => none) PartrecToTM2.K'.main (some PartrecToTM2.Γ'.cons))
  let symBit0 : Γ1 := (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some PartrecToTM2.Γ'.bit0))
  let symBit1 : Γ1 := (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some PartrecToTM2.Γ'.bit1))
  let wHead : List Bool := (enc symHead).toList
  let wBit0 : List Bool := (enc symBit0).toList
  let wBit1 : List Bool := (enc symBit1).toList
  let initTape : ℕ → List Bool := fun n =>
    wHead ++ ((natBits n).reverse.flatMap fun b => if b then wBit1 else wBit0)
  have hInitPrim : Primrec initTape := by
    refine Primrec.list_append.comp (Primrec.const wHead) ?_
    refine Primrec.list_flatMap (Primrec.list_reverse.comp natBits_primrec) ?_
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
      (Primrec.const wBit1) (Primrec.const wBit0)
  -- Show initTape n matches TM1to1.trTape enc0 (Tape.mk₁ (TM2to1.trInit main (trList [n])))
  have hTrInitEq : ∀ n,
      TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main (PartrecToTM2.trList [n]) =
        symHead :: (natBits n).reverse.map (fun b => if b then symBit1 else symBit0) := by
    intro n
    unfold TM2to1.trInit
    have hrev : (PartrecToTM2.trList [n]).reverse =
        PartrecToTM2.Γ'.cons ::
          (natBits n).reverse.map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
      rw [PartrecToTM2.trList, PartrecToTM2.trList, trNat_eq_natBits, List.reverse_append]
      simp [List.map_reverse]
    rw [hrev]
    change symHead ::
      List.map (fun a => ((false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a)) : Γ1))
        ((natBits n).reverse.map (fun b => if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) = _
    congr 1
    induction (natBits n).reverse with
    | nil => rfl
    | cons b bs ih => cases b <;> exact congrArg (List.cons _) ih
  have hTapeEq : ∀ n,
      TM1to1.trTape enc0 (Tape.mk₁ (TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main (PartrecToTM2.trList [n]))) =
        Tape.mk₁ (initTape n) := by
    intro n
    rw [hTrInitEq n]
    simp only [TM1to1.trTape, Tape.mk₁, Tape.mk₂, Tape.mk'_left, Tape.mk'_right₀, TM1to1.trTape']
    refine congrArg₂ Tape.mk' (by rw [ListBlank.flatMap_mk]; rfl) ?_
    rw [ListBlank.flatMap_mk]
    congr 1
    simp only [initTape, List.flatMap_cons, List.flatMap_map]
    congr 1
    congr 1
    funext b
    cases b <;> rfl
  -- Step simulation between restricted finTM0StepAux and TM0.step M0
  have hResp0 : Respects (finTM0StepAux transFin) (TM0.step M0)
      (fun a c => (⟨(e.symm a.1).1, a.2⟩ : TM0.Cfg Bool (TM1to0.Λ' M1b)) = c) := by
    refine fun_respects.2 fun ⟨i, T⟩ => ?_
    rcases h : M0 (e.symm i).1 T.head with _ | ⟨q', s⟩
    · have htr : transFin i T.head = none := by
        dsimp only [transFin]
        split
        · rfl
        · rename_i h'; rw [h] at h'; cases h'
      simp only [finTM0StepAux, htr, FRespects, TM0.step]
      rw [h]
      rfl
    · have htr : transFin i T.head = some (e ⟨q', hSupp0.2 h (e.symm i).2⟩, s) := by
        dsimp only [transFin]
        split
        · rename_i h'; rw [h] at h'; cases h'
        · rename_i q'' s' h'
          rw [h] at h'
          cases Option.some.inj h'
          rfl
      cases s with
      | move d =>
        simp only [finTM0StepAux, htr, FRespects, Equiv.symm_apply_apply]
        refine Relation.TransGen.single ?_
        simp only [TM0.step, Option.mem_def]
        rw [h]
        rfl
      | write b =>
        simp only [finTM0StepAux, htr, FRespects, Equiv.symm_apply_apply]
        refine Relation.TransGen.single ?_
        simp only [TM0.step, Option.mem_def]
        rw [h]
        rfl
  refine ⟨⟨S0.card, hCardPos, q0, transFin, initTape, hInitPrim, fun n => ?_⟩⟩
  -- Chain the `.Dom` equivalences!
  have h0 : (eval (finTM0StepAux transFin) (q0, Tape.mk₁ (initTape n))).Dom ↔
      (TM0.eval M0 (initTape n)).Dom := by
    have hdom := StateTransition.tr_eval_dom hResp0 (a₁ := (q0, Tape.mk₁ (initTape n)))
      (a₂ := TM0.init (initTape n)) (by simp [TM0.init, q0])
    simpa [TM0.eval] using hdom.symm
  have h1 : (TM0.eval M0 (initTape n)).Dom ↔ (TM1.eval M1b (initTape n)).Dom := by
    rw [TM1to0.tr_eval]
  have h2 : (TM1.eval M1b (initTape n)).Dom ↔
      (TM1.eval M1 (TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom := by
    have hinit : TM1to1.trCfg enc enc0
        (TM1.init (TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main (PartrecToTM2.trList [n])) :
          TM1.Cfg Γ1 (TM2to1.Λ' PartrecToTM2.K' Γ2 PartrecToTM2.Λ' (Option PartrecToTM2.Γ'))
            (Option PartrecToTM2.Γ')) =
        TM1.init (initTape n) := by
      simp only [TM1to1.trCfg, TM1.init]
      congr 1
      exact hTapeEq n
    have hdom := StateTransition.tr_eval_dom (TM1to1.tr_respects dec M1 encdec (enc0 := enc0)) hinit
    simpa [TM1.eval] using hdom
  have h3 : (TM1.eval M1 (TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main (PartrecToTM2.trList [n]))).Dom ↔
      (TM2.eval M2 PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom :=
    TM2to1.tr_eval_dom M2 PartrecToTM2.K'.main (PartrecToTM2.trList [n])
  have h4 : (TM2.eval M2 PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
      (univFn n).Dom := by
    have hinit2 : TM2.init (Γ := Γ2) (Λ := PartrecToTM2.Λ') (σ := Option PartrecToTM2.Γ')
        PartrecToTM2.K'.main (PartrecToTM2.trList [n]) = PartrecToTM2.init univCode [n] := by
      simp only [TM2.init, PartrecToTM2.init]
      congr 1
      funext k
      cases k <;> rfl
    simp only [TM2.eval, hinit2]
    change (eval (TM2.step M2) (PartrecToTM2.init univCode [n])).Dom ↔ (univFn n).Dom
    rw [PartrecToTM2.tr_eval univCode [n], univCode_eval n]
    simp
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

/-! ## Section 1B: Finite binary TM0 to 2-Register Bit-Machine (RBM) -/

/-- Encode a list of Booleans (LSB first) as a natural number; trailing `false`s are ignored. -/
def bitsToNatList : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToNatList l

theorem bitsToNatList_append_false (l : List Bool) :
    bitsToNatList (l ++ [false]) = bitsToNatList l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [bitsToNatList, ih]

theorem bitsToNatList_primrec : Primrec bitsToNatList := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × ℕ) =>
      (if p.1 then 1 else 0) + 2 * p.2) := by
    refine Primrec.nat_add.comp ?_
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)
  have h := Primrec.list_foldr (Primrec.id : Primrec (id : List Bool → List Bool))
    (Primrec.const 0) hstep
  refine h.of_eq fun l => ?_
  change List.foldr (fun b s => (if b = true then 1 else 0) + 2 * s) 0 l = bitsToNatList l
  induction l with
  | nil => rfl
  | cons b l ih =>
    dsimp only [List.foldr, bitsToNatList]
    rw [ih]

/-- Lift `bitsToNatList` to `ListBlank Bool`. -/
def bitsToNat : ListBlank Bool → ℕ :=
  Quotient.lift bitsToNatList fun a b hab => by
    have haux : ∀ l k, bitsToNatList (l ++ List.replicate k false) = bitsToNatList l := by
      intro l k
      induction k generalizing l with
      | zero => simp
      | succ k ih =>
        rw [List.replicate_succ', ← List.append_assoc, bitsToNatList_append_false, ih]
    rcases hab with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (haux a k).symm
    · exact haux b k

@[simp]
theorem bitsToNat_mk (l : List Bool) : bitsToNat (ListBlank.mk l) = bitsToNatList l := rfl

@[simp]
theorem bitsToNat_default : bitsToNat (default : ListBlank Bool) = 0 := rfl

@[simp]
theorem bitsToNat_cons (b : Bool) (L : ListBlank Bool) :
    bitsToNat (L.cons b) = (if b then 1 else 0) + 2 * bitsToNat L := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep L
  rfl

theorem bitsToNat_mod_two (L : ListBlank Bool) :
    (bitsToNat L % 2 == 1) = L.head := by
  obtain ⟨a, L', rfl⟩ := L.exists_cons
  simp only [ListBlank.head_cons, bitsToNat_cons]
  cases a <;> simp

theorem bitsToNat_div_two (L : ListBlank Bool) :
    bitsToNat L / 2 = bitsToNat L.tail := by
  obtain ⟨a, L', rfl⟩ := L.exists_cons
  simp only [ListBlank.tail_cons, bitsToNat_cons]
  cases a
  · simp
  · simp; omega

/-- Instruction set of a 2-Register Bit-Machine (registers `nL, nR : ℕ`). -/
inductive RBMInstr (m : ℕ) where
  | halt : RBMInstr m
  | goto : Fin m → RBMInstr m
  | doubleL : Bool → Fin m → RBMInstr m
  | swap : Fin m → RBMInstr m
  | halveR : Fin m → Fin m → RBMInstr m

/-- Single step of a 2-Register Bit-Machine. -/
def rbmStep {m : ℕ} (prog : Fin m → RBMInstr m) :
    Fin m × ℕ × ℕ → Option (Fin m × ℕ × ℕ)
  | (q, nL, nR) =>
    match prog q with
    | .halt => none
    | .goto q' => some (q', nL, nR)
    | .doubleL b q' => some (q', 2 * nL + (if b then 1 else 0), nR)
    | .swap q' => some (q', nR, nL)
    | .halveR q0 q1 => some (if nR % 2 == 1 then q1 else q0, nL, nR / 2)

/-- Iterated step of a 2-Register Bit-Machine. -/
def rbmStepN {m : ℕ} (prog : Fin m → RBMInstr m) :
    ℕ → Fin m × ℕ × ℕ → Option (Fin m × ℕ × ℕ)
  | 0, cfg => some cfg
  | k + 1, cfg => (rbmStepN prog k cfg).bind (rbmStep prog)

/-- Bundled RBM with unique halt state and primitive-recursive initial configurations. -/
structure UndecRBM where
  m : ℕ
  prog : Fin m → RBMInstr m
  qHalt : Fin m
  hqHalt : prog qHalt = .halt
  hUniqueHalt : ∀ q, prog q = .halt → q = qHalt
  qInit : ℕ → Fin m
  nRInit : ℕ → ℕ
  hqInit_ne : ∀ n, qInit n ≠ qHalt
  hqInit_prim : Primrec (fun n => (qInit n).val)
  hnRInit_prim : Primrec nRInit
  hUndec : ¬ ComputablePred (fun n : ℕ =>
    (eval (rbmStep prog) (qInit n, 0, nRInit n)).Dom)

/-- Micro-states for compiling a binary `TM0` with `N` states into an `RBM`. -/
inductive RBMState (N : ℕ) where
  | main : Fin N → Bool → RBMState N
  | moveR1 : Fin N → RBMState N
  | moveL1 : Fin N → Bool → RBMState N
  | moveL2 : Fin N → RBMState N
  | moveL3 : Fin N → Bool → RBMState N
  | haltState : RBMState N
  deriving DecidableEq

/-- Explicit bijection `RBMState N ≃ Fin (8 * N + 1)`. -/
def rbmStateEquiv (N : ℕ) : RBMState N ≃ Fin (8 * N + 1) where
  toFun
    | .main q b => ⟨2 * q.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩
    | .moveR1 q => ⟨2 * N + q.val, by omega⟩
    | .moveL1 q b => ⟨3 * N + 2 * q.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩
    | .moveL2 q => ⟨5 * N + q.val, by omega⟩
    | .moveL3 q b => ⟨6 * N + 2 * q.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩
    | .haltState => ⟨8 * N, by omega⟩
  invFun i :=
    if h1 : i.val < 2 * N then
      .main ⟨i.val / 2, by omega⟩ (decide (i.val % 2 = 1))
    else if h2 : i.val < 3 * N then
      .moveR1 ⟨i.val - 2 * N, by omega⟩
    else if h3 : i.val < 5 * N then
      .moveL1 ⟨(i.val - 3 * N) / 2, by omega⟩ (decide ((i.val - 3 * N) % 2 = 1))
    else if h4 : i.val < 6 * N then
      .moveL2 ⟨i.val - 5 * N, by omega⟩
    else if h5 : i.val < 8 * N then
      .moveL3 ⟨(i.val - 6 * N) / 2, by omega⟩ (decide ((i.val - 6 * N) % 2 = 1))
    else
      .haltState
  left_inv s := by
    cases s with
    | main q b =>
      cases b
      · have h1 : 2 * q.val + 0 < 2 * N := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp
      · have h1 : 2 * q.val + 1 < 2 * N := by omega
        simp only [↓reduceIte, h1, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp
    | moveR1 q =>
      have h1 : ¬ (2 * N + q.val < 2 * N) := by omega
      have h2 : 2 * N + q.val < 3 * N := by omega
      simp [h1, h2]
    | moveL1 q b =>
      cases b
      · have h1 : ¬ (3 * N + 2 * q.val + 0 < 2 * N) := by omega
        have h2 : ¬ (3 * N + 2 * q.val + 0 < 3 * N) := by omega
        have h3 : 3 * N + 2 * q.val + 0 < 5 * N := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp
      · have h1 : ¬ (3 * N + 2 * q.val + 1 < 2 * N) := by omega
        have h2 : ¬ (3 * N + 2 * q.val + 1 < 3 * N) := by omega
        have h3 : 3 * N + 2 * q.val + 1 < 5 * N := by omega
        simp only [↓reduceIte, h1, h2, h3, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp; omega
    | moveL2 q =>
      have h1 : ¬ (5 * N + q.val < 2 * N) := by omega
      have h2 : ¬ (5 * N + q.val < 3 * N) := by omega
      have h3 : ¬ (5 * N + q.val < 5 * N) := by omega
      have h4 : 5 * N + q.val < 6 * N := by omega
      simp [h1, h2, h3, h4]
    | moveL3 q b =>
      cases b
      · have h1 : ¬ (6 * N + 2 * q.val + 0 < 2 * N) := by omega
        have h2 : ¬ (6 * N + 2 * q.val + 0 < 3 * N) := by omega
        have h3 : ¬ (6 * N + 2 * q.val + 0 < 5 * N) := by omega
        have h4 : ¬ (6 * N + 2 * q.val + 0 < 6 * N) := by omega
        have h5 : 6 * N + 2 * q.val + 0 < 8 * N := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4, h5, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp
      · have h1 : ¬ (6 * N + 2 * q.val + 1 < 2 * N) := by omega
        have h2 : ¬ (6 * N + 2 * q.val + 1 < 3 * N) := by omega
        have h3 : ¬ (6 * N + 2 * q.val + 1 < 5 * N) := by omega
        have h4 : ¬ (6 * N + 2 * q.val + 1 < 6 * N) := by omega
        have h5 : 6 * N + 2 * q.val + 1 < 8 * N := by omega
        simp only [↓reduceIte, h1, h2, h3, h4, h5, ↓reduceDIte]
        congr 1
        · ext; dsimp; omega
        · simp; omega
    | haltState =>
      have h1 : ¬ (8 * N < 2 * N) := by omega
      have h2 : ¬ (8 * N < 3 * N) := by omega
      have h3 : ¬ (8 * N < 5 * N) := by omega
      have h4 : ¬ (8 * N < 6 * N) := by omega
      simp [h1, h2, h3, h4]
  right_inv i := by
    by_cases h1 : i.val < 2 * N
    · simp only [h1, ↓reduceDIte]; ext; dsimp; by_cases hm : i.val % 2 = 1 <;> simp [hm] <;> omega
    · by_cases h2 : i.val < 3 * N
      · simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega
      · by_cases h3 : i.val < 5 * N
        · simp only [h1, h2, h3, ↓reduceDIte]; ext; dsimp; by_cases hm : (i.val - 3 * N) % 2 = 1 <;> simp [hm] <;> omega
        · by_cases h4 : i.val < 6 * N
          · simp only [h1, h2, h3, h4, ↓reduceDIte]; ext; dsimp; omega
          · by_cases h5 : i.val < 8 * N
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; ext; dsimp; by_cases hm : (i.val - 6 * N) % 2 = 1 <;> simp [hm] <;> omega
            · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; ext; dsimp; omega

/-- Compile a `FinBinaryTM0` into an `UndecRBM`. -/
def compileTM0ToRBM (M : FinBinaryTM0) : UndecRBM := by
  let N := M.numStates
  let e := rbmStateEquiv N
  let progState : RBMState N → RBMInstr (8 * N + 1)
    | .main q head =>
      match M.trans q head with
      | none => .goto (e .haltState)
      | some (q', TM0.Stmt.write b) => .goto (e (.main q' b))
      | some (q', TM0.Stmt.move Dir.right) => .doubleL head (e (.moveR1 q'))
      | some (q', TM0.Stmt.move Dir.left) => .swap (e (.moveL1 q' head))
    | .moveR1 q' => .halveR (e (.main q' false)) (e (.main q' true))
    | .moveL1 q' head => .doubleL head (e (.moveL2 q'))
    | .moveL2 q' => .halveR (e (.moveL3 q' false)) (e (.moveL3 q' true))
    | .moveL3 q' b' => .swap (e (.main q' b'))
    | .haltState => .halt
  let prog : Fin (8 * N + 1) → RBMInstr (8 * N + 1) := fun i => progState (e.symm i)
  have hqHalt : prog (e .haltState) = .halt := by simp [prog, progState]
  have hUnique : ∀ q, prog q = .halt → q = e .haltState := by
    intro q hq
    have hq' : progState (e.symm q) = .halt := hq
    cases hs : e.symm q with
    | main q0 hd =>
      rw [hs] at hq'
      dsimp only [progState] at hq'
      cases htr : M.trans q0 hd with
      | none => simp [htr] at hq'
      | some val =>
        rcases val with ⟨q', stmt⟩
        cases stmt with
        | move d => cases d <;> simp [htr] at hq'
        | write b => simp [htr] at hq'
    | moveR1 _ => rw [hs] at hq'; simp [progState] at hq'
    | moveL1 _ _ => rw [hs] at hq'; simp [progState] at hq'
    | moveL2 _ => rw [hs] at hq'; simp [progState] at hq'
    | moveL3 _ _ => rw [hs] at hq'; simp [progState] at hq'
    | haltState => exact (e.symm_apply_eq).1 hs
  let head0 : ℕ → Bool := fun n => (M.initTape n).headD false
  let nR0 : ℕ → ℕ := fun n => bitsToNatList (M.initTape n).tail
  let qInit : ℕ → Fin (8 * N + 1) := fun n => e (.main M.initState (head0 n))
  have hhead0_prim : Primrec head0 := by
    have h : Primrec (fun l : List Bool => l.getD 0 false) :=
      (Primrec.list_getD false).comp Primrec.id (Primrec.const 0)
    refine (h.comp M.hInitPrim).of_eq fun n => ?_
    dsimp only [head0]
    cases M.initTape n <;> rfl
  have hqInit_prim : Primrec (fun n => (qInit n).val) := by
    have h : Primrec (fun b : Bool => 2 * M.initState.val + (if b then 1 else 0)) :=
      Primrec.nat_add.comp (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
          (Primrec.const 1) (Primrec.const 0))
    exact (h.comp hhead0_prim).of_eq fun n => rfl
  have hnR0_prim : Primrec nR0 :=
    bitsToNatList_primrec.comp (Primrec.list_tail.comp M.hInitPrim)
  -- Simulation relation: map halted TM0 config to haltState, running TM0 config to main
  let trCfg : Fin N × Tape Bool → Fin (8 * N + 1) × ℕ × ℕ := fun p =>
    (if (M.trans p.1 p.2.head).isNone then e .haltState else e (.main p.1 p.2.head),
      bitsToNat p.2.left, bitsToNat p.2.right)
  have hStepMain : ∀ (q : Fin N) (T : Tape Bool),
      Reaches (rbmStep prog) (e (.main q T.head), bitsToNat T.left, bitsToNat T.right)
        (trCfg (q, T)) := by
    intro q T
    dsimp only [trCfg]
    cases htr : M.trans q T.head with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      refine Relation.ReflTransGen.single ?_
      simp [rbmStep, prog, progState, htr]
    | some val =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact Relation.ReflTransGen.refl
  have hResp : Respects (finTM0Step M) (rbmStep prog) (fun a b => trCfg a = b) := by
    refine fun_respects.2 fun ⟨q, T⟩ => ?_
    simp only [FRespects, finTM0Step, finTM0StepAux]
    cases htr : M.trans q T.head with
    | none =>
      change rbmStep prog (trCfg (q, T)) = none
      dsimp only [trCfg]
      rw [htr]
      have hhalt : rbmStep prog (e .haltState, bitsToNat T.left, bitsToNat T.right) = none := by
        dsimp only [rbmStep, prog]
        rw [Equiv.symm_apply_apply]
      simpa using hhalt
    | some val =>
      rcases val with ⟨q', stmt⟩
      have hsrc : trCfg (q, T) = (e (.main q T.head), bitsToNat T.left, bitsToNat T.right) := by
        simp [trCfg, htr]
      rw [hsrc]
      cases stmt with
      | write b =>
        have h1 : (e (.main q' b), bitsToNat T.left, bitsToNat T.right) ∈
            rbmStep prog (e (.main q T.head), bitsToNat T.left, bitsToNat T.right) := by
          simp [rbmStep, prog, progState, htr]
        have hw : (T.write b).head = b ∧ (T.write b).left = T.left ∧ (T.write b).right = T.right := by
          cases T; simp [Tape.write]
        exact Relation.TransGen.head' (r := fun a b => b ∈ rbmStep prog a) h1 (by
          rw [← hw.1, ← hw.2.1, ← hw.2.2]
          exact hStepMain q' (T.write b))
      | move d =>
        cases d with
        | right =>
          have h1 : (e (.moveR1 q'), 2 * bitsToNat T.left + (if T.head then 1 else 0), bitsToNat T.right) ∈
              rbmStep prog (e (.main q T.head), bitsToNat T.left, bitsToNat T.right) := by
            simp [rbmStep, prog, progState, htr]
          have h2 : (e (.main q' (T.move Dir.right).head), bitsToNat (T.move Dir.right).left, bitsToNat (T.move Dir.right).right) ∈
              rbmStep prog (e (.moveR1 q'), 2 * bitsToNat T.left + (if T.head then 1 else 0), bitsToNat T.right) := by
            simp only [Option.mem_def, rbmStep, prog, progState, Equiv.symm_apply_apply]
            have hm : (T.move Dir.right).head = T.right.head ∧
                (T.move Dir.right).left = T.left.cons T.head ∧
                (T.move Dir.right).right = T.right.tail := by
              cases T; simp [Tape.move]
            rw [hm.1, hm.2.1, hm.2.2, bitsToNat_mod_two, bitsToNat_div_two, bitsToNat_cons]
            cases T.right.head <;> simp [Nat.add_comm]
          exact Relation.TransGen.head h1
            (Relation.TransGen.head' h2 (hStepMain q' (T.move Dir.right)))
        | left =>
          have h1 : (e (.moveL1 q' T.head), bitsToNat T.right, bitsToNat T.left) ∈
              rbmStep prog (e (.main q T.head), bitsToNat T.left, bitsToNat T.right) := by
            simp [rbmStep, prog, progState, htr]
          have h2 : (e (.moveL2 q'), 2 * bitsToNat T.right + (if T.head then 1 else 0), bitsToNat T.left) ∈
              rbmStep prog (e (.moveL1 q' T.head), bitsToNat T.right, bitsToNat T.left) := by
            simp [rbmStep, prog, progState]
          have h3 : (e (.moveL3 q' T.left.head), 2 * bitsToNat T.right + (if T.head then 1 else 0), bitsToNat T.left.tail) ∈
              rbmStep prog (e (.moveL2 q'), 2 * bitsToNat T.right + (if T.head then 1 else 0), bitsToNat T.left) := by
            simp only [Option.mem_def, rbmStep, prog, progState, Equiv.symm_apply_apply]
            rw [bitsToNat_mod_two, bitsToNat_div_two]
            cases T.left.head <;> simp
          have h4 : (e (.main q' (T.move Dir.left).head), bitsToNat (T.move Dir.left).left, bitsToNat (T.move Dir.left).right) ∈
              rbmStep prog (e (.moveL3 q' T.left.head), 2 * bitsToNat T.right + (if T.head then 1 else 0), bitsToNat T.left.tail) := by
            simp only [Option.mem_def, rbmStep, prog, progState, Equiv.symm_apply_apply]
            have hm : (T.move Dir.left).head = T.left.head ∧
                (T.move Dir.left).left = T.left.tail ∧
                (T.move Dir.left).right = T.right.cons T.head := by
              cases T; simp [Tape.move]
            rw [hm.1, hm.2.1, hm.2.2, bitsToNat_cons]
            simp [Nat.add_comm]
          exact Relation.TransGen.head h1
            (Relation.TransGen.head h2
              (Relation.TransGen.head h3
                (Relation.TransGen.head' h4 (hStepMain q' (T.move Dir.left)))))
  have hDomIff : ∀ n,
      (eval (rbmStep prog) (qInit n, 0, nR0 n)).Dom ↔ (univFn n).Dom := by
    intro n
    have hInitTape : (Tape.mk₁ (M.initTape n)).head = head0 n ∧
        bitsToNat (Tape.mk₁ (M.initTape n)).left = 0 ∧
        bitsToNat (Tape.mk₁ (M.initTape n)).right = nR0 n := by
      cases hl : M.initTape n with
      | nil =>
        simp [Tape.mk₁, Tape.mk₂, head0, nR0, hl, bitsToNatList]
      | cons b bs =>
        simp [Tape.mk₁, Tape.mk₂, head0, nR0, hl, bitsToNatList]
    have hreach : Reaches (rbmStep prog) (qInit n, 0, nR0 n)
        (trCfg (M.initState, Tape.mk₁ (M.initTape n))) := by
      simpa [qInit, hInitTape.1, hInitTape.2.1, hInitTape.2.2] using
        hStepMain M.initState (Tape.mk₁ (M.initTape n))
    rw [reaches_eval hreach]
    have hdom := StateTransition.tr_eval_dom hResp (a₁ := (M.initState, Tape.mk₁ (M.initTape n)))
      (a₂ := trCfg (M.initState, Tape.mk₁ (M.initTape n))) rfl
    rw [hdom]
    exact M.hHaltsIff n
  exact
    { m := 8 * N + 1
      prog := prog
      qHalt := e .haltState
      hqHalt := hqHalt
      hUniqueHalt := hUnique
      qInit := qInit
      nRInit := nR0
      hqInit_ne := fun n h => by
        have hv : 2 * M.initState.val + (if head0 n then 1 else 0) = 8 * N :=
          congrArg Fin.val h
        have hlt := M.initState.isLt
        by_cases hb : head0 n = true <;> simp [hb] at hv <;> omega
      hqInit_prim := hqInit_prim
      hnRInit_prim := hnR0_prim
      hUndec := fun h => univFn_undec (h.of_eq fun n => hDomIff n) }

/-! ## Section 1C: 2-Register Bit-Machine (RBM) to 2-Tag Rewriting -/

/-- Alphabet of the 2-tag system simulating an `m`-state RBM:
    `none` is the global separator `X`; `some (k, q)` tags state `q` with role `k : Fin 23`. -/
abbrev TagSym (m : ℕ) := Option (Fin 23 × Fin m)

abbrev symSep {m : ℕ} : TagSym m := none
abbrev symA {m : ℕ} (q : Fin m) : TagSym m := some (⟨0, by omega⟩, q)
abbrev symL {m : ℕ} (q : Fin m) : TagSym m := some (⟨1, by omega⟩, q)
abbrev symP {m : ℕ} (q : Fin m) : TagSym m := some (⟨2, by omega⟩, q)
abbrev symR {m : ℕ} (q : Fin m) : TagSym m := some (⟨3, by omega⟩, q)
abbrev symSwP {m : ℕ} (q : Fin m) : TagSym m := some (⟨4, by omega⟩, q)
abbrev symSwR {m : ℕ} (q : Fin m) : TagSym m := some (⟨5, by omega⟩, q)
abbrev symHM {m : ℕ} (q : Fin m) : TagSym m := some (⟨6, by omega⟩, q)
abbrev symHU {m : ℕ} (q : Fin m) : TagSym m := some (⟨7, by omega⟩, q)
abbrev symHE {m : ℕ} (q : Fin m) : TagSym m := some (⟨8, by omega⟩, q)
abbrev symHG {m : ℕ} (q : Fin m) : TagSym m := some (⟨9, by omega⟩, q)
abbrev symHB {m : ℕ} (q : Fin m) : TagSym m := some (⟨10, by omega⟩, q)
abbrev symHF {m : ℕ} (q : Fin m) : TagSym m := some (⟨11, by omega⟩, q)
abbrev symHS {m : ℕ} (q : Fin m) : TagSym m := some (⟨12, by omega⟩, q)
abbrev symHT {m : ℕ} (q : Fin m) : TagSym m := some (⟨13, by omega⟩, q)
abbrev symHM' {m : ℕ} (q : Fin m) : TagSym m := some (⟨14, by omega⟩, q)
abbrev symHU' {m : ℕ} (q : Fin m) : TagSym m := some (⟨15, by omega⟩, q)
abbrev symHE' {m : ℕ} (q : Fin m) : TagSym m := some (⟨16, by omega⟩, q)
abbrev symHG' {m : ℕ} (q : Fin m) : TagSym m := some (⟨17, by omega⟩, q)
abbrev symHP' {m : ℕ} (q : Fin m) : TagSym m := some (⟨18, by omega⟩, q)
abbrev symHQ' {m : ℕ} (q : Fin m) : TagSym m := some (⟨19, by omega⟩, q)
abbrev symHF' {m : ℕ} (q : Fin m) : TagSym m := some (⟨20, by omega⟩, q)
abbrev symHH' {m : ℕ} (q : Fin m) : TagSym m := some (⟨21, by omega⟩, q)
abbrev symHZ {m : ℕ} (q : Fin m) : TagSym m := some (⟨22, by omega⟩, q)

/-- Explicit bijection `TagSym m ≃ Fin (1 + 23 * m)` with `symSep ↦ 0` and `symA q ↦ 1 + q`. -/
def tagSymEquiv (m : ℕ) (hm : 0 < m) : TagSym m ≃ Fin (1 + 23 * m) where
  toFun
    | none => ⟨0, by omega⟩
    | some (k, q) =>
      ⟨1 + k.val * m + q.val, by
        have hk := k.isLt
        have hq := q.isLt
        have hkm : k.val * m ≤ 22 * m := Nat.mul_le_mul_right m (by omega)
        omega⟩
  invFun i :=
    if h0 : i.val = 0 then none
    else
      some (⟨(i.val - 1) / m, by
        have hi := i.isLt
        exact Nat.div_lt_of_lt_mul (by omega)⟩,
        ⟨(i.val - 1) % m, Nat.mod_lt _ hm⟩)
  left_inv s := by
    cases s with
    | none => simp
    | some p =>
      rcases p with ⟨k, q⟩
      have hne : 1 + k.val * m + q.val ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      have hsub : 1 + k.val * m + q.val - 1 = q.val + m * k.val := by
        rw [Nat.mul_comm]; omega
      constructor
      · ext; dsimp; rw [hsub, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt q.isLt]; omega
      · ext; dsimp; rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  right_inv i := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h0, ↓reduceDIte]; ext; dsimp
      have hdm := Nat.div_add_mod (i.val - 1) m
      rw [Nat.mul_comm] at hdm
      omega

/-- 2-tag rewriting rule implementing an RBM program. -/
def tagRule {m : ℕ} (prog : Fin m → RBMInstr m) : TagSym m → List (TagSym m)
  | none => []
  | some (k, q) =>
    match k.val with
    | 0 => -- symA q
      match prog q with
      | .halt => [symA q, symSep]
      | .goto q' => [symA q', symSep]
      | .doubleL false q' => [symA q', symSep]
      | .doubleL true q' => [symA q', symSep, symL q', symSep]
      | .swap _ => [symSwP q, symSep]
      | .halveR _ _ => [symHM q, symHU q]
    | 1 => -- symL q
      match prog q with
      | .halt => [symL q, symSep]
      | .goto q' => [symL q', symSep]
      | .doubleL _ q' => [symL q', symSep, symL q', symSep]
      | .swap _ => [symSwR q, symSep]
      | .halveR _ _ => [symHE q, symHG q]
    | 2 => -- symP q
      match prog q with
      | .halt => [symP q, symSep]
      | .goto q' => [symP q', symSep]
      | .doubleL _ q' => [symP q', symSep]
      | .swap q' => [symA q', symSep]
      | .halveR _ _ => [symHB q]
    | 3 => -- symR q
      match prog q with
      | .halt => [symR q, symSep]
      | .goto q' => [symR q', symSep]
      | .doubleL _ q' => [symR q', symSep]
      | .swap q' => [symL q', symSep]
      | .halveR _ _ => [symHF q]
    | 4 => -- symSwP q
      match prog q with
      | .swap q' => [symP q', symSep]
      | _ => []
    | 5 => -- symSwR q
      match prog q with
      | .swap q' => [symR q', symSep]
      | _ => []
    | 6 => [symHS q, symHT q, symHM' q, symHU' q] -- symHM q
    | 8 => [symHE' q, symHG' q] -- symHE q
    | 10 => [symHP' q, symHQ' q] -- symHB q
    | 11 => [symHF' q, symHH' q] -- symHF q
    | 12 => [] -- symHS q
    | 13 => [symHZ q] -- symHT q
    | 14 => -- symHM' q (odd branch -> q1)
      match prog q with
      | .halveR _ q1 => [symA q1, symSep]
      | _ => []
    | 15 => -- symHU' q (even branch -> q0)
      match prog q with
      | .halveR q0 _ => [symA q0, symSep]
      | _ => []
    | 16 => -- symHE' q
      match prog q with
      | .halveR _ q1 => [symL q1, symSep]
      | _ => []
    | 17 => -- symHG' q
      match prog q with
      | .halveR q0 _ => [symL q0, symSep]
      | _ => []
    | 18 => -- symHP' q
      match prog q with
      | .halveR _ q1 => [symP q1, symSep]
      | _ => []
    | 19 => -- symHQ' q
      match prog q with
      | .halveR q0 _ => [symP q0, symSep]
      | _ => []
    | 20 => -- symHF' q
      match prog q with
      | .halveR _ q1 => [symR q1, symSep]
      | _ => []
    | 21 => -- symHH' q
      match prog q with
      | .halveR q0 _ => [symR q0, symSep]
      | _ => []
    | _ => []

/-- Repeat a 2-symbol pair `[a, b]` `n` times. -/
def rep2 {α : Type*} (a b : α) : ℕ → List α
  | 0 => []
  | n + 1 => a :: b :: rep2 a b n

/-- Repeat a list `u` `n` times. -/
def repList {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | n + 1 => u ++ repList u n

theorem repList_pair {α : Type*} (a b : α) (n : ℕ) :
    repList [a, b] n = rep2 a b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repList, rep2, ih]

theorem repList_single {α : Type*} (a : α) (n : ℕ) :
    repList [a] n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repList, List.replicate_succ, ih]

theorem repList_double_pair {α : Type*} (a b : α) (n : ℕ) :
    repList [a, b, a, b] n = rep2 a b (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    simp [repList, rep2, ih]

theorem rep2_same {α : Type*} (a : α) (n : ℕ) :
    rep2 a a n = List.replicate (2 * n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]
    simp [rep2, List.replicate_succ, ih]

/-- 2-tag encoding of an RBM configuration `(q, nL, nR)`. -/
def cfgWord {m : ℕ} (q : Fin m) (nL nR : ℕ) : List (TagSym m) :=
  [symA q, symSep] ++ rep2 (symL q) symSep nL ++ [symP q, symSep] ++ rep2 (symR q) symSep nR

/-- Multi-step 2-tag execution where every pre-step word has length ≥ 3 and head `≠ bad`. -/
inductive SafeSteps {α : Type*} (rule : α → List α) (bad : α) :
    ℕ → List α → List α → Prop
  | zero (w : List α) : SafeSteps rule bad 0 w w
  | step {k : ℕ} {a b : α} {rest w' : List α} :
      rest ≠ [] → a ≠ bad →
      SafeSteps rule bad k (rest ++ rule a) w' →
      SafeSteps rule bad (k + 1) (a :: b :: rest) w'

theorem SafeSteps.trans {α : Type*} {rule : α → List α} {bad : α}
    {k1 k2 : ℕ} {w1 w2 w3 : List α}
    (h1 : SafeSteps rule bad k1 w1 w2) (h2 : SafeSteps rule bad k2 w2 w3) :
    SafeSteps rule bad (k1 + k2) w1 w3 := by
  induction h1 with
  | zero _ => simpa using h2
  | step hne hbad _ ih =>
    rw [Nat.add_right_comm]
    exact SafeSteps.step hne hbad (ih h2)

theorem SafeSteps.single {α : Type*} {rule : α → List α} {bad : α}
    {a b : α} {rest : List α} (hne : rest ≠ []) (hbad : a ≠ bad) :
    SafeSteps rule bad 1 (a :: b :: rest) (rest ++ rule a) :=
  SafeSteps.step hne hbad (SafeSteps.zero _)

/-- Sweep `n` pairs `(a, b)` from the front of `rep2 a b n ++ rest`. -/
theorem safeSteps_rep2 {α : Type*} {rule : α → List α} {bad : α}
    (a b : α) (ha : a ≠ bad) :
    ∀ (n : ℕ) (rest : List α), rest ≠ [] →
      SafeSteps rule bad n (rep2 a b n ++ rest) (rest ++ repList (rule a) n) := by
  intro n
  induction n with
  | zero =>
    intro rest _
    simpa [rep2, repList] using SafeSteps.zero rest
  | succ n ih =>
    intro rest hne
    have hrest1 : rep2 a b n ++ rest ≠ [] := by
      intro h
      exact hne (List.append_eq_nil_iff.1 h).2
    have h1 : SafeSteps rule bad 1 (a :: b :: (rep2 a b n ++ rest))
        ((rep2 a b n ++ rest) ++ rule a) :=
      SafeSteps.single hrest1 ha
    have hrest2 : rest ++ rule a ≠ [] := by
      intro h
      exact hne (List.append_eq_nil_iff.1 h).1
    have h2 := ih (rest ++ rule a) hrest2
    rw [List.append_assoc] at h1
    have h3 := h1.trans h2
    have hk : 1 + n = n + 1 := by omega
    rw [hk] at h3
    simpa [rep2, repList, List.append_assoc] using h3

/-- Shifted-pair sweep for the even branch of `halveR`:
    consumes `u :: (rep2 e g n ++ p :: rest)` in `n + 1` steps regardless of whether `n = 0`. -/
theorem safeSteps_shifted {α : Type*} {rule : α → List α} {bad : α}
    (e g p : α) (hg : g ≠ bad) :
    ∀ (n : ℕ) (u : α), u ≠ bad → ∀ (rest : List α), rest ≠ [] →
      SafeSteps rule bad (n + 1)
        (u :: (rep2 e g n ++ p :: rest))
        (rest ++ rule u ++ repList (rule g) n) := by
  intro n
  induction n with
  | zero =>
    intro u hu rest hne
    simpa [rep2, repList] using SafeSteps.single hne hu (b := p)
  | succ n ih =>
    intro u hu rest hne
    have hrest1 : g :: (rep2 e g n ++ p :: rest) ≠ [] := List.cons_ne_nil _ _
    have h1 : SafeSteps rule bad 1
        (u :: e :: (g :: (rep2 e g n ++ p :: rest)))
        ((g :: (rep2 e g n ++ p :: rest)) ++ rule u) :=
      SafeSteps.single hrest1 hu
    have hrest2 : rest ++ rule u ≠ [] := by
      intro h
      exact hne (List.append_eq_nil_iff.1 h).1
    have h2 := ih g hg (rest ++ rule u) hrest2
    have heq : (g :: (rep2 e g n ++ p :: rest)) ++ rule u =
        g :: (rep2 e g n ++ p :: (rest ++ rule u)) := by
      simp [List.append_assoc]
    rw [heq] at h1
    have h3 := h1.trans h2
    have hk : 1 + (n + 1) = n + 1 + 1 := by omega
    rw [hk] at h3
    simpa [rep2, repList, List.append_assoc] using h3

theorem SafeSteps.cast {α : Type*} {rule : α → List α} {bad : α}
    {k : ℕ} {w1 w2 w1' w2' : List α}
    (h : SafeSteps rule bad k w1 w2) (e1 : w1 = w1') (e2 : w2 = w2') :
    SafeSteps rule bad k w1' w2' := by
  subst e1; subst e2; exact h

theorem SafeSteps.trans_eq {α : Type*} {rule : α → List α} {bad : α}
    {k1 k2 : ℕ} {w1 w2 w2' w3 : List α}
    (h1 : SafeSteps rule bad k1 w1 w2) (heq : w2 = w2')
    (h2 : SafeSteps rule bad k2 w2' w3) :
    SafeSteps rule bad (k1 + k2) w1 w3 := by
  subst heq; exact h1.trans h2

/-- Every non-halting RBM step is simulated by a positive number of safe 2-tag steps. -/
theorem rbmStep_safeSteps {m : ℕ} (prog : Fin m → RBMInstr m) (qHalt : Fin m)
    (hqHalt : prog qHalt = .halt)
    {q q' : Fin m} {nL nR nL' nR' : ℕ}
    (hstep : rbmStep prog (q, nL, nR) = some (q', nL', nR')) :
    ∃ k, 0 < k ∧ SafeSteps (tagRule prog) (symA qHalt) k
      (cfgWord q nL nR) (cfgWord q' nL' nR') := by
  have hneHalt : q ≠ qHalt := by
    intro heq
    subst heq
    simp [rbmStep, hqHalt] at hstep
  have hAne : symA q ≠ symA qHalt := by
    intro h
    exact hneHalt (Prod.mk.inj (Option.some.inj h)).2
  have hLne : symL q ≠ symA qHalt := by intro h; cases Option.some.inj h
  have hPne : symP q ≠ symA qHalt := by intro h; cases Option.some.inj h
  have hRne : symR q ≠ symA qHalt := by intro h; cases Option.some.inj h
  cases hp : prog q with
  | halt =>
    simp [rbmStep, hp] at hstep
  | goto qt =>
    simp only [rbmStep, hp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hqq, rfl, rfl⟩
    subst hqq
    have hA : tagRule prog (symA q) = [symA qt, symSep] := by simp [tagRule, hp]
    have hL : tagRule prog (symL q) = [symL qt, symSep] := by simp [tagRule, hp]
    have hP : tagRule prog (symP q) = [symP qt, symSep] := by simp [tagRule, hp]
    have hR : tagRule prog (symR q) = [symR qt, symSep] := by simp [tagRule, hp]
    have s1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symA q) (b := symSep)
      (rest := rep2 (symL q) symSep nL ++ [symP q, symSep] ++ rep2 (symR q) symSep nR)
      (by simp) hAne
    have s2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symL q) symSep hLne nL
      ([symP q, symSep] ++ rep2 (symR q) symSep nR ++ [symA qt, symSep]) (by simp)
    have s3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symP q) (b := symSep)
      (rest := rep2 (symR q) symSep nR ++ [symA qt, symSep] ++ rep2 (symL qt) symSep nL)
      (by simp) hPne
    have s4 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symR q) symSep hRne nR
      ([symA qt, symSep] ++ rep2 (symL qt) symSep nL ++ [symP qt, symSep]) (by simp)
    have s12 := s1.trans_eq (by simp [hA, List.append_assoc]) s2
    have s123 := s12.trans_eq (by simp [hL, repList_pair, List.append_assoc]) s3
    have s1234 := s123.trans_eq (by simp [hP, List.append_assoc]) s4
    exact ⟨_, by omega, s1234.cast (by simp [cfgWord, List.append_assoc])
      (by simp [hR, repList_pair, cfgWord, List.append_assoc])⟩
  | doubleL b qt =>
    simp only [rbmStep, hp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hqq, rfl, rfl⟩
    subst hqq
    have hA : tagRule prog (symA q) =
        if b then [symA qt, symSep, symL qt, symSep] else [symA qt, symSep] := by
      cases b <;> simp [tagRule, hp]
    have hL : tagRule prog (symL q) = [symL qt, symSep, symL qt, symSep] := by
      simp [tagRule, hp]
    have hP : tagRule prog (symP q) = [symP qt, symSep] := by simp [tagRule, hp]
    have hR : tagRule prog (symR q) = [symR qt, symSep] := by simp [tagRule, hp]
    let preA : List (TagSym m) :=
      if b then [symA qt, symSep, symL qt, symSep] else [symA qt, symSep]
    have hpreA_ne : preA ≠ [] := by cases b <;> simp [preA]
    have hpreA_eq : preA ++ rep2 (symL qt) symSep (2 * nL) =
        [symA qt, symSep] ++ rep2 (symL qt) symSep (2 * nL + (if b then 1 else 0)) := by
      cases b <;> simp [preA, rep2]
    have s1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symA q) (b := symSep)
      (rest := rep2 (symL q) symSep nL ++ [symP q, symSep] ++ rep2 (symR q) symSep nR)
      (by simp) hAne
    have s2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symL q) symSep hLne nL
      ([symP q, symSep] ++ rep2 (symR q) symSep nR ++ preA) (by simp)
    have s3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symP q) (b := symSep)
      (rest := rep2 (symR q) symSep nR ++ preA ++ rep2 (symL qt) symSep (2 * nL))
      (by intro h; exact hpreA_ne (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 h).1).2) hPne
    have s4 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symR q) symSep hRne nR
      (preA ++ rep2 (symL qt) symSep (2 * nL) ++ [symP qt, symSep]) (by simp)
    have s12 := s1.trans_eq (by simp [hA, preA, List.append_assoc]) s2
    have s123 := s12.trans_eq (by simp [hL, repList_double_pair, List.append_assoc]) s3
    have s1234 := s123.trans_eq (by simp [hP, List.append_assoc]) s4
    exact ⟨_, by omega, s1234.cast (by simp [cfgWord, List.append_assoc]) (by
      have hcat := congrArg (fun x => x ++ [symP qt, symSep] ++ rep2 (symR qt) symSep nR) hpreA_eq
      simpa [hR, repList_pair, cfgWord, List.append_assoc] using hcat)⟩
  | swap qt =>
    simp only [rbmStep, hp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hqq, rfl, rfl⟩
    subst hqq
    have hA : tagRule prog (symA q) = [symSwP q, symSep] := by simp [tagRule, hp]
    have hL : tagRule prog (symL q) = [symSwR q, symSep] := by simp [tagRule, hp]
    have hP : tagRule prog (symP q) = [symA qt, symSep] := by simp [tagRule, hp]
    have hR : tagRule prog (symR q) = [symL qt, symSep] := by simp [tagRule, hp]
    have hSwP : tagRule prog (symSwP q) = [symP qt, symSep] := by simp [tagRule, hp]
    have hSwR : tagRule prog (symSwR q) = [symR qt, symSep] := by simp [tagRule, hp]
    have hSwPne : symSwP q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hSwRne : symSwR q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have s1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symA q) (b := symSep)
      (rest := rep2 (symL q) symSep nL ++ [symP q, symSep] ++ rep2 (symR q) symSep nR)
      (by simp) hAne
    have s2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symL q) symSep hLne nL
      ([symP q, symSep] ++ rep2 (symR q) symSep nR ++ [symSwP q, symSep]) (by simp)
    have s3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symP q) (b := symSep)
      (rest := rep2 (symR q) symSep nR ++ [symSwP q, symSep] ++ rep2 (symSwR q) symSep nL)
      (by simp) hPne
    have s4 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symR q) symSep hRne nR
      ([symSwP q, symSep] ++ rep2 (symSwR q) symSep nL ++ [symA qt, symSep]) (by simp)
    have s5 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symSwP q) (b := symSep)
      (rest := rep2 (symSwR q) symSep nL ++ [symA qt, symSep] ++ rep2 (symL qt) symSep nR)
      (by simp) hSwPne
    have s6 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symSwR q) symSep hSwRne nL
      ([symA qt, symSep] ++ rep2 (symL qt) symSep nR ++ [symP qt, symSep]) (by simp)
    have s12 := s1.trans_eq (by simp [hA, List.append_assoc]) s2
    have s123 := s12.trans_eq (by simp [hL, repList_pair, List.append_assoc]) s3
    have s1234 := s123.trans_eq (by simp [hP, List.append_assoc]) s4
    have s12345 := s1234.trans_eq (by simp [hR, repList_pair, List.append_assoc]) s5
    have s123456 := s12345.trans_eq (by simp [hSwP, List.append_assoc]) s6
    exact ⟨_, by omega, s123456.cast (by simp [cfgWord, List.append_assoc])
      (by simp [hSwR, repList_pair, cfgWord, List.append_assoc])⟩
  | halveR q0 q1 =>
    simp only [rbmStep, hp, Option.some.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hq', rfl, rfl⟩
    -- Rule values
    have hA : tagRule prog (symA q) = [symHM q, symHU q] := by simp [tagRule, hp]
    have hL : tagRule prog (symL q) = [symHE q, symHG q] := by simp [tagRule, hp]
    have hP : tagRule prog (symP q) = [symHB q] := by simp [tagRule, hp]
    have hR : tagRule prog (symR q) = [symHF q] := by simp [tagRule, hp]
    have hHM : tagRule prog (symHM q) = [symHS q, symHT q, symHM' q, symHU' q] := by simp [tagRule]
    have hHE : tagRule prog (symHE q) = [symHE' q, symHG' q] := by simp [tagRule]
    have hHB : tagRule prog (symHB q) = [symHP' q, symHQ' q] := by simp [tagRule]
    have hHF : tagRule prog (symHF q) = [symHF' q, symHH' q] := by simp [tagRule]
    have hHS : tagRule prog (symHS q) = [] := by simp [tagRule]
    have hHT : tagRule prog (symHT q) = [symHZ q] := by simp [tagRule]
    have hHMne : symHM q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hHEne : symHE q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hHBne : symHB q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hHFne : symHF q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hHSne : symHS q ≠ symA qHalt := by intro h; cases Option.some.inj h
    have hHTne : symHT q ≠ symA qHalt := by intro h; cases Option.some.inj h
    -- Sweep 1: cfgWord q nL nR -> [hM, hU] ++ rep2 hE hG nL ++ [hB] ++ replicate nR hF
    have w1_1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symA q) (b := symSep)
      (rest := rep2 (symL q) symSep nL ++ [symP q, symSep] ++ rep2 (symR q) symSep nR)
      (by simp) hAne
    have w1_2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symL q) symSep hLne nL
      ([symP q, symSep] ++ rep2 (symR q) symSep nR ++ [symHM q, symHU q]) (by simp)
    have w1_3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symP q) (b := symSep)
      (rest := rep2 (symR q) symSep nR ++ [symHM q, symHU q] ++ rep2 (symHE q) (symHG q) nL)
      (by simp) hPne
    have w1_4 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symR q) symSep hRne nR
      ([symHM q, symHU q] ++ rep2 (symHE q) (symHG q) nL ++ [symHB q]) (by simp)
    have sweep1 : SafeSteps (tagRule prog) (symA qHalt) (1 + nL + 1 + nR) (cfgWord q nL nR)
        ([symHM q, symHU q] ++ rep2 (symHE q) (symHG q) nL ++ [symHB q] ++ List.replicate nR (symHF q)) :=
      (((w1_1.trans_eq (by simp [hA, List.append_assoc]) w1_2).trans_eq
        (by simp [hL, repList_pair, List.append_assoc]) w1_3).trans_eq
        (by simp [hP, List.append_assoc]) w1_4).cast
        (by simp [cfgWord, List.append_assoc])
        (by simp [hR, repList_single, List.append_assoc])
    -- Sweep 2: -> [hB] ++ replicate nR hF ++ [hS, hT, hM', hU'] ++ rep2 hE' hG' nL
    have w2_1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
      (a := symHM q) (b := symHU q)
      (rest := rep2 (symHE q) (symHG q) nL ++ [symHB q] ++ List.replicate nR (symHF q))
      (by simp) hHMne
    have w2_2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
      (symHE q) (symHG q) hHEne nL
      ([symHB q] ++ List.replicate nR (symHF q) ++ [symHS q, symHT q, symHM' q, symHU' q])
      (by simp)
    have sweep12 : SafeSteps (tagRule prog) (symA qHalt) (1 + nL + 1 + nR + (1 + nL)) (cfgWord q nL nR)
        ([symHB q] ++ List.replicate nR (symHF q) ++ [symHS q, symHT q, symHM' q, symHU' q] ++
          rep2 (symHE' q) (symHG' q) nL) :=
      (sweep1.trans_eq (by simp [List.append_assoc])
        (w2_1.trans_eq (by simp [hHM, List.append_assoc]) w2_2)).cast
        rfl (by simp [hHE, repList_pair, List.append_assoc])
    -- Sweep 3 + Sweep 4: split on parity of nR
    rcases Nat.even_or_odd' nR with ⟨k, rfl | rfl⟩
    · -- EVEN case: nR = 2 * k, target state is q0
      have hdiv : (2 * k) / 2 = k := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      rw [hdiv]
      rw [hmod] at hq'
      simp only [beq_iff_eq] at hq'
      have h01 : ¬ (0 = 1) := by omega
      simp only [h01, ↓reduceIte] at hq'
      subst hq'
      -- Step 3 (even): hB :: replicate (2*k) hF ++ [hS, hT, hM', hU'] ++ rep2 hE' hG' nL
      --   -> [hT, hM', hU'] ++ rep2 hE' hG' nL ++ [hP', hQ'] ++ rep2 hF' hH' k
      have sweep3_even : SafeSteps (tagRule prog) (symA qHalt) (k + 1)
          ([symHB q] ++ List.replicate (2 * k) (symHF q) ++
            [symHS q, symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL)
          ([symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
            [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k) := by
        cases k with
        | zero =>
          have s := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
            (a := symHB q) (b := symHS q)
            (rest := [symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL)
            (by simp) hHBne
          exact s.cast (by simp) (by simp [hHB, rep2])
        | succ k' =>
          have hrep : List.replicate (2 * (k' + 1)) (symHF q) =
              symHF q :: (rep2 (symHF q) (symHF q) k' ++ [symHF q]) := by
            rw [rep2_same, ← List.replicate_succ', ← List.replicate_succ]
            exact congrArg (fun n => List.replicate n (symHF q)) (by omega)
          have s1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
            (a := symHB q) (b := symHF q)
            (rest := rep2 (symHF q) (symHF q) k' ++ [symHF q, symHS q, symHT q, symHM' q, symHU' q] ++
              rep2 (symHE' q) (symHG' q) nL)
            (by simp) hHBne
          have s2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
            (symHF q) (symHF q) hHFne k'
            ([symHF q, symHS q, symHT q, symHM' q, symHU' q] ++
              rep2 (symHE' q) (symHG' q) nL ++ [symHP' q, symHQ' q])
            (by simp)
          have s3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
            (a := symHF q) (b := symHS q)
            (rest := [symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
              [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k')
            (by simp) hHFne
          have hrep_k1 : rep2 (symHF' q) (symHH' q) k' ++ [symHF' q, symHH' q] =
              rep2 (symHF' q) (symHH' q) (k' + 1) := by
            clear * -
            induction k' with
            | zero => rfl
            | succ j ih => simp [rep2, ih]
          have s123 :=
            (s1.trans_eq (by simp [hHB, List.append_assoc]) s2).trans_eq
              (by simp [hHF, repList_pair, List.append_assoc]) s3
          have sall : SafeSteps (tagRule prog) (symA qHalt) (1 + k' + 1)
              ([symHB q] ++ List.replicate (2 * (k' + 1)) (symHF q) ++
                [symHS q, symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL)
              ([symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
                [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) (k' + 1)) :=
            s123.cast
              (by rw [hrep]; simp [List.append_assoc])
              (by
                have hcat := congrArg (fun x => [symHT q, symHM' q, symHU' q] ++
                  rep2 (symHE' q) (symHG' q) nL ++ [symHP' q, symHQ' q] ++ x) hrep_k1
                simpa [hHF, List.append_assoc] using hcat)
          have hcnt : 1 + k' + 1 = k' + 1 + 1 := by omega
          rwa [hcnt] at sall
      -- Step hT -> shifted sweep 4 (even branch)
      have sT := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
        (a := symHT q) (b := symHM' q)
        (rest := symHU' q :: (rep2 (symHE' q) (symHG' q) nL ++ symHP' q ::
          (symHQ' q :: (rep2 (symHF' q) (symHH' q) k))))
        (by simp) hHTne
      have hHU' : tagRule prog (symHU' q) = [symA q0, symSep] := by simp [tagRule, hp]
      have hHG' : tagRule prog (symHG' q) = [symL q0, symSep] := by simp [tagRule, hp]
      have hHQ' : tagRule prog (symHQ' q) = [symP q0, symSep] := by simp [tagRule, hp]
      have hHH' : tagRule prog (symHH' q) = [symR q0, symSep] := by simp [tagRule, hp]
      have hHU'ne : symHU' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHG'ne : symHG' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHQ'ne : symHQ' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHH'ne : symHH' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have sh1 := safeSteps_shifted (rule := tagRule prog) (bad := symA qHalt)
        (symHE' q) (symHG' q) (symHP' q) hHG'ne nL (symHU' q) hHU'ne
        (symHQ' q :: (rep2 (symHF' q) (symHH' q) k ++ [symHZ q])) (by simp)
      have sh2 := safeSteps_shifted (rule := tagRule prog) (bad := symA qHalt)
        (symHF' q) (symHH' q) (symHZ q) hHH'ne k (symHQ' q) hHQ'ne
        ([symA q0, symSep] ++ rep2 (symL q0) symSep nL) (by simp)
      have sweep4_even : SafeSteps (tagRule prog) (symA qHalt) (1 + (nL + 1) + (k + 1))
          ([symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
            [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k)
          (cfgWord q0 nL k) :=
        ((sT.trans_eq (by simp [hHT, List.append_assoc]) sh1).trans_eq
          (by simp [hHU', hHG', repList_pair, List.append_assoc]) sh2).cast
          (by simp [List.append_assoc])
          (by simp [hHQ', hHH', repList_pair, cfgWord, List.append_assoc])
      exact ⟨_, by omega, (sweep12.trans sweep3_even).trans sweep4_even⟩
    · -- ODD case: nR = 2 * k + 1, target state is q1
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [hdiv]
      rw [hmod] at hq'
      simp only [beq_self_eq_true, ↓reduceIte] at hq'
      subst hq'
      have hrep : List.replicate (2 * k + 1) (symHF q) =
          symHF q :: rep2 (symHF q) (symHF q) k := by
        rw [rep2_same, ← List.replicate_succ]
      have s1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
        (a := symHB q) (b := symHF q)
        (rest := rep2 (symHF q) (symHF q) k ++ [symHS q, symHT q, symHM' q, symHU' q] ++
          rep2 (symHE' q) (symHG' q) nL)
        (by simp) hHBne
      have s2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
        (symHF q) (symHF q) hHFne k
        ([symHS q, symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
          [symHP' q, symHQ' q]) (by simp)
      have s3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
        (a := symHS q) (b := symHT q)
        (rest := [symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
          [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k)
        (by simp) hHSne
      have sweep3_odd : SafeSteps (tagRule prog) (symA qHalt) (1 + k + 1)
          ([symHB q] ++ List.replicate (2 * k + 1) (symHF q) ++
            [symHS q, symHT q, symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL)
          ([symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
            [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k) :=
        ((s1.trans_eq (by simp [hHB, List.append_assoc]) s2).trans_eq
          (by simp [hHF, repList_pair, List.append_assoc]) s3).cast
          (by rw [hrep]; simp [List.append_assoc])
          (by simp [hHS, List.append_assoc])
      -- Sweep 4 (odd branch -> q1)
      have hHM' : tagRule prog (symHM' q) = [symA q1, symSep] := by simp [tagRule, hp]
      have hHE' : tagRule prog (symHE' q) = [symL q1, symSep] := by simp [tagRule, hp]
      have hHP' : tagRule prog (symHP' q) = [symP q1, symSep] := by simp [tagRule, hp]
      have hHF' : tagRule prog (symHF' q) = [symR q1, symSep] := by simp [tagRule, hp]
      have hHM'ne : symHM' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHE'ne : symHE' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHP'ne : symHP' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have hHF'ne : symHF' q ≠ symA qHalt := by intro h; cases Option.some.inj h
      have w4_1 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
        (a := symHM' q) (b := symHU' q)
        (rest := rep2 (symHE' q) (symHG' q) nL ++ [symHP' q, symHQ' q] ++
          rep2 (symHF' q) (symHH' q) k)
        (by simp) hHM'ne
      have w4_2 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
        (symHE' q) (symHG' q) hHE'ne nL
        ([symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k ++ [symA q1, symSep]) (by simp)
      have w4_3 := SafeSteps.single (rule := tagRule prog) (bad := symA qHalt)
        (a := symHP' q) (b := symHQ' q)
        (rest := rep2 (symHF' q) (symHH' q) k ++ [symA q1, symSep] ++ rep2 (symL q1) symSep nL)
        (by simp) hHP'ne
      have w4_4 := safeSteps_rep2 (rule := tagRule prog) (bad := symA qHalt)
        (symHF' q) (symHH' q) hHF'ne k
        ([symA q1, symSep] ++ rep2 (symL q1) symSep nL ++ [symP q1, symSep]) (by simp)
      have sweep4_odd : SafeSteps (tagRule prog) (symA qHalt) (1 + nL + 1 + k)
          ([symHM' q, symHU' q] ++ rep2 (symHE' q) (symHG' q) nL ++
            [symHP' q, symHQ' q] ++ rep2 (symHF' q) (symHH' q) k)
          (cfgWord q1 nL k) :=
        (((w4_1.trans_eq (by simp [hHM', List.append_assoc]) w4_2).trans_eq
          (by simp [hHE', repList_pair, List.append_assoc]) w4_3).trans_eq
          (by simp [hHP', List.append_assoc]) w4_4).cast
          (by simp [List.append_assoc])
          (by simp [hHF', repList_pair, cfgWord, List.append_assoc])
      exact ⟨_, by omega, (sweep12.trans sweep3_odd).trans sweep4_odd⟩

/-! ## Section 1D: Cook's 2-Tag to Cyclic Tag Simulation (`CyclicTagSource`) -/

theorem ctStepN_add {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool)
    (t1 t2 : ℕ) (cfg : Fin p × List Bool) :
    ctStepN hp α (t1 + t2) cfg = (ctStepN hp α t1 cfg).bind (ctStepN hp α t2) := by
  induction t2 with
  | zero =>
    simp only [Nat.add_zero, ctStepN]
    cases ctStepN hp α t1 cfg <;> rfl
  | succ t2 ih =>
    rw [← Nat.add_assoc, ctStepN, ih]
    cases ctStepN hp α t1 cfg with
    | none => rfl
    | some cfg1 => rfl

/-- Reading `k` consecutive `false` bits advances the instruction index by `k` mod `p`
    without modifying the trailing word `w` and without firing any instruction. -/
theorem ctStepN_zeros {p : ℕ} (hp : 0 < p) (α : Fin p → List Bool) :
    ∀ (k : ℕ) (i : Fin p) (w : List Bool),
      ctStepN hp α k (i, List.replicate k false ++ w) =
        some (⟨(i.val + k) % p, Nat.mod_lt _ hp⟩, w) ∧
      ∀ r < k, ∃ j u, ctStepN hp α r (i, List.replicate k false ++ w) = some (j, false :: u) := by
  intro k
  induction k with
  | zero =>
    intro i w
    refine ⟨?_, fun r hr => by omega⟩
    simp only [ctStepN, List.replicate_zero, List.nil_append, Nat.add_zero, Option.some.injEq,
      Prod.mk.injEq, and_true]
    ext
    exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    intro i w
    have hstep1 : ctStep hp α (i, List.replicate (k + 1) false ++ w) =
        some (ctNext hp i, List.replicate k false ++ w) := by
      simp [List.replicate_succ, ctStep]
    have h1 : ∀ t, ctStepN hp α (t + 1) (i, List.replicate (k + 1) false ++ w) =
        ctStepN hp α t (ctNext hp i, List.replicate k false ++ w) := by
      intro t
      rw [Nat.add_comm t 1, ctStepN_add]
      simp [ctStepN, hstep1]
    obtain ⟨hend, hmid⟩ := ih (ctNext hp i) w
    constructor
    · rw [h1 k, hend]
      congr 1; congr 1; ext
      dsimp only [ctNext]
      rw [Nat.mod_add_mod]
      congr 1; omega
    · intro r hr
      cases r with
      | zero =>
        exact ⟨i, List.replicate k false ++ w, by simp [ctStepN, List.replicate_succ]⟩
      | succ r' =>
        rw [h1 r']
        exact hmid r' (by omega)

/-- One-hot encoding of a `TagSym m` symbol as a binary word of length `A = 1 + 23 * m`. -/
def encSym {m : ℕ} (hm : 0 < m) (s : TagSym m) : List Bool :=
  let A := 1 + 23 * m
  let idx := (tagSymEquiv m hm s).val
  List.replicate idx false ++ [true] ++ List.replicate (A - 1 - idx) false

theorem encSym_length {m : ℕ} (hm : 0 < m) (s : TagSym m) :
    (encSym hm s).length = 1 + 23 * m := by
  dsimp only [encSym]
  have hlt := (tagSymEquiv m hm s).isLt
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Encode a 2-tag word over `TagSym m` into a cyclic tag binary word. -/
def encWord {m : ℕ} (hm : 0 < m) (w : List (TagSym m)) : List Bool :=
  w.flatMap (encSym hm)

theorem encWord_append {m : ℕ} (hm : 0 < m) (w1 w2 : List (TagSym m)) :
    encWord hm (w1 ++ w2) = encWord hm w1 ++ encWord hm w2 :=
  List.flatMap_append

theorem encWord_cons {m : ℕ} (hm : 0 < m) (a : TagSym m) (w : List (TagSym m)) :
    encWord hm (a :: w) = encSym hm a ++ encWord hm w := rfl

theorem encWord_length {m : ℕ} (hm : 0 < m) (w : List (TagSym m)) :
    (encWord hm w).length = w.length * (1 + 23 * m) := by
  induction w with
  | nil => simp [encWord]
  | cons a w ih =>
    simp only [encWord_cons, List.length_append, encSym_length, ih, List.length_cons]
    ring

theorem encWord_ne_nil {m : ℕ} (hm : 0 < m) {w : List (TagSym m)} (hw : w ≠ []) :
    encWord hm w ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [encWord_length] at hl
  have : 0 < w.length := List.length_pos_of_ne_nil hw
  simp only [List.length_nil] at hl
  have : 0 < w.length * (1 + 23 * m) := Nat.mul_pos this (by omega)
  omega

/-- Indexing into `encWord hm w` at position `q * A + r` (`r < A`) reads bit `r` of `encSym w[q]`. -/
theorem encWord_getElem? {m : ℕ} (hm : 0 < m) (w : List (TagSym m)) :
    ∀ (q r : ℕ) (hq : q < w.length), r < 1 + 23 * m →
      (encWord hm w)[q * (1 + 23 * m) + r]? = (encSym hm (w[q]'hq))[r]? := by
  induction w with
  | nil => intro q r hq; simp at hq
  | cons a ws ih =>
    intro q r hq hr
    rw [encWord_cons]
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [encSym_length]; exact hr)]
    | succ q' =>
      have hlen : (encSym hm a).length = 1 + 23 * m := encSym_length hm a
      have hge : (encSym hm a).length ≤ (q' + 1) * (1 + 23 * m) + r := by
        rw [hlen, Nat.add_mul, Nat.one_mul]; omega
      rw [List.getElem?_append_right hge, hlen]
      have hsub : (q' + 1) * (1 + 23 * m) + r - (1 + 23 * m) = q' * (1 + 23 * m) + r := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      exact ih q' r (by simp at hq; omega) hr

theorem encSym_getElem?_eq_true {m : ℕ} (hm : 0 < m) (s : TagSym m) (r : ℕ)
    (hr : (encSym hm s)[r]? = some true) :
    r = (tagSymEquiv m hm s).val := by
  dsimp only [encSym] at hr
  set idx := (tagSymEquiv m hm s).val
  by_cases hlt : r < idx
  · rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hr
    simp [hlt] at hr
  · by_cases heq : r = idx
    · exact heq
    · have hgt : idx + 1 ≤ r := by omega
      rw [List.getElem?_append_right (by simp; omega)] at hr
      rw [List.getElem?_replicate] at hr
      split at hr <;> simp at hr

/-- Cyclic tag program for Cook's simulation of an `UndecRBM`. -/
def cookAlpha (U : UndecRBM) (hm : 0 < U.m) : Fin (2 * (1 + 23 * U.m)) → List Bool :=
  fun i =>
    if hlt : i.val < 1 + 23 * U.m then
      encWord hm (tagRule U.prog ((tagSymEquiv U.m hm).symm ⟨i.val, hlt⟩))
    else []

/-- One full 2-tag step simulated in `2 * A` cyclic tag steps. -/
theorem cook_twoTagStep (U : UndecRBM) (hm : 0 < U.m)
    (a b : TagSym U.m) (rest : List (TagSym U.m)) (_hrest : rest ≠ []) :
    let A := 1 + 23 * U.m
    let p := 2 * A
    have hp : 0 < p := by omega
    let α := cookAlpha U hm
    let h : Fin p := ⟨(tagSymEquiv U.m hm (symA U.qHalt)).val, by
      have := (tagSymEquiv U.m hm (symA U.qHalt)).isLt; omega⟩
    ctStepN hp α p (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨0, hp⟩, encWord hm (rest ++ tagRule U.prog a)) ∧
    (∀ r < p, ∃ cfg, ctStepN hp α r (⟨0, hp⟩, encWord hm (a :: b :: rest)) = some cfg ∧ cfg.2 ≠ []) ∧
    (a ≠ symA U.qHalt → ∀ r < p, ∀ v,
      ctStepN hp α r (⟨0, hp⟩, encWord hm (a :: b :: rest)) ≠ some (h, true :: v)) ∧
    (a = symA U.qHalt →
      ctStepN hp α h.val (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
        some (h, true :: (List.replicate (A - 1 - h.val) false ++ encWord hm (b :: rest))) ∧
      ∀ r < h.val, ∀ v,
        ctStepN hp α r (⟨0, hp⟩, encWord hm (a :: b :: rest)) ≠ some (h, true :: v)) := by
  intro A p hp α h
  set idxA := (tagSymEquiv U.m hm a).val
  set idxB := (tagSymEquiv U.m hm b).val
  have hidxA : idxA < A := (tagSymEquiv U.m hm a).isLt
  have hidxB : idxB < A := (tagSymEquiv U.m hm b).isLt
  have hhlt : h.val < A := (tagSymEquiv U.m hm (symA U.qHalt)).isLt
  have hαA : α ⟨idxA, by omega⟩ = encWord hm (tagRule U.prog a) := by
    dsimp only [α, cookAlpha]
    split_ifs with hlt
    · have heq : (tagSymEquiv U.m hm).symm ⟨idxA, hlt⟩ = a := by
        have : (⟨idxA, hlt⟩ : Fin (1 + 23 * U.m)) = tagSymEquiv U.m hm a := rfl
        rw [this, Equiv.symm_apply_apply]
      rw [heq]
    · exfalso; exact hlt hidxA
  have hαB : α ⟨A + idxB, by omega⟩ = [] := by
    dsimp only [α, cookAlpha]
    split_ifs with hlt
    · exfalso; dsimp only [A] at hlt; omega
    · rfl
  -- Decompose encWord (a :: b :: rest)
  have hstart : encWord hm (a :: b :: rest) =
      List.replicate idxA false ++ (true :: (List.replicate (A - 1 - idxA) false ++ encWord hm (b :: rest))) := by
    simp [encWord_cons, encSym, idxA, A, List.append_assoc]
  -- Phase 1a: idxA zeros
  obtain ⟨hp1a_end, hp1a_mid⟩ := ctStepN_zeros hp α idxA ⟨0, hp⟩
    (true :: (List.replicate (A - 1 - idxA) false ++ encWord hm (b :: rest)))
  have hmodA : (0 + idxA) % p = idxA := by
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (show idxA < p by omega)
  have hp1a : ctStepN hp α idxA (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨idxA, by omega⟩, true :: (List.replicate (A - 1 - idxA) false ++ encWord hm (b :: rest))) := by
    rw [hstart, hp1a_end]
    congr 1; congr 1; ext; exact hmodA
  -- Phase 1b: 1 step reading true at idxA
  have hp1b : ctStepN hp α (idxA + 1) (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨idxA + 1, by omega⟩,
        List.replicate (A - 1 - idxA) false ++ (encWord hm (b :: rest) ++ encWord hm (tagRule U.prog a))) := by
    rw [ctStepN, hp1a]
    simp only [Option.bind_some, ctStep, hαA, List.append_assoc]
    congr 1; congr 1; ext
    dsimp only [ctNext]
    exact Nat.mod_eq_of_lt (by omega)
  -- Phase 1c: (A - 1 - idxA) zeros -> reaches (A, encWord (b :: rest ++ tagRule a))
  obtain ⟨hp1c_end, hp1c_mid⟩ := ctStepN_zeros hp α (A - 1 - idxA) ⟨idxA + 1, by omega⟩
    (encWord hm (b :: rest) ++ encWord hm (tagRule U.prog a))
  have hmidA : ctStepN hp α A (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨A, by omega⟩, encWord hm (b :: rest ++ tagRule U.prog a)) := by
    have hsum : idxA + 1 + (A - 1 - idxA) = A := by omega
    conv_lhs => rw [← hsum]
    rw [ctStepN_add, hp1b, Option.bind_some, hp1c_end]
    congr 1; congr 1
    · ext; dsimp
      have : idxA + 1 + (A - 1 - idxA) = A := by omega
      rw [this]; exact Nat.mod_eq_of_lt (by omega)
    · rw [encWord_append]
  -- Phase 2a: idxB zeros starting at (A, encSym b ++ encWord (rest ++ tagRule a))
  have hmid_decomp : encWord hm (b :: rest ++ tagRule U.prog a) =
      List.replicate idxB false ++
        (true :: (List.replicate (A - 1 - idxB) false ++ encWord hm (rest ++ tagRule U.prog a))) := by
    simp [encWord_cons, encSym, idxB, A, List.append_assoc]
  obtain ⟨hp2a_end, hp2a_mid⟩ := ctStepN_zeros hp α idxB ⟨A, by omega⟩
    (true :: (List.replicate (A - 1 - idxB) false ++ encWord hm (rest ++ tagRule U.prog a)))
  have hp2a : ctStepN hp α (A + idxB) (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨A + idxB, by omega⟩,
        true :: (List.replicate (A - 1 - idxB) false ++ encWord hm (rest ++ tagRule U.prog a))) := by
    rw [ctStepN_add, hmidA, Option.bind_some, hmid_decomp, hp2a_end]
    congr 1; congr 1; ext; dsimp
    exact Nat.mod_eq_of_lt (by omega)
  -- Phase 2b: 1 step reading true at A + idxB (appends [])
  have hp2b : ctStepN hp α (A + idxB + 1) (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨(A + idxB + 1) % p, Nat.mod_lt _ hp⟩,
        List.replicate (A - 1 - idxB) false ++ encWord hm (rest ++ tagRule U.prog a)) := by
    rw [ctStepN, hp2a]
    simp [ctStep, hαB, ctNext]
  -- Phase 2c: (A - 1 - idxB) zeros -> reaches (0, encWord (rest ++ tagRule a))
  obtain ⟨hp2c_end, hp2c_mid⟩ := ctStepN_zeros hp α (A - 1 - idxB)
    ⟨(A + idxB + 1) % p, Nat.mod_lt _ hp⟩ (encWord hm (rest ++ tagRule U.prog a))
  have hfinal : ctStepN hp α p (⟨0, hp⟩, encWord hm (a :: b :: rest)) =
      some (⟨0, hp⟩, encWord hm (rest ++ tagRule U.prog a)) := by
    have hsum : A + idxB + 1 + (A - 1 - idxB) = p := by omega
    have hadd := ctStepN_add hp α (A + idxB + 1) (A - 1 - idxB) (⟨0, hp⟩, encWord hm (a :: b :: rest))
    rw [hsum, hp2b, Option.bind_some, hp2c_end] at hadd
    rw [hadd]
    congr 1; congr 1; ext; dsimp
    rw [Nat.mod_add_mod]
    have : A + idxB + 1 + (A - 1 - idxB) = p := by omega
    rw [this, Nat.mod_self]
  -- Now package all 4 conclusions!
  refine ⟨hfinal, ?_, ?_, ?_⟩
  · -- Nonempty at every step r < p
    intro r hr
    by_cases h1 : r < idxA
    · obtain ⟨j, u, hru⟩ := hp1a_mid r h1
      rw [← hstart] at hru
      exact ⟨(j, false :: u), hru, List.cons_ne_nil _ _⟩
    · by_cases h2 : r = idxA
      · subst h2
        exact ⟨_, hp1a, List.cons_ne_nil _ _⟩
      · by_cases h3 : r < A
        · have hr' : r = (idxA + 1) + (r - (idxA + 1)) := by omega
          obtain ⟨j, u, hru⟩ := hp1c_mid (r - (idxA + 1)) (by omega)
          rw [hr', ctStepN_add, hp1b, Option.bind_some, hru]
          exact ⟨(j, false :: u), rfl, List.cons_ne_nil _ _⟩
        · by_cases h4 : r < A + idxB
          · have hr' : r = A + (r - A) := by omega
            obtain ⟨j, u, hru⟩ := hp2a_mid (r - A) (by omega)
            rw [hr', ctStepN_add, hmidA, Option.bind_some, hmid_decomp, hru]
            exact ⟨(j, false :: u), rfl, List.cons_ne_nil _ _⟩
          · by_cases h5 : r = A + idxB
            · subst h5
              exact ⟨_, hp2a, List.cons_ne_nil _ _⟩
            · have hr' : r = (A + idxB + 1) + (r - (A + idxB + 1)) := by omega
              obtain ⟨j, u, hru⟩ := hp2c_mid (r - (A + idxB + 1)) (by omega)
              rw [hr', ctStepN_add, hp2b, Option.bind_some, hru]
              exact ⟨(j, false :: u), rfl, List.cons_ne_nil _ _⟩
  · -- If a ≠ symA U.qHalt, h never fires for any r < p
    intro hne r hr v hfire
    by_cases h1 : r < idxA
    · obtain ⟨j, u, hru⟩ := hp1a_mid r h1
      rw [← hstart] at hru
      rw [hru] at hfire; cases hfire
    · by_cases h2 : r = idxA
      · subst h2
        rw [hp1a] at hfire
        have hidx_eq : idxA = h.val := by
          have heqF : (⟨idxA, by omega⟩ : Fin p) = h := (Prod.mk.inj (Option.some.inj hfire)).1
          exact congrArg (fun x : Fin p => x.val) heqF
        have haeq : tagSymEquiv U.m hm a = tagSymEquiv U.m hm (symA U.qHalt) :=
          Fin.ext hidx_eq
        exact hne ((tagSymEquiv U.m hm).injective haeq)
      · by_cases h3 : r < A
        · have hr' : r = (idxA + 1) + (r - (idxA + 1)) := by omega
          obtain ⟨j, u, hru⟩ := hp1c_mid (r - (idxA + 1)) (by omega)
          rw [hr', ctStepN_add, hp1b, Option.bind_some, hru] at hfire
          cases hfire
        · by_cases h4 : r < A + idxB
          · have hr' : r = A + (r - A) := by omega
            obtain ⟨j, u, hru⟩ := hp2a_mid (r - A) (by omega)
            rw [hr', ctStepN_add, hmidA, Option.bind_some, hmid_decomp, hru] at hfire
            cases hfire
          · by_cases h5 : r = A + idxB
            · subst h5
              rw [hp2a] at hfire
              have hval := congrArg Fin.val (Prod.mk.inj (Option.some.inj hfire)).1
              dsimp at hval
              omega
            · have hr' : r = (A + idxB + 1) + (r - (A + idxB + 1)) := by omega
              obtain ⟨j, u, hru⟩ := hp2c_mid (r - (A + idxB + 1)) (by omega)
              rw [hr', ctStepN_add, hp2b, Option.bind_some, hru] at hfire
              cases hfire
  · -- If a = symA U.qHalt, h fires at step h.val and not before
    intro haeq
    have hidx_eq : idxA = h.val := by subst haeq; rfl
    constructor
    · rw [← hidx_eq, hp1a]
      congr 1; congr 1
      · ext; exact hidx_eq
    · intro r hr v hfire
      obtain ⟨j, u, hru⟩ := hp1a_mid r (by omega)
      rw [← hstart] at hru
      rw [hru] at hfire
      cases hfire

/-- Lift `SafeSteps` to Cook's cyclic tag system. -/
theorem cook_safeSteps (U : UndecRBM) (hm : 0 < U.m) :
    ∀ {k : ℕ} {w1 w2 : List (TagSym U.m)},
      SafeSteps (tagRule U.prog) (symA U.qHalt) k w1 w2 →
      let A := 1 + 23 * U.m
      let p := 2 * A
      have hp : 0 < p := by omega
      let α := cookAlpha U hm
      let h : Fin p := ⟨(tagSymEquiv U.m hm (symA U.qHalt)).val, by
        have := (tagSymEquiv U.m hm (symA U.qHalt)).isLt; omega⟩
      ctStepN hp α (p * k) (⟨0, hp⟩, encWord hm w1) = some (⟨0, hp⟩, encWord hm w2) ∧
      (∀ r < p * k, ∃ cfg, ctStepN hp α r (⟨0, hp⟩, encWord hm w1) = some cfg ∧ cfg.2 ≠ []) ∧
      (∀ r < p * k, ∀ v, ctStepN hp α r (⟨0, hp⟩, encWord hm w1) ≠ some (h, true :: v)) := by
  intro k w1 w2 hs
  induction hs with
  | zero w =>
    intro A p hp α h
    exact ⟨by simp [ctStepN], fun r hr => by omega, fun r hr => by omega⟩
  | @step k a b rest w' hrest hbad htail ih =>
    intro A p hp α h
    obtain ⟨h1_end, h1_ne, h1_nofire, _⟩ := cook_twoTagStep U hm a b rest hrest
    obtain ⟨h2_end, h2_ne, h2_nofire⟩ := ih
    have hmul : p * (k + 1) = p + p * k := by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul, ctStepN_add, h1_end, Option.bind_some, h2_end]
    · intro r hr
      by_cases hlt : r < p
      · exact h1_ne r hlt
      · have hr' : r = p + (r - p) := by omega
        have hsub : r - p < p * k := by
          have : r < p + p * k := hmul ▸ hr
          omega
        rw [hr', ctStepN_add, h1_end, Option.bind_some]
        exact h2_ne (r - p) hsub
    · intro r hr v
      by_cases hlt : r < p
      · exact h1_nofire hbad r hlt v
      · have hr' : r = p + (r - p) := by omega
        have hsub : r - p < p * k := by
          have : r < p + p * k := hmul ▸ hr
          omega
        rw [hr', ctStepN_add, h1_end, Option.bind_some]
        exact h2_nofire (r - p) hsub v

/-- `symA qHalt` does not appear after the first symbol of `cfgWord qHalt nL nR`. -/
theorem symA_not_mem_cfgWord_tail {m : ℕ} (qHalt : Fin m) (nL nR : ℕ) :
    symA qHalt ∉ (symSep :: (rep2 (symL qHalt) symSep nL ++
      [symP qHalt, symSep] ++ rep2 (symR qHalt) symSep nR)) := by
  have hrep2_ne : ∀ (x : TagSym m), x ≠ symA qHalt →
      ∀ n, symA qHalt ∉ rep2 x symSep n := by
    intro x hx n
    induction n with
    | zero => simp [rep2]
    | succ n ih =>
      simp only [rep2, List.mem_cons, not_or]
      exact ⟨hx.symm, (by intro h; cases h), ih⟩
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, not_false_eq_true, and_true, not_or]
  refine ⟨(by intro h; cases h), ⟨⟨hrep2_ne _ (by intro h; cases Option.some.inj h) nL,
    ⟨(by intro h; cases Option.some.inj h), (by intro h; cases h)⟩⟩,
    hrep2_ne _ (by intro h; cases Option.some.inj h) nR⟩⟩

/-- Compile an `UndecRBM` into a `CyclicTagSource` satisfying all 3 Halava-Salo Lemma 1 conditions. -/
def compileRBMToCyclicTag (U : UndecRBM) : CyclicTagSource := by
  have hm : 0 < U.m := Nat.pos_of_ne_zero fun h0 => by
    have := U.qHalt.isLt; omega
  let A := 1 + 23 * U.m
  let p := 2 * A
  have hp2 : 2 ≤ p := by omega
  have hp : 0 < p := by omega
  let α := cookAlpha U hm
  let h : Fin p := ⟨(tagSymEquiv U.m hm (symA U.qHalt)).val, by
    have := (tagSymEquiv U.m hm (symA U.qHalt)).isLt; omega⟩
  have hh_pos : 0 < h.val := by
    change 0 < 1 + 0 * U.m + U.qHalt.val
    omega
  have hh_lt_A : h.val < A := (tagSymEquiv U.m hm (symA U.qHalt)).isLt
  let w0 : ℕ → List Bool := fun n =>
    encWord hm (cfgWord (U.qInit n) 0 (U.nRInit n))
  -- Prove Primrec w0 using lookup tables over Fin U.m
  have hw0_prim : Primrec w0 := by
    let prefTbl : List (List Bool) :=
      List.ofFn (fun q : Fin U.m => encWord hm [symA q, symSep, symP q, symSep])
    let blkTbl : List (List Bool) :=
      List.ofFn (fun q : Fin U.m => encWord hm [symR q, symSep])
    have hpref : Primrec (fun n => prefTbl.getD (U.qInit n).val []) :=
      (Primrec.list_getD ([] : List Bool)).comp (Primrec.const prefTbl) U.hqInit_prim
    have hblk : Primrec (fun n => blkTbl.getD (U.qInit n).val []) :=
      (Primrec.list_getD ([] : List Bool)).comp (Primrec.const blkTbl) U.hqInit_prim
    have hrep : Primrec (fun n =>
        (List.range (U.nRInit n)).flatMap (fun _ => blkTbl.getD (U.qInit n).val [])) :=
      Primrec.list_flatMap (Primrec.list_range.comp U.hnRInit_prim) (hblk.comp Primrec.fst)
    refine (Primrec.list_append.comp hpref hrep).of_eq fun n => ?_
    have h1 : prefTbl.getD (U.qInit n).val [] =
        encWord hm [symA (U.qInit n), symSep, symP (U.qInit n), symSep] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [(U.qInit n).isLt]
    have h2 : blkTbl.getD (U.qInit n).val [] =
        encWord hm [symR (U.qInit n), symSep] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [(U.qInit n).isLt]
    rw [h1, h2]
    dsimp only [w0, cfgWord]
    simp only [rep2, List.append_nil]
    have hcat : [symA (U.qInit n), symSep] ++ [symP (U.qInit n), symSep] ++
        rep2 (symR (U.qInit n)) symSep (U.nRInit n) =
        [symA (U.qInit n), symSep, symP (U.qInit n), symSep] ++
        rep2 (symR (U.qInit n)) symSep (U.nRInit n) := by simp
    rw [hcat, encWord_append]
    congr 1
    induction U.nRInit n with
    | zero => simp [rep2, encWord]
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      clear ih
      induction k with
      | zero => simp [rep2, encWord]
      | succ j ihj =>
        simp only [rep2, encWord_cons, List.append_assoc] at ihj ⊢
        rw [ihj]
  have hw0_ne : ∀ n, w0 n ≠ [] := fun n =>
    encWord_ne_nil hm (by simp [cfgWord])
  -- Helper: RBM reaches (q', nL', nR') -> SafeSteps from init cfgWord
  have hReaches_safe : ∀ {c1 c2 : Fin U.m × ℕ × ℕ},
      Reaches (rbmStep U.prog) c1 c2 →
      ∃ K, SafeSteps (tagRule U.prog) (symA U.qHalt) K
        (cfgWord c1.1 c1.2.1 c1.2.2) (cfgWord c2.1 c2.2.1 c2.2.2) := by
    intro c1 c2 hr
    induction hr with
    | refl => exact ⟨0, SafeSteps.zero _⟩
    | tail _ hstep ih =>
      rename_i b c
      obtain ⟨K1, hK1⟩ := ih
      obtain ⟨K2, _, hK2⟩ := rbmStep_safeSteps U.prog U.qHalt U.hqHalt hstep
      exact ⟨K1 + K2, hK1.trans hK2⟩
  -- Helper: if RBM does NOT halt from c0, it can run for arbitrarily many SafeSteps
  have hNoHalt_safe' : ∀ (c0 : Fin U.m × ℕ × ℕ),
      ¬ (eval (rbmStep U.prog) c0).Dom →
      ∀ M : ℕ, ∃ K ≥ M, ∃ c : Fin U.m × ℕ × ℕ, Reaches (rbmStep U.prog) c0 c ∧
        SafeSteps (tagRule U.prog) (symA U.qHalt) K
          (cfgWord c0.1 c0.2.1 c0.2.2) (cfgWord c.1 c.2.1 c.2.2) := by
    intro c0 hnd M
    induction M with
    | zero => exact ⟨0, le_refl 0, c0, Relation.ReflTransGen.refl, SafeSteps.zero _⟩
    | succ M ih =>
      obtain ⟨K, hKM, c, hreach, hsafe⟩ := ih
      cases hst : rbmStep U.prog c with
      | none =>
        exfalso
        exact hnd (Part.dom_iff_mem.2 ⟨c, mem_eval.2 ⟨hreach, hst⟩⟩)
      | some c' =>
        obtain ⟨k2, hk2_pos, hs2⟩ := rbmStep_safeSteps U.prog U.qHalt U.hqHalt hst
        exact ⟨K + k2, by omega, c', hreach.tail hst, hsafe.trans hs2⟩
  -- Key halting equivalence + first firing characterization
  have hHalt_imp : ∀ n, (eval (rbmStep U.prog) (U.qInit n, 0, U.nRInit n)).Dom →
      ∃ K nL nR,
        let v := List.replicate (A - 1 - h.val) false ++
          encWord hm (symSep :: (rep2 (symL U.qHalt) symSep nL ++
            [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep nR))
        IsFirstFiring hp α h (w0 n) (p * K + h.val) v := by
    intro n hdom
    obtain ⟨cf, hcf⟩ := Part.dom_iff_mem.1 hdom
    obtain ⟨hreach, hnone⟩ := mem_eval.1 hcf
    have hq_eq : cf.1 = U.qHalt := by
      apply U.hUniqueHalt
      cases hpq : U.prog cf.1 <;> simp [rbmStep, hpq] at hnone ⊢
    obtain ⟨K, hsafe⟩ := hReaches_safe hreach
    rw [hq_eq] at hsafe
    obtain ⟨hct_end, _, hct_nofire⟩ := cook_safeSteps U hm hsafe
    have hrest_ne : (rep2 (symL U.qHalt) symSep cf.2.1 ++
        [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep cf.2.2) ≠ [] := by simp
    obtain ⟨_, _, _, hct_halt⟩ := cook_twoTagStep U hm (symA U.qHalt) symSep
      (rep2 (symL U.qHalt) symSep cf.2.1 ++
        [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep cf.2.2) hrest_ne
    obtain ⟨hfire_h, hnofire_h⟩ := hct_halt rfl
    refine ⟨K, cf.2.1, cf.2.2, ?_, ?_⟩
    · dsimp only [CTFiresAt, w0]
      rw [ctStepN_add, hct_end, Option.bind_some]
      have hcfg : cfgWord U.qHalt cf.2.1 cf.2.2 =
          symA U.qHalt :: symSep :: (rep2 (symL U.qHalt) symSep cf.2.1 ++
            [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep cf.2.2) := by
        simp [cfgWord, List.append_assoc]
      rw [hcfg]
      exact hfire_h
    · intro t' ht' v' hf'
      by_cases hlt : t' < p * K
      · exact hct_nofire t' hlt v' hf'
      · have ht'' : t' = p * K + (t' - p * K) := by omega
        dsimp only [CTFiresAt, w0] at hf'
        rw [ht'', ctStepN_add, hct_end, Option.bind_some] at hf'
        exact hnofire_h (t' - p * K) (by omega) v' (by simpa [cfgWord, List.append_assoc] using hf')
  have hNonHalt_imp : ∀ n, ¬ (eval (rbmStep U.prog) (U.qInit n, 0, U.nRInit n)).Dom →
      (¬ CTReachesH hp α h (w0 n)) ∧
      (∀ t, ∃ cfg, ctStepN hp α t (⟨0, hp⟩, w0 n) = some cfg ∧ cfg.2 ≠ []) := by
    intro n hnd
    constructor
    · rintro ⟨t, v, hfire⟩
      obtain ⟨K, hKt, _, _, hsafe⟩ := hNoHalt_safe' (U.qInit n, 0, U.nRInit n) hnd (t + 1)
      obtain ⟨_, _, hnofire⟩ := cook_safeSteps U hm hsafe
      have htpK : t < p * K := by nlinarith
      exact hnofire t htpK v hfire
    · intro t
      obtain ⟨K, hKt, _, _, hsafe⟩ := hNoHalt_safe' (U.qInit n, 0, U.nRInit n) hnd (t + 1)
      obtain ⟨_, hne, _⟩ := cook_safeSteps U hm hsafe
      have htpK : t < p * K := by nlinarith
      exact hne t htpK
  have hIff : ∀ n, CTReachesH hp α h (w0 n) ↔
      (eval (rbmStep U.prog) (U.qInit n, 0, U.nRInit n)).Dom := by
    intro n
    constructor
    · intro hct
      by_contra hnd
      exact (hNonHalt_imp n hnd).1 hct
    · intro hdom
      obtain ⟨K, nL, nR, hf, _⟩ := hHalt_imp n hdom
      exact ⟨p * K + h.val, _, hf⟩
  exact
    { p := p
      hp := hp2
      α := α
      h := h
      hh := hh_pos
      w0 := w0
      hw0_prim := hw0_prim
      hw0_ne := hw0_ne
      undec := fun hdec => U.hUndec (hdec.of_eq fun n => hIff n)
      nonhalt_inf := fun n hnot => (hNonHalt_imp n (fun hd => hnot ((hIff n).2 hd))).2
      no_refire := fun n t v hfirst => by
        have hdom : (eval (rbmStep U.prog) (U.qInit n, 0, U.nRInit n)).Dom :=
          (hIff n).1 ⟨t, v, hfirst.1⟩
        obtain ⟨K, nL, nR, hfirst'⟩ := hHalt_imp n hdom
        -- First firing (t, v) is unique!
        have ht_eq : t = p * K + h.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hfirst'.2 t hlt v hfirst.1
          · exact hfirst.2 (p * K + h.val) hgt _ hfirst'.1
        subst ht_eq
        have hv_eq : v = List.replicate (A - 1 - h.val) false ++
            encWord hm (symSep :: (rep2 (symL U.qHalt) symSep nL ++
              [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep nR)) := by
          have heq1 := hfirst.1.symm.trans hfirst'.1
          exact (List.cons.inj (Prod.mk.inj (Option.some.inj heq1)).2).2
        set tailSyms := symSep :: (rep2 (symL U.qHalt) symSep nL ++
            [symP U.qHalt, symSep] ++ rep2 (symR U.qHalt) symSep nR)
        intro k hk hvk hmod
        have hv_get : v[k]? = some true := by rw [List.getElem?_eq_getElem hk, hvk]
        rw [hv_eq] at hv_get
        by_cases hk1 : k < A - 1 - h.val
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hv_get
          simp [hk1] at hv_get
        · rw [List.getElem?_append_right (by simp; omega)] at hv_get
          simp only [List.length_replicate] at hv_get
          set k' := k - (A - 1 - h.val)
          have hk'_lt : k' < (encWord hm tailSyms).length := by
            rw [hv_eq, List.length_append, List.length_replicate] at hk
            omega
          rw [encWord_length] at hk'_lt
          have hA_pos : 0 < A := by omega
          set q := k' / A
          set r := k' % A
          have hr_lt : r < A := Nat.mod_lt _ hA_pos
          have hq_lt : q < tailSyms.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk'_lt)
          have hk'_eq : k' = q * A + r := by
            have hd := Nat.div_add_mod k' A
            dsimp only [q, r]
            rw [Nat.mul_comm] at hd
            exact hd.symm
          rw [hk'_eq, encWord_getElem? hm tailSyms q r hq_lt hr_lt] at hv_get
          have hr_eq : r = (tagSymEquiv U.m hm tailSyms[q]).val :=
            encSym_getElem?_eq_true hm tailSyms[q] r hv_get
          have hpos_eq : h.val + 1 + k = (q + 1) * A + r := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hpos_eq] at hmod
          rcases Nat.even_or_odd' (q + 1) with ⟨m2, hm2 | hm2⟩
          · rw [hm2] at hmod
            have hmul2 : 2 * m2 * A + r = r + p * m2 := by
              dsimp only [p]; ring
            rw [hmul2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
            have hsym_eq : tailSyms[q] = symA U.qHalt := by
              apply (tagSymEquiv U.m hm).injective
              ext
              exact hr_eq.symm.trans hmod
            have hmem : symA U.qHalt ∈ tailSyms := by
              rw [← hsym_eq]
              exact List.getElem_mem hq_lt
            exact symA_not_mem_cfgWord_tail U.qHalt nL nR hmem
          · rw [hm2] at hmod
            have hmul2 : (2 * m2 + 1) * A + r = (A + r) + p * m2 := by
              dsimp only [p]; ring
            rw [hmul2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
            omega }

/-- Concrete undecidable cyclic tag source built from Mathlib's `ComputablePred.halting_problem`. -/
noncomputable def cyclicTagSource : CyclicTagSource :=
  compileRBMToCyclicTag (compileTM0ToRBM (Classical.choice exists_finBinaryTM0))

end PCP4Refute.Part1

