import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

namespace Conjectures.PrimeCertificateComplexity.SubmitFasterAlgorithmAux

noncomputable section

open Turing Turing.TM2 Turing.TM2.Stmt StateTransition

/-! ### Helper lemmas for `EvalsTo` -/

private def evalsTo_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsTo f a (some b) :=
  ⟨1, h⟩

private def evalsTo_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    (h1 : EvalsTo f a (some b)) (h2 : EvalsTo f b c) : EvalsTo f a c :=
  EvalsTo.trans f a b c h1 h2

private def evalsTo_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α}
    (h1 : f a = some b) (h2 : EvalsTo f b c) : EvalsTo f a c :=
  evalsTo_trans (evalsTo_step h1) h2

/-! ### Generator TM2: drains input stack and outputs `[true]` -/

private abbrev genΓ : Bool → Type
  | false => Bool ⊕ Bool
  | true => Bool

private abbrev genProg : Unit → TM2.Stmt genΓ Unit Bool
  | () =>
    pop false (fun _ x => x.isSome)
      (branch id
        (goto (fun _ => ()))
        (push true (fun _ => true) (load (fun _ => false) halt)))

private abbrev genTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := genΓ
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := genProg

def genAux : TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := genTM
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool

private def genCfg (l : Option Unit) (v : Bool) (inp : List (Bool ⊕ Bool)) (out : List Bool) :
    TM2.Cfg genΓ Unit Bool where
  l := l
  var := v
  stk
    | false => inp
    | true => out

private lemma gen_init_eq (s : List (Bool ⊕ Bool)) :
    initList genTM s = genCfg (some ()) false s [] := by
  change TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

private lemma gen_halt_eq (out : List Bool) :
    haltList genTM out = genCfg none false [] out := by
  change TM2.Cfg.mk _ _ _ = _
  congr 1
  funext k
  cases k <;> rfl

private def gen_run_loop (v : Bool) : (s : List (Bool ⊕ Bool)) →
    EvalsTo genTM.step (genCfg (some ()) v s []) (some (genCfg none false [] [true]))
  | [] =>
    evalsTo_step (by
      change some (TM2.Cfg.mk none false _) = some _
      congr 1
      congr 1
      funext k
      cases k <;> rfl)
  | _ :: as =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some ()) true _) = some _
        congr 1
        congr 1
        funext k
        cases k <;> rfl)
      (gen_run_loop true as)

def gen_outputs (s : List (Bool ⊕ Bool)) :
    TM2Outputs genTM s (some [true]) := by
  unfold TM2Outputs
  rw [gen_init_eq, Option.map_some, gen_halt_eq]
  exact gen_run_loop false s

def gen_outputs_aux (s : List (Bool ⊕ Bool)) :
    TM2Outputs genAux.tm (s.map genAux.inputAlphabet.invFun)
      (some ([true].map genAux.outputAlphabet.invFun)) := by
  change TM2Outputs genTM (s.map id) (some ([true].map id))
  rw [List.map_id, List.map_id]
  exact gen_outputs s

/-! ### Verifier TM2: unary trial-division primality tester -/

private abbrev verΓ : Fin 7 → Type
  | ⟨0, _⟩ => Bool ⊕ Bool
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool
  | _ => Unit

private abbrev kInp : Fin 7 := 0
private abbrev kOut : Fin 7 := 1
private abbrev kBits : Fin 7 := 2
private abbrev kNum : Fin 7 := 3
private abbrev kDiv : Fin 7 := 4
private abbrev kTmp1 : Fin 7 := 5
private abbrev kTmp2 : Fin 7 := 6

private abbrev lReadBits : Fin 15 := 0
private abbrev lDrainInp : Fin 15 := 1
private abbrev lBitsToNum : Fin 15 := 2
private abbrev lDoubleToTmp1 : Fin 15 := 3
private abbrev lMoveTmp1ToNum : Fin 15 := 4
private abbrev lCheckSmall : Fin 15 := 5
private abbrev lCmpLoop : Fin 15 := 6
private abbrev lRefillDiv : Fin 15 := 7
private abbrev lModStep : Fin 15 := 8
private abbrev lNextDiv1 : Fin 15 := 9
private abbrev lNextDiv2 : Fin 15 := 10
private abbrev lDrainNum : Fin 15 := 11
private abbrev lDrainDiv : Fin 15 := 12
private abbrev lDrainTmp1 : Fin 15 := 13
private abbrev lDrainTmp2 : Fin 15 := 14

private def verProg : Fin 15 → TM2.Stmt verΓ (Fin 15) (Fin 3)
  | ⟨0, _⟩ =>
      pop kInp (fun _ x =>
        match x with
        | some (Sum.inl false) => 0
        | some (Sum.inl true) => 1
        | _ => 2)
        (branch (fun v => decide (v = 0))
          (push kBits (fun _ => false) (goto (fun _ => lReadBits)))
          (branch (fun v => decide (v = 1))
            (push kBits (fun _ => true) (goto (fun _ => lReadBits)))
            (goto (fun _ => lDrainInp))))
  | ⟨1, _⟩ =>
      pop kInp (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (goto (fun _ => lDrainInp))
          (goto (fun _ => lBitsToNum)))
  | ⟨2, _⟩ =>
      pop kBits (fun _ x =>
        match x with
        | none => 0
        | some false => 1
        | some true => 2)
        (branch (fun v => decide (v = 0))
          (goto (fun _ => lCheckSmall))
          (branch (fun v => decide (v = 1))
            (goto (fun _ => lDoubleToTmp1))
            (push kTmp1 (fun _ => ()) (goto (fun _ => lDoubleToTmp1)))))
  | ⟨3, _⟩ =>
      pop kNum (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kTmp1 (fun _ => ()) (push kTmp1 (fun _ => ()) (goto (fun _ => lDoubleToTmp1))))
          (goto (fun _ => lMoveTmp1ToNum)))
  | ⟨4, _⟩ =>
      pop kTmp1 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kNum (fun _ => ()) (goto (fun _ => lMoveTmp1ToNum)))
          (goto (fun _ => lBitsToNum)))
  | ⟨5, _⟩ =>
      pop kNum (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 0))
          (push kOut (fun _ => false) (goto (fun _ => lDrainNum)))
          (pop kNum (fun _ x => if x.isSome then 1 else 0)
            (branch (fun v => decide (v = 0))
              (push kOut (fun _ => false) (goto (fun _ => lDrainNum)))
              (push kNum (fun _ => ()) (push kNum (fun _ => ())
                (push kDiv (fun _ => ()) (push kDiv (fun _ => ())
                  (goto (fun _ => lCmpLoop)))))))))
  | ⟨6, _⟩ =>
      pop kDiv (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kTmp2 (fun _ => ())
            (pop kNum (fun _ x => if x.isSome then 1 else 0)
              (branch (fun v => decide (v = 1))
                (push kTmp1 (fun _ => ()) (goto (fun _ => lCmpLoop)))
                (goto (fun _ => lCmpLoop)))))
          (peek kNum (fun _ x => if x.isSome then 1 else 0)
            (branch (fun v => decide (v = 0))
              (push kOut (fun _ => true) (goto (fun _ => lDrainNum)))
              (goto (fun _ => lRefillDiv)))))
  | ⟨7, _⟩ =>
      pop kTmp2 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kDiv (fun _ => ()) (goto (fun _ => lRefillDiv)))
          (goto (fun _ => lModStep)))
  | ⟨8, _⟩ =>
      pop kDiv (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 0))
          (peek kNum (fun _ x => if x.isSome then 1 else 0)
            (branch (fun v => decide (v = 0))
              (push kOut (fun _ => false) (goto (fun _ => lDrainNum)))
              (goto (fun _ => lRefillDiv))))
          (push kTmp2 (fun _ => ())
            (pop kNum (fun _ x => if x.isSome then 1 else 0)
              (branch (fun v => decide (v = 1))
                (push kTmp1 (fun _ => ()) (goto (fun _ => lModStep)))
                (push kDiv (fun _ => ()) (goto (fun _ => lNextDiv1)))))))
  | ⟨9, _⟩ =>
      pop kTmp2 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kDiv (fun _ => ()) (goto (fun _ => lNextDiv1)))
          (goto (fun _ => lNextDiv2)))
  | ⟨10, _⟩ =>
      pop kTmp1 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (push kNum (fun _ => ()) (goto (fun _ => lNextDiv2)))
          (goto (fun _ => lCmpLoop)))
  | ⟨11, _⟩ =>
      pop kNum (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (goto (fun _ => lDrainNum))
          (goto (fun _ => lDrainDiv)))
  | ⟨12, _⟩ =>
      pop kDiv (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (goto (fun _ => lDrainDiv))
          (goto (fun _ => lDrainTmp1)))
  | ⟨13, _⟩ =>
      pop kTmp1 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (goto (fun _ => lDrainTmp1))
          (goto (fun _ => lDrainTmp2)))
  | ⟨14, _⟩ =>
      pop kTmp2 (fun _ x => if x.isSome then 1 else 0)
        (branch (fun v => decide (v = 1))
          (goto (fun _ => lDrainTmp2))
          (load (fun _ => 0) halt))

private abbrev verTM : FinTM2 where
  K := Fin 7
  k₀ := kInp
  k₁ := kOut
  Γ := verΓ
  Λ := Fin 15
  main := lReadBits
  σ := Fin 3
  initialState := 0
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := verProg

def verAux : TM2ComputableAux (Bool ⊕ Bool) Bool where
  tm := verTM
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool

private def verStk (inp : List (Bool ⊕ Bool)) (out : List Bool) (bits : List Bool)
    (num div tmp1 tmp2 : ℕ) : (k : Fin 7) → List (verΓ k)
  | ⟨0, _⟩ => inp
  | ⟨1, _⟩ => out
  | ⟨2, _⟩ => bits
  | ⟨3, _⟩ => List.replicate num ()
  | ⟨4, _⟩ => List.replicate div ()
  | ⟨5, _⟩ => List.replicate tmp1 ()
  | ⟨6, _⟩ => List.replicate tmp2 ()

private def verCfg (l : Option (Fin 15)) (v : Fin 3)
    (inp : List (Bool ⊕ Bool)) (out : List Bool) (bits : List Bool)
    (num div tmp1 tmp2 : ℕ) : TM2.Cfg verΓ (Fin 15) (Fin 3) where
  l := l
  var := v
  stk := verStk inp out bits num div tmp1 tmp2

private lemma ver_init_eq (s : List (Bool ⊕ Bool)) :
    initList verTM s = verCfg (some lReadBits) 0 s [] [] 0 0 0 0 := by
  change TM2.Cfg.mk _ _ _ = _
  congr 1
  funext (k : Fin 7)
  fin_cases k <;> rfl

private lemma ver_halt_eq (out : List Bool) :
    haltList verTM out = verCfg none 0 [] out [] 0 0 0 0 := by
  change TM2.Cfg.mk _ _ _ = _
  congr 1
  funext (k : Fin 7)
  fin_cases k <;> rfl

/-! ### Phase 1: Drain final stacks to halt -/

private def run_drainTmp2 (out : List Bool) : ∀ (v : Fin 3) (t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lDrainTmp2) v [] out [] 0 0 0 t2)
      (some (verCfg none 0 [] out [] 0 0 0 0))
  | v, 0 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk none (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, t2 + 1 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainTmp2) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainTmp2 out 1 t2)

private def run_drainTmp1 (out : List Bool) (t2 : ℕ) : ∀ (v : Fin 3) (t1 : ℕ),
    EvalsTo verTM.step (verCfg (some lDrainTmp1) v [] out [] 0 0 t1 t2)
      (some (verCfg none 0 [] out [] 0 0 0 0))
  | v, 0 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainTmp2) (0 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainTmp2 out 0 t2)
  | v, t1 + 1 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainTmp1) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainTmp1 out t2 1 t1)

private def run_drainDiv (out : List Bool) (t1 t2 : ℕ) : ∀ (v : Fin 3) (d : ℕ),
    EvalsTo verTM.step (verCfg (some lDrainDiv) v [] out [] 0 d t1 t2)
      (some (verCfg none 0 [] out [] 0 0 0 0))
  | v, 0 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainTmp1) (0 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainTmp1 out t2 0 t1)
  | v, d + 1 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainDiv) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainDiv out t1 t2 1 d)

private def run_drainNum (out : List Bool) (d t1 t2 : ℕ) : ∀ (v : Fin 3) (n : ℕ),
    EvalsTo verTM.step (verCfg (some lDrainNum) v [] out [] n d t1 t2)
      (some (verCfg none 0 [] out [] 0 0 0 0))
  | v, 0 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainDiv) (0 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainDiv out t1 t2 0 d)
  | v, n + 1 =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainNum) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainNum out d t1 t2 1 n)

/-! ### Phase 2: Input parsing and binary-to-unary conversion -/

private def run_drainInp (bits : List Bool) : ∀ (v : Fin 3) (rest : List (Bool ⊕ Bool)),
    EvalsTo verTM.step (verCfg (some lDrainInp) v rest [] bits 0 0 0 0)
      (some (verCfg (some lBitsToNum) 0 [] [] bits 0 0 0 0))
  | v, [] =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lBitsToNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, _ :: rs =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lDrainInp) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_drainInp bits 1 rs)

private def run_readBits (c : List Bool) : ∀ (v : Fin 3) (bs acc : List Bool),
    EvalsTo verTM.step
      (verCfg (some lReadBits) v (bs.map Sum.inl ++ c.map Sum.inr) [] acc 0 0 0 0)
      (some (verCfg (some lBitsToNum) 0 [] [] (bs.reverseAux acc) 0 0 0 0))
  | v, [], acc => by
    cases c with
    | nil =>
      exact evalsTo_step_trans
        (by
          change some (TM2.Cfg.mk (some lDrainInp) (2 : Fin 3) _) = some _
          congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
        (run_drainInp acc 2 [])
    | cons _ bs' =>
      exact evalsTo_step_trans
        (by
          change some (TM2.Cfg.mk (some lDrainInp) (2 : Fin 3) _) = some _
          congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
        (run_drainInp acc 2 (bs'.map Sum.inr))
  | v, false :: bs, acc =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lReadBits) (0 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_readBits c 0 bs (false :: acc))
  | v, true :: bs, acc =>
    evalsTo_step_trans
      (by
        change some (TM2.Cfg.mk (some lReadBits) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
      (run_readBits c 1 bs (true :: acc))

private def run_moveTmp1ToNum (bits : List Bool) : ∀ (v : Fin 3) (num t1 : ℕ),
    EvalsTo verTM.step (verCfg (some lMoveTmp1ToNum) v [] [] bits num 0 t1 0)
      (some (verCfg (some lBitsToNum) 0 [] [] bits (num + t1) 0 0 0))
  | v, num, 0 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lBitsToNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, num, t1 + 1 => by
    have hstep : verTM.step (verCfg (some lMoveTmp1ToNum) v [] [] bits num 0 (t1 + 1) 0) =
        some (verCfg (some lMoveTmp1ToNum) 1 [] [] bits (num + 1) 0 t1 0) := by
      change some (TM2.Cfg.mk (some lMoveTmp1ToNum) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_moveTmp1ToNum bits 1 (num + 1) t1
    rw [show num + 1 + t1 = num + (t1 + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_doubleToTmp1 (bits : List Bool) : ∀ (v : Fin 3) (num t1 : ℕ),
    EvalsTo verTM.step (verCfg (some lDoubleToTmp1) v [] [] bits num 0 t1 0)
      (some (verCfg (some lMoveTmp1ToNum) 0 [] [] bits 0 0 (t1 + 2 * num) 0))
  | v, 0, t1 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lMoveTmp1ToNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, num + 1, t1 => by
    have hstep : verTM.step (verCfg (some lDoubleToTmp1) v [] [] bits (num + 1) 0 t1 0) =
        some (verCfg (some lDoubleToTmp1) 1 [] [] bits num 0 (t1 + 2) 0) := by
      change some (TM2.Cfg.mk (some lDoubleToTmp1) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_doubleToTmp1 bits 1 num (t1 + 2)
    rw [show t1 + 2 + 2 * num = t1 + 2 * (num + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def bitsVal : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * bitsVal bs
  | true :: bs => 2 * bitsVal bs + 1

private lemma bitsVal_bits : ∀ n : ℕ, bitsVal n.bits = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [Nat.zero_bits, bitsVal]
    · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hkpos : k ≠ 0 := by omega
        have heq : n = 2 * k := by omega
        rw [heq, Nat.bit0_bits k hkpos, bitsVal, ih k (by omega)]
      · rw [hk, Nat.bit1_bits k, bitsVal, ih k (by omega)]

private def foldBits (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | false :: bs => foldBits (2 * acc) bs
  | true :: bs => foldBits (2 * acc + 1) bs

private lemma foldBits_reverseAux (bs acc : List Bool) (a : ℕ) :
    foldBits a (bs.reverseAux acc) =
      foldBits (a * 2 ^ bs.length + bitsVal bs) acc := by
  induction bs generalizing acc a with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    cases b with
    | false =>
      have h := ih (false :: acc) a
      have heq : 2 * (a * 2 ^ bs.length + bitsVal bs) =
          a * 2 ^ (bs.length + 1) + bitsVal (false :: bs) := by
        simp only [bitsVal, pow_succ]
        ring
      simpa [List.reverseAux, foldBits, heq] using h
    | true =>
      have h := ih (true :: acc) a
      have heq : 2 * (a * 2 ^ bs.length + bitsVal bs) + 1 =
          a * 2 ^ (bs.length + 1) + bitsVal (true :: bs) := by
        simp only [bitsVal, pow_succ]
        ring
      simpa [List.reverseAux, foldBits, heq] using h

private lemma foldBits_reverse_bits (n : ℕ) :
    foldBits 0 n.bits.reverse = n := by
  have h := foldBits_reverseAux n.bits [] 0
  rw [List.reverse]
  rw [h, zero_mul, zero_add, bitsVal_bits]
  rfl

private def run_bitsToNum : ∀ (v : Fin 3) (bits : List Bool) (num : ℕ),
    EvalsTo verTM.step (verCfg (some lBitsToNum) v [] [] bits num 0 0 0)
      (some (verCfg (some lCheckSmall) 0 [] [] [] (foldBits num bits) 0 0 0))
  | v, [], num =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lCheckSmall) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, false :: bs, num => by
    have h1 : verTM.step (verCfg (some lBitsToNum) v [] [] (false :: bs) num 0 0 0) =
        some (verCfg (some lDoubleToTmp1) 1 [] [] bs num 0 0 0) := by
      change some (TM2.Cfg.mk (some lDoubleToTmp1) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have h2 := run_doubleToTmp1 bs 1 num 0
    have h3 := run_moveTmp1ToNum bs 0 0 (0 + 2 * num)
    rw [show 0 + (0 + 2 * num) = 2 * num by omega] at h3
    exact evalsTo_step_trans h1 (evalsTo_trans h2 (evalsTo_trans h3 (run_bitsToNum 0 bs (2 * num))))
  | v, true :: bs, num => by
    have h1 : verTM.step (verCfg (some lBitsToNum) v [] [] (true :: bs) num 0 0 0) =
        some (verCfg (some lDoubleToTmp1) 2 [] [] bs num 0 1 0) := by
      change some (TM2.Cfg.mk (some lDoubleToTmp1) (2 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have h2 := run_doubleToTmp1 bs 2 num 1
    have h3 := run_moveTmp1ToNum bs 0 0 (1 + 2 * num)
    rw [show 0 + (1 + 2 * num) = 2 * num + 1 by omega] at h3
    exact evalsTo_step_trans h1
      (evalsTo_trans h2 (evalsTo_trans h3 (run_bitsToNum 0 bs (2 * num + 1))))

/-! ### Phase 3: Trial-division helper loops -/

private def run_refillDiv (n t1 : ℕ) : ∀ (v : Fin 3) (d t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lRefillDiv) v [] [] [] n d t1 t2)
      (some (verCfg (some lModStep) 0 [] [] [] n (d + t2) t1 0))
  | v, d, 0 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lModStep) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, d, t2 + 1 => by
    have hstep : verTM.step (verCfg (some lRefillDiv) v [] [] [] n d t1 (t2 + 1)) =
        some (verCfg (some lRefillDiv) 1 [] [] [] n (d + 1) t1 t2) := by
      change some (TM2.Cfg.mk (some lRefillDiv) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_refillDiv n t1 1 (d + 1) t2
    rw [show d + 1 + t2 = d + (t2 + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_nextDiv2 (d : ℕ) : ∀ (v : Fin 3) (n t1 : ℕ),
    EvalsTo verTM.step (verCfg (some lNextDiv2) v [] [] [] n d t1 0)
      (some (verCfg (some lCmpLoop) 0 [] [] [] (n + t1) d 0 0))
  | v, n, 0 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lCmpLoop) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, n, t1 + 1 => by
    have hstep : verTM.step (verCfg (some lNextDiv2) v [] [] [] n d (t1 + 1) 0) =
        some (verCfg (some lNextDiv2) 1 [] [] [] (n + 1) d t1 0) := by
      change some (TM2.Cfg.mk (some lNextDiv2) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_nextDiv2 d 1 (n + 1) t1
    rw [show n + 1 + t1 = n + (t1 + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_nextDiv1 (t1 : ℕ) : ∀ (v : Fin 3) (d t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lNextDiv1) v [] [] [] 0 d t1 t2)
      (some (verCfg (some lCmpLoop) 0 [] [] [] t1 (d + t2) 0 0))
  | v, d, 0 => by
    have hstep : verTM.step (verCfg (some lNextDiv1) v [] [] [] 0 d t1 0) =
        some (verCfg (some lNextDiv2) 0 [] [] [] 0 d t1 0) := by
      change some (TM2.Cfg.mk (some lNextDiv2) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have h2 := run_nextDiv2 d 0 0 t1
    rw [show 0 + t1 = t1 by omega] at h2
    exact evalsTo_step_trans hstep h2
  | v, d, t2 + 1 => by
    have hstep : verTM.step (verCfg (some lNextDiv1) v [] [] [] 0 d t1 (t2 + 1)) =
        some (verCfg (some lNextDiv1) 1 [] [] [] 0 (d + 1) t1 t2) := by
      change some (TM2.Cfg.mk (some lNextDiv1) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_nextDiv1 t1 1 (d + 1) t2
    rw [show d + 1 + t2 = d + (t2 + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_cmpStep : ∀ (v : Fin 3) (d r t1 t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lCmpLoop) v [] [] [] (r + d) d t1 t2)
      (some (verCfg (some lCmpLoop) (if d = 0 then v else 1) [] [] [] r 0 (t1 + d) (t2 + d)))
  | v, 0, r, t1, t2 => EvalsTo.refl _ _
  | v, d + 1, r, t1, t2 => by
    have hstep : verTM.step (verCfg (some lCmpLoop) v [] [] [] (r + (d + 1)) (d + 1) t1 t2) =
        some (verCfg (some lCmpLoop) 1 [] [] [] (r + d) d (t1 + 1) (t2 + 1)) := by
      change some (TM2.Cfg.mk (some lCmpLoop) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_cmpStep 1 d r (t1 + 1) (t2 + 1)
    have hif : (if d = 0 then (1 : Fin 3) else 1) = (if d + 1 = 0 then v else 1) := by
      simp
    rw [hif, show t1 + 1 + d = t1 + (d + 1) by omega,
      show t2 + 1 + d = t2 + (d + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_modSubGe : ∀ (v : Fin 3) (d r t1 t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lModStep) v [] [] [] (r + d) d t1 t2)
      (some (verCfg (some lModStep) (if d = 0 then v else 1) [] [] [] r 0 (t1 + d) (t2 + d)))
  | v, 0, r, t1, t2 => EvalsTo.refl _ _
  | v, d + 1, r, t1, t2 => by
    have hstep : verTM.step (verCfg (some lModStep) v [] [] [] (r + (d + 1)) (d + 1) t1 t2) =
        some (verCfg (some lModStep) 1 [] [] [] (r + d) d (t1 + 1) (t2 + 1)) := by
      change some (TM2.Cfg.mk (some lModStep) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_modSubGe 1 d r (t1 + 1) (t2 + 1)
    have hif : (if d = 0 then (1 : Fin 3) else 1) = (if d + 1 = 0 then v else 1) := by
      simp
    rw [hif, show t1 + 1 + d = t1 + (d + 1) by omega,
      show t2 + 1 + d = t2 + (d + 1) by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_modSubLt : ∀ (v : Fin 3) (r d' t1 t2 : ℕ),
    EvalsTo verTM.step (verCfg (some lModStep) v [] [] [] r (d' + r + 1) t1 t2)
      (some (verCfg (some lNextDiv1) 0 [] [] [] 0 (d' + 1) (t1 + r) (t2 + r + 1)))
  | v, 0, d', t1, t2 =>
    evalsTo_step (by
      change some (TM2.Cfg.mk (some lNextDiv1) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl)
  | v, r + 1, d', t1, t2 => by
    have hstep : verTM.step (verCfg (some lModStep) v [] [] [] (r + 1) (d' + (r + 1) + 1) t1 t2) =
        some (verCfg (some lModStep) 1 [] [] [] r (d' + r + 1) (t1 + 1) (t2 + 1)) := by
      change some (TM2.Cfg.mk (some lModStep) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have ih := run_modSubLt 1 r d' (t1 + 1) (t2 + 1)
    rw [show t1 + 1 + r = t1 + (r + 1) by omega,
      show t2 + 1 + r + 1 = t2 + (r + 1) + 1 by omega] at ih
    exact evalsTo_step_trans hstep ih

private def run_modLoop_dvd (d : ℕ) (hd : 0 < d) : ∀ (r t1 : ℕ), 0 < r → d ∣ r →
    ∀ (v : Fin 3),
    EvalsTo verTM.step (verCfg (some lModStep) v [] [] [] r d t1 0)
      (some (verCfg none 0 [] [false] [] 0 0 0 0)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro t1 hr hdvd v
    have hdr : d ≤ r := Nat.le_of_dvd hr hdvd
    let r' := r - d
    have hr' : r' + d = r := by omega
    have hsub := run_modSubGe v d r' t1 0
    rw [hr'] at hsub
    cases hrc : r' with
    | zero =>
      rw [hrc] at hsub
      have hfin : verTM.step
          (verCfg (some lModStep) (if d = 0 then v else 1) [] [] [] 0 0 (t1 + d) (0 + d)) =
          some (verCfg (some lDrainNum) 0 [] [false] [] 0 0 (t1 + d) (0 + d)) := by
        change some (TM2.Cfg.mk (some lDrainNum) (0 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
      exact evalsTo_trans hsub
        (evalsTo_step_trans hfin (run_drainNum [false] 0 (t1 + d) (0 + d) 0 0))
    | succ r'' =>
      rw [hrc] at hsub
      have hcont : verTM.step
          (verCfg (some lModStep) (if d = 0 then v else 1) [] [] [] (r'' + 1) 0 (t1 + d) (0 + d)) =
          some (verCfg (some lRefillDiv) 1 [] [] [] (r'' + 1) 0 (t1 + d) (0 + d)) := by
        change some (TM2.Cfg.mk (some lRefillDiv) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
      have href := run_refillDiv (r'' + 1) (t1 + d) 1 0 (0 + d)
      rw [show 0 + (0 + d) = d by omega] at href
      have hr''_eq : (r'' + 1) + d = r := by omega
      have hdvd' : d ∣ r'' + 1 := (Nat.dvd_add_left dvd_rfl).mp (hr''_eq.symm ▸ hdvd)
      exact evalsTo_trans hsub (evalsTo_step_trans hcont (evalsTo_trans href
        (ih (r'' + 1) (by omega) (t1 + d) (by omega) hdvd' 0)))

private def run_modLoop_ndvd (d : ℕ) (hd : 0 < d) : ∀ (r t1 : ℕ), 0 < r → ¬ d ∣ r →
    ∀ (v : Fin 3),
    EvalsTo verTM.step (verCfg (some lModStep) v [] [] [] r d t1 0)
      (some (verCfg (some lCmpLoop) 0 [] [] [] (t1 + r) (d + 1) 0 0)) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro t1 hr hnd v
    by_cases hlt : r < d
    · let d' := d - r - 1
      have hd' : d' + r + 1 = d := by omega
      have h1 := run_modSubLt v r d' t1 0
      rw [hd'] at h1
      have h2 := run_nextDiv1 (t1 + r) 0 (d' + 1) (0 + r + 1)
      rw [show d' + 1 + (0 + r + 1) = d + 1 by omega] at h2
      exact evalsTo_trans h1 h2
    · have hne : r ≠ d := by
        intro heq
        subst heq
        exact hnd dvd_rfl
      let r'' := r - d - 1
      have hr'' : (r'' + 1) + d = r := by omega
      have hsub := run_modSubGe v d (r'' + 1) t1 0
      rw [hr''] at hsub
      have hcont : verTM.step
          (verCfg (some lModStep) (if d = 0 then v else 1) [] [] [] (r'' + 1) 0 (t1 + d) (0 + d)) =
          some (verCfg (some lRefillDiv) 1 [] [] [] (r'' + 1) 0 (t1 + d) (0 + d)) := by
        change some (TM2.Cfg.mk (some lRefillDiv) (1 : Fin 3) _) = some _
        congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
      have href := run_refillDiv (r'' + 1) (t1 + d) 1 0 (0 + d)
      rw [show 0 + (0 + d) = d by omega] at href
      have hnd' : ¬ d ∣ r'' + 1 := by
        intro hdvd'
        exact hnd (hr'' ▸ dvd_add hdvd' dvd_rfl)
      have hrec := ih (r'' + 1) (by omega) (t1 + d) (by omega) hnd' 0
      rw [show t1 + d + (r'' + 1) = t1 + r by omega] at hrec
      exact evalsTo_trans hsub (evalsTo_step_trans hcont (evalsTo_trans href hrec))

private def run_outerLoop (n : ℕ) : ∀ (gap d : ℕ), 2 ≤ d → d + gap = n →
    (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → ∀ (v : Fin 3),
    EvalsTo verTM.step (verCfg (some lCmpLoop) v [] [] [] n d 0 0)
      (some (verCfg none 0 [] [decide n.Prime] [] 0 0 0 0))
  | 0, d, hd, hgap, hprev, v => by
    have hdn : d = n := by omega
    have hprime : n.Prime := by
      rw [Nat.prime_def_lt]
      refine ⟨by omega, fun m hmlt hmdvd => ?_⟩
      by_cases hm2 : 2 ≤ m
      · exact False.elim (hprev m hm2 (by omega) hmdvd)
      · cases m with
        | zero =>
          simp only [zero_dvd_iff] at hmdvd
          omega
        | succ m' =>
          omega
    have hsub := run_cmpStep v d 0 0 0
    have h0dn : 0 + d = n := by omega
    rw [h0dn] at hsub
    have hfin : verTM.step
        (verCfg (some lCmpLoop) (if d = 0 then v else 1) [] [] [] 0 0 n n) =
        some (verCfg (some lDrainNum) 0 [] [true] [] 0 0 n n) := by
      change some (TM2.Cfg.mk (some lDrainNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have hdec : decide n.Prime = true := decide_eq_true hprime
    rw [hdec]
    exact evalsTo_trans hsub
      (evalsTo_step_trans hfin (run_drainNum [true] 0 n n 0 0))
  | gap + 1, d, hd, hgap, hprev, v => by
    have hsub := run_cmpStep v d (gap + 1) 0 0
    rw [show gap + 1 + d = n by omega] at hsub
    have hcont : verTM.step
        (verCfg (some lCmpLoop) (if d = 0 then v else 1) [] [] [] (gap + 1) 0 (0 + d) (0 + d)) =
        some (verCfg (some lRefillDiv) 1 [] [] [] (gap + 1) 0 (0 + d) (0 + d)) := by
      change some (TM2.Cfg.mk (some lRefillDiv) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    have href := run_refillDiv (gap + 1) (0 + d) 1 0 (0 + d)
    rw [show 0 + (0 + d) = d by omega] at href
    by_cases hdvd : d ∣ n
    · have hnotp : ¬ n.Prime := by
        intro hp
        have h1 := (Nat.prime_def_lt.mp hp).2 d (by omega) hdvd
        omega
      have hdec : decide n.Prime = false := decide_eq_false hnotp
      rw [hdec]
      have hdvd' : d ∣ gap + 1 := by
        have hadd : (gap + 1) + d = n := by omega
        exact (Nat.dvd_add_left dvd_rfl).mp (hadd.symm ▸ hdvd)
      exact evalsTo_trans hsub (evalsTo_step_trans hcont (evalsTo_trans href
        (run_modLoop_dvd d (by omega) (gap + 1) (0 + d) (by omega) hdvd' 0)))
    · have hnd' : ¬ d ∣ gap + 1 := by
        intro hdiv
        have hadd : (gap + 1) + d = n := by omega
        exact hdvd (hadd ▸ dvd_add hdiv dvd_rfl)
      have hmod := run_modLoop_ndvd d (by omega) (gap + 1) (0 + d) (by omega) hnd' 0
      rw [show 0 + d + (gap + 1) = n by omega] at hmod
      have hprev' : ∀ k, 2 ≤ k → k < d + 1 → ¬ k ∣ n := by
        intro k hk2 hklt
        by_cases hkd : k < d
        · exact hprev k hk2 hkd
        · have heq : k = d := by omega
          subst heq
          exact hdvd
      exact evalsTo_trans hsub (evalsTo_step_trans hcont (evalsTo_trans href (evalsTo_trans hmod
        (run_outerLoop n gap (d + 1) (by omega) (by omega) hprev' 0))))

private def run_checkSmall (v : Fin 3) : (n : ℕ) →
    EvalsTo verTM.step (verCfg (some lCheckSmall) v [] [] [] n 0 0 0)
      (some (verCfg none 0 [] [decide n.Prime] [] 0 0 0 0))
  | 0 => by
    have h1 : verTM.step (verCfg (some lCheckSmall) v [] [] [] 0 0 0 0) =
        some (verCfg (some lDrainNum) 0 [] [false] [] 0 0 0 0) := by
      change some (TM2.Cfg.mk (some lDrainNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    exact evalsTo_step_trans h1 (run_drainNum [false] 0 0 0 0 0)
  | 1 => by
    have h1 : verTM.step (verCfg (some lCheckSmall) v [] [] [] 1 0 0 0) =
        some (verCfg (some lDrainNum) 0 [] [false] [] 0 0 0 0) := by
      change some (TM2.Cfg.mk (some lDrainNum) (0 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    exact evalsTo_step_trans h1 (run_drainNum [false] 0 0 0 0 0)
  | n + 2 => by
    have h1 : verTM.step (verCfg (some lCheckSmall) v [] [] [] (n + 2) 0 0 0) =
        some (verCfg (some lCmpLoop) 1 [] [] [] (n + 2) 2 0 0) := by
      change some (TM2.Cfg.mk (some lCmpLoop) (1 : Fin 3) _) = some _
      congr 1; congr 1; funext (k : Fin 7); fin_cases k <;> rfl
    exact evalsTo_step_trans h1
      (run_outerLoop (n + 2) n 2 (by omega) (by omega) (fun k hk2 hklt => by omega) 1)

def ver_outputs (n : ℕ) (c : List Bool) :
    TM2Outputs verTM (n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ c.map Sum.inr)
      (some [decide n.Prime]) := by
  unfold TM2Outputs
  rw [ver_init_eq, Option.map_some, ver_halt_eq]
  have h1 := run_readBits c 0 n.bits []
  have hrev : n.bits.reverseAux [] = n.bits.reverse := rfl
  rw [hrev] at h1
  have h2 := run_bitsToNum 0 n.bits.reverse 0
  rw [foldBits_reverse_bits] at h2
  exact evalsTo_trans h1 (evalsTo_trans h2 (run_checkSmall 0 n))

def ver_outputs_aux (n : ℕ) (c : List Bool) :
    TM2Outputs verAux.tm
      ((n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ c.map Sum.inr).map verAux.inputAlphabet.invFun)
      (some ([decide n.Prime].map verAux.outputAlphabet.invFun)) := by
  change TM2Outputs verTM
    ((n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ c.map Sum.inr).map id)
    (some ([decide n.Prime].map id))
  rw [List.map_id, List.map_id]
  exact ver_outputs n c

end

end Conjectures.PrimeCertificateComplexity.SubmitFasterAlgorithmAux

theorem Conjectures.PrimeCertificateComplexity.SubmitFasterAlgorithm : (
by
  classical
  exact
    let Bits := List Bool
    let enc := fun (n : ℕ) (bits : Bits) =>
      n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ bits.map Sum.inr
    let output := fun o : Option Bits =>
      match o with
      | none => [false]
      | some b => true :: b
    let run := fun (m : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool)
        (n : ℕ) (bits result : Bits) (t : ℕ) =>
      ∃ h : Turing.TM2OutputsInTime m.tm ((enc n bits).map m.inputAlphabet.invFun)
        (some (result.map m.outputAlphabet.invFun)) t, h.steps=t
    ∃ (gen ver : Turing.TM2ComputableAux (Bool ⊕ Bool) Bool)
      (r budget : ℕ → ℕ) (emit : ℕ → Bits → Option Bits) (accept : ℕ → Bits → Bool)
      (g v : ℕ → Bits → ℕ) (G V : ℕ → ℝ),
      (∀ n c, run ver n c [accept n c] (v n c)) ∧
      (∀ n c, accept n c=true → n.Prime) ∧
      (∀ (p : ℕ), p.Prime →
        let Z := (Finset.univ : Finset (Fin (r p.size) → Bool))
        let yes := Z.filter (fun z => (emit p (List.ofFn z)).isSome)
        yes.Nonempty ∧
        (∀ z ∈ Z, run gen p (List.ofFn z) (output (emit p (List.ofFn z))) (g p (List.ofFn z))) ∧
        (∀ z ∈ Z, ∀ c, emit p (List.ofFn z)=some c →
          c.length ≤ budget p.size ∧ accept p c=true) ∧
        (Z.sum (fun z => ((g p (List.ofFn z) + r p.size : ℕ) : ℝ)))/yes.card ≤ G p.size) ∧
      (∀ n c, c.length ≤ budget n.size → (v n c : ℝ) ≤ V n.size) ∧
      (∀ (miller fastGen fastVer : ℕ → ℝ) (b₀ : ℕ),
        (∀ b ≥ b₀, G b < miller b ∧ G b < fastGen b ∧ V b < fastVer b) →
        (∀ (p : ℕ), p.Prime → b₀ ≤ p.size →
          let Z := (Finset.univ : Finset (Fin (r p.size) → Bool))
          let yes := Z.filter (fun z => (emit p (List.ofFn z)).isSome)
          let t := (Z.sum (fun z => ((g p (List.ofFn z) + r p.size : ℕ) : ℝ)))/yes.card
          t < miller p.size ∧ t < fastGen p.size) ∧
        ∀ n c, b₀ ≤ n.size → c.length ≤ budget n.size → (v n c : ℝ) < fastVer n.size)) := by
  classical
  open Conjectures.PrimeCertificateComplexity.SubmitFasterAlgorithmAux in
  let Bits := List Bool
  let enc : ℕ → Bits → List (Bool ⊕ Bool) := fun n bits =>
    n.bits.map (Sum.inl : Bool → Bool ⊕ Bool) ++ bits.map Sum.inr
  let r : ℕ → ℕ := fun _ => 0
  let budget : ℕ → ℕ := fun _ => 0
  let emit : ℕ → Bits → Option Bits := fun _ _ => some []
  let accept : ℕ → Bits → Bool := fun n _ => decide n.Prime
  let g : ℕ → Bits → ℕ := fun n bits => (gen_outputs_aux (enc n bits)).steps
  let v : ℕ → Bits → ℕ := fun n c => (ver_outputs_aux n c).steps
  let G : ℕ → ℝ := fun b => (((Finset.range (2 ^ b)).sup (fun n => g n []) : ℕ) : ℝ)
  let V : ℕ → ℝ := fun b => (((Finset.range (2 ^ b)).sup (fun n => v n []) : ℕ) : ℝ)
  have hVerRun : ∀ n c,
      ∃ h : Turing.TM2OutputsInTime verAux.tm ((enc n c).map verAux.inputAlphabet.invFun)
        (some ([accept n c].map verAux.outputAlphabet.invFun)) (v n c), h.steps = v n c := by
    intro n c
    exact ⟨⟨ver_outputs_aux n c, le_rfl⟩, rfl⟩
  have hSound : ∀ n c, accept n c = true → n.Prime := by
    intro n _ h
    exact of_decide_eq_true h
  have hPrimeSpec : ∀ p : ℕ, p.Prime →
      let Z := (Finset.univ : Finset (Fin (r p.size) → Bool))
      let yes := Z.filter (fun z => (emit p (List.ofFn z)).isSome)
      yes.Nonempty ∧
      (∀ z ∈ Z, ∃ h : Turing.TM2OutputsInTime genAux.tm
          ((enc p (List.ofFn z)).map genAux.inputAlphabet.invFun)
          (some ((match emit p (List.ofFn z) with | none => [false] | some b => true :: b).map
            genAux.outputAlphabet.invFun)) (g p (List.ofFn z)),
          h.steps = g p (List.ofFn z)) ∧
      (∀ z ∈ Z, ∀ c, emit p (List.ofFn z) = some c →
        c.length ≤ budget p.size ∧ accept p c = true) ∧
      (Z.sum (fun z => ((g p (List.ofFn z) + r p.size : ℕ) : ℝ))) / yes.card ≤ G p.size := by
    intro p hp
    dsimp only
    have hZ : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i
      exact Fin.elim0 i
    have hyes : (Finset.univ : Finset (Fin 0 → Bool)).filter
        (fun z => (emit p (List.ofFn z)).isSome) = {Fin.elim0} := by
      rw [hZ]
      simp [emit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hyes]
      exact Finset.singleton_nonempty _
    · intro z _
      exact ⟨⟨gen_outputs_aux (enc p (List.ofFn z)), le_rfl⟩, rfl⟩
    · intro z _ c hc
      have hc0 : c = [] := (Option.some.inj hc).symm
      subst hc0
      exact ⟨le_rfl, decide_eq_true hp⟩
    · rw [hyes, hZ]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one, r, add_zero,
        List.ofFn_zero]
      have hpMem : p ∈ Finset.range (2 ^ p.size) :=
        Finset.mem_range.mpr (Nat.lt_size_self p)
      have hle : g p [] ≤ (Finset.range (2 ^ p.size)).sup (fun n => g n []) :=
        Finset.le_sup (f := fun n => g n []) hpMem
      dsimp only [G]
      exact_mod_cast hle
  have hVerBound : ∀ n c, c.length ≤ budget n.size → (v n c : ℝ) ≤ V n.size := by
    intro n c hc
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hc)
    subst hc0
    have hnMem : n ∈ Finset.range (2 ^ n.size) :=
      Finset.mem_range.mpr (Nat.lt_size_self n)
    have hle : v n [] ≤ (Finset.range (2 ^ n.size)).sup (fun m => v m []) :=
      Finset.le_sup (f := fun m => v m []) hnMem
    dsimp only [V]
    exact_mod_cast hle
  refine ⟨genAux, verAux, r, budget, emit, accept, g, v, G, V,
    hVerRun, hSound, hPrimeSpec, hVerBound, ?_⟩
  intro miller fastGen fastVer b₀ hcmp
  refine ⟨?_, ?_⟩
  · intro p hp hb
    have hG := (hPrimeSpec p hp).2.2.2
    have hM := hcmp p.size hb
    exact ⟨lt_of_le_of_lt hG hM.1, lt_of_le_of_lt hG hM.2.1⟩
  · intro n c hb hc
    have hV := hVerBound n c hc
    have hM := hcmp n.size hb
    exact lt_of_le_of_lt hV hM.2.2
