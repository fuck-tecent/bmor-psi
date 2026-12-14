import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_Quotation
import Conjectures.Erdos.Ms19VojtaProductCount.TupleTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.ArithmeticTransfer
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Quotation Transfer

section
noncomputable section

open Encodable

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

variable {C : Type u} (α β : Type) [Primcodable α] [Primcodable β]
  [Nonempty α] [Nonempty β] [Named α] [Named β]

variable {α} in

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def codeNat (M : ManySortedModel C) (a : M.ty (.quote α)) : M.N :=
  M.fn (Fam.arr (.quote α) .nat) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 374487141145467296753783854)) (fun _ => encode) a

variable (C) in

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
class ValidCode where
  code_quote : Event fun M : ManySortedModel C =>
    ∀ x : α, M.codeNat (M.quote x) = M.raw (encode x)

variable {α} in

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
structure QuoteMatch (M : ManySortedModel C) (x : α) (a : M.ty (.quote α)) : Prop where
  eq : M.quote x = a
  code : M.codeNat (M.quote x) = M.raw (encode x)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_of_code : Event fun M : ManySortedModel C =>
    ∀ (x : α) a, M.codeNat a = M.raw (encode x) → M.QuoteMatch x a := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (Fam.quote α)) (Shallow.F.eq (A := (Fam.quote α)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote α)) (Tag.atom 148945656626621017657399521) (fun x => decodeD α)) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote α) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)))
  refine Event.mono (Shallow.transfer code0 ?std0) ?package
  case package =>
    intro M ht0
    intro x a h
    have ha : M.quote x = a := by
      rw [quote_eq, ← h]
      exact @ht0 (a)
    exact ⟨ha, ha.symm ▸ h⟩
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ => decodeD_encode _

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_nat : Event fun M : ManySortedModel C =>
    ∀ n : ℕ, M.QuoteMatch n (n : M.N) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote ℕ) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      ((quoteMatch_of_code ℕ))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,he0⟩ := allEvents
    intro n
    apply he0
    rw [encode_nat]
    exact @ht0 ((M.raw n))
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ => rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance : ValidCode C ℕ :=
  ⟨quoteMatch_nat.mono fun _ h n => (h n).code⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_nat : Event fun M : ManySortedModel C => ∀ n : ℕ, M.quote n = (n : M.N) :=
  quoteMatch_nat.mono fun _ h n => (h n).eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_int : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] (z : ℤ), M.QuoteMatch z (z : M.Z) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote ℤ) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote ℤ) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.int) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.int)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      ((quoteMatch_of_code ℤ)))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,he0⟩ := allEvents
    intro _ z
    apply he0
    rw [M.raw_eq]
    cases z with
    | ofNat n =>
      change M.codeNat (α := ℤ) ((n : ℤ) : M.Z) = ((2 * n : ℕ) : M.N)
      rw [Int.cast_natCast, Nat.cast_mul]
      exact @ht0 ((M.raw n))
    | negSucc n =>
      change M.codeNat (α := ℤ) ((Int.negSucc n : ℤ) : M.Z) = ((2 * n + 1 : ℕ) : M.N)
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      exact @ht1 ((M.raw n))
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ => rfl
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ => rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance : ValidCode C ℤ where
  code_quote := ((basic C).and quoteMatch_int).mono fun _ h z => (@h.2 h.1 z).code

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_int : Event fun M : ManySortedModel C => ∀ [M.Basic] (z : ℤ), M.quote z = (z : M.Z) :=
  quoteMatch_int.mono fun _ h _ z => (h z).eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_bool : Event fun M : ManySortedModel C =>
    M.QuoteMatch true M.boolTrue ∧ M.QuoteMatch false M.boolFalse := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote Bool) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.fn (Fam.quote Bool) (Tag.atom 392888126149290850255345296) (fun x => true))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote Bool) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.fn (Fam.quote Bool) (Tag.atom 546725365303224334299325551) (fun x => false))) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))
  refine Event.mono (Event.and (Shallow.transfer code0 ?left)
      (Event.and (Shallow.transfer code1 ?right)
      ((quoteMatch_of_code Bool)))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,he0⟩ := allEvents
    constructor <;> apply he0
    · exact @ht0
    · exact @ht1
  all_goals dsimp only [code0, code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals exact fun _ => rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance : ValidCode C Bool where
  code_quote := quoteMatch_bool.mono fun _ h =>
    fun | true => h.1.code | false => h.2.code

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_true : Event fun M : ManySortedModel C => M.quote true = M.boolTrue :=
  quoteMatch_bool.mono fun _ h => h.1.eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_false : Event fun M : ManySortedModel C => M.quote false = M.boolFalse :=
  quoteMatch_bool.mono fun _ h => h.2.eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def raw_pair : Event fun M : ManySortedModel C =>
    ∀ x y, M.raw (Nat.pair x y) = M.fn (Fam.arr .nat (Fam.arr .nat .nat))
      ((OAI.NumberTheory.EffectiveVojta.Tag.atom 488038657559679326673393782)) (fun _ => Nat.pair) (M.raw x) (M.raw y) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 488038657559679326673393782) (fun x => Nat.pair)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) Shallow.F.false) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 488038657559679326673393782) (fun x => Nat.pair)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      ((basic C)))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,he0⟩ := allEvents
    have := he0
    intro x y
    rw [M.raw_eq, M.raw_eq, M.raw_eq, Nat.pair]
    split_ifs with h
    · rw [Nat.cast_add, Nat.cast_mul]
      have h' : (x : M.N) < y := Nat.cast_lt.mpr h
      revert h'
      exact @ht0 ((M.raw x)) ((M.raw y))
    · rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      have h' : ¬ (x : M.N) < y := Nat.cast_lt.not.mpr h
      revert h'
      exact @ht1 ((M.raw x)) ((M.raw y))
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intros
    rw [Nat.pair, ite_eq_right ‹_›]
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intros
    rw [Nat.pair, ite_eq_left ‹_›]

variable [ValidCode C α] [ValidCode C β]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.QuoteMatch (x, y) (M.pair (M.quote x) (M.quote y)) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (α × β)) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote α) (Fam.arr (Fam.quote β) ((Fam.quote α).prod (Fam.quote β)))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote α)) (Tag.atom 148945656626621017657399521) (fun x => decodeD α)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote β)) (Tag.atom 148945656626621017657399521) (fun x => decodeD β)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 488038657559679326673393782) (fun x => Nat.pair)) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote α) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote α)) (Tag.atom 148945656626621017657399521) (fun x => decodeD α)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote β) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote β)) (Tag.atom 148945656626621017657399521) (fun x => decodeD β)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and ((quoteMatch_of_code (α × β)))
      (Event.and (raw_pair)
      (Event.and ((ValidCode.code_quote (α := α)))
      ((ValidCode.code_quote (α := β))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,he0,he1,he2,he3⟩ := allEvents
    intro x y
    apply he0
    rw [encode_prod_val, he1, ← he2 x,
      ← he3 y]
    exact @ht0 ((M.raw (encode x))) ((M.raw (encode y)))
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ => encode_prod_val _ _

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance : ValidCode C (α × β) where
  code_quote := (quoteMatch_prod α β).mono fun _ h p => (h p.1 p.2).code

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_prod : Event fun M : ManySortedModel C =>
    ∀ (x : α) (y : β), M.quote (x, y) = M.pair (M.quote x) (M.quote y) :=
  (quoteMatch_prod α β).mono fun _ h x y => (h x y).eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quoteMatch_list : Event fun M : ManySortedModel C =>
    ∀ l : List α, M.QuoteMatch l (M.list (l.map M.quote)) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (List α)) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.fn ((Fam.quote α).list) (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (List α)) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote α) (Fam.arr ((Fam.quote α).list) ((Fam.quote α).list))) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote α)) (Tag.atom 148945656626621017657399521) (fun x => decodeD α)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote (List α))) (Tag.atom 148945656626621017657399521) (fun x => decodeD (List α))) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 488038657559679326673393782) (fun x => Nat.pair)) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote α) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote α)) (Tag.atom 148945656626621017657399521) (fun x => decodeD α)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (List α)) Fam.nat) (Tag.atom 374487141145467296753783854) (fun x => encode)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.quote (List α))) (Tag.atom 148945656626621017657399521) (fun x => decodeD (List α))) (Shallow.T.var Shallow.V.zero))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      (Event.and ((quoteMatch_of_code (List α)))
      (Event.and ((quoteMatch_of_code (List α)))
      (Event.and (raw_pair)
      ((ValidCode.code_quote (α := α)))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,he0,he1,he2,he3⟩ := allEvents
    intro l
    induction l with
    | nil =>
      apply he0
      rw [List.map_nil, list_nil, encode_list_nil]
      exact @ht0
    | cons x l ih =>
      apply he1
      rw [List.map_cons, list_cons, ← ih.eq, encode_list_cons, M.raw_succ,
        he2, ← he3 x, ← ih.code]
      exact @ht1 ((M.raw (encode x))) ((M.raw (encode l)))
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ => encode_list_cons _ _
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ => encode_list_nil

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance : ValidCode C (List α) where
  code_quote := (quoteMatch_list α).mono fun _ h l => (h l).code

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_list : Event fun M : ManySortedModel C =>
    ∀ l : List α, M.quote l = M.list (l.map M.quote) :=
  (quoteMatch_list α).mono fun _ h l => (h l).eq

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_nil : Event fun M : ManySortedModel C => M.quote ([] : List α) = M.lnil (A := .quote α) :=
  (quote_list α).mono fun M h => (h []).trans M.list_nil

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def quote_cons : Event fun M : ManySortedModel C =>
    ∀ (x : α) (l : List α), M.quote (x :: l) = M.lcons (M.quote x) (M.quote l) :=
  (quote_list α).mono fun _ h x l => by rw [h, h, List.map_cons, list_cons]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def mem_quote : Event fun M : ManySortedModel C =>
    ∀ (x : M.ty (.quote α)) (l : List α), M.lmem x (M.quote l) ↔ ∃ y ∈ l, x = M.quote y := by
  refine (Event.mp (mem_list (.quote α)) (Event.mp (quote_list α) (Event.of_forall ?_)))
  intro M hq hm
  intro x l
  rw [hq, hm, List.mem_map]
  simp only [eq_comm (a := x)]

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
