import Conjectures.Erdos.Ms19VojtaProductCount.Arithmetic
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas
import Mathlib.Analysis.Complex.ExponentialBounds

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Arithmetic Transfer

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A : Fam C)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def semiringLaws [∀ c, CommSemiring (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.SemiringLaws A := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero)))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code10 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code11 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code12 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr Fam.nat A)) (Tag.atom 1000121000810001487) (fun c a k => a ^ k)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1))))
  let code13 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr Fam.nat A)) (Tag.atom 1000121000810001487) (fun c a k => a ^ k)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr Fam.nat A)) (Tag.atom 1000121000810001487) (fun c a k => a ^ k)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ)))))
  let code14 : Shallow.F (C := C) [] :=
    (Shallow.F.imp (Shallow.F.eq (A := A) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1))) Shallow.F.false)
  let code15 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)))))
  let code16 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code17 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1)))
  let code18 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code19 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?add_assoc)
      (Event.and (Shallow.transfer code1 ?add_comm)
      (Event.and (Shallow.transfer code2 ?add_zero)
      (Event.and (Shallow.transfer code3 ?zero_add)
      (Event.and (Shallow.transfer code4 ?mul_assoc)
      (Event.and (Shallow.transfer code5 ?mul_comm)
      (Event.and (Shallow.transfer code6 ?mul_one)
      (Event.and (Shallow.transfer code7 ?one_mul)
      (Event.and (Shallow.transfer code8 ?mul_zero)
      (Event.and (Shallow.transfer code9 ?zero_mul)
      (Event.and (Shallow.transfer code10 ?mul_add)
      (Event.and (Shallow.transfer code11 ?add_mul)
      (Event.and (Shallow.transfer code12 ?pow_zero)
      (Event.and (Shallow.transfer code13 ?pow_succ)
      (Event.and (Shallow.transfer code14 ?zero_ne_one)
      (Event.and (Shallow.transfer code15 ?ofNat_injective)
      (Event.and (Shallow.transfer code16 ?ofNat_zero)
      (Event.and (Shallow.transfer code17 ?ofNat_one)
      (Event.and (Shallow.transfer code18 ?ofNat_add)
      (Shallow.transfer code19 ?ofNat_mul)))))))))))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9,ht10,ht11,ht12,ht13,ht14,ht15,ht16,ht17,ht18,ht19⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
    · exact @ht8
    · exact @ht9
    · exact @ht10
    · exact @ht11
    · exact @ht12
    · exact @ht13
    · exact @ht14
    · exact @ht15
    · exact @ht16
    · exact @ht17
    · exact @ht18
    · exact @ht19
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, code12, code13, code14, code15, code16, code17, code18, code19, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact add_assoc
  · exact add_comm
  · exact add_zero
  · exact zero_add
  · exact mul_assoc
  · exact mul_comm
  · exact mul_one
  · exact one_mul
  · exact mul_zero
  · exact zero_mul
  · exact mul_add
  · exact add_mul
  · exact pow_zero
  · exact pow_succ
  · exact zero_ne_one
  · exact Nat.cast_injective
  · exact Nat.cast_zero
  · exact Nat.cast_one
  · exact Nat.cast_add
  · exact Nat.cast_mul

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def ringLaws [∀ c, CommRing (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.RingLaws A := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr A A) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr A A) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.all (A := Fam.int) (Shallow.F.imp (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.int) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.fn Fam.int (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.fn Fam.int (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1)))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.all (A := Fam.int) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.int)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.all (A := Fam.int) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.int)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.int) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?neg_add_cancel)
      (Event.and (Shallow.transfer code1 ?sub_eq)
      (Event.and (Shallow.transfer code2 ?ofInt_injective)
      (Event.and (Shallow.transfer code3 ?ofInt_zero)
      (Event.and (Shallow.transfer code4 ?ofInt_one)
      (Event.and (Shallow.transfer code5 ?ofInt_add)
      (Event.and (Shallow.transfer code6 ?ofInt_mul)
      (Event.and (Shallow.transfer code7 ?ofInt_ofNat)
      ((semiringLaws A)))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,he0⟩ := allEvents
    have := he0
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact neg_add_cancel
  · exact sub_eq_add_neg
  · exact Int.cast_injective
  · exact Int.cast_zero
  · exact Int.cast_one
  · exact Int.cast_add
  · exact Int.cast_mul
  · exact Int.cast_natCast

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def fieldLaws [∀ c, Field (A c)] [∀ c, CharZero (A c)] :
    Event fun M : ManySortedModel C => M.FieldLaws A := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := A) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr A A) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr A A) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.var Shallow.V.zero))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr A A) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.fn Fam.rat (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1)))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.all (A := Fam.rat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.all (A := Fam.rat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.rat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat A) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.rat) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int A) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?mul_inv)
      (Event.and (Shallow.transfer code1 ?div_eq)
      (Event.and (Shallow.transfer code2 ?inv_zero)
      (Event.and (Shallow.transfer code3 ?ofRat_zero)
      (Event.and (Shallow.transfer code4 ?ofRat_one)
      (Event.and (Shallow.transfer code5 ?ofRat_add)
      (Event.and (Shallow.transfer code6 ?ofRat_mul)
      (Event.and (Shallow.transfer code7 ?ofRat_ofNat)
      (Event.and (Shallow.transfer code8 ?ofRat_ofInt)
      ((ringLaws A))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,he0⟩ := allEvents
    have := he0
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
    · exact @ht8
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact fun x => mul_inv_cancel₀
  · exact div_eq_mul_inv
  · exact inv_zero
  · exact Rat.cast_zero
  · exact Rat.cast_one
  · exact Rat.cast_add
  · exact Rat.cast_mul
  · exact Rat.cast_natCast
  · exact Rat.cast_intCast

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def orderLaws [∀ c, CommSemiring (A c)] [∀ c, LinearOrder (A c)]
    [∀ c, IsStrictOrderedRing (A c)] :
    Event fun M : ManySortedModel C => M.OrderLaws A := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.eq (A := A) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.or (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))) Shallow.F.false)))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000786001433) (fun c a b => min a b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000786001433) (fun c a b => min a b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ)))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1))))
  let code10 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))))
  let code11 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code12 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))
  let code13 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))))
  let code14 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat A) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?refl)
      (Event.and (Shallow.transfer code1 ?trans)
      (Event.and (Shallow.transfer code2 ?antisymm)
      (Event.and (Shallow.transfer code3 ?total)
      (Event.and (Shallow.transfer code4 ?lt)
      (Event.and (Shallow.transfer code5 ?min_yes)
      (Event.and (Shallow.transfer code6 ?min_no)
      (Event.and (Shallow.transfer code7 ?max_yes)
      (Event.and (Shallow.transfer code8 ?max_no)
      (Event.and (Shallow.transfer code9 ?zero_one)
      (Event.and (Shallow.transfer code10 ?add)
      (Event.and (Shallow.transfer code11 ?add_cancel)
      (Event.and (Shallow.transfer code12 ?mul_left)
      (Event.and (Shallow.transfer code13 ?mul_right)
      (Shallow.transfer code14 ?ofNat_le))))))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9,ht10,ht11,ht12,ht13,ht14⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
    · exact @ht8
    · exact @ht9
    · exact @ht10
    · exact @ht11
    · exact @ht12
    · exact @ht13
    · exact @ht14
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, code12, code13, code14, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact le_refl
  · exact fun _ _ _ => le_trans
  · exact fun _ _ => le_antisymm
  · exact le_total
  · exact fun _ _ => lt_iff_le_not_ge
  · exact fun _ _ => min_eq_left
  · exact fun _ _ h => min_eq_right (le_of_not_ge h)
  · exact fun _ _ => max_eq_right
  · exact fun _ _ h => max_eq_left (le_of_not_ge h)
  · exact zero_le_one
  · exact fun _ _ _ h => add_le_add_left h _
  · exact fun _ _ _ => le_of_add_le_add_left
  · exact fun _ _ _ h h' => mul_lt_mul_of_pos_left h' h
  · exact fun _ _ _ => mul_lt_mul_of_pos_right
  · exact fun {_ _} => Nat.cast_le

variable (C)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def logLaws : Event fun M : ManySortedModel C => M.LogLaws := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1)))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero)))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero)))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))))))
  let code10 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))))))
  let code11 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero)))))
  let code12 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))
  let code13 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.nat Fam.real)) (Tag.atom 1000121000810001487) (fun c a k => a ^ k)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero.succ))))))
  let code14 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))))))
  let code15 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))))
  let code16 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))))))
  let code17 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))))))
  let code18 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1)))))))
  let code19 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?log_zero)
      (Event.and (Shallow.transfer code1 ?log_one)
      (Event.and (Shallow.transfer code2 ?exp_zero)
      (Event.and (Shallow.transfer code3 ?exp_pos)
      (Event.and (Shallow.transfer code4 ?log_exp)
      (Event.and (Shallow.transfer code5 ?exp_log)
      (Event.and (Shallow.transfer code6 ?exp_add)
      (Event.and (Shallow.transfer code7 ?exp_neg)
      (Event.and (Shallow.transfer code8 ?exp_le_exp)
      (Event.and (Shallow.transfer code9 ?log_mul)
      (Event.and (Shallow.transfer code10 ?log_div)
      (Event.and (Shallow.transfer code11 ?log_inv)
      (Event.and (Shallow.transfer code12 ?log_neg_eq_log)
      (Event.and (Shallow.transfer code13 ?log_pow')
      (Event.and (Shallow.transfer code14 ?log_le_log)
      (Event.and (Shallow.transfer code15 ?log_nonneg)
      (Event.and (Shallow.transfer code16 ?log_pos)
      (Event.and (Shallow.transfer code17 ?log_nonpos)
      (Event.and (Shallow.transfer code18 ?log_le_sub_one_of_pos)
      (Shallow.transfer code19 ?exp_one_lt_three)))))))))))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9,ht10,ht11,ht12,ht13,ht14,ht15,ht16,ht17,ht18,ht19⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
    · exact @ht8
    · exact @ht9
    · exact @ht10
    · exact @ht11
    · exact @ht12
    · exact @ht13
    · exact @ht14
    · exact @ht15
    · exact @ht16
    · exact @ht17
    · exact @ht18
    · exact @ht19
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, code12, code13, code14, code15, code16, code17, code18, code19, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact Real.log_zero
  · exact Real.log_one
  · exact Real.exp_zero
  · exact Real.exp_pos
  · exact Real.log_exp
  · exact @Real.exp_log
  · exact Real.exp_add
  · exact Real.exp_neg
  · exact fun {_ _} => Real.exp_le_exp
  · exact @Real.log_mul
  · exact @Real.log_div
  · exact Real.log_inv
  · exact Real.log_neg_eq_log
  · exact Real.log_pow
  · exact @Real.log_le_log
  · exact @Real.log_nonneg
  · exact @Real.log_pos
  · exact @Real.log_nonpos
  · exact @Real.log_le_sub_one_of_pos
  · exact Real.exp_one_lt_three

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def basic : Event fun M : ManySortedModel C => M.Basic := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.ex (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1))))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.eq (A := Fam.int) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.int) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.eq (A := Fam.rat) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.int) (Shallow.F.all (A := Fam.int) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.all (A := Fam.rat) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?succ_eq)
      (Event.and (Shallow.transfer code1 ?n_nonneg)
      (Event.and (Shallow.transfer code2 ?n_add)
      (Event.and (Shallow.transfer code3 ?n_sub)
      (Event.and (Shallow.transfer code4 ?n_discrete)
      (Event.and (Shallow.transfer code5 ?ofNat_self)
      (Event.and (Shallow.transfer code6 ?ofInt_self)
      (Event.and (Shallow.transfer code7 ?ofRat_self)
      (Event.and (Shallow.transfer code8 ?ofInt_le)
      (Event.and (Shallow.transfer code9 ?ofRat_le)
      (Event.and ((logLaws C))
      (Event.and ((semiringLaws .nat))
      (Event.and ((orderLaws .nat))
      (Event.and ((ringLaws .int))
      (Event.and ((orderLaws .int))
      (Event.and ((fieldLaws .rat))
      (Event.and ((orderLaws .rat))
      (Event.and ((fieldLaws .real))
      ((orderLaws .real)))))))))))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9,he0,he1,he2,he3,he4,he5,he6,he7,he8⟩ := allEvents
    have := he0
    constructor
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
    · exact @ht7
    · exact @ht8
    · exact @ht9
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact Nat.succ_eq_add_one
  · exact Nat.zero_le
  · exact fun _ _ => exists_add_of_le
  · exact fun _ _ _ => tsub_le_iff_right
  · exact fun _ _ => Nat.lt_succ_iff
  · exact Nat.cast_id
  · exact fun _ => Int.cast_id
  · exact Rat.cast_id
  · exact fun {_ _} => Int.cast_le
  · exact fun {_ _} => Rat.cast_le

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
