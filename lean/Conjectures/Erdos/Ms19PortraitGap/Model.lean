import Conjectures.Erdos.Ms19PortraitGap.Standard
import Conjectures.Erdos.Ms19VojtaProductCount.Model

/-!
The inputs are three standard natural numbers. A symbol names the
parameter of the sequence in each standard context. The laws constrain
only counterexamples and hold in all standard contexts.
-/

noncomputable section

namespace Portrait
open OAI.NumberTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point)
open OAI.NumberTheory.EffectiveVojta.ManySortedModel


variable (M : ManySortedModel Context)

def par : M.ty F := M.fn F (.atom 7201941) parameter

def bad (D m n d : M.N) : Prop :=
  M.fn (Fam.arr (.quote (ℕ × ℕ × ℕ)) (Fam.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) violates (M.pair D (M.pair m n)) d

structure Laws : Prop where
  down : ∀ D m n d e, d ≤ e → bad M D m n e → bad M D m n d
  extract : ∀ D m n d, bad M D m n d →
    M.degree F ≤ D ∧
    (0 < D ∧ 0 < n ∧ (D+D+1+1 ≤ n ∨
      (D+D+1+1+1 ≤ m+n ∧ (n = 1+1 → D+D+1+1+1+1 ≤ m+n)))) ∧
    (∀ i : M.N, point M (i+1) = point M i * point M i + par M) ∧
    point M (m+n) = point M m ∧
    (∀ i j : M.N, i < m+n → j < m+n → point M i = point M j → i = j) ∧
    M.ofNat d < M.height (par M) ∧
    M.ofNat d * (M.disc F + M.height (par M)) <
      M.height (par M) + M.ofNat d * (M.ofNat D * M.height (par M))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def laws : Event fun M : ManySortedModel Context => Laws M := by
  let code0 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all
      (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434)
      (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))
      (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ
      × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr (Fam.nat.prod Fam.nat) (Fam.nat.prod
      (Fam.nat.prod Fam.nat)))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var
      Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat
      (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk))
      (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))))
      (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      (Fam.quote (ℕ × ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193)
      violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr (Fam.nat.prod Fam.nat)
      (Fam.nat.prod (Fam.nat.prod Fam.nat)))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk))
      (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun
      x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var
      Shallow.V.zero.succ.succ)))) (Shallow.T.var Shallow.V.zero.succ))))))))))
  let code1 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all
      (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      (Fam.quote (ℕ × ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193)
      violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr (Fam.nat.prod Fam.nat)
      (Fam.nat.prod (Fam.nat.prod Fam.nat)))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk))
      (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x =>
      Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))))
      (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app
      (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤
      b)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join F.tag) (fun c => Module.finrank
      ℚ (F.ty c)))) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.and (Shallow.F.and
      (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.nat (Tag.atom
      1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ.succ.succ)))
      (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr
      Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.nat (Tag.atom
      1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.or
      (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b))
      (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var
      Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.fn Fam.nat
      (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457)
      (fun c => 1)))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434)
      (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app
      (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b =>
      a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat))
      (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b))
      (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)))
      (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.fn Fam.nat (Tag.atom
      1000120000803001457) (fun c => 1)))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c =>
      1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat))
      (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ))
      (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var
      Shallow.V.zero.succ) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.fn Fam.nat (Tag.atom
      1000120000803001457) (fun c => 1))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c =>
      1)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b))
      (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var
      Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.fn Fam.nat
      (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457)
      (fun c => 1)))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.fn
      Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b))
      (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))))))))) (Shallow.F.and
      (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom
      7201902) (fun c => c.x)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero))
      (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app
      (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000106000709001300) (fun c a b => a + b))
      (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000118000798001467)
      (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x))
      (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x))
      (Shallow.T.var Shallow.V.zero)))) (Shallow.T.fn F (Tag.atom 7201941) parameter)))) (Shallow.F.and
      (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x))
      (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var
      Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x))
      (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.and (Shallow.F.all (A := Fam.nat) (Shallow.F.all
      (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var
      Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var
      Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)))) (Shallow.F.imp
      (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat
      Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero))
      (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))
      (Shallow.T.var Shallow.V.zero.succ.succ.succ)))) (Shallow.F.imp (Shallow.F.eq (A := F) (Shallow.T.app
      (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero.succ))
      (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)))
      (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)))))))
      (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr
      Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.fn
      (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var
      Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr F Fam.real) (Tag.atom
      595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.fn F (Tag.atom 7201941)
      parameter)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr
      Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app
      (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b
      => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom
      489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom
      1000106000709001300) (fun c a b => a + b)) (Shallow.T.fn Fam.real ((Tag.atom
      161775216832586434758261055).join F.tag) (fun c => Real.log |↑(NumberField.discr (F.ty c))| /
      ↑(Module.finrank ℚ (F.ty c))))) (Shallow.T.app (Shallow.T.fn (Fam.arr F Fam.real) (Tag.atom
      595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.fn F (Tag.atom 7201941)
      parameter))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real
      Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr
      F Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height))
      (Shallow.T.fn F (Tag.atom 7201941) parameter))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b))
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c
      n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr
      Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b))
      (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c
      n => ↑n)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr F
      Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.fn
      F (Tag.atom 7201941) parameter))))))))))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?down)
    (Shallow.transfer code1 ?extract)) ?package
  case package =>
    intro A h
    exact ⟨h.1,h.2⟩
  all_goals dsimp only [code0,code1,Shallow.pred,Shallow.F.all,Shallow.F.eq,
    Shallow.F.truth,Shallow.F.imp,Shallow.F.and,Shallow.F.or,Shallow.T.app,
    Shallow.T.var,Shallow.T.fn,Shallow.V.zero,Shallow.V.succ,std,Fam.arr,Fam.nat,
    Fam.real,Fam.prop]
  all_goals intro c
  · exact fun D m n => violates_anti c (D,m,n)
  · exact fun _ _ _ _ h => h

end Portrait
end
