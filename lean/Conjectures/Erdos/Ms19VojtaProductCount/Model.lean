import Conjectures.Erdos.Ms19VojtaProductCount.Contexts
import Conjectures.Erdos.Ms19VojtaProductCount.QuotationTransfer
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_SearchCorrectness

/-!
A finite list of first order laws. The paired polynomial test is only
specified by its closure properties and its zero test. All new symbols
refer to standard data in the same context.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open ManySortedModel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def F : Fam Context where
  tag := .atom 7201901
  ty c := c.K
  nonempty _ := ⟨0⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance fieldF (c : Context) : Field (F c) := c.fieldK
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
instance nfF (c : Context) : NumberField (F c) := c.nfK

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
abbrev SeqF : Fam Context := Fam.arr .nat F

variable (M : ManySortedModel Context)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def point : M.ty SeqF := M.fn SeqF (.atom 7201902) (fun c => c.x)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def budget : M.Cost F := M.fn F.cost (.atom 7201903) (fun c => c.q)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def sumH (m : M.N) : M.R :=
  M.fn (Fam.arr .nat .real) (.atom 7201904) total m

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def rep (m d : M.N) (y : M.ty SeqF) (u v : M.ty F) : Prop :=
  M.fn (Fam.arr .nat (Fam.arr .nat (Fam.arr SeqF (Fam.arr F (Fam.arr F .prop)))))
    (.atom 7201905) (fun c => pairTest c.x) m d y u v

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def bad (m D d : M.N) : Prop :=
  M.fn (Fam.arr (.quote (ℕ × ℕ)) (Fam.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) violates (M.pair m D) d

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
structure Laws : Prop where
  empty : ∃ _ : M.ty SeqF, True
  update : ∀ (y : M.ty SeqF) (i : M.N) (a : M.ty F),
    ∃ z : M.ty SeqF, z i = a ∧ ∀ j, j ≠ i → z j = y j
  unitZero : ∀ m y, rep M m 0 y 0 0
  unitOne : ∀ m y, rep M m 0 y 1 1
  generator : ∀ m y i, i < m → rep M m 0 y (point M i) (y i)
  mono : ∀ m d e y u v, d ≤ e → rep M m d y u v → rep M m e y u v
  sub : ∀ m d y u v w z, rep M m d y u v → rep M m d y w z →
    rep M m (d+1) y (u-w) (v-z)
  mul : ∀ m d y u v w z, rep M m d y u v → rep M m d y w z →
    rep M m (d+1) y (u*w) (v*z)
  sumZero : sumH M 0 = 0
  sumStep : ∀ i, sumH M (i+1) = sumH M i + M.height (point M i)
  down : ∀ m D d e, d ≤ e → bad M m D e → bad M m D d
  extract : ∀ m D d, bad M m D d →
    M.degree F ≤ D ∧ 0 ≤ budget M ∧
    (∀ i, i < m → point M i ≠ 0 ∧ point M i ≠ 1 ∧
      M.hit (point M i) ≤ budget M ∧ M.hit (point M i - 1) ≤ budget M) ∧
    (∀ y v, rep M m d y 0 v → v = 0) ∧
    2 * (M.disc F + M.mean (budget M) + M.ofNat d) < sumH M m

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def laws : Event fun M : ManySortedModel Context => Laws M := by
  let code0 : Shallow.F (C := Context) [] :=
    (Shallow.F.ex (A := SeqF) Shallow.F.true)
  let code1 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := SeqF) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := F) (Shallow.F.ex (A := SeqF) (Shallow.F.and (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.var Shallow.V.zero) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) Shallow.F.false) (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ) (Shallow.T.var Shallow.V.zero))))))))))
  let code2 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))))))
  let code3 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn F (Tag.atom 1000120000803001457) (fun c => 1))))))
  let code4 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))))))))
  let code5 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))))))
  let code6 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))))))
  let code7 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := SeqF) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.all (A := F) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))))))
  let code8 : Shallow.F (C := Context) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code9 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr F Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero))))))
  let code10 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero.succ)))))))))
  let code11 : Shallow.F (C := Context) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.quote (ℕ × ℕ)) (Fam.arr (Fam.quote ℕ) Fam.prop)) (Tag.atom 47447483829904575266484193) violates) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.nat.prod Fam.nat))) (Tag.atom 386767332011054140219595653) (fun x => Prod.mk)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join F.tag) (fun c => Module.finrank ℚ (F.ty c)))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost (Fam.arr F.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn F.cost (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q)))) (Shallow.F.and (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := F) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn F (Tag.atom 1000120000803001457) (fun c => 1))) Shallow.F.false) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost (Fam.arr F.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr F F.cost) (Tag.atom 296444440859430769929256210) (fun x => Transfer.StandardArithmetic.hit)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q)))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost (Fam.arr F.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr F F.cost) (Tag.atom 296444440859430769929256210) (fun x => Transfer.StandardArithmetic.hit)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr F (Fam.arr F F)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.app (Shallow.T.fn SeqF (Tag.atom 7201902) (fun c => c.x)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn F (Tag.atom 1000120000803001457) (fun c => 1))))) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q))))))))) (Shallow.F.and (Shallow.F.all (A := SeqF) (Shallow.F.all (A := F) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat (Fam.arr SeqF (Fam.arr F (Fam.arr F Fam.prop))))) (Tag.atom 7201905) (fun c => pairTest c.x)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := F) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn F (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.fn Fam.real ((Tag.atom 161775216832586434758261055).join F.tag) (fun c => Real.log |↑(NumberField.discr (F.ty c))| / ↑(Module.finrank ℚ (F.ty c))))) (Shallow.T.app (Shallow.T.fn (Fam.arr F.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => Transfer.StandardArithmetic.mean)) (Shallow.T.fn F.cost (Tag.atom 7201903) (fun c => c.q))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 7201904) total) (Shallow.T.var Shallow.V.zero.succ.succ))))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?empty)
      (Event.and (Shallow.transfer code1 ?update)
      (Event.and (Shallow.transfer code2 ?unitZero)
      (Event.and (Shallow.transfer code3 ?unitOne)
      (Event.and (Shallow.transfer code4 ?generator)
      (Event.and (Shallow.transfer code5 ?mono)
      (Event.and (Shallow.transfer code6 ?sub)
      (Event.and (Shallow.transfer code7 ?mul)
      (Event.and (Shallow.transfer code8 ?sumZero)
      (Event.and (Shallow.transfer code9 ?sumStep)
      (Event.and (Shallow.transfer code10 ?down)
      (Shallow.transfer code11 ?extract)))))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9,ht10,ht11⟩ := allEvents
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
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact ⟨fun _ => 0,trivial⟩
  · intro y i a
    exact ⟨Function.update y i a, Function.update_self _ _ _,
      fun j h => Function.update_of_ne h _ _⟩
  · exact fun m y => pair_start_zero c.x y m
  · exact fun m y => pair_start_one c.x y m
  · exact fun _ y i h => pair_start_val c.x y i h
  · exact fun _ _ _ _ _ _ h ht => pair_mono h ht
  · exact fun _ _ _ _ _ _ _ h h' => pair_sub h h'
  · exact fun _ _ _ _ _ _ _ h h' => pair_mul h h'
  · exact total_zero c
  · exact total_succ c
  · exact fun m D => violates_anti c (m,D)
  · exact fun _ _ _ h => h

end OAI.NumberTheory.EffectiveVojta.Product

end
