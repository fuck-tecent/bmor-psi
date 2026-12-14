import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaHerbrandGroundTerms
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open Herbrand

namespace HerbrandPrimitiveRecursion

private abbrev Row := List (Atom × Bool)

private def readRow (r : Row) (i : Atom) : Bool :=
  r.foldr (fun p b => if p.1 = i then p.2 else b) false

private theorem readRow_primrec : Primrec₂ readRow := by
  have step : Primrec₂ (fun (a : Row × Atom) (entry : (Atom × Bool) × Bool) =>
      if entry.1.1 = a.2 then entry.1.2 else entry.2) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const false) step

private def extend (i : Atom) (r : Row) : List Row :=
  [(i, false) :: r, (i, true) :: r]

private def rows (l : List Atom) : List Row :=
  l.foldr (fun i rs => rs.flatMap (extend i)) [[]]

private theorem extend_primrec : Primrec₂ extend := by
  unfold extend
  exact Primrec.list_cons.comp
    (Primrec.list_cons.comp (Primrec.pair Primrec.fst (.const false)) .snd)
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst (.const true)) .snd)
      (.const []))

private theorem rows_primrec : Primrec rows := by
  have step : Primrec₂ (fun (_ : List Atom) (entry : Atom × List Row) =>
      entry.2.flatMap (extend entry.1)) := by
    exact Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
      (extend_primrec.comp₂ (Primrec.fst.comp₂
        (Primrec.snd.comp₂ Primrec₂.left)) Primrec₂.right)
  exact Primrec.list_foldr Primrec.id (Primrec.const ([[]] : List Row)) step

private theorem options_rows (l : List Atom) : (rows l).map readRow = Test.options l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((rows l).flatMap (extend i)).map readRow =
      (Test.options l).flatMap fun t => [Test.setBit i t false, Test.setBit i t true]
    rw [← ih, List.map_flatMap, List.flatMap_map]
    apply congrArg (fun f => (rows l).flatMap f)
    funext r
    change [readRow ((i, false) :: r), readRow ((i, true) :: r)] =
      [Test.setBit i (readRow r) false, Test.setBit i (readRow r) true]
    have read_cons (b : Bool) : readRow ((i, b) :: r) = Test.setBit i (readRow r) b := by
      funext j
      simp only [readRow, List.foldr_cons, Test.setBit, eq_comm]
    simp only [read_cons]

private abbrev TestCode {α : Type*} [Primcodable α] (f : α → Test) : Prop :=
  Primrec (fun a => (f a).support) ∧ Primrec₂ (fun a (r : Row) => (f a).eval (readRow r))

namespace TestCode

variable {α β : Type*} [Primcodable α] [Primcodable β]

private theorem comp {f : β → Test} {g : α → β} (hf : TestCode f) (hg : Primrec g) :
    TestCode (fun a => f (g a)) :=
  ⟨hf.1.comp hg, hf.2.comp₂ (hg.comp₂ Primrec₂.left) Primrec₂.right⟩

private theorem lit {b : α → Bool} {i : α → Atom} (hb : Primrec b) (hi : Primrec i) :
    TestCode (fun a => Test.lit (b a) (i a)) :=
  ⟨Primrec.list_cons.comp hi (.const []),
    Primrec.beq.comp
      (readRow_primrec.comp Primrec.snd (hi.comp Primrec.fst))
      (hb.comp Primrec.fst)⟩

private theorem lift (op : Bool → Bool → Bool) {f g : α → Test}
    (hf : TestCode f) (hg : TestCode g) : TestCode (fun a => Test.lift op (f a) (g a)) :=
  ⟨Primrec.list_append.comp hf.1 hg.1, (Primrec.dom_bool₂ op).comp₂ hf.2 hg.2⟩

private theorem and {f g : α → Test} (hf : TestCode f) (hg : TestCode g) :
    TestCode (fun a => (f a).and (g a)) :=
  lift _ hf hg

private theorem or {f g : α → Test} (hf : TestCode f) (hg : TestCode g) :
    TestCode (fun a => (f a).or (g a)) :=
  lift _ hf hg

private theorem imp {f g : α → Test} (hf : TestCode f) (hg : TestCode g) :
    TestCode (fun a => (f a).imp (g a)) :=
  lift _ hf hg

private theorem branch {b : α → Bool} {f g : α → Test}
    (hb : Primrec b) (hf : TestCode f) (hg : TestCode g) :
    TestCode (fun a => if b a then f a else g a) := by
  constructor
  · exact (Primrec.cond hb hf.1 hg.1).of_eq fun a => by cases h : b a <;> simp [h]
  · exact (Primrec.cond (hb.comp Primrec.fst) hf.2 hg.2).of_eq
      fun p : α × Row => by cases h : b p.1 <;> simp [h]

private theorem meet_support (f : ℕ → Test) (n : ℕ) :
    (Test.meet n f).support = (List.range n).flatMap fun i => (f i).support := by
  unfold Test.meet
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (f i).support ++ (l.foldr (fun j p => (f j).and p) Test.top).support =
      (f i).support ++ l.flatMap (fun j => (f j).support)
    rw [ih]

private theorem meet_eval (f : ℕ → Test) (n : ℕ) (v : Table) :
    (Test.meet n f).eval v = (List.range n).all fun i => (f i).eval v := by
  unfold Test.meet
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    change ((f i).eval v && (l.foldr (fun j p => (f j).and p) Test.top).eval v) =
      ((f i).eval v && l.all (fun j => (f j).eval v))
    rw [ih]

private theorem meet {n : α → ℕ} {f : α → ℕ → Test}
    (hn : Primrec n) (hf : TestCode (fun p : α × ℕ => f p.1 p.2)) :
    TestCode (fun a => Test.meet (n a) (f a)) := by
  constructor
  · exact (Primrec.list_flatMap (Primrec.list_range.comp hn) hf.1.to₂).of_eq
      fun a => (meet_support (f a) (n a)).symm
  · have predicate :
        Primrec₂ (fun (p : α × Row) (i : ℕ) => (f p.1 i).eval (readRow p.2)) :=
      hf.2.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)
    exact (Primrec.list_all (Primrec.list_range.comp (hn.comp Primrec.fst)) predicate).of_eq
      fun p => (meet_eval (f p.1) (n p.1) (readRow p.2)).symm

private theorem feasible {f : α → Test} (hf : TestCode f) :
    Primrec (fun a => (f a).feasible) := by
  refine (Primrec.list_any (rows_primrec.comp hf.1) hf.2).of_eq fun a => ?_
  unfold Test.feasible
  rw [← options_rows, List.any_map] <;> rfl

end TestCode

private theorem pack_primrec : Primrec pack := by
  have step : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => Nat.pair p.1 p.2 + 1) :=
    (Primrec.succ.comp₂ Primrec₂.natPair).comp₂
      (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right)
  exact Primrec.list_foldr Primrec.id (Primrec.const 0) step

private theorem term_primrec : Primrec₂ term :=
  Primrec.succ.comp₂ (Primrec₂.natPair.comp₂
    (pack_primrec.comp₂ Primrec₂.left) (pack_primrec.comp₂ Primrec₂.right))

private theorem cons_const {α : Type*} [Primcodable α] (k : ℕ) {f : α → List ℕ}
    (hf : Primrec f) : Primrec (fun a => k :: f a) :=
  Primrec.list_cons.comp (.const k) hf

private theorem single_primrec {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => [f a]) :=
  Primrec.list_cons.comp hf (.const [])

private theorem groundUn_primrec : Primrec₂ ground.un :=
  term_primrec.comp
    (cons_const 1 (single_primrec Primrec.fst))
    (single_primrec Primrec.snd)

private theorem groundBin_primrec {α : Type*} [Primcodable α] {k x y : α → ℕ}
    (hk : Primrec k) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => ground.bin (k a) (x a) (y a)) :=
  term_primrec.comp (cons_const 2 (single_primrec hk))
    (Primrec.list_cons.comp hx (single_primrec hy))

private theorem witness_primrec : Primrec₂ witness :=
  term_primrec.comp (cons_const 3 Primrec.fst) Primrec.snd

private theorem termEval_primrec (t : Tm) : Primrec (t.eval ground) := by
  induction t with
  | var i =>
    exact Primrec.option_getD.comp (Primrec.list_getElem?.comp .id (.const i))
      (.const (ground.con 0))
  | con k => exact Primrec.const _
  | un k t ih => exact groundUn_primrec.comp (.const k) ih
  | bin k t u ht hu => exact groundBin_primrec (.const k) ht hu

private theorem numeral_primrec (c : Clock) : Primrec (c.num ground) := by
  have step : Primrec₂ (fun (_ : ℕ) (x : ℕ) => c.tick.eval ground [x]) :=
    (termEval_primrec c.tick).comp (single_primrec Primrec.snd)
  refine (Primrec.nat_rec₁ (c.z.eval ground []) step).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x => c.tick.eval ground [x]) ih

private abbrev GameInput := ℕ × (Bool × (List ℕ × List ℕ))

private theorem game_args {α : Type*} [Primcodable α] {n : α → ℕ} {b : α → Bool}
    {path env : α → List ℕ}
    (hn : Primrec n) (hb : Primrec b) (hp : Primrec path) (he : Primrec env) :
    Primrec (fun a => (n a, b a, path a, env a)) :=
  hn.pair (hb.pair (hp.pair he))

private theorem flag_primrec : Primrec (fun a : GameInput => a.2.1) :=
  Primrec.fst.comp Primrec.snd

private theorem path_primrec : Primrec (fun a : GameInput => a.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

private theorem env_primrec : Primrec (fun a : GameInput => a.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

private theorem game_primrec (φ : Fm) :
    TestCode (fun a : GameInput => game a.1 φ a.2.1 a.2.2.1 a.2.2.2) := by
  induction φ with
  | eq t u =>
    exact TestCode.lit flag_primrec
      (((termEval_primrec t).comp env_primrec).pair
        (Primrec.option_some.comp ((termEval_primrec u).comp env_primrec)))
  | truth t =>
    exact TestCode.lit flag_primrec
      (((termEval_primrec t).comp env_primrec).pair (Primrec.const none))
  | neg p ih =>
    exact ih.comp (game_args Primrec.fst (Primrec.not.comp flag_primrec)
      (cons_const 0 path_primrec) env_primrec)
  | conj p q hp hq =>
    have p' := hp.comp (game_args Primrec.fst flag_primrec (cons_const 0 path_primrec) env_primrec)
    have q' := hq.comp (game_args Primrec.fst flag_primrec (cons_const 1 path_primrec) env_primrec)
    exact TestCode.branch flag_primrec (p'.and q') (p'.or q')
  | all p ih =>
    refine TestCode.branch flag_primrec (TestCode.meet Primrec.fst ?_) ?_
    · exact ih.comp (game_args (Primrec.fst.comp Primrec.fst)
        (flag_primrec.comp Primrec.fst) (cons_const 0 (path_primrec.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (env_primrec.comp Primrec.fst)))
    · exact ih.comp (game_args Primrec.fst flag_primrec (cons_const 0 path_primrec)
        (Primrec.list_cons.comp (witness_primrec.comp path_primrec env_primrec) env_primrec))

private theorem laws_primrec {α : Type*} [Primcodable α] {k x y z w : α → ℕ}
    (hk : Primrec k) (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) (hw : Primrec w) :
    TestCode (fun a => laws (k a) (x a) (y a) (z a) (w a)) := by
  have eqCode {x y : α → ℕ} (hx : Primrec x) (hy : Primrec y) :
      TestCode (fun a => eqTest (x a) (y a)) :=
    TestCode.lit (.const true) (hx.pair (Primrec.option_some.comp hy))
  have truthCode {x : α → ℕ} (hx : Primrec x) :
      TestCode (fun a => truthTest (x a)) :=
    TestCode.lit (.const true) (hx.pair (.const none))
  exact (eqCode hx hx).and
    (((eqCode hx hy).imp (eqCode hy hx)).and
      (((eqCode hx hy).imp ((eqCode hy hz).imp (eqCode hx hz))).and
        (((eqCode hx hy).imp (eqCode (groundUn_primrec.comp hk hx)
          (groundUn_primrec.comp hk hy))).and
          (((eqCode hx hy).imp ((eqCode hz hw).imp
            (eqCode (groundBin_primrec hk hx hz) (groundBin_primrec hk hy hw)))).and
            ((eqCode hx hy).imp ((truthCode hx).imp (truthCode hy)))))))

private theorem congr_primrec : TestCode congrTest := by
  unfold congrTest
  apply TestCode.meet Primrec.id
  apply TestCode.meet Primrec.fst
  apply TestCode.meet (Primrec.fst.comp Primrec.fst)
  apply TestCode.meet (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  apply TestCode.meet (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact laws_primrec
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem check_primrec (c : Clock) (φ ψ : Fm) : Primrec₂ (check c φ ψ) := by
  let input := (ℕ × ℕ) × ℕ
  have hk : Primrec (fun a : input => a.2) := Primrec.snd
  have ht : TestCode (fun a : input => game a.2 φ true [0] []) :=
    (game_primrec φ).comp (game_args hk (.const true) (.const [0]) (.const []))
  have hq : TestCode (fun a : input => game a.2 ψ false [1]
      [c.num ground a.1.1, c.num ground a.1.2]) :=
    (game_primrec ψ).comp (game_args hk (.const false) (.const [1])
      (Primrec.list_cons.comp
        ((numeral_primrec c).comp (Primrec.fst.comp Primrec.fst))
        (single_primrec ((numeral_primrec c).comp (Primrec.snd.comp Primrec.fst)))))
  have hg : TestCode (fun a : input => goal c φ ψ a.1 a.2) :=
    (congr_primrec.comp hk).and (ht.and hq)
  exact (Primrec.not.comp hg.feasible).to₂

end HerbrandPrimitiveRecursion
end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
