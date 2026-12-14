import Conjectures.Erdos.Ms19VojtaProductCount.Model
import Conjectures.Goldbach.Anon13Zeros.Bounds

noncomputable section

namespace Anon13Zeros.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point budget sumH total)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic
open OAI.NumberTheory.Transcendence.Arith (height)

def weighted (ctx : Context) (mask : ℕ → ctx.K) (count : ℕ) : ctx.K :=
  ∑ idx : Fin count, mask idx.val * ctx.x idx.val

def fails (ctx : Context) (input : ℕ × ℕ) (trial : ℕ) : Prop :=
  Module.finrank ℚ ctx.K ≤ input.2 ∧ 0 ≤ ctx.q ∧ ctx.x 0 = 1 ∧
  (∀ idx, idx < input.1 → ctx.x idx ≠ 0 ∧ hit (ctx.x idx) ≤ ctx.q) ∧
  (∀ mask : ℕ → ctx.K, (∀ idx, idx < input.1 → mask idx = 0 ∨ mask idx = 1) →
    (weighted ctx mask input.1 = 0 ↔ ∀ idx, idx < input.1 → mask idx = mask 0)) ∧
  (trial : ℝ) * (Real.log |(NumberField.discr ctx.K : ℝ)| / (Module.finrank ℚ ctx.K : ℝ) +
    mean ctx.q + 1) < total ctx input.1

theorem fails_down (ctx : Context) (arity degree first second : ℕ) (hle : first ≤ second)
    (hf : fails ctx (arity,degree) second) : fails ctx (arity,degree) first := by
  obtain ⟨hd,hq,hx,hh,hm,ht⟩ := hf
  refine ⟨hd,hq,hx,hh,hm,?_⟩
  rcases le_total 0 (Real.log |(NumberField.discr ctx.K : ℝ)| / (Module.finrank ℚ ctx.K : ℝ) +
    mean ctx.q + 1) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) h) ht
  · have hpos := log_discr_nonneg ctx.K
    have hmean : 0 ≤ mean ctx.q := by
      simpa [Transfer.StandardArithmetic.mean] using Transfer.StandardArithmetic.mean_mono hq
    have := div_nonneg hpos (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ ctx.K))
    linarith

def masked (model : ManySortedModel Context) (mask : model.ty SeqF) (count : model.N) : model.ty F :=
  model.fn (Fam.arr SeqF SeqF) (.atom 7201910) weighted mask count

def bad (model : ManySortedModel Context) (arity degree trial : model.N) : Prop :=
  model.fn (Fam.arr (.quote (ℕ × ℕ)) (Fam.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) fails (model.pair arity degree) trial

structure Laws (model : ManySortedModel Context) : Prop where
  update : ∀ (mask : model.ty SeqF) (idx : model.N) (val : model.ty F),
    ∃ out : model.ty SeqF, out idx = val ∧ ∀ pos, pos ≠ idx → out pos = mask pos
  sumZero : sumH model 0 = 0
  sumStep : ∀ idx, sumH model (idx+1) = sumH model idx + model.height (point model idx)
  maskZero : ∀ mask, masked model mask 0 = 0
  maskStep : ∀ mask idx, masked model mask (idx+1) =
    masked model mask idx + mask idx * point model idx
  down : ∀ arity degree first second, first ≤ second → bad model arity degree second →
    bad model arity degree first
  extract : ∀ arity degree trial, bad model arity degree trial →
    model.degree F ≤ degree ∧ 0 ≤ budget model ∧ point model 0 = 1 ∧
    (∀ idx, idx < arity → point model idx ≠ 0 ∧ model.hit (point model idx) ≤ budget model) ∧
    (∀ mask : model.ty SeqF, (∀ idx, idx < arity → mask idx = 0 ∨ mask idx = 1) →
      (masked model mask arity = 0 ↔ ∀ idx, idx < arity → mask idx = mask 0)) ∧
    model.ofNat trial * (model.disc F + model.mean (budget model) + 1) < sumH model arity

namespace Code

open Shallow (T V)

variable {env : List (Fam Context)}

def zeroNat : T env .nat := .fn .nat (.atom 1000134001253004122004737) (fun _ => 0)
def zeroF : T env F := .fn F (.atom 1000134001253004122004737) (fun _ => 0)
def oneF : T env F := .fn F (.atom 1000120000803001457) (fun _ => 1)
def oneR : T env .real := .fn .real (.atom 1000120000803001457) (fun _ => 1)

def addR (left right : T env .real) : T env .real :=
  ((T.fn (.arr .real (.arr .real .real)) (.atom 1000106000709001300)
    (fun _ x y => x+y)).app left).app right

def nextNat (idx : T env .nat) : T env .nat :=
  ((T.fn (.arr .nat (.arr .nat .nat)) (.atom 1000106000709001300)
    (fun _ x y => x+y)).app idx).app (.fn .nat (.atom 1000120000803001457) (fun _ => 1))

def less (left right : T env .nat) : Shallow.F env :=
  .truth (((T.fn (.arr .nat (.arr .nat .prop)) (.atom 1000114000449)
    (fun _ x y => x < y)).app left).app right)

def leNat (left right : T env .nat) : Shallow.F env :=
  .truth (((T.fn (.arr .nat (.arr .nat .prop)) (.atom 1000114000434)
    (fun _ x y => x ≤ y)).app left).app right)

def leCost (left right : T env F.cost) : Shallow.F env :=
  .truth (((T.fn (.arr F.cost (.arr F.cost .prop)) (.atom 1000114000434)
    (fun _ x y => x ≤ y)).app left).app right)

def valAt (idx : T env .nat) : T env F :=
  (T.fn SeqF (.atom 7201902) (fun ctx => ctx.x)).app idx

def cost : T env F.cost := T.fn F.cost (.atom 7201903) (fun ctx => ctx.q)

def sumAt (idx : T env .nat) : T env .real := (T.fn (.arr .nat .real) (.atom 7201904) total).app idx

def sumMask (mask : T env SeqF) (idx : T env .nat) : T env F :=
  ((T.fn (.arr SeqF SeqF) (.atom 7201910) weighted).app mask).app idx

def query (arity degree trial : T env .nat) : Shallow.F env :=
  let inputs := ((T.fn (.arr .nat (.arr .nat (.prod .nat .nat)))
    (.atom 386767332011054140219595653) (fun _ => Prod.mk)).app arity).app degree
  .truth (((T.fn (.arr (.quote (ℕ × ℕ)) (.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) fails).app inputs).app trial)

def update : Shallow.F (C := Context) [] :=
  .all (A := SeqF) <| .all (A := .nat) <| .all (A := F) <| .ex (A := SeqF) <|
    .and (.eq ((T.var (A := SeqF) .zero).app (.var V.zero.succ.succ)) (.var V.zero.succ))
    (.all (A := .nat) <| .imp (.neg (.eq (.var .zero) (.var V.zero.succ.succ.succ)))
      (.eq ((T.var (A := SeqF) V.zero.succ).app (.var .zero))
        ((T.var (A := SeqF) V.zero.succ.succ.succ.succ).app (.var .zero))))

def sumZero : Shallow.F (C := Context) [] :=
  .eq (sumAt zeroNat) (.fn .real (.atom 1000134001253004122004737) (fun _ => 0))

def sumStep : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .eq (sumAt (nextNat (.var .zero)))
    (addR (sumAt (.var .zero)) ((T.fn (.arr F .real) (.atom 595495112736654585685582174)
      (fun _ => height)).app (valAt (.var .zero))))

def maskZero : Shallow.F (C := Context) [] :=
  .all (A := SeqF) <| .eq (sumMask (.var .zero) zeroNat) zeroF

def maskStep : Shallow.F (C := Context) [] :=
  .all (A := SeqF) <| .all (A := .nat) <|
    .eq (sumMask (.var V.zero.succ) (nextNat (.var .zero)))
      (((T.fn (.arr F (.arr F F)) (.atom 1000106000709001300) (fun _ x y => x+y)).app
        (sumMask (.var V.zero.succ) (.var .zero))).app
        (((T.fn (.arr F (.arr F F)) (.atom 1000118000798001467) (fun _ x y => x*y)).app
          ((T.var (A := SeqF) V.zero.succ).app (.var .zero))).app (valAt (.var .zero))))

def down : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <|
    .imp (leNat (.var V.zero.succ) (.var .zero)) <|
    .imp (query (.var V.zero.succ.succ.succ) (.var V.zero.succ.succ) (.var .zero))
      (query (.var V.zero.succ.succ.succ) (.var V.zero.succ.succ) (.var V.zero.succ))

def coordinate : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  .all (A := .nat) <| .imp (less (.var .zero) (.var V.zero.succ.succ.succ)) <|
    .and (.neg (.eq (valAt (.var .zero)) zeroF))
      (leCost ((T.fn (.arr F F.cost) (.atom 296444440859430769929256210)
        (fun _ => hit)).app (valAt (.var .zero))) cost)

def minimal : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  .all (A := SeqF) <| .imp
    (.all (A := .nat) <| .imp (less (.var .zero) (.var V.zero.succ.succ.succ.succ)) <|
      .or (.eq ((T.var (A := SeqF) V.zero.succ).app (.var .zero)) zeroF)
        (.eq ((T.var (A := SeqF) V.zero.succ).app (.var .zero)) oneF))
    (.iff (.eq (sumMask (.var .zero) (.var V.zero.succ.succ.succ)) zeroF)
      (.all (A := .nat) <| .imp (less (.var .zero) (.var V.zero.succ.succ.succ.succ)) <|
        .eq ((T.var (A := SeqF) V.zero.succ).app (.var .zero))
          ((T.var (A := SeqF) V.zero.succ).app zeroNat)))

def inequality : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  let disc : T (C := Context) [.nat,.nat,.nat] .real :=
    .fn .real ((Tag.atom 161775216832586434758261055).join F.tag)
      (fun ctx => Real.log |(NumberField.discr (F ctx) : ℝ)| / (Module.finrank ℚ (F ctx) : ℝ))
  let avg := (T.fn (.arr F.cost .real) (.atom 161775225832663434959261219) (fun _ => mean)).app
    (cost (env := [.nat,.nat,.nat]))
  let count := (T.fn (.arr .nat .real) (.atom 489419801062688034669203832) (fun _ x => ↑x)).app
    (T.var (Γ := [.nat,.nat,.nat]) .zero)
  .truth (((T.fn (.arr .real (.arr .real .prop)) (.atom 1000114000449) (fun _ x y => x < y)).app
    (((T.fn (.arr .real (.arr .real .real)) (.atom 1000118000798001467) (fun _ x y => x*y)).app
      count).app (addR (addR disc avg) oneR))).app (sumAt (.var V.zero.succ.succ)))

def extract : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <|
    .imp (query (.var V.zero.succ.succ) (.var V.zero.succ) (.var .zero)) <|
    .and (leNat (.fn .nat ((Tag.atom 319761681799235783144942505).join F.tag)
      (fun ctx => Module.finrank ℚ (F ctx))) (.var V.zero.succ)) <|
    .and (leCost (.fn F.cost (.atom 1000134001253004122004737) (fun _ => 0)) cost) <|
    .and (.eq (valAt zeroNat) oneF) <| .and coordinate <| .and minimal inequality

end Code

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
def laws : Event Laws := by
  refine Event.mono ((Shallow.transfer Code.update ?_).and
    ((Shallow.transfer Code.sumZero ?_).and ((Shallow.transfer Code.sumStep ?_).and
    ((Shallow.transfer Code.maskZero ?_).and ((Shallow.transfer Code.maskStep ?_).and
    ((Shallow.transfer Code.down ?_).and (Shallow.transfer Code.extract ?_))))))) ?package
  case package =>
    rintro model ⟨upd,sz,ss,mz,ms,down,extract⟩
    exact ⟨upd,sz,ss,mz,ms,down,extract⟩
  · intro ctx
    change ∀ (mask : ℕ → ctx.K) (idx : ℕ) (val : ctx.K), ∃ out : ℕ → ctx.K,
      out idx = val ∧ ∀ pos, pos ≠ idx → out pos = mask pos
    intro mask idx val
    exact ⟨Function.update mask idx val,Function.update_self _ _ _,
      fun pos hne => Function.update_of_ne hne _ _⟩
  · exact Product.total_zero
  · exact Product.total_succ
  · intro ctx mask
    change weighted ctx mask 0 = 0
    simp [weighted]
  · intro ctx
    change ∀ (mask : ℕ → ctx.K) (idx : ℕ),
      weighted ctx mask (idx+1) = weighted ctx mask idx + mask idx * ctx.x idx
    intro mask idx
    unfold weighted
    rw [Fin.sum_univ_castSucc]
    rfl
  · exact fails_down
  · exact fun _ _ _ _ hyp => hyp

end Anon13Zeros.Search
