import Conjectures.Erdos.Ms19VojtaProductCount
import Conjectures.Goldbach.Anon13Positive.Estimate

/- Search laws adapted from Anon13Zeros.SearchLaws. The extra place records a
local small value, and the mean of the budget represents the scale. -/

noncomputable section

namespace APos.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF point budget)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic
open OAI.NumberTheory.Transcendence.Arith (height)
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)

def total (ctx : Context) (count : ℕ) : ctx.K :=
  ∑ idx : Fin count, ctx.x idx.val

def fails (ctx : Context) (input : ℕ × ℕ) (trial : ℕ) : Prop :=
  (trial : ℝ) < mean ctx.q ∧
  Module.finrank ℚ ctx.K ≤ input.2 ∧
  Real.log |(NumberField.discr ctx.K : ℝ)| / (Module.finrank ℚ ctx.K : ℝ) ≤ input.2 ∧
  ctx.x 0 = 1 ∧
  (∀ i, i < input.1 → ctx.x i ≠ 0 ∧ mean (hit (ctx.x i)) ≤ input.2 ∧
    height (ctx.x i) ≤ input.2 * mean ctx.q) ∧
  (∀ i j, i < input.1 → j < input.1 → i ≠ j →
    mean ctx.q ≤ input.2 * height (ctx.x i / ctx.x j)) ∧
  ∃ v : OAI.NumberTheory.Transcendence.Arith.Place ctx.K, step v = 0 ∧
    (∀ a : Cost ctx.K, 0 ≤ a → a v ≤ input.2 * mean a) ∧
    (total ctx input.1 = 0 ∨ mean ctx.q + input.2 * logAbs (total ctx input.1) v ≤ 0)

theorem fails_down (ctx : Context) (arity degree first second : ℕ) (hle : first ≤ second)
    (hf : fails ctx (arity,degree) second) : fails ctx (arity,degree) first :=
  ⟨lt_of_le_of_lt (Nat.cast_le.mpr hle) hf.1,hf.2⟩

def sumX (model : ManySortedModel Context) (count : model.N) : model.ty F :=
  model.fn SeqF (.atom 7201913) total count

def bad (model : ManySortedModel Context) (arity degree trial : model.N) : Prop :=
  model.fn (Fam.arr (.quote (ℕ × ℕ)) (Fam.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) fails (model.pair arity degree) trial

structure Laws (model : ManySortedModel Context) : Prop where
  sumZero : sumX model 0 = 0
  sumStep : ∀ idx, sumX model (idx+1) = sumX model idx + point model idx
  down : ∀ arity degree first second, first ≤ second → bad model arity degree second →
    bad model arity degree first
  extract : ∀ arity degree trial, bad model arity degree trial →
    model.ofNat trial < model.mean (budget model) ∧
    model.degree F ≤ degree ∧ model.disc F ≤ model.ofNat degree ∧ point model 0 = 1 ∧
    (∀ i, i < arity → point model i ≠ 0 ∧ model.mean (model.hit (point model i)) ≤ model.ofNat degree ∧
      model.height (point model i) ≤ model.ofNat degree * model.mean (budget model)) ∧
    (∀ i j, i < arity → j < arity → i ≠ j →
      model.mean (budget model) ≤ model.ofNat degree * model.height (point model i / point model j)) ∧
    ∃ v : model.Place F, v.step = 0 ∧
      (∀ a : model.Cost F, 0 ≤ a → a v ≤ model.ofNat degree * model.mean a) ∧
      (sumX model arity = 0 ∨ model.mean (budget model) +
        model.ofNat degree * model.logAbs (sumX model arity) v ≤ 0)

namespace Code

open Shallow (T V)

variable {env : List (Fam Context)}

def zeroNat : T env .nat := .fn .nat (.atom 1000134001253004122004737) (fun _ => 0)
def zeroF : T env F := .fn F (.atom 1000134001253004122004737) (fun _ => 0)
def oneF : T env F := .fn F (.atom 1000120000803001457) (fun _ => 1)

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

def query (arity degree trial : T env .nat) : Shallow.F env :=
  let inputs := ((T.fn (.arr .nat (.arr .nat (.prod .nat .nat)))
    (.atom 386767332011054140219595653) (fun _ => Prod.mk)).app arity).app degree
  .truth (((T.fn (.arr (.quote (ℕ × ℕ)) (.arr (.quote ℕ) .prop))
    (.atom 47447483829904575266484193) fails).app inputs).app trial)

def zeroR : T env .real := .fn .real (.atom 1000134001253004122004737) (fun _ => 0)

def real (idx : T env .nat) : T env .real :=
  (T.fn (.arr .nat .real) (.atom 489419801062688034669203832) (fun _ x => ↑x)).app idx

def mulR (left right : T env .real) : T env .real :=
  ((T.fn (.arr .real (.arr .real .real)) (.atom 1000118000798001467)
    (fun _ x y => x*y)).app left).app right

def leR (left right : T env .real) : Shallow.F env :=
  .truth (((T.fn (.arr .real (.arr .real .prop)) (.atom 1000114000434)
    (fun _ x y => x ≤ y)).app left).app right)

def ltR (left right : T env .real) : Shallow.F env :=
  .truth (((T.fn (.arr .real (.arr .real .prop)) (.atom 1000114000449)
    (fun _ x y => x < y)).app left).app right)

def divF (left right : T env F) : T env F :=
  ((T.fn (.arr F (.arr F F)) (.atom 1000109000732001360)
    (fun _ x y => x/y)).app left).app right

def ht (x : T env F) : T env .real :=
  (T.fn (.arr F .real) (.atom 595495112736654585685582174) (fun _ => height)).app x

def avg (a : T env F.cost) : T env .real :=
  (T.fn (.arr F.cost .real) (.atom 161775225832663434959261219) (fun _ => mean)).app a

def evalAt (a : T env F.cost) (v : T env F.place) : T env .real :=
  ((T.fn (.arr F.cost (.arr F.place .real)) (.atom 161775217832608434845261154)
    (fun _ f w => f w)).app a).app v

def logCost (x : T env F) : T env F.cost :=
  (T.fn (.arr F F.cost) (.atom 262258640031860251577660148) (fun _ => logAbs)).app x

def sumAt (idx : T env .nat) : T env F :=
  (T.fn SeqF (.atom 7201913) total).app idx

def sumZero : Shallow.F (C := Context) [] := .eq (sumAt zeroNat) zeroF

def sumStep : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .eq (sumAt (nextNat (.var .zero)))
    (((T.fn (.arr F (.arr F F)) (.atom 1000106000709001300) (fun _ x y => x+y)).app
      (sumAt (.var .zero))).app (valAt (.var .zero)))

def down : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <|
    .imp (leNat (.var V.zero.succ) (.var .zero)) <|
    .imp (query (.var V.zero.succ.succ.succ) (.var V.zero.succ.succ) (.var .zero))
      (query (.var V.zero.succ.succ.succ) (.var V.zero.succ.succ) (.var V.zero.succ))

def coordinate : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  .all (A := .nat) <| .imp (less (.var .zero) (.var V.zero.succ.succ.succ)) <|
    .and (.neg (.eq (valAt (.var .zero)) zeroF)) <|
    .and (leR (avg ((T.fn (.arr F F.cost) (.atom 296444440859430769929256210)
      (fun _ => hit)).app (valAt (.var .zero)))) (real (.var V.zero.succ.succ)))
      (leR (ht (valAt (.var .zero))) (mulR (real (.var V.zero.succ.succ)) (avg cost)))

def separate : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  .all (A := .nat) <| .all (A := .nat) <|
    .imp (less (.var V.zero.succ) (.var V.zero.succ.succ.succ.succ)) <|
    .imp (less (.var .zero) (.var V.zero.succ.succ.succ.succ)) <|
    .imp (.neg (.eq (.var V.zero.succ) (.var .zero))) <|
      leR (avg cost) (mulR (real (.var V.zero.succ.succ.succ))
        (ht (divF (valAt (.var V.zero.succ)) (valAt (.var .zero)))))

def localBound : Shallow.F (C := Context) [F.place,.nat,.nat,.nat] :=
  .all (A := F.cost) <|
    .imp (leCost (.fn F.cost (.atom 1000134001253004122004737) (fun _ => 0)) (.var .zero))
      (leR (evalAt (.var .zero) (.var V.zero.succ))
        (mulR (real (.var V.zero.succ.succ.succ)) (avg (.var .zero))))

def small : Shallow.F (C := Context) [.nat,.nat,.nat] :=
  .ex (A := F.place) <|
    .and (.eq ((T.fn (.arr F.place .real) (.atom 161775231832732435215261530)
      (fun _ => step)).app (.var .zero)) zeroR) <|
    .and localBound <|
    .or (.eq (sumAt (.var V.zero.succ.succ.succ)) zeroF)
      (leR (addR (avg cost) (mulR (real (.var V.zero.succ.succ))
        (evalAt (logCost (sumAt (.var V.zero.succ.succ.succ))) (.var .zero)))) zeroR)

def extract : Shallow.F (C := Context) [] :=
  .all (A := .nat) <| .all (A := .nat) <| .all (A := .nat) <|
    .imp (query (.var V.zero.succ.succ) (.var V.zero.succ) (.var .zero)) <|
    .and (ltR (real (.var .zero)) (avg cost)) <|
    .and (leNat (.fn .nat ((Tag.atom 319761681799235783144942505).join F.tag)
      (fun ctx => Module.finrank ℚ (F ctx))) (.var V.zero.succ)) <|
    .and (leR (.fn .real ((Tag.atom 161775216832586434758261055).join F.tag)
      (fun ctx => Real.log |(NumberField.discr (F ctx) : ℝ)| / (Module.finrank ℚ (F ctx) : ℝ)))
      (real (.var V.zero.succ))) <|
    .and (.eq (valAt zeroNat) oneF) <| .and coordinate <| .and separate small

end Code

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
def laws : Event Laws := by
  refine Event.mono ((Shallow.transfer Code.sumZero ?_).and
    ((Shallow.transfer Code.sumStep ?_).and
    ((Shallow.transfer Code.down ?_).and (Shallow.transfer Code.extract ?_)))) ?package
  case package =>
    rintro model ⟨sz,ss,down,extract⟩
    exact ⟨sz,ss,down,extract⟩
  · intro ctx
    change total ctx 0 = 0
    simp [total]
  · intro ctx
    change ∀ idx : ℕ, total ctx (idx+1) = total ctx idx + ctx.x idx
    intro idx
    unfold total
    rw [Fin.sum_univ_castSucc]
    rfl
  · exact fails_down
  · exact fun _ _ _ _ hyp => hyp

end APos.Search

end

noncomputable section

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.EffectiveVojta.Product (Context F)
namespace APos
def ModelResult : Prop := ∀ {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]
    (_jac : NumberFieldJacobianBound M F)
    (m B : ℕ) (hm : 0 < m) (H : M.R) (_hu : Unlimited H)
    (_hd : M.degree F ≤ B) (_hdisc : M.disc F ≤ B)
    (x : Fin m → M.ty F) (_hone : x ⟨0, hm⟩ = 1)
    (_hx : ∀ i, x i ≠ 0 ∧ M.mean (M.hit (x i)) ≤ B ∧ M.height (x i) ≤ B * H)
    (_hsep : ∀ i j, i ≠ j → H ≤ B * M.height (x i / x j))
    (v : M.Place F) (_hv : v.step = 0)
    (_heval : ∀ a : M.Cost F, 0 ≤ a → a v ≤ B * M.mean a)
    (_hsmall : (∑ i, x i) = 0 ∨ H + B * M.logAbs (∑ i, x i) v ≤ 0), False

namespace Search
open OAI.NumberTheory.EffectiveVojta.Product (point budget)
open OAI.NumberTheory.EffectiveVojta.Transfer.StandardArithmetic (arch mean_arch)

variable {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]

def vector (M : ManySortedModel Context) (count : ℕ) (idx : Fin count) :=
  point M (idx.val : M.N)

theorem sum_vector (rules : Laws M) (count : ℕ) :
    sumX M (count : M.N) = ∑ idx, vector M count idx := by
  induction count with
  | zero => simp [rules.sumZero]
  | succ count ih =>
    rw [Nat.cast_add, Nat.cast_one, rules.sumStep, Fin.sum_univ_castSucc, ih]
    rfl

theorem impossible (hmod : ModelResult) (rules : Laws M) (jac : NumberFieldJacobianBound M F)
    {arity : ℕ} (degree : ℕ) (hm : 0 < arity)
    (hall : ∀ trial : ℕ, bad M arity degree trial) : False := by
  have hu : Unlimited (M.mean (budget M)) := by
    intro n
    have h := (rules.extract _ _ _ (hall n)).1
    rwa [M.ofNat_natCast] at h
  have data := (rules.extract _ _ _ (hall 0)).2
  rw [M.ofNat_natCast, sum_vector rules] at data
  obtain ⟨hd,hdisc,hone,hx,hsep,v,hv,heval,hsmall⟩ := data
  refine hmod jac arity degree hm _ hu hd hdisc (vector M arity) ?_ ?_ ?_ v hv heval hsmall
  · simpa only [vector,Nat.cast_zero]
  · exact fun i => hx i.val (Nat.cast_lt.mpr i.isLt)
  · intro i j hij
    exact hsep i.val j.val (Nat.cast_lt.mpr i.isLt) (Nat.cast_lt.mpr j.isLt)
      (fun he => hij (Fin.ext (Nat.cast_injective (R := M.N) he)))

theorem of_search (bound : ℕ × ℕ → ℕ) (hc : Computable bound)
    (h : ∀ m B : ℕ, 0 < m → ∀ ctx, ¬fails ctx (m,B) (bound (m,B))) : Estimate := by
  refine ⟨bound,hc,?_⟩
  intro m B hm K _ _ H hH hd hdisc x hone hx hsep v hv heval
  let data : ℕ → K := fun i => if hi : i < m then x ⟨i,hi⟩ else 0
  let ctx : Context := ⟨K,data,arch K H⟩
  have hdata (i : ℕ) (hi : i < m) : ctx.x i = x ⟨i,hi⟩ := dite_eq_left hi
  have htotal : total ctx m = ∑ i, x i :=
    Finset.sum_congr rfl fun i _ => hdata i.val i.isLt
  have hmean : Transfer.StandardArithmetic.mean ctx.q = H := mean_arch _
  suffices hz : ¬ ((∑ i, x i) = 0 ∨
      H + B * Transfer.StandardArithmetic.logAbs (∑ i, x i) v ≤ 0) from
    ⟨fun he => hz (.inl he),lt_of_not_ge (fun he => hz (.inr he))⟩
  intro hsmall
  apply h m B hm ctx
  refine ⟨hmean.symm ▸ hH,hd,hdisc,(hdata 0 hm).trans hone,?_,?_,v,hv,heval,?_⟩
  · intro i hi
    rw [hdata i hi,hmean]
    exact hx _
  · intro i j hi hj hij
    rw [hdata i hi,hdata j hj,hmean]
    exact hsep _ _ fun he => hij (congrArg Fin.val he)
  · rw [htotal,hmean]
    exact hsmall

end Search
end APos

end

/- Adapted from Anon13Zeros.Search, using the local estimate test. -/

noncomputable section

namespace APos.Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Product (Context F SeqF)
open OAI.NumberTheory.EffectiveVojta.Transfer

def valid (model : ManySortedModel Context) : Prop :=
  model.Basic ∧ model.NumberFieldTheory F ∧ Laws model ∧
  (∀ [model.Basic] [model.NumberFieldTheory F], NumberFieldJacobianBound model F ∧ Northcott model F) ∧
  (∀ num : ℕ, model.quote num = (num : model.N)) ∧
  (∀ left right : ℕ, model.quote (left,right) = model.pair (model.quote left) (model.quote right))

def events : Event valid :=
  (basic Context).and ((nf F).and (laws.and
    ((transfer_of_integerJacobianBound Jacobian.integer_jacobian_bound Context F).and
      (quote_nat.and (quote_prod ℕ ℕ)))))

theorem test_eq (model : ManySortedModel Context) (hv : valid model) (arity degree trial : ℕ) :
    model.test fails (arity,degree) trial = bad model arity degree trial := by
  rw [test,hv.2.2.2.2.2,hv.2.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.1]
  rfl

def request (hmod : ModelResult) : Request (fun pair => 0 < pair.1) fails where
  U := valid
  evt := events
  ready := by
    rintro ⟨arity,degree⟩ hm
    refine ⟨Set.univ, ?_, ?_⟩
    · intro model hv hall
      have := hv.1
      have := hv.2.1
      exact impossible hmod hv.2.2.1 hv.2.2.2.1.1 degree hm fun trial =>
        (test_eq model hv arity degree trial).mp (hall trial (Set.mem_univ _))
    · intro left _ right _
      refine ⟨max left right, Set.mem_univ _, ?_⟩
      intro model hv hbad
      have := hv.1
      rw [test_eq model hv] at hbad
      rw [test_eq model hv,test_eq model hv]
      exact ⟨hv.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_left ..)) hbad,
        hv.2.2.1.down _ _ _ _ (Nat.cast_le.mpr (le_max_right ..)) hbad⟩

def queryLabel : Label Context := .sym (.arr (.quote (ℕ × ℕ)) (.arr (.quote ℕ) .prop))
  (.atom 47447483829904575266484193) fails

def sumLabel : Label Context := .sym SeqF (.atom 7201913) total

def insertLabel (label : Label Context) (rest : ℕ → Label Context) (key : ℕ) : Label Context :=
  Bool.rec (motive := fun _ => Label Context) (rest key) label (key == label.key)

def dictionary : ℕ → Label Context :=
  insertLabel queryLabel (insertLabel sumLabel Product.table)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem consistent (hmod : ModelResult) : Traceable (request hmod).trail := by
  refine ⟨dictionary,?_⟩
  rfl

def enlarge (pair : ℕ × ℕ) := (max pair.1 1,pair.2)

def cutoff (hmod : ModelResult) (pair : ℕ × ℕ) : ℕ :=
  ((request hmod).cfg.solve (enlarge pair)).get ((request hmod).halts _ (Nat.succ_le_iff.mp (le_max_right _ 1)))

theorem cutoff_mem (hmod : ModelResult) (pair : ℕ × ℕ) (hm : 0 < pair.1) : cutoff hmod pair ∈ (request hmod).cfg.solve pair := by
  have heq : enlarge pair = pair := by simp [enlarge,max_eq_left (show 1 ≤ pair.1 from hm)]
  have h : cutoff hmod pair ∈ (request hmod).cfg.solve (enlarge pair) :=
    Part.get_mem ((request hmod).halts (enlarge pair) (Nat.succ_le_iff.mp (le_max_right _ 1)))
  rw [heq] at h
  exact h

theorem computable_cutoff (hmod : ModelResult) : Computable (cutoff hmod) := by
  have henlarge : Computable enlarge :=
    (Primrec.nat_max.comp Primrec.fst (.const 1)).to_comp.pair Computable.snd
  exact ((request hmod).cfg.solve_partrec.comp henlarge).of_eq_tot fun pair =>
    Part.get_mem ((request hmod).halts (enlarge pair) (Nat.succ_le_iff.mp (le_max_right _ 1)))

theorem sufficient (hmod : ModelResult) (arity degree : ℕ) (hm : 0 < arity) :
    ∀ ctx, ¬fails ctx (arity,degree) (cutoff hmod (arity,degree)) :=
  (request hmod).sound (consistent hmod) (arity,degree) _ (cutoff_mem hmod (arity,degree) hm)

end APos.Search

namespace APos

theorem estimate (hmod : ModelResult) : Estimate :=
  Search.of_search (Search.cutoff hmod) (Search.computable_cutoff hmod) (Search.sufficient hmod)

end APos

end
