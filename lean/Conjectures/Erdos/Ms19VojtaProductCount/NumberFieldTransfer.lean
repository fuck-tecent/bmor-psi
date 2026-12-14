import Conjectures.Erdos.Ms19VojtaProductCount.NumberField
import Conjectures.Erdos.Ms19VojtaProductCount.ArithmeticTransfer
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Arith_AlgHeight_Operations
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Density
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Vojta_Geometry_ArithmeticLimit_Construction

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Number Field Transfer

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

namespace Transfer.StandardArithmetic

open OAI.NumberTheory.Transcendence.Arith
open NumberField

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma logAbs_prime : ∀ v : Place K,
    Real.log (v.abv (prime v)) = -Real.log (prime v)
  | .inf _ => by simp [Option.elim, prime]
  | .fin v => by
    change Real.log (v.abv v.resPrime.val) = _
    rw [v.abv_resPrime, Real.log_inv]
    rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma logAbs_natCast_of_lt (v : Place K) (n : ℕ) (h : n < prime v) :
    Real.log (v.abv n) = 0 := by
  cases v with
  | inf _ => exact (Nat.not_lt_zero _ h).elim
  | fin v =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hv := v.abv_eq_one_iff (n : 𝓞 K)
    rw [v.natCast_mem] at hv
    have he := hv.mpr fun hdiv => h.not_ge (Nat.le_of_dvd hn hdiv)
    simpa using congrArg Real.log he

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
private lemma abs_logAbs_bound (v : Place K) (x : K) :
    |Real.log (v.abv x)| ≤ (minpoly ℚ x).natDegree * height x := by
  obtain ⟨σ, rfl⟩ := Emb.place_surjective v
  rw [σ.place_abv]
  exact σ.abs_log_abv_le x

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma abs_logAbs_le (v : Place K) (x : K) :
    |Real.log (v.abv x)| ≤ Module.finrank ℚ K * height x :=
  (abs_logAbs_bound v x).trans <|
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| minpoly.natDegree_le ..) (height_nonneg x)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma abs_logAbs_natCast_le (v : Place K) (n : ℕ) :
    |Real.log (v.abv n)| ≤ height (n : K) := by
  have hd : (minpoly ℚ (n : K)).natDegree = 1 := by
    rw [← map_natCast (algebraMap ℚ K), minpoly.eq_X_sub_C, Polynomial.natDegree_X_sub_C]
  simpa only [hd, Nat.cast_one, one_mul] using abs_logAbs_bound v (n : K)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma logP_le (v : Place K) :
    Real.log (prime v) ≤ Module.finrank ℚ K * OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v := by
  cases v with
  | inf _ => simp [Option.elim, prime, OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step]
  | fin v =>
    have h : v.e ≤ Module.finrank ℚ K :=
      le_trans (Nat.le_mul_of_pos_right _ v.f_pos) v.place.deg_le_finrank
    change Real.log v.resPrime.val ≤ _
    rw [← v.step_pow_e, Real.log_pow, ← OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_nonneg _)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma step_le (v : Place K) (x : K) (h : Real.log (v.abv x) ≠ 0) :
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v ≤ |Real.log (v.abv x)| := by
  have hx : 0 < v.abv x :=
    lt_of_le_of_ne (v.abv.nonneg x) fun e => h (by rw [← e, Real.log_zero])
  have hx' : v.abv x ≠ 1 := fun e => h (by rw [e, Real.log_one])
  cases v with
  | inf _ => exact abs_nonneg _
  | fin v => exact (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.ticks_fin v x).le_abs_log hx hx'

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
private lemma light (f : Cost K) : Gauge.Light f := f.hasFiniteSupport

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma mean_abs_logAbs (x : K) : mean |logAbs x| = 2 * height x :=
  OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.abs_log_sum x

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma mean_add (a b : Cost K) : mean (a + b) = mean a + mean b :=
  Gauge.mean_add (light a) (light b)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma mean_smul (r : ℝ) (a : Cost K) : mean (r • a) = r * mean a :=
  Gauge.mean_mul r (light a)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma mean_mono {a b : Cost K} (h : a ≤ b) : mean a ≤ mean b :=
  Gauge.mean_mono (light a) (light b) h

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
lemma mean_arch (r) : mean (arch K r) = r :=
  Gauge.mean_arch (P := Place K) _

end Transfer.StandardArithmetic

namespace ManySortedModel

open Transfer
open OAI.NumberTheory.Transcendence

universe u
variable {C : Type u}
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def costLaws : Event fun M : ManySortedModel C => M.CostLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.imp (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.eq (A := K.cost) (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.fn K.cost (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost K.cost) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000124000834001511) (fun c a b => a - b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr K.cost K.cost)) (Tag.atom 161775231832725435189261511) (fun x x1 x2 => x1 • x2)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.all (A := K.place) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))) Shallow.F.false)))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000118000778001419) (fun c a b => a ⊔ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000118000786001433) (fun c a b => a ⊓ b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000786001433) (fun c a b => min a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?ext)
      (Event.and (Shallow.transfer code1 ?zero_apply)
      (Event.and (Shallow.transfer code2 ?add_apply)
      (Event.and (Shallow.transfer code3 ?neg_apply)
      (Event.and (Shallow.transfer code4 ?sub_apply)
      (Event.and (Shallow.transfer code5 ?smul_apply)
      (Event.and (Shallow.transfer code6 ?le_iff)
      (Event.and (Shallow.transfer code7 ?lt_iff)
      (Event.and (Shallow.transfer code8 ?sup_apply)
      (Shallow.transfer code9 ?inf_apply)))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8,ht9⟩ := allEvents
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
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, code7, code8, code9, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  case ext => intro x y; exact Finsupp.ext
  case lt_iff => intro x y; exact lt_iff_le_not_ge
  all_goals intros; rfl

open scoped Classical in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def meanLaws : Event fun M : ManySortedModel C => M.MeanLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := K.cost) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr K.cost K.cost)) (Tag.atom 161775231832725435189261511) (fun x x1 x2 => x1 • x2)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real K.cost) (Tag.atom 161775213832568434715261012) (fun c => StandardArithmetic.arch (K.ty c))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero)))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.all (A := K.place) (Shallow.F.and (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real K.cost) (Tag.atom 161775213832568434715261012) (fun c => StandardArithmetic.arch (K.ty c))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real K.cost) (Tag.atom 161775213832568434715261012) (fun c => StandardArithmetic.arch (K.ty c))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (Fam.arr K.place Fam.prop)) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.place) (Shallow.F.and (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr ((Fam.arr K.place Fam.prop)) (Fam.arr K.cost K.cost)) (Tag.atom 161775225832659434953261234) (fun x => StandardArithmetic.mask)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr ((Fam.arr K.place Fam.prop)) (Fam.arr K.cost K.cost)) (Tag.atom 161775225832659434953261234) (fun x => StandardArithmetic.mask)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := (Fam.arr K.place Fam.real)) (Shallow.F.all (A := K.place) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr ((Fam.arr K.place Fam.real)) K.cost)) (Tag.atom 11464407368255058711314872) (fun x => StandardArithmetic.onSupport)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr ((Fam.arr K.place Fam.real)) K.cost)) (Tag.atom 11464407368255058711314872) (fun x => StandardArithmetic.onSupport)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))))))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.cost) (Shallow.F.all (A := K.cost) (Shallow.F.ex (A := (Fam.arr K.place Fam.prop)) (Shallow.F.all (A := K.place) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?mean_add)
      (Event.and (Shallow.transfer code1 ?mean_smul)
      (Event.and (Shallow.transfer code2 ?mean_mono)
      (Event.and (Shallow.transfer code3 ?mean_logAbs)
      (Event.and (Shallow.transfer code4 ?mean_arch)
      (Event.and (Shallow.transfer code5 ?arch_spec)
      (Event.and (Shallow.transfer code6 ?mask_spec)
      (Event.and (Shallow.transfer code7 ?onSupport_spec)
      (Shallow.transfer code8 ?internal_cost_lt))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8⟩ := allEvents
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
  · exact StandardArithmetic.mean_add
  · exact StandardArithmetic.mean_smul
  · intro x y; exact StandardArithmetic.mean_mono
  · exact Arith.Place.product_formula
  · exact StandardArithmetic.mean_arch (K := K c)
  · exact fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun _ _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  · exact fun a b => ⟨_, fun _ => Iff.rfl⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def valueLaws : Event fun M : ManySortedModel C => M.ValueLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.iff (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.eq (A := K) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn K (Tag.atom 1000134001253004122004737) (fun c => 0))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?value_nonneg)
      (Event.and (Shallow.transfer code1 ?value_eq_zero)
      (Event.and (Shallow.transfer code2 ?value_mul)
      (Event.and (Shallow.transfer code3 ?value_add)
      (Event.and (Shallow.transfer code4 ?value_add_max)
      (Shallow.transfer code5 ?logAbs_apply')))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact fun v => v.abv.nonneg
  · exact fun v _ => v.abv.eq_zero
  · exact fun v => map_mul v.abv
  · exact fun v => v.abv.add_le
  · exact fun v h => v.isNonarchimedean h
  · intros; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def primeLaws : Event fun M : ManySortedModel C => M.PrimeLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.iff (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := Fam.nat) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.var Shallow.V.zero.succ))))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat K) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?prime_eq_zero_iff)
      (Event.and (Shallow.transfer code1 ?two_le_prime)
      (Event.and (Shallow.transfer code2 ?logAbs_prime)
      (Event.and (Shallow.transfer code3 ?value_ofNat)
      (Event.and (Shallow.transfer code4 ?logAbs_ofNat_zero)
      (Shallow.transfer code5 ?logAbs_ofNat_le)))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · rintro (_ | v)
    · exact iff_of_true rfl rfl
    · exact iff_of_false v.resPrime.prop.ne_zero (Arith.Place.not_isInf_fin v)
  · rintro (_ | v) h
    · exact (h rfl).elim
    · exact v.resPrime.prop.two_le
  · exact StandardArithmetic.logAbs_prime
  · rintro (v | v) h
    · exact v.map_natCast
    · exact (Arith.Place.not_isInf_fin v h).elim
  · exact StandardArithmetic.logAbs_natCast_of_lt
  · exact StandardArithmetic.abs_logAbs_natCast_le

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def chargeLaws : Event fun M : ManySortedModel C => M.ChargeLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn K.cost (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn K.cost (Tag.atom 296444440859440769981256269) (fun c => StandardArithmetic.ram (K.ty c)))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.fn K.cost (Tag.atom 296444440859440769981256269) (fun c => StandardArithmetic.ram (K.ty c))))) (Shallow.T.fn Fam.real ((Tag.atom 161775216832586434758261055).join K.tag) (fun c => Real.log |↑(NumberField.discr (K.ty c))| / ↑(Module.finrank ℚ (K.ty c))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.fn K.cost (Tag.atom 296444440859440769981256269) (fun c => StandardArithmetic.ram (K.ty c)))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero)))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join K.tag) (fun c => Module.finrank ℚ (K.ty c))))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ)))))))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.all (A := K.place) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 296444440859430769929256210) (fun x => StandardArithmetic.hit)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.F.imp (Shallow.F.imp (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 296444440859430769929256210) (fun x => StandardArithmetic.hit)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?ram_nonneg)
      (Event.and (Shallow.transfer code1 ?mean_ram_le)
      (Event.and (Shallow.transfer code2 ?ram_add_step)
      (Event.and (Shallow.transfer code3 ?step_nonneg)
      (Event.and (Shallow.transfer code4 ?logP_le)
      (Event.and (Shallow.transfer code5 ?step_le)
      (Shallow.transfer code6 ?hit_spec))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
    · exact @ht6
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, code6, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_nonneg
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_sum_le
  · rintro (_ | v)
    · change 0 + 0 = Real.log (0 : ℕ)
      simp
    · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ram_add_step v
  · exact OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_nonneg
  · exact StandardArithmetic.logP_le
  · exact StandardArithmetic.step_le
  · exact fun _ _ => ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def heightLaws : Event fun M : ManySortedModel C => M.HeightLaws K := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join (Fam.rat (C := C)).tag) (fun c => Module.finrank ℚ (Fam.rat.ty c))) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K.place) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join K.tag) (fun c => Module.finrank ℚ (K.ty c))))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero)))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.nat ((Tag.atom 319761681799235783144942505).join K.tag) (fun c => Module.finrank ℚ (K.ty c)))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.eq (A := K) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (Fam.rat.hom K) (Fam.arr Fam.rat K)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.fn (Fam.rat.hom K) (Tag.atom 42888608794655816846556885) (fun c => Rat.castHom (K.ty c)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat K) (Tag.atom 489419801062692034693203868) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.cost K.cost)) (Tag.atom 1000118000778001419) (fun c a b => a ⊔ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost K.cost) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero)))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero)))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.fn K (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.fn K (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero))))
  let code9 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.fn (Fam.arr K K) (Tag.atom 1000114000767001420) (fun c a => a⁻¹)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero))))
  let code10 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero)))))))
  let code11 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000117000786001435) (fun x => Real.log)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.real) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?degree_rat')
      (Event.and (Shallow.transfer code1 ?abs_logAbs_le')
      (Event.and (Shallow.transfer code2 ?degree_pos)
      (Event.and (Shallow.transfer code3 ?ratHom_apply)
      (Event.and (Shallow.transfer code4 ?mean_abs_logAbs')
      (Event.and (Shallow.transfer code5 ?height_nonneg)
      (Event.and (Shallow.transfer code6 ?height_zero)
      (Event.and (Shallow.transfer code7 ?height_one)
      (Event.and (Shallow.transfer code8 ?height_neg)
      (Event.and (Shallow.transfer code9 ?height_inv)
      (Event.and (Shallow.transfer code10 ?height_mul_le)
      (Shallow.transfer code11 ?height_add_le)))))))))))) ?package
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
  · exact Module.finrank_self ℚ
  · exact StandardArithmetic.abs_logAbs_le
  · exact Module.finrank_pos
  · intro; rfl
  · exact StandardArithmetic.mean_abs_logAbs
  · exact Arith.height_nonneg
  · exact Arith.height_zero
  · exact Arith.height_one
  · exact Arith.height_neg
  · exact Arith.height_inv
  · exact Arith.height_mul_le
  · exact Arith.height_add_le

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def nf : Event fun M : ManySortedModel C => M.NumberFieldTheory K := by
  refine Event.mono (Event.and ((fieldLaws K))
      (Event.and ((costLaws K))
      (Event.and ((meanLaws K))
      (Event.and ((valueLaws K))
      (Event.and ((primeLaws K))
      (Event.and ((chargeLaws K))
      ((heightLaws K)))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨he0,he1,he2,he3,he4,he5,he6⟩ := allEvents
    have := he0
    have := he1
    have := he2
    have := he3
    have := he4
    have := he5
    have := he6
    constructor

variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def nfHom : Event fun M : ManySortedModel C => M.NFHom K L := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.eq (A := L) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn K (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.fn L (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.eq (A := L) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn K (Tag.atom 1000120000803001457) (fun c => 1))) (Shallow.T.fn L (Tag.atom 1000120000803001457) (fun c => 1))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.eq (A := L) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr L (Fam.arr L L)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := K) (Shallow.F.all (A := K) (Shallow.F.eq (A := L) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K (Fam.arr K K)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr L (Fam.arr L L)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := L.place) (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.place (Fam.arr K Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr L.place K.place)) (Tag.atom 458884378152807472893328116) (fun x => Arith.Place.comap)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr L.place (Fam.arr L Fam.real)) (Tag.atom 477884592153706474581329317) (fun c v x => v.abv x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := L.place) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr K.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr L.place K.place)) (Tag.atom 458884378152807472893328116) (fun x => Arith.Place.comap)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr L.place Fam.nat) (Tag.atom 471884537153532474366329239) (fun x => StandardArithmetic.prime)) (Shallow.T.var Shallow.V.zero)))))
  let code6 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := K.cost) (Shallow.F.all (A := L.place) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr L.cost (Fam.arr L.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K.cost L.cost)) (Tag.atom 161775228832706435147261475) (fun x => StandardArithmetic.pull)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost (Fam.arr K.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr L.place K.place)) (Tag.atom 458884378152807472893328116) (fun x => Arith.Place.comap)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  let code7 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := K.cost) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr L.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K.cost L.cost)) (Tag.atom 161775228832706435147261475) (fun x => StandardArithmetic.pull)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero)))))
  let code8 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (K.hom L)) (Shallow.F.all (A := K) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.fn (Fam.arr L Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr (K.hom L) (Fam.arr K L)) (Tag.atom 456884355152711472733328050) (fun c f x => f x)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr K Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Arith.height)) (Shallow.T.var Shallow.V.zero)))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?map_zero)
      (Event.and (Shallow.transfer code1 ?map_one)
      (Event.and (Shallow.transfer code2 ?map_add)
      (Event.and (Shallow.transfer code3 ?map_mul)
      (Event.and (Shallow.transfer code4 ?value_comap)
      (Event.and (Shallow.transfer code5 ?prime_comap)
      (Event.and (Shallow.transfer code6 ?pull_apply)
      (Event.and (Shallow.transfer code7 ?mean_pull)
      (Shallow.transfer code8 ?height_map))))))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8⟩ := allEvents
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
  all_goals intro c f
  · exact map_zero f
  · exact map_one f
  · exact map_add f
  · exact map_mul f
  · exact Arith.Place.abv_comap f
  · intro; simp only [StandardArithmetic.prime, Arith.Place.base_comap]
  · intros; rfl
  · exact fun d => Arith.Place.weighted_comap f d.hasFiniteSupport
  · exact Arith.height_map f

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
