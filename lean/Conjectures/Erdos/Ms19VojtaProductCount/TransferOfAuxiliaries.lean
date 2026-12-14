import Conjectures.Erdos.Ms19VojtaProductCount.IntegerJetBound
import Conjectures.Erdos.Ms19VojtaProductCount.AuxiliaryCoordinates
import Conjectures.Erdos.Ms19VojtaProductCount.JetTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.Arithmetic

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Auxiliary Integers

section

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open OAI.NumberTheory.Transcendence.Arith Real OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

private theorem step_eq (v : FinPlace ℚ) : OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (.fin v) = step v := by
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  change OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v.place = _
  rw [OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_fin, he, Nat.cast_one, div_one]
  rfl

theorem rounding (f : StandardArithmetic.Cost ℚ) (hf : ∀ v, 0 ≤ f v) (N : ℤ) (hN : 0 < N) :
    ∃ r : ℚ, r ≠ 0 ∧ height r ≤ StandardArithmetic.mean f ∧
      ∀ v : Place ℚ, ¬ v.IsInf →
        |logv v r| ≤ f v ∧ |logv v r| ≤ OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step v + f v / N ∧
        ∀ y, |logv v y| ≤ f v → ∃ n : ℤ, -N ≤ n ∧ n ≤ N ∧
          |logv v y + n * logv v r| ≤ f v / N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  let m (v : FinPlace ℚ) := ⌊f (.fin v) / step v⌋
  let k (v : FinPlace ℚ) := ⌈(m v : ℝ) / N⌉
  have hm v : 0 ≤ m v :=
    Int.floor_nonneg.mpr (div_nonneg (hf _) (step_pos v).le)
  have hm' v : m v * step v ≤ f (.fin v) :=
    (le_div_iff₀ (step_pos v)).mp (Int.floor_le _)
  let g (v : Place ℚ) : ℝ :=
    match v with
    | .inf _ => 0
    | .fin w => k w * step w
  have hg v : 0 ≤ g v := by
    cases v with
    | inf => exact le_rfl
    | fin v =>
      have hk : 0 ≤ k v :=
        Int.ceil_nonneg (div_nonneg (by exact_mod_cast hm v) (by positivity))
      exact mul_nonneg (by exact_mod_cast hk) (step_pos v).le
  have hg' v : g v ≤ f v := by
    cases v with
    | inf => exact hf _
    | fin v =>
      have hk : k v ≤ m v :=
        Int.ceil_le.mpr (div_le_self (by exact_mod_cast hm v) hN1)
      exact le_trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk : (k v : ℝ) ≤ m v) (step_pos v).le) (hm' v)
  have hfl : Light ⇑f := f.hasFiniteSupport
  have hgl : Light g := light_squeeze light_zero hfl hg hg'
  obtain ⟨r, hr, -, hh, he⟩ := exists_prescribed hgl hg (fun v => ⟨_, rfl⟩)
  refine ⟨r, hr, hh.trans (hgl.hasMean.le hfl.hasMean hg'), ?_⟩
  rintro (_ | v) hv
  · exact (hv rfl).elim
  rw [he, abs_neg, abs_of_nonneg (hg (.fin v)), step_eq]
  have hmn : (m v : ℝ) / N * step v ≤ f (.fin v) / N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hm' v) (by positivity)
  refine ⟨hg' (.fin v), ?_, ?_⟩
  · have hk : (k v : ℝ) ≤ (m v : ℝ) / N + 1 := (Int.ceil_lt_add_one _).le
    refine (mul_le_mul_of_nonneg_right hk (step_pos v).le).trans ?_
    rw [add_mul, one_mul, add_comm]
    gcongr
  · intro y hy
    have hy' : |ord v y| ≤ m v := by
      apply Int.le_floor.mpr
      rw [le_div_iff₀ (step_pos v), Int.cast_abs]
      rwa [logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v)] at hy
    obtain ⟨n, hn⟩ := Menu.Truncate.shift hN hy'
    refine ⟨n, n.property.1, n.property.2, ?_⟩
    change |logv _ y + n.val * -(k v * step v)| ≤ _
    rw [logv_fin, mul_neg, ← mul_assoc, ← neg_add, abs_neg, ← add_mul,
      abs_mul, abs_of_pos (step_pos v)]
    push_cast at hn
    exact (mul_le_mul_of_nonneg_right hn (step_pos v).le).trans hmn

theorem grid :
    ∃ v : Place ℚ, ¬ v.IsInf ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ r : ℚ, Whole r ∧ r ≠ 0 ∧ height r ≤ L ∧ |L + logv v r| ≤ 1 := by
  classical
  obtain ⟨⟨v, hv⟩⟩ := (inferInstance : Nonempty (PPlace ℚ 2))
  have hlog : logv (.fin v) 2 = -log 2 := by
    simpa [hv, step] using logv_prime v v
  have hh : height (2 : ℚ) = log 2 := by
    have := height_intCast ℚ 2
    rw [Int.norm_eq_abs] at this
    norm_num at this
    exact this
  have hpos : 0 < log 2 := log_pos (by norm_num)
  refine ⟨.fin v, Place.not_isInf_fin _, fun L hL => ?_⟩
  let n := ⌊L / log 2⌋₊
  have hn : (n : ℝ) * log 2 ≤ L :=
    (le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg hL hpos.le))
  refine ⟨2 ^ n, ⟨2 ^ n, by simp⟩, by positivity, ?_, ?_⟩
  · rwa [height_pow, hh]
  · rw [logv, map_pow, Real.log_pow, ← logv, hlog, mul_neg, ← sub_eq_add_neg,
      abs_of_nonneg (sub_nonneg.mpr hn)]
    have hlt : L < ((n : ℝ) + 1) * log 2 :=
      (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one _)
    linarith only [hlt, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

end
end
end

-- Transfer Of Auxiliaries

section

open OAI.NumberTheory.EffectiveVojta.ManySortedModel

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
class AuxiliaryLaws (M : ManySortedModel C) [M.Basic] : Prop where
  zero : Whole (0 : M.Q)
  one : Whole (1 : M.Q)
  mul {x y : M.Q} : Whole x → Whole y → Whole (x * y)
  den (x : M.Q) :
    ∃ r : M.Q, r ≠ 0 ∧ Whole r ∧ M.height r ≤ M.height x ∧ Whole (x * r) ∧
      ∀ v : M.Place .rat, ¬v.IsInf → M.logAbs r v = -max (M.logAbs x v) 0
  rounding (f : M.Cost .rat) :
    (∀ v, 0 ≤ f v) → ∀ (N : M.Z), 0 < N →
      ∃ r : M.Q, r ≠ 0 ∧ M.height r ≤ M.mean f ∧
        ∀ v : M.Place .rat, ¬v.IsInf →
          |M.logAbs r v| ≤ f v ∧ |M.logAbs r v| ≤ v.step + f v / M.ofInt N ∧
          ∀ y, |M.logAbs y v| ≤ f v → ∃ n : M.Z, -N ≤ n ∧ n ≤ N ∧
            |M.logAbs y v + M.ofInt n * M.logAbs r v| ≤ f v / M.ofInt N
  grid : ∃ v : M.Place .rat, ¬v.IsInf ∧ ∀ L : M.R, 0 ≤ L →
    ∃ r : M.Q, Whole r ∧ r ≠ 0 ∧ M.height r ≤ L ∧ |L + M.logAbs r v| ≤ 1

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def auxiliaryLaws : ManySortedModel.Event (fun M : ManySortedModel C => ∀ [M.Basic], AuxiliaryLaws M) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.fn Fam.rat (Tag.atom 1000120000803001457) (fun c => 1))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.all (A := Fam.rat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))))
  let code3 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat) (Shallow.F.ex (A := Fam.rat) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := Fam.rat) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat (Fam.arr Fam.rat Fam.rat)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.all (A := Fam.rat.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))))))))))))
  let code4 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.rat.cost) (Shallow.F.imp (Shallow.F.all (A := Fam.rat.place) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))) (Shallow.F.all (A := Fam.int) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.prop)) (Tag.atom 1000114000449) (fun c a b => a < b)) (Shallow.T.fn Fam.int (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.ex (A := Fam.rat) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := Fam.rat) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost Fam.real) (Tag.atom 161775225832663434959261219) (fun x => StandardArithmetic.mean)) (Shallow.T.var Shallow.V.zero.succ.succ)))) (Shallow.F.all (A := Fam.rat.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.real) (Tag.atom 161775231832732435215261530) (fun x => Vojta.Geometry.ArithmeticJacobian.step)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ.succ)))))) (Shallow.F.all (A := Fam.rat) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.F.ex (A := Fam.int) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.int) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int (Fam.arr Fam.int Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.var Shallow.V.zero.succ.succ))))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero.succ.succ.succ))) (Shallow.T.var Shallow.V.zero.succ.succ))))))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000109000732001360) (fun c a b => a / b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.int Fam.real) (Tag.atom 489419801062683034652203826) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ.succ.succ.succ)))))))))))))))))))))
  let code5 : Shallow.F (C := C) [] :=
    (Shallow.F.ex (A := Fam.rat.place) (Shallow.F.and (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.all (A := Fam.real) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero))) (Shallow.F.ex (A := Fam.rat) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.prop) (Tag.atom 384034051398762755478996687) (fun x => World.Whole)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.imp (Shallow.F.eq (A := Fam.rat) (Shallow.T.var Shallow.V.zero) (Shallow.T.fn Fam.rat (Tag.atom 1000134001253004122004737) (fun c => 0))) Shallow.F.false) (Shallow.F.and (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.real) (Tag.atom 595495112736654585685582174) (fun x => Transcendence.Arith.height)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.prop)) (Tag.atom 1000114000434) (fun c a b => a ≤ b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ.succ)))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ.succ)))))) (Shallow.T.fn Fam.real (Tag.atom 1000120000803001457) (fun c => 1))))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?zero)
      (Event.and (Shallow.transfer code1 ?one)
      (Event.and (Shallow.transfer code2 ?mul)
      (Event.and (Shallow.transfer code3 ?den)
      (Event.and (Shallow.transfer code4 ?rounding)
      (Shallow.transfer code5 ?grid)))))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2,ht3,ht4,ht5⟩ := allEvents
    intro _
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
    · exact @ht3
    · exact @ht4
    · exact @ht5
  all_goals dsimp only [code0, code1, code2, code3, code4, code5, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · exact ⟨0, Int.cast_zero⟩
  · exact ⟨1, Int.cast_one⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, Int.cast_mul ..⟩
  · intro x
    obtain ⟨r, hr, hd, hh, hn, he⟩ := OAI.NumberTheory.Vojta.Geometry.Boundary.exists_den x
    refine ⟨r, hr, IsIntegrallyClosed.isIntegral_iff.mp hd, hh,
      IsIntegrallyClosed.isIntegral_iff.mp hn, ?_⟩
    rintro (_ | v) h
    · exact (h rfl).elim
    · exact he v
  · exact World.rounding
  · exact World.grid

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational

end
end
end
