import Conjectures.Erdos.Ms19VojtaProductCount.JetTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.TupleEncoding
import Conjectures.Erdos.Ms19VojtaProductCount.NumberField

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Finite Place Cost

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory .rat]
variable {I : Type} [Fintype I]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def full (y : I → M.Q) : M.Cost .rat :=
  ((∑ i, |M.logAbs (y i)|) - M.arch .rat (∑ i, M.height (y i))) ⊔ 0

variable (y : I → M.Q) {v : M.Place .rat}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem full_inf (hv : v.IsInf) : full y v = 0 := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_left hv,
    sup_eq_right, sub_nonpos]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact Finset.sum_le_sum fun _ _ => v.abs_logAbs_rat_le _

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem full_fin (hv : ¬v.IsInf) : full y v = ∑ i, |M.logAbs (y i) v| := by
  rw [full, Cost.sup_apply, Cost.zero_apply, Cost.sub_apply, arch_apply _ v, ite_eq_right hv,
    sub_zero]
  simp only [Cost.sum_apply, Cost.abs_apply]
  exact sup_eq_left.mpr (Finset.sum_nonneg fun _ _ => abs_nonneg _)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem full_nonneg : 0 ≤ full y := le_sup_right

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem mean_full_le : M.mean (full y) ≤ ∑ i, 2 * M.height (y i) := by
  have h : full y ≤ ∑ i, |M.logAbs (y i)| := Cost.le_iff.mpr fun v => by
    simp only [Cost.sum_apply, Cost.abs_apply]
    by_cases hv : v.IsInf
    · rw [full_inf _ hv]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact (full_fin _ hv).le
  simpa only [mean_sum, mean_abs_logAbs] using M.mean_mono h

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem full_mul_le (z : I → M.Q) (hy : ∀ i, y i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    full (y * z) ≤ full y + full z := Cost.le_iff.mpr fun v => by
  rw [Cost.plus_apply]
  by_cases hv : v.IsInf
  · rw [full_inf _ hv, full_inf _ hv, full_inf _ hv, add_zero]
  rw [full_fin _ hv, full_fin _ hv, full_fin _ hv, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [Pi.mul_apply, M.logAbs_mul (hy i) (hz i), Cost.plus_apply]
    exact abs_add_le _ _

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
class FullLaws (M : ManySortedModel C) [M.Basic] : Prop where
  inf (d : M.N) (y : Vec M) (v : M.Place .rat) : v.IsInf → cost d y v = 0
  zero (y : Vec M) (v : M.Place .rat) : ¬v.IsInf → cost 0 y v = 0
  succ (d : M.N) (y : Vec M) (v : M.Place .rat) :
    ¬v.IsInf → cost (d + 1) y v = cost d y v + |M.logAbs (y d) v|

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def fullLaws : Event (fun M : ManySortedModel C => ∀ [M.Basic], FullLaws M) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := vec) (Shallow.F.all (A := Fam.rat.place) (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr vec (Fam.arr Fam.rat.place Fam.real))) (Tag.atom 284519015526232625500770911) (fun x => World.cost)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0)))))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := vec) (Shallow.F.all (A := Fam.rat.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr vec (Fam.arr Fam.rat.place Fam.real))) (Tag.atom 284519015526232625500770911) (fun x => World.cost)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn Fam.real (Tag.atom 1000134001253004122004737) (fun c => 0))))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := vec) (Shallow.F.all (A := Fam.rat.place) (Shallow.F.imp (Shallow.F.imp (Shallow.F.truth (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.place Fam.prop) (Tag.atom 432884070151403469990325823) (fun x => Transcendence.Arith.Place.IsInf)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr vec (Fam.arr Fam.rat.place Fam.real))) (Tag.atom 284519015526232625500770911) (fun x => World.cost)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr vec (Fam.arr Fam.rat.place Fam.real))) (Tag.atom 284519015526232625500770911) (fun x => World.cost)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real (Fam.arr Fam.real Fam.real)) (Tag.atom 1000118000778001419) (fun c a b => max a b)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero.succ.succ)))) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000119000788001423) (fun c a => -a)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat.cost (Fam.arr Fam.rat.place Fam.real)) (Tag.atom 161775217832608434845261154) (fun c f v => f v)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.rat Fam.rat.cost) (Tag.atom 262258640031860251577660148) (fun x => StandardArithmetic.logAbs)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ) (Shallow.T.var Shallow.V.zero.succ.succ)))) (Shallow.T.var Shallow.V.zero))))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?inf)
      (Event.and (Shallow.transfer code1 ?zero)
      (Shallow.transfer code2 ?succ))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2⟩ := allEvents
    intro _
    constructor
    · exact @ht0
    · exact @ht1
    · exact @ht2
  all_goals dsimp only [code0, code1, code2, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · change ∀ (d : ℕ) (y : ℕ → ℚ) (v : Transcendence.Arith.Place ℚ), v.IsInf → World.cost d y v = 0
    rintro d y (_ | v) h
    · rfl
    · exact (OAI.NumberTheory.Transcendence.Arith.Place.not_isInf_fin _ h).elim
  · change ∀ (y : ℕ → ℚ) (v : Transcendence.Arith.Place ℚ), ¬v.IsInf → World.cost 0 y v = 0
    rintro y (_ | v) h
    · exact (h rfl).elim
    · simp [World.cost, OAI.NumberTheory.Vojta.Geometry.Boundary.full]
  · change ∀ (d : ℕ) (y : ℕ → ℚ) (v : Transcendence.Arith.Place ℚ), ¬v.IsInf → World.cost (d + 1) y v = World.cost d y v + max ((StandardArithmetic.logAbs (y d)) v) (-(StandardArithmetic.logAbs (y d)) v)
    rintro d y (_ | v) h
    · exact (h rfl).elim
    · rw [World.cost, World.cost, OAI.NumberTheory.Vojta.Geometry.Boundary.full, OAI.NumberTheory.Vojta.Geometry.Boundary.full,
        Fin.sum_univ_castSucc]
      rfl

variable [FullLaws M]

omit [M.NumberFieldTheory .rat] in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
private theorem cost_fin (hv : ¬v.IsInf) (d : ℕ) (x : Vec M) :
    cost d x v = ∑ i : Fin d, |M.logAbs (x i.val) v| := by
  induction d with
  | zero => rw [Nat.cast_zero, FullLaws.zero _ _ hv]; simp
  | succ d ih =>
    rw [Nat.cast_succ, FullLaws.succ _ _ _ hv, ih, Fin.sum_univ_castSucc]
    rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem cost_bundle [Packing M .rat] {d : ℕ} (e : I ≃ Fin d) (v : M.Place .rat) :
    cost d (bundle e y) v = full y v := by
  by_cases hv : v.IsInf
  · rw [FullLaws.inf _ _ _ hv, full_inf _ hv]
  rw [cost_fin hv, full_fin _ hv]
  refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
  rw [← bundle_apply e y i]
  rfl

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
