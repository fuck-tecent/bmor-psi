import Conjectures.Erdos.Ms19VojtaProductCount.JetTransfer
import Conjectures.Erdos.Ms19VojtaProductCount.Arithmetic

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Parameter Choice

open OAI.NumberTheory.EffectiveVojta.ManySortedModel

noncomputable section

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

universe u

variable {C : Type u} (M : ManySortedModel C)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
class TowerLaws : Prop where
  zero (x : M.R) : tower 0 x = x
  succ (k : M.N) (x : M.R) : tower (k + 1) x = M.exp (tower k x)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def towerLaws : ManySortedModel.Event (fun M : ManySortedModel C => TowerLaws M) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.real Fam.real)) (Tag.atom 413034406400399758840999289) (fun x k => Real.exp^[k])) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := Fam.real) (Shallow.F.eq (A := Fam.real) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.real Fam.real)) (Tag.atom 413034406400399758840999289) (fun x k => Real.exp^[k])) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat Fam.nat)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.fn Fam.nat (Tag.atom 1000120000803001457) (fun c => 1)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.real Fam.real) (Tag.atom 1000110000753001408) (fun x => Real.exp)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.real Fam.real)) (Tag.atom 413034406400399758840999289) (fun x k => Real.exp^[k])) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?zero)
      (Shallow.transfer code1 ?succ)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    constructor
    · exact @ht0
    · exact @ht1
  all_goals dsimp only [code0, code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
  all_goals intro c
  · intro x; rfl
  · exact fun k x => Function.iterate_succ_apply' Real.exp k x

variable {M} [M.Basic] [TowerLaws M]
variable {H H' B L : M.R}

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
private theorem tower_limited (k : ℕ) {x : M.R} (hx : Limited x) :
    Limited (tower k x) := by
  induction k with
  | zero => rwa [Nat.cast_zero, TowerLaws.zero]
  | succ k ih =>
    rw [Nat.cast_succ, TowerLaws.succ]
    exact ih.exp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
private theorem tower_inverse (k : ℕ) {y : M.R} (hy : Unlimited y) :
    ∃ x, Unlimited x ∧ tower k x = y := by
  induction k generalizing y with
  | zero => exact ⟨y, hy, by rw [Nat.cast_zero, TowerLaws.zero]⟩
  | succ k ih =>
    obtain ⟨x, hx, e⟩ := ih hy.log
    exact ⟨x, hx, by rw [Nat.cast_succ, TowerLaws.succ, e, M.exp_log hy.pos]⟩

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
theorem minor_of_parameters {x : M.R}
    (hH : Unlimited H) (hHH : H ≤ H') (hH' : Modest H H')
    (hB : Limited B) (hL : Little H L)
    (bound : ∀ (n c : M.R) (D : ℕ), 10 ≤ n → B ≤ n → 1 ≤ c →
      T M (n + c) ≤ H' → T M n ≤ D →
      L ≤ H' / T M (n + c) → Little H (H' / c) → x ≤ H' / n) :
    Minor H x := by
  intro k
  have ⟨m, hm⟩ := id hH'
  let n := max (max 10 B) ((k : M.R) * m)
  have n₁ : 10 ≤ n := (le_max_left _ B).trans (le_max_left ..)
  have hn : Limited n :=
    ((Limited.ofNat 10).max hB).max ((Limited.natCast k).mul (Limited.natCast m))

  have eqn : T M = tower ((10 ^ 2 : ℕ) : M.N) := by rw [Nat.cast_pow, Nat.cast_ofNat, T]
  have ⟨D, hD⟩ : Limited (T M n) := eqn ▸ tower_limited (10 ^ 2) hn

  let L' := max L 1
  have L₁ : 1 ≤ L' := le_max_right ..
  have hu : Unlimited (H' / L') := by
    intro t
    rw [lt_div_iff₀ (zero_lt_one.trans_le L₁)]
    exact ((hL.max (Limited.one.little hH)).minor.lt hH.pos t).trans_le hHH
  obtain ⟨z, hz, ez⟩ := tower_inverse (10 ^ 2) hu
  let c := z - n
  have hc : Unlimited c := fun t => lt_sub_iff_add_lt.mpr (hz.gt ((Limited.natCast t).add hn))
  have e : T M (n + c) = H' / L' := by rw [eqn, show n + c = z by dsimp [c]; abel, ez]

  have hx : x ≤ H' / n := by
    refine bound n c D n₁ ((le_max_right 10 B).trans (le_max_left ..)) hc.one_lt.le
      ?_ ((le_abs_self _).trans hD) ?_ ?_
    · rw [e]; exact div_le_self (hH.nonneg.trans hHH) L₁
    · rw [e, div_div_cancel₀ (hH.pos.trans_le hHH).ne']
      exact le_max_left ..
    · rw [div_eq_mul_inv]
      exact hH'.mul_tiny hc.tiny_inv hH.nonneg

  refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ ((by norm_num : (0 : M.R) < 10).trans_le n₁), mul_comm H]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (Nat.cast_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hH.nonneg

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
