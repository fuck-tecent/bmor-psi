import Conjectures.Goldbach.TgfqtLong.Frobenius

/-!
# Affine coordinates and the Frobenius chain map

Intertwine the twisted differential with Frobenius, including the coordinate
faces. Cyclic trace identities pass to the spaces with a smaller radius.
-/

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable (p) (r) (i : I)

def coord (i : I) : Index I := fun j => if j = i then 1 else 0
def downBasis (x : Index I) : TSeries p I r := basic p r (x-coord i)
theorem downBound (x : Index I) :
    ‖downBasis p r i x‖ ≤ 1 * (rad p r x).1 := by
  rw [downBasis,norm_basic,one_mul]
  exact pow_le_pow_right₀ r.hi.le (Nat.mul_le_mul_left p (sum_le_sum
    (f:=x-coord i) (g:=x) fun _ _ => Nat.sub_le _ _))

def down : Op p I r := WeightedC0.mkCLM (downBasis p r i) _ zero_le_one (downBound p r i)

theorem down_basis (u : Index I) : down p r i (basic p r u) = basic p r (u-coord i) :=
  extend_basis _ _ _ _

theorem down_mov : down p r i * mov p r (coord i) = 1 := by
  apply on_basis
  intro x
  change down p r i (mov p r (coord i) (basic p r x)) = basic p r x
  rw [mov_basic,down_basis,add_tsub_cancel_right]

omit [Fintype I] in
theorem coord_le {u : Index I} (h : u i ≠ 0) : coord i ≤ u := by
  intro j
  by_cases hj : j=i
  · subst j
    simp [coord, Nat.one_le_iff_ne_zero.mpr h]
  simp [coord,hj]

theorem keep_E : mov p r (coord i) * down p r i * E p r i = E p r i := by
  apply on_basis
  intro u
  change mov p r (coord i) (down p r i (E p r i (basic p r u))) = E p r i (basic p r u)
  rw [E_basic,map_smul,map_smul]
  by_cases hh : u i = 0
  · simp [hh]
  rw [down_basis,mov_basic,tsub_add_cancel_of_le (coord_le i hh)]

theorem keep_mov {u : Index I} (h : u i ≠ 0) :
    mov p r (coord i) * down p r i * mov p r u = mov p r u := by
  have he : mov p r u = mov p r (coord i) * mov p r (u-coord i) := by
    rw [← mov_add,add_tsub_cancel_of_le (coord_le i h)]
  rw [he,← mul_assoc,mul_assoc _ _ (mov p r (coord i)),down_mov,mul_one]

variable {p r}
theorem mov_inj {A B : Op p I r}
    (h : mov p r (coord i) * A = mov p r (coord i) * B) : A = B := by
  have hc := congrArg (fun v : Op p I r => down p r i * v) h
  simpa only [← mul_assoc,down_mov,one_mul] using hc

variable {T S : Finset I}

omit [Fintype I] in
theorem aff_digit (hq : 0 < Q) (hi : i ∉ T) (hu : i ∉ S) :
    digit Q T (insert i S) + coord i = digit Q T S + Q • coord i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [digit,hi,hu,ite_true,ite_false,mem_insert_self,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,coord]
    simp
    omega
  simp [digit,coord,hj]

theorem push_mov (hq : p ≤ Q) (hi : i ∉ T) (hu : i ∉ S) (m : Index I) :
    drop r (digit Q T S) m hq * mov p r (coord i) =
      mov p r (coord i) * drop r (digit Q T (insert i S)) m hq := by
  have hq0 := (Fact.out : p.Prime).pos.trans_le hq
  rw [drop_mov,mov_drop _ _ _ _ hq (digit_lt _ _ hq0)]
  apply on_basis
  intro x
  apply WeightedC0.ext
  intro v
  change matrixEntry _ v x = matrixEntry _ v x
  rw [drop_entry,drop_entry]
  have hh : x + (m + coord i) = Q • v + digit Q T S ↔
      x + (m + Q • coord i) = Q • v + digit Q T (insert i S) := by
    conv_rhs => rw [← add_left_inj (coord i),add_assoc (Q • v),aff_digit i hq0 hi hu,
      ← add_assoc (Q • v),add_assoc x,add_right_comm m,← add_assoc x]
    rw [add_left_inj]
  simp only [hh]

theorem act_mov (hq : p ≤ Q) (hi : i ∉ T) (hu : i ∉ S)
    (e : Expansion p I r) (he : e.fits Q) :
    e.act (digit Q T S) hq * mov p r (coord i) =
      mov p r (coord i) * e.act (digit Q T (insert i S)) hq := by
  rw [Expansion.act,Expansion.act,← (e.op_sum _ hq he).tsum_mul_right,
    ← (e.op_sum _ hq he).tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [Expansion.elem,Expansion.elem,smul_mul_assoc,mul_smul_comm,push_mov i hq hi hu]

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

theorem keep_eta {m : Index I} {x : ℂ_[p]} (k : I) (hx : ‖x‖ ≤ 1)
    (h : good p r (total m)) :
    mov p r (coord k) * down p r k * ((m k:ℂ_[p]) • eta r x m) =
      (m k:ℂ_[p]) • eta r x m := by
  by_cases h0 : m k = 0
  · simp [h0]
  rw [mul_smul_comm,eta,← (eta_sum hx h).tsum_mul_left]
  congr 1
  refine tsum_congr fun l => ?_
  rw [tailOp,mul_smul_comm,keep_mov]
  rw [Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) h0

theorem keep_twisted (h : supported p r W univ a) (hi : i ∉ T) :
    mov p r (coord i) * down p r i * twistedE r T a W i = twistedE r T a W i := by
  rw [twistedE,connection,shiftE,half,ite_eq_right hi,zero_smul,add_zero,mul_add,keep_E,mul_sum]
  exact congrArg _ (sum_congr rfl fun j hj => keep_eta i (h.1 j hj) (h.2 j hj))

omit [Fintype I] in
theorem tor_digit {j : I} (h : j ∈ T) :
    digit Q T (insert j S) = digit Q T S := by
  funext i
  by_cases hi : i=j
  · subst i; simp [digit,h]
  simp [digit,hi]

theorem tor_operator {j : I} (h : j ∈ T) (hd : 0 < d) :
    e.operator hd T (insert j S) = e.operator hd T S := by
  rw [Expansion.operator,Expansion.operator,tor_digit h]

theorem mov_operator (hd : 0 < d) (hj : i ∉ T) (hs : i ∉ S) (he : e.fits (p^d)) :
    e.operator hd T S * mov p r (coord i) =
      mov p r (coord i) * e.operator hd T (insert i S) :=
  act_mov i _ hj hs _ he

theorem act_all (hd : 0 < d) (he : e.fits (p^d)) {A : Op p I r} (ha : raising A i)
    (hc : ((p:ℂ_[p])^d) • (A * e.operator hd T ∅) = e.operator hd T ∅ * A) (hi : i ∉ S) :
    ((p:ℂ_[p])^d) • (A * e.operator hd T S) = e.operator hd T S * A := by
  induction S using Finset.induction_on with
  | empty => exact hc
  | @insert j s hj ih =>
    rw [mem_insert,not_or] at hi
    by_cases ht : j ∈ T
    · rw [tor_operator ht]
      exact ih hi.2
    have hx : A * mov p r (coord j) = mov p r (coord j) * A := by
      rw [ha (coord j)]; simp [coord,hi.1]
    apply mov_inj j
    rw [mul_smul_comm,← mul_assoc,← hx,mul_assoc A,← mov_operator hd ht hj he,
      ← mul_assoc A,← smul_mul_assoc,ih hi.2,mul_assoc,hx,← mul_assoc,mov_operator hd ht hj he,
      mul_assoc]

def deriv (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    Op p I r :=
  if i ∈ T then twistedE r T a W i else down p r i * twistedE r T a W i

theorem deriv_comm (hd : 0 < d) (he : e.fits (p^d)) (h : supported p r W univ a)
    (hc : ((p:ℂ_[p])^d) • (twistedE r T a W i * e.operator hd T ∅) =
      e.operator hd T ∅ * twistedE r T a W i) (hi : i ∉ S) :
    ((p:ℂ_[p])^d) • (deriv r T a W i * e.operator hd T S) =
      e.operator hd T (insert i S) * deriv r T a W i := by
  have hh := act_all hd he (conn_raise T i univ h.1 h.2) hc hi
  rw [deriv]
  split
  next ht =>
    rw [tor_operator ht]
    exact hh
  next ht =>
    apply mov_inj i
    rw [mul_smul_comm,← mul_assoc,← mul_assoc,keep_twisted h ht,← mul_assoc,
      ← mov_operator hd ht hi he, mul_assoc _ _ (down .. * _),← mul_assoc (mov ..),
      keep_twisted h ht]
    exact hh

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

theorem deriv_move (hd : 0 < d) (he : e.fits (p^d)) (h : supported p r W univ a)
    (hc : ((p:ℂ_[p])^d) • (twistedE r T a W i * e.operator hd T ∅) =
      e.operator hd T ∅ * twistedE r T a W i) (hi : i ∉ S) :
    deriv r T a W i * Reduction.L hd T e S =
      Reduction.L hd T e (insert i S) * deriv r T a W i := by
  have hn : S.card < Fintype.card I := card_lt_univ_of_notMem hi
  have hk : Fintype.card I - S.card = Fintype.card I - (insert i S).card + 1 := by
    rw [card_insert_of_notMem hi]; omega
  rw [Reduction.L,Reduction.L,hk,mul_add,mul_one,pow_add,mul_smul_comm,
    smul_mul_assoc,mul_smul,deriv_comm hd he h hc hi]

variable (p)
def arrow (a : J → ℂ_[p]) (W : J → Index I) (r : Radius) (T : Finset I)
    (c : Finset I → I → ℂ_[p]) (U S : Finset I) : Op p I r :=
  ∑ i : I, if i ∉ S ∧ U = insert i S then c S i • deriv r T a W i else 0
variable {p}

theorem arrow_comm (hd : 0 < d) (he : e.fits (p^d)) (h : supported p r W univ a)
    (hc : ∀ i, ((p:ℂ_[p])^d) • (twistedE r T a W i * e.operator hd T ∅) =
      e.operator hd T ∅ * twistedE r T a W i) (c : Finset I → I → ℂ_[p])
    (U S : Finset I) :
    arrow p a W r T c U S * Reduction.L hd T e S =
      Reduction.L hd T e U * arrow p a W r T c U S := by
  rw [arrow,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  next h' =>
    rw [smul_mul_assoc,mul_smul_comm,h'.2,deriv_move hd he h (hc i) h'.1]
  next => simp

theorem all_comm (ho : Odd p) (hd : 0 < d) (x : J → FF p d 1)
    (hx : ∀ j, good p r (total (W j))) :
    let a := fun j => lift p d 1 (x j)
    ∃ e : Expansion p I r, e.realizes d a W ∧
      ∀ (T : Finset I) (c : Finset I → I → ℂ_[p]) (U S : Finset I),
        arrow p a W r T c U S * Reduction.L hd T e S =
          Reduction.L hd T e U * arrow p a W r T c U S := by
  intro a
  obtain ⟨f,hf,hc⟩ := returned ho hd x hx
  have h : supported p r W univ a := ⟨fun _ _ => lift_bound _,fun j _ => hx j⟩
  exact ⟨f,hf, fun T => arrow_comm hd hf.1 h (hc T)⟩

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable {B : Type} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ_[p] B] [CompleteSpace B]
  {z : B}

def expTerm (p : ℕ) [Fact p.Prime] [NormedAlgebra ℂ_[p] B] (z : B) (k : ℕ) : B :=
  (k.factorial:ℂ_[p])⁻¹ • z^k

def stretch (p : ℕ) : ℝ := (p:ℝ)^(1/((p:ℝ)-1:ℝ))

theorem stretch_pos (p : ℕ) [Fact p.Prime] : 0 < stretch p :=
  Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

omit [NormOneClass B] [NormedAlgebra ℂ_[p] B] [CompleteSpace B] in
theorem stretch_bound (hz : ‖z‖ < ‖dworkGamma p‖) : stretch p * ‖z‖ < 1 := by
  refine (mul_lt_mul_of_pos_left hz (stretch_pos p)).trans_eq ?_
  rw [stretch,norm_dworkGamma,← Real.rpow_add (Nat.cast_pos.mpr (Fact.out : p.Prime).pos),
    neg_div,add_neg_cancel,Real.rpow_zero]

omit [CompleteSpace B] in
theorem exp_bound (p : ℕ) [Fact p.Prime] [NormedAlgebra ℂ_[p] B] (z : B) (k : ℕ) :
    ‖expTerm p z k‖ ≤ (stretch p * ‖z‖)^k := by
  have hf := norm_div_factorial_le (1:ℂ_[p]) k
  rw [one_pow,one_div,norm_one,one_mul] at hf
  rw [expTerm,norm_smul,mul_pow]
  exact mul_le_mul hf (norm_pow_le _ _) (norm_nonneg _) (by exact pow_nonneg (stretch_pos p).le _)

theorem exp_sum (hz : ‖z‖ < ‖dworkGamma p‖) : Summable (expTerm p z) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one
    (mul_nonneg (stretch_pos p).le (norm_nonneg z)) (stretch_bound hz)) (exp_bound p z)

theorem exp_unit [IsUltrametricDist B] (hz : ‖z‖ < ‖dworkGamma p‖) :
    IsUnit (NormedSpace.exp z) := by
  have he : ‖1 - NormedSpace.exp z‖ < 1 := by
    rw [NormedSpace.exp_eq_tsum ℂ_[p]]
    change ‖1 - ∑' k, expTerm p z k‖ < 1
    rw [(exp_sum hz).tsum_eq_zero_add,show expTerm p z 0 = 1 from by simp [expTerm],
      sub_add_cancel_left,norm_neg]
    apply lt_of_le_of_lt _ (stretch_bound hz)
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro i
    refine (exp_bound p z _).trans ?_
    exact pow_le_of_le_one (mul_nonneg (stretch_pos p).le (norm_nonneg _))
      (stretch_bound hz).le (by omega)
  refine ⟨Units.oneSub _ he,?_⟩
  simp

variable {G Y : B}

omit [NormOneClass B] [NormedAlgebra ℂ_[p] B] [CompleteSpace B] in
theorem power_slide (hg : G*z = z*G + Y) (hy : Commute Y z) (k : ℕ) :
    G*z^(k+1) - z^(k+1)*G = (k+1) • (z^k*Y) := by
  induction k with
  | zero => simp [hg]
  | succ k ih =>
    rw [pow_succ' z (k+1),← mul_assoc,hg,add_mul,mul_assoc z,mul_assoc z, add_sub_right_comm,
      ← mul_sub,ih,mul_smul_comm,← mul_assoc,← pow_succ', (hy.pow_right _).eq, add_smul (k+1) 1,
      one_smul]

theorem exp_slide (hg : G*z = z*G + Y) (hy : Commute Y z)
    (hz : ‖z‖ < ‖dworkGamma p‖) :
    G * NormedSpace.exp z = NormedSpace.exp z * (G + Y) := by
  rw [NormedSpace.exp_eq_tsum ℂ_[p]]
  change G * (∑' k, expTerm p z k) = (∑' k, expTerm p z k) * (G+Y)
  have hs := exp_sum hz
  have hh : ∀ k, G*expTerm p z (k+1) - expTerm p z (k+1)*G = expTerm p z k * Y := by
    intro k
    have hn : ((k+1:ℕ):ℂ_[p]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    rw [expTerm,expTerm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← smul_sub,
      power_slide hg hy,← Nat.cast_smul_eq_nsmul ℂ_[p],smul_smul,Nat.factorial_succ,
      Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  rw [mul_add,← sub_eq_iff_eq_add',← hs.tsum_mul_left,← hs.tsum_mul_right,← hs.tsum_mul_right,
    ← (hs.mul_left G).tsum_sub (hs.mul_right G),
    ((hs.mul_left G).sub (hs.mul_right G)).tsum_eq_zero_add]
  rw [show expTerm p z 0 = 1 from by simp [expTerm],mul_one,one_mul,sub_self,zero_add]
  exact tsum_congr hh

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

theorem op_ultra (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :
    IsUltrametricDist (Op p I r) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro F G
  refine ContinuousLinearMap.opNorm_le_bound _
    (le_max_of_le_left (norm_nonneg F)) fun x => ?_
  rw [add_apply,max_mul_of_nonneg _ _ (norm_nonneg _)]
  exact (WeightedC0.norm_add_le_max _ _).trans (max_le_max (F.le_opNorm x) (G.le_opNorm x))

theorem op_one (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (r : Radius) :
    NormOneClass (Op p I r) := by
  let : Nontrivial (TSeries p I r) :=
    ⟨basic p r 0,0,fun h => by
      have hu := norm_basic (p:=p) r (0:Index I)
      rw [h,norm_zero] at hu
      exact (rad p r (0:Index I)).2.ne' hu.symm⟩
  infer_instance

def correction (r : Radius) (x : ℂ_[p]) (m : Index I) : Op p I r :=
  ∑' k : ℕ, tailOp r x m (dworkACoeff p) (k+1)

variable {m : Index I} {a : ℂ_[p]}

theorem gamma_pos (p : ℕ) [Fact p.Prime] : 0 < ‖dworkGamma p‖ := by
  rw [norm_dworkGamma]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem correction_lt (ha : ‖a‖ ≤ 1) (h : good p r (total m)) :
    ‖correction r a m‖ < ‖dworkGamma p‖ := by
  let : IsUltrametricDist (Op p I r) := op_ultra _ _ _
  have hh : r.r^(p*total m) < maxDist p := h
  have hx := pow_pos r.pos (p*total m)
  have hp := zero_lt_one.trans (high p)
  have hu := (div_lt_one hp).mpr hh
  apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right (gamma_pos p) hu)
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro k
  exact (tail_norm (k+1) ha).trans ((tail_geom hx hh k).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) hu.le (by omega))
      (norm_nonneg _)))

theorem correct_sum (ha : ‖a‖ ≤ 1) (h : good p r (total m)) :
    Summable fun k : ℕ => tailOp r a m (dworkACoeff p) (k+1) := by
  apply (summable_nat_add_iff 1).mpr
  exact Summable.of_norm_bounded (tail_sum (pow_pos r.pos _) h) fun k => tail_norm k ha

theorem movable {F : Op p I r} (hu : ∀ v, Commute F (mov p r v))
    {c : ℕ → ℂ_[p]} {L : ℕ → ℕ} (hs : Summable (fun k => tailOp r a m c (L k))) :
    Commute F (∑' k, tailOp r a m c (L k)) := by
  change _ * _ = _ * _
  rw [← hs.tsum_mul_left,← hs.tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [tailOp,mul_smul_comm,smul_mul_assoc,(hu _).eq]

theorem move_correct (ha : ‖a‖ ≤ 1) (h : good p r (total m)) (v : Index I) :
    Commute (correction r a m) (mov p r v) :=
  (movable (mov_comm p r v) (correct_sum ha h)).symm

theorem term_change {i : I} {G : Op p I r} (hg : raising G i) (k : ℕ) :
    G * tailOp r a m (dworkACoeff p) k -
      tailOp r a m (dworkACoeff p) k * G =
        (m i:ℂ_[p]) • tailOp r a m (dworkEtaCoeff p) k := by
  simp only [tailOp,mul_smul_comm,smul_mul_assoc,hg _, smul_add,add_sub_cancel_left,
    smul_smul,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,dworkEtaCoeff]
  congr 1
  ring

theorem correct_change {i : I} {G : Op p I r} (hg : raising G i)
    (ha : ‖a‖ ≤ 1) (h : good p r (total m)) :
    G * correction r a m - correction r a m * G =
      (m i:ℂ_[p]) • (eta r a m - (dworkGamma p * a) • mov p r m) := by
  have hs := correct_sum ha h
  have hh := eta_sum ha h
  have ht : tailOp r a m (dworkEtaCoeff p) 0 = (dworkGamma p * a) • mov p r m := by
    simp [tailOp]
  rw [correction,← hs.tsum_mul_left,← hs.tsum_mul_right,
    ← (hs.mul_left G).tsum_sub (hs.mul_right G),eta,hh.tsum_eq_zero_add,ht, add_sub_cancel_left,
    ← ((summable_nat_add_iff 1).mpr hh).tsum_const_smul]
  exact tsum_congr fun k => term_change hg _

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

variable {b : J → ℂ_[p]}

def point (r : Radius) (a : ℂ_[p]) (m : Index I) : Op p I r :=
  (dworkGamma p * a) • mov p r m

def plain (r : Radius) (T : Finset I) (a : J → ℂ_[p]) (W : J → Index I) (i : I) :
    Op p I r :=
  shiftE p r T i + ∑ j, (W j i:ℂ_[p]) • point r (a j) (W j)

def adjust (r : Radius) (a b : J → ℂ_[p]) (W : J → Index I) : Op p I r :=
  ∑ j, (correction r (a j) (W j) + point r (a j - b j) (W j))

def near (r : Radius) (a b : J → ℂ_[p]) (W : J → Index I) :=
  ∀ j, ‖a j - b j‖ * r.r ^ (p * total (W j)) < 1

theorem adjust_small (h : supported p r W univ a) (hb : near r a b W) :
    ‖adjust r a b W‖ < ‖dworkGamma p‖ := by
  let : IsUltrametricDist (Op p I r) := op_ultra _ _ _
  have hp (j : J) : ‖point r (a j - b j) (W j)‖ < ‖dworkGamma p‖ := by
    rw [point,norm_smul,norm_mul,mul_assoc]
    exact mul_lt_of_lt_one_right (gamma_pos p)
      ((mul_le_mul_of_nonneg_left (mov_norm ..) (norm_nonneg _)).trans_lt (hb j))
  unfold adjust
  generalize (univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,norm_zero];exact gamma_pos p
  | @insert j s hj ih =>
    rw [sum_insert hj]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (correction_lt (h.1 j (mem_univ _)) (h.2 j (mem_univ _))) (hp j))

theorem adjust_movable (h : supported p r W univ a) (b : J → ℂ_[p]) (v : Index I) :
    Commute (adjust r a b W) (mov p r v) := by
  change _ * _ = _ * _
  rw [adjust,sum_mul,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [add_mul,mul_add,(move_correct (h.1 j hj) (h.2 j hj) v).eq,point,smul_mul_assoc,
    mul_smul_comm,(mov_comm ..).eq]

theorem plain_raising (r : Radius) (T : Finset I) (b : J → ℂ_[p]) (W : J → Index I) (i : I) :
    raising (plain r T b W i) i := by
  intro v
  rw [plain,add_mul,mul_add,base_raise _ _ _ _ v,sum_mul,mul_sum,add_right_comm]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [point,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,(mov_comm ..).eq]

theorem plain_delta {G : Op p I r} (hg : raising G i)
    {m : Index I} {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hw : good p r (total m)) :
    G * (correction r x m + point r (x-y) m) - (correction r x m + point r (x-y) m) * G =
        (m i:ℂ_[p]) • (eta r x m - point r y m) := by
  rw [mul_add,add_mul,add_sub_add_comm,correct_change hg hx hw,point,point,
    mul_smul_comm,smul_mul_assoc,hg m,smul_add,add_sub_cancel_left,smul_comm (dworkGamma p * _),
    ← smul_add,mul_sub,sub_smul,sub_add_sub_cancel]

theorem difference (h : supported p r W univ a) (b : J → ℂ_[p]) (T : Finset I) (i : I) :
    plain r T b W i * adjust r a b W =
      adjust r a b W * plain r T b W i + (twistedE r T a W i - plain r T b W i) := by
  rw [← sub_eq_iff_eq_add',adjust,mul_sum,sum_mul,← sum_sub_distrib]
  trans ∑ j, (W j i:ℂ_[p]) • (eta r (a j) (W j) - point r (b j) (W j))
  · exact sum_congr rfl fun j hj => plain_delta (plain_raising r T b W i) (h.1 j hj) (h.2 j hj)
  simp only [twistedE,connection,plain,smul_sub,sum_sub_distrib,add_sub_add_left_eq_sub]

theorem delta_comm (h : supported p r W univ a) (b : J → ℂ_[p]) (T : Finset I) (i : I) :
    Commute (twistedE r T a W i - plain r T b W i) (adjust r a b W) := by
  apply Commute.symm
  simp only [twistedE,connection,plain,add_sub_add_left_eq_sub,← sum_sub_distrib]
  change _ * _ = _ * _
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hs : Commute (adjust r a b W) (eta r (a j) (W j)) :=
    movable (adjust_movable h b) (L:=id) (eta_sum (h.1 j hj) (h.2 j hj))
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hs.eq,point,
    (adjust_movable h b (W j)).eq]

def simple (r : Radius) (T : Finset I) (b : J → ℂ_[p]) (W : J → Index I) (i : I) : Op p I r :=
  if i ∈ T then plain r T b W i else down p r i * plain r T b W i

theorem keep_plain (b : J → ℂ_[p]) (W : J → Index I) (r : Radius) (hi : i ∉ T) :
    mov p r (coord i) * down p r i * plain r T b W i = plain r T b W i := by
  rw [plain,shiftE,half,ite_eq_right hi,zero_smul,add_zero,mul_add,keep_E,mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : W j i = 0
  · simp [h]
  rw [point,mul_smul_comm,mul_smul_comm,keep_mov p r i h]

theorem one_transform (h : supported p r W univ a) (hb : near r a b W)
    (T : Finset I) (i : I) :
    plain r T b W i * NormedSpace.exp (adjust r a b W) =
      NormedSpace.exp (adjust r a b W) * twistedE r T a W i := by
  let : NormOneClass (Op p I r) := op_one _ _ _
  rw [exp_slide (difference h b T i) (delta_comm h b T i) (adjust_small h hb), add_sub_cancel]

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

namespace Reduction

variable {b : ℕ} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem map_before_sum {K : Type} {u : K → PosReal} (F : Maps p w' u)
    (G : A → Maps p w w') : F.comp (∑ i, G i) = ∑ i, F.comp (G i) := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply,sum_apply,map_sum]

omit [DecidableEq A] in
theorem map_after_sum {K : Type} {u : K → PosReal} (F : A → Maps p w' u)
    (G : Maps p w w') : (∑ i, F i).comp G = ∑ i, (F i).comp G := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply,sum_apply]

end Reduction
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

namespace Reduction

variable {b : ℕ} [Fintype A] [DecidableEq A]
    {D : A → A → Maps p w w} {t : A} {G : A → Maps p w w'}

theorem push_power {w₁ : I → PosReal} {w₂ : J → PosReal} (R : Maps p w₁ w₂)
    {B : Maps p w₁ w₁} {C : Maps p w₂ w₂}
    (h : R.comp B = C.comp R) (n : ℕ) :
    R.comp (B^n) = (C^n).comp R := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def,← ContinuousLinearMap.comp_assoc,ih,
      ContinuousLinearMap.comp_assoc,h,← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.mul_def]

end Reduction
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

namespace Reduction

variable {b : ℕ} [Fintype A] [DecidableEq A]
    {D : A → A → Maps p w w} {t : A} {G : A → Maps p w w'}

variable {H : I → PosReal}

theorem conjugate_trace {F Z : Maps p w w} (U : (Maps p w w)ˣ) (hc : F * U.val = U.val * Z)
    (hf : IsNuclear F) (n : ℕ) : nuclearTrace (Z^(n+1)) = nuclearTrace (F^(n+1)) := by
  have he : F^(n+1) * U.val = U.val * Z^(n+1) := (SemiconjBy.pow_right hc.symm _).symm
  have hpow : IsNuclear (F^(n+1)) := by
    rw [pow_succ']
    exact hf.comp_right _
  have he' : Z^(n+1) = (U⁻¹).val * (F^(n+1) * U.val) := by
    rw [he,← mul_assoc,Units.inv_mul,one_mul]
  have hu : IsNuclear (F^(n+1) * U.val) := hpow.comp_right _
  rw [he',ContinuousLinearMap.mul_def,← nuclearTrace_comp_comm hu _,← ContinuousLinearMap.mul_def,
    mul_assoc,Units.mul_inv,mul_one]

end Reduction
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Narrow

variable {r l : Radius}

abbrev Grows (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (l r : Radius) :=
  Maps p (rad p l (I:=I)) (rad p r (I:=I))

def includeMap (p : ℕ) [Fact p.Prime] (I : Type) [Fintype I] (h : l.r ≤ r.r) :
    Grows p I r l :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f.toFun,squeeze_zero
        (f:=fun i => ‖f i‖ * (rad p l i).1) (g:=fun i => ‖f i‖ * (rad p r i).1)
        (fun i => mul_nonneg (norm_nonneg _) (rad p l i).2.le)
        (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.pos.le h _) (norm_nonneg _))
        f.tendsto_zero⟩
      map_add' := fun _ _ => WeightedC0.ext (fun _ => rfl)
      map_smul' := fun _ _ => WeightedC0.ext (fun _ => rfl) }
    1 fun f => (WeightedC0.norm_le_iff (by positivity)).mpr fun i =>
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.pos.le h _) (norm_nonneg (f i))).trans
        ((WeightedC0.term_le_norm f i).trans_eq (one_mul _).symm)

variable (h : l.r ≤ r.r) (hp : r.r^2 ≤ l.r^p)

theorem inc_basic (u : Index I) :
    includeMap p I h (basic p r u) = basic p l u := WeightedC0.ext fun _ => rfl

end Narrow
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Narrow

variable {r l : Radius}

variable {K : Type} {z : K → PosReal}

omit [Fintype I] in
theorem tsum_then (x : A → Maps p w' z) (y : Maps p w w') (h : Summable x) :
    (∑' i, x i).comp y = ∑' i, (x i).comp y :=
  ((ContinuousLinearMap.compL ℂ_[p] (WeightedC0 p I w) (WeightedC0 p J w') (WeightedC0 p K z)).flip y).map_tsum h

omit [Fintype I] in
theorem then_tsum (x : Maps p w' z) (y : A → Maps p w w') (h : Summable y) :
    x.comp (∑' i, y i) = ∑' i, x.comp (y i) :=
  (ContinuousLinearMap.compL ℂ_[p] (WeightedC0 p I w) (WeightedC0 p J w') (WeightedC0 p K z) x).map_tsum h

end Narrow
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Narrow
variable {b : J → ℂ_[p]} {l : Radius} (h : l.r ≤ r.r)

omit [Fact p.Prime] in
theorem at_smaller (hw : good p r D) (h : l.r ≤ r.r) : good p l D :=
  (pow_le_pow_left₀ l.pos.le h _).trans_lt hw

theorem supp_less (ha : supported p r W univ a) (h : l.r ≤ r.r) :
    supported p l W univ a :=
  ⟨ha.1,fun j hj => at_smaller (ha.2 j hj) h⟩

omit [Fintype J] in
theorem near_less (hb : near r a b W) (h : l.r ≤ r.r) : near l a b W :=
  fun j => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.pos.le h _) (norm_nonneg _)).trans_lt
    (hb j)

theorem move_nat (m : Index I) :
    (mov p l m).comp (includeMap p I h) = (includeMap p I h).comp (mov p r m) := by
  apply on_basis
  intro x
  change mov p l m (includeMap p I h (basic p r x)) = includeMap p I h (mov p r m (basic p r x))
  rw [inc_basic,mov_basic,mov_basic,inc_basic]

theorem adjust_nat (ha : supported p r W univ a) (b : J → ℂ_[p]) :
    (adjust l a b W).comp (includeMap p I h) = (includeMap p I h).comp (adjust r a b W) := by
  rw [adjust,adjust,Reduction.map_before_sum,Reduction.map_after_sum]
  refine sum_congr rfl fun j hj => ?_
  have hs := correct_sum (ha.1 j hj) (ha.2 j hj)
  have hs' := correct_sum (ha.1 j hj) (at_smaller (ha.2 j hj) h)
  rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,correction,correction,
    tsum_then _ _ hs',then_tsum _ _ hs,point,point,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,move_nat]
  congr 1
  refine tsum_congr fun k => ?_
  rw [tailOp,tailOp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,move_nat]

theorem exp_nat (ha : supported p r W univ a) (hb : near r a b W) :
    (NormedSpace.exp (adjust l a b W)).comp (includeMap p I h) =
      (includeMap p I h).comp (NormedSpace.exp (adjust r a b W)) := by
  let : NormOneClass (Op p I l) := op_one _ _ _
  let : NormOneClass (Op p I r) := op_one _ _ _
  have hs := exp_sum (adjust_small ha hb)
  have hs' := exp_sum (adjust_small (supp_less ha h) (near_less hb h))
  rw [NormedSpace.exp_eq_tsum ℂ_[p],NormedSpace.exp_eq_tsum ℂ_[p]]
  change (∑' k, expTerm p (adjust l a b W) k).comp (includeMap p I h) =
    (includeMap p I h).comp (∑' k, expTerm p (adjust r a b W) k)
  rw [tsum_then _ _ hs',then_tsum _ _ hs]
  refine tsum_congr fun k => ?_
  rw [expTerm,expTerm,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,
    Reduction.push_power _ (adjust_nat h ha b).symm]

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Narrow
variable {b : J → ℂ_[p]} {l : Radius} (h : l.r ≤ r.r)

def chainMap (r : Radius) (b : J → ℂ_[p]) (W : J → Index I) (T : Finset I)
    (c : Finset I → I → ℂ_[p]) (U S : Finset I) : Op p I r :=
  ∑ i : I, if i ∉ S ∧ U = insert i S then c S i • simple r T b W i else 0

theorem degree {c : Finset I → I → ℂ_[p]} (U S : Finset I) :
    chainMap r b W T c U S = 0 ∨ U.card = S.card + 1 := by
  by_cases ht : U.card = S.card + 1
  · exact Or.inr ht
  apply Or.inl
  refine sum_eq_zero fun i _ => ite_eq_right ?_
  rintro ⟨hi,rfl⟩
  exact ht (card_insert_of_notMem hi)

theorem intertwines (ha : supported p r W univ a) (hb : near r a b W)
    (T : Finset I) (c : Finset I → I → ℂ_[p]) (U S : Finset I) :
    chainMap r b W T c U S * NormedSpace.exp (adjust r a b W) =
      NormedSpace.exp (adjust r a b W) * arrow p a W r T c U S := by
  rw [chainMap,arrow,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  next =>
    rw [smul_mul_assoc,mul_smul_comm]
    congr 1
    rw [simple,deriv]
    split
    next => exact one_transform ha hb T j
    next hi =>
      apply mov_inj j
      rw [← mul_assoc,← mul_assoc,keep_plain _ _ _ hi,one_transform ha hb,← mul_assoc,
        ((adjust_movable ha b (coord j)).symm.exp_right).eq,mul_assoc,← mul_assoc (mov ..),
        keep_twisted ha hi]
  next => simp

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof.EvalSum

variable {p : ℕ} [Fact p.Prime]

open Dwork Filter Topology
variable {I J A : Type} {w : I → PosReal} {w' : J → PosReal}

variable [Fintype I] {Q R : ℕ}

namespace Action

variable {r : Radius} {D : ℕ}

variable [Fintype J] {a : J → ℂ_[p]} {W : J → Index I} {d : ℕ}

variable {T S : Finset I} {e : Expansion p I r} {i : I}

open Narrow
variable {b : J → ℂ_[p]} {l : Radius} (h : l.r ≤ r.r)

open Reduction Crystalline

theorem sign_table (b : J → ℂ_[p]) (W : J → Index I) (r : Radius) (T : Finset I)
    (c : Finset I → I → ℂ_[p]) (U S : Finset I) :
    chainMap r b W T c U S = 0 ∨ (-1:ℂ_[p])^U.card = -(-1:ℂ_[p])^S.card :=
  (degree _ _).imp_right fun hh => by rw [hh,pow_succ];ring

theorem is_unit (ha : supported p r W univ a) (hb : near r a b W) :
    IsUnit (NormedSpace.exp (adjust r a b W)) := by
  let : NormOneClass (Op p I r) := op_one _ _ _
  let : IsUltrametricDist (Op p I r) := op_ultra _ _ _
  exact exp_unit (adjust_small ha hb)

end Action
end TgfqtLongProof.EvalSum
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

abbrev PS (p : ℕ) [Fact p.Prime] := PowerSeries ℂ_[p]

abbrev entire (f : PS p) := IsPadicEntire p (fun n => PowerSeries.coeff n f)

variable {f g l : PS p}

def formal (f : PS p) := PowerSeries.X * PowerSeries.derivative f

theorem entire.mul (hf : entire f) (hg : entire g) : entire (f*g) := by
  have hf' : PowerSeries.mk (fun n => PowerSeries.coeff n f) = f := by ext; simp
  have hg' : PowerSeries.mk (fun n => PowerSeries.coeff n g) = g := by ext; simp
  simpa only [hf',hg'] using IsPadicEntire.mul hf hg

theorem entire.as_disk (hf : entire f) (r : PosReal) :
    ∃ a : TateDisk p r, TateDisk.toPowerSeries a = f := by
  refine ⟨IsPadicEntire.toTateDisk hf r,?_⟩
  rw [IsPadicEntire.toPowerSeries_toTateDisk]
  ext
  simp

theorem on_disk {r : PosReal} (a : TateDisk p r) :
    TateDisk.toPowerSeries (TateDisk.D a) = formal (TateDisk.toPowerSeries a) := by
  ext n
  rw [TateDisk.coeff_toPowerSeries,TateDisk.coeff_D,formal]
  cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,
      TateDisk.coeff_toPowerSeries,mul_comm,Nat.cast_succ]

theorem gauss {r : PosReal} (a b c : TateDisk p r) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : TateDisk.D a * b - a * TateDisk.D b = c * (a*b)) : ‖c‖ ≤ 1 := by
  have hu := TateDisk.norm_add_le_max (TateDisk.D a * b) (-(a * TateDisk.D b))
  rw [← sub_eq_add_neg,norm_neg,h,TateDisk.norm_mul_eq,TateDisk.norm_mul_eq,TateDisk.norm_mul_eq,
    TateDisk.norm_mul_eq] at hu
  apply (mul_le_mul_iff_left₀ (mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb))).mp
  rw [one_mul]
  exact hu.trans (max_le (mul_le_mul_of_nonneg_right (TateDisk.norm_D_le _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (TateDisk.norm_D_le _) (norm_nonneg _)))

theorem small (hf : entire f) (hg : entire g) (hl : entire l) (h0 : f ≠ 0)
    (h1 : g ≠ 0) (he : formal f*g - f*formal g = l*(f*g))
    (n : ℕ) (r : PosReal) :
    ‖PowerSeries.coeff n l‖ * r.1^n ≤ 1 := by
  obtain ⟨a,rfl⟩ := hf.as_disk r
  obtain ⟨b,rfl⟩ := hg.as_disk r
  obtain ⟨c,rfl⟩ := hl.as_disk r
  rw [TateDisk.coeff_toPowerSeries]
  apply le_trans (TateDisk.term_le_norm c _)
  apply gauss a b c (fun h => h0 (by rw [h,map_zero])) (fun h => h1 (by rw [h,map_zero]))
  apply TateDisk.toPowerSeries_injective
  simp only [map_sub,map_mul,on_disk,he]

theorem finite_entire (h : ∀ᶠ n in atTop, PowerSeries.coeff n f = 0) : entire f := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  intro R hR
  let c (i : ℕ) := ‖PowerSeries.coeff i f‖ * R ^ i
  refine ⟨∑ i ∈ range n, c i,by unfold c;positivity,fun i => ?_⟩
  by_cases hi : i < n
  · exact single_le_sum (f:=c) (fun _ _ => by unfold c;positivity) (mem_range.mpr hi)
  dsimp only
  rw [hn i (le_of_not_gt hi),norm_zero,zero_mul]
  unfold c
  positivity

theorem finite_zero (hf : entire f) (hg : entire g)
    (h0 : f ≠ 0) (h1 : g ≠ 0) (he : formal f*g - f*formal g = l*(f*g))
    (hl : ∀ᶠ n in atTop, PowerSeries.coeff n l = 0)
    (h : PowerSeries.coeff 0 l = 0) : l = 0 := by
  ext n
  rw [map_zero]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact h
  by_contra hc
  have hx := norm_pos_iff.mpr hc
  obtain ⟨R,hR,hR'⟩ := exists_gt (max 1 (1/‖PowerSeries.coeff n l‖)) |>.imp
    fun _ h' => max_lt_iff.mp h'
  have hs := small hf hg (finite_entire hl) h0 h1 he n ⟨R,zero_lt_one.trans hR⟩
  rw [div_lt_iff₀ hx,mul_comm R] at hR'
  exact hR'.not_ge ((mul_le_mul_of_nonneg_left (le_self_pow₀ hR.le hn.ne')
    hx.le).trans hs)

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {f g : PS p}

def signal (s : ℕ → ℂ_[p]) : PS p := PowerSeries.mk fun n => if n = 0 then 0 else s n

theorem coeff_signal (s : ℕ → ℂ_[p]) (n : ℕ) :
    PowerSeries.coeff n (signal s) = if n = 0 then 0 else s n :=
  PowerSeries.coeff_mk n _

def Qualified (s : ℕ → ℂ_[p]) : Prop :=
  ∃ f g : PS p, entire f ∧ entire g ∧ f ≠ 0 ∧ g ≠ 0 ∧
    formal f*g - f*formal g = signal s * (f*g)

variable {s t : ℕ → ℂ_[p]}

theorem formal_mul (f g : PS p) : formal (f*g) = formal f*g + f*formal g := by
  rw [formal,formal,formal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem entire_one : entire (1 : PS p) := by
  refine finite_entire ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [PowerSeries.coeff_one,show n ≠ 0 by omega]

theorem qual_zero : Qualified (fun _ => (0:ℂ_[p])) := by
  refine ⟨1,1,entire_one,entire_one,one_ne_zero,one_ne_zero,?_⟩
  have hz : signal (fun _ => (0:ℂ_[p])) = 0 := by ext; simp [coeff_signal]
  simp [hz]

theorem Qualified.neg (hs : Qualified s) : Qualified (fun n => -s n) := by
  obtain ⟨f,g,hf,hg,h0,h1,he⟩ := hs
  refine ⟨g,f,hg,hf,h1,h0,?_⟩
  have he' : signal (fun n => -s n) = -signal s := by
    ext; simp only [coeff_signal,map_neg];split <;> simp
  rw [he']
  linear_combination -he

theorem Qualified.add (hs : Qualified s) (ht : Qualified t) :
    Qualified (fun n => s n + t n) := by
  obtain ⟨f,g,hf,hg,h0,h1,he⟩ := hs
  obtain ⟨u,v,hu,hv,hu',hv',he'⟩ := ht
  refine ⟨f*u,g*v,entire.mul hf hu,entire.mul hg hv,mul_ne_zero h0 hu',mul_ne_zero h1 hv',?_⟩
  have hq : signal (fun n => s n + t n) = signal s + signal t := by
    ext; simp only [coeff_signal,map_add];split <;> simp
  rw [hq,formal_mul,formal_mul]
  linear_combination (u*v)*he + (f*g)*he'

theorem Qualified.extend (hs : Qualified s) (ht : Qualified t)
    (he : ∀ᶠ n in atTop, s n = t n) (n : ℕ) (hn : 0 < n) : s n = t n := by
  obtain ⟨f,g,hf,hg,h0,h1,hg'⟩ := hs.add ht.neg
  have hh : signal (fun n => s n + -t n) = 0 := by
    refine finite_zero hf hg h0 h1 hg' ?_ (by rw [coeff_signal]; simp)
    filter_upwards [he] with k hk
    simp [coeff_signal,hk]
  have h := congrArg (PowerSeries.coeff n) hh
  rw [coeff_signal,map_zero,ite_eq_right hn.ne',← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}

theorem nuclear {A : Maps p w w} (h : IsNuclear A) :
    Qualified (fun n => nuclearTrace (A^n)) := by
  have hu : entire (fredholmDet A) := by
    simp only [entire,coeff_fredholmDet]; exact h.isPadicEntire_fredholmCoeff
  have hn : fredholmDet A ≠ 0 := by
    intro ho
    have h1 := congrArg (PowerSeries.coeff 0) ho
    rw [coeff_fredholmDet,fredholmCoeff_zero,map_zero] at h1
    exact one_ne_zero h1
  refine ⟨1,fredholmDet A,entire_one,hu,one_ne_zero,hn,?_⟩
  rw [formal,formal,X_mul_derivative_fredholmDet h]
  simp [signal]

theorem power (a : ℂ_[p]) : Qualified (fun n => a ^ n) := by
  let F : Maps p (Reduction.bands 1) (Reduction.bands 1) := 1
  have he (n : ℕ) : nuclearTrace ((a • F)^n) = a^n := by
    rw [smul_pow,show F ^ n = 1 from one_pow _,nuclearTrace_smul,
      nuclearTrace_def,tsum_fintype]
    simp [matrixEntry]
  simpa only [he] using nuclear (IsNuclear.of_finite (a • F))

theorem aggregate (s : Finset I) (f : I → ℕ → ℂ_[p]) (h : ∀ i, Qualified (f i)) :
    Qualified (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (qual_zero (p:=p))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem alt {s : ℕ → ℂ_[p]} (hs : Qualified s) (k : ℕ) :
    Qualified (fun n => (-1:ℂ_[p])^k * s n) := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ',neg_mul,one_mul] using ih.neg

variable [Fintype I] {J : Type} [Fintype J] {d : ℕ}

theorem mixed (ho : Odd p) (hd : 0 < d)
    (a : J → FF p d 1) (W : J → Index I) (T : Finset I) :
    Qualified (fun n => (-1:ℂ_[p])^(Fintype.card I) * twisted a W T n) := by
  apply alt
  obtain ⟨r,e,he⟩ := get_expansion a W
  have h1 (S : Finset I) : IsNuclear (Reduction.L hd T e S) :=
    (e.act_nuc _ _ he.1).smul _
  have ht := aggregate univ
    (fun S : Finset I => fun n => (-1:ℂ_[p])^S.card * nuclearTrace (Reduction.L hd T e S ^ n))
    (fun S => alt (nuclear (h1 S)) _)
  obtain ⟨f,g,hf,hg,h0,h1,hq⟩ := ht
  refine ⟨f,g,hf,hg,h0,h1,?_⟩
  rw [hq]
  congr 1
  ext n
  rw [coeff_signal,coeff_signal]
  split
  · rfl
  next hn => rw [trace_formula a W T ho hd he (Nat.pos_of_ne_zero hn),Reduction.frob_sum]

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {K : Type} [Field K] {B : Type} [Ring B] [Algebra K B] [FiniteDimensional K B]

theorem quasi (K : Type) [Field K] (B : Type) [Ring B] [Algebra K B] [FiniteDimensional K B]
    (P : B) : ∃ k : ℕ, ∃ W : B, P^(k+1)*W = P^k ∧ ∀ Y : B, Commute Y P → Commute Y W := by
  let S := Algebra.adjoin K ({P} : Set B)
  let : CommRing S := inferInstanceAs (CommRing (Algebra.adjoin K ({P}:Set B)))
  let : IsArtinianRing S := isArtinian_of_tower K inferInstance
  let u : S := ⟨P,Algebra.self_mem_adjoin_singleton K _⟩
  obtain ⟨k,v,hv⟩ := IsArtinian.exists_pow_succ_smul_dvd u (1 : S)
  refine ⟨k,v.val,?_,fun Y h => Algebra.commute_of_mem_adjoin_singleton_of_commute v.property h⟩
  rw [smul_eq_mul,smul_eq_mul,mul_one] at hv
  have hh := congrArg S.val hv
  simp only [map_mul,map_pow] at hh
  exact hh

def after (X : ℕ → B) (h : ℕ) := ∀ a b : ℕ, h ≤ a → h ≤ b → X (a+b) = X a * X b

variable {X : ℕ → B} {h : ℕ}

theorem after.multiples (hx : after X h) {n : ℕ} (hn : h ≤ n) (k : ℕ) (hk : 0 < k) :
    X (n*k) = (X n)^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk'
    · simp
    rw [Nat.mul_succ,hx _ _ (hn.trans (Nat.le_mul_of_pos_right _ hk')) hn,ih hk',pow_succ]

theorem after.offset (hx : after X h) (n : ℕ) (hn : h ≤ n) (k : ℕ) :
    X (n+h*k) = X n * (X h)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc,hx _ _ (by omega) le_rfl,ih,pow_succ,mul_assoc]

theorem after.eventual (K : Type) [Field K] [Algebra K B] [FiniteDimensional K B]
    (hx : after X h) : ∃ V : B, ∀ᶠ n in atTop, X n = V^n := by
  obtain ⟨k,W,hk,hw⟩ := quasi K B (X h)
  have ht : Commute (X (h+1)) W := by
    apply hw
    change _ * _ = _ * _
    rw [← hx _ _ (by omega) le_rfl,← hx _ _ le_rfl (by omega), add_comm]
  refine ⟨X (h+1)*W,?_⟩
  filter_upwards [eventually_ge_atTop (h+h*k+1)] with n hn
  have hy : X n * (X h * W) = X n := by
    have ho : X n = X (n-h*k) * X h^k := by
      simpa only [Nat.sub_add_cancel (by omega : h*k ≤ n)] using hx.offset (n-h*k) (by omega) k
    rw [ho,mul_assoc,← mul_assoc (X h^k),← pow_succ,hk]
  have hy' : ∀ i : ℕ, X n * (X h * W)^i = X n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,← mul_assoc,ih,hy]
  rw [ht.mul_pow,← hx.multiples (show h ≤ h+1 by omega) _ (by omega),
    show (h+1)*n = n+h*n by ring,hx.offset n (by omega),mul_assoc,
    ← (hw (X h) (Commute.refl _)).mul_pow,hy']

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {m : ℕ}

open MvPolynomial

def indeterminate (m : ℕ) (K : Type) [Field K] :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) K) :=
  fun i j => MvPolynomial.X (i,j)

theorem trace_of_map {A B : Type} [CommSemiring A] [CommSemiring B] (f : A →+* B)
    (V : Matrix (Fin m) (Fin m) A) (n : ℕ) :
    f (Matrix.trace (V^n)) = Matrix.trace ((V.map f)^n) := by
  rw [← Matrix.map_pow]
  simp only [Matrix.trace,map_sum, Matrix.diag_apply,Matrix.map_apply]

theorem check_entry (V : Matrix (Fin m) (Fin m) L) (x : K) (n : ℕ) :
    MvPolynomial.aeval (fun z : Fin m × Fin m => V z.1 z.2)
      (Matrix.trace ((indeterminate m K)^n) - MvPolynomial.C x) = 0 ↔
      Matrix.trace (V^n) = algebraMap K L x := by
  let f := MvPolynomial.aeval (R:=K) (fun z : Fin m × Fin m => V z.1 z.2)
  have hf : (indeterminate m K).map f.toRingHom = V := by
    ext i j
    exact MvPolynomial.aeval_X _ _
  rw [map_sub,MvPolynomial.aeval_C,sub_eq_zero]
  change f.toRingHom _ = _ ↔ _
  rw [trace_of_map,hf]

theorem specialize [IsAlgClosed K] (V : Matrix (Fin m) (Fin m) L) :
    ∃ U : Matrix (Fin m) (Fin m) K, ∀ n x, Matrix.trace (V^n) = algebraMap K L x →
      Matrix.trace (U^n) = x := by
  let g := fun z : Fin m × Fin m => V z.1 z.2
  let f := MvPolynomial.aeval (R:=K) g
  obtain ⟨M,hM,hM'⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top f)
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  let U : Matrix (Fin m) (Fin m) K := fun i j => z (i,j)
  refine ⟨U,fun n x hx => ?_⟩
  apply (check_entry U x n).mp
  apply (mem_vanishingIdeal_singleton_iff z _).mp
  rw [← hz]
  exact hM' (RingHom.mem_ker.mpr ((check_entry V x n).mpr hx))

end TgfqtLongProof.EvalSum.Tail
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.EvalSum.Tail

variable {p : ℕ} [Fact p.Prime]

variable {I : Type} {w : I → PosReal}

open Crystalline
variable {m : ℕ} {s : ℕ → ℂ_[p]}

theorem Qualified.descend (hs : Qualified s) {U : Matrix (Fin m) (Fin m) ℂ_[p]}
    (he : ∀ᶠ n : ℕ in atTop, s n = Matrix.trace (U^n)) :
    Represents (fun n => emb p (s n)) p m := by
  have hu : Represents (fun n => emb p (Matrix.trace (U^n))) p m :=
    ⟨m,le_rfl,U,fun _ _ => rfl⟩
  obtain ⟨l,_,z,hz⟩ := hu.traces
  let w := fun i => (emb p).symm (z i)
  have hh (n : ℕ) (hn : 0 < n) : Matrix.trace (U^n) = ∑ i, w i^n := by
    apply (emb p).injective
    simpa only [Euler.tracePow,map_sum,map_pow,w,RingEquiv.apply_symm_apply] using hz n hn
  have hw : Qualified (fun n => ∑ i, w i^n) :=
    aggregate univ (fun i n => w i^n) fun i => power (w i)
  have h' : ∀ᶠ n : ℕ in atTop, s n = ∑ i, w i^n := by
    filter_upwards [he,eventually_gt_atTop 0] with n h hn
    exact h.trans (hh n hn)
  refine ⟨m,le_rfl,U,fun n hn => ?_⟩
  exact congrArg (emb p) ((hs.extend hw h' n hn).trans (hh n hn).symm)

variable {L : Type} [Field L] [Algebra ℂ_[p] L] {h : ℕ}
    {V : ℕ → Matrix (Fin m) (Fin m) L}

theorem Qualified.semigroup (hs : Qualified s) (hx : after V h)
    (ht : ∀ᶠ n in atTop, Matrix.trace (V n) = algebraMap ℂ_[p] L (s n)) :
    Represents (fun n => emb p (s n)) p m := by
  obtain ⟨F,hF⟩ := hx.eventual L
  obtain ⟨U,hU⟩ := specialize (K:=ℂ_[p]) F
  apply hs.descend (U:=U)
  filter_upwards [hF,ht] with n hn h'
  exact (hU n _ (by rw [← hn,h'])).symm

end TgfqtLongProof.EvalSum.Tail
end
