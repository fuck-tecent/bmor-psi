import Mathlib
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.T000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Bose.Query
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Cone ProbeCalculus Profile
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
abbrev series : Series (U B) := ⟨fun _ => L.lab⟩
def powerLeg (S : Shape) {X : Type} [Finite X] (u : B)
    (x : S.D → X → B) : Leg L.lab X :=
  letI := Fintype.ofFinite S.D
  ∑ d, Leg.power L.lab (fun z => u ^ S.w d * x d z)
def queryLeg (S : Shape) (s : ℝ) (i : ι B) :
    Leg L.lab (S.X (L.R i)) :=
  L.powerLeg S (L.lab.scl s) (fun d x => L.lift i (S.coord x d))
def queryBody (S : Shape) (a c : Plane) (s : ℝ) (i : ι B) :
    Body L.lab (S.X (L.R i)) :=
  Body.tap L.lab a id + (L.queryLeg S s i).atSite c
def query (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    Probe L.series I (fun i => S.X (L.R i)) :=
  Probe.ofBody L.series I (L.queryBody S a c s)
theorem query_def (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    L.query I S a c s = Probe.ofBody L.series I (L.queryBody S a c s) := by rw [query]
abbrev ask (I : Sector) (a c : Plane) (s : ℝ) : Probe L.series I L.R :=
  L.query I .id a c s
def pot (I : Sector) (h s : ℝ) : ℝ :=
  Asymptotic.st ((L.ask I 0 (up h) s).cap 0)
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.Bose.Cost
section
section
namespace OAI.NumberTheory.Beal
noncomputable section
open Real Filter Topology
def boseCost (d s : ℝ) : ℝ :=
  -(max d 0) * log (1 - exp (-s / max d 0))
variable {d d' s s' t : ℝ}
theorem boseCost_of_nonneg (hd : 0 ≤ d) (s : ℝ) :
    boseCost d s = -d * log (1 - exp (-s / d)) := by
  simp [boseCost, hd]
theorem boseCost_of_nonpos (hd : d ≤ 0) (s : ℝ) :
    boseCost d s = 0 := by
  simp [boseCost, hd]
@[simp] theorem boseCost_zero_left (s : ℝ) : boseCost 0 s = 0 :=
  boseCost_of_nonpos le_rfl _
private theorem aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)
private theorem charge_nonneg (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))
theorem boseCost_nonneg (d : ℝ) (hs : 0 < s) :
    0 ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, neg_mul, ← mul_neg]
  exact mul_nonneg hd.le (charge_nonneg hd hs)
theorem boseCost_mono_left (hd : d ≤ d') (hs : 0 < s) :
    boseCost d s ≤ boseCost d' s := by
  rcases le_or_gt d 0 with hd0 | hd0
  · rw [boseCost_of_nonpos hd0]
    exact boseCost_nonneg _ hs
  have hd' : 0 < d' := hd0.trans_le hd
  rw [boseCost_of_nonneg hd0.le, boseCost_of_nonneg hd'.le]
  simp only [neg_mul, ← mul_neg]
  refine mul_le_mul hd (neg_le_neg (log_le_log (sub_pos.mpr (aux hd' hs)) ?_))
    (charge_nonneg hd0 hs) hd'.le
  have h := div_le_div_of_nonneg_left hs.le hd0 hd
  exact sub_le_sub_left (exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg h)) _
theorem boseCost_anti_right (d : ℝ) (hs : 0 < s) (h : s ≤ s') :
    boseCost d s' ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, boseCost_of_nonneg hd.le]
  have hexp := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hd.le)
  exact mul_le_mul_of_nonpos_left
    (log_le_log (sub_pos.mpr (aux hd hs)) (sub_le_sub_left hexp _)) (neg_nonpos.mpr hd.le)
theorem boseCost_scale (ht : 0 ≤ t) (d s : ℝ) :
    boseCost (t * d) (t * s) = t * boseCost d s := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  rcases le_total d 0 with hd | hd
  · simp [boseCost_of_nonpos hd, boseCost_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hd)]
  rw [boseCost_of_nonneg (mul_nonneg ht hd), boseCost_of_nonneg hd,
      ← mul_neg t d, ← mul_neg t s, mul_div_mul_left _ _ h.ne', mul_assoc]
theorem boseCost_tendsto_atTop (d : ℝ) : Tendsto (boseCost d) atTop (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  · exact tendsto_const_nhds.congr (fun s => (boseCost_of_nonpos hd s).symm)
  have h : Tendsto (fun s => exp (-s / d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).log (by simp)
  unfold boseCost
  simpa [hd.le] using h'.const_mul (-d)
theorem tendsto_boseCost {X : Type*} {l : Filter X} {f g : X → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 s)) (hd : 0 < d) (hs : 0 < s) :
    Tendsto (fun x => boseCost (f x) (g x)) l (𝓝 (boseCost d s)) := by
  have hf' : Tendsto (fun x => max (f x) 0) l (𝓝 d) := by
    simpa [hd.le] using hf.max (tendsto_const_nhds (x := 0))
  rw [boseCost_of_nonneg hd.le]
  exact hf'.neg.mul ((tendsto_const_nhds.sub (hg.neg.div hf' hd.ne').rexp).log
    (sub_pos.mpr (aux hd hs)).ne')
open Finset
theorem boseCost_sub_nat (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) = d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow (i : ℕ) : exp (-((i : ℝ) * s) / d) = exp (-s / d) ^ i := by
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (aux h hs).ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      boseCost_of_nonneg hd, boseCost_of_nonneg hd]
  rw [log_div (sub_pos.mpr (aux h (mul_pos hn' hs))).ne' (sub_pos.mpr (aux h hs)).ne']
  ring
theorem geom_le_boseCost (hd : 0 ≤ d) (hs : 0 < s) (n : ℕ) :
    d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) ≤ boseCost d s := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using boseCost_nonneg d hs
  rw [← boseCost_sub_nat hd hs hn]
  exact sub_le_self _ (boseCost_nonneg d (by positivity))
theorem boseCost_sub_nat_le (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) ≤ d * log n := by
  rw [boseCost_sub_nat hd hs hn]
  apply mul_le_mul_of_nonneg_left _ hd
  apply log_le_log
  · exact sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.mpr hn⟩
  · calc
      _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
        exact sum_le_sum fun i _ => exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd)
      _ = n := by simp
end
end OAI.NumberTheory.Beal
end
end

-- OAI.NumberTheory.Beal.Bose.SeedBasic
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology
namespace Seed
def q (p : Nat.Primes) (n : ℕ) : ℕ := p.val ^ (n + 1)
variable (p : Nat.Primes) (n : ℕ)
theorem one_lt_q : 1 < q p n :=
  one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero _)
instance : NeZero (q p n) := ⟨(lt_trans zero_lt_one (one_lt_q p n)).ne'⟩
section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}
def root (p : Nat.Primes) (n : ℕ) : A :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose
theorem root_isPrimitiveRoot (p : Nat.Primes) (n : ℕ) :
    IsPrimitiveRoot (root A p n) (q p n - 1) :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose_spec
def slot (x : Fin (q p n)) : A :=
  root A p n ^ (x.val - 1)
def teich (x : Fin (q p n)) : A :=
  if x = 0 then 0 else slot A x
theorem slot_pow (x : Fin (q p n)) : slot A x ^ (q p n - 1) = 1 := by
  rw [slot, pow_right_comm, (root_isPrimitiveRoot A p n).pow_eq_one, one_pow]
theorem slot_finOrder (x : Fin (q p n)) : IsOfFinOrder (slot A x) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.sub_pos_of_lt (one_lt_q p n), slot_pow A x⟩
theorem slot_ne_zero (x : Fin (q p n)) : slot A x ≠ 0 := by
  intro h
  have := slot_pow A x
  rw [h, zero_pow (Nat.sub_pos_of_lt (one_lt_q p n)).ne'] at this
  exact zero_ne_one this
theorem slot_integral (x : Fin (q p n)) : IsIntegral ℤ (slot A x) :=
  IsIntegral.of_pow (Nat.sub_pos_of_lt (one_lt_q p n)) (by
    rw [slot_pow]
    exact isIntegral_one)
@[simp] theorem teich_zero : teich A (0 : Fin (q p n)) = 0 := ite_eq_left rfl
theorem teich_pow (x : Fin (q p n)) : teich A x ^ q p n = teich A x := by
  unfold teich
  split
  · exact zero_pow (NeZero.ne _)
  · calc
      slot A x ^ q p n = slot A x ^ (q p n - 1 + 1) := by
        rw [Nat.sub_add_cancel (one_lt_q p n).le]
      _ = slot A x := by rw [pow_succ, slot_pow, one_mul]
theorem teich_integral (x : Fin (q p n)) : IsIntegral ℤ (teich A x) := by
  unfold teich
  split
  · exact isIntegral_zero
  · exact slot_integral A x
theorem teich_injective : Function.Injective (teich A (p := p) (n := n)) := by
  intro x y h
  unfold teich at h
  split_ifs at h with hx hy hy
  · exact hx.trans hy.symm
  · exact False.elim (slot_ne_zero A y h.symm)
  · exact False.elim (slot_ne_zero A x h)
  have hx' : x.val ≠ 0 := by simpa using hx
  have hy' : y.val ≠ 0 := by simpa using hy
  have hxy : x.val - 1 = y.val - 1 :=
    (root_isPrimitiveRoot A p n).pow_inj (by omega) (by omega) h
  exact Fin.ext (by omega)
end Labels
def cutoff (b : ℝ) : ℕ := ⌊√(√b)⌋₊
abbrev Index (b : ℝ) := {p : Nat.Primes // p.val < cutoff b}
scoped instance (b : ℝ) : Finite (Index b) :=
  Finite.of_injective (fun x => (⟨x.val.val, x.property⟩ : Fin (cutoff b)))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h))
end Seed
def Seed (b : ℝ) := ∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))
namespace Seed
variable {b : ℝ}
instance : Finite (Seed b) := by unfold Seed; infer_instance
instance : Nonempty (Seed b) := by unfold Seed; infer_instance
local instance (b : ℝ) : Fintype (Index b) := Fintype.ofFinite _
section Value
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
def value (x : Seed b) : A := ∏ p, slot A (x p)
theorem value_eq (x : Seed b) [Fintype (Index b)] : value A x = ∏ p, slot A (x p) := by
  unfold value
  congr
  exact Subsingleton.elim ..
theorem value_finOrder (x : Seed b) : IsOfFinOrder (value A x) :=
  Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
    (by simp) (fun _ _ => slot_finOrder A _)
theorem value_integral (x : Seed b) : IsIntegral ℤ (value A x) :=
  Finset.prod_induction _ (IsIntegral ℤ) (fun _ _ => IsIntegral.mul)
    isIntegral_one (fun _ _ => slot_integral A _)
@[simp] theorem norm_embedding_value (σ : A →+* ℂ) (x : Seed b) :
    ‖σ (value A x)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  obtain ⟨n, hn, h⟩ := (value_finOrder A x).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h, map_one]⟩
end Value
theorem tends_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)
private theorem sqrt_sqrt_pow (hb : 0 ≤ b) : √(√b) ^ 4 = b := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hb]
private theorem log_card_le (hb : 1 ≤ cutoff b) :
    log (Nat.card (Seed b)) ≤ 2 * (cutoff b : ℝ) ^ 3 := by
  let d : ℝ := cutoff b
  have hd : 1 ≤ d := by unfold d; exact_mod_cast hb
  have hpos : 0 ≤ d := zero_le_one.trans hd
  have hc : (Fintype.card (Index b) : ℝ) ≤ d := by
    have h : Fintype.card (Index b) ≤ Fintype.card (Fin (cutoff b)) :=
      Fintype.card_le_of_injective (fun x => ⟨x.val.val, x.property⟩)
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
    rw [Fintype.card_fin] at h
    unfold d; exact_mod_cast h
  unfold Seed
  rw [Nat.card_pi, Nat.cast_prod, log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  refine le_trans (b := ∑ _ : Index b, 2 * d * d) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [Nat.card_fin, q, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]
    change (d + 1) * log _ ≤ _
    exact mul_le_mul_of_nonneg_right (by linarith : d + 1 ≤ 2 * d) hpos |>.trans' <|
      mul_le_mul_of_nonneg_left
        ((log_le_self (Nat.cast_nonneg _)).trans (by unfold d; exact_mod_cast i.property.le))
        (add_nonneg hpos zero_le_one)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*d*d)).trans_eq
      (by change _ = 2 * d ^ 3; ring)
theorem tends_log_card : Tendsto (fun b => log (Nat.card (Seed b)) / b) atTop (𝓝 0) := by
  have hu : Tendsto (fun b => 2 / (cutoff b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tends_cutoff)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hc : 1 ≤ Nat.card (Seed b) := Nat.card_pos
    exact div_nonneg (log_nonneg (by exact_mod_cast hc)) hb
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      tends_cutoff.eventually (eventually_ge_atTop 1)] with b hb hd
    have hd' : 0 < (cutoff b : ℝ) := by exact_mod_cast hd
    rw [div_le_div_iff₀ hb hd']
    calc
      _ ≤ (2 * (cutoff b : ℝ) ^ 3) * cutoff b :=
        mul_le_mul_of_nonneg_right (log_card_le hd) hd'.le
      _ = 2 * (cutoff b : ℝ) ^ 4 := by ring
      _ ≤ 2 * b :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hd'.le (Nat.floor_le (sqrt_nonneg _)) 4).trans_eq
            (sqrt_sqrt_pow hb.le)) (by norm_num)
theorem tends_q (p : Nat.Primes) :
    Tendsto (q p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).comp
    (tendsto_atTop_mono (f := id) (g := fun n => n+1) (fun _ => Nat.le_succ _) tendsto_id)
theorem tends_div_q (p : Nat.Primes) :
    Tendsto (fun b : ℝ => b / (q p (cutoff b) : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun b => cutoff b + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tends_cutoff
  have hu := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by exact_mod_cast p.property.one_lt : 1 < (p.val : ℝ))).comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact div_nonneg hb (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    simp only [Function.comp_apply, q, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right
      ((sqrt_sqrt_pow hb).symm.le.trans <|
        pow_le_pow_left₀ (sqrt_nonneg _) (Nat.lt_floor_add_one _).le _)
      (by positivity)
end Seed
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Gauss.PriceAt
section
noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K]
section
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) {a : ℝ} (ha : 0 < a)
include hv ha in
private theorem ultraPow : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rw [← Real.rpow_max (v.nonneg _) (v.nonneg _) ha.le]
  exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ha.le
def powAbs (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    {a : ℝ} (ha : 0 < a) : AbsoluteValue K ℝ := {
  toFun x := v x ^ a
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.nonneg _) (v.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.nonneg _) _
  eq_zero' x := (Real.rpow_eq_zero (v.nonneg _) ha.ne').trans v.eq_zero, add_le' x y :=
    (ultraPow v hv ha x y).trans (max_le
    (le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg _) _))
    (le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg _) _))) }
theorem powAbs_apply (x : K) : powAbs v hv ha x = v x ^ a := by unfold powAbs; rfl
theorem powAbs_ultra : IsNonarchimedean (powAbs v hv ha) := ultraPow v hv ha
theorem powAbs_le_one (x : K) : powAbs v hv ha x ≤ 1 ↔ v x ≤ 1 := by
  simpa only [powAbs_apply, Real.one_rpow] using
    (Real.rpow_le_rpow_iff (v.nonneg x) zero_le_one ha)
end
theorem soft_scale {I : Type*} [Fintype I]
    (w : ℝ) (f : I → WithBot ℝ) {a : ℝ} (ha : 0 < a) :
    scaleBot a (soft w f) = soft (a*w) (fun i => scaleBot a (f i)) := by
  by_cases hw : w = 0
  · rw [hw, mul_zero, soft_zero, soft_zero]
    generalize (Finset.univ : Finset I) = s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert, (scaleBot_mono ha.le).map_sup, ih]
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero ha.ne' hw), scaleBot_scaleBot,
    mul_inv_rev, inv_mul_cancel_right₀ ha.ne']
theorem logBot_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    logBot (x ^ a) = scaleBot a (logBot x) := by
  rcases hx.eq_or_lt with hx | hx
  · subst x; simp [Real.zero_rpow ha.ne']
  simp only [logBot, ite_eq_right hx.ne', ite_eq_right (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx,
    scaleBot_coe]
open scoped RealInnerProductSpace in
theorem width_scale [DecidableEq Plane]
    (s : Finset Plane) {g : ℝ} (hg : 0 ≤ g) :
    Flat.width (s.image (g • ·)) = g * Flat.width s := by
  by_cases hs : s.Nonempty
  · rw [Flat.width, dite_eq_left (hs.image _), Flat.width, dite_eq_left hs, mul_left_comm g,
      ← MeasureTheory.integral_const_mul g]
    simp only [Finset.sup'_image, Function.comp_def, real_inner_smul_right, Finset.mul₀_sup' hg]
  simp [Flat.width, hs]
private def priceScale {v : AbsoluteValue K ℝ} (P : PlanePrice v) {g : ℝ} (hg : 0 < g) :
    PlanePrice (powAbs v P.ultra (inv_pos.mpr hg)) where
  val L T := scaleBot g⁻¹ (P.val (L.map (g • ·)) T)
  ultra := powAbs_ultra _ _ _
  val_eq_bot := by intros; rw [scaleBot_eq_bot, P.val_eq_bot]
  val_tmul L M T U := by rw [Layout.map_prod, P.val_tmul, scaleBot_add]
  val_smul L c T := by
    rw [P.val_smul, powAbs_apply, logBot_pow (v.nonneg _) (inv_pos.mpr hg), scaleBot_add]
  mono_kernel hf hi h := by
    apply scaleBot_mono (inv_nonneg.mpr hg.le)
    apply P.mono_kernel _ _ h
    · rw [← Layout.map_prod]
      exact hf.map _
    · exact fun i => (powAbs_le_one ..).mp (hi i)
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  direct {X I} _ _ {s L T} hs hL hT := by
    classical
    change scaleBot g⁻¹ (P.val (L.map (g • ·)) (∑ i, T i)) = _
    rw [P.direct (hs.image (g • ·)) _, soft_scale _ _ (inv_pos.mpr hg),
      width_scale _ hg.le, inv_mul_cancel_left₀ hg.ne']
    · intro a ha i j x y hr
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      exact hT b hb i j x y (hr b rfl)
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)
def scale (p : PriceAt K) {g : ℝ} (hg : 0 < g) : PriceAt K where
  av := powAbs p.av p.ultra (inv_pos.mpr hg)
  price := priceScale p.price hg
  onto x hx := by
    obtain ⟨u, hu⟩ := p.onto _ (Real.rpow_pos_of_pos hx g)
    exact ⟨u, by rw [powAbs_apply, hu, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hg.ne', Real.rpow_one]⟩
theorem scale_av (x : K) :
    (p.scale hg).av x = p.av x ^ g⁻¹ := powAbs_apply _ p.ultra (inv_pos.mpr hg) x
@[simp] public theorem scale_int : (p.scale hg).int = p.int := by
  ext x
  exact powAbs_le_one _ p.ultra (inv_pos.mpr hg) x
variable {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)
theorem scale_val : (p.scale hg).price.val L T =
    scaleBot g⁻¹ (p.price.val (L.map (g • ·)) T) := by unfold scale; rfl
theorem scale_real : (p.scale hg).price.real L T =
    g⁻¹ * p.price.real (L.map (g • ·)) T := by
  rw [FlexPrice.real, scale_val, FlexPrice.real]
  cases p.price.val _ T <;> simp [scaleBot_coe]
end Cone.PriceAt
end OAI.NumberTheory.Beal
end
end
