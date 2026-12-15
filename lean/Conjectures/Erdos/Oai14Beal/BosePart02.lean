import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.DegreePart03
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart07
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Bose/SeedBasic.lean -/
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

/- OAI/NumberTheory/Beal/Bose/ResidueLabels.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

section split

open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}

private structure Good (P : Polynomial B) (x : D → B) : Prop where
  monic : P.Monic
  deg : P.natDegree = Fintype.card D
  inj : Function.Injective x
  root : ∀ i, P.eval (x i) = 0
  mem : ∀ i, x i ∈ L.O
  der : ∀ i, L.av ((derivative P).eval (x i)) = 1

namespace Good
variable {L} (h : Good L P x)
include h

private theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      (fun i _ => dvd_iff_isRoot.mpr (h.root i))) ?_
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), h.deg]
  simp

private theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ (mem_univ i), derivative_mul] at e
  have e' : ∏ k ∈ univ.erase i, L.av (x i - x k) = 1 := by
    simpa [eval_prod] using e
  have le (k : D) : L.av (x i - x k) ≤ 1 :=
    L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  refine le_antisymm (le j) ?_
  rw [← e', ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_of_le_one_right (L.av.nonneg _) (prod_le_one₀ (fun _ _ => L.av.nonneg _)
    (fun _ _ => le _))

private theorem close {z : B} (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i) := by rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av (z - x i) < 1 := by
    by_contra! hn
    exact hz.not_ge (one_le_prod₀ (fun i _ => hn i))
  use i
  rw [prod_eq_single i]
  · intro j _ hji
    rw [← sub_add_sub_cancel z (x i) (x j),
      L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _) (by rwa [h.sep hji.symm]), h.sep hji.symm]
  · simp

end Good
end split

section Teich

open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

omit [CharZero B] in
private theorem teich_integral' (i : Fin (q p n)) :
    IsIntegral ℤ (emb (teich A i)) :=
  (teich_integral A i).map emb.toIntAlgHom

omit [CharZero B] in
private theorem teich_pow' (i : Fin (q p n)) :
    emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]

private theorem teich_good :
    Good L (X ^ q p n - X) (fun i : Fin (q p n) => emb (teich A i)) where
  monic := (monic_X_pow _).sub_of_left (by simpa using one_lt_q p n)
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_q p n)]
    simp
  inj := emb.injective.comp (teich_injective A)
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral (teich_integral' emb n i)
  der i := by
    have hq : L.av (q p n : B) < 1 := by
      rw [q, Nat.cast_pow, map_pow]
      exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (Nat.succ_ne_zero _)
    have h := L.av_le_one (L.O.pow_mem
      (L.mem_O_of_isIntegral (teich_integral' emb n i)) (q p n - 1))
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _)]
    · simp
    · rw [map_mul, L.av.map_neg, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) h) hq

theorem teich_mem (i : Fin (q p n)) : emb (teich A i) ∈ L.O :=
  (L.teich_good emb n).mem i

theorem teich_sep :
    Pairwise fun i j : Fin (q p n) => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good emb n).sep

private theorem teich_add_aux (i j : Fin (q p n)) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z (X ^ q p n - X)) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q p n = x := Subtype.ext (teich_pow' emb n i)
  have hy : y ^ q p n = y := Subtype.ext (teich_pow' emb n j)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x y (n+1)
  have h : (x + y) ^ q p n - (x + y) = p.val * (x * y * r) := by
    unfold q at *
    rw [hr, hx, hy]; ring
  dsimp only
  rw [eval_sub, eval_pow, eval_X]
  change L.av ((((x + y) ^ q p n - (x + y)) : L.O) : B) ≤ _
  rw [h, Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one (x*y*r).property)

theorem teich_add (i j : Fin (q p n)) :
    ∃ k : Fin (q p n), ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin (q p n)) := emb (teich A i)
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    (lt_of_le_of_lt (L.teich_add_aux emb n i j) L.av_p_lt)
  have hv : L.av (c i + c j - c k) ≤ L.av p.val :=
    hk.trans_le (L.teich_add_aux emb n i j)
  have ha (i : Fin (q p n)) : IsAlgebraic ℚ (c i) :=
    (teich_integral' emb n i).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  · rw [map_div₀]
    exact (div_le_one L.av_p_pos).mpr hv
  · rw [div_eq_mul_inv]
    exact (((ha i).add (ha j)).sub (ha k)).mul
      (isIntegral_natCast (R := ℚ) _).isAlgebraic.inv
  · rw [mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos)]
    exact (add_sub_cancel (c k) _).symm

end Teich

theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise (fun i j => L.av (x i - x j) = 1) := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb (ζ ^ i.val)
  have hx (i : Fin m) : x i ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' (i : Fin m) : L.av (x i) = 1 := by
    apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
    rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x := {
    monic := monic_X_pow_sub_C _ hm.ne'
    deg := by rw [natDegree_X_pow_sub_C, Fintype.card_fin]
    inj := fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt (emb.injective e))
    root := fun i => by simp [hx]
    mem := fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
    der := fun i => by simp [derivative_X_pow, h, hx']
  }
  exact ⟨x, g.mem, hx, g.sep⟩

section

variable {m : ℕ}

structure Extn (R : Type) [AddCommGroup R] (m : ℕ) where
  X : Type
  [group : AddCommGroup X]
  [finite : Finite X]
  f : X →+ R
  Y : Type
  [finiteY : Finite Y]
  [nonemptyY : Nonempty Y]
  equiv : Fin m × Y ≃ X
  noise : Y → R

instance instNumberTheoryBealBoseResidueLabelsExtngroup : OAI.fieldType (@Extn.group) := @Extn.group
instance instNumberTheoryBealBoseResidueLabelsExtnfinite : OAI.fieldType (@Extn.finite) := @Extn.finite
instance instNumberTheoryBealBoseResidueLabelsExtnfiniteY : OAI.fieldType (@Extn.finiteY) := @Extn.finiteY
instance instNumberTheoryBealBoseResidueLabelsExtnnonemptyY : OAI.fieldType (@Extn.nonemptyY) := @Extn.nonemptyY

instance (R : Type) [AddCommGroup R] [NeZero m] : Nonempty (Extn R m) :=
  ⟨{ X := Fin m
     f := 0
     Y := Unit
     equiv := Equiv.prodPUnit _
     noise := fun _ => 0 }⟩

private theorem extn_aux {i : ι B} {c : Fin m → L.R i}
    {Z : AddSubgroup (L.R i)} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise (fun x y => c x - c y ∉ Z))
    (g : Z → L.R i) (hg : ∀ z, p.val * g z = z) :
    ∃ e : Extn (L.R i) m, (∀ j, c j ∈ Set.range e.f) ∧
      ∀ j y, e.f (e.equiv (j, y)) = c j + p.val * e.noise y := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  have hr : Function.Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y := by
      by_contra ne
      apply hinj ne
      rw [show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel]
      exact Z.sub_mem b.property a.property
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  let H : AddSubmonoid (L.R i) := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩
    , add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      exact ⟨(z,(⟨_,h⟩ : Z) + a + b), by simp [r]; abel⟩
  }
  let G : AddSubgroup (L.R i) := {
    H with
    neg_mem' := by
      intro a ha
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective
        (add_right_injective (⟨a,ha⟩ : H)) 0
      have e : a + (b : L.R i) = 0 := congrArg Subtype.val hb
      rw [neg_eq_of_add_eq_zero_right e]
      exact b.property
  }
  refine ⟨{ X := G, f := G.subtype, Y := Z, equiv := Equiv.ofInjective r hr, noise := g }, ?_,
    fun j y => (congrArg (c j + ·) (hg y)).symm⟩
  intro j
  exact ⟨⟨c j, ⟨(j,0), by simp [r]⟩⟩, rfl⟩

theorem not_red_sub_mem_p {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem (L.S i) p.val) (L.lift_mem z)
  rw [red_natCast, red_lift] at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    ((L.S i).mul_mem (natCast_mem (L.S i) p.val) (L.lift_mem z))).mp
      (by rw [L.red_sub hx hy, hmul]; exact hz.symm)
  have lt : L.av (-(p.val * L.lift i z)) < L.av (x-y) := by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)).trans_lt L.av_p_lt
  rw [sub_eq_add_neg _ (p.val * L.lift i z), L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h] at eq
  exact (L.threshold_lt i).not_ge eq

theorem sep_lift_red {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i (L.red i x)
  let b := L.lift i (L.red i y)
  change L.av (a-b) = 1
  have lt : L.av ((a-x) - (b-y)) < L.av (x-y) := by
    rw [h, sub_eq_add_neg (a-x)]
    exact (L.ultra _ _).trans_lt (by
      rw [L.av.map_neg]
      exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) (L.lift_red_sub hy)) (L.threshold_lt i))
  rw [show a-b = x-y + ((a-x) - (b-y)) by ring, L.ultra.add_eq_left_of_lt (AbsoluteValue.map_neg _) lt, h]

private theorem choose_eventually {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

open Seed

theorem teich_extn {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) :
    ∃ e : ∀ i, Extn (L.R i) (q p n), ∀ᶠ i in U B,
      (∀ j : Fin (q p n), L.red i (emb (teich A j)) ∈ Set.range (e i).f) ∧
      ∀ j y, (e i).f ((e i).equiv (j, y)) =
        L.red i (emb (teich A j)) + p.val * (e i).noise y := by
  let c (j : Fin (q p n)) := emb (teich A j)
  apply choose_eventually (P := fun i (e : Extn (L.R i) (q p n)) =>
    (∀ j, L.red i (c j) ∈ Set.range e.f) ∧
    ∀ j y, e.f (e.equiv (j, y)) = L.red i (c j) + p.val * e.noise y)
  choose k z hzo hz using L.teich_add emb n
  have ez : ∀ᶠ i in U B, ∀ j l, z j l ∈ L.S i :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S (hzo j l)
  have ec : ∀ᶠ i in U B, ∀ j, c j ∈ L.S i :=
    eventually_all.mpr fun j => L.eventually_mem_S (L.teich_mem emb n j)
  filter_upwards [ec, ez] with i hc he
  let Z := (AddMonoidHom.mulLeft (p.val : L.R i)).range
  choose g hg using fun z : Z => z.property
  refine L.extn_aux (c := L.red i ∘ c) ⟨0, by simp [c]⟩ ?_ ?_ g hg
  · intro j l
    refine ⟨k j l, L.red i (z j l), ?_⟩
    change _ = L.red i (c j) + L.red i (c l) - L.red i (c (k j l))
    rw [← L.red_add (hc _) (hc _), show c j + c l = _ from hz j l,
      L.red_add (hc _) ((L.S i).mul_mem (natCast_mem _ _) (he j l)), add_sub_cancel_left,
      L.red_mul (natCast_mem _ _) (he j l), red_natCast]
    rfl
  · exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) (L.teich_sep emb n h)

end
end OAI.NumberTheory.Beal.LocalModel

end
end

/- OAI/NumberTheory/Beal/Degree/Transfer.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Penalty

open Cone Body Real
open Prod (fst snd)

variable {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]

theorem sep {r : Body L (X × Y)} (hr : r.Encodes fst) {c : Body L Y} (hc : c.Sep) :
    (r + c.comap snd).Sep :=
  (hr.add_right _).pair ((hc.encodes_comap snd).add_left _)

theorem decouple [Costs] [Nonempty X] [Nonempty Y] (A : Env X) (B : Env Y)
    {b : Body L X} (hb : b.Sep) {c : Body L Y} (hc : c.Sep)
    {r : Body L (X × Y)} (hr : r.Encodes fst) (h : ℝ)
    (eq : r + tap L (up h) snd = b.comap fst + tap L (up h) snd) :
    b.cost A + c.cost B ≤ (r + c.comap snd).cost (A.prod B) := by
  obtain ⟨I,hI⟩ := (A.prod B).typed_exists
  obtain ⟨d,hd⟩ := Costs.free_low hc I
  have sep' (u) : (r.shift u + c.comap snd).Sep := sep (hr.map _) hc
  have affine t (ht : t ≤ d-h) :
      (r.shift (up t) + c.comap snd).cost (A.prod B) = b.cost A + A.drift (up t) + c.cost B := by
    have free w hs := hd (show (A.prod B).Typed I snd from hI.post _) w hs {up (h+t)}
      (by simpa [temp_up] using (show ∀ _s ∈ I, h+t ≤ d from fun _ _ => by linarith))
    rw [← Costs.cost_shift _ hb, ← Costs.cost_prod _ _ (hb.shift _) hc,
      ← free _ (sep' _), ← free _ ((hb.shift _).prod hc), taps_singleton,
      up_add, ← shift_tap, comap_shift, add_right_comm, ← add_shift, eq, add_shift,
      (add_right_comm)]
  let t := min (d-h) 0
  have slide := Costs.cost_slide (A.prod B)
    (((Slide.refl r).shift 0 (up (t+t))).add (.refl (c.comap snd)))
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (sep' _) (sep' _) (sep' _)
  have drift : A.drift (up (t+t)) = A.drift (up t) + A.drift (up t) := by
    simpa only [one_smul, one_mul, up_add] using Costs.drift_mix A 1 1 (up t) (up t)
  rw [smul_zero, zero_add, ← up_mul, show 1/2*(t+t) = t by ring, shift_zero,
    affine t (min_le_left ..), affine (t+t) (add_le_of_nonpos_of_le (min_le_right ..)
      (min_le_left ..)), drift] at slide
  linarith only [slide]

private abbrev Integral (z : X → L.K) := ∀ x, L.av (z x) ≤ 1

variable {pen : ℕ → ℝ}

private theorem translate {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    (h0 : pen 0 = 0) (hm : Monotone pen) :
    Leg.power L (y-z) + Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) := by
  let p := fun k : Unit → ℕ => pen (k ())
  have ld : Load (Leg.series L z pen) (fun _ => z) p := by
    intro k
    simpa [p] using (Leg.gen_series hz h0 hm).mem (k ())
  have tr := ld.translate (fun _ _ h => hm (h ())) (Leg.closed_power L (y-z))
    (y := fun _ => y) (fun _ => Leg.mem_power (fun x => L.int.sub_mem (hy x) (hz x)))
  rw [add_comm]
  have le : Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) :=
    (Leg.gen_series hy h0 hm).le fun k => by simpa [p] using tr (fun _ => k)
  exact (add_le_add le le_rfl).trans
    (by rw [add_assoc]; exact add_le_add le_rfl (Leg.closed_power ..).le)

private theorem latch {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    {E : Leg L X} (hc : E.Closed) (he : y ∈ E.space) :
    Leg.power L (y-z) + E = Leg.power L z + E := by
  have le {w} (hw : Integral w) : Leg.power L (y-w) + E ≤ Leg.power L w + E := by
    have h := (Leg.closed_power L w).add hc
    exact h.add_le (h.power_le (Submodule.sub_mem _ (Leg.le_add_right _ _ he)
      (Leg.le_add_left _ _ (Leg.mem_power hw)))) (Leg.le_add_right ..)
  have hi : Integral (y-z) := fun x => L.int.sub_mem (hy x) (hz x)
  exact le_antisymm (le hz) (by simpa using le hi)

theorem transfer [Costs] [Nonempty X] [Nonempty Y]
    (A : Env X) (S : Sector) {c : Body L X} (hc : c.Sep)
    {z : X → L.K} (hz : ∀ x, L.av (z x) ≤ 1) (ht : A.Typed S z)
    {y : Y → L.K} (hy : ∀ x, L.av (y x) ≤ 1)
    (h0 : pen 0 = 0) (hm : Monotone pen)
    {b : ℝ} (hb : 0 < b) (σ : L.K → Equiv.Perm Y)
    (hp : ∀ x v, L.av (y v - z x - y (σ (z x) v)) ≤ exp (-b))
    (d : Plane) (h : ℝ) :
    (c + (Leg.series L z 0).atSite (up h)).cost A +
      (tap L d id + (Leg.series L y pen).atSite (up h)).cost (.atom S Y) ≤
    (c + (Leg.series L z pen).atSite (up h) + tap L d z).cost A +
      (tap L d id + (Leg.power L y).atSite (up h)).cost (.atom S Y) +
      boseCost (dist d (up h)) b := by
  rw [Leg.series_zero_pen hz]
  let mix := y ∘ snd - z ∘ fst
  let r := c.comap fst + (Leg.power L mix).atSite (up h)
  have hr : r.Encodes fst := (hc.encodes_comap fst).add_right _
  have iz : Integral (z ∘ (fst : X × Y → _)) := fun _ => hz _
  have iy : Integral (y ∘ (snd : X × Y → _)) := fun _ => hy _
  refine (decouple _ _ (hc.add_right _) ((sep_tap _).add_right _) hr h ?_).trans ?_
  · unfold r mix
    rw [comap_add, Leg.comap_atSite, Leg.comap_power hz,
      (add_assoc), add_assoc, ← Leg.tap_atSite, ← Leg.atSite_add, ← Leg.atSite_add,
      latch iz iy (Leg.closed_tap _) ⟨iy,fun _ _ => congrArg y⟩]
  let e := Equiv.prodCongrRight (fun x => σ (z x))
  let A' := A.prod (.atom S Y)
  have iso : A'.IsIso A' e := by
    rintro I ⟨x,v⟩ ⟨x',v'⟩
    simp only [A', Env.prod_rel, Env.atom_rel, e, Equiv.prodCongrRight_apply]
    exact and_congr_right fun h => imp_congr_right fun hl => by rw [ht.mono hl h, EmbeddingLike.apply_eq_iff_eq]
  rw [← Costs.cost_prod _ _ ((hc.add_right _).add_right _) ((sep_tap _).add_right _),
    ← Costs.cost_iso iso (((hc.add_right _).add_right _).prod ((sep_tap _).add_right _))]
  refine FrameLE.cost ?_ _ (sep hr ((sep_tap _).add_right _))
    ((((hc.add_right _).add_right _).prod ((sep_tap _).add_right _)).comap e.injective)
  rw [comap_add, comap_add, comap_comap, comap_comap, show fst ∘ e = fst from rfl]
  simp only [r, comap_add, comap_tap, Function.id_comp, Leg.comap_atSite,
    Leg.comap_power hy, Leg.comap_series hy h0 hm, Leg.comap_series hz h0 hm]
  rw [add_assoc, add_assoc, add_assoc]
  refine FrameLE.add_left ?_ _
  let key u := (z (fst u), snd (e u))
  let y' := y ∘ (snd ∘ e)
  let err := mix - y'
  have recovers u v (h : key u = key v) : snd u = snd v := by
    obtain ⟨hx,hv⟩ := Prod.mk.inj h
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_small : ∀ u, L.av (err u) ≤ exp (-b) := fun _ => hp _ _
  have err_key u v (h : key u = key v) : err u = err v := by
    simp only [err,mix,y',Pi.sub_apply,Function.comp_apply,recovers u v h,
      (Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have wire := wire_power err_key hb err_small d (up h)
  rw [add_left_comm, ← add_assoc (tap L d (z ∘ fst)), ← tap_pair,
    (add_left_comm) ((Leg.series L (z ∘ fst) pen).atSite _)]
  refine (wire.add_right _).sandwich ?_ le_rfl
  rw [add_assoc]
  refine add_le_add (tap_mono _ _ recovers) ?_
  rw [add_left_comm ((Leg.power L err).atSite _)]
  simp only [← Leg.atSite_add]
  apply Leg.atSite_mono
  refine (translate iz iy h0 hm).trans (add_le_add le_rfl ?_)
  rw [show y ∘ snd - z ∘ fst = err + y' from (sub_add_cancel ..).symm]
  exact Leg.power_add_le (fun u => (err_small u).trans (by simpa using hb.le)) (fun _ => hy _)

end OAI.NumberTheory.Beal.Degree.Penalty

end
end
end

/- OAI/NumberTheory/Beal/Bose/Query.lean -/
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

/- OAI/NumberTheory/Beal/Bose.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

namespace Seed

def bitFee (q : ℕ) : ℝ := (Real.log q + 1) / q

def loss (p : Nat.Primes) (h b s : ℝ) : ℝ :=
  if p.val < cutoff b then
    boseCost h (q p (cutoff b) * s) + max h 0 * bitFee (q p (cutoff b))
  else
    boseCost h s

end Seed

namespace BoseDist

open scoped Classical

def cdf (F : ℝ → ℝ) : StieltjesFunction ℝ :=
  if h : Monotone (deriv F) then h.stieltjesFunction else .const ℝ 0

def zoom (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  if 0 < b then (cdf F).measure.map (fun x => b / x) else 0

end BoseDist

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

namespace LocalModel

def μ (L : LocalModel B p) (I : Sector) : ℝ → Measure ℝ :=
  BoseDist.zoom (fun h => L.pot I h 1)

theorem μ_def (L : LocalModel B p) (I : Sector) : L.μ I = BoseDist.zoom (fun h => L.pot I h 1) := by
  rw [μ]

structure QueryLaws (L : LocalModel B p) : Prop where
  shift_query {I S a c s} (hs : 0 ≤ s) (d) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s
  res_query {I J S a c s} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s
  tap_le_query {I S a c s} (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s
  query_le_taps {I S a c s} (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c
  query_floor {I S a b c s} (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s
  query_mono {I S a c c' s s'} (hs' : 0 ≤ s') (hs : s' ≤ s)
      (h : ∀ r ∈ I, temp r c ≤ temp r c') :
    L.query I S a c s ≤ L.query I S a c' s'
  query_interp {I S a c d s s' t} (hs : 0 ≤ s) (hs' : 0 ≤ s')
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s'
  pull_query_scale {I S a c s k u} (hs : 0 ≤ s)
      (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k)
  pull_query_unary_le {I S T a c s} {m n : ℕ} (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s)
  pull_query_unary {I S T a c s} {m n : ℕ} {g : Shape.Unary m n S T}
      (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s)
  has_query_coord {W : World L.series} {I S a c s x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d)
  has_query_bilin {W : World L.series} {I S T V a c s t x y} (g : Shape.Bilin S T V)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Has (L.query I S a c s) x)
      (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z))
  cap_query {I a c s} (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a

  realizes_read_ask {I c s u} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c)

  realizes_tap_sup_read_ask {I a c s u} {X : ι B → Type} [∀ i, Finite (X i)]
      [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c)

  ub_tap_read_ask {I a c s} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {Y : Type} [Finite Y]
      {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
      {x : ∀ i, Y → L.R i}
      (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
      (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s))

structure BoseLaws (L : LocalModel B p) : Prop extends QueryLaws L where
  μ_le_logHaar (I b) :
    L.μ I b ≤ logHaar
  μ_Ici_lt_top (I b) {r} (hr : 0 < r) :
    L.μ I b (Set.Ici r) < ∞
  μ_mul (I b) {t} (ht : 0 < t) :
    L.μ I (b*t) = (L.μ I b).map (fun r => t*r)
  μ_split {I J K : Sector} (h : I.Split J K) (b) :
    L.μ I b = L.μ J b + L.μ K b
  μ_partition {I : Sector} {s} (h : I.Partition s) (b) :
    L.μ I b = ∑ J ∈ s, L.μ J b
  integrable_hinge (I b h) {s} (hs : 0 < s) :
    Integrable (fun r => max (h - s / r) 0) (L.μ I b)
  cap_ask (I a h) {s b} (hb : 0 < b) (hs : 0 < s) :
    (L.ask I a (a + up h) (s/b)).cap a =
      Asymptotic.const (U B) (∫ r, max (h - s / r) 0 ∂L.μ I b)
  cap_ask_le (I a h) {s} (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a ≤ Asymptotic.const (U B) (boseCost h s)
  ask_seed (I h b) {s} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* B) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      ((L.ask I 0 (up h) s).read (fun i x => L.red i (emb (Seed.value A x))) :
        Read L.series (fun _ => Env.atom I (Seed b))).cost +
          Asymptotic.const (U B) (Seed.loss p h b s)

end LocalModel

class Bose : Prop where
  laws {B : Type} [Field B] [CharZero B] {p} (L : LocalModel B p) : L.BoseLaws
  tends_μ {B : Type} [Field B] [CharZero B] {p} {Z : Type} {z : Filter Z} {b}
      (L : Z → LocalModel B p) (I) (hb : Tendsto b z atTop)
      {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂(L i).μ I (b i)) z
      (𝓝 (I.mass * ∫ r, f r ∂logHaar))
  tends_seed_loss {Z : Type} {z : Filter Z} (p h) {b s : Z → ℝ} (hb : Tendsto b z atTop)
      {c} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0)

theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Bose/WeightedPowers.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

def select (x : S.X (L.R i)) : S.X (L.S i) :=
  S.coord.symm (fun d => ⟨L.lift i (S.coord x d), L.lift_mem _⟩)

theorem coord_select (x : S.X (L.R i)) (d : S.D) :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by
  simp [select]

@[simp] theorem π_select (x : S.X (L.R i)) :
    S.map (L.π i) (select S x) = x := by
  apply S.ext
  intro d
  rw [S.coord_map, ← red_coe, coord_select, red_lift]

def obs (u : B) (x : S.X (L.S i)) (d : S.D) : B :=
  u ^ S.w d * (S.coord x d).val

theorem coord_obs (u : B) (x : S.X (L.S i)) (d : S.D) :
    S.coord (S.scale u (S.map (L.S i).subtype x)) d = obs S u x d := by
  rw [S.coord_scale, S.coord_map]
  rfl

theorem int_obs (hu : L.av u ≤ 1) (x : S.X (L.S i)) (d : S.D) :
    L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) (L.av_le_one_of_mem (S.coord x d).property)

def weighted (u : B) (x : E → S.X (L.S i)) : Leg L.lab E :=
  L.powerLeg S u (fun d e => (S.coord (x e) d).val)

theorem weighted_eq [Fintype S.D] (u : B) (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab (fun e => obs S u (x e) d) := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) (Fintype.ofFinite S.D)
  rfl

theorem queryLeg_eq (L : LocalModel B p) (s : ℝ) (i : ι B) :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]

theorem weighted_id (u : B) (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab (fun e => u * (x e).val) := by
  rw [weighted_eq, Fintype.sum_unique]
  simp [Shape.id, obs]

theorem closed_weighted (u : B) (x : E → S.X (L.S i)) :
    (weighted S u x).Closed := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Leg.Closed.sum (fun _ _ => Leg.closed_power ..)

theorem le_tap (u : B) (x : E → S.X (L.S i)) :
    weighted S u x ≤ Leg.tap L.lab id := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact (Leg.closed_tap _).sum_le (fun _ _ => Leg.power_le_tap (by simp))

omit [Finite E] in
theorem atSite_sum {D : Type*} (s : Finset D) (f : D → Leg L.lab E) (c : Plane) :
    (∑ d ∈ s, f d).atSite c = ∑ d ∈ s, (f d).atSite c :=
  map_sum (AddMonoidHom.mk ⟨(Leg.atSite · c), Leg.atSite_zero c⟩
    (fun _ _ => Leg.atSite_add ..)) f s

theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    (fun _ _ => Leg.comap_add ..)) _ _).trans ?_
  exact Finset.sum_congr rfl (fun _ _ => Leg.comap_power (fun _ => int_obs S hu _ _) f)

theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v)
    (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_le_sum (fun d _ => ?_)
  refine Leg.power_smul_le (L := L.lab) (a := u ^ S.w d) (b := v ^ S.w d)
      (f := fun e => (S.coord (x e) d).val) ?_ (fun e => int_obs S hv (x e) d)
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (L.av.nonneg _) huv _

theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) (weighted_mono S hu huv.ge x)

theorem weighted_scale (u : B) (v : L.S i) (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v (x e)) = weighted S (u * (v : B)) x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  simp [obs, mul_pow, mul_assoc]

theorem component_le (u : B) (x : E → S.X (L.S i)) (d : S.D) :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Finset.single_le_sum (f := fun d => Leg.power L.lab (fun e => obs S u (x e) d))
    (fun _ _ => Leg.nonneg _) (Finset.mem_univ d)

section witness
variable {M : Leg L.lab E} (hM : M.Closed)

private def eval (e : E) : hM.subring →+* B :=
  (Pi.evalRingHom (fun _ => B) e).comp hM.subring.subtype

private def Presents (u : B) (x : E → S.X (L.S i)) (x' : S.X hM.subring) : Prop :=
  ∀ e, S.map (eval hM e) x' = S.scale u (S.map (L.S i).subtype (x e))

private theorem le_of_presents {x : E → S.X (L.S i)}
    (x' : S.X hM.subring) (hx : Presents S hM u x x') :
    weighted S u x ≤ M := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine hM.sum_le (fun d _ => hM.power_le ?_)
  have heq : (fun e => obs S u (x e) d) = (S.coord x' d).val := by
    funext e
    rw [← coord_obs, ← hx e, S.coord_map]
    rfl
  rw [heq]
  exact (S.coord x' d).property

private theorem presents_of_le (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f (d : S.D) : hM.subring :=
    ⟨(fun e => obs S u (x e) d), h (component_le S u x d
      (Leg.mem_power (fun e => int_obs S hu (x e) d)))⟩
  exact ⟨S.coord.symm f, fun e => S.ext fun d => by
    rw [coord_obs, S.coord_map, Equiv.apply_symm_apply]
    rfl⟩

end witness

theorem weighted_neg_le (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted S u (fun e => -(x e)) ≤ weighted S u x := by
  have h := closed_weighted S u x
  obtain ⟨x', hx⟩ := presents_of_le S h hu le_rfl
  refine le_of_presents S h (-x') (fun e => ?_)
  rw [map_neg, hx e, map_neg, map_neg]

theorem weighted_add_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e + y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add (closed_weighted S u y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le S h hu (Leg.le_add_right ..)
  refine le_of_presents S h (x' + y') (fun e => ?_)
  rw [map_add, hx e, hy e, map_add, map_add]

variable {S T V}
variable {m n : ℕ}

theorem weighted_unary_le (g : Shape.Unary m n S T)
    (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f (x e)) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  refine le_of_presents T h (g.f x') (fun e => ?_)
  rw [g.map_f, hx e, g.f_scale, g.map_f]

theorem weighted_bilin_le (g : Shape.Bilin S T V)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) (x : E → S.X (L.S i)) (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) (y e)) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add (closed_weighted T v y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le T h hv (Leg.le_add_right ..)
  refine le_of_presents V h (g.f x' y') (fun e => ?_)
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]

theorem le_weighted_unary {g : Shape.Unary m n S T}
    (hg : g.Reflects) (u : B) (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) (fun e => g.f (x e)) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine (closed_weighted T _ _).sum_le (fun d _ => ?_)
  obtain ⟨j, hw, hj⟩ := hg d
  simpa only [obs, ← pow_mul, hj, hw] using
    component_le T (u ^ n) (fun e => g.f (x e)) j

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Gauss.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal

open Cone Gauss

class UnivBose : Prop where
  μ_eq_of_scale {B : Type} [Field B] [CharZero B] {p p'}
      (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
      (h : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ
  μ_eq {K A : Type} [Field K] [NumberField K] [Field A] [CharZero A] [IsAlgClosed A]
      {i : K →+* A} {S : Gauss.PriceSystem i} (hv : S.Valid)
      {v v' t t'} (ht : 0 < t) (ht' : 0 < t') (s : S.Ω v t) (s' : S.Ω v' t')
      {p p'} (L : LocalModel S.B p) (L' : LocalModel S.B p')
      (h : L.toPriceAt = S.lab s) (h' : L'.toPriceAt = S.lab s') :
    L.μ = L'.μ

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Bose/Shears.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs

theorem av_scl (L : LocalModel B p) (s : ℝ) : L.av (L.lab.scl s) = Real.exp (-s) :=
  L.lab.av_scl s

section

open Real Filter Topology
variable {E F : Type} [Finite E]

private def fee (L : LocalModel B p) (S : Shape) (a c : Plane) (i : ι B) : ℝ :=
  Nat.card S.D * boseCost (dist a c) (-log (L.threshold i))

private theorem tends_fee (L : LocalModel B p) (S : Shape) (a c : Plane) :
    Tendsto (fee L S a c) (U B) (𝓝 0) := by
  have h : Tendsto L.threshold (U B) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩
  unfold fee
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop (dist a c)).comp
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))).const_mul (Nat.card S.D : ℝ)

private theorem cheap_of_zero [Costs] (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = 0)
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v) (fee L S a c i) := by
  let := Fintype.ofFinite S.D
  have hs : 0 < -log (L.threshold i) :=
    neg_pos.mpr (log_neg (L.threshold_pos i) (L.threshold_lt i))
  rw [weighted_eq, atSite_sum, fee, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Body.frameLE_pay_sum _ _ (fun d _ =>
    Body.wire_power (fun e e' he => by rw [hx e e' he]) hs (fun e => ?_) _ _)
  rw [neg_neg, exp_log (L.threshold_pos i)]
  have hd : L.av (S.coord (x e) d).val ≤ L.threshold i :=
    (L.π_eq_zero _).mp (by rw [← S.coord_map, h e, S.coord_zero])
  change L.av (obs S u (x e) d) ≤ _
  rw [obs, map_mul]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (L.int.pow_mem hu _)).trans hd

private theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) (fee L S a c i) := by
  have h' : ∀ e, S.map (L.π i) (x e - y e) = 0 :=
    fun e => by rw [map_sub, h e, sub_self]
  have hp := cheap_of_zero hu h' (v := v)
    (fun e e' he => by rw [hx e e' he, hy e e' he]) a c
  refine (hp.add_right _).sandwich ?_ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
  simpa only [sub_add_cancel] using weighted_add_le S hu (fun e => x e - y e) y

theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X (L.R i)) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) (select S ∘ f)).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S (int_scl L hs), Function.id_comp]

theorem queryBody_le_taps :
    L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl (Leg.atSite_mono (le_tap ..) _)

private theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (he : fee L S a c i ≤ ε) :
    ProbeCalculus.Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    refine ⟨{a} ∪ {c}, ?_⟩
    rw [Body.taps_union, Body.taps_singleton, Body.taps_singleton]
    exact queryBody_le_taps
  neg := by
    rw [comap_queryBody hs, queryBody, queryLeg_eq]
    have h : ∀ e : S.X (L.R i),
        S.map (L.π i) (select S (-e)) = S.map (L.π i) (-(select S e)) := by simp
    refine ((change_lift (int_scl L hs) h (v := id)
      (by simp) (by simp) a c).mono he).sandwich ?_ ?_
    · exact add_le_add (Body.tap_mono _ _ (by simp)) le_rfl
    · exact add_le_add le_rfl (Leg.atSite_mono (weighted_neg_le S (int_scl L hs) _) _)
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X (L.R i) × S.X (L.R i),
        S.map (L.π i) (select S (e.1 + e.2)) =
          S.map (L.π i) (select S e.1 + select S e.2) := by simp
    let old : Leg L.lab (S.X (L.R i) × S.X (L.R i)) :=
      weighted S (L.lab.scl s) (select S ∘ Prod.fst)
    refine (((change_lift (int_scl L hs) h (v := id)
      (fun x y (e : x = y) => by rw [e]) (fun x y (e : x = y) => by rw [e]) a c).mono he).add_left
        (old.atSite c)).sandwich ?_ ?_
    · rw [add_add_add_comm, ← Body.tap_pair, add_left_comm (old.atSite c)]
      exact add_le_add (Body.tap_mono _ _ (fun x y (h : x = y) => by rw [h])) le_rfl
    · rw [add_add_add_comm (Body.tap L.lab a Prod.fst), ← Body.tap_pair,
        (add_left_comm) (old.atSite c), ← Leg.atSite_add, ← Leg.atSite_add]
      refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
      exact ((closed_weighted ..).add (closed_weighted ..)).add_le
        (Leg.le_add_left ..) (weighted_add_le S (int_scl L hs) _ _)

end

variable [Costs]

theorem valid_query (hs : 0 ≤ s) : Valid L.series (L.queryBody S a c s) := by
  intro ε he
  filter_upwards [(tends_fee L S a c).eventually (gt_mem_nhds he)] with i hi using good hs hi.le

theorem shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ (valid_query hs), query_def]
  congr 1
  funext i
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]

theorem res_query {J : Sector} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := by
  rw [query_def, query_def]
  exact Probe.res_ofBody (valid_query hs) h

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}

theorem realizes_query_body (hs : 0 ≤ s)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => (L.queryBody S a c s i).comap (f i)) := by
  rw [query_def]
  exact Probe.realizes_read_ofBody (valid_query hs) hf

variable {x : ∀ i, X i → S.X (L.S i)}

theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i}
    (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => Body.tap L.lab a (v i) + (weighted S u (x i)).atSite c) := by
  refine ((Read.realizes_tap ..).sup (realizes_query_body hs hf)).of_frame ?_
  intro ε he
  filter_upwards [hx, hv, (tends_fee L S a c).eventually (gt_mem_nhds he)]
    with i hi hvi hfee
  have hvf (z w) (h : v i z = v i w) : f i z = f i w := by
    rw [← hi, ← hi, hvi _ _ h]
  have ha : Body.tap L.lab a (v i) + Body.tap L.lab a (f i) = Body.tap L.lab a (v i) :=
    le_antisymm ((add_le_add le_rfl (Body.tap_mono _ _ hvf)).trans_eq (Body.tap_add_self ..))
      (le_add_of_nonneg_right (Body.nonneg _))
  have eq := weighted_congr S (int_scl L hs) ((av_scl L s).trans hu.symm) (x i)
  rw [comap_queryBody hs, ← add_assoc, ha, ← eq]
  have hs' (z w) (h : v i z = v i w) :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) (hvf _ _ h)
  have heq (z) : S.map (L.π i) ((select S ∘ f i) z) = S.map (L.π i) (x i z) :=
    (π_select ..).trans (hi _).symm
  exact ⟨(change_lift (int_scl L hs) heq hs' hvi a c).mono hfee.le,
    (change_lift (int_scl L hs) (fun z => (heq z).symm) hvi hs' a c).mono hfee.le⟩

theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (x i)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.query I S 0 c s).read f),
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx (.of_forall fun _ _ _ => id)

noncomputable def approxStage (L : LocalModel B p) (i : ι B) (x : B) : L.S i := by
  classical
  exact if h : x ∈ L.S i then ⟨x, h⟩ else 0

omit [Costs] in
theorem approxStage_val {y : B} (hy : y ∈ L.S i) :
    (approxStage L i y).val = y := by
  unfold approxStage
  rw [dite_eq_left hy]

omit [Costs] in
theorem π_approxStage {y : B} (hy : y ∈ L.S i) :
    L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]

theorem realizes_tap_sup_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  refine (realizes_tap_query (S := Shape.id) hs hu ?_
    (x := fun i z => approxStage L i (x i z)) ?_ ?_).congr ?_
  · exact hx.mono fun i hi => hi.1.post (L.red i)
  · exact hx.mono fun _ hi z => π_approxStage (hi.2 z)
  · exact .of_forall fun _ _ _ => congrArg _
  · filter_upwards [hx] with i hi
    rw [weighted_id]
    simp_rw [approxStage_val (hi.2 _)]

theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.ask I 0 c s).read _),
    ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Bose/Floor.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

section

variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I : Sector}
variable {X Y : ι → Type}

abbrev Test (L : Series U) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :=
  Read L (fun i => Env.atom I (X i))

theorem etype {f : ∀ i, X i → Y i} :
    ∀ᶠ i in U, (Env.atom I (X i)).Typed I (f i) :=
  .of_forall fun _ => Env.typed_atom

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {P Q : Probe L I X}

abbrev test (P : Probe L I X) : Test L I X := P.read (fun _ => id)

theorem cost_test (hp : Probe.tap 0 ≤ P) : (test P).cost = P.len := by
  rw [test, Probe.cost_read_id, Probe.defect_tap_right hp, Probe.cap_zero]

theorem le_of_test (hq : Probe.tap 0 ≤ Q) (h : test P ≤ test Q) : P ≤ Q := by
  refine Probe.le_iff.mpr fun W x hx => ?_
  have ha := World.assigns_atom.mpr (World.has_tap.mp (hx.mono hq))
  have hs : W.Sees (test Q) x := (World.sees_read etype).mpr ⟨ha, hx⟩
  exact ((World.sees_read etype).mp (hs.mono h)).2

theorem eq_of_test (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (h : test P = test Q) : P = Q :=
  le_antisymm (le_of_test hq h.le) (le_of_test hp h.ge)

theorem test_sup (P Q : Probe L I X) : test (P ⊔ Q) = test P ⊔ test Q :=
  Probe.read_sup etype P Q

theorem test_tap (a : Plane) :
    test (Probe.tap a : Probe L I X) = Read.tap a (fun _ => id) :=
  Probe.read_tap etype a

theorem eq_of_shift {a : Plane} (h : P.shift a = Q.shift a) : P = Q :=
  le_antisymm (Probe.shift_le_shift_iff.mp h.le) (Probe.shift_le_shift_iff.mp h.ge)

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}

theorem read_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i)
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in U, (A i).Typed I (g i)) :
    ((P.pull 0 f).read g : Read L A) = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hg, World.has_pull, World.has_tap,
    World.sees_read (f := fun i z => f i (g i z)) (hg.mono fun i hi => hi.post (f i))]
  have ht := hx.typed hg
  have ha := hx.zero.map g
  exact and_congr_right' (and_iff_right ⟨ht, ha⟩)

theorem test_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i) :
    test (P.pull 0 f) = P.read (fun i => f i) :=
  read_pull _ _ etype

theorem eq_of_realizes {R S : Read L A} {b c : ∀ i, Body (L.lab i) (Z i)}
    (hr : R.Realizes b) (hs : S.Realizes c) (h : ∀ᶠ i in U, b i = c i) : R = S :=
  le_antisymm (hr.le hs (h.mono fun _ hi => hi.le)) (hs.le hr (h.mono fun _ hi => hi.ge))

end

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} [Costs]
variable {L : LocalModel B p} {s : ℝ} {I : Sector} {S : Shape} {a b c d : Plane}

theorem realizes_test (hs : 0 ≤ s) :
    (test (L.query I S a c s)).Realizes (L.queryBody S a c s) :=
  (realizes_query_body hs etype).congr (.of_forall fun _ => Body.comap_id _)

theorem realizes_test_leg (hs : 0 ≤ s) :
    (test (L.query I S 0 c s)).Realizes (fun i => (L.queryLeg S s i).atSite c) :=
  (Read.realizes_add_tap_zero_iff (fun _ => id)).mp (realizes_test hs)

private theorem tap_zero_le (hs : 0 ≤ s) : Probe.tap 0 ≤ L.query I S 0 c s := by

  have h : (L.query I S 0 c s).len = (test (L.query I S 0 c s)).cost := by
    rw [(realizes_test_leg hs).cost, query_def, Probe.len_ofBody _ (valid_query hs)]
    rfl
  rw [test, Probe.cost_read_id, Probe.defect, Probe.len_tap_zero, sub_zero] at h
  exact sup_eq_left.mp (Probe.eq_of_len le_sup_left h).symm

theorem tap_le_query (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s := by
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_tap, shift_query hs, add_neg_cancel]
  exact tap_zero_le hs

theorem query_le_taps (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c := by
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query hs, Probe.shift_sup, Probe.shift_tap,
    Probe.shift_tap, add_neg_cancel]
  apply le_of_test le_sup_left
  rw [test_sup, test_tap, test_tap]
  exact (realizes_test hs).le ((Read.realizes_tap ..).sup (Read.realizes_tap ..))
    (.of_forall fun _ => queryBody_le_taps)

theorem query_floor (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s := by
  apply eq_of_shift (a := -a)
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb (r) (hr : r ∈ I) : temp r 0 ≤ temp r (b + -a) := by
    simpa [← sub_eq_add_neg] using h r hr
  refine eq_of_test ((tap_zero_le hs).trans le_sup_left)
    ((Probe.tap_mono hb).trans (tap_le_query hs)) ?_
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes ((Read.realizes_tap ..).sup (realizes_test_leg hs))
    (realizes_test hs) (.of_forall fun _ => rfl)

private theorem query_score {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) :
    L.query I S a c s ≤ L.query I S a c s' := by
  have ht := hs'.trans hs
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query ht, shift_query hs', add_neg_cancel]
  refine le_of_test (tap_le_query hs') ((realizes_test_leg ht).le (realizes_test_leg hs') ?_)
  refine .of_forall fun _ => Leg.atSite_mono ?_ _
  rw [queryLeg_eq, queryLeg_eq]
  exact weighted_mono _ (int_scl L hs') (by simpa [av_scl]) _

theorem query_mono {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s)
    (h : ∀ r ∈ I, temp r c ≤ temp r d) :
    L.query I S a c s ≤ L.query I S a d s' := by
  have ht (r) (hr : r ∈ I) : temp r (c-d) ≤ temp r 0 := by
    simpa using h r hr
  have ha (r) (hr : r ∈ I) : temp r (a + (c-d)) ≤ temp r a := by
    simpa using h r hr
  have hh := (L.query I S a d s').shift_mono ht
  rw [Probe.shift_zero, shift_query hs', add_sub_cancel] at hh
  refine (query_score hs' hs).trans ?_
  rw [← query_floor hs' ha]
  exact sup_le hh (tap_le_query hs')

theorem cap_shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S (a+d) (c+d) s).cap (a+d) = (L.query I S a c s).cap a := by
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift,
    (add_sub_add_right_eq_sub)]

theorem has_shift_query {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔ (W.shift (-a)).Has (L.query I S 0 (c + -a) s) x := by
  rw [← World.has_shift (a := -a), shift_query hs, add_neg_cancel]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Degree/Exposed.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Profile MeasureTheory Cone OAI.NumberTheory.Beal.Segre ProbeCalculus

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
    {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (S : Sector) (d h : ℝ) [Costs]

omit [Costs] in
private theorem query_leg (L : LocalModel B p) (s : ℝ) (i : LocalModel.ι B) :
    L.queryLeg .id s i =
      Leg.power L.lab ((L.lab.scl s) • L.lift i) := by
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl

private theorem single_len (hb : Tendsto b u atTop) (s : Unit → ℝ) (hs : 0 < s ()) :
    oneCost u L b S (up d) (fun _ => up h) s =
      Asymptotic.pack u _ (fun ω => ((L ω).ask S (up d) (up h) (s () / b ω)).len) := by
  let f ω i := ((L ω).queryBody .id (up d) (up h) (s () / b ω) i).cost (Env.atom S _)
  refine Eq.trans (Eq.trans ?_ (Asymptotic.pack_mk u (LocalModel.U B) f).symm) ?_
  · simp [oneCost, f, LocalModel.queryBody, query_leg]
    rfl
  · apply Asymptotic.pack_congr
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with ω hω
    rw [LocalModel.ask, LocalModel.query_def, Probe.len_ofBody _ (LocalModel.BoseImpl.valid_query (div_nonneg hs.le hω))]

omit [Costs] in
private theorem roof_eq (s : Unit → ℝ) (r : ℝ) :
    roof (fun _ => h) s r = max (h - s () / r) 0 := by
  simp [roof, max_comm]

omit [Costs] in
private theorem load_eq (s : Unit → ℝ) (hh : 0 < h) (hs : 0 < s ()) :
    ∫ r, Segre.load (fun _ => h) s () r ∂logHaar = h / s () := by
  rw [show h / s () = (s () / h)⁻¹ from (inv_div ..).symm,
    ← logHaar_integral_Ioi_inv (div_pos hs hh), ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
    ← div_le_iff₀' hh, Set.indicator, Set.mem_Ici]

theorem exposed [Bose] (hb : Tendsto b u atTop) (s : Unit → ℝ)
    (hd : d < h) (hs : 0 < s ()) :
    Exposed u L b S (up d) (fun _ => up h) s (fun _ => (h-d)*S.mass/s ()) := by
  rintro ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := fun _ => h-d
  have der := (Segre.exposure H s (fun _ _ _ => rfl) () hh hs).2.const_mul S.mass
  rw [load_eq (h-d) s hh hs, mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine ⟨_, der, ?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hs)] with t ht
  let t' : Unit → ℝ := s + Pi.single () t
  have hp : 0 < t' () := by simpa [t'] using neg_lt_iff_pos_add'.mp ht
  have hi := (radial_roof H t' (fun | () => hp)).logIntegrable_sub
    (radial_roof H s (fun | () => hs)) |t| fun _ hr => by
      simpa [t'] using roof_lip H s () t 0 hr
  refine (congrArg₂ (· - ·) (single_len _ _ _ _ _ _ hb t' hp) (single_len _ _ _ _ _ _ hb s hs)).trans ?_
  refine (map_sub ..).symm.trans ?_
  have he := Asymptotic.mk_eq_const.mpr (Bose.tends_μ L S hb hi)
  apply Eq.trans _ (Asymptotic.outer_const _ (LocalModel.U B) _)
  rw [← he, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with ω hω
  have cap := (L ω).bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) (cap.integrable_hinge _ _ _ hs),
    map_sub, ← cap.cap_ask _ (up d) _ hω hp, ← cap.cap_ask _ (up d) _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Bose/Coordinate.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {S : Shape} {s t : ℝ} {a c : Plane}

open Real

theorem score_mul {u v : B} (hu : L.av u = exp (-s)) (hv : L.av v = exp (-t)) :
    L.av (u * v) = exp (-(s+t)) := by
  rw [map_mul, hu, hv, ← exp_add]
  congr 1
  ring

theorem score_pow {u : B} (hu : L.av u = exp (-s)) (m : ℕ) :
    L.av (u ^ m) = exp (-(m*s)) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]

variable [Costs]

section
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)}

theorem realizes_scalar (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → L.R i} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, X i → L.S i} (hx : ∀ᶠ i in U B, ∀ z, L.π i (x i z) = f i z) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes (fun i =>
      (Leg.power L.lab (fun z => u * (x i z).val)).atSite c) :=
  (realizes_weighted hs hu hf hx).congr (.of_forall fun _ => by rw [weighted_id])

theorem realizes_select (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (fun z => select S (f i z))).atSite c) :=
  realizes_weighted hs hu hf (.of_forall fun _ _ => π_select ..)

theorem read_coord [Fintype S.D] (hs : 0 ≤ s)
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A) =
      Finset.univ.sup (fun d =>
        (L.ask I 0 c (S.w d * s)).read (fun i z => S.coord (f i z) d)) := by
  refine eq_of_realizes (realizes_select hs (av_scl L s) hf)
    (Read.realizes_finset_sup (fun d _ => realizes_scalar (by positivity)
      (score_pow (av_scl L s) _) ?_
      (x := fun i z => S.coord (select S (f i z)) d) ?_)) ?_
  · exact hf.mono fun _ hi => hi.post (fun x => S.coord x d)
  · exact .of_forall fun _ _ => by rw [← S.coord_map, π_select]
  · exact .of_forall fun _ => by rw [weighted_eq, atSite_sum]; rfl

end

theorem tap_le_ask (hs : 0 ≤ s) : Probe.tap a ≤ L.ask I a c s :=
  tap_le_query (S := Shape.id) hs

private theorem has_coord_zero {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S 0 c s) x ↔
      ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  let := Fintype.ofFinite S.D
  let A (i) := Env.atom I (S.X (L.R i))
  have h (hx : W.Assigns A x) :
      W.Has (L.query I S 0 c s) x ↔
        ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
    have e : W.Has (L.query I S 0 c s) x ↔ W.Sees (test (L.query I S 0 c s)) x := by
      rw [test, World.sees_read etype, and_iff_right hx]
      rfl
    rw [e, test, read_coord hs etype, World.sees_finset_sup, and_iff_right hx]
    refine forall_congr' fun d => ?_
    rw [imp_iff_right (Finset.mem_univ _), World.sees_read etype, and_iff_right hx]
    rfl
  constructor
  · intro hx
    have ha := World.has_tap.mp (hx.mono (tap_le_query hs))
    exact (h (World.assigns_atom.mpr ha)).mp hx
  · intro hx
    have ha (d) := World.has_tap.mp ((hx d).mono (tap_le_ask (by positivity)))
    refine (h (World.assigns_atom.mpr ?_)).mpr hx
    have ht : W.Typed I (fun i z => S.coord (x i z)) :=
      World.typed_pi.mpr fun d => (ha d).1
    have hu : W.At 0 (fun i z => S.coord (x i z)) :=
      World.at_pi.mpr fun d => (ha d).2
    constructor
    · simpa using ht.map (fun _ => S.coord.symm)
    · simpa using hu.map (fun _ => S.coord.symm)

theorem has_query_coord {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  rw [has_shift_query hs, has_coord_zero hs]
  exact forall_congr' fun d =>
    (has_shift_query (S := Shape.id) (show 0 ≤ (S.w d : ℝ) * s by positivity)).symm

section

omit [Costs]
variable {ι : Type} {u : Ultrafilter ι} {K : Series u}
variable {X Y : ι → Type}

theorem iso_atom (I : Sector) (e : ∀ i, X i ≃ Y i) :
    ∀ᶠ i in u, (Env.atom I (X i)).IsIso (Env.atom I (Y i)) (e i) :=
  .of_forall fun i J x y => by simp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem len_eq_of_equiv {P : Probe K I X} {Q : Probe K I Y}
    (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (e : ∀ i, X i ≃ Y i)
    (h : ∀ (W : World K) (x : W.Val X), W.Has P x ↔ W.Has Q (fun i z => e i (x i z))) :
    P.len = Q.len := by
  rw [← cost_test hp, ← cost_test hq, ← Read.cost_comap (iso_atom I e)]
  congr 1
  rw [test, test, Read.comap_read ((iso_atom I e).mono fun _ hi => hi.local) etype]
  refine Read.ext fun W x _ => ?_
  rw [World.sees_read etype, World.sees_read etype]
  exact and_congr_right' (h W x)

end

private theorem len_coord (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S 0 c s).len = ∑ d, (L.ask I 0 c (S.w d * s)).len := by
  rw [← Probe.len_pi]
  refine len_eq_of_equiv (tap_le_query hs) ?_ (fun _ => S.coord) ?_
  · refine Probe.le_iff.mpr fun W y hy => World.has_tap.mpr ⟨hy.typed, World.at_pi.mpr ?_⟩
    intro d
    exact (World.has_tap.mp ((World.has_pi.mp hy d).mono (tap_le_ask (by positivity)))).2
  · intro W x
    rw [has_coord_zero hs, World.has_pi]

theorem cap_eq_len_query (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = (L.query I S 0 (c-a) s).len := by
  rw [← cap_shift_query hs (-a), add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_eq_len_ask (hs : 0 ≤ s) :
    (L.ask I a c s).cap a = (L.ask I 0 (c-a) s).len :=
  cap_eq_len_query (S := Shape.id) hs

theorem cap_query (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a := by
  rw [cap_eq_len_query hs, len_coord S hs]
  exact Finset.sum_congr rfl fun _ _ => (cap_eq_len_ask (by positivity)).symm

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

end
end
end

/- OAI/NumberTheory/Beal/Degree/Penalty.lean -/
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open Filter Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)

private abbrev model (s : ℝ) (i : LocalModel.ι B) (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())

private theorem model_av {s : ℝ} (hs : 0 ≤ s) (i) (v) :
    L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) (L.lift_av _)

private theorem perm {s : ℝ} (hs : 0 ≤ s) (b : ℝ)
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm (Unit → L.R i),
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u : B := L.lab.scl s
  have hu : L.av u = exp (-s) := L.lab.av_scl _
  have hzO x : z x / u ∈ L.O := L.mem_O_of_lt (by
    rw [map_div₀, hu, div_lt_one (exp_pos _)]
    exact hz x)
  filter_upwards [eventually_all.mpr (fun x => L.eventually_mem_S (hzO x)),
    L.tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-b)))] with i hi hb
  refine ⟨fun t => Equiv.subRight (fun _ => L.red i (t/u)), fun x v => ?_⟩
  let a := L.lift i (v ())
  let a' := L.lift i (v () - L.red i (z x / u))
  change L.av (u*a - z x - u*a') ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ (L.lab.scl_ne_zero s)],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) (L.lab.scl_mem_int.mpr hs)).trans (le_trans ?_ hb)
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (hi x)) (L.lift_mem _),
    L.red_sub (L.lift_mem _) (hi x), L.red_lift, L.red_lift]

variable {Ω : Type} {u : Ultrafilter Ω}

omit [Field B] [CharZero B] in
private theorem conclude {c d : Ω → ℝ} {a b : Ω × LocalModel.ι B → ℝ} {t : ℝ}
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err : Ω → ℝ} (he : Tendsto err u (nhds 0))
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat B u = tensor u (LocalModel.U B) from rfl] at model
  rw [map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le (v := LocalModel.U B), map_add, Asymptotic.outer_const]
  refine le_trans ?_ (add_le_add le_rfl model)
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero (Asymptotic.outer _ _ (Asymptotic.mk u d) + _),
    ← map_zero (Asymptotic.outer u (LocalModel.U B)), ← Asymptotic.mk_eq_zero.mpr he]
  simp only [Asymptotic.outer_mk, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono ((eventually_tensor ..).mpr actual)

private theorem env (S : Sector) (Y : Type) :
    Env.pi (fun _ : Unit => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩

theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let t := (h-d)*S.mass/s
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := t
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have large := rate.1.eventually (eventually_gt_atTop 0)
    let y (ω : Ω) := model (L ω) (s / b ω)
    let M : Legs Unit Unit L :=
      fun q _ => Leg.series _ (y q.1 q.2) (pen q.1)
    let g (ω : Ω) (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    have gain : Asymptotic.const _ (-G (0,t)) ≤ T.cost M - T.cost T.raw := by
      refine le_trans ?_ (T.gain M g (fun _ => gmin) ?_ ?_ ?_)
      · rw [Fintype.sum_unique]
      · intro _
        have f : ContinuousAt (fun q : ℝ × (Unit → ℝ) => (q.1, q.2 ())) (0, fun _ => t) := by fun_prop
        exact (ct.tendsto.comp f).neg
      · apply (eventually_tensor ..).mpr
        filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,h0,hm,_⟩ := hw
        refine .of_forall fun i _ k => ?_
        simp only [g, neg_neg, Fintype.prod_unique]
        exact (Leg.gen_series (model_av _ (div_nonneg hs.le hb.le) i) h0 hm).mem (k ())
      · filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,_,hm,hw⟩ := hw
        intro j
        constructor
        · intro k k' h
          simp only [net, Trial.scores, T, Fintype.sum_unique, g]
          exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h _))
            (div_nonneg hs.le hb.le)) (neg_le_neg (hm (h _)))
        · intro d n _
          apply le_trans (neg_le_neg (hw n (d ())))
          rw [← Finset.expect_neg_distrib]
          rw [mean]
          exact (Fintype.expect_equiv (Equiv.piUnique (fun i => WeakComposition n (d i)))
            (fun m : Keys n d => g ω j (parts m 0)) (fun w => -pen ω (w.val 0)) (fun _ => rfl)).ge
    refine conclude gain ((boseCost_tendsto_atTop (dist (up d) (up h))).comp rate.1) ?_
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm (L ω) hs (b ω) (Z ω) hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp only [Trial.raw, plain, Fintype.sum_unique, T, env]
    exact Penalty.transfer _ S hc (fun x => (hz x).le.trans (by simpa using hs)) ht
      (model_av _ hs i) h0 hm hb σ hσ (up d) h

end OAI.NumberTheory.Beal.Degree

end
end
