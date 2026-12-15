import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart01
import Conjectures.Erdos.Oai14Beal.DegreePart02
import Conjectures.Erdos.Oai14Beal.GaussPart01
import Conjectures.Erdos.Oai14Beal.OtherPart01
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorLayout
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Degree/Multinomial.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real

variable {p : ℕ}

section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m : ℕ} (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one (map_zero_le v 1) (map_one v)).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have e' : (x:K) * p + y * m = 1 := by simpa using congrArg (Int.cast (R := K)) e
  have small (a : ℤ) {b : K} (hb : v b < 1) : v ((a:K)*b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) v.map_neg)).trans_lt hb
  have := (hv _ _).trans_lt (max_lt (small x hp) (small y hm))
  simp [e'] at this

theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ multiplicity p m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl (hp.coprime_iff_not_dvd.mpr hk), mul_one]

end

private def defect (p m : ℕ) : ℝ := (m:ℝ) / (p-1) - multiplicity p m.factorial

private theorem defect_nonneg (hp : p.Prime) (m : ℕ) : 0 ≤ defect p m := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [defect, sub_nonneg, le_div_iff₀' (sub_pos.mpr h)]
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hm.ne').le

private theorem defect_step (hp : p.Prime) (m : ℕ) :
    defect p m ≤ defect p (m/p) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hm : (m:ℝ) + 1 ≤ (p:ℝ) + p * ((m/p:ℕ):ℝ) := by
    exact_mod_cast (show m + 1 ≤ p + p*(m/p) by
      have := Nat.mod_lt m hp.pos; have := Nat.mod_add_div m p; omega)
  rw [defect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul, Nat.cast_add, defect]
  have := sub_pos.mpr h
  field_simp
  linarith

private theorem defect_le_nat (hp : p.Prime) (m s : ℕ) :
    defect p m ≤ s + (m:ℝ)/(s+1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, div_one] using
      (show defect p m ≤ m from
        (sub_le_self _ (by positivity)).trans (div_le_self (by positivity) (by linarith)))
  | succ s ih =>
    calc
      _ ≤ defect p (m/p) + 1 := defect_step hp m
      _ ≤ _ := by
        have halve : (((m/p:ℕ):ℝ))/(s+1) ≤ m/(s+1+1:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hm : ((m/p:ℕ):ℝ)*2 ≤ m := by
            exact_mod_cast (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
          apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [Nat.cast_succ]
        linarith only [ih (m/p), halve]

private theorem defect_le (hp : p.Prime) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    defect p m ≤ t + (m:ℝ)/t :=
  (defect_le_nat hp m ⌊t⌋₊).trans (add_le_add (Nat.floor_le ht.le)
    (div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le))

open Finset

theorem vp_multinomial_le (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    (multiplicity p (Nat.multinomial s f):ℝ) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) (Nat.multinomial_spec s f)
  have hne (i) (_ : i ∈ s) := Nat.factorial_ne_zero (f i)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp only [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p (f i) := by
      simp only [defect, sum_sub_distrib, ← sum_div]
      have := defect_nonneg hp (∑ i ∈ s, f i)
      rw [defect, Nat.cast_sum] at this
      linarith only [this, e']
    _ ≤ _ := by
      simpa [sum_add_distrib, ← sum_div] using sum_le_sum (s := s) (fun i _ => defect_le hp (f i) ht)

theorem av_multinomial {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  have := mul_le_mul_of_nonpos_right (vp_multinomial_le hp s f ht) (log_nonpos hvp.le hl.le)
  simpa only [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr this

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Action.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open OAI.NumberTheory.Transcendence.PolyAction Matrix

variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]

namespace Homog

variable {d : ℕ}

def idx (m : WeakComposition n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m.val

@[simp] theorem idx_apply (m : WeakComposition n d) (j : Fin n) : idx m j = m.val j := rfl

theorem idx_inj : Function.Injective (idx (n := n) (d := d)) :=
  Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective

variable (d) (A B : Matrix (Fin n) (Fin n) R)

def mat : Matrix (WeakComposition n d) (WeakComposition n d) R :=
  subMat idx idx (affine A 0)

theorem closed : ClosedOn (idx (d := d)) (idx (d := d)) (affine A 0) := by
  intro m k hk
  have e : k.degree = (idx m).degree := by
    rw [Finsupp.degree_eq_weight_one]
    exact weight_eq_of_mem_support_monoEval_affine _ _ (by simp) (by simp) hk
  simp only [Finsupp.degree_eq_sum, idx_apply, m.property] at e
  exact ⟨⟨k,e⟩, by ext; rfl⟩

@[simp] theorem mat_one : mat d (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [mat, affine_one, subMat_X _ idx_inj]

theorem mat_mul : mat d (A*B) = mat d A * mat d B := by
  unfold mat
  rw [subMat_mul_of_closed idx_inj (closed d A)]
  simp_rw [bind₁_affine_affine, mulVec_zero, add_zero]

theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  simp [mat, map_subMat, map_affine, Function.comp_def]
  rfl

def mon (x : Fin n → R) (m : WeakComposition n d) : R :=
  ∏ j, x j ^ m.val j

theorem monoEval_idx (x : Fin n → R) (m : WeakComposition n d) :
    monoEval (idx m) x = mon d x m := monoEval_prod _ _

theorem action (x : Fin n → R) : mat d A *ᵥ mon d x = mon d (A *ᵥ x) := by
  have e := subMat_mulVec_monoEval idx_inj (closed d A) x
  simp_rw [monoEval_idx, eval_affine, add_zero] at e
  exact e

theorem mat_diagonal (x : Fin n → R) :
    mat d (diagonal x) = diagonal (mon d x) := by
  ext a b
  simp [mat, subMat_apply, monoEval_affine_diagonal, monoEval_idx,
    MvPolynomial.coeff_monomial, idx_inj.eq_iff, diagonal_apply]

variable [NeZero n]

def hub : WeakComposition n d :=
  ⟨Pi.single 0 d, by simp [Pi.single_apply]⟩

theorem mon_zero (x : Fin n → R) : mon d x (hub d) = x 0 ^ d := by
  simp [mon, hub, Pi.single_apply]

theorem mon_single : mon d (Pi.single (0 : Fin n) (1 : R)) = Pi.single (hub d) 1 := by
  funext m
  by_cases hm : m = hub d
  · rw [hm, Pi.single_eq_same, mon_zero, Pi.single_eq_same, one_pow]
  rw [Pi.single_eq_of_ne hm]
  obtain ⟨i, hi, hp⟩ : ∃ i ≠ 0, m.val i ≠ 0 := by
    by_contra! h
    apply hm
    have e : m.val 0 = d :=
      (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun _ _ hi => h _ hi)).symm.trans m.2
    exact Subtype.ext (funext fun i => by
      by_cases hi : i = 0 <;> simp [hub, hi, e, h])
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hi, zero_pow hp])

theorem toHub (h : ∀ i, A i 0 = 1) (m : WeakComposition n d) :
    mat d A m (hub d) = 1 := by
  have e := congrFun (action d A (Pi.single 0 1)) m
  rw [mon_single] at e
  simpa [mon, h] using e

open MvPolynomial in
theorem fromHub (h : ∀ i, A 0 i = 1) (m : WeakComposition n d) :
    mat d A (hub d) m = (Nat.multinomial Finset.univ m.val : R) := by
  have ha : affine A 0 0 = ∑ i, X i := by simp [affine, h]
  rw [mat, subMat_apply, monoEval_idx, mon_zero, ha]
  unfold MvPolynomial.coeff
  rw [coeff_sum_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [idx_apply, m.property, ↓reduceIte]
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  rfl

end Homog

open OAI.NumberTheory.Transcendence.MatrixApprox

abbrev Keys {I : Type} (n : ℕ) (d : I → ℕ) := ∀ i, WeakComposition n (d i)

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)

def blockMon (x : I → Fin n → R) (m : Keys n d) : R :=
  ∏ i, ∏ j, x i j ^ (m i).val j

variable [DecidableEq I]

def rep : (I → GL (Fin n) R) →* GL (Keys n d) R :=
  MonoidHom.toHomUnits {
    toFun := fun G => piKronecker (fun i => Homog.mat (d i) (G i).val)
    map_one' := by simp
    map_mul' := by
      intro G H
      simp only [Pi.mul_apply, Units.val_mul, Homog.mat_mul]
      exact piKronecker_mul .. }

theorem rep_apply (m l : Keys n d) :
    rep d G m l = ∏ i, Homog.mat (d i) (G i).val (m i) (l i) := rfl

theorem rep_action (x : I → Fin n → R) :
    (rep d G).val *ᵥ blockMon d x = blockMon d (fun i => (G i).val *ᵥ x i) := by
  have e := piKronecker_mulVec (fun i => Homog.mat (d i) (G i).val)
    (fun i => Homog.mon (d i) (x i))
  simp_rw [Homog.action] at e
  exact e

theorem rep_diagonal (x : I → Fin n → R) (hg : ∀ i, (G i).val = diagonal (x i)) :
    (rep d G).val = diagonal (blockMon d x) := by
  change piKronecker (fun i => Homog.mat (d i) (G i).val) = _
  simp_rw [hg, Homog.mat_diagonal]
  exact piKronecker_diagonal _

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Span.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}

def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K) : Prop :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S

abbrev Mixers (v : AbsoluteValue K ℝ) (S : Subring K) (I : Type) (n : ℕ) :=
  {G : I → GL (Fin n) K // Mixes v S G}

theorem Mixes.mul {G H : I → GL (Fin n) K}
    (hg : Mixes v S G) (hv : IsNonarchimedean v) (hh : Mixes v S H) :
    Mixes v S (G * H) :=
  fun i => ⟨(hg i).1.mul hv (hh i).1, fun _ _ => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    exact S.sum_mem (fun _ _ => S.mul_mem ((hg i).2 ..) ((hh i).2 ..))⟩

private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K)
    (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) :
    Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  refine ⟨h G (fun i => (hg i).1), ?_⟩
  rw [← map_inv]
  exact h _ (fun i => (hg i).2)

private theorem mixes_involution (hs : ∀ x ∈ S, v x ≤ 1)
    (A : Matrix (Fin n) (Fin n) K) (ha : A*A = 1) (hm : ∀ i j, A i j ∈ S) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = A := by
  let U : GL (Fin n) K := ⟨A,A,ha,ha⟩
  have h : Size v U 1 := fun i j => hs _ (hm i j)
  exact ⟨⟨fun _ => U, fun _ => ⟨⟨h,h⟩,hm⟩⟩, fun _ => rfl⟩

private theorem hub_actions [NeZero n] (hs : ∀ x ∈ S, v x ≤ 1) :
    ∃ G H : Mixers v S I n, (∀ i a, G.val i a 0 = 1) ∧ (∀ i a, H.val i 0 a = 1) := by
  let A : Matrix (Fin n) (Fin n) K :=
    of fun i j =>
      (if 0 = j then 1 + (if i = 0 then 1 else 0) else 0) - (if i = j then 1 else 0)
  have am i j : A i j ∈ S := by
    simp only [A, of_apply]
    apply S.sub_mem
    · split
      · apply S.add_mem S.one_mem
        split <;> simp
      · exact S.zero_mem
    · split <;> simp
  have aa : A*A = 1 := by
    have row j : A 0 j = if 0 = j then 1 else 0 := by by_cases h : 0 = j <;> simp [A,h]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => enter [2,k,1]; unfold A; rw [of_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [row]
    simp [A]
  have col i : A i 0 = 1 := by simp [A]
  obtain ⟨G,hg⟩ := mixes_involution (I := I) hs A aa am
  obtain ⟨H,hh⟩ := mixes_involution (I := I) hs Aᵀ
    (by rw [← transpose_mul, aa, transpose_one]) (fun _ _ => am ..)
  exact ⟨G,H,by simp [hg,col], by simp [hh,col]⟩

private theorem diag_action (hv : IsNonarchimedean v)
    (x : I → Fin n → K) (hx : ∀ i j, x i j ∈ S ∧ v (x i j) = 1) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = diagonal (x i) := by
  let D i := dia fun j => Units.mk0 (x i j) (v.pos_iff.mp (by rw [(hx i j).2]; norm_num))
  have hd i : (D i).val = diagonal (x i) := rfl
  refine ⟨⟨D,fun i => ⟨Iso.mk hv ?_ ?_, ?_⟩⟩,hd⟩
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).2.le
    · simp
  · rw [hd, det_diagonal, map_prod]
    exact Finset.prod_eq_one fun j _ => (hx i j).2
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).1
    · exact S.zero_mem

variable [Fintype I] [DecidableEq I]
variable (hv : IsNonarchimedean v)
variable (hs : ∀ x ∈ S, v x ≤ 1)
variable {a : ℝ} (ha : 0 < a) (hu : ∃ uniformizer ∈ S, v uniformizer = exp (-a))
variable (d : I → ℕ)

include hv hs ha hu

private theorem select (c : Keys n d → K) {b : ℝ}
    (hc : ∀ (G : I → GL (Fin n) K) (w : Keys n d → K), Mixes v S G →
      (rep d G).val = diagonal w → v (∑ i, c i * w i) ≤ exp b)
    (m : Keys n d) :
    v (c m) ≤ exp (b + 2*a*∑ i, (d i:ℝ)) := by
  rw [← Nat.cast_sum]
  refine interpolate hv hs ha hu (fun i (j : I × Fin n) => (i j.1).val j.2)
    ?_ _ ?_ c ?_ m
  · intro i k h
    exact funext fun j => Subtype.ext (funext fun l => congrFun h (j,l))
  · intro i
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (i j).property
  · intro x hx
    obtain ⟨G,hg⟩ := diag_action hv (fun i j => x (i,j)) (fun i j => hx (i,j))
    simp_rw [Fintype.prod_prod_type]
    exact hc _ _ G.property (rep_diagonal d _ _ hg)

private theorem pick
    (z : Keys n d → Keys n d → K) {b : ℝ}
    (hz : ∀ G : Mixers v S I n, v (∑ i, ∑ j, z i j * rep d G.val i j) ≤ exp b)
    (m l h : Keys n d) (G H : Mixers v S I n) :
    v (z m l * (rep d G.val m h * rep d H.val h l)) ≤ exp (b + 6*a*∑ i, (d i:ℝ)) := by
  let δ := 2*a*∑ i, (d i:ℝ)
  have row F (hf : Mixes v S F) :
      v (∑ j, z m j * rep d F m j) ≤ exp (b + δ) := by
    refine select hv hs ha hu d (fun i => ∑ j, z i j * rep d F i j) ?_ m
    intro D w hd he
    apply le_trans _ (hz ⟨_, hd.mul hv hf⟩)
    dsimp only
    rw [map_mul, Units.val_mul, he]
    refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, mul_assoc, mul_comm (w i)]
  have col F (hf : Mixes v S F) :
      v (z m l * rep d F m l) ≤ exp (b + δ + δ) := by
    refine select hv hs ha hu d (fun j => z m j * rep d F m j) ?_ l
    intro D w hd he
    apply le_trans _ (row _ (hf.mul hv hd))
    rw [map_mul, Units.val_mul, he]
    simp [mul_assoc]
  rw [show b + 6*a*∑ i, (d i:ℝ) = b + δ + δ + δ by unfold δ; ring]
  refine select hv hs ha hu d (fun i => z m l * (rep d G.val m i * rep d H.val i l)) ?_ h
  intro D w hd he
  apply le_trans _ (col _ (G.property.mul hv (hd.mul hv H.property)))
  rw [map_mul (rep d), map_mul (rep d), Units.val_mul, Units.val_mul, he, Matrix.mul_apply, Finset.mul_sum]
  refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
  rw [diagonal_mul]
  ring

theorem rep_span [CharZero K] [NeZero n] {p : ℕ} (hp : p.Prime) (hl : v p < 1)
    {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (6*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  obtain ⟨G,H,hg,hh⟩ := hub_actions (I := I) (n := n) hs
  let h : Keys n d := fun i => Homog.hub (d i)
  have left : rep d G.val m h = 1 := by
    rw [rep_apply]
    exact Finset.prod_eq_one fun i _ => Homog.toHub _ _ (hg i) _
  have right : exp (∑ i, (n*t + d i / t) * log (v p)) ≤ v (rep d H.val h l) := by
    rw [rep_apply, map_prod, exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i _
    rw [show h i = Homog.hub (d i) from rfl, Homog.fromHub _ _ (hh i)]
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  have e := pick hv hs ha hu d z hz m l h G H
  rw [left, one_mul, map_mul] at e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left right (v.nonneg _)).trans e

end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/LegSum.lean -/
section
section
namespace OAI.NumberTheory.Beal.Cone.Leg

variable {L : PriceModel} {X Y : Type} {ι : Type*}

theorem space_sum (s : Finset ι) (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem comap_sum (s : Finset ι) (M : ι → Leg L X) (p : Y → X) :
    (∑ i ∈ s, M i).comap p = ∑ i ∈ s, (M i).comap p :=
  map_sum (⟨⟨fun m : Leg L X => m.comap p, comap_zero _⟩,
    fun _ _ => comap_add ..⟩ : Leg L X →+ Leg L Y) M s

theorem place_sum (s : Finset ι) (M : ι → Leg L X) (a : Plane) :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m : Leg L X => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg L X →+ Body L X) M s

theorem prod_mem_sum (s : Finset ι) {M : ι → Leg L X} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) :
    ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, space_add]
    exact Submodule.mul_mem_mul (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open scoped Pointwise in
theorem gen_sum {I : Type} [Fintype I] {M : I → Leg L X} {D : I → Type}
    {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen (f i)) :
    (∑ i, M i).Gen (fun k : ∀ i, D i => ∏ i, f i (k i)) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 1
  ext u
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => f i (k i), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose k hk using fun i => Set.mem_range.mp (hg (Finset.mem_univ i))
    exact ⟨k, Finset.prod_congr rfl (fun i _ => hk i)⟩

end OAI.NumberTheory.Beal.Cone.Leg

end
end

/- OAI/NumberTheory/Beal/Degree/Tensor.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

structure Stage (L : PriceModel) (X J : Type) where
  c : Fam L.K X
  h : J → Plane

variable {L : PriceModel} {X J : Type} {D E : J → Type}

abbrev Lines (L : PriceModel) (X : Type) {J : Type} (D : J → Type) :=
  ∀ j, X → D j → L.K

def Lines.act [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (f : Lines L X D) (A : ∀ j, GL (D j) L.K) :
    Lines L X D := fun j x => (A j).val *ᵥ f j x

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

@[simp] theorem Lines.act_one : f.act 1 = f := by funext j x; simp [act]

theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by
  simp [act, dia, mulVec_diagonal]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

abbrev fam (f : Lines L X D) : Fam L.K X :=
  S.c.tmul (Fam.tpi (fun j => Fam.atom (S.h j) (fun k x => f j x k)))

def val (f : Lines L X D) : WithBot ℝ :=
  L.price.val (S.fam f).lay (S.fam f).total

theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) :=
  Fam.total_apply _ _

variable [Finite X] {f : Lines L X D}

theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) :
    S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'

theorem val_eq_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  have g := hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))
  exact Proof.val_ord g (hb.add_right _)

theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E}
    (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem val_le_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))

theorem val_le_reindex {g : Lines L X D}
    (e : Equiv.Perm X)
    (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) :
    S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j)
      (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs

end basic

section proj

variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

theorem proj {s : Finset Plane}
    (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s)
    (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    rw [Finset.sum_eq_single (fun j => label j (p.2 j))]
    · simp [total_apply, F]
    · intro d _ hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd.symm
      rw [total_apply]
      exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
    · simp
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _

end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) :
    S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    rw [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)]
    exact hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]

private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y)
    (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁)
    (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by linear_combination hn y / 2)
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  apply k.trans
  generalize L.price.real M (T * d₀) = x, L.price.real M (T * d₁) = z
  linarith only [le_max_left x z, le_max_right x z]

theorem val_mid_aux (f : Lines L X D)
    (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    rw [Pi.mul_apply, total_apply, total_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, Lines.act_dia, Finset.prod_mul_distrib]
    ac_rfl
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)

theorem val_mid (f : Lines L X D)
    (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring)
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h

variable {W : Type} (f : W → Lines L X D)

private theorem compare (A B : ∀ j, GL (D j) L.K) : ∃ t : ℝ, ∀ w,
    S.val ((f w).act A) ≤ S.val ((f w).act B) + ↑t := by
  have size (j) : ∃ t : ℝ, Size L.av ((A * B⁻¹) j) (exp t) := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun p : D j × D j =>
      L.av ((A * B⁻¹) j p.1 p.2))).bddAbove
    exact ⟨t, fun k i => (ht ⟨(k,i),rfl⟩).trans (add_one_le_exp t |>.trans' (by linarith))⟩
  choose b hb using size
  refine ⟨∑ j, b j, fun w => ?_⟩
  rw [← inv_mul_cancel_right A B, Lines.act_mul]
  exact S.val_act_le _ _ b hb

private theorem sup_real {w₀ : W} {A : ∀ j, GL (D j) L.K} {m : ℝ}
    (hn : S.val (f w₀) ≠ ⊥) (hm : ∀ w, S.val ((f w).act A) ≤ ↑m)
    (B : ∀ j, GL (D j) L.K) :
    ∃ t : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑t) ∧
      ∀ x : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑x) → t ≤ x := by
  have : Nonempty W := ⟨w₀⟩
  have hb : BddAbove (Set.range (fun w => S.val ((f w).act B))) := by
    obtain ⟨t, ht⟩ := S.compare f B A
    exact ⟨↑m + ↑t, Set.forall_mem_range.mpr (fun w =>
      (ht w).trans (add_le_add (hm w) le_rfl))⟩
  have h := isLUB_ciSup hb
  have hn' : (⨆ w, S.val ((f w).act B)) ≠ ⊥ := by
    obtain ⟨t,ht⟩ := S.compare f 1 B
    intro he
    have h0 := (ht w₀).trans (add_le_add (h.1 (Set.mem_range_self w₀)) le_rfl)
    exact hn (by simpa [he] using h0)
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp hn'
  rw [← e] at h
  exact ⟨t, fun w => h.1 ⟨w,rfl⟩, fun x hx =>
    WithBot.coe_le_coe.mp (h.2 (Set.forall_mem_range.mpr hx))⟩

theorem det [∀ j, Nonempty (D j)]
    {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W)
    {r t : ℝ}
    (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  choose P leP Ple using S.sup_real f ((WithBot.bot_lt_coe r).trans_le lo).ne' hi
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B b hb
      refine Ple _ _ (fun w => ?_)
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (leP B w) le_rfl)
    · intro B r m hm
      refine Ple _ _ (fun w => ?_)
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul, WithBot.coe_max]
      refine (S.val_mid _ r m hm).trans (max_le_max (leP B w) ?_)
      rw [← Lines.act_mul]
      exact leP _ w
  have rP : r ≤ P 1 :=
    WithBot.coe_le_coe.mp (lo.trans (by simpa using leP 1 w₀))
  have symm B g : P (B * U g) ≤ P B := by
    refine Ple _ _ (fun w => ?_)
    obtain ⟨w', e, he, hf⟩ := hsymm w g
    rw [Lines.act_mul]
    refine le_trans (S.val_le_reindex e he ?_) (leP B w')
    intro j x
    exact congrArg ((B j).val.mulVec ·) (hf j x)
  have ho := sp_surjective L.av L.onto
  exact (add_le_add rP le_rfl).trans ((det_bound L.ultra ho hP U hu symm loss hs A).trans
    (Ple A t hi))

end Stage
end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Block.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Cone Body Real

structure Scene (L : PriceModel) (X I J : Type) where
  c : Body L X
  h : J → Plane
  z : I → X → L.K
  d : Plane
  int : ∀ i x, L.av (z i x) ≤ 1

variable {L : PriceModel} {X I J : Type} {n : ℕ}

def copies (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ r, b.comap (fun x => x r)

def copiesLeg (M : Leg L X) (n : ℕ) : Leg L (Fin n → X) :=
  ∑ r, M.comap (fun x => x r)

abbrev Data (L : PriceModel) (X I : Type) (n : ℕ) :=
  (Fin n → X) → I → Fin n → L.K

namespace Scene
variable [Finite X] (C : Scene L X I J)

def base : Body L X := C.c + tap L C.d id

theorem sep_base : C.base.Sep := (sep_tap _).add_left _

def stage (n : ℕ) : Stage L (Fin n → X) J :=
  ⟨Fam.tpi (fun r => C.base.out.comap (fun x => x r)), C.h⟩

theorem stage_gen (n : ℕ) : (copies C.base n).Gen (C.stage n).c :=
  gen_sum fun _ => C.base.out_gen.comap _

theorem copies_sep (n : ℕ) : (copies C.base n).Sep :=
  sep_pi fun _ => C.sep_base

def data (n : ℕ) : Data L X I n := fun x i r => C.z i (x r)

def input (s : I → J → ℝ) (j : J) (i : I) : X → L.K :=
  L.scl (s i j) • C.z i

omit [Finite X] in
theorem input_int {s : I → J → ℝ} (hs : 0 ≤ s) (j i x) : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem (L.scl_mem_int.mpr (hs i j)) (C.int i x)

section
variable [Fintype J]

def body (M : J → Leg L X) : Body L X :=
  C.base + ∑ j, (M j).atSite (C.h j)

theorem ord_copies [Costs] [Nonempty X] (n : ℕ) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  have h : (C.body M).Sep := C.sep_base.add_right _
  have e := Costs.ord_pi (fun _ : Fin n => h)
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using e

end

variable [Fintype I]

def raw (s : I → J → ℝ) (j : J) : Leg L X :=
  ∑ i, Leg.power L (C.input s j i)

end Scene

section
variable [Fintype I]

def entry (s : I → J → ℝ) (j : J) (w : Data L X I n) (k : Fin n → I → ℕ)
    (x : Fin n → X) : L.K :=
  ∏ r, ∏ i, (L.scl (s i j) * w x i r) ^ k r i

def parts {d : I → ℕ} (m : Keys n d) (r : Fin n) (i : I) : ℕ :=
  (m i).val r

def block (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n) :
    Lines L (Fin n → X) (fun j => Keys n (d j)) :=
  fun j x m => entry s j w (parts m) x

theorem block_eq (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n)
    (j : J) (x : Fin n → X) :
    block s d w j x = blockMon (d j) (fun i => L.scl (s i j) • w x i) :=
  by
    funext m
    unfold block entry blockMon
    rw [Finset.prod_comm]
    rfl

end

namespace Scene

variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}

private theorem gen_raw {D : Type} (n : ℕ) (j : J) (e : D → ℕ)
    (h : ∀ i, (Leg.power L (C.input s j i)).Gen (fun k => C.input s j i ^ e k)) :
    (copiesLeg (C.raw s j) n).Gen
      (fun k : Fin n → I → D => entry s j (C.data n) (fun r i => e (k r i))) := by
  have g := Leg.gen_sum fun r : Fin n =>
    (Leg.gen_sum h).comap (fun x : Fin n → X => x r)
  refine (congrArg ((copiesLeg (C.raw s j) n).Gen) ?_).mp g
  funext k x
  simp [entry, data, input, Finset.prod_apply]

variable [Fintype J] [Nonempty X]

theorem block_le [Costs] (hs : 0 ≤ s) (d : J → I → ℕ) (n : ℕ) :
    (C.stage n).val (block s d (C.data n)) ≤ ↑(n * (C.body (C.raw s)).ord) := by
  rw [← C.ord_copies]
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  exact (C.gen_raw n j id (fun i => Leg.gen_power (C.input_int hs j i))).mem (parts m)

def Good (s : I → J → ℝ) (ε : ℝ) (n : ℕ) (d : J → I → ℕ) : Prop :=
  ↑(n * ((C.body (C.raw s)).ord - ε)) ≤ (C.stage n).val (block s d (C.data n))

open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

private theorem choose_n (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.tendsto_log_linear m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h

theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ d, C.Good s ε n d := by
  classical
  let T : Finset Plane := insert 0
    (C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h)
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) (J := J) (Flat.width T) (Nat.card X) hε
  let S := C.stage n
  have hc : S.c.lay.supp ⊆ T := by
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_)
    change C.base.out.lay.supp ⊆ T
    intro x hx
    simp [T,hx]
  have hh (j) : S.h j ∈ T := by change C.h j ∈ T; simp [T]
  let D := Fin n → I → Fin (Nat.card X)
  let f : Lines L (Fin n → X) (fun _ : J => D) := fun j x k =>
    entry s j (C.data n) (fun r i => (k r i).val) x
  let label (_ : J) (k : D) (i : I) : Fin (n * Nat.card X + 1) :=
    ⟨∑ r, (k r i).val, Nat.lt_succ_of_le (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (k r i).isLt.le))⟩
  obtain ⟨a,ha⟩ := S.proj (Finset.insert_nonempty ..) hc hh label f
  let d j i := (a j i).val
  have hv : S.val f = ↑(n * (C.body (C.raw s)).ord) := by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ (C.stage_gen n) (C.copies_sep n)
    exact fun j => C.gen_raw n j Fin.val (fun i => Leg.gen_power_card (C.input_int hs j i))
  refine ⟨n,hn,d,?_⟩
  unfold Good
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (n:ℝ) * ε)),
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← hv]
  refine ha.trans (add_le_add (S.val_mono ?_) (WithBot.coe_le_coe.mpr ht))
  intro j k
  by_cases hk : label j k = a j
  · simp only [hk, ↓reduceIte]
    let m : Keys n (d j) :=
      fun i => ⟨fun r => (k r i).val, congrArg Fin.val (congrFun hk i)⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _

variable {C}

theorem Good.perturb [Costs] [NeZero n] {d : J → I → ℕ} {ε : ℝ} {t : I → J → ℝ}
    (h : C.Good s ε n d) (ht : 0 ≤ t) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) ≤ (C.body (C.raw t)).ord := by
  let c j i := L.scl (t i j) / L.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  have nc j i : c j i ≠ 0 := by simp [c]
  have na j : a j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nc j i))
  have be j x m : block t d (C.data n) j x m = a j * block s d (C.data n) j x m := by
    rw [block_eq, block_eq]
    unfold a blockMon
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e : c j i ^ d j i = ∏ r, c j i ^ (m i).val r := by
      rw [Finset.prod_pow_eq_pow_sum, (m i).property]
    rw [e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by
      simp [← mul_pow, c, ← mul_assoc])
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have logeq j :
      (n:ℝ) * ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) = log (L.av (a j)) := by
    unfold a
    rw [map_prod, log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold c
      rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
        log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
    · exact fun i _ => L.av.eq_zero.not.mpr (pow_ne_zero _ (nc j i))
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  apply le_trans _ (C.block_le ht d n)
  rw [(C.stage n).val_scale _ _ a na be]
  exact add_le_add h le_rfl

end Scene
end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Gain.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

def Load [Fintype I] (M : Leg L X) (z : I → X → L.K) (pen : (I → ℕ) → ℝ) : Prop :=
  ∀ k, L.scl (pen k) • ∏ i, z i ^ k i ∈ M.space

namespace Load

variable [Fintype I] {M : Leg L X} {z : I → X → L.K} {pen : (I → ℕ) → ℝ}

theorem comap (h : Load M z pen) {Y : Type} (p : Y → X) :
    Load (M.comap p) (fun i => z i ∘ p) pen := by
  intro k
  refine Leg.mem_comap.mpr ⟨_,h k,?_⟩
  ext
  simp [Finset.prod_apply]

theorem translate (h : Load M z pen) (hm : Monotone pen) {E : Leg L X}
    (hc : E.Closed) {y : I → X → L.K} (hy : ∀ i, y i - z i ∈ E.space) :
    Load (M+E) y pen := by
  classical
  intro k
  let b i (m : Fin (k i + 1)) := (y i - z i) ^ (k i - m.val) * (k i).choose m.val
  have e i : y i ^ k i = ∑ m : Fin (k i + 1), z i ^ m.val * b i m := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using
      (add_pow) (z i) (y i - z i) (k i)
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul
    (L.shrink_scl (hm (show (fun i => (m i).val) ≤ k from
      fun i => Nat.lt_succ_iff.mp (m i).isLt)) (h _)) ?_
  exact hc.subring.prod_mem (fun i _ => hc.mul_mem (hc.pow_mem (hy i) _) (natCast_mem hc.subring _))

end Load

def net [Fintype I] (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) (k : I → ℕ) : ℝ :=
  (∑ i, (k i:ℝ) * s i j) - g j k

theorem load_net [Fintype I] (M : Leg L X) (z : I → X → L.K)
    (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) :
    Load M z (net s g j) ↔
    ∀ k, L.scl (-g j k) • ∏ i, (L.scl (s i j) • z i) ^ k i ∈ M.space := by
  refine forall_congr' fun k => ?_
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl (net s g j k)) =
      L.av (L.scl (-g j k) * ∏ i, L.scl (s i j) ^ k i) := by
    simp [net, sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib, exp_add, exp_sum,
      ← exp_nat_mul]
  exact ⟨L.shrink h.ge, L.shrink h.le⟩

theorem tap_pi (L : PriceModel) {Y : I → Type} [Fintype I] [∀ i, Finite (Y i)] (d : Plane) :
    ∑ i, tap L d (fun x : ∀ i, Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext (fun _ _ _ =>
    ⟨fun h ha => funext fun i => h i ha, fun h i ha => congrFun (h ha) i⟩))

namespace Scene

variable (C : Scene L X I J)

def Near (q : ℝ) (w : Data L X I n) : Prop :=
  ∀ x i r, L.av (w x i r - C.z i (x r)) ≤ exp (-q)

def err (w : Data L X I n) (r : Fin n) (i : I) : (Fin n → X) → L.K :=
  fun x => w x i r - C.z i (x r)

variable [Finite X]

theorem copies_base (n : ℕ) :
    copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]

variable [Fintype I]

def plus (M : Leg L X) (w : Data L X I n) : Leg L (Fin n → X) :=
  copiesLeg M n + ∑ r, ∑ i, Leg.power L (C.err w r i)

variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}

def factor (L : PriceModel) (g : J → (I → ℕ) → ℝ)
    (j : J) (k : Fin n → I → ℕ) : L.Kˣ :=
  ∏ r, Units.mk0 (L.scl (-g j (k r))) (L.scl_ne_zero _)

theorem Near.mem_plus (hw : C.Near q w) (hq : 0 < q) (j : J) (M : Leg L X)
    (h : Load M C.z (net s g j)) (hm : Monotone (net s g j))
    (k : Fin n → I → ℕ) :
    (fun x => (factor L g j k : L.K) * entry s j w k x) ∈ (C.plus M w).space := by
  let obs (r : Fin n) (i : I) : (Fin n → X) → L.K := fun x => w x i r
  have e : (fun x => (factor L g j k : L.K) * entry s j w k x) =
      ∏ r, L.scl (-g j (k r)) • ∏ i, (L.scl (s i j) • obs r i) ^ k r i := by
    ext
    simp [factor, entry, obs, Finset.prod_apply, Finset.prod_mul_distrib]
  rw [e, plus, copiesLeg, ← Finset.sum_add_distrib]
  refine Leg.prod_mem_sum _ (fun r _ => (load_net _ _ _ _ _).mp ?_ (k r))
  apply (h.comap _).translate hm (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  intro i
  have hl : Leg.power L (C.err w r i) ≤ ∑ i, Leg.power L (C.err w r i) :=
    Finset.single_le_sum (fun i _ => Leg.nonneg (Leg.power L (C.err w r i))) (Finset.mem_univ i)
  exact hl (Leg.mem_power fun x => (hw x i r).trans (by simpa using hq.le))

open Matrix

variable [Fintype J]

def budget (I : Type) [Fintype I] (d : Plane) (h : J → Plane) (q : ℝ) : ℝ :=
  ∑ j, ∑ _ : I, boseCost (dist d (h j)) q

variable [Costs] [Nonempty X]

theorem Near.plus_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
      n * ((C.body M).ord + budget I C.d C.h q) := by
  let T := tap L C.d (id : (Fin n → X) → _)
  have he : (T + ∑ j, ∑ r, ∑ i, (Leg.power L (C.err w r i)).atSite (C.h j)).FrameLE
      T (∑ j, ∑ _ : Fin n, ∑ _ : I, boseCost (dist C.d (C.h j)) q) := by
    refine frameLE_pay_sum _ _ fun j _ => frameLE_pay_sum _ _ fun r _ =>
      frameLE_pay_sum _ _ fun i _ =>
      wire_power (fun _ _ e => congrArg _ e) hq (fun x => hw x i r) _ _
  let B := copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)
  have hT : B + T = B := by
    unfold B T
    rw [C.copies_base, add_right_comm, add_assoc (copies C.c n), tap_add_self]
  have h := he id B ((C.copies_sep n).add_right _)
  rw [comap_id, comap_id, ← add_assoc, hT] at h
  simp only [plus, Leg.atSite_add, Leg.place_sum, Finset.sum_add_distrib]
  rw [← add_assoc, mul_add, ← C.ord_copies]
  simpa [B, budget, Finset.mul_sum] using h

variable [DecidableEq I]

def mat (L : PriceModel) (g : J → (I → ℕ) → ℝ) (n : ℕ) (d : J → I → ℕ) (j : J) :
    GL (Keys n (d j)) L.K :=
  dia (fun m => factor L g j (parts m))

theorem Near.val_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X)
    (h : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j))
    (d : J → I → ℕ) :
    (C.stage n).val ((block s d w).act (mat L g n d)) ≤
      ↑(n * ((C.body M).ord + budget I C.d C.h q)) := by
  apply le_trans _ (WithBot.coe_le_coe.mpr (hw.plus_bound hq M))
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  unfold mat
  simp only [Lines.act_dia]
  exact hw.mem_plus hq j _ (h j) (hm j) (parts m)

end Scene
end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/OrdinaryDeterminant.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)

namespace Scene
variable [Finite X] (C : Scene L X I J)

def Symmetry (q : ℝ) (S : Subring L.K) : Prop :=
  ∀ (n : ℕ) (G : Mixers L.av S I n),
    ∃ e : Equiv.Perm (Fin n → X), copies C.base n ≤ (copies C.base n).comap e ∧
      ∀ x i r, L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ exp (-q)

variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

def mean (d : I → ℕ) (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ) : ℝ :=
  𝔼 m : Keys n d, g (parts m 0)

theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]

namespace Scene

theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

def loss (n : ℕ) (d : I → ℕ) (a t w : ℝ) : ℝ :=
  (∑ i, (6*a*d i - (n*t + d i / t) * w)) / n

theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b

end Scene
end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Rear.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Rear

open Cone Body Real Matrix

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)

private theorem action {n : ℕ} (G : GL (Fin n) B)
    (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm (Fin n → L.R k), ∀ x r,
      L.av ((G.val *ᵥ (L.lift k ∘ x)) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ (L.lift k ∘ x)
  have hz x r : z x r ∈ L.S k := by
    unfold z mulVec dotProduct
    exact (L.S k).sum_mem (fun s _ => (L.S k).mul_mem (m r s) (L.lift_mem (x s)))
  let f x := L.red k ∘ z x
  have hf : Function.Injective f := by
    intro x y he
    funext r
    rw [← L.red_lift (x r), ← L.red_lift (y r),
      L.red_eq_iff (L.lift_mem _) (L.lift_mem _)]
    have b s := (L.red_eq_iff (hz x s) (hz y s)).mp (congrFun he s)
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro x r
  exact (L.red_eq_iff (hz x r) (L.lift_mem (f x r))).mp (L.red_lift _).symm

variable {I J : Type} [Fintype I]

def rows (S : I → Sector) : Rows (I → L.R k) where
  ι := I
  tag := S
  α _ := L.R k
  equiv := .refl _

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)

def scene : Scene L.lab (I → L.R k) I J where
  c := view L.lab ((rows L k S).backs r)
  h := h
  z i x := L.lift k (x i)
  d := d
  int _ _ := L.lift_av _

theorem symmetry {q : ℝ} (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q (L.S k) := by
  intro n G
  choose g hg using fun i => action L k (G.val i) (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm (fun (_ : Fin n) (_ : I) => L.R k)
  let e := c.trans ((Equiv.piCongrRight g).trans c.symm)
  refine ⟨e,?_,fun x i s => (hg i _ s).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ (tap_mono _ _ (fun _ _ he => e.injective he))
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  have ee : c x i = c y i :=
    (g i).injective (funext fun t => he t a' ha i hi)
  exact congrFun ee s

variable [Fintype J]

def front (M : J → Leg L.lab (I → L.R k)) : Body L.lab (I → L.R k) :=
  tap L.lab d id + ∑ j, (M j).atSite (h j)

def cost (M : J → Leg L.lab (I → L.R k)) : ℝ :=
  (front L k d h M).cost (.pi fun i => Env.atom (S i) _)

open Filter Topology

theorem tendsto [Costs] (M : J → Leg L.lab (I → L.R k)) :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop (𝓝 (cost L k S d h M)) := by
  have hF : (front L k d h M).Sep := (sep_tap _).add_right _
  refine (Costs.tendsto_cost (rows L k S) hF).congr ?_
  intro r
  simp only [Scene.body, Scene.base, scene, backed, front]
  rw [add_comm (_ + _) (view ..), add_assoc]

def oneBody (s : J → ℝ) : Body L.lab (L.R k) :=
  tap L.lab d id + ∑ j, (Leg.power L.lab (L.lab.scl (s j) • L.lift k)).atSite (h j)

theorem cost_raw [Costs] (s : I → J → ℝ) (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h (s i)).cost (Env.atom (S i) _) := by
  have hb (i) : (oneBody L k d h (s i)).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 1
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  · rfl
  · exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr (hs i j)) (L.lift_av x)

end OAI.NumberTheory.Beal.Degree.Rear

end
end
end

/- OAI/NumberTheory/Beal/Degree/ExposedDeterminant.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b)
    (S : I → Sector) (d : Plane) (h : J → Plane)
    (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)

private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))

structure Trial (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → LocalModel B p
  b : Ω → ℝ
  rate : Rate u L b
  S : I → Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, Exposed u L b (S i) d h (s i) (a i)

namespace Trial

abbrev Sample (B Ω : Type) := (Ω × LocalModel.ι B) × ℝ
abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]
abbrev full : Ultrafilter (Sample B Ω) :=
  tensor (flat B T.u) rear

theorem tendsto_flat :
    Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ?_)
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => hi

theorem tendsto_outer :
    Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ((eventually_tensor ..).mpr ?_))
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hi

abbrev zoom (z : Sample B Ω) := T.b z.1.1

theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer

theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z :=
  T.large.eventually (eventually_gt_atTop 0)

abbrev scores (ω : Ω) : I → J → ℝ := fun i j => T.s i j / T.b ω

end

abbrev scene (z : Sample B Ω) := Rear.scene (T.L z.1.1) z.1.2 T.S T.d T.h z.2

abbrev raw := plain T.L T.b T.s

abbrev cost (M : Legs J I T.L) := multiCost T.u T.L T.S T.d T.h M

def diff (M : Legs J I T.L) (z : Sample B Ω) :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord

variable [Costs]

theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  intro r
  exact sub_sub_sub_cancel_right ..

structure Report (I J : Type) where
  n : ℕ
  [nz : NeZero n]
  D : J → I → ℕ

instance instNumberTheoryBealDegreeExposedDeterminantReportnz : OAI.fieldType (@Report.nz) := @Report.nz

instance : Nonempty (Report I J) := ⟨⟨1,0⟩⟩

def Valid (r : Sample B Ω → Report I J) : Prop :=
  ∀ᶠ z in T.full, (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) (r z).n (r z).D

theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩

variable {T} {r : Sample B Ω → Report I J}

def Report.frac (r : Report I J) (b : ℝ) (j : J) (i : I) : ℝ :=
  (r.D j i : ℝ)/r.n/b

theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  obtain ⟨f,hf,h⟩ := T.ex i j
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    have := T.hs u v
    by_cases hi : u = i
    · by_cases hj : v = j
      · subst u v
        simpa [s] using (neg_le_iff_add_nonneg'.mp ht')
      simpa [s,hi,hj] using this.le
    simpa [s,hi] using this.le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  have p := hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le)
  apply le_trans _ p
  refine add_le_add le_rfl ?_
  simp only [scores, zoom, s, Pi.add_apply, add_div, sub_add_cancel_left]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, Report.frac]
      exact le_of_eq (by ring)
    · intro x _ h; simp [h]
  · intro x _ h; simp [h]

variable (T)

abbrev cut (z : Sample B Ω) := 1 / (T.zoom z)^2
abbrev logp (z : Sample B Ω) := log ((T.L z.1.1).av p.val)

def loss (r : Sample B Ω → Report I J) (j : J) (z : Sample B Ω) :=
  Scene.loss (r z).n ((r z).D j) (T.cut z) √(T.zoom z) (T.logp z)

omit [Fintype I] [Costs] in
private theorem squeeze :
    Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  obtain ⟨C,hC⟩ := T.rate.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))

variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) :
    Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      6 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 6).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  have eq := sq_sqrt hz.le
  generalize √(T.zoom z) = t at eq ⊢
  rw [← eq]
  ring

omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))

omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  obtain ⟨x,hx⟩ := (T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩

theorem gain [DecidableEq I]
    (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j))
    (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  obtain ⟨r,hr⟩ := T.valid
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    T.eventually_ok] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm (∑ _, _), ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..)
    le_rfl)) bound

end Trial
end OAI.NumberTheory.Beal.Degree

end
end
end

/- OAI/NumberTheory/Beal/Degree/Segre.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Segre

open OAI.Combinatorics

open Finset Real
open scoped BigOperators

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

omit [∀ i, Nonempty (X i)] in
private theorem split (i : I) (f : X i → ℝ) (g : (∀ j : {j // j ≠ i}, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i) * g (fun j => x j)) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i X) _ (fun p => f p.1 * g p.2)
    (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect, ← expect_mul]

private theorem marginal (i : I) (f : X i → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i)) = 𝔼 y, f y := by
  simpa using split i f (fun _ => 1)

private theorem deviation (μ v : I → ℝ) (f : ∀ i, X i → ℝ)
    (h : ∀ i, (𝔼 y, f i y) = μ i)
    (hv : ∀ i, (𝔼 y, f i y ^ 2) - μ i ^ 2 ≤ v i) :
    (𝔼 x : ∀ j, X j, |∑ i, f i (x i)|) ≤
      √((∑ i, μ i)^2 + ∑ i, v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : ∀ j, X j => |∑ i, f i (x i)|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at cs
  apply cs.trans
  rw [← sub_le_iff_le_add']
  simp only [sq, sum_mul_sum, expect_sum_comm, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [sq, ← marginal (X := X) i] using hv i
  · intro j _ hj
    let k : {j // j ≠ i} := ⟨j,hj⟩
    rw [sub_eq_zero]
    refine (split i (f i) (fun z => f j (z k))).trans ?_
    rw [h, marginal (X := fun (j : {j // j ≠ i}) => X j) k (f j), h]

end

variable {K : ℕ}

abbrev Inputs (K : ℕ) := Bool × Fin K

def sign (i : Inputs K) : ℝ := if i.1 then -1 else 1

theorem count_lip {k k' : Inputs K → ℕ} (h : k ≤ k') :
    (segreCount k' : ℝ) - segreCount k ≤
      (∑ i, (k' i : ℝ)) - ∑ i, (k i : ℝ) := by
  rw [sub_le_sub_iff]
  suffices segreCount k' + ∑ i, k i ≤ (∑ i, k' i) + segreCount k by exact_mod_cast this
  have b x : ∑ i, k (x,i) ≤ ∑ i, k' (x,i) := sum_le_sum (fun _ _ => h _)
  simp only [segreCount, Fintype.sum_prod_type, Fintype.sum_bool]
  have := b true
  have := b false
  omega

theorem count_ge (k : Inputs K → ℕ) :
    (∑ i, (k i:ℝ)) - |∑ i, sign i * k i| - 2*K ≤ 2*(segreCount k : ℝ) := by
  suffices aux : ∀ a b : ℕ, (b:ℝ) + a - |-(b:ℝ) + a| - 2*K ≤
      2*(min (a-K) b:ℕ) by
    simpa [Fintype.sum_prod_type, sign, segreCount] using
      aux (∑ i, k (false,i)) (∑ i, k (true,i))
  intro a b
  rcases le_total (a-K) b with h|h
  · rw [min_eq_left h]
    have le : (a:ℝ) ≤ ((a-K:ℕ):ℝ) + K := by exact_mod_cast (show a ≤ a-K+K by omega)
    linarith only [neg_le_abs (-(b:ℝ)+a), le]
  · rw [min_eq_right h]
    linarith only [le_abs_self (-(b:ℝ)+a), Nat.cast_nonneg (α := ℝ) K]

def bound (e : ℝ) (x : ℝ × (Inputs K → ℝ)) : ℝ :=
  e/2 * ((∑ i, x.2 i) -
    √((∑ i, sign i * x.2 i)^2 + ∑ i, x.2 i * (x.2 i + x.1)) - 2*K*x.1)

theorem continuous_bound (K : ℕ) (e : ℝ) : Continuous (bound (K := K) e) := by
  unfold bound
  fun_prop

variable {e b : ℝ}

theorem bound_le_mean (he : 0 ≤ e) (hb : 0 < b) (d : Inputs K → ℕ) (n : ℕ) [NeZero n] :
    bound e (1/b, fun i => (d i:ℝ)/n/b) ≤ mean d n (fun k => e/b * segreCount k) := by
  let μ i := (d i:ℝ)/n/b
  let y i (w : WeakComposition n (d i)) := (w.val 0:ℝ)/b
  have hy i : (𝔼 w, y i w) = μ i := by
    simp [y, μ, div_eq_mul_inv, ← expect_mul, WeakComposition.expect_val]
  let v i := μ i * (μ i + 1/b)
  have hv i : (𝔼 w, (sign i * y i w)^2) - (sign i * μ i)^2 ≤ v i := by
    have sq : sign i ^ 2 = 1 := by unfold sign; split <;> norm_num
    simp only [mul_pow, sq, one_mul, y, v, μ, div_pow]
    rw [← expect_div]
    rw [sub_le_iff_le_add]
    apply (div_le_div_of_nonneg_right (WeakComposition.expect_sq_le (d i) (0 : Fin n))
      (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  have dev := deviation (fun i => sign i * μ i) v (fun i w => sign i * y i w)
    (fun i => by rw [← mul_expect, hy]) hv
  calc
    _ ≤ 𝔼 m : Keys n d, e/2 * ((∑ i, y i (m i)) - |∑ i, sign i * y i (m i)| - 2*K*(1/b)) := by
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, expect_sub_distrib,
        expect_sum_comm]
      unfold bound
      apply mul_le_mul_of_nonneg_left _ (div_nonneg he (by norm_num))
      refine sub_le_sub (sub_le_sub (sum_le_sum ?_) dev) le_rfl
      exact fun i _ => ((marginal (X := fun i => WeakComposition n (d i)) i (y i)).trans (hy i)).ge
    _ ≤ _ := by
      refine expect_le_expect (fun m _ => ?_)
      let k := parts m 0
      simp only [y, ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos hb, mul_one,
        ← sub_div]
      rw [mul_div_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (count_ge k) hb.le)
        (div_nonneg he (by norm_num)))
      exact le_of_eq (by dsimp [k]; ring)

theorem bound_zero (e a : ℝ) (ha : 0 ≤ a) :
    bound (K := K) e (0, fun _ => a) = (2*(K:ℝ) - √(2*(K:ℝ)))/2 * (e*a) := by
  have h : ∑ i : Inputs K, sign i * a = 0 := by
    simp [Fintype.sum_prod_type, sign]
  simp [bound,h]
  rw [sqrt_mul_self ha]
  ring

end OAI.NumberTheory.Beal.Degree.Segre

namespace OAI.NumberTheory.Beal.Degree

open Segre Cone Filter

theorem segreTheory [Costs] : SegreTheory where
  bound {B} _ _ {p} {Ω} u L b rate {J} _ _ {K} S d h s a e M hs hes he ha ex bonus := by
    let T : Trial B p Ω (Inputs K) J := ⟨u,L,b,rate,S,d,h,fun _ => s,fun _ => hs,fun _ => a,ex⟩
    let g (ω : Ω) (j : J) (k : Inputs K → ℕ) := e j / b ω * segreCount k
    rw [Finset.mul_sum]
    refine le_trans ?_ (T.gain M g (fun j => bound (e j))
      (fun _ => (continuous_bound ..).continuousAt) bonus ?_)
    · exact Asymptotic.const_le.mpr (Finset.sum_le_sum (fun j _ => (bound_zero _ _ (ha j)).ge))
    filter_upwards [rate.1.eventually (eventually_gt_atTop 0)] with ω hb
    intro j
    refine ⟨?_,fun d n _ => bound_le_mean (he j) hb d n⟩
    intro k l hkl
    simp only [net, g, Trial.scores, T, ← Finset.sum_mul]
    have hsum : 0 ≤ (∑ i, (l i:ℝ)) - ∑ i, (k i:ℝ) :=
      sub_nonneg.mpr (Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (hkl i)))
    have he0 := he j
    linear_combination e j / (b ω) * count_lip hkl +
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hes j) hb.le) hsum

end OAI.NumberTheory.Beal.Degree

end
end
end
