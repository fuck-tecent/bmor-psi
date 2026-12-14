import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Mathlib.RingTheory.MvPolynomial.Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Perfect

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Derivative Ideal Filtration

section

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {F f g : WP σ s K} {d d' r r' : ℝ} {e : ℕ}

variable (p) in

def derivativeIndices (F : WP σ s K) : Finset (σ × Fin s →₀ ℕ) :=
  (invSupport p F).filter fun m => Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) / 4

variable (p) in

def IdealRep (F : WP σ s K) (d : ℝ) (g : WP σ s K) : Prop :=
  ∃ R : (σ × Fin s →₀ ℕ) → WP σ s K,
    (∀ m, Deg (wt p) d (R m)) ∧ g = ∑ m ∈ derivativeIndices p F, R m * invDeriv p m F

variable (p) in

structure DerivativeCertificate (F : WP σ s K) (e : ℕ) (d r : ℝ) (f : WP σ s K) : Prop where

  deg : Deg (wt p) d f

  rep : ∀ m, Finsupp.weight (wt p) m < r →
    IdealRep p F ((p : ℝ) ^ e * d) (invDeriv p m f ^ p ^ e)

namespace IdealRep

private theorem zero : IdealRep p F d 0 :=
  ⟨fun _ => 0, fun _ => Deg.zero, by simp⟩

private theorem mono (hg : IdealRep p F d g) (hd : d ≤ d') : IdealRep p F d' g := by
  obtain ⟨R, hR, eq⟩ := hg
  exact ⟨R, fun m => (hR m).mono hd, eq⟩

private theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, IdealRep p F d (a i)) :
    IdealRep p F d (∑ i ∈ t, a i) := by
  choose! R hdeg heq using ha
  refine ⟨fun m => ∑ i ∈ t, R i m, fun m => Deg.sum fun i hi => hdeg i hi m, ?_⟩
  rw [Finset.sum_congr rfl heq, Finset.sum_comm]
  simp_rw [Finset.sum_mul]

private theorem mul (hf : IdealRep p F d f) (hg : Deg (wt p) d' g) :
    IdealRep p F (d + d') (f * g) := by
  obtain ⟨R, hdeg, heq⟩ := hf
  refine ⟨fun m => R m * g, fun m => (hdeg m).mul hg, ?_⟩
  rw [heq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem C_mul (hf : IdealRep p F d f) (c : K) :
    IdealRep p F d (C c * f) := by
  rw [mul_comm]
  simpa only [add_zero] using hf.mul (g := C c) (Deg.C le_rfl)

end IdealRep

namespace DerivativeCertificate

theorem initial (hd : 0 ≤ d) (hF : Deg (wt p) d F) :
    DerivativeCertificate p F 0 d ((p : ℝ) ^ (s - 1) / 4) F := by
  classical
  refine ⟨hF, fun m hm => ?_⟩
  rw [pow_zero, one_mul, pow_zero, pow_one]
  by_cases h : invDeriv p m F = 0
  · rw [h]
    exact IdealRep.zero
  have hm' : m ∈ derivativeIndices p F := Finset.mem_filter.mpr ⟨mem_invSupport_iff.mpr h, hm.le⟩
  refine ⟨fun n => if n = m then 1 else 0, fun n => ?_, by simp [ite_mul, hm']⟩
  dsimp only
  split
  · exact Deg.one hd
  · exact Deg.zero

theorem mono (hf : DerivativeCertificate p F e d r f) (hd : d ≤ d') (hr : r' ≤ r) :
    DerivativeCertificate p F e d' r' f :=
  ⟨hf.deg.mono hd, fun m hm => (hf.rep m (hm.trans_le hr)).mono (by gcongr)⟩

private theorem index_zero (hf : Deg (wt p) d f) :
    DerivativeCertificate p F e d 0 f :=
  ⟨hf, fun m hm => ((weight_nonneg (wt_nonneg p) m).not_gt hm).elim⟩

private theorem deg_deriv (hf : DerivativeCertificate p F e d r f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) d (invDeriv p m f) :=
  (hf.deg.invDeriv m).mono (sub_le_self _ (weight_nonneg (wt_nonneg p) _))

variable [CharP K p]

private theorem mul (hf : DerivativeCertificate p F e d r f) (hg : DerivativeCertificate p F e d' r' g) :
    DerivativeCertificate p F e (d + d') (r + r') (f * g) := by
  classical
  refine ⟨hf.deg.mul hg.deg, fun m hm => ?_⟩
  rw [mul_add, invDeriv_mul, sum_pow_char_pow]
  apply IdealRep.sum
  rintro ⟨i, j⟩ hij
  have hij' : i + j = m := Finset.mem_antidiagonal.mp hij
  rw [← hij', map_add] at hm
  rw [mul_pow]

  rcases lt_or_ge (Finsupp.weight (wt p) i) r with hi | hi
  · exact (hf.rep i hi).mul (by simpa only [Nat.cast_pow] using (hg.deg_deriv j).pow (p ^ e))
  · rw [mul_comm (invDeriv _ _ f ^ _), add_comm]
    exact (hg.rep j (by linarith only [hm, hi])).mul
      (by simpa only [Nat.cast_pow] using (hf.deg_deriv i).pow (p ^ e))

private theorem sum {ι : Type*} {t : Finset ι} {a : ι → WP σ s K}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e d r (a i)) :
    DerivativeCertificate p F e d r (∑ i ∈ t, a i) := by
  refine ⟨Deg.sum (fun i hi => (ha i hi).deg), fun m hm => ?_⟩
  rw [map_sum, sum_pow_char_pow]
  exact IdealRep.sum fun i hi => (ha i hi).rep m hm

private theorem prod {ι : Type*} {t : Finset ι} {a : ι → WP σ s K} {d r : ι → ℝ}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e (d i) (r i) (a i)) :
    DerivativeCertificate p F e (∑ i ∈ t, d i) (∑ i ∈ t, r i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.sum_empty]
    exact index_zero (Deg.one le_rfl)
  | @insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (by simp [hj]))

theorem pow (hf : DerivativeCertificate p F e d r f) (n : ℕ) :
    DerivativeCertificate p F e (n * d) (n * r) (f ^ n) := by
  simpa [nsmul_eq_mul] using prod (t := Finset.range n) (fun _ _ => hf)

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (WP σ s K)}
    (hdeg : ∀ i j, Deg (wt p) d (M i j))
    (j₀ : ι) (hcert : ∀ i, DerivativeCertificate p F e d r (M i j₀)) :
    DerivativeCertificate p F e (Fintype.card ι * d) r M.det := by
  rw [Matrix.det_apply']
  apply sum
  intro τ _
  have sign (n : ℤ) : DerivativeCertificate p F e 0 0 (n : WP σ s K) :=
    index_zero (by simpa using Deg.C (w := wt p) (r := (n : K)) (d := 0) le_rfl)
  have col (j : ι) : DerivativeCertificate p F e d (if j = j₀ then r else 0) (M (τ j) j) := by
    split
    · subst j; exact hcert _
    · exact index_zero (hdeg _ _)
  simpa [nsmul_eq_mul] using (sign τ.sign).mul (prod (t := Finset.univ) fun j _ => col j)

omit [CharP K p] in

private theorem compose (m n : σ × Fin s →₀ ℕ) :
    invDeriv p m (invDeriv p n f) =
      ∑ t ∈ invSupport p f,
        coeff m (invDeriv p n (monomial t (1 : K))) • invDeriv p t f := by
  classical
  ext k
  change coeff k _ = coeff k _
  rw [coeff_invDeriv_comm, invDeriv_comm]
  have expand : invDeriv p k f = ∑ t ∈ invSupport p f,
      coeff k (invDeriv p t f) • monomial t (1 : K) := by
    ext t
    change coeff t _ = coeff t _
    rw [coeff_invDeriv_comm, coeff_sum_apply]
    by_cases h : invDeriv p t f = 0 <;> simp [mul_ite, h]
  rw [expand, map_sum, coeff_sum_apply, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, coeff_smul_apply, coeff_smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

theorem derivative (hf : DerivativeCertificate p F e d r f) (n : σ × Fin s →₀ ℕ) :
    DerivativeCertificate p F e d (r - Finsupp.weight (wt p) n) (invDeriv p n f) := by
  refine ⟨hf.deg_deriv n, fun m hm => ?_⟩
  rw [compose, sum_pow_char_pow]
  refine IdealRep.sum fun t _ => ?_
  by_cases h : Finsupp.weight (wt p) t < r
  · rw [Algebra.smul_def, mul_pow, ← map_pow, algebraMap_eq]
    exact (hf.rep t h).C_mul _
  ·
    have hz : coeff m (invDeriv p n (monomial t (1 : K))) = 0 :=
      ((Low.monomial (not_lt.mp h)).invDeriv n).coeff_eq_zero hm
    rw [hz, zero_smul,
      zero_pow (pow_ne_zero e (Fact.out (p := p.Prime)).ne_zero)]
    exact IdealRep.zero

private theorem frobenius_derivative (m : σ × Fin s →₀ ℕ) :
    invDeriv p (p • m) (f ^ p) = invDeriv p m f ^ p := by
  rw [invDeriv_apply, invDeriv_apply, map_pow, map_pow, ← map_frobenius_expand,
    coeff_map_apply, frobenius_def]
  congr 1
  exact coeff_expand_smul _ (Fact.out (p := p.Prime)).ne_zero _ _

theorem root (hf : DerivativeCertificate p F e (p * d) (p * r) (f ^ p)) :
    DerivativeCertificate p F (e + 1) d r f := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine ⟨hf.deg.of_frobenius, fun m hm => ?_⟩
  rw [pow_succ, mul_assoc, pow_succ', pow_mul, ← frobenius_derivative]
  apply hf.rep
  rw [map_nsmul, nsmul_eq_mul]
  gcongr

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

end
end

-- Derivative Ideal Descent

section

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero hiding eliminate eliminate_all kill_base descend project

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}

section
variable (i : σ) (k : Fin s)

private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))

private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp

end

private theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p F e d (r - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

private theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _

    have col (x : Fin (n + 1)) : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by gcongr; omega)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

private theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, pow_ne_zero _ hq₀, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val (k : Fin s))), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

private theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e d (r - t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one, add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

variable [PerfectRing K p] [Fintype σ]

private theorem descend (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F (e + 1) (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (l : Fin s))) ((p : ℝ) ^ Fin.val (l : Fin s)) g := by
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_all hkl ha hf₀ hf
  obtain ⟨u, hu₀, hu, _, hbase⟩ := kill_base hq₀ hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  have hp := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, hu.root⟩

theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p F e (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      IdealRep p F ((p : ℝ) ^ (s - 1) * (rise (Fintype.card σ))^[k] a)
        (aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s - 1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp)
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

end
end

-- Derivative Ideal Identity

section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero (jump rise)
open Real (exp)

private theorem exp_lower {x : ℝ} (hx : 10 ≤ x) :
    x + x * (x + 1) ≤ exp x := by
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ = x * (x + 2) := by ring
    _ ≤ x * (x ^ 2 / 6) := by gcongr; nlinarith
    _ = x ^ 3 / Nat.factorial 3 := by norm_num [Nat.factorial]; ring
    _ ≤ exp x := Real.pow_div_factorial_le_exp x hx₀ 3

private theorem exp_step (x : ℝ) :
    exp (exp x) * exp (exp x) ≤ exp (exp (x + 1)) := by
  rw [← Real.exp_add, Real.exp_add x, ← mul_two]
  gcongr
  simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1

private theorem bound_jump {x : ℝ} {n : ℕ} (h : (n : ℝ) + 1 ≤ exp (exp x)) (b : ℕ) :
    (jump^[b] n : ℝ) + 1 ≤ exp (exp (x + b)) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
    apply le_trans _ (exp_step _)
    refine le_trans ?_ (mul_le_mul ih ih (by positivity) (by positivity))
    rw [jump, Nat.cast_mul, Nat.cast_add_one]
    rw [mul_add, mul_one]
    gcongr
    simp

private theorem bound_rise {a : ℝ} {b k : ℕ} (ha : 10 ≤ a) (hb : b ≤ a) (hk : k ≤ a) :
    ((rise b)^[k] ⌈4 * a⌉₊ : ℝ) ≤ exp^[3] a := by
  have ha₀ : 0 ≤ a := by linarith
  have base : 4 * a + 2 ≤ exp (exp a) := by
    have h : 4 * a + 2 ≤ a + a * (a + 1) := by nlinarith only [ha]
    linarith only [h, exp_lower ha, Real.add_one_le_exp (exp a)]
  have aux (i : ℕ) :
      ((rise b)^[i] ⌈4 * a⌉₊ : ℝ) + 1 ≤ exp (exp (a + i * (b + 1 : ℝ))) := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
      linarith only [base, Nat.ceil_lt_add_one (show 0 ≤ 4 * a by positivity)]
    | succ i ih =>
      have hf : 2 * (b + 1 : ℝ) ≤ exp (exp (a + i * (b + 1 : ℝ) + b)) := by
        apply le_trans (le_trans (by linarith only [ha, hb]) base)
        gcongr
        rw [add_assoc]
        exact le_add_of_nonneg_right (by positivity)
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul,
        ← add_assoc, ← add_assoc]
      apply le_trans _ (exp_step _)
      refine le_trans ?_ (mul_le_mul hf (bound_jump ih b) (by positivity) (by positivity))
      rw [rise, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one]
      rw [mul_add (2 * _), mul_one]
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) b]
  refine (le_add_of_nonneg_right zero_le_one).trans ((aux k).trans ?_)
  change _ ≤ exp (exp (exp a))
  gcongr
  apply le_trans _ (exp_lower ha)
  gcongr

theorem identity (a : ℝ) (ha : 10 ≤ a)
    (σ : Type*) [Fintype σ] (hσ : Fintype.card σ ≤ a)
    (s : ℕ) [NeZero s] (hs : s ≤ a)
    (p : ℕ) [Fact p.Prime] (hp : exp^[3] a < p)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (hf : f ≠ 0) (hd : Deg (wt p) (a * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ exp^[3] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤ (p : ℝ) ^ (s - 1) / 4 ∧
          Deg (wt p) (exp^[3] a * (p : ℝ) ^ (s - 1)) (R i)) ∧
        aeval (fun i => X (i, 0) ^ p ^ (s - 1)) g = ∑ i ∈ I, R i * invDeriv p i f := by
  have ha₀ : 0 ≤ a := by linarith only [ha]
  let k := s - 1
  let A := ⌈4 * a⌉₊
  have hk : k < s := Nat.sub_lt (NeZero.pos s) (by decide)
  have hr := bound_rise ha hσ ((Nat.cast_le (α := ℝ)).mpr hk.le |>.trans hs)
  have hrp := (Nat.cast_lt (α := ℝ)).mp (hr.trans_lt hp)

  have hstart : DerivativeCertificate p f 0 (A * (p : ℝ) ^ k) ((p : ℝ) ^ k) (f ^ 4) := by
    refine ((DerivativeCertificate.initial (by positivity) hd).pow 4).mono ?_ ?_
    · rw [← mul_assoc, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _
    · rw [Nat.cast_ofNat]
      exact le_of_eq (by dsimp only [k]; ring)
  obtain ⟨g, hg, hdeg, R, hR, heq⟩ :=
    project k A hk (Nat.zero_add _) hrp (pow_ne_zero _ hf) hstart
  refine ⟨g, hg, le_trans (by exact_mod_cast hdeg) hr, derivativeIndices p f, R, ?_, heq⟩
  intro i hi
  refine ⟨(Finset.mem_filter.mp hi).2, (hR i).mono ?_⟩
  rw [mul_comm]
  gcongr

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

end
