import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part061Horizontal
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth.Wronskian
section

/-!
# A mixed Wronskian

Toward the index estimate. For a multivariate polynomial of separation
rank r between two sets of variables, there is a nonzero r-by-r
determinant of mixed divided derivatives, using orders less than r,
which factors between those two sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

open MvPolynomial

abbrev P (I : Type) := MvPolynomial I ℂ

variable {I : Type}

namespace Wr

variable {r : ℕ}

/-! ## Jet rank, by appending a row -/

/-- The ordinary product rule. -/
private lemma first (i : I) (p q : P I) :
    hasse (Finsupp.single i 1) (p * q) =
      hasse (Finsupp.single i 1) p * q + p * hasse (Finsupp.single i 1) q := by
  classical
  let e := Finsupp.single i 1
  have he : e ≠ 0 := by simp [e]
  have h : Finset.antidiagonal e = {(e,0), (0,e)} := by
    ext ⟨a,b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h => ?_, by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp⟩
    have hd := congrArg Finsupp.degree h
    simp [e] at hd
    rcases show a.degree = 0 ∨ b.degree = 0 by omega with ha|hb
    · rw [Finsupp.degree_eq_zero_iff] at ha
      simp_all
    · rw [Finsupp.degree_eq_zero_iff] at hb
      simp_all
  rw [hasse_mul, h, Finset.sum_pair (by simp [he])]
  simp [e]

/-- No polynomial vectors killing all low-order jets. -/
private lemma jet_kernel {p : Fin r → P I} (hp : LinearIndependent ℂ p)
    (s : Finset (Fin r)) (a : Fin r → P I) (ha : ∀ j ∉ s, a j = 0)
    (he : ∀ n : I →₀ ℕ, n.degree < s.card → ∑ j, a j * hasse n (p j) = 0) :
    ∀ j, a j = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro k
    by_contra hk
    have hks : k ∈ s := by_contra fun h => hk (ha k h)
    let err (n : I →₀ ℕ) := ∑ j, a j * hasse n (p j)
    have step (i : I) :
        ∀ n, err n = 0 → err (n + Finsupp.single i 1) = 0 := by
      let u := Finsupp.single i 1
      let b j := a k * hasse u (a j) - (hasse u (a k)) * a j
      have db (n : I →₀ ℕ) (hn : err n = 0) :
          ∑ j, b j * hasse n (p j) =
            -(a k * ↑((n + u).choose n) * err (n + u)) := by
        calc
          _ = a k * hasse u (err n) - hasse u (a k) * err n -
              a k * ↑((n + u).choose n) * err (n + u) := by
            simp only [err, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            unfold b
            rw [first, hasse_hasse, add_comm u n, nsmul_eq_mul]
            ring
          _ = _ := by simp [hn]
      have hb : ∀ j, b j = 0 := by
        apply ih (s.erase k) (Finset.erase_ssubset hks)
        · intro j hj
          by_cases h : j = k
          · subst j; simp [b, mul_comm]
          · simp [h] at hj
            simp [b, ha j hj]
        · intro n hn
          rw [Finset.card_erase_of_mem hks] at hn
          have hm : err (n + u) = 0 := he _ (by simp [u]; omega)
          rw [db n (he _ (by omega)), hm, mul_zero, neg_zero]
      intro n hn
      have hc : (↑((n + u).choose n) : P I) ≠ 0 := by
        exact_mod_cast (Finsupp.choose_ne_zero_iff.mpr (show n ≤ n + u from le_self_add))
      have zz := (db n hn).symm
      simpa [hb, hk, hc] using zz
    have herr (n : I →₀ ℕ) : err n = 0 := by
      induction n using Finsupp.induction_add_single_one with
      | zero => exact he _ (by simpa using Finset.card_pos.mpr ⟨_, hks⟩)
      | add_single _ i h => exact step i _ h
    apply hk
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp hp (fun j => eval x (a j)) ?_ k
    let q := ∑ j, eval x (a j) • p j
    have hq : translate x q = 0 := by
      ext n
      change MvPolynomial.coeff n (translate x q) = 0
      rw [coeff_translate]
      simp only [q, map_sum, map_smul]
      simpa [q, err, smul_eq_C_mul] using congrArg (eval x) (herr n)
    simpa [translate_translate] using congrArg (translate (-x)) hq

/-- Jet rows have full rank generically; the chosen orders obey
an individual bound. -/
lemma wronskian_aux {p : Fin r → P I} (hp : LinearIndependent ℂ p) :
    ∃ K : Fin r → I →₀ ℕ, (∀ i, (K i).degree + i.val < r) ∧
      (Matrix.of fun i j => hasse (K i) (p j)).det ≠ 0 := by
  induction r with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ r ih =>
    obtain ⟨K, hk, hK⟩ := ih (hp.comp Fin.succ (Fin.succ_injective r))
    by_contra! hy
    let a (j : Fin (r+1)) :=
      (-1) ^ j.val *
      (Matrix.of fun i l => hasse (K i) (p (j.succAbove l))).det
    have ha : a 0 = 0 := by
      refine jet_kernel hp Finset.univ a (by simp) ?_ 0
      intro n hn
      simp at hn
      rw [← hy (Fin.cons n K) (by
        intro i
        cases i using Fin.cases
        · simpa using hn
        · rename_i i; simp; have := hk i; omega)]
      rw [Matrix.det_succ_row_zero]
      simp [a, Matrix.submatrix, mul_right_comm]
    simp [a] at ha
    exact hK ha

end Wr

def InBox (S : Finset I) (n : I →₀ ℕ) : Prop := ∀ i ∉ S, n i = 0

def Uses (S : Finset I) (p : P I) : Prop := ∀ n ∈ p.support, InBox S n

variable {S T : Finset I} {p q : P I} {n m : I →₀ ℕ}

namespace InBox

lemma mono (h : InBox S n) (g : m ≤ n) : InBox S m :=
  fun i hi => Nat.eq_zero_of_le_zero ((g i).trans_eq (h i hi))

lemma unique {a b : I →₀ ℕ} (hn : InBox S n) (hm : InBox T m)
    (ha : InBox S a) (hb : InBox T b) (hd : Disjoint S T)
    (h : a + b = n + m) : (a,b) = (n,m) := by
  have : a = n := by
    ext i
    by_cases hi : i ∈ S
    · have hi' := Finset.disjoint_left.1 hd hi
      simpa [hb i hi', hm i hi'] using congrArg (fun z : I →₀ ℕ => z i) h
    · rw [ha i hi, hn i hi]
  subst a
  rw [add_left_cancel h]

end InBox

namespace Uses

lemma of_jet (hp : Uses S p) (hn : hasse n p ≠ 0) : InBox S n :=
  let ⟨_, hk, hle⟩ := exists_le_of_hasse_ne_zero hn
  (hp _ hk).mono hle

lemma jet (hp : Uses S p) (n : I →₀ ℕ) : Uses S (hasse n p) :=
  fun _ h => (hp _ (mem_support_of_mem_support_hasse h)).mono le_self_add

lemma shift (hp : Uses S p) (x : I → ℂ) : Uses S (translate x p) := by
  intro k hk
  exact hp.of_jet ((mem_support_hasseSeries ..).mp (support_translate_subset _ _ hk))

lemma coeff (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (hn : InBox S n) (hm : InBox T m) :
    coeff (n+m) (p*q) = coeff n p * coeff m q := by
  classical
  unfold MvPolynomial.coeff
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,m) (by simp)]
  rintro ⟨a,b⟩ hab hne
  contrapose! hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  exact hn.unique hm (hp _ (mem_support_iff.mpr ha))
    (hq _ (mem_support_iff.mpr hb)) hd (Finset.mem_antidiagonal.mp hab)

lemma mixed (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (hn : InBox S n) (hm : InBox T m) :
    hasse (n+m) (p*q) = hasse n p * hasse m q := by
  apply MvPolynomial.funext
  intro x
  simpa only [coeff_translate, ← map_mul] using
    (hp.shift x).coeff (hq.shift x) hd hn hm

lemma iff : Uses S p ↔ ∀ i ∉ S, p.degreeOf i = 0 := by
  simp only [← Nat.le_zero, degreeOf_le_iff, Uses, InBox]
  grind

lemma mono {n : I →₀ ℕ} (hn : InBox S n) (z : ℂ) : Uses S (monomial n z) := by
  classical
  intro k hk
  simp [mem_support_iff, coeff_monomial] at hk
  exact hk.1 ▸ hn

lemma const (z : ℂ) : Uses S (C z) := mono (n := 0) (fun _ _ => rfl) z

def sub (S : Finset I) : Subalgebra ℂ (P I) := {
  carrier := {p | Uses S p}
  zero_mem' := iff.mpr (by simp)
  one_mem' := iff.mpr (by simp)
  , add_mem' hp hq := iff.mpr fun i hi => Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le ..).trans (max_le (iff.mp hp i hi).le (iff.mp hq i hi).le)
  mul_mem' hp hq := iff.mpr fun i hi => Nat.eq_zero_of_le_zero <|
    (degreeOf_mul_le ..).trans (by rw [iff.mp hp i hi, iff.mp hq i hi, add_zero])
  algebraMap_mem' := const }

lemma det {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J (P I))
    (h : ∀ i j, Uses S (M i j)) : Uses S M.det := by
  let N : Matrix J J (sub S) := Matrix.of fun i j => ⟨_, h i j⟩
  have hm : (sub S).val N.det = M.det := ((sub S).val : _ →+* P I).map_det N
  rw [← hm]
  exact N.det.property

lemma wronskian {r : ℕ} {f : Fin r → P I} (hu : ∀ j, Uses S (f j))
    (hl : LinearIndependent ℂ f) :
    ∃ K : Fin r → I →₀ ℕ,
      (∀ i, InBox S (K i) ∧ (K i).degree + i.val < r) ∧
      (Matrix.of fun i j => hasse (K i) (f j)).det ≠ 0 := by
  obtain ⟨K,hK,h⟩ := Wr.wronskian_aux hl
  refine ⟨K, fun i => ⟨?_, hK i⟩, h⟩
  by_contra v
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero (i := i)
  intro j
  exact not_ne_iff.mp (mt (hu j).of_jet v)

end Uses

namespace Wr

private def Factor (S T : Finset I) (p : P I) (r : ℕ) : Prop :=
  ∃ a b : Fin r → P I, (∀ i, Uses S (a i)) ∧ (∀ i, Uses T (b i)) ∧
    p = ∑ i, a i * b i

private lemma flip {r : ℕ} (h : Factor S T p r) : Factor T S p r := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha, Finset.sum_congr rfl fun _ _ => mul_comm ..⟩

private lemma li {r : ℕ} {a b : Fin r → P I}
    (ha : ∀ i, Uses S (a i)) (hb : ∀ i, Uses T (b i))
    (he : p = ∑ i, a i * b i)
    (hmin : ∀ n < r, ¬Factor S T p n) :
    LinearIndependent ℂ a := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    by_contra h
    let c j := b j - C (w j) * (C ((w i)⁻¹) * b i)
    have hi : c i = 0 := by
      unfold c; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul, sub_self]
    apply hmin r (by omega)
    refine ⟨a ∘ i.succAbove, c ∘ i.succAbove, fun j => ha _, fun j =>
      (Uses.sub T).sub_mem (hb _) ((Uses.sub T).mul_mem (Uses.const _)
        ((Uses.sub T).mul_mem (Uses.const _) (hb _))), ?_⟩
    have hsum : ∑ j, a j * c j = p := by
      simp only [c, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← he, mul_comm (a _) (C _)]
      simp only [smul_eq_C_mul] at hw
      rw [hw, zero_mul, zero_mul, sub_zero]
    rw [Fin.sum_univ_succAbove _ i, hi, mul_zero, zero_add] at hsum
    exact hsum.symm

private lemma seed [DecidableEq I] (i : I) (hp : Uses (insert i T) p) :
    Factor {i} T p (p.degreeOf i + 1) := by
  let N := p.degreeOf i + 1
  let a (j : Fin N) := Finsupp.single i j.val
  let b (k : I →₀ ℕ) := k.erase i
  refine ⟨fun j => monomial (a j) 1, fun j => ∑ k ∈ p.support,
    if k i = j.val then monomial (b k) (coeff k p) else 0,
    fun j => Uses.mono ?_ _, fun j => (Uses.sub T).sum_mem ?_, ?_⟩
  · intro z hz
    simp at hz
    simp [a, Ne.symm hz]
  · intro k hk
    split
    · apply Uses.mono
      intro x hx
      by_cases g : x = i
      · simp [b, g]
      · simp [b, g, hp k hk x (by simp [g, hx])]
    · exact (Uses.sub T).zero_mem
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (p.as_sum.trans (Finset.sum_congr rfl ?_))
    intro k hk
    let j : Fin N := ⟨k i, Nat.lt_succ_of_le ((degreeOf_le_iff ..).mp le_rfl k hk)⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · have e : a j + b k = k := Finsupp.single_add_erase ..
      rw [ite_eq_left rfl, monomial_mul_monomial, one_mul, e]
    intro j' _ h
    rw [ite_eq_right (fun e => h (Fin.ext e.symm)), mul_zero]

/-- A mixed Wronskian factors nontrivially between the distinguished
variable and all the rest. -/
theorem split [DecidableEq I] (i : I) (hi : i ∉ T) (hp : Uses (insert i T) p)
    (hne : p ≠ 0) :
    ∃ (r : ℕ) (_ : 0 < r) (_ : r ≤ p.degreeOf i + 1)
      (K L : Fin r → I →₀ ℕ),
      (∀ j, InBox {i} (K j) ∧ (K j).degree + j.val < r) ∧
      (∀ k, InBox T (L k) ∧ (L k).degree + k.val < r) ∧
      ∃ q u : P I, Uses {i} q ∧ Uses T u ∧ q ≠ 0 ∧ u ≠ 0 ∧
        q * u = (Matrix.of fun j k => hasse (K j + L k) p).det := by
  classical
  obtain ⟨r, ⟨a,b,ha,hb,he⟩, hr⟩ :=
    Nat.findX (p := Factor {i} T p) ⟨_, seed i hp⟩
  have hli := li ha hb he hr
  have hli' := li hb ha (p := p)
    (he.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..))
    (fun n hn g => hr n hn (flip g))
  obtain ⟨K,hK,hA⟩ := Uses.wronskian ha hli
  obtain ⟨L,hL,hB⟩ := Uses.wronskian hb hli'
  refine ⟨r, ?_, ?_, K,L,hK,hL, _,_,
    Uses.det (Matrix.of fun k l => hasse (K k) (a l)) (fun _ j => (ha j).jet _),
    Uses.det (Matrix.of fun k l => hasse (L k) (b l)) (fun _ j => (hb j).jet _), hA,hB, ?_⟩
  · by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact hne (by simpa using he)
  · exact le_of_not_gt (fun h => hr _ h (seed i hp))
  · rw [← Matrix.det_transpose (Matrix.of fun k l => hasse (L k) (b l))]
    rw [← Matrix.det_mul, he]
    congr 1
    ext j k : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ =>
      ((ha x).mixed (hb x) (by simp [hi]) (hK j).1 (hL k).1).symm

end Wr
end OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth.Weight
section

/-!
# Weight

Elementary costs for polynomials with algebraic integer coefficients,
including the Wronskians used in the index estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

open MvPolynomial

open Real (exp)
open scoped MvPolynomialNorm

abbrev GalC := ℂ ≃ₐ[ℚ] ℂ

lemma fixed_integer {z : ℂ} (hz : IsIntegral ℤ z)
    (h : ∀ σ : GalC, σ z = z) : ∃ n : ℤ, (n : ℂ) = z := by
  obtain ⟨q,rfl⟩ := (Fields.fixed_iff ℚ z).mp h
  have hq : IsIntegral ℤ q :=
    isIntegral_algebraMap_iff.mp hz
  obtain ⟨n,rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hq
  exact ⟨_, (map_intCast (algebraMap ℚ ℂ) n).symm⟩

lemma finite_conj {z : ℂ} (hz : IsAlgebraic ℚ z) :
    (Set.range fun σ : GalC => σ z).Finite := by
  obtain ⟨p,hp,hz⟩ := hz
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨σ,rfl⟩
  rw [Polynomial.mem_rootSet_of_ne hp]
  change Polynomial.aeval (σ.toAlgHom z) p = 0
  rw [Polynomial.aeval_algHom_apply, hz, map_zero]

lemma tiny_zero {z : ℂ} (hz : IsIntegral ℤ z) (h : ∀ σ : GalC, ‖σ z‖ < 1) : z = 0 := by
  classical
  by_contra ne
  let s := (finite_conj (hz.tower_top (A := ℚ)).isAlgebraic).toFinset
  have mem {x} : x ∈ s ↔ ∃ σ : GalC, σ z = x := Set.Finite.mem_toFinset _
  have inv (σ : GalC) {x} (hx : x ∈ s) : σ x ∈ s :=
    let ⟨τ,hτ⟩ := mem.mp hx
    mem.mpr ⟨τ.trans σ, congrArg σ hτ⟩
  have hp : IsIntegral ℤ (∏ x ∈ s, x) := IsIntegral.prod _ fun x hx => by
    obtain ⟨τ,rfl⟩ := mem.mp hx
    exact hz.map (τ.restrictScalars ℤ)
  obtain ⟨n,hn⟩ := fixed_integer hp (by
    intro σ
    rw [map_prod]
    exact Finset.prod_bijective σ σ.bijective
      (fun x => ⟨inv σ, fun h => by simpa using inv σ.symm h⟩)
      (fun _ _ => rfl))
  have hx (x) (hx : x ∈ s) : x ≠ 0 ∧ ‖x‖ < 1 := by
    obtain ⟨σ,rfl⟩ := mem.mp hx
    exact ⟨σ.injective.ne ne |>.trans_eq (map_zero σ), h σ⟩
  have lt : ‖(n : ℂ)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := s)]
    exact Finset.prod_lt_prod₀ (fun x g => norm_pos_iff.mpr (hx x g).1)
      (fun x g => (hx x g).2.le) ⟨z,mem.mpr ⟨1,rfl⟩, h 1⟩
  have : |n| < 1 := by exact_mod_cast (show |(n : ℝ)| < 1 by simpa using lt)
  obtain rfl : n = 0 := by simpa using this
  exact Finset.prod_ne_zero_iff.mpr (fun x g => (hx x g).1) (hn.symm.trans Int.cast_zero)

variable {I : Type}

abbrev ic : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev icP (I : Type) : Subring (P I) := coeffsSubring I ic

/-- Bounds on degree in each variable and coefficient weight. -/
structure Weight (p : P I) (D : I → ℕ) (H : ℝ) : Prop where
  int : p ∈ icP I
  deg (i) : p.degreeOf i ≤ D i
  norm (σ : GalC) : ‖map σ.toRingEquiv.toRingHom p‖ ≤ exp H

variable {p q : P I} {D E : I → ℕ} {H K : ℝ}

namespace Weight

lemma mono (hp : Weight p D H) (d : D ≤ E) (h : H ≤ K) : Weight p E K :=
  ⟨hp.int, fun i => (hp.deg i).trans (d i),
   fun σ => (hp.norm σ).trans (Real.exp_le_exp.mpr h)⟩

lemma zero : Weight (0 : P I) D H :=
  ⟨(icP I).zero_mem, by simp, by simp [Real.exp_nonneg]⟩

lemma monomial {n : I →₀ ℕ} {z : ℂ} (hi : z ∈ ic) (hd : ∀ i, n i ≤ D i)
    (hn : ∀ σ : GalC, ‖σ z‖ ≤ exp H) :
    Weight (monomial n z) D H := by
  refine ⟨monomial_mem_coeffsSubring.mpr hi, fun i => ?_, fun σ => ?_⟩
  · classical
    rw [degreeOf_le_iff]
    intro k hk
    simp [mem_support_iff, coeff_monomial] at hk
    exact hk.1 ▸ hd i
  · rw [map_monomial, norm_monomial]
    exact hn σ

lemma scalar {z : ℂ} (hi : z ∈ ic) (hn : ∀ σ : GalC, ‖σ z‖ ≤ exp H) :
    Weight (C z) D H :=
  monomial (n := 0) hi (fun _ => Nat.zero_le _) hn

lemma one : Weight (1 : P I) D 0 := scalar (z := 1) ic.one_mem (by simp)

lemma neg (hp : Weight p D H) : Weight (-p) D H :=
  ⟨(icP I).neg_mem hp.int, fun i => by simpa using hp.deg i,
    fun σ => by simpa using hp.norm σ⟩

lemma mul (hp : Weight p D H) (hq : Weight q E K) : Weight (p*q) (D+E) (H+K) := by
  refine ⟨(icP I).mul_mem hp.int hq.int,
    fun i => (degreeOf_mul_le ..).trans (Nat.add_le_add (hp.deg i) (hq.deg i)),
    fun σ => ?_⟩
  rw [Real.exp_add, map_mul]
  exact (norm_mul_le ..).trans
    (mul_le_mul (hp.norm σ) (hq.norm σ) (norm_nonneg _) (Real.exp_nonneg _))

variable {J : Type} {s : Finset J} {f : J → P I}

lemma prod {d : J → I → ℕ} {k : J → ℝ} (h : ∀ j ∈ s, Weight (f j) (d j) (k j)) :
    Weight (∏ j ∈ s, f j) (∑ j ∈ s, d j) (∑ j ∈ s, k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact mul (h j (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma sum (h : ∀ j ∈ s, Weight (f j) D H) (card : s.card ≤ exp K) :
    Weight (∑ j ∈ s, f j) D (K+H) := by
  refine ⟨(icP I).sum_mem (fun j hj => (h j hj).int),
    fun i => (degreeOf_sum_le ..).trans (Finset.sup_le (fun j hj => (h j hj).deg i)),
    fun σ => ?_⟩
  rw [map_sum, Real.exp_add]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j hj => (h j hj).norm σ)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

lemma det [Fintype J] [DecidableEq J] (M : Matrix J J (P I))
    (h : ∀ i j, Weight (M i j) D H) :
    Weight M.det (Fintype.card J • D)
      (Fintype.card J * (H + Fintype.card J)) := by
  let r := Fintype.card J
  rw [Matrix.det_apply, mul_add, add_comm]
  apply sum
  · intro π _
    have hw := prod (fun j (_ : j ∈ Finset.univ) => h (π j) j)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul (α := ℝ)] at hw
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e|e
    · simpa [e]
    · simpa [e] using hw.neg
  · rw [Finset.card_univ, Fintype.card_perm, Real.exp_nat_mul]
    refine le_trans (b := (r:ℝ)^r) (by exact_mod_cast Nat.factorial_le_pow r) ?_
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _ |>.trans' (by linarith)) _

private lemma read_off (hp : Weight p D H) (m : I →₀ ℕ)
    (h : ∀ n ∈ q.support, ∃ c ∈ ic, coeff n q = c * coeff (n+m) p ∧
      ∀ σ : GalC, ‖σ c‖ ≤ exp K) : Weight q D (H+K) := by
  classical
  have hs {n} (hn : n ∈ q.support) : n+m ∈ p.support := by
    obtain ⟨_,_,e,-⟩ := h n hn
    unfold MvPolynomial.coeff at e
    exact mem_support_iff.mpr
      (mul_ne_zero_iff.mp (e ▸ mem_support_iff.mp hn)).2
  refine ⟨fun n => ?_, fun i => ?_, fun σ => ?_⟩
  · by_cases he : coeff n q = 0
    · rw [he]
      exact ic.zero_mem
    obtain ⟨c,hc,e,-⟩ := h n (mem_support_iff.mpr he)
    rw [e]
    exact ic.mul_mem hc (hp.int _)
  · rw [degreeOf_le_iff]
    intro n hn
    exact le_trans (Nat.le_add_right ..) ((degreeOf_le_iff ..).mp (hp.deg i) _ (hs hn))
  · rw [add_comm, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.norm σ) (Real.exp_nonneg _))
    rw [norm_eq_sum_of_support_subset (s := q.support) (support_map_subset ..),
      norm_eq_sum_of_support_subset (s := p.support) (support_map_subset ..)]
    rw [Finset.mul_sum]
    have hsub : q.support.image (· + m) ⊆ p.support := by
      intro n hn
      obtain ⟨_,h',rfl⟩ := Finset.mem_image.mp hn
      exact hs h'
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    rw [Finset.sum_image (add_left_injective m).injOn]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨_,_,e,g⟩ := h n hn
    unfold MvPolynomial.coeff at e ⊢
    rw [coeff_map, e, map_mul, coeff_map, norm_mul]
    exact mul_le_mul_of_nonneg_right (g σ) (norm_nonneg _)

lemma slice {S T : Finset I} (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (h : Weight (p*q) D H) (hne : q ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ Weight (z • p) D H := by
  obtain ⟨m,hm⟩ : ∃ m, coeff m q ≠ 0 := by
    by_contra! g
    exact hne (MvPolynomial.ext _ _ (fun m => by simp [g]))
  refine ⟨_, hm, ?_⟩
  rw [← add_zero H]
  apply h.read_off m
  intro n hn
  rw [mem_support_iff, coeff_smul, smul_eq_mul] at hn
  have hn' := hp n (mem_support_iff.mpr (mul_ne_zero_iff.mp hn).2)
  exact ⟨1,ic.one_mem, by rw [hp.coeff hq hd hn' (hq m (mem_support_iff.mpr hm)),
    MvPolynomial.coeff, coeff_smul, smul_eq_mul, one_mul, mul_comm], by simp⟩

end Weight

def mass [Fintype I] (D : I → ℕ) : ℝ := ∑ i, (D i : ℝ)

lemma Weight.jet [Fintype I] (hp : Weight p D H) (m : I →₀ ℕ) :
    Weight (hasse m p) D (H + mass D) := by
  refine hp.read_off m (fun n hn =>
    ⟨_, natCast_mem ic _, coeff_hasse .., fun σ => ?_⟩)
  simpa only [map_natCast, Complex.norm_natCast] using calc
    ((n+m).choose m : ℝ) ≤ 2 ^ (n+m).degree := by exact_mod_cast Finsupp.choose_le_two_pow ..
    _ ≤ (exp 1) ^ (n+m).degree :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ exp (mass D) := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp, Finsupp.degree_eq_sum,
        Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr
        ((degreeOf_le_iff ..).mp (hp.deg i) _ (mem_support_of_mem_support_hasse hn))

lemma icP_shift (hp : p ∈ icP I) {x : I → ℂ} (hx : ∀ i, x i ∈ ic) :
    translate x p ∈ icP I :=
  bind₁_mem_coeffsSubring hp (fun i => (icP I).add_mem
    (C_mem_coeffsSubring.mpr (hx i)) (X_mem_coeffsSubring i))

private lemma cost_mul (i : I) (z : ℂ) (hz : 1 ≤ ‖z‖) (m : ℕ) (q : P I) :
    (‖z‖ - 1)^m * ‖q‖ ≤ ‖(X i - C z)^m * q‖ := by
  have h (p : P I) : (‖z‖ - 1) * ‖p‖ ≤ ‖(X i - C z)*p‖ := by
    rw [sub_mul, one_mul, sub_mul, norm_sub_rev, ← smul_eq_C_mul]
    have := norm_mul_le (X i) p
    rw [norm_X, one_mul] at this
    rw [← norm_smul]
    exact (sub_le_sub_left this _).trans (norm_sub_norm_le ..)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h _)

lemma big_norm (hp : p ∈ icP I) (hn : p ≠ 0) :
    ∃ σ : GalC, 1 ≤ ‖map σ.toRingEquiv.toRingHom p‖ := by
  by_contra! h
  apply hn
  ext n
  change MvPolynomial.coeff n p = 0
  exact tiny_zero (hp n) (fun σ => by
    simpa only [MvPolynomial.coeff, coeff_map] using! (norm_coeff_le n _).trans_lt (h σ))

/-- Control one order of vanishing using integrality. -/
lemma Weight.vanish (hp : Weight p D H) (hn : p ≠ 0)
    {x : I → ℂ} (hx : ∀ i, x i ∈ ic)
    (i : I) (R : ℝ) (hr : ∀ σ : GalC, exp R ≤ ‖σ (x i)‖ - 1) :
    ∃ n ∈ (translate x p).support, (n i:ℝ) * R ≤ H := by
  classical
  let t := translate x p
  have he : translate (-x) t = p := by simp [t, translate_translate]
  have hne : t.support.Nonempty := by
    simpa using show t ≠ 0 by intro h; exact hn (he.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,hn',hmin⟩ := t.support.exists_min_image (fun n => n i) hne
  let a := Finsupp.single i (n i)
  let u := ∑ m ∈ t.support, MvPolynomial.monomial (m - a) (coeff m t)
  let q := translate (-x) u
  have ht : X i ^ n i * u = t := by
    refine Eq.trans ?_ (t.as_sum.symm)
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have gm : a ≤ m := Finsupp.single_le_iff.mpr (hmin m hm)
    have g : (X i ^ n i : P I) = MvPolynomial.monomial a 1 := by simp [a, monomial_eq]
    rw [g, monomial_mul_monomial, add_tsub_cancel_of_le gm, one_mul]
  have hpq : (X i - C (x i))^n i * q = p := by
    rw [← ht, map_mul, map_pow, translate_X, Pi.neg_apply, map_neg, add_comm (-_)] at he
    rw [sub_eq_add_neg]
    exact he
  have hi : q ∈ icP I := by
    apply icP_shift _ (fun j => ic.neg_mem (hx j))
    have gt := icP_shift hp.int hx
    exact (icP I).sum_mem (fun m _ => monomial_mem_coeffsSubring.mpr (gt m))
  obtain ⟨σ,hσ⟩ := big_norm hi (fun g => hn (hpq.symm.trans (by rw [g,mul_zero])))
  have h := hr σ
  refine ⟨n,hn', Real.exp_le_exp.mp (le_trans ?_ (hp.norm σ))⟩
  rw [Real.exp_nat_mul, ← hpq, map_mul, map_pow, map_sub, map_X, map_C]
  refine le_trans ?_ (cost_mul i (σ (x i)) (by linarith [Real.exp_pos R]) _ _)
  conv_lhs => rw [← mul_one ((exp R) ^ _)]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos R).le h _) hσ
    zero_le_one (pow_nonneg ((Real.exp_pos R).le.trans h) _)

end OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

end
end
end
