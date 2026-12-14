import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev009
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev011
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.Away.Basic

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SmallDegree -/
section
open NumberField Module Matrix Finset Polynomial

namespace Matveev.SmallDegree

section Check

abbrev St := ℤ × ℤ × ℤ × ℤ

def step (a b c e : ℤ) (s : St) : St :=
  (s.2.1, s.2.2.1, s.2.2.2, a * s.2.2.2 - b * s.2.2.1 + c * s.2.1 - e * s.1)

def init (a b c e : ℤ) : St :=
  (a, a * a - 2 * b, a * (a * a - 2 * b) - b * a + 3 * c,
    a * (a * (a * a - 2 * b) - b * a + 3 * c) - b * (a * a - 2 * b) + c * a - 4 * e)

def inB (a b c e : ℤ) : List (ℤ × ℤ) → St → Bool
  | [], _ => true
  | (lo, hi) :: l, s => (decide (lo ≤ s.1) && decide (s.1 ≤ hi)) && inB a b c e l (step a b c e s)

def iter (a b c e : ℤ) : ℕ → St → St
  | 0, s => s
  | n + 1, s => iter a b c e n (step a b c e s)

def check (l : List (ℤ × ℤ)) (a b c e : ℤ) : Bool :=
  !(inB a b c e l (init a b c e)) || decide (iter a b c e 120 (init a b c e) = init a b c e)

def checkAll (l : List (ℤ × ℤ)) : Bool :=
  (List.range 9).all fun a ↦ (List.range 13).all fun b ↦ (List.range 9).all fun c ↦
    check l ((a : ℤ) - 4) ((b : ℤ) - 6) ((c : ℤ) - 4) 1 &&
    check l ((a : ℤ) - 4) ((b : ℤ) - 6) ((c : ℤ) - 4) (-1)

def bounds34 : List (ℤ × ℤ) :=
  [(-4, 4), (-4, 4), (-4, 4), (-4, 4), (-4, 4), (-4, 4), (-5, 5), (-5, 5)]

def bounds2 : List (ℤ × ℤ) :=
  [(0, 4), (0, 4), (0, 4), (-1, 5), (-1, 5), (-2, 6), (-3, 7), (-3, 7), (-4, 8), (-6, 10), (-7, 11),
    (-9, 13), (-12, 16), (-15, 19), (-18, 22), (-23, 27)]

lemma checkAll34 : checkAll bounds34 = true := by decide +kernel

lemma checkAll2 : checkAll bounds2 = true := by decide +kernel

lemma check_of_checkAll {l : List (ℤ × ℤ)} (h : checkAll l = true) {a b c e : ℤ} (ha : |a| ≤ 4)
    (hb : |b| ≤ 6) (hc : |c| ≤ 4) (he : e = 1 ∨ e = -1) : check l a b c e = true := by
  rw [abs_le] at ha hb hc
  simp only [checkAll, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h1 := h (a + 4).toNat (by omega) (b + 6).toNat (by omega) (c + 4).toNat (by omega)
  have ea : (((a + 4).toNat : ℕ) : ℤ) - 4 = a := by omega
  have eb : (((b + 6).toNat : ℕ) : ℤ) - 6 = b := by omega
  have ec : (((c + 4).toNat : ℕ) : ℤ) - 4 = c := by omega
  rw [ea, eb, ec] at h1
  rcases he with rfl | rfl
  · exact h1.1
  · exact h1.2

end Check

section PowerSums

noncomputable def ps (z : Fin 4 → ℂ) (k : ℕ) : ℂ := ∑ i, z i ^ k

def Holds (z : Fin 4 → ℂ) (k : ℕ) (s : St) : Prop :=
  ps z k = s.1 ∧ ps z (k + 1) = s.2.1 ∧ ps z (k + 2) = s.2.2.1 ∧ ps z (k + 3) = s.2.2.2

variable {z : Fin 4 → ℂ} {a b c e : ℤ}

def Sym (z : Fin 4 → ℂ) (a b c e : ℤ) : Prop :=
  z 0 + z 1 + z 2 + z 3 = a ∧
  z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3 = b ∧
  z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3 = c ∧
  z 0 * z 1 * z 2 * z 3 = e

lemma ps_rec (h : Sym z a b c e) (k : ℕ) :
    ps z (k + 4) = a * ps z (k + 3) - b * ps z (k + 2) + c * ps z (k + 1) - e * ps z k := by
  obtain ⟨ha, hb, hc, he⟩ := h
  simp only [ps, Fin.sum_univ_four, ← ha, ← hb, ← hc, ← he, pow_succ]
  ring

lemma holds_init (h : Sym z a b c e) : Holds z 1 (init a b c e) := by
  obtain ⟨ha, hb, hc, he⟩ := h
  simp only [Holds, init, ps, Fin.sum_univ_four]
  push_cast
  rw [← ha, ← hb, ← hc, ← he]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma holds_step (h : Sym z a b c e) {k : ℕ} {s : St} (hs : Holds z k s) :
    Holds z (k + 1) (step a b c e s) := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  refine ⟨h1, h2, h3, ?_⟩
  have := ps_rec h k
  rw [h0, h1, h2, h3] at this
  simp only [step]
  push_cast
  exact this

lemma holds_iter (h : Sym z a b c e) (n : ℕ) {k : ℕ} {s : St} (hs : Holds z k s) :
    Holds z (k + n) (iter a b c e n s) := by
  induction n generalizing k s with
  | zero => exact hs
  | succ n ih =>
    have := ih (holds_step h hs)
    rwa [show k + 1 + n = k + (n + 1) by ring] at this

lemma inB_of_bounds (h : Sym z a b c e) (l : List (ℤ × ℤ)) {k : ℕ} {s : St} (hs : Holds z k s)
    (hb : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < (ps z (k + i)).re ∧
      (ps z (k + i)).re < (l[i].2 : ℝ) + 1) : inB a b c e l s = true := by
  induction l generalizing k s with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨lo, hi⟩ := x
    simp only [inB, Bool.and_eq_true, decide_eq_true_eq]
    have h0 := hb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [hs.1, Complex.intCast_re] at h0
    refine ⟨⟨?_, ?_⟩, ih (holds_step h hs) fun i hi' ↦ ?_⟩
    · have : lo - 1 < s.1 := by exact_mod_cast h0.1
      omega
    · have : s.1 < hi + 1 := by exact_mod_cast h0.2
      omega
    · have h1 := hb (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h1
      rwa [show k + (i + 1) = k + 1 + i by ring] at h1

lemma periodic (h : Sym z a b c e) {l : List (ℤ × ℤ)} (hl : checkAll l = true) (ha : |a| ≤ 4)
    (hb : |b| ≤ 6) (hc : |c| ≤ 4) (he : e = 1 ∨ e = -1)
    (hbd : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < (ps z (1 + i)).re ∧
      (ps z (1 + i)).re < (l[i].2 : ℝ) + 1) (k : ℕ) (hk1 : 1 ≤ k) :
    ps z (k + 120) = ps z k := by
  have hch := check_of_checkAll hl ha hb hc he
  have hin := inB_of_bounds h l (holds_init h) hbd
  simp only [check, hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hch
  have h1 := holds_iter h 120 (holds_init h)
  rw [hch] at h1
  have h0 := holds_init h
  have h4 : ∀ j, ps z (1 + j + 120) = ps z (1 + j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j, ih with
      | 0, _ => rw [show 1 + 0 + 120 = 1 + 120 from rfl, h1.1, h0.1]
      | 1, _ => rw [show 1 + 1 + 120 = 1 + 120 + 1 from rfl, h1.2.1, h0.2.1]
      | 2, _ => rw [show 1 + 2 + 120 = 1 + 120 + 2 from rfl, h1.2.2.1, h0.2.2.1]
      | 3, _ => rw [show 1 + 3 + 120 = 1 + 120 + 3 from rfl, h1.2.2.2, h0.2.2.2]
      | (m + 4), ih =>
        have e0 := ih m (by omega)
        have e1 := ih (m + 1) (by omega)
        have e2 := ih (m + 2) (by omega)
        have e3 := ih (m + 3) (by omega)
        have r1 := ps_rec h (1 + m + 120)
        have r2 := ps_rec h (1 + m)
        rw [show 1 + (m + 4) + 120 = 1 + m + 120 + 4 by ring, r1,
          show 1 + m + 120 + 3 = 1 + (m + 3) + 120 by ring,
          show 1 + m + 120 + 2 = 1 + (m + 2) + 120 by ring,
          show 1 + m + 120 + 1 = 1 + (m + 1) + 120 by ring, e0, e1, e2, e3,
          show 1 + (m + 4) = 1 + m + 4 by ring, r2,
          show 1 + m + 3 = 1 + (m + 3) by ring, show 1 + m + 2 = 1 + (m + 2) by ring,
          show 1 + m + 1 = 1 + (m + 1) by ring]
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  exact h4 j

end PowerSums

section Bounds

lemma sum_pow_le (m : Fin 4 → ℝ) (hm : ∀ i, 1 ≤ m i) (k : ℕ) :
    ∑ i, m i ^ k ≤ 3 + (∏ i, m i) ^ k := by
  have h : ∀ i, 1 ≤ m i ^ k := fun i ↦ one_le_pow₀ (hm i)
  rw [Fin.sum_univ_four, Fin.prod_univ_four, mul_pow, mul_pow, mul_pow]
  have h01 : m 0 ^ k + m 1 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k := by nlinarith [h 0, h 1]
  have g1 : 1 ≤ m 0 ^ k * m 1 ^ k := one_le_mul_of_one_le_of_one_le (h 0) (h 1)
  have h2 : m 0 ^ k * m 1 ^ k + m 2 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k * m 2 ^ k := by nlinarith [h 2]
  have g2 : 1 ≤ m 0 ^ k * m 1 ^ k * m 2 ^ k := one_le_mul_of_one_le_of_one_le g1 (h 2)
  have h3 : m 0 ^ k * m 1 ^ k * m 2 ^ k + m 3 ^ k ≤ 1 + m 0 ^ k * m 1 ^ k * m 2 ^ k * m 3 ^ k := by
    nlinarith [h 3]
  linarith

variable {z : Fin 4 → ℂ} {a b c e : ℤ}

lemma sym_bounds (h : Sym z a b c e) {M : ℝ} (hM : ∏ i, max ‖z i‖ 1 ≤ M) (hM2 : M < 5 / 4)
    (he0 : e ≠ 0) : |a| ≤ 4 ∧ |b| ≤ 6 ∧ |c| ≤ 4 ∧ (e = 1 ∨ e = -1) := by
  obtain ⟨ha, hb, hc, he⟩ := h
  set m : Fin 4 → ℝ := fun i ↦ max ‖z i‖ 1 with hm
  have hm1 : ∀ i, 1 ≤ m i := fun i ↦ le_max_right _ _
  have hmz : ∀ i, ‖z i‖ ≤ m i := fun i ↦ le_max_left _ _
  have hm0 : ∀ i, 0 ≤ m i := fun i ↦ zero_le_one.trans (hm1 i)
  have hP : m 0 * m 1 * m 2 * m 3 ≤ M := by rwa [Fin.prod_univ_four] at hM
  set P := m 0 * m 1 * m 2 * m 3 with hPd
  have key : ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → x + y ≤ 1 + x * y := fun x y hx hy ↦ by nlinarith
  have g01 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 1)
  have g02 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 2)
  have g03 := one_le_mul_of_one_le_of_one_le (hm1 0) (hm1 3)
  have g12 := one_le_mul_of_one_le_of_one_le (hm1 1) (hm1 2)
  have g13 := one_le_mul_of_one_le_of_one_le (hm1 1) (hm1 3)
  have g23 := one_le_mul_of_one_le_of_one_le (hm1 2) (hm1 3)
  have n2 : ∀ i j, ‖z i * z j‖ ≤ m i * m j := fun i j ↦ by
    rw [norm_mul]; exact mul_le_mul (hmz i) (hmz j) (norm_nonneg _) (hm0 i)
  have n3 : ∀ i j l, ‖z i * z j * z l‖ ≤ m i * m j * m l := fun i j l ↦ by
    rw [norm_mul]
    exact mul_le_mul (n2 i j) (hmz l) (norm_nonneg _) (mul_nonneg (hm0 i) (hm0 j))
  have hcast : ∀ w : ℤ, ‖(w : ℂ)‖ = ((|w| : ℤ) : ℝ) := fun w ↦ by
    rw [Complex.norm_intCast, Int.cast_abs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ‖(a : ℂ)‖ ≤ m 0 + m 1 + m 2 + m 3 := by
      rw [← ha]
      exact (norm_add₄_le).trans (by linarith [hmz 0, hmz 1, hmz 2, hmz 3])
    have h2 : m 0 + m 1 + m 2 + m 3 ≤ 3 + P := by
      have e1 := key _ _ (hm1 0) (hm1 1)
      have e2 := key _ _ (hm1 2) (hm1 3)
      have e3 := key _ _ g01 g23
      have : m 0 * m 1 * (m 2 * m 3) = P := by rw [hPd]; ring
      linarith
    rw [hcast] at h1
    have : ((|a| : ℤ) : ℝ) < 5 := by linarith
    have : |a| < 5 := by exact_mod_cast this
    omega
  · have h1 : ‖(b : ℂ)‖ ≤ (m 0 * m 1 + m 2 * m 3) + (m 0 * m 2 + m 1 * m 3) +
        (m 0 * m 3 + m 1 * m 2) := by
      rw [← hb]
      calc _ ≤ ‖z 0 * z 1‖ + ‖z 0 * z 2‖ + ‖z 0 * z 3‖ + ‖z 1 * z 2‖ + ‖z 1 * z 3‖ + ‖z 2 * z 3‖ := by
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
            exact norm_add₄_le
        _ ≤ _ := by linarith [n2 0 1, n2 0 2, n2 0 3, n2 1 2, n2 1 3, n2 2 3]
    have e1 := key _ _ g01 g23
    have e2 := key _ _ g02 g13
    have e3 := key _ _ g03 g12
    have p1 : m 0 * m 1 * (m 2 * m 3) = P := by rw [hPd]; ring
    have p2 : m 0 * m 2 * (m 1 * m 3) = P := by rw [hPd]; ring
    have p3 : m 0 * m 3 * (m 1 * m 2) = P := by rw [hPd]; ring
    rw [hcast] at h1
    have : ((|b| : ℤ) : ℝ) < 7 := by linarith
    have : |b| < 7 := by exact_mod_cast this
    omega
  · have h1 : ‖(c : ℂ)‖ ≤ m 0 * m 1 * m 2 + m 0 * m 1 * m 3 + m 0 * m 2 * m 3 + m 1 * m 2 * m 3 := by
      rw [← hc]
      exact (norm_add₄_le).trans (by linarith [n3 0 1 2, n3 0 1 3, n3 0 2 3, n3 1 2 3])
    have q0 : m 0 * m 1 * m 2 ≤ P :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 2)) (hm1 3)
    have q1 : m 0 * m 1 * m 3 ≤ P := by
      have : P = m 0 * m 1 * m 3 * m 2 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 3)) (hm1 2)
    have q2 : m 0 * m 2 * m 3 ≤ P := by
      have : P = m 0 * m 2 * m 3 * m 1 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 0) (hm0 2)) (hm0 3)) (hm1 1)
    have q3 : m 1 * m 2 * m 3 ≤ P := by
      have : P = m 1 * m 2 * m 3 * m 0 := by rw [hPd]; ring
      rw [this]
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (hm0 1) (hm0 2)) (hm0 3)) (hm1 0)
    rw [hcast] at h1
    have : ((|c| : ℤ) : ℝ) < 5 := by linarith
    have : |c| < 5 := by exact_mod_cast this
    omega
  · have h1 : ‖(e : ℂ)‖ ≤ P := by
      rw [← he, norm_mul]
      exact mul_le_mul (n3 0 1 2) (hmz 3) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (hm0 0) (hm0 1)) (hm0 2))
    rw [hcast] at h1
    have : ((|e| : ℤ) : ℝ) < 2 := by linarith
    have h2 : |e| < 2 := by exact_mod_cast this
    rw [abs_lt] at h2
    omega

end Bounds

section Field

variable {K : Type*} [Field K] [NumberField K]

lemma embedding_injective {x : K} (hx : IntermediateField.adjoin ℚ {x} = ⊤) :
    Function.Injective fun σ : K →+* ℂ ↦ σ x := by
  classical
  intro σ τ hστ
  by_contra hne
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let e : Fin (finrank ℚ K) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  have hli := (MahlerDet.linearIndependent_power_basis_of_generator hx).comp e.symm e.symm.injective
  refine DiscHeight.det_emb_ne_zero _ hli (det_zero_of_row_eq hne ?_)
  funext τ'
  have h : σ x = τ x := hστ
  simp [DiscHeight.emb, h]

lemma minpoly_map_eq (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) :
    (minpoly ℤ (x : K)).map (Int.castRingHom ℂ) = ∏ σ : K →+* ℂ, (X - C (σ (x : K))) := by
  classical
  have hint : IsIntegral ℤ (x : K) := x.isIntegral_coe
  have hintQ : IsIntegral ℚ (x : K) := Algebra.IsIntegral.isIntegral _
  have hmap : minpoly ℚ (x : K) = (minpoly ℤ (x : K)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hmonic : (minpoly ℤ (x : K)).Monic := minpoly.monic hint
  have hdeg : (minpoly ℤ (x : K)).natDegree = finrank ℚ K := by
    rw [← hmonic.natDegree_map (algebraMap ℤ ℚ), ← hmap, ← IntermediateField.adjoin.finrank hintQ, hx,
      IntermediateField.finrank_top']
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  set F := (minpoly ℤ (x : K)).map (Int.castRingHom ℂ) with hF
  set G := ∏ σ : K →+* ℂ, (X - C (σ (x : K))) with hG
  have hFm : F.Monic := hmonic.map _
  have hGm : G.Monic := monic_prod_of_monic _ _ fun σ _ ↦ monic_X_sub_C _
  have hFd : F.natDegree = finrank ℚ K := by rw [hF, hmonic.natDegree_map, hdeg]
  have hGd : G.natDegree = finrank ℚ K := by
    rw [hG, natDegree_prod_of_monic _ _ fun σ _ ↦ monic_X_sub_C _]
    simp [hcard]
  have hinj := embedding_injective hx
  refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    ((univ : Finset (K →+* ℂ)).image fun σ ↦ σ (x : K)) ?_ ?_
  · rw [card_image_of_injective _ hinj, card_univ, hcard]
    have hpos : 0 < finrank ℚ K := finrank_pos
    have hdF : F.degree = (finrank ℚ K : ℕ) := by
      rw [degree_eq_natDegree hFm.ne_zero, hFd]
    have hdG : G.degree = (finrank ℚ K : ℕ) := by
      rw [degree_eq_natDegree hGm.ne_zero, hGd]
    have h := degree_sub_lt (hdF.trans hdG.symm) hFm.ne_zero
      (by rw [hFm.leadingCoeff, hGm.leadingCoeff])
    rwa [hdF] at h
  · intro y hy
    obtain ⟨σ, -, rfl⟩ := mem_image.mp hy
    have h1 : F.eval (σ (x : K)) = 0 := by
      have h := hom_eval₂ (minpoly ℤ (x : K)) (algebraMap ℤ K) σ (x : K)
      have h0 : eval₂ (algebraMap ℤ K) (x : K) (minpoly ℤ (x : K)) = 0 := minpoly.aeval ℤ (x : K)
      rw [h0, map_zero] at h
      rw [hF, eval_map, h]
      congr 1
      exact RingHom.ext_int _ _
    have h2 : G.eval (σ (x : K)) = 0 := by
      rw [hG, eval_prod]
      exact prod_eq_zero (mem_univ σ) (by simp)
    rw [h1, h2]

lemma sym_of_poly {z : Fin 4 → ℂ} (g : ℤ[X])
    (hg : g.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i))) :
    Sym z (-g.coeff 3) (g.coeff 2) (-g.coeff 1) (g.coeff 0) := by
  have hexp : ∏ i, (X - C (z i)) = X ^ 4 - C (z 0 + z 1 + z 2 + z 3) * X ^ 3 +
      C (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) * X ^ 2 -
      C (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) * X +
      C (z 0 * z 1 * z 2 * z 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hg
  have hc : ∀ k, ((g.coeff k : ℤ) : ℂ) = (g.map (Int.castRingHom ℂ)).coeff k := fun k ↦ by
    rw [coeff_map]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · push_cast
    rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · push_cast
    rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  · rw [hc, hg]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num

lemma pow_eq_one_core (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    {d' : ℕ} (hd : finrank ℚ K + d' = 4) {M : ℝ}
    (hM : ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ M) (hM2 : M < 5 / 4) {l : List (ℤ × ℤ)}
    (hl : checkAll l = true)
    (hbd : ∀ i (hi : i < l.length), ((l[i].1 : ℤ) : ℝ) - 1 < d' - ((3 - d' : ℝ) + M ^ (1 + i)) ∧
      d' + ((3 - d' : ℝ) + M ^ (1 + i)) < (l[i].2 : ℝ) + 1) : (x : K) ^ 120 = 1 := by
  classical
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let e : Fin (finrank ℚ K) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin (finrank ℚ K + d') → ℂ := Fin.addCases (fun i ↦ e i (x : K)) (fun _ ↦ 1)
  let z : Fin 4 → ℂ := fun i ↦ v (finCongr hd.symm i)
  have hprod : ∀ {N : Type} [CommMonoid N] (F : ℂ → N),
      ∏ i, F (z i) = (∏ σ : K →+* ℂ, F (σ (x : K))) * F 1 ^ d' := by
    intro N _ F
    rw [(finCongr hd.symm).prod_comp (fun i ↦ F (v i)), Fin.prod_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, prod_const, card_univ, Fintype.card_fin]
    rw [e.prod_comp (fun σ : K →+* ℂ ↦ F (σ (x : K)))]
  have hsum : ∀ {N : Type} [AddCommMonoid N] (F : ℂ → N),
      ∑ i, F (z i) = (∑ σ : K →+* ℂ, F (σ (x : K))) + d' • F 1 := by
    intro N _ F
    rw [(finCongr hd.symm).sum_comp (fun i ↦ F (v i)), Fin.sum_univ_add]
    simp only [v, Fin.addCases_left, Fin.addCases_right, sum_const, card_univ, Fintype.card_fin]
    rw [e.sum_comp (fun σ : K →+* ℂ ↦ F (σ (x : K)))]
  
  set g : ℤ[X] := minpoly ℤ (x : K) * (X - 1) ^ d' with hg
  have hgmap : g.map (Int.castRingHom ℂ) = ∏ i, (X - C (z i)) := by
    rw [hprod (fun y ↦ X - C y), hg, Polynomial.map_mul, Polynomial.map_pow, minpoly_map_eq x hx]
    simp
  have hsym := sym_of_poly g hgmap
  have hxK : (x : K) ≠ 0 := by simpa using hx0
  have hMz : ∏ i, max ‖z i‖ 1 ≤ M := by
    rw [hprod (fun y ↦ max ‖y‖ 1)]
    simpa using hM
  have he0 : g.coeff 0 ≠ 0 := by
    intro h
    have h4 := hsym.2.2.2
    rw [h, Int.cast_zero] at h4
    have h5 : ∏ i, z i = 0 := by rw [Fin.prod_univ_four]; exact h4
    rw [hprod (fun y ↦ y)] at h5
    simp only [one_pow, mul_one] at h5
    obtain ⟨σ, -, hσ⟩ := prod_eq_zero_iff.mp h5
    exact hxK ((map_eq_zero σ).mp hσ)
  obtain ⟨ba, bb, bc, be⟩ := sym_bounds hsym hMz hM2 he0
  
  have hps : ∀ k, ps z k = ∑ σ : K →+* ℂ, σ (x : K) ^ k + d' := fun k ↦ by
    rw [ps, hsum (fun y ↦ y ^ k)]
    simp
  have hre : ∀ k, |(ps z k).re - d'| ≤ (3 - d' : ℝ) + M ^ k := fun k ↦ by
    have h1 : ps z k - d' = ∑ σ : K →+* ℂ, σ (x : K) ^ k := by rw [hps]; ring
    have h2 : |(ps z k - d').re| ≤ ∑ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ^ k := by
      rw [h1]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_))
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k
    have h3 := sum_pow_le (fun i ↦ max ‖z i‖ 1) (fun i ↦ le_max_right _ _) k
    rw [hsum (fun y ↦ max ‖y‖ 1 ^ k)] at h3
    have h4 : (∏ i, max ‖z i‖ 1) ^ k ≤ M ^ k :=
      pow_le_pow_left₀ (prod_nonneg fun i _ ↦ zero_le_one.trans (le_max_right _ _)) hMz k
    simp only [norm_one, max_self, one_pow, nsmul_eq_mul, mul_one] at h3
    have h5 : (ps z k - d').re = (ps z k).re - d' := by
      rw [Complex.sub_re, Complex.natCast_re]
    rw [h5] at h2
    linarith
  have hper := periodic hsym hl (by simpa using ba) bb (by simpa using bc) be (fun i hi ↦ by
    have h1 := abs_le.mp (hre (1 + i))
    have h2 := hbd i hi
    constructor
    · linarith [h1.1, h2.1]
    · linarith [h1.2, h2.2])
  
  have hzero : ∀ k, ∑ σ : K →+* ℂ, (σ (x : K) * (σ (x : K) ^ 120 - 1)) * σ (x : K) ^ k = 0 := by
    intro k
    have h := hper (k + 1) (by omega)
    rw [hps, hps] at h
    have h' : ∑ σ : K →+* ℂ, σ (x : K) ^ (k + 1 + 120) - ∑ σ : K →+* ℂ, σ (x : K) ^ (k + 1) = 0 := by
      linear_combination h
    rw [← h', ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [pow_add, pow_succ]
    ring
  have hvan : (fun i ↦ e i (x : K) * (e i (x : K) ^ 120 - 1)) = 0 := by
    have hdet : (vandermonde fun i ↦ e i (x : K)).det ≠ 0 :=
      det_vandermonde_ne_zero_iff.mpr ((embedding_injective hx).comp e.injective)
    refine eq_zero_of_vecMul_eq_zero hdet ?_
    funext k
    have h := hzero k
    rw [← e.sum_comp] at h
    exact h
  have hpos : 0 < finrank ℚ K := finrank_pos
  have h0 := congrFun hvan ⟨0, hpos⟩
  set σ := e ⟨0, hpos⟩ with hσ
  have hσx : σ (x : K) ≠ 0 := (map_ne_zero σ).mpr hxK
  have h1 : σ (x : K) ^ 120 - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hσx
  apply σ.injective
  rw [map_pow, map_one]
  linear_combination h1

theorem pow_eq_one_of_small (x : 𝓞 K) (hx : IntermediateField.adjoin ℚ {(x : K)} = ⊤) (hx0 : x ≠ 0)
    (hd : finrank ℚ K = 2 ∧ ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ 1.22 ∨
      (finrank ℚ K = 3 ∨ finrank ℚ K = 4) ∧ ∏ σ : K →+* ℂ, max ‖σ (x : K)‖ 1 ≤ 1.12) :
    (x : K) ^ 120 = 1 := by
  rcases hd with ⟨hd, hM⟩ | ⟨hd, hM⟩
  · refine pow_eq_one_core x hx hx0 (d' := 2) (by omega) hM (by norm_num) checkAll2 fun i hi ↦ ?_
    have hi' : i < 16 := hi
    interval_cases i <;> norm_num [bounds2]
  · rcases hd with hd | hd
    · refine pow_eq_one_core x hx hx0 (d' := 1) (by omega) hM (by norm_num) checkAll34 fun i hi ↦ ?_
      have hi' : i < 8 := hi
      interval_cases i <;> norm_num [bounds34]
    · refine pow_eq_one_core x hx hx0 (d' := 0) (by omega) hM (by norm_num) checkAll34 fun i hi ↦ ?_
      have hi' : i < 8 := hi
      interval_cases i <;> norm_num [bounds34]

end Field

end Matveev.SmallDegree
end

/- Matveev.ZeroSub -/
section
open MvPolynomial Finset
open scoped Pointwise

namespace Matveev.Zero

variable {ι : Type*} [Fintype ι]

def dot (l : ι → ℤ) (w : ι → ℂ) : ℂ := ∑ j, (l j : ℂ) * w j

lemma dot_add (l : ι → ℤ) (w w' : ι → ℂ) : dot l (w + w') = dot l w + dot l w' := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

lemma dot_smul (l : ι → ℤ) (c : ℂ) (w : ι → ℂ) : dot l (c • w) = c * dot l w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

lemma add_dot (l l' : ι → ℤ) (w : ι → ℂ) : dot (l + l') w = dot l w + dot l' w := by
  simp only [dot, Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]

lemma smul_dot (k : ℤ) (l : ι → ℤ) (w : ι → ℂ) : dot (k • l) w = k * dot l w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_sum, mul_assoc]

def perp (M : Set (ι → ℤ)) : Submodule ℂ (ι → ℂ) :=
  { add_mem' := fun ha hb l hl ↦ by rw [dot_add, ha l hl, hb l hl, add_zero]
    carrier := {w | ∀ l ∈ M, dot l w = 0}
    zero_mem' := fun l _ ↦ by simp [dot]
    smul_mem' := fun c w hw l hl ↦ by rw [dot_smul, hw l hl, mul_zero] }

lemma mem_perp {M : Set (ι → ℤ)} {w : ι → ℂ} : w ∈ perp M ↔ ∀ l ∈ M, dot l w = 0 := Iff.rfl

lemma perp_anti {M N : Set (ι → ℤ)} (h : M ⊆ N) : perp N ≤ perp M := fun _ hw l hl ↦ hw l (h hl)

noncomputable def expPt (a : ℂ) (w : ι → ℂ) : G ι :=
  (Multiplicative.ofAdd a, fun j ↦ Units.mk0 (Complex.exp (w j)) (Complex.exp_ne_zero _))

omit [Fintype ι] in
@[simp] lemma add_expPt (a : ℂ) (w : ι → ℂ) : add (expPt a w) = a := rfl

lemma chi'_expPt (l : ι → ℤ) (a : ℂ) (w : ι → ℂ) : (chi' l (expPt a w) : ℂ) = Complex.exp (dot l w) := by
  rw [chi'_apply, Units.coe_prod, dot, Complex.exp_sum]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Units.val_zpow_eq_zpow_val, Complex.exp_int_mul]
  rfl

omit [Fintype ι] in
lemma expPt_mul (a a' : ℂ) (w w' : ι → ℂ) : expPt a w * expPt a' w' = expPt (a + a') (w + w') := by
  refine Prod.ext rfl (funext fun j ↦ Units.ext ?_)
  show Complex.exp (w j) * Complex.exp (w' j) = Complex.exp (w j + w' j)
  rw [Complex.exp_add]

omit [Fintype ι] in
lemma expPt_zero : expPt 0 (0 : ι → ℂ) = 1 := by
  refine Prod.ext rfl (funext fun j ↦ Units.ext ?_)
  show Complex.exp 0 = 1
  exact Complex.exp_zero

noncomputable def sub (M : Set (ι → ℤ)) (e : Prop) : Subgroup (G ι) where
  carrier := {g | ∃ a w, g = expPt a w ∧ w ∈ perp M ∧ (e → a = 0)}
  one_mem' := ⟨0, 0, expPt_zero.symm, zero_mem _, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, w, rfl, hw, ha⟩ ⟨a', w', rfl, hw', ha'⟩
    exact ⟨a + a', w + w', expPt_mul _ _ _ _, add_mem hw hw', fun h ↦ by rw [ha h, ha' h, add_zero]⟩
  inv_mem' := by
    rintro _ ⟨a, w, rfl, hw, ha⟩
    refine ⟨-a, -w, ?_, neg_mem hw, fun h ↦ by rw [ha h, neg_zero]⟩
    rw [inv_eq_iff_mul_eq_one, expPt_mul, add_neg_cancel, add_neg_cancel, expPt_zero]

lemma mem_sub {M : Set (ι → ℤ)} {e : Prop} {g : G ι} :
    g ∈ sub M e ↔ ∃ a w, g = expPt a w ∧ w ∈ perp M ∧ (e → a = 0) := Iff.rfl

lemma expPt_mem {M : Set (ι → ℤ)} {e : Prop} {a : ℂ} {w : ι → ℂ} (hw : w ∈ perp M) (ha : e → a = 0) :
    expPt a w ∈ sub M e := ⟨a, w, rfl, hw, ha⟩

lemma chi'_sub_iff {M : Set (ι → ℤ)} {e : Prop} {l : ι → ℤ} :
    (∀ g ∈ sub M e, chi' l g = 1) ↔ ∀ w ∈ perp M, dot l w = 0 := by
  constructor
  · intro h w hw
    by_contra hne
    have h1 := h (expPt 0 ((dot l w)⁻¹ • w)) (expPt_mem (Submodule.smul_mem _ _ hw) fun _ ↦ rfl)
    have h2 := congrArg (Units.val) h1
    rw [chi'_expPt, dot_smul, inv_mul_cancel₀ hne, Units.val_one] at h2
    have h3 : Real.exp 1 = 1 := by
      have := congrArg Complex.re h2
      rwa [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at this
    have := Real.add_one_lt_exp (one_ne_zero)
    rw [h3] at this
    norm_num at this
  · rintro h _ ⟨a, w, rfl, hw, -⟩
    refine Units.ext ?_
    rw [chi'_expPt, h w hw, Complex.exp_zero, Units.val_one]

lemma exists_add_ne_zero {M : Set (ι → ℤ)} {e : Prop} (he : ¬ e) : ∃ x ∈ sub M e, add x ≠ 0 :=
  ⟨expPt 1 0, expPt_mem (zero_mem _) fun h ↦ absurd h he, by simp⟩

lemma add_eq_zero {M : Set (ι → ℤ)} {e : Prop} (he : e) : ∀ x ∈ sub M e, add x = 0 := by
  rintro _ ⟨a, w, rfl, -, ha⟩
  exact ha he

section Prime

omit [Fintype ι] in
lemma differentiable_ev (f : R ι) (a a' : ℂ) (w w' : ι → ℂ) :
    Differentiable ℂ fun s : ℂ ↦ ev (expPt (a + s * a') (w + s • w')) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul]
    refine hp.mul ?_
    cases i with
    | none =>
      simp only [ev_X_none, expPt, toAdd_ofAdd]
      fun_prop
    | some j =>
      simp only [ev_X_some, expPt, Units.val_mk0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop

theorem isPrime_I_sub (M : Set (ι → ℤ)) (e : Prop) : (I (sub M e : Set (G ι))).IsPrime := by
  refine ⟨?_, fun {f h} hfh ↦ ?_⟩
  · intro htop
    have h1 := (Ideal.eq_top_iff_one _).mp htop 1 (sub M e).one_mem
    rw [map_one] at h1
    exact one_ne_zero h1
  · by_contra! hcon
    obtain ⟨hf, hh⟩ := hcon
    rw [mem_I] at hf hh
    push Not at hf hh
    obtain ⟨_, ⟨a₁, w₁, rfl, hw₁, ha₁⟩, hne₁⟩ := hf
    obtain ⟨_, ⟨a₂, w₂, rfl, hw₂, ha₂⟩, hne₂⟩ := hh
    
    set p : ℂ → G ι := fun s ↦ expPt (a₁ + s * (a₂ - a₁)) (w₁ + s • (w₂ - w₁)) with hp
    have hpm : ∀ s, p s ∈ sub M e := fun s ↦
      expPt_mem (add_mem hw₁ (Submodule.smul_mem _ _ (sub_mem hw₂ hw₁))) fun he ↦ by
        rw [ha₁ he, ha₂ he]; ring
    have hp0 : p 0 = expPt a₁ w₁ := by simp [hp]
    have hp1 : p 1 = expPt a₂ w₂ := by simp [hp]
    have hFd : Differentiable ℂ fun s ↦ ev (p s) f := differentiable_ev f _ _ _ _
    have hHd : Differentiable ℂ fun s ↦ ev (p s) h := differentiable_ev h _ _ _ _
    have hne : ∀ᶠ s in nhds (0 : ℂ), ev (p s) f ≠ 0 :=
      hFd.continuous.continuousAt.eventually_ne (by
        show ev (p 0) f ≠ 0
        rw [hp0]; exact hne₁)
    have hzero : ∀ᶠ s in nhds (0 : ℂ), ev (p s) h = 0 := hne.mono fun s hs ↦ by
      have := hfh (p s) (hpm s)
      rw [map_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs
    have hall := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun s ↦ ev (p s) h) (g := fun _ ↦ 0)
      (fun s _ ↦ hHd.analyticAt s) (fun _ _ ↦ analyticAt_const) (z₀ := 0) hzero
    have := congrFun hall 1
    simp only [hp1] at this
    exact hne₂ this

end Prime

section Lattice

theorem exists_smul_mem_span {M : Set (ι → ℤ)} {x : ι → ℤ} (hx : ∀ w ∈ perp M, dot x w = 0) :
    ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ Submodule.span ℤ M := by
  classical
  set c : (ι → ℤ) → (ι → ℚ) := fun l j ↦ (l j : ℚ) with hc
  
  have hmem : c x ∈ Submodule.span ℚ (c '' M) := by
    by_contra hcon
    obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hcon
    set w : ι → ℂ := fun j ↦ ((φ (Pi.single j 1) : ℚ) : ℂ) with hw
    have hdot : ∀ l : ι → ℤ, dot l w = ((φ (c l) : ℚ) : ℂ) := by
      intro l
      have h1 : c l = ∑ j, (l j : ℚ) • Pi.single (M := fun _ ↦ ℚ) j 1 := by
        funext i
        simp [hc, Finset.sum_apply, Pi.single_apply]
      rw [h1, map_sum, dot, Rat.cast_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
    have hwp : w ∈ perp M := fun l hl ↦ by
      rw [hdot]
      have : φ (c l) = 0 := hφ (Submodule.subset_span ⟨l, hl, rfl⟩)
      rw [this, Rat.cast_zero]
    have h2 := hx w hwp
    rw [hdot] at h2
    exact hφx (by exact_mod_cast h2)
  
  have key : ∀ y ∈ Submodule.span ℚ (c '' M), ∃ k : ℤ, k ≠ 0 ∧ ∃ z ∈ Submodule.span ℤ M, (k : ℚ) • y = c z := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact ⟨1, one_ne_zero, l, Submodule.subset_span hl, by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by funext j; simp [hc]⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨k, hk, z, hz, e⟩ := ih
      obtain ⟨k', hk', z', hz', e'⟩ := ih'
      refine ⟨k * k', mul_ne_zero hk hk', k' • z + k • z', add_mem (Submodule.smul_mem _ _ hz)
        (Submodule.smul_mem _ _ hz'), ?_⟩
      funext j
      have h1 := congrFun e j
      have h2 := congrFun e' j
      simp only [hc, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 ⊢
      push_cast
      rw [← h1, ← h2]
      ring
    | smul q y _ ih =>
      obtain ⟨k, hk, z, hz, e⟩ := ih
      refine ⟨q.den * k, mul_ne_zero (by exact_mod_cast q.den_nz) hk, q.num • z,
        Submodule.smul_mem _ _ hz, ?_⟩
      funext j
      have h1 := congrFun e j
      simp only [hc, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      push_cast
      rw [← h1]
      have h2 : (q.den : ℚ) * q = q.num := Rat.den_mul_eq_num q
      calc (q.den : ℚ) * k * (q * y j) = ((q.den : ℚ) * q) * (k * y j) := by ring
        _ = _ := by rw [h2]
  obtain ⟨k, hk, z, hz, e⟩ := key _ hmem
  refine ⟨k, hk, ?_⟩
  have : k • x = z := by
    funext j
    have h1 := congrFun e j
    simp only [hc, Pi.smul_apply, smul_eq_mul] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast h1
  rw [this]
  exact hz

end Lattice

section Closed

def trivChars (S : Subgroup (G ι)) : Set (ι → ℤ) := {l | ∀ x ∈ S, chi' l x = 1}

def AddZero (S : Subgroup (G ι)) : Prop := ∀ x ∈ S, add x = 0

noncomputable def conn (S : Subgroup (G ι)) : Subgroup (G ι) := sub (trivChars S) (AddZero S)

theorem conn_le {S : Subgroup (G ι)} (hS : V (I (S : Set (G ι)) : Set (R ι)) = S) : conn S ≤ S := by
  rintro _ ⟨a, w, rfl, hw, ha⟩
  have : expPt a w ∈ V (I (S : Set (G ι)) : Set (R ι)) := fun f hf ↦
    ev_eq_zero_of_mem_I hf (fun l hl ↦ Units.ext (by
      rw [chi'_expPt, hw l hl, Complex.exp_zero, Units.val_one])) (fun h ↦ by
      rw [add_expPt]; exact ha h)
  rw [hS] at this
  exact this

noncomputable def binom (l : ι → ℤ) : R ι :=
  ∏ j, X (some j) ^ (l j).toNat - ∏ j, X (some j) ^ (-l j).toNat

lemma ev_prod (g : G ι) (k : ι → ℕ) :
    ev g (∏ j, X (some j) ^ k j) = (chi' (fun j ↦ (k j : ℤ)) g : ℂ) := by
  rw [map_prod, chi'_apply, Units.coe_prod]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, ev_X_some, zpow_natCast, Units.val_pow_eq_pow_val]

lemma ev_binom (g : G ι) (l : ι → ℤ) :
    ev g (binom l) = (chi' (fun j ↦ ((-l j).toNat : ℤ)) g : ℂ) * ((chi' l g : ℂ) - 1) := by
  rw [binom, map_sub, ev_prod, ev_prod]
  have h : (fun j ↦ ((l j).toNat : ℤ)) = (fun j ↦ ((-l j).toNat : ℤ)) + l := by
    funext j
    simp only [Pi.add_apply]
    omega
  rw [h, chi'_add, Units.val_mul]
  ring

lemma ev_binom_eq_zero {g : G ι} {l : ι → ℤ} : ev g (binom l) = 0 ↔ chi' l g = 1 := by
  rw [ev_binom, mul_eq_zero, or_iff_right (Units.ne_zero _), sub_eq_zero, Units.val_eq_one]

theorem I_eq_of_between {S : Subgroup (G ι)} {Z : Set (G ι)} (hZ : (I Z).IsPrime)
    (h1 : (conn S : Set (G ι)) ⊆ Z) (h2 : Z ⊆ S) : I Z = I (conn S : Set (G ι)) := by
  refine le_antisymm (I_anti h1) fun f hf z hz ↦ ?_
  refine ev_eq_zero_of_mem_I hf (fun l hl ↦ ?_) (fun hadd ↦ ?_)
  · 
    obtain ⟨k, hk, hkl⟩ := exists_smul_mem_span (chi'_sub_iff.mp hl)
    have hspan : ∀ x ∈ Submodule.span ℤ (trivChars S), ∀ s ∈ S, chi' x s = 1 := by
      intro x hx s hs
      induction hx using Submodule.span_induction with
      | mem x hx => exact hx s hs
      | zero => simp [chi'_apply]
      | add x y _ _ ihx ihy => rw [chi'_add, ihx, ihy, one_mul]
      | smul c x _ ih => rw [chi'_smul, ih, one_zpow]
    have hkS : ∀ s ∈ S, chi' l s ^ k = 1 := fun s hs ↦ by
      rw [← chi'_smul]
      exact hspan _ hkl s hs
    set n := k.natAbs with hn
    have hn0 : 0 < n := Int.natAbs_pos.mpr hk
    have hnS : ∀ s ∈ S, (chi' l s : ℂ) ^ n = 1 := fun s hs ↦ by
      have h3 : chi' l s ^ n = 1 := by
        rcases Int.natAbs_eq k with h | h
        · have := hkS s hs
          rw [h, zpow_natCast] at this
          exact this
        · have := hkS s hs
          rw [h, zpow_neg, inv_eq_one, zpow_natCast] at this
          exact this
      have h4 := congrArg Units.val h3
      simpa using h4
    have hfin := Polynomial.nthRootsFinset n (1 : ℂ)
    
    set q : ℂ → R ι := fun ζ ↦ ∏ j, X (some j) ^ (l j).toNat - C ζ * ∏ j, X (some j) ^ (-l j).toNat with hq
    have hevq : ∀ ζ g, ev g (q ζ) = (chi' (fun j ↦ ((-l j).toNat : ℤ)) g : ℂ) * ((chi' l g : ℂ) - ζ) := by
      intro ζ g
      have h : (fun j ↦ ((l j).toNat : ℤ)) = (fun j ↦ ((-l j).toNat : ℤ)) + l := by
        funext j
        simp only [Pi.add_apply]
        omega
      rw [hq]
      simp only
      rw [map_sub, map_mul, ev_C, ev_prod, ev_prod, h, chi'_add, Units.val_mul]
      ring
    have hprod : ∏ ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ), q ζ ∈ I Z := by
      intro g hg
      rw [map_prod]
      refine prod_eq_zero (i := (chi' l g : ℂ)) ?_ ?_
      · rw [Polynomial.mem_nthRootsFinset hn0]
        exact hnS g (h2 hg)
      · rw [hevq, sub_self, mul_zero]
    obtain ⟨ζ, -, hζ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hZ)).mp hprod
    have hone : ζ = 1 := by
      have h3 := hζ 1 (h1 (conn S).one_mem)
      rw [hevq, mul_eq_zero, or_iff_right (Units.ne_zero _), map_one, Units.val_one, sub_eq_zero] at h3
      exact h3.symm
    have h4 := hζ z hz
    rw [hevq, mul_eq_zero, or_iff_right (Units.ne_zero _), hone, sub_eq_zero] at h4
    exact Units.ext h4
  · by_cases he : AddZero S
    · exact he z (h2 hz)
    · obtain ⟨x, hx, hx0⟩ := exists_add_ne_zero (M := trivChars S) he
      exact absurd (hadd x hx) hx0

end Closed

section Generators

noncomputable def mono : R ι := ∏ j, X (some j)

lemma ev_mono_ne_zero (g : G ι) : ev g (mono : R ι) ≠ 0 := by
  rw [mono, map_prod]
  exact prod_ne_zero_iff.mpr fun j _ ↦ by rw [ev_X_some]; exact (g.2 j).ne_zero

noncomputable def eqIdeal (M : Set (ι → ℤ)) (e : Prop) : Ideal (R ι) :=
  Ideal.span (binom '' M ∪ {p | e ∧ p = X none})

theorem exists_pow_mul_mem {M : Set (ι → ℤ)} {e : Prop}
    (hM : ∀ x : ι → ℤ, (∀ w ∈ perp M, dot x w = 0) → x ∈ Submodule.span ℤ M) {f : R ι}
    (hf : f ∈ I (sub M e : Set (G ι))) : ∃ N : ℕ, mono ^ N * f ∈ eqIdeal M e := by
  classical
  set J := eqIdeal M e with hJ
  set Q := Localization.Away (Ideal.Quotient.mk J mono) with hQ
  set ψ : R ι →+* Q := (algebraMap (R ι ⧸ J) Q).comp (Ideal.Quotient.mk J) with hψ
  have hψJ : ∀ p ∈ J, ψ p = 0 := fun p hp ↦ by
    rw [hψ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  
  have hunit : ∀ j, IsUnit (ψ (X (some j))) := by
    intro j
    have h1 : IsUnit (ψ (∏ j, X (some j))) :=
      IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk J mono)
    rw [map_prod] at h1
    exact isUnit_of_dvd_unit (dvd_prod_of_mem (fun j ↦ ψ (X (some j))) (mem_univ j)) h1
  choose u hu using fun j ↦ (hunit j)
  set Φ : (ι → ℤ) → Qˣ := fun l ↦ ∏ j, u j ^ l j with hΦ
  have hΦadd : ∀ l l', Φ (l + l') = Φ l * Φ l' := fun l l' ↦ by
    simp only [hΦ, Pi.add_apply, zpow_add, prod_mul_distrib]
  have hΦsmul : ∀ (k : ℤ) l, Φ (k • l) = Φ l ^ k := fun k l ↦ by
    simp only [hΦ, Pi.smul_apply, smul_eq_mul, ← prod_zpow]
    exact prod_congr rfl fun j _ ↦ by rw [mul_comm, zpow_mul]
  have hΦ0 : Φ 0 = 1 := by simp [hΦ]
  have hψprod : ∀ k : ι → ℕ, ψ (∏ j, X (some j) ^ k j) = (Φ fun j ↦ (k j : ℤ) : Q) := by
    intro k
    rw [map_prod, hΦ]
    simp only
    rw [Units.coe_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, ← hu j, zpow_natCast, Units.val_pow_eq_pow_val]
  have hΦM : ∀ l ∈ M, Φ l = 1 := by
    intro l hl
    have h1 := hψJ (binom l) (Ideal.subset_span (Or.inl ⟨l, hl, rfl⟩))
    have h : (fun j ↦ ((l j).toNat : ℤ)) = (fun j ↦ ((-l j).toNat : ℤ)) + l := by
      funext j
      simp only [Pi.add_apply]
      omega
    rw [binom, map_sub, hψprod, hψprod, h, hΦadd, sub_eq_zero] at h1
    have h2 : Φ (fun j ↦ ((-l j).toNat : ℤ)) * Φ l = Φ (fun j ↦ ((-l j).toNat : ℤ)) := Units.ext h1
    exact mul_eq_left.mp h2
  have hΦspan : ∀ x ∈ Submodule.span ℤ M, Φ x = 1 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hΦM x hx
    | zero => exact hΦ0
    | add x y _ _ ihx ihy => rw [hΦadd, ihx, ihy, one_mul]
    | smul c x _ ih => rw [hΦsmul, ih, one_zpow]
  
  set A := sub M e with hA
  have hΦres : ∀ l l', res A l = res A l' → Φ l = Φ l' := by
    intro l l' h
    have h1 := hM _ (chi'_sub_iff.mp (res_eq_iff.mp h))
    have h2 := hΦspan _ h1
    have h3 : l = (l - l') + l' := by abel
    rw [h3, hΦadd, h2, one_mul]
  set φs : Finset (A → ℂ) := f.support.image fun m ↦ res A (ex m) with hφs
  set w : (A → ℂ) → Q := fun φ ↦ if h : ∃ l : ι → ℤ, res A l = φ then (Φ h.choose : Q) else 0 with hw
  have hwl : ∀ l : ι → ℤ, (Φ l : Q) = w (res A l) := by
    intro l
    have h : ∃ l' : ι → ℤ, res A l' = res A l := ⟨l, rfl⟩
    rw [hw]
    simp only
    rw [dite_eq_left h, hΦres _ _ h.choose_spec]
  set y₀ : Q := ψ (X none) with hy₀
  set κ : ℂ →+* Q := ψ.comp C with hκ
  have hψf : ψ f = ∑ φ ∈ φs, Polynomial.eval₂ κ y₀ (classPoly A f φ) * w φ := by
    have h1 : ψ f = ∑ m ∈ f.support, κ (f.coeff m) * y₀ ^ m none * (Φ (ex m) : Q) := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, mul_assoc]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fintype.prod_option, map_mul, map_pow]
      congr 1
      exact hψprod fun j ↦ m (some j)
    rw [h1, ← sum_fiberwise_of_maps_to (g := fun m ↦ res A (ex m)) (t := φs)
      fun m hm ↦ mem_image_of_mem _ hm]
    refine sum_congr rfl fun φ _ ↦ ?_
    rw [classPoly, Polynomial.eval₂_finsetSum, sum_mul]
    refine sum_congr (by ext; simp) fun m hm ↦ ?_
    have hm2 : res A (ex m) = φ := (mem_filter.mp hm).2
    rw [hwl, hm2]
    simp [Polynomial.eval₂_mul]
  have hzero : ψ f = 0 := by
    rw [hψf]
    refine sum_eq_zero fun φ _ ↦ ?_
    by_cases he : e
    · have h1 : y₀ = κ 0 := by
        rw [map_zero]
        exact hψJ _ (Ideal.subset_span (Or.inr ⟨he, rfl⟩))
      have h2 := classPoly_eval hf φ 1 A.one_mem
      rw [add_one'] at h2
      rw [h1, Polynomial.eval₂_at_apply, h2, map_zero, zero_mul]
    · rw [classPoly_eq_zero hf (exists_add_ne_zero he), Polynomial.eval₂_zero, zero_mul]
  
  rw [hψ, RingHom.comp_apply, IsLocalization.map_eq_zero_iff (Submonoid.powers (Ideal.Quotient.mk J mono)) Q]
    at hzero
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := hzero
  refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow]
  exact hN

end Generators

end Matveev.Zero
end
