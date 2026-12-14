import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M07
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Combination
section
section
namespace RamanujanPetersson
open Finset
theorem minDivSum_eq_sum_range (p : ℕ) (hp : p.Prime) (n : ℕ) :
    minDivSum 11 (p ^ n) = ∑ j ∈ range (n + 1), p ^ (11 * min j (n - j)) := by
  unfold minDivSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hj' hp.pos]
  rcases le_total j (n - j) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]
  · rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right hp.pos h), ← pow_mul, mul_comm]
theorem minDivSum_prime_pow (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (minDivSum 11 (p ^ n) : ℤ) -
      (if 2 ≤ n then (p : ℤ) ^ 11 * minDivSum 11 (p ^ (n - 2)) else 0) = 2 := by
  rw [minDivSum_eq_sum_range p hp]
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, minDivSum_eq_sum_range p hp]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : ∀ j ∈ range (m + 1), p ^ (11 * min (j + 1) (m + 2 - (j + 1))) =
        p ^ 11 * p ^ (11 * min j (m - j)) := by
      intro j hj
      have : j < m + 1 := Finset.mem_range.1 hj
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp
    ring
  · have : n = 1 := by omega
    subst this
    simp [Finset.sum_range_succ]
theorem sum_symTrace_hurwitz_div (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace 10 t (p ^ n) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) ^ 11 * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        (symTrace 10 s (p ^ (n - 2)) : ℚ) * hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) < p := by omega
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2]
    simp only [Nat.add_sub_cancel]
    set Q : ℤ := (p : ℤ) ^ m with hQ
    have hQpos : 0 < Q := by positivity
    have hq : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * Q := by rw [hQ]; ring
    set g : ℤ → ℚ := fun t => (symTrace 10 t (p ^ (m + 2)) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => (symTrace 10 s Q : ℚ) * hurwitz (4 * Q - s ^ 2) with hf
    have vanish : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → g t = 0 := by
      intro t ht
      have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 := by
        intro h
        apply ht
        have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 :=
          dvd_trans (dvd_pow_self _ two_ne_zero) h
        have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) :=
          Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
        exact hpZ.dvd_of_dvd_pow h3
      simp [hg, this]
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) ^ 11 * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have hsym : (symTrace 10 ((p : ℤ) * s) (p ^ (m + 2)) : ℚ) =
          (p : ℚ) ^ 10 * symTrace 10 s Q := by
        have := symTrace_mul_sq 10 (p : ℤ) s Q
        rw [← hq] at this
        have h' : ((p : ℤ) ^ (m + 2)) = ((p ^ (m + 2) : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; push_cast; ring
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv, hsym]
      ring
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hp0.le]
    have step1 : ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t =
        ∑ t ∈ (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s), g t := by
      symm
      apply Finset.sum_subset hsub
      intro t ht hnot
      apply vanish
      intro hdvd
      obtain ⟨s, rfl⟩ := hdvd
      apply hnot
      simp only [mem_image, mem_Icc] at ht ⊢
      refine ⟨s, ?_, rfl⟩
      push_cast at ht
      rw [hq] at ht
      have h3 : (p : ℤ) ^ 2 * Q = (p : ℤ) * ((p : ℤ) * Q) := by ring
      rw [h3] at ht
      have h4 := ht.1
      have h5 := ht.2
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
    have hinj : Function.Injective (fun s : ℤ => (p : ℤ) * s) := fun a b h =>
      mul_left_cancel₀ hp0.ne' h
    have step2 : ∑ s ∈ Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q), f s =
        ∑ s ∈ Icc (-(2 * Q)) (2 * Q), f s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        simp only [mem_Icc] at hs ⊢
        have h1 : (1 : ℤ) ≤ p := by omega
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hQpos.le]
      · intro s hs hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have : 4 * Q - s ^ 2 < 0 := by
          have habs : 2 * Q < |s| := by
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h
          have hsq : (2 * Q) ^ 2 < s ^ 2 :=
            sq_lt_sq.2 (by rwa [abs_of_pos (by positivity)])
          nlinarith
        simp [hf, hurwitz_of_neg this]
    change ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := by
      intro h
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) h
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 h
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have := Int.le_of_dvd (by norm_num) h5
      omega
    rw [ite_eq_right this, mul_zero]
theorem sum_symTrace_hurwitzP (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (α β : ℂ) (hs : α + β = tau p) (hprod : α * β = (p : ℂ) ^ 11) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      -2 * (α ^ n + β ^ n + 1) := by
  have hES := tau_eq_eichlerSelberg (p ^ n) (Nat.one_le_pow _ _ hp.pos)
  have hA4 := pow_add_pow_eq_tau p hp α β hs hprod n hn
  have hD3a := minDivSum_prime_pow p hp n hn
  have hD3b := congrArg (fun x : ℚ => (x : ℂ)) (sum_symTrace_hurwitz_div p hp hp5 n hn)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hD3b
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (symTrace 10 t (p ^ n) : ℂ) * (hurwitz (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace 10 t (p ^ n) : ℂ) *
        ((if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0 : ℚ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold hurwitzP
    push_cast
    rw [← mul_sub]
  rw [hsplit, hD3b]
  push_cast at hES
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2]
    push_cast
    have hES' := tau_eq_eichlerSelberg (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at hES'
    rw [ite_eq_left h2] at hA4
    rw [ite_eq_left h2] at hD3a
    have hD3a' : (minDivSum 11 (p ^ n) : ℂ) - (p : ℂ) ^ 11 * minDivSum 11 (p ^ (n - 2)) = 2 := by
      exact_mod_cast hD3a
    rw [hA4, hES, hES']
    linear_combination (-1) * hD3a'
  · rw [ite_eq_right h2] at hA4 ⊢
    rw [Rat.cast_zero]
    rw [ite_eq_right h2] at hD3a
    have hD3a' : (minDivSum 11 (p ^ n) : ℂ) = 2 := by
      have : (minDivSum 11 (p ^ n) : ℤ) = 2 := by simpa using hD3a
      exact_mod_cast this
    rw [sub_zero] at hA4
    rw [hA4, hES]
    linear_combination (-1) * hD3a'
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.TraceCount
section
section
namespace RamanujanPetersson
open Finset
open Classical in
private lemma card_equation_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    #{p : F × F | W.toAffine.Equation p.1 p.2} ≤ 2 * Fintype.card F := by
  set S : Finset (F × F) := {p : F × F | W.toAffine.Equation p.1 p.2} with hS
  have h1 : Finset.card S ≤ 2 * #(S.image Prod.fst) := by
    apply Finset.card_le_mul_card_image
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    refine (Finset.card_le_card (t := {q, (q.1, -q.2 - W.a₁ * q.1 - W.a₃)}) ?_).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨hr1, hr2⟩ := hr
    rw [hS, Finset.mem_filter] at hr1 hq
    have e1 := (WeierstrassCurve.Affine.equation_iff _ _).mp hr1.2
    have e2 := (WeierstrassCurve.Affine.equation_iff _ _).mp hq.2
    simp only [WeierstrassCurve.toAffine] at e1 e2
    have hx : r.1 = q.1 := hr2
    have : (r.2 - q.2) * (r.2 + q.2 + W.a₁ * q.1 + W.a₃) = 0 := by
      rw [hx] at e1; linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      left; ext
      · exact hx
      · linear_combination h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; ext
      · exact hx
      · simp only; linear_combination h
  have h2 : #(S.image Prod.fst) ≤ Fintype.card F := Finset.card_le_univ _
  omega
open Classical in
private lemma natCard_point_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Fintype.card F + 1 := by
  let f : W.toAffine.Point → Option {p : F × F // W.toAffine.Equation p.1 p.2}
    | .zero => none
    | .some x y h => some ⟨(x, y), h.1⟩
  have hf : Function.Injective f := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [f]
  have hfin : Finite W.toAffine.Point := Finite.of_injective f hf
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.card_pos (α := W.toAffine.Point)).ne', ?_⟩
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Option _), Fintype.card_option] at this
  have h3 : Fintype.card {p : F × F // W.toAffine.Equation p.1 p.2} =
      #{p : F × F | W.toAffine.Equation p.1 p.2} := Fintype.card_subtype _
  have := card_equation_le W
  omega
theorem abs_traceFrob_le {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F) :
    |traceFrob W| ≤ Fintype.card F := by
  obtain ⟨h1, h2⟩ := natCard_point_le W
  unfold traceFrob
  rw [abs_le]
  constructor <;> omega
theorem shortSum_eq_sum_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : ℤ → ℤ) :
    ∑ x : F × F with 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0, g (traceFrob (shortW x.1 x.2)) =
      ∑ t ∈ Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F), (traceCount F t : ℤ) * g t := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : F × F => traceFrob (shortW x.1 x.2))
    (t := Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F))]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => g t)]
    · simp [traceCount, Finset.filter_filter]
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
  · intro x _
    have := abs_traceFrob_le (shortW x.1 x.2)
    rw [Finset.mem_Icc]
    have := abs_le.mp this
    constructor <;> omega
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Total
section
section
namespace RamanujanPetersson
open Finset
theorem card_singular_short {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    #{x : F × F | 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0} = Fintype.card F := by
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2
  let f : F → F × F := fun s => (-3 * s ^ 2, 2 * s ^ 3)
  have hinj : Function.Injective f := by
    intro s s' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have e1' : s ^ 2 = s' ^ 2 := by
      have : (-3 : F) ≠ 0 := neg_ne_zero.mpr h3
      exact mul_left_cancel₀ this e1
    have e2' : s ^ 3 = s' ^ 3 := mul_left_cancel₀ h2 e2
    by_cases hs : s = 0
    · subst hs
      have : s' ^ 2 = 0 := by simpa using e1'.symm
      exact (pow_eq_zero_iff (by norm_num)).mp this |>.symm
    · have hs' : s' ≠ 0 := by
        rintro rfl
        exact hs (by simpa using e1')
      have : s ^ 2 * s = s ^ 2 * s' := by
        calc s ^ 2 * s = s ^ 3 := by ring
          _ = s' ^ 3 := e2'
          _ = s' ^ 2 * s' := by ring
          _ = s ^ 2 * s' := by rw [e1']
      exact mul_left_cancel₀ (pow_ne_zero 2 hs) this
  have hset : (Finset.univ.filter fun x : F × F => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0) =
      Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_cases ha : a = 0
      · subst ha
        have : b ^ 2 = 0 := by
          have : 27 * b ^ 2 = 0 := by simpa using h
          exact (mul_eq_zero.mp this).resolve_left h27
        have hb : b = 0 := (pow_eq_zero_iff (by norm_num)).mp this
        exact ⟨0, by simp [f, hb]⟩
      · refine ⟨-3 * b / (2 * a), ?_⟩
        have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
        simp only [f, Prod.mk.injEq]
        constructor
        · field_simp
          linear_combination (-1 : F) * h
        · field_simp
          linear_combination (-b) * h
    · rintro ⟨s, hs⟩
      simp only [f, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      ring
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
theorem sum_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ t ∈ Icc (-(2 * Fintype.card F : ℤ)) (2 * Fintype.card F), (traceCount F t : ℤ) =
      (Fintype.card F : ℤ) ^ 2 - Fintype.card F := by
  have h := shortSum_eq_sum_traceCount (F := F) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [← h]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (F × F)))
    (fun x : F × F => 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0)
  have hs := card_singular_short h2 h3
  rw [Finset.card_univ, Fintype.card_prod] at hc
  have : #{x : F × F | ¬ 4 * x.1 ^ 3 + 27 * x.2 ^ 2 = 0} =
      Fintype.card F * Fintype.card F - Fintype.card F := by omega
  simp only [ne_eq, this]
  have hle : Fintype.card F ≤ Fintype.card F * Fintype.card F :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  push_cast [hle]
  ring
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Weights
section
section
namespace RamanujanPetersson.KH
def wt (p k q : ℤ) : ℚ :=
  if 0 ≤ p ∧ p ≤ k ∧ k ≤ q then
    (if p = k ∧ k = q then 1 / 6 else
      (1 / 2 : ℚ) ^ ((if p = 0 then 1 else 0) + (if p = k then 1 else 0) +
        (if k = q then 1 else 0)))
  else 0
def kap (p q k : ℤ) : ℚ :=
  if p ≤ k ∧ k ≤ q then
    (if p = k ∧ k = q then 1 / 6 else if p = k ∨ k = q then 1 / 2 else 1)
  else 0
set_option maxHeartbeats 1000000 in
theorem local_id (p q k j : ℤ) (hk : 0 < k) (hj : 0 < j) :
    kap p q k = wt p k q + wt (q - k) j (j - p) + kap (p + k) (p - j + q) k +
      kap (p + q) q (k + j) := by
  rcases lt_trichotomy p 0 with h1 | h1 | h1 <;> rcases lt_trichotomy p k with h2 | h2 | h2 <;>
  rcases lt_trichotomy q k with h3 | h3 | h3 <;>
  rcases lt_trichotomy (q - k) j with h4 | h4 | h4 <;>
  rcases lt_trichotomy (p + q) (k + j) with h5 | h5 | h5 <;>
  first | omega | (simp (disch := omega) [wt, kap, ite_eq_left, ite_eq_right])
  all_goals norm_num
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.FormsPw
section
section
namespace RamanujanPetersson.KH
theorem pw_weight {a b c : ℤ} (h : IsReducedForm a b c) (hb : 0 ≤ b) :
    hurwitzWeight a b c + (if 0 < b ∧ b < a ∧ a < c then 1 else 0) = 2 * wt b a c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : b ≤ a := (abs_le.1 h2).2
  have h6 : (|b| = a ∨ a = c) → 0 ≤ b := h4
  unfold hurwitzWeight wt
  rcases lt_trichotomy b 0 with e1 | e1 | e1 <;> rcases lt_trichotomy b a with e2 | e2 | e2 <;>
  rcases lt_trichotomy a c with e3 | e3 | e3 <;>
  first | omega | (simp (disch := omega) [ite_eq_left, ite_eq_right])
  all_goals norm_num
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Forest
section
section
namespace RamanujanPetersson.KH
open Function
structure Pt where
  p : ℤ
  q : ℤ
  k : ℤ
  j : ℤ
  deriving DecidableEq
theorem Pt.ext' {x y : Pt} (h1 : x.p = y.p) (h2 : x.q = y.q) (h3 : x.k = y.k)
    (h4 : x.j = y.j) : x = y := by
  cases x; cases y; simp_all
def Pt.det (x : Pt) : ℤ := x.k * x.q - x.j * x.p + x.j ^ 2
def S (N : ℤ) : Set Pt := {x | 0 < x.k ∧ 0 < x.j ∧ x.det = N}
def R (N : ℤ) : Set Pt := {x | x ∈ S N ∧ x.k = x.j}
def c1 (x : Pt) : Pt := ⟨x.p + x.k, x.p - x.j + x.q, x.k, x.k + x.j⟩
def c2 (x : Pt) : Pt := ⟨x.p + x.q, x.q, x.k + x.j, x.j⟩
theorem c1_injective : Injective c1 := by
  intro x y h
  simp only [c1, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega
theorem c2_injective : Injective c2 := by
  intro x y h
  simp only [c2, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega
theorem c1_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : c1 x ∈ S N := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simpa [c1] using h1, by simp [c1]; omega, ?_⟩
  simp only [Pt.det, c1] at h3 ⊢
  linear_combination h3
theorem c2_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : c2 x ∈ S N := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨by simp [c2]; omega, by simpa [c2] using h2, ?_⟩
  simp only [Pt.det, c2] at h3 ⊢
  linear_combination h3
theorem S_eq (N : ℤ) : S N = R N ∪ (c1 '' S N ∪ c2 '' S N) := by
  ext x
  simp only [Set.mem_union, Set.mem_image, R, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨h1, h2, h3⟩ := hx
    rcases lt_trichotomy x.k x.j with h | h | h
    · right; left
      refine ⟨⟨x.p - x.k, x.q - x.p + x.j, x.k, x.j - x.k⟩, ⟨h1, by simp; omega, ?_⟩, ?_⟩
      · simp only [Pt.det] at h3 ⊢; linear_combination h3
      · apply Pt.ext' <;> simp [c1]
    · left; exact ⟨⟨h1, h2, h3⟩, h⟩
    · right; right
      refine ⟨⟨x.p - x.q, x.q, x.k - x.j, x.j⟩, ⟨by simp; omega, h2, ?_⟩, ?_⟩
      · simp only [Pt.det] at h3 ⊢; linear_combination h3
      · apply Pt.ext' <;> simp [c2]
  · rintro (⟨hx, _⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hx
    · exact c1_mem hy
    · exact c2_mem hy
theorem disj_R (N : ℤ) : Disjoint (R N) (c1 '' S N ∪ c2 '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨⟨h1, h2, h3⟩, hkj⟩ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · simp [c1] at hkj; have := hy.2.1; omega
  · simp [c2] at hkj; have := hy.1; omega
theorem disj_c (N : ℤ) : Disjoint (c1 '' S N) (c2 '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, rfl⟩ ⟨z, hz, h⟩
  simp only [c1, c2, Pt.mk.injEq] at h
  have := hy.1; have := hy.2.1; have := hz.1; have := hz.2.1
  omega
theorem finsum_mem_subset' {α M : Type*} [AddCommMonoid M] {f : α → M} {s t : Set α}
    (hts : t ⊆ s) (h : s ∩ support f ⊆ t) : ∑ᶠ x ∈ t, f x = ∑ᶠ x ∈ s, f x := by
  rw [← finsum_mem_inter_support f s, ← finsum_mem_inter_support f t]
  have : t ∩ support f = s ∩ support f := by
    ext x
    exact ⟨fun hx => ⟨hts hx.1, hx.2⟩, fun hx => ⟨h hx, hx.2⟩⟩
  rw [this]
theorem finsum_mem_add_distrib' {α M : Type*} [AddCommMonoid M] {f g : α → M} {s : Set α}
    (hf : (s ∩ support f).Finite) (hg : (s ∩ support g).Finite) :
    ∑ᶠ x ∈ s, (f x + g x) = ∑ᶠ x ∈ s, f x + ∑ᶠ x ∈ s, g x := by
  set t : Set α := s ∩ support f ∪ s ∩ support g with ht
  have hts : t ⊆ s := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have htf : t.Finite := hf.union hg
  rw [← finsum_mem_subset' (f := fun x => f x + g x) hts, ← finsum_mem_subset' (f := f) hts,
    ← finsum_mem_subset' (f := g) hts]
  · exact finsum_mem_add_distrib htf
  · intro x hx; exact Or.inr ⟨hx.1, hx.2⟩
  · intro x hx; exact Or.inl ⟨hx.1, hx.2⟩
  · intro x hx
    by_cases h : f x = 0
    · right; refine ⟨hx.1, fun hg0 => hx.2 ?_⟩; simp [h, hg0]
    · left; exact ⟨hx.1, h⟩
theorem cw_sum (N : ℤ) (φ : Pt → ℚ) (hφ : (S N ∩ support φ).Finite) :
    ∑ᶠ x ∈ S N, φ x = ∑ᶠ x ∈ R N, φ x + (∑ᶠ x ∈ S N, φ (c1 x) + ∑ᶠ x ∈ S N, φ (c2 x)) := by
  have hR : (R N ∩ support φ).Finite :=
    hφ.subset (fun x hx => ⟨hx.1.1, hx.2⟩)
  have h1 : (c1 '' S N ∩ support φ).Finite :=
    hφ.subset (fun x hx => by obtain ⟨⟨y, hy, rfl⟩, h⟩ := hx; exact ⟨c1_mem hy, h⟩)
  have h2 : (c2 '' S N ∩ support φ).Finite :=
    hφ.subset (fun x hx => by obtain ⟨⟨y, hy, rfl⟩, h⟩ := hx; exact ⟨c2_mem hy, h⟩)
  have hU : ((c1 '' S N ∪ c2 '' S N) ∩ support φ).Finite := by
    rw [Set.union_inter_distrib_right]; exact h1.union h2
  conv_lhs => rw [S_eq N]
  rw [finsum_mem_union' (disj_R N) hR hU, finsum_mem_union' (disj_c N) h1 h2,
    finsum_mem_image (c1_injective.injOn), finsum_mem_image (c2_injective.injOn)]
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.ForestSum
section
section
namespace RamanujanPetersson.KH
open Function
theorem wt_ne_zero {a b c : ℤ} (h : wt a b c ≠ 0) : 0 ≤ a ∧ a ≤ b ∧ b ≤ c := by
  unfold wt at h
  by_contra hc
  exact h (ite_eq_right hc)
theorem kap_ne_zero {a b c : ℤ} (h : kap a c b ≠ 0) : a ≤ b ∧ b ≤ c := by
  unfold kap at h
  by_contra hc
  exact h (ite_eq_right hc)
def Gf (x : Pt) : ℚ := wt x.p x.k x.q + wt (x.q - x.k) x.j (x.j - x.p)
def kf (x : Pt) : ℚ := kap x.p x.q x.k
theorem box_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ {x | x.p ≤ x.k ∧ x.k ≤ x.q}).Finite := by
  have hfin : ((fun t : ℤ × ℤ × ℤ × ℤ => Pt.mk t.1 t.2.1 t.2.2.1 t.2.2.2) ''
      (Set.Icc (-N) (2 * N) ×ˢ Set.Icc 1 (5 * N ^ 2) ×ˢ Set.Icc 1 (2 * N) ×ˢ
        Set.Icc 1 (2 * N))).Finite :=
    (((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
      (Set.finite_Icc _ _)))).image _)
  refine hfin.subset ?_
  rintro x ⟨⟨hk, hj, hd⟩, hpk, hkq⟩
  refine ⟨(x.p, x.q, x.k, x.j), ?_, rfl⟩
  simp only [Pt.det] at hd
  have hkk : x.k * x.k ≤ x.k * x.q := by nlinarith
  have hjp : x.j * x.p ≤ x.j * x.k := by nlinarith
  have h1 : x.k ^ 2 + x.j ^ 2 ≤ 2 * N := by nlinarith [sq_nonneg (x.k - x.j)]
  have hk2 : x.k ≤ 2 * N := by nlinarith
  have hj2 : x.j ≤ 2 * N := by nlinarith
  have hp : -N ≤ x.p := by
    by_contra hneg
    rw [not_le] at hneg
    have : x.j * x.p ≤ x.p := by nlinarith
    nlinarith
  have hq : x.q ≤ 5 * N ^ 2 := by
    have : x.k * x.q ≤ N + x.j * x.k := by nlinarith
    nlinarith
  simp only [Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨hp, by omega⟩, ⟨by omega, hq⟩, ⟨by omega, hk2⟩, ⟨by omega, hj2⟩⟩
theorem supp_kf_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support kf).Finite :=
  (box_finite hN).subset (fun _x hx => ⟨hx.1, kap_ne_zero hx.2⟩)
theorem supp_Gf_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support Gf).Finite := by
  refine (box_finite hN).subset (fun x hx => ⟨hx.1, ?_⟩)
  obtain ⟨⟨hk, hj, _⟩, hne⟩ := hx
  by_contra hc
  simp only [Set.mem_ofPred_eq] at hc
  apply hne
  have h1 : wt x.p x.k x.q = 0 := by
    by_contra h; have := wt_ne_zero h; apply hc; omega
  have h2 : wt (x.q - x.k) x.j (x.j - x.p) = 0 := by
    by_contra h; have := wt_ne_zero h; apply hc; omega
  simp [Gf, h1, h2]
theorem forest_sum {N : ℤ} (hN : 1 ≤ N) : ∑ᶠ x ∈ S N, Gf x = ∑ᶠ x ∈ R N, kf x := by
  have hK := supp_kf_finite hN
  have hG := supp_Gf_finite hN
  have hK1 : (S N ∩ support (fun x => kf (c1 x))).Finite := by
    have hm : Set.MapsTo c1 (S N ∩ support (fun x => kf (c1 x))) (S N ∩ support kf) :=
      fun x hx => ⟨c1_mem hx.1, hx.2⟩
    exact Set.Finite.of_injOn hm c1_injective.injOn hK
  have hK2 : (S N ∩ support (fun x => kf (c2 x))).Finite := by
    have hm : Set.MapsTo c2 (S N ∩ support (fun x => kf (c2 x))) (S N ∩ support kf) :=
      fun x hx => ⟨c2_mem hx.1, hx.2⟩
    exact Set.Finite.of_injOn hm c2_injective.injOn hK
  have hloc : ∑ᶠ x ∈ S N, kf x = ∑ᶠ x ∈ S N, (Gf x + (kf (c1 x) + kf (c2 x))) := by
    refine finsum_mem_congr rfl (fun x hx => ?_)
    obtain ⟨hk, hj, _⟩ := hx
    have := local_id x.p x.q x.k x.j hk hj
    simp only [kf, Gf, c1, c2]
    linarith
  have hsum12 : (S N ∩ support (fun x => kf (c1 x) + kf (c2 x))).Finite :=
    (hK1.union hK2).subset (fun x hx => by
      obtain ⟨hxS, hne⟩ := hx
      by_cases h : kf (c1 x) = 0
      · right; exact ⟨hxS, fun h2 => hne (by simp [h, h2])⟩
      · left; exact ⟨hxS, h⟩)
  rw [finsum_mem_add_distrib' hG hsum12, finsum_mem_add_distrib' hK1 hK2] at hloc
  have hcw := cw_sum N kf hK
  linarith
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Omega
section
section
namespace RamanujanPetersson.KH
open Function
def A (N : ℤ) : Set Pt := {x | 0 < x.k ∧ x.det = N}
def Z (N : ℤ) : Set Pt := {x | 0 < x.k ∧ x.j = 0 ∧ x.det = N}
def Sm (x : Pt) : Pt := ⟨x.q - x.k, x.j - x.p, x.j, -x.k⟩
def W (x : Pt) : ℚ := wt x.p x.k x.q
theorem Sm_injective : Injective Sm := by
  intro x y h
  simp only [Sm, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega
theorem Sm_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : Sm x ∈ A N ∧ (Sm x).j < 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨⟨by simpa [Sm] using h2, ?_⟩, by simp [Sm]; omega⟩
  simp only [Pt.det, Sm] at h3 ⊢
  linear_combination h3
theorem A_eq (N : ℤ) : A N = S N ∪ (Z N ∪ Sm '' S N) := by
  ext x
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x.j 0 with h | h | h
    · right; right
      refine ⟨⟨x.k - x.q, x.p - x.j, -x.j, x.k⟩, ⟨by simp; omega, by simp; omega, ?_⟩, ?_⟩
      · simp only [Pt.det] at h2 ⊢; linear_combination h2
      · apply Pt.ext' <;> simp [Sm]
    · right; left; exact ⟨h1, h, h2⟩
    · left; exact ⟨h1, h, h2⟩
  · rintro (⟨a, _, c⟩ | ⟨a, _, c⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨a, c⟩
    · exact ⟨a, c⟩
    · exact (Sm_mem hy).1
theorem disj_SZ (N : ℤ) : Disjoint (S N) (Z N ∪ Sm '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2, h3⟩ (⟨_, h, _⟩ | ⟨y, hy, rfl⟩)
  · omega
  · have := (Sm_mem hy).2; omega
theorem disj_Z (N : ℤ) : Disjoint (Z N) (Sm '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h, _⟩ ⟨y, hy, rfl⟩
  have := (Sm_mem hy).2; omega
theorem W_Sm (x : Pt) : W (Sm x) = wt (x.q - x.k) x.j (x.j - x.p) := rfl
theorem Gf_eq (x : Pt) : Gf x = W x + W (Sm x) := rfl
theorem supp_W_S_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support W).Finite :=
  (box_finite hN).subset
    (fun x hx => ⟨hx.1, by have := wt_ne_zero hx.2; exact ⟨this.2.1, this.2.2⟩⟩)
theorem supp_WSm_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support (fun x => W (Sm x))).Finite := by
  refine (box_finite hN).subset (fun x hx => ⟨hx.1, ?_⟩)
  have h := wt_ne_zero hx.2
  simp only [Sm] at h
  have hk := hx.1.1
  simp only [Set.mem_ofPred_eq]
  omega
theorem A_split {N : ℤ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ A N, W x = ∑ᶠ x ∈ S N, Gf x + ∑ᶠ x ∈ Z N, W x := by
  have hZ : (Z N ∩ support W).Finite := by
    have : (Z N ∩ support W) ⊆ (fun t : ℤ × ℤ × ℤ => Pt.mk t.1 t.2.1 t.2.2 0) ''
        (Set.Icc 0 N ×ˢ Set.Icc 1 N ×ˢ Set.Icc 1 N) := by
      rintro x ⟨⟨hk, hj, hd⟩, hne⟩
      have h := wt_ne_zero hne
      simp only [Pt.det, hj] at hd
      have hq : x.q ≤ N := by nlinarith
      have hk' : x.k ≤ N := by nlinarith
      refine ⟨(x.p, x.q, x.k), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Icc]
        refine ⟨⟨h.1, by omega⟩, ⟨by omega, hq⟩, ⟨by omega, hk'⟩⟩
      · apply Pt.ext' <;> simp [hj]
    exact (((Set.finite_Icc _ _).prod
      ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).image _).subset this
  have hSm : (Sm '' S N ∩ support W).Finite := by
    have hm : Set.MapsTo Sm (S N ∩ support (fun x => W (Sm x))) (Sm '' S N ∩ support W) :=
      fun x hx => ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    have := (supp_WSm_finite hN).image Sm
    refine this.subset ?_
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hZS : ((Z N ∪ Sm '' S N) ∩ support W).Finite := by
    rw [Set.union_inter_distrib_right]; exact hZ.union hSm
  rw [A_eq N, finsum_mem_union' (disj_SZ N) (supp_W_S_finite hN) hZS,
    finsum_mem_union' (disj_Z N) hZ hSm, finsum_mem_image Sm_injective.injOn]
  have : ∑ᶠ x ∈ S N, Gf x = ∑ᶠ x ∈ S N, W x + ∑ᶠ x ∈ S N, W (Sm x) := by
    rw [← finsum_mem_add_distrib' (supp_W_S_finite hN) (supp_WSm_finite hN)]
    rfl
  rw [this]; ring
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Arith
section
section
namespace RamanujanPetersson.KH
open Finset
def Fg (g m : ℤ) : ℚ := if g < m then m else if g = m then g / 2 + 1 / 12 else 0
theorem sum_ends (a b : ℤ) (hab : a < b) (f : ℤ → ℚ) (u v c : ℚ) (hfa : f a = u) (hfb : f b = v)
    (hmid : ∀ p, a < p → p < b → f p = c) :
    ∑ p ∈ Icc a b, f p = (b - a - 1 : ℤ) * c + u + v := by
  have : Icc a b = insert a (insert b (Ioo a b)) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ioo]; omega
  rw [this, sum_insert (by simp; omega), sum_insert (by simp),
    sum_congr rfl (fun p hp => hmid p (mem_Ioo.1 hp).1 (mem_Ioo.1 hp).2)]
  simp only [sum_const, Int.card_Ioo, nsmul_eq_mul]
  rw [hfa, hfb]
  have : ((b - a - 1).toNat : ℚ) = ((b - a - 1 : ℤ) : ℚ) := by
    have : (0 : ℤ) ≤ b - a - 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  rw [this]; ring
theorem arith_sum (g m : ℤ) (hg : 1 ≤ g) (hm : 1 ≤ m) :
    ∑ p ∈ Icc (2 * g - m) g, kap p (p - g + m) g + ∑ p ∈ Icc 0 g, wt p g m = Fg g m := by
  rcases lt_trichotomy g m with h | h | h
  · have h1 := sum_ends (2 * g - m) g (by omega) (fun p => kap p (p - g + m) g) (1 / 2) (1 / 2) 1
      (by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
      (by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
      (fun p hp1 hp2 => by simp (disch := omega) [kap, ite_eq_left, ite_eq_right])
    have h2 := sum_ends 0 g (by omega) (fun p => wt p g m) (1 / 2) (1 / 2) 1
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right])
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right])
      (fun p hp1 hp2 => by simp (disch := omega) [wt, ite_eq_left, ite_eq_right])
    rw [h1, h2, Fg, ite_eq_left h]
    push_cast; ring
  · subst h
    have h1 : ∑ p ∈ Icc (2 * g - g) g, kap p (p - g + g) g = 1 / 6 := by
      have : Icc (2 * g - g) g = {g} := by ext x; simp; omega
      rw [this, sum_singleton]
      simp (disch := omega) [kap]
    have h2 := sum_ends 0 g (by omega) (fun p => wt p g g) (1 / 4) (1 / 6) (1 / 2)
      (by simp (disch := omega) [wt, ite_eq_left, ite_eq_right]; norm_num)
      (by simp (disch := omega) [wt, ite_eq_left])
      (fun p hp1 hp2 => by simp (disch := omega) [wt, ite_eq_left, ite_eq_right])
    rw [h1, h2, Fg, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
    push_cast; ring
  · have e1 : Icc (2 * g - m) g = ∅ := by ext x; simp; omega
    rw [e1, sum_empty, zero_add, Fg, ite_eq_right (by omega), ite_eq_right (by omega)]
    refine sum_eq_zero (fun p hp => ?_)
    simp only [wt]; rw [ite_eq_right (by simp at hp; omega)]
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Sums
section
section
namespace RamanujanPetersson.KH
open Finset Function
def Dv (N : ℕ) : Finset ℤ := (Nat.divisors N).image (Nat.cast : ℕ → ℤ)
theorem mem_Dv {N : ℕ} (hN : N ≠ 0) {g : ℤ} : g ∈ Dv N ↔ 0 < g ∧ g ∣ (N : ℤ) := by
  simp only [Dv, mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨n, ⟨hn, _⟩, rfl⟩
    exact ⟨by have := Nat.pos_of_dvd_of_pos hn (Nat.pos_of_ne_zero hN); exact_mod_cast this,
      Int.natCast_dvd_natCast.2 hn⟩
  · rintro ⟨hg, hd⟩
    lift g to ℕ using hg.le
    exact ⟨g, ⟨Int.natCast_dvd_natCast.1 hd, hN⟩, rfl⟩
theorem Dv_le {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : g ≤ N := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  exact Int.le_of_dvd (by omega) h2
def rootPt (N : ℕ) (x : ℤ × ℤ) : Pt := ⟨x.2, x.2 - x.1 + (N : ℤ) / x.1, x.1, x.1⟩
def zPt (N : ℕ) (x : ℤ × ℤ) : Pt := ⟨x.2, (N : ℤ) / x.1, x.1, 0⟩
theorem rootPt_injOn (N : ℕ) : Injective (rootPt N) := by
  intro x y h
  simp only [rootPt, Pt.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.1
theorem zPt_injOn (N : ℕ) : Injective (zPt N) := by
  intro x y h
  simp only [zPt, Pt.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.1
theorem R_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ R N, kf x =
      ∑ g ∈ Dv N, ∑ p ∈ Icc (-(N : ℤ)) N, kap p (p - g + (N : ℤ) / g) g := by
  have hN0 : N ≠ 0 := by omega
  rw [finsum_mem_eq_sum_of_inter_support_eq kf
    (t := (Dv N ×ˢ Icc (-(N : ℤ)) N).image (rootPt N)),
    sum_image (fun a _ b _ h => rootPt_injOn N h), sum_product]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨⟨hk, hj, hd⟩, hkj⟩, hne⟩
      refine ⟨?_, hne⟩
      have hc := kap_ne_zero hne
      simp only [Pt.det] at hd
      have hdv : x.k ∣ (N : ℤ) := ⟨x.q - x.p + x.k, by rw [← hd, hkj]; ring⟩
      have hkN : x.k ≤ N := Int.le_of_dvd (by omega) hdv
      have hq : x.q = x.p - x.k + (N : ℤ) / x.k := by
        have : (N : ℤ) / x.k = x.q - x.p + x.k := by
          rw [← hd, hkj]
          rw [show x.j * x.q - x.j * x.p + x.j ^ 2 = x.j * (x.q - x.p + x.j) by ring]
          exact Int.mul_ediv_cancel_left _ (by omega)
        omega
      have hmN : (N : ℤ) / x.k ≤ N := Int.ediv_le_self _ (by omega)
      have hm1 : 1 ≤ (N : ℤ) / x.k := by
        have : (N : ℤ) / x.k = x.q - x.p + x.k := by
          rw [← hd, hkj]
          rw [show x.j * x.q - x.j * x.p + x.j ^ 2 = x.j * (x.q - x.p + x.j) by ring]
          exact Int.mul_ediv_cancel_left _ (by omega)
        have h3 : 0 < x.q - x.p + x.k := by nlinarith
        omega
      rw [mem_coe, mem_image]
      refine ⟨(x.k, x.p), ?_, ?_⟩
      · simp only [mem_product, mem_Icc]
        exact ⟨(mem_Dv hN0).2 ⟨hk, hdv⟩, by omega, by omega⟩
      · apply Pt.ext' <;> simp [rootPt] <;> omega
    · rintro ⟨hx, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := hx
      rw [mem_product] at hgp
      obtain ⟨hg, hp⟩ := hgp
      obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
      refine ⟨⟨hg0, hg0, ?_⟩, rfl⟩
      simp only [Pt.det, rootPt]
      have : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
      linear_combination this
theorem Z_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ Z N, W x = ∑ g ∈ Dv N, ∑ p ∈ Icc (-(N : ℤ)) N, wt p g ((N : ℤ) / g) := by
  have hN0 : N ≠ 0 := by omega
  rw [finsum_mem_eq_sum_of_inter_support_eq W
    (t := (Dv N ×ˢ Icc (-(N : ℤ)) N).image (zPt N)), sum_image (fun a _ b _ h => zPt_injOn N h),
    sum_product]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨hk, hj, hd⟩, hne⟩
      refine ⟨?_, hne⟩
      have hc := wt_ne_zero hne
      simp only [Pt.det, hj] at hd
      have hdv : x.k ∣ (N : ℤ) := ⟨x.q, by rw [← hd]; ring⟩
      have hkN : x.k ≤ N := Int.le_of_dvd (by omega) hdv
      have hq : x.q = (N : ℤ) / x.k := by
        rw [← hd]
        rw [show x.k * x.q - 0 * x.p + 0 ^ 2 = x.k * x.q by ring]
        exact (Int.mul_ediv_cancel_left _ (by omega)).symm
      rw [mem_coe, mem_image]
      refine ⟨(x.k, x.p), ?_, ?_⟩
      · simp only [mem_product, mem_Icc]
        exact ⟨(mem_Dv hN0).2 ⟨hk, hdv⟩, by omega, by omega⟩
      · apply Pt.ext' <;> simp [zPt] <;> omega
    · rintro ⟨hx, hne⟩
      refine ⟨?_, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨⟨g, p⟩, hgp, rfl⟩ := hx
      rw [mem_product] at hgp
      obtain ⟨hg, hp⟩ := hgp
      obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
      refine ⟨hg0, rfl, ?_⟩
      simp only [Pt.det, zPt]
      have : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
      linear_combination this
theorem A_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ A N, W x = ∑ g ∈ Dv N, Fg g ((N : ℤ) / g) := by
  have hN0 : N ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
  rw [A_split h1, forest_sum h1, R_sum hN, Z_sum hN, ← sum_add_distrib]
  refine sum_congr rfl (fun g hg => ?_)
  obtain ⟨hg0, hgd⟩ := (mem_Dv hN0).1 hg
  have hgN := Dv_le hN0 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' hgd
  have hm1 : 1 ≤ (N : ℤ) / g := by
    by_contra hc
    have : (N : ℤ) / g ≤ 0 := by omega
    nlinarith
  have hmN : (N : ℤ) / g ≤ N := Int.ediv_le_self _ (by omega)
  rw [← sum_add_distrib, ← arith_sum g ((N : ℤ) / g) hg0 hm1, sum_add_distrib]
  congr 1
  · refine (sum_subset ?_ ?_).symm
    · intro p hp; simp only [mem_Icc] at hp ⊢; omega
    · intro p _ hp
      simp only [mem_Icc, not_and_or, not_le] at hp
      simp only [kap]; rw [ite_eq_right (by omega)]
  · refine (sum_subset ?_ ?_).symm
    · intro p hp; simp only [mem_Icc] at hp ⊢; omega
    · intro p _ hp
      simp only [mem_Icc, not_and_or, not_le] at hp
      simp only [wt]; rw [ite_eq_right (by omega)]
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.SqCount
section
section
namespace RamanujanPetersson.KH
open Finset
theorem sq_count {N : ℕ} (hN : N ≠ 0) :
    ((Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N)).card =
      2 * ((Dv N).filter (fun g : ℤ => g * g = (N : ℤ))).card := by
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  by_cases h : ∃ s : ℤ, s * s = N
  · obtain ⟨s, hs⟩ := h
    have hs' : |s| * |s| = N := by rw [← abs_mul, abs_mul_self]; exact hs
    have hpos : 0 < |s| := by
      rcases (abs_nonneg s).lt_or_eq with h | h
      · exact h
      · rw [← h] at hs'; omega
    have hle : |s| ≤ N := by nlinarith
    have e1 : (Dv N).filter (fun g : ℤ => g * g = (N : ℤ)) = {|s|} := by
      ext g
      simp only [mem_filter, mem_singleton, mem_Dv hN]
      constructor
      · rintro ⟨⟨hg, _⟩, hgg⟩
        have : g * g = |s| * |s| := by rw [hgg, hs']
        rcases mul_self_eq_mul_self_iff.1 this with h | h
        · exact h
        · omega
      · rintro rfl
        exact ⟨⟨hpos, ⟨|s|, hs'.symm⟩⟩, hs'⟩
    have e2 : (Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N) =
        {2 * |s|, -(2 * |s|)} := by
      ext t
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, htt⟩
        have : t * t = (2 * |s|) * (2 * |s|) := by rw [htt]; nlinarith
        rcases mul_self_eq_mul_self_iff.1 this with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
        · exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
    rw [e1, e2, card_singleton, card_pair (by omega)]
  · have e1 : (Dv N).filter (fun g : ℤ => g * g = (N : ℤ)) = ∅ := by
      refine filter_eq_empty_iff.2 (fun g _ hgg => h ⟨g, hgg⟩)
    have e2 : (Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N) = ∅ := by
      refine filter_eq_empty_iff.2 (fun t _ htt => ?_)
      rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
      · apply h
        refine ⟨s, ?_⟩
        subst hs
        nlinarith
      · subst hs
        obtain ⟨u, hu⟩ : ∃ u, u = s * s + s := ⟨_, rfl⟩
        have : 4 * u + 1 = 4 * N := by rw [hu]; nlinarith
        omega
    rw [e1, e2]; simp
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Forms
section
section
namespace RamanujanPetersson.KH
open Finset
theorem red_bounds {a b c : ℤ} (h : IsReducedForm a b c) :
    3 * a ≤ 4 * a * c - b ^ 2 ∧ 3 * c ≤ 4 * a * c - b ^ 2 ∧ |b| ≤ a ∧ 0 < a ∧ a ≤ c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have hb : b ^ 2 ≤ a ^ 2 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  refine ⟨by nlinarith, by nlinarith, h2, h1, h3⟩
def BIG (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc 1 (4 * (N : ℤ)) ×ˢ Icc (-(4 * (N : ℤ))) (4 * N) ×ˢ Icc 1 (4 * (N : ℤ))
def Pred (N : ℕ) (t : ℤ) (y : ℤ × ℤ × ℤ) : Prop :=
  IsReducedForm y.1 y.2.1 y.2.2 ∧ 4 * y.1 * y.2.2 - y.2.1 ^ 2 = 4 * (N : ℤ) - t ^ 2
instance (N : ℕ) (t : ℤ) : DecidablePred (Pred N t) := fun y => by unfold Pred; infer_instance
theorem hurwitz_eq (N : ℕ) (t : ℤ) :
    hurwitz (4 * (N : ℤ) - t ^ 2) =
      (∑ y ∈ (BIG N).filter (Pred N t), hurwitzWeight y.1 y.2.1 y.2.2) +
        (if t * t = 4 * (N : ℤ) then -1 / 12 else 0) := by
  by_cases hD : 4 * (N : ℤ) - t ^ 2 = 0
  · have h0 : (BIG N).filter (Pred N t) = ∅ := by
      refine filter_eq_empty_iff.2 (fun y _ hy => ?_)
      obtain ⟨hr, he⟩ := hy
      have := (red_bounds hr).1
      have := (red_bounds hr).2.2.2.1
      omega
    rw [h0, sum_empty, zero_add, hurwitz, ite_eq_left hD, ite_eq_left (by nlinarith)]
  · have htt : ¬ t * t = 4 * (N : ℤ) := fun h => hD (by nlinarith)
    rw [ite_eq_right htt, add_zero, hurwitz, ite_eq_right hD]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [mem_filter, mem_product, mem_Icc, Pred, BIG]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have := sq_nonneg t
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have hb := red_bounds hr
      have := abs_le.1 hb.2.2.1
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Xi
section
section
namespace RamanujanPetersson.KH
open Finset
def Xi (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ((Icc (-(2 * N : ℤ)) (2 * N)) ×ˢ BIG N).filter (fun z => Pred N z.1 z.2)
theorem sum_Xi (N : ℕ) :
    ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), ∑ y ∈ (BIG N).filter (Pred N t),
        hurwitzWeight y.1 y.2.1 y.2.2 =
      ∑ z ∈ Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 := by
  rw [Xi, sum_filter, sum_product]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_filter]
theorem parity {a b c t : ℤ} {N : ℕ} (h : 4 * a * c - b ^ 2 = 4 * (N : ℤ) - t ^ 2) :
    (t + b) % 2 = 0 := by
  by_contra hne
  have h1 : Odd (t + b) := Int.odd_iff.2 (by omega)
  have h2 : Odd (t - b) := by
    have : t - b = (t + b) - 2 * b := by ring
    rw [this]; exact h1.sub_even (even_two_mul b)
  have h3 : Odd ((t + b) * (t - b)) := h1.mul h2
  have h4 : (t + b) * (t - b) = 4 * ((N : ℤ) - a * c) := by linear_combination h
  rw [h4] at h3
  obtain ⟨k, hk⟩ := h3
  omega
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.XiSplit
section
section
namespace RamanujanPetersson.KH
open Finset
def XiP (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) := (Xi N).filter (fun z => 0 ≤ z.2.2.1)
theorem mem_Xi {N : ℕ} {z : ℤ × ℤ × ℤ × ℤ} :
    z ∈ Xi N ↔ z.1 ∈ Icc (-(2 * N : ℤ)) (2 * N) ∧ z.2 ∈ BIG N ∧ Pred N z.1 z.2 := by
  simp [Xi, mem_filter, mem_product, and_assoc]
theorem neg_mem {N : ℕ} {t a b c : ℤ} (hz : (t, (a, b, c)) ∈ Xi N) (hb : b < 0) :
    (t, (a, -b, c)) ∈ XiP N ∧ (0 < -b ∧ -b < a ∧ a < c) := by
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only [BIG, mem_product, mem_Icc] at h1 h2
  simp only at h1 h2 hr he
  obtain ⟨ha, hab, hac, himp⟩ := hr
  have habs : |b| = -b := abs_of_neg hb
  rw [habs] at hab himp
  have hne1 : -b ≠ a := fun h => by have := himp (Or.inl h); omega
  have hne2 : a ≠ c := fun h => by have := himp (Or.inr h); omega
  have hlt1 : -b < a := lt_of_le_of_ne hab hne1
  have hlt2 : a < c := lt_of_le_of_ne hac hne2
  refine ⟨?_, by omega, hlt1, hlt2⟩
  simp only [XiP, mem_filter, mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
  refine ⟨⟨h1, ⟨⟨h2.1.1, h2.1.2⟩, ⟨by omega, by omega⟩, h2.2.2⟩, ⟨ha, ?_, hac, ?_⟩, ?_⟩, by omega⟩
  · rw [abs_of_pos (by omega)]; omega
  · intro h; omega
  · simpa [sq] using he
theorem neg_mem' {N : ℕ} {t a b c : ℤ} (hz : (t, (a, b, c)) ∈ XiP N)
    (hb : 0 < b ∧ b < a ∧ a < c) : (t, (a, -b, c)) ∈ Xi N ∧ -b < 0 := by
  obtain ⟨hz, _⟩ := mem_filter.1 hz
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only [BIG, mem_product, mem_Icc] at h1 h2
  simp only at h1 h2 hr he
  obtain ⟨ha, hab, hac, himp⟩ := hr
  refine ⟨?_, by omega⟩
  simp only [mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
  refine ⟨h1, ⟨⟨h2.1.1, h2.1.2⟩, ⟨by omega, by omega⟩, h2.2.2⟩, ⟨ha, ?_, hac, ?_⟩, ?_⟩
  · rw [abs_of_neg (by omega)]; omega
  · intro h
    rcases h with h | h
    · rw [abs_of_neg (by omega)] at h; omega
    · omega
  · simpa [sq] using he
theorem sum_Xi_split (N : ℕ) :
    ∑ z ∈ Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
      ∑ z ∈ XiP N, 2 * wt z.2.2.1 z.2.1 z.2.2.2 := by
  have hsplit := sum_filter_add_sum_filter_not (Xi N) (fun z => 0 ≤ z.2.2.1)
    (fun z => hurwitzWeight z.2.1 z.2.2.1 z.2.2.2)
  rw [← hsplit]
  have hneg : ∑ z ∈ (Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1),
      hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
      ∑ z ∈ XiP N, (if 0 < z.2.2.1 ∧ z.2.2.1 < z.2.1 ∧ z.2.1 < z.2.2.2 then (1 : ℚ) else 0) := by
    have h1 : ∑ z ∈ (Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1),
        hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 =
          (((Xi N).filter (fun z => ¬ 0 ≤ z.2.2.1)).card : ℚ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl (fun z hz => ?_)
      obtain ⟨hzX, hb⟩ := mem_filter.1 hz
      obtain ⟨_, _, hr, _⟩ := mem_Xi.1 hzX
      have := red_bounds hr
      simp only [hurwitzWeight]
      rw [ite_eq_right (by have := hr.2.2.2; omega), ite_eq_right (by omega)]
      simp
    rw [h1, sum_boole]
    congr 1
    refine card_nbij' (fun z => (z.1, (z.2.1, -z.2.2.1, z.2.2.2)))
      (fun z => (z.1, (z.2.1, -z.2.2.1, z.2.2.2))) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨t, a, b, c⟩ := z
      obtain ⟨hzX, hb⟩ := mem_filter.1 (mem_coe.1 hz)
      have := neg_mem hzX (by simpa using hb)
      simp only [mem_coe, mem_filter]
      exact ⟨this.1, this.2⟩
    · intro z hz
      obtain ⟨t, a, b, c⟩ := z
      obtain ⟨hzX, hb⟩ := mem_filter.1 (mem_coe.1 hz)
      have := neg_mem' hzX hb
      simp only [mem_coe, mem_filter]
      exact ⟨this.1, by simpa using this.2⟩
    · intro z _; obtain ⟨t, a, b, c⟩ := z; simp
    · intro z _; obtain ⟨t, a, b, c⟩ := z; simp
  have e : (Xi N).filter (fun z => 0 ≤ z.2.2.1) = XiP N := rfl
  rw [hneg, e, ← sum_add_distrib]
  refine sum_congr rfl (fun z hz => ?_)
  obtain ⟨hzX, hb⟩ := mem_filter.1 hz
  obtain ⟨_, _, hr, _⟩ := mem_Xi.1 hzX
  exact pw_weight hr hb
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.XiA
section
section
namespace RamanujanPetersson.KH
open Finset Function
def xiPt (z : ℤ × ℤ × ℤ × ℤ) : Pt := ⟨z.2.2.1, z.2.2.2, z.2.1, (z.1 + z.2.2.1) / 2⟩
theorem xiPt_mem_A {N : ℕ} {z : ℤ × ℤ × ℤ × ℤ} (hz : z ∈ XiP N) : xiPt z ∈ A N := by
  obtain ⟨t, a, b, c⟩ := z
  obtain ⟨hz, _⟩ := mem_filter.1 hz
  obtain ⟨h1, h2, hr, he⟩ := mem_Xi.1 hz
  simp only at hr he
  have hp := parity (N := N) he
  have := red_bounds hr
  refine ⟨by simp [xiPt]; omega, ?_⟩
  simp only [Pt.det, xiPt]
  obtain ⟨j, hj⟩ : ∃ j, t + b = 2 * j := ⟨(t + b) / 2, by omega⟩
  have hj' : (t + b) / 2 = j := by omega
  rw [hj']
  have : t = 2 * j - b := by omega
  subst this
  have h4 : 4 * (a * c - j * b + j ^ 2) = 4 * (N : ℤ) := by linear_combination he
  change a * c - j * b + j ^ 2 = N
  omega
theorem xiPt_injOn (N : ℕ) : Set.InjOn xiPt (XiP N : Set (ℤ × ℤ × ℤ × ℤ)) := by
  rintro ⟨t, a, b, c⟩ hz ⟨t', a', b', c'⟩ hz' h
  have p1 := parity (N := N) (mem_Xi.1 (mem_filter.1 hz).1).2.2.2
  have p2 := parity (N := N) (mem_Xi.1 (mem_filter.1 hz').1).2.2.2
  simp only [xiPt, Pt.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at p1 p2
  have : t = t' := by omega
  subst this; subst h1; subst h2; subst h3; rfl
theorem XiP_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ z ∈ XiP N, wt z.2.2.1 z.2.1 z.2.2.2 = ∑ᶠ x ∈ A N, W x := by
  symm
  rw [finsum_mem_eq_sum_of_inter_support_eq W (t := (XiP N).image xiPt),
    sum_image (fun a ha b hb h => xiPt_injOn N ha hb h)]
  · rfl
  · ext x
    constructor
    · rintro ⟨⟨hk, hd⟩, hne⟩
      refine ⟨?_, hne⟩
      have hw := wt_ne_zero hne
      simp only [Pt.det] at hd
      rw [mem_coe, mem_image]
      refine ⟨(2 * x.j - x.p, (x.k, x.p, x.q)), ?_, ?_⟩
      · have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
        have ht2 : (2 * x.j - x.p) ^ 2 = 4 * (N : ℤ) - (4 * x.k * x.q - x.p ^ 2) := by
          rw [← hd]; ring
        have hD : 3 * x.k ≤ 4 * x.k * x.q - x.p ^ 2 := by nlinarith
        have hD3 : 3 * x.q ≤ 4 * x.k * x.q - x.p ^ 2 := by nlinarith
        have hDN : 4 * x.k * x.q - x.p ^ 2 ≤ 4 * (N : ℤ) := by nlinarith [sq_nonneg (2 * x.j - x.p)]
        have hT : (2 * x.j - x.p) ^ 2 ≤ 4 * (N : ℤ) := by nlinarith
        have hT' : |2 * x.j - x.p| ≤ 2 * N := by
          apply abs_le_of_sq_le_sq' _ (by omega) |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
          nlinarith
        have hTl := abs_le.1 hT'
        simp only [XiP, mem_filter, mem_Xi, BIG, mem_product, mem_Icc, Pred, IsReducedForm]
        refine ⟨⟨hTl, ⟨⟨hk, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
          ⟨hk, ?_, hw.2.2, ?_⟩, ?_⟩, hw.1⟩
        · rw [abs_of_nonneg hw.1]; exact hw.2.1
        · intro _; exact hw.1
        · rw [ht2]; ring
      · apply Pt.ext' <;> simp [xiPt]
    · rintro ⟨hx, hne⟩
      rw [mem_coe, mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨xiPt_mem_A hz, hne⟩
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.Divisors
section
section
namespace RamanujanPetersson.KH
open Finset
theorem Dv_inv {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : (N : ℤ) / g ∈ Dv N := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
  refine (mem_Dv hN).2 ⟨?_, ⟨g, by rw [mul_comm]; exact hmul.symm⟩⟩
  have : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  by_contra hc
  nlinarith
theorem Dv_inv_inv {N : ℕ} (hN : N ≠ 0) {g : ℤ} (hg : g ∈ Dv N) : (N : ℤ) / ((N : ℤ) / g) = g := by
  obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
  have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
  have hpos : 0 < (N : ℤ) / g := ((mem_Dv hN).1 (Dv_inv hN hg)).1
  exact Int.ediv_eq_of_eq_mul_left (by omega) hmul.symm
theorem two_Fg_sum {N : ℕ} (hN : N ≠ 0) :
    ∑ g ∈ Dv N, 2 * Fg g ((N : ℤ) / g) =
      ∑ g ∈ Dv N, (max g ((N : ℤ) / g) : ℤ) +
        (1 / 6 : ℚ) * (((Dv N).filter (fun g : ℤ => g * g = (N : ℤ))).card : ℚ) := by
  have hpt : ∀ g ∈ Dv N, 2 * Fg g ((N : ℤ) / g) =
      ((max g ((N : ℤ) / g) : ℤ) : ℚ) + ((if g < (N : ℤ) / g then (((N : ℤ) / g : ℤ) : ℚ) else 0) -
        (if (N : ℤ) / g < g then ((g : ℤ) : ℚ) else 0)) + (if g * g = N then 1 / 6 else 0) := by
    intro g hg
    obtain ⟨h1, h2⟩ := (mem_Dv hN).1 hg
    have hmul : g * ((N : ℤ) / g) = N := Int.mul_ediv_cancel' h2
    have hm : 0 < (N : ℤ) / g := ((mem_Dv hN).1 (Dv_inv hN hg)).1
    generalize (N : ℤ) / g = m at hmul hm ⊢
    unfold Fg
    rcases lt_trichotomy g m with h | h | h
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by intro hh; nlinarith), max_eq_right h.le]
      ring
    · subst h
      simp only [lt_irrefl, ite_false, ite_true, hmul, max_self]
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
        ite_eq_right (by intro hh; nlinarith), max_eq_left h.le]
      ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  have hinv : ∑ g ∈ Dv N, (if (N : ℤ) / g < g then ((g : ℤ) : ℚ) else 0) =
      ∑ g ∈ Dv N, (if g < (N : ℤ) / g then (((N : ℤ) / g : ℤ) : ℚ) else 0) := by
    refine sum_nbij' (fun g => (N : ℤ) / g) (fun g => (N : ℤ) / g)
      (fun g hg => Dv_inv hN hg) (fun g hg => Dv_inv hN hg)
      (fun g hg => Dv_inv_inv hN hg) (fun g hg => Dv_inv_inv hN hg) (fun g hg => ?_)
    rw [Dv_inv_inv hN hg]
  rw [hinv, sub_self, add_zero, ← sum_filter, sum_const, nsmul_eq_mul]
  push_cast
  ring
end RamanujanPetersson.KH
end
end

-- RamanujanPetersson.Modular.Deuring.KroneckerHurwitz
section
section
namespace RamanujanPetersson
open Finset
theorem sum_hurwitz_eq (N : ℕ) (hN : 1 ≤ N) :
    ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), hurwitz (4 * N - t ^ 2) =
      ∑ d ∈ N.divisors, (max d (N / d) : ℚ) := by
  have hN0 : N ≠ 0 := by omega
  have hL : ∑ t ∈ Icc (-(2 * N : ℤ)) (2 * N), hurwitz (4 * N - t ^ 2) =
      ∑ z ∈ KH.Xi N, hurwitzWeight z.2.1 z.2.2.1 z.2.2.2 +
        (-1 / 12) *
          ((((Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N)).card : ℕ) : ℚ) := by
    rw [← KH.sum_Xi N]
    simp only [KH.hurwitz_eq, sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [hL, KH.sum_Xi_split, ← mul_sum, KH.XiP_sum hN, KH.A_sum hN, KH.sq_count hN0]
  have h2 := KH.two_Fg_sum hN0
  rw [← mul_sum] at h2
  have h3 : ∑ d ∈ N.divisors, (max d (N / d) : ℚ) =
      ∑ g ∈ KH.Dv N, ((max g ((N : ℤ) / g) : ℤ) : ℚ) := by
    unfold KH.Dv
    rw [sum_image (fun a _ b _ h => by exact_mod_cast h)]
    refine sum_congr rfl (fun d hd => ?_)
    have hd' := Nat.dvd_of_mem_divisors hd
    have hdpos : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [Int.cast_max, Int.cast_natCast,
      Int.cast_div (Int.natCast_dvd_natCast.2 hd') (by exact_mod_cast hdpos.ne'),
      Int.cast_natCast, Int.cast_natCast]
  rw [h3]
  push_cast at h2 ⊢
  linarith
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.ClassNumberSum
section
section
namespace RamanujanPetersson
open Finset
theorem maxDivSum_eq_sum_range (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ (p ^ n).divisors, (max d (p ^ n / d) : ℚ) =
      ∑ j ∈ range (n + 1), (p : ℚ) ^ max j (n - j) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : ((p : ℚ) ^ n / (p : ℚ) ^ j) = (p : ℚ) ^ (n - j) := by
    rw [eq_comm, eq_div_iff (pow_ne_zero _ hp0), ← pow_add]; congr 1; omega
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  rw [hdiv]
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  rcases le_total j (n - j) with h | h
  · rw [max_eq_right (pow_le_pow_right₀ hp1 h), max_eq_right h]
  · rw [max_eq_left (pow_le_pow_right₀ hp1 h), max_eq_left h]
theorem maxDivSum_prime_pow (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ (p ^ n).divisors, (max d (p ^ n / d) : ℚ)) -
      (if 2 ≤ n then (p : ℚ) * ∑ d ∈ (p ^ (n - 2)).divisors, (max d (p ^ (n - 2) / d) : ℚ)
        else 0) = 2 * (p : ℚ) ^ n := by
  rw [maxDivSum_eq_sum_range p hp]
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2, maxDivSum_eq_sum_range p hp]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have : ∀ j ∈ range (m + 1), (p : ℚ) ^ max (j + 1) (m + 2 - (j + 1)) =
        (p : ℚ) * (p : ℚ) ^ max j (m - j) := by
      intro j hj
      have : j < m + 1 := Finset.mem_range.1 hj
      rw [← pow_succ']; congr 1; omega
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    simp
    ring
  · have : n = 1 := by omega
    subst this
    simp [Finset.sum_range_succ]
    ring
theorem sum_hurwitzP_correction (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) < p := by omega
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2]
    simp only [Nat.add_sub_cancel]
    set Q : ℤ := (p : ℤ) ^ m with hQ
    have hQpos : 0 < Q := by positivity
    have hq : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * Q := by rw [hQ]; ring
    set g : ℤ → ℚ := fun t => (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => hurwitz (4 * Q - s ^ 2) with hf
    have vanish : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → g t = 0 := by
      intro t ht
      have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 := by
        intro h
        apply ht
        have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 :=
          dvd_trans (dvd_pow_self _ two_ne_zero) h
        have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) :=
          Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
        exact hpZ.dvd_of_dvd_pow h3
      simp [hg, this]
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv]
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le,
        mul_le_mul_of_nonneg_left h2 hp0.le]
    have step1 : ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t =
        ∑ t ∈ (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s), g t := by
      symm
      apply Finset.sum_subset hsub
      intro t ht hnot
      apply vanish
      intro hdvd
      obtain ⟨s, rfl⟩ := hdvd
      apply hnot
      simp only [mem_image, mem_Icc] at ht ⊢
      refine ⟨s, ?_, rfl⟩
      push_cast at ht
      rw [hq] at ht
      have h3 : (p : ℤ) ^ 2 * Q = (p : ℤ) * ((p : ℤ) * Q) := by ring
      rw [h3] at ht
      have h4 := ht.1
      have h5 := ht.2
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
    have hinj : Function.Injective (fun s : ℤ => (p : ℤ) * s) := fun a b h =>
      mul_left_cancel₀ hp0.ne' h
    have step2 : ∑ s ∈ Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q), f s =
        ∑ s ∈ Icc (-(2 * Q)) (2 * Q), f s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        simp only [mem_Icc] at hs ⊢
        have h1 : (1 : ℤ) ≤ p := by omega
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hQpos.le]
      · intro s hs hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have : 4 * Q - s ^ 2 < 0 := by
          have habs : 2 * Q < |s| := by
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h
          have hsq : (2 * Q) ^ 2 < s ^ 2 :=
            sq_lt_sq.2 (by rwa [abs_of_pos (by positivity)])
          nlinarith
        simp [hf, hurwitz_of_neg this]
    change ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := by
      intro h
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) h
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 h
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have := Int.le_of_dvd (by norm_num) h5
      omega
    rw [ite_eq_right this]
theorem sum_hurwitzP (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      2 * (p : ℚ) ^ n := by
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have KH1 := sum_hurwitz_eq (p ^ n) hpn
  have hC := sum_hurwitzP_correction p hp hp5 n hn
  have hS1 := maxDivSum_prime_pow p hp n hn
  push_cast at KH1
  have hsplit : ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) =
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), hurwitz (4 * (p : ℤ) ^ n - t ^ 2) -
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          (p : ℚ) * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    rfl
  rw [hsplit, hC, KH1]
  by_cases h2 : 2 ≤ n
  · rw [ite_eq_left h2] at hS1 ⊢
    have KH2 := sum_hurwitz_eq (p ^ (n - 2)) (Nat.one_le_pow _ _ hp.pos)
    push_cast at KH2
    rw [KH2]
    exact hS1
  · rw [ite_eq_right h2] at hS1 ⊢
    simpa using hS1
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Lang
section
section
namespace RamanujanPetersson.PB
open WeierstrassCurve Polynomial
variable {κ : Type*} [Field κ] [IsAlgClosed κ]
theorem exists_pow_eq_mul_add (m : ℕ) (hm : 1 < m) (a b : κ) : ∃ x : κ, x ^ m = a * x + b := by
  have hdeg : (X ^ m - C a * X - C b : κ[X]).degree = m := by
    have h1 : (C a * X + C b : κ[X]).degree < (X ^ m : κ[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_C_mul_X_le a) (by exact_mod_cast hm)
      · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < m))
    have : (X ^ m - C a * X - C b : κ[X]) = X ^ m - (C a * X + C b) := by ring
    rw [this, degree_sub_eq_left_of_degree_lt h1, degree_X_pow]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ m - C a * X - C b : κ[X])
    (by rw [hdeg]; exact_mod_cast (by omega : m ≠ 0))
  refine ⟨x, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hx
  linear_combination hx
theorem exists_unit_pow_eq (m : ℕ) (hm : 1 < m) (u₀ : κˣ) : ∃ u : κˣ, u ^ m = u * u₀ := by
  have hdeg : (X ^ (m - 1) - C (u₀ : κ) : κ[X]).degree = (m - 1 : ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < m - 1))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ (m - 1) - C (u₀ : κ) : κ[X])
    (by rw [hdeg]; exact_mod_cast (by omega : m - 1 ≠ 0))
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hx
  have hx' : x ^ (m - 1) = u₀ := sub_eq_zero.1 hx
  have hne : x ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hx'; exact u₀.ne_zero hx'.symm
  refine ⟨Units.mk0 x hne, Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0]
  rw [← hx', ← pow_succ']
  congr 1; omega
theorem exists_map_eq_mul (σ : κ →+* κ) (m : ℕ) (hm : 1 < m) (hσ : ∀ x, σ x = x ^ m)
    (C : VariableChange κ) : ∃ β : VariableChange κ, β.map σ = β * C := by
  obtain ⟨u, hu⟩ := exists_unit_pow_eq m hm C.u
  obtain ⟨r, hr⟩ := exists_pow_eq_mul_add m hm ((C.u : κ) ^ 2) C.r
  obtain ⟨s, hs⟩ := exists_pow_eq_mul_add m hm (C.u : κ) C.s
  obtain ⟨t, ht⟩ := exists_pow_eq_mul_add m hm ((C.u : κ) ^ 3) (r * C.s * (C.u : κ) ^ 2 + C.t)
  refine ⟨⟨u, r, s, t⟩, ?_⟩
  rw [VariableChange.mul_def]
  ext
  · simp only [VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass, hσ, Units.val_mul]
    exact congrArg Units.val hu
  · simp only [VariableChange.map_r, hσ]; linear_combination hr
  · simp only [VariableChange.map_s, hσ]; linear_combination hs
  · simp only [VariableChange.map_t, hσ]; linear_combination ht
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Range
section
section
namespace RamanujanPetersson.PB
open Polynomial
theorem exists_eq_of_pow_eq_self {F κ : Type*} [Field F] [Fintype F] [Field κ] (ι : F →+* κ)
    (c : κ) (hc : c ^ Fintype.card F = c) : ∃ f : F, ι f = c := by
  classical
  by_contra hne
  push Not at hne
  set m := Fintype.card F with hm
  have hm1 : 1 < m := Fintype.one_lt_card
  let P : κ[X] := X ^ m - X
  have hPdeg : P.natDegree = m := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hm1]
  have hP0 : P ≠ 0 := by
    intro h; rw [h] at hPdeg; simp at hPdeg; omega
  have hsub : insert c (Finset.univ.image ι) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨f, rfl⟩
    · simp [P, IsRoot, hc]
    · have : f ^ m = f := FiniteField.pow_card f
      simp [P, IsRoot, ← map_pow, this]
  have hcard : (insert c (Finset.univ.image ι)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ ι.injective,
      Finset.card_univ]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨f, hf⟩ => hne f hf
  have := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ m := (Multiset.toFinset_card_le _).trans
    (hPdeg ▸ card_roots' P)
  omega
end RamanujanPetersson.PB
namespace RamanujanPetersson.PB
open WeierstrassCurve
theorem exists_model {F κ : Type*} [Field F] [Fintype F] [Field κ] (ι : F →+* κ)
    (σ : κ →+* κ) (hσ : ∀ x, σ x = x ^ Fintype.card F) (V : WeierstrassCurve κ)
    (hV : V.map σ = V) : ∃ W₁ : WeierstrassCurve F, W₁.map ι = V := by
  have h : ∀ c : κ, σ c = c → ∃ f : F, ι f = c := fun c hc =>
    exists_eq_of_pow_eq_self ι c (by rw [← hσ]; exact hc)
  obtain ⟨a1, h1⟩ := h V.a₁ (by simpa using congrArg WeierstrassCurve.a₁ hV)
  obtain ⟨a2, h2⟩ := h V.a₂ (by simpa using congrArg WeierstrassCurve.a₂ hV)
  obtain ⟨a3, h3⟩ := h V.a₃ (by simpa using congrArg WeierstrassCurve.a₃ hV)
  obtain ⟨a4, h4⟩ := h V.a₄ (by simpa using congrArg WeierstrassCurve.a₄ hV)
  obtain ⟨a6, h6⟩ := h V.a₆ (by simpa using congrArg WeierstrassCurve.a₆ hV)
  exact ⟨⟨a1, a2, a3, a4, a6⟩, WeierstrassCurve.ext h1 h2 h3 h4 h6⟩
end RamanujanPetersson.PB
end
end

-- RamanujanPetersson.Modular.Deuring.OutsideHasse
section
section
namespace RamanujanPetersson
lemma hurwitz_of_neg_hz (N : ℤ) (hN : N < 0) : hurwitz N = 0 := by
  unfold hurwitz
  rw [ite_eq_right hN.ne]
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
  omega
theorem hurwitzP_of_neg (p : ℕ) (hp : p.Prime) (N : ℤ) (hN : N < 0) : hurwitzP p N = 0 := by
  unfold hurwitzP
  rw [hurwitz_of_neg_hz N hN]
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by
    have := hp.pos
    positivity
  have : N / (p : ℤ) ^ 2 < 0 := Int.ediv_neg_of_neg_of_pos hN hp2
  rw [hurwitz_of_neg_hz _ this]
  simp
theorem isElliptic_shortW {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.mpr h16) h
theorem traceCount_eq_zero_of_lt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : ℤ) (ht : 4 * (Fintype.card F : ℤ) < t ^ 2) :
    traceCount F t = 0 := by
  unfold traceCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ - ⟨hab, htr⟩
  have := isElliptic_shortW h2 a b hab
  have := traceFrob_sq_le h2 h3 (shortW a b)
  rw [htr] at this
  omega
end RamanujanPetersson
end
end
