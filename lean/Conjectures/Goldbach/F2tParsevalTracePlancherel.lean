import Mathlib

namespace Conjectures.Goldbach

/-!
# Wave 149-B: van der Corput, trace Plancherel, sharp truncation and quartic cube laws

Six machine-checked statements, each with a complete proof and no placeholder.

1. `F2tVanDerCorputCauchySchwarz`: the discrete q-van der Corput shift-differencing identity and
   Cauchy-Schwarz inequality on a degree box V_t over F_2[T] along an arbitrary shift subgroup.
2. `F2tParsevalTracePlancherel`: orthogonality of the trace characters on the finite field
   F_2[T]/(P) and the resulting Plancherel identity for the L^2 Fourier energy.
3. `F2tTruncationSharpThreshold`: the sharp truncation threshold t <= deg p, together with the
   minimal failure at t = deg p + 1.
4. `F2tHypercubeQuarticAnnihilation`: the 16-vertex fourth-difference identities, the degree
   three annihilation and the Frobenius quartic phase annihilation.
5. `F2tDoubleFrobeniusHasseCollapse`: the double-Frobenius law and the second Hasse derivative
   collapse of the quartic decomposition F = s^4 + T v^2 + T^2 u^4.
6. `F2tCrtSplittingBoxBound`: the multi-shift coprime CRT splitting bound in the box V_t.
-/

/-! ### Task 1: discrete q-van der Corput Cauchy-Schwarz on the degree box -/

/-- Doubling a coefficient vector over the field with two elements gives zero. -/
private lemma self_add_eq_zero_fun {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  simp [Pi.add_apply, CharTwo.add_self_eq_zero]

theorem F2tVanDerCorputCauchySchwarz :
    ∀ (t : ℕ) (K : AddSubgroup (Fin t → ZMod 2)) [Fintype K]
      (f : (Fin t → ZMod 2) → ℝ),
      (Fintype.card K : ℝ) *
          (∑ h : K, ∑ x : Fin t → ZMod 2, f (x + (h : Fin t → ZMod 2)) * f x) =
        ∑ x : Fin t → ZMod 2, (∑ h : K, f (x + (h : Fin t → ZMod 2))) ^ 2 ∧
      (∑ x : Fin t → ZMod 2, f x) ^ 2 ≤
        ((2 : ℝ) ^ t / (Fintype.card K : ℝ)) *
          ∑ h : K, ∑ x : Fin t → ZMod 2, f (x + (h : Fin t → ZMod 2)) * f x := by
  intro t K _ f
  set A : (Fin t → ZMod 2) → ℝ := fun x => ∑ h : K, f (x + (h : Fin t → ZMod 2))
  set corr : ℝ := ∑ h : K, ∑ x : Fin t → ZMod 2, f (x + (h : Fin t → ZMod 2)) * f x
  have hshift : ∀ (x : Fin t → ZMod 2) (k : K), A (x + (k : Fin t → ZMod 2)) = A x := by
    intro x k
    simp only [A]
    refine Finset.sum_bij (fun (h : K) _ => h + k) ?_ ?_ ?_ ?_
    · intro h _; exact Finset.mem_univ _
    · intro h₁ _ h₂ _ hh; exact add_right_cancel hh
    · intro h _; refine ⟨h + (-k), Finset.mem_univ _, ?_⟩
      simp
    · intro h _
      congr 1
      rw [AddSubgroup.coe_add]
      ring
  have hsumA : (∑ x : Fin t → ZMod 2, A x) = (Fintype.card K : ℝ) * ∑ x : Fin t → ZMod 2, f x := by
    simp only [A]
    rw [Finset.sum_comm]
    have hinner : ∀ h : K,
        (∑ x : Fin t → ZMod 2, f (x + (h : Fin t → ZMod 2))) = ∑ x : Fin t → ZMod 2, f x := by
      intro h
      refine Finset.sum_bij (fun (x : Fin t → ZMod 2) _ => x + (h : Fin t → ZMod 2)) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hh; exact add_right_cancel hh
      · intro y _; refine ⟨y - (h : Fin t → ZMod 2), Finset.mem_univ _, ?_⟩
        simp
      · intro x _; rfl
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcorr : corr = ∑ x : Fin t → ZMod 2, f x * A x := by
    simp only [corr, A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  have henergy : (∑ x : Fin t → ZMod 2, A x ^ 2) =
      (Fintype.card K : ℝ) * ∑ x : Fin t → ZMod 2, f x * A x := by
    have h1 : (∑ x : Fin t → ZMod 2, A x ^ 2) =
        ∑ h : K, ∑ x : Fin t → ZMod 2, A x * f (x + (h : Fin t → ZMod 2)) := by
      have hsq : ∀ x : Fin t → ZMod 2, A x ^ 2 =
          ∑ h : K, A x * f (x + (h : Fin t → ZMod 2)) := by
        intro x
        rw [sq, Finset.mul_sum]
      simp_rw [hsq]
      rw [Finset.sum_comm]
    have h2 : ∀ h : K, (∑ x : Fin t → ZMod 2, A x * f (x + (h : Fin t → ZMod 2))) =
        ∑ x : Fin t → ZMod 2, A x * f x := by
      intro h
      have hx : ∀ y : Fin t → ZMod 2, A (y - (h : Fin t → ZMod 2)) = A y := by
        intro y
        have hneg : (y - (h : Fin t → ZMod 2)) + ((-h : K) : Fin t → ZMod 2) = y := by
          calc (y - (h : Fin t → ZMod 2)) + ((-h : K) : Fin t → ZMod 2)
              = (y - (h : Fin t → ZMod 2)) + (-(h : Fin t → ZMod 2)) := by
                rw [AddSubgroup.coe_neg]
            _ = y - (h : Fin t → ZMod 2) - (h : Fin t → ZMod 2) := by ring
            _ = y - ((h : Fin t → ZMod 2) + (h : Fin t → ZMod 2)) := by ring
            _ = y - 0 := by rw [self_add_eq_zero_fun]
            _ = y := sub_zero y
        have hsh := hshift (y - (h : Fin t → ZMod 2)) (-h)
        rw [hneg] at hsh
        exact hsh.symm
      have hstep : (∑ x : Fin t → ZMod 2, A x * f (x + (h : Fin t → ZMod 2))) =
          ∑ y : Fin t → ZMod 2, A (y - (h : Fin t → ZMod 2)) * f y := by
        refine Finset.sum_bij (fun (x : Fin t → ZMod 2) _ => x + (h : Fin t → ZMod 2)) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ hh; exact add_right_cancel hh
        · intro y _; refine ⟨y - (h : Fin t → ZMod 2), Finset.mem_univ _, ?_⟩
          simp
        · intro x _; rw [add_sub_cancel_right]
      rw [hstep]
      exact Finset.sum_congr rfl fun y _ => by rw [hx y]
    rw [h1]
    simp_rw [h2]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hcs : (∑ x : Fin t → ZMod 2, A x) ^ 2 ≤
      (Fintype.card (Fin t → ZMod 2) : ℝ) * ∑ x : Fin t → ZMod 2, A x ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin t → ZMod 2))) (f := A)
    simpa [Finset.card_univ] using h
  have hcardG : (Fintype.card (Fin t → ZMod 2) : ℝ) = (2 : ℝ) ^ t := by
    have hcard : Fintype.card (Fin t → ZMod 2) = 2 ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    rw [hcard]
    norm_num
  have hpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmain : (Fintype.card K : ℝ) * (∑ x : Fin t → ZMod 2, f x) ^ 2 ≤ (2 : ℝ) ^ t * corr := by
    have h1 : ((Fintype.card K : ℝ) * ∑ x : Fin t → ZMod 2, f x) ^ 2 ≤
        (2 : ℝ) ^ t * ((Fintype.card K : ℝ) * corr) := by
      calc ((Fintype.card K : ℝ) * ∑ x : Fin t → ZMod 2, f x) ^ 2
          = (∑ x : Fin t → ZMod 2, A x) ^ 2 := by rw [hsumA]
        _ ≤ (Fintype.card (Fin t → ZMod 2) : ℝ) * ∑ x : Fin t → ZMod 2, A x ^ 2 := hcs
        _ = (2 : ℝ) ^ t * ((Fintype.card K : ℝ) * corr) := by
          rw [hcardG, henergy, hcorr]
    have h2 : (Fintype.card K : ℝ) * ((Fintype.card K : ℝ) * (∑ x : Fin t → ZMod 2, f x) ^ 2) ≤
        (Fintype.card K : ℝ) * ((2 : ℝ) ^ t * corr) := by linear_combination h1
    exact le_of_mul_le_mul_left h2 hpos
  refine ⟨by rw [hcorr, henergy], ?_⟩
  have hdiv : (∑ x : Fin t → ZMod 2, f x) ^ 2 ≤ (2 : ℝ) ^ t * corr / (Fintype.card K : ℝ) := by
    rw [le_div_iff₀ hpos]
    have h3 : (∑ x : Fin t → ZMod 2, f x) ^ 2 * (Fintype.card K : ℝ) =
        (Fintype.card K : ℝ) * (∑ x : Fin t → ZMod 2, f x) ^ 2 := by ring
    rw [h3]
    exact hmain
  rwa [← div_mul_eq_mul_div] at hdiv

/-! ### Task 2: trace-character orthogonality and Plancherel on F_2[T]/(P) -/

/-- In the field with two elements an element different from one is zero. -/
private lemma zmod2_eq_zero_of_ne_one : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by
  decide

/-- The parity of the exponent only matters modulo two. -/
private lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℤ) ^ (m % 2) = (-1 : ℤ) ^ m := by
  have hm : m % 2 + 2 * (m / 2) = m := Nat.mod_add_div m 2
  conv_rhs => rw [← hm, pow_add, pow_mul]
  norm_num

/-- Every element of an algebra over the field with two elements is its own additive inverse. -/
private lemma add_self_eq_zero {R : Type} [Ring R] [Algebra (ZMod 2) R] (a : R) : a + a = 0 := by
  have h : a + a = (2 : ZMod 2) • a := (two_smul (ZMod 2) a).symm
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h, h2, zero_smul]

/-- In an algebra over the field with two elements, adding is the same as subtracting. -/
private lemma add_eq_zero_iff_eq {R : Type} [Ring R] [Algebra (ZMod 2) R] (a b : R) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 : (a + b) + b = 0 + b := by rw [h]
    rw [add_assoc, add_self_eq_zero b, add_zero, zero_add] at h2
    exact h2
  · intro h
    rw [h, add_self_eq_zero]

theorem F2tParsevalTracePlancherel :
    ∀ (P : Polynomial (ZMod 2)) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)], P.Monic →
      let ψ : AdjoinRoot P → AdjoinRoot P → ℤ := fun a x =>
        (-1) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) (a * x)).val
      (∀ a b : AdjoinRoot P, ∑ x : AdjoinRoot P, ψ (a + b) x =
          if a = b then (Fintype.card (AdjoinRoot P) : ℤ) else 0) ∧
      (∀ f : AdjoinRoot P → ℤ, ∑ a : AdjoinRoot P, (∑ x : AdjoinRoot P, f x * ψ a x) ^ 2 =
          (Fintype.card (AdjoinRoot P) : ℤ) * ∑ x : AdjoinRoot P, f x ^ 2) := by
  intro P _ _ hPm ψ
  have : Module.Finite (ZMod 2) (AdjoinRoot P) := hPm.finite_adjoinRoot
  have : Algebra.IsAlgebraic (ZMod 2) (AdjoinRoot P) :=
    Algebra.IsAlgebraic.of_finite (ZMod 2) (AdjoinRoot P)
  have hex : ∃ y₀ : AdjoinRoot P, Algebra.trace (ZMod 2) (AdjoinRoot P) y₀ = 1 := by
    have h1 : (1 : AdjoinRoot P) ≠ 0 := one_ne_zero
    have htr := (traceForm_nondegenerate (ZMod 2) (AdjoinRoot P)).1 1
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    apply h1
    apply htr
    intro b
    rw [one_mul]
    exact zmod2_eq_zero_of_ne_one (Algebra.trace (ZMod 2) (AdjoinRoot P) b) (hf b)
  obtain ⟨y₀, hy₀⟩ := hex
  have hpsi_mul : ∀ (a x y : AdjoinRoot P), ψ a x * ψ a y = ψ a (x + y) := by
    intro a x y
    simp only [ψ]
    have ht : Algebra.trace (ZMod 2) (AdjoinRoot P) (a * (x + y)) =
        Algebra.trace (ZMod 2) (AdjoinRoot P) (a * x) +
          Algebra.trace (ZMod 2) (AdjoinRoot P) (a * y) := by
      rw [mul_add, map_add]
    rw [ht, ZMod.val_add, ← pow_add, neg_one_pow_mod_two]
  have horth : ∀ a b : AdjoinRoot P, ∑ x : AdjoinRoot P, ψ (a + b) x =
      if a = b then (Fintype.card (AdjoinRoot P) : ℤ) else 0 := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have h0 : ∀ x : AdjoinRoot P, ψ (a + a) x = 1 := by
        intro x
        simp only [ψ, add_self_eq_zero a, zero_mul, map_zero, ZMod.val_zero, pow_zero]
      simp_rw [h0]
      simp
    · rw [ite_eq_right hab]
      set c := a + b
      have hc : c ≠ 0 := fun h => hab ((add_eq_zero_iff_eq a b).mp h)
      have hsum : (∑ x : AdjoinRoot P, ψ c x) =
          ∑ y : AdjoinRoot P, (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) y).val := by
        refine Finset.sum_bij (fun (x : AdjoinRoot P) _ => c * x) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact mul_left_cancel₀ hc h
        · intro y _; refine ⟨c⁻¹ * y, Finset.mem_univ _, ?_⟩
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        · intro x _; rfl
      have hterm : ∀ y : AdjoinRoot P,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) (y + y₀)).val =
            -((-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) y).val) := by
        intro y
        have ht : Algebra.trace (ZMod 2) (AdjoinRoot P) (y + y₀) =
            Algebra.trace (ZMod 2) (AdjoinRoot P) y + 1 := by
          rw [map_add, hy₀]
        rw [ht]
        have hz : ∀ z : ZMod 2, (-1 : ℤ) ^ (z + 1).val = -((-1 : ℤ) ^ z.val) := by decide
        exact hz (Algebra.trace (ZMod 2) (AdjoinRoot P) y)
      have hzero : (∑ y : AdjoinRoot P,
          (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) y).val) = 0 := by
        have hsh : (∑ y : AdjoinRoot P,
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) (y + y₀)).val) =
            ∑ y : AdjoinRoot P,
              (-1 : ℤ) ^ (Algebra.trace (ZMod 2) (AdjoinRoot P) y).val := by
          refine Finset.sum_bij (fun (y : AdjoinRoot P) _ => y + y₀) ?_ ?_ ?_ ?_
          · intro y _; exact Finset.mem_univ _
          · intro y₁ _ y₂ _ h; exact add_right_cancel h
          · intro y _; refine ⟨y - y₀, Finset.mem_univ _, ?_⟩
            simp
          · intro y _; rfl
        simp_rw [hterm] at hsh
        rw [Finset.sum_neg_distrib] at hsh
        linarith
      rw [hsum, hzero]
  refine ⟨horth, fun f => ?_⟩
  have h1 : (∑ a : AdjoinRoot P, (∑ x : AdjoinRoot P, f x * ψ a x) ^ 2) =
      ∑ a : AdjoinRoot P, ∑ x : AdjoinRoot P, ∑ y : AdjoinRoot P, f x * f y * ψ a (x + y) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hpsi_mul]
    ring
  have h2 : (∑ a : AdjoinRoot P, ∑ x : AdjoinRoot P, ∑ y : AdjoinRoot P,
        f x * f y * ψ a (x + y)) =
      ∑ x : AdjoinRoot P, ∑ y : AdjoinRoot P, f x * f y * (∑ a : AdjoinRoot P, ψ a (x + y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
  have h3 : ∀ x y : AdjoinRoot P, (∑ a : AdjoinRoot P, ψ a (x + y)) =
      if x = y then (Fintype.card (AdjoinRoot P) : ℤ) else 0 := by
    intro x y
    have h := horth (x + y) 0
    rw [add_zero] at h
    have hsym : (∑ a : AdjoinRoot P, ψ a (x + y)) = ∑ a : AdjoinRoot P, ψ (x + y) a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [ψ]
      rw [mul_comm]
    rw [hsym]
    by_cases hxy : x = y
    · have h1 : x + y = 0 := (add_eq_zero_iff_eq x y).mpr hxy
      rw [ite_eq_left h1] at h
      rw [ite_eq_left hxy]
      exact h
    · have h1 : x + y ≠ 0 := fun hh => hxy ((add_eq_zero_iff_eq x y).mp hh)
      rw [ite_eq_right h1] at h
      rw [ite_eq_right hxy]
      exact h
  rw [h1, h2]
  simp_rw [h3]
  have h4 : ∀ x : AdjoinRoot P,
      (∑ y : AdjoinRoot P, f x * f y * (if x = y then (Fintype.card (AdjoinRoot P) : ℤ) else 0)) =
        f x * f x * (Fintype.card (AdjoinRoot P) : ℤ) := by
    intro x
    have h5 : ∀ y : AdjoinRoot P,
        f x * f y * (if x = y then (Fintype.card (AdjoinRoot P) : ℤ) else 0) =
          if x = y then f x * f y * (Fintype.card (AdjoinRoot P) : ℤ) else 0 := by
      intro y
      split_ifs <;> ring
    simp_rw [h5]
    simp
  simp_rw [h4]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-! ### Task 3: the sharp truncation threshold -/

/-- The truncation of a coefficient vector recovers that coefficient. -/
private lemma coeff_truncation {ts : ℕ} (d : Fin ts → ZMod 2) (i : Fin ts) :
    (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) = d i := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The truncation of a coefficient vector has degree at most `ts - 1`. -/
private lemma natDegree_truncation_le {ts : ℕ} (d : Fin ts → ZMod 2) :
    (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)).natDegree ≤ ts - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (a := d j) (n := (j : ℕ))) ?_
  omega

/-- The truncation map is additive. -/
private lemma truncation_add {ts : ℕ} (d d' : Fin ts → ZMod 2) :
    (∑ j : Fin ts, Polynomial.C ((d + d') j) * Polynomial.X ^ (j : ℕ)) =
      (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)) +
      (∑ j : Fin ts, Polynomial.C (d' j) * Polynomial.X ^ (j : ℕ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.add_apply, map_add, add_mul]

theorem F2tTruncationSharpThreshold :
    (∀ (ts : ℕ) (p β c u : Polynomial (ZMod 2)), ts ≤ p.natDegree →
      ∀ (e e' : Fin ts → ZMod 2),
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) →
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) →
        e = e') ∧
    (∀ (p : Polynomial (ZMod 2)), p.Monic → 1 ≤ p.natDegree →
      ∃ (e e' : Fin (p.natDegree + 1) → ZMod 2), e ≠ e' ∧
        p ∣ (∑ i : Fin (p.natDegree + 1), Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) ∧
        p ∣ (∑ i : Fin (p.natDegree + 1), Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ))) := by
  constructor
  · intro ts p β c u hts e e' he he'
    have hq : p ∣ (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) := by
      have h := dvd_sub he he'
      rwa [show (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
          (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) =
          (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
          (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) by ring] at h
    have hdeg : ((∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ))).natDegree ≤ ts - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (natDegree_truncation_le e) (natDegree_truncation_le e'))
    have hzero : (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) = 0 := by
      rcases Nat.eq_zero_or_pos ts with rfl | hpos
      · simp
      · by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hq hne
        omega
    funext i
    have hi := congr_arg (fun q : Polynomial (ZMod 2) => q.coeff (i : ℕ)) hzero
    simp only [Polynomial.coeff_sub, coeff_truncation, Polynomial.coeff_zero, sub_eq_zero] at hi
    exact hi
  · intro p hPm hd
    refine ⟨fun i => p.coeff (i : ℕ), 0, ?_, ?_, ?_⟩
    · intro hheq
      have htop : p.coeff p.natDegree = 1 := by
        rw [Polynomial.coeff_natDegree, hPm.leadingCoeff]
      have hmem : p.natDegree < p.natDegree + 1 := by omega
      have hval := congr_fun hheq ⟨p.natDegree, hmem⟩
      simp only [Pi.zero_apply] at hval
      rw [htop] at hval
      exact one_ne_zero hval
    · have hsum : (∑ i : Fin (p.natDegree + 1), Polynomial.C (p.coeff (i : ℕ)) *
          Polynomial.X ^ (i : ℕ)) = p := by
        rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
        exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
      rw [hsum]
    · simp

/-! ### Task 4: 16-vertex hypercube identities and the Frobenius quartic phase -/

/-- Two is zero in the polynomial ring over the field with two elements. -/
private lemma poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero

theorem F2tHypercubeQuarticAnnihilation :
    (∀ (R : Type) [CommRing R] (u b₁ b₂ b₃ b₄ : R),
      u ^ 3 - (u + b₁) ^ 3 - (u + b₂) ^ 3 - (u + b₃) ^ 3 - (u + b₄) ^ 3 +
      (u + b₁ + b₂) ^ 3 + (u + b₁ + b₃) ^ 3 + (u + b₁ + b₄) ^ 3 +
      (u + b₂ + b₃) ^ 3 + (u + b₂ + b₄) ^ 3 + (u + b₃ + b₄) ^ 3 -
      (u + b₁ + b₂ + b₃) ^ 3 - (u + b₁ + b₂ + b₄) ^ 3 - (u + b₁ + b₃ + b₄) ^ 3 -
      (u + b₂ + b₃ + b₄) ^ 3 + (u + b₁ + b₂ + b₃ + b₄) ^ 3 = 0) ∧
    (∀ (R : Type) [CommRing R] (u b₁ b₂ b₃ b₄ : R),
      u ^ 4 - (u + b₁) ^ 4 - (u + b₂) ^ 4 - (u + b₃) ^ 4 - (u + b₄) ^ 4 +
      (u + b₁ + b₂) ^ 4 + (u + b₁ + b₃) ^ 4 + (u + b₁ + b₄) ^ 4 +
      (u + b₂ + b₃) ^ 4 + (u + b₂ + b₄) ^ 4 + (u + b₃ + b₄) ^ 4 -
      (u + b₁ + b₂ + b₃) ^ 4 - (u + b₁ + b₂ + b₄) ^ 4 - (u + b₁ + b₃ + b₄) ^ 4 -
      (u + b₂ + b₃ + b₄) ^ 4 + (u + b₁ + b₂ + b₃ + b₄) ^ 4 = 24 * b₁ * b₂ * b₃ * b₄) ∧
    (∀ (u b₁ b₂ b₃ b₄ z : Polynomial (ZMod 2)),
      (u + z) ^ 3 + (u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₃ + z) ^ 3 + (u + b₄ + z) ^ 3 +
      (u + b₁ + b₂ + z) ^ 3 + (u + b₁ + b₃ + z) ^ 3 + (u + b₁ + b₄ + z) ^ 3 +
      (u + b₂ + b₃ + z) ^ 3 + (u + b₂ + b₄ + z) ^ 3 + (u + b₃ + b₄ + z) ^ 3 +
      (u + b₁ + b₂ + b₃ + z) ^ 3 + (u + b₁ + b₂ + b₄ + z) ^ 3 + (u + b₁ + b₃ + b₄ + z) ^ 3 +
      (u + b₂ + b₃ + b₄ + z) ^ 3 + (u + b₁ + b₂ + b₃ + b₄ + z) ^ 3 = 0) ∧
    (∀ (u b₁ b₂ b₃ b₄ z : Polynomial (ZMod 2)),
      (u + z) ^ 4 + (u + b₁ + z) ^ 4 + (u + b₂ + z) ^ 4 + (u + b₃ + z) ^ 4 + (u + b₄ + z) ^ 4 +
      (u + b₁ + b₂ + z) ^ 4 + (u + b₁ + b₃ + z) ^ 4 + (u + b₁ + b₄ + z) ^ 4 +
      (u + b₂ + b₃ + z) ^ 4 + (u + b₂ + b₄ + z) ^ 4 + (u + b₃ + b₄ + z) ^ 4 +
      (u + b₁ + b₂ + b₃ + z) ^ 4 + (u + b₁ + b₂ + b₄ + z) ^ 4 + (u + b₁ + b₃ + b₄ + z) ^ 4 +
      (u + b₂ + b₃ + b₄ + z) ^ 4 + (u + b₁ + b₂ + b₃ + b₄ + z) ^ 4 = 0) := by
  refine ⟨fun R _ u b₁ b₂ b₃ b₄ => by ring, fun R _ u b₁ b₂ b₃ b₄ => by ring, ?_, ?_⟩
  · intro u b₁ b₂ b₃ b₄ z
    have h : (u + z) ^ 3 + (u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₃ + z) ^ 3 +
        (u + b₄ + z) ^ 3 + (u + b₁ + b₂ + z) ^ 3 + (u + b₁ + b₃ + z) ^ 3 + (u + b₁ + b₄ + z) ^ 3 +
        (u + b₂ + b₃ + z) ^ 3 + (u + b₂ + b₄ + z) ^ 3 + (u + b₃ + b₄ + z) ^ 3 +
        (u + b₁ + b₂ + b₃ + z) ^ 3 + (u + b₁ + b₂ + b₄ + z) ^ 3 + (u + b₁ + b₃ + b₄ + z) ^ 3 +
        (u + b₂ + b₃ + b₄ + z) ^ 3 + (u + b₁ + b₂ + b₃ + b₄ + z) ^ 3 =
        2 * ((u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₃ + z) ^ 3 + (u + b₄ + z) ^ 3 +
          (u + b₁ + b₂ + b₃ + z) ^ 3 + (u + b₁ + b₂ + b₄ + z) ^ 3 + (u + b₁ + b₃ + b₄ + z) ^ 3 +
          (u + b₂ + b₃ + b₄ + z) ^ 3) := by ring
    rw [h, poly_two_eq_zero, zero_mul]
  · intro u b₁ b₂ b₃ b₄ z
    have h : (u + z) ^ 4 + (u + b₁ + z) ^ 4 + (u + b₂ + z) ^ 4 + (u + b₃ + z) ^ 4 +
        (u + b₄ + z) ^ 4 + (u + b₁ + b₂ + z) ^ 4 + (u + b₁ + b₃ + z) ^ 4 + (u + b₁ + b₄ + z) ^ 4 +
        (u + b₂ + b₃ + z) ^ 4 + (u + b₂ + b₄ + z) ^ 4 + (u + b₃ + b₄ + z) ^ 4 +
        (u + b₁ + b₂ + b₃ + z) ^ 4 + (u + b₁ + b₂ + b₄ + z) ^ 4 + (u + b₁ + b₃ + b₄ + z) ^ 4 +
        (u + b₂ + b₃ + b₄ + z) ^ 4 + (u + b₁ + b₂ + b₃ + b₄ + z) ^ 4 =
        2 * (12 * b₁ * b₂ * b₃ * b₄ + (u + b₁ + z) ^ 4 + (u + b₂ + z) ^ 4 + (u + b₃ + z) ^ 4 +
          (u + b₄ + z) ^ 4 + (u + b₁ + b₂ + b₃ + z) ^ 4 + (u + b₁ + b₂ + b₄ + z) ^ 4 +
          (u + b₁ + b₃ + b₄ + z) ^ 4 + (u + b₂ + b₃ + b₄ + z) ^ 4) := by ring
    rw [h, poly_two_eq_zero, zero_mul]

/-! ### Task 5: double Frobenius and the second Hasse derivative collapse -/

/-- Squaring is additive over the field with two elements. -/
private lemma char2_add_sq (x y : Polynomial (ZMod 2)) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  rw [sq, sq, sq, CharTwo.add_mul_self]

/-- The second Hasse derivative of a product, expanded over the antidiagonal of two. -/
private lemma hasse2_mul (f g : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (f * g) =
      f * Polynomial.hasseDeriv 2 g + Polynomial.derivative f * Polynomial.derivative g +
        Polynomial.hasseDeriv 2 f * g := by
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
  rw [Polynomial.hasseDeriv_zero' f, Polynomial.hasseDeriv_zero' g,
    Polynomial.hasseDeriv_one' f, Polynomial.hasseDeriv_one' g]

/-- In characteristic two the second Hasse derivative of a square is the square of the
derivative. -/
private lemma hasse2_sq (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (p ^ 2) = (Polynomial.derivative p) ^ 2 := by
  rw [sq, hasse2_mul]
  have h : p * Polynomial.hasseDeriv 2 p + Polynomial.derivative p * Polynomial.derivative p +
      Polynomial.hasseDeriv 2 p * p =
      2 * (p * Polynomial.hasseDeriv 2 p) + (Polynomial.derivative p) ^ 2 := by ring
  rw [h, poly_two_eq_zero, zero_mul, zero_add]

/-- The derivative of a square vanishes in characteristic two. -/
private lemma derivative_sq_eq_zero (p : Polynomial (ZMod 2)) :
    Polynomial.derivative (p ^ 2) = 0 := by
  rw [sq, Polynomial.derivative_mul]
  have h : Polynomial.derivative p * p + p * Polynomial.derivative p =
      2 * (p * Polynomial.derivative p) := by ring
  rw [h, poly_two_eq_zero, zero_mul]

/-- The derivative of a fourth power vanishes in characteristic two. -/
private lemma derivative_pow_four_eq_zero (p : Polynomial (ZMod 2)) :
    Polynomial.derivative (p ^ 4) = 0 := by
  have h4 : p ^ 4 = (p ^ 2) ^ 2 := by ring
  rw [h4, derivative_sq_eq_zero]

/-- The second Hasse derivative of a fourth power vanishes in characteristic two. -/
private lemma hasse2_pow_four (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (p ^ 4) = 0 := by
  have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
  rw [h4, hasse2_mul, hasse2_sq, derivative_sq_eq_zero, mul_zero, add_zero]
  have h : p ^ 2 * (Polynomial.derivative p) ^ 2 + (Polynomial.derivative p) ^ 2 * p ^ 2 =
      2 * (p ^ 2 * (Polynomial.derivative p) ^ 2) := by ring
  rw [h, poly_two_eq_zero, zero_mul]

/-- The second Hasse derivative of the variable is zero. -/
private lemma hasse2_X : Polynomial.hasseDeriv 2 (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.monomial 1 1 :=
    Polynomial.monomial_one_one_eq_X.symm
  rw [hX, Polynomial.hasseDeriv_monomial]
  simp

/-- The second Hasse derivative of the square of the variable is one. -/
private lemma hasse2_X_sq :
    Polynomial.hasseDeriv 2 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 1 := by
  have hX1 : Polynomial.derivative (Polynomial.X : Polynomial (ZMod 2)) = 1 :=
    Polynomial.derivative_X
  rw [sq, hasse2_mul, hasse2_X, hX1]
  ring

theorem F2tDoubleFrobeniusHasseCollapse :
    (∀ (a b : Polynomial (ZMod 2)), (a + b) ^ 4 = a ^ 4 + b ^ 4) ∧
    (∀ (s v u : Polynomial (ZMod 2)),
      Polynomial.derivative (s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) = v ^ 2) ∧
    (∀ (s v u : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv 2 (s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) =
        u ^ 4 + Polynomial.X * (Polynomial.derivative v) ^ 2) ∧
    (∀ (F : Polynomial (ZMod 2)),
      (Polynomial.hasseDeriv 2 F).natDegree ≤ F.natDegree - 2) := by
  refine ⟨?_, ?_, ?_, fun F => Polynomial.natDegree_hasseDeriv_le F 2⟩
  · intro a b
    calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
      _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [char2_add_sq]
      _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by rw [char2_add_sq]
      _ = a ^ 4 + b ^ 4 := by ring
  · intro s v u
    have h2 : Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 0 :=
      derivative_sq_eq_zero Polynomial.X
    rw [Polynomial.derivative_add, Polynomial.derivative_add, derivative_pow_four_eq_zero s,
      Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      derivative_sq_eq_zero, mul_zero, add_zero, derivative_pow_four_eq_zero u, mul_zero, add_zero,
      h2, zero_mul, add_zero, zero_add]
  · intro s v u
    have hX1 : Polynomial.derivative (Polynomial.X : Polynomial (ZMod 2)) = 1 :=
      Polynomial.derivative_X
    have h2 : Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 0 :=
      derivative_sq_eq_zero Polynomial.X
    rw [map_add, map_add, hasse2_pow_four s, zero_add, hasse2_mul, hasse2_sq, hasse2_X, hX1,
      derivative_sq_eq_zero v, hasse2_mul, hasse2_X_sq, h2, derivative_pow_four_eq_zero u,
      hasse2_pow_four u]
    ring

/-! ### Task 6: the multi-shift coprime CRT splitting bound in the box -/

/-- The truncation map is subtractive. -/
private lemma truncation_sub {ts : ℕ} (d d' : Fin ts → ZMod 2) :
    (∑ j : Fin ts, Polynomial.C ((d - d') j) * Polynomial.X ^ (j : ℕ)) =
      (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)) -
      (∑ j : Fin ts, Polynomial.C (d' j) * Polynomial.X ^ (j : ℕ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.sub_apply, map_sub, sub_mul]

theorem F2tCrtSplittingBoxBound :
    ∀ (t r : ℕ) (M : Fin r → Polynomial (ZMod 2)) (c : Fin r → Polynomial (ZMod 2)),
      (∀ i j : Fin r, i ≠ j → IsCoprime (M i) (M j)) →
      (∀ i : Fin r, (M i).Monic) →
      (@Finset.filter (Fin t → ZMod 2)
        (fun e : Fin t → ZMod 2 =>
          ∀ i : Fin r, M i ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
        (Classical.decPred _) Finset.univ).card
        ≤ 2 ^ (t - ∑ i : Fin r, (M i).natDegree) + 1 := by
  intro t r M c hcop hmon
  set P : (Fin t → ZMod 2) → Polynomial (ZMod 2) := fun e =>
    ∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)
  set Q : Polynomial (ZMod 2) := ∏ i : Fin r, M i
  set S : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
    (fun e : Fin t → ZMod 2 => ∀ i : Fin r, M i ∣ P e - c i)
    (Classical.decPred _) Finset.univ
  set K : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
    (fun e : Fin t → ZMod 2 => Q ∣ P e) (Classical.decPred _) Finset.univ
  have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hmon i)
  have hQdeg : Q.natDegree = ∑ i : Fin r, (M i).natDegree :=
    Polynomial.natDegree_prod_of_monic Finset.univ M (fun i _ => hmon i)
  have hmain : (@Finset.filter (Fin t → ZMod 2)
      (fun e : Fin t → ZMod 2 => ∀ i : Fin r, M i ∣ P e - c i)
      (Classical.decPred _) Finset.univ).card ≤
      2 ^ (t - ∑ i : Fin r, (M i).natDegree) + 1 := by
    change S.card ≤ 2 ^ (t - ∑ i : Fin r, (M i).natDegree) + 1
    have hSfilter : ∀ e : Fin t → ZMod 2, e ∈ S → ∀ i : Fin r, M i ∣ P e - c i := by
      intro e he i
      have hmem : e ∈ Finset.univ ∧ ∀ j : Fin r, M j ∣ P e - c j :=
        (@Finset.mem_filter (Fin t → ZMod 2)
          (fun e : Fin t → ZMod 2 => ∀ i : Fin r, M i ∣ P e - c i)
          (Classical.decPred _) Finset.univ e).mp he
      exact hmem.2 i
    have hKfilter : ∀ e : Fin t → ZMod 2, e ∈ K → Q ∣ P e := by
      intro e he
      have hmem : e ∈ Finset.univ ∧ Q ∣ P e :=
        (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => Q ∣ P e)
          (Classical.decPred _) Finset.univ e).mp he
      exact hmem.2
    by_cases hS : S.Nonempty
    · obtain ⟨e₀, he₀⟩ := hS
      have hmemK : ∀ e : Fin t → ZMod 2, e ∈ S → Q ∣ P (e - e₀) := by
        intro e he
        refine Finset.prod_dvd_of_coprime (t := Finset.univ) (s := M)
          (fun i _ j _ hij => hcop i j hij) (fun i _ => ?_)
        have h1 : M i ∣ P e - c i := hSfilter e he i
        have h2 : M i ∣ P e₀ - c i := hSfilter e₀ he₀ i
        have h3 : M i ∣ (P e - c i) - (P e₀ - c i) := dvd_sub h1 h2
        have h4 : (P e - c i) - (P e₀ - c i) = P (e - e₀) := by
          simp only [P, truncation_sub]
          ring
        rwa [h4] at h3
      have hcard1 : S.card ≤ K.card := by
        refine Finset.card_le_card_of_injOn (fun e => e - e₀) ?_ ?_
        · intro e he
          exact (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => Q ∣ P e)
            (Classical.decPred _) Finset.univ (e - e₀)).mpr ⟨Finset.mem_univ _, hmemK e he⟩
        · intro e₁ _ e₂ _ h; exact sub_left_inj.mp h
      by_cases htd : t ≤ Q.natDegree
      · have hK1 : K.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro e₁ he₁ e₂ he₂
          have hq1 : Q ∣ P e₁ := hKfilter e₁ he₁
          have hq2 : Q ∣ P e₂ := hKfilter e₂ he₂
          have hq : Q ∣ P (e₁ - e₂) := by
            have h3 : Q ∣ P e₁ - P e₂ := dvd_sub hq1 hq2
            have h4 : P e₁ - P e₂ = P (e₁ - e₂) := by
              simp only [P, truncation_sub]
            rwa [h4] at h3
          have hdeg : (P (e₁ - e₂)).natDegree ≤ t - 1 := natDegree_truncation_le (e₁ - e₂)
          have hz : P (e₁ - e₂) = 0 := by
            rcases Nat.eq_zero_or_pos t with rfl | htpos
            · simp [P]
            · by_contra hne
              have hle := Polynomial.natDegree_le_of_dvd hq hne
              omega
          funext j
          have hj := congr_arg (fun q : Polynomial (ZMod 2) => q.coeff (j : ℕ)) hz
          simp only [P, coeff_truncation, Polynomial.coeff_zero] at hj
          exact sub_eq_zero.mp hj
        exact le_trans hcard1 (le_trans hK1
          (Nat.le_add_left 1 (2 ^ (t - ∑ i : Fin r, (M i).natDegree))))
      · have hK2 : K.card ≤ 2 ^ (t - Q.natDegree) := by
          have hinj : K.card ≤
              (Finset.univ : Finset (Fin (t - Q.natDegree) → ZMod 2)).card := by
            refine Finset.card_le_card_of_injOn
              (fun e => fun i : Fin (t - Q.natDegree) => (P e /ₘ Q).coeff (i : ℕ)) ?_ ?_
            · intro e _; exact Finset.mem_univ _
            · intro e₁ he₁ e₂ he₂ h
              have hdeg1 : (P e₁ /ₘ Q).natDegree < t - Q.natDegree := by
                rw [Polynomial.natDegree_divByMonic _ hQmonic]
                have h1 : (P e₁).natDegree ≤ t - 1 := natDegree_truncation_le e₁
                omega
              have hdeg2 : (P e₂ /ₘ Q).natDegree < t - Q.natDegree := by
                rw [Polynomial.natDegree_divByMonic _ hQmonic]
                have h2 : (P e₂).natDegree ≤ t - 1 := natDegree_truncation_le e₂
                omega
              have heq : P e₁ /ₘ Q = P e₂ /ₘ Q := by
                ext n
                by_cases hn : n < t - Q.natDegree
                · have hn' := congr_fun h ⟨n, hn⟩
                  simpa using hn'
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
              have hPe1 : Q * (P e₁ /ₘ Q) = P e₁ := by
                have hmod : P e₁ %ₘ Q = 0 :=
                  (Polynomial.modByMonic_eq_zero_iff_dvd hQmonic).mpr (hKfilter e₁ he₁)
                have hdiv := Polynomial.modByMonic_add_div (P e₁) Q
                rw [hmod, zero_add] at hdiv
                exact hdiv
              have hPe2 : Q * (P e₂ /ₘ Q) = P e₂ := by
                have hmod : P e₂ %ₘ Q = 0 :=
                  (Polynomial.modByMonic_eq_zero_iff_dvd hQmonic).mpr (hKfilter e₂ he₂)
                have hdiv := Polynomial.modByMonic_add_div (P e₂) Q
                rw [hmod, zero_add] at hdiv
                exact hdiv
              have hP : P e₁ = P e₂ := by rw [← hPe1, ← hPe2, heq]
              funext j
              have hj := congr_arg (fun q : Polynomial (ZMod 2) => q.coeff (j : ℕ)) hP
              simp only [P, coeff_truncation] at hj
              exact hj
          have hcard : (Finset.univ : Finset (Fin (t - Q.natDegree) → ZMod 2)).card =
              2 ^ (t - Q.natDegree) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
          rwa [hcard] at hinj
        rw [hQdeg] at hK2
        exact le_trans hcard1 (le_trans hK2
          (Nat.le_succ (2 ^ (t - ∑ i : Fin r, (M i).natDegree))))
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      rw [hS, Finset.card_empty]
      exact Nat.zero_le _
  exact hmain

end Conjectures.Goldbach
