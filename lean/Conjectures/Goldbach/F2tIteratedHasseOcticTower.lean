import Mathlib

namespace Conjectures.Goldbach

/-!
# Wave 150-B: 2^s-hypercube threshold, composite CRT Parseval, box Cauchy-Schwarz,
# iterated Hasse collapse, normalized Chowla audit and multi-shift variance

Six machine-checked statements, each with a complete proof and no placeholder.

1. `F2tHypercubeTwoPowThreshold`: the characteristic-two 2^s-vertex hypercube threshold.
2. `F2tCompositeCrtParseval`: the composite squarefree CRT Parseval and Plancherel identities.
3. `F2tGowersBoxCauchySchwarz`: the U^2 and U^3 box identities and positivity over F_2-boxes.
4. `F2tIteratedHasseOcticTower`: the iterated Frobenius and Hasse derivative power collapse.
5. `F2tChowlaNormalizedCorrelationAudit`: the 2^d-normalized correlation audit.
6. `F2tMultiShiftBadFibreVariance`: the multi-shift bad-fibre union bound and second moment.
-/

/-! ### Task 1: the characteristic-two 2^s-hypercube threshold -/

/-- A product of powers of two is the power of the sum of the exponents. -/
private lemma prod_pow_two_pow {R : Type} [CommMonoid R] (x : R) (J : Finset ℕ) :
    ∏ j ∈ J, x ^ (2 ^ j) = x ^ (∑ j ∈ J, 2 ^ j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- The sum of the first `s` powers of two. -/
private lemma sum_range_two_pow_eq (s : ℕ) : ∑ j ∈ Finset.range s, 2 ^ j = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    omega

/-- The binary expansion of a natural number at most `2 ^ s - 2` uses fewer than `s` bits. -/
private lemma exists_bits (s : ℕ) (hs : 1 ≤ s) (k : ℕ) (hk : k ≤ 2 ^ s - 2) :
    ∃ J : Finset ℕ, J ⊆ Finset.range s ∧ k = ∑ j ∈ J, 2 ^ j ∧ J.card < s := by
  induction s generalizing k with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs'
    · have hk0 : k = 0 := by omega
      refine ⟨∅, Finset.empty_subset _, by simp [hk0], by simp⟩
    · by_cases h1 : k ≤ 2 ^ s - 2
      · obtain ⟨J, hJ, hsum, hcard⟩ := ih hs' k h1
        exact ⟨J, Finset.Subset.trans hJ (Finset.range_mono (Nat.le_succ s)), hsum,
          by omega⟩
      · by_cases h2 : k = 2 ^ s - 1
        · refine ⟨Finset.range s, Finset.range_mono (Nat.le_succ s), ?_, ?_⟩
          · rw [h2, sum_range_two_pow_eq]
          · rw [Finset.card_range]; omega
        · obtain ⟨J, hJ, hsum, hcard⟩ := ih hs' (k - 2 ^ s) (by omega : k - 2 ^ s ≤ 2 ^ s - 2)
          have hk' : k = 2 ^ s + (k - 2 ^ s) := by omega
          have hnotmem : s ∉ J := by
            intro hmem
            have := Finset.mem_range.mp (hJ hmem)
            omega
          refine ⟨insert s J, ?_, ?_, ?_⟩
          · rw [Finset.insert_subset_iff]
            exact ⟨Finset.mem_range.mpr (Nat.lt_succ_self s),
              Finset.Subset.trans hJ (Finset.range_mono (Nat.le_succ s))⟩
          · rw [Finset.sum_insert hnotmem, hk', hsum]
          · rw [Finset.card_insert_of_notMem hnotmem]; omega

/-- The Frobenius power of a finite sum over the field with two elements. -/
private lemma pow_two_pow_sum {R : Type} [CommRing R] [CharP R 2] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ S, f i) ^ (2 ^ m) = ∑ i ∈ S, (f i) ^ (2 ^ m) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- Expanding a product of sums over a finite index type. -/
private lemma prod_sum_expand {R : Type} [CommSemiring R] {s m : ℕ}
    (c : Fin m → Fin s → R) (ε : Fin s → Bool) :
    ∏ j : Fin m, (∑ i : Fin s, if ε i then c j i else 0) =
      ∑ φ : Fin m → Fin s, ∏ j : Fin m, (if ε (φ j) then c j (φ j) else 0) :=
  Fintype.prod_sum (fun j (i : Fin s) => if ε i then c j i else 0)

/-- The 2^s-vertex sum of a product supported on fewer than `s` coordinates vanishes. -/
private lemma cube_sum_eq_zero {R : Type} [CommRing R] [CharP R 2] {s m : ℕ}
    (hm : m < s) (φ : Fin m → Fin s) (d : Fin m → R) :
    ∑ ε : Fin s → Bool, ∏ j : Fin m, (if ε (φ j) then d j else 0) = 0 := by
  have hnot : ¬ Function.Surjective φ := by
    intro hsurj
    have hcard := Fintype.card_le_of_surjective φ hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  have hex : ∃ i₀ : Fin s, i₀ ∉ Set.range φ := by
    by_contra hall
    exact hnot (fun i => not_not.mp (not_exists.mp hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  set g : Fin s → Bool → R := fun i b =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin m => φ j = i), (if b then d j else 0)
  have hprod : ∀ ε : Fin s → Bool,
      ∏ j : Fin m, (if ε (φ j) then d j else 0) = ∏ i : Fin s, g i (ε i) := by
    intro ε
    have hf := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _)
      (fun j => if ε (φ j) then d j else 0)
    rw [← hf]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsum : (∑ ε : Fin s → Bool, ∏ j : Fin m, (if ε (φ j) then d j else 0)) =
      ∏ i : Fin s, ∑ b : Bool, g i b := by
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
  rw [hsum]
  have hfactor : (∑ b : Bool, g i₀ b) = 0 := by
    have hempty : Finset.univ.filter (fun j : Fin m => φ j = i₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hi₀ ⟨j, h⟩
    have hg : g i₀ = fun _ => 1 := by
      funext b
      simp [g, hempty]
    rw [hg, Fintype.sum_bool]
    exact CharTwo.add_self_eq_zero 1
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hfactor

theorem F2tHypercubeTwoPowThreshold :
    (∀ (s : ℕ), 1 ≤ s → ∀ (R : Type) [CommRing R] [CharP R 2] (u : R) (b : Fin s → R) (d : ℕ),
      d ≤ 2 ^ s - 2 →
      ∑ ε : Fin s → Bool, (u + ∑ i : Fin s, if ε i then b i else 0) ^ d = 0) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] (u b₀ b₁ : R),
      u ^ 3 + (u + b₀) ^ 3 + (u + b₁) ^ 3 + (u + b₀ + b₁) ^ 3 = b₀ * b₁ * (b₀ + b₁)) ∧
    (∃ (u b₀ b₁ : Polynomial (ZMod 2)),
      u ^ 3 + (u + b₀) ^ 3 + (u + b₁) ^ 3 + (u + b₀ + b₁) ^ 3 ≠ 0) := by
  have hs2 : ∀ (R : Type) [CommRing R] [CharP R 2] (u b₀ b₁ : R),
      u ^ 3 + (u + b₀) ^ 3 + (u + b₁) ^ 3 + (u + b₀ + b₁) ^ 3 = b₀ * b₁ * (b₀ + b₁) := by
    intro R _ _ u b₀ b₁
    have h : u ^ 3 + (u + b₀) ^ 3 + (u + b₁) ^ 3 + (u + b₀ + b₁) ^ 3 =
        b₀ * b₁ * (b₀ + b₁) + 2 * (2 * u ^ 3 + 3 * u ^ 2 * (b₀ + b₁) +
          3 * u * (b₀ ^ 2 + b₁ ^ 2 + b₀ * b₁) + b₀ ^ 3 + b₁ ^ 3 + b₀ ^ 2 * b₁ + b₀ * b₁ ^ 2) := by
      ring
    rw [h, CharTwo.two_eq_zero, zero_mul, add_zero]
  refine ⟨?_, hs2, ?_⟩
  · intro s hs R _ _ u b d hd
    have hcore : ∀ k : ℕ, k ≤ d →
        ∑ ε : Fin s → Bool, (∑ i : Fin s, if ε i then b i else 0) ^ k = 0 := by
      intro k hk
      obtain ⟨J, _, hJ, hcard⟩ := exists_bits s hs k (le_trans hk hd)
      set c : ℕ → Fin s → R := fun j i => (b i) ^ (2 ^ j)
      have hstep : ∀ ε : Fin s → Bool,
          (∑ i : Fin s, if ε i then b i else 0) ^ k =
            ∏ j ∈ J, (∑ i : Fin s, if ε i then c j i else 0) := by
        intro ε
        rw [hJ, ← prod_pow_two_pow]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [pow_two_pow_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [c]
      have hreindex : ∀ ε : Fin s → Bool,
          ∏ j ∈ J, (∑ i : Fin s, if ε i then c j i else 0) =
            ∏ j : Fin J.card,
              (∑ i : Fin s, if ε i then c ((Finset.equivFin J).symm j) i else 0) := by
        intro ε
        rw [← Finset.prod_coe_sort]
        exact Fintype.prod_equiv (Finset.equivFin J) _ _ (fun j => by simp)
      simp_rw [hstep, hreindex, prod_sum_expand]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun φ _ => ?_
      exact cube_sum_eq_zero hcard φ (fun j => c ((Finset.equivFin J).symm j) (φ j))
    have hexp : ∑ ε : Fin s → Bool, (u + ∑ i : Fin s, if ε i then b i else 0) ^ d =
        ∑ k ∈ Finset.range (d + 1), (d.choose k) * u ^ (d - k) *
          ∑ ε : Fin s → Bool, (∑ i : Fin s, if ε i then b i else 0) ^ k := by
      have h1 : ∀ ε : Fin s → Bool, (u + ∑ i : Fin s, if ε i then b i else 0) ^ d =
          ∑ k ∈ Finset.range (d + 1), (d.choose k) * u ^ (d - k) *
            (∑ i : Fin s, if ε i then b i else 0) ^ k := by
        intro ε
        rw [add_comm u, add_pow]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    rw [hexp]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ d := by simp at hk; omega
    rw [hcore k hk']
    ring
  · refine ⟨0, Polynomial.X, Polynomial.X ^ 2, ?_⟩
    have h := hs2 (Polynomial (ZMod 2)) 0 Polynomial.X (Polynomial.X ^ 2)
    rw [h]
    intro hzero
    have hfac : (Polynomial.X : Polynomial (ZMod 2)) * Polynomial.X ^ 2 *
        (Polynomial.X + Polynomial.X ^ 2) =
        Polynomial.X ^ 4 * (1 + Polynomial.X) := by ring
    rw [hfac] at hzero
    have h1 : (Polynomial.X : Polynomial (ZMod 2)) ^ 4 ≠ 0 :=
      pow_ne_zero 4 Polynomial.X_ne_zero
    have h2 : (1 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := by
      intro hc
      have hco := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) hc
      simp at hco
    exact mul_ne_zero h1 h2 hzero

/-! ### Task 2: the composite squarefree CRT Parseval identity -/

theorem F2tCompositeCrtParseval :
    (∀ (r : ℕ) (A : Fin r → Type) [∀ i, CommRing (A i)] [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (ψ : ∀ i, A i → A i → ℤ),
      (∀ i (a x y : A i), ψ i a (x + y) = ψ i a x * ψ i a y) →
      (∀ i (a b : A i), ∑ x : A i, ψ i x (a + b) =
        if a = b then (Fintype.card (A i) : ℤ) else 0) →
      ∀ (a b : ∀ i, A i),
        ∑ x : ∀ i, A i, ∏ i, ψ i (x i) (a i + b i) =
          ∏ i, (if a i = b i then (Fintype.card (A i) : ℤ) else 0)) ∧
    (∀ (r : ℕ) (A : Fin r → Type) [∀ i, CommRing (A i)] [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (ψ : ∀ i, A i → A i → ℤ),
      (∀ i (a x y : A i), ψ i a (x + y) = ψ i a x * ψ i a y) →
      (∀ i (a b : A i), ∑ x : A i, ψ i x (a + b) =
        if a = b then (Fintype.card (A i) : ℤ) else 0) →
      ∀ (f : (∀ i, A i) → ℤ),
        ∑ a : ∀ i, A i, (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
          (∏ i, (Fintype.card (A i) : ℤ)) * ∑ x : ∀ i, A i, f x ^ 2) := by
  have horth : ∀ (r : ℕ) (A : Fin r → Type) [∀ i, CommRing (A i)] [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (ψ : ∀ i, A i → A i → ℤ),
      (∀ i (a b : A i), ∑ x : A i, ψ i x (a + b) =
        if a = b then (Fintype.card (A i) : ℤ) else 0) →
      ∀ (a b : ∀ i, A i),
        ∑ x : ∀ i, A i, ∏ i, ψ i (x i) (a i + b i) =
          ∏ i, (if a i = b i then (Fintype.card (A i) : ℤ) else 0) := by
    intro r A _ _ _ ψ h a b
    rw [← Fintype.prod_sum (fun i (x : A i) => ψ i x (a i + b i))]
    refine Finset.prod_congr rfl fun i _ => h i (a i) (b i)
  refine ⟨fun r A _ _ _ ψ _ h a b => horth r A ψ h a b, ?_⟩
  intro r A _ _ _ ψ hmul h f
  have hsq : ∀ a : ∀ i, A i,
      (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
        ∑ x : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hpp : (∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i)) =
        ∏ i, ψ i (a i) (x i + y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (hmul i (a i) (x i) (y i)).symm
    calc f x * (∏ i, ψ i (a i) (x i)) * (f y * ∏ i, ψ i (a i) (y i))
        = f x * f y * ((∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i))) := by ring
      _ = f x * f y * ∏ i, ψ i (a i) (x i + y i) := by rw [hpp]
  have hinner : ∀ x : ∀ i, A i,
      (∑ a : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
        f x * f x * ∏ i, (Fintype.card (A i) : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hstep : ∀ y : ∀ i, A i,
        (∑ a : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
          f x * f y * ∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0) := by
      intro y
      rw [← Finset.mul_sum, horth r A ψ h x y]
    simp_rw [hstep]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall
        exact hyx (funext fun i => (not_not.mp (not_exists.mp hall i)).symm)
      have hz : (∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-! ### Task 3: Gowers box Cauchy-Schwarz over the F_2-box -/

theorem F2tGowersBoxCauchySchwarz :
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      ∑ x : Fin t → ZMod 2, ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) =
      ∑ h : Fin t → ZMod 2, (∑ x : Fin t → ZMod 2, f x * f (x + h)) ^ 2) ∧
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      0 ≤ ∑ x : Fin t → ZMod 2, ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ∧
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      ∑ x : Fin t → ZMod 2, ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        ∑ h₃ : Fin t → ZMod 2,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) * f (x + h₃) * f (x + h₁ + h₃) *
          f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        (∑ x : Fin t → ZMod 2, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ^ 2) ∧
    (∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      0 ≤ ∑ x : Fin t → ZMod 2, ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        ∑ h₃ : Fin t → ZMod 2,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) * f (x + h₃) * f (x + h₁ + h₃) *
          f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) := by
  have hu2 : ∀ (t : ℕ) (g : (Fin t → ZMod 2) → ℝ),
      ∑ x : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2, ∑ h₃ : Fin t → ZMod 2,
        g x * g (x + h₂) * g (x + h₃) * g (x + h₂ + h₃) =
      ∑ h : Fin t → ZMod 2, (∑ x : Fin t → ZMod 2, g x * g (x + h)) ^ 2 := by
    intro t g
    have hR : (∑ h : Fin t → ZMod 2, (∑ x : Fin t → ZMod 2, g x * g (x + h)) ^ 2) =
        ∑ h : Fin t → ZMod 2, ∑ x : Fin t → ZMod 2, ∑ y : Fin t → ZMod 2,
          g x * g (x + h) * g y * g (y + h) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hR]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_bij (fun h₃ _ => x + h₃) ?_ ?_ ?_ ?_
    · intro h₃ _; exact Finset.mem_univ _
    · intro h₁ _ h₂ _ hy; exact add_left_cancel hy
    · intro y _; refine ⟨y - x, Finset.mem_univ _, by ring⟩
    · intro h₃ _
      have hcomm : x + h + h₃ = x + h₃ + h := by ring
      rw [hcomm]
  have hu3 : ∀ (t : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      ∑ x : Fin t → ZMod 2, ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        ∑ h₃ : Fin t → ZMod 2,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) * f (x + h₃) * f (x + h₁ + h₃) *
          f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ h₁ : Fin t → ZMod 2, ∑ h₂ : Fin t → ZMod 2,
        (∑ x : Fin t → ZMod 2, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) ^ 2 := by
    intro t f
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    have hg : ∀ (x h₂ h₃ : Fin t → ZMod 2),
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) * f (x + h₃) * f (x + h₁ + h₃) *
          f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
        (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) * (f (x + h₃) * f (x + h₃ + h₁)) *
          (f (x + h₂ + h₃) * f (x + h₂ + h₃ + h₁)) := by
      intro x h₂ h₃
      have hc1 : x + h₁ + h₂ = x + h₂ + h₁ := by ring
      have hc2 : x + h₁ + h₃ = x + h₃ + h₁ := by ring
      have hc3 : x + h₁ + h₂ + h₃ = x + h₂ + h₃ + h₁ := by ring
      rw [hc3, hc1, hc2]
      ring
    simp_rw [hg]
    rw [hu2 t (fun y => f y * f (y + h₁))]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc1 : x + h₁ + h₂ = x + h₂ + h₁ := by ring
    rw [hc1]
    ring
  refine ⟨hu2, ?_, hu3, ?_⟩
  · intro t f
    rw [hu2 t f]
    exact Finset.sum_nonneg fun h _ => sq_nonneg _
  · intro t f
    rw [hu3 t f]
    exact Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₂ _ => sq_nonneg _

/-! ### Task 4: iterated Frobenius and Hasse derivative power collapse -/

/-- Two is zero in the polynomial ring over the field with two elements. -/
private lemma poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero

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

/-- The derivative of an eighth power vanishes in characteristic two. -/
private lemma derivative_pow_eight_eq_zero (p : Polynomial (ZMod 2)) :
    Polynomial.derivative (p ^ 8) = 0 := by
  have h8 : p ^ 8 = (p ^ 4) ^ 2 := by ring
  rw [h8, derivative_sq_eq_zero]

/-- The second Hasse derivative of a product, expanded over the antidiagonal of two. -/
private lemma hasse2_mul (f g : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (f * g) =
      f * Polynomial.hasseDeriv 2 g + Polynomial.derivative f * Polynomial.derivative g +
        Polynomial.hasseDeriv 2 f * g := by
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
  rw [Polynomial.hasseDeriv_zero' f, Polynomial.hasseDeriv_zero' g,
    Polynomial.hasseDeriv_one' f, Polynomial.hasseDeriv_one' g]

/-- The third Hasse derivative of a product, expanded over the antidiagonal of three. -/
private lemma hasse3_mul (f g : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 3 (f * g) =
      f * Polynomial.hasseDeriv 3 g + Polynomial.derivative f * Polynomial.hasseDeriv 2 g +
        Polynomial.hasseDeriv 2 f * Polynomial.derivative g + Polynomial.hasseDeriv 3 f * g := by
  rw [Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
  rw [Polynomial.hasseDeriv_zero' f, Polynomial.hasseDeriv_zero' g,
    Polynomial.hasseDeriv_one' f, Polynomial.hasseDeriv_one' g]

/-- The fourth Hasse derivative of a product, expanded over the antidiagonal of four. -/
private lemma hasse4_mul (f g : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 4 (f * g) =
      f * Polynomial.hasseDeriv 4 g + Polynomial.derivative f * Polynomial.hasseDeriv 3 g +
        Polynomial.hasseDeriv 2 f * Polynomial.hasseDeriv 2 g +
        Polynomial.hasseDeriv 3 f * Polynomial.derivative g + Polynomial.hasseDeriv 4 f * g := by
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

/-- The second Hasse derivative of a fourth power vanishes in characteristic two. -/
private lemma hasse2_pow_four (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (p ^ 4) = 0 := by
  have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
  rw [h4, hasse2_mul, hasse2_sq, derivative_sq_eq_zero, mul_zero, add_zero]
  have h : p ^ 2 * (Polynomial.derivative p) ^ 2 + (Polynomial.derivative p) ^ 2 * p ^ 2 =
      2 * (p ^ 2 * (Polynomial.derivative p) ^ 2) := by ring
  rw [h, poly_two_eq_zero, zero_mul]

/-- The third Hasse derivative of a square vanishes in characteristic two. -/
private lemma hasse3_sq (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 3 (p ^ 2) = 0 := by
  rw [sq, hasse3_mul]
  have h : p * Polynomial.hasseDeriv 3 p + Polynomial.derivative p * Polynomial.hasseDeriv 2 p +
      Polynomial.hasseDeriv 2 p * Polynomial.derivative p + Polynomial.hasseDeriv 3 p * p =
      2 * (p * Polynomial.hasseDeriv 3 p + Polynomial.derivative p * Polynomial.hasseDeriv 2 p) := by
    ring
  rw [h, poly_two_eq_zero, zero_mul]

/-- The fourth Hasse derivative of a square is the square of the second Hasse derivative. -/
private lemma hasse4_sq (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 4 (p ^ 2) = (Polynomial.hasseDeriv 2 p) ^ 2 := by
  rw [sq, hasse4_mul]
  have h : p * Polynomial.hasseDeriv 4 p + Polynomial.derivative p * Polynomial.hasseDeriv 3 p +
      Polynomial.hasseDeriv 2 p * Polynomial.hasseDeriv 2 p +
      Polynomial.hasseDeriv 3 p * Polynomial.derivative p + Polynomial.hasseDeriv 4 p * p =
      2 * (p * Polynomial.hasseDeriv 4 p + Polynomial.derivative p * Polynomial.hasseDeriv 3 p) +
        (Polynomial.hasseDeriv 2 p) ^ 2 := by ring
  rw [h, poly_two_eq_zero, zero_mul, zero_add]

/-- The third Hasse derivative of a fourth power vanishes in characteristic two. -/
private lemma hasse3_pow_four (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 3 (p ^ 4) = 0 := by
  have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
  rw [h4, hasse3_mul, hasse3_sq, hasse2_sq, derivative_sq_eq_zero]
  ring

/-- The fourth Hasse derivative of a fourth power is the fourth power of the derivative. -/
private lemma hasse4_pow_four (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 4 (p ^ 4) = (Polynomial.derivative p) ^ 4 := by
  have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by ring
  rw [h4, hasse4_mul, hasse4_sq, hasse3_sq, hasse2_sq, derivative_sq_eq_zero]
  have h : p ^ 2 * (Polynomial.hasseDeriv 2 p) ^ 2 + 0 * 0 +
      (Polynomial.derivative p) ^ 2 * (Polynomial.derivative p) ^ 2 + 0 * 0 +
      (Polynomial.hasseDeriv 2 p) ^ 2 * p ^ 2 =
      2 * (p ^ 2 * (Polynomial.hasseDeriv 2 p) ^ 2) + (Polynomial.derivative p) ^ 4 := by ring
  rw [h, poly_two_eq_zero, zero_mul, zero_add]

/-- The second Hasse derivative of an eighth power vanishes in characteristic two. -/
private lemma hasse2_pow_eight (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 2 (p ^ 8) = 0 := by
  have h8 : p ^ 8 = p ^ 4 * p ^ 4 := by ring
  rw [h8, hasse2_mul, hasse2_pow_four, derivative_pow_four_eq_zero]
  ring

/-- The fourth Hasse derivative of an eighth power vanishes in characteristic two. -/
private lemma hasse4_pow_eight (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv 4 (p ^ 8) = 0 := by
  have h8 : p ^ 8 = p ^ 4 * p ^ 4 := by ring
  rw [h8, hasse4_mul, hasse4_pow_four, hasse3_pow_four, hasse2_pow_four,
    derivative_pow_four_eq_zero]
  have h : p ^ 4 * (Polynomial.derivative p) ^ 4 + 0 * 0 + 0 * 0 + 0 * 0 +
      (Polynomial.derivative p) ^ 4 * p ^ 4 =
      2 * (p ^ 4 * (Polynomial.derivative p) ^ 4) := by ring
  rw [h, poly_two_eq_zero, zero_mul]

/-- The second Hasse derivative of the variable is zero. -/
private lemma hasse2_X : Polynomial.hasseDeriv 2 (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.monomial 1 1 :=
    Polynomial.monomial_one_one_eq_X.symm
  rw [hX, Polynomial.hasseDeriv_monomial]
  simp

/-- The third Hasse derivative of the variable is zero. -/
private lemma hasse3_X : Polynomial.hasseDeriv 3 (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.monomial 1 1 :=
    Polynomial.monomial_one_one_eq_X.symm
  rw [hX, Polynomial.hasseDeriv_monomial]
  simp [Nat.choose_eq_zero_of_lt]

/-- The fourth Hasse derivative of the variable is zero. -/
private lemma hasse4_X : Polynomial.hasseDeriv 4 (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
  have hX : (Polynomial.X : Polynomial (ZMod 2)) = Polynomial.monomial 1 1 :=
    Polynomial.monomial_one_one_eq_X.symm
  rw [hX, Polynomial.hasseDeriv_monomial]
  simp [Nat.choose_eq_zero_of_lt]

/-- The second Hasse derivative of the square of the variable is one. -/
private lemma hasse2_X_sq :
    Polynomial.hasseDeriv 2 ((Polynomial.X : Polynomial (ZMod 2)) ^ 2) = 1 := by
  have hX1 : Polynomial.derivative (Polynomial.X : Polynomial (ZMod 2)) = 1 :=
    Polynomial.derivative_X
  rw [sq, hasse2_mul, hasse2_X, hX1]
  ring

theorem F2tIteratedHasseOcticTower :
    (∀ (m : ℕ) (a b : Polynomial (ZMod 2)),
      (a + b) ^ (2 ^ m) = a ^ (2 ^ m) + b ^ (2 ^ m)) ∧
    (∀ (p : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv 2 (p ^ 2) = (Polynomial.derivative p) ^ 2) ∧
    (∀ (p : Polynomial (ZMod 2)), Polynomial.hasseDeriv 2 (p ^ 4) = 0) ∧
    (∀ (p : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv 4 (p ^ 4) = (Polynomial.derivative p) ^ 4) ∧
    (∀ (p : Polynomial (ZMod 2)), Polynomial.hasseDeriv 4 (p ^ 8) = 0) ∧
    (∀ (s v w u : Polynomial (ZMod 2)),
      Polynomial.derivative (s ^ 8 + Polynomial.X * v ^ 4 + Polynomial.X ^ 2 * w ^ 2 +
        Polynomial.X ^ 4 * u ^ 8) = v ^ 4) ∧
    (∀ (s v w u : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv 2 (s ^ 8 + Polynomial.X * v ^ 4 + Polynomial.X ^ 2 * w ^ 2 +
        Polynomial.X ^ 4 * u ^ 8) =
        w ^ 2 + Polynomial.X ^ 2 * (Polynomial.derivative w) ^ 2) ∧
    (∀ (s v w u : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv 4 (s ^ 8 + Polynomial.X * v ^ 4 + Polynomial.X ^ 2 * w ^ 2 +
        Polynomial.X ^ 4 * u ^ 8) = u ^ 8 + (Polynomial.derivative w) ^ 2 +
        Polynomial.X * (Polynomial.derivative v) ^ 4 +
        Polynomial.X ^ 2 * (Polynomial.hasseDeriv 2 w) ^ 2) := by
  refine ⟨fun m a b => add_pow_char_pow a b 2 m, hasse2_sq, hasse2_pow_four, hasse4_pow_four,
    hasse4_pow_eight, ?_, ?_, ?_⟩
  · intro s v w u
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      derivative_pow_eight_eq_zero, derivative_pow_four_eq_zero, derivative_sq_eq_zero,
      Polynomial.derivative_X, mul_zero, zero_mul, add_zero, zero_add, one_mul]
  · intro s v w u
    simp only [map_add, hasse2_mul, hasse2_pow_eight, hasse2_pow_four, hasse2_sq,
      derivative_pow_four_eq_zero, derivative_sq_eq_zero, hasse2_X,
      Polynomial.derivative_X, one_pow, mul_zero, zero_mul, add_zero, zero_add]
    ring
  · intro s v w u
    simp only [map_add, hasse4_mul, hasse4_pow_eight, hasse4_pow_four, hasse3_pow_four,
      hasse2_pow_four, hasse4_sq, hasse3_sq, hasse2_sq, hasse2_pow_eight,
      derivative_pow_four_eq_zero, derivative_sq_eq_zero, hasse2_X, hasse3_X, hasse4_X,
      Polynomial.derivative_X, one_pow, mul_zero, zero_mul, add_zero, zero_add, one_mul]
    ring

/-! ### Task 5: the 2^d-normalized correlation audit -/

theorem F2tChowlaNormalizedCorrelationAudit :
    (∀ (n d : ℕ) (g : (Fin n → ZMod 2) → ℤ),
      ∑ h : Fin d → (Fin n → ZMod 2), ∑ x : Fin n → ZMod 2, ∏ i : Fin d, g (x + h i) =
        (Fintype.card (Fin n → ZMod 2) : ℤ) * (∑ y : Fin n → ZMod 2, g y) ^ d) ∧
    (∀ (n d : ℕ) (g : (Fin n → ZMod 2) → ℤ) (h : Fin d → (Fin n → ZMod 2)),
      (∀ x, g x = 0 ∨ g x = 1 ∨ g x = -1) →
      (∑ x : Fin n → ZMod 2, ∏ i : Fin d, g (x + h i)) ≡
        (∑ x : Fin n → ZMod 2, ∏ i : Fin d, if g (x + h i) = 0 then 0 else 1) [ZMOD 2]) ∧
    (∀ (C : ℝ) (m : ℕ), 1 ≤ m →
      ∃ (n : ℕ) (g : (Fin n → ZMod 2) → ℤ) (h : Fin (2 * m) → (Fin n → ZMod 2)),
        (∀ x, g x = 1 ∨ g x = -1) ∧
        C / ((2 * m : ℕ) : ℝ) <
          |((∑ x : Fin n → ZMod 2, ∏ i : Fin (2 * m), g (x + h i) : ℤ) : ℝ)|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n d g
    rw [Finset.sum_comm]
    have hstep : ∀ x : Fin n → ZMod 2,
        (∑ h : Fin d → (Fin n → ZMod 2), ∏ i : Fin d, g (x + h i)) =
          (∑ y : Fin n → ZMod 2, g y) ^ d := by
      intro x
      have h1 : (∑ h : Fin d → (Fin n → ZMod 2), ∏ i : Fin d, g (x + h i)) =
          ∏ i : Fin d, ∑ y : Fin n → ZMod 2, g (x + y) :=
        (Fintype.prod_sum (fun i (y : Fin n → ZMod 2) => g (x + y))).symm
      have h2 : (∏ i : Fin d, ∑ y : Fin n → ZMod 2, g (x + y)) =
          ∏ i : Fin d, ∑ y : Fin n → ZMod 2, g y := by
        refine Finset.prod_congr rfl fun i _ => ?_
        refine Finset.sum_bij (fun y _ => x + y) ?_ ?_ ?_ ?_
        · intro y _; exact Finset.mem_univ _
        · intro y₁ _ y₂ _ hy; exact add_left_cancel hy
        · intro z _; refine ⟨z - x, Finset.mem_univ _, by ring⟩
        · intro y _; rfl
      rw [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro n d g h hg
    refine Int.ModEq.sum fun x _ => Int.ModEq.prod fun i _ => ?_
    rcases hg (x + h i) with h0 | h1 | hm1
    · simp [h0]
    · simp [h1]
    · simp [hm1, Int.modEq_iff_dvd]
  · intro C m hm
    obtain ⟨k, hk⟩ := exists_nat_gt (C / ((2 * m : ℕ) : ℝ))
    have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hn : C / ((2 * m : ℕ) : ℝ) < (2 : ℝ) ^ k := lt_trans hk hk2
    set g0 : (Fin k → ZMod 2) → ℤ := fun x => if x = 0 then 1 else -1
    set h0 : Fin (2 * m) → (Fin k → ZMod 2) := fun _ => 0
    refine ⟨k, g0, h0, ?_, ?_⟩
    · intro x
      dsimp only [g0]
      split_ifs with hx
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have hprod : ∀ x : Fin k → ZMod 2, (∏ i : Fin (2 * m), g0 (x + h0 i)) = 1 := by
        intro x
        have hshift : ∀ i : Fin (2 * m), g0 (x + h0 i) = g0 x := fun i => by simp [h0]
        simp_rw [hshift]
        rw [Finset.prod_const]
        dsimp only [g0]
        split_ifs with hx
        · simp
        · have heven : Even (Finset.univ : Finset (Fin (2 * m))).card := by
            rw [Finset.card_univ, Fintype.card_fin]
            exact ⟨m, by ring⟩
          exact heven.neg_one_pow
      have hsum : (∑ x : Fin k → ZMod 2, ∏ i : Fin (2 * m), g0 (x + h0 i)) = (2 : ℤ) ^ k := by
        simp_rw [hprod]
        simp
      rw [hsum]
      have hcast : (((2 : ℤ) ^ k : ℤ) : ℝ) = (2 : ℝ) ^ k := by
        simp [Int.cast_pow, Int.cast_ofNat]
      rw [hcast, abs_of_pos (by positivity)]
      exact hn

/-! ### Task 6: multi-shift bad-fibre union bound and variance -/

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

/-- The truncation map is subtractive. -/
private lemma truncation_sub {ts : ℕ} (d d' : Fin ts → ZMod 2) :
    (∑ j : Fin ts, Polynomial.C ((d - d') j) * Polynomial.X ^ (j : ℕ)) =
      (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)) -
      (∑ j : Fin ts, Polynomial.C (d' j) * Polynomial.X ^ (j : ℕ)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.sub_apply, map_sub, sub_mul]

/-- The kernel of the truncation map modulo a monic polynomial has at most
`2 ^ (t - deg M) + 1` elements. -/
private lemma card_kernel_le (t : ℕ) (M : Polynomial (ZMod 2)) (hM : M.Monic)
    (hd : 1 ≤ M.natDegree) :
    (@Finset.filter (Fin t → ZMod 2)
      (fun e : Fin t → ZMod 2 => M ∣
        (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)))
      (Classical.decPred _) Finset.univ).card ≤ 2 ^ (t - M.natDegree) + 1 := by
  set P : (Fin t → ZMod 2) → Polynomial (ZMod 2) := fun e =>
    ∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)
  set K : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
    (fun e : Fin t → ZMod 2 => M ∣ P e) (Classical.decPred _) Finset.univ
  have hKfilter : ∀ e : Fin t → ZMod 2, e ∈ K → M ∣ P e := by
    intro e he
    have hmem : e ∈ Finset.univ ∧ M ∣ P e :=
      (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => M ∣ P e)
        (Classical.decPred _) Finset.univ e).mp he
    exact hmem.2
  by_cases htd : t ≤ M.natDegree
  · have hK1 : K.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e₁ he₁ e₂ he₂
      have hq : M ∣ P (e₁ - e₂) := by
        have h3 : M ∣ P e₁ - P e₂ := dvd_sub (hKfilter e₁ he₁) (hKfilter e₂ he₂)
        have h4 : P e₁ - P e₂ = P (e₁ - e₂) := by simp only [P, truncation_sub]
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
    exact le_trans hK1 (Nat.le_add_left 1 (2 ^ (t - M.natDegree)))
  · have hK2 : K.card ≤ 2 ^ (t - M.natDegree) := by
      have hinj : K.card ≤
          (Finset.univ : Finset (Fin (t - M.natDegree) → ZMod 2)).card := by
        refine Finset.card_le_card_of_injOn
          (fun e => fun i : Fin (t - M.natDegree) => (P e /ₘ M).coeff (i : ℕ)) ?_ ?_
        · intro e _; exact Finset.mem_univ _
        · intro e₁ he₁ e₂ he₂ h
          have hdeg1 : (P e₁ /ₘ M).natDegree < t - M.natDegree := by
            rw [Polynomial.natDegree_divByMonic _ hM]
            have h1 : (P e₁).natDegree ≤ t - 1 := natDegree_truncation_le e₁
            omega
          have hdeg2 : (P e₂ /ₘ M).natDegree < t - M.natDegree := by
            rw [Polynomial.natDegree_divByMonic _ hM]
            have h1 : (P e₂).natDegree ≤ t - 1 := natDegree_truncation_le e₂
            omega
          have heq : P e₁ /ₘ M = P e₂ /ₘ M := by
            ext n
            by_cases hn : n < t - M.natDegree
            · have hn' := congr_fun h ⟨n, hn⟩
              simpa using hn'
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          have hPe1 : M * (P e₁ /ₘ M) = P e₁ := by
            have hmod : P e₁ %ₘ M = 0 :=
              (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (hKfilter e₁ he₁)
            have hdiv := Polynomial.modByMonic_add_div (P e₁) M
            rw [hmod, zero_add] at hdiv
            exact hdiv
          have hPe2 : M * (P e₂ /ₘ M) = P e₂ := by
            have hmod : P e₂ %ₘ M = 0 :=
              (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (hKfilter e₂ he₂)
            have hdiv := Polynomial.modByMonic_add_div (P e₂) M
            rw [hmod, zero_add] at hdiv
            exact hdiv
          have hP : P e₁ = P e₂ := by rw [← hPe1, ← hPe2, heq]
          funext j
          have hj := congr_arg (fun q : Polynomial (ZMod 2) => q.coeff (j : ℕ)) hP
          simp only [P, coeff_truncation] at hj
          exact hj
      have hcard : (Finset.univ : Finset (Fin (t - M.natDegree) → ZMod 2)).card =
          2 ^ (t - M.natDegree) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rwa [hcard] at hinj
    exact le_trans hK2 (Nat.le_succ (2 ^ (t - M.natDegree)))

/-- A single shifted fibre in the degree box has at most `2 ^ (t - deg M) + 1`
elements. -/
private lemma card_fiber_le (t : ℕ) (M c : Polynomial (ZMod 2)) (hM : M.Monic)
    (hd : 1 ≤ M.natDegree) :
    (@Finset.filter (Fin t → ZMod 2)
      (fun e : Fin t → ZMod 2 => M ∣
        (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c)
      (Classical.decPred _) Finset.univ).card ≤ 2 ^ (t - M.natDegree) + 1 := by
  set P : (Fin t → ZMod 2) → Polynomial (ZMod 2) := fun e =>
    ∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)
  set S : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
    (fun e : Fin t → ZMod 2 => M ∣ P e - c) (Classical.decPred _) Finset.univ
  set K : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
    (fun e : Fin t → ZMod 2 => M ∣ P e) (Classical.decPred _) Finset.univ
  by_cases hS : S.Nonempty
  · obtain ⟨e₀, he₀⟩ := hS
    have hSfilter : ∀ e : Fin t → ZMod 2, e ∈ S → M ∣ P e - c := by
      intro e he
      have hmem : e ∈ Finset.univ ∧ M ∣ P e - c :=
        (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => M ∣ P e - c)
          (Classical.decPred _) Finset.univ e).mp he
      exact hmem.2
    have hKfilter : ∀ e : Fin t → ZMod 2, e ∈ K → M ∣ P e := by
      intro e he
      have hmem : e ∈ Finset.univ ∧ M ∣ P e :=
        (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => M ∣ P e)
          (Classical.decPred _) Finset.univ e).mp he
      exact hmem.2
    have hmemK : ∀ e : Fin t → ZMod 2, e ∈ S → e - e₀ ∈ K := by
      intro e he
      have h1 : M ∣ P e - c := hSfilter e he
      have h2 : M ∣ P e₀ - c := hSfilter e₀ he₀
      have h3 : M ∣ (P e - c) - (P e₀ - c) := dvd_sub h1 h2
      have h4 : (P e - c) - (P e₀ - c) = P (e - e₀) := by
        simp only [P, truncation_sub]
        ring
      have h5 : M ∣ P (e - e₀) := by rwa [h4] at h3
      exact (@Finset.mem_filter (Fin t → ZMod 2) (fun e : Fin t → ZMod 2 => M ∣ P e)
        (Classical.decPred _) Finset.univ (e - e₀)).mpr ⟨Finset.mem_univ _, h5⟩
    have hcard1 : S.card ≤ K.card := by
      refine Finset.card_le_card_of_injOn (fun e => e - e₀) ?_ ?_
      · intro e he; exact hmemK e he
      · intro e₁ _ e₂ _ h; exact sub_left_inj.mp h
    exact le_trans hcard1 (card_kernel_le t M hM hd)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

theorem F2tMultiShiftBadFibreVariance :
    (∀ (t : ℕ) (M c : Polynomial (ZMod 2)), M.Monic → 1 ≤ M.natDegree →
      (@Finset.filter (Fin t → ZMod 2)
        (fun e : Fin t → ZMod 2 => M ∣
          (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c)
        (Classical.decPred _) Finset.univ).card ≤ 2 ^ (t - M.natDegree) + 1) ∧
    (∀ (t r : ℕ) (M : Fin r → Polynomial (ZMod 2)) (c : Fin r → Polynomial (ZMod 2)),
      (∀ i : Fin r, (M i).Monic) → (∀ i : Fin r, 1 ≤ (M i).natDegree) →
      ∑ e : Fin t → ZMod 2,
        (@Finset.filter (Fin r)
          (fun i : Fin r => (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ).card ≤
        ∑ i : Fin r, (2 ^ (t - (M i).natDegree) + 1)) ∧
    (∀ (t r : ℕ) (M : Fin r → Polynomial (ZMod 2)) (c : Fin r → Polynomial (ZMod 2)),
      (∀ i : Fin r, (M i).Monic) → (∀ i : Fin r, 1 ≤ (M i).natDegree) →
      ∑ e : Fin t → ZMod 2,
        ((@Finset.filter (Fin r)
          (fun i : Fin r => (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ).card) ^ 2 ≤
        (∑ i : Fin r, (2 ^ (t - (M i).natDegree) + 1)) ^ 2) ∧
    (∀ (t r : ℕ) (M : Fin r → Polynomial (ZMod 2)) (c : Fin r → Polynomial (ZMod 2)),
      (∀ i : Fin r, (M i).Monic) → (∀ i : Fin r, 1 ≤ (M i).natDegree) →
      (@Finset.filter (Fin t → ZMod 2)
        (fun e : Fin t → ZMod 2 => ∃ i : Fin r, (M i) ∣
          (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
        (Classical.decPred _) Finset.univ).card ≤
        ∑ i : Fin r, (2 ^ (t - (M i).natDegree) + 1)) := by
  have hfirst : ∀ (t r : ℕ) (M : Fin r → Polynomial (ZMod 2)) (c : Fin r → Polynomial (ZMod 2)),
      (∀ i : Fin r, (M i).Monic) → (∀ i : Fin r, 1 ≤ (M i).natDegree) →
      ∑ e : Fin t → ZMod 2,
        (@Finset.filter (Fin r)
          (fun i : Fin r => (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ).card ≤
        ∑ i : Fin r, (2 ^ (t - (M i).natDegree) + 1) := by
    intro t r M c hM hd
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter]
    exact Finset.sum_le_sum fun i _ => card_fiber_le t (M i) (c i) (hM i) (hd i)
  refine ⟨fun t M c hM hd => card_fiber_le t M c hM hd, hfirst, ?_, ?_⟩
  · intro t r M c hM hd
    set N : (Fin t → ZMod 2) → ℕ := fun e =>
      (@Finset.filter (Fin r)
        (fun i : Fin r => (M i) ∣
          (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
        (Classical.decPred _) Finset.univ).card
    have hsq : (∑ e : Fin t → ZMod 2, N e ^ 2) ≤ (∑ e : Fin t → ZMod 2, N e) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [sq]
      exact Finset.single_le_sum (f := fun e' => N e * N e') (fun e' _ => Nat.zero_le _)
        (Finset.mem_univ e)
    have hle : (∑ e : Fin t → ZMod 2, N e) ≤ ∑ i : Fin r, (2 ^ (t - (M i).natDegree) + 1) :=
      hfirst t r M c hM hd
    exact le_trans hsq (Nat.pow_le_pow_left hle 2)
  · intro t r M c hM hd
    set N : (Fin t → ZMod 2) → ℕ := fun e =>
      (@Finset.filter (Fin r)
        (fun i : Fin r => (M i) ∣
          (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
        (Classical.decPred _) Finset.univ).card
    set U : Finset (Fin t → ZMod 2) := @Finset.filter (Fin t → ZMod 2)
      (fun e : Fin t → ZMod 2 => ∃ i : Fin r, (M i) ∣
        (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
      (Classical.decPred _) Finset.univ
    have hU : ∀ e : Fin t → ZMod 2, e ∈ U → 1 ≤ N e := by
      intro e he
      have hmem : e ∈ Finset.univ ∧ ∃ i : Fin r, (M i) ∣
          (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i :=
        (@Finset.mem_filter (Fin t → ZMod 2)
          (fun e : Fin t → ZMod 2 => ∃ i : Fin r, (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ e).mp he
      obtain ⟨i, hi⟩ := hmem.2
      have hmemI : i ∈ @Finset.filter (Fin r)
          (fun i : Fin r => (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ :=
        (@Finset.mem_filter (Fin r)
          (fun i : Fin r => (M i) ∣
            (∑ j : Fin t, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) - c i)
          (Classical.decPred _) Finset.univ i).mpr ⟨Finset.mem_univ _, hi⟩
      exact Finset.card_pos.mpr ⟨i, hmemI⟩
    have hub : U.card ≤ ∑ e : Fin t → ZMod 2, N e := by
      calc U.card = ∑ e ∈ U, 1 := Finset.card_eq_sum_ones U
        _ ≤ ∑ e ∈ U, N e := Finset.sum_le_sum fun e he => hU e he
        _ ≤ ∑ e : Fin t → ZMod 2, N e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun e _ _ => Nat.zero_le _)
    exact le_trans hub (hfirst t r M c hM hd)

end Conjectures.Goldbach
