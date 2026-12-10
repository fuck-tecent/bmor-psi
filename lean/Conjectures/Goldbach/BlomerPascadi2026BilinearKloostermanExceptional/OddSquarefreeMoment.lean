import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeScalarLevel
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.IndividualScalarLevel

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

def wordScalar (v : Quadruple) : ℤ := 1 - v.2.1 * v.2.2.1

theorem scalar_unique {d : ℕ} {γ : ZMod d} {v : Quadruple} (h : scalarAt d γ v) :
    (wordScalar v : ZMod d) = γ := by
  have he : (v.2.1 : ZMod d) * v.2.2.1 - 1 = -γ := h.2.1
  simp only [wordScalar, Int.cast_sub, Int.cast_one, Int.cast_mul]
  linear_combination -he

theorem scalar_squared {d : ℕ} {γ : ZMod d} {v : Quadruple} (h : scalarAt d γ v) : γ ^ 2 = 1 := by
  let x : ZMod d := v.1
  let y : ZMod d := v.2.1
  let z : ZMod d := v.2.2.1
  change x * y - 1 = -γ ∧ y * z - 1 = -γ ∧ x * y * z - x - z = 0 ∧ _ at h
  have hx : x * y = 1 - γ := by linear_combination h.1
  have hy : y * z = 1 - γ := by linear_combination h.2.1
  have hh : (x * y) * (y * z) = x * y + y * z := by linear_combination y * h.2.2.1
  rw [hx, hy] at hh
  linear_combination hh

theorem prime_scalar_canonical {p : ℕ} [Fact p.Prime] (v : Quadruple) :
    scalarWord p v ↔ scalarAt p (wordScalar v : ZMod p) v := by
  constructor
  · rintro (h | h) <;> rwa [scalar_unique h]
  · intro h
    rcases sq_eq_one_iff.mp (scalar_squared h) with he | he
    · exact Or.inl (he ▸ h)
    · exact Or.inr (he ▸ h)

private def scalarResidual (g : ℤ) (v : Quadruple) : Fin 4 → ℤ :=
  ![v.1 * v.2.1 - 1 + g, v.2.1 * v.2.2.1 - 1 + g,
    v.1 * v.2.1 * v.2.2.1 - v.1 - v.2.2.1, v.2.1 + g * v.2.2.2]

private theorem scalar_residual_iff (d : ℕ) (g : ℤ) (v : Quadruple) :
    scalarAt d (g : ZMod d) v ↔ ∀ i, (scalarResidual g v i : ZMod d) = 0 := by
  change ((v.1 : ZMod d) * v.2.1 - 1 = -(g : ZMod d) ∧
    (v.2.1 : ZMod d) * v.2.2.1 - 1 = -(g : ZMod d) ∧
    (v.1 : ZMod d) * v.2.1 * v.2.2.1 - v.1 - v.2.2.1 = 0 ∧
    (v.2.1 : ZMod d) = -(g : ZMod d) * v.2.2.2) ↔ _
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i <;> simp [scalarResidual]
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [scalarResidual] at h0 h1 h2 h3
    exact ⟨by linear_combination h0, by linear_combination h1, h2, by linear_combination h3⟩

theorem all_prime_scalar_iff {d : ℕ} (hd : Squarefree d) (v : Quadruple) :
    (∀ p ∈ d.primeFactors, scalarWord p v) ↔ scalarAt d (wordScalar v : ZMod d) v := by
  let g := wordScalar v
  have hcast (z : ℤ) : (z : ZMod d) = 0 ↔ ∀ p : d.primeFactors, (z : ZMod (p : ℕ)) = 0 := by
    rw [← (squarefreeCRT hd).injective.eq_iff]
    simp only [map_zero, funext_iff, squarefree_crt_intCast]
    rfl
  constructor
  · intro h
    apply (scalar_residual_iff d g v).mpr
    intro i
    apply (hcast _).mpr
    intro p
    exact ((scalar_residual_iff p.val g v).mp ((prime_scalar_canonical v).mp (h _ p.property))) i
  · intro h p hp
    let u : d.primeFactors := ⟨p,hp⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    apply (prime_scalar_canonical v).mpr
    apply (scalar_residual_iff p g v).mpr
    intro i
    exact (hcast _).mp ((scalar_residual_iff d g v).mp h i) u

def scalarRoots (d : ℕ) [NeZero d] : Finset (ZMod d) := Finset.univ.filter fun γ => γ ^ 2 = 1

theorem scalar_roots_count {d : ℕ} [NeZero d] (hd : Squarefree d) :
    (scalarRoots d).card ≤ 2 ^ d.primeFactors.card := by
  have he : quadraticRootCount d 1 0 (-1) = (scalarRoots d).card := by
    rw [quadraticRootCount, dite_eq_right (NeZero.ne d)]
    simp [scalarRoots, quadraticValue, ← sub_eq_zero (a := _ ^ 2) (b := (1 : ZMod d)), sub_eq_add_neg]
  simpa [he] using squarefree_quadratic_roots d hd 1 0 (-1)

theorem scalar_indicator_sum {d : ℕ} [NeZero d] (v : Quadruple) :
    (if scalarAt d (wordScalar v : ZMod d) v then (1 : ℂ) else 0) =
      ∑ γ ∈ scalarRoots d, if scalarAt d γ v then 1 else 0 := by
  classical
  by_cases h : scalarAt d (wordScalar v : ZMod d) v
  · rw [ite_eq_left h, Finset.sum_eq_single (wordScalar v : ZMod d), ite_eq_left h]
    · intro γ _ hne
      exact ite_eq_right (fun hsc => hne (scalar_unique hsc).symm)
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, scalar_squared h⟩))
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro γ _
    exact ite_eq_right (fun hsc => h ((scalar_unique hsc).symm ▸ hsc))

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

def primeProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem split_prime_product {c : ℕ} (hc : Squarefree c) {s : Finset ℕ} (hs : s ⊆ c.primeFactors) :
    primeProduct s * primeProduct (c.primeFactors \ s) = c := by
  rw [mul_comm]
  exact (Finset.prod_sdiff (f := fun p : ℕ => p) hs).trans (Nat.prod_primeFactors_of_squarefree hc)

theorem jacobi_at_integer (q : ℕ) [NeZero q] (a : ℤ) :
    residueJacobi q (a : ZMod q) = jacobiSym a q := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ q).mp
  simp

def wordDiscriminant (v : Quadruple) : ℤ := (traceArgument (wordTriple v) v.2.2.2) ^ 2 - 4

def wordJacobi (q : ℕ) (v : Quadruple) : ℂ :=
  (residueJacobi q ((traceArgument (wordTriple v) v.2.2.2 : ZMod q) ^ 2 - 4) : ℂ)

theorem word_jacobi_integer (q : ℕ) [NeZero q] (v : Quadruple) :
    wordJacobi q v = (jacobiSym (wordDiscriminant v) q : ℂ) := by
  rw [← jacobi_at_integer]
  simp only [wordJacobi, wordDiscriminant, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]

private theorem jacobi_prime_product (a : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    (jacobiSym a (primeProduct s) : ℂ) = ∏ p ∈ s, (jacobiSym a p : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert p t hp ih =>
    have hp' := hs p (Finset.mem_insert_self ..)
    have ht (k : ℕ) (hk : k ∈ t) := hs k (Finset.mem_insert_of_mem hk)
    have ht' : primeProduct t ≠ 0 := Finset.prod_ne_zero_iff.mpr ht
    rw [show primeProduct (insert p t) = p * primeProduct t from Finset.prod_insert hp,
      jacobiSym.mul_right' a hp' ht', Int.cast_mul, ih ht, Finset.prod_insert hp]

theorem odd_word_trace_expansion {c : ℕ} (hc : Squarefree c) (ho : ¬2 ∣ c) (v : Quadruple) :
    productWordTrace c v.1 v.2.1 v.2.2.1 v.2.2.2 =
      ∑ s ∈ c.primeFactors.powerset, (if scalarAt (primeProduct s) (wordScalar v : ZMod (primeProduct s)) v
        then (primeProduct s : ℂ) else 0) * wordJacobi (primeProduct (c.primeFactors \ s)) v := by
  classical
  let A (p : ℕ) : ℂ := if scalarWord p v then p else 0
  let B (p : ℕ) : ℂ := jacobiSym (wordDiscriminant v) p
  have he : productWordTrace c v.1 v.2.1 v.2.2.1 v.2.2.2 = ∏ p ∈ c.primeFactors, (A p + B p) := by
    rw [← Finset.prod_coe_sort c.primeFactors (fun p => A p + B p)]
    apply Finset.prod_congr rfl
    intro p _
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hpOdd : ¬2 ∣ p.val := fun h => ho (h.trans (Nat.dvd_of_mem_primeFactors p.property))
    have hh := congrArg (fun n : ℤ => (n : ℂ)) (prime_word_discriminant hpOdd v)
    rw [Int.cast_add, apply_ite (fun n : ℤ => (n : ℂ)), Int.cast_natCast, Int.cast_zero] at hh
    change _ = wordJacobi p.val v + A p.val at hh
    exact hh.trans ((congrArg (fun z => z + A p.val) (word_jacobi_integer p.val v)).trans (add_comm _ _))
  rw [he, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs'
  have hs := Finset.mem_powerset.mp hs'
  let d := primeProduct s
  let q := primeProduct (c.primeFactors \ s)
  have hprod : d * q = c := split_prime_product hc hs
  have hsq : Squarefree (d * q) := hprod ▸ hc
  have hd := hsq.of_mul_left
  have hq := hsq.of_mul_right
  have : NeZero q := ⟨hq.ne_zero⟩
  have hfactor : d.primeFactors = s := Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (hs hp))
  have hprime : (∀ p ∈ s, scalarWord p v) ↔ scalarAt d (wordScalar v : ZMod d) v := by
    rw [← hfactor]
    exact all_prime_scalar_iff hd v
  have hA : (∏ p ∈ s, A p) = if scalarAt d (wordScalar v : ZMod d) v then (d : ℂ) else 0 := by
    change (∏ p ∈ s, if scalarWord p v then (p : ℂ) else 0) = _
    rw [Finset.prod_ite_zero]
    by_cases h : scalarAt d (wordScalar v : ZMod d) v
    · rw [ite_eq_left (hprime.mpr h), ite_eq_left h]
      exact (Nat.cast_prod _ _).symm
    · rw [ite_eq_right (fun ht => h (hprime.mp ht)), ite_eq_right h]
  have hB : (∏ p ∈ c.primeFactors \ s, B p) = wordJacobi q v := by
    rw [word_jacobi_integer q v]
    exact (jacobi_prime_product _ _ (fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).ne_zero)).symm
  exact congrArg₂ (· * ·) hA hB

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

noncomputable def mixedProductMoment (c H : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ v ∈ shiftBox H, (a (wordTriple v) * w v.2.2.2) *
    productWordTrace c v.1 v.2.1 v.2.2.1 v.2.2.2

noncomputable def scalarSubsetTerm (q d H : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ v ∈ shiftBox H, (a (wordTriple v) * w v.2.2.2) *
    ((if scalarAt d (wordScalar v : ZMod d) v then (d : ℂ) else 0) * wordJacobi q v)

theorem odd_moment_expand {c : ℕ} (hc : Squarefree c) (ho : ¬2 ∣ c) (H : ℕ)
    (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    mixedProductMoment c H a w = ∑ s ∈ c.primeFactors.powerset,
      scalarSubsetTerm (primeProduct (c.primeFactors \ s)) (primeProduct s) H a w := by
  simp only [mixedProductMoment, odd_word_trace_expansion hc ho, Finset.mul_sum, scalarSubsetTerm]
  exact Finset.sum_comm

theorem subset_term_roots (q d H : ℕ) [NeZero d] (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    scalarSubsetTerm q d H a w = ∑ γ ∈ scalarRoots d, (d : ℂ) * scalarLevelSum q d H γ a w := by
  classical
  simp only [scalarSubsetTerm, scalarLevelSum, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := scalarRoots d)]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = ((d : ℂ) * mixedWordTerm q a w v) * (if scalarAt d (wordScalar v : ZMod d) v then (1 : ℂ) else 0) := by
      by_cases h : scalarAt d (wordScalar v : ZMod d) v <;> simp [h, mixedWordTerm, wordJacobi] <;> ring
    _ = _ := by
      rw [scalar_indicator_sum v, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ _
      by_cases h : scalarAt d γ v <;> simp [h]

theorem odd_mixed_moment_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c H : ℕ), Squarefree c → (¬ 2 ∣ c) → 0 < H → H ^ 2 ≤ c →
      ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ), (∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) →
        (∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1) →
        ‖mixedProductMoment c H a w‖ ≤ C * (c : ℝ) ^ (15 / 8 + η) := by
  let δ := η / 3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨A, hA, hlevel⟩ := individual_scalar_level hδ
  obtain ⟨B, hB, htau⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  refine ⟨B ^ 2 * A, by positivity, ?_⟩
  intro c H hc ho hH hHc a w ha hw
  have hcN := Nat.pos_of_ne_zero hc.ne_zero
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hcN
  let V := B * (c : ℝ) ^ δ
  let W := A * (c : ℝ) ^ (15 / 8 + δ)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hnum : (2 : ℝ) ^ c.primeFactors.card ≤ V := by
    have h : (2 : ℝ) ^ c.primeFactors.card ≤ c.divisors.card := by exact_mod_cast prime_subsets_le_divisor_count hc.ne_zero
    exact h.trans (htau c hcN)
  let S (s : Finset ℕ) := scalarSubsetTerm (primeProduct (c.primeFactors \ s)) (primeProduct s) H a w
  have hs (s : Finset ℕ) (hs' : s ∈ c.primeFactors.powerset) : ‖S s‖ ≤ V * W := by
    have hsub := Finset.mem_powerset.mp hs'
    let d := primeProduct s
    let q := primeProduct (c.primeFactors \ s)
    have hmul : d * q = c := split_prime_product hc hsub
    have hsq : Squarefree (d * q) := hmul ▸ hc
    have hd := hsq.of_mul_left
    have hq := hsq.of_mul_right
    have : NeZero d := ⟨hd.ne_zero⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    have hodd : ¬2 ∣ q := fun hh => ho (hmul ▸ dvd_mul_of_dvd_right hh d)
    have hcount : (scalarRoots d).card ≤ 2 ^ c.primeFactors.card := by
      apply (scalar_roots_count hd).trans
      apply Nat.pow_le_pow_right (by decide)
      rw [show d.primeFactors = s from Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp))]
      exact Finset.card_le_card hsub
    have hcount' : ((scalarRoots d).card : ℝ) ≤ V := (by exact_mod_cast hcount : ((scalarRoots d).card : ℝ) ≤ (2 : ℝ) ^ c.primeFactors.card).trans hnum
    change ‖scalarSubsetTerm q d H a w‖ ≤ _
    rw [subset_term_roots]
    apply (norm_sum_le_card_times (scalarRoots d) _ W ?_).trans (mul_le_mul_of_nonneg_right hcount' hW)
    intro γ hγ
    rw [norm_mul, Complex.norm_natCast]
    have h := hlevel q d H hq hodd (Nat.coprime_of_squarefree_mul hsq) hH (hmul ▸ hHc)
      γ (Finset.mem_filter.mp hγ).2 a w ha hw
    simpa only [W, ← Nat.cast_mul, hmul] using h
  rw [odd_moment_expand hc ho]
  change ‖∑ s ∈ c.primeFactors.powerset, S s‖ ≤ _
  have hn : (c.primeFactors.powerset.card : ℝ) ≤ V := by simpa [Finset.card_powerset] using hnum
  calc
    _ ≤ _ := norm_sum_le_card_times _ _ (V * W) hs
    _ ≤ V * (V * W) := mul_le_mul_of_nonneg_right hn (mul_nonneg hV hW)
    _ = _ := by
      have he : (c : ℝ) ^ δ * (c : ℝ) ^ δ * (c : ℝ) ^ (15 / 8 + δ) = (c : ℝ) ^ (15 / 8 + η) := by
        rw [← Real.rpow_add hc0, ← Real.rpow_add hc0]
        congr 1
        dsimp only [δ]; ring
      dsimp only [V, W]
      rw [← he]
      ring

end BlomerPascadiResearch

end
