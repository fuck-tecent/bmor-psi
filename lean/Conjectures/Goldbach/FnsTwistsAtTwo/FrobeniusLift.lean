import Conjectures.Goldbach.FnsTwistsAtTwo.TorsionReduction

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

theorem intCast_valuation_lt_one_iff (v : Valuation K Γ₀) (h2 : v 2 < 1) (m : ℤ) :
    v (m : K) < 1 ↔ (2 : ℤ) ∣ m := by
  have hmul (n : ℤ) : v (2 * (n : K)) < 1 := by
    rw [map_mul]
    calc
      v 2 * v (n : K) ≤ v 2 * 1 := by
        gcongr
        exact intCast_valuation_le_one v n
      _ < 1 := by rwa [mul_one]
  constructor
  · intro h
    by_contra hnd
    have hm : m = 1 + 2 * (m / 2) := by omega
    have hm' : (m : K) = 1 + 2 * ((m / 2 : ℤ) : K) := by
      simpa only [map_add, map_one, map_mul, map_ofNat, Int.coe_castRingHom] using
        congrArg (Int.castRingHom K) hm
    rw [hm', v.map_one_add_of_lt (hmul (m / 2))] at h
    exact (lt_irrefl _) h
  · rintro ⟨n, rfl⟩
    simpa only [Int.cast_mul, Int.cast_ofNat] using hmul n

theorem valuation_le_one_of_algebraicInteger (v : Valuation K Γ₀) (n : 𝓞 K) :
    v (algebraMap (𝓞 K) K n) ≤ 1 :=
  (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
    (NumberField.RingOfIntegers.isIntegral_coe n).tower_top

theorem valuation_fraction [NumberField K] (v : Valuation K Γ₀)
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP₀ : P ≠ ⊥)
    (hP : ∀ n : 𝓞 K, n ∈ P ↔ v (algebraMap (𝓞 K) K n) < 1)
    (hInt : ∀ n : 𝓞 K, v (algebraMap (𝓞 K) K n) ≤ 1)
    {x : K} (hx : v x ≤ 1) :
    ∃ n d : 𝓞 K, v (algebraMap (𝓞 K) K d) = 1 ∧
      x * algebraMap (𝓞 K) K d = algebraMap (𝓞 K) K n := by
  let q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP₀⟩
  obtain ⟨n, d, he⟩ := q.exists_primeCompl_mul_eq_or_mul_eq x
  have hd : v (algebraMap (𝓞 K) K d.val) = 1 :=
    (hInt d.val).antisymm (not_lt.mp (fun h => d.property ((hP d.val).mpr h)))
  rcases he with he | he
  · exact ⟨n, d.val, hd, he⟩
  · refine ⟨d.val, n, (hInt n).antisymm (not_lt.mp ?_), he⟩
    intro hn
    have hlt : v x * v (algebraMap (𝓞 K) K n) < 1 :=
      (show v x * v (algebraMap (𝓞 K) K n) ≤ 1 * v (algebraMap (𝓞 K) K n) by gcongr)
        |>.trans_lt (by simpa only [one_mul] using hn)
    rw [← map_mul, he, hd] at hlt
    exact (lt_irrefl _) hlt

/-- A lift of square Frobenius modulo a place over 2 acts on every 2-integral
element of the chosen finite Galois extension. -/
theorem exists_arithmetic_frobenius_at_two [NumberField K] [IsGalois ℚ K]
    (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    ∃ g : K ≃ₐ[ℚ] K, ∀ x : K, v x ≤ 1 → v (g x - x ^ 2) < 1 := by
  let j := algebraMap (𝓞 K) K
  have hInt (n : 𝓞 K) : v (j n) ≤ 1 := valuation_le_one_of_algebraicInteger v n
  let i : 𝓞 K →+* v.valuationSubring := j.codRestrict v.valuationSubring hInt
  let P := (IsLocalRing.maximalIdeal v.valuationSubring).comap i
  have hP (n : 𝓞 K) : n ∈ P ↔ v (j n) < 1 := v.mem_maximalIdeal_iff
  have : P.IsPrime := Ideal.IsPrime.comap i
  have hP₀ : P ≠ ⊥ := by
    intro h
    have hmem : (2 : 𝓞 K) ∈ P := (hP 2).mpr (by simpa only [j, map_ofNat] using h2)
    rw [h, Ideal.mem_bot] at hmem
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) hmem
  have : Finite (𝓞 K ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP₀
  have hUnder : P.under ℤ = Ideal.span {2} := by
    ext m
    rw [Ideal.mem_span_singleton]
    change algebraMap ℤ (𝓞 K) m ∈ P ↔ _
    have hm : j (algebraMap ℤ (𝓞 K) m) = (m : K) := by
      dsimp only [j]
      rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, algebraMap_int_eq, Int.coe_castRingHom]
    rw [hP, hm]
    exact intCast_valuation_lt_one_iff v h2 m
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = 2 := by
    rw [hUnder, Nat.card_congr (Int.quotientSpanEquivZMod 2).toEquiv]
    exact Nat.card_zmod 2
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) P
  have hf (a : 𝓞 K) : v (g (j a) - (j a) ^ 2) < 1 := by
    have ha := hg a
    change g • a - a ^ Nat.card (ℤ ⧸ P.under ℤ) ∈ P at ha
    rw [hcard] at ha
    have hh := (hP _).mp ha
    rw [map_sub, map_pow, algebraMap.smul'] at hh
    exact hh
  refine ⟨g, fun x hx ↦ ?_⟩
  obtain ⟨n, d, hd, he⟩ := valuation_fraction v P hP₀ hP hInt hx
  have hd2 : v ((j d) ^ 2) = 1 := by rw [map_pow, hd, one_pow]
  have hdg : v (g (j d)) = 1 :=
    (v.map_eq_of_sub_lt (by rw [hd2]; exact hf d)).trans hd2
  have hex : g x * g (j d) = g (j n) := by
    rw [← map_mul, he]
  have hex2 : x ^ 2 * (j d) ^ 2 = (j n) ^ 2 := by
    rw [← mul_pow, he]
  have hprod {u t : K} (hu : v u < 1) (ht : v t ≤ 1) : v (u * t) < 1 := by
    rw [map_mul]
    calc
      v u * v t ≤ v u * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  have hIntSq (a : 𝓞 K) : v ((j a) ^ 2) ≤ 1 := by
    rw [map_pow, ← one_pow (n := 2)]
    gcongr
    exact hInt a
  calc
    v (g x - x ^ 2) = v ((g x - x ^ 2) * (g (j d) * (j d) ^ 2)) := by
      rw [map_mul, map_mul, hdg, hd2, one_mul, mul_one]
    _ = v ((g (j n) - (j n) ^ 2) * (j d) ^ 2 - (g (j d) - (j d) ^ 2) * (j n) ^ 2) := by
      congr 1
      linear_combination (j d) ^ 2 * hex - g (j d) * hex2
    _ < 1 := v.map_sub_lt (hprod (hf n) (hIntSq d)) (hprod (hf d) (hIntSq n))

/-- A lift of Frobenius agrees with every residue Frobenius power on a chosen finite set. -/
theorem exists_frobenius_powers_on_finset_at_two (v : Valuation (AlgebraicClosure ℚ) Γ₀)
    (h2 : v 2 < 1)
    (s : Finset (AlgebraicClosure ℚ)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ x ∈ s, v x ≤ 1 → ∀ n : ℕ, v ((g ^ n) x - x ^ (2 ^ n)) < 1 := by
  classical
  let L := FiniteGaloisIntermediateField.adjoin ℚ (s : Set (AlgebraicClosure ℚ))
  let L' := L.toIntermediateField
  have : NumberField L' := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have : IsGalois ℚ L' := inferInstance
  let w := v.comap (algebraMap L' (AlgebraicClosure ℚ))
  obtain ⟨g₀, hg₀⟩ := exists_arithmetic_frobenius_at_two w (by simpa only [w, Valuation.comap_apply,
    map_ofNat] using h2)
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure ℚ) g₀
  refine ⟨g, fun x hx hInt n ↦ ?_⟩
  have hxL : x ∈ L' := FiniteGaloisIntermediateField.subset_adjoin ℚ _ hx
  let y : L' := ⟨x, hxL⟩
  have hy : w y ≤ 1 := hInt
  have hLift (n : ℕ) : w ((g₀ ^ n) y - y ^ (2 ^ n)) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let a := (g₀ ^ n) y
      let b := y ^ (2 ^ n)
      have hb : w b ≤ 1 := by
        dsimp only [b]
        rw [map_pow, ← one_pow (n := 2 ^ n)]
        gcongr
      have ha : w a ≤ 1 := by
        have h := w.map_add_le (show w (a - b) ≤ 1 from ih.le) hb
        rwa [sub_add_cancel] at h
      have hs : w (a ^ 2 - b ^ 2) < 1 := by
        have hsum := w.map_add_le ha hb
        rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, map_mul]
        calc
          w (a - b) * w (a + b) ≤ w (a - b) * 1 := by gcongr
          _ < 1 := by rwa [mul_one]
      rw [pow_succ' g₀, AlgEquiv.mul_apply, pow_succ (2 : ℕ), pow_mul]
      change w (g₀ a - b ^ 2) < 1
      rw [show g₀ a - b ^ 2 = (g₀ a - a ^ 2) + (a ^ 2 - b ^ 2) by ring]
      exact w.map_add_lt (hg₀ a ha) hs
  have hmap : algebraMap L' (AlgebraicClosure ℚ) ((g₀ ^ n) y) =
      (g ^ n) (algebraMap L' (AlgebraicClosure ℚ) y) := by
    rw [← hg, ← map_pow]
    exact AlgEquiv.restrictNormal_commutes (g ^ n) L' y
  have hxy : algebraMap L' (AlgebraicClosure ℚ) y = x := rfl
  simpa only [w, Valuation.comap_apply, map_sub, map_pow, hmap, hxy] using hLift n

/-- Frobenius and its square on a finite set of integral algebraic numbers. -/
theorem exists_frobenius_on_finset_at_two (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    (s : Finset (AlgebraicClosure ℚ)) :
    ∃ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∀ x ∈ s, v x ≤ 1 → v (g x - x ^ 2) < 1 ∧ v (g (g x) - x ^ 4) < 1 := by
  obtain ⟨g, hg⟩ := exists_frobenius_powers_on_finset_at_two v h2 s
  refine ⟨g, fun x hx hInt ↦ ⟨?_, ?_⟩⟩
  · simpa only [pow_one] using hg x hx hInt 1
  · simpa only [pow_two g, AlgEquiv.mul_apply, show (2 : ℕ) ^ 2 = 4 by decide] using
      hg x hx hInt 2

end Conjectures.Goldbach.FnsTwistsAtTwoAux

