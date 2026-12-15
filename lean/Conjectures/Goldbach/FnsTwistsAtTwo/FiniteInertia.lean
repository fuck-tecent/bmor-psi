import Conjectures.Goldbach.FnsTwistsAtTwo.FrobeniusLift

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open scoped NumberField

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- The prime of the ring of integers selected by a valuation. -/
def valuationPrime (v : Valuation K Γ₀) : Ideal (𝓞 K) :=
  (IsLocalRing.maximalIdeal v.valuationSubring).comap
    ((algebraMap (𝓞 K) K).codRestrict v.valuationSubring (valuation_le_one_of_algebraicInteger v))

theorem mem_valuationPrime (v : Valuation K Γ₀) (a : 𝓞 K) :
    a ∈ valuationPrime v ↔ v (algebraMap (𝓞 K) K a) < 1 :=
  v.mem_maximalIdeal_iff

instance valuationPrime_isPrime (v : Valuation K Γ₀) : (valuationPrime v).IsPrime :=
  Ideal.IsPrime.comap _

theorem valuationPrime_ne_bot [CharZero K] (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    valuationPrime v ≠ ⊥ := by
  intro h
  have hmem : (2 : 𝓞 K) ∈ valuationPrime v :=
    (mem_valuationPrime v 2).mpr (by simpa only [map_ofNat] using h2)
  rw [h, Ideal.mem_bot] at hmem
  exact (by norm_num : (2 : 𝓞 K) ≠ 0) hmem

theorem valuationPrime_under_int (v : Valuation K Γ₀) (h2 : v 2 < 1) :
    (valuationPrime v).under ℤ = Ideal.span {(2 : ℤ)} := by
  ext x
  rw [Ideal.mem_under, mem_valuationPrime, Ideal.mem_span_singleton,
    ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, algebraMap_int_eq, Int.coe_castRingHom]
  exact intCast_valuation_lt_one_iff v h2 x

theorem valuationPrime_liesOver {M : Type*} [Field M] [Algebra M K] (v : Valuation K Γ₀) :
    (valuationPrime v).LiesOver (valuationPrime (v.comap (algebraMap M K))) := by
  constructor
  ext x
  rw [mem_valuationPrime, Valuation.comap_apply, Ideal.mem_under, mem_valuationPrime,
    ← IsScalarTower.algebraMap_apply (𝓞 M) M K,
    ← IsScalarTower.algebraMap_apply (𝓞 M) (𝓞 K) K]

section

variable {F : Type*} [Field F] [Algebra F K] [NumberField K]

/-- On a finite number field, inertia at its valuation prime acts trivially on all
integral residues, including coordinates represented by fractions of algebraic integers. -/
theorem mem_valuationPrime_inertia_iff (v : Valuation K Γ₀) (h2 : v 2 < 1) (g : K ≃ₐ[F] K) :
    g ∈ (valuationPrime v).inertia (K ≃ₐ[F] K) ↔
    ∀ x : K, v x ≤ 1 → v (g x - x) < 1 := by
  let j := algebraMap (𝓞 K) K
  constructor
  · intro hg x hx
    have hz (a : 𝓞 K) : v (g (j a) - j a) < 1 := by
      have ha := (mem_valuationPrime v _).mp (hg a)
      rw [map_sub, algebraMap.smul'] at ha
      exact ha
    obtain ⟨n, d, hd, he⟩ := valuation_fraction v (valuationPrime v) (valuationPrime_ne_bot v h2)
      (mem_valuationPrime v) (valuation_le_one_of_algebraicInteger v) hx
    have hdg : v (g (j d)) = 1 :=
      (v.map_eq_of_sub_lt (by rw [hd]; exact hz d)).trans hd
    have hex : g x * g (j d) = g (j n) := by rw [← map_mul, he]
    have hprod {u t : K} (hu : v u < 1) (ht : v t ≤ 1) : v (u * t) < 1 := by
      rw [map_mul]
      calc
        v u * v t ≤ v u * 1 := by gcongr
        _ < 1 := by rwa [mul_one]
    calc
      v (g x - x) = v ((g x - x) * (g (j d) * j d)) := by
        rw [map_mul, map_mul, hdg, hd, one_mul, mul_one]
      _ = v ((g (j n) - j n) * j d - (g (j d) - j d) * j n) := by
        congr 1
        linear_combination j d * hex - g (j d) * he
      _ < 1 := v.map_sub_lt (hprod (hz n) (valuation_le_one_of_algebraicInteger v d))
        (hprod (hz d) (valuation_le_one_of_algebraicInteger v n))
  · intro hg a
    apply (mem_valuationPrime v _).mpr
    rw [map_sub, algebraMap.smul']
    exact hg _ (valuation_le_one_of_algebraicInteger v a)

end

end Conjectures.Goldbach.FnsTwistsAtTwoAux

