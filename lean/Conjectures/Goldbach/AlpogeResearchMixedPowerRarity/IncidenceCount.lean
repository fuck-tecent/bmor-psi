import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllReduce
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.UniversalSpecialize
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.UniformComponents
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.IncidenceCountOf

/- EllFiberComponent -/
section

/-! On a domain component the generic constant specializes everywhere.
In the coordinate algebra division by the sixth root is represented by
multiplication by the distinguished inverse coordinate. -/

namespace MixPow.Ell.Fiber
open WeierstrassCurve
noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

private theorem normalized_coords {K : Type} [Field K] [DecidableEq K]
    {x y a b : Slot → K} {w t : K} (u : Slot → ℤ)
    (hw : w*t = 1) (hx : ∀ i, x i = -b i * w^2) (hy : ∀ i, y i = a i * w^3)
    (hn : ∀ i, (mordell (1:K)).Nonsingular (-b i/t^2) (a i/t^3)) :
    ∃ h : ∀ i, (mordell (1:K)).Nonsingular (x i) (y i),
      (∑ i, u i • Affine.Point.some _ _ (h i)) =
        ∑ i, u i • Affine.Point.some _ _ (hn i) := by
  have ex : x = fun i => -b i/t^2 := by
    funext i
    rw [hx, eq_inv_of_mul_eq_one_left hw, div_eq_mul_inv, inv_pow]
  have ey : y = fun i => a i/t^3 := by
    funext i
    rw [hy, eq_inv_of_mul_eq_one_left hw, div_eq_mul_inv, inv_pow]
  subst x y
  exact ⟨hn, rfl⟩

theorem one_component [IsDomain A] (n t w : A) (a b : Slot → A) (u : Slot → ℤ)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ φ : A →ₐ[ℂ] K,
      φ w * φ t = 1 ∧ φ n = (φ t)^6 ∧ (∀ i, φ (a i)^2 + φ (b i)^3 = φ n) ∧
      (∀ i, φ (a i) ≠ 0) ∧ ∀ d : Derivation ℂ K K,
        (∑ i, (u i:K) * (2*φ (b i)*d (φ (a i)) - 3*φ (a i)*d (φ (b i)))) = 0) :
    ∃ T : EP (1:ℂ), ∀ ψ : A →ₐ[ℂ] ℂ,
      ∀ hs : ∀ i, (mordell (1:ℂ)).Nonsingular (-ψ (b i)/ψ t^2) (ψ (a i)/ψ t^3),
        (∑ i, u i • Affine.Point.some _ _ (hs i)) = T := by
  classical
  let K := FractionRing A
  let φ := IsScalarTower.toAlgHom ℂ A K
  let x := fun i => -b i * w^2
  let y := fun i => a i * w^3
  obtain ⟨hw, ht, he, ha, hd⟩ := h K φ
  have ht0 := right_ne_zero_of_mul_eq_one hw
  have hn := fun i => normalized_ns (ha i) ht0 ((he i).trans ht)
  obtain ⟨T, hT⟩ := generic_sum (a := fun i => φ (a i)) (b := fun i => φ (b i))
    u ht0 ha (fun i => (he i).trans ht) hd
  obtain ⟨hg, eg⟩ := normalized_coords (a := fun i => φ (a i)) (b := fun i => φ (b i))
    (x := fun i => φ (x i)) (y := fun i => φ (y i)) u hw
    (fun i => by simp only [x, map_mul, map_neg, map_pow])
    (fun i => by simp only [y, map_mul, map_pow]) hn
  refine ⟨T, fun ψ hs => ?_⟩
  obtain ⟨hψ, eψ⟩ := normalized_coords (a := fun i => ψ (a i)) (b := fun i => ψ (b i))
    (x := fun i => ψ (x i)) (y := fun i => ψ (y i)) u (h ℂ ψ).1
    (fun i => by simp only [x, map_mul, map_neg, map_pow])
    (fun i => by simp only [y, map_mul, map_pow]) hs
  exact eψ.symm.trans (reduce_sum (K := K) ψ x y hg hψ u T (eg.trans hT))

end
end MixPow.Ell.Fiber

end

/- EllFiber -/
section

/-! One possible elliptic sum per irreducible component of a fiber. -/
namespace MixPow.Ell
open WeierstrassCurve

theorem fiber_sum {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {ι : Type*}
    (v : ι → A) (c : ι → ℂ) (n t w : A) (a b : Slot → A) (u : Slot → ℤ)
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ φ : A →ₐ[ℂ] K,
      (∀ i, φ (v i) = algebraMap ℂ K (c i)) →
      φ w * φ t = 1 ∧ φ n = (φ t)^6 ∧ (∀ i, φ (a i)^2 + φ (b i)^3 = φ n) ∧
      (∀ i, φ (a i) ≠ 0) ∧ ∀ d : Derivation ℂ K K,
        (∑ i, (u i:K) * (2*φ (b i)*d (φ (a i)) - 3*φ (a i)*d (φ (b i)))) = 0) :
    ∃ S : Finset (EP (1:ℂ)),
      S.card ≤ (Ideal.span (Set.range fun i => v i - algebraMap ℂ A (c i))).minimalPrimes.ncard ∧
      ∀ ψ : A →ₐ[ℂ] ℂ, (∀ i, ψ (v i) = c i) →
      ∀ hs : ∀ i, (mordell (1:ℂ)).Nonsingular (-ψ (b i)/ψ t^2) (ψ (a i)/ψ t^3),
        (∑ i, u i • Affine.Point.some _ _ (hs i)) ∈ S := by
  classical
  let I : Ideal A := Ideal.span (Set.range fun i => v i - algebraMap ℂ A (c i))
  have component (P : I.minimalPrimes) :
      ∃ T : EP (1:ℂ), ∀ ψ : A →ₐ[ℂ] ℂ, P.val ≤ RingHom.ker ψ →
        ∀ hs : ∀ i, (mordell (1:ℂ)).Nonsingular (-ψ (b i)/ψ t^2) (ψ (a i)/ψ t^3),
          (∑ i, u i • Affine.Point.some _ _ (hs i)) = T := by
    have : P.val.IsPrime := P.property.1.1
    let π := Ideal.Quotient.mkₐ ℂ P.val
    have hv (i : ι) : π (v i) = algebraMap ℂ (A ⧸ P.val) (c i) := by
      rw [← π.commutes, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (P.property.1.2 (Ideal.subset_span (Set.mem_range_self i)))
    obtain ⟨T, hT⟩ := Fiber.one_component (π n) (π t) (π w)
      (fun i => π (a i)) (fun i => π (b i)) u (fun K _ _ φ =>
        h K (φ.comp π) (fun i => by rw [AlgHom.comp_apply, hv, φ.commutes]))
    refine ⟨T, fun ψ hψ => ?_⟩
    have hz : ∀ r ∈ P.val, ψ r = 0 := fun _ hr => RingHom.mem_ker.mp (hψ hr)
    obtain ⟨ψ', rfl⟩ : ∃ ψ' : (A ⧸ P.val) →ₐ[ℂ] ℂ, ψ'.comp π = ψ :=
      ⟨Ideal.Quotient.liftₐ P.val ψ hz, Ideal.Quotient.liftₐ_comp P.val ψ hz⟩
    exact hT ψ'
  choose T hT using component
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : Fintype I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).fintype
  refine ⟨Finset.univ.image T, ?_, fun ψ hψ hs => ?_⟩
  · refine Finset.card_image_le.trans ?_
    change (Finset.univ : Finset I.minimalPrimes).card ≤ I.minimalPrimes.ncard
    rw [Finset.card_univ, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  · have hi : I ≤ RingHom.ker ψ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.mpr (by rw [map_sub, hψ, ψ.commutes, Algebra.algebraMap_self_apply, sub_self])
    have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
    obtain ⟨P, hp, hle⟩ := Ideal.exists_minimalPrimes_le hi
    exact Finset.mem_image.mpr ⟨⟨P,hp⟩, Finset.mem_univ _, (hT ⟨P,hp⟩ ψ hle hs).symm⟩

end MixPow.Ell

end

/- Universal -/
section

/-! Count components before fixing the polynomial coefficients and the
weights. Once fixed, the normalized elliptic sum is constant on each
component of the corresponding fiber. -/

namespace MixPow
open Family

theorem universal : UniversalProp := by
  intro ι inst U
  obtain ⟨N,hN⟩ := uniform_minimalPrimes_bound (param U)
  refine ⟨N, ?_⟩
  intro f hf u
  obtain ⟨S,hS,hmem⟩ := Ell.fiber_sum (param U) (params U f u) (num U) (root U)
    (invRoot U) (left U) (right U) u (fun _ _ _ φ hp => specialize φ hf hp)
  refine ⟨S,hS.trans (hN _),?_⟩
  intro n a b h t ht r hr hn
  let s : Sample U := ⟨n,a,b,h,t,ht,f,hf,u,r,hr,hn⟩
  exact hmem (ev s) (fun _ => rfl) (Ell.NP_ns h t ht)

end MixPow

end

/- FiberCount -/
section

/-! Uniform count of valid chart points with fixed nonzero normal direction. -/

namespace MixPow

theorem fiber_count (s : Finset Index) (U : Finset (Option ↥s →₀ ℕ)) :
    ∃ C : ℕ, ∀ (X : ℕ) (f : Eqns ↥s ℚ) (u : Slot → ℤ),
      (∀ j, (f j).support ⊆ U) → u ≠ 0 → ∀ T : Finset (Index → ℚ),
      Set.InjOn (fun x : Index → ℚ => x none) T →
      (∀ x ∈ T, Valid X x ∧ Regular f (proj s x) (cols x) ∧
        Normal (fun i => x (some (.inl i))) (fun i => x (some (.inr i)))
          (fun i => (u i:ℚ)) (chart s f x)) →
      T.card ≤ C * (rad X + 1) :=
  fiber_count_of universal s U

end MixPow

end

/- IncidenceCount -/
section

/-! Uniform count of chart points with an algebraic constraint on the normalized cube and normal. -/

namespace MixPow
open MvPolynomial

theorem incidence_count (s : Finset Index) (U : Finset (Option ↥s →₀ ℕ)) (D : ℕ) :
    ∃ C : ℕ, ∀ (X : ℕ) (f : Eqns ↥s ℚ) (P : MvPolynomial (Option Slot) ℚ)
      (u : (Index → ℚ) → Slot → ℤ) (T : Finset (Index → ℚ)),
      (∀ j,(f j).support ⊆ U) → P ≠ 0 → P.totalDegree ≤ D →
      Set.InjOn (fun x : Index → ℚ => x none) T →
      (∀ x ∈ T, Valid X x ∧ Regular f (proj s x) (cols x) ∧ u x ≠ 0 ∧
        (∀ i, |u x i| ≤ (rad X:ℤ)) ∧
        Normal (fun i=> x (some (.inl i))) (fun i=>x (some (.inr i)))
          (fun i=>(u x i:ℚ)) (chart s f x) ∧
        eval (ins (rho x) (fun i=>(u x i:ℚ))) P = 0) →
      T.card ≤ C * (rad X + 1)^3 :=
  incidence_count_of universal s U D

end MixPow

end
