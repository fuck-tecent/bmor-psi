import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllOmega
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- EllFiberForm -/
section

/-! The one-forms on the short-normal incidence fibers.
Cross multiplication gives a common factor of six times the fifth power
of the chosen sixth root for every coordinate. -/

namespace MixPow.Ell.Fiber
open KaehlerDifferential
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem normalized_ns {a b t : K} (ha : a ≠ 0) (ht : t ≠ 0)
    (he : a^2+b^3 = t^6) :
    (mordell (1:K)).Nonsingular (-b/t^2) (a/t^3) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  simp only [zero_mul, mul_zero, add_zero, zero_sub]
  refine ⟨?_, Or.inr (mul_ne_zero (by norm_num) (div_ne_zero ha (pow_ne_zero 3 ht)))⟩
  field_simp
  linear_combination he

theorem scaled_form {a b t : K} (ha : a ≠ 0) (_ht : t ≠ 0)
    (he : a^2+b^3 = t^6) (d : Derivation ℂ K K) :
    6*t^5 * ((2*(a/t^3))⁻¹ * d (-b/t^2)) = 2*b*d a - 3*a*d b := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hd := congrArg d he
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, Derivation.leibniz_pow] at hd
  norm_num [smul_eq_mul, nsmul_eq_mul] at hd
  rw [Derivation.leibniz_div, map_neg, Derivation.leibniz_pow]
  norm_num [smul_eq_mul, nsmul_eq_mul]
  field_simp
  linear_combination -2*b*hd + 6*d b*he

variable [DecidableEq K]

theorem generic_sum {t : K} {a b : Slot → K} (u : Slot → ℤ)
    (ht : t ≠ 0) (ha : ∀ i, a i ≠ 0) (he : ∀ i, a i ^ 2 + b i ^ 3 = t^6)
    (hd : ∀ d : Derivation ℂ K K,
      (∑ i, (u i:K) * (2*b i*d (a i) - 3*a i*d (b i))) = 0) :
    ∃ T : EP (1:ℂ), (∑ i, u i • WeierstrassCurve.Affine.Point.some _ _
      (normalized_ns (ha i) ht (he i))) = emb T := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  simp_rw [eq_comm (b := emb _)]
  apply exists_const_of_omega_eq_zero
  rw [map_sum, ← Module.forall_dual_apply_eq_zero_iff K]
  intro f
  let d := f.compDer (D ℂ K)
  rw [map_sum]
  apply mul_left_cancel₀ (mul_ne_zero (show (6:K) ≠ 0 by norm_num) (pow_ne_zero 5 ht))
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hd d)
  rw [map_zsmul, omega_some, map_zsmul, map_smul, smul_eq_mul, zsmul_eq_mul]
  rw [mul_left_comm]
  exact congrArg ((u i:K) * ·) (scaled_form (ha i) ht (he i) d)

end
end MixPow.Ell.Fiber

end

/- EllReduceCoord -/
section

/-! A field element regular at the chosen specialization has a numerator
and a denominator in the given ring, with denominator nonzero at the point.
Cross multiplication avoids choosing any particular local ring. -/

namespace MixPow.Ell
namespace Reduce

variable {A K : Type*} [CommRing A] [Algebra ℂ A] [Field K] [Algebra A K]

def Coord (ψ : A →ₐ[ℂ] ℂ) (x : K) (z : ℂ) : Prop :=
  ∃ a b : A, ψ b ≠ 0 ∧ x * algebraMap A K b = algebraMap A K a ∧ z * ψ b = ψ a

namespace Coord

variable {ψ : A →ₐ[ℂ] ℂ} {x x' : K} {z z' : ℂ}

theorem of_ring (ψ : A →ₐ[ℂ] ℂ) (a : A) :
    Coord ψ (algebraMap A K a) (ψ a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem const [Algebra ℂ K] [IsScalarTower ℂ A K] (ψ : A →ₐ[ℂ] ℂ) (z : ℂ) :
    Coord ψ (algebraMap ℂ K z) z := by
  rw [IsScalarTower.algebraMap_apply ℂ A K]
  have h := of_ring (K := K) ψ (algebraMap ℂ A z)
  rw [show ψ (algebraMap ℂ A z) = z from ψ.commutes z] at h
  exact h

theorem neg (h : Coord ψ x z) : Coord ψ (-x) (-z) := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  exact ⟨-a, b, hb, by rw [neg_mul, hx, map_neg], by rw [neg_mul, hz, map_neg]⟩

theorem add (h : Coord ψ x z) (h' : Coord ψ x' z') : Coord ψ (x+x') (z+z') := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hx',hz'⟩ := h'
  refine ⟨a*d+c*b, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hx']
    ring
  · rw [map_mul, map_add, map_mul, map_mul, ← hz, ← hz']
    ring

theorem sub (h : Coord ψ x z) (h' : Coord ψ x' z') : Coord ψ (x-x') (z-z') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : Coord ψ x z) (h' : Coord ψ x' z') : Coord ψ (x*x') (z*z') := by
  obtain ⟨a,b,hb,hx,hz⟩ := h
  obtain ⟨c,d,hd,hx',hz'⟩ := h'
  refine ⟨a*c, b*d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_mul, map_mul, ← hx, ← hx']
    ring
  · rw [map_mul, map_mul, ← hz, ← hz']
    ring

theorem sq (h : Coord ψ x z) : Coord ψ (x^2) (z^2) := by
  rw [pow_two, pow_two]
  exact h.mul h

variable [IsFractionRing A K]

theorem zero (h : Coord ψ x z) (hx : x = 0) : z = 0 := by
  obtain ⟨a,b,hb,ha,hz⟩ := h
  rw [hx, zero_mul] at ha
  have ha' : a = 0 := IsFractionRing.to_map_eq_zero_iff.mp ha.symm
  rw [ha', map_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right hb

theorem unique (h : Coord ψ x z) (h' : Coord ψ x z') : z = z' :=
  sub_eq_zero.mp ((h.sub h').zero (sub_self _))

theorem inv (h : Coord ψ x z) (hn : z ≠ 0) : Coord ψ x⁻¹ z⁻¹ := by
  have hn' : x ≠ 0 := mt h.zero hn
  obtain ⟨a,b,hb,hx,hz⟩ := h
  refine ⟨b, a, by rw [← hz]; exact mul_ne_zero hn hb, ?_, ?_⟩
  · rw [← hx, inv_mul_cancel_left₀ hn']
  · rw [← hz, inv_mul_cancel_left₀ hn]

theorem div (h : Coord ψ x z) (h' : Coord ψ x' z') (hn : z' ≠ 0) :
    Coord ψ (x/x') (z/z') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (h'.inv hn)

end Coord
end Reduce
end MixPow.Ell

end

/- EllReduceChord -/
section

/-! Specialization on the open set where the chord slope has a unit denominator.
The relation below only covers affine points. -/

open WeierstrassCurve
namespace MixPow.Ell.Reduce

variable {A K : Type*} [CommRing A] [Algebra ℂ A] [Field K] [Algebra A K]

inductive Aff (ψ : A →ₐ[ℂ] ℂ) : EP (1:K) → EP (1:ℂ) → Prop where
  | some {x y : K} {z w : ℂ} {h : (mordell (1:K)).Nonsingular x y}
      {h' : (mordell (1:ℂ)).Nonsingular z w} (hx : Coord ψ x z) (hy : Coord ψ y w) :
      Aff ψ (.some x y h) (.some z w h')

namespace Aff

variable {ψ : A →ₐ[ℂ] ℂ} {P P' : EP (1:K)} {Q Q' : EP (1:ℂ)}

theorem neg (hp : Aff ψ P Q) : Aff ψ (-P) (-Q) := by
  cases hp with
  | some hx hy =>
    rw [Affine.Point.neg_some, Affine.Point.neg_some]
    refine Aff.some hx ?_
    simpa only [mordell, Affine.negY, zero_mul, sub_zero] using hy.neg

variable [IsFractionRing A K] [DecidableEq K]

theorem chord (hp : Aff ψ P Q) (hp' : Aff ψ P' Q') (h1 : Q ≠ Q') (h2 : Q ≠ -Q') :
    Aff ψ (P+P') (Q+Q') := by
  cases hp with
  | @some x y z w h h' hx hy =>
    cases hp' with
    | @some a b c d k k' ha hb =>
      have hz : z ≠ c := fun he => ((Affine.Point.X_eq_iff (h₁ := h') (h₂ := k')).mp he).elim h1 h2
      have hx' : x ≠ a := fun he => hz ((he ▸ hx : Coord ψ a z).unique ha)
      have hsl : Coord ψ ((mordell (1:K)).slope x a y b) ((mordell (1:ℂ)).slope z c w d) := by
        rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hz]
        exact (hy.sub hb).div (hx.sub ha) (sub_ne_zero.mpr hz)
      rw [Affine.Point.add_of_X_ne hx', Affine.Point.add_of_X_ne hz]
      have hnew := (hsl.sq.sub hx).sub ha
      refine Aff.some ?_ ?_
      · simpa only [mordell, Affine.addX, zero_mul, add_zero, sub_zero] using hnew
      · simpa only [mordell, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
          zero_mul, add_zero, sub_zero] using ((hsl.mul (hnew.sub hx)).add hy).neg

variable [Algebra ℂ K] [IsScalarTower ℂ A K]

omit [IsFractionRing A K] in
theorem const (ψ : A →ₐ[ℂ] ℂ) {R : EP (1:ℂ)} (h : R ≠ 0) :
    Aff ψ (emb (K := K) R) R := by
  cases R with
  | zero => exact (h rfl).elim
  | some x y hr =>
    rw [emb_some]
    exact Aff.some (Coord.const ψ x) (Coord.const ψ y)

theorem const_eq {R : EP (1:ℂ)} (hp : Aff ψ (emb (K := K) R) Q) : R = Q := by
  cases R with
  | zero =>
    rw [← Affine.Point.zero_def, map_zero, Affine.Point.zero_def] at hp
    cases hp
  | some x y hr =>
    rw [emb_some] at hp
    cases hp with
    | some hx hy =>
      exact Affine.Point.some.injEq .. |>.mpr
        ⟨(Coord.const ψ x).unique hx, (Coord.const ψ y).unique hy⟩

end Aff
end MixPow.Ell.Reduce

end

/- EllReduceGroup -/
section

/-! Specialization as an additive relation. Given two translated charts,
translate the first one once more so that both required chords are defined.
Each excluded equality rules out at most one auxiliary point. -/

open WeierstrassCurve Filter
namespace MixPow.Ell
namespace Reduce

theorem infinite_complex : Infinite (EP (1:ℂ)) := by
  have hpoint (x : ℂ) : ∃ y : ℂ, (mordell (1:ℂ)).Nonsingular x y := by
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+1) (by decide : 0 < 2)
    refine ⟨y, ?_⟩
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp only [zero_mul, mul_zero, add_zero, zero_sub, hy, true_and]
    by_cases hx : x = 0
    · have hn : y ≠ 0 := by
        intro he
        rw [he, hx] at hy
        norm_num at hy
      exact Or.inr (mul_ne_zero (by norm_num) hn)
    · exact Or.inl (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))
  choose y hy using hpoint
  exact Infinite.of_injective (fun x => Affine.Point.some x (y x) (hy x))
    fun _ _ h => (Affine.Point.some.inj h).1

theorem avoid (L M : EP (1:ℂ)) :
    ∃ D : EP (1:ℂ), D ≠ 0 ∧ L ≠ D ∧ L ≠ -D ∧ L+D ≠ M ∧ L+D ≠ -M := by
  let : Infinite (EP (1:ℂ)) := infinite_complex
  have h : ∀ᶠ D in cofinite, D ≠ 0 ∧ D ≠ L ∧ D ≠ -L ∧ D ≠ M-L ∧ D ≠ -M-L :=
    (eventually_cofinite_ne _).and <| (eventually_cofinite_ne _).and <|
      (eventually_cofinite_ne _).and <| (eventually_cofinite_ne _).and (eventually_cofinite_ne _)
  obtain ⟨D,hD,h₁,h₂,h₃,h₄⟩ := h.exists
  refine ⟨D,hD,Ne.symm h₁,fun he => h₂ ?_,fun he => h₃ ?_,fun he => h₄ ?_⟩
  · rw [he, neg_neg]
  · rw [← he]
    abel
  · rw [← he]
    abel

end Reduce

open Reduce

variable {A K : Type*} [CommRing A] [Algebra ℂ A] [Field K] [Algebra A K]
    [Algebra ℂ K] [DecidableEq K]

def Specializes (ψ : A →ₐ[ℂ] ℂ) (P : EP (1:K)) (Q : EP (1:ℂ)) : Prop :=
  ∃ C : EP (1:ℂ), Aff ψ (P + emb C) (Q + C)

namespace Specializes
variable {ψ : A →ₐ[ℂ] ℂ} {P P' : EP (1:K)} {Q Q' : EP (1:ℂ)}

theorem affine (h : Aff ψ P Q) : Specializes ψ P Q :=
  ⟨0, by simpa only [map_zero, add_zero] using h⟩

theorem some (ψ : A →ₐ[ℂ] ℂ) {a b : A}
    {h : (mordell (1:K)).Nonsingular (algebraMap A K a) (algebraMap A K b)}
    {h' : (mordell (1:ℂ)).Nonsingular (ψ a) (ψ b)} :
    Specializes ψ (.some _ _ h) (.some _ _ h') :=
  affine <| Aff.some (Coord.of_ring ψ a) (Coord.of_ring ψ b)

theorem neg (h : Specializes ψ P Q) : Specializes ψ (-P) (-Q) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨-C,?_⟩
  rw [map_neg, ← neg_add, ← neg_add]
  exact hC.neg

variable [IsScalarTower ℂ A K]

theorem zero (ψ : A →ₐ[ℂ] ℂ) : Specializes ψ (0 : EP (1:K)) 0 := by
  obtain ⟨D,hD,_⟩ := avoid 0 0
  exact ⟨D, by simpa only [zero_add] using Aff.const (K := K) ψ hD⟩

variable [IsFractionRing A K]

theorem add (h : Specializes ψ P Q) (h' : Specializes ψ P' Q') :
    Specializes ψ (P+P') (Q+Q') := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨C',hC'⟩ := h'
  obtain ⟨D,hD,h₁,h₂,h₃,h₄⟩ := avoid (Q+C) (Q'+C')
  have H := (hC.chord (Aff.const ψ hD) h₁ h₂).chord hC' h₃ h₄
  refine ⟨C+D+C', ?_⟩
  rw [map_add, map_add,
    show P + P' + (emb C + emb D + emb C') = P + emb C + emb D + (P' + emb C') by abel,
    show Q + Q' + (C+D+C') = Q+C+D+(Q'+C') by abel]
  exact H

theorem eq_of_emb {R : EP (1:ℂ)} (h : Specializes ψ P Q) (he : P = emb R) : Q = R := by
  obtain ⟨C,hC⟩ := h
  rw [he, ← map_add] at hC
  exact add_right_cancel hC.const_eq.symm

end Specializes
end MixPow.Ell

end

/- EllReduce -/
section

/-! An integral linear dependence with constant value on the generic curve
holds at every point of the chosen affine family, including the exceptional
points of individual chord formulas. -/

namespace MixPow.Ell
open WeierstrassCurve

variable {A K : Type*} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
    [Algebra A K] [IsScalarTower ℂ A K] [IsFractionRing A K] [DecidableEq K]

namespace Specializes

def subgroup (ψ : A →ₐ[ℂ] ℂ) : AddSubgroup (EP (1:K) × EP (1:ℂ)) :=
  { carrier := {p | Specializes ψ p.1 p.2},
    zero_mem' := zero ψ, add_mem' := fun h h' => add h h',
    neg_mem' := fun h => neg h }

variable {ψ : A →ₐ[ℂ] ℂ}

theorem zsmul {P : EP (1:K)} {Q : EP (1:ℂ)} (h : Specializes ψ P Q) (u : ℤ) :
    Specializes ψ (u • P) (u • Q) :=
  (subgroup (K := K) ψ).zsmul_mem (x := (P,Q)) h u

theorem sum {ι : Type*} (s : Finset ι) {P : ι → EP (1:K)} {Q : ι → EP (1:ℂ)}
    (h : ∀ i ∈ s, Specializes ψ (P i) (Q i)) :
    Specializes ψ (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  have H : Specializes ψ (∑ i ∈ s, (P i, Q i)).1 (∑ i ∈ s, (P i, Q i)).2 :=
    (subgroup (K := K) ψ).sum_mem (f := fun i => (P i, Q i)) h
  simpa only [Prod.fst_sum, Prod.snd_sum] using H

end Specializes

theorem reduce_sum (ψ : A →ₐ[ℂ] ℂ) (x y : Slot → A)
    (h : ∀ i, (mordell (1:K)).Nonsingular (algebraMap A K (x i)) (algebraMap A K (y i)))
    (h' : ∀ i, (mordell (1:ℂ)).Nonsingular (ψ (x i)) (ψ (y i)))
    (u : Slot → ℤ) (T : EP (1:ℂ))
    (he : (∑ i, u i • Affine.Point.some _ _ (h i)) = emb T) :
    (∑ i, u i • Affine.Point.some _ _ (h' i)) = T := by
  refine Specializes.eq_of_emb (ψ := ψ) ?_ he
  refine Specializes.sum _ fun i _ => ?_
  exact (Specializes.some ψ (h := h i) (h' := h' i)).zsmul (u i)

end MixPow.Ell

end
