import Conjectures.Goldbach.Anon16Fermat7p11.Part2Curves

noncomputable section
namespace F711.D4
open NumberField

abbrev θ : 𝓞 K := ⟨t,t_int⟩
def π₇ : 𝓞 K := 2-θ
def prime7 := Ideal.span {π₇}
def ε : 𝓞 K := θ^2-2*θ+1

theorem cubic_θ : θ^3+θ^2-2*θ-1 = 0 := by
  apply RingOfIntegers.ext
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_zero]
  exact cubic

theorem ε_unit : IsUnit ε := by
  apply IsUnit.of_mul_eq_one (3*θ^2+7*θ+3)
  unfold ε
  linear_combination (3*θ-2)*cubic_θ

theorem ramification : π₇^3 = 7*ε := by
  unfold π₇ ε
  linear_combination -cubic_θ

theorem prime7_cube : prime7^3 = Ideal.span {(7:𝓞 K)} := by
  rw [prime7,Ideal.span_singleton_pow,ramification,
    ← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr ε_unit,
    Ideal.mul_top]

theorem size7 : Ideal.absNorm prime7 = 7 := by
  apply (show Odd 3 by decide).pow_injective
  dsimp only
  rw [← map_pow,prime7_cube]
  simpa [RingOfIntegers.rank,F711.degree] using (Ideal.absNorm_span_natCast (S := 𝓞 K) 7)

theorem maximal7 : prime7.IsMaximal := by
  have hp : Prime π₇ := Ideal.prime_of_irreducible_absNorm_span
    (show Irreducible (Ideal.absNorm prime7) by
      rw [size7]; exact (Nat.prime_iff.mp (by decide : Nat.Prime 7)).irreducible)
  exact (Ideal.isPrime_span_singleton_of_prime hp).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)

def coeff : 𝓞 K := -(4*(20*θ^2+11*θ-45))

theorem model (x y : K) : OnD4 x y ↔ y^2 = (coeff : K)*x^11+1 := by
  simp only [coeff,OnD4,map_neg,map_mul,map_sub,map_add,map_ofNat,map_pow,neg_mul]
  rw [sub_eq_add_neg,add_comm (1:K)]
  rfl

theorem residue_coeff {k : Type} [Field k] [CharP k 7] (ρ : 𝓞 K →+* k) :
    ρ coeff = 3 := by
  have h7 : (7:k) = 0 := CharP.cast_eq_zero k 7
  have h : ρ θ = 2 := by
    have h0 : ρ π₇ = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      rw [← map_pow,ramification,map_mul,map_ofNat,h7,zero_mul]
    rw [π₇,map_sub,map_ofNat,sub_eq_zero] at h0
    exact h0.symm
  simp only [coeff,map_neg,map_mul,map_ofNat,map_sub,map_add,map_pow,h]
  linear_combination -33*h7

/-- The two affine charts have no singular point, including at infinity. -/
theorem smooth7 {k : Type} [Field k] [CharP k 7] (ρ : 𝓞 K →+* k) :
    (∀ x y : k, y^2 = ρ coeff*x^11+1 → 2*y = 0 → 11*ρ coeff*x^10 ≠ 0) ∧
    (∀ u w : k, w^2 = ρ coeff*u+u^12 → 2*w = 0 → ρ coeff+12*u^11 ≠ 0) := by
  have nz (n : ℕ) (hn : ¬ 7 ∣ n) : (n:k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 7 n).mp hn
  have h2 : (2:k) ≠ 0 := nz 2 (by decide)
  have h11 : (11:k) ≠ 0 := nz 11 (by decide)
  have ha : ρ coeff ≠ 0 := by rw [residue_coeff]; exact nz 3 (by decide)
  constructor
  · intro x y he hy
    have hy0 := (mul_eq_zero.mp hy).resolve_left h2
    have hx : x ≠ 0 := by
      intro h
      simp [h,hy0] at he
    exact mul_ne_zero (mul_ne_zero h11 ha) (pow_ne_zero _ hx)
  · intro u w he hw hz
    have hw0 := (mul_eq_zero.mp hw).resolve_left h2
    rw [hw0,zero_pow (by decide : 2 ≠ 0)] at he
    by_cases hu : u = 0
    · simp [hu,ha] at hz
    have hu' : u * (ρ coeff+u^11) = 0 := by linear_combination -he
    have hl := (mul_eq_zero.mp hu').resolve_left hu
    apply mul_ne_zero h11 ha
    linear_combination 12*hl - hz

theorem good7 :
    let _ := maximal7
    let _ := Ideal.Quotient.field prime7
    Nat.card (𝓞 K ⧸ prime7) = 7 ∧ CharP (𝓞 K ⧸ prime7) 7 := by
  intro _ _
  refine ⟨by rw [← Ideal.absNorm_eq_natCard, size7], ?_⟩
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr
  rw [← map_natCast (Ideal.Quotient.mk prime7), Ideal.Quotient.eq_zero_iff_mem, ← size7]
  exact Ideal.absNorm_mem _

/-- Projection onto Y is bijective for residue extensions of degrees one
through five. The missing point at infinity contributes one. -/
theorem counts7 {k : Type} [Field k] [Finite k] [CharP k 7] (ρ : 𝓞 K →+* k)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 5) (hc : Nat.card k = 7^n) :
    Nat.card {z : k × k // z.2^2 = ρ coeff*z.1^11+1} + 1 = 7^n+1 := by
  have ha : ρ coeff ≠ 0 := by
    rw [residue_coeff]
    exact mt (CharP.cast_eq_zero_iff k 7 3).mp (by decide)
  have hu : (Nat.card kˣ).Coprime 11 := by
    rw [Nat.card_units,hc]
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> decide
  have hp : Function.Bijective (fun x : k => x^11) := by
    apply Finite.surjective_iff_bijective.mp
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨u,he⟩ := hu.pow_left_bijective.surjective (Units.mk0 z hz)
    exact ⟨u,congrArg Units.val he⟩
  let proj : {z : k × k // z.2^2 = ρ coeff*z.1^11+1} → k := fun z => z.val.2
  have hproj : Function.Bijective proj := by
    constructor
    · rintro ⟨⟨x,v⟩,hx⟩ ⟨⟨y,w⟩,hy⟩ he
      change v = w at he
      subst w
      have heq : ρ coeff*x^11 + 1 = ρ coeff*y^11 + 1 := hx.symm.trans hy
      have he' : x = y := hp.injective (mul_left_cancel₀ ha (add_right_cancel heq))
      subst y
      rfl
    · intro v
      obtain ⟨x,hx⟩ := hp.surjective ((v^2-1)/ρ coeff)
      refine ⟨(⟨(x,v),?_⟩ : {z : k × k // z.2^2 = ρ coeff*z.1^11+1}),rfl⟩
      change v^2 = ρ coeff*x^11+1
      rw [show x^11 = _ from hx, mul_div_cancel₀ _ ha, sub_add_cancel]
  rw [Nat.card_congr (Equiv.ofBijective proj hproj), hc]

end F711.D4
end
