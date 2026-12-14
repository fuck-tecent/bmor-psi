import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Lattice104

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

variable {I J : Idl}

theorem max_prime (hp : Prime I) : I.IsMaximal :=
  ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero

theorem coprime_distinct (hi : Prime I) (hj : Prime J) (hne : I ≠ J) :
    IsCoprime I J := by
  have := max_prime hi
  have := max_prime hj
  exact Ideal.isCoprime_of_isMaximal hne

theorem crt (hc : IsCoprime I J) (r : O ⧸ I) (s : O ⧸ J) :
    ∃ w : O ⧸ (I*J), ∀ a : R, red (I*J) a = w ↔ red I a = r ∧ red J a = s := by
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  refine ⟨e.symm (r,s), fun a => ?_⟩
  rw [← e.injective.eq_iff,e.apply_symm_apply]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem red_iff_dvd (I : Idl) (a : R) : red I a = 0 ↔ I ∣ prin a := by
  rw [red_zero,Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]

theorem norm_le_of_dvd (hd : I ∣ J) (hj : J ≠ 0) : I.absNorm ≤ J.absNorm :=
  Nat.le_of_dvd (norm_pos hj) (Ideal.absNorm.map_dvd hd)

theorem prime_norm (hp : Prime I) : 1 < I.absNorm := by
  have h := norm_pos hp.ne_zero
  have h1 : I.absNorm ≠ 1 := by
    intro he
    rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at he
    exact hp.not_isUnit (he.symm ▸ isUnit_one)
  omega

theorem norm_large (hp : Prime I) (hne : I ≠ ram) : 2 < I.absNorm := by
  have := prime_norm hp
  have hd : I.absNorm ≠ 2 := fun he => hne (norm_two_unique he)
  omega

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

theorem red_lower {I J : Idl} (h : I ≤ J) {x y : R} (he : red I x = red I y) :
    red J x = red J y := Ideal.Quotient.eq.mpr (h (Ideal.Quotient.eq.mp he))

theorem ram_lift : ∃ r : R, red ram r = 0 ∧ red (ram^2) r ≠ 0 := by
  have h : ¬ ram ≤ ram^2 := by
    intro he
    have hx := norm_le_of_dvd (Ideal.dvd_iff_le.mpr he) ram_nz
    rw [map_pow,ram_norm] at hx
    norm_num at hx
  by_contra! h'
  apply h
  intro a ha
  obtain ⟨r,rfl⟩ := iso.surjective a
  exact (red_zero _ _).mp (h' r ((red_zero _ _).mpr ha))

theorem ram_choice (z : R) :
    ∃ w : O ⧸ ram^2, ∀ a : R, red (ram^2) a = w →
      ¬ ram^2 ∣ prin a ∧ ¬ ram ∣ prin (z-a) := by
  obtain ⟨r,hr,hr2⟩ : ∃ r : R, red ram z ≠ red ram r ∧ red (ram^2) r ≠ 0 := by
    by_cases hz : red ram z = 0
    · have hne : red ram 1 ≠ 0 := by
        rw [ne_eq,red_zero,map_one]
        exact (Ideal.ne_top_iff_one ram).mp (max_prime ram_prime).ne_top
      refine ⟨1,by rw [hz];exact hne.symm, fun he => hne ?_⟩
      rw [← map_zero (red (ram^2))] at he
      simpa only [map_zero] using red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) he
    obtain ⟨r,hr,hs⟩ := ram_lift
    exact ⟨r,by rw [hr];exact hz,hs⟩
  refine ⟨red (ram^2) r,fun a ha => ?_⟩
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,ha,
    red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) ha]
  exact ⟨hr2,hr⟩

theorem free_choice (z : R) {I : Idl} (h : 2 < I.absNorm) :
    ∃ r : O ⧸ I, r ≠ 0 ∧ red I z ≠ r := by
  let := red_finite (I := I) (nonzero_of_norm (by omega))
  let := Fintype.ofFinite (O ⧸ I)
  by_contra! he
  have hs : univ ⊆ ({0,red I z} : Finset (O ⧸ I)) := by
    intro a _
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (fun ha => (he a ha).symm)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_univ,← Nat.card_eq_fintype_card,red_card,card_singleton] at hc
  omega

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Real

def mass (I : Idl) : ℝ := I.absNorm
def ell (I : Idl) : ℝ := log (mass I)
def invN (I : Idl) : ℝ := (mass I)⁻¹
def g (I : Idl) : ℝ := 2 * invN I

variable {I J : Idl}

theorem mass_pos (hi : I ≠ 0) : 0 < mass I := by
  unfold mass; exact_mod_cast norm_pos hi

theorem mass_one : mass 1 = 1 := by simp [mass]
theorem mass_mul (I J : Idl) : mass (I*J) = mass I * mass J := by simp [mass]
theorem mass_prod {α : Type*} (s : Finset α) (f : α → Idl) :
    mass (∏ a ∈ s, f a) = ∏ a ∈ s, mass (f a) := by simp [mass]
theorem mass_le {I J : Idl} (hd : I ∣ J) (hn : J ≠ 0) : mass I ≤ mass J := by
  unfold mass; exact_mod_cast norm_le_of_dvd hd hn

theorem invN_mul (I J : Idl) : invN (I*J) = invN I * invN J := by simp [invN,mass_mul,mul_comm]
theorem invN_pos (hi : I ≠ 0) : 0 < invN I := inv_pos.mpr (mass_pos hi)
theorem invN_nonneg (I : Idl) : 0 ≤ invN I := by unfold invN mass; positivity
theorem invN_one : invN 1 = 1 := by rw [invN,mass_one,inv_one]
theorem ell_one : ell 1 = 0 := by rw [ell,mass_one,log_one]
theorem ell_mul (hi : I ≠ 0) (hj : J ≠ 0) : ell (I*J) = ell I + ell J := by
  rw [ell,mass_mul,log_mul (mass_pos hi).ne' (mass_pos hj).ne']
  rfl

theorem ell_le {L : ℝ} (hi : I ≠ 0) : ell I ≤ L ↔ mass I ≤ exp L :=
  log_le_iff_le_exp (mass_pos hi)

theorem ell_lt {L : ℝ} (hi : I ≠ 0) : ell I < L ↔ mass I < exp L :=
  log_lt_iff_lt_exp (mass_pos hi)

theorem ell_nonneg (hi : I ≠ 0) : 0 ≤ ell I :=
  log_nonneg (mass_one.symm.le.trans (mass_le (one_dvd I) hi))

theorem prime_mass (hp : Prime I) : 1 < mass I := by unfold mass; exact_mod_cast prime_norm hp

theorem ell_pos (hp : Prime I) : 0 < ell I := log_pos (prime_mass hp)

theorem ell_ram : ell ram < 1 := by
  rw [ell_lt ram_nz,mass,ram_norm]
  push_cast
  linarith [exp_one_gt_d9]

theorem exp_ell (hi : I ≠ 0) : exp (ell I) = mass I := exp_log (mass_pos hi)

theorem ell_mono (hd : I ∣ J) (hj : J ≠ 0) : ell I ≤ ell J :=
  log_le_log (mass_pos (ne_zero_of_dvd_ne_zero hj hd)) (mass_le hd hj)

def ball (x : ℝ) : Finset Idl :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).toFinset).filter (· ≠ 0)

theorem mem_ball {x : ℝ} (hx : 0 ≤ x) : I ∈ ball x ↔ I ≠ 0 ∧ mass I ≤ x := by
  simp [ball, Nat.le_floor_iff hx, and_comm,mass]

def primes (L : ℝ) := (ball (exp L)).filter Prime
def band (B L : ℝ) := (primes L).filter fun p => B < ell p

theorem mem_primes {L : ℝ} : I ∈ primes L ↔ Prime I ∧ ell I ≤ L := by
  rw [primes,mem_filter,mem_ball (exp_pos L).le]
  exact ⟨fun h => ⟨h.2,(ell_le h.1.1).mpr h.1.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2⟩,h.1⟩⟩

theorem mem_band {B L : ℝ} : I ∈ band B L ↔ Prime I ∧ B < ell I ∧ ell I ≤ L := by
  rw [band,mem_filter,mem_primes]
  tauto

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

def modulus (s : Finset Idl) := ram^2 * ∏ p ∈ s, p

variable {s : Finset Idl}

theorem modulus_nz (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) : modulus s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ram_nz) (prod_ne_zero_iff.mpr fun p hp => (hs p hp).1.ne_zero)

theorem modulus_coprime (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) {q : Idl}
    (hq : Prime q) (hne : q ≠ ram) (hh : q ∉ s) : IsCoprime (modulus s) q :=
  (coprime_distinct ram_prime hq hne.symm).pow_left.mul_left
    (IsCoprime.prod_left fun p hp =>
      coprime_distinct (hs p hp).1 hq (by rintro rfl;exact hh hp))

theorem presieve (z : R) (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram) :
    ∃ r : O ⧸ modulus s, ∀ a : R, red (modulus s) a = r →
      (¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a)) ∧
      ∀ p ∈ s, (¬ p ∣ prin a) ∧ (¬ p ∣ prin (z-a)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show modulus ∅ = ram^2 by rw [modulus,prod_empty,mul_one]]
    simpa using ram_choice z
  | @insert p s hn ih =>
    obtain ⟨hp,hne⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Prime q ∧ q ≠ ram := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨r,hr⟩ := ih ht
    obtain ⟨u,hu,hu'⟩ := free_choice z (norm_large hp hne)
    obtain ⟨w,hw⟩ := crt (modulus_coprime ht hp hne hn) r u
    rw [show modulus (insert p s) = modulus s * p by
      rw [modulus,modulus,prod_insert hn,mul_comm p,mul_assoc]]
    refine ⟨w,fun a ha => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hw a).mp ha
    obtain ⟨h₃,h₄,h₅⟩ := hr a h₁
    refine ⟨h₃,h₄,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|h
    · rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,h₂]
      exact ⟨hu,hu'⟩
    exact h₅ q h

structure Setup (z : R) (B : ℝ) where
  threshold : 2 ≤ B
  nonzero : prin z ≠ 0
  bound : ell (prin z) ≤ B
  H : Idl
  pos : H ≠ 0
  r : O ⧸ H
  free : ∀ p : Idl, Prime p → B < ell p → IsCoprime H p
  small : ∀ a : R, red H a = r →
      (¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a)) ∧
      ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ B → (¬ p ∣ prin a) ∧ (¬ p ∣ prin (z-a))

theorem setup_exists {z : R} (hz : prin z ≠ 0) {B : ℝ} (hb : 2 ≤ B)
    (hb' : ell (prin z) ≤ B) : Nonempty (Setup z B) := by
  let s := (primes B).erase ram
  have hs : ∀ p ∈ s, Prime p ∧ p ≠ ram :=
    fun p hp => ⟨(mem_primes.mp (mem_erase.mp hp).2).1,(mem_erase.mp hp).1⟩
  obtain ⟨r,hr⟩ := presieve z hs
  refine ⟨⟨hb,hz,hb',modulus s,modulus_nz hs,r,?_,?_⟩⟩
  · intro p hp h
    exact modulus_coprime hs hp (by rintro rfl;linarith [ell_ram]) fun he =>
      h.not_ge (mem_primes.mp (mem_erase.mp he).2).2
  · intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := hr a ha
    exact ⟨h₁,h₂, fun p hp hn h => h₃ p (mem_erase.mpr ⟨hn,mem_primes.mpr ⟨hp,h⟩⟩)⟩

end Disc104
end
