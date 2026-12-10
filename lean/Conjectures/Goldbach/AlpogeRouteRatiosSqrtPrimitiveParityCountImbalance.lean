import Mathlib

/-!
# Primitive parity counts

Group the signed character sum at minus one by conductor. Orthogonality
leaves precisely the moduli one and two. Inverting this divisor sum gives
two Möbius terms, which cancel when two divides the level exactly once.

The change-of-level bijection below is adapted from kronos-00,
GouRatiosPointwiseContinuation/ConductorDecomposition, a606aaa77,
conductor_fiber and sum_induced, Apache-2.0.
-/

open scoped Classical
open Finset ArithmeticFunction
namespace PrimitiveParityDifference
noncomputable section

def inducedSum (N:ℕ) [NeZero N] (F:DirichletCharacter ℂ N→ℂ) (d:ℕ) : ℂ :=
  if hd:d∣N then
    ∑ψ∈Finset.univ.filter (fun ψ:DirichletCharacter ℂ d=>ψ.IsPrimitive),F (ψ.changeLevel hd)
  else 0

theorem conductor_fiber (N d:ℕ) [NeZero N] (hd:d∣N) (F:DirichletCharacter ℂ N→ℂ) :
    (∑χ∈Finset.univ.filter (fun χ:DirichletCharacter ℂ N=>χ.conductor=d),F χ)=inducedSum N F d := by
  rw [inducedSum, dite_eq_left hd]
  symm
  apply Finset.sum_bij (fun ψ _=>ψ.changeLevel hd)
  · intro ψ hψ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hψ ⊢
    rw [DirichletCharacter.conductor_changeLevel]
    exact hψ
  · intro a _ b _ hab
    exact DirichletCharacter.changeLevel_injective hd hab
  · intro χ hχ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hχ
    have hm:d∈χ.conductorSet:=by rw [DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd,hχ]
    obtain ⟨_,ψ,hψ⟩:=hm
    refine ⟨ψ,?_,hψ.symm⟩
    rw [hψ,DirichletCharacter.conductor_changeLevel] at hχ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hχ⟩
  · intros; rfl

theorem sum_induced (N:ℕ) [NeZero N] (F:DirichletCharacter ℂ N→ℂ) :
    ∑d∈N.divisors,inducedSum N F d=∑χ:DirichletCharacter ℂ N,F χ := by
  calc
    _ = ∑d∈N.divisors,∑χ∈Finset.univ.filter (fun χ:DirichletCharacter ℂ N=>χ.conductor=d),F χ := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (conductor_fiber N d (Nat.dvd_of_mem_divisors hd) F).symm
    _ = _ := by
      apply Finset.sum_fiberwise_of_maps_to
      intro χ _
      exact Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne N⟩


def signed (q : ℕ) : ℂ :=
  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
    χ (-1 : ZMod q)

def small (q : ℕ) : ℂ :=
  (if q = 1 then 1 else 0) + (if q = 2 then 1 else 0)

theorem sum_signed (q : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors, signed d = small q := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu : IsCoprime (-1 : ℤ) (q : ℤ) := ⟨-1, 0, by ring⟩
  have he (d : ℕ) (hd : d ∈ q.divisors) :
      signed d = inducedSum q (fun χ => χ (-1)) d := by
    rw [signed, inducedSum, dite_eq_left (Nat.dvd_of_mem_divisors hd)]
    apply Finset.sum_congr rfl
    intro ψ _
    simpa using (DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ
      (Nat.dvd_of_mem_divisors hd) hu).symm
  rw [Finset.sum_congr rfl he, sum_induced, DirichletCharacter.sum_characters_eq]
  simp only [ZMod.neg_one_eq_one_iff, small]
  by_cases h1 : q = 1
  · subst q
    norm_num
  by_cases h2 : q = 2
  · subst q
    norm_num
  simp [h1, h2]

theorem signed_formula (q : ℕ) (hq : 0 < q) :
    signed q = (moebius q : ℂ) + (if 2 ∣ q then (moebius (q/2) : ℂ) else 0) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := signed) (g := small)).mp sum_signed q hq
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i : ℂ) * small j)]
  simp only [small, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hq.ne']

theorem small_bound (q : ℕ) :
    |moebius q + (if 2 ∣ q then moebius (q/2) else 0)| ≤ 1 := by
  by_cases h : 2 ∣ q
  · rw [ite_eq_left h]
    have he : 2 * (q / 2) = q := Nat.mul_div_cancel' h
    by_cases hd : 2 ∣ q/2
    · have hs : ¬Squarefree q := by
        intro hs
        exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
          (he ▸ Nat.mul_dvd_mul_left 2 hd)
      rw [moebius_eq_zero_of_not_squarefree hs, zero_add]
      exact abs_moebius_le_one
    · have hc := Nat.prime_two.coprime_iff_not_dvd.mpr hd
      have hm := isMultiplicative_moebius.map_mul_of_coprime hc
      rw [he, moebius_apply_prime Nat.prime_two] at hm
      rw [hm]
      simp
  · rw [ite_eq_right h, add_zero]
    exact abs_moebius_le_one

theorem count_as_sum (q : ℕ) :
    ((((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = 1)).card : ℤ) -
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = -1)).card : ℤ) : ℤ) : ℂ) = signed q := by
  push_cast
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib, signed, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  rcases χ.even_or_odd with he | ho
  · change χ (-1) = 1 at he
    by_cases hp : χ.IsPrimitive <;> norm_num [he, hp]
  · change χ (-1) = -1 at ho
    by_cases hp : χ.IsPrimitive <;> norm_num [ho, hp]

end
end PrimitiveParityDifference

open PrimitiveParityDifference

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveParityCountImbalance : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      let evens := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = 1)
      let odds := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        χ.IsPrimitive ∧ χ (-1 : ZMod q) = -1)
      let difference : ℤ := (evens.card : ℤ)-(odds.card : ℤ)
      difference = ArithmeticFunction.moebius q +
        (if 2 ∣ q then ArithmeticFunction.moebius (q/2) else 0) ∧
      |difference| ≤ 1) := by
  intro q _ hq
  dsimp only
  have h := (count_as_sum q).trans (signed_formula q (by omega))
  have aux (m : ℤ) (hm : (m : ℂ) = (moebius q : ℂ) +
      (if 2 ∣ q then (moebius (q/2) : ℂ) else 0)) :
      m = moebius q + (if 2 ∣ q then moebius (q/2) else 0) ∧ |m| ≤ 1 := by
    have eq : m = moebius q + (if 2 ∣ q then moebius (q/2) else 0) := by
      apply Int.cast_injective (α := ℂ)
      rw [hm, Int.cast_add]
      by_cases h₂ : 2 ∣ q <;> simp [h₂]
    exact ⟨eq, by rw [eq]; exact small_bound q⟩
  exact aux _ h
