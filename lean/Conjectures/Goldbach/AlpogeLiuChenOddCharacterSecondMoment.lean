import Mathlib

open Finset
open scoped ComplexConjugate

namespace OddCharacterMoment

-- A fixed unit residue contributes exactly its own squared mass, even at modulus one.
private lemma parseval {m : ℕ} [NeZero m] (U : Finset (ZMod m))
    (hu : ∀ r ∈ U, IsUnit r) (v : ZMod m → ℂ) :
    (∑ χ : DirichletCharacter ℂ m, ‖∑ r ∈ U, v r * χ r‖^2) / (m.totient : ℝ) =
      ∑ r ∈ U, ‖v r‖^2 := by
  have hp : (m.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  have hstar (χ : DirichletCharacter ℂ m) (r : ZMod m) (hr : r ∈ U) :
      conj (χ r) = χ r⁻¹ := by
    obtain ⟨u, rfl⟩ := hu r hr
    change star (χ (u : ZMod m)) = _
    rw [MulChar.star_apply', MulChar.inv_apply, ZMod.inv_coe_unit, Ring.inverse_unit]
  have hsq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = conj z * z := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [div_eq_iff hp]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hsq, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  calc
    _ = ∑ s ∈ U, conj (v r) * v s * (if r = s then (m.totient : ℂ) else 0) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hu r hr) s, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [hstar χ r hr]
      ring
    _ = _ := by simp [mul_ite, hr]

-- Taking the quotient after translation by A is injective on each odd fiber.
private lemma countFiber {m A B : ℕ} [NeZero m] {S : Finset ℕ}
    (hm : Odd m) (hS : ∀ n ∈ S, n ∈ Icc A B ∧ Odd n) (r : ZMod m) :
    #(S.filter (fun (n : ℕ) => (n : ZMod m) = r)) ≤ (B-A)/(2*m) + 1 := by
  refine (card_le_card_of_injOn (t := range ((B-A)/(2*m)+1))
    (fun n => (n-A)/(2*m)) ?_ ?_).trans_eq (card_range _)
  · intro n hn
    have h := (mem_Icc.mp (hS n (mem_filter.mp hn).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right h A)))
  · intro n hn k hk hq
    obtain ⟨hnS, hnr⟩ := mem_filter.mp hn
    obtain ⟨hkS, hkr⟩ := mem_filter.mp hk
    obtain ⟨hnI, hno⟩ := hS n hnS
    obtain ⟨hkI, hko⟩ := hS k hkS
    have hen : Nat.ModEq (2*m) n k := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hm)]
      exact ⟨(Nat.odd_iff.mp hno).trans (Nat.odd_iff.mp hko).symm,
        (ZMod.natCast_eq_natCast_iff _ _ _).mp (hnr.trans hkr.symm)⟩
    have hl := (mem_Icc.mp hnI).1
    have hr := (mem_Icc.mp hkI).1
    have hmod : (n-A) % (2*m) = (k-A) % (2*m) := hen.sub_right hl hr
    have hdiv := Nat.div_add_mod (n-A) (2*m)
    change (n-A)/(2*m) = (k-A)/(2*m) at hq
    rw [hq, hmod, Nat.div_add_mod] at hdiv
    omega

private lemma energy (T : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ n ∈ T, c n‖^2 ≤ (T.card : ℝ) * ∑ n ∈ T, ‖c n‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T c) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun n => ‖c n‖)

end OddCharacterMoment
open OddCharacterMoment

theorem Conjectures.Goldbach.AlpogeLiuChenOddCharacterSecondMoment : (by
  classical
  exact
    ∀ (m A B : ℕ) [NeZero m] (c : ℕ → ℂ), Odd m → A ≤ B →
      (∀ n ∈ Finset.Icc A B, ¬Odd n → c n=0) →
      (∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ Finset.Icc A B, c n*χ n‖^2) /
        (m.totient : ℝ) ≤
        (1+((B-A)/(2*m) : ℕ) : ℝ) * ∑ n ∈ Finset.Icc A B, ‖c n‖^2) := by
  classical
  intro m A B _ c hm _ hc
  let U := (univ : Finset (ZMod m)).filter IsUnit
  let S := (Icc A B).filter (fun n : ℕ => Odd n ∧ IsUnit (n : ZMod m))
  let f : ℕ → ZMod m := fun n => (n : ZMod m)
  let T : ZMod m → Finset ℕ := fun r => S.filter (fun n => f n = r)
  let v : ZMod m → ℂ := fun r => ∑ n ∈ T r, c n
  have hu (r) (hr : r ∈ U) : IsUnit r := (mem_filter.mp hr).2
  have hf (n) (hn : n ∈ S) : f n ∈ U :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hn).2.2⟩
  have hsub : S ⊆ Icc A B := filter_subset _ _
  have hS (n) (hn : n ∈ S) : n ∈ Icc A B ∧ Odd n := ⟨hsub hn, (mem_filter.mp hn).2.1⟩
  have splitSum (χ : DirichletCharacter ℂ m) :
      (∑ n ∈ Icc A B, c n * χ n) = ∑ r ∈ U, v r * χ r := by
    calc
      _ = ∑ n ∈ S, c n * χ n := by
        symm
        refine sum_subset hsub fun n hn hnS => ?_
        by_cases ho : Odd n
        · have hnU : ¬IsUnit (n : ZMod m) := fun h => hnS (mem_filter.mpr ⟨hn,ho,h⟩)
          rw [MulChar.map_nonunit _ hnU, mul_zero]
        · rw [hc n hn ho, zero_mul]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to hf]
        refine sum_congr rfl fun r _ => ?_
        dsimp only [v, T]
        rw [sum_mul]
        refine sum_congr rfl fun n hn => ?_
        have he : (n : ZMod m) = r := (mem_filter.mp hn).2
        rw [he]
  let D : ℝ := 1 + ((B-A)/(2*m) : ℕ)
  simp_rw [splitSum]
  rw [parseval U hu v]
  calc
    _ ≤ ∑ r ∈ U, D * ∑ n ∈ T r, ‖c n‖^2 := by
      refine sum_le_sum fun r _ => (energy (T r) c).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
      have hcard : (T r).card ≤ 1 + (B-A)/(2*m) := by
        rw [Nat.add_comm]
        exact countFiber hm hS r
      dsimp only [D]
      exact_mod_cast hcard
    _ = D * ∑ n ∈ S, ‖c n‖^2 := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hf (fun n => ‖c n‖^2)]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ D by unfold D; positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
