import Mathlib

namespace GBDiag

open Finset
open scoped BigOperators

section Helpers

variable {ι : Type*} [DecidableEq ι] {p : ℕ}

private def shift1 (i : ι) (u : ZMod p) (z : ι → ZMod p) : ι → ZMod p :=
  Function.update z i (z i + u)

private lemma shift1_neg_cancel (i : ι) (u : ZMod p) (z : ι → ZMod p) :
    shift1 i (-u) (shift1 i u z) = z := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [shift1]
  · simp [shift1, hk]

private def shift2 (i j : ι) (u v : ZMod p) (z : ι → ZMod p) : ι → ZMod p :=
  Function.update (Function.update z i (z i + u)) j (z j + v)

private lemma shift2_neg_cancel (i j : ι) (hij : i ≠ j) (u v : ZMod p) (z : ι → ZMod p) :
    shift2 i j (-u) (-v) (shift2 i j u v z) = z := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [shift2, Function.update_apply]
  · by_cases hki : k = i
    · subst hki
      simp [shift2, hij]
    · simp [shift2, Function.update_apply, hkj, hki]

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p : ℕ} [Fact p.Prime]

theorem localFiber_one (L : (ι → ZMod p) → ZMod p)
    (i : ι) (a : ZMod p) (ha : a ≠ 0)
    (h : ∀ z b, L (Function.update z i b) = L z + (b - z i) * a) :
    ((univ.filter (fun z => L z = 0)).card : ℝ) / (p : ℝ)^Fintype.card ι = 1 / p := by
  have hshift : ∀ (u : ZMod p) (z : ι → ZMod p), L (shift1 i u z) = L z + u * a := by
    intro u z
    rw [shift1, h]
    ring
  have hfiber : ∀ y : ZMod p,
      (univ.filter (fun z => L z = y)).card = (univ.filter (fun z => L z = 0)).card := by
    intro y
    let u : ZMod p := y * a⁻¹
    have hua : u * a = y := by
      dsimp [u]
      rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
    refine Finset.card_bij'
      (fun z _ => shift1 i (-u) z)
      (fun z _ => shift1 i u z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [hshift, hz, neg_mul, hua, add_neg_cancel]
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [hshift, hz, zero_add, hua]
    · intro z _
      simpa [neg_neg] using shift1_neg_cancel i (-u) z
    · intro z _
      exact shift1_neg_cancel i u z
  have hsum : (univ : Finset (ι → ZMod p)).card =
      ∑ y ∈ (univ : Finset (ZMod p)), (univ.filter (fun z => L z = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := L) (t := univ) (fun _ _ => mem_univ _)
  have hcard : p * (univ.filter (fun z => L z = 0)).card = p ^ Fintype.card ι := by
    have h1 : (univ : Finset (ι → ZMod p)).card = p ^ Fintype.card ι := by
      simp [ZMod.card]
    rw [h1] at hsum
    simp_rw [hfiber] at hsum
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
    exact hsum.symm
  have hcardR :
      (p : ℝ) * ((univ.filter (fun z => L z = 0)).card : ℝ) = (p : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hcard
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [div_eq_div_iff (pow_ne_zero _ hp) hp]
  linarith

theorem localFiber_two (L U : (ι → ZMod p) → ZMod p)
    (i j : ι) (hij : i ≠ j) (a b c d : ZMod p) (hd : a*d - b*c ≠ 0)
    (ha : ∀ z x, L (Function.update z i x) = L z + (x - z i) * a)
    (hb : ∀ z x, L (Function.update z j x) = L z + (x - z j) * b)
    (hc : ∀ z x, U (Function.update z i x) = U z + (x - z i) * c)
    (he : ∀ z x, U (Function.update z j x) = U z + (x - z j) * d) :
    ((univ.filter (fun z => L z = 0 ∧ U z = 0)).card : ℝ) / (p : ℝ)^Fintype.card ι = 1 / (p : ℝ)^2 := by
  have hshiftL : ∀ (u v : ZMod p) (z : ι → ZMod p),
      L (shift2 i j u v z) = L z + u * a + v * b := by
    intro u v z
    rw [shift2, hb, ha]
    have hzj : Function.update z i (z i + u) j = z j := by
      simp [hij.symm]
    rw [hzj]
    ring
  have hshiftU : ∀ (u v : ZMod p) (z : ι → ZMod p),
      U (shift2 i j u v z) = U z + u * c + v * d := by
    intro u v z
    rw [shift2, he, hc]
    have hzj : Function.update z i (z i + u) j = z j := by
      simp [hij.symm]
    rw [hzj]
    ring
  have hfiber : ∀ y : ZMod p × ZMod p,
      (univ.filter (fun z => (L z, U z) = y)).card =
        (univ.filter (fun z => L z = 0 ∧ U z = 0)).card := by
    intro y
    let Δ : ZMod p := a * d - b * c
    let u : ZMod p := (d * y.1 - b * y.2) * Δ⁻¹
    let v : ZMod p := (-c * y.1 + a * y.2) * Δ⁻¹
    have huvL : u * a + v * b = y.1 := by
      have h1 : u * a + v * b = y.1 * (Δ * Δ⁻¹) := by
        dsimp [u, v, Δ]
        ring
      rw [h1, mul_inv_cancel₀ hd, mul_one]
    have huvU : u * c + v * d = y.2 := by
      have h1 : u * c + v * d = y.2 * (Δ * Δ⁻¹) := by
        dsimp [u, v, Δ]
        ring
      rw [h1, mul_inv_cancel₀ hd, mul_one]
    refine Finset.card_bij'
      (fun z _ => shift2 i j (-u) (-v) z)
      (fun z _ => shift2 i j u v z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hz ⊢
      rcases hz with ⟨hLz, hUz⟩
      constructor
      · rw [hshiftL, hLz]
        calc y.1 + -u * a + -v * b = y.1 - (u * a + v * b) := by ring
        _ = 0 := by rw [huvL, sub_self]
      · rw [hshiftU, hUz]
        calc y.2 + -u * c + -v * d = y.2 - (u * c + v * d) := by ring
        _ = 0 := by rw [huvU, sub_self]
    · intro z hz
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hz ⊢
      rcases hz with ⟨hLz, hUz⟩
      constructor
      · rw [hshiftL, hLz, zero_add, huvL]
      · rw [hshiftU, hUz, zero_add, huvU]
    · intro z _
      simpa [neg_neg] using shift2_neg_cancel i j hij (-u) (-v) z
    · intro z _
      exact shift2_neg_cancel i j hij u v z
  have hsum : (univ : Finset (ι → ZMod p)).card =
      ∑ y ∈ (univ : Finset (ZMod p × ZMod p)),
        (univ.filter (fun z => (L z, U z) = y)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun z => (L z, U z)) (t := univ) (fun _ _ => mem_univ _)
  have hcard : p ^ 2 * (univ.filter (fun z => L z = 0 ∧ U z = 0)).card = p ^ Fintype.card ι := by
    have h1 : (univ : Finset (ι → ZMod p)).card = p ^ Fintype.card ι := by
      simp [ZMod.card]
    rw [h1] at hsum
    simp_rw [hfiber] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, ← sq] at hsum
    exact hsum.symm
  have hcardR :
      (p : ℝ) ^ 2 * ((univ.filter (fun z => L z = 0 ∧ U z = 0)).card : ℝ) =
        (p : ℝ) ^ Fintype.card ι := by
    exact_mod_cast hcard
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero 2 hp)]
  linarith

end GBDiag
