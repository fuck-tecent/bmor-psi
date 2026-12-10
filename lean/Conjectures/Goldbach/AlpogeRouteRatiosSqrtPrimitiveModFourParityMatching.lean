import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveModFourParityMatchingAux

private def chi4Int (x : ZMod 4) : ℤ :=
  if x = 1 then 1 else if x = 3 then -1 else 0

private def chi4Val (x : ZMod 4) : ℂ :=
  (chi4Int x : ℂ)

private lemma chi4Int_mul (x y : ZMod 4) : chi4Int (x * y) = chi4Int x * chi4Int y := by
  revert x y
  decide

private def chi4 : DirichletCharacter ℂ 4 where
  toFun := chi4Val
  map_one' := by
    have h : chi4Int 1 = 1 := by decide
    simp [chi4Val, h]
  map_mul' := by
    intro x y
    simp only [chi4Val, chi4Int_mul, Int.cast_mul]
  map_nonunit' := by
    intro a ha
    fin_cases a
    · simp only [chi4Val, Int.cast_eq_zero]
      decide
    · exact absurd isUnit_one ha
    · simp only [chi4Val, Int.cast_eq_zero]
      decide
    · exact absurd ⟨⟨3, 3, by decide, by decide⟩, rfl⟩ ha

private lemma chi4_mul_self : chi4 * chi4 = 1 := by
  ext u
  have hu : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
    revert u
    decide
  rw [MulChar.mul_apply, MulChar.one_apply u.isUnit]
  rcases hu with h | h
  · rw [h]
    have h1 : chi4Int 1 = 1 := by decide
    change chi4Val 1 * chi4Val 1 = 1
    simp [chi4Val, h1]
  · rw [h]
    have h3 : chi4Int 3 = -1 := by decide
    change chi4Val 3 * chi4Val 3 = 1
    simp [chi4Val, h3]

private lemma chi4_neg_one : chi4 (-1 : ZMod 4) = -1 := by
  have h : chi4Int (-1 : ZMod 4) = -1 := by decide
  change (chi4Int (-1 : ZMod 4) : ℂ) = -1
  simp [h]

private lemma chi4_nat_of_coprime {n : ℕ} (hn : Nat.Coprime 4 n) :
    chi4 (n : ZMod 4) = if Nat.mod n 4 = 3 then -1 else 1 := by
  have hdiv : 4 * (n / 4) + Nat.mod n 4 = n := Nat.div_add_mod n 4
  have hcast : (n : ZMod 4) = ((Nat.mod n 4 : ℕ) : ZMod 4) := by
    calc
      (n : ZMod 4) = ((4 * (n / 4) + Nat.mod n 4 : ℕ) : ZMod 4) := by rw [hdiv]
      _ = (4 : ZMod 4) * ((n / 4 : ℕ) : ZMod 4) + ((Nat.mod n 4 : ℕ) : ZMod 4) := by
        push_cast; rfl
      _ = ((Nat.mod n 4 : ℕ) : ZMod 4) := by
        have h4z : (4 : ZMod 4) = 0 := by decide
        rw [h4z, zero_mul, zero_add]
  have hlt : Nat.mod n 4 < 4 := Nat.mod_lt n (by decide)
  have hodd : ¬ 2 ∣ n := by
    intro h2
    have hgcd : 2 ∣ Nat.gcd 4 n := Nat.dvd_gcd (by decide) h2
    rw [hn.gcd_eq_one] at hgcd
    omega
  rcases (show Nat.mod n 4 = 0 ∨ Nat.mod n 4 = 1 ∨ Nat.mod n 4 = 2 ∨ Nat.mod n 4 = 3 by omega)
    with h | h | h | h
  · exact absurd ⟨2 * (n / 4), by omega⟩ hodd
  · rw [hcast, h]
    have h1 : chi4Int 1 = 1 := by decide
    change (chi4Int 1 : ℂ) = if (1 : ℕ) = 3 then -1 else 1
    simp [h1]
  · exact absurd ⟨2 * (n / 4) + 1, by omega⟩ hodd
  · rw [hcast, h]
    have h3 : chi4Int 3 = -1 := by decide
    change (chi4Int 3 : ℂ) = if (3 : ℕ) = 3 then -1 else 1
    simp [h3]

private lemma lcm_four_eq_of_dvd_eight {d q : ℕ} (h8 : 8 ∣ q) (hlcm : Nat.lcm d 4 = q) :
    d = q := by
  have hprod : Nat.gcd d 4 * q = d * 4 := by
    rw [← hlcm]
    exact Nat.gcd_mul_lcm d 4
  obtain ⟨k, rfl⟩ := h8
  have hg4 : Nat.gcd d 4 ∣ 4 := Nat.gcd_dvd_right d 4
  have hgle : Nat.gcd d 4 ≤ 4 := Nat.le_of_dvd (by decide) hg4
  have hgpos : 0 < Nat.gcd d 4 := Nat.pos_of_dvd_of_pos hg4 (by decide)
  have hd4 : d * 4 = (2 * Nat.gcd d 4 * k) * 4 := by linarith
  have hd : d = 2 * Nat.gcd d 4 * k := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hd4
  generalize hg_eq : Nat.gcd d 4 = g at hg4 hgle hgpos hd
  interval_cases g
  · have h2d : 2 ∣ d := ⟨k, by linarith⟩
    have h2g : 2 ∣ Nat.gcd d 4 := Nat.dvd_gcd h2d (by decide)
    rw [hg_eq] at h2g
    omega
  · have h4d : 4 ∣ d := ⟨k, by linarith⟩
    have h4g : 4 ∣ Nat.gcd d 4 := Nat.dvd_gcd h4d (by decide)
    rw [hg_eq] at h4g
    omega
  · exact absurd hg4 (by decide)
  · linarith

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveModFourParityMatchingAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveModFourParityMatching : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q], 8 ∣ q →
      ∃ ε : DirichletCharacter ℂ q,
        ε * ε = 1 ∧ ε (-1 : ZMod q) = -1 ∧
        (∀ n : ℕ, q.Coprime n →
          ε (n : ZMod q) = if n % 4 = 3 then -1 else 1) ∧
        (∀ χ : DirichletCharacter ℂ q, (χ * ε).IsPrimitive ↔ χ.IsPrimitive)) := by
  open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveModFourParityMatchingAux in
  intro q hq h8
  have h4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) h8
  let ε : DirichletCharacter ℂ q := DirichletCharacter.changeLevel h4 chi4
  have hε_sq : ε * ε = 1 := by
    dsimp only [ε]
    rw [← map_mul, chi4_mul_self, map_one]
  have hε_neg : ε (-1 : ZMod q) = -1 := by
    dsimp only [ε]
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd chi4 h4 (-1 : (ZMod q)ˣ)
    have hcast : ((-1 : ZMod q).cast : ZMod 4) = (-1 : ZMod 4) := by
      rw [← ZMod.castHom_apply (h := h4), map_neg, map_one]
    simpa [hcast, chi4_neg_one] using h1
  have hε_nat : ∀ n : ℕ, q.Coprime n → ε (n : ZMod q) = if Nat.mod n 4 = 3 then -1 else 1 := by
    intro n hqn
    have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hqn.symm
    obtain ⟨u, hu_eq⟩ := hu
    dsimp only [ε]
    rw [← hu_eq, DirichletCharacter.changeLevel_eq_cast_of_dvd chi4 h4 u, hu_eq]
    have hcast : ((n : ZMod q).cast : ZMod 4) = (n : ZMod 4) := by
      rw [← ZMod.castHom_apply (h := h4), map_natCast]
    rw [hcast]
    exact chi4_nat_of_coprime (hqn.coprime_dvd_left h4)
  have hprim_imp : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → (χ * ε).IsPrimitive := by
    intro χ hχ
    let ψ : DirichletCharacter ℂ q := χ * ε
    let d : ℕ := ψ.conductor
    have hdq : d ∣ q := ψ.conductor_dvd_level
    let m : ℕ := Nat.lcm d 4
    have hdm : d ∣ m := Nat.dvd_lcm_left d 4
    have h4m : 4 ∣ m := Nat.dvd_lcm_right d 4
    have hmq : m ∣ q := Nat.lcm_dvd hdq h4
    let η : DirichletCharacter ℂ m :=
      DirichletCharacter.changeLevel hdm ψ.primitiveCharacter *
        DirichletCharacter.changeLevel h4m chi4
    have hη_eq : DirichletCharacter.changeLevel hmq η = χ := by
      dsimp only [η]
      rw [map_mul,
        ← DirichletCharacter.changeLevel_trans ψ.primitiveCharacter hdm hmq,
        ← DirichletCharacter.changeLevel_trans chi4 h4m hmq,
        ψ.changeLevel_primitiveCharacter]
      change (χ * ε) * ε = χ
      rw [mul_assoc, hε_sq, mul_one]
    have hχ_cond : χ.conductor = q := by
      rwa [DirichletCharacter.isPrimitive_def] at hχ
    have hcond_eq : χ.conductor = η.conductor := by
      rw [← hη_eq, DirichletCharacter.conductor_changeLevel η hmq]
    have hqm : q ∣ m := by
      rw [← hχ_cond, hcond_eq]
      exact η.conductor_dvd_level
    have hmeq : m = q := Nat.dvd_antisymm hmq hqm
    have hdeq : d = q := lcm_four_eq_of_dvd_eight h8 hmeq
    rw [DirichletCharacter.isPrimitive_def]
    exact hdeq
  refine ⟨ε, hε_sq, hε_neg, hε_nat, ?_⟩
  intro χ
  constructor
  · intro h
    have h' := hprim_imp (χ * ε) h
    rwa [mul_assoc, hε_sq, mul_one] at h'
  · exact hprim_imp χ
