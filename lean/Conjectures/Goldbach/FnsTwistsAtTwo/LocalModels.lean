import Mathlib

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open WeierstrassCurve

def freyCurve (a b d : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 3 * ((d : ℚ) ^ 2 * (b : ℚ)), -2 * ((d : ℚ) ^ 3 * (a : ℚ))⟩

def referenceCurve : Fin 7 → WeierstrassCurve ℚ :=
  ![⟨0, 0, 1, 0, -7⟩, ⟨0, 0, 0, 189, 702⟩, ⟨0, 1, 0, -2, 0⟩,
    ⟨0, 0, 0, 3, 0⟩, ⟨0, 0, 0, -3, 6⟩, ⟨0, 0, 0, -24, 48⟩, ⟨0, 0, 0, 24, -16⟩]

theorem frey_discriminant (a b d : ℤ) :
    (freyCurve a b d).Δ = -(12 : ℚ) ^ 3 * (d : ℚ) ^ 6 * ((a : ℚ) ^ 2 + (b : ℚ) ^ 3) := by
  simp only [freyCurve, Δ, b₂, b₄, b₆, b₈]
  ring

theorem frey_c4 (a b d : ℤ) :
    (freyCurve a b d).c₄ = -(12 : ℚ) ^ 2 * (d : ℚ) ^ 2 * (b : ℚ) := by
  simp only [freyCurve, c₄, b₂, b₄]
  ring

theorem frey_elliptic {p : ℕ} {a b c d : ℤ} (hc : c ≠ 0) (hd : d ∣ 6)
    (heq : a ^ 2 + b ^ 3 = c ^ p) : (freyCurve a b d).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, frey_discriminant]
  have hd' : (d : ℚ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by rintro rfl; norm_num at hd)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have heq' : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = (c : ℚ) ^ p := by exact_mod_cast heq
  rw [heq']
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd')) (pow_ne_zero _ hc')

theorem twist_divisors {d : ℤ} (hd : d ∣ 6) :
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 ∨ d = 3 ∨ d = -3 ∨ d = 6 ∨ d = -6 := by
  have hnat : d.natAbs ∣ 6 := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hnat
  obtain ⟨hlo, hhi⟩ : -6 ≤ d ∧ d ≤ 6 := by omega
  interval_cases d <;> norm_num at *

private theorem not_both_even {a b : ℤ} (hab : Nat.Coprime a.natAbs b.natAbs)
    (ha : a % 2 = 0) (hb : b % 2 = 0) : False := by
  have ha' : (2 : ℕ) ∣ a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (by omega : (2 : ℤ) ∣ a)
  have hb' : (2 : ℕ) ∣ b.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (by omega : (2 : ℤ) ∣ b)
  have h := Nat.dvd_gcd ha' hb'
  rw [hab.gcd_eq_one] at h
  norm_num at h

theorem even_c_residues {a b c : ℤ} {p : ℕ} (hp : 3 ≤ p)
    (hab : Nat.Coprime a.natAbs b.natAbs) (heq : a ^ 2 + b ^ 3 = c ^ p)
    (hc : c % 2 = 0) : a % 2 = 1 ∧ b % 8 = 7 := by
  obtain ⟨k, hk⟩ : (2 : ℤ) ∣ c := by omega
  have hp' : ((c : ZMod 8) ^ p) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [pow_add, hk, Int.cast_mul, mul_pow]
    have h : (2 : ZMod 8) ^ 3 = 0 := by decide
    rw [Int.cast_ofNat, h, zero_mul, zero_mul]
  have hcast : (a : ZMod 8) ^ 2 + (b : ZMod 8) ^ 3 = 0 := by
    rw [← hp']
    simpa only [map_add, map_pow, Int.coe_castRingHom] using
      congrArg (Int.castRingHom (ZMod 8)) heq
  have hcases : ∀ x y : ZMod 8, x ^ 2 + y ^ 3 = 0 →
      (x.val % 2 = 1 ∧ y = 7) ∨ (x.val % 2 = 0 ∧ y.val % 2 = 0) := by decide
  have hparity (n : ℤ) : (((n : ZMod 8).val % 2 : ℕ) : ℤ) = n % 2 := by
    have hv := ZMod.val_intCast (n := 8) n
    omega
  rcases hcases a b hcast with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · constructor
    · exact (hparity a).symm.trans (by exact_mod_cast ha)
    · have h := (ZMod.intCast_eq_intCast_iff' b 7 8).mp (by simpa using hb)
      simpa using h
  · exact (not_both_even hab ((hparity a).symm.trans (by exact_mod_cast ha))
      ((hparity b).symm.trans (by exact_mod_cast hb))).elim

def scaleTwo (r s t : ℚ) : VariableChange ℚ :=
  ⟨Units.mk0 2 (by decide), r, s, t⟩

theorem referenceCurve_one_change :
    scaleTwo (-1) 1 0 • referenceCurve 1 =
      (⟨1, -1, 0, 12, 8⟩ : WeierstrassCurve ℤ).baseChange ℚ := by
  ext <;> norm_num [referenceCurve, scaleTwo, variableChange_def, baseChange, map,
    Units.val_inv_eq_inv_val]

/-- An integral model for the even twist when the cubic coefficient is divisible by four. -/
theorem good_model_change (a b δ k m : ℤ) (hb : δ ^ 2 * b = 4 * k)
    (ha : δ ^ 3 * a + 1 = 4 * m) :
    scaleTwo 0 0 4 • freyCurve a b (2 * δ) =
      (⟨0, 0, 1, 3 * k, -m⟩ : WeierstrassCurve ℤ).baseChange ℚ := by
  have hb' : (δ : ℚ) ^ 2 * (b : ℚ) = 4 * (k : ℚ) := by exact_mod_cast hb
  have ha' : (δ : ℚ) ^ 3 * (a : ℚ) + 1 = 4 * (m : ℚ) := by exact_mod_cast ha
  ext <;> simp only [freyCurve, scaleTwo, variableChange_def, baseChange, map, Units.val_inv_eq_inv_val,
    Units.val_mk0, Int.cast_mul] <;> norm_num
  · linear_combination (3 / 4 : ℚ) * hb'
  · linear_combination -(1 / 4 : ℚ) * ha'

/-- The special fiber of the integral model for twists of the preceding form. -/
def goodSpecialFiber (k m : ℤ) : WeierstrassCurve (ZMod 2) :=
  (⟨0, 0, 1, 3 * k, -m⟩ : WeierstrassCurve ℤ).map (Int.castRingHom (ZMod 2))

private def charTwoModel (s t : ZMod 2) : WeierstrassCurve (ZMod 2) :=
  ⟨0, 0, 1, s, t⟩

private theorem charTwoModel_elliptic (s t : ZMod 2) : (charTwoModel s t).IsElliptic := by
  have hd : ∀ s t : ZMod 2, (charTwoModel s t).Δ = 1 := by decide
  rw [isElliptic_iff, hd]
  exact isUnit_one

theorem goodSpecialFiber_elliptic (k m : ℤ) : (goodSpecialFiber k m).IsElliptic :=
  charTwoModel_elliptic (↑(3 * k : ℤ)) (↑(-m : ℤ))

private theorem charTwoModel_card (s t : ZMod 2) :
    Nat.card (charTwoModel s t).toAffine.Point =
      if s = 0 then 3 else if t = 0 then 5 else 1 := by
  let W := (charTwoModel s t).toAffine
  have : W.IsElliptic := charTwoModel_elliptic s t
  let S := {xy : ZMod 2 × ZMod 2 // xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + s * xy.1 + t}
  have hS : {xy : ZMod 2 × ZMod 2 // W.Equation xy.1 xy.2} ≃ S :=
    Equiv.subtypeEquivProp (by
      funext xy
      simp [W, charTwoModel, Affine.Equation, Affine.polynomial, sub_eq_zero,
        Polynomial.evalEval_C])
  calc
    Nat.card W.Point = Nat.card (WithZero S) :=
      Nat.card_congr ((Affine.pointEquiv W).trans hS.optionCongr)
    _ = if s = 0 then 3 else if t = 0 then 5 else 1 := by
      change Nat.card (Option {xy : ZMod 2 × ZMod 2 //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + s * xy.1 + t}) = _
      rw [Nat.card_eq_fintype_card]
      have h : ∀ s t : ZMod 2, Fintype.card (Option {xy : ZMod 2 × ZMod 2 //
          xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + s * xy.1 + t}) =
          if s = 0 then 3 else if t = 0 then 5 else 1 := by decide
      exact h s t

theorem goodSpecialFiber_card (k m : ℤ) :
    Nat.card (goodSpecialFiber k m).toAffine.Point =
      if k % 2 = 0 then 3 else if m % 2 = 0 then 5 else 1 := by
  change Nat.card (charTwoModel (↑(3 * k : ℤ)) (↑(-m : ℤ))).toAffine.Point = _
  simp only [charTwoModel_card, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  split_ifs <;> omega

theorem referenceCurve_zero_integral :
    (⟨0, 0, 1, 0, -7⟩ : WeierstrassCurve ℤ).baseChange ℚ = referenceCurve 0 := by
  ext <;> norm_num [referenceCurve, baseChange, map]

theorem referenceCurve_zero_specialFiber_card :
    Nat.card ((⟨0, 0, 1, 0, -7⟩ : WeierstrassCurve ℤ).map
      (Int.castRingHom (ZMod 2))).toAffine.Point = 3 := by
  simpa [goodSpecialFiber] using goodSpecialFiber_card 0 7




theorem good_twist_residues {a d δ : ℤ} (hd : d ∣ 6) (hδ : d = 2 * δ) :
    (δ ^ 3 * a) % 4 = 3 ↔
    (a % 4 = 1 ∧ (d = -2 ∨ d = 6)) ∨ (a % 4 = 3 ∧ (d = 2 ∨ d = -6)) := by
  have hcases : δ = 1 ∨ δ = -1 ∨ δ = 3 ∨ δ = -3 := by
    rcases twist_divisors hd with hd | hd | hd | hd | hd | hd | hd | hd <;> omega
  rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [hδ] <;> omega

theorem multiplicative_twist_residues {a d : ℤ} (hd : d ∣ 6) (hdodd : d % 2 = 1)
    (ha : (d ^ 3 * a) % 4 = 1) :
    (a % 4 = 1 ∧ (d = 1 ∨ d = -3)) ∨ (a % 4 = 3 ∧ (d = -1 ∨ d = 3)) := by
  rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at * <;> omega

/-- A model with odd `c₄` and even discriminant for the multiplicative rows at two. -/
theorem multiplicative_model_change (a b : ℤ) (ha : a % 4 = 1) (hb : b % 8 = 7)
    (hsum : (128 : ℤ) ∣ a ^ 2 + b ^ 3) :
    ∃ W : WeierstrassCurve ℤ,
      scaleTwo (a * b : ℤ) 1 0 • freyCurve a b 1 = W.baseChange ℚ ∧
      W.c₄ % 2 = 1 ∧ W.Δ % 2 = 0 := by
  let r := a * b
  have hr : r % 4 = 3 := by
    have hb₄ : b % 4 = 3 := by omega
    simp [r, Int.mul_emod a b 4, ha, hb₄]
  obtain ⟨j, hj⟩ : (4 : ℤ) ∣ 3 * r - 1 := by omega
  obtain ⟨k, hk⟩ := hsum
  obtain ⟨l, hl⟩ : (8 : ℤ) ∣ b + 1 := by omega
  have hb' : b = 8 * l - 1 := by omega
  have hfour : b ^ 4 - 1 = 16 * (256 * l ^ 4 - 128 * l ^ 3 + 24 * l ^ 2 - 2 * l) := by
    rw [hb']
    ring
  have hsq : (b ^ 2 - 1) ^ 2 = 64 * (8 * l ^ 2 - 2 * l) ^ 2 := by
    rw [hb']
    ring
  obtain ⟨m, hm⟩ : (16 : ℤ) ∣ 3 * b + 3 * r ^ 2 := by
    refine ⟨3 * b * (8 * k * b - (256 * l ^ 4 - 128 * l ^ 3 + 24 * l ^ 2 - 2 * l)), ?_⟩
    dsimp only [r]
    linear_combination 3 * b ^ 2 * hk - 3 * b * hfour
  obtain ⟨n, hn⟩ : (64 : ℤ) ∣ -2 * a + r * (3 * b) + r ^ 3 := by
    refine ⟨2 * k * a * b ^ 3 - a * (b ^ 2 + 2) * (8 * l ^ 2 - 2 * l) ^ 2, ?_⟩
    dsimp only [r]
    linear_combination a * b ^ 3 * hk - a * (b ^ 2 + 2) * hsq
  let W : WeierstrassCurve ℤ := ⟨1, j, 0, m, n⟩
  have hchange : scaleTwo (r : ℚ) 1 0 • freyCurve a b 1 = W.baseChange ℚ := by
    have hj' : 3 * (r : ℚ) - 1 = 4 * (j : ℚ) := by exact_mod_cast hj
    have hm' : 3 * (b : ℚ) + 3 * (r : ℚ) ^ 2 = 16 * (m : ℚ) := by exact_mod_cast hm
    have hn' : -2 * (a : ℚ) + (r : ℚ) * (3 * (b : ℚ)) + (r : ℚ) ^ 3 = 64 * (n : ℚ) := by
      exact_mod_cast hn
    ext <;> simp only [freyCurve, scaleTwo, W, variableChange_def, baseChange, map,
      Units.val_inv_eq_inv_val, Units.val_mk0] <;> norm_num
    · linear_combination (1 / 4 : ℚ) * hj'
    · linear_combination (1 / 16 : ℚ) * hm'
    · linear_combination (1 / 64 : ℚ) * hn'
  refine ⟨W, hchange, ?_, ?_⟩
  · have h := congrArg WeierstrassCurve.c₄ hchange
    rw [variableChange_c₄, frey_c4, baseChange, map_c₄] at h
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at h
    have h' : (W.c₄ : ℚ) = -9 * (b : ℚ) := by
      rw [← h]
      norm_num [scaleTwo]
      ring
    have h'' : W.c₄ = -9 * b := by exact_mod_cast h'
    omega
  · have h := congrArg WeierstrassCurve.Δ hchange
    rw [variableChange_Δ, frey_discriminant, baseChange, map_Δ] at h
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at h
    have hk' : (a : ℚ) ^ 2 + (b : ℚ) ^ 3 = 128 * (k : ℚ) := by exact_mod_cast hk
    have h' : (W.Δ : ℚ) = -54 * (k : ℚ) := by
      rw [← h, hk']
      norm_num [scaleTwo]
      ring
    have h'' : W.Δ = -54 * k := by exact_mod_cast h'
    omega


theorem frey_scale (a b d : ℤ) : freyCurve a b d = freyCurve (d ^ 3 * a) (d ^ 2 * b) 1 := by
  ext <;> simp only [freyCurve] <;> push_cast <;> ring

theorem frey_multiplicative_model_at_two {a b c d : ℤ} {p : ℕ}
    (hp : 7 ≤ p) (hab : Nat.Coprime a.natAbs b.natAbs) (heq : a ^ 2 + b ^ 3 = c ^ p)
    (hc : c % 2 = 0) (hd : d ∣ 6) (hdodd : d % 2 = 1) (ha : (d ^ 3 * a) % 4 = 1) :
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • freyCurve a b d = W.baseChange ℚ ∧ W.c₄ % 2 = 1 ∧ W.Δ % 2 = 0 := by
  have hb := (even_c_residues (by omega : 3 ≤ p) hab heq hc).2
  have hd₂ : d ^ 2 % 8 = 1 := by
    rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at *
  have hB : (d ^ 2 * b) % 8 = 7 := by rw [Int.mul_emod, hd₂, hb]; decide
  have hcp : (128 : ℤ) ∣ c ^ p := by
    obtain ⟨k, hk⟩ : (2 : ℤ) ∣ c := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨k ^ 7 * (2 * k) ^ n, ?_⟩
    rw [pow_add, hk, mul_pow (2 : ℤ) k 7]
    norm_num [mul_assoc]
  have hdSum : (d ^ 3 * a) ^ 2 + (d ^ 2 * b) ^ 3 = d ^ 6 * c ^ p := by
    linear_combination d ^ 6 * heq
  have hsum : (128 : ℤ) ∣ (d ^ 3 * a) ^ 2 + (d ^ 2 * b) ^ 3 := by
    rw [hdSum]
    exact dvd_mul_of_dvd_right hcp _
  obtain ⟨W, hW, h₄, hΔ⟩ := multiplicative_model_change _ _ ha hB hsum
  rw [frey_scale]
  exact ⟨_, W, hW, h₄, hΔ⟩

theorem frey_good_model_at_two {a b d : ℤ} (hd : d ∣ 6) (hb : (4 : ℤ) ∣ b)
    (hsign : (a % 4 = 1 ∧ (d = -2 ∨ d = 6)) ∨ (a % 4 = 3 ∧ (d = 2 ∨ d = -6))) :
    ∃ δ k m : ℤ, d = 2 * δ ∧
      scaleTwo 0 0 4 • freyCurve a b d = (⟨0, 0, 1, 3 * k, -m⟩ : WeierstrassCurve ℤ).baseChange ℚ ∧
      (goodSpecialFiber k m).IsElliptic ∧
      Nat.card (goodSpecialFiber k m).toAffine.Point =
        if b % 8 = 0 then 3 else if m % 2 = 0 then 5 else 1 := by
  obtain ⟨δ, hδ⟩ : (2 : ℤ) ∣ d := by
    rcases hsign with ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ <;> decide
  obtain ⟨n, hn⟩ := hb
  let k := δ ^ 2 * n
  have hk : δ ^ 2 * b = 4 * k := by rw [hn]; dsimp only [k]; ring
  have hamod := (good_twist_residues hd hδ).mpr hsign
  obtain ⟨m, hm⟩ : (4 : ℤ) ∣ δ ^ 3 * a + 1 := by omega
  have hchange := good_model_change a b δ k m hk hm
  refine ⟨δ, k, m, hδ, hδ.symm ▸ hchange, goodSpecialFiber_elliptic k m, ?_⟩
  have hkParity : k % 2 = 0 ↔ b % 8 = 0 := by
    have hcases : δ = 1 ∨ δ = -1 ∨ δ = 3 ∨ δ = -3 := by
      rcases twist_divisors hd with hd | hd | hd | hd | hd | hd | hd | hd <;> omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [k, hn] <;> omega
  simp only [goodSpecialFiber_card, hkParity]

end Conjectures.Goldbach.FnsTwistsAtTwoAux



