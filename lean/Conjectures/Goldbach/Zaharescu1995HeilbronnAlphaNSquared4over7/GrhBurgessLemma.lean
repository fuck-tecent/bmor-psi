import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.Zaharescu1995HeilbronnAlphaNSquared4over7.AppendixAndSquares
import Conjectures.Goldbach.Zaharescu1995HeilbronnAlphaNSquared4over7.VerifiedReduction

namespace ZaharescuSquareCount

private theorem dvd_cross {q a b : ℤ} (hb : q ∣ (b - 1) * (b + 1))
    (hg : Int.gcd (a - 1) q = Int.gcd (b - 1) q) :
    q ∣ (a - 1) * (b + 1) := by
  have h : q ∣ (Int.gcd (b - 1) q : ℤ) * (b + 1) := by
    rw [Int.gcd_eq_gcd_ab]
    rw [show ((b - 1) * Int.gcdA (b - 1) q + q * Int.gcdB (b - 1) q) * (b + 1) =
      ((b - 1) * (b + 1)) * Int.gcdA (b - 1) q +
        q * (Int.gcdB (b - 1) q * (b + 1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hb _) (dvd_mul_right _ _)
  rw [← hg] at h
  obtain ⟨t, ht⟩ := Int.gcd_dvd_left (a - 1) q
  rw [ht, show (Int.gcd (a - 1) q : ℤ) * t * (b + 1) =
    ((Int.gcd (a - 1) q : ℤ) * (b + 1)) * t by ring]
  exact dvd_mul_of_dvd_left h _

/-- A square root of one is determined by the gcd of its representative
minus one with the modulus, together with the half containing that representative. -/
theorem card_square_roots_le (q : ℕ) [NeZero q] :
    Nat.card {u : (ZMod q)ˣ // u ^ 2 = 1} ≤ 2 * q.divisors.card := by
  classical
  let a (u : {u : (ZMod q)ˣ // u ^ 2 = 1}) : ℤ := ((u.1 : ZMod q).val : ℤ)
  have ha_lt (u) : a u < (q : ℤ) := by
    dsimp only [a]
    exact_mod_cast ZMod.val_lt (u.1 : ZMod q)
  have ha_nonneg (u) : 0 ≤ a u := Int.natCast_nonneg _
  have ha_sq (u) : (q : ℤ) ∣ (a u - 1) * (a u + 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [show (a u : ZMod q) = (u.1 : ZMod q) by simp [a]]
    have hu : ((u.1 : ZMod q) ^ 2) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) u.2
    rw [show ((u.1 : ZMod q) - 1) * ((u.1 : ZMod q) + 1) =
      (u.1 : ZMod q) ^ 2 - 1 by ring, hu, sub_self]
  let f (u : {u : (ZMod q)ˣ // u ^ 2 = 1}) : (↑q.divisors : Type) × Bool :=
    (⟨Int.gcd (a u - 1) q, Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a u - 1) q), NeZero.ne q⟩⟩,
      decide (2 * a u < q))
  have hf : Function.Injective f := by
    intro u v h
    have hg : Int.gcd (a u - 1) q = Int.gcd (a v - 1) q :=
      congrArg (fun p => p.1.val) h
    have hhalf : (2 * a u < q) ↔ (2 * a v < q) := by
      have hh : decide (2 * a u < q) = decide (2 * a v < q) := congrArg Prod.snd h
      simpa using hh
    have hspan : -(q : ℤ) < 2 * (a u - a v) ∧ 2 * (a u - a v) < q := by
      have hu_lt := ha_lt u
      have hv_lt := ha_lt v
      have hu_nonneg := ha_nonneg u
      have hv_nonneg := ha_nonneg v
      omega
    have hdvd : (q : ℤ) ∣ 2 * (a u - a v) := by
      rw [show 2 * (a u - a v) =
        (a u - 1) * (a v + 1) - (a v - 1) * (a u + 1) by ring]
      exact dvd_sub (dvd_cross (ha_sq v) hg) (dvd_cross (ha_sq u) hg.symm)
    have heq : a u = a v := by
      by_cases hav : a v ≤ a u
      · have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hspan.2 hdvd
        omega
      · have hd := dvd_neg.mpr hdvd
        have hz := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
        omega
    apply Subtype.ext
    apply Units.ext
    have hval : (u.1 : ZMod q).val = (v.1 : ZMod q).val := by
      dsimp only [a] at heq
      exact_mod_cast heq
    rw [← ZMod.natCast_zmod_val (u.1 : ZMod q), ← ZMod.natCast_zmod_val (v.1 : ZMod q), hval]
  rw [mul_comm]
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hc
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool] using hc

end ZaharescuSquareCount

open Filter

namespace ZaharescuGrhBudget

theorem eventually_prefix_budget {C D η e : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hη : 0 < η) (he : e < η / 2) :
    ∀ᶠ q : ℕ in atTop, ∃ X : ℕ, 2 ≤ X ∧ (X : ℝ) ≤ (q : ℝ) ^ η ∧
      (D * (q : ℝ) ^ e) *
        (C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) < X := by
  let A : ℝ := D * C * (2 + η) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hlogs := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr he)).bound
    (show 0 < (4 * A)⁻¹ by positivity)).natCast_atTop
  have hgrows : ∀ᶠ q : ℕ in atTop, (2 : ℝ) ≤ (q : ℝ) ^ (η / 2) :=
    ((tendsto_rpow_atTop (show 0 < η / 2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlogs, hgrows] with q hq hlog hgrow
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  let m := ⌊(q : ℝ) ^ (η / 2)⌋₊
  have hm₂ : 2 ≤ m := Nat.le_floor (by simpa using hgrow)
  have hm₂' : (2 : ℝ) ≤ m := by exact_mod_cast hm₂
  have hm₀ : (0 : ℝ) < m := by linarith
  have hmlo : (q : ℝ) ^ (η / 2) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmhi : (m : ℝ) ≤ (q : ℝ) ^ (η / 2) := Nat.floor_le (by positivity)
  have hX₂ : 2 ≤ m ^ 2 := by nlinarith
  have hX₂' : (2 : ℝ) ≤ (m ^ 2 : ℕ) := by exact_mod_cast hX₂
  have hX₀ : (0 : ℝ) < (m ^ 2 : ℕ) := by linarith
  have hsize : ((m ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ η := by
    push_cast
    calc
      (m : ℝ) ^ 2 ≤ ((q : ℝ) ^ (η / 2)) ^ 2 :=
        pow_le_pow_left₀ hm₀.le hmhi 2
      _ = (q : ℝ) ^ η := by
        rw [pow_two, ← Real.rpow_add hq₀]
        congr 1
        ring
  refine ⟨m ^ 2, hX₂, hsize, ?_⟩
  have hlogle : Real.log (2 * (q : ℝ) * (m ^ 2 : ℕ)) ≤ (2 + η) * Real.log q := by
    rw [Real.log_mul (by positivity) hX₀.ne', Real.log_mul (by norm_num) hq₀.ne']
    have hsmall := Real.log_le_log (by norm_num : 0 < (2 : ℝ)) hq₂
    have hlarge := Real.log_le_log hX₀ hsize
    rw [Real.log_rpow hq₀] at hlarge
    linarith
  have hlog₀ : 0 ≤ Real.log (2 * (q : ℝ) * (m ^ 2 : ℕ)) := by
    apply Real.log_nonneg
    have hprod := mul_le_mul hq₂ hX₂' (by norm_num) hq₀.le
    nlinarith only [hprod]
  have hlogsquare : (Real.log (2 * (q : ℝ) * (m ^ 2 : ℕ))) ^ 2 ≤
      (2 + η) ^ 2 * (Real.log q) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog₀ hlogle 2
  have hlogsmall : (Real.log q) ^ 2 ≤ (q : ℝ) ^ (η / 2 - e) / (4 * A) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log q)),
      abs_of_pos (Real.rpow_pos_of_pos hq₀ _), div_eq_inv_mul] using hlog
  have hbudget :
      D * (q : ℝ) ^ e * (C * (Real.log (2 * (q : ℝ) * (m ^ 2 : ℕ))) ^ 2) ≤
        (q : ℝ) ^ (η / 2) / 4 := by
    calc
      _ ≤ D * (q : ℝ) ^ e * (C * ((2 + η) ^ 2 * (Real.log q) ^ 2)) := by gcongr
      _ = ((Real.log q) ^ 2 * (4 * A)) * ((q : ℝ) ^ e / 4) := by dsimp [A]; ring
      _ ≤ (q : ℝ) ^ (η / 2 - e) * ((q : ℝ) ^ e / 4) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hlogsmall) (by positivity)
      _ = (q : ℝ) ^ (η / 2) / 4 := by
        rw [← mul_div_assoc, ← Real.rpow_add hq₀]
        congr 2
        ring
  have hstrict : (q : ℝ) ^ (η / 2) / 4 < (m : ℝ) := by linarith
  rw [Nat.cast_pow, Real.sqrt_sq hm₀.le]
  calc
    _ = (D * (q : ℝ) ^ e * (C * (Real.log (2 * (q : ℝ) * (m ^ 2 : ℕ))) ^ 2)) *
          (m : ℝ) := by rw [Nat.cast_pow]; ac_rfl
    _ < (m : ℝ) ^ 2 := by
      simpa only [pow_two] using mul_lt_mul_of_pos_right (hbudget.trans_lt hstrict) hm₀

end ZaharescuGrhBudget

namespace ZaharescuGrhBurgess

open Finset Filter

private def squareUnits (q : ℕ) : Subgroup (ZMod q)ˣ :=
  (powMonoidHom 2).range

private noncomputable def quadChars (q : ℕ) [NeZero q] :
    Subgroup (DirichletCharacter ℂ q) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod q) ℂ (squareUnits q)).ofDual

private theorem card_quadChars (q : ℕ) [NeZero q] :
    Nat.card (quadChars q) = Nat.card {u : (ZMod q)ˣ // u ^ 2 = 1} := by
  let f : (ZMod q)ˣ →* (ZMod q)ˣ := powMonoidHom 2
  change Nat.card (quadChars q) = Nat.card f.ker
  rw [quadChars, MulChar.card_subgroupOrderIsoSubgroupMulChar]
  change Nat.card ((ZMod q)ˣ ⧸ f.range) = Nat.card f.ker
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm] at h
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos
    ((Subgroup.card_eq_card_quotient_mul_card_subgroup f.range).symm.trans h)

private theorem sum_quadChars_zero {q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (hu : u ∉ squareUnits q) (I : Fintype (quadChars q)) :
    ∑ χ : quadChars q, (χ : DirichletCharacter ℂ q) (u : ZMod q) = 0 := by
  classical
  have h : ¬ ∀ χ ∈ quadChars q, (χ : DirichletCharacter ℂ q) (u : ZMod q) = 1 := by
    intro hall
    apply hu
    have hmem := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
      (X := quadChars q) (m := u)).mpr hall
    rwa [quadChars, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] at hmem
  push Not at h
  obtain ⟨χ, hχ, hne⟩ := h
  let ψ : quadChars q := ⟨χ, hχ⟩
  refine eq_zero_of_mul_eq_self_left hne ?_
  simp only [Finset.mul_sum, ← MulChar.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective ψ) _ _ fun _ ↦ rfl

private theorem exists_short {q : ℕ} [NeZero q] {r : ℕ} (hr : r.Coprime q)
    (X : ℕ) (C : ℝ)
    (bound : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ range (X + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
        (if χ = 1 then (X : ℂ) else 0)‖ ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hgap : (Nat.card (quadChars q) : ℝ) *
      (C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) < X) :
    ∃ (b : ℕ) (c : (ZMod q)ˣ), 1 ≤ b ∧ b ≤ X ∧
      (b : ZMod q) * (r : ZMod q) = (c : ZMod q) ^ 2 := by
  classical
  let : Fintype (quadChars q) := Fintype.ofFinite _
  let B : ℝ := C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2
  let S (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ k ∈ range (X + 1), (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)
  let A (χ : quadChars q) : ℂ :=
    (χ : DirichletCharacter ℂ q) (r : ZMod q)
  let M (χ : quadChars q) : ℂ := if χ = 1 then (X : ℂ) else 0
  have hrU : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hr
  have hM : (∑ χ : quadChars q, A χ * M χ) = X := by
    rw [Finset.sum_eq_single 1]
    · simp [A, M, MulChar.one_apply hrU]
    · intro χ _ hχ
      simp [M, hχ]
    · simp
  by_contra! hn
  have hS : (∑ χ : quadChars q, A χ * S χ) = 0 := by
    simp only [A, S, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    by_cases hkU : IsUnit (k : ZMod q)
    · let u := hkU.unit * hrU.unit
      have huval : (u : ZMod q) = (k : ZMod q) * (r : ZMod q) := by
        simp [u]
      have hu : u ∉ squareUnits q := by
        intro h
        obtain ⟨c, hc⟩ := MonoidHom.mem_range.mp h
        have hcval := congrArg (fun d : (ZMod q)ˣ => (d : ZMod q)) hc
        have hkX : k ≤ X := by simpa using hk
        exact hn k c (by omega) hkX (by simpa [huval] using hcval.symm)
      simp_rw [show ∀ χ : quadChars q,
        (χ : DirichletCharacter ℂ q) (r : ZMod q) *
          ((ArithmeticFunction.vonMangoldt k : ℂ) *
            (χ : DirichletCharacter ℂ q) (k : ZMod q)) =
          (ArithmeticFunction.vonMangoldt k : ℂ) *
            (χ : DirichletCharacter ℂ q) (u : ZMod q) from fun χ => by
              rw [huval, map_mul]
              ring]
      rw [← Finset.mul_sum, sum_quadChars_zero u hu inferInstance, mul_zero]
    · simp [MulChar.map_nonunit _ hkU]
  have hE : (∑ χ : quadChars q, A χ * (S χ - M χ)) = -(X : ℂ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hS, hM, zero_sub]
  have hterm (χ : quadChars q) : ‖A χ * (S χ - M χ)‖ ≤ B := by
    have hχ : χ = 1 ↔ (χ : DirichletCharacter ℂ q) = 1 := Subtype.ext_iff
    have hχB : ‖S χ - M χ‖ ≤ B := by
      simpa only [M, hχ] using bound χ
    calc
      _ = ‖A χ‖ * ‖S χ - M χ‖ := norm_mul _ _
      _ ≤ 1 * ‖S χ - M χ‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ ≤ B := by simpa only [one_mul] using hχB
  have hle : (X : ℝ) ≤ (Nat.card (quadChars q) : ℝ) * B := calc
    _ = ‖∑ χ : quadChars q, A χ * (S χ - M χ)‖ := by rw [hE, norm_neg]; simp
    _ ≤ ∑ χ : quadChars q, ‖A χ * (S χ - M χ)‖ := norm_sum_le _ _
    _ ≤ ∑ _χ : quadChars q, B := Finset.sum_le_sum fun χ _ => hterm χ
    _ = _ := by simp [Nat.card_eq_fintype_card]
  exact (not_lt_of_ge hle) hgap

theorem squareCosetBound {η : ℝ} (hη : 0 < η) :
    ZaharescuLattice.SquareCosetBound η := by
  obtain ⟨C, hC, hPrefix⟩ := GoldbachGRHCharacter.twistedMangoldtPrefix LFunction_eq_zero_re
  obtain ⟨D, hD, hDiv⟩ :=
    ZaharescuDivisors.card_divisors_subpower (show 0 < η / 4 by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (ZaharescuGrhBudget.eventually_prefix_budget hC (show 0 < 2 * D by positivity)
      hη (show η / 4 < η / 2 by linarith))
  refine ZaharescuLattice.squareCosetBound_of_eventual hη.le (R := R) (C := 1) one_pos ?_
  intro q r hq _ hqr hqR
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨X, hX, hXsize, hgap⟩ := hR q hqR
  have hcard : (Nat.card (quadChars q) : ℝ) ≤ (2 * D) * (q : ℝ) ^ (η / 4) := calc
    _ ≤ 2 * (q.divisors.card : ℝ) := by
      rw [card_quadChars]
      exact_mod_cast ZaharescuSquareCount.card_square_roots_le q
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDiv q hq) (by norm_num)
  have hgap' : (Nat.card (quadChars q) : ℝ) *
      (C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) < X :=
    (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_lt hgap
  have hshort := exists_short hqr.symm X C (by
    intro χ
    have hsum := hPrefix q χ X hX
    by_cases heq : χ = 1 <;> simpa only [heq, ite_true, ite_false] using hsum) hgap'
  obtain ⟨b, c, _, hb, hc⟩ := hshort
  refine ⟨(b : ℤ), ((c : ZMod q).val : ℤ), ?_, ?_, ?_⟩
  · apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, ZMod.natCast_zmod_val] using hc
  · exact ZMod.val_coe_unit_coprime c
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg b), one_mul]
    exact (Nat.cast_le.mpr hb).trans hXsize

end ZaharescuGrhBurgess
