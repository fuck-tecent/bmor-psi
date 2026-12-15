import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergKl

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Exact `h₁`-Coprimality Removal for Selberg Kloosterman Sums (`ScsSelbergCoprime`).

Removes the `q'.Coprime h₁` constraint after Selberg's identity so the inner `c`-sum
matches `BilateralLocal.geom (a * (j * r₃)) 1` (`s_cusp = 1`, `prodCoeff 1`) identically!
Also proves parameter monotonicity of `B_np` and `B_pa` in `(r₃, r_k, r_l, d_all)`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter BigOperators
open Goldbach.Dyadic2k.HighModulus

/-! ### 1. Exact Prime-Multiple Left-Slot Kloosterman Identity -/

/-- Exact `Nat.totient (p * c₁) = Nat.totient c₁ * p` when prime `p ∣ c₁`. -/
theorem totient_prime_mul_of_dvd {p c₁ : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ c₁) :
    Nat.totient (p * c₁) = Nat.totient c₁ * p := by
  rcases eq_or_ne c₁ 0 with rfl | hc₁0
  · simp
  · set e : ℕ := c₁.factorization p
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (Nat.support_factorization c₁ ▸ Nat.mem_primeFactors.mpr ⟨hp, hdvd, hc₁0⟩))
    set m : ℕ := ordCompl[p] c₁
    have hc₁_eq : p ^ e * m = c₁ := Nat.ordProj_mul_ordCompl_eq_self c₁ p
    have hcop_m : p.Coprime m := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hc₁0)
    have hpe_cop : (p ^ e).Coprime m := hcop_m.pow_left e
    have hpe1_cop : (p ^ (e + 1)).Coprime m := hcop_m.pow_left (e + 1)
    have hmul_eq : p * c₁ = p ^ (e + 1) * m := by
      rw [← hc₁_eq, pow_succ']; ring
    rw [hmul_eq, Nat.totient_mul hpe1_cop, ← hc₁_eq, Nat.totient_mul hpe_cop,
      Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp he1]
    have hsub : e + 1 - 1 = (e - 1) + 1 := by omega
    rw [hsub, pow_succ]; ring

set_option maxHeartbeats 600000 in
/-- Exact 4-case identity for `S(p * A, B; p * c₁)` (prime `p`, `0 < c₁`, any `A B : ℤ`). -/
theorem kloostermanSum_prime_mul_left {p c₁ : ℕ} (hp : Nat.Prime p) (hc₁ : 0 < c₁)
    [NeZero (p * c₁)] [NeZero c₁] (A B : ℤ) :
    kloostermanSum (p * c₁) (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) (B : ZMod (p * c₁)) =
      (if (p : ℤ) ∣ B then (p : ℂ) * kloostermanSum c₁ (A : ZMod c₁) ((B / (p : ℤ) : ℤ) : ZMod c₁) else 0) -
      (if ¬ p ∣ c₁ then kloostermanSum c₁ (A : ZMod c₁) ((B : ZMod c₁) * (p : ZMod c₁)⁻¹) else 0) := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  by_cases hpc : p ∣ c₁
  · -- Case 1: `p ∣ c₁` (kernel subgroup of order `p`: `1 + c₁ * t`, `t : Fin p`)
    simp only [hpc, not_true_eq_false, ↓reduceIte, sub_zero]
    have hdvd : c₁ ∣ p * c₁ := dvd_mul_left c₁ p
    let φ_r : ZMod (p * c₁) →+* ZMod c₁ := ZMod.castHom hdvd (ZMod c₁)
    let φ_u : (ZMod (p * c₁))ˣ →* (ZMod c₁)ˣ := Units.map φ_r.toMonoidHom
    have hsurj : Function.Surjective φ_u := ZMod.unitsMap_surjective hdvd
    have hsq_zero : ((c₁ : ℕ) : ZMod (p * c₁)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, sq]
      exact mul_dvd_mul_right hpc c₁
    let shift (t : Fin p) : (ZMod (p * c₁))ˣ :=
      { val := 1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))
        inv := 1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))
        val_inv := by
          calc (1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) *
                (1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁)))
              = 1 - (c₁ : ZMod (p * c₁)) ^ 2 * (t.val : ZMod (p * c₁)) ^ 2 := by ring
            _ = 1 := by rw [hsq_zero, zero_mul, sub_zero]
        inv_val := by
          calc (1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) *
                (1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁)))
              = 1 - (c₁ : ZMod (p * c₁)) ^ 2 * (t.val : ZMod (p * c₁)) ^ 2 := by ring
            _ = 1 := by rw [hsq_zero, zero_mul, sub_zero] }
    have hshift_ker : ∀ t : Fin p, φ_u (shift t) = 1 := fun t => by
      apply Units.ext
      change φ_r (1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) = 1
      simp only [φ_r, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    have hshift_inj : Function.Injective shift := fun t₁ t₂ heq => by
      have hval := congrArg Units.val heq
      dsimp only [shift] at hval
      have hsub : (c₁ : ZMod (p * c₁)) * ((t₁.val : ZMod (p * c₁)) - (t₂.val : ZMod (p * c₁))) = 0 := by
        linear_combination hval
      have hdvd_z : ((p * c₁ : ℕ) : ℤ) ∣ (c₁ : ℤ) * ((t₁.val : ℤ) - (t₂.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sub] using hsub
      have hdvd_p : (p : ℤ) ∣ (t₁.val : ℤ) - (t₂.val : ℤ) := by
        have h1 : ((p * c₁ : ℕ) : ℤ) = (c₁ : ℤ) * (p : ℤ) := by push_cast; ring
        rw [h1] at hdvd_z
        exact (mul_dvd_mul_iff_left (by exact_mod_cast hc₁.ne' : (c₁ : ℤ) ≠ 0)).mp hdvd_z
      rcases hdvd_p with ⟨k, hk⟩
      have ht1 : (t₁.val : ℤ) < p := by exact_mod_cast t₁.isLt
      have ht2 : (t₂.val : ℤ) < p := by exact_mod_cast t₂.isLt
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      exact Fin.ext (by exact_mod_cast (show (t₁.val : ℤ) = (t₂.val : ℤ) by linarith))
    have hcard_fib : ∀ u₀ : (ZMod (p * c₁))ˣ,
        (Finset.univ.filter (fun u : (ZMod (p * c₁))ˣ => φ_u u = φ_u u₀)).card = p := fun u₀ => by
      have hcard_eq : (Finset.univ.filter (fun u : (ZMod (p * c₁))ˣ => φ_u u = φ_u u₀)).card =
          (Finset.univ.filter (fun u : (ZMod (p * c₁))ˣ => φ_u u = 1)).card := by
        refine Finset.card_bij (fun u _ => u * u₀⁻¹) (fun u hu => ?_) (fun _ _ _ _ h => mul_right_cancel h) (fun k hk => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [map_mul, map_inv, hu, mul_inv_cancel]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨k * u₀, by simp [map_mul, hk], by simp⟩
      have htot : Fintype.card (ZMod (p * c₁))ˣ =
          Fintype.card (ZMod c₁)ˣ * (Finset.univ.filter (fun u : (ZMod (p * c₁))ˣ => φ_u u = 1)).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod (p * c₁))ˣ))
          (t := (Finset.univ : Finset (ZMod c₁)ˣ)) (f := φ_u) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ] at h1; rw [h1]
        have hconst : ∀ y ∈ (Finset.univ : Finset (ZMod c₁)ˣ),
            (Finset.univ.filter (fun u => φ_u u = y)).card =
              (Finset.univ.filter (fun u => φ_u u = 1)).card := fun y _ => by
          obtain ⟨uy, rfl⟩ := hsurj y
          refine Finset.card_bij (fun u _ => u * uy⁻¹) (fun u hu => ?_) (fun _ _ _ _ h => mul_right_cancel h) (fun k hk => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; rw [map_mul, map_inv, hu, mul_inv_cancel]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨k * uy, by simp [map_mul, hk], by simp⟩
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, totient_prime_mul_of_dvd hp hpc] at htot
      rw [hcard_eq]
      have hpos : 0 < Nat.totient c₁ := Nat.totient_pos.mpr hc₁
      nlinarith
    have hfib_eq : ∀ u₀ : (ZMod (p * c₁))ˣ,
        Finset.univ.filter (fun u : (ZMod (p * c₁))ˣ => φ_u u = φ_u u₀) =
          Finset.univ.image (fun t : Fin p => u₀ * shift t) := fun u₀ => by
      symm; refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hshift_ker, mul_one]
      · rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => hshift_inj (mul_left_cancel h)),
          Finset.card_fin, hcard_fib u₀]
    -- Group `kloostermanSum` by fibers of `φ_u`!
    unfold kloostermanSum
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod (p * c₁))ˣ))
      (t := (Finset.univ : Finset (ZMod c₁)ˣ)) (g := φ_u) (fun _ _ => Finset.mem_univ _)
      (f := fun u => ZMod.stdAddChar ((((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * (u : ZMod (p * c₁)) +
        (B : ZMod (p * c₁)) * (↑u⁻¹ : ZMod (p * c₁))))).symm
    rw [hfib]
    have hmul0 : (p : ZMod (p * c₁)) * (c₁ : ZMod (p * c₁)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    by_cases hpB : (p : ℤ) ∣ B
    · rw [ite_eq_left_iff.mpr (fun h => (h hpB).elim), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      obtain ⟨u₀, rfl⟩ := hsurj v
      rw [hfib_eq u₀, Finset.sum_image (fun t₁ _ t₂ _ h => hshift_inj (mul_left_cancel h))]
      have hterm : ∀ t : Fin p,
          ZMod.stdAddChar ((((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * ((u₀ * shift t : (ZMod (p * c₁))ˣ) : ZMod (p * c₁)) +
            (B : ZMod (p * c₁)) * (↑(u₀ * shift t)⁻¹ : ZMod (p * c₁))) =
          ZMod.stdAddChar ((A : ZMod c₁) * (φ_u u₀ : ZMod c₁) +
            ((B / (p : ℤ) : ℤ) : ZMod c₁) * (↑(φ_u u₀)⁻¹ : ZMod c₁)) := fun t => by
        have h1 : (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * ((u₀ * shift t : (ZMod (p * c₁))ˣ) : ZMod (p * c₁)) =
            (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) := by
          simp only [Units.val_mul, shift, Int.cast_mul, Int.cast_natCast]
          calc (p : ZMod (p * c₁)) * (A : ZMod (p * c₁)) *
                ((u₀ : ZMod (p * c₁)) * (1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))))
              = (p : ZMod (p * c₁)) * (A : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) +
                ((p : ZMod (p * c₁)) * (c₁ : ZMod (p * c₁))) *
                  ((A : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) := by ring
            _ = _ := by rw [hmul0, zero_mul, add_zero]
        have hB_eq : B = (p : ℤ) * (B / (p : ℤ)) := (Int.mul_ediv_cancel' hpB).symm
        have h2 : (B : ZMod (p * c₁)) * (↑(u₀ * shift t)⁻¹ : ZMod (p * c₁)) =
            (B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁)) := by
          rw [mul_inv_rev, Units.val_mul]
          change (B : ZMod (p * c₁)) * ((1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) * (↑u₀⁻¹ : ZMod (p * c₁))) = _
          conv_lhs => rw [hB_eq, Int.cast_mul, Int.cast_natCast]
          conv_rhs => rw [hB_eq, Int.cast_mul, Int.cast_natCast]
          calc (p : ZMod (p * c₁)) * ((B / (p : ℤ) : ℤ) : ZMod (p * c₁)) *
                ((1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) * (↑u₀⁻¹ : ZMod (p * c₁)))
              = (p : ZMod (p * c₁)) * ((B / (p : ℤ) : ℤ) : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁)) -
                ((p : ZMod (p * c₁)) * (c₁ : ZMod (p * c₁))) *
                  (((B / (p : ℤ) : ℤ) : ZMod (p * c₁)) * (t.val : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁))) := by ring
            _ = _ := by rw [hmul0, zero_mul, sub_zero]
        rw [h1, h2]
        -- Lift `u₀` and `u₀⁻¹` to integers and compare `stdAddChar` mod `p * c₁` vs mod `c₁`!
        set z1 : ℤ := ((u₀ : ZMod (p * c₁)).val : ℤ)
        set z2 : ℤ := ((↑u₀⁻¹ : ZMod (p * c₁)).val : ℤ)
        have hz1 : (z1 : ZMod (p * c₁)) = (u₀ : ZMod (p * c₁)) := by simp [z1]
        have hz2 : (z2 : ZMod (p * c₁)) = (↑u₀⁻¹ : ZMod (p * c₁)) := by simp [z2]
        have hφ1 : (z1 : ZMod c₁) = (φ_u u₀ : ZMod c₁) := by
          change (z1 : ZMod c₁) = φ_r (u₀ : ZMod (p * c₁))
          rw [← hz1, map_intCast]
        have hφ2 : (z2 : ZMod c₁) = (↑(φ_u u₀)⁻¹ : ZMod c₁) := by
          change (z2 : ZMod c₁) = φ_r (↑u₀⁻¹ : ZMod (p * c₁))
          rw [← hz2, map_intCast]
        have hlhs_z : (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) +
              (B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁)) =
            (((p : ℤ) * (A * z1 + (B / (p : ℤ)) * z2) : ℤ) : ZMod (p * c₁)) := by
          rw [← hz1, ← hz2]
          conv_lhs => rw [hB_eq]
          push_cast; ring
        have hrhs_z : (A : ZMod c₁) * (φ_u u₀ : ZMod c₁) +
              ((B / (p : ℤ) : ℤ) : ZMod c₁) * (↑(φ_u u₀)⁻¹ : ZMod c₁) =
            ((A * z1 + (B / (p : ℤ)) * z2 : ℤ) : ZMod c₁) := by
          rw [← hφ1, ← hφ2]; push_cast; ring
        rw [hlhs_z, hrhs_z, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
        congr 1
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        have hcC : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
        push_cast; field_simp [hpC, hcC]
      rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    · rw [ite_eq_right_iff.mpr (fun h => (hpB h).elim)]
      refine Finset.sum_eq_zero fun v _ => ?_
      obtain ⟨u₀, rfl⟩ := hsurj v
      rw [hfib_eq u₀, Finset.sum_image (fun t₁ _ t₂ _ h => hshift_inj (mul_left_cancel h))]
      set c_val : ℕ := ((B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁))).val
      have hp_not_dvd : ¬ (p ∣ c_val) := by
        intro hpcv
        have h1 : ((B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁))) = (c_val : ZMod (p * c₁)) :=
          (ZMod.natCast_zmod_val _).symm
        have hcast := congrArg (ZMod.castHom (dvd_mul_right p c₁) (ZMod p)) h1
        simp only [map_mul, map_intCast, map_natCast] at hcast
        rw [(ZMod.natCast_eq_zero_iff c_val p).mpr hpcv] at hcast
        have hu_unit : IsUnit (ZMod.castHom (dvd_mul_right p c₁) (ZMod p) (↑u₀⁻¹ : ZMod (p * c₁))) :=
          (Units.map (ZMod.castHom (dvd_mul_right p c₁) (ZMod p)).toMonoidHom u₀⁻¹).isUnit
        have hB0 : (B : ZMod p) = 0 := by
          have := congrArg (· * (↑(Units.map (ZMod.castHom (dvd_mul_right p c₁) (ZMod p)).toMonoidHom u₀) : ZMod p)) hcast
          simp only [zero_mul] at this
          have hinv : ZMod.castHom (dvd_mul_right p c₁) (ZMod p) (↑u₀⁻¹ : ZMod (p * c₁)) *
              (↑(Units.map (ZMod.castHom (dvd_mul_right p c₁) (ZMod p)).toMonoidHom u₀) : ZMod p) = 1 := by
            change ZMod.castHom (dvd_mul_right p c₁) (ZMod p) (↑u₀⁻¹ : ZMod (p * c₁)) *
              ZMod.castHom (dvd_mul_right p c₁) (ZMod p) (u₀ : ZMod (p * c₁)) = 1
            rw [← map_mul, Units.inv_mul, map_one]
          rw [mul_assoc, hinv, mul_one] at this; exact this
        exact hpB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0)
      let ζ : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ)))
      have hterm : ∀ t : Fin p,
          ZMod.stdAddChar ((((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * ((u₀ * shift t : (ZMod (p * c₁))ˣ) : ZMod (p * c₁)) +
            (B : ZMod (p * c₁)) * (↑(u₀ * shift t)⁻¹ : ZMod (p * c₁))) =
          ZMod.stdAddChar ((((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) +
            (B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁))) * ζ ^ t.val := fun t => by
        have h1 : (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * ((u₀ * shift t : (ZMod (p * c₁))ˣ) : ZMod (p * c₁)) =
            (((p : ℤ) * A : ℤ) : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) := by
          simp only [Units.val_mul, shift, Int.cast_mul, Int.cast_natCast]
          calc (p : ZMod (p * c₁)) * (A : ZMod (p * c₁)) *
                ((u₀ : ZMod (p * c₁)) * (1 + (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))))
              = (p : ZMod (p * c₁)) * (A : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) +
                ((p : ZMod (p * c₁)) * (c₁ : ZMod (p * c₁))) *
                  ((A : ZMod (p * c₁)) * (u₀ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) := by ring
            _ = _ := by rw [hmul0, zero_mul, add_zero]
        have h2 : (B : ZMod (p * c₁)) * (↑(u₀ * shift t)⁻¹ : ZMod (p * c₁)) =
            (B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁)) +
            (-(((c₁ * (c_val * t.val) : ℕ) : ZMod (p * c₁)))) := by
          have hc_eq : (c_val : ZMod (p * c₁)) = (B : ZMod (p * c₁)) * (↑u₀⁻¹ : ZMod (p * c₁)) :=
            ZMod.natCast_zmod_val _
          rw [mul_inv_rev, Units.val_mul]
          change (B : ZMod (p * c₁)) * ((1 - (c₁ : ZMod (p * c₁)) * (t.val : ZMod (p * c₁))) * (↑u₀⁻¹ : ZMod (p * c₁))) = _
          push_cast; rw [hc_eq]; ring
        rw [h1, h2, ← add_assoc, AddChar.map_add_eq_mul]
        congr 1
        rw [← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe]
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]
        congr 1
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        have hcC : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc₁.ne'
        push_cast; field_simp [hpC, hcC]
      rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum]
      suffices hζ_sum : (∑ t : Fin p, ζ ^ t.val) = 0 by rw [hζ_sum, mul_zero]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hpi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have heq_c : -((c_val : ℂ) / (p : ℂ)) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          calc 2 * (Real.pi : ℂ) * I * (-((c_val : ℂ) / (p : ℂ)))
              = -2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ)) := by ring
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * I) := hk
            _ = 2 * (Real.pi : ℂ) * I * (k : ℂ) := by ring
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        have hkc : -(c_val : ℂ) = (k : ℂ) * (p : ℂ) := by rw [← heq_c]; field_simp [hpC]
        have hkz : -(c_val : ℤ) = k * (p : ℤ) := by exact_mod_cast hkc
        exact hp_not_dvd (Int.natCast_dvd_natCast.mp ⟨-k, by linarith⟩)
      have hζ_pow : ζ ^ p = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        have he : (p : ℂ) * (-2 * (Real.pi : ℂ) * I * ((c_val : ℂ) / (p : ℂ))) =
            ((-c_val : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) := by push_cast; field_simp [hpC]
        rw [he]; exact Complex.exp_int_mul_two_pi_mul_I (-c_val : ℤ)
      have hgeom : (ζ - 1) * (∑ t : Fin p, ζ ^ t.val) = ζ ^ p - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ζ ^ n), mul_comm]; exact geom_sum_mul ζ p
      rw [hζ_pow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)
  · -- Case 2: `¬ p ∣ c₁` (`p.Coprime c₁`, direct CRT!)
    rw [ite_eq_left_iff.mpr (fun h => (h hpc).elim)]
    have hcop : p.Coprime c₁ := hp.coprime_iff_not_dvd.mpr hpc
    rw [kloostermanSum_crt hcop]
    simp only [map_mul, map_intCast, map_natCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have hp_inv : (p : ZMod c₁) * (p : ZMod c₁)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p c₁).mpr hcop)
    have hslot1 : (p : ZMod c₁) * (A : ZMod c₁) * (p : ZMod c₁)⁻¹ = (A : ZMod c₁) := by
      calc (p : ZMod c₁) * (A : ZMod c₁) * (p : ZMod c₁)⁻¹
          = ((p : ZMod c₁) * (p : ZMod c₁)⁻¹) * (A : ZMod c₁) := by ring
        _ = (A : ZMod c₁) := by rw [hp_inv, one_mul]
    rw [hslot1]
    by_cases hpB : (p : ℤ) ∣ B
    · rw [ite_eq_left_iff.mpr (fun h => (h hpB).elim)]
      have hB0 : (B : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mpr hpB
      rw [hB0, zero_mul]
      have hkl00 : kloostermanSum p (0 : ZMod p) 0 = ((p : ℂ) - 1) := by
        unfold kloostermanSum
        simp only [zero_mul, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, ZMod.card_units_eq_totient, Nat.totient_prime hp]
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      have hBdiv : (B : ZMod c₁) * (p : ZMod c₁)⁻¹ = ((B / (p : ℤ) : ℤ) : ZMod c₁) := by
        conv_lhs => rw [← Int.mul_ediv_cancel' hpB, Int.cast_mul, Int.cast_natCast]
        calc (p : ZMod c₁) * ((B / (p : ℤ) : ℤ) : ZMod c₁) * (p : ZMod c₁)⁻¹
            = ((p : ZMod c₁) * (p : ZMod c₁)⁻¹) * ((B / (p : ℤ) : ℤ) : ZMod c₁) := by ring
          _ = _ := by rw [hp_inv, one_mul]
      rw [hkl00, hBdiv]; ring
    · rw [ite_eq_right_iff.mpr (fun h => (hpB h).elim), zero_sub]
      have : Fact p.Prime := ⟨hp⟩
      have hBne : (B : ZMod p) ≠ 0 := fun h => hpB ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h)
      have hc1_ne : (c₁ : ZMod p) ≠ 0 := fun h => hpc ((ZMod.natCast_eq_zero_iff c₁ p).mp h)
      have hne : (B : ZMod p) * (c₁ : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hBne (inv_ne_zero hc1_ne)
      obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr hne)
      rw [← hw, kloostermanSum_prime_zero_unit hp w]; ring

set_option maxHeartbeats 800000 in
/-- Specialized SCS form of `kloostermanSum_prime_mul_left` for unit-twisted second slot. -/
theorem kloostermanSum_scs_prime_mul {p c₁ u h₁ n : ℕ} {ε : ℤ}
    (hp : Nat.Prime p) (hc₁ : 0 < c₁) (hcop_uc : u.Coprime c₁) (hcop_up : ¬ p ∣ u)
    (hph₁ : p ∣ h₁) (hε : |ε| = 1) [NeZero (p * c₁)] [NeZero c₁] :
    have hcop_upc : u.Coprime (p * c₁) := (hp.coprime_iff_not_dvd.mpr hcop_up).symm.mul_right hcop_uc
    kloostermanSum (p * c₁) (h₁ : ZMod (p * c₁))
        ((↑(ZMod.unitOfCoprime u hcop_upc)⁻¹ : ZMod (p * c₁)) *
          ((ε : ZMod (p * c₁)) * (n : ZMod (p * c₁)))) =
      (if p ∣ n then
        (p : ℂ) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
          ((↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((n / p : ℕ) : ZMod c₁)))
      else 0) -
      (if hnd : ¬ p ∣ c₁ then
        have hcop_up_c : (u * p).Coprime c₁ := hcop_uc.mul_left (hp.coprime_iff_not_dvd.mpr hnd)
        kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
          ((↑(ZMod.unitOfCoprime (u * p) hcop_up_c)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (n : ZMod c₁)))
      else 0) := by
  intro hcop_upc
  set b₀ : ℕ := ((↑(ZMod.unitOfCoprime u hcop_upc)⁻¹ : ZMod (p * c₁))).val
  have hb₀_eq : (b₀ : ZMod (p * c₁)) = (↑(ZMod.unitOfCoprime u hcop_upc)⁻¹ : ZMod (p * c₁)) :=
    ZMod.natCast_zmod_val _
  have hb₀_cop : b₀.Coprime (p * c₁) := by
    have hu : IsUnit (b₀ : ZMod (p * c₁)) := by rw [hb₀_eq]; exact (ZMod.unitOfCoprime u hcop_upc)⁻¹.isUnit
    exact (ZMod.isUnit_iff_coprime b₀ (p * c₁)).mp hu
  have hnb₀ : ¬ p ∣ b₀ := fun h => hp.not_dvd_one (by
    have h1 : p ∣ Nat.gcd b₀ (p * c₁) := Nat.dvd_gcd h (dvd_mul_right p c₁)
    rwa [hb₀_cop.gcd_eq_one] at h1)
  have hb₀_c₁ : (b₀ : ZMod c₁) = (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) := by
    have hmul : (u : ZMod (p * c₁)) * (b₀ : ZMod (p * c₁)) = 1 := by
      rw [hb₀_eq, ← ZMod.coe_unitOfCoprime u hcop_upc, Units.mul_inv]
    have hcast := congrArg (ZMod.castHom (dvd_mul_left c₁ p) (ZMod c₁)) hmul
    simp only [map_mul, map_natCast, map_one] at hcast
    calc (b₀ : ZMod c₁) = (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * ((u : ZMod c₁) * (b₀ : ZMod c₁)) := by
          rw [← mul_assoc, ← ZMod.coe_unitOfCoprime u hcop_uc, Units.inv_mul, one_mul]
      _ = (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) := by rw [hcast, mul_one]
  set B : ℤ := (b₀ : ℤ) * ε * (n : ℤ)
  have hB_pc : (B : ZMod (p * c₁)) =
      (↑(ZMod.unitOfCoprime u hcop_upc)⁻¹ : ZMod (p * c₁)) * ((ε : ZMod (p * c₁)) * (n : ZMod (p * c₁))) := by
    dsimp only [B]; push_cast; rw [hb₀_eq]; ring
  have hA_pc : (h₁ : ZMod (p * c₁)) = (((p : ℤ) * ((h₁ / p : ℕ) : ℤ) : ℤ) : ZMod (p * c₁)) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hph₁]
  rw [hA_pc, ← hB_pc, kloostermanSum_prime_mul_left hp hc₁ ((h₁ / p : ℕ) : ℤ) B]
  have hpB_iff : (p : ℤ) ∣ B ↔ p ∣ n := by
    dsimp only [B]
    have hp_prime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · intro hd
      rcases hp_prime_z.dvd_or_dvd hd with h1 | h2
      · rcases hp_prime_z.dvd_or_dvd h1 with hb | hε'
        · exact False.elim (hnb₀ (Int.natCast_dvd_natCast.mp hb))
        · have h1' : (p : ℤ) ∣ 1 := by
            rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hε with rfl | rfl
            · exact hε'
            · exact dvd_neg.mp hε'
          exact False.elim (hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1'))
      · exact Int.natCast_dvd_natCast.mp h2
    · intro hpn
      have : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
      exact dvd_mul_of_dvd_right this _
  congr 1
  · by_cases hpn : p ∣ n
    · have hpB : (p : ℤ) ∣ B := hpB_iff.mpr hpn
      rw [ite_eq_left_iff.mpr (fun h => (h hpB).elim), ite_eq_left_iff.mpr (fun h => (h hpn).elim)]
      congr 2
      · simp only [Int.cast_natCast]
      · have hdiv_eq : B / (p : ℤ) = (b₀ : ℤ) * ε * ((n / p : ℕ) : ℤ) := by
          have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.pos.ne'
          apply Int.eq_of_mul_eq_mul_left hp_ne
          rw [Int.mul_ediv_cancel' hpB]
          dsimp only [B]
          calc (b₀ : ℤ) * ε * (n : ℤ)
              = (b₀ : ℤ) * ε * ((p : ℤ) * ((n / p : ℕ) : ℤ)) := by
                congr 1; rw [← Nat.cast_mul, Nat.mul_div_cancel' hpn]
            _ = (p : ℤ) * ((b₀ : ℤ) * ε * ((n / p : ℕ) : ℤ)) := by ring
        rw [hdiv_eq, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hb₀_c₁]; ring
    · have hnpB : ¬ (p : ℤ) ∣ B := fun h => hpn (hpB_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h => (hnpB h).elim), ite_eq_right_iff.mpr (fun h => (hpn h).elim)]
  · by_cases hnd : ¬ p ∣ c₁
    · rw [ite_eq_left_iff.mpr (fun h => (h hnd).elim), dite_eq_left hnd]
      have hcop_up_c : (u * p).Coprime c₁ := hcop_uc.mul_left (hp.coprime_iff_not_dvd.mpr hnd)
      congr 1
      · simp only [Int.cast_natCast]
      · have hinv_mul : (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * (p : ZMod c₁)⁻¹ =
            (↑(ZMod.unitOfCoprime (u * p) hcop_up_c)⁻¹ : ZMod c₁) := by
          have h1 : (↑(ZMod.unitOfCoprime (u * p) hcop_up_c) : ZMod c₁) *
              ((↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * (p : ZMod c₁)⁻¹) = 1 := by
            rw [ZMod.coe_unitOfCoprime, Nat.cast_mul]
            have hu1 : (u : ZMod c₁) * (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) = 1 := by
              rw [← ZMod.coe_unitOfCoprime u hcop_uc, Units.mul_inv]
            have hp1 : (p : ZMod c₁) * (p : ZMod c₁)⁻¹ = 1 :=
              ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p c₁).mpr (hp.coprime_iff_not_dvd.mpr hnd))
            calc (u : ZMod c₁) * (p : ZMod c₁) * ((↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * (p : ZMod c₁)⁻¹)
                = ((u : ZMod c₁) * (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁)) * ((p : ZMod c₁) * (p : ZMod c₁)⁻¹) := by ring
              _ = 1 := by rw [hu1, hp1, mul_one]
          calc (↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * (p : ZMod c₁)⁻¹
              = (↑(ZMod.unitOfCoprime (u * p) hcop_up_c)⁻¹ : ZMod c₁) *
                  ((↑(ZMod.unitOfCoprime (u * p) hcop_up_c) : ZMod c₁) *
                    ((↑(ZMod.unitOfCoprime u hcop_uc)⁻¹ : ZMod c₁) * (p : ZMod c₁)⁻¹)) := by
                    rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = _ := by rw [h1, mul_one]
        dsimp only [B]; rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hb₀_c₁, ← hinv_mul]; ring
    · rw [ite_eq_right_iff.mpr (fun h => (hnd h).elim), dite_eq_right hnd]

/-! ### 2. `S`-Avoiding Kloosterman Sum & Global Multi-Prime Expansion -/

/-- Full unit-coprime Kloosterman sum up to `Qmax` (matching `BilateralLocal.geom u 1`). -/
def scsKlUnitSum (Qmax u h₁ : ℕ) (ε : ℤ) (k l : ℕ) (g : ℕ → ℂ) : ℂ :=
  ∑ c ∈ (Finset.Icc 1 Qmax).filter (fun c => u.Coprime c),
    if h : u.Coprime c ∧ c ≠ 0 then
      have : NeZero c := ⟨h.2⟩
      g c * kloostermanSum c (h₁ : ZMod c)
        ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k * l : ℕ) : ZMod c)))
    else 0

/-- Same sum avoiding all primes `p ∈ S`. -/
def scsKlUnitSumAvoid (S : Finset ℕ) (Qmax u h₁ : ℕ) (ε : ℤ) (k l : ℕ) (g : ℕ → ℂ) : ℂ :=
  ∑ c ∈ (Finset.Icc 1 Qmax).filter (fun c => u.Coprime c ∧ ∀ p ∈ S, ¬ p ∣ c),
    if h : u.Coprime c ∧ c ≠ 0 then
      have : NeZero c := ⟨h.2⟩
      g c * kloostermanSum c (h₁ : ZMod c)
        ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k * l : ℕ) : ZMod c)))
    else 0

theorem scsKlUnitSumAvoid_empty (Qmax u h₁ : ℕ) (ε : ℤ) (k l : ℕ) (g : ℕ → ℂ) :
    scsKlUnitSumAvoid ∅ Qmax u h₁ ε k l g = scsKlUnitSum Qmax u h₁ ε k l g := by
  unfold scsKlUnitSumAvoid scsKlUnitSum
  congr 1; ext c; simp

theorem scsKlUnitSumAvoid_insert_of_dvd {S : Finset ℕ} {p Qmax u h₁ k l : ℕ} {ε : ℤ} {g : ℕ → ℂ}
    (hp : Nat.Prime p) (hpu : p ∣ u) :
    scsKlUnitSumAvoid (insert p S) Qmax u h₁ ε k l g =
      scsKlUnitSumAvoid S Qmax u h₁ ε k l g := by
  unfold scsKlUnitSumAvoid
  congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
  refine ⟨fun ⟨hc, hu, _, hS⟩ => ⟨hc, hu, hS⟩, fun ⟨hc, hu, hS⟩ => ⟨hc, hu, fun hpc => ?_, hS⟩⟩
  have h1 : p ∣ Nat.gcd u c := Nat.dvd_gcd hpu hpc
  rw [hu.gcd_eq_one] at h1; exact hp.not_dvd_one h1

set_option maxHeartbeats 1200000 in
/-- 1-step prime recursion for `scsKlUnitSumAvoid (insert p S)` (`p ∉ S`, `p ∣ h₁`, `¬ p ∣ u`). -/
theorem scsKlUnitSumAvoid_step {S : Finset ℕ} {p Qmax u h₁ k l : ℕ} {ε : ℤ} {g : ℕ → ℂ}
    (hp : Nat.Prime p) (hpS : p ∉ S) (hS_prime : ∀ q ∈ S, Nat.Prime q)
    (hph₁ : p ∣ h₁) (hnpu : ¬ p ∣ u) (hε : |ε| = 1) :
    scsKlUnitSumAvoid (insert p S) Qmax u h₁ ε k l g =
      scsKlUnitSumAvoid S Qmax u h₁ ε k l g +
      scsKlUnitSumAvoid S (Qmax / p) (u * p) (h₁ / p) ε k l (fun c => g (p * c)) -
      (if p ∣ k then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) else 0) -
      (if p ∣ l then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε k (l / p) (fun c => g (p * c)) else 0) +
      (if p ∣ k ∧ p ∣ l then
        (p : ℂ) * (
          scsKlUnitSumAvoid (insert p S) (Qmax / p) u h₁ ε (k / p) (l / p) (fun c => g (p * c)) +
          (if p ^ 2 ∣ h₁ then
            (p : ℂ) * scsKlUnitSumAvoid S (Qmax / (p * p)) u (h₁ / (p * p)) ε (k / p) (l / p) (fun c => g (p * p * c))
          else 0) -
          scsKlUnitSumAvoid S (Qmax / (p * p)) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * p * c)))
      else 0) := by
  have hp_pos : 0 < p := hp.pos
  -- Step 1: Split `scsKlUnitSumAvoid S` into `¬ p ∣ c` (`insert p S`) and `p ∣ c` (`c = p * c₁`)!
  let T_S := (Finset.Icc 1 Qmax).filter (fun c => u.Coprime c ∧ ∀ q ∈ S, ¬ q ∣ c)
  have hsplit_p : scsKlUnitSumAvoid S Qmax u h₁ ε k l g -
      scsKlUnitSumAvoid (insert p S) Qmax u h₁ ε k l g =
      ∑ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
        if h : u.Coprime (p * c₁) ∧ p * c₁ ≠ 0 then
          have : NeZero (p * c₁) := ⟨h.2⟩
          g (p * c₁) * kloostermanSum (p * c₁) (h₁ : ZMod (p * c₁))
            ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p * c₁)) *
              ((ε : ZMod (p * c₁)) * ((k * l : ℕ) : ZMod (p * c₁))))
        else 0 := by
    have hfilt_not : T_S.filter (fun c => ¬ p ∣ c) =
        (Finset.Icc 1 Qmax).filter (fun c => u.Coprime c ∧ ∀ q ∈ insert p S, ¬ q ∣ c) := by
      ext c; simp only [T_S, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
    have hsum_part := (Finset.sum_filter_add_sum_filter_not T_S (fun c => p ∣ c)
      (f := fun c => if h : u.Coprime c ∧ c ≠ 0 then
        have : NeZero c := ⟨h.2⟩
        g c * kloostermanSum c (h₁ : ZMod c)
          ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k * l : ℕ) : ZMod c)))
      else 0)).symm
    have hsub_eq : scsKlUnitSumAvoid S Qmax u h₁ ε k l g -
        scsKlUnitSumAvoid (insert p S) Qmax u h₁ ε k l g =
        ∑ c ∈ T_S.filter (fun c => p ∣ c),
          if h : u.Coprime c ∧ c ≠ 0 then
            have : NeZero c := ⟨h.2⟩
            g c * kloostermanSum c (h₁ : ZMod c)
              ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k * l : ℕ) : ZMod c)))
          else 0 := by
      unfold scsKlUnitSumAvoid
      rw [← hfilt_not]; linear_combination hsum_part
    rw [hsub_eq]
    refine Finset.sum_bij (fun c _ => c / p) (fun c hc => ?_) (fun a ha b hb h => ?_) (fun c₁ hc₁ => ?_) (fun c hc => ?_)
    · obtain ⟨hT, hpc⟩ := Finset.mem_filter.mp hc
      obtain ⟨hI, hu, hS⟩ := Finset.mem_filter.mp hT
      obtain ⟨hc1, hcQ⟩ := Finset.mem_Icc.mp hI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hc1 hpc) hp_pos,
        Nat.div_le_div_right hcQ⟩, hu.coprime_dvd_right (Nat.div_dvd_of_dvd hpc),
        fun q hq hqdiv => hS q hq (hqdiv.trans (Nat.div_dvd_of_dvd hpc))⟩
    · have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', h]
    · obtain ⟨hI, hu, hS⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc1, hcQ⟩ := Finset.mem_Icc.mp hI
      refine ⟨p * c₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
        (mul_comm p c₁).trans_le ((Nat.le_div_iff_mul_le hp_pos).mp hcQ)⟩,
        (hp.coprime_iff_not_dvd.mpr hnpu).symm.mul_right hu,
        fun q hq hqpc => ?_⟩, dvd_mul_right p c₁⟩, Nat.mul_div_cancel_left c₁ hp_pos⟩
      rcases (hS_prime q hq).dvd_mul.mp hqpc with hqp | hqc
      · have hqeq : q = p := ((hp.eq_one_or_self_of_dvd q hqp).resolve_left (hS_prime q hq).ne_one)
        exact hpS (hqeq ▸ hq)
      · exact hS q hq hqc
    · have hpc := (Finset.mem_filter.mp hc).2
      rw [Nat.mul_div_cancel' hpc]
  -- Step 2: Apply `kloostermanSum_scs_prime_mul` to every `c₁` on the RHS of `hsplit_p`!
  have hrhs_p : (∑ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
        if h : u.Coprime (p * c₁) ∧ p * c₁ ≠ 0 then
          have : NeZero (p * c₁) := ⟨h.2⟩
          g (p * c₁) * kloostermanSum (p * c₁) (h₁ : ZMod (p * c₁))
            ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p * c₁)) *
              ((ε : ZMod (p * c₁)) * ((k * l : ℕ) : ZMod (p * c₁))))
        else 0) =
      (if p ∣ k * l then
        (p : ℂ) * ∑ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
          if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
            have : NeZero c₁ := ⟨h.2⟩
            g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
              ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((k * l / p : ℕ) : ZMod c₁)))
          else 0
      else 0) -
      scsKlUnitSumAvoid S (Qmax / p) (u * p) (h₁ / p) ε k l (fun c => g (p * c)) := by
    have hterm : ∀ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
        (if h : u.Coprime (p * c₁) ∧ p * c₁ ≠ 0 then
          have : NeZero (p * c₁) := ⟨h.2⟩
          g (p * c₁) * kloostermanSum (p * c₁) (h₁ : ZMod (p * c₁))
            ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p * c₁)) *
              ((ε : ZMod (p * c₁)) * ((k * l : ℕ) : ZMod (p * c₁))))
        else 0) =
        (if p ∣ k * l then
          (p : ℂ) * (if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
            have : NeZero c₁ := ⟨h.2⟩
            g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
              ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((k * l / p : ℕ) : ZMod c₁)))
          else 0)
        else 0) -
        (if ¬ p ∣ c₁ then
          if h : (u * p).Coprime c₁ ∧ c₁ ≠ 0 then
            have : NeZero c₁ := ⟨h.2⟩
            g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
              ((↑(ZMod.unitOfCoprime (u * p) h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((k * l : ℕ) : ZMod c₁)))
          else 0
        else 0) := fun c₁ hc₁ => by
      obtain ⟨hI, huc, _⟩ := Finset.mem_filter.mp hc₁
      have hc₁_pos : 0 < c₁ := (Finset.mem_Icc.mp hI).1
      have hupc : u.Coprime (p * c₁) := (hp.coprime_iff_not_dvd.mpr hnpu).symm.mul_right huc
      have hpc_ne : p * c₁ ≠ 0 := Nat.mul_ne_zero hp_pos.ne' hc₁_pos.ne'
      have : NeZero (p * c₁) := ⟨hpc_ne⟩
      have : NeZero c₁ := ⟨hc₁_pos.ne'⟩
      rw [dite_eq_left ⟨hupc, hpc_ne⟩]
      dsimp only
      have hk := kloostermanSum_scs_prime_mul (n := k * l) hp hc₁_pos huc hnpu hph₁ hε
      rw [hk, mul_sub]
      congr 1
      · by_cases h1 : p ∣ k * l
        · rw [ite_eq_left_iff.mpr (fun h => (h h1).elim), ite_eq_left_iff.mpr (fun h => (h h1).elim),
            dite_eq_left ⟨huc, hc₁_pos.ne'⟩]; ring
        · rw [ite_eq_right_iff.mpr (fun h => (h1 h).elim), ite_eq_right_iff.mpr (fun h => (h1 h).elim), mul_zero]
      · by_cases hnd : ¬ p ∣ c₁
        · have hup_c : (u * p).Coprime c₁ := huc.mul_left (hp.coprime_iff_not_dvd.mpr hnd)
          rw [dite_eq_left hnd, ite_eq_left_iff.mpr (fun h => (h hnd).elim), dite_eq_left ⟨hup_c, hc₁_pos.ne'⟩]
        · rw [dite_eq_right hnd, ite_eq_right_iff.mpr (fun h => (hnd h).elim), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · split_ifs
      · rw [Finset.mul_sum]
      · simp
    · rw [← Finset.sum_filter]
      unfold scsKlUnitSumAvoid
      congr 1; ext c₁
      simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]
      constructor
      · rintro ⟨⟨hI, hu, hS⟩, hnd⟩; exact ⟨hI, ⟨hu, hp.coprime_iff_not_dvd.mpr hnd⟩, hS⟩
      · rintro ⟨hI, ⟨hu, hpc⟩, hS⟩; exact ⟨⟨hI, hu, hS⟩, hp.coprime_iff_not_dvd.mp hpc⟩
  -- Step 3: Now handle the `p ∣ k * l` term by splitting into `p ∣ k`, `p ∣ l`, and `p ∣ k ∧ p ∣ l`!
  have hp_kl : (if p ∣ k * l then
        (p : ℂ) * ∑ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
          if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
            have : NeZero c₁ := ⟨h.2⟩
            g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
              ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((k * l / p : ℕ) : ZMod c₁)))
          else 0
      else 0) =
      (if p ∣ k then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) else 0) +
      (if p ∣ l then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε k (l / p) (fun c => g (p * c)) else 0) -
      (if p ∣ k ∧ p ∣ l then
        (p : ℂ) * (
          scsKlUnitSumAvoid (insert p S) (Qmax / p) u h₁ ε (k / p) (l / p) (fun c => g (p * c)) +
          (if p ^ 2 ∣ h₁ then
            (p : ℂ) * scsKlUnitSumAvoid S (Qmax / (p * p)) u (h₁ / (p * p)) ε (k / p) (l / p) (fun c => g (p * p * c))
          else 0) -
          scsKlUnitSumAvoid S (Qmax / (p * p)) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * p * c)))
      else 0) := by
    by_cases hpk : p ∣ k
    · by_cases hpl : p ∣ l
      · -- Both `p ∣ k` and `p ∣ l`!
        have hpkl : p ∣ k * l := dvd_mul_of_dvd_left hpk l
        rw [ite_eq_left_iff.mpr (fun h => (h hpkl).elim), ite_eq_left_iff.mpr (fun h => (h hpk).elim),
          ite_eq_left_iff.mpr (fun h => (h hpl).elim), ite_eq_left_iff.mpr (fun h => (h ⟨hpk, hpl⟩).elim)]
        have hkdiv : k * l / p = (k / p) * l := by rw [mul_comm k l, Nat.mul_div_assoc l hpk, mul_comm]
        have hldiv : k * l / p = k * (l / p) := by rw [Nat.mul_div_assoc k hpl]
        have hsum_k : (∑ c₁ ∈ (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁),
            if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
              have : NeZero c₁ := ⟨h.2⟩
              g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * ((k * l / p : ℕ) : ZMod c₁)))
            else 0) =
            scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) := by
          unfold scsKlUnitSumAvoid; simp_rw [hkdiv]
        have hsum_l : scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε k (l / p) (fun c => g (p * c)) =
            scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) := by
          unfold scsKlUnitSumAvoid
          have hkl_eq : k * (l / p) = (k / p) * l := by rw [← hldiv, hkdiv]
          simp_rw [hkl_eq]
        rw [hsum_k, hsum_l]
        -- Remains to show: `scsKlUnitSumAvoid S (Qmax/p) u (h₁/p) ε (k/p) l =` the 3-term bracket!
        -- Notice `(k/p) * l = p * ((k/p) * (l/p))`!
        suffices hboth : scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) =
            scsKlUnitSumAvoid (insert p S) (Qmax / p) u h₁ ε (k / p) (l / p) (fun c => g (p * c)) +
            (if p ^ 2 ∣ h₁ then
              (p : ℂ) * scsKlUnitSumAvoid S (Qmax / (p * p)) u (h₁ / (p * p)) ε (k / p) (l / p) (fun c => g (p * p * c))
            else 0) -
            scsKlUnitSumAvoid S (Qmax / (p * p)) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * p * c)) by
          rw [hboth]; ring
        -- Split `c₁` into `¬ p ∣ c₁` (unit-transfer `p` to `h₁/p` → `h₁`) and `p ∣ c₁` (`c₁ = p * c₂`, swap + `kloostermanSum_prime_mul_left`)!
        let T1 := (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ S, ¬ q ∣ c₁)
        have hsplit1 : scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) =
            (∑ c₁ ∈ T1.filter (fun c₁ => ¬ p ∣ c₁),
              if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
                have : NeZero c₁ := ⟨h.2⟩
                g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                  ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)))
              else 0) +
            (∑ c₁ ∈ T1.filter (fun c₁ => p ∣ c₁),
              if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
                have : NeZero c₁ := ⟨h.2⟩
                g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                  ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)))
              else 0) := by
          unfold scsKlUnitSumAvoid
          rw [add_comm]
          exact (Finset.sum_filter_add_sum_filter_not T1 (fun c₁ => p ∣ c₁) _).symm
        rw [hsplit1]
        have hpart_nd : (∑ c₁ ∈ T1.filter (fun c₁ => ¬ p ∣ c₁),
            if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
              have : NeZero c₁ := ⟨h.2⟩
              g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)))
            else 0) =
            scsKlUnitSumAvoid (insert p S) (Qmax / p) u h₁ ε (k / p) (l / p) (fun c => g (p * c)) := by
          unfold scsKlUnitSumAvoid
          have hf : T1.filter (fun c₁ => ¬ p ∣ c₁) =
              (Finset.Icc 1 (Qmax / p)).filter (fun c₁ => u.Coprime c₁ ∧ ∀ q ∈ insert p S, ¬ q ∣ c₁) := by
            ext c₁; simp only [T1, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
          rw [hf]; refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
          obtain ⟨hI, huc, hS'⟩ := Finset.mem_filter.mp hc₁
          have hc₁_pos : 0 < c₁ := (Finset.mem_Icc.mp hI).1
          have hnd : ¬ p ∣ c₁ := hS' p (Finset.mem_insert_self p S)
          have hcop_pc : p.Coprime c₁ := hp.coprime_iff_not_dvd.mpr hnd
          have : NeZero c₁ := ⟨hc₁_pos.ne'⟩
          rw [dite_eq_left ⟨huc, hc₁_pos.ne'⟩, dite_eq_left ⟨huc, hc₁_pos.ne'⟩]
          refine congrArg (g (p * c₁) * ·) ?_
          let up : (ZMod c₁)ˣ := ZMod.unitOfCoprime p hcop_pc
          have harg2 : (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)) =
              (up : ZMod c₁) * ((↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * (l / p) : ℕ) : ZMod c₁))) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hpl]
            simp only [up, ZMod.coe_unitOfCoprime, Nat.cast_mul]; ring
          have harg1 : (up : ZMod c₁) * ((h₁ / p : ℕ) : ZMod c₁) = (h₁ : ZMod c₁) := by
            simp only [up, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, Nat.mul_div_cancel' hph₁]
          rw [harg2, kloostermanSum_transfer_unit, harg1]
        have hpart_d : (∑ c₁ ∈ T1.filter (fun c₁ => p ∣ c₁),
            if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
              have : NeZero c₁ := ⟨h.2⟩
              g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)))
            else 0) =
            (if p ^ 2 ∣ h₁ then
              (p : ℂ) * scsKlUnitSumAvoid S (Qmax / (p * p)) u (h₁ / (p * p)) ε (k / p) (l / p) (fun c => g (p * p * c))
            else 0) -
            scsKlUnitSumAvoid S (Qmax / (p * p)) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * p * c)) := by
          -- Reindex `c₁ = p * c₂` (`c₂ ∈ Icc 1 (Qmax / (p * p))`)!
          have hbij : (∑ c₁ ∈ T1.filter (fun c₁ => p ∣ c₁),
              if h : u.Coprime c₁ ∧ c₁ ≠ 0 then
                have : NeZero c₁ := ⟨h.2⟩
                g (p * c₁) * kloostermanSum c₁ ((h₁ / p : ℕ) : ZMod c₁)
                  ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₁) * ((ε : ZMod c₁) * (((k / p) * l : ℕ) : ZMod c₁)))
              else 0) =
              ∑ c₂ ∈ (Finset.Icc 1 (Qmax / (p * p))).filter (fun c₂ => u.Coprime c₂ ∧ ∀ q ∈ S, ¬ q ∣ c₂),
                if h : u.Coprime (p * c₂) ∧ p * c₂ ≠ 0 then
                  have : NeZero (p * c₂) := ⟨h.2⟩
                  g (p * p * c₂) * kloostermanSum (p * c₂) ((h₁ / p : ℕ) : ZMod (p * c₂))
                    ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p * c₂)) * ((ε : ZMod (p * c₂)) * (((k / p) * l : ℕ) : ZMod (p * c₂))))
                else 0 := by
            refine Finset.sum_bij (fun c₁ _ => c₁ / p) (fun c₁ hc₁ => ?_) (fun a ha b hb h => ?_) (fun c₂ hc₂ => ?_) (fun c₁ hc₁ => ?_)
            · obtain ⟨hT, hpc⟩ := Finset.mem_filter.mp hc₁
              obtain ⟨hI, hu, hS⟩ := Finset.mem_filter.mp hT
              obtain ⟨hc1, hcQ⟩ := Finset.mem_Icc.mp hI
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hc1 hpc) hp_pos, ?_⟩,
                hu.coprime_dvd_right (Nat.div_dvd_of_dvd hpc),
                fun q hq hqd => hS q hq (hqd.trans (Nat.div_dvd_of_dvd hpc))⟩
              exact (Nat.div_le_div_right hcQ).trans_eq (Nat.div_div_eq_div_mul Qmax p p)
            · have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', h]
            · obtain ⟨hI, hu, hS⟩ := Finset.mem_filter.mp hc₂
              obtain ⟨hc1, hcQ⟩ := Finset.mem_Icc.mp hI
              have hle : p * c₂ ≤ Qmax / p := by
                rw [← Nat.div_div_eq_div_mul] at hcQ
                exact (mul_comm p c₂).trans_le ((Nat.le_div_iff_mul_le hp_pos).mp hcQ)
              refine ⟨p * c₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩,
                (hp.coprime_iff_not_dvd.mpr hnpu).symm.mul_right hu, fun q hq hqp => ?_⟩,
                dvd_mul_right p c₂⟩, Nat.mul_div_cancel_left c₂ hp_pos⟩
              rcases (hS_prime q hq).dvd_mul.mp hqp with hqp' | hqc
              · exact hpS (((hp.eq_one_or_self_of_dvd q hqp').resolve_left (hS_prime q hq).ne_one) ▸ hq)
              · exact hS q hq hqc
            · have hpc := (Finset.mem_filter.mp hc₁).2
              rw [mul_assoc, Nat.mul_div_cancel' hpc]
          rw [hbij]
          -- On each `c₂`, swap slots of `kloostermanSum (p * c₂)` and apply `kloostermanSum_prime_mul_left`!
          have hterm2 : ∀ c₂ ∈ (Finset.Icc 1 (Qmax / (p * p))).filter (fun c₂ => u.Coprime c₂ ∧ ∀ q ∈ S, ¬ q ∣ c₂),
              (if h : u.Coprime (p * c₂) ∧ p * c₂ ≠ 0 then
                have : NeZero (p * c₂) := ⟨h.2⟩
                g (p * p * c₂) * kloostermanSum (p * c₂) ((h₁ / p : ℕ) : ZMod (p * c₂))
                  ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod (p * c₂)) * ((ε : ZMod (p * c₂)) * (((k / p) * l : ℕ) : ZMod (p * c₂))))
              else 0) =
              (if p ^ 2 ∣ h₁ then
                (p : ℂ) * (if h : u.Coprime c₂ ∧ c₂ ≠ 0 then
                  have : NeZero c₂ := ⟨h.2⟩
                  g (p * p * c₂) * kloostermanSum c₂ ((h₁ / (p * p) : ℕ) : ZMod c₂)
                    ((↑(ZMod.unitOfCoprime u h.1)⁻¹ : ZMod c₂) * ((ε : ZMod c₂) * (((k / p) * (l / p) : ℕ) : ZMod c₂)))
                else 0)
              else 0) -
              (if ¬ p ∣ c₂ then
                if h : (u * p).Coprime c₂ ∧ c₂ ≠ 0 then
                  have : NeZero c₂ := ⟨h.2⟩
                  g (p * p * c₂) * kloostermanSum c₂ ((h₁ / p : ℕ) : ZMod c₂)
                    ((↑(ZMod.unitOfCoprime (u * p) h.1)⁻¹ : ZMod c₂) * ((ε : ZMod c₂) * (((k / p) * (l / p) : ℕ) : ZMod c₂)))
                else 0
              else 0) := fun c₂ hc₂ => by
            obtain ⟨hI, huc, _⟩ := Finset.mem_filter.mp hc₂
            have hc₂_pos : 0 < c₂ := (Finset.mem_Icc.mp hI).1
            have hupc : u.Coprime (p * c₂) := (hp.coprime_iff_not_dvd.mpr hnpu).symm.mul_right huc
            have hpc_ne : p * c₂ ≠ 0 := Nat.mul_ne_zero hp_pos.ne' hc₂_pos.ne'
            have : NeZero (p * c₂) := ⟨hpc_ne⟩
            have : NeZero c₂ := ⟨hc₂_pos.ne'⟩
            rw [dite_eq_left ⟨hupc, hpc_ne⟩]
            dsimp only
            rw [kloostermanSum_swap]
            set b₀ : ℕ := ((↑(ZMod.unitOfCoprime u hupc)⁻¹ : ZMod (p * c₂))).val
            have hb₀_eq : (b₀ : ZMod (p * c₂)) = (↑(ZMod.unitOfCoprime u hupc)⁻¹ : ZMod (p * c₂)) :=
              ZMod.natCast_zmod_val _
            have hb₀_c₂ : (b₀ : ZMod c₂) = (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂) := by
              have hmul : (u : ZMod (p * c₂)) * (b₀ : ZMod (p * c₂)) = 1 := by
                rw [hb₀_eq, ← ZMod.coe_unitOfCoprime u hupc, Units.mul_inv]
              have hcast := congrArg (ZMod.castHom (dvd_mul_left c₂ p) (ZMod c₂)) hmul
              simp only [map_mul, map_natCast, map_one] at hcast
              calc (b₀ : ZMod c₂) = (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂) * ((u : ZMod c₂) * (b₀ : ZMod c₂)) := by
                    rw [← mul_assoc, ← ZMod.coe_unitOfCoprime u huc, Units.inv_mul, one_mul]
                _ = _ := by rw [hcast, mul_one]
            set A' : ℤ := (b₀ : ℤ) * ε * (((k / p) * (l / p) : ℕ) : ℤ)
            have hslot1 : (↑(ZMod.unitOfCoprime u hupc)⁻¹ : ZMod (p * c₂)) *
                  ((ε : ZMod (p * c₂)) * (((k / p) * l : ℕ) : ZMod (p * c₂))) =
                (((p : ℤ) * A' : ℤ) : ZMod (p * c₂)) := by
              have hl_eq : (k / p) * l = p * ((k / p) * (l / p)) := by
                conv_lhs => rw [← Nat.mul_div_cancel' hpl]
                ring
              rw [← hb₀_eq, hl_eq, Nat.cast_mul, Nat.cast_mul]
              dsimp only [A']
              rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
                Nat.cast_mul (k / p) (l / p)]
              ring
            have hA'_c₂ : (A' : ZMod c₂) =
                (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂) * ((ε : ZMod c₂) * (((k / p) * (l / p) : ℕ) : ZMod c₂)) := by
              dsimp only [A']
              rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hb₀_c₂]; ring
            rw [hslot1, ← Int.cast_natCast (h₁ / p), kloostermanSum_prime_mul_left hp hc₂_pos A' ((h₁ / p : ℕ) : ℤ), mul_sub]
            have hp2_iff : (p : ℤ) ∣ ((h₁ / p : ℕ) : ℤ) ↔ p ^ 2 ∣ h₁ := by
              rw [Int.natCast_dvd_natCast, sq]
              exact ⟨fun ⟨q, hq⟩ => ⟨q, by rw [← Nat.mul_div_cancel' hph₁, hq]; ring⟩,
                fun ⟨q, hq⟩ => ⟨q, by
                  have := congrArg (· / p) hq
                  rw [mul_assoc, Nat.mul_div_cancel_left _ hp_pos] at this; exact this⟩⟩
            congr 1
            · by_cases hp2 : p ^ 2 ∣ h₁
              · have hp1' : (p : ℤ) ∣ ((h₁ / p : ℕ) : ℤ) := hp2_iff.mpr hp2
                rw [ite_eq_left_iff.mpr (fun h => (h hp1').elim), ite_eq_left_iff.mpr (fun h => (h hp2).elim),
                  dite_eq_left ⟨huc, hc₂_pos.ne'⟩, kloostermanSum_swap, hA'_c₂]
                have hdiv_eq : ((h₁ / p : ℕ) : ℤ) / (p : ℤ) = ((h₁ / (p * p) : ℕ) : ℤ) := by
                  rw [← Int.natCast_ediv, Nat.div_div_eq_div_mul]
                rw [hdiv_eq, Int.cast_natCast]; ring
              · have hnp1' : ¬ (p : ℤ) ∣ ((h₁ / p : ℕ) : ℤ) := fun h => hp2 (hp2_iff.mp h)
                rw [ite_eq_right_iff.mpr (fun h => (hnp1' h).elim), ite_eq_right_iff.mpr (fun h => (hp2 h).elim), mul_zero]
            · by_cases hnd : ¬ p ∣ c₂
              · have hup_c : (u * p).Coprime c₂ := huc.mul_left (hp.coprime_iff_not_dvd.mpr hnd)
                rw [ite_eq_left_iff.mpr (fun h => (h hnd).elim), ite_eq_left_iff.mpr (fun h => (h hnd).elim),
                  dite_eq_left ⟨hup_c, hc₂_pos.ne'⟩]
                refine congrArg (g (p * p * c₂) * ·) ?_
                rw [Int.cast_natCast, hA'_c₂, kloostermanSum_swap]
                let up : (ZMod c₂)ˣ := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hnd)
                have hp_inv : (p : ZMod c₂)⁻¹ = (↑up⁻¹ : ZMod c₂) := (coe_unitOfCoprime_inv p _).symm
                have hinv_eq : (↑up⁻¹ : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂) =
                    (↑(ZMod.unitOfCoprime (u * p) hup_c)⁻¹ : ZMod c₂) := by
                  have h1 : (↑(ZMod.unitOfCoprime (u * p) hup_c) : ZMod c₂) *
                      ((↑up⁻¹ : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂)) = 1 := by
                    rw [ZMod.coe_unitOfCoprime, Nat.cast_mul]
                    have hu1 : (u : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂) = 1 := by
                      rw [← ZMod.coe_unitOfCoprime u huc, Units.mul_inv]
                    have hp1 : (p : ZMod c₂) * (↑up⁻¹ : ZMod c₂) = 1 := by
                      have hup : (↑up : ZMod c₂) = (p : ZMod c₂) :=
                        ZMod.coe_unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hnd)
                      rw [← hup, Units.mul_inv]
                    calc (u : ZMod c₂) * (p : ZMod c₂) * ((↑up⁻¹ : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂))
                        = ((u : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂)) * ((p : ZMod c₂) * (↑up⁻¹ : ZMod c₂)) := by ring
                      _ = 1 := by rw [hu1, hp1, mul_one]
                  calc (↑up⁻¹ : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂)
                      = (↑(ZMod.unitOfCoprime (u * p) hup_c)⁻¹ : ZMod c₂) *
                          ((↑(ZMod.unitOfCoprime (u * p) hup_c) : ZMod c₂) *
                            ((↑up⁻¹ : ZMod c₂) * (↑(ZMod.unitOfCoprime u huc)⁻¹ : ZMod c₂))) := by
                            rw [← mul_assoc, Units.inv_mul, one_mul]
                    _ = _ := by rw [h1, mul_one]
                rw [hp_inv, mul_comm ((h₁ / p : ℕ) : ZMod c₂), ← kloostermanSum_transfer_unit _ _ _ up⁻¹]
                congr 1; rw [← hinv_eq]; ring
              · rw [ite_eq_right_iff.mpr (fun h => (hnd h).elim), ite_eq_right_iff.mpr (fun h => (hnd h).elim), mul_zero]
          rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib]
          congr 1
          · split_ifs
            · rw [← Finset.mul_sum]; rfl
            · simp
          · rw [← Finset.sum_filter]; unfold scsKlUnitSumAvoid
            congr 1; ext c₂
            simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]
            exact ⟨fun ⟨⟨hI, hu, hS⟩, hnd⟩ => ⟨hI, ⟨hu, hp.coprime_iff_not_dvd.mpr hnd⟩, hS⟩,
              fun ⟨hI, ⟨hu, hpc⟩, hS⟩ => ⟨⟨hI, hu, hS⟩, hp.coprime_iff_not_dvd.mp hpc⟩⟩
        rw [hpart_nd, hpart_d]; ring
      · -- `p ∣ k` and `¬ p ∣ l`
        have hpkl : p ∣ k * l := dvd_mul_of_dvd_left hpk l
        rw [ite_eq_left_iff.mpr (fun h => (h hpkl).elim), ite_eq_left_iff.mpr (fun h => (h hpk).elim),
          ite_eq_right_iff.mpr (fun h => (hpl h).elim), ite_eq_right_iff.mpr (fun h => (hpl h.2).elim)]
        have hkdiv : k * l / p = (k / p) * l := by rw [mul_comm k l, Nat.mul_div_assoc l hpk, mul_comm]
        unfold scsKlUnitSumAvoid; simp_rw [hkdiv]; ring
    · by_cases hpl : p ∣ l
      · -- `¬ p ∣ k` and `p ∣ l`
        have hpkl : p ∣ k * l := dvd_mul_of_dvd_right hpl k
        rw [ite_eq_left_iff.mpr (fun h => (h hpkl).elim), ite_eq_right_iff.mpr (fun h => (hpk h).elim),
          ite_eq_left_iff.mpr (fun h => (h hpl).elim), ite_eq_right_iff.mpr (fun h => (hpk h.1).elim)]
        have hldiv : k * l / p = k * (l / p) := Nat.mul_div_assoc k hpl
        unfold scsKlUnitSumAvoid; simp_rw [hldiv]; ring
      · -- `¬ p ∣ k` and `¬ p ∣ l`
        have hnpkl : ¬ p ∣ k * l := fun h => (hp.dvd_mul.mp h).elim hpk hpl
        rw [ite_eq_right_iff.mpr (fun h => (hnpkl h).elim), ite_eq_right_iff.mpr (fun h => (hpk h).elim),
          ite_eq_right_iff.mpr (fun h => (hpl h).elim), ite_eq_right_iff.mpr (fun h => (hpk h.1).elim)]
        ring
  linear_combination -hsplit_p - hrhs_p - hp_kl

/-- Helper: `scsKlUnitSumAvoid` is `0` when `Qmax = 0`. -/
theorem scsKlUnitSumAvoid_zero_Q (S : Finset ℕ) (u h₁ : ℕ) (ε : ℤ) (k l : ℕ) (g : ℕ → ℂ) :
    scsKlUnitSumAvoid S 0 u h₁ ε k l g = 0 := by
  unfold scsKlUnitSumAvoid; simp

set_option maxHeartbeats 2400000 in
/-- Exact telescoped 1-prime closed form (`p ∉ S`, `p ∣ h₁`, `¬ p ∣ u`):
the `u * p` terms telescope completely so ONLY `s = 0` survives! -/
theorem scsKlUnitSumAvoid_p_closed {S : Finset ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hpS : p ∉ S) (hS_prime : ∀ q ∈ S, Nat.Prime q) :
    ∀ (N : ℕ) {Qmax u h₁ k l : ℕ} {ε : ℤ} {g : ℕ → ℂ},
      k ≤ N → 1 ≤ k → 1 ≤ l → p ∣ h₁ → ¬ p ∣ u → |ε| = 1 →
      scsKlUnitSumAvoid (insert p S) Qmax u h₁ ε k l g =
        scsKlUnitSumAvoid S (Qmax / p) (u * p) (h₁ / p) ε k l (fun c => g (p * c)) +
        ∑ r_k ∈ p.divisors.filter (fun r => r ∣ k),
          ∑ r_l ∈ p.divisors.filter (fun r => r ∣ l ∧ r_k * r ∣ h₁),
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
            ∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / r_k ∧ p ^ s ∣ l / r_l),
              ((p ^ s : ℕ) : ℂ) *
              scsKlUnitSumAvoid S (Qmax / (p ^ s * r_k * r_l)) u (h₁ / (r_k * r_l)) ε
                ((k / r_k) / p ^ s) ((l / r_l) / p ^ s) (fun c => g (p ^ s * r_k * r_l * c)) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hdiv_p : p.divisors = {1, p} := hp.divisors
  have hmu1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by simp
  have hmup : (ArithmeticFunction.moebius p : ℤ) = -1 := by rw [ArithmeticFunction.moebius_apply_prime hp]
  -- Simplify the 4-term `(r_k, r_l) ∈ {1, p}²` sum into explicit `if` form!
  have h4_eq : ∀ (M Qmax u h₁ k l : ℕ) (ε : ℤ) (g : ℕ → ℂ),
      (∑ r_k ∈ p.divisors.filter (fun r => r ∣ k),
        ∑ r_l ∈ p.divisors.filter (fun r => r ∣ l ∧ r_k * r ∣ h₁),
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
          ∑ s ∈ (Finset.range (M + 1)).filter (fun s => p ^ s ∣ k / r_k ∧ p ^ s ∣ l / r_l),
            ((p ^ s : ℕ) : ℂ) *
            scsKlUnitSumAvoid S (Qmax / (p ^ s * r_k * r_l)) u (h₁ / (r_k * r_l)) ε
              ((k / r_k) / p ^ s) ((l / r_l) / p ^ s) (fun c => g (p ^ s * r_k * r_l * c))) =
      (∑ s ∈ (Finset.range (M + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l),
        ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p ^ s) u h₁ ε (k / p ^ s) (l / p ^ s) (fun c => g (p ^ s * c))) -
      (if p ∣ k ∧ p ∣ h₁ then
        (p : ℂ) * ∑ s ∈ (Finset.range (M + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l),
          ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε ((k / p) / p ^ s) (l / p ^ s) (fun c => g (p ^ s * p * c))
      else 0) -
      (if p ∣ l ∧ p ∣ h₁ then
        (p : ℂ) * ∑ s ∈ (Finset.range (M + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l / p),
          ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε (k / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * c))
      else 0) +
      (if p ∣ k ∧ p ∣ l ∧ p ^ 2 ∣ h₁ then
        ((p * p : ℕ) : ℂ) * ∑ s ∈ (Finset.range (M + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l / p),
          ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p * p)) u (h₁ / (p * p)) ε ((k / p) / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * p * c))
      else 0) := fun M Qmax u h₁ k l ε g => by
    rw [hdiv_p]
    have h1ne : (1 : ℕ) ≠ p := hp.ne_one.symm
    simp_rw [Finset.sum_filter, Finset.sum_pair h1ne]
    simp only [one_dvd, ↓reduceIte, mul_one, one_mul, Nat.div_one, hmu1, hmup, sq]
    split_ifs <;> simp_all <;> ring
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro Qmax u h₁ k l ε g hkN hk1 hl1 hph₁ hnpu hε
    rw [h4_eq N Qmax u h₁ k l ε g, scsKlUnitSumAvoid_step hp hpS hS_prime hph₁ hnpu hε]
    -- Helper: split `Finset.range (N + 1)` into `s = 0` and `s = s' + 1`!
    have hrange_split : ∀ (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℂ),
        (∑ s ∈ (Finset.range (N + 1)).filter P, F s) =
          (if P 0 then F 0 else 0) + ∑ s' ∈ (Finset.range N).filter (fun s' => P (s' + 1)), F (s' + 1) := fun P _ F => by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
      ring
    -- Helper: for `a ≥ 1`, `a ≤ N`, `p ^ s ∣ a` implies `s < N` (so `range (N + 1)` and `range (a + 1)` agree)!
    have hrange_trim : ∀ (M₁ M₂ a b : ℕ) (F : ℕ → ℂ), 1 ≤ a → a ≤ M₁ → a ≤ M₂ →
        (∑ s ∈ (Finset.range (M₁ + 1)).filter (fun s => p ^ s ∣ a ∧ p ^ s ∣ b), F s) =
        (∑ s ∈ (Finset.range (M₂ + 1)).filter (fun s => p ^ s ∣ a ∧ p ^ s ∣ b), F s) := fun M₁ M₂ a b F ha h1 h2 => by
      congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      have hbd : p ^ s ∣ a → s < a := fun hd => by
        have hle : p ^ s ≤ a := Nat.le_of_dvd ha hd
        have hlt : s < p ^ s := Nat.lt_pow_self hp.one_lt
        omega
      exact ⟨fun ⟨_, ha', hb'⟩ => ⟨by have := hbd ha'; omega, ha', hb'⟩,
        fun ⟨_, ha', hb'⟩ => ⟨by have := hbd ha'; omega, ha', hb'⟩⟩
    by_cases hboth : p ∣ k ∧ p ∣ l
    · obtain ⟨hpk, hpl⟩ := hboth
      have hk'_pos : 1 ≤ k / p := Nat.div_pos (Nat.le_of_dvd hk1 hpk) hp_pos
      have hl'_pos : 1 ≤ l / p := Nat.div_pos (Nat.le_of_dvd hl1 hpl) hp_pos
      have hk'_lt : k / p < N := lt_of_lt_of_le (Nat.div_lt_self hk1 hp.one_lt) hkN
      have hih := ih (k / p) hk'_lt (Qmax := Qmax / p) (u := u) (h₁ := h₁) (k := k / p) (l := l / p)
        (ε := ε) (g := fun c => g (p * c)) le_rfl hk'_pos hl'_pos hph₁ hnpu hε
      rw [h4_eq (k / p) (Qmax / p) u h₁ (k / p) (l / p) ε (fun c => g (p * c))] at hih
      simp only [hpk, hpl, hph₁, and_self, ↓reduceIte]
      rw [hih]
      -- Simplify `Qmax / p / p = Qmax / (p * p)` so the `(u * p)` terms cancel identically!
      have hQpp : Qmax / p / p = Qmax / (p * p) := Nat.div_div_eq_div_mul Qmax p p
      have hcancel_up :
          scsKlUnitSumAvoid S (Qmax / p / p) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * (p * c))) =
          scsKlUnitSumAvoid S (Qmax / (p * p)) (u * p) (h₁ / p) ε (k / p) (l / p) (fun c => g (p * p * c)) := by
        rw [hQpp]; congr 1; funext c; rw [mul_assoc]
      rw [hcancel_up]
      -- Split each of the 4 sums in `range (N + 1)` into `s = 0` and `s = s' + 1`!
      have hN1 : 1 ≤ N := by omega
      have hkp_leN1 : k / p ≤ N - 1 := by omega
      have hpow_dvd : ∀ (a s' : ℕ), p ∣ a → (p ^ (s' + 1) ∣ a ↔ p ^ s' ∣ a / p) := fun a s' hpa => by
        rw [pow_succ']
        exact ⟨fun ⟨q, hq⟩ => ⟨q, by
            have := congrArg (· / p) hq
            rw [mul_assoc, Nat.mul_div_cancel_left _ hp_pos] at this; exact this⟩,
          fun ⟨q, hq⟩ => ⟨q, by rw [← Nat.mul_div_cancel' hpa, hq]; ring⟩⟩
      have h1_s : (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p ^ s) u h₁ ε (k / p ^ s) (l / p ^ s) (fun c => g (p ^ s * c))) =
          scsKlUnitSumAvoid S Qmax u h₁ ε k l g +
          (p : ℂ) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p ∧ p ^ s' ∣ l / p),
            ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / p ^ s') u h₁ ε (k / p / p ^ s') (l / p / p ^ s')
              (fun c => g (p * (p ^ s' * c))) := by
        rw [hrange_split]
        simp only [pow_zero, one_dvd, and_self, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one]
        congr 1
        rw [show N = (N - 1) + 1 by omega, Finset.mul_sum]
        have htrim := hrange_trim (N - 1) (k / p) (k / p) (l / p)
          (fun s' => (p : ℂ) * (((p ^ s' : ℕ) : ℂ) *
            scsKlUnitSumAvoid S (Qmax / p / p ^ s') u h₁ ε (k / p / p ^ s') (l / p / p ^ s')
              (fun c => g (p * (p ^ s' * c))))) hk'_pos hkp_leN1 le_rfl
        rw [← htrim]
        refine Finset.sum_congr (by ext s'; simp [hpow_dvd k s' hpk, hpow_dvd l s' hpl]) fun s' _ => ?_
        rw [pow_succ', Nat.cast_mul, mul_assoc, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        have hfn : (fun c => g (p * p ^ s' * c)) = fun c => g (p * (p ^ s' * c)) := by
          funext c; rw [mul_assoc]
        rw [hfn]
      have h2_s : (p : ℂ) * (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε ((k / p) / p ^ s) (l / p ^ s) (fun c => g (p ^ s * p * c))) =
          (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) +
          (if p ∣ k / p ∧ p ∣ h₁ then
            (p : ℂ) * ((p : ℂ) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p / p ∧ p ^ s' ∣ l / p),
              ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p)) u (h₁ / p) ε
                (k / p / p / p ^ s') (l / p / p ^ s') (fun c => g (p * (p ^ s' * p * c))))
          else 0) := by
        rw [hrange_split]
        simp only [pow_zero, one_dvd, and_self, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, mul_add]
        congr 1
        by_cases hpk2 : p ∣ k / p
        · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpk2, hph₁⟩).elim), show N = (N - 1) + 1 by omega,
            ← mul_assoc (p : ℂ) (p : ℂ) _, Finset.mul_sum, Finset.mul_sum]
          have hk2_pos : 1 ≤ k / p / p := Nat.div_pos (Nat.le_of_dvd hk'_pos hpk2) hp_pos
          have hk2_le1 : k / p / p ≤ N - 1 := (Nat.div_le_self _ _).trans hkp_leN1
          have hk2_le2 : k / p / p ≤ k / p := Nat.div_le_self _ _
          have htrim := hrange_trim (N - 1) (k / p) (k / p / p) (l / p)
            (fun s' => ((p : ℂ) * (p : ℂ)) * (((p ^ s' : ℕ) : ℂ) *
              scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p)) u (h₁ / p) ε
                (k / p / p / p ^ s') (l / p / p ^ s') (fun c => g (p * (p ^ s' * p * c))))) hk2_pos hk2_le1 hk2_le2
          rw [← htrim]
          refine Finset.sum_congr (by ext s'; simp only [Finset.mem_filter, Finset.mem_range, hpow_dvd (k / p) s' hpk2, hpow_dvd l s' hpl]) fun s' _ => ?_
          have hQ : Qmax / (p ^ (s' + 1) * p) = Qmax / p / (p ^ s' * p) := by
            rw [Nat.div_div_eq_div_mul]; congr 1; ring
          have hk_d : (k / p) / p ^ (s' + 1) = k / p / p / p ^ s' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have hl_d : l / p ^ (s' + 1) = (l / p) / p ^ s' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have hfn : (fun c => g (p ^ (s' + 1) * p * c)) = fun c => g (p * (p ^ s' * p * c)) := by
            funext c; congr 1; ring
          rw [hQ, hk_d, hl_d, hfn, pow_succ', Nat.cast_mul]; ring
        · rw [ite_eq_right (fun h => hpk2 h.1)]
          have hempty : (Finset.range N).filter (fun s' => p ^ (s' + 1) ∣ k / p ∧ p ^ (s' + 1) ∣ l) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s' _ h
            exact hpk2 ((dvd_pow_self p (Nat.succ_ne_zero s')).trans h.1)
          rw [hempty, Finset.sum_empty, mul_zero]
      have h3_s : (p : ℂ) * (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l / p),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε (k / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * c))) =
          (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε k (l / p) (fun c => g (p * c)) +
          (if p ∣ l / p ∧ p ∣ h₁ then
            (p : ℂ) * ((p : ℂ) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p ∧ p ^ s' ∣ l / p / p),
              ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p)) u (h₁ / p) ε
                (k / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * c))))
          else 0) := by
        rw [hrange_split]
        simp only [pow_zero, one_dvd, and_self, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, mul_add]
        rw [add_left_cancel_iff]
        by_cases hpl2 : p ∣ l / p
        · rw [ite_eq_left ⟨hpl2, hph₁⟩, show N = (N - 1) + 1 by omega,
            ← mul_assoc (p : ℂ) (p : ℂ) _, Finset.mul_sum, Finset.mul_sum]
          have htrim := hrange_trim (N - 1) (k / p) (k / p) (l / p / p)
            (fun s' => ((p : ℂ) * (p : ℂ)) * (((p ^ s' : ℕ) : ℂ) *
              scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p)) u (h₁ / p) ε
                (k / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * c))))) hk'_pos hkp_leN1 le_rfl
          rw [← htrim]
          refine Finset.sum_congr (by ext s'; simp only [Finset.mem_filter, Finset.mem_range, hpow_dvd k s' hpk, hpow_dvd (l / p) s' hpl2]) fun s' _ => ?_
          have hQ : Qmax / (p ^ (s' + 1) * p) = Qmax / p / (p ^ s' * p) := by
            rw [Nat.div_div_eq_div_mul]; congr 1; ring
          have hk_d : k / p ^ (s' + 1) = (k / p) / p ^ s' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have hl_d : (l / p) / p ^ (s' + 1) = l / p / p / p ^ s' := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have hfn : (fun c => g (p ^ (s' + 1) * p * c)) = fun c => g (p * (p ^ s' * p * c)) := by
            funext c; congr 1; ring
          rw [hQ, hk_d, hl_d, hfn, pow_succ', Nat.cast_mul]; ring
        · rw [ite_eq_right (fun h => hpl2 h.1)]
          have hempty : (Finset.range N).filter (fun s' => p ^ (s' + 1) ∣ k ∧ p ^ (s' + 1) ∣ l / p) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro s' _ h
            exact hpl2 ((dvd_pow_self p (Nat.succ_ne_zero s')).trans h.2)
          rw [hempty, Finset.sum_empty, mul_zero]
      have h4_s : (if p ∣ k ∧ p ∣ l ∧ p ^ 2 ∣ h₁ then
            ((p * p : ℕ) : ℂ) * ∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l / p),
              ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p * p)) u (h₁ / (p * p)) ε
                ((k / p) / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * p * c))
          else 0) =
          (if p ^ 2 ∣ h₁ then
            (p : ℂ) * ((p : ℂ) * scsKlUnitSumAvoid S (Qmax / (p * p)) u (h₁ / (p * p)) ε (k / p) (l / p) (fun c => g (p * p * c)))
          else 0) +
          (if p ∣ k / p ∧ p ∣ l / p ∧ p ^ 2 ∣ h₁ then
            (p : ℂ) * (((p * p : ℕ) : ℂ) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p / p ∧ p ^ s' ∣ l / p / p),
              ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p * p)) u (h₁ / (p * p)) ε
                (k / p / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * p * c))))
          else 0) := by
        by_cases hp2h : p ^ 2 ∣ h₁
        · rw [ite_eq_left ⟨hpk, hpl, hp2h⟩, ite_eq_left hp2h, hrange_split]
          simp only [pow_zero, one_dvd, and_self, ↓reduceIte, Nat.cast_one, one_mul, Nat.div_one, Nat.cast_mul, mul_add]
          rw [← mul_assoc]
          rw [add_left_cancel_iff]
          by_cases hboth2 : p ∣ k / p ∧ p ∣ l / p
          · obtain ⟨hpk2, hpl2⟩ := hboth2
            rw [ite_eq_left ⟨hpk2, hpl2, hp2h⟩, show N = (N - 1) + 1 by omega,
              Finset.mul_sum,
              show (p : ℂ) * (((p : ℂ) * (p : ℂ)) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p / p ∧ p ^ s' ∣ l / p / p),
                ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p * p)) u (h₁ / (p * p)) ε
                  (k / p / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * p * c)))) =
                ((p : ℂ) * (p : ℂ) * (p : ℂ)) * ∑ s' ∈ (Finset.range (k / p + 1)).filter (fun s' => p ^ s' ∣ k / p / p ∧ p ^ s' ∣ l / p / p),
                  ((p ^ s' : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p * p)) u (h₁ / (p * p)) ε
                    (k / p / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * p * c))) by ring,
              Finset.mul_sum]
            have hk2_pos : 1 ≤ k / p / p := Nat.div_pos (Nat.le_of_dvd hk'_pos hpk2) hp_pos
            have hk2_le1 : k / p / p ≤ N - 1 := (Nat.div_le_self _ _).trans hkp_leN1
            have hk2_le2 : k / p / p ≤ k / p := Nat.div_le_self _ _
            have htrim := hrange_trim (N - 1) (k / p) (k / p / p) (l / p / p)
              (fun s' => ((p : ℂ) * (p : ℂ) * (p : ℂ)) * (((p ^ s' : ℕ) : ℂ) *
                scsKlUnitSumAvoid S (Qmax / p / (p ^ s' * p * p)) u (h₁ / (p * p)) ε
                  (k / p / p / p ^ s') (l / p / p / p ^ s') (fun c => g (p * (p ^ s' * p * p * c))))) hk2_pos hk2_le1 hk2_le2
            rw [← htrim]
            refine Finset.sum_congr (by ext s'; simp only [Finset.mem_filter, Finset.mem_range, hpow_dvd (k / p) s' hpk2, hpow_dvd (l / p) s' hpl2]) fun s' _ => ?_
            have hQ : Qmax / (p ^ (s' + 1) * p * p) = Qmax / p / (p ^ s' * p * p) := by
              rw [Nat.div_div_eq_div_mul]; congr 1; ring
            have hk_d : (k / p) / p ^ (s' + 1) = k / p / p / p ^ s' := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul]
            have hl_d : (l / p) / p ^ (s' + 1) = l / p / p / p ^ s' := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul]
            have hfn : (fun c => g (p ^ (s' + 1) * p * p * c)) = fun c => g (p * (p ^ s' * p * p * c)) := by
              funext c; congr 1; ring
            rw [hQ, hk_d, hl_d, hfn, pow_succ', Nat.cast_mul]; ring
          · rw [ite_eq_right (fun h => hboth2 ⟨h.1, h.2.1⟩)]
            have hempty : (Finset.range N).filter (fun s' => p ^ (s' + 1) ∣ k / p ∧ p ^ (s' + 1) ∣ l / p) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro s' _ h
              exact hboth2 ⟨(dvd_pow_self p (Nat.succ_ne_zero s')).trans h.1, (dvd_pow_self p (Nat.succ_ne_zero s')).trans h.2⟩
            rw [hempty, Finset.sum_empty, mul_zero]
        · rw [ite_eq_right (fun h => hp2h h.2.2), ite_eq_right hp2h, ite_eq_right (fun h => hp2h h.2.2), add_zero]
      have h1_s' := h1_s
      have h2_s' := h2_s
      have h3_s' := h3_s
      have h4_s' := h4_s
      simp only [hpk, hpl] at h4_s'
      set A1 := (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p ^ s) u h₁ ε (k / p ^ s) (l / p ^ s) (fun c => g (p ^ s * c)))
      set A2 := (p : ℂ) * (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε ((k / p) / p ^ s) (l / p ^ s) (fun c => g (p ^ s * p * c)))
      set A3 := (p : ℂ) * (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l / p),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε (k / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * c)))
      set A4 := (if True ∧ True ∧ p ^ 2 ∣ h₁ then
            ((p * p : ℕ) : ℂ) * ∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l / p),
              ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p * p)) u (h₁ / (p * p)) ε
                ((k / p) / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * p * c))
          else 0)
      change _ = _ + (A1 - A2 - A3 + A4)
      rw [h1_s', h2_s', h3_s', h4_s']
      by_cases h1 : p ∣ k / p <;> by_cases h2 : p ∣ l / p <;> by_cases h3 : p ^ 2 ∣ h₁ <;>
        simp only [h1, h2, h3, hph₁, and_true, and_false, false_and, true_and, ↓reduceIte, add_zero, sub_zero, mul_zero] <;>
        ring
    · -- `¬ (p ∣ k ∧ p ∣ l)`: every sum has ONLY `s = 0`!
      have h3 : ¬ (p ∣ k ∧ p ∣ l ∧ p ^ 2 ∣ h₁) := fun h => hboth ⟨h.1, h.2.1⟩
      simp only [hboth, h3, ↓reduceIte, add_zero]
      have honly0 : ∀ (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℂ),
          P 0 → (∀ s, 1 ≤ s → ¬ P s) → (∑ s ∈ (Finset.range (N + 1)).filter P, F s) = F 0 := fun P _ F h0 hpos => by
        rw [hrange_split, ite_eq_left_iff.mpr (fun h => (h h0).elim)]
        have hempty : (Finset.range N).filter (fun s' => P (s' + 1)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro s' _; exact hpos (s' + 1) (by omega)
        rw [hempty, Finset.sum_empty, add_zero]
      have hs1 : (∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l),
            ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / p ^ s) u h₁ ε (k / p ^ s) (l / p ^ s) (fun c => g (p ^ s * c))) =
          scsKlUnitSumAvoid S Qmax u h₁ ε k l g := by
        rw [honly0 _ _ (by simp) (fun s hs h => hboth ⟨(dvd_pow_self p (by omega)).trans h.1, (dvd_pow_self p (by omega)).trans h.2⟩)]
        simp
      have hs2 : (if p ∣ k ∧ p ∣ h₁ then
            (p : ℂ) * ∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k / p ∧ p ^ s ∣ l),
              ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε ((k / p) / p ^ s) (l / p ^ s) (fun c => g (p ^ s * p * c))
          else 0) =
          (if p ∣ k then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε (k / p) l (fun c => g (p * c)) else 0) := by
        by_cases hpk : p ∣ k
        · have hnpl : ¬ p ∣ l := fun h => hboth ⟨hpk, h⟩
          rw [ite_eq_left_iff.mpr (fun h => (h ⟨hpk, hph₁⟩).elim), ite_eq_left_iff.mpr (fun h => (h hpk).elim)]
          rw [honly0 _ _ (by simp) (fun s hs h => hnpl ((dvd_pow_self p (by omega)).trans h.2))]
          simp
        · rw [ite_eq_right (fun h => hpk h.1), ite_eq_right hpk]
      have hs3 : (if p ∣ l ∧ p ∣ h₁ then
            (p : ℂ) * ∑ s ∈ (Finset.range (N + 1)).filter (fun s => p ^ s ∣ k ∧ p ^ s ∣ l / p),
              ((p ^ s : ℕ) : ℂ) * scsKlUnitSumAvoid S (Qmax / (p ^ s * p)) u (h₁ / p) ε (k / p ^ s) ((l / p) / p ^ s) (fun c => g (p ^ s * p * c))
          else 0) =
          (if p ∣ l then (p : ℂ) * scsKlUnitSumAvoid S (Qmax / p) u (h₁ / p) ε k (l / p) (fun c => g (p * c)) else 0) := by
        by_cases hpl : p ∣ l
        · have hnpk : ¬ p ∣ k := fun h => hboth ⟨h, hpl⟩
          rw [ite_eq_left ⟨hpl, hph₁⟩, ite_eq_left hpl]
          rw [honly0 _ _ (by simp) (fun s hs h => hnpk ((dvd_pow_self p (by omega)).trans h.1))]
          simp
        · rw [ite_eq_right (fun h => hpl h.1), ite_eq_right hpl]
      rw [hs1, hs2, hs3]; ring


end Bfi47Scs
