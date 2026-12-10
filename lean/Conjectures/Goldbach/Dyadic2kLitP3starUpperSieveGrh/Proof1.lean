import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.CentralSieveUpper

section
/-! Character orthogonality for a three-factor box of primes. The identities hold for
arbitrary finite sets, so the interval and primality restrictions can be imposed separately. -/

open scoped BigOperators

namespace Dyadic2k.P3star

noncomputable section

def boxClassMass {d : ℕ} (a : ZMod d) (U V W : Finset ℕ) : ℂ :=
  open Classical in
  ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, if a = (u * v * w : ℕ) then 1 else 0

def boxTwist {d : ℕ} (χ : DirichletCharacter ℂ d) (U : Finset ℕ) : ℂ :=
  ∑ u ∈ U, χ (u : ZMod d)

def threeFactorTerm {d : ℕ} (a : ZMod d) (U V W : Finset ℕ)
    (χ : DirichletCharacter ℂ d) : ℂ :=
  χ a⁻¹ * (boxTwist χ U * (boxTwist χ V * boxTwist χ W))

theorem totient_mul_boxClassMass {d : ℕ} [NeZero d] {a : ZMod d} (ha : IsUnit a)
    (U V W : Finset ℕ) :
    (d.totient : ℂ) * boxClassMass a U V W =
      ∑ χ : DirichletCharacter ℂ d, threeFactorTerm a U V W χ := by
  classical
  calc
    _ = ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ χ : DirichletCharacter ℂ d,
          χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
      simp only [boxClassMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      by_cases h : a = ((u * v * w : ℕ) : ZMod d) <;> simp [h]
    _ = ∑ χ : DirichletCharacter ℂ d, ∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W,
          χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
      rw [show (∑ u ∈ U, ∑ v ∈ V, ∑ w ∈ W, ∑ χ : DirichletCharacter ℂ d,
        χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d)) =
          ∑ u ∈ U, ∑ χ : DirichletCharacter ℂ d, ∑ v ∈ V, ∑ w ∈ W,
            χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) by
        apply Finset.sum_congr rfl
        intro u _
        calc
          _ = ∑ v ∈ V, ∑ χ : DirichletCharacter ℂ d, ∑ w ∈ W,
                χ a⁻¹ * χ ((u * v * w : ℕ) : ZMod d) := by
              apply Finset.sum_congr rfl
              intro v _
              exact Finset.sum_comm
          _ = _ := Finset.sum_comm]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro χ _
      unfold threeFactorTerm boxTwist
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← mul_assoc, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Nat.cast_mul, map_mul]
      ring

theorem boxTwist_one (d : ℕ) (U : Finset ℕ) :
    boxTwist (1 : DirichletCharacter ℂ d) U =
      open Classical in ((U.filter (fun u : ℕ => IsUnit (u : ZMod d))).card : ℂ) := by
  classical
  calc
    _ = ∑ u ∈ U.filter (fun u : ℕ => IsUnit (u : ZMod d)), (1 : ℂ) := by
      unfold boxTwist
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : IsUnit (u : ZMod d)
      · rw [ite_eq_left hu]
        exact MulChar.one_apply hu
      · rw [ite_eq_right hu]
        exact MulChar.map_nonunit _ hu
    _ = _ := by simp

theorem norm_totient_mul_boxClassMass_sub_principal_le {d : ℕ} [NeZero d]
    {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ) {eU eV eW : ℝ}
    (hU₀ : 0 ≤ eU) (hV₀ : 0 ≤ eV) (hW₀ : 0 ≤ eW)
    (hU : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ U‖ ≤ eU)
    (hV : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ V‖ ≤ eV)
    (hW : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ W‖ ≤ eW) :
    ‖(d.totient : ℂ) * boxClassMass a U V W - threeFactorTerm a U V W 1‖ ≤
      (d.totient : ℝ) * (eU * (eV * eW)) := by
  classical
  let chars := (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1
  let term := threeFactorTerm a U V W
  have hsplit : ∑ χ ∈ chars, term χ = (∑ χ, term χ) - term 1 :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))
  have hcount : (chars.card : ℝ) ≤ d.totient := by
    have he := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    rw [Nat.card_eq_fintype_card] at he
    have hc := Finset.card_le_card (Finset.erase_subset 1
      (Finset.univ : Finset (DirichletCharacter ℂ d)))
    rw [Finset.card_univ, he] at hc
    exact_mod_cast hc
  have hterm (χ : DirichletCharacter ℂ d) (hχ : χ ∈ chars) :
      ‖term χ‖ ≤ eU * (eV * eW) := by
    have hn : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    dsimp only [term, threeFactorTerm]
    simp only [norm_mul]
    have hVW : ‖boxTwist χ V‖ * ‖boxTwist χ W‖ ≤ eV * eW :=
      mul_le_mul (hV χ hn) (hW χ hn) (norm_nonneg _) hV₀
    have hUVW : ‖boxTwist χ U‖ * (‖boxTwist χ V‖ * ‖boxTwist χ W‖) ≤ eU * (eV * eW) :=
      mul_le_mul (hU χ hn) hVW (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hU₀
    simpa only [one_mul] using
      mul_le_mul (DirichletCharacter.norm_le_one χ a⁻¹) hUVW (by positivity) zero_le_one
  rw [totient_mul_boxClassMass ha, ← hsplit]
  calc
    _ ≤ ∑ χ ∈ chars, ‖term χ‖ := norm_sum_le _ _
    _ ≤ ∑ _χ ∈ chars, eU * (eV * eW) := Finset.sum_le_sum hterm
    _ = (chars.card : ℝ) * (eU * (eV * eW)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

theorem norm_boxClassMass_sub_principal_le {d : ℕ} [NeZero d]
    {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ) {eU eV eW : ℝ}
    (hU₀ : 0 ≤ eU) (hV₀ : 0 ≤ eV) (hW₀ : 0 ≤ eW)
    (hU : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ U‖ ≤ eU)
    (hV : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ V‖ ≤ eV)
    (hW : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ‖boxTwist χ W‖ ≤ eW) :
    ‖boxClassMass a U V W - threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤ eU * (eV * eW) := by
  have hd : 0 < d.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hdR : 0 < (d.totient : ℝ) := by exact_mod_cast hd
  have hdC : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := norm_totient_mul_boxClassMass_sub_principal_le ha U V W hU₀ hV₀ hW₀ hU hV hW
  have hscale : (d.totient : ℝ) * ‖boxClassMass a U V W -
      threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤ (d.totient : ℝ) * (eU * (eV * eW)) := by
    calc
      _ = ‖(d.totient : ℂ) * (boxClassMass a U V W -
            threeFactorTerm a U V W 1 / (d.totient : ℂ))‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ = _ := by rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hdC]
      _ ≤ _ := h
  by_contra! hfalse
  exact (not_lt_of_ge hscale) (mul_lt_mul_of_pos_left hfalse hdR)

end

end Dyadic2k.P3star
end

section
/-! Remove proper prime powers from a von Mangoldt sum over an arbitrary finite carrier. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

def properPowerCover (H : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 H.sqrt) ×ˢ (Finset.Icc 1 (Nat.log 2 H))).image (fun x => x.1 ^ x.2)

theorem mem_properPowerCover {H n : ℕ} (hn : n ≤ H)
    (hp : IsPrimePow n) (hnp : ¬ n.Prime) : n ∈ properPowerCover H := by
  obtain ⟨k, hk, hkpos, p, _, hn_eq, hp⟩ := (isPrimePow_nat_iff_bounded_log n).mp hp
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hk₁ : k = 1 := by omega
    exact hnp (by simpa [hn_eq, hk₁] using hp)
  have hsq : p * p ≤ H := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right hp.pos hk₂).trans (hn_eq ▸ hn)
  have hsqrt : p ≤ H.sqrt := Nat.le_sqrt.mpr hsq
  have hkH : k ≤ Nat.log 2 H := hk.trans (Nat.log_mono_right hn)
  exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.pos, hsqrt⟩, Finset.mem_Icc.mpr ⟨hkpos, hkH⟩⟩, hn_eq.symm⟩

theorem card_properPowerCover_le (H : ℕ) :
    (properPowerCover H).card ≤ H.sqrt * Nat.log 2 H := by
  unfold properPowerCover
  exact Finset.card_image_le.trans (by simp)

theorem sum_vonMangoldt_le_primeCount_add_powerError {H : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.Ico 1 H) :
    ∑ n ∈ A, ArithmeticFunction.vonMangoldt n ≤
      (((A.filter Nat.Prime).card : ℝ) + ((H.sqrt * Nat.log 2 H : ℕ) : ℝ)) * Real.log H := by
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hΛ (n : ℕ) (hn : n ∈ A) : ArithmeticFunction.vonMangoldt n ≤ Real.log (H : ℝ) := by
    have hn' := Finset.mem_Ico.mp (hA hn)
    exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < n from hn'.1)) (by exact_mod_cast hn'.2.le))
  let B := A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hB : B ⊆ properPowerCover H := by
    intro n hn
    obtain ⟨hnA, hnp, hp⟩ := Finset.mem_filter.mp hn
    exact mem_properPowerCover (Finset.mem_Ico.mp (hA hnA)).2.le hp hnp
  have hcard : (B.card : ℝ) ≤ ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB).trans (card_properPowerCover_le H)
  calc
    _ = ∑ n ∈ A.filter Nat.Prime, ArithmeticFunction.vonMangoldt n +
        ∑ n ∈ B, ArithmeticFunction.vonMangoldt n := by
      symm
      rw [Finset.sum_filter, show (∑ n ∈ B, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ A, if ¬ n.Prime ∧ IsPrimePow n then ArithmeticFunction.vonMangoldt n else 0
        from Finset.sum_filter _ _]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : n.Prime
      · simp [hn]
      · by_cases hpow : IsPrimePow n
        · simp [hn, hpow]
        · simp [hn, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
    _ ≤ (∑ _n ∈ A.filter Nat.Prime, Real.log H) + (∑ _n ∈ B, Real.log H) :=
      (add_le_add) (Finset.sum_le_sum (fun n hn => hΛ n (Finset.mem_filter.mp hn).1))
        (Finset.sum_le_sum (fun n hn => hΛ n (Finset.mem_filter.mp hn).1))
    _ = (((A.filter Nat.Prime).card : ℝ) + (B.card : ℝ)) * Real.log H := by
      simp only [Finset.sum_const, nsmul_eq_mul, add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl hcard) hlog

theorem properPowerError_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) * Real.log H ≤ ε * ((H : ℝ) / Real.log H) := by
  have hu : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_rpow_atTop 3 (show 0 < (1 / 2 : ℝ) by norm_num)).bound
    (mul_pos hε hlog₂)
  filter_upwards [hu.eventually hsmall, hu.eventually (eventually_ge_atTop (2 : ℝ))] with k hk hx
  let H : ℕ := 2 ^ k
  change ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) * Real.log H ≤ ε * ((H : ℝ) / Real.log H)
  change ‖Real.log (H : ℝ) ^ (3 : ℝ)‖ ≤ ε * Real.log 2 * ‖(H : ℝ) ^ (1 / 2 : ℝ)‖ at hk
  change (2 : ℝ) ≤ H at hx
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hH : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
  have hs : (H.sqrt : ℝ) ≤ Real.sqrt (H : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hH, pow_two]
    exact_mod_cast Nat.sqrt_le H
  have hlogeq : (k : ℝ) * Real.log 2 = Real.log (H : ℝ) := by
    simp [H, Real.log_pow]
  have hk' : Real.log (H : ℝ) ^ (3 : ℕ) ≤ ε * Real.log 2 * Real.sqrt (H : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hk
    exact hk
  have hratio : Real.log (H : ℝ) ^ 3 / Real.log 2 ≤ ε * Real.sqrt (H : ℝ) := by
    apply (div_le_iff₀ hlog₂).mpr
    convert hk' using 1
    ring
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlogH).mpr
  rw [Nat.log_pow (by norm_num : 1 < (2 : ℕ)), Nat.cast_mul]
  calc
    _ ≤ Real.sqrt (H : ℝ) * k * Real.log H * Real.log H := by
      gcongr
    _ = Real.sqrt (H : ℝ) * (Real.log H ^ 3 / Real.log 2) := by
      have hk_eq : (k : ℝ) = Real.log (H : ℝ) / Real.log 2 := (eq_div_iff hlog₂.ne').2 hlogeq
      rw [hk_eq]
      ring
    _ ≤ Real.sqrt (H : ℝ) * (ε * Real.sqrt (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
    _ = ε * (H : ℝ) := by rw [mul_left_comm, Real.mul_self_sqrt hH]

end Dyadic2k.P3star
end

section
/-! Sharp nonprincipal twisted prime bounds from the workbench's GRH module.
The modulus may be larger than the endpoint of the sum. -/

open scoped BigOperators

namespace Dyadic2k.P3star

open GoldbachSmoothing

private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h
  linarith

private theorem log_envelope {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    Real.log (2 * (X : ℝ)) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have harg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [log_two_ge_half]
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hL : 1 ≤ L := hlog4.trans (Real.log_le_log (by norm_num)
    ((show (4 : ℝ) ≤ 2 * (X : ℝ) by linarith).trans harg))
  exact (Real.log_le_log (by linarith) harg).trans (by
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL)])

theorem grh_sharp_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hsmoothed⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) (Real.sqrt X) n
  let S : ℂ := ∑ n ∈ Finset.range (X + 1), twistedCoefficient χ n
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hA : ‖A‖ ≤ D * Real.sqrt (X : ℝ) * L ^ 2 := by
    simpa [A, L, Goldbach.principalFlag, hχ] using hsmoothed q χ X hX
  have hAS : ‖S - A‖ ≤ Real.sqrt (X : ℝ) * L ^ 2 := by
    rw [norm_sub_rev]
    exact (norm_twisted_smoothing_error χ X hX).trans
      (mul_le_mul_of_nonneg_left (log_envelope (q := q) hX) (Real.sqrt_nonneg _))
  change ‖S‖ ≤ _
  calc
    _ ≤ ‖S - A‖ + ‖A‖ := by simpa using norm_sub_le_norm_sub_add_norm_sub S A 0
    _ ≤ Real.sqrt (X : ℝ) * L ^ 2 + D * Real.sqrt (X : ℝ) * L ^ 2 := add_le_add hAS hA
    _ = _ := by dsimp [L]; ring

theorem norm_nonprime_twist_le {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime), twistedCoefficient χ n‖ ≤
      ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) * Real.log X := by
  let A := (Finset.range (X + 1)).filter (fun n => ¬ n.Prime)
  let B := A.filter IsPrimePow
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hfilter : ∑ n ∈ A, twistedCoefficient χ n = ∑ n ∈ B, twistedCoefficient χ n := by
    rw [show (∑ n ∈ B, twistedCoefficient χ n) =
      ∑ n ∈ A, if IsPrimePow n then twistedCoefficient χ n else 0 from Finset.sum_filter _ _]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : IsPrimePow n
    · simp [h]
    · simp [h, twistedCoefficient, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  have hB : B ⊆ properPowerCover X := by
    intro n hn
    obtain ⟨hnA, hpow⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnX, hnprime⟩ := Finset.mem_filter.mp hnA
    exact mem_properPowerCover (Nat.le_of_lt_succ (Finset.mem_range.mp hnX)) hpow hnprime
  have hcard : (B.card : ℝ) ≤ ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB).trans (card_properPowerCover_le X)
  change ‖∑ n ∈ A, twistedCoefficient χ n‖ ≤ _
  rw [hfilter]
  calc
    _ ≤ ∑ n ∈ B, ‖twistedCoefficient χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, Real.log (X : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnA, hpow⟩ := Finset.mem_filter.mp hn
      have hnX := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hnA).1)
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      simp only [twistedCoefficient, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hΛ]
      have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast hpow.pos) (by exact_mod_cast hnX))
      simpa only [one_mul] using mul_le_mul (DirichletCharacter.norm_le_one χ (n : ZMod q))
        hle hΛ zero_le_one
    _ = (B.card : ℝ) * Real.log X := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hlog

theorem grh_primeWeighted_prefix_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hsharp⟩ := grh_sharp_nonprincipal hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro q _ χ hχ X hX
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg _
  have hlogL : Real.log (X : ℝ) ≤ L := Real.log_le_log (by linarith)
    (by nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith) (show (0 : ℝ) ≤ X by linarith)])
  have hlogNat : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hp : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
      (sub_nonneg.mpr log_two_ge_half)]
  have hsqrt : (X.sqrt : ℝ) ≤ Real.sqrt (X : ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _), pow_two]
    exact_mod_cast Nat.sqrt_le X
  have hpower : ((X.sqrt * Nat.log 2 X : ℕ) : ℝ) * Real.log X ≤
      2 * Real.sqrt (X : ℝ) * L ^ 2 := by
    push_cast
    calc
      _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log X) * Real.log X := by gcongr
      _ = 2 * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogX hlogL 2) (by positivity)
  let A := Finset.range (X + 1)
  have hsplit : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
      (∑ n ∈ A, twistedCoefficient χ n) -
        ∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n := by
    apply eq_sub_of_add_eq
    have heq : (∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)) =
        ∑ p ∈ A.filter Nat.Prime, twistedCoefficient χ p := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [twistedCoefficient, Pi.mul_apply, ArithmeticFunction.vonMangoldt_apply_prime
        (Finset.mem_filter.mp hp).2]
    rw [heq]
    exact Finset.sum_filter_add_sum_filter_not A Nat.Prime (twistedCoefficient χ)
  change ‖∑ p ∈ A.filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ A, twistedCoefficient χ n‖ +
        ‖∑ n ∈ A.filter (fun n => ¬ n.Prime), twistedCoefficient χ n‖ := norm_sub_le _ _
    _ ≤ C * Real.sqrt (X : ℝ) * L ^ 2 + 2 * Real.sqrt (X : ℝ) * L ^ 2 :=
      (add_le_add) (hsharp q χ hχ X hX) ((norm_nonprime_twist_le χ X).trans hpower)
    _ = _ := by dsimp [L]; ring

private theorem norm_abel_sum_le (f : ℕ → ℂ) (g : ℕ → ℝ) (n : ℕ) {M : ℝ}
    (hg : Antitone g) (hg₀ : ∀ i, 0 ≤ g i)
    (hprefix : ∀ i ≤ n, ‖∑ j ∈ Finset.range (i + 1), f j‖ ≤ M) :
    ‖∑ i ∈ Finset.range (n + 1), g i • f i‖ ≤ M * g 0 := by
  let F (i : ℕ) := ∑ j ∈ Finset.range (i + 1), f j
  have hsum : (∑ i ∈ Finset.range (n + 1), g i • f i) =
      g n • F n - ∑ i ∈ Finset.range n, (g (i + 1) - g i) • F i := by
    simpa only [F, Nat.add_sub_cancel] using Finset.sum_range_by_parts g f (n + 1)
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (g i - g (i + 1)) = g 0 - g k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum]
  calc
    _ ≤ ‖g n • F n‖ + ‖∑ i ∈ Finset.range n, (g (i + 1) - g i) • F i‖ := norm_sub_le _ _
    _ ≤ ‖g n • F n‖ + ∑ i ∈ Finset.range n, ‖(g (i + 1) - g i) • F i‖ :=
      (add_le_add) le_rfl (norm_sum_le _ _)
    _ ≤ g n * M + ∑ i ∈ Finset.range n, (g i - g (i + 1)) * M := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg (hg₀ n)]
        exact mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hg₀ n)
      · apply Finset.sum_le_sum
        intro i hi
        have hs := hg (Nat.le_succ i)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
        exact mul_le_mul_of_nonneg_left (hprefix i (Finset.mem_range.mp hi).le) (sub_nonneg.mpr hs)
    _ = _ := by rw [← Finset.sum_mul, htel n]; ring

theorem grh_prime_prefix_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ X : ℕ, 2 ≤ X →
        ‖∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hweighted⟩ := grh_primeWeighted_prefix_nonprincipal hGRH
  refine ⟨C / Real.log 2, by positivity, ?_⟩
  intro q _ χ hχ X hX
  let g (n : ℕ) : ℝ := (Real.log ((max 2 n : ℕ) : ℝ))⁻¹
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let f (n : ℕ) : ℂ := if n.Prime then χ (n : ZMod q) * (Real.log n : ℂ) else 0
  have hlogpos (n : ℕ) : 0 < Real.log ((max 2 n : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max (2 : ℕ) n by omega))
  have hg : Antitone g := by
    intro m n hmn
    exact (inv_le_inv₀ (hlogpos n) (hlogpos m)).mpr (Real.log_le_log
      (by exact_mod_cast (show 0 < max (2 : ℕ) m by omega))
      (by exact_mod_cast (max_le_max_left 2 hmn)))
  have hg₀ (i : ℕ) : 0 ≤ g i := inv_nonneg.mpr (hlogpos i).le
  have hprefix (i : ℕ) (hi : i ≤ X) :
      ‖∑ j ∈ Finset.range (i + 1), f j‖ ≤ C * Real.sqrt (X : ℝ) * L ^ 2 := by
    by_cases hi₂ : 2 ≤ i
    · have hf : (∑ j ∈ Finset.range (i + 1), f j) =
          ∑ p ∈ (Finset.range (i + 1)).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) := by
        rw [Finset.sum_filter]
      rw [hf]
      have hiR : (2 : ℝ) ≤ i := by exact_mod_cast hi₂
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * (i : ℝ) := by
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith)
          (show (0 : ℝ) ≤ (i : ℝ) - 2 by linarith)]
      have hlog := Real.log_le_log (by linarith) (show 2 * (q : ℝ) * (i : ℝ) ≤
        2 * (q : ℝ) * (X : ℝ) from mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity))
      have hlog₂ := pow_le_pow_left₀ (Real.log_nonneg harg) hlog 2
      exact (hweighted q χ hχ i hi₂).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hi)) hC.le)
        hlog₂ (sq_nonneg _) (by positivity))
    · have hz : (∑ j ∈ Finset.range (i + 1), f j) = 0 := by
        interval_cases i <;> norm_num [f, Finset.sum_range_succ]
      rw [hz, norm_zero]
      dsimp [L]
      positivity
  have hab := norm_abel_sum_le f g X hg hg₀ hprefix
  have hsum : (∑ i ∈ Finset.range (X + 1), g i • f i) =
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, χ (p : ZMod q) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.Prime
    · have hlog : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast hi.one_lt)
      simp only [f, g, ite_eq_left hi, max_eq_right hi.two_le, Complex.real_smul,
        Complex.ofReal_inv]
      rw [mul_left_comm, inv_mul_cancel₀, mul_one]
      · exact_mod_cast hlog.ne'
    · simp [f, hi]
  rw [hsum] at hab
  refine hab.trans_eq ?_
  simp only [g, L, max_eq_left (show (0 : ℕ) ≤ 2 by decide), Nat.cast_ofNat, div_eq_mul_inv]
  ring

def primeInterval (L X : ℕ) : Finset ℕ := (Finset.Ioc L X).filter Nat.Prime

theorem grh_prime_interval_nonprincipal (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ L X : ℕ, 2 ≤ L → L ≤ X →
        ‖∑ p ∈ primeInterval L X, χ (p : ZMod q)‖ ≤
          C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hprefix⟩ := grh_prime_prefix_nonprincipal hGRH
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ hχ L X h₂ hLX
  let S (t : ℕ) := (Finset.range (t + 1)).filter Nat.Prime
  have hS : S L ⊆ S X := by
    intro p hp
    obtain ⟨hpL, hpprime⟩ := Finset.mem_filter.mp hp
    have hp' := Finset.mem_range.mp hpL
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hsets : primeInterval L X = S X \ S L := by
    ext p
    simp only [primeInterval, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc,
      Finset.mem_range]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  rw [hsets]
  have hsum : (∑ p ∈ S X \ S L, χ (p : ZMod q)) =
      (∑ p ∈ S X, χ (p : ZMod q)) - ∑ p ∈ S L, χ (p : ZMod q) :=
    eq_sub_of_add_eq (Finset.sum_sdiff hS)
  rw [hsum]
  let lim (t : ℕ) := C * Real.sqrt (t : ℝ) * Real.log (2 * (q : ℝ) * (t : ℝ)) ^ 2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast h₂
  have harg : (1 : ℝ) ≤ 2 * (q : ℝ) * (L : ℝ) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ q - 1 by linarith) (show (0 : ℝ) ≤ L by linarith)]
  have hmono : lim L ≤ lim X := by
    have hr := mul_le_mul_of_nonneg_left (show (L : ℝ) ≤ X by exact_mod_cast hLX)
      (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)
    have hlogs := pow_le_pow_left₀ (Real.log_nonneg harg) (Real.log_le_log (by linarith) hr) 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hLX)) hC.le)
      hlogs (sq_nonneg _) (by positivity)
  calc
    _ ≤ ‖∑ p ∈ S X, χ (p : ZMod q)‖ + ‖∑ p ∈ S L, χ (p : ZMod q)‖ := norm_sub_le _ _
    _ ≤ lim X + lim X := add_le_add (hprefix q χ hχ X (h₂.trans hLX)) ((hprefix q χ hχ L h₂).trans hmono)
    _ = _ := by dsimp [lim]; ring

end Dyadic2k.P3star
end

section
/-! The GRH distribution estimate on one rectangular three-prime box. -/

namespace Dyadic2k.P3star

theorem grh_threePrimeBox (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (a : ZMod d), IsUnit a →
      ∀ (L₁ X₁ L₂ X₂ L₃ X₃ H : ℕ),
        2 ≤ L₁ → L₁ ≤ X₁ → X₁ ≤ H →
        2 ≤ L₂ → L₂ ≤ X₂ → X₂ ≤ H →
        2 ≤ L₃ → L₃ ≤ X₃ → X₃ ≤ H →
        let U := primeInterval L₁ X₁
        let V := primeInterval L₂ X₂
        let W := primeInterval L₃ X₃
        ‖boxClassMass a U V W - threeFactorTerm a U V W 1 / (d.totient : ℂ)‖ ≤
          C * Real.sqrt X₁ * Real.sqrt X₂ * Real.sqrt X₃ *
            Real.log (2 * (d : ℝ) * (H : ℝ)) ^ 6 := by
  obtain ⟨D, hD, htwist⟩ := grh_prime_interval_nonprincipal hGRH
  refine ⟨D ^ 3, by positivity, ?_⟩
  intro d _ a ha L₁ X₁ L₂ X₂ L₃ X₃ H hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃
  let L := Real.log (2 * (d : ℝ) * (H : ℝ))
  let e (X : ℕ) := D * Real.sqrt X * L ^ 2
  have envelope (L₀ X : ℕ) (hL₀ : 2 ≤ L₀) (hLX : L₀ ≤ X) (hXH : X ≤ H)
      (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
      ‖boxTwist χ (primeInterval L₀ X)‖ ≤ e X := by
    have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hL₀.trans hLX
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    have ha₁ : (1 : ℝ) ≤ 2 * (d : ℝ) * (X : ℝ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ d - 1 by linarith) (show (0 : ℝ) ≤ X by linarith)]
    have harg : 2 * (d : ℝ) * (X : ℝ) ≤ 2 * (d : ℝ) * (H : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hXH) (by positivity)
    have hlog : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ L :=
      Real.log_le_log (by linarith) harg
    exact (htwist d χ hχ L₀ X hL₀ hLX).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_nonneg ha₁) hlog 2) (by positivity))
  have he₀ (t : ℕ) : 0 ≤ e t := by dsimp [e]; positivity
  have h := norm_boxClassMass_sub_principal_le ha (primeInterval L₁ X₁)
    (primeInterval L₂ X₂) (primeInterval L₃ X₃) (he₀ X₁) (he₀ X₂) (he₀ X₃)
    (envelope L₁ X₁ hL₁ hX₁ hH₁) (envelope L₂ X₂ hL₂ hX₂ hH₂)
    (envelope L₃ X₃ hL₃ hX₃ hH₃)
  exact h.trans_eq (by dsimp [e, L]; ring)

open scoped BigOperators

private theorem primeFactors_card_le_log {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ Nat.log 2 d := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    2 ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p := Finset.prod_le_prod fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
      ((Nat.prod_primeFactors_dvd_iff hd).mpr (Finset.Subset.refl _))

private def unitPrimeCount (d : ℕ) (U : Finset ℕ) : ℕ :=
  (U.filter fun u : ℕ => u.Coprime d).card

private theorem boxTwist_one_eq_unitPrimeCount (d : ℕ) (U : Finset ℕ) :
    boxTwist (1 : DirichletCharacter ℂ d) U = (unitPrimeCount d U : ℂ) := by
  rw [boxTwist_one, unitPrimeCount]
  congr 2
  ext p
  simp [ZMod.isUnit_iff_coprime]

private theorem unitPrimeCount_defect {d : ℕ} [NeZero d] (U : Finset ℕ)
    (hU : ∀ u ∈ U, u.Prime) :
    (unitPrimeCount d U : ℝ) ≤ U.card ∧ (U.card : ℝ) - unitPrimeCount d U ≤ Nat.log 2 d := by
  have hsub : (U.filter fun u : ℕ => ¬ u.Coprime d) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpU, hnot⟩ := Finset.mem_filter.mp hp
    have hprime := hU p hpU
    have hpd : p ∣ d := by simpa [hprime.coprime_iff_not_dvd] using hnot
    exact (Nat.mem_primeFactors_of_ne_zero (NeZero.ne d)).mpr ⟨hprime, hpd⟩
  have hcap := (Finset.card_le_card hsub).trans (primeFactors_card_le_log (NeZero.ne d))
  have heq : unitPrimeCount d U + (U.filter fun u : ℕ => ¬ u.Coprime d).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have heqR : (unitPrimeCount d U : ℝ) + ((U.filter fun u : ℕ => ¬ u.Coprime d).card : ℝ) =
      U.card := by exact_mod_cast heq
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (U.filter fun u : ℕ => ¬ u.Coprime d).card]
  · linarith [show ((U.filter fun u : ℕ => ¬ u.Coprime d).card : ℝ) ≤ Nat.log 2 d by
      exact_mod_cast hcap]

/-- The principal character omits only the primes dividing the modulus. -/
theorem box_principal_loss {d : ℕ} [NeZero d] {a : ZMod d} (ha : IsUnit a) (U V W : Finset ℕ)
    (hU : ∀ u ∈ U, u.Prime) (hV : ∀ v ∈ V, v.Prime) (hW : ∀ w ∈ W, w.Prime) :
    ‖threeFactorTerm a U V W 1 - (U.card : ℂ) * V.card * W.card‖ ≤
      (Nat.log 2 d : ℝ) * ((V.card : ℝ) * W.card + (U.card : ℝ) * W.card + (U.card : ℝ) * V.card) := by
  classical
  obtain ⟨hu, heu⟩ := unitPrimeCount_defect U hU (d := d)
  obtain ⟨hv, hev⟩ := unitPrimeCount_defect V hV (d := d)
  obtain ⟨hw, hew⟩ := unitPrimeCount_defect W hW (d := d)
  let m (S : Finset ℕ) : ℝ := unitPrimeCount d S
  let n (S : Finset ℕ) : ℝ := S.card
  have ha' : IsUnit a⁻¹ := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have hone : (1 : DirichletCharacter ℂ d) a⁻¹ = 1 := MulChar.one_apply ha'
  have hterm : threeFactorTerm a U V W 1 = ((m U * m V * m W : ℝ) : ℂ) := by
    rw [threeFactorTerm, hone, one_mul, boxTwist_one_eq_unitPrimeCount,
      boxTwist_one_eq_unitPrimeCount, boxTwist_one_eq_unitPrimeCount]
    simp [m, mul_assoc]
  have htotal : (U.card : ℂ) * V.card * W.card = ((n U * n V * n W : ℝ) : ℂ) := by
    simp [n]
  change m U ≤ n U at hu
  change m V ≤ n V at hv
  change m W ≤ n W at hw
  change n U - m U ≤ _ at heu
  change n V - m V ≤ _ at hev
  change n W - m W ≤ _ at hew
  have hprod : m U * m V * m W ≤ n U * n V * n W :=
    mul_le_mul (mul_le_mul hu hv (by dsimp [m]; positivity) (by dsimp [n]; positivity)) hw
      (by dsimp [m]; positivity) (by dsimp [n]; positivity)
  rw [hterm, htotal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hprod), neg_sub]
  change n U * n V * n W - m U * m V * m W ≤ _
  calc
    _ = (n U - m U) * (n V * n W) + (n V - m V) * (m U * n W) +
        (n W - m W) * (m U * m V) := by ring
    _ ≤ (Nat.log 2 d : ℝ) * (n V * n W) + (Nat.log 2 d : ℝ) * (n U * n W) +
        (Nat.log 2 d : ℝ) * (n U * n V) := by
      apply add_le_add (add_le_add _ _) _
      · exact mul_le_mul_of_nonneg_right heu (by dsimp [n]; positivity)
      · exact mul_le_mul hev (mul_le_mul_of_nonneg_right hu (by dsimp [n]; positivity))
          (by dsimp [m, n]; positivity) (Nat.cast_nonneg _)
      · exact mul_le_mul hew (mul_le_mul hu hv (by dsimp [m]; positivity) (by dsimp [n]; positivity))
          (by dsimp [m]; positivity) (Nat.cast_nonneg _)
    _ = _ := by dsimp [n]; ring

/-- Use the full box cardinality as the sieve main term. The second error is
divided by the totient and can be summed with the corresponding sieve weights. -/
theorem grh_threePrimeBox_fullMass (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (a : ZMod d), IsUnit a →
      ∀ (L₁ X₁ L₂ X₂ L₃ X₃ H : ℕ),
        2 ≤ L₁ → L₁ ≤ X₁ → X₁ ≤ H →
        2 ≤ L₂ → L₂ ≤ X₂ → X₂ ≤ H →
        2 ≤ L₃ → L₃ ≤ X₃ → X₃ ≤ H →
        let U := primeInterval L₁ X₁
        let V := primeInterval L₂ X₂
        let W := primeInterval L₃ X₃
        ‖boxClassMass a U V W - (U.card : ℂ) * V.card * W.card / (d.totient : ℂ)‖ ≤
          C * Real.sqrt X₁ * Real.sqrt X₂ * Real.sqrt X₃ *
            Real.log (2 * (d : ℝ) * (H : ℝ)) ^ 6 +
          (Nat.log 2 d : ℝ) * ((V.card : ℝ) * W.card + (U.card : ℝ) * W.card +
            (U.card : ℝ) * V.card) * (d.totient : ℝ)⁻¹ := by
  obtain ⟨C, hC, hbox⟩ := grh_threePrimeBox hGRH
  refine ⟨C, hC, ?_⟩
  intro d _ a ha L₁ X₁ L₂ X₂ L₃ X₃ H hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃
  let U := primeInterval L₁ X₁
  let V := primeInterval L₂ X₂
  let W := primeInterval L₃ X₃
  let P := threeFactorTerm a U V W 1
  let M := (U.card : ℂ) * V.card * W.card
  have hp (L X p : ℕ) (h : p ∈ primeInterval L X) : p.Prime := (Finset.mem_filter.mp h).2
  have hprincipal := box_principal_loss ha U V W (hp L₁ X₁) (hp L₂ X₂) (hp L₃ X₃)
  change ‖P - M‖ ≤ _ at hprincipal
  have hA := hbox d a ha L₁ X₁ L₂ X₂ L₃ X₃ H hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃
  change ‖boxClassMass a U V W - M / (d.totient : ℂ)‖ ≤ _
  calc
    _ ≤ ‖boxClassMass a U V W - P / (d.totient : ℂ)‖ +
        ‖P / (d.totient : ℂ) - M / (d.totient : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      apply add_le_add hA
      rw [← sub_div, norm_div, Complex.norm_natCast, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hprincipal (by positivity)

end Dyadic2k.P3star
end

section
/-! Rational upper certificate for the odd-prime Euler product in the P3* sieve. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

noncomputable def twinDefect (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then 1 / ((n : ℝ) - 1) ^ 2 else 0

noncomputable def twinFactor (n : ℕ) : ℝ := 1 - twinDefect n

noncomputable def twinConstant : ℝ := ∏' n : ℕ, twinFactor n

theorem twinFactor_pos (n : ℕ) : 0 < twinFactor n := by
  unfold twinFactor twinDefect
  split_ifs with hn
  · have h₂ : (2 : ℝ) < n := by exact_mod_cast hn.2
    have hgt : (1 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hgt)
  · simp

theorem twinFactor_le_one (n : ℕ) : twinFactor n ≤ 1 := by
  unfold twinFactor twinDefect
  apply sub_le_self
  split_ifs <;> positivity

theorem twinFactor_multipliable : Multipliable twinFactor := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
    simpa only [Real.rpow_two, sq_abs, sub_eq_add_neg] using
      (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
  have hdef : Summable twinDefect := Summable.of_nonneg_of_le
    (fun n => by unfold twinDefect; split_ifs <;> positivity)
    (fun n => by
      unfold twinDefect
      split_ifs
      · exact le_rfl
      · positivity) hs
  have hneg : Multipliable (fun n => 1 + -twinDefect n) :=
    Real.multipliable_one_add_of_summable hdef.neg
  change Multipliable (fun n => 1 - twinDefect n)
  simpa only [sub_eq_add_neg] using hneg

private def certificatePrimesList : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197]

set_option maxRecDepth 4096 in
private theorem certificatePrimes_nodup : certificatePrimesList.Nodup := by decide

private def certificatePrimes : Finset ℕ := ⟨certificatePrimesList, certificatePrimes_nodup⟩

set_option maxRecDepth 4096 in
private theorem certificatePrimes_prime : ∀ p ∈ certificatePrimes, p.Prime ∧ 2 < p := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem certificatePrimes_rational :
    (∏ p ∈ certificatePrimes, ((1 : ℚ) - 1 / ((p : ℚ) - 1) ^ 2)) < (6607 : ℚ) / 10000 := by
  change (certificatePrimesList.map (fun p : ℕ => (1 : ℚ) - 1 / ((p : ℚ) - 1) ^ 2)).prod < _
  norm_num [certificatePrimesList, List.prod_cons]

set_option maxRecDepth 4096 in
theorem twinConstant_lt : twinConstant < (6607 : ℝ) / 10000 := by
  have ht : Tendsto (fun s : Finset ℕ => ∏ n ∈ s, twinFactor n) atTop (nhds twinConstant) :=
    twinFactor_multipliable.hasProd
  have hfinite : twinConstant ≤ ∏ n ∈ certificatePrimes, twinFactor n := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop certificatePrimes] with s hs
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
      (fun n _ => (twinFactor_pos n).le) (fun n _ _ => twinFactor_le_one n)
  have hcert : (∏ n ∈ certificatePrimes, twinFactor n) < (6607 : ℝ) / 10000 := by
    have hprod : ∏ n ∈ certificatePrimes, twinFactor n =
        ∏ n ∈ certificatePrimes, ((1 : ℝ) - 1 / ((n : ℝ) - 1) ^ 2) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [twinFactor, twinDefect, (certificatePrimes_prime p hp).1,
        (certificatePrimes_prime p hp).2]
    rw [hprod]
    let Q : ℚ := ∏ n ∈ certificatePrimes, ((1 : ℚ) - 1 / ((n : ℚ) - 1) ^ 2)
    have hcast : (Q : ℝ) < (((6607 : ℚ) / 10000 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr certificatePrimes_rational
    dsimp only [Q] at hcast
    push_cast at hcast
    exact hcast
  exact hfinite.trans_lt hcert

end Dyadic2k.P3star
end

section
/-!
The arithmetic argument specializes the Selberg denominator convolution in
subfish-zhou/goldbach-lean, MathlibNt/SieveTheory/Selberg/Liu, to target 2.
-/

noncomputable section

open scoped ArithmeticFunction.Moebius
open Filter

namespace Dyadic2k.P3star

def denominatorCoeff : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n ∧ n.Coprime 2 then
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹ else 0, by simp⟩

def selbergDenominator (R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, denominatorCoeff n

def selbergReciprocal : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv ArithmeticFunction.id

def selbergMoebiusReciprocal : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ).pdiv ArithmeticFunction.id

def selbergCorrection : ArithmeticFunction ℝ := selbergMoebiusReciprocal * denominatorCoeff

@[simp] theorem selbergReciprocal_apply (n : ℕ) : selbergReciprocal n = (n : ℝ)⁻¹ := by
  cases n <;> simp [selbergReciprocal, ArithmeticFunction.pdiv_apply, one_div]

@[simp] theorem selbergMoebiusReciprocal_apply (n : ℕ) :
    selbergMoebiusReciprocal n = (μ n : ℝ) / (n : ℝ) := by
  simp [selbergMoebiusReciprocal, ArithmeticFunction.pdiv_apply]

@[simp] theorem denominatorCoeff_one : denominatorCoeff 1 = 1 := by simp [denominatorCoeff]

theorem denominatorCoeff_multiplicative : denominatorCoeff.IsMultiplicative := by
  refine ⟨denominatorCoeff_one, ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    simp [denominatorCoeff]
  by_cases hn : n = 0
  · subst n
    simp [denominatorCoeff]
  have hp : Squarefree (m * n) ∧ (m * n).Coprime 2 ↔
      (Squarefree m ∧ m.Coprime 2) ∧ (Squarefree n ∧ n.Coprime 2) := by
    rw [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
    tauto
  change (if Squarefree (m * n) ∧ (m * n).Coprime 2 then _ else 0) =
    (if Squarefree m ∧ m.Coprime 2 then _ else 0) *
      (if Squarefree n ∧ n.Coprime 2 then _ else 0)
  simp only [hp]
  by_cases hm₂ : Squarefree m ∧ m.Coprime 2 <;> by_cases hn₂ : Squarefree n ∧ n.Coprime 2
  · rw [ite_eq_left ⟨hm₂, hn₂⟩, ite_eq_left hm₂, ite_eq_left hn₂]
    rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]
  all_goals simp only [hm₂, hn₂, false_and, and_false, ite_false, zero_mul, mul_zero]

private theorem selbergMoebiusReciprocal_multiplicative : selbergMoebiusReciprocal.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.pdiv ArithmeticFunction.isMultiplicative_moebius.intCast
    ArithmeticFunction.isMultiplicative_id.natCast

theorem selbergCorrection_multiplicative : selbergCorrection.IsMultiplicative :=
  selbergMoebiusReciprocal_multiplicative.mul denominatorCoeff_multiplicative

private theorem pdiv_id_convolution (f g : ArithmeticFunction ℝ) :
    f.pdiv ArithmeticFunction.id * g.pdiv ArithmeticFunction.id =
      (f * g).pdiv ArithmeticFunction.id := by
  ext n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.pdiv_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  change (f p.1 / (p.1 : ℝ)) * (g p.2 / (p.2 : ℝ)) = f p.1 * g p.2 / (n : ℝ)
  rw [div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]

private theorem selbergReciprocal_inverse : selbergReciprocal * selbergMoebiusReciprocal = 1 := by
  rw [selbergReciprocal, selbergMoebiusReciprocal, pdiv_id_convolution,
    ArithmeticFunction.coe_zeta_mul_coe_moebius]
  ext n
  cases n with
  | zero => simp
  | succ n => cases n <;> simp [ArithmeticFunction.pdiv_apply, ArithmeticFunction.id_apply]

theorem denominatorCoeff_convolution : denominatorCoeff = selbergCorrection * selbergReciprocal := by
  calc
    denominatorCoeff = (selbergReciprocal * selbergMoebiusReciprocal) * denominatorCoeff := by
      rw [selbergReciprocal_inverse, one_mul]
    _ = _ := by unfold selbergCorrection; ac_rfl

theorem selbergDenominator_eq_filter (R : ℕ) :
    selbergDenominator R = ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ ¬ 2 ∣ n),
      ∏ p ∈ n.primeFactors, 1 / ((p : ℝ) - 2) := by
  rw [selbergDenominator, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have hn : n.Coprime 2 ↔ ¬ 2 ∣ n := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  change (if Squarefree n ∧ n.Coprime 2 then ∏ p ∈ n.primeFactors, ((p : ℝ) - 2)⁻¹ else 0) =
    if Squarefree n ∧ ¬2 ∣ n then ∏ p ∈ n.primeFactors, 1 / ((p : ℝ) - 2) else 0
  simp only [hn, one_div]

theorem selbergDenominator_harmonic (R : ℕ) :
    selbergDenominator R = ∑ d ∈ Finset.Icc 1 R, selbergCorrection d * (harmonic (R / d) : ℝ) := by
  have hI (u : ℕ) : Finset.Ioc 0 u = Finset.Icc 1 u := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  rw [selbergDenominator, ← hI, denominatorCoeff_convolution,
    ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, hI]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hI, selbergReciprocal_apply, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast]

private theorem selbergCorrection_prime_power_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    selbergCorrection (p ^ k) = ∑ j ∈ Finset.range (k + 1),
      selbergMoebiusReciprocal (p ^ (k - j)) * denominatorCoeff (p ^ j) := by
  calc
    _ = ∑ d ∈ (p ^ k).divisors, selbergMoebiusReciprocal (p ^ k / d) * denominatorCoeff d := by
      unfold selbergCorrection
      rw [ArithmeticFunction.mul_apply]
      exact Nat.sum_divisorsAntidiagonal'
        (fun a b => selbergMoebiusReciprocal a * denominatorCoeff b) (n := p ^ k)
    _ = _ := by
      rw [Nat.sum_divisors_prime_pow hp]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
        apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hdiv]

private theorem denominatorCoeff_prime {p : ℕ} (hp : p.Prime) :
    denominatorCoeff p = ((p : ℝ) - 2)⁻¹ := by
  by_cases h₂ : p = 2
  · subst p
    simp [denominatorCoeff]
  · have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
      intro h
      exact h₂ (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
    change (if Squarefree p ∧ p.Coprime 2 then ∏ q ∈ p.primeFactors, ((q : ℝ) - 2)⁻¹ else 0) = _
    rw [ite_eq_left ⟨hp.squarefree, hcp⟩, hp.primeFactors, Finset.prod_singleton]

private theorem denominatorCoeff_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    denominatorCoeff (p ^ k) = 0 := by
  have hsf : ¬ Squarefree (p ^ k) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega : k ≠ 0)]
    simp [show k ≠ 1 by omega]
  simp [denominatorCoeff, hsf]

private theorem selbergMoebiusReciprocal_prime {p : ℕ} (hp : p.Prime) :
    selbergMoebiusReciprocal p = -(p : ℝ)⁻¹ := by
  simp [ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv]

private theorem selbergMoebiusReciprocal_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    selbergMoebiusReciprocal (p ^ k) = 0 := by
  simp [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k ≠ 0), show k ≠ 1 by omega]

@[simp] theorem selbergCorrection_one : selbergCorrection 1 = 1 := selbergCorrection_multiplicative.1

theorem selbergCorrection_prime {p : ℕ} (hp : p.Prime) :
    selbergCorrection p = ((p : ℝ) - 2)⁻¹ - (p : ℝ)⁻¹ := by
  have h := selbergCorrection_prime_power_sum hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, pow_zero, denominatorCoeff_one] at h
  rw [selbergMoebiusReciprocal_prime hp, denominatorCoeff_prime hp] at h
  simpa [sub_eq_add_neg, add_comm] using h

theorem selbergCorrection_prime_sq {p : ℕ} (hp : p.Prime) :
    selbergCorrection (p ^ 2) = -(p : ℝ)⁻¹ * ((p : ℝ) - 2)⁻¹ := by
  have h := selbergCorrection_prime_power_sum hp 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, pow_zero, pow_one, denominatorCoeff_one] at h
  rw [selbergMoebiusReciprocal_prime_power_zero hp (by omega), selbergMoebiusReciprocal_prime hp,
    denominatorCoeff_prime hp, denominatorCoeff_prime_power_zero hp (by omega)] at h
  simpa using h

theorem selbergCorrection_prime_power_zero {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) :
    selbergCorrection (p ^ k) = 0 := by
  rw [selbergCorrection_prime_power_sum hp]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j ≤ 1
  · rw [selbergMoebiusReciprocal_prime_power_zero hp (by omega), zero_mul]
  · rw [denominatorCoeff_prime_power_zero hp (by omega), mul_zero]

private theorem selbergCorrection_prime_odd {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    selbergCorrection p = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  rw [selbergCorrection_prime hp]
  field_simp [hp0, hp2]
  ring

private theorem selbergCorrection_prime_sq_div {p : ℕ} (hp : p.Prime) :
    selbergCorrection (p ^ 2) = -1 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [selbergCorrection_prime_sq hp]
  simp only [mul_inv, div_eq_mul_inv, neg_mul, one_mul]

private theorem summable_norm_selbergCorrection_prime_power {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖selbergCorrection (p ^ k)‖) := by
  apply summable_of_ne_finset_zero (s := Finset.range 3)
  intro k hk
  rw [selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk)), norm_zero]

private theorem localCorrection_abs {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, |selbergCorrection (p ^ k)|) =
      if p = 2 then 3 / 2 else 1 + 3 / ((p : ℝ) * ((p : ℝ) - 2)) := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      selbergCorrection_one, abs_one]
    by_cases h₂ : p = 2
    · subst p
      rw [selbergCorrection_prime hp, selbergCorrection_prime_sq hp]
      norm_num
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (sub_pos.mpr hpR)
      rw [ite_eq_right h₂, selbergCorrection_prime_odd hp hp₂, selbergCorrection_prime_sq_div hp,
        abs_of_nonneg (div_nonneg (by norm_num) hden.le), abs_div, abs_of_pos hden]
      norm_num only [abs_neg, abs_one]
      ring
  · intro k hk
    rw [selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk)), abs_zero]

private theorem localCorrection_signed {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, selbergCorrection (p ^ k)) = if p = 2 then 1 / 2 else (twinFactor p)⁻¹ := by
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      selbergCorrection_one]
    by_cases h₂ : p = 2
    · subst p
      rw [selbergCorrection_prime hp, selbergCorrection_prime_sq hp]
      norm_num
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      rw [ite_eq_right h₂, selbergCorrection_prime_odd hp hp₂, selbergCorrection_prime_sq_div hp,
        twinFactor, twinDefect, ite_eq_left (show p.Prime ∧ 2 < p from ⟨hp, hp₂⟩)]
      have htwinform : 1 - 1 / ((p : ℝ) - 1) ^ 2 =
          ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
        ring
      rw [htwinform, inv_div]
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
      ring
  · intro k hk
    exact selbergCorrection_prime_power_zero hp (Nat.le_of_not_gt (by simpa using hk))

private def absCorrectionEulerFactor (p : ℕ) : ℝ :=
  if p.Prime then ∑' k : ℕ, |selbergCorrection (p ^ k)| else 1

private theorem absCorrectionEulerFactor_ge_one (p : ℕ) : 1 ≤ absCorrectionEulerFactor p := by
  by_cases hp : p.Prime
  · rw [absCorrectionEulerFactor, ite_eq_left hp, localCorrection_abs hp]
    by_cases h₂ : p = 2
    · norm_num [h₂]
    · have hp₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₂)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
      rw [ite_eq_right h₂]
      have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (sub_pos.mpr hpR)
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hden.le]
  · simp [absCorrectionEulerFactor, hp]

private theorem absCorrectionEulerFactor_multipliable : Multipliable absCorrectionEulerFactor := by
  have hs : Summable (fun p : ℕ => 12 / ((p : ℝ) - 1) ^ 2) := by
    have h : Summable (fun p : ℕ => 1 / ((p : ℝ) - 1) ^ 2) := by
      simpa only [Real.rpow_two, sq_abs, sub_eq_add_neg] using
        (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    simpa only [mul_one_div] using h.mul_left 12
  have hdev : Summable (fun p : ℕ => absCorrectionEulerFactor p - 1) := by
    apply Summable.of_nonneg_of_le (fun p => sub_nonneg.mpr (absCorrectionEulerFactor_ge_one p)) _ hs
    intro p
    by_cases hp : p.Prime
    · rw [absCorrectionEulerFactor, ite_eq_left hp, localCorrection_abs hp]
      by_cases h₂ : p = 2
      · subst p
        norm_num
      · have hp₃ : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm h₂))
        have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
        have hden : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos (by linarith) (by linarith)
        rw [ite_eq_right h₂, add_sub_cancel_left,
          div_le_div_iff₀ hden (pow_pos (by linarith) _)]
        nlinarith
    · rw [absCorrectionEulerFactor, ite_eq_right hp, sub_self]
      positivity
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hdev

theorem selbergCorrection_summable_norm : Summable (fun d : ℕ => ‖selbergCorrection d‖) := by
  let a (d : ℕ) := ‖selbergCorrection d‖
  have ha₁ : a 1 = 1 := by simp [a]
  have hamul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
    simp only [a, selbergCorrection_multiplicative.map_mul_of_coprime h, norm_mul]
  refine summable_of_sum_range_le (c := ∏' p : ℕ, absCorrectionEulerFactor p)
    (fun _ => norm_nonneg _) fun z => ?_
  have hsmooth := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := a) ha₁ hamul (fun hp => by
      simpa only [a, norm_norm] using summable_norm_selbergCorrection_prime_power hp) z
  have hsind : Summable (z.smoothNumbers.indicator a) := by
    apply summable_subtype_iff_indicator.mp
    change Summable (fun n : z.smoothNumbers => a (n : ℕ))
    exact hsmooth.2.summable
  calc
    ∑ n ∈ Finset.range z, a n = ∑ n ∈ Finset.range z, z.smoothNumbers.indicator a n := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hn₀ : n = 0
      · subst n
        simp [Set.indicator, a]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn₀)
          (Finset.mem_range.mp hn))]
    _ ≤ ∑' n : ℕ, z.smoothNumbers.indicator a n := hsind.sum_le_tsum _ (fun n _ => by
      by_cases hn : n ∈ z.smoothNumbers <;> simp [Set.indicator, hn, a])
    _ = ∑' n : z.smoothNumbers, a n := (tsum_subtype _ _).symm
    _ = ∏ p ∈ z.primesBelow, ∑' k : ℕ, a (p ^ k) := hsmooth.2.tsum_eq
    _ = ∏ p ∈ Finset.range z, absCorrectionEulerFactor p := by
      change (∏ p ∈ (Finset.range z).filter Nat.Prime, ∑' k : ℕ, a (p ^ k)) =
        ∏ p ∈ Finset.range z, if p.Prime then ∑' k : ℕ, |selbergCorrection (p ^ k)| else 1
      rw [Finset.prod_filter]
      simp only [a, Real.norm_eq_abs]
    _ ≤ _ := by
      exact ge_of_tendsto absCorrectionEulerFactor_multipliable.hasProd
        (eventually_atTop.mpr ⟨Finset.range z, fun t ht => Finset.prod_le_prod_of_subset_of_one_le₀
          ht (fun p _ => le_trans zero_le_one (absCorrectionEulerFactor_ge_one p))
            (fun p _ _ => absCorrectionEulerFactor_ge_one p)⟩)

theorem selbergCorrection_tsum_mul_twinConstant :
    (∑' d : ℕ, selbergCorrection d) * twinConstant = 1 / 2 := by
  let F := Set.mulIndicator {p : ℕ | p.Prime} (fun p => ∑' k : ℕ, selbergCorrection (p ^ k))
  have hF : HasProd F (∑' d : ℕ, selbergCorrection d) :=
    EulerProduct.eulerProduct_hasProd_mulIndicator selbergCorrection_one
      (fun h => selbergCorrection_multiplicative.map_mul_of_coprime h)
      selbergCorrection_summable_norm (by simp)
  have ht := hF.tendsto_prod_nat.mul twinFactor_multipliable.hasProd.tendsto_prod_nat
  have hlocal (p : ℕ) : F p * twinFactor p = if p = 2 then 1 / 2 else 1 := by
    by_cases hp : p.Prime
    · dsimp only [F]
      rw [Set.mulIndicator_of_mem (show p ∈ {q : ℕ | q.Prime} from hp), localCorrection_signed hp]
      by_cases h₂ : p = 2
      · subst p
        norm_num [twinFactor, twinDefect]
      · simp only [h₂, ite_false, inv_mul_cancel₀ (twinFactor_pos p).ne']
    · have h₂ : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
      simp [F, hp, h₂, twinFactor, twinDefect]
  apply tendsto_nhds_unique ht
  apply (tendsto_congr' _).mpr tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with z hz
  rw [← Finset.prod_mul_distrib]
  simp_rw [hlocal]
  rw [Finset.prod_eq_single 2]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h
    exact (h (Finset.mem_range.mpr hz)).elim

theorem twinConstant_ne_zero : twinConstant ≠ 0 := by
  intro h
  have he := selbergCorrection_tsum_mul_twinConstant
  rw [h, mul_zero] at he
  norm_num at he

theorem twinConstant_pos : 0 < twinConstant := by
  apply lt_of_le_of_ne _ twinConstant_ne_zero.symm
  exact ge_of_tendsto twinFactor_multipliable.hasProd
    (Eventually.of_forall fun s => Finset.prod_nonneg fun p _ => (twinFactor_pos p).le)

theorem selbergCorrection_tsum :
    (∑' d : ℕ, selbergCorrection d) = 1 / (2 * twinConstant) := by
  have h := selbergCorrection_tsum_mul_twinConstant
  rw [eq_div_iff (mul_ne_zero (by norm_num) twinConstant_ne_zero)]
  linarith only [show (∑' d : ℕ, selbergCorrection d) * (2 * twinConstant) =
    2 * ((∑' d : ℕ, selbergCorrection d) * twinConstant) by ring, h]

private theorem log_natCast_tendsto_atTop :
    Tendsto (fun R : ℕ => Real.log (R : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem harmonic_div_log_tendsto_one {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun R : ℕ => (harmonic (R / d) : ℝ) / Real.log R) atTop (nhds 1) := by
  have hlog := log_natCast_tendsto_atTop
  have hupper : Tendsto (fun R : ℕ => (1 : ℝ) + (Real.log R)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog.inv_tendsto_atTop
  have hlower : Tendsto (fun R : ℕ => (1 : ℝ) - Real.log d * (Real.log R)⁻¹) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.mul hlog.inv_tendsto_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hlo := log_le_harmonic_floor ((R : ℝ) / d) (div_nonneg hRpos.le hdpos.le)
    rw [Nat.floor_div_eq_div, Real.log_div hRpos.ne' hdpos.ne'] at hlo
    calc
      _ = (Real.log R - Real.log d) / Real.log R := by
        rw [sub_div, div_self hlogR.ne', div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right hlo hlogR.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with R hR
    have hlogR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
    have hquot : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
      by_cases hdiv : R / d = 0
      · simpa [hdiv] using hlogR.le
      · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hdiv)
        exact_mod_cast Nat.div_le_self R d
    calc
      _ ≤ (1 + Real.log (R : ℝ)) / Real.log R :=
        div_le_div_of_nonneg_right ((harmonic_le_one_add_log _).trans (add_le_add_right hquot 1)) hlogR.le
      _ = _ := by rw [add_div, div_self hlogR.ne', one_div, add_comm]

private theorem harmonic_div_log_bound {R : ℕ} (hR : 1 ≤ Real.log (R : ℝ)) (d : ℕ) :
    ‖(harmonic (R / d) : ℝ) / Real.log R‖ ≤ 2 := by
  have hlogR : 0 < Real.log (R : ℝ) := zero_lt_one.trans_le hR
  have hnonneg : 0 ≤ (harmonic (R / d) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    positivity
  have hquot : Real.log ((R / d : ℕ) : ℝ) ≤ Real.log (R : ℝ) := by
    by_cases hdiv : R / d = 0
    · simpa [hdiv] using hlogR.le
    · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hdiv)
      exact_mod_cast Nat.div_le_self R d
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnonneg hlogR.le), div_le_iff₀ hlogR]
  linarith [(harmonic_le_one_add_log (R / d)).trans (add_le_add_right hquot 1)]

theorem selbergDenominator_tendsto :
    Tendsto (fun R : ℕ => selbergDenominator R / Real.log R) atTop
      (nhds (1 / (2 * twinConstant))) := by
  let F (R d : ℕ) := selbergCorrection d * ((harmonic (R / d) : ℝ) / Real.log R)
  have hf (d : ℕ) : Tendsto (F · d) atTop (nhds (selbergCorrection d)) := by
    by_cases hd : d = 0
    · subst d
      simp [F]
    · simpa only [F, mul_one] using tendsto_const_nhds.mul (harmonic_div_log_tendsto_one hd)
  have hbd : ∀ᶠ R : ℕ in atTop, ∀ d, ‖F R d‖ ≤ ‖selbergCorrection d‖ * 2 := by
    filter_upwards [log_natCast_tendsto_atTop.eventually_ge_atTop 1] with R hR d
    simpa only [F, norm_mul] using
      mul_le_mul_of_nonneg_left (harmonic_div_log_bound hR d) (norm_nonneg (selbergCorrection d))
  have h := tendsto_tsum_of_dominated_convergence (selbergCorrection_summable_norm.mul_right 2) hf hbd
  rw [selbergCorrection_tsum] at h
  refine h.congr' (Eventually.of_forall fun R => ?_)
  change (∑' d : ℕ, F R d) = selbergDenominator R / Real.log R
  rw [tsum_eq_sum (s := Finset.Icc 1 R), selbergDenominator_harmonic, Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro d _
    exact (mul_div_assoc _ _ _).symm
  · intro d hd
    by_cases hd₀ : d = 0
    · simp [F, hd₀]
    · have hRd : R < d := by
        rw [Finset.mem_Icc] at hd
        omega
      simp [F, Nat.div_eq_of_lt hRd]

theorem selbergDenominator_reciprocal_tendsto :
    Tendsto (fun R : ℕ => Real.log R / selbergDenominator R) atTop
      (nhds (2 * twinConstant)) := by
  have h₀ : 1 / (2 * twinConstant) ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) twinConstant_ne_zero)
  simpa only [inv_div, div_one] using selbergDenominator_tendsto.inv₀ h₀

end Dyadic2k.P3star
end

section
/-! Uniform residue-class errors for the verified optimal Selberg sieve. -/

open scoped BigOperators

namespace Dyadic2k.P3star

open OAI.Problem337.SelbergOptimal OAI.Problem337.SelbergError
open OAI.Problem337.PrimePairSieve

noncomputable def shiftedPrimeDensity : ArithmeticFunction ℝ :=
  ⟨fun d => 1 / (d.totient : ℝ), by simp⟩

theorem shiftedPrimeDensity_multiplicative : shiftedPrimeDensity.IsMultiplicative := by
  refine ⟨by simp [shiftedPrimeDensity], ?_⟩
  intro m n hmn
  simp [shiftedPrimeDensity, Nat.totient_mul hmn, one_div, mul_comm]

theorem shiftedPrimeDensity_at_prime {p : ℕ} (hp : p.Prime) :
    shiftedPrimeDensity p = 1 / ((p : ℝ) - 1) := by
  simp [shiftedPrimeDensity, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le]

noncomputable def shiftedPrimeImageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ) (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) : BoundingSieve :=
  imageSieve A f P hP shiftedPrimeDensity shiftedPrimeDensity_multiplicative
    (fun p hp _ => by
      rw [shiftedPrimeDensity_at_prime hp]
      have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      positivity)
    (fun p hp hpP => by
      rw [shiftedPrimeDensity_at_prime hp]
      have hpNat : 2 < p := lt_of_le_of_ne hp.two_le fun he => hPodd (he ▸ hpP)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hpNat
      exact (div_lt_one (by linarith)).mpr (by linarith))

noncomputable def shiftedPrimeSieve (A : Finset ℕ) (P : ℕ) (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) : BoundingSieve := shiftedPrimeImageSieve A id P hP hPodd

theorem shiftedPrimeSieve_selbergTerms (A : Finset ℕ) {P d : ℕ} (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) (hd : d ∣ P) :
    (shiftedPrimeSieve A P hP hPodd).selbergTerms d =
      ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2) := by
  let s := shiftedPrimeSieve A P hP hPodd
  have hdp : d ∣ s.prodPrimes := hd
  change s.selbergTerms d = _
  rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hdp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp₂ : 2 < p := lt_of_le_of_ne hpprime.two_le (fun he =>
    hPodd (he ▸ (Nat.dvd_of_mem_primeFactors hp).trans hd))
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp₂
  change shiftedPrimeDensity p * (1 - shiftedPrimeDensity p)⁻¹ = _
  rw [shiftedPrimeDensity_at_prime hpprime]
  have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
  have hdiff : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    field_simp
    ring
  rw [hdiff, inv_div]
  field_simp

theorem shiftedPrimeSieve_normalizer (A : Finset ℕ) {P : ℕ} (hP : Squarefree P)
    (hPodd : ¬ 2 ∣ P) (R : ℕ) :
    normalizer (shiftedPrimeSieve A P hP hPodd) R =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ R),
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
  unfold normalizer
  change (∑ d ∈ P.divisors, if d ≤ R then
    (shiftedPrimeSieve A P hP hPodd).selbergTerms d else 0) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [shiftedPrimeSieve_selbergTerms A hP hPodd (Nat.dvd_of_mem_divisors hd)]

def oddPrimorial (R : ℕ) : ℕ := primorial R / 2

theorem two_mul_oddPrimorial {R : ℕ} (hR : 2 ≤ R) :
    2 * oddPrimorial R = primorial R :=
  Nat.mul_div_cancel' (Nat.prime_two.dvd_primorial_iff.mpr hR)

theorem oddPrimorial_ne_zero {R : ℕ} (hR : 2 ≤ R) : oddPrimorial R ≠ 0 := by
  intro hzero
  have h := two_mul_oddPrimorial hR
  rw [hzero, mul_zero] at h
  exact primorial_ne_zero R h.symm

theorem oddPrimorial_squarefree {R : ℕ} (hR : 2 ≤ R) : Squarefree (oddPrimorial R) :=
  (squarefree_primorial R).squarefree_of_dvd (by
    rw [← two_mul_oddPrimorial hR]
    exact dvd_mul_left _ _)

theorem oddPrimorial_not_two_dvd {R : ℕ} (hR : 2 ≤ R) : ¬2 ∣ oddPrimorial R := by
  have hsq : Squarefree (2 * oddPrimorial R) := by
    rw [two_mul_oddPrimorial hR]
    exact squarefree_primorial R
  exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsq)

theorem oddPrimorial_prime_le {R p : ℕ} (hR : 2 ≤ R) (hp : p.Prime)
    (hd : p ∣ oddPrimorial R) : p ≤ R :=
  hp.dvd_primorial_iff.mp (hd.trans (by rw [← two_mul_oddPrimorial hR]; exact dvd_mul_left _ _))

theorem shiftedPrimeSieve_oddPrimorial_normalizer (A : Finset ℕ) {R : ℕ} (hR : 2 ≤ R) :
    normalizer (shiftedPrimeSieve A (oddPrimorial R) (oddPrimorial_squarefree hR)
      (oddPrimorial_not_two_dvd hR)) R =
      ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ ¬ 2 ∣ d),
        ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 2) := by
  classical
  rw [shiftedPrimeSieve_normalizer]
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hmem, hdR⟩
    have hd := Nat.dvd_of_mem_divisors hmem
    exact ⟨⟨Nat.pos_of_mem_divisors hmem, hdR⟩, (oddPrimorial_squarefree hR).squarefree_of_dvd hd,
      fun h₂ => oddPrimorial_not_two_dvd hR (h₂.trans hd)⟩
  · rintro ⟨⟨_, hdR⟩, hsq, hodd⟩
    have hdP := hsq.dvd_primorial.trans (primorial_dvd_primorial hdR)
    rw [← two_mul_oddPrimorial hR] at hdP
    have hcop : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    exact ⟨Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hdP, oddPrimorial_ne_zero hR⟩, hdR⟩

private theorem abs_optimalWeight_le_one (s : BoundingSieve) {R d : ℕ}
    (hR : 1 ≤ R) (hd : d ∣ s.prodPrimes) : |optimalWeight s R d| ≤ 1 := by
  rw [optimalWeight_formula s R d hd]
  convert abs_normalized_complement_le_one s hR hd using 1
  unfold complementNormalizer
  congr 1
  ring

noncomputable def totientLcmBudget (R : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R, ((Nat.lcm a b).totient : ℝ)⁻¹

/-- Keep the loss of nonunit tuples apart from the uniform distribution error. -/
theorem siftedSum_le_main_add_distribution_error (s : BoundingSieve) {R : ℕ}
    (hR : 1 ≤ R) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ R ^ 2 →
      |s.rem d| ≤ E + F * (d.totient : ℝ)⁻¹) :
    s.siftedSum ≤ s.totalMass / normalizer s R +
      ((R : ℝ) ^ 2 * E + F * totientLcmBudget R) := by
  let A := s.prodPrimes.divisors
  let B := A.filter (fun d => d ≤ R)
  have hbsub : B ⊆ Finset.Icc 1 R := by
    intro b hb
    obtain ⟨hbA, hbR⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hbA, hbR⟩
  have hb : (B.card : ℝ) ≤ R := by
    have hc := Finset.card_le_card hbsub
    exact_mod_cast (show B.card ≤ R by simpa using hc)
  let f (a b : ℕ) : ℝ := E + F * ((Nat.lcm a b).totient : ℝ)⁻¹
  have hpoint (a : ℕ) (ha : a ∈ A) (b : ℕ) (hba : b ∈ A) :
      |optimalWeight s R a| * |optimalWeight s R b| * |s.rem (Nat.lcm a b)| ≤
        if a ≤ R ∧ b ≤ R then f a b else 0 := by
    by_cases haR : a ≤ R
    · by_cases hbR : b ≤ R
      · rw [ite_eq_left ⟨haR, hbR⟩]
        have had := Nat.dvd_of_mem_divisors ha
        have hbd := Nat.dvd_of_mem_divisors hba
        have hdl := Nat.lcm_dvd had hbd
        have hdlR : Nat.lcm a b ≤ R ^ 2 := by
          rw [pow_two]
          exact (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
            (Nat.pos_of_mem_divisors hba)) (Nat.lcm_dvd_mul a b)).trans
              (Nat.mul_le_mul haR hbR)
        have hw : |optimalWeight s R a| * |optimalWeight s R b| ≤ 1 := by
          simpa only [one_mul] using mul_le_mul
            (abs_optimalWeight_le_one s hR had) (abs_optimalWeight_le_one s hR hbd)
            (abs_nonneg _) zero_le_one
        exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (hrem _ hdl hdlR)
      · simp [hbR, optimalWeight_eq_zero_of_lt s (lt_of_not_ge hbR)]
    · simp [haR, optimalWeight_eq_zero_of_lt s (lt_of_not_ge haR)]
  have hcard : (B.card : ℝ) ^ 2 * E ≤ (R : ℝ) ^ 2 * E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hb _) hE
  have htotient : (∑ a ∈ B, ∑ b ∈ B, ((Nat.lcm a b).totient : ℝ)⁻¹) ≤
      totientLcmBudget R := by
    calc
      _ ≤ ∑ a ∈ B, ∑ b ∈ Finset.Icc 1 R, ((Nat.lcm a b).totient : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbsub (fun _ _ _ => by positivity)
  have hweight : s.errSum (BoundingSieve.lambdaSquared (optimalWeight s R)) ≤
      (R : ℝ) ^ 2 * E + F * totientLcmBudget R := by
    calc
      _ ≤ ∑ a ∈ A, ∑ b ∈ A,
            |optimalWeight s R a| * |optimalWeight s R b| * |s.rem (Nat.lcm a b)| :=
        errSum_lambdaSquared_le s _
      _ ≤ ∑ a ∈ A, ∑ b ∈ A, if a ≤ R ∧ b ≤ R then f a b else 0 :=
        Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (hpoint a ha))
      _ = ∑ a ∈ B, ∑ b ∈ B, f a b := by
        simp only [B, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases haR : a ≤ R <;> simp [haR]
      _ = (B.card : ℝ) ^ 2 * E +
          F * ∑ a ∈ B, ∑ b ∈ B, ((Nat.lcm a b).totient : ℝ)⁻¹ := by
        simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add hcard (mul_le_mul_of_nonneg_left htotient hF)
  exact (siftedSum_le s hR).trans (add_le_add le_rfl hweight)

theorem siftedSum_le_main_add_uniform_error (s : BoundingSieve) {R : ℕ}
    (hR : 1 ≤ R) {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ s.prodPrimes → d ≤ R ^ 2 → |s.rem d| ≤ E) :
    s.siftedSum ≤ s.totalMass / normalizer s R + (R : ℝ) ^ 2 * E := by
  simpa using siftedSum_le_main_add_distribution_error s hR hE (F := 0) le_rfl
    (fun d hd hdR => by simpa using hrem d hd hdR)

theorem primeImageCount_le_selberg_main_add_distribution_error (A : Finset ℕ) (f : ℕ → ℕ) {P R : ℕ}
    (hP : Squarefree P) (hPodd : ¬ 2 ∣ P) (hR : 1 ≤ R)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ R) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hrem : ∀ d : ℕ, d ∣ P → d ≤ R ^ 2 →
      |((A.filter (fun n => d ∣ f n)).card : ℝ) - (A.card : ℝ) / (d.totient : ℝ)| ≤
        E + F * (d.totient : ℝ)⁻¹) :
    (((A.image f).filter Nat.Prime).card : ℝ) ≤
      (A.card : ℝ) / normalizer (shiftedPrimeSieve A P hP hPodd) R +
        ((R : ℝ) ^ 2 * E + F * totientLcmBudget R) + R := by
  let s := shiftedPrimeImageSieve A f P hP hPodd
  have hrem' (d : ℕ) (hd : d ∣ s.prodPrimes) (hdR : d ≤ R ^ 2) :
      |s.rem d| ≤ E + F * (d.totient : ℝ)⁻¹ := by
    change d ∣ P at hd
    unfold BoundingSieve.rem
    have hsum : s.multSum d = ((A.filter (fun n => d ∣ f n)).card : ℝ) := by
      dsimp only [s, shiftedPrimeImageSieve]
      rw [imageSieve_multSum]
    rw [hsum]
    change |_ - (1 / (d.totient : ℝ)) * (A.card : ℝ)| ≤ E + F * (d.totient : ℝ)⁻¹
    convert hrem d hd hdR using 2
    ring
  have hsift : s.siftedSum = ((A.filter (fun n => P.Coprime (f n))).card : ℝ) := by
    dsimp only [s, shiftedPrimeImageSieve]
    rw [imageSieve_siftedSum]
  let B := A.filter (fun n => P.Coprime (f n))
  have hcover : (A.image f).filter Nat.Prime ⊆ B.image f ∪ Finset.Icc 1 R := by
    intro p hp
    obtain ⟨hpA, hpprime⟩ := Finset.mem_filter.mp hp
    by_cases hpP : p ∣ P
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hpprime.pos, hprimes p hpprime hpP⟩)
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hpA
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨hn, (hpprime.coprime_iff_not_dvd.mpr hpP).symm⟩))
  have hcard : ((A.image f).filter Nat.Prime).card ≤ B.card + R := by
    calc
      _ ≤ (B.image f ∪ Finset.Icc 1 R).card := Finset.card_le_card hcover
      _ ≤ (B.image f).card + (Finset.Icc 1 R).card := Finset.card_union_le _ _
      _ ≤ B.card + R := by simpa using Nat.add_le_add_right Finset.card_image_le R
  calc
    _ ≤ s.siftedSum + R := by rw [hsift]; exact_mod_cast hcard
    _ ≤ _ := add_le_add (siftedSum_le_main_add_distribution_error s hR hE hF hrem') le_rfl

theorem primeCount_le_selberg_main_add_distribution_error (A : Finset ℕ) {P R : ℕ}
    (hP : Squarefree P) (hPodd : ¬ 2 ∣ P) (hR : 1 ≤ R)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ R) {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hrem : ∀ d : ℕ, d ∣ P → d ≤ R ^ 2 →
      |((A.filter (fun n => d ∣ n)).card : ℝ) - (A.card : ℝ) / (d.totient : ℝ)| ≤
        E + F * (d.totient : ℝ)⁻¹) :
    ((A.filter Nat.Prime).card : ℝ) ≤
      (A.card : ℝ) / normalizer (shiftedPrimeSieve A P hP hPodd) R +
        ((R : ℝ) ^ 2 * E + F * totientLcmBudget R) + R := by
  simpa using primeImageCount_le_selberg_main_add_distribution_error A id hP hPodd hR
    hprimes hE hF hrem

theorem primeCount_le_selberg_main_add_uniform_error (A : Finset ℕ) {P R : ℕ}
    (hP : Squarefree P) (hPodd : ¬ 2 ∣ P) (hR : 1 ≤ R)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ R) {E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ P → d ≤ R ^ 2 →
      |((A.filter (fun n => d ∣ n)).card : ℝ) - (A.card : ℝ) / (d.totient : ℝ)| ≤ E) :
    ((A.filter Nat.Prime).card : ℝ) ≤
      (A.card : ℝ) / normalizer (shiftedPrimeSieve A P hP hPodd) R +
        (R : ℝ) ^ 2 * E + R := by
  simpa using primeCount_le_selberg_main_add_distribution_error A hP hPodd hR hprimes hE
    (F := 0) le_rfl (fun d hd hdR => by simpa using hrem d hd hdR)

end Dyadic2k.P3star
end

section
/-! The Selberg bound for an individual box, retaining its full product mass. -/

open scoped BigOperators
open OAI.Problem337.SelbergOptimal

namespace Dyadic2k.P3star

def boxGap (H : ℕ) (t : ℕ × ℕ × ℕ) : ℕ :=
  let m := t.1 * t.2.1 * t.2.2
  if m ≤ H then H - m else m - H

private def decodeTriple (n : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair n).1, Nat.unpair (Nat.unpair n).2)

private def encodeTriple : (ℕ × ℕ × ℕ) ↪ ℕ where
  toFun t := Nat.pair t.1 (Nat.pair t.2.1 t.2.2)
  inj' := by
    intro a b he
    have h := congrArg decodeTriple he
    simpa [decodeTriple, Nat.unpair_pair] using h

private theorem decode_encode (t : ℕ × ℕ × ℕ) : decodeTriple (encodeTriple t) = t := by
  change decodeTriple (Nat.pair t.1 (Nat.pair t.2.1 t.2.2)) = t
  simp [decodeTriple, Nat.unpair_pair]

private theorem dvd_boxGap_iff (d H : ℕ) (t : ℕ × ℕ × ℕ) :
    d ∣ boxGap H t ↔ (H : ZMod d) = (t.1 * t.2.1 * t.2.2 : ℕ) := by
  rw [ZMod.natCast_eq_natCast_iff]
  unfold boxGap
  dsimp only
  split_ifs with h
  · exact (Nat.modEq_iff_dvd' h).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  · exact (Nat.modEq_iff_dvd' (le_of_not_ge h)).symm

private theorem boxClassMass_eq_card (d H : ℕ) (U V W : Finset ℕ) :
    boxClassMass (H : ZMod d) U V W =
      (((U ×ˢ (V ×ˢ W)).filter fun t => d ∣ boxGap H t).card : ℂ) := by
  classical
  calc
    _ = ∑ t ∈ U ×ˢ (V ×ˢ W), (if d ∣ boxGap H t then 1 else 0 : ℂ) := by
      simp only [boxClassMass, Finset.sum_product, dvd_boxGap_iff]
    _ = _ := by rw [← Finset.sum_filter]; simp

noncomputable def primeBoxGapCount (H : ℕ) (U V W : Finset ℕ) : ℕ :=
  (((U ×ˢ (V ×ˢ W)).image (boxGap H)).filter Nat.Prime).card

/-- For an outer covering box, absolute gaps preserve the reduced residue class
even when an upper corner crosses `q*s*t = H`. -/
theorem grh_primeBoxGapCount_upper (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k R L₁ X₁ L₂ X₂ L₃ X₃ : ℕ),
      2 ≤ R →
      let H : ℕ := 2 ^ k
      2 ≤ L₁ → L₁ ≤ X₁ → X₁ ≤ H →
      2 ≤ L₂ → L₂ ≤ X₂ → X₂ ≤ H →
      2 ≤ L₃ → L₃ ≤ X₃ → X₃ ≤ H →
      let U := primeInterval L₁ X₁
      let V := primeInterval L₂ X₂
      let W := primeInterval L₃ X₃
      (primeBoxGapCount H U V W : ℝ) ≤
        (U.card : ℝ) * V.card * W.card / selbergDenominator R +
          ((R : ℝ) ^ 2 * (C * Real.sqrt X₁ * Real.sqrt X₂ * Real.sqrt X₃ *
            Real.log (2 * (R : ℝ) ^ 2 * (H : ℝ)) ^ 6) +
          ((Nat.log 2 (R ^ 2) : ℝ) * ((V.card : ℝ) * W.card + (U.card : ℝ) * W.card +
            (U.card : ℝ) * V.card)) * totientLcmBudget R) + R := by
  obtain ⟨C, hC, hbox⟩ := grh_threePrimeBox_fullMass hGRH
  refine ⟨C, hC, ?_⟩
  intro k R L₁ X₁ L₂ X₂ L₃ X₃ hR H hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃ U V W
  let B := U ×ˢ (V ×ˢ W)
  let A := B.map encodeTriple
  let f := boxGap H ∘ decodeTriple
  have hA : A.card = U.card * (V.card * W.card) := by simp [A, B]
  have himage : A.image f = B.image (boxGap H) := by
    ext n
    simp only [A, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨a, ⟨t, ht, rfl⟩, hn⟩
      exact ⟨t, ht, by simpa [f, decode_encode] using hn⟩
    · rintro ⟨t, ht, hn⟩
      exact ⟨encodeTriple t, ⟨t, ht, rfl⟩, by simpa [f, decode_encode]⟩
  let E := C * Real.sqrt X₁ * Real.sqrt X₂ * Real.sqrt X₃ *
    Real.log (2 * (R : ℝ) ^ 2 * (H : ℝ)) ^ 6
  let F := (Nat.log 2 (R ^ 2) : ℝ) * ((V.card : ℝ) * W.card +
    (U.card : ℝ) * W.card + (U.card : ℝ) * V.card)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hrem (d : ℕ) (hd : d ∣ oddPrimorial R) (hdR : d ≤ R ^ 2) :
      |((A.filter fun n => d ∣ f n).card : ℝ) - (A.card : ℝ) / (d.totient : ℝ)| ≤
        E + F * (d.totient : ℝ)⁻¹ := by
    have hd₀ := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (oddPrimorial_ne_zero hR))
    let : NeZero d := ⟨hd₀.ne'⟩
    have h₂ : ¬2 ∣ d := fun h => oddPrimorial_not_two_dvd hR (h.trans hd)
    have hu : IsUnit (H : ZMod d) := (ZMod.isUnit_iff_coprime H d).mpr
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h₂).pow_left k)
    have hc := hbox d (H : ZMod d) hu L₁ X₁ L₂ X₂ L₃ X₃ H
      hL₁ hX₁ hH₁ hL₂ hX₂ hH₂ hL₃ hX₃ hH₃
    have hcount : (A.filter (fun n => d ∣ f n)).card =
        (B.filter fun t => d ∣ boxGap H t).card := by
      have heq : A.filter (fun n => d ∣ f n) = (B.filter fun t => d ∣ boxGap H t).map encodeTriple := by
        ext n
        simp only [A, Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hn⟩
          exact ⟨t, ⟨ht, by simpa [f, decode_encode] using hn⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
          exact ⟨⟨t, ht, rfl⟩, by simpa [f, decode_encode] using hn⟩
      rw [heq, Finset.card_map]
    dsimp only at hc
    rw [boxClassMass_eq_card d H] at hc
    change _ ≤ E + F * (d.totient : ℝ)⁻¹
    have ha := hA
    have hleft : ‖(((B.filter fun t => d ∣ boxGap H t).card : ℕ) : ℂ) -
        (U.card : ℂ) * V.card * W.card / (d.totient : ℂ)‖ =
        |((A.filter fun n => d ∣ f n).card : ℝ) - (A.card : ℝ) / (d.totient : ℝ)| := by
      rw [hcount, ha, ← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rw [mul_assoc]
    rw [← hleft]
    apply hc.trans
    have hHd : (2 : ℝ) ≤ H := by exact_mod_cast hL₁.trans (hX₁.trans hH₁)
    have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd₀
    have he : (1 : ℝ) ≤ 2 * (d : ℝ) * H := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ d - 1 by linarith) (show (0 : ℝ) ≤ H by linarith)]
    have hdr : (d : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hdR
    have harg : 2 * (d : ℝ) * H ≤ 2 * (R : ℝ) ^ 2 * H := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdr (by norm_num)) (by positivity)
    change _ ≤ E + F * (d.totient : ℝ)⁻¹
    refine add_le_add ?_ ?_
    · dsimp [E]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg he) (Real.log_le_log (by linarith) harg) _)
        (by positivity)
    · dsimp [F]
      have hlog : (Nat.log 2 d : ℝ) ≤ Nat.log 2 (R ^ 2) := by exact_mod_cast Nat.log_mono_right hdR
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog (by positivity)) (by positivity)
  have hfinal := primeImageCount_le_selberg_main_add_distribution_error A f
    (oddPrimorial_squarefree hR) (oddPrimorial_not_two_dvd hR) (by omega)
    (fun _ hp hpd => oddPrimorial_prime_le hR hp hpd) hE hF hrem
  rw [himage, shiftedPrimeSieve_oddPrimorial_normalizer A hR, ← selbergDenominator_eq_filter, hA] at hfinal
  simp only [Nat.cast_mul, ← mul_assoc] at hfinal
  exact hfinal

end Dyadic2k.P3star
end

section
/-! The repeated-factor contribution to the dyadic three-prime upper sieve. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

def Rough (z m : ℕ) : Prop :=
  m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p

def SquareException (z₀ z₁ m : ℕ) : Prop :=
  Rough z₀ m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ m

noncomputable def indicator (P : Prop) : ℝ :=
  @ite ℝ P (Classical.propDecidable P) 1 0

theorem triangle_indicator (H z₀ z₁ n : ℕ) :
    indicator (SquareException z₀ z₁ (H - n)) ≤
      ∑ q ∈ Finset.Ico z₀ z₁, indicator (q ^ 2 ∣ H - n) := by
  classical
  by_cases h : SquareException z₀ z₁ (H - n)
  · obtain ⟨q, _, hq₀, hq₁, hdiv⟩ := h.2
    simpa only [indicator, ite_eq_left h, ite_eq_left hdiv] using
      Finset.single_le_sum (f := fun r => indicator (r ^ 2 ∣ H - n))
      (fun r _ => show 0 ≤ indicator (r ^ 2 ∣ H - n) by
        unfold indicator; split <;> norm_num)
      (Finset.mem_Ico.mpr ⟨hq₀, hq₁⟩)
  · have hnonneg : 0 ≤ ∑ q ∈ Finset.Ico z₀ z₁, indicator (q ^ 2 ∣ H - n) :=
      Finset.sum_nonneg fun q _ => by
        unfold indicator
        split <;> norm_num
    simpa [indicator, h] using hnonneg

theorem card_square_classes (H q : ℕ) :
    ((Finset.Ico 1 H).filter (fun n => q ^ 2 ∣ H - n)).card ≤ H / q ^ 2 := by
  let s := (Finset.Ico 1 H).filter (fun n => q ^ 2 ∣ H - n)
  let f (n : ℕ) := (H - n) / q ^ 2
  have f_mul (n : ℕ) (hn : n ∈ s) : f n * q ^ 2 = H - n :=
    Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  have hf (n : ℕ) (hn : n ∈ s) : f n ∈ Finset.Icc 1 (H / q ^ 2) := by
    have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    have hpos : 0 < f n := by
      by_contra! hzero
      have heq : f n = 0 := Nat.eq_zero_of_le_zero hzero
      have hm := f_mul n hn
      rw [heq, zero_mul] at hm
      omega
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (Nat.sub_le H n)⟩
  have hinj (u : ℕ) (hu : u ∈ s) (v : ℕ) (hv : v ∈ s) (he : f u = f v) : u = v := by
    have hm : H - u = H - v := by rw [← f_mul u hu, ← f_mul v hv, he]
    have hltu := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).2
    have hltv := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).2
    omega
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  simpa [s] using hcard

theorem sum_sq_reciprocal_le (z₀ z₁ : ℕ) (hz₀ : 2 ≤ z₀) :
    ∑ q ∈ Finset.Ico z₀ z₁, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((z₀ : ℝ) - 1) := by
  have h₂ (q : ℕ) (hq : z₀ ≤ q) : (1 : ℝ) / (q : ℝ) ^ 2 ≤
      1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
    have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hpos : (0 : ℝ) < q := by linarith
    have hminus : 0 < (q : ℝ) - 1 := by linarith
    field_simp [ne_of_gt hpos, ne_of_gt hminus]
    nlinarith
  have htel (b : ℕ) (hb : z₀ ≤ b) :
      ∑ q ∈ Finset.Ico z₀ b, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
        1 / ((z₀ : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Finset.sum_Ico_succ_top hb, ih]
      push_cast
      ring
  by_cases hle : z₀ ≤ z₁
  · calc
      _ ≤ ∑ q ∈ Finset.Ico z₀ z₁, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
        Finset.sum_le_sum fun q hq => h₂ q (Finset.mem_Ico.mp hq).1
      _ = _ := htel z₁ hle
      _ ≤ _ := sub_le_self _ (by
        have hz' : (1 : ℝ) < z₁ := by exact_mod_cast (show 1 < z₁ by omega)
        positivity)
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    have hz' : (1 : ℝ) < z₀ := by exact_mod_cast (show 1 < z₀ by omega)
    positivity

theorem squareWeight_le (H z₀ z₁ : ℕ) (hz₀ : 2 ≤ z₀) :
    ∑ n ∈ Finset.Ico 1 H,
      ArithmeticFunction.vonMangoldt n * indicator (SquareException z₀ z₁ (H - n)) ≤
        (H : ℝ) * Real.log H / ((z₀ : ℝ) - 1) := by
  classical
  have hlog : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have hΛ (n : ℕ) (hn : n ∈ Finset.Ico 1 H) :
      ArithmeticFunction.vonMangoldt n ≤ Real.log (H : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (by exact_mod_cast (show 0 < n from (Finset.mem_Ico.mp hn).1))
      (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le))
  have hcount (q : ℕ) (hq : q ∈ Finset.Ico z₀ z₁) :
      ∑ n ∈ Finset.Ico 1 H, indicator (q ^ 2 ∣ H - n) ≤ (H : ℝ) / (q : ℝ) ^ 2 := by
    have hqpos : 0 < q := by have := (Finset.mem_Ico.mp hq).1; omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
    have hc : (((Finset.Ico 1 H).filter (fun n => q ^ 2 ∣ H - n)).card : ℝ) ≤
        ((H / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast card_square_classes H q
    calc
      _ = (((Finset.Ico 1 H).filter (fun n => q ^ 2 ∣ H - n)).card : ℝ) := by
        calc
          _ = ∑ n ∈ ((Finset.Ico 1 H).filter (fun n => q ^ 2 ∣ H - n)), (1 : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro n _
            by_cases hn : q ^ 2 ∣ H - n <;> simp [indicator, hn]
          _ = _ := by simp
      _ ≤ ((H / q ^ 2 : ℕ) : ℝ) := hc
      _ ≤ _ := by
        apply (le_div_iff₀ (sq_pos_of_pos hqR)).mpr
        exact_mod_cast Nat.div_mul_le_self H (q ^ 2)
  calc
    _ ≤ ∑ n ∈ Finset.Ico 1 H, Real.log (H : ℝ) *
        ∑ q ∈ Finset.Ico z₀ z₁, indicator (q ^ 2 ∣ H - n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hpos : 0 ≤ indicator (SquareException z₀ z₁ (H - n)) := by
        unfold indicator
        split <;> norm_num
      exact (mul_le_mul_of_nonneg_right (hΛ n hn) hpos).trans
        (mul_le_mul_of_nonneg_left (triangle_indicator H z₀ z₁ n) hlog)
    _ = Real.log (H : ℝ) * ∑ q ∈ Finset.Ico z₀ z₁,
          ∑ n ∈ Finset.Ico 1 H, indicator (q ^ 2 ∣ H - n) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ Real.log (H : ℝ) * ∑ q ∈ Finset.Ico z₀ z₁, (H : ℝ) / (q : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcount) hlog
    _ = ((H : ℝ) * Real.log H) * ∑ q ∈ Finset.Ico z₀ z₁, (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1 with q
      ring
    _ ≤ _ := by
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left
        (sum_sq_reciprocal_le z₀ z₁ hz₀) (mul_nonneg (Nat.cast_nonneg _) hlog)

theorem squareWeight_eventually_le (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z₁ : ℕ,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ a⌉₊
      (∑ n ∈ Finset.Ico 1 H,
        ArithmeticFunction.vonMangoldt n * indicator (SquareException z₀ z₁ (H - n))) ≤
          ε * ((H : ℝ) / Real.log H) := by
  have hu : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 ha).bound (show 0 < ε / 2 by linarith)
  have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ a :=
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (2 : ℝ))
  have hx : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x := eventually_ge_atTop 2
  filter_upwards [hu.eventually hlog, hu.eventually hlarge, hu.eventually hx] with k hklog hklarge hkx
  intro z₁
  dsimp
  let H : ℕ := 2 ^ k
  let z₀ : ℕ := ⌈(H : ℝ) ^ a⌉₊
  change (∑ n ∈ Finset.Ico 1 H,
    ArithmeticFunction.vonMangoldt n * indicator (SquareException z₀ z₁ (H - n))) ≤
      ε * ((H : ℝ) / Real.log H)
  change ‖Real.log (H : ℝ) ^ (2 : ℝ)‖ ≤ ε / 2 * ‖(H : ℝ) ^ a‖ at hklog
  change 2 ≤ (H : ℝ) ^ a at hklarge
  change 2 ≤ (H : ℝ) at hkx
  have hceil : (H : ℝ) ^ a ≤ (z₀ : ℝ) := Nat.le_ceil _
  have hz₀ : 2 ≤ z₀ := by exact_mod_cast hklarge.trans hceil
  have hlogpos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hzpos : 0 < (z₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ z₀ := by exact_mod_cast hz₀
    linarith
  have hsmall : Real.log (H : ℝ) ^ 2 ≤ ε * ((z₀ : ℝ) - 1) := by
    have hpowpos : 0 ≤ (H : ℝ) ^ a := by linarith
    rw [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg hpowpos] at hklog
    have hhalf : (H : ℝ) ^ a / 2 ≤ (z₀ : ℝ) - 1 := by linarith
    exact hklog.trans (by
      convert mul_le_mul_of_nonneg_left hhalf hε.le using 1; ring)
  calc
    _ ≤ (H : ℝ) * Real.log H / ((z₀ : ℝ) - 1) := squareWeight_le H z₀ z₁ hz₀
    _ = (H : ℝ) / Real.log H * (Real.log H ^ 2 / ((z₀ : ℝ) - 1)) := by
      field_simp [ne_of_gt hzpos, ne_of_gt hlogpos]
    _ ≤ (H : ℝ) / Real.log H * ε := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hzpos).2 hsmall) (by positivity)
    _ = _ := mul_comm _ _

def Band (z₀ z₁ m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)

def TripleException (z₀ z₁ m : ℕ) : Prop :=
  Rough z₀ m ∧ m.primeFactorsList.length = 3 ∧ (Band z₀ z₁ m).card = 1 ∧
    ∀ q ∈ Band z₀ z₁ m, ¬ (q ^ 2 ∣ m)

private theorem list_eq_three {α : Type*} (l : List α) (hl : l.length = 3) :
    ∃ q s t : α, l = [q, s, t] := by
  rcases l with _ | ⟨q, l⟩
  · simp at hl
  rcases l with _ | ⟨s, l⟩
  · simp at hl
  rcases l with _ | ⟨t, l⟩
  · simp at hl
  have he : l = [] := by simpa using hl
  rw [he]
  exact ⟨q, s, t, rfl⟩

theorem tripleException_sorted_factors {z₀ z₁ m : ℕ} (h : TripleException z₀ z₁ m) :
    ∃ q s t : ℕ, q.Prime ∧ s.Prime ∧ t.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧
        z₁ ≤ s ∧ s ≤ t ∧ m = q * s * t := by
  obtain ⟨⟨hm₀, hrough⟩, hlen, hcard, hsquare⟩ := h
  obtain ⟨q, s, t, hlist⟩ := list_eq_three _ hlen
  have hqL : q ∈ m.primeFactorsList := by simp [hlist]
  have hsL : s ∈ m.primeFactorsList := by simp [hlist]
  have htL : t ∈ m.primeFactorsList := by simp [hlist]
  have hq := Nat.prime_of_mem_primeFactorsList hqL
  have hs := Nat.prime_of_mem_primeFactorsList hsL
  have ht := Nat.prime_of_mem_primeFactorsList htL
  have hm : m = q * s * t := by
    simpa [hlist, mul_assoc] using (Nat.prod_primeFactorsList hm₀).symm
  have hsorted := Nat.isChain_primeFactorsList m
  rw [hlist] at hsorted
  have hqs : q ≤ s := (List.isChain_cons_cons.mp hsorted).1
  have hst : s ≤ t := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hsorted).2).1
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hrband : r ∈ Band z₀ z₁ m := by simp [hr]
  have hrbounds := (Finset.mem_filter.mp hrband).2
  have hrL := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Finset.mem_filter.mp hrband).1
  rw [hlist] at hrL
  have hqr : q ≤ r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrL
    rcases hrL with rfl | rfl | rfl
    · rfl
    · exact hqs
    · exact hqs.trans hst
  have hq₀ := hrough q hq (Nat.dvd_of_mem_primeFactorsList hqL)
  have hq₁ := hqr.trans_lt hrbounds.2
  have hqband : q ∈ Band z₀ z₁ m := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hqL, hq₀, hq₁⟩
  have hs₁ : z₁ ≤ s := by
    by_contra! hsmall
    have hsband : s ∈ Band z₀ z₁ m := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hsL, hq₀.trans hqs, hsmall⟩
    have hqr' : q = r := by simpa [hr] using hqband
    have hsr : s = r := by simpa [hr] using hsband
    have hqs' : q = s := hqr'.trans hsr.symm
    exact hsquare q hqband ⟨t, by simpa [← hqs', pow_two] using hm⟩
  exact ⟨q, s, t, hq, hs, ht, hq₀, hq₁, hs₁, hst, hm⟩

/-- A strict bound for the triple contribution suffices, with the actual square term. -/
theorem upperSieve_of_tripleBound (C : ℝ) (hC : C < 190 / 100)
    (htriple : ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (∑ n ∈ Finset.Ico 1 H,
        ArithmeticFunction.vonMangoldt n * indicator (TripleException z₀ z₁ (H - n))) ≤
          C * ((H : ℝ) / Real.log H)) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (∑ n ∈ Finset.Ico 1 H, ArithmeticFunction.vonMangoldt n *
        (indicator (TripleException z₀ z₁ (H - n)) +
          indicator (SquareException z₀ z₁ (H - n)))) ≤ 190 / 100 * ((H : ℝ) / Real.log H) := by
  have hsquare := squareWeight_eventually_le (63 / 500) (190 / 100 - C)
    (by norm_num) (sub_pos.mpr hC)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htriple.and hsquare)
  refine ⟨max 64 K₀, le_max_left _ _, ?_⟩
  intro k hk
  let H : ℕ := 2 ^ k
  let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
  let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
  obtain ⟨ht, hs⟩ := hK₀ k ((le_max_right _ _).trans hk)
  change (∑ n ∈ Finset.Ico 1 H, ArithmeticFunction.vonMangoldt n *
    (indicator (TripleException z₀ z₁ (H - n)) +
      indicator (SquareException z₀ z₁ (H - n)))) ≤ 190 / 100 * ((H : ℝ) / Real.log H)
  simp only [mul_add, Finset.sum_add_distrib]
  calc
    _ ≤ C * ((H : ℝ) / Real.log H) + (190 / 100 - C) * ((H : ℝ) / Real.log H) :=
      (add_le_add) ht (hs z₁)
    _ = _ := by ring

end Dyadic2k.P3star
end

section
/-! Reduction of the frozen P3* statement to the prime count on its exact carrier. -/

open scoped BigOperators
open Filter

namespace Dyadic2k.P3star

noncomputable def tripleCarrier (H z₀ z₁ : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico 1 H).filter (fun n => TripleException z₀ z₁ (H - n))

theorem weightedTriple_eq_sum_carrier (H z₀ z₁ : ℕ) :
    (∑ n ∈ Finset.Ico 1 H,
      ArithmeticFunction.vonMangoldt n * indicator (TripleException z₀ z₁ (H - n))) =
        ∑ n ∈ tripleCarrier H z₀ z₁, ArithmeticFunction.vonMangoldt n := by
  classical
  unfold tripleCarrier
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : TripleException z₀ z₁ (H - n) <;> simp [indicator, hn]

theorem weightedTriple_eventually_le_of_primeCount (C ε : ℝ) (hε : 0 < ε)
    (hcount : ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (((tripleCarrier H z₀ z₁).filter Nat.Prime).card : ℝ) ≤
        C * ((H : ℝ) / Real.log H ^ 2)) :
    ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (∑ n ∈ Finset.Ico 1 H,
        ArithmeticFunction.vonMangoldt n * indicator (TripleException z₀ z₁ (H - n))) ≤
          (C + ε) * ((H : ℝ) / Real.log H) := by
  classical
  filter_upwards [hcount, properPowerError_eventually_le ε hε,
    eventually_ge_atTop (1 : ℕ)] with k hk herr hk₁
  let H : ℕ := 2 ^ k
  let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
  let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let A := tripleCarrier H z₀ z₁
  change ((A.filter Nat.Prime).card : ℝ) ≤ C * ((H : ℝ) / Real.log H ^ 2) at hk
  change _ ≤ (C + ε) * ((H : ℝ) / Real.log H)
  have hA : A ⊆ Finset.Ico 1 H := Finset.filter_subset _ _
  have hlog : 0 < Real.log (H : ℝ) := Real.log_pos (by
    exact_mod_cast (show 1 < H from one_lt_pow₀ (by norm_num) (by omega)))
  rw [weightedTriple_eq_sum_carrier]
  calc
    _ ≤ (((A.filter Nat.Prime).card : ℝ) + ((H.sqrt * Nat.log 2 H : ℕ) : ℝ)) * Real.log H :=
      sum_vonMangoldt_le_primeCount_add_powerError A hA
    _ ≤ (C * ((H : ℝ) / Real.log H ^ 2) + ((H.sqrt * Nat.log 2 H : ℕ) : ℝ)) * Real.log H :=
      mul_le_mul_of_nonneg_right (add_le_add hk le_rfl) hlog.le
    _ = C * ((H : ℝ) / Real.log H) + ((H.sqrt * Nat.log 2 H : ℕ) : ℝ) * Real.log H := by
      field_simp [ne_of_gt hlog]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl herr

/-- The outstanding prime-count estimate on the exact triple carrier implies the frozen
statement, including prime powers, the entire square exception, and the threshold 64. -/
theorem frozen_p3star_of_primeCount (C : ℝ) (hC : C < 190 / 100)
    (hcount : ∀ᶠ k : ℕ in atTop,
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      (((tripleCarrier H z₀ z₁).filter Nat.Prime).card : ℝ) ≤
        C * ((H : ℝ) / Real.log H ^ 2)) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      let H : ℕ := 2 ^ k
      let z₀ : ℕ := ⌈(H : ℝ) ^ (63 / 500 : ℝ)⌉₊
      let z₁ : ℕ := ⌈(H : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let rough := fun m : ℕ => m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₀ ≤ p
      let band := fun m : ℕ => m.primeFactors.filter (fun q => z₀ ≤ q ∧ q < z₁)
      let triple := fun m : ℕ => rough m ∧ m.primeFactorsList.length = 3 ∧ (band m).card = 1 ∧
        ∀ q ∈ band m, ¬ (q ^ 2 ∣ m)
      let square := fun m : ℕ => rough m ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q ^ 2 ∣ m
      let ind := fun P : Prop => @ite ℝ P (Classical.propDecidable P) 1 0
      (Finset.Ico 1 H).sum (fun n => ArithmeticFunction.vonMangoldt n *
        (ind (triple (H - n)) + ind (square (H - n)))) ≤ 190 / 100 * ((H : ℝ) / Real.log H) := by
  let ε : ℝ := (190 / 100 - C) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hCε : C + ε < 190 / 100 := by dsimp [ε]; linarith
  exact upperSieve_of_tripleBound (C + ε) hCε (weightedTriple_eventually_le_of_primeCount C ε hε hcount)

end Dyadic2k.P3star
end

section
/-! Cover the exact triple exception by a finite collection of prime boxes. -/

open scoped BigOperators

namespace Dyadic2k.P3star

noncomputable def primeBoxGaps (H : ℕ) (U V W : Finset ℕ) : Finset ℕ :=
  (((U ×ˢ (V ×ˢ W)).image (boxGap H)).filter Nat.Prime)

theorem prime_count_le_sum_boxGapCounts {ι : Type*} (I : Finset ι)
    (U V W : ι → Finset ℕ) (H z₀ z₁ : ℕ)
    (hcover : ∀ q s t : ℕ, q.Prime → s.Prime → t.Prime →
      z₀ ≤ q → q < z₁ → z₁ ≤ s → s ≤ t → q * s * t < H →
      ∃ i ∈ I, q ∈ U i ∧ s ∈ V i ∧ t ∈ W i) :
    ((tripleCarrier H z₀ z₁).filter Nat.Prime).card ≤
      ∑ i ∈ I, primeBoxGapCount H (U i) (V i) (W i) := by
  classical
  let G i := primeBoxGaps H (U i) (V i) (W i)
  have hsub : (tripleCarrier H z₀ z₁).filter Nat.Prime ⊆ I.biUnion G := by
    intro n hn
    obtain ⟨hnA, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnI, hnT⟩ := Finset.mem_filter.mp hnA
    obtain ⟨q, s, t, hq, hs, ht, hq₀, hq₁, hs₁, hst, hm⟩ := tripleException_sorted_factors hnT
    have hn₀ := (Finset.mem_Ico.mp hnI).1
    have hn₁ := (Finset.mem_Ico.mp hnI).2
    have hmH : q * s * t < H := by omega
    obtain ⟨i, hi, hqi, hsi, hti⟩ := hcover q s t hq hs ht hq₀ hq₁ hs₁ hst hmH
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨?_, hnP⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨(q, s, t), Finset.mem_product.mpr ⟨hqi, Finset.mem_product.mpr ⟨hsi, hti⟩⟩, ?_⟩
    change (if q * s * t ≤ H then H - q * s * t else q * s * t - H) = n
    rw [ite_eq_left hmH.le, ← hm]
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

end Dyadic2k.P3star
end

section
/-! Subdivide each dyadic interval into bins of relative width at most `2⁻ˢ`. -/

open scoped BigOperators

namespace Dyadic2k.P3star

def dyadicBins (s k : ℕ) : Finset (ℕ × ℕ) := Finset.Ico s k ×ˢ Finset.range (2 ^ s)

def binStep (s : ℕ) (i : ℕ × ℕ) : ℕ := 2 ^ (i.1 - s)

def binStart (s : ℕ) (i : ℕ × ℕ) : ℕ := 2 ^ i.1 + i.2 * binStep s i

def binEnd (s : ℕ) (i : ℕ × ℕ) : ℕ := binStart s i + binStep s i - 1

def binPrimes (s : ℕ) (i : ℕ × ℕ) : Finset ℕ := primeInterval (binStart s i - 1) (binEnd s i)

theorem bin_bounds {s k : ℕ} {i : ℕ × ℕ} (hi : i ∈ dyadicBins s k) :
    2 ^ s ≤ binStart s i ∧ binStart s i ≤ binEnd s i ∧ binEnd s i < 2 ^ k := by
  have hji := Finset.mem_Ico.mp (Finset.mem_product.mp hi).1
  have hji' := Finset.mem_range.mp (Finset.mem_product.mp hi).2
  have hstep : 1 ≤ binStep s i := Nat.succ_le_of_lt (by unfold binStep; positivity)
  have hproduct : 2 ^ s * binStep s i = 2 ^ i.1 := by
    rw [binStep, ← pow_add, Nat.add_sub_of_le hji.1]
  refine ⟨(Nat.pow_le_pow_right (by decide) hji.1).trans (Nat.le_add_right ..), ?_, ?_⟩
  · unfold binEnd
    omega
  · have hprod := Nat.mul_le_mul_right (binStep s i) (Nat.succ_le_of_lt hji')
    rw [hproduct, Nat.succ_mul] at hprod
    have houter : (2 : ℕ) ^ (i.1 + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) hji.2
    rw [pow_succ, Nat.mul_two] at houter
    unfold binEnd binStart
    omega

theorem bin_exists {s k p : ℕ} (hs : 2 ^ s ≤ p) (hk : p < 2 ^ k) :
    ∃ i ∈ dyadicBins s k, binStart s i ≤ p ∧ p ≤ binEnd s i := by
  let j := Nat.log 2 p
  have hp : 0 < p := (by positivity : 0 < (2 : ℕ) ^ s).trans_le hs
  have hj₀ : s ≤ j := Nat.le_log_of_pow_le (by decide) hs
  have hja : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp.ne'
  have hjb : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hj₁ : j < k := by
    by_contra! hj
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) hj).trans hja)) hk
  let m : ℕ := 2 ^ (j - s)
  have hm : 0 < m := by dsimp [m]; positivity
  let b := (p - 2 ^ j) / m
  have hproduct : 2 ^ s * m = 2 ^ j := by rw [show m = 2 ^ (j - s) from rfl, ← pow_add, Nat.add_sub_of_le hj₀]
  have hb : b < 2 ^ s := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [hproduct]
    rw [pow_succ, Nat.mul_two] at hjb
    omega
  have hleft := Nat.div_mul_le_self (p - 2 ^ j) m
  have hright := Nat.lt_mul_div_succ (p - 2 ^ j) hm
  refine ⟨(j, b), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hj₀, hj₁⟩, Finset.mem_range.mpr hb⟩, ?_⟩
  change 2 ^ j + b * m ≤ p ∧ p ≤ 2 ^ j + b * m + m - 1
  change b * m ≤ p - 2 ^ j at hleft
  change p - 2 ^ j < m * (b + 1) at hright
  rw [Nat.mul_succ, Nat.mul_comm m b] at hright
  omega

theorem binEnd_le_mul {s : ℕ} {i : ℕ × ℕ} (hi : s ≤ i.1) {p : ℕ}
    (hp : binStart s i ≤ p) :
    (binEnd s i : ℝ) ≤ (1 + ((2 : ℝ) ^ s)⁻¹) * p := by
  have hproduct : 2 ^ s * binStep s i = 2 ^ i.1 := by
    rw [binStep, ← pow_add, Nat.add_sub_of_le hi]
  have hstart : 2 ^ i.1 ≤ p := (Nat.le_add_right ..).trans hp
  have hnum : (2 : ℝ) ^ s * (binStep s i : ℝ) ≤ p := by
    exact_mod_cast (show 2 ^ s * binStep s i ≤ p by rw [hproduct]; exact hstart)
  have hstep : (binStep s i : ℝ) ≤ ((2 : ℝ) ^ s)⁻¹ * p := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ s)).2 (by simpa [mul_comm] using hnum)
  have hend : binEnd s i ≤ p + binStep s i := by
    unfold binEnd
    omega
  have hreal : (binEnd s i : ℝ) ≤ (p : ℝ) + binStep s i := by exact_mod_cast hend
  linarith

private abbrev BinIndex := ℕ × ℕ

noncomputable def admissibleDyadicBoxes (s k z₀ z₁ : ℕ) : Finset (BinIndex × BinIndex × BinIndex) :=
  open Classical in
  let B := dyadicBins s k
  (B ×ˢ (B ×ˢ B)).filter fun i =>
    ∃ q ∈ binPrimes s i.1, ∃ u ∈ binPrimes s i.2.1, ∃ v ∈ binPrimes s i.2.2,
      z₀ ≤ q ∧ q < z₁ ∧ z₁ ≤ u ∧ u ≤ v ∧ q * u * v < 2 ^ k

theorem card_admissibleDyadicBoxes_le (s k z₀ z₁ : ℕ) :
    (admissibleDyadicBoxes s k z₀ z₁).card ≤ (k * 2 ^ s) ^ 3 := by
  let B := dyadicBins s k
  have hB : B.card ≤ k * 2 ^ s := by
    simpa only [B, dyadicBins, Finset.card_product, Nat.card_Ico, Finset.card_range] using
      Nat.mul_le_mul_right (2 ^ s) (Nat.sub_le k s)
  calc
    _ ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_filter_le _ _
    _ = B.card ^ 3 := by simp [pow_succ, mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_left hB _

private theorem mem_binPrimes {s : ℕ} {i : BinIndex} {p : ℕ} (hp : p.Prime)
    (h₁ : binStart s i ≤ p) (h₂ : p ≤ binEnd s i) : p ∈ binPrimes s i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, h₂⟩, hp⟩
  have hs : 0 < binStart s i := by unfold binStart; positivity
  omega

theorem prime_count_le_sum_dyadic_box_counts {s k z₀ z₁ : ℕ} (hz : 2 ^ s ≤ z₀) :
    ((tripleCarrier (2 ^ k) z₀ z₁).filter Nat.Prime).card ≤
      ∑ i ∈ admissibleDyadicBoxes s k z₀ z₁,
        primeBoxGapCount (2 ^ k) (binPrimes s i.1) (binPrimes s i.2.1) (binPrimes s i.2.2) := by
  apply prime_count_le_sum_boxGapCounts
  intro q u v hq hu hv hq₀ hq₁ hu₁ huv hp
  have hvk : v < 2 ^ k :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hq.pos hu.pos) hv.pos) (dvd_mul_left v (q * u))).trans_lt hp
  obtain ⟨i, hi, hqi₁, hqi₂⟩ := bin_exists (hz.trans hq₀) ((hq₁.le.trans hu₁).trans_lt (huv.trans_lt hvk))
  obtain ⟨j, hj, huj₁, huj₂⟩ := bin_exists (((hz.trans hq₀).trans hq₁.le).trans hu₁) (huv.trans_lt hvk)
  obtain ⟨l, hl, hvl₁, hvl₂⟩ := bin_exists ((((hz.trans hq₀).trans hq₁.le).trans hu₁).trans huv) hvk
  have hqi := mem_binPrimes hq hqi₁ hqi₂
  have huj := mem_binPrimes hu huj₁ huj₂
  have hvl := mem_binPrimes hv hvl₁ hvl₂
  refine ⟨(i, j, l), ?_, hqi, huj, hvl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, Finset.mem_product.mpr ⟨hj, hl⟩⟩,
    q, hqi, u, huj, v, hvl, hq₀, hq₁, hu₁, huv, hp⟩

theorem admissibleDyadicBoxes_endProduct_le {s k z₀ z₁ : ℕ} {i : BinIndex × BinIndex × BinIndex}
    (hi : i ∈ admissibleDyadicBoxes s k z₀ z₁) :
    (binEnd s i.1 : ℝ) * binEnd s i.2.1 * binEnd s i.2.2 ≤
      (1 + ((2 : ℝ) ^ s)⁻¹) ^ 3 * ((2 ^ k : ℕ) : ℝ) := by
  obtain ⟨hiI, q, hqi, u, hui, v, hvi, _, _, _, _, hprod⟩ := Finset.mem_filter.mp hi
  obtain ⟨ha, hbc⟩ := Finset.mem_product.mp hiI
  obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
  have start_le {p : ℕ} {j : BinIndex} (h : p ∈ binPrimes s j) : binStart s j ≤ p := by
    have hp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).1
    omega
  have bound {p : ℕ} {j : BinIndex} (hj : j ∈ dyadicBins s k) (hp : p ∈ binPrimes s j) :=
    binEnd_le_mul (Finset.mem_Ico.mp (Finset.mem_product.mp hj).1).1 (start_le hp)
  let r := 1 + ((2 : ℝ) ^ s)⁻¹
  calc
    _ ≤ (r * q) * (r * u) * (r * v) :=
      mul_le_mul (mul_le_mul (bound ha hqi) (bound hb hui) (by positivity) (by dsimp [r]; positivity))
        (bound hc hvi) (by positivity) (by dsimp [r]; positivity)
    _ = r ^ 3 * ((q * u * v : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hprod.le) (by dsimp [r]; positivity)

end Dyadic2k.P3star
end

section
noncomputable section

namespace Goldbach.Dyadic2k.P3star

private theorem reciprocal_totient_le_divisor_card {n : ℕ} (hn : 0 < n) :
    1 / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) / (n : ℝ) := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have h : n ≤ n.divisors.card * n.totient := calc
    n = n.divisors.sum Nat.totient := (Nat.sum_totient n).symm
    _ ≤ n.divisors.sum (fun _ => n.totient) := Finset.sum_le_sum (fun d hd =>
      Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = _ := by simp
  rw [div_le_div_iff₀ (by exact_mod_cast hφ) (by exact_mod_cast hn), one_mul]
  exact_mod_cast h

private theorem sum_reciprocal_totient_le_harmonic_sq (R : ℕ) :
    (∑ n ∈ Finset.Icc 1 R, 1 / (n.totient : ℝ)) ≤ (harmonic R : ℝ) ^ 2 := by
  let S := Finset.Icc 1 R
  let source : Finset (Σ _ : ℕ, ℕ) := S.sigma Nat.divisors
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmaps : ∀ p ∈ source, f p ∈ S.product S := by
    rintro ⟨n, d⟩ hp
    obtain ⟨hn, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hn₀, hnR⟩ := Finset.mem_Icc.mp hn
    have hnd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd₀ := Nat.pos_of_mem_divisors hd
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hnd
    have hnpos : 0 < n := hn₀
    have hq₀ : 0 < n / d := Nat.pos_of_ne_zero (fun h => hnpos.ne' (by simpa [h] using hprod.symm))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd₀, (Nat.le_of_dvd hn₀ hnd).trans hnR⟩,
        Finset.mem_Icc.mpr ⟨hq₀, (Nat.div_le_self _ _).trans hnR⟩⟩
  have hdec (p : Σ _ : ℕ, ℕ) (hp : p ∈ source) : (f p).1 * (f p).2 = p.1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn f ↑source := by
    rintro ⟨n, d⟩ hp ⟨m, e⟩ hq heq
    have hnm : n = m := (hdec ⟨n, d⟩ hp).symm.trans
      ((congrArg (fun q : ℕ × ℕ => q.1 * q.2) heq).trans (hdec ⟨m, e⟩ hq))
    have hde : d = e := congrArg Prod.fst heq
    subst m
    subst e
    rfl
  have hsum : (∑ n ∈ S, 1 / (n : ℝ)) = (harmonic R : ℝ) := by
    simp only [S, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  change (∑ n ∈ S, 1 / (n.totient : ℝ)) ≤ _
  calc
    _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) / (n : ℝ) := Finset.sum_le_sum (fun n hn =>
      reciprocal_totient_le_divisor_card (Finset.mem_Icc.mp hn).1)
    _ = ∑ n ∈ S, ∑ _d ∈ n.divisors, 1 / (n : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
    _ = ∑ p ∈ source, 1 / (p.1 : ℝ) := by rw [Finset.sum_sigma']
    _ ≤ ∑ p ∈ S.product S, (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) := by
      refine Finset.sum_le_sum_of_injOn f hinj (Finset.image_subset_iff.mpr hmaps)
        (fun p hp => ?_) (fun p _ _ => by positivity)
      change 1 / (p.1 : ℝ) ≤ (1 / ((f p).1 : ℝ)) * (1 / ((f p).2 : ℝ))
      rw [div_mul_div_comm, one_mul, ← Nat.cast_mul, hdec p hp]
    _ = ∑ a ∈ S, ∑ b ∈ S, (1 / (a : ℝ)) * (1 / (b : ℝ)) := Finset.sum_product S S _
    _ = _ := by rw [← Finset.sum_mul_sum, hsum, sq]

private def gcdFactors (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let g := p.1.gcd p.2
  (g, p.1 / g, p.2 / g)

private theorem gcdFactors_decode (p : ℕ × ℕ) :
    ((gcdFactors p).1 * (gcdFactors p).2.1, (gcdFactors p).1 * (gcdFactors p).2.2) = p := by
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _))

private theorem lcm_eq_gcdFactors (p : ℕ × ℕ) (hu : 0 < p.1) :
    p.1.lcm p.2 = (gcdFactors p).1 * (gcdFactors p).2.1 * (gcdFactors p).2.2 := by
  let g := p.1.gcd p.2
  let a := p.1 / g
  let b := p.2 / g
  have hga : g * a = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change p.1.lcm p.2 = g * a * b
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left p.2 hu)
  calc
    g * (p.1.lcm p.2) = p.1 * p.2 := Nat.gcd_mul_lcm _ _
    _ = (g * a) * (g * b) := by rw [hga, hgb]
    _ = g * (g * a * b) := by ac_rfl

/-- The inverse-totient budget for a pair of sieve moduli up to `R`. -/
theorem sum_inverse_totient_lcm_le (R : ℕ) :
    (∑ u ∈ Finset.Icc 1 R, ∑ v ∈ Finset.Icc 1 R, ((u.lcm v).totient : ℝ)⁻¹) ≤
      (1 + Real.log (R : ℝ)) ^ 6 := by
  simp only [← one_div]
  let S := Finset.Icc 1 R
  let f (n : ℕ) : ℝ := 1 / (n.totient : ℝ)
  have hmem : ∀ p ∈ S.product S, gcdFactors p ∈ S.product (S.product S) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    obtain ⟨hu₀, huR⟩ := Finset.mem_Icc.mp hu
    obtain ⟨hv₀, hvR⟩ := Finset.mem_Icc.mp hv
    let g := u.gcd v
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu₀
    have hga : g * (u / g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgb : g * (v / g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have huPos : 0 < u := hu₀
    have hvPos : 0 < v := hv₀
    have ha : 0 < u / g := Nat.pos_of_ne_zero (fun h => huPos.ne' (by simpa [h] using hga.symm))
    have hb : 0 < v / g := Nat.pos_of_ne_zero (fun h => hvPos.ne' (by simpa [h] using hgb.symm))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hg, (Nat.le_of_dvd hu₀ (Nat.gcd_dvd_left _ _)).trans huR⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, (Nat.div_le_self _ _).trans huR⟩,
          Finset.mem_Icc.mpr ⟨hb, (Nat.div_le_self _ _).trans hvR⟩⟩⟩
  have hinj : Set.InjOn gcdFactors ↑(S.product S) := by
    intro p _ q _ h
    have heq := congrArg (fun p : ℕ × ℕ × ℕ => (p.1 * p.2.1, p.1 * p.2.2)) h
    simpa only [gcdFactors_decode] using heq
  have hpoint (p : ℕ × ℕ) (hp : p ∈ S.product S) :
      f (p.1.lcm p.2) ≤ f (gcdFactors p).1 * f (gcdFactors p).2.1 * f (gcdFactors p).2.2 := by
    obtain ⟨hu, _⟩ := Finset.mem_product.mp hp
    obtain ⟨hg, hab⟩ := Finset.mem_product.mp (hmem p hp)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    let g := (gcdFactors p).1
    let a := (gcdFactors p).2.1
    let b := (gcdFactors p).2.2
    have hmul : (g.totient : ℝ) * a.totient * b.totient ≤ (p.1.lcm p.2).totient := by
      rw [lcm_eq_gcdFactors p (Finset.mem_Icc.mp hu).1]
      change (g.totient : ℝ) * a.totient * b.totient ≤ (g * a * b).totient
      exact_mod_cast (Nat.mul_le_mul_right b.totient (Nat.totient_super_multiplicative g a)).trans
        (Nat.totient_super_multiplicative (g * a) b)
    have hgφ : 0 < (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hg).1
    have haφ : 0 < (a.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp ha).1
    have hbφ : 0 < (b.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hb).1
    have hpos := mul_pos (mul_pos hgφ haφ) hbφ
    dsimp only [f]
    rw [div_mul_div_comm, one_mul, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le hpos hmul
  change (∑ u ∈ S, ∑ v ∈ S, f (u.lcm v)) ≤ _
  calc
    _ = ∑ p ∈ S.product S, f (p.1.lcm p.2) := (Finset.sum_product S S _).symm
    _ ≤ ∑ p ∈ S.product (S.product S), f p.1 * f p.2.1 * f p.2.2 :=
      Finset.sum_le_sum_of_injOn gcdFactors hinj (Finset.image_subset_iff.mpr hmem)
        hpoint (fun _ _ _ => by positivity)
    _ = ∑ u ∈ S, ∑ p ∈ S.product S, f u * f p.1 * f p.2 := Finset.sum_product S (S.product S) _
    _ = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u * f v * f w := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_product S S _
    _ = (∑ n ∈ S, f n) ^ 3 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ ((harmonic R : ℝ) ^ 2) ^ 3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity))
        (sum_reciprocal_totient_le_harmonic_sq R) 3
    _ = (harmonic R : ℝ) ^ 6 := by ring
    _ ≤ _ := by
      have hH : 0 ≤ (harmonic R : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      exact pow_le_pow_left₀ hH (harmonic_le_one_add_log R) 6

end Goldbach.Dyadic2k.P3star
end

