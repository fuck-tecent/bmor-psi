import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiVojtaWittIntegralSpecialization.Transcendence_Exponential_Probe_Primes

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.ABC.Witt

open Filter NumberField Polynomial

private theorem polynomial_large_prime (F : ℤ[X]) (hm : F.Monic) (hd : 0 < F.natDegree)
    (B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ t : ℤ, (p : ℤ) ∣ F.eval t := by
  obtain ⟨d, k, m, _, hm_inj, hm_data⟩ :=
    OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument.values F hm hd
  let c := m 0
  let n := c * B.factorial
  have hc : 0 < c := (hm_data 0).1
  have hn : n ≠ 0 := (mul_pos hc (Nat.factorial_pos B)).ne'
  have hdiff := sub_dvd_eval_sub ((n + k : ℕ) : ℤ) (k : ℤ) F
  have hk : (c : ℤ) = F.eval (k : ℤ) := by simpa [c] using (hm_data 0).2.2
  rw [← (hm_data n).2.2, ← hk, Nat.cast_add, add_sub_cancel_right] at hdiff
  obtain ⟨q, hq⟩ := hdiff
  have hq' : (m n : ℤ) = (c : ℤ) * (1 + (B.factorial : ℤ) * q) := by
    rw [show (n : ℤ) = (c : ℤ) * (B.factorial : ℤ) by simp [n]] at hq
    linarith only [hq, show (c : ℤ) * (1 + (B.factorial : ℤ) * q) =
      (c : ℤ) + ((c : ℤ) * (B.factorial : ℤ)) * q by ring]
  obtain ⟨a, ha⟩ : c ∣ m n := Int.natCast_dvd_natCast.mp ⟨_, hq'⟩
  have ha1 : a ≠ 1 := by
    intro h
    exact hn (hm_inj (by rw [ha, h, mul_one]))
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
  have ha' : (a : ℤ) = 1 + (B.factorial : ℤ) * q := by
    have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
    apply mul_left_cancel₀ hc'
    exact (show (c : ℤ) * (a : ℤ) = (m n : ℤ) by exact_mod_cast ha.symm).trans hq'
  have hbig : B < p := by
    by_contra! h
    have hpq : (p : ℤ) ∣ (B.factorial : ℤ) * q :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos h)) _
    have hsub : (a : ℤ) - (B.factorial : ℤ) * q = 1 := by linarith only [ha']
    have hdiv : (p : ℤ) ∣ (1 : ℤ) := by
      rw [← hsub]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hpa) hpq
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from hdiv))
  refine ⟨p, hp, hbig, ((n + k : ℕ) : ℤ), ?_⟩
  rw [← (hm_data n).2.2]
  exact Int.natCast_dvd_natCast.mpr (ha ▸ dvd_mul_of_dvd_right hpa c)

theorem frequently_integral_witt (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (𝓞 K →+* W p s (ZMod p)) := by
  obtain ⟨F, B, hm, hd, support⟩ :=
    OAI.NumberTheory.Transcendence.Exponential.Probe.PrimeArgument.support K
  refine frequently_atTop.mpr fun b => ?_
  obtain ⟨p, hp, hpbig, t, ht⟩ := polynomial_large_prime F hm hd (max B b)
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ⟩ := support p ((le_max_left B b).trans_lt hpbig) t ht
  let f := φ.comp (algebraMap (𝓞 K) K)
  have hf (x : 𝓞 K) : f x ∈ PadicInt.subring p := by
    change ‖f x‖ ≤ 1
    have hx : IsIntegral ℤ (f x) := (RingOfIntegers.isIntegral x).map f.toIntAlgHom
    exact (Valuation.integer.integers NormedField.valuation).isIntegral_iff_v_le_one.mp hx.tower_top
  let red := (WittVector.fromPadicInt p).comp (f.codRestrict (PadicInt.subring p) hf)
  exact ⟨p, ((le_max_right B b).trans_lt hpbig).le, inferInstance, ⟨W.ofFull.comp red⟩⟩

end OAI.NumberTheory.ABC.Witt
