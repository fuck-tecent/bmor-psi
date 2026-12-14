import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchResidue.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# A reduced residue class for the switched box

The character sums and their normalization come from logtrusoul's
Dyadic2kLitP3starUpperSieveGrh.Proof1 at 8332c4292 (Apache-2.0).
The two congruences select one unit modulo 30d. For a box whose primes
are at least t and a modulus less than t² there is at most one excluded
prime per side. If it occurs then the totient is at least half of t.
-/

noncomputable section
namespace HBFixedSieve.Switch
open Dyadic2k.P3star

lemma residue {d : ℕ} (hc : d.Coprime 30) :
    ∃ r : ZMod (30 * d), IsUnit r ∧
      ∀ n : ℕ, r = (n : ZMod (30 * d)) ↔ n % 30 = 13 ∧ d ∣ 4 * n + 1 := by
  have h2 : Nat.Coprime 2 d := hc.symm.of_dvd_left (by decide)
  have h4 : IsUnit (4 : ZMod d) := by
    simpa using (ZMod.isUnit_iff_coprime 4 d).mpr (by simpa using h2.pow_left 2)
  have hi : IsUnit ((4 : ZMod d)⁻¹) :=
    IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h4)
  have h13 : IsUnit (13 : ZMod 30) := by
    simpa using (ZMod.isUnit_iff_coprime 13 30).mpr (by decide)
  let e := ZMod.chineseRemainder hc.symm
  refine ⟨e.symm (13, -(4 : ZMod d)⁻¹), IsUnit.map e.symm
    (Prod.isUnit_iff.mpr ⟨h13, hi.neg⟩), fun n => ?_⟩
  rw [← e.injective.eq_iff, e.apply_symm_apply, map_natCast, Prod.ext_iff,
    Prod.fst_natCast, Prod.snd_natCast]
  apply and_congr
  · change ((13 : ℕ) : ZMod 30) = (n : ZMod 30) ↔ _
    rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    rfl
  · rw [← h4.mul_right_inj, mul_neg, ZMod.mul_inv_of_unit _ h4,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    exact eq_comm.trans (eq_neg_iff_add_eq_zero)

lemma residue_count {d : ℕ} {r : ZMod (30 * d)}
    (hr : ∀ n : ℕ, r = (n : ZMod (30 * d)) ↔ n % 30 = 13 ∧ d ∣ 4 * n + 1)
    (U V W : Finset ℕ) :
    boxClassMass r U V W =
      (((U ×ˢ (V ×ˢ W)).filter (fun t => switchProd t % 30 = 13 ∧
        d ∣ 4 * switchProd t + 1)).card : ℂ) := by
  classical
  rw [← Finset.sum_boole, Finset.sum_product]
  unfold boxClassMass
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  exact if_congr (hr (u * v * w)) rfl rfl

private def reduced (q : ℕ) (U : Finset ℕ) : ℝ :=
  ((U.filter (fun p => p.Coprime q)).card : ℝ)

private lemma cast_reduced (q : ℕ) (U : Finset ℕ) :
    boxTwist (1 : DirichletCharacter ℂ q) U = (reduced q U : ℂ) := by
  classical
  rw [boxTwist_one, reduced, Complex.ofReal_natCast]
  congr 2
  ext p
  simp only [Finset.mem_filter, ZMod.isUnit_iff_coprime]

private lemma reduced_bounds {q : ℕ} (U : Finset ℕ) :
    0 ≤ reduced q U ∧ reduced q U ≤ U.card := by
  unfold reduced
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_filter_le _ _)⟩

private lemma missing_prime {t : ℝ} {q : ℕ} (ht : 0 < t) (hq : 0 < q) (hqt : (q : ℝ) < t ^ 2)
    (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime ∧ t ≤ p) :
    ((U.card : ℝ) - reduced q U) * t ≤ 2 * (q.totient : ℝ) := by
  let S := U.filter (fun p => ¬p.Coprime q)
  have hmem : ∀ p ∈ S, p.Prime ∧ t ≤ p ∧ p ∣ q := by
    intro p hp
    obtain ⟨hpU, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, htp⟩ := hU p hpU
    exact ⟨hpp, htp, by simpa only [hpp.coprime_iff_not_dvd, not_not] using hbad⟩
  have hcard : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp r hr => ?_
    by_contra hne
    obtain ⟨hpp, htp, hpq⟩ := hmem p hp
    obtain ⟨hrp, htr, hrq⟩ := hmem r hr
    have hdiv := ((Nat.coprime_primes hpp hrp).mpr hne).mul_dvd_of_dvd_of_dvd hpq hrq
    refine hqt.not_ge ?_
    calc t ^ 2 = t * t := sq t
      _ ≤ (p : ℝ) * r := mul_le_mul htp htr ht.le (Nat.cast_nonneg _)
      _ ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq hdiv
  have hsplit : (U.card : ℝ) - reduced q U = (S.card : ℝ) := by
    rw [sub_eq_iff_eq_add', reduced]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := U)
      (fun p => p.Coprime q)).symm
  rw [hsplit]
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp⟩ := hs
    obtain ⟨hpp, htp, hpq⟩ := hmem p hp
    have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd hpq)
    rw [Nat.totient_prime hpp] at hφ
    have hpbound : p ≤ 2 * q.totient := by have := hpp.two_le; omega
    calc (S.card : ℝ) * t ≤ 1 * t := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht.le
      _ = t := one_mul _
      _ ≤ p := htp
      _ ≤ 2 * (q.totient : ℝ) := by exact_mod_cast hpbound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

private lemma edge_loss {t u u' v w P : ℝ} (ht : 0 < t) (hP : 0 ≤ P)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : (u - u') * t ≤ 2 * P)
    (hvw : t * (v * w) ≤ 2 * t ^ 4) :
    (u - u') * (v * w) ≤ 4 * P * t ^ 2 := by
  apply (mul_le_mul_iff_left₀ (show 0 < t ^ 2 by positivity)).mp
  calc (u - u') * (v * w) * t ^ 2 = ((u - u') * t) * (t * (v * w)) := by ring
    _ ≤ 2 * P * (2 * t ^ 4) := mul_le_mul hu hvw (by positivity) (by positivity)
    _ = 4 * P * t ^ 2 * t ^ 2 := by ring

private lemma three_losses {t P x y z u v w : ℝ} (ht : 0 < t) (hP : 0 ≤ P)
    (hu : 0 ≤ u ∧ u ≤ x) (hv : 0 ≤ v ∧ v ≤ y) (hw : 0 ≤ w ∧ w ≤ z)
    (hx : (x - u) * t ≤ 2 * P) (hy : (y - v) * t ≤ 2 * P) (hz : (z - w) * t ≤ 2 * P)
    (hyz : t * (y * z) ≤ 2 * t ^ 4) (hxz : t * (x * z) ≤ 2 * t ^ 4)
    (hxy : t * (x * y) ≤ 2 * t ^ 4) :
    |u * v * w - x * y * z| ≤ 12 * P * t ^ 2 := by
  have hx0 := hu.1.trans hu.2
  have hy0 := hv.1.trans hv.2
  have hz0 := hw.1.trans hw.2
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul (mul_le_mul hu.2 hv.2 hv.1 hx0) hw.2 hw.1 (mul_nonneg hx0 hy0)))]
  have h₁ := edge_loss ht hP hy0 hz0 hx hyz
  have h₂ := edge_loss ht hP hu.1 hz0 hy
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.2 hz0) ht.le).trans hxz)
  have h₃ := edge_loss ht hP hu.1 hv.1 hz
    ((mul_le_mul_of_nonneg_left (mul_le_mul hu.2 hv.2 hv.1 hx0) ht.le).trans hxy)
  linarith only [h₁, h₂, h₃]

/-- The principal character may omit a prime dividing the modulus.
Allow the full cardinality in the main term and bound this discrepancy. -/
lemma principal_loss {t : ℝ} {q : ℕ} {r : ZMod q} (ht : 0 < t) (hq : 0 < q)
    (hqt : (q : ℝ) < t ^ 2) (hr : IsUnit r)
    (U V W : Finset ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ t ≤ p) (hV : ∀ p ∈ V, p.Prime ∧ t ≤ p)
    (hW : ∀ p ∈ W, p.Prime ∧ t ≤ p)
    (hVW : t * ((V.card : ℝ) * W.card) ≤ 2 * t ^ 4)
    (hUW : t * ((U.card : ℝ) * W.card) ≤ 2 * t ^ 4)
    (hUV : t * ((U.card : ℝ) * V.card) ≤ 2 * t ^ 4) :
    ‖threeFactorTerm r U V W 1 / (q.totient : ℂ) -
        (U.card : ℂ) * V.card * W.card / (q.totient : ℂ)‖ ≤ 12 * t ^ 2 := by
  have hr' : IsUnit r⁻¹ := IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hr)
  have he : threeFactorTerm r U V W 1 =
      ((reduced q U * reduced q V * reduced q W : ℝ) : ℂ) := by
    rw [threeFactorTerm, MulChar.one_apply hr', one_mul, cast_reduced, cast_reduced,
      cast_reduced, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc]
  have hM : (U.card : ℂ) * V.card * W.card =
      (((U.card : ℝ) * V.card * W.card : ℝ) : ℂ) := by simp
  rw [he, hM, ← sub_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))]
  refine (three_losses ht (Nat.cast_nonneg q.totient)
    (reduced_bounds U) (reduced_bounds V) (reduced_bounds W)
    (missing_prime ht hq hqt U hU) (missing_prime ht hq hqt V hV)
    (missing_prime ht hq hqt W hW) hVW hUW hUV).trans_eq ?_
  ring

end HBFixedSieve.Switch
