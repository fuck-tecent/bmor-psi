import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankFFdGen

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFdDiff at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

section DiffLocal

variable {K : Type} [Field K]

lemma vs_mul_not_nonunits {R : ValuationSubring K} {a b : K} (ha : a ∈ R) (hb : b ∈ R)
    (ha' : a ∉ R.nonunits) (hb' : b ∉ R.nonunits) : a * b ∉ R.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  have h1 := le_antisymm ((R.valuation_le_one_iff a).2 ha) (not_lt.1 ha')
  have h2 := le_antisymm ((R.valuation_le_one_iff b).2 hb) (not_lt.1 hb')
  rw [map_mul, h1, h2, one_mul]
  exact lt_irrefl _

lemma vs_add_not_nonunits {R : ValuationSubring K} {a b : K} (ha' : a ∉ R.nonunits)
    (hb : b ∈ R.nonunits) : a + b ∉ R.nonunits := by
  intro h
  apply ha'
  have := R.nonunits.sub_mem h hb
  simpa using this

variable {k : Type} [Field k] [Algebra k K]

/-- the derivative of a uniformizer is a unit multiple of the local generator -/
theorem diff_unif_unit (R : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ R)
    (π : K) (hπ : π ∈ R)
    (hgen : ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K π)
    (hDπ : KaehlerDifferential.D k K π ≠ 0)
    {ϖ : K} (hϖ : ϖ ∈ R.nonunits) (hϖu : ∀ z ∈ R.nonunits, ϖ⁻¹ * z ∈ R) (hϖ0 : ϖ ≠ 0)
    (hres : ∀ a ∈ R, ∃ P : k[X], aeval a P ∈ R.nonunits ∧ aeval a (derivative P) ∉ R.nonunits) :
    ∃ r ∈ R, r ∉ R.nonunits ∧ KaehlerDifferential.D k K ϖ = r • KaehlerDifferential.D k K π := by
  obtain ⟨r, hr, hrϖ⟩ := hgen ϖ (vs_nonunits_mem hϖ)
  refine ⟨r, hr, fun hrn => ?_, hrϖ⟩
  have claim : ∀ a ∈ R, ∀ ra : K, ra ∈ R →
      KaehlerDifferential.D k K a = ra • KaehlerDifferential.D k K π → ra ∈ R.nonunits := by
    intro a ha ra hra hDa
    obtain ⟨P, hP1, hP2⟩ := hres a ha
    set b := ϖ⁻¹ * aeval a P with hb
    have hbR : b ∈ R := hϖu _ hP1
    have hPa : aeval a P = ϖ * b := by rw [hb]; field_simp
    obtain ⟨rb, hrb, hDb⟩ := hgen b hbR
    have hPaR : aeval a (derivative P) ∈ R := by
      have : aeval a (derivative P) = (derivative P).eval₂ (algebraMap k K) a := rfl
      rw [this, Polynomial.eval₂_eq_sum_range]
      refine Subring.sum_mem R.toSubring fun i _ => ?_
      exact R.mul_mem _ _ (hk _) (Subring.pow_mem R.toSubring ha _)
    have heq : (aeval a (derivative P) * ra) • KaehlerDifferential.D k K π =
        (ϖ * rb + b * r) • KaehlerDifferential.D k K π := by
      rw [← smul_smul, ← hDa, ← Derivation.map_aeval, hPa, Derivation.leibniz, hDb, hrϖ,
        smul_smul, smul_smul, ← add_smul]
    have heq' := smul_left_injective K hDπ heq
    have hrhs : ϖ * rb + b * r ∈ R.nonunits := by
      refine R.nonunits.add_mem ?_ (vs_mul_mem_nonunits hbR hrn)
      rw [mul_comm]; exact vs_mul_mem_nonunits hrb hϖ
    by_contra hra'
    exact vs_mul_not_nonunits hPaR hra hP2 hra' (heq' ▸ hrhs)
  have := claim π hπ 1 R.one_mem (one_smul _ _).symm
  exact vs_one_not_mem_nonunits R this

/-- the exponent of dt: if x has order n and D x = g D t then g = ϖ^(n-1) w c with c a unit -/
theorem diff_order [CharZero k] (R : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ R)
    (π : K)
    (hgen : ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K π)
    {ϖ : K} (hϖ : ϖ ∈ R.nonunits) (hϖ0 : ϖ ≠ 0)
    {r : K} (hr : r ∈ R) (hr' : r ∉ R.nonunits)
    (hrϖ : KaehlerDifferential.D k K ϖ = r • KaehlerDifferential.D k K π)
    (t w : K) (hπw : KaehlerDifferential.D k K π = w • KaehlerDifferential.D k K t)
    (hDt : KaehlerDifferential.D k K t ≠ 0)
    (x : K) (hx0 : x ≠ 0) (n : ℕ) (hn : 1 ≤ n) (hx1 : (ϖ ^ n)⁻¹ * x ∈ R)
    (hx2 : x⁻¹ * ϖ ^ n ∈ R) (g : K) (hg : KaehlerDifferential.D k K x = g • KaehlerDifferential.D k K t) :
    ∃ c ∈ R, c ∉ R.nonunits ∧ g = ϖ ^ (n - 1) * w * c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set u := (ϖ ^ (m + 1))⁻¹ * x with hu
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hϖ0)) hx0
  have huinv : u⁻¹ ∈ R := by
    rw [hu, mul_inv, inv_inv, mul_comm]; exact hx2
  have hun : u ∉ R.nonunits := by
    intro h
    have := vs_mul_mem_nonunits huinv h
    rw [inv_mul_cancel₀ hu0] at this
    exact vs_one_not_mem_nonunits R this
  have hxeq : x = u * ϖ ^ (m + 1) := by rw [hu]; field_simp
  obtain ⟨ru, hru, hDu⟩ := hgen u hx1
  set c := ((m + 1 : ℕ) : K) * u * r + ϖ * ru with hc
  have key : KaehlerDifferential.D k K x = (ϖ ^ m * w * c) • KaehlerDifferential.D k K t := by
    rw [hxeq, Derivation.leibniz, Derivation.leibniz_pow, hrϖ, hDu, hπw]
    rw [hc]
    simp only [smul_smul, ← Nat.cast_smul_eq_nsmul K, ← add_smul, Nat.add_sub_cancel]
    congr 1
    push_cast
    ring
  have hg' : g = ϖ ^ m * w * c := smul_left_injective K hDt (hg.symm.trans key)
  refine ⟨c, ?_, ?_, hg'⟩
  · have hnR : ((m + 1 : ℕ) : K) ∈ R := by
      have := hk ((m + 1 : ℕ) : k); simpa using this
    exact R.add_mem _ _ (R.mul_mem _ _ (R.mul_mem _ _ hnR hx1) hr)
      (R.mul_mem _ _ (vs_nonunits_mem hϖ) hru)
  · have hnR : ((m + 1 : ℕ) : K) ∈ R := by
      have := hk ((m + 1 : ℕ) : k); simpa using this
    have hn0 : ((m + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
    have hnun : ((m + 1 : ℕ) : K) ∉ R.nonunits := by
      intro h
      have h1 := vs_mul_mem_nonunits (hk (((m + 1 : ℕ) : k))⁻¹) h
      have : algebraMap k K (((m + 1 : ℕ) : k))⁻¹ * ((m + 1 : ℕ) : K) = 1 := by
        rw [show ((m + 1 : ℕ) : K) = algebraMap k K ((m + 1 : ℕ) : k) by simp, ← map_mul,
          inv_mul_cancel₀ hn0, map_one]
      rw [this] at h1
      exact vs_one_not_mem_nonunits R h1
    refine vs_add_not_nonunits ?_ ?_
    · exact vs_mul_not_nonunits (R.mul_mem _ _ hnR hx1) hr
        (vs_mul_not_nonunits hnR hx1 hnun hun) hr'
    · rw [mul_comm]; exact vs_mul_mem_nonunits hru hϖ

end DiffLocal

end

end PsiFibrePluriRank
