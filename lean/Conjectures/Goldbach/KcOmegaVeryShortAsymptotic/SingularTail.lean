import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.Basic
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.ShortParseval
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MinorArcsChar
import Conjectures.Goldbach.KcOmegaVeryShortAsymptotic.MajorArcsPrep
import Conjectures.Goldbach.KcOmegaSingularSeriesV2

/-!
# Sharpened Singular-Series Tail Bound for Very Short Intervals

Proves `singular_series_tail_sqrt_log`, upgrading the `5 ^ ω(N)` factor in
`KcOmegaSingularSeriesV2` to `exp (24 * √(log(N + 2)))` uniformly for every `N ≥ 1`,
with zero exceptional set on `ω(N)`.
-/

namespace KcOmegaVeryShortAsymptotic.MajorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open KcOmegaVeryShortAsymptotic.MinorArcs
open scoped BigOperators Classical

noncomputable section

/-- Ramanujan sum `c_d(N)` as in `KcOmegaSingularSeriesV2`. -/
def cdSum (d M : ℕ) : ℂ :=
  ∑ a ∈ Finset.range d, if Nat.Coprime a d then
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a * M : ℕ) : ℂ) / (d : ℂ)) else 0

/-- Term `B_d(e, N)` as in `KcOmegaSingularSeriesV2`. -/
def BdTerm (d e M : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) *
    cdSum d M / ((Nat.totient d : ℂ) * (Nat.totient (d / Nat.gcd d e) : ℂ))

lemma cdSum_eq_sum_ee (d M : ℕ) :
    cdSum d M = ∑ a ∈ (Finset.range d).filter (fun a => Nat.Coprime a d),
      ee ((a : ℝ) * (M : ℝ) / (d : ℝ)) := by
  unfold cdSum
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold ee; congr 1; push_cast; ring

/-- Multiplicativity of the Ramanujan sum `cdSum (d₁ * d₂) M = cdSum d₁ M * cdSum d₂ M`
for coprime `d₁, d₂ ≥ 1`. -/
lemma cdSum_mul_of_coprime {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (hcop : Nat.Coprime d₁ d₂) (M : ℕ) :
    cdSum (d₁ * d₂) M = cdSum d₁ M * cdSum d₂ M := by
  rw [cdSum_eq_sum_ee, cdSum_eq_sum_ee, cdSum_eq_sum_ee]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S₁ := (Finset.range d₁).filter (fun a => Nat.Coprime a d₁)
  let S₂ := (Finset.range d₂).filter (fun a => Nat.Coprime a d₂)
  let T := (Finset.range (d₁ * d₂)).filter (fun a => Nat.Coprime a (d₁ * d₂))
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * d₂ + p.2 * d₁) % (d₁ * d₂)
  have hf_mem : ∀ p ∈ S₁ ×ˢ S₂, f p ∈ T := by
    intro p hp
    rw [Finset.mem_product] at hp
    have h1m := Finset.mem_filter.mp hp.1
    have h2m := Finset.mem_filter.mp hp.2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by nlinarith), ?_⟩
    have hcop1 : Nat.Coprime (f p) d₁ := by
      have hmod : f p ≡ p.1 * d₂ + p.2 * d₁ [MOD d₁] :=
        (Nat.mod_modEq (p.1 * d₂ + p.2 * d₁) (d₁ * d₂)).of_dvd (dvd_mul_right d₁ d₂)
      have hmod2 : p.1 * d₂ + p.2 * d₁ ≡ p.1 * d₂ [MOD d₁] := by
        simpa [add_zero] using (Nat.ModEq.refl (p.1 * d₂)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₁ p.2))
      have htot := hmod.trans hmod2
      have hgcd : Nat.gcd (f p) d₁ = Nat.gcd (p.1 * d₂) d₁ := htot.gcd_eq
      rw [Nat.Coprime, hgcd]
      exact (h1m.2.mul_left hcop.symm).gcd_eq_one
    have hcop2 : Nat.Coprime (f p) d₂ := by
      have hmod : f p ≡ p.1 * d₂ + p.2 * d₁ [MOD d₂] :=
        (Nat.mod_modEq (p.1 * d₂ + p.2 * d₁) (d₁ * d₂)).of_dvd (dvd_mul_left d₂ d₁)
      have hmod2 : p.1 * d₂ + p.2 * d₁ ≡ p.2 * d₁ [MOD d₂] := by
        simpa [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₂ p.1)).add (Nat.ModEq.refl (p.2 * d₁))
      have htot := hmod.trans hmod2
      have hgcd : Nat.gcd (f p) d₂ = Nat.gcd (p.2 * d₁) d₂ := htot.gcd_eq
      rw [Nat.Coprime, hgcd]
      exact (h2m.2.mul_left hcop).gcd_eq_one
    exact hcop1.mul_right hcop2
  have hf_inj : Set.InjOn f ↑(S₁ ×ˢ S₂) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hp1 : p.1 < d₁ := Finset.mem_range.mp (Finset.mem_filter.mp hp.1).1
    have hp2 : p.2 < d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hp.2).1
    have hq1 : q.1 < d₁ := Finset.mem_range.mp (Finset.mem_filter.mp hq.1).1
    have hq2 : q.2 < d₂ := Finset.mem_range.mp (Finset.mem_filter.mp hq.2).1
    have hmod_all : p.1 * d₂ + p.2 * d₁ ≡ q.1 * d₂ + q.2 * d₁ [MOD d₁ * d₂] := heq
    have hmod1 : p.1 * d₂ ≡ q.1 * d₂ [MOD d₁] := by
      have h1a := hmod_all.of_dvd (dvd_mul_right d₁ d₂)
      have h1b : p.1 * d₂ + p.2 * d₁ ≡ p.1 * d₂ [MOD d₁] := by
        simpa using (Nat.ModEq.refl (p.1 * d₂)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₁ p.2))
      have h1c : q.1 * d₂ + q.2 * d₁ ≡ q.1 * d₂ [MOD d₁] := by
        simpa using (Nat.ModEq.refl (q.1 * d₂)).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₁ q.2))
      exact h1b.symm.trans (h1a.trans h1c)
    have hmod2 : p.2 * d₁ ≡ q.2 * d₁ [MOD d₂] := by
      have h2a := hmod_all.of_dvd (dvd_mul_left d₂ d₁)
      have h2b : p.1 * d₂ + p.2 * d₁ ≡ p.2 * d₁ [MOD d₂] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₂ p.1)).add (Nat.ModEq.refl (p.2 * d₁))
      have h2c : q.1 * d₂ + q.2 * d₁ ≡ q.2 * d₁ [MOD d₂] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d₂ q.1)).add (Nat.ModEq.refl (q.2 * d₁))
      exact h2b.symm.trans (h2a.trans h2c)
    have heq1 : p.1 = q.1 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop hmod1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] at hc
    have heq2 : p.2 = q.2 := by
      have hc := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] at hc
    exact Prod.ext heq1 heq2
  have himg_eq : (S₁ ×ˢ S₂).image f = T := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩; exact hf_mem p hp
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_product]
      have hc1 : S₁.card = Nat.totient d₁ := by
        dsimp [S₁]; simp [Nat.totient, Nat.coprime_comm]
      have hc2 : S₂.card = Nat.totient d₂ := by
        dsimp [S₂]; simp [Nat.totient, Nat.coprime_comm]
      have hcT : T.card = Nat.totient (d₁ * d₂) := by
        dsimp [T]; simp [Nat.totient, Nat.coprime_comm]
      rw [hc1, hc2, hcT, Nat.totient_mul hcop]
  change ∑ a ∈ T, ee ((a : ℝ) * (M : ℝ) / ((d₁ * d₂ : ℕ) : ℝ)) =
      ∑ x ∈ S₁ ×ˢ S₂, ee ((x.1 : ℝ) * (M : ℝ) / (d₁ : ℝ)) * ee ((x.2 : ℝ) * (M : ℝ) / (d₂ : ℝ))
  rw [← himg_eq, Finset.sum_image hf_inj]
  refine Finset.sum_congr rfl fun p _ => ?_
  let qk : ℕ := (p.1 * d₂ + p.2 * d₁) / (d₁ * d₂)
  have hdiv : ((f p : ℕ) : ℝ) = ((p.1 * d₂ + p.2 * d₁ : ℕ) : ℝ) - ((qk * (d₁ * d₂) : ℕ) : ℝ) := by
    have h1' := Nat.div_add_mod (p.1 * d₂ + p.2 * d₁) (d₁ * d₂)
    have h2' : ((d₁ * d₂ : ℕ) : ℝ) * (qk : ℝ) + ((f p : ℕ) : ℝ) = ((p.1 * d₂ + p.2 * d₁ : ℕ) : ℝ) := by
      exact_mod_cast h1'
    push_cast at h2' ⊢; linarith
  have hd1R : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
  have hd2R : (d₂ : ℝ) ≠ 0 := by exact_mod_cast (show d₂ ≠ 0 by omega)
  have hrew : ((f p : ℕ) : ℝ) * (M : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) =
      ((p.1 : ℝ) * (M : ℝ) / (d₁ : ℝ) + (p.2 : ℝ) * (M : ℝ) / (d₂ : ℝ)) +
      ((-(qk * M : ℤ) : ℤ) : ℝ) := by
    rw [hdiv]; push_cast; field_simp [hd1R, hd2R]; ring
  rw [hrew, ee_add_int, ee_add]

/-- Norm of `cdSum p M` at a prime `p`: equals `p - 1` if `p ∣ M`, else `1`. -/
lemma norm_cdSum_prime {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ‖cdSum p M‖ = if p ∣ M then (p : ℝ) - 1 else 1 := by
  rw [cdSum_eq_sum_ee]
  have hfilt : (Finset.range p).filter (fun a => Nat.Coprime a p) = Finset.Icc 1 (p - 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨ha, hcop⟩
      have ha0 : a ≠ 0 := by intro h0; subst h0; rw [Nat.coprime_zero_left] at hcop; exact hp.ne_one hcop
      omega
    · rintro ⟨ha1, hap⟩
      refine ⟨by omega, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  rw [hfilt]
  by_cases hdvd : p ∣ M
  · rw [ite_eq_left_iff.mpr fun h => (h hdvd).elim]
    rcases hdvd with ⟨k, rfl⟩
    have hterm : ∀ a ∈ Finset.Icc 1 (p - 1), ee ((a : ℝ) * ((p * k : ℕ) : ℝ) / (p : ℝ)) = 1 := by
      intro a _
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hrew : (a : ℝ) * ((p * k : ℕ) : ℝ) / (p : ℝ) = (0 : ℝ) + (((a * k : ℕ) : ℤ) : ℝ) := by
        push_cast; field_simp [hpR]; ring
      rw [hrew, ee_add_int, ee_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hsub : p - 1 + 1 - 1 = p - 1 := by have := hp.two_le; omega
    rw [hsub, Complex.norm_natCast, Nat.cast_sub hp.one_le, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun h => (hdvd h).elim]
    let z : ℂ := ee ((M : ℝ) / (p : ℝ))
    have hz_ne1 : z ≠ 1 := by
      intro h1
      unfold z ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hdiv : ((M : ℝ) / (p : ℝ) : ℂ) = (n : ℂ) := by
        have hrew : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (((M : ℝ) / (p : ℝ) : ℝ) : ℂ) =
            (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by
          have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) = 2 * ↑Real.pi * Complex.I * (n : ℂ) := by ring
          rw [← this]; exact hn
        have := mul_left_cancel₀ hpi hrew
        simpa using this
      have hR : (M : ℝ) / (p : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hMR : (M : ℝ) = (n : ℝ) * (p : ℝ) := (div_eq_iff hpR).mp hR
      have hMZ : (M : ℤ) = n * (p : ℤ) := by exact_mod_cast hMR
      have hn0 : 0 ≤ n := by
        have : (0 : ℤ) ≤ n * (p : ℤ) := by omega
        exact nonneg_of_mul_nonneg_left this (by exact_mod_cast hp.pos)
      have hMnat : M = p * n.toNat := by
        have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
        have h2 : (M : ℤ) = ((p * n.toNat : ℕ) : ℤ) := by push_cast; rw [h1, mul_comm]; exact hMZ
        exact_mod_cast h2
      exact hdvd ⟨n.toNat, hMnat⟩
    have hee_pow : ∀ (x : ℝ) (k : ℕ), ee x ^ k = ee ((k : ℝ) * x) := by
      intro x k; unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzp : z ^ p = 1 := by
      dsimp [z]; rw [hee_pow]
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hrew : (p : ℝ) * ((M : ℝ) / (p : ℝ)) = (0 : ℝ) + ((M : ℤ) : ℝ) := by
        push_cast; field_simp [hpR]; ring
      rw [hrew, ee_add_int, ee_zero]
    have hsum0 : ∑ a ∈ Finset.range p, z ^ a = 0 := by
      rw [geom_sum_eq hz_ne1, hzp, sub_self, zero_div]
    have hsplit : ∑ a ∈ Finset.range p, z ^ a = 1 + ∑ a ∈ Finset.Icc 1 (p - 1), ee ((a : ℝ) * (M : ℝ) / (p : ℝ)) := by
      have hrg : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
        ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        have := hp.two_le; omega
      rw [hrg, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp [z]; rw [hee_pow]; congr 1; ring
    have heq_neg1 : ∑ a ∈ Finset.Icc 1 (p - 1), ee ((a : ℝ) * (M : ℝ) / (p : ℝ)) = -1 := by
      rw [hsplit] at hsum0; exact eq_neg_of_add_eq_zero_right hsum0
    rw [heq_neg1, norm_neg, norm_one]

/-- Exact Euler-factor formula for `‖BdTerm d e N‖` when `d` is squarefree and `1 ≤ d, 1 ≤ e`. -/
lemma norm_BdTerm_of_squarefree {d e N : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hsf : Squarefree d) :
    ‖BdTerm d e N‖ = ∏ p ∈ d.primeFactors,
      (if p ∣ N then (if p ∣ e then (1 : ℝ) else 1 / ((p : ℝ) - 1))
       else (if p ∣ e then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2)) := by
  have hgcd_pos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e (by omega)
  have hd_div_pos : 1 ≤ d / Nat.gcd d e := Nat.div_pos (Nat.gcd_le_left e (by omega)) hgcd_pos
  have hsf_div : Squarefree (d / Nat.gcd d e) :=
    hsf.squarefree_of_dvd ⟨Nat.gcd d e, (Nat.div_mul_cancel (Nat.gcd_dvd_left d e)).symm⟩
  -- Norm of BdTerm = ‖cdSum d N‖ / (totient d * totient (d / gcd d e))
  have hnorm_bd : ‖BdTerm d e N‖ = ‖cdSum d N‖ / ((Nat.totient d : ℝ) * (Nat.totient (d / Nat.gcd d e) : ℝ)) := by
    unfold BdTerm
    rw [norm_div, norm_mul, norm_mul, norm_mul,
        Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_natCast]
    have hμ1 : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
    have hμ2 : |(ArithmeticFunction.moebius (d / Nat.gcd d e) : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsf_div]; simp
    rw [hμ1, hμ2, one_mul, one_mul]
  -- Product formula for ‖cdSum d N‖ for squarefree d
  have hcd_prod : ∀ m : ℕ, 1 ≤ m → Squarefree m →
      ‖cdSum m N‖ = ∏ p ∈ m.primeFactors, (if p ∣ N then (p : ℝ) - 1 else 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmsf
      by_cases hm_eq1 : m = 1
      · subst hm_eq1; unfold cdSum; simp
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm_eq1
        let k := m / p
        have hmul : p * k = m := Nat.mul_div_cancel' hpd
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hk_lt : k < m := Nat.div_lt_self (by omega) hp.one_lt
        have hndvd : ¬ (p ∣ k) := fun hd' => hp.ne_one (Nat.isUnit_iff.mp (hmsf p (by rw [← hmul]; exact mul_dvd_mul_left p hd')))
        have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hndvd
        have hksf : Squarefree k := ((Nat.squarefree_mul hcop).mp (hmul.symm ▸ hmsf)).2
        rw [← hmul, cdSum_mul_of_coprime hp.pos hk1 hcop N, norm_mul, norm_cdSum_prime hp N, ih k hk_lt hk1 hksf]
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors, Finset.singleton_union,
            Finset.prod_insert (fun h => hndvd (Nat.dvd_of_mem_primeFactors h))]
  -- Product formula for totient m for squarefree m
  have htot_prod : ∀ m : ℕ, 1 ≤ m → Squarefree m →
      (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmsf
      by_cases hm_eq1 : m = 1
      · subst hm_eq1; simp
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hm_eq1
        let k := m / p
        have hmul : p * k = m := Nat.mul_div_cancel' hpd
        have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hk_lt : k < m := Nat.div_lt_self (by omega) hp.one_lt
        have hndvd : ¬ (p ∣ k) := fun hd' => hp.ne_one (Nat.isUnit_iff.mp (hmsf p (by rw [← hmul]; exact mul_dvd_mul_left p hd')))
        have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hndvd
        have hksf : Squarefree k := ((Nat.squarefree_mul hcop).mp (hmul.symm ▸ hmsf)).2
        rw [← hmul, Nat.totient_mul hcop, Nat.cast_mul, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
            ih k hk_lt hk1 hksf]
        rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors, Finset.singleton_union,
            Finset.prod_insert (fun h => hndvd (Nat.dvd_of_mem_primeFactors h))]
  -- primeFactors of (d / gcd d e) = d.primeFactors.filter (¬ · ∣ e)
  have hpf_div : (d / Nat.gcd d e).primeFactors = d.primeFactors.filter (fun p => ¬ (p ∣ e)) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpd, _⟩
      have hdvd_d : p ∣ d := dvd_trans hpd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d e))
      refine ⟨⟨hp, hdvd_d, by omega⟩, ?_⟩
      intro hpe
      have hpg : p ∣ Nat.gcd d e := Nat.dvd_gcd hdvd_d hpe
      have hsq : p * p ∣ d := by
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
        exact mul_dvd_mul hpd hpg
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
    · rintro ⟨⟨hp, hpd, _⟩, hnpe⟩
      refine ⟨hp, ?_, by omega⟩
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
      rw [← hmul] at hpd
      rcases hp.dvd_mul.mp hpd with h1 | h2
      · exact h1
      · exact (hnpe (dvd_trans h2 (Nat.gcd_dvd_right d e))).elim
  rw [hnorm_bd, hcd_prod d hd hsf, htot_prod d hd hsf, htot_prod (d / Nat.gcd d e) hd_div_pos hsf_div, hpf_div]
  have htot_div_eq : ∏ p ∈ d.primeFactors.filter (fun p => ¬ (p ∣ e)), ((p : ℝ) - 1) =
      ∏ p ∈ d.primeFactors, (if p ∣ e then (1 : ℝ) else (p : ℝ) - 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun p => p ∣ e)]
    have h1 : ∏ p ∈ d.primeFactors.filter (fun p => p ∣ e), (if p ∣ e then (1 : ℝ) else (p : ℝ) - 1) = 1 :=
      Finset.prod_eq_one fun p hp => ite_eq_left_iff.mpr fun h => (h (Finset.mem_filter.mp hp).2).elim
    have h2 : ∏ p ∈ d.primeFactors.filter (fun p => ¬ (p ∣ e)), (if p ∣ e then (1 : ℝ) else (p : ℝ) - 1) =
        ∏ p ∈ d.primeFactors.filter (fun p => ¬ (p ∣ e)), ((p : ℝ) - 1) :=
      Finset.prod_congr rfl fun p hp => ite_eq_right_iff.mpr fun h => ((Finset.mem_filter.mp hp).2 h).elim
    rw [h1, one_mul, h2]
  rw [htot_div_eq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  by_cases h1 : p ∣ N <;> by_cases h2 : p ∣ e <;> simp [h1, h2, hne] <;> field_simp [hne]

/-- Elementary bound `∑_{p ∈ N.primeFactors} 1 / √p ≤ 4 * √(log(N + 2))` for every `N ≥ 1`. -/
lemma sum_inv_sqrt_primeFactors_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ) ≤ 4 * Real.sqrt (Real.log ((N : ℝ) + 2)) := by
  let L : ℝ := Real.log ((N : ℝ) + 2)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N + 2 by omega))
  have hL_ge1 : (1 : ℝ) ≤ L := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) + 2 := by exact_mod_cast (show 3 ≤ N + 2 by omega)
    have he : Real.exp 1 ≤ (N : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  rw [← Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p : ℕ => (p : ℝ) ≤ L)]
  have hsmall : ∑ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ L), 1 / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt L := by
    have hsub : N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ L) ⊆ Finset.Icc 1 ⌊L⌋₊ := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor (Finset.mem_filter.mp hp).2⟩
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊L⌋₊, 1 / Real.sqrt (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 * Real.sqrt (⌊L⌋₊ : ℝ) := sum_inv_sqrt_le ⌊L⌋₊
      _ ≤ 2 * Real.sqrt L := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hL_pos.le)) (by norm_num)
  have hlarge : ∑ p ∈ N.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ L)), 1 / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt L := by
    have hcard : (N.primeFactors.card : ℝ) ≤ 2 * L := by
      have h2pow : 2 ^ N.primeFactors.card ≤ N := by
        calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
      have hlog := Real.log_le_log (by positivity) (show ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ (N : ℝ) + 2 by
        have hR : ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2pow
        linarith)
      rw [Nat.cast_pow, Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have h1' : Real.exp (1 / 2 : ℝ) < 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1'
      norm_num at hlog; nlinarith
    calc _ ≤ ∑ _p ∈ N.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ L)), (1 / Real.sqrt L) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : L < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hL_pos) (Real.sqrt_le_sqrt hgt.le)
      _ = ((N.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ L))).card : ℝ) * (1 / Real.sqrt L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * L) * (1 / Real.sqrt L) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hcard) (by positivity)
      _ = 2 * Real.sqrt L := by
          have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
          field_simp [hne]; rw [Real.sq_sqrt hL_pos.le]
  linarith

/-- Telescoping bound `∑_{n ∈ Icc 2 M} 1 / n^(3/2) ≤ 2`. -/
lemma sum_inv_rpow_three_halves_le (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 := by
  have hterm : ∀ n ∈ Finset.Icc 2 M,
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    have hsn1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n - 1 by omega))
    have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
      have h1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) - 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      nlinarith
    have hle_sqrt : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show n - 1 ≤ n by omega))
    have hrew : 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
        2 / ((Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
      have hsum_ne : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by linarith
      field_simp [hsn_pos.ne', hsn1_pos.ne', hsum_ne]
      linarith
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    have hden_le : (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤
        2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have h1 : (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hsn_pos.le
      linarith
    linarith
  calc _ ≤ ∑ n ∈ Finset.Icc 2 M, 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        by_cases hM2 : M < 2
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        · push Not at hM2
          have htele : ∀ k : ℕ, 2 ≤ k →
              ∑ n ∈ Finset.Icc 2 k, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
                1 - 1 / Real.sqrt (k : ℝ) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
            | succ m hm ih =>
              have hI : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
              have : m + 1 - 1 = m := by omega
              rw [this]; ring
          rw [htele M hM2]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (M : ℝ) by positivity]
    _ = 2 := by ring

/-- Euler-product upper bound for a multiplicative function `F(e) / e` over `e ∈ Icc 1 K`. -/
lemma sum_mult_div_id_le_euler (K : ℕ) (h : ℕ → ℝ) (hh : ∀ p, 0 ≤ h p) :
    ∑ e ∈ Finset.Icc 1 K, (∏ p ∈ e.primeFactors, h p) / (e : ℝ) ≤
      ∏ p ∈ (Finset.Icc 2 K).filter Nat.Prime, (1 + h p / ((p : ℝ) - 1)) := by
  let P := (Finset.Icc 2 K).filter Nat.Prime
  have hfac_sum : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (1 + h p / ((p : ℝ) - 1)) ≥
        ∑ e ∈ (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ S), (∏ p ∈ e.primeFactors, h p) / (e : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.prod_empty]
      have hsub : (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ ∅) ⊆ {1} := by
        intro e he; rw [Finset.mem_filter, Finset.mem_Icc] at he
        rw [Finset.mem_singleton]
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        exact Finset.notMem_empty p (he.2 (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩))
      calc ∑ e ∈ (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ ∅), (∏ p ∈ e.primeFactors, h p) / (e : ℝ)
          ≤ ∑ e ∈ ({1} : Finset ℕ), (∏ p ∈ e.primeFactors, h p) / (e : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
              div_nonneg (Finset.prod_nonneg fun p _ => hh p) (Nat.cast_nonneg e)
        _ = 1 := by simp
    | @insert p s hp_not ih =>
      intro hprimes
      have hp : p.Prime := hprimes p (Finset.mem_insert_self p s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
      have ih_s := ih hs_pr
      rw [Finset.prod_insert hp_not]
      -- Split e ∈ Icc 1 K with primeFactors ⊆ insert p s by v_p(e) = k ∈ [0, K]
      let E_all := (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ insert p s)
      let E_s := (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ s)
      have hgeom : ∑ k ∈ Finset.Icc 1 K, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) - 1) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hlt1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have h1 : ∑ k ∈ Finset.Icc 1 K, (1 / (p : ℝ)) ^ k =
            (1 / (p : ℝ)) * ∑ j ∈ Finset.range K, (1 / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h1, geom_sum_eq hlt1.ne]
        have hnum_le : (1 / (p : ℝ)) ^ K - 1 ≥ -1 := by linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity) K]
        have hden_neg : 1 / (p : ℝ) - 1 < 0 := by linarith
        have hquot : ((1 / (p : ℝ)) ^ K - 1) / (1 / (p : ℝ) - 1) ≤ (-1) / (1 / (p : ℝ) - 1) := by
          have hpos : 0 < 1 - 1 / (p : ℝ) := by linarith
          have hsub : 1 / (p : ℝ) - 1 = -(1 - 1 / (p : ℝ)) := by ring
          rw [hsub, div_neg, div_neg, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hnum_le hpos.le
        have hprod := mul_le_mul_of_nonneg_left hquot (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
        have hsimp : (1 / (p : ℝ)) * ((-1) / (1 / (p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h1p : 1 / (p : ℝ) - 1 ≠ 0 := hden_neg.ne
          rw [show 1 / (p : ℝ) - 1 = (1 - (p : ℝ)) / (p : ℝ) by field_simp [hp0]]
          field_simp [hp0, hp1, (show 1 - (p : ℝ) ≠ 0 by linarith)]; ring
        linarith
      -- Map e ∈ E_all injectively into (range (K + 1)) × E_s via e ↦ (e.factorization p, e / p^(e.factorization p))
      let phi : ℕ → ℕ × ℕ := fun e => (e.factorization p, e / p ^ (e.factorization p))
      have hphi_mem : ∀ e ∈ E_all, phi e ∈ Finset.range (K + 1) ×ˢ E_s := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_Icc] at he
        have hdvd : p ^ (e.factorization p) ∣ e := Nat.ordProj_dvd e p
        have hk_le : e.factorization p ≤ K := by
          have hpow : 2 ^ (e.factorization p) ≤ e :=
            le_trans (Nat.pow_le_pow_left hp.two_le _) (Nat.le_of_dvd (by omega) hdvd)
          have hlt := Nat.lt_pow_self (n := e.factorization p) (by norm_num : 1 < 2)
          omega
        let m := e / p ^ (e.factorization p)
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp.pos _)
        have hmK : m ≤ K := le_trans (Nat.div_le_self e _) he.1.2
        have hndvd_m : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp (by omega)
        have hm_pf : m.primeFactors ⊆ s := by
          intro q hq
          have hqd : q ∣ e := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hdvd)
          have hq_mem : q ∈ insert p s := he.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hqd, by omega⟩)
          rw [Finset.mem_insert] at hq_mem
          rcases hq_mem with rfl | hqs
          · exact (hndvd_m (Nat.dvd_of_mem_primeFactors hq)).elim
          · exact hqs
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [phi]; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmK⟩, hm_pf⟩⟩
      have hphi_inj : Set.InjOn phi ↑E_all := by
        intro e₁ h₁ e₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
        simp only [phi, Prod.mk.injEq] at heq
        have h1' : e₁ / p ^ (e₁.factorization p) * p ^ (e₁.factorization p) = e₁ :=
          Nat.div_mul_cancel (Nat.ordProj_dvd e₁ p)
        have h2' : e₂ / p ^ (e₂.factorization p) * p ^ (e₂.factorization p) = e₂ :=
          Nat.div_mul_cancel (Nat.ordProj_dvd e₂ p)
        rw [← h1', heq.2, heq.1, h2']
      have hphi_val : ∀ e ∈ E_all,
          (∏ q ∈ e.primeFactors, h q) / (e : ℝ) =
            (if (phi e).1 = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ (phi e).1) *
            ((∏ q ∈ (phi e).2.primeFactors, h q) / ((phi e).2 : ℝ)) := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_Icc] at he
        dsimp [phi]
        set k := e.factorization p
        set m := e / p ^ k
        have hmul : m * p ^ k = e := Nat.div_mul_cancel (Nat.ordProj_dvd e p)
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e p)) (pow_pos hp.pos _)
        have hndvd_m : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp (by omega)
        by_cases hk0 : k = 0
        · rw [ite_eq_left_iff.mpr fun h => (h hk0).elim, one_mul]
          have hmeq : m = e := by change e / p ^ k = e; rw [hk0, pow_zero, Nat.div_one]
          rw [hmeq]
        · rw [ite_eq_right_iff.mpr fun h => (hk0 h).elim]
          have hpf : e.primeFactors = insert p m.primeFactors := by
            rw [← hmul, Nat.primeFactors_mul (by omega) (pow_ne_zero k hp.ne_zero),
                Nat.primeFactors_pow p hk0, hp.primeFactors, Finset.union_comm, Finset.singleton_union]
          rw [hpf, Finset.prod_insert (fun h => hndvd_m (Nat.dvd_of_mem_primeFactors h))]
          have heR : (e : ℝ) = (m : ℝ) * (p : ℝ) ^ k := by exact_mod_cast hmul.symm
          rw [heR, one_div_pow]; ring
      have hsum_le : ∑ e ∈ E_all, (∏ q ∈ e.primeFactors, h q) / (e : ℝ) ≤
          (1 + h p / ((p : ℝ) - 1)) * ∑ m ∈ E_s, (∏ q ∈ m.primeFactors, h q) / (m : ℝ) := by
        calc ∑ e ∈ E_all, (∏ q ∈ e.primeFactors, h q) / (e : ℝ)
            = ∑ e ∈ E_all, (if (phi e).1 = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ (phi e).1) *
                ((∏ q ∈ (phi e).2.primeFactors, h q) / ((phi e).2 : ℝ)) := Finset.sum_congr rfl hphi_val
          _ = ∑ x ∈ E_all.image phi, (if x.1 = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ x.1) *
                ((∏ q ∈ x.2.primeFactors, h q) / (x.2 : ℝ)) :=
              (Finset.sum_image (f := fun x : ℕ × ℕ => (if x.1 = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ x.1) *
                ((∏ q ∈ x.2.primeFactors, h q) / (x.2 : ℝ))) hphi_inj).symm
          _ ≤ ∑ x ∈ Finset.range (K + 1) ×ˢ E_s, (if x.1 = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ x.1) *
                ((∏ q ∈ x.2.primeFactors, h q) / (x.2 : ℝ)) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => ?_
              · rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact hphi_mem e he
              · refine mul_nonneg ?_ (div_nonneg (Finset.prod_nonneg fun q _ => hh q) (Nat.cast_nonneg _))
                split_ifs <;> [exact zero_le_one; exact mul_nonneg (hh p) (by positivity)]
          _ = (∑ k ∈ Finset.range (K + 1), if k = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ k) *
              (∑ m ∈ E_s, (∏ q ∈ m.primeFactors, h q) / (m : ℝ)) := by
              rw [Finset.sum_product, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only
              rw [Finset.mul_sum]
          _ ≤ (1 + h p / ((p : ℝ) - 1)) * ∑ m ∈ E_s, (∏ q ∈ m.primeFactors, h q) / (m : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun m _ =>
                div_nonneg (Finset.prod_nonneg fun q _ => hh q) (Nat.cast_nonneg m))
              have hrg : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
                ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hrg, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
              simp only [↓reduceIte]
              have hrest : ∑ k ∈ Finset.Icc 1 K, (if k = 0 then (1 : ℝ) else h p * (1 / (p : ℝ)) ^ k) =
                  h p * ∑ k ∈ Finset.Icc 1 K, (1 / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k hk => ite_eq_right_iff.mpr fun h0 => by
                  have := (Finset.mem_Icc.mp hk).1; omega
              rw [hrest]
              have h1 := mul_le_mul_of_nonneg_left hgeom (hh p)
              rw [mul_one_div] at h1
              linarith
      have hfac_nn : 0 ≤ 1 + h p / ((p : ℝ) - 1) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : 0 ≤ h p / ((p : ℝ) - 1) := div_nonneg (hh p) (by linarith)
        linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_left ih_s hfac_nn)
  have hall := hfac_sum P (fun p hp => (Finset.mem_filter.mp hp).2)
  have heq_all : (Finset.Icc 1 K).filter (fun e => e.primeFactors ⊆ P) = Finset.Icc 1 K := by
    ext e; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro ⟨he1, heK⟩ p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, le_trans hpd heK⟩, hpp⟩
  rw [heq_all] at hall
  exact hall

set_option maxHeartbeats 1200000 in
/-- Sharpened singular-series tail bound with `exp(24 √(log(N+2)))` instead of `5^ω(N)`. -/
lemma singular_series_tail_sqrt_log {N : ℕ} {Q₀ Y : ℝ} (hN : 1 ≤ N) (hQ₀ : 1 ≤ Q₀) (hY : 2 ≤ Y) :
    ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) *
      ∑' d : ℕ, (if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) ≤
    Real.exp 250 * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (Y + 2)) ^ 100 *
      Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
  obtain ⟨_, _, hSing⟩ := Conjectures.Goldbach.KcOmegaSingularSeriesV2
  let hN_e : ℕ → ℝ := fun p => if p ∣ N then 1 + Real.sqrt (p : ℝ) else 1 + 2 / Real.sqrt (p : ℝ)
  have hh_nn : ∀ p, 0 ≤ hN_e p := fun p => by dsimp [hN_e]; split_ifs <;> positivity
  -- Step 1: For each e ≥ 1, bound the tsum over d > Q₀
  have htsum_e : ∀ e : ℕ, 1 ≤ e →
      (∑' d : ℕ, if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) ≤
        Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp 8 *
          Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) *
          ∏ p ∈ e.primeFactors, hN_e p := by
    intro e he
    have hsum_norm : Summable (fun d : ℕ => ‖BdTerm d e N‖) := (hSing N e Q₀ Y hN he hQ₀ hY).2.1
    have hsum_tail : Summable (fun d : ℕ => if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) :=
      Summable.of_nonneg_of_le (fun d => by by_cases h : Q₀ < (d : ℝ) <;> simp [h])
        (fun d => by by_cases h : Q₀ < (d : ℝ) <;> simp [h]) hsum_norm
    refine le_of_tendsto (hsum_tail.hasSum.tendsto_sum_nat) (Filter.Eventually.of_forall fun M => ?_)
    -- Bound finite sum over range M by Rankin + squarefree Euler product
    have hrankin : ∑ d ∈ Finset.range M, (if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) ≤
        Q₀ ^ (-(1 / 2 : ℝ)) * ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, Real.sqrt (d : ℝ) * ‖BdTerm d e N‖ := by
      rw [Finset.mul_sum]
      have hdrop : ∑ d ∈ Finset.range M, (if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) =
          ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, (if d < M ∧ Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0) := by
        symm
        rw [← Finset.sum_filter]
        have hsub : ((Finset.Icc 1 M).filter Squarefree).filter (fun d => d < M ∧ Q₀ < (d : ℝ)) ⊆ Finset.range M :=
          fun d hd => Finset.mem_range.mpr (Finset.mem_filter.mp hd).2.1
        rw [← Finset.sum_filter (s := Finset.range M) (p := fun d => Q₀ < (d : ℝ))]
        refine Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) (fun _ _ => rfl)
        · rw [Finset.mem_filter] at hd ⊢
          exact ⟨Finset.mem_range.mpr hd.2.1, hd.2.2⟩
        · rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hd
          have hnot_sf : ¬ Squarefree d := by
            intro hsf
            have hd1 : 1 ≤ d := by
              by_contra h0; push Not at h0; have : d = 0 := by omega
              subst this; norm_num at hd; linarith
            exact hd.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, by omega⟩, hsf⟩, hd.1.1, hd.1.2⟩)
          unfold BdTerm; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf]; simp
      rw [hdrop]
      refine Finset.sum_le_sum fun d hd => ?_
      by_cases hcond : d < M ∧ Q₀ < (d : ℝ)
      · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
        have h1 : (1 : ℝ) ≤ Q₀ ^ (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ) := by
          rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, inv_mul_eq_div,
              one_le_div (Real.sqrt_pos.mpr (by linarith))]
          exact Real.sqrt_le_sqrt hcond.2.le
        calc ‖BdTerm d e N‖ = 1 * ‖BdTerm d e N‖ := (one_mul _).symm
          _ ≤ (Q₀ ^ (-(1 / 2 : ℝ)) * Real.sqrt (d : ℝ)) * ‖BdTerm d e N‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = Q₀ ^ (-(1 / 2 : ℝ)) * (Real.sqrt (d : ℝ) * ‖BdTerm d e N‖) := by ring
      · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]; positivity
    let g_fac : ℕ → ℝ := fun p =>
      Real.sqrt (p : ℝ) * (if p ∣ N then (if p ∣ e then (1 : ℝ) else 1 / ((p : ℝ) - 1))
        else (if p ∣ e then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2))
    let P_M := (Finset.Icc 2 M).filter Nat.Prime
    have hsf_prod_le : ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, Real.sqrt (d : ℝ) * ‖BdTerm d e N‖ ≤
        ∏ p ∈ P_M, (1 + g_fac p) := by
      have hterm_eq : ∀ d ∈ (Finset.Icc 1 M).filter Squarefree,
          Real.sqrt (d : ℝ) * ‖BdTerm d e N‖ = ∏ p ∈ d.primeFactors, g_fac p := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hsf : Squarefree d := (Finset.mem_filter.mp hd).2
        rw [norm_BdTerm_of_squarefree hd1 he hsf]
        have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          have hnat : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsf
          simpa [Nat.cast_prod] using congrArg (fun k : ℕ => (k : ℝ)) hnat.symm
        have hsqrt_prod : Real.sqrt (d : ℝ) = ∏ p ∈ d.primeFactors, Real.sqrt (p : ℝ) := by
          rw [hd_eq]
          clear hd_eq
          refine Finset.induction_on d.primeFactors (by simp) fun q s hq ih => ?_
          rw [Finset.prod_insert hq, Finset.prod_insert hq, Real.sqrt_mul (Nat.cast_nonneg q), ih]
        rw [hsqrt_prod, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl hterm_eq]
      have hg_nn : ∀ p ∈ P_M, 0 ≤ g_fac p := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        dsimp [g_fac]; refine mul_nonneg (Real.sqrt_nonneg _) ?_
        split_ifs <;> first | positivity | exact div_nonneg zero_le_one (by linarith) | exact div_nonneg zero_le_one (sq_nonneg _)
      have hinj : Set.InjOn (fun d : ℕ => d.primeFactors) ↑((Finset.Icc 1 M).filter Squarefree) := by
        intro d₁ h₁ d₂ h₂ heq
        dsimp only at heq
        have hs1 := (Finset.mem_filter.mp h₁).2
        have hs2 := (Finset.mem_filter.mp h₂).2
        rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
      have hsub : ((Finset.Icc 1 M).filter Squarefree).image (fun d => d.primeFactors) ⊆ P_M.powerset := by
        intro S hS; rcases Finset.mem_image.mp hS with ⟨d, hd, rfl⟩
        rw [Finset.mem_powerset]
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le,
          le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hdI.2⟩, hpp⟩
      calc ∑ d ∈ (Finset.Icc 1 M).filter Squarefree, ∏ p ∈ d.primeFactors, g_fac p
          = ∑ S ∈ ((Finset.Icc 1 M).filter Squarefree).image (fun d => d.primeFactors), ∏ p ∈ S, g_fac p :=
            (Finset.sum_image (f := fun S : Finset ℕ => ∏ p ∈ S, g_fac p) hinj).symm
        _ ≤ ∑ S ∈ P_M.powerset, ∏ p ∈ S, g_fac p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ =>
              Finset.prod_nonneg fun p hp => hg_nn p (Finset.mem_powerset.mp hS hp)
        _ = ∏ p ∈ P_M, (1 + g_fac p) := by
            rw [Finset.prod_one_add]
    -- Bound ∏ p ∈ P_M, (1 + g_fac p)
    have h1g_nn : ∀ p ∈ P_M, 0 ≤ 1 + g_fac p := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : 0 ≤ g_fac p := by
        dsimp [g_fac]; refine mul_nonneg (Real.sqrt_nonneg _) ?_
        split_ifs <;> first | positivity | exact div_nonneg zero_le_one (by linarith) | exact div_nonneg zero_le_one (sq_nonneg _)
      linarith
    have hprod_bd : ∏ p ∈ P_M, (1 + g_fac p) ≤
        Real.exp 8 * Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) *
          ∏ p ∈ e.primeFactors, hN_e p := by
      -- Split P_M into p ∣ e and ¬ p ∣ e
      rw [← Finset.prod_filter_mul_prod_filter_not P_M (fun p => p ∣ e)]
      have hpart_e : ∏ p ∈ P_M.filter (fun p => p ∣ e), (1 + g_fac p) ≤ ∏ p ∈ e.primeFactors, hN_e p := by
        have hsub : P_M.filter (fun p => p ∣ e) ⊆ e.primeFactors := fun p hp =>
          Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
            (Finset.mem_filter.mp hp).2, by omega⟩
        have hle_pt : ∀ p ∈ P_M.filter (fun p => p ∣ e), 1 + g_fac p ≤ hN_e p := by
          intro p hp
          have hpe : p ∣ e := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
          dsimp [g_fac, hN_e]
          by_cases hpN : p ∣ N
          · simp [hpN, hpe]
          · simp only [hpN, hpe, ↓reduceIte]
            have h1 : Real.sqrt (p : ℝ) * (1 / ((p : ℝ) - 1)) ≤ 2 / Real.sqrt (p : ℝ) := by
              rw [mul_one_div, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
              rw [Real.mul_self_sqrt (by linarith)]; linarith
            linarith
        calc ∏ p ∈ P_M.filter (fun p => p ∣ e), (1 + g_fac p)
            ≤ ∏ p ∈ P_M.filter (fun p => p ∣ e), hN_e p :=
              prod_le_prod_real _ _ _ (fun p hp => h1g_nn p (Finset.mem_filter.mp hp).1) hle_pt
          _ ≤ ∏ p ∈ e.primeFactors, hN_e p := by
              rw [← Finset.prod_sdiff hsub]
              have hge1 : 1 ≤ ∏ p ∈ e.primeFactors \ P_M.filter (fun p => p ∣ e), hN_e p :=
                one_le_prod_real _ _ fun p _ => by dsimp [hN_e]; split_ifs <;> linarith [Real.sqrt_nonneg (p : ℝ), show (0 : ℝ) ≤ 2 / Real.sqrt (p : ℝ) by positivity]
              have hnn : 0 ≤ ∏ p ∈ P_M.filter (fun p => p ∣ e), hN_e p := Finset.prod_nonneg fun p _ => hh_nn p
              nlinarith
      have hpart_ne : ∏ p ∈ P_M.filter (fun p => ¬ (p ∣ e)), (1 + g_fac p) ≤
          Real.exp 8 * Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (P_M.filter (fun p => ¬ (p ∣ e))) (fun p => p ∣ N)]
        have hA : ∏ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => p ∣ N), (1 + g_fac p) ≤
            Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
          calc _ ≤ ∏ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => p ∣ N), Real.exp (2 / Real.sqrt (p : ℝ)) := by
                refine prod_le_prod_real _ _ _ (fun p hp => h1g_nn p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun p hp => ?_
                have hpN : p ∣ N := (Finset.mem_filter.mp hp).2
                have hnpe : ¬ (p ∣ e) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.two_le
                dsimp [g_fac]; simp only [hpN, hnpe, ↓reduceIte]
                have h1 : Real.sqrt (p : ℝ) * (1 / ((p : ℝ) - 1)) ≤ 2 / Real.sqrt (p : ℝ) := by
                  rw [mul_one_div, div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
                  rw [Real.mul_self_sqrt (by linarith)]; linarith
                linarith [Real.add_one_le_exp (2 / Real.sqrt (p : ℝ))]
            _ = Real.exp (∑ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => p ∣ N), 2 / Real.sqrt (p : ℝ)) :=
                (Real.exp_sum _ _).symm
            _ ≤ Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                rw [Finset.mul_sum]
                have hsub : (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => p ∣ N) ⊆ N.primeFactors := fun p hp =>
                  Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2,
                    (Finset.mem_filter.mp hp).2, by omega⟩
                calc _ = ∑ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => p ∣ N), 2 * (1 / Real.sqrt (p : ℝ)) :=
                      Finset.sum_congr rfl fun p _ => by ring
                  _ ≤ ∑ p ∈ N.primeFactors, 2 * (1 / Real.sqrt (p : ℝ)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have hB : ∏ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => ¬ (p ∣ N)), (1 + g_fac p) ≤ Real.exp 8 := by
          calc _ ≤ ∏ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => ¬ (p ∣ N)),
                Real.exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
                refine prod_le_prod_real _ _ _ (fun p hp => h1g_nn p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun p hp => ?_
                have hnpN : ¬ (p ∣ N) := (Finset.mem_filter.mp hp).2
                have hnpe : ¬ (p ∣ e) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.two_le
                dsimp [g_fac]; simp only [hnpN, hnpe, ↓reduceIte]
                have h1 : Real.sqrt (p : ℝ) * (1 / ((p : ℝ) - 1) ^ 2) ≤ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
                  rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
                  have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
                  have hrew : Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) = (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
                  rw [hrew, hsq]; nlinarith
                linarith [Real.add_one_le_exp (4 / ((p : ℝ) * Real.sqrt (p : ℝ)))]
            _ = Real.exp (∑ p ∈ (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => ¬ (p ∣ N)),
                  4 / ((p : ℝ) * Real.sqrt (p : ℝ))) := (Real.exp_sum _ _).symm
            _ ≤ Real.exp 8 := by
                refine Real.exp_le_exp.mpr ?_
                have hsub : (P_M.filter (fun p => ¬ (p ∣ e))).filter (fun p => ¬ (p ∣ N)) ⊆ Finset.Icc 2 M :=
                  fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
                calc _ ≤ ∑ n ∈ Finset.Icc 2 M, 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                  _ = 4 * ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
                  _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_le M) (by norm_num)
                  _ = 8 := by ring
        have := mul_le_mul hA hB (Finset.prod_nonneg fun p hp => h1g_nn p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) (Real.exp_pos _).le
        linarith
      have hmul := mul_le_mul hpart_e hpart_ne (Finset.prod_nonneg fun p hp => h1g_nn p (Finset.mem_filter.mp hp).1)
        (Finset.prod_nonneg fun p _ => hh_nn p)
      linarith
    have hQ0_nn : 0 ≤ Q₀ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hstep := hrankin.trans (mul_le_mul_of_nonneg_left (hsf_prod_le.trans hprod_bd) hQ0_nn)
    linarith
  -- Step 2: Sum over e ∈ Icc 1 ⌊Y⌋₊ weighted by 1 / e using sum_mult_div_id_le_euler
  have he_sum : ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) * (∏ p ∈ e.primeFactors, hN_e p) ≤
      Real.exp 242 * (Real.log (Y + 2)) ^ 100 * Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
    have hrew : ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) * (∏ p ∈ e.primeFactors, hN_e p) =
        ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (∏ p ∈ e.primeFactors, hN_e p) / (e : ℝ) :=
      Finset.sum_congr rfl fun e _ => by ring
    rw [hrew]
    refine (sum_mult_div_id_le_euler ⌊Y⌋₊ hN_e hh_nn).trans ?_
    let PY := (Finset.Icc 2 ⌊Y⌋₊).filter Nat.Prime
    rw [← Finset.prod_filter_mul_prod_filter_not PY (fun p => p ∣ N)]
    have hA : ∏ p ∈ PY.filter (fun p => p ∣ N), (1 + hN_e p / ((p : ℝ) - 1)) ≤
        Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
      calc _ ≤ ∏ p ∈ PY.filter (fun p => p ∣ N), Real.exp (4 / Real.sqrt (p : ℝ)) := by
            refine prod_le_prod_real _ _ _ (fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
              have : 0 ≤ hN_e p / ((p : ℝ) - 1) := div_nonneg (hh_nn p) (by linarith)
              linarith) fun p hp => ?_
            have hpN : p ∣ N := (Finset.mem_filter.mp hp).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            dsimp [hN_e]; rw [ite_eq_left_iff.mpr fun h => (h hpN).elim]
            have h1 : (1 + Real.sqrt (p : ℝ)) / ((p : ℝ) - 1) ≤ 4 / Real.sqrt (p : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
              have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
              have hs1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
                rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
              nlinarith
            linarith [Real.add_one_le_exp (4 / Real.sqrt (p : ℝ))]
        _ = Real.exp (∑ p ∈ PY.filter (fun p => p ∣ N), 4 / Real.sqrt (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [Finset.mul_sum]
            have hsub : PY.filter (fun p => p ∣ N) ⊆ N.primeFactors := fun p hp =>
              Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
                (Finset.mem_filter.mp hp).2, by omega⟩
            calc _ = ∑ p ∈ PY.filter (fun p => p ∣ N), 4 * (1 / Real.sqrt (p : ℝ)) :=
                  Finset.sum_congr rfl fun p _ => by ring
              _ ≤ ∑ p ∈ N.primeFactors, 4 * (1 / Real.sqrt (p : ℝ)) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hB : ∏ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (1 + hN_e p / ((p : ℝ) - 1)) ≤
        Real.exp 242 * (Real.log (Y + 2)) ^ 100 := by
      calc _ ≤ ∏ p ∈ PY.filter (fun p => ¬ (p ∣ N)), Real.exp (8 / (p : ℝ)) := by
            refine prod_le_prod_real _ _ _ (fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
              have : 0 ≤ hN_e p / ((p : ℝ) - 1) := div_nonneg (hh_nn p) (by linarith)
              linarith) fun p hp => ?_
            have hnpN : ¬ (p ∣ N) := (Finset.mem_filter.mp hp).2
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
            dsimp [hN_e]; rw [ite_eq_right_iff.mpr fun h => (hnpN h).elim]
            have h1 : (1 + 2 / Real.sqrt (p : ℝ)) / ((p : ℝ) - 1) ≤ 8 / (p : ℝ) := by
              have hs1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
                rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
              have hnum : 1 + 2 / Real.sqrt (p : ℝ) ≤ 3 := by
                have : 2 / Real.sqrt (p : ℝ) ≤ 2 := div_le_self (by norm_num) hs1
                linarith
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
            linarith [Real.add_one_le_exp (8 / (p : ℝ))]
        _ = Real.exp (∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), 8 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 242 * (Real.log (Y + 2)) ^ 100 := by
            have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y + 2) := by
              have he : Real.exp 1 ≤ Y + 2 := by linarith [Real.exp_one_lt_d9]
              simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
            have hmert : ∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (1 / (p : ℝ)) ≤
                12 * Real.log (Real.log (Y + 2)) + 30 := by
              have hfl : 3 ≤ max 3 ⌊Y⌋₊ := le_max_left _ _
              have hsub : PY.filter (fun p => ¬ (p ∣ N)) ⊆ (Finset.range (max 3 ⌊Y⌋₊ + 1)).filter Nat.Prime := by
                intro p hp
                have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
                have hpp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
              have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
                (sum_inv_primes_le_mertens (max 3 ⌊Y⌋₊) hfl)
              have hmax_le : ((max 3 ⌊Y⌋₊ : ℕ) : ℝ) ≤ Y + 2 := by
                have hflY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by linarith)
                rcases le_total 3 ⌊Y⌋₊ with hle | hge
                · rw [max_eq_right hle]; linarith
                · rw [max_eq_left hge]; push_cast; linarith
              have hlog1 : 0 < Real.log ((max 3 ⌊Y⌋₊ : ℕ) : ℝ) :=
                Real.log_pos (by exact_mod_cast (show 1 < max 3 ⌊Y⌋₊ by omega))
              have hlog2 : Real.log (Real.log ((max 3 ⌊Y⌋₊ : ℕ) : ℝ)) ≤ Real.log (Real.log (Y + 2)) :=
                Real.log_le_log hlog1 (Real.log_le_log (by positivity) hmax_le)
              linarith
            have hsum8 : ∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (8 / (p : ℝ)) ≤
                100 * Real.log (Real.log (Y + 2)) + 242 := by
              have hrew8 : ∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (8 / (p : ℝ)) =
                  8 * ∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (1 / (p : ℝ)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
              have hL2_nn : 0 ≤ Real.log (Real.log (Y + 2)) := Real.log_nonneg hlogY_ge1
              rw [hrew8]; linarith
            calc Real.exp (∑ p ∈ PY.filter (fun p => ¬ (p ∣ N)), (8 / (p : ℝ)))
                ≤ Real.exp (100 * Real.log (Real.log (Y + 2)) + 242) := Real.exp_le_exp.mpr hsum8
              _ = Real.exp 242 * Real.exp (100 * Real.log (Real.log (Y + 2))) := by rw [Real.exp_add, mul_comm]
              _ = Real.exp 242 * (Real.log (Y + 2)) ^ 100 := by
                  rw [show (100 : ℝ) * Real.log (Real.log (Y + 2)) = ((100 : ℕ) : ℝ) * Real.log (Real.log (Y + 2)) by norm_num,
                      ← Real.log_pow, Real.exp_log (pow_pos (by linarith) 100)]
    have hmul := mul_le_mul hA hB (Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le
      have : 0 ≤ hN_e p / ((p : ℝ) - 1) := div_nonneg (hh_nn p) (by linarith)
      linarith) (Real.exp_pos _).le
    linarith
  -- Combine Step 1 and Step 2
  calc ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) * ∑' d : ℕ, (if Q₀ < (d : ℝ) then ‖BdTerm d e N‖ else 0)
      ≤ ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) *
          (Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp 8 *
            Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) *
            ∏ p ∈ e.primeFactors, hN_e p) :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (htsum_e e (Finset.mem_Icc.mp he).1) (by positivity)
    _ = (Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp 8 * Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ))) *
          ∑ e ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (e : ℝ)) * ∏ p ∈ e.primeFactors, hN_e p := by
        rw [Finset.mul_sum (Finset.Icc 1 ⌊Y⌋₊)]; refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ (Q₀ ^ (-(1 / 2 : ℝ)) * Real.exp 8 * Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ))) *
          (Real.exp 242 * (Real.log (Y + 2)) ^ 100 * Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ))) :=
        mul_le_mul_of_nonneg_left he_sum (by positivity)
    _ = Real.exp 250 * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (Y + 2)) ^ 100 *
          Real.exp (6 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
        have h1 : Real.exp 8 * Real.exp 242 = Real.exp 250 := by rw [← Real.exp_add]; norm_num
        have h2 : Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) *
            Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) =
            Real.exp (6 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (Real.exp 8 * Real.exp 242) * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (Y + 2)) ^ 100 *
              (Real.exp (2 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ)) *
                Real.exp (4 * ∑ p ∈ N.primeFactors, 1 / Real.sqrt (p : ℝ))) := by ring
          _ = _ := by rw [h1, h2]
    _ ≤ Real.exp 250 * Q₀ ^ (-(1 / 2 : ℝ)) * (Real.log (Y + 2)) ^ 100 *
          Real.exp (24 * Real.sqrt (Real.log ((N : ℝ) + 2))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [sum_inv_sqrt_primeFactors_le N hN]

end
end KcOmegaVeryShortAsymptotic.MajorArcs
