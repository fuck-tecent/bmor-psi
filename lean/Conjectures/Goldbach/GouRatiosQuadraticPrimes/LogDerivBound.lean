import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.BetaTools
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianConv
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.ThetaGrowth

/-!
# Nonvanishing on `Re s = 1` and GRH polynomial bound for `L_k' / L_k`

Proves:
1. Exact fiber sum `∑_{w ∈ Q1, N w = m} lambdaQ1 w = vonMangoldt m * (1 + (cdFun m).re)`.
2. `∑'_{w : Q1} lambdaQ1 w * (N w)^(-σ) = (-ζ'(σ)/ζ(σ) - B'(σ)/B(σ)).re`, hence
   `(σ - 1) * ∑'_{w : Q1} lambdaQ1 w * (N w)^(-σ) → 1` as `σ → 1⁺`.
3. Nonvanishing `L_k(1 + i t) ≠ 0` for all `k ≥ 1, t : ℝ` via the 3-4-1 trigonometric inequality.
4. Polynomial log-derivative bound `‖L_k'(s) / L_k(s)‖ ≤ C * (1 + k + |s.im|)` for `Re s ≥ 1/2 + η`
   under GRH for `L_k`, via `landau_logDeriv_le_of_ne_zero` and `norm_L_le_of_half_le_re`.
-/

open Complex Set Filter Topology MeasureTheory

namespace GouQuadPrimes

/-- Helper: `cdFun (p ^ e)` real value for prime powers. -/
lemma cdFun_re_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    (cdFun (p ^ e)).re =
      if p = 2 then 0 else if p % 4 = 1 then 1 else (-1 : ℝ) ^ e := by
  have hchi := chi4_apply_nat (p ^ e)
  have hpow : chi4 ((p ^ e : ℕ) : ZMod 4) = (chi4 (p : ZMod 4)) ^ e := by
    rw [Nat.cast_pow, map_pow]
  rw [hpow, chi4_apply_nat p] at hchi
  have hcd : cdFun (p ^ e) = (cdFun p) ^ e := hchi.symm
  rw [hcd]
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : cdFun 2 = 0 := by simp [cdFun]
    rw [h2, zero_pow (by omega)]; simp
  · have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      have hodd : p % 2 = 1 := by
        have := hp.eq_two_or_odd
        omega
      omega
    rcases hmod with h1 | h3
    · have hcd1 : cdFun p = 1 := by simp [cdFun, h1]
      simp [hp2, h1, hcd1]
    · have hcd3 : cdFun p = -1 := by simp [cdFun, h3]
      have hne1 : p % 4 ≠ 1 := by omega
      simp only [hp2, ↓reduceIte, hne1, hcd3]
      have : ((-1 : ℂ) ^ e) = (((-1 : ℝ) ^ e : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]

/-- Any Gaussian integer whose norm is a rational prime `p` is irreducible. -/
lemma irreducible_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : Nat.Prime p)
    (hnorm : π.norm.natAbs = p) : Irreducible π := by
  have hnu : ¬ IsUnit π := by
    intro hu
    have h1 := (isUnit_iff_norm_eq_one π).mp hu
    have : π.norm.natAbs = 1 := by rw [h1]; rfl
    rw [hnorm] at this
    exact hp.ne_one this
  refine ⟨hnu, fun a b hab => ?_⟩
  have hn := congrArg Zsqrtd.norm hab
  rw [Zsqrtd.norm_mul] at hn
  have hmul : p = a.norm.natAbs * b.norm.natAbs := by
    have : (p : ℤ) = (a.norm.natAbs : ℤ) * (b.norm.natAbs : ℤ) := by
      rw [← hnorm, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
        GaussianInt.abs_natCast_norm, hn]
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul⟩ with ha1 | hap
  · left; exact (isUnit_iff_norm_eq_one a).mpr (by
      have := GaussianInt.abs_natCast_norm a; have := GaussianInt.norm_nonneg a; omega)
  · right
    have hb1 : b.norm.natAbs = 1 := by rw [hap] at hmul; have := hp.pos; nlinarith
    exact (isUnit_iff_norm_eq_one b).mpr (by
      have := GaussianInt.abs_natCast_norm b; have := GaussianInt.norm_nonneg b; omega)

/-- Any `w : Q1` with `lambdaQ1 w ≠ 0` has `w.1.norm.natAbs = p ^ e` for a prime `p` and `e ≥ 1`. -/
lemma exists_prime_pow_of_lambdaQ1_ne_zero {w : Q1} (hw : lambdaQ1 w ≠ 0) :
    ∃ (π : Q1) (e : ℕ), Irreducible π.1 ∧ 1 ≤ e ∧ pfacQ1 w = Multiset.replicate e π ∧
      w.1.norm.natAbs = π.1.norm.natAbs ^ e := by
  have hcard : (pfacQ1 w).toFinset.card = 1 := by
    by_contra hne; exact hw (by simp [lambdaQ1, hne])
  obtain ⟨π, hπ_eq⟩ := Finset.card_eq_one.mp hcard
  have hπmem : π ∈ pfacQ1 w := Multiset.mem_toFinset.mp (by rw [hπ_eq]; exact Finset.mem_singleton_self π)
  set e := (pfacQ1 w).count π
  have he1 : 1 ≤ e := Multiset.count_pos.mpr hπmem
  have hpf : pfacQ1 w = Multiset.replicate e π := by
    ext q
    by_cases hq : q = π
    · subst hq; simp [e]
    · have hqn : q ∉ pfacQ1 w := by
        intro hq'; have : q ∈ (pfacQ1 w).toFinset := Multiset.mem_toFinset.mpr hq'
        rw [hπ_eq, Finset.mem_singleton] at this; exact hq this
      rw [Multiset.count_eq_zero.mpr hqn, Multiset.count_replicate, if_neg (Ne.symm hq)]
  have hnorm : w.1.norm.natAbs = π.1.norm.natAbs ^ e := by
    rw [← prodQ1_pfacQ1 w, hpf, natAbs_norm_prodQ1]; simp
  exact ⟨π, e, pfacQ1_irreducible hπmem, he1, hpf, hnorm⟩

private lemma gaussian_dvd_of_norm {p : ℕ} {π : Q1} (hirr : Irreducible π.1)
    (hcase : π.1.norm.natAbs = p ∨ π.1.norm.natAbs = p ^ 2) :
    π.1 ∣ (p : GaussianInt) := by
  have hdvd_n : π.1 ∣ ((π.1.norm.natAbs : ℕ) : GaussianInt) := by
    refine ⟨star π.1, ?_⟩
    have hcast : ((π.1.norm.natAbs : ℕ) : GaussianInt) = (π.1.norm : GaussianInt) := by
      rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]
    rw [hcast, Zsqrtd.norm_eq_mul_conj]
  rcases hcase with h1 | h2
  · rwa [h1] at hdvd_n
  · rw [h2, Nat.cast_pow] at hdvd_n
    exact hirr.prime.dvd_of_dvd_pow hdvd_n

private lemma replicate_toFinset_eq_singleton {α : Type*} [DecidableEq α] {e : ℕ} (he : 1 ≤ e) (x : α) :
    (Multiset.replicate e x).toFinset = {x} := by
  ext q
  simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

private lemma pfac_replicate_eq {π : Q1} (hirr : Irreducible π.1) (e : ℕ) :
    pfacQ1 (prodQ1 (Multiset.replicate e π)) = Multiset.replicate e π :=
  pfacQ1_prodQ1 (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; exact hirr)

private lemma mem_fiber_S_iff (p e : ℕ) (w : Q1) :
    w ∈ ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1) ↔
      w.1.norm.natAbs = p ^ e ∧ (pfacQ1 w).toFinset.card = 1 := by
  simp only [Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨hn, hc⟩
    refine ⟨⟨mem_boxQ1_of_norm_le ?_, hn⟩, hc⟩
    rw [← GaussianInt.abs_natCast_norm, hn]

private lemma factor_in_fiber_S {p e : ℕ} (hp : Nat.Prime p) (he1 : 1 ≤ e) {w : Q1}
    (hw : w.1.norm.natAbs = p ^ e ∧ (pfacQ1 w).toFinset.card = 1) :
    ∃ (π : Q1) (k : ℕ), Irreducible π.1 ∧ 1 ≤ k ∧
      pfacQ1 w = Multiset.replicate k π ∧ π.1.norm.natAbs ^ k = p ^ e ∧
      (π.1.norm.natAbs = p ∨ π.1.norm.natAbs = p ^ 2) := by
  obtain ⟨hn, hc⟩ := hw
  have hne0 : lambdaQ1 w ≠ 0 := by
    obtain ⟨π, hπ⟩ := Finset.card_eq_one.mp hc
    have hirr : Irreducible π.1 := pfacQ1_irreducible
      (Multiset.mem_toFinset.mp (by rw [hπ]; exact Finset.mem_singleton_self π))
    have hge2 : 2 ≤ π.1.norm.natAbs := by
      have hpos := isQ1_norm_pos π.2
      have hne1 : π.1.norm ≠ 1 := fun h => hirr.not_isUnit ((isUnit_iff_norm_eq_one _).mpr h)
      omega
    simp only [lambdaQ1, hc, ↓reduceIte, hπ, Finset.sum_singleton]
    exact (Real.log_pos (by exact_mod_cast hge2)).ne'
  obtain ⟨π, k, hirr, hk1, hpf, hwn⟩ := exists_prime_pow_of_lambdaQ1_ne_zero hne0
  obtain ⟨q, hq, hqcase⟩ := norm_irreducible_gaussian hirr
  have hqp : q = p := by
    have hqdvd : q ∣ p ^ e := by
      rw [← hn, hwn]
      have hq1 : q ∣ π.1.norm.natAbs := by
        rcases hqcase with h1 | h2
        · rw [h1]
        · rw [h2]; exact dvd_pow_self q (by norm_num)
      exact hq1.trans (dvd_pow_self _ (by omega))
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)
  subst hqp
  exact ⟨π, k, hirr, hk1, hpf, by rw [← hwn, hn], hqcase⟩

private lemma eq_of_dvd_prime_norm {p : ℕ} (hp : Nat.Prime p) {π π₀ : Q1}
    (hirr : Irreducible π.1) (hπ₀_norm : π₀.1.norm.natAbs = p) (hdvd : π.1 ∣ π₀.1) :
    π = π₀ := by
  obtain ⟨r, hr⟩ := hdvd
  have hnr : r.norm.natAbs = 1 := by
    have hn := congrArg Zsqrtd.norm hr
    rw [Zsqrtd.norm_mul] at hn
    have hnat : p = π.1.norm.natAbs * r.norm.natAbs := by
      have : (p : ℤ) = (π.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
        rw [← hπ₀_norm, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
          GaussianInt.abs_natCast_norm, hn]
      exact_mod_cast this
    rcases hp.eq_one_or_self_of_dvd π.1.norm.natAbs ⟨r.norm.natAbs, hnat⟩ with h1' | hp'
    · exfalso
      exact hirr.not_isUnit ((isUnit_iff_norm_eq_one _).mpr (by
        have := GaussianInt.abs_natCast_norm π.1; have := GaussianInt.norm_nonneg π.1; omega))
    · rw [hp'] at hnat; have := hp.pos; nlinarith
  have hunit : IsUnit r := (isUnit_iff_norm_eq_one r).mpr (by
    have := GaussianInt.abs_natCast_norm r; have := GaussianInt.norm_nonneg r; omega)
  exact Subtype.ext (isQ1_eq_of_associated π.2 π₀.2 ⟨hunit.unit, hr.symm⟩)

private lemma sum_lambdaQ1_fiber_two {e : ℕ} (he1 : 1 ≤ e) :
    ∑ w ∈ ((boxQ1 (2 ^ e)).filter (fun w => w.1.norm.natAbs = 2 ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1), lambdaQ1 w = Real.log 2 := by
  let π₀ : Q1 := ⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩
  have hπ₀_norm : π₀.1.norm.natAbs = 2 := by decide
  have hπ₀_irr : Irreducible π₀.1 := irreducible_of_norm_prime Nat.prime_two hπ₀_norm
  let w₀ : Q1 := prodQ1 (Multiset.replicate e π₀)
  have hS_eq : ((boxQ1 (2 ^ e)).filter (fun w => w.1.norm.natAbs = 2 ^ e)).filter
      (fun w => (pfacQ1 w).toFinset.card = 1) = {w₀} := by
    ext w
    rw [Finset.mem_singleton, mem_fiber_S_iff]
    constructor
    · intro hw_pair
      obtain ⟨π, k, hirr, _, hpf, hpow, hcase⟩ := factor_in_fiber_S Nat.prime_two he1 hw_pair
      have hdvd2 : π.1 ∣ (2 : GaussianInt) := gaussian_dvd_of_norm hirr hcase
      have h2eq : (2 : GaussianInt) = π₀.1 * (⟨0, -1⟩ * π₀.1) := by ext <;> decide
      rw [h2eq] at hdvd2
      have hdvd_π₀ : π.1 ∣ π₀.1 := by
        rcases hirr.prime.dvd_or_dvd hdvd2 with h | h
        · exact h
        · rcases hirr.prime.dvd_or_dvd h with hu | h2
          · exfalso
            have hunit : IsUnit (⟨0, -1⟩ : GaussianInt) := (isUnit_iff_norm_eq_one _).mpr (by decide)
            exact hirr.not_isUnit (isUnit_of_dvd_unit hu hunit)
          · exact h2
      have hπ_eq_π₀ : π = π₀ := eq_of_dvd_prime_norm Nat.prime_two hirr hπ₀_norm hdvd_π₀
      subst hπ_eq_π₀
      rw [hπ₀_norm] at hpow
      have hke : k = e := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
      subst hke
      rw [← prodQ1_pfacQ1 w, hpf]
    · rintro rfl
      refine ⟨?_, by rw [pfac_replicate_eq hπ₀_irr e, replicate_toFinset_eq_singleton he1, Finset.card_singleton]⟩
      rw [natAbs_norm_prodQ1]; simp [hπ₀_norm]
  rw [hS_eq, Finset.sum_singleton]
  simp only [lambdaQ1, w₀, pfac_replicate_eq hπ₀_irr e, replicate_toFinset_eq_singleton he1,
    Finset.card_singleton, ↓reduceIte, Finset.sum_singleton, hπ₀_norm, Nat.cast_ofNat]

private lemma sum_lambdaQ1_fiber_mod1 {p e : ℕ} (hp : Nat.Prime p) (h1 : p % 4 = 1) (he1 : 1 ≤ e) :
    ∑ w ∈ ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1), lambdaQ1 w = Real.log (p : ℝ) * (1 + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha_pos : 0 < a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hab; simp at hab
    have : b ∣ p := ⟨b, by rw [← hab]; ring⟩
    rcases hp.eq_one_or_self_of_dvd b this with hb1 | hbp
    · subst hb1; simp at hab; exact hp.ne_one hab.symm
    · subst hbp; nlinarith [hp.two_le]
  have hb_pos : 0 < b := by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hab; simp at hab
    have : a ∣ p := ⟨a, by rw [← hab]; ring⟩
    rcases hp.eq_one_or_self_of_dvd a this with ha1 | hap
    · subst ha1; simp at hab; exact hp.ne_one hab.symm
    · subst hap; nlinarith [hp.two_le]
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    have : p = 2 * a ^ 2 := by linarith
    omega
  let π₁ : Q1 := ⟨⟨(a : ℤ), (b : ℤ)⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  let π₂ : Q1 := ⟨⟨(b : ℤ), (a : ℤ)⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  have hπ₁_norm : π₁.1.norm.natAbs = p := by
    have : π₁.1.norm = (p : ℤ) := by
      change (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt).norm = (p : ℤ)
      rw [norm_gaussian_eq]; dsimp; exact_mod_cast hab
    have h2 : (π₁.1.norm.natAbs : ℤ) = (p : ℤ) := by rw [GaussianInt.abs_natCast_norm, this]
    exact_mod_cast h2
  have hπ₂_norm : π₂.1.norm.natAbs = p := by
    have : π₂.1.norm = (p : ℤ) := by
      change (⟨(b : ℤ), (a : ℤ)⟩ : GaussianInt).norm = (p : ℤ)
      rw [norm_gaussian_eq]; dsimp; exact_mod_cast (by linarith : b ^ 2 + a ^ 2 = p)
    have h2 : (π₂.1.norm.natAbs : ℤ) = (p : ℤ) := by rw [GaussianInt.abs_natCast_norm, this]
    exact_mod_cast h2
  have hπ₁_irr : Irreducible π₁.1 := irreducible_of_norm_prime hp hπ₁_norm
  have hπ₂_irr : Irreducible π₂.1 := irreducible_of_norm_prime hp hπ₂_norm
  have hπ_ne : π₁ ≠ π₂ := by
    intro heq
    have := congrArg (fun w : Q1 => w.1.re) heq
    dsimp [π₁, π₂] at this
    exact hab_ne (by omega)
  let w₁ : Q1 := prodQ1 (Multiset.replicate e π₁)
  let w₂ : Q1 := prodQ1 (Multiset.replicate e π₂)
  have hw_ne : w₁ ≠ w₂ := by
    intro heq
    have hrep : Multiset.replicate e π₁ = Multiset.replicate e π₂ := by
      rw [← pfac_replicate_eq hπ₁_irr e, ← pfac_replicate_eq hπ₂_irr e]
      exact congrArg pfacQ1 heq
    have hmem : π₁ ∈ Multiset.replicate e π₂ := by
      rw [← hrep]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    exact hπ_ne (Multiset.mem_replicate.mp hmem).2
  have hpeq : (p : GaussianInt) = π₁.1 * (⟨0, -1⟩ * π₂.1) := by
    have hrot : (⟨0, -1⟩ : GaussianInt) * π₂.1 = star π₁.1 := by
      ext <;> simp [π₁, π₂]
    rw [hrot, ← Zsqrtd.norm_eq_mul_conj π₁.1]
    have hpn : (π₁.1.norm : GaussianInt) = (p : GaussianInt) := by
      rw [← Int.cast_natCast (R := GaussianInt), ← hπ₁_norm, GaussianInt.abs_natCast_norm]
    exact hpn.symm
  have hS_eq : ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
      (fun w => (pfacQ1 w).toFinset.card = 1) = {w₁, w₂} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_fiber_S_iff]
    constructor
    · intro hw_pair
      obtain ⟨π, k, hirr, _, hpf, hpow, hcase⟩ := factor_in_fiber_S hp he1 hw_pair
      have hdvd_p : π.1 ∣ (p : GaussianInt) := gaussian_dvd_of_norm hirr hcase
      rw [hpeq] at hdvd_p
      have hcases : π = π₁ ∨ π = π₂ := by
        rcases hirr.prime.dvd_or_dvd hdvd_p with h | h
        · exact Or.inl (eq_of_dvd_prime_norm hp hirr hπ₁_norm h)
        · rcases hirr.prime.dvd_or_dvd h with hu | h2
          · exfalso
            have hunit : IsUnit (⟨0, -1⟩ : GaussianInt) := (isUnit_iff_norm_eq_one _).mpr (by decide)
            exact hirr.not_isUnit (isUnit_of_dvd_unit hu hunit)
          · exact Or.inr (eq_of_dvd_prime_norm hp hirr hπ₂_norm h2)
      rcases hcases with rfl | rfl
      · left
        rw [hπ₁_norm] at hpow
        have hke : k = e := Nat.pow_right_injective hp.two_le hpow
        subst hke; rw [← prodQ1_pfacQ1 w, hpf]
      · right
        rw [hπ₂_norm] at hpow
        have hke : k = e := Nat.pow_right_injective hp.two_le hpow
        subst hke; rw [← prodQ1_pfacQ1 w, hpf]
    · rintro (rfl | rfl)
      · refine ⟨?_, by rw [pfac_replicate_eq hπ₁_irr e, replicate_toFinset_eq_singleton he1, Finset.card_singleton]⟩
        rw [natAbs_norm_prodQ1]; simp [hπ₁_norm]
      · refine ⟨?_, by rw [pfac_replicate_eq hπ₂_irr e, replicate_toFinset_eq_singleton he1, Finset.card_singleton]⟩
        rw [natAbs_norm_prodQ1]; simp [hπ₂_norm]
  rw [hS_eq, Finset.sum_pair hw_ne]
  simp only [lambdaQ1, w₁, w₂, pfac_replicate_eq hπ₁_irr e, pfac_replicate_eq hπ₂_irr e,
    replicate_toFinset_eq_singleton he1, Finset.card_singleton, ↓reduceIte,
    Finset.sum_singleton, hπ₁_norm, hπ₂_norm]
  ring

private lemma no_gaussian_norm_of_mod4_eq_three {p : ℕ} (h3 : p % 4 = 3) (g : GaussianInt) :
    g.norm.natAbs ≠ p := by
  intro hgn
  have h1 : g.re ^ 2 + g.im ^ 2 = (p : ℤ) := by
    rw [← norm_gaussian_eq, ← GaussianInt.abs_natCast_norm, hgn]
  have hmod4 : (g.re ^ 2 + g.im ^ 2) % 4 = 3 := by rw [h1]; omega
  have hre_sq : g.re ^ 2 % 4 = 0 ∨ g.re ^ 2 % 4 = 1 := by
    have hsq : g.re ^ 2 % 4 = (g.re % 4) ^ 2 % 4 := by rw [sq, Int.mul_emod, sq]
    have : g.re % 4 = 0 ∨ g.re % 4 = 1 ∨ g.re % 4 = 2 ∨ g.re % 4 = 3 := by omega
    rcases this with h | h | h | h <;> (rw [h] at hsq; omega)
  have him_sq : g.im ^ 2 % 4 = 0 ∨ g.im ^ 2 % 4 = 1 := by
    have hsq : g.im ^ 2 % 4 = (g.im % 4) ^ 2 % 4 := by rw [sq, Int.mul_emod, sq]
    have : g.im % 4 = 0 ∨ g.im % 4 = 1 ∨ g.im % 4 = 2 ∨ g.im % 4 = 3 := by omega
    rcases this with h | h | h | h <;> (rw [h] at hsq; omega)
  omega

private lemma irreducible_of_prime_mod4_eq_three {p : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) :
    Irreducible (⟨(p : ℤ), 0⟩ : GaussianInt) := by
  have hnorm : (⟨(p : ℤ), 0⟩ : GaussianInt).norm.natAbs = p ^ 2 := by
    have h1 : (⟨(p : ℤ), 0⟩ : GaussianInt).norm = (p : ℤ) ^ 2 := by rw [norm_gaussian_eq]; simp
    have h2 : ((⟨(p : ℤ), 0⟩ : GaussianInt).norm.natAbs : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      rw [GaussianInt.abs_natCast_norm, h1]; push_cast; ring
    exact_mod_cast h2
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (isUnit_iff_norm_eq_one _).mp hu
    have : (⟨(p : ℤ), 0⟩ : GaussianInt).norm.natAbs = 1 := by rw [h1]; rfl
    rw [hnorm] at this; nlinarith [hp.two_le]
  · have hn := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul] at hn
    have hnat : p ^ 2 = a.norm.natAbs * b.norm.natAbs := by
      have : ((p ^ 2 : ℕ) : ℤ) = (a.norm.natAbs : ℤ) * (b.norm.natAbs : ℤ) := by
        rw [← hnorm, GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
          GaussianInt.abs_natCast_norm, hn]
      exact_mod_cast this
    obtain ⟨r, hrle, hreq⟩ := (Nat.dvd_prime_pow hp).mp ⟨b.norm.natAbs, hnat⟩
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · left
      rw [pow_zero] at hreq
      exact (isUnit_iff_norm_eq_one a).mpr (by
        have hna := GaussianInt.abs_natCast_norm a; have hnn := GaussianInt.norm_nonneg a; omega)
    · exfalso
      rw [pow_one] at hreq
      exact no_gaussian_norm_of_mod4_eq_three h3 a hreq
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [hreq] at hnat; have hp2pos : 0 < p ^ 2 := pow_pos hp.pos 2; nlinarith
      exact (isUnit_iff_norm_eq_one b).mpr (by
        have hnb := GaussianInt.abs_natCast_norm b; have hnn := GaussianInt.norm_nonneg b; omega)

private lemma sum_lambdaQ1_fiber_mod3 {p e : ℕ} (hp : Nat.Prime p) (h3 : p % 4 = 3) (he1 : 1 ≤ e) :
    ∑ w ∈ ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1), lambdaQ1 w = Real.log (p : ℝ) * (1 + (-1 : ℝ) ^ e) := by
  let πp : Q1 := ⟨⟨(p : ℤ), 0⟩, ⟨by dsimp; have := hp.pos; omega, by dsimp; omega⟩⟩
  have hπp_norm : πp.1.norm.natAbs = p ^ 2 := by
    have h1 : πp.1.norm = (p : ℤ) ^ 2 := by rw [norm_gaussian_eq]; simp [πp]
    have h2 : (πp.1.norm.natAbs : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
      rw [GaussianInt.abs_natCast_norm, h1]; push_cast; ring
    exact_mod_cast h2
  have hπp_irr : Irreducible πp.1 := irreducible_of_prime_mod4_eq_three hp h3
  by_cases hev : Even e
  · obtain ⟨j, hj⟩ := hev
    have hj1 : 1 ≤ j := by omega
    let wp : Q1 := prodQ1 (Multiset.replicate j πp)
    have hS_eq : ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1) = {wp} := by
      ext w
      rw [Finset.mem_singleton, mem_fiber_S_iff]
      constructor
      · intro hw_pair
        obtain ⟨π, k, hirr, _, hpf, hpow, hcase⟩ := factor_in_fiber_S hp he1 hw_pair
        have hnorm_p2 : π.1.norm.natAbs = p ^ 2 :=
          hcase.resolve_left (no_gaussian_norm_of_mod4_eq_three h3 π.1)
        have hdvd_p : π.1 ∣ πp.1 := gaussian_dvd_of_norm hirr (Or.inr hnorm_p2)
        obtain ⟨r, hr⟩ := hdvd_p
        have hnr : r.norm.natAbs = 1 := by
          have hn := congrArg Zsqrtd.norm hr
          rw [Zsqrtd.norm_mul] at hn
          have hnat : p ^ 2 = p ^ 2 * r.norm.natAbs := by
            have h1 : (πp.1.norm.natAbs : ℤ) = (π.1.norm.natAbs : ℤ) * (r.norm.natAbs : ℤ) := by
              rw [GaussianInt.abs_natCast_norm, GaussianInt.abs_natCast_norm,
                GaussianInt.abs_natCast_norm, hn]
            rw [hπp_norm, hnorm_p2] at h1
            exact_mod_cast h1
          have := pow_pos hp.pos 2; nlinarith
        have hunit : IsUnit r := (isUnit_iff_norm_eq_one r).mpr (by
          have := GaussianInt.abs_natCast_norm r; have := GaussianInt.norm_nonneg r; omega)
        have hπ_eq : π = πp := Subtype.ext (isQ1_eq_of_associated π.2 πp.2 ⟨hunit.unit, hr.symm⟩)
        subst hπ_eq
        rw [hπp_norm, ← pow_mul] at hpow
        have h2ke : 2 * k = e := Nat.pow_right_injective hp.two_le hpow
        have hkj : k = j := by omega
        subst hkj; rw [← prodQ1_pfacQ1 w, hpf]
      · rintro rfl
        refine ⟨?_, by rw [pfac_replicate_eq hπp_irr j, replicate_toFinset_eq_singleton hj1, Finset.card_singleton]⟩
        rw [natAbs_norm_prodQ1]; simp [hπp_norm, ← pow_mul, show 2 * j = e by omega]
    rw [hS_eq, Finset.sum_singleton]
    simp only [lambdaQ1, wp, pfac_replicate_eq hπp_irr j, replicate_toFinset_eq_singleton hj1,
      Finset.card_singleton, ↓reduceIte, Finset.sum_singleton, hπp_norm, Nat.cast_pow,
      Real.log_pow, Nat.cast_ofNat]
    rw [Even.neg_one_pow ⟨j, hj⟩]
    ring
  · have hodd : Odd e := Nat.not_even_iff_odd.mp hev
    have hS_empty : ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
        (fun w => (pfacQ1 w).toFinset.card = 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨π, k, _, _, _, hpow, hcase⟩ := factor_in_fiber_S hp he1 ((mem_fiber_S_iff p e w).mp hw)
      have hnorm_p2 : π.1.norm.natAbs = p ^ 2 :=
        hcase.resolve_left (no_gaussian_norm_of_mod4_eq_three h3 π.1)
      rw [hnorm_p2, ← pow_mul] at hpow
      have h2ke : 2 * k = e := Nat.pow_right_injective hp.two_le hpow
      exact hev ⟨k, by omega⟩
    rw [hS_empty, Finset.sum_empty, Odd.neg_one_pow hodd]
    ring

/-- Exact fiber sum of `lambdaQ1` over `Q1` elements of norm `m`. -/
lemma sum_lambdaQ1_fiber (m : ℕ) :
    ∑ w ∈ (boxQ1 m).filter (fun w => w.1.norm.natAbs = m), lambdaQ1 w =
      ArithmeticFunction.vonMangoldt m * (1 + (cdFun m).re) := by
  by_cases hm_pp : IsPrimePow m
  · obtain ⟨p, e, hp_nat, he_pos, rfl⟩ := hm_pp
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
    have he1 : 1 ≤ e := he_pos
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp, cdFun_re_prime_pow hp he1]
    have hfilt : ∑ w ∈ (boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e), lambdaQ1 w =
        ∑ w ∈ ((boxQ1 (p ^ e)).filter (fun w => w.1.norm.natAbs = p ^ e)).filter
          (fun w => (pfacQ1 w).toFinset.card = 1), lambdaQ1 w := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold lambdaQ1; split_ifs <;> rfl
    rw [hfilt]
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte, add_zero, mul_one, Nat.cast_ofNat]
      exact sum_lambdaQ1_fiber_two he1
    · simp only [hp2, ↓reduceIte]
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
        have := hp.eq_two_or_odd; omega
      rcases hmod with h1 | h3
      · simp only [h1, ↓reduceIte]
        exact sum_lambdaQ1_fiber_mod1 hp h1 he1
      · have hne1 : p % 4 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        exact sum_lambdaQ1_fiber_mod3 hp h3 he1
  · have hvm0 : ArithmeticFunction.vonMangoldt m = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hm_pp
    rw [hvm0, zero_mul]
    refine Finset.sum_eq_zero fun w hw => ?_
    by_contra hne0
    obtain ⟨π, k, hirr, hk1, _, hwn⟩ := exists_prime_pow_of_lambdaQ1_ne_zero hne0
    obtain ⟨p, hp, hcase⟩ := norm_irreducible_gaussian hirr
    have hm_eq : m = w.1.norm.natAbs := (Finset.mem_filter.mp hw).2.symm
    apply hm_pp
    rcases hcase with h1 | h2
    · exact ⟨p, k, hp.prime, by omega, by rw [hm_eq, hwn, h1]⟩
    · exact ⟨p, 2 * k, hp.prime, by omega, by rw [hm_eq, hwn, h2, ← pow_mul]⟩

private lemma summable_lambdaQ1_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun w : Q1 => lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
  set δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ' : 1 < σ - δ := by dsimp [δ]; linarith
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (lambdaQ1_nonneg w) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (fun w => ?_) ((summable_Q1_rpow_neg hσ').mul_left (1 / δ))
  have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos w.2
  have hlog : Real.log ((w.1.norm.natAbs : ℕ) : ℝ) ≤ (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
    rw [Real.log_rpow hpos] at h
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  calc
    lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)
      ≤ ((1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right ((lambdaQ1_le_log w).trans hlog) (Real.rpow_nonneg hpos.le _)
    _ = (1 / δ) * (((w.1.norm.natAbs : ℕ) : ℝ) ^ δ * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by ring
    _ = (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ - δ)) := by
        rw [← Real.rpow_add hpos]; congr 2; ring

private lemma tsum_fiber_lambdaQ1 (m : ℕ) (σ : ℝ) :
    (∑' w : { w : Q1 // w.1.norm.natAbs = m }, lambdaQ1 w.1 * ((w.1.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) =
      if m = 0 then (0 : ℝ) else
        (ArithmeticFunction.vonMangoldt m * (1 + (cdFun m).re)) * (m : ℝ) ^ (-σ) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : IsEmpty { w : Q1 // w.1.norm.natAbs = 0 } :=
      ⟨fun w => (isQ1_natAbs_norm_pos w.1.2).ne' w.2⟩
    simp
  · simp only [hm0, ↓reduceIte]
    let e : { w : Q1 // w.1.norm.natAbs = m } ≃
        { w : Q1 // w ∈ (boxQ1 m).filter (fun w => w.1.norm.natAbs = m) } :=
      { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr
          ⟨mem_boxQ1_of_norm_le (by rw [← GaussianInt.abs_natCast_norm, w.2]), w.2⟩⟩
        invFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e.symm, tsum_fintype]
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort ((boxQ1 m).filter (fun w => w.1.norm.natAbs = m))
      (fun w => lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ))]
    have hterm : ∀ w ∈ (boxQ1 m).filter (fun w => w.1.norm.natAbs = m),
        lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) = lambdaQ1 w * (m : ℝ) ^ (-σ) := by
      intro w hw; rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_lambdaQ1_fiber m]

private lemma tsum_Q1_eq_tsum_nat_of_fiber {f : Q1 → ℝ} {g : ℕ → ℝ}
    (hf : Summable f)
    (hfib : ∀ m : ℕ, (∑' w : { w : Q1 // w.1.norm.natAbs = m }, f w.1) = g m) :
    (∑' w : Q1, f w) = ∑' m : ℕ, g m := by
  have hhs_sig : HasSum (fun x : Σ m : ℕ, { w : Q1 // w.1.norm.natAbs = m } => f x.2.1) (∑' w : Q1, f w) :=
    (Equiv.hasSum_iff (Equiv.sigmaFiberEquiv (fun w : Q1 => w.1.norm.natAbs))).mpr hf.hasSum
  have hhs_nat : HasSum g (∑' w : Q1, f w) :=
    hhs_sig.sigma (fun m => by
      rw [← hfib m]
      exact (hf.comp_injective Subtype.val_injective).hasSum)
  exact hhs_nat.tsum_eq.symm

private lemma tsum_lambdaQ1_eq_tsum_nat {σ : ℝ} (hσ : 1 < σ) :
    (∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) =
      ∑' m : ℕ, if m = 0 then (0 : ℝ) else
        (ArithmeticFunction.vonMangoldt m * (1 + (cdFun m).re)) * (m : ℝ) ^ (-σ) :=
  tsum_Q1_eq_tsum_nat_of_fiber (summable_lambdaQ1_rpow_neg hσ) (fun m => tsum_fiber_lambdaQ1 m σ)

/-- Identity `∑'_{w : Q1} lambdaQ1 w * (Nw)^(-σ) = (-ζ'(σ)/ζ(σ) - B'(σ)/B(σ)).re` for real `σ > 1`. -/
lemma tsum_lambdaQ1_real_eq {B : ℂ → ℂ} (hB : BetaCond B) {σ : ℝ} (hσ : 1 < σ) :
    (∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) =
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)) -
        deriv B (σ : ℂ) / B (σ : ℂ)).re := by
  rw [tsum_lambdaQ1_eq_tsum_nat hσ]
  have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
  have hZ := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hB_eq : B = chi4.LFunction := funext (beta_eq_LFunction_chi4 hB)
  have hL_chi4 : LSeries (fun n : ℕ => chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
      -(deriv B (σ : ℂ) / B (σ : ℂ)) := by
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq chi4 hs_re
    have hL_eq : LSeries (fun n : ℕ => chi4 (n : ZMod 4)) =ᶠ[𝓝 (σ : ℂ)] B := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs_re] with z hz
      rw [hB_eq, DirichletCharacter.LFunction_eq_LSeries chi4 hz]
    rw [hL_eq.deriv_eq, hL_eq.eq_of_nhds, neg_div] at h1
    exact h1
  have hsum_Z := ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
  have hsum_B := DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi4 hs_re
  have hterm_re : ∀ m : ℕ,
      (if m = 0 then (0 : ℝ) else (ArithmeticFunction.vonMangoldt m * (1 + (cdFun m).re)) * (m : ℝ) ^ (-σ)) =
      (LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re +
      (LSeries.term (fun n : ℕ => chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re := by
    intro m
    by_cases hm0 : m = 0
    · simp [hm0, LSeries.term]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      simp only [hm0, ↓reduceIte, LSeries.term, chi4_apply_nat]
      have hcpow : ((m : ℂ) ^ (-(σ : ℂ))) = (((m : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hm_pos.le]
      have hdiv : ∀ c : ℂ, c / (m : ℂ) ^ (σ : ℂ) = c * (((m : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        intro c
        rw [div_eq_mul_inv, ← Complex.cpow_neg, hcpow]
      rw [hdiv, hdiv, Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hfun_eq : (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else (ArithmeticFunction.vonMangoldt m * (1 + (cdFun m).re)) * (m : ℝ) ^ (-σ)) =
      fun m : ℕ =>
        (LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re +
        (LSeries.term (fun n : ℕ => chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re :=
    funext hterm_re
  rw [hfun_eq]
  have hZ_hs : HasSum (fun m : ℕ => (LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re)
      (LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re :=
    Complex.reCLM.hasSum hsum_Z.hasSum
  have hB_hs : HasSum (fun m : ℕ => (LSeries.term (fun n : ℕ => chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) m).re)
      (LSeries (fun n : ℕ => chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re :=
    Complex.reCLM.hasSum hsum_B.hasSum
  rw [(hZ_hs.add hB_hs).tsum_eq, hZ, hL_chi4, neg_div]
  simp only [Complex.add_re, Complex.neg_re, sub_eq_add_neg]

/-- Asymptotic `(σ - 1) * ∑_{w ∈ Q1} Λ_F(w) (Nw)^(-σ) → 1` as `σ → 1⁺`. -/
lemma tendsto_sub_one_mul_tsum_lambdaQ1 {B : ℂ → ℂ} (hB : BetaCond B) :
    Tendsto (fun σ : ℝ => (σ - 1) * ∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hZ_lim : Tendsto (fun σ : ℝ =>
      (((σ - 1 : ℝ) : ℂ) * -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    obtain ⟨ρ, hρ, hZ_diff⟩ := exists_ball_differentiableOn_Zfun_one
    have hZ_an : AnalyticAt ℂ Zfun 1 :=
      (hZ_diff.analyticOnNhd Metric.isOpen_ball) 1 (Metric.mem_ball_self hρ)
    have hZ_deriv_cont : ContinuousAt (deriv Zfun) 1 := hZ_an.deriv.continuousAt
    have hZ_deriv_one : deriv Zfun 1 = 1 := hasDerivAt_Zfun_one.deriv
    have hslope : Tendsto (fun z : ℂ => Zfun z / (z - 1)) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_Zfun_one
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z _
      simp [slope, vsub_eq_sub, smul_eq_mul, Zfun, div_eq_inv_mul]
    have hrat : Tendsto (fun z : ℂ => deriv Zfun z / (Zfun z / (z - 1))) (𝓝[≠] (1 : ℂ)) (𝓝 (1 / 1)) := by
      have hdiv := (hZ_deriv_cont.tendsto.mono_left nhdsWithin_le_nhds).div hslope one_ne_zero
      rw [hZ_deriv_one] at hdiv
      exact hdiv
    rw [div_one] at hrat
    have heq_nhds : (fun z : ℂ => (z - 1) * -(deriv riemannZeta z / riemannZeta z)) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun z : ℂ => deriv Zfun z / (Zfun z / (z - 1))) := by
      have hev_ne : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z ≠ 0 := by
        filter_upwards [riemannZeta_residue_one.eventually (isOpen_ne.mem_nhds one_ne_zero)] with z hz
        exact right_ne_zero_of_mul hz
      filter_upwards [self_mem_nhdsWithin, hev_ne,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) hρ)] with z hz1 hz_ne hz_ball
      have hz1' : z ≠ 1 := Set.mem_compl_singleton_iff.mp hz1
      have hZ_loc : Zfun =ᶠ[𝓝 z] fun w => (riemannZeta w)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hz1'] with w hw
        simp [Zfun, hw]
      have hd_inv : HasDerivAt (fun w => (riemannZeta w)⁻¹)
          (-(deriv riemannZeta z) / (riemannZeta z) ^ 2) z :=
        (differentiableAt_riemannZeta hz1').hasDerivAt.inv hz_ne
      have hd_Z : deriv Zfun z = -(deriv riemannZeta z) / (riemannZeta z) ^ 2 := by
        rw [hZ_loc.deriv_eq, hd_inv.deriv]
      have hZz : Zfun z = (riemannZeta z)⁻¹ := by simp [Zfun, hz1']
      rw [hd_Z, hZz]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
      field_simp [hz_ne, hsub]
    have hC_lim : Tendsto (fun z : ℂ => (z - 1) * -(deriv riemannZeta z / riemannZeta z))
        (𝓝[≠] (1 : ℂ)) (𝓝 1) := hrat.congr' heq_nhds.symm
    have hofReal : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Complex.ofReal_ne_one.mpr (ne_of_gt hσ)
    have hcomp := (Complex.continuous_re.continuousAt.tendsto.comp (hC_lim.comp hofReal))
    refine hcomp.congr' (Filter.Eventually.of_forall fun σ => ?_)
    simp [Complex.ofReal_sub, Complex.ofReal_one]
  have hB_lim : Tendsto (fun σ : ℝ =>
      (((σ - 1 : ℝ) : ℂ) * -(deriv B (σ : ℂ) / B (σ : ℂ))).re)
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hB1 : B 1 ≠ 0 := by
      rw [beta_one_eq_pi_div_four hB]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_pos.ne' (by norm_num))
    have hB_cont : ContinuousAt (fun z : ℂ => -(deriv B z / B z)) 1 :=
      (((hB.1.differentiableOn.analyticOnNhd isOpen_univ 1 (Set.mem_univ _)).deriv.continuousAt).div
        hB.1.continuous.continuousAt hB1).neg
    have hprod : Tendsto (fun z : ℂ => (z - 1) * -(deriv B z / B z)) (𝓝 (1 : ℂ)) (𝓝 (0 : ℂ)) := by
      have h0 : Tendsto (fun z : ℂ => z - 1) (𝓝 (1 : ℂ)) (𝓝 (1 - 1)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      simpa using h0.mul hB_cont.tendsto
    have hofReal : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hcomp := Complex.continuous_re.continuousAt.tendsto.comp (hprod.comp hofReal)
    refine hcomp.congr' (Filter.Eventually.of_forall fun σ => ?_)
    simp [Complex.ofReal_sub, Complex.ofReal_one]
  have hsum := hZ_lim.add hB_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [tsum_lambdaQ1_real_eq hB hσ]
  have h1 : (((σ - 1 : ℝ) : ℂ) * -(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re =
      (σ - 1) * (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ))).re := by
    simp [Complex.mul_re]
  have h2 : (((σ - 1 : ℝ) : ℂ) * -(deriv B (σ : ℂ) / B (σ : ℂ))).re =
      (σ - 1) * (-(deriv B (σ : ℂ) / B (σ : ℂ))).re := by
    simp [Complex.mul_re]
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.neg_re]
  ring

/-- Limit of `(σ - 1) * (f'(z₀ + (σ - 1)) / f(z₀ + (σ - 1)))` equals the vanishing order at `z₀`. -/
lemma tendsto_sub_one_mul_logDeriv_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z₀ : ℂ} (hne_zero : ∃ z, f z ≠ 0) :
    ∃ m : ℕ, (f z₀ = 0 → 1 ≤ m) ∧
      Tendsto (fun σ : ℝ => (σ - 1) * (deriv f (z₀ + ((σ - 1 : ℝ) : ℂ)) /
        f (z₀ + ((σ - 1 : ℝ) : ℂ))).re) (𝓝[>] (1 : ℝ)) (𝓝 (m : ℝ)) := by
  have han : AnalyticAt ℂ f z₀ := (hf.differentiableOn.analyticOnNhd isOpen_univ) z₀ (Set.mem_univ _)
  have hord_ne_top : analyticOrderAt f z₀ ≠ ⊤ := by
    intro htop
    have hf0 : ∀ z, f z = 0 := fun z =>
      (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ z₀) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ z)
    obtain ⟨z, hz⟩ := hne_zero
    exact hz (hf0 z)
  obtain ⟨g, hg_an, hgz₀, hfac⟩ := (han.analyticOrderAt_ne_top).mp hord_ne_top
  set m : ℕ := analyticOrderNatAt f z₀
  refine ⟨m, ?_, ?_⟩
  · intro hf0
    by_contra h0
    have hm0 : m = 0 := by omega
    have hev0 := Filter.Eventually.self_of_nhds hfac
    simp only [m, hm0, pow_zero, one_smul, hf0] at hev0
    exact hgz₀ hev0.symm
  · have hlim_C : Tendsto (fun w : ℂ => (w - z₀) * (deriv f w / f w)) (𝓝[≠] z₀) (𝓝 (m : ℂ)) := by
      have hg_ne : ∀ᶠ w in 𝓝 z₀, g w ≠ 0 := hg_an.continuousAt.eventually_ne hgz₀
      have hrat : Tendsto (fun w : ℂ => (m : ℂ) + (w - z₀) * (deriv g w / g w)) (𝓝 z₀) (𝓝 (m : ℂ)) := by
        have h1 : Tendsto (fun w : ℂ => (w - z₀) * (deriv g w / g w)) (𝓝 z₀) (𝓝 0) := by
          have hsub : Tendsto (fun w : ℂ => w - z₀) (𝓝 z₀) (𝓝 (z₀ - z₀)) :=
            (continuous_id.sub continuous_const).continuousAt.tendsto
          have hg' : ContinuousAt (fun w : ℂ => deriv g w / g w) z₀ :=
            hg_an.deriv.continuousAt.div hg_an.continuousAt hgz₀
          simpa using hsub.mul hg'.tendsto
        simpa using tendsto_const_nhds.add h1
      refine (hrat.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hfac.eventually_nhds),
        nhdsWithin_le_nhds hg_ne, nhdsWithin_le_nhds hg_an.eventually_analyticAt] with w hw hw_fac hgw hg_an_w
      have hw0 : w - z₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hw)
      have hfw : f w = (w - z₀) ^ m * g w := by
        have := Filter.Eventually.self_of_nhds hw_fac
        simpa [m, smul_eq_mul] using this
      have hdf : deriv f w = (m : ℂ) * (w - z₀) ^ (m - 1) * g w + (w - z₀) ^ m * deriv g w := by
        have hloc : f =ᶠ[𝓝 w] fun u => (u - z₀) ^ m * g u := by
          filter_upwards [hw_fac] with u hu; simpa [m, smul_eq_mul] using hu
        rw [hloc.deriv_eq]
        have hd1 : HasDerivAt (fun u : ℂ => (u - z₀) ^ m) ((m : ℂ) * (w - z₀) ^ (m - 1) * 1) w :=
          ((hasDerivAt_id w).sub_const z₀).pow m
        have hd2 : HasDerivAt g (deriv g w) w := hg_an_w.differentiableAt.hasDerivAt
        have hmul := (hd1.mul hd2).deriv
        simpa [Pi.mul_def] using hmul
      rw [hdf, hfw]
      cases m with
      | zero => simp
      | succ k =>
        have hpow_ne : (w - z₀) ^ (k + 1) ≠ 0 := pow_ne_zero _ hw0
        simp only [Nat.add_sub_cancel]
        field_simp [hpow_ne, hgw]
        rw [pow_succ]; ring
    have hmap : Tendsto (fun σ : ℝ => z₀ + ((σ - 1 : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun σ : ℝ => z₀ + ((σ - 1 : ℝ) : ℂ)) := by fun_prop
        simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        intro heq
        have heq' : z₀ + ((σ - 1 : ℝ) : ℂ) = z₀ := Set.mem_singleton_iff.mp heq
        have : ((σ - 1 : ℝ) : ℂ) = 0 := by linear_combination heq'
        have : σ - 1 = 0 := Complex.ofReal_eq_zero.mp this
        linarith [Set.mem_Ioi.mp hσ]
    have hcomp := (Complex.continuous_re.continuousAt.tendsto.comp (hlim_C.comp hmap))
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ _
    simp [Complex.mul_re]

/-- Nonvanishing of angular Hecke L-functions on the line `Re s = 1`. -/
theorem L_ne_zero_of_re_eq_one {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ} (hL : AngleCond L) (hB : BetaCond B)
    {k : ℕ} (hk : 0 < k) (t : ℝ) : L k (1 + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hne1 : ∃ z, L k z ≠ 0 := ⟨2, L_ne_zero_of_one_lt_re hL hk (by simp)⟩
  have hne2 : ∃ z, L (2 * k) z ≠ 0 := ⟨2, L_ne_zero_of_one_lt_re hL (by omega) (by simp)⟩
  obtain ⟨m, hm_ge, hm_lim⟩ := tendsto_sub_one_mul_logDeriv_entire (hL.1 k hk) hne1 (z₀ := 1 + (t : ℂ) * Complex.I)
  obtain ⟨n, _, hn_lim⟩ := tendsto_sub_one_mul_logDeriv_entire (hL.1 (2 * k) (by omega)) hne2
    (z₀ := 1 + ((2 * t : ℝ) : ℂ) * Complex.I)
  have hm1 : 1 ≤ m := hm_ge hzero
  have h0_lim := tendsto_sub_one_mul_tsum_lambdaQ1 hB
  -- Combine via 3-4-1 inequality for all `σ > 1`
  have h341_pos : ∀ σ : ℝ, 1 < σ →
      0 ≤ 3 * ((σ - 1) * ∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) -
        4 * ((σ - 1) * (deriv (L k) ((1 + (t : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ)) /
          L k ((1 + (t : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ))).re) -
        ((σ - 1) * (deriv (L (2 * k)) ((1 + ((2 * t : ℝ) : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ)) /
          L (2 * k) ((1 + ((2 * t : ℝ) : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ))).re) := by
    intro σ hσ
    set s1 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    set s2 : ℂ := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
    have hs1_eq : (1 + (t : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ) = s1 := by
      dsimp [s1]; push_cast; ring
    have hs2_eq : (1 + ((2 * t : ℝ) : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ) = s2 := by
      dsimp [s2]; push_cast; ring
    rw [hs1_eq, hs2_eq]
    have hs1_re : 1 < s1.re := by simp [s1, hσ]
    have hs2_re : 1 < s2.re := by simp [s2, hσ]
    have hsum1 := hasSum_neg_logDeriv_L_Q1 hL hk hs1_re
    have hsum2 := hasSum_neg_logDeriv_L_Q1 hL (by omega : 0 < 2 * k) hs2_re
    have hre1 : (-(deriv (L k) s1 / L k s1)).re =
        ∑' w : Q1, ((lambdaQ1 w : ℂ) * xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s1)).re :=
      (Complex.reCLM.hasSum hsum1).tsum_eq.symm
    have hre2 : (-(deriv (L (2 * k)) s2 / L (2 * k) s2)).re =
        ∑' w : Q1, ((lambdaQ1 w : ℂ) * xiChar (2 * k) w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s2)).re :=
      (Complex.reCLM.hasSum hsum2).tsum_eq.symm
    have hsum0 : Summable (fun w : Q1 => lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by
      set δ : ℝ := (σ - 1) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      refine Summable.of_nonneg_of_le
        (fun w => mul_nonneg (lambdaQ1_nonneg w) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (fun w => ?_) ((summable_Q1_rpow_neg (by dsimp [δ]; linarith : 1 < σ - δ)).mul_left (1 / δ))
      have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos w.2
      have hlog : Real.log ((w.1.norm.natAbs : ℕ) : ℝ) ≤ (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
        rw [Real.log_rpow hpos] at h
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
      calc
        lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)
          ≤ ((1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right ((lambdaQ1_le_log w).trans hlog) (Real.rpow_nonneg hpos.le _)
        _ = (1 / δ) * (((w.1.norm.natAbs : ℕ) : ℝ) ^ δ * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) := by ring
        _ = (1 / δ) * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-(σ - δ)) := by
            rw [← Real.rpow_add hpos]; congr 2; ring
    have hs1r : Summable (fun w : Q1 => ((lambdaQ1 w : ℂ) * xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s1)).re) :=
      (Complex.reCLM.hasSum hsum1).summable
    have hs2r : Summable (fun w : Q1 => ((lambdaQ1 w : ℂ) * xiChar (2 * k) w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s2)).re) :=
      (Complex.reCLM.hasSum hsum2).summable
    have hnn_sum : 0 ≤ 3 * (∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) +
        4 * (-(deriv (L k) s1 / L k s1)).re + (-(deriv (L (2 * k)) s2 / L (2 * k) s2)).re := by
      rw [hre1, hre2, ← tsum_mul_left, ← tsum_mul_left,
        ← (hsum0.mul_left 3).tsum_add (hs1r.mul_left 4),
        ← ((hsum0.mul_left 3).add (hs1r.mul_left 4)).tsum_add hs2r]
      refine tsum_nonneg fun w => ?_
      have hpos : (0 : ℝ) < ((w.1.norm.natAbs : ℕ) : ℝ) := by exact_mod_cast isQ1_natAbs_norm_pos w.2
      let u : ℂ := xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I))
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_mul, norm_xiChar (isQ1_ne_zero w.2), one_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        simp
      have hu_sq : u ^ 2 = xiChar (2 * k) w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I)) := by
        dsimp [u]
        rw [mul_pow]
        congr 1
        · simp only [xiChar, isQ1_ne_zero w.2, ↓reduceIte, ← pow_mul]; congr 1; ring
        · rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (isQ1_natAbs_norm_pos w.2).ne')]
          congr 1; push_cast; ring
      have hterm1 : ((lambdaQ1 w : ℂ) * xiChar k w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s1)).re =
          lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) * u.re := by
        have hcp : ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s1) =
            ((((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
          congr 1; dsimp [s1]; push_cast; ring
        rw [hcp]
        have hre_eq : (lambdaQ1 w : ℂ) * xiChar k w.1 *
            (((((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I))) =
            ((lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * u := by
          dsimp [u]; push_cast; ring
        rw [hre_eq, Complex.mul_re]; simp
      have hterm2 : ((lambdaQ1 w : ℂ) * xiChar (2 * k) w.1 * ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s2)).re =
          lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) * (u ^ 2).re := by
        have hcp : ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-s2) =
            ((((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
            ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
          congr 1; dsimp [s2]; push_cast; ring
        rw [hcp]
        have hre_eq : (lambdaQ1 w : ℂ) * xiChar (2 * k) w.1 *
            (((((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) *
              ((w.1.norm.natAbs : ℕ) : ℂ) ^ (-(((2 * t : ℝ) : ℂ) * Complex.I))) =
            ((lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) * u ^ 2 := by
          rw [hu_sq]; push_cast; ring
        rw [hre_eq, Complex.mul_re]; simp
      rw [hterm1, hterm2]
      have h341_u : 0 ≤ 3 + 4 * u.re + (u ^ 2).re := by
        have hnsq : u.re ^ 2 + u.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu_norm
          rw [Complex.sq_norm, Complex.normSq_apply] at this
          simpa [sq] using this
        have hre2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by simp [sq, Complex.mul_re]
        nlinarith [sq_nonneg (u.re + 1)]
      have hfac : 3 * (lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) +
          4 * (lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) * u.re) +
          lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ) * (u ^ 2).re =
          (lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) * (3 + 4 * u.re + (u ^ 2).re) := by ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (lambdaQ1_nonneg w) (Real.rpow_nonneg hpos.le _)) h341_u
    have hmul := mul_nonneg (show 0 ≤ σ - 1 by linarith) hnn_sum
    simp only [Complex.neg_re] at hmul
    linarith
  have hlim_all : Tendsto (fun σ : ℝ =>
      3 * ((σ - 1) * ∑' w : Q1, lambdaQ1 w * ((w.1.norm.natAbs : ℕ) : ℝ) ^ (-σ)) -
        4 * ((σ - 1) * (deriv (L k) ((1 + (t : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ)) /
          L k ((1 + (t : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ))).re) -
        ((σ - 1) * (deriv (L (2 * k)) ((1 + ((2 * t : ℝ) : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ)) /
          L (2 * k) ((1 + ((2 * t : ℝ) : ℂ) * Complex.I) + ((σ - 1 : ℝ) : ℂ))).re))
      (𝓝[>] (1 : ℝ)) (𝓝 (3 * 1 - 4 * (m : ℝ) - (n : ℝ))) :=
    ((h0_lim.const_mul 3).sub (hm_lim.const_mul 4)).sub hn_lim
  have hge0 : 0 ≤ 3 * 1 - 4 * (m : ℝ) - (n : ℝ) :=
    ge_of_tendsto hlim_all (Filter.eventually_of_mem self_mem_nhdsWithin h341_pos)
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- GRH polynomial bound for `L_k'(s) / L_k(s)` on `Re s ≥ 1/2 + η`. -/
theorem norm_logDeriv_L_le_of_grh {L : ℕ → ℂ → ℂ} {B : ℂ → ℂ}
    (hL : AngleCond L) (hB : BetaCond B)
    (hGRH : ∀ k : ℕ, 0 < k → ∀ s : ℂ, 0 < s.re → s.re < 1 → L k s = 0 → s.re = 1 / 2)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 / 2 + η ≤ s.re →
      ‖deriv (L k) s / L k s‖ ≤ C * (1 + (k : ℝ) + |s.im|) := by
  let C : ℝ := 18 + (24 / η ^ 2) * (100 + 8 + Real.pi)
  refine ⟨C, by dsimp [C]; positivity, fun k hk s hs => ?_⟩
  by_cases hs2 : 2 ≤ s.re
  · have h18 := norm_logDeriv_L_le_of_two_le_re hL hk hs2
    have hge1 : 1 ≤ 1 + (k : ℝ) + |s.im| := by linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg s.im]
    have hC18 : 18 ≤ C := by
      dsimp only [C]
      have hnn : 0 ≤ (24 / η ^ 2) * (100 + 8 + Real.pi) := by positivity
      linarith
    nlinarith
  · push Not at hs2
    let z₀ : ℂ := 2 + (s.im : ℂ) * Complex.I
    let R : ℝ := 3 / 2 - η / 2
    let r : ℝ := 3 / 2 - η
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrR : r < R := by dsimp [r, R]; linarith
    have hz_mem : s ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : s - z₀ = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z₀]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      dsimp [r]; linarith
    have hne : ∀ w ∈ Metric.ball z₀ R, L k w ≠ 0 := by
      intro w hw
      have hlt : ‖w - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_dist := (abs_le.mp ((Complex.abs_re_le_norm (w - z₀)).trans hlt.le)).1
      simp only [Complex.sub_re, z₀, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero] at hre_dist
      have hw_gt : 1 / 2 < w.re := by dsimp [R] at hre_dist; linarith
      rcases lt_trichotomy w.re 1 with hlt1 | heq1 | hgt1
      · intro h0
        have := hGRH k hk w (by linarith) hlt1 h0
        linarith
      · have hw_eq : w = 1 + (w.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [heq1]
        rw [hw_eq]
        exact L_ne_zero_of_re_eq_one hL hB hk w.im
      · exact L_ne_zero_of_one_lt_re hL hk hgt1
    let M : ℝ := 8192 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * (|s.im| + 2))
    have hbound : ∀ w ∈ Metric.ball z₀ R, ‖L k w / L k z₀‖ ≤ M := by
      intro w hw
      have hlt : ‖w - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hre_abs := abs_le.mp ((Complex.abs_re_le_norm (w - z₀)).trans hlt.le)
      have him_abs := abs_le.mp ((Complex.abs_im_le_norm (w - z₀)).trans hlt.le)
      have hz₀_re : z₀.re = 2 := by simp [z₀]
      have hz₀_im : z₀.im = s.im := by simp [z₀]
      rw [Complex.sub_re, hz₀_re] at hre_abs
      rw [Complex.sub_im, hz₀_im] at him_abs
      have hw_re1 : 1 / 2 ≤ w.re := by dsimp [R] at hre_abs; linarith
      have hw_re4 : w.re ≤ 4 := by dsimp [R] at hre_abs; linarith
      have hw_im : |w.im| ≤ |s.im| + 2 := by
        have hR2 : R ≤ 2 := by dsimp [R]; linarith
        rw [abs_le]
        constructor <;> linarith [abs_le.mp (le_refl |s.im|), le_abs_self s.im, neg_le_abs s.im]
      have hnum := norm_L_le_of_half_le_re hL hk hw_re1 hw_re4
      have hden : (1 / 4 : ℝ) ≤ ‖L k z₀‖ := norm_L_ge_of_two_le_re hL hk (by rw [hz₀_re])
      rw [norm_div]
      calc
        ‖L k w‖ / ‖L k z₀‖
          ≤ ‖L k w‖ / (1 / 4 : ℝ) := by
              exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        _ = 4 * ‖L k w‖ := by ring
        _ ≤ 4 * (2048 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * |w.im|)) := by gcongr
        _ ≤ 4 * (2048 * ((2 * k + 8 : ℕ) : ℝ) ^ 4 * Real.exp (Real.pi * (|s.im| + 2))) := by
            gcongr
        _ = M := by dsimp [M]; ring
    have hlan := landau_logDeriv_le_of_ne_zero hr hrR (hL.1 k hk).differentiableOn hne hbound hz_mem
    have hlogM : Real.log M ≤ (100 + 8 + Real.pi) * (1 + (k : ℝ) + |s.im|) := by
      have hpos1 : (0 : ℝ) < 8192 := by norm_num
      have hpos2 : (0 : ℝ) < ((2 * k + 8 : ℕ) : ℝ) ^ 4 := by positivity
      have hpos3 : (0 : ℝ) < Real.exp (Real.pi * (|s.im| + 2)) := Real.exp_pos _
      dsimp only [M]
      rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
        Real.log_pow, Real.log_exp]
      have hlog8192 : Real.log 8192 ≤ 10 := by
        have : (8192 : ℝ) ≤ Real.exp 10 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h10 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
          rw [← Real.exp_nat_mul] at h10
          have he2 : (2 : ℝ) ^ 10 = 1024 := by norm_num
          -- Use `e > 2.7`, so `e^10 > 2.7^10 > 20000 > 8192`
          have he27 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h27 : (27 / 10 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he27 10
          rw [← Real.exp_nat_mul] at h27
          norm_num at h27 ⊢; linarith
        calc Real.log 8192 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
          _ = 10 := Real.log_exp 10
      have hlogk : Real.log ((2 * k + 8 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 8 := by
        have : ((2 * k + 8 : ℕ) : ℝ) = 2 * (k : ℝ) + 8 := by push_cast; ring
        rw [this]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (k : ℝ) + 8 by positivity)]
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have him_nn : 0 ≤ |s.im| := abs_nonneg s.im
      rw [Nat.cast_ofNat]
      nlinarith [Real.pi_pos]
    have hfac_le : 2 * (R + r) / (R - r) ^ 2 ≤ 24 / η ^ 2 := by
      have hRr : R - r = η / 2 := by dsimp [R, r]; ring
      have hRp : R + r ≤ 3 := by dsimp [R, r]; linarith
      rw [hRr]
      have hsq : (η / 2) ^ 2 = η ^ 2 / 4 := by ring
      rw [hsq, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg η)
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      have h1 : (1 : ℝ) ≤ ((2 * k + 8 : ℕ) : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ ((2 * k + 8 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * k + 8 by omega)
        exact one_le_pow₀ this
      have h2 : (1 : ℝ) ≤ Real.exp (Real.pi * (|s.im| + 2)) :=
        Real.one_le_exp (mul_nonneg Real.pi_pos.le (by linarith [abs_nonneg s.im]))
      nlinarith
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
    have hfac_nn : 0 ≤ 2 * (R + r) / (R - r) ^ 2 := by
      refine div_nonneg ?_ (sq_nonneg _)
      dsimp [R, r]; linarith
    calc
      ‖deriv (L k) s / L k s‖
        ≤ 2 * (R + r) / (R - r) ^ 2 * Real.log M := hlan
      _ ≤ (24 / η ^ 2) * ((100 + 8 + Real.pi) * (1 + (k : ℝ) + |s.im|)) :=
          mul_le_mul hfac_le hlogM hlogM_nn (by positivity)
      _ ≤ C * (1 + (k : ℝ) + |s.im|) := by
          have hnn : 0 ≤ 1 + (k : ℝ) + |s.im| := by linarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg s.im]
          dsimp only [C]
          nlinarith

end GouQuadPrimes
