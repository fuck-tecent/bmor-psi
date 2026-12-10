import Mathlib
import Lib.Speed
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.PrimeBounds
import Conjectures.Goldbach.Maier1985ShortIntervalPrimeOscillations.RoughAsymptotic

noncomputable section

namespace Conjectures.Goldbach.Maier1985.PrimorialAP

open Real Set Filter Topology Finset Classical
open Conjectures.Goldbach.Maier1985.PrimeBounds
open Conjectures.Goldbach.Maier1985.RoughAsymptotic

/-! ### Primorial Definitions and Elementary Properties -/

def primesLE (z : ℝ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime

def primorial (z : ℝ) : ℕ :=
  ∏ p ∈ primesLE z, p

lemma primorial_pos (z : ℝ) : 0 < primorial z := by
  unfold primorial
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

lemma log_primorial_eq_theta (z : ℝ) :
    Real.log (primorial z : ℝ) = Chebyshev.theta z := by
  unfold primorial primesLE
  rw [Nat.cast_prod, Real.log_prod]
  · exact Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev z
  · intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_prime, ih hs_prime]

lemma totient_primorial_div (z : ℝ) :
    (Nat.totient (primorial z) : ℝ) / (primorial z : ℝ) =
      ∏ p ∈ primesLE z, (1 - (1 : ℝ) / (p : ℝ)) := by
  unfold primorial
  have hS : ∀ p ∈ primesLE z, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  rw [totient_prod_primes (primesLE z) hS, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime := hS p hp
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  rw [Nat.cast_sub hp1, Nat.cast_one]
  field_simp [hpR.ne']

lemma coprime_primorial_iff {z : ℝ} (hz : 0 ≤ z) {n : ℕ} :
    n.Coprime (primorial z) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ n := by
  unfold primorial primesLE
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hpz hdvd
    have hmem : p ∈ (Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_le, Nat.le_floor hpz⟩, hp⟩
    have hcop := h p hmem
    have hg : p ∣ Nat.gcd n p := Nat.dvd_gcd hdvd (dvd_refl p)
    rw [hcop.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  · intro h p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hpz : (p : ℝ) ≤ z := le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hz)
    exact (hp.2.coprime_iff_not_dvd.mpr (h p hp.2 hpz)).symm

lemma card_coprime_primorial_eq_roughCount {z : ℝ} (hz : 0 ≤ z) (M : ℕ) :
    ((Finset.Icc (1 : ℕ) M).filter (fun a : ℕ => a.Coprime (primorial z))).card =
      roughCount (M : ℝ) z := by
  unfold roughCount
  rw [Nat.floor_natCast]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => coprime_primorial_iff hz

lemma not_prime_of_not_coprime_primorial {z : ℝ} (hz : 0 ≤ z) {r a : ℕ}
    (hr : 1 ≤ r) (ha : 1 ≤ a) (hnot : ¬ a.Coprime (primorial z)) :
    ¬ (r * primorial z + a).Prime := by
  intro hpr
  have hEx : ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ z ∧ p ∣ a := by
    by_contra hall
    push Not at hall
    exact hnot ((coprime_primorial_iff hz).mpr hall)
  obtain ⟨p, hp, hpz, hpa⟩ := hEx
  have hp_mem : p ∈ primesLE z := by
    simp only [primesLE, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_le, Nat.le_floor hpz⟩, hp⟩
  have hp_dvd_P : p ∣ primorial z := Finset.dvd_prod_of_mem _ hp_mem
  have hp_dvd_sum : p ∣ r * primorial z + a := dvd_add (dvd_mul_of_dvd_right hp_dvd_P r) hpa
  have hEq : p = r * primorial z + a := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hp_dvd_sum
  have hp_le_P : p ≤ primorial z := Nat.le_of_dvd (primorial_pos z) hp_dvd_P
  have hP_le : primorial z ≤ r * primorial z := Nat.le_mul_of_pos_left _ hr
  omega

/-! ### Mertens' Third Theorem from Mertens' Second Theorem -/

lemma summable_mertens_log_correction :
    Summable (fun p : Nat.Primes =>
      Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ)) := by
  have hnat : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2
    refine h.congr fun n => ?_
    ring
  have hdom : Summable (fun p : Nat.Primes => (2 : ℝ) / (((p : ℕ) : ℝ) ^ 2)) :=
    hnat.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded hdom fun p => ?_
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  set t : ℝ := (1 : ℝ) / ((p : ℕ) : ℝ)
  have ht0 : 0 < t := by positivity
  have ht_half : t ≤ 1 / 2 := by
    dsimp only [t]; rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have h1mt : 1 / 2 ≤ 1 - t := by linarith
  have hupper : Real.log (1 - t) + t ≤ 0 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
    linarith
  have hlower : -(2 * t ^ 2) ≤ Real.log (1 - t) + t := by
    have h1 : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    rw [Real.log_inv] at h1
    have h2 : (1 - t)⁻¹ - 1 - t = t ^ 2 / (1 - t) := by
      field_simp [(show 1 - t ≠ 0 by linarith)]; ring
    have h3 : t ^ 2 / (1 - t) ≤ 2 * t ^ 2 := by
      rw [div_le_iff₀ (show 0 < 1 - t by linarith)]; nlinarith
    linarith
  rw [Real.norm_eq_abs, abs_of_nonpos hupper]
  have htsq : 2 * t ^ 2 = 2 / (((p : ℕ) : ℝ) ^ 2) := by dsimp only [t]; ring
  linarith

lemma tendsto_mertens_third
    (hMertens2 :
      let M0 : ℝ := Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ))
      ∀ x : ℝ, (10 : ℝ) ^ (15 : ℕ) < x →
        Real.log (Real.log x) + M0 - 2964e-9 / Real.log x ≤
          ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
        ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
          Real.log (Real.log x) + M0 + 6836e-9 / Real.log x) :
    Tendsto (fun z : ℝ => Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  dsimp only at hMertens2
  let g : Nat.Primes → ℝ := fun p =>
    Real.log ((1 : ℝ) - (1 : ℝ) / ((p : ℕ) : ℝ)) + (1 : ℝ) / ((p : ℕ) : ℝ)
  set S_corr : ℝ := ∑' p : Nat.Primes, g p
  set M0 : ℝ := Real.eulerMascheroniConstant + S_corr
  -- Step 1: ∑_{p ≤ z} g(p) → S_corr
  have hLimCorr : Tendsto (fun z : ℝ =>
      ∑ p ∈ primesLE z, (Real.log ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) + (1 : ℝ) / (p : ℝ)))
      atTop (𝓝 S_corr) := by
    have hsum : HasSum g S_corr := summable_mertens_log_correction.hasSum
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ s : Finset Nat.Primes in atTop, dist (∑ b ∈ s, g b) S_corr < ε :=
      hsum.eventually (Metric.ball_mem_nhds S_corr hε)
    obtain ⟨F0, hF0⟩ := eventually_atTop.mp hev
    let N : ℕ := F0.sup (fun p => (p : ℕ))
    refine ⟨(N : ℝ) + 1, fun z hz => ?_⟩
    let emb : {x : ℕ // x ∈ (Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime} ↪ Nat.Primes :=
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun q : Nat.Primes => (q : ℕ)) h)⟩
    let Fz : Finset Nat.Primes := ((Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime).attach.map emb
    have hF0_sub : F0 ⊆ Fz := by
      intro p hp
      dsimp only [Fz]
      rw [Finset.mem_map]
      have hmem : (p : ℕ) ∈ (Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨p.2.one_le, Nat.le_floor ?_⟩, p.2⟩
        have hle : (p : ℕ) ≤ N := Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp
        have hleR : ((p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        linarith
      exact ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    have hSumEq : ∑ p ∈ Fz, g p =
        ∑ p ∈ primesLE z, (Real.log ((1 : ℝ) - (1 : ℝ) / (p : ℝ)) + (1 : ℝ) / (p : ℝ)) := by
      dsimp only [Fz]
      rw [Finset.sum_map]
      unfold primesLE
      rw [← Finset.sum_attach ((Finset.Icc (1 : ℕ) ⌊z⌋₊).filter Nat.Prime)]
      rfl
    rw [← hSumEq]
    exact hF0 Fz hF0_sub
  -- Step 2: log (log z) - ∑_{p ≤ z} 1/p → -M0
  have hLimRecip : Tendsto (fun z : ℝ =>
      Real.log (Real.log z) - ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (-M0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hLimErr : Tendsto (fun z : ℝ => (1 : ℝ) / Real.log z) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr fun z => by simp [one_div]
    obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp
      (hLimErr.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith)))
    refine ⟨max Z1 ((10 : ℝ) ^ (15 : ℕ) + 10), fun z hz => ?_⟩
    have hz1 : Z1 ≤ z := le_trans (le_max_left _ _) hz
    have hz15 : (10 : ℝ) ^ (15 : ℕ) + 10 ≤ z := le_trans (le_max_right _ _) hz
    set x : ℝ := (⌊z⌋₊ : ℝ) + 1 / 2
    have hx_gt : (10 : ℝ) ^ (15 : ℕ) < x := by
      have hlt := Nat.lt_floor_add_one z
      dsimp only [x]; linarith
    have hx_le : x ≤ z + 1 := by
      have hle := Nat.floor_le (by linarith : 0 ≤ z)
      dsimp only [x]; linarith
    have hx_ge : z - 1 ≤ x := by
      have hlt := Nat.lt_floor_add_one z
      dsimp only [x]; linarith
    have hceil : ⌈x⌉₊ = ⌊z⌋₊ + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      push_cast
      dsimp only [x]
      constructor <;> linarith
    have hSetEq : (Finset.range ⌈x⌉₊).filter Nat.Prime = primesLE z := by
      rw [hceil]
      unfold primesLE
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.one_le, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    have hM := hMertens2 x hx_gt
    rw [hSetEq] at hM
    -- Compare log(log x) and log(log z): |log x - log z| ≤ 2/z, so |log(log x) - log(log z)| ≤ 4 / (z * log z) ≤ 1 / log z
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogz_ge1 : 1 ≤ Real.log z := by
      have h4 : (4 : ℝ) ≤ z := by linarith
      have h1 : (1 : ℝ) ≤ Real.log 4 := by
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4eq, Real.log_pow]; push_cast; linarith [log_two_gt_half]
      exact le_trans h1 (Real.log_le_log (by norm_num) h4)
    have hlogx_ge1 : 1 ≤ Real.log x := by
      have h4 : (4 : ℝ) ≤ x := by linarith
      have h1 : (1 : ℝ) ≤ Real.log 4 := by
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4eq, Real.log_pow]; push_cast; linarith [log_two_gt_half]
      exact le_trans h1 (Real.log_le_log (by norm_num) h4)
    have hlog_diff_inner : |Real.log x - Real.log z| ≤ 1 := by
      rw [abs_le]
      constructor
      · have hle : z / x ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h1 : Real.log (z / x) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
        rw [Real.log_div (by linarith) (by linarith)] at h1
        linarith [Real.log_two_lt_d9]
      · have hle : x / z ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have h1 : Real.log (x / z) ≤ Real.log 2 := Real.log_le_log (by positivity) hle
        rw [Real.log_div (by linarith) (by linarith)] at h1
        linarith [Real.log_two_lt_d9]
    have hlog_diff : |Real.log (Real.log x) - Real.log (Real.log z)| ≤ 2 / Real.log z := by
      have hmin : Real.log z / 2 ≤ Real.log x := by
        have hgt2 : (2 : ℝ) ≤ Real.log z := by
          have h16 : (16 : ℝ) ≤ z := by linarith
          have h1 : (2 : ℝ) ≤ Real.log 16 := by
            have heq : (16 : ℝ) = 2 ^ 4 := by norm_num
            rw [heq, Real.log_pow]; push_cast; linarith [log_two_gt_half]
          exact le_trans h1 (Real.log_le_log (by norm_num) h16)
        have h := abs_le.mp hlog_diff_inner
        linarith
      rw [abs_le]
      constructor
      · have h1 : Real.log (Real.log z / Real.log x) ≤ Real.log z / Real.log x - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlogz_pos hlogx_pos)
        rw [Real.log_div hlogz_pos.ne' hlogx_pos.ne'] at h1
        have h2 : Real.log z / Real.log x - 1 = (Real.log z - Real.log x) / Real.log x := by
          field_simp [hlogx_pos.ne']
        have h3 : (Real.log z - Real.log x) / Real.log x ≤ 1 / Real.log x :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hlog_diff_inner).1]) hlogx_pos.le
        have h4 : 1 / Real.log x ≤ 2 / Real.log z := by
          rw [div_le_div_iff₀ hlogx_pos hlogz_pos]; linarith
        linarith
      · have h1 : Real.log (Real.log x / Real.log z) ≤ Real.log x / Real.log z - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlogx_pos hlogz_pos)
        rw [Real.log_div hlogx_pos.ne' hlogz_pos.ne'] at h1
        have h2 : Real.log x / Real.log z - 1 = (Real.log x - Real.log z) / Real.log z := by
          field_simp [hlogz_pos.ne']
        have h3 : (Real.log x - Real.log z) / Real.log z ≤ 1 / Real.log z :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp hlog_diff_inner).2]) hlogz_pos.le
        have h4 : 1 / Real.log z ≤ 2 / Real.log z :=
          div_le_div_of_nonneg_right (by norm_num) hlogz_pos.le
        linarith
    have hlogx_half : Real.log z / 2 ≤ Real.log x := by
      have hgt2 : (2 : ℝ) ≤ Real.log z := by
        have h16 : (16 : ℝ) ≤ z := by linarith
        have h1 : (2 : ℝ) ≤ Real.log 16 := by
          have heq : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [heq, Real.log_pow]; push_cast; linarith [log_two_gt_half]
        exact le_trans h1 (Real.log_le_log (by norm_num) h16)
      linarith [(abs_le.mp hlog_diff_inner).1]
    have hinv_x : 1 / Real.log x ≤ 2 / Real.log z := by
      rw [div_le_div_iff₀ hlogx_pos hlogz_pos]; linarith
    have herr_m : |Real.log (Real.log x) + M0 - ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ)| ≤ 1 / Real.log z := by
      rw [abs_le]
      have h1 : (2964e-9 : ℝ) / Real.log x ≤ 1 / Real.log z := by
        have := mul_le_mul_of_nonneg_left hinv_x (by norm_num : (0 : ℝ) ≤ 2964e-9)
        have h2 : (2964e-9 : ℝ) * (2 / Real.log z) ≤ 1 / Real.log z := by
          have : (2964e-9 : ℝ) * 2 ≤ 1 := by norm_num
          have hpos : 0 ≤ 1 / Real.log z := by positivity
          have hrew : (2964e-9 : ℝ) * (2 / Real.log z) = ((2964e-9 : ℝ) * 2) * (1 / Real.log z) := by ring
          linarith
        have hrew2 : (2964e-9 : ℝ) * (1 / Real.log x) = 2964e-9 / Real.log x := by ring
        linarith
      have h2 : (6836e-9 : ℝ) / Real.log x ≤ 1 / Real.log z := by
        have := mul_le_mul_of_nonneg_left hinv_x (by norm_num : (0 : ℝ) ≤ 6836e-9)
        have h3 : (6836e-9 : ℝ) * (2 / Real.log z) ≤ 1 / Real.log z := by
          have : (6836e-9 : ℝ) * 2 ≤ 1 := by norm_num
          have hpos : 0 ≤ 1 / Real.log z := by positivity
          have hrew : (6836e-9 : ℝ) * (2 / Real.log z) = ((6836e-9 : ℝ) * 2) * (1 / Real.log z) := by ring
          linarith
        have hrew2 : (6836e-9 : ℝ) * (1 / Real.log x) = 6836e-9 / Real.log x := by ring
        linarith
      constructor <;> linarith [hM.1, hM.2]
    rw [Real.dist_eq]
    have hsplit : (Real.log (Real.log z) - ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ)) - (-M0) =
        (Real.log (Real.log x) + M0 - ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log z)) := by ring
    rw [hsplit]
    have htri := abs_sub (Real.log (Real.log x) + M0 - ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ))
      (Real.log (Real.log x) - Real.log (Real.log z))
    have hlt := hZ1 z hz1
    have hsum3 : 1 / Real.log z + 2 / Real.log z = 3 * (1 / Real.log z) := by ring
    linarith
  -- Step 3: combine via exp
  have hLogLim : Tendsto (fun z : ℝ =>
      Real.log (Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ))))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
    have hSumLim := hLimRecip.add hLimCorr
    have hval : -M0 + S_corr = -Real.eulerMascheroniConstant := by dsimp only [M0]; ring
    rw [hval] at hSumLim
    refine hSumLim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    have hprod_pos : ∀ p ∈ primesLE z, (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hprod_ne : ∏ p ∈ primesLE z, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos hprod_pos)
    rw [totient_primorial_div z, Real.log_mul hlogz_pos.ne' hprod_ne,
      Real.log_prod (fun p hp => ne_of_gt (hprod_pos p hp)), Finset.sum_add_distrib]
    ring
  have hExpLim := (Real.continuous_exp.tendsto (-Real.eulerMascheroniConstant)).comp hLogLim
  refine hExpLim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  dsimp only [Function.comp_apply]
  have hpos : 0 < Real.log z * ((Nat.totient (primorial z) : ℝ) / (primorial z : ℝ)) := by
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    have hPpos : 0 < primorial z := primorial_pos z
    have hphi_pos : 0 < Nat.totient (primorial z) := Nat.totient_pos.mpr hPpos
    positivity
  exact Real.exp_log hpos

/-! ### Column Prime Count Bijection and GRH Asymptotic -/

def colPrimes (q R H a : ℕ) : ℕ :=
  ((Finset.Icc (R + 1) (R + H)).filter (fun r : ℕ => (r * q + a).Prime)).card

lemma colPrimes_eq_Ioc_primes {q R H a : ℕ} (ha1 : 1 ≤ a) (haq : a < q) :
    colPrimes q R H a =
      ((Finset.Ioc ((R + 1) * q) ((R + H + 1) * q)).filter
        (fun n : ℕ => n.Prime ∧ n % q = a % q)).card := by
  unfold colPrimes
  have hq0 : 0 < q := by omega
  have hamod : a % q = a := Nat.mod_eq_of_lt haq
  refine Finset.card_bij (fun r _ => r * q + a) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hr ⊢
    refine ⟨⟨?_, ?_⟩, hr.2, ?_⟩
    · have : (R + 1) * q ≤ r * q := Nat.mul_le_mul_right q hr.1.1
      omega
    · have : r * q ≤ (R + H) * q := Nat.mul_le_mul_right q hr.1.2
      have : (R + H + 1) * q = (R + H) * q + q := by ring
      omega
    · rw [Nat.mul_add_mod_self_right, hamod]
  · intro r1 _ r2 _ heq
    have : r1 * q = r2 * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq0 this
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢
    have hmod : n % q = a := by rw [hn.2.2, hamod]
    have hdiv : n = (n / q) * q + a := by
      have := Nat.div_add_mod n q
      rw [hmod] at this
      linarith
    refine ⟨n / q, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_contra hlt
      have hle : n / q ≤ R := by omega
      have : (n / q) * q ≤ R * q := Nat.mul_le_mul_right q hle
      have : (R + 1) * q = R * q + q := by ring
      omega
    · by_contra hgt
      have hge : R + H + 1 ≤ n / q := by omega
      have : (R + H + 1) * q ≤ (n / q) * q := Nat.mul_le_mul_right q hge
      omega
    · rw [← hdiv]; exact hn.2.1
    · linarith

lemma theta_ap_diff_bounds {q R H a : ℕ} (_hq : 0 < q) (ha1 : 1 ≤ a) (haq : a < q)
    (hX1 : 2 ≤ (R + 1) * q) :
    let X1 := (R + 1) * q
    let X2 := (R + H + 1) * q
    let ψ1 := ∑ k ∈ (Finset.range (X1 + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k
    let ψ2 := ∑ k ∈ (Finset.range (X2 + 1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k
    (colPrimes q R H a : ℝ) * Real.log (X1 : ℝ) ≤ ψ2 - ψ1 ∧
    ψ2 - ψ1 ≤ (colPrimes q R H a : ℝ) * Real.log (X2 : ℝ) +
      (Real.log 4 * Real.sqrt (X2 : ℝ) + 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ)) := by
  intro X1 X2 ψ1 ψ2
  have hX1_le_X2 : X1 ≤ X2 := Nat.mul_le_mul_right q (by omega)
  have hX2_ge2 : (2 : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast (le_trans hX1 hX1_le_X2)
  let S := (Finset.Ioc X1 X2).filter (fun k : ℕ => k % q = a % q)
  have hDiffEq : ψ2 - ψ1 = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    have hsplit : (Finset.range (X2 + 1)).filter (fun k => k % q = a % q) =
        ((Finset.range (X1 + 1)).filter (fun k => k % q = a % q)) ∪ S := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint ((Finset.range (X1 + 1)).filter (fun k => k % q = a % q)) S := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
      omega
    dsimp only [ψ1, ψ2]
    rw [hsplit, Finset.sum_union hdisj]
    ring
  let θ_diff : ℝ := ∑ k ∈ S.filter Nat.Prime, Real.log (k : ℝ)
  have hColEq : (S.filter Nat.Prime).card = colPrimes q R H a := by
    rw [colPrimes_eq_Ioc_primes ha1 haq]
    congr 1
    ext k
    simp only [S, Finset.mem_filter]
    tauto
  have hThetaLo : (colPrimes q R H a : ℝ) * Real.log (X1 : ℝ) ≤ θ_diff := by
    rw [← hColEq]
    dsimp only [θ_diff]
    calc ((S.filter Nat.Prime).card : ℝ) * Real.log (X1 : ℝ)
        = ∑ _k ∈ S.filter Nat.Prime, Real.log (X1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S.filter Nat.Prime, Real.log (k : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hk
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X1)) (by exact_mod_cast hk.1.1.1.le)
  have hThetaHi : θ_diff ≤ (colPrimes q R H a : ℝ) * Real.log (X2 : ℝ) := by
    rw [← hColEq]
    dsimp only [θ_diff]
    calc ∑ k ∈ S.filter Nat.Prime, Real.log (k : ℝ)
        ≤ ∑ _k ∈ S.filter Nat.Prime, Real.log (X2 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hk
          exact Real.log_le_log (by exact_mod_cast hk.2.pos) (by exact_mod_cast hk.1.1.2)
      _ = ((S.filter Nat.Prime).card : ℝ) * Real.log (X2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hDiffNonneg : 0 ≤ (ψ2 - ψ1) - θ_diff := by
    rw [hDiffEq]
    dsimp only [θ_diff]
    rw [Finset.sum_filter (s := S) (p := Nat.Prime), ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro k _
    by_cases hp : k.Prime
    · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, le_rfl]
    · simp only [hp, ↓reduceIte, sub_zero, ArithmeticFunction.vonMangoldt_nonneg]
  have hDiffUpper : (ψ2 - ψ1) - θ_diff ≤
      Real.log 4 * Real.sqrt (X2 : ℝ) + 2 * ((X2 : ℝ) ^ (1 / 3 : ℝ)) * Real.log (X2 : ℝ) := by
    have hexp := (Conjectures.Goldbach.ExplicitPsiSubTheta (X2 : ℝ) hX2_ge2).2
    dsimp only at hexp
    rw [Nat.floor_natCast] at hexp
    have hsub : S ⊆ Finset.Icc (1 : ℕ) X2 := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      omega
    have hle_all : (ψ2 - ψ1) - θ_diff ≤
        (∑ n ∈ Finset.Icc (1 : ℕ) X2, ArithmeticFunction.vonMangoldt n) -
        ∑ p ∈ (Finset.Icc (1 : ℕ) X2).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [hDiffEq]
      dsimp only [θ_diff]
      rw [Finset.sum_filter (s := S) (p := Nat.Prime),
        Finset.sum_filter (s := Finset.Icc (1 : ℕ) X2) (p := Nat.Prime),
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k _ _
      by_cases hp : k.Prime
      · simp only [hp, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self, le_rfl]
      · simp only [hp, ↓reduceIte, sub_zero, ArithmeticFunction.vonMangoldt_nonneg]
    linarith
  exact ⟨by linarith, by linarith⟩

end Conjectures.Goldbach.Maier1985.PrimorialAP
