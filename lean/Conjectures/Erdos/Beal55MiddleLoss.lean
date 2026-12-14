import Mathlib
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh

namespace Beal55MiddleBounds

open Finset Real Filter

-- On a single dyadic interval we can replace the denominator by its lower endpoint.
private lemma block_bound (s : Finset ℕ) {y : ℝ} (hy : 0 < y)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ y * 2) :
    (∑ r ∈ s, log (r : ℝ) / (r : ℝ)) ≤ 2 * log 4 := by
  have hsub : s ⊆ Nat.primesLE ⌊y * 2⌋₊ := by
    intro r hr
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs r hr).2.2, (hs r hr).1⟩
  have htheta : (∑ r ∈ s, log (r : ℝ)) ≤ log 4 * (y * 2) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := y * 2) (by positivity))
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine sum_le_sum_of_subset_of_nonneg hsub ?_
    intro r hr _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hr).2.one_lt.le)
  calc
    _ ≤ ∑ r ∈ s, log (r : ℝ) / y := by
      refine sum_le_sum fun r hr => div_le_div_of_nonneg_left ?_ hy (hs r hr).2.1.le
      exact log_nonneg (by exact_mod_cast (hs r hr).1.one_lt.le)
    _ ≤ log 4 * (y * 2) / y := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right htheta hy.le
    _ = 2 * log 4 := by field_simp

private lemma blocks_bound (n : ℕ) (s : Finset ℕ) {y : ℝ} (hy : 0 < y)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ y < (r : ℝ) ∧ (r : ℝ) ≤ y * 2 ^ n) :
    (∑ r ∈ s, log (r : ℝ) / (r : ℝ)) ≤ n * (2 * log 4) := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      have h := (hs r hr).2
      simp only [pow_zero, mul_one] at h
      exact h.1.not_ge h.2
    simp [he]
  | succ n ih =>
    let P := fun r : ℕ => (r : ℝ) ≤ y * 2 ^ n
    rw [← sum_filter_add_sum_filter_not s P, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih _ ?_) (block_bound _ (y := y * 2 ^ n) (by positivity) ?_)
    · intro r hr
      obtain ⟨hr, hr'⟩ := mem_filter.mp hr
      exact ⟨(hs r hr).1, (hs r hr).2.1, hr'⟩
    · intro r hr
      obtain ⟨hr, hr'⟩ := mem_filter.mp hr
      refine ⟨(hs r hr).1, lt_of_not_ge hr', ?_⟩
      simpa only [pow_succ, mul_assoc] using (hs r hr).2.2

private lemma window_sum (s : Finset ℕ) {x : ℝ} (hx : 0 < x) (hl : 2 ≤ log x)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ √x / (log x)^3 < (r : ℝ) ∧ (r : ℝ) ≤ √x * log x) :
    (∑ r ∈ s, log (r : ℝ) / (r : ℝ)) ≤ 20 * log (log x) := by
  have hl' : 0 < log x := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hll : log 2 ≤ log (log x) := log_le_log (by norm_num) hl
  have hll' := h2.trans_le hll
  let n := ⌈4 * log (log x) / log 2⌉₊
  have hpow : (log x)^4 ≤ (2 : ℝ)^n := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow]
    norm_num only [Nat.cast_ofNat]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hlen : √x * log x ≤ √x / (log x)^3 * 2 ^ n := by
    calc
      _ = √x / (log x)^3 * (log x)^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  refine (blocks_bound n s (y := √x / (log x)^3) (by positivity) ?_).trans ?_
  · intro r hr
    exact ⟨(hs r hr).1, (hs r hr).2.1, (hs r hr).2.2.trans hlen⟩
  · have hn : (n : ℝ) < 4 * log (log x) / log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hn' := (lt_div_iff₀ h2).mp (show (n : ℝ) - 1 < 4 * log (log x) / log 2 by linarith)
    have h4 : log 4 = 2 * log 2 := by
      have h := log_pow (2 : ℝ) 2
      norm_num at h
      exact h
    rw [h4]
    linarith

private noncomputable def progression (X r : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % r = 1 % r)

-- Both logarithms are bounded below by a quarter of log x throughout the window.
private lemma log_bounds {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hl : 0 < log x)
    (hsmall : log (log x) ≤ log x / 12)
    (hlo : √x / (log x)^3 < u) (hhi : u ≤ √x * log x) :
    log x ≤ 4 * log u ∧ log x / 4 ≤ log (x / u) := by
  have h₁ := log_le_log (by positivity) hlo.le
  have h₂ := log_le_log hu hhi
  rw [log_div (by positivity) (by positivity), log_sqrt hx.le, log_pow] at h₁
  rw [log_mul (by positivity) hl.ne', log_sqrt hx.le] at h₂
  rw [log_div hx.ne' hu.ne']
  norm_num only [Nat.cast_ofNat] at h₁
  constructor <;> linarith

private lemma progression_bound {X r : ℕ} (hx : 0 < (X : ℝ)) (hl : 0 < log X)
    (hsmall : log (log X) ≤ log X / 12) (hr : r.Prime)
    (hlo : √X / (log X)^3 < (r : ℝ)) (hhi : (r : ℝ) ≤ √X * log X) :
    ((progression X r).card : ℝ) * (log X)^2 ≤
      64 * X * (log (r : ℝ) / (r : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hr0 : 0 < (r : ℝ) := by linarith
  obtain ⟨hrlog, hden⟩ := log_bounds hx hr0 hl hsmall hlo hhi
  have hrx : (r : ℝ) < X := by
    apply (log_lt_log_iff hr0 hx).mp
    rw [log_div hx.ne' hr0.ne'] at hden
    linarith
  have hφ : (r : ℝ) / 2 ≤ r.totient := by
    rw [Nat.totient_prime hr, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
    linarith
  have hBT := Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
    (X : ℝ) r 1 hr.one_lt.le hrx (Nat.coprime_one_left r)
  rw [Nat.floor_natCast] at hBT
  have hcount : ((progression X r).card : ℝ) ≤
      2 * X / (((r : ℝ) / 2) * (log X / 4)) := by
    refine le_trans hBT (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact mul_le_mul hφ hden (by positivity) (by positivity)
  calc
    _ ≤ 2 * X / (((r : ℝ) / 2) * (log X / 4)) * (log X)^2 :=
      mul_le_mul_of_nonneg_right hcount (sq_nonneg _)
    _ = 16 * X * log X / r := by field_simp; norm_num
    _ ≤ 16 * X * (4 * log r) / r := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrlog (by positivity)) hr0.le
    _ = 64 * X * (log (r : ℝ) / (r : ℝ)) := by ring

private lemma union_bound (X : ℕ) (s : Finset ℕ) (hx : 0 < (X : ℝ))
    (hl : 2 ≤ log X) (hsmall : log (log X) ≤ log X / 12)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ √X / (log X)^3 < (r : ℝ) ∧ (r : ℝ) ≤ √X * log X) :
    ((s.biUnion (progression X)).card : ℝ) * (log X)^2 ≤
      1280 * X * log (log X) := by
  have hcard : ((s.biUnion (progression X)).card : ℝ) ≤
      ∑ r ∈ s, ((progression X r).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  calc
    _ ≤ (∑ r ∈ s, ((progression X r).card : ℝ)) * (log X)^2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ 64 * X * ∑ r ∈ s, log (r : ℝ) / (r : ℝ) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine sum_le_sum fun r hr => ?_
      exact progression_bound hx (by linarith) hsmall (hs r hr).1 (hs r hr).2.1 (hs r hr).2.2
    _ ≤ 64 * X * (20 * log (log X)) :=
      mul_le_mul_of_nonneg_left (window_sum s hx hl hs) (by positivity)
    _ = _ := by ring

private lemma eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 4 ≤ X ∧ 2 ≤ log X ∧ log (log X) ≤ log X / 12 ∧
      1280 * log (log X) ≤ ε * log 2 * log X := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : 0 < min (1 / 12 : ℝ) (ε * log 2 / 1280) := by positivity
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_ge_atTop 2),
    ht.eventually (isLittleO_log_id_atTop.bound hc)] with X hX hl h
  have hl' : 0 ≤ log X := by linarith
  change ‖log (log X)‖ ≤ min (1 / 12 : ℝ) (ε * log 2 / 1280) * ‖log X‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl'] at h
  have hu := (le_abs_self _).trans h
  refine ⟨hX, hl, ?_, ?_⟩
  · have ha := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hl')
    linarith
  · have hb := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hl')
    linarith

private lemma density_bound {X : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hX : 4 ≤ X) (hl : 2 ≤ log X) (hsmall : log (log X) ≤ log X / 12)
    (hεX : 1280 * log (log X) ≤ ε * log 2 * log X)
    (s : Finset ℕ)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ √X / (log X)^3 < (r : ℝ) ∧ (r : ℝ) ≤ √X * log X) :
    ((s.biUnion (progression X)).card : ℝ) ≤
      ε * (((Icc 2 X).filter Nat.Prime).card : ℝ) := by
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl' : 0 < log X := by linarith
  have hπ := (div_le_iff₀ hl').mp (Chebyshev.pi_ge_of_four_le hX)
  apply le_of_mul_le_mul_right _ (show 0 < (log X)^2 by positivity)
  calc
    _ ≤ 1280 * X * log (log X) := union_bound X s hx hl hsmall hs
    _ = X * (1280 * log (log X)) := by ring
    _ ≤ X * (ε * log 2 * log X) := mul_le_mul_of_nonneg_left hεX hx.le
    _ = ε * (X * log 2) * log X := by ring
    _ ≤ ε * (X.primeCounting * log X) * log X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hπ hε.le) hl'.le
    _ = _ := by ring

end Beal55MiddleBounds

open Beal55MiddleBounds

theorem Conjectures.Erdos.Beal55MiddleLoss : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
      ∃ r : ℕ, bad p r ∧ Real.sqrt X / (Real.log X)^3 < (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt X * Real.log X)).card : ℝ) ≤
      ε * ((primes X).card : ℝ)) := by
  classical
  intro primes ok bad ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_small hε)
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨h4, hl, hsmall, hεX⟩ := hN X hX
  let s := (Nat.primesLE ⌊Real.sqrt X * Real.log X⌋₊).filter
    (fun r : ℕ => Real.sqrt X / (Real.log X)^3 < (r : ℝ))
  refine le_trans ?_ (density_bound hε h4 hl hsmall hεX s ?_)
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp, hp7, _, r, ⟨hr, _, hd, _⟩, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hI, hp'⟩ := Finset.mem_filter.mp hp
    have hrs : r ∈ s := Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hhi, hr⟩, hlo⟩
    have hm : 1 ≡ p [MOD r] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr hd
    refine Finset.mem_biUnion.mpr ⟨r, hrs, ?_⟩
    exact (@Finset.mem_filter ℕ (fun q => q.Prime ∧ q % r = 1 % r)
      (fun _ => Classical.propDecidable _) (Finset.Icc 2 X) p).mpr ⟨hI, hp', hm.symm⟩
  · intro r hr
    obtain ⟨hr, hlo⟩ := Finset.mem_filter.mp hr
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hr
    have hnonneg : 0 ≤ Real.sqrt X * Real.log X :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    exact ⟨hprime, hlo, (Nat.cast_le.mpr hle).trans (Nat.floor_le hnonneg)⟩
