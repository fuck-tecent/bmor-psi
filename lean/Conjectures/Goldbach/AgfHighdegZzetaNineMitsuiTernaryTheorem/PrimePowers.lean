import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Generators
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MinorScale
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torus

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- For a principal ideal the two notions of primality agree,
including the zero case. -/
theorem prime_spanI_iff {x : 𝓞 K} : Prime (spanI x) ↔ Prime x := by
  by_cases hx : x = 0
  · rw [spanI_eq_zero.mpr hx, hx]
    exact ⟨fun h => (h.ne_zero rfl).elim, fun h => (h.ne_zero rfl).elim⟩
  · exact (Ideal.prime_iff_isPrime (show spanI x ≠ 0 from mt spanI_eq_zero.mp hx)).trans
      (Ideal.span_singleton_prime hx)

theorem pwt_eq_wt_of_prime {x : 𝓞 K} (hx : Prime x) : pwt x = wt x := by
  rw [pwt, ite_eq_left hx, wt, vm_prime (prime_spanI_iff.mpr hx), absNorm_spanI]

theorem abs_pwt_sub_wt (x : 𝓞 K) : |pwt x - wt x| ≤ Real.log (nrm x : ℝ) := by
  by_cases hx : Prime x
  · rw [pwt_eq_wt_of_prime hx, sub_self, abs_zero]
    exact Real.log_natCast_nonneg _
  · rw [pwt, ite_eq_right hx, zero_sub, abs_neg, wt, abs_of_nonneg (vm_nonneg _)]
    exact (vm_le_log_absNorm _).trans_eq (by rw [absNorm_spanI])

/-- Every discrepancy between the two weights comes from a proper power.
The base ideal and the exponent have separate bounds. -/
theorem proper_power_of_pwt_ne_wt {x : 𝓞 K} (hx : pwt x ≠ wt x) {Y : ℕ}
    (hn : nrm x ≤ Y) :
    ∃ (P : Ideal (𝓞 K)) (k : ℕ), Prime P ∧ 2 ≤ k ∧
      P ∈ idealBall K Y.sqrt ∧ k ≤ Nat.log 2 Y ∧ P ^ k = spanI x := by
  have hp : ¬ Prime x := fun h => hx (pwt_eq_wt_of_prime h)
  have hpow : IsPrimePow (spanI x) := by
    by_contra h
    apply hx
    rw [pwt, ite_eq_right hp, wt, vm, dite_eq_right h]
  obtain ⟨P, k, hP, hk, he⟩ := hpow
  have hk2 : 2 ≤ k := by
    have hne : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hp (prime_spanI_iff.mp (he ▸ hP))
    omega
  have hp2 := two_le_absNorm_of_prime hP
  have hpn : Ideal.absNorm P ^ k ≤ Y := by
    rw [← map_pow, he, absNorm_spanI]
    exact hn
  refine ⟨P, k, hP, hk2, mem_idealBall.mpr ⟨hP.ne_zero, ?_⟩, ?_, he⟩
  · rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (absNorm_pos hP.ne_zero) hk2).trans hpn
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp2 k).trans hpn)

private theorem card_power_support_nat {c : ℤ} {X Y M : ℕ}
    (hf : ∀ I : Ideal (𝓞 K), ((box K c X).filter fun x => spanI x = I).card ≤ M)
    (hn : ∀ x ∈ box K c X, nrm x ≤ Y) :
    ((box K c X).filter fun x => pwt x ≠ wt x).card ≤
      ((idealBall K Y.sqrt).card * (Nat.log 2 Y + 1)) * M := by
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  let T := ((idealBall K Y.sqrt) ×ˢ Finset.range (Nat.log 2 Y + 1)).image
    (fun p => p.1 ^ p.2)
  have hmap : Set.MapsTo spanI (s : Set (𝓞 K)) (T : Set (Ideal (𝓞 K))) := by
    intro x hx
    obtain ⟨hx', hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨P, k, _, _, hP, hk, he⟩ := proper_power_of_pwt_ne_wt hd (hn x hx')
    exact Finset.mem_image.mpr ⟨(P, k), Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, he⟩
  have hT : T.card ≤ (idealBall K Y.sqrt).card * (Nat.log 2 Y + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  calc
    s.card = ∑ I ∈ T, (s.filter fun x => spanI x = I).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ T, M := by
      refine Finset.sum_le_sum (fun I _ => le_trans (Finset.card_le_card ?_) (hf I))
      intro x hx
      obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, he⟩
    _ = T.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M hT

variable [IsPrincipalIdealRing (𝓞 K)]

/-- A proper prime power in the box lies above an ideal of norm at most
the square root of the common norm bound. The only further losses come
from the exponent and the bounded number of associates. -/
theorem card_power_support {c : ℤ} (hc : geoConst K < |(c : ℝ)|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℕ), 0 < X → (∀ x ∈ box K c X, nrm x ≤ Y) →
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) ≤
        C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := card_box_fiber_le K hc
  obtain ⟨D, hD, hball⟩ := card_idealBall_le K
  refine ⟨D * M, by positivity, fun X Y hX hn => ?_⟩
  have hs : (Y.sqrt : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hb := (hball Y.sqrt).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hD))
  calc
    _ ≤ (((idealBall K Y.sqrt).card : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      exact_mod_cast card_power_support_nat (hM X hX) hn
    _ ≤ (D * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      gcongr
    _ = _ := by ring

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem norm_sum_power_support (c : ℤ) (X : ℕ) (t : Fr K) {L : ℝ}
    (h : ∀ x ∈ box K c X, Real.log (nrm x : ℝ) ≤ L) :
    ‖pSum c X t - vSum c X t‖ ≤
      (((box K c X).filter fun x => pwt x ≠ wt x).card : ℝ) * L := by
  let f (x : 𝓞 K) := ((pwt x * bump c X x : ℝ) : ℂ) * wave t x -
    ((wt x * bump c X x : ℝ) : ℂ) * wave t x
  let s := (box K c X).filter fun x => pwt x ≠ wt x
  have he : pSum c X t - vSum c X t = ∑ x ∈ s, f x := by
    rw [pSum, vSum, expSum, expSum, ← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_filter_of_ne
    intro x _ hx hxe
    exact hx (by simp [f, hxe])
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  have hxx := (Finset.mem_filter.mp hx).1
  dsimp only [f]
  rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_wave, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump_nonneg _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bump_le_one _ _ _)).trans
    ((abs_pwt_sub_wt x).trans (h x hxx))

omit [IsPrincipalIdealRing (𝓞 K)] in
private theorem root_log_absorption (K : Type) [Field K] [NumberField K] (B : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 ≤
      skipBound K B X := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have h := ((isLittleO_log_rpow_rpow_atTop ((5 + B : ℕ) : ℝ)
    (show 0 < (deg K : ℝ) * (1 / 2) by positivity)).const_mul_left C).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Minor.log_ge 1] with X hx hlog
  change ‖C * Real.log (X : ℝ) ^ ((5 + B : ℕ) : ℝ)‖ ≤
    1 * ‖(X : ℝ) ^ ((deg K : ℝ) * (1 / 2))‖ at hx
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (by positivity), ← Real.sqrt_eq_rpow, one_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hx
  have hL := zero_lt_one.trans_le hlog
  apply (le_div_iff₀ (pow_pos hL B)).mpr
  calc
    _ = Real.sqrt ((X : ℝ) ^ deg K) * (C * Real.log (X : ℝ) ^ (5 + B)) := by
      rw [pow_add]
      ring
    _ ≤ Real.sqrt ((X : ℝ) ^ deg K) * Real.sqrt ((X : ℝ) ^ deg K) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

/-- Uniform replacement of the von Mangoldt sum by the prime sum in a
box separated from every coordinate hyperplane. -/
theorem prime_power_estimate {c : ℤ} (hc : geoConst K < |(c : ℝ)|) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ t : Fr K,
      ‖pSum c X t - vSum c X t‖ ≤ skipBound K B X := by
  let H := (|(c : ℝ)| + geoConst K) ^ deg K
  have hH : 1 ≤ H :=
    one_le_pow₀ ((one_le_geoConst K).trans (le_add_of_nonneg_left (abs_nonneg _)))
  obtain ⟨C, hC, hs⟩ := card_power_support hc
  filter_upwards [eventually_gt_atTop 0, Minor.log_bound (deg K) hH,
    Minor.dyadic_count (deg K) hH, root_log_absorption K B (C * Real.sqrt H)]
    with X hX hlog hdyad hroot
  let Y := ⌊H * (X : ℝ) ^ deg K⌋₊
  have hY : (Y : ℝ) ≤ H * (X : ℝ) ^ deg K := Nat.floor_le (by positivity)
  have hn (x : 𝓞 K) (hx : x ∈ box K c X) : nrm x ≤ Y := by
    apply Nat.le_floor
    unfold H
    rw [← mul_pow]
    exact nrm_upper_of_emb_le
      (mul_nonneg (add_nonneg (abs_nonneg _) (geoConst_pos K).le) (Nat.cast_nonneg _))
      (fun v => (norm_emb_box_bounds hx v).2)
  have hL (x : 𝓞 K) (hx : x ∈ box K c X) :
      Real.log (nrm x : ℝ) ≤ Real.log (X : ℝ) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (hlog _ ((Nat.cast_le.mpr (hn x hx)).trans hY))
  have hY' : Real.sqrt (Y : ℝ) ≤ Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hH)]
    exact Real.sqrt_le_sqrt hY
  intro t
  refine (norm_sum_power_support c X t hL).trans ?_
  calc
    _ ≤ C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) * Real.log (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hs X Y hX hn) (sq_nonneg _)
    _ ≤ C * (Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K)) *
        Real.log (X : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by
      have hYlog := hdyad Y hY
      gcongr
    _ = C * Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K) * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := hroot

end CMGoldNine
end
