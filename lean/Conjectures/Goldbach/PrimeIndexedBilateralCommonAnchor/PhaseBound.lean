import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelPrimes
import Conjectures.Goldbach.FrontierSqrtModulusArcBand
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIWeylAux
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionPipe

open Finset MrtTt2018

namespace BilateralAnchor

theorem primorial_two : MrtTt2018.primorial 2 = 2 := by
  have he : (Icc 1 2).filter Nat.Prime = {2} := by
    ext p
    rw [mem_filter, mem_Icc, mem_singleton]
    exact ⟨fun h => le_antisymm h.1.2 h.2.two_le,
      fun h => by subst p; exact ⟨⟨by decide, le_rfl⟩, Nat.prime_two⟩⟩
  rw [MrtTt2018.primorial, he, prod_singleton]

theorem sieveD_sqrt (H : ℕ) (hH : 16 ≤ H) :
    (sieveD (2 * H + 1) : ℝ) ≤ Real.sqrt (H : ℝ) := by
  have hm : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hs : ((2 * H + 1 : ℕ) : ℝ) ≤ (H : ℝ)^2 := by
    exact_mod_cast (by nlinarith : 2 * H + 1 ≤ H^2)
  calc
    _ ≤ ((2 * H + 1 : ℕ) : ℝ) ^ (1 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ((H : ℝ)^2) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hs (by norm_num)
    _ ≤ _ := by
      rw [← Real.rpow_natCast_mul (by positivity), Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

/-- The gap is nonnegative term by term. Restricting the estimate at 2H+1
to the first H terms costs at most a factor of three after normalization. -/
theorem brun_gap :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ H : ℕ, 16 ≤ H → 2 ≤ roughQ (2 * H + 1) →
      let W := MrtTt2018.primorial 2
      let N := W * H + 1
      let Q := roughQ N
      let S := (Ioc 2 Q).filter Nat.Prime
      let k := brunK Q (sieveD N)
      (H : ℝ)⁻¹ * (∑ n ∈ Icc 1 H,
        (sieveTypeI S (brunWtUpper S k) (W * n + 1) -
          sieveTypeI S (brunWtLower S k) (W * n + 1))) ≤
        C * Real.exp (-c * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := by
  obtain ⟨c, hc, C, hC, hmain⟩ := lambdaQW_fl_approx
  refine ⟨c, 3 * C, hc, by positivity, ?_⟩
  intro H hH hQ
  let W := MrtTt2018.primorial 2
  let N := W * H + 1
  let Q := roughQ N
  let S := (Ioc 2 Q).filter Nat.Prime
  let k := brunK Q (sieveD N)
  let G := fun n => sieveTypeI S (brunWtUpper S k) (W * n + 1) -
    sieveTypeI S (brunWtLower S k) (W * n + 1)
  have hN : N = 2 * H + 1 := by unfold N W; rw [primorial_two]
  have hHN : H ≤ N := by omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hle : (N : ℝ) ≤ 3 * H := by exact_mod_cast (by omega : N ≤ 3 * H)
  obtain ⟨_, _, hs, he⟩ := hmain N 2 1 (by omega) (by rwa [hN]) (Nat.coprime_one_left _)
  have hg (n : ℕ) : 0 ≤ G n := sub_nonneg.mpr ((hs n).1.trans (hs n).2)
  have hsub : (∑ n ∈ Icc 1 H, G n) ≤ ∑ n ∈ Icc 1 N, G n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hHN) (fun n _ _ => hg n)
  have hexp : Real.exp (-c * (Real.log N) ^ (1 / 10 : ℝ)) ≤
      Real.exp (-c * (Real.log H) ^ (1 / 10 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    exact Real.rpow_le_rpow (Real.log_natCast_nonneg H)
      (Real.log_le_log hHpos (by exact_mod_cast hHN)) (by norm_num)
  change (H : ℝ)⁻¹ * (∑ n ∈ Icc 1 H, G n) ≤ _
  rw [inv_mul_le_iff₀ hHpos]
  calc
    _ ≤ ∑ n ∈ Icc 1 N, G n := hsub
    _ ≤ (N : ℝ) * (C * Real.exp (-c * (Real.log N) ^ (1 / 10 : ℝ))) :=
      (inv_mul_le_iff₀ hNpos).mp he
    _ ≤ (3 * (H : ℝ)) * (C * Real.exp (-c * (Real.log H) ^ (1 / 10 : ℝ))) :=
      mul_le_mul hle (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity) (by positivity)
    _ = _ := by ring

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem roughWeight_eq_lambdaQ (R n : ℕ) (_hR : 3 ≤ R) :
    roughWeight R n = MrtTt2018.lambdaQ R n := by
  have hs : (Icc 1 R).filter Nat.Prime = primesTo R := by
    ext p
    simp only [primesTo, mem_filter, mem_Icc]
    by_cases hp : Nat.Prime p
    · simp [hp, hp.two_le, hp.one_le]
    · simp [hp]
  have hp (p : ℕ) (h : p ∈ primesTo R) : p.Prime := (mem_filter.mp h).2
  have hcop : Nat.Coprime n (∏ p ∈ primesTo R, p) ↔
      ∀ p ∈ primesTo R, (n : ZMod p) ≠ 0 := by
    rw [MrtTt2018.coprime_prod_primes_iff hp, filter_eq_empty_iff]
    simp only [Ne, ZMod.natCast_eq_zero_iff]
  unfold MrtTt2018.lambdaQ MrtTt2018.primorial roughWeight
  rw [hs, MrtTt2018.totient_prod_primes hp]
  split
  next hn =>
    rw [ite_eq_left (hcop.mpr hn)]
    push_cast
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p h => ?_
    rw [Nat.cast_sub (hp p h).one_le, Nat.cast_one]
  next hn => rw [ite_eq_right (mt hcop.mp hn)]

private theorem odd_step_support (H R : ℕ) (hH : 2 ≤ H) (hR : 3 ≤ R)
    (F : ℕ → ℂ) :
    (∑ v ∈ Ioc H (2 * H), ((w v - roughWeight R v : ℝ) : ℂ) * F v) =
    ∑ v ∈ (Ioc H (2 * H)).filter (fun v => ¬ 2 ∣ v),
      ((w v - MrtTt2018.lambdaQ R v : ℝ) : ℂ) * F v := by
  rw [← sum_subset (filter_subset (fun v => ¬ 2 ∣ v) (Ioc H (2 * H))) (by
    intro v hv hnot
    have he : 2 ∣ v := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨hv, hn⟩)
    have hw : w v = 0 := by
      apply ite_eq_right
      intro hp
      have := (Nat.dvd_prime hp).mp he
      have := (mem_Ioc.mp hv).1
      omega
    have hr : roughWeight R v = 0 := by
      apply ite_eq_right
      intro h
      exact h 2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩)
        ((ZMod.natCast_eq_zero_iff v 2).mpr he)
    simp [hw, hr])]
  exact sum_congr rfl fun v _ => by rw [roughWeight_eq_lambdaQ R v hR]

private theorem odd_step_reindex (H : ℕ) (g : ℕ → ℂ) :
    (∑ v ∈ (Ioc H (2 * H)).filter (fun v => ¬ 2 ∣ v), g v) =
      ∑ h ∈ Icc 1 H, if 2 * h + 1 ∈ Ioc H (2 * H) then g (2 * h + 1) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun h _ => 2 * h + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h hh
    exact mem_filter.mpr ⟨(mem_filter.mp hh).2, by omega⟩
  · intro h _ k _ he
    omega
  · intro v hv
    obtain ⟨hv', ho⟩ := mem_filter.mp hv
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hv'
    exact ⟨v / 2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Ioc.mpr ⟨by omega, by omega⟩⟩, by omega⟩

/-- Restrict the step sum to odd arguments before inserting the von Mangoldt
weight, so only the higher prime powers contribute to the error. -/
theorem prime_odd_compare (H R : ℕ) (hH : 2 ≤ H) (hR : 3 ≤ R)
    (F : ℕ → ℂ) (hF : ∀ v, ‖F v‖ ≤ 1) :
    ‖(∑ v ∈ Ioc H (2 * H), ((w v - roughWeight R v : ℝ) : ℂ) * F v) -
      (∑ h ∈ Icc 1 H, if 2 * h + 1 ∈ Ioc H (2 * H) then
        ((ArithmeticFunction.vonMangoldt (2 * h + 1) -
          MrtTt2018.lambdaQ R (2 * h + 1) : ℝ) : ℂ) * F (2 * h + 1) else 0)‖ ≤
      2 * Real.sqrt (2 * (H : ℝ)) * Real.log (2 * (H : ℝ)) := by
  let S := (Ioc H (2 * H)).filter (fun v => ¬ 2 ∣ v)
  let E := fun v => ArithmeticFunction.vonMangoldt v - w v
  have hE (v : ℕ) : 0 ≤ E v := SqrtBandGRH.ms_prime_aux1 v
  have hsub : S ⊆ range (2 * H + 1) := by
    intro v hv
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hv).1).2)
  rw [odd_step_support H R hH hR F, ← odd_step_reindex H
    (fun v => ((ArithmeticFunction.vonMangoldt v - MrtTt2018.lambdaQ R v : ℝ) : ℂ) * F v),
    norm_sub_rev, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ v ∈ S, E v := by
      refine sum_le_sum fun v _ => ?_
      rw [← sub_mul, ← Complex.ofReal_sub, sub_sub_sub_cancel_right, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hE v)]
      exact mul_le_of_le_one_right (hE v) (hF v)
    _ ≤ ∑ v ∈ range (2 * H + 1), E v :=
      sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hE v)
    _ ≤ 2 * Real.sqrt ((2 * H : ℕ) : ℝ) * Real.log ((2 * H : ℕ) : ℝ) :=
      SqrtBandGRH.ms_prime_aux2 (2 * H) (by omega)
    _ = _ := by push_cast; rfl

end BilateralAnchor

open Finset MrtTt2018

namespace BilateralAnchor

/-- The affine odd restriction is an ordinary interval on the cyclic group.
Fourier inversion costs at most the Fourier one-norm of this indicator. -/
theorem odd_restrict_sharp (H P : ℕ) [NeZero P] (hH : 2 ≤ H) (hP : 10 * H < P)
    (F : ℕ → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ a : ZMod P,
      ‖∑ h ∈ Icc 1 H, F h * eR ((a.val : ℝ) * (h : ℝ) / P)‖ ≤ ε) :
    ‖∑ h ∈ Icc 1 H, if 2 * h + 1 ∈ Ioc H (2 * H) then F h else 0‖ ≤
      4 * Real.log P * ε := by
  let I := intervalInd P ((H + 1) / 2) (H - 1)
  have hI (h : ℕ) (hh : h ∈ Icc 1 H) :
      (if 2 * h + 1 ∈ Ioc H (2 * H) then F h else 0) = F h * I (h : ZMod P) := by
    have hlt : h < P := by have := (mem_Icc.mp hh).2; omega
    unfold I intervalInd
    rw [ZMod.val_natCast_of_lt hlt]
    have hiff : 2 * h + 1 ∈ Ioc H (2 * H) ↔ (H + 1) / 2 ≤ h ∧ h ≤ H - 1 := by
      rw [mem_Ioc]
      omega
    simp only [hiff, mul_ite, mul_one, mul_zero]
  have he :
      (∑ h ∈ Icc 1 H, if 2 * h + 1 ∈ Ioc H (2 * H) then F h else 0) =
      ∑ a : ZMod P, dft P I a * ∑ h ∈ Icc 1 H, F h * eR ((a.val : ℝ) * (h : ℝ) / P) := by
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun h hh => ?_
    rw [hI h hh, fourier_inversion P I, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [eP_nat_mul_eq_eR, div_mul_eq_mul_div]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : ZMod P, ‖dft P I a‖ * ε := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hF a) (norm_nonneg _)
    _ = fourierL1 P I * ε := by rw [← sum_mul]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (fourierL1_interval_le (by omega : 2 ≤ P) ((H + 1) / 2) (H - 1)) hε

theorem odd_restrict (H P : ℕ) [NeZero P] (hH : 2 ≤ H) (hP : 10 * H < P)
    (F : ℕ → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hF : ∀ a : ZMod P,
      ‖∑ h ∈ Icc 1 H, F h * eR ((a.val : ℝ) * (h : ℝ) / P)‖ ≤ ε) :
    ‖∑ h ∈ Icc 1 H, if 2 * h + 1 ∈ Ioc H (2 * H) then F h else 0‖ ≤
      100 * (1 + Real.log P) * ε := by
  refine (odd_restrict_sharp H P hH hP F ε hε hF).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_natCast_nonneg P]) hε

end BilateralAnchor

namespace BilateralAnchor

open Finset MrtTt2018

private lemma odd_bohr_mem {P : ℕ} [NeZero P] (T : Finset (ZMod P))
    (ρ : ℝ) (z : ZMod P) :
    2 * z ∈ BohrSet T ρ ↔ z ∈ BohrSet (T.image (2 * ·)) ρ := by
  rw [mem_bohrSet, mem_bohrSet]
  constructor
  · intro h ξ hξ
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hξ
    rw [mul_assoc, mul_left_comm]
    exact h a ha
  · intro h ξ hξ
    have h' := h (2 * ξ) (mem_image_of_mem _ hξ)
    rwa [mul_assoc, mul_left_comm] at h'

private lemma odd_bohr_image {P : ℕ} [Fact P.Prime] (h2 : (2 : ZMod P) ≠ 0)
    (T : Finset (ZMod P)) (ρ : ℝ) :
    BohrSet T ρ = (BohrSet (T.image (2 * ·)) ρ).image (2 * ·) := by
  ext z
  rw [mem_image]
  constructor
  · intro hz
    refine ⟨z / 2, (odd_bohr_mem _ _ _).mp ?_, mul_div_cancel₀ _ h2⟩
    rwa [mul_div_cancel₀ _ h2]
  · rintro ⟨x, hx, rfl⟩
    exact (odd_bohr_mem _ _ _).mpr hx

private lemma odd_bohr_cutoff {P : ℕ} [Fact P.Prime] (h2 : (2 : ZMod P) ≠ 0)
    (T : Finset (ZMod P)) (ρ κ : ℝ) (x : ZMod P) :
    bohrCutoff T ρ κ (2 * x) = bohrCutoff (T.image (2 * ·)) ρ κ x := by
  have hi : Function.Injective (fun z : ZMod P => 2 * z) :=
    fun _ _ he => mul_left_cancel₀ h2 he
  unfold bohrCutoff
  rw [odd_bohr_image h2 T (ρ * κ), card_image_of_injective _ hi, sum_image hi.injOn]
  refine congrArg (_ * ·) (sum_congr rfl fun y _ => ?_)
  simp only [← mul_add, odd_bohr_mem]

private lemma odd_bohr_quad {P : ℕ} [NeZero P] (T : Finset (ZMod P))
    (ρ : ℝ) (φ : ZMod P → ℝ) (hq : IsLocQuad T ρ φ) :
    IsLocQuad (T.image (2 * ·)) ρ (fun z => φ (2 * z)) := by
  intro x i j k h
  have h' := hq (2 * x) (2 * i) (2 * j) (2 * k) (by
    intro a b c
    simpa only [mul_add, mul_ite, mul_zero] using
      (odd_bohr_mem T (64 * ρ) _).mpr (h a b c))
  simpa only [cubeDiff3, mul_add] using h'

private theorem odd_bohr_transfer {P : ℕ} [NeZero P] (hp : P.Prime) (hp3 : 3 ≤ P)
    (T : Finset (ZMod P)) (ρ κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hq : IsLocQuad T ρ φ) :
    ∃ (S : Finset (ZMod P)) (ψ : ZMod P → ℝ) (u : ZMod P),
      S.card = T.card ∧ (IsRegularBohr T ρ → IsRegularBohr S ρ) ∧ IsLocQuad S ρ ψ ∧
      ∀ h : ZMod P, bohrCutoff T ρ κ (2*h + 1 - t) = bohrCutoff S ρ κ (h - u) ∧
        φ (2*h + 1 - t) = ψ (h - u) := by
  let : Fact P.Prime := ⟨hp⟩
  have h2 : (2 : ZMod P) ≠ 0 := by
    have hn : ¬P ∣ 2 := fun h => absurd (Nat.le_of_dvd (by norm_num : 0 < 2) h) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 P).mp hn
  have hi : Function.Injective (fun z : ZMod P => 2 * z) :=
    fun _ _ he => mul_left_cancel₀ h2 he
  let S := T.image (2 * ·)
  have hs : S.card = T.card := card_image_of_injective _ hi
  refine ⟨S, (fun z => φ (2 * z)), (t - 1) / 2, hs, ?_, odd_bohr_quad _ _ _ hq, ?_⟩
  · intro hreg
    have hcard (r : ℝ) : (BohrSet S r).card = (BohrSet T r).card := by
      rw [odd_bohr_image h2 T r, card_image_of_injective _ hi]
    refine ⟨hreg.1, fun c hc hc' => ?_⟩
    rw [hs] at hc
    rw [hcard, hcard, hs]
    exact hreg.2 c hc hc'
  · intro h
    rw [show 2*h + 1 - t = 2 * (h - (t - 1) / 2) by
      rw [mul_sub, mul_div_cancel₀ _ h2]
      ring]
    exact ⟨odd_bohr_cutoff h2 _ _ _ _, rfl⟩

/-- Pull a translated Bohr cutoff and phase back along the odd progression. -/
theorem phase_odd {P : ℕ} [NeZero P] (hp : P.Prime) (hp3 : 3 ≤ P)
    (T : Finset (ZMod P)) (ρ κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hq : IsLocQuad T ρ φ) :
    ∃ (S : Finset (ZMod P)) (ψ : ZMod P → ℝ) (u : ZMod P),
      S.card ≤ T.card ∧ IsLocQuad S ρ ψ ∧
      ∀ h : ZMod P, bohrCutoff T ρ κ (2*h + 1 - t) = bohrCutoff S ρ κ (h - u) ∧
        φ (2*h + 1 - t) = ψ (h - u) := by
  obtain ⟨S, ψ, u, hs, _, hψ, he⟩ := odd_bohr_transfer hp hp3 T ρ κ φ t hq
  exact ⟨S, ψ, u, hs.le, hψ, he⟩

theorem phase_odd_regular {P : ℕ} [NeZero P] (hp : P.Prime) (hp3 : 3 ≤ P)
    (T : Finset (ZMod P)) (ρ κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hreg : IsRegularBohr T ρ) (hq : IsLocQuad T ρ φ) :
    ∃ (S : Finset (ZMod P)) (ψ : ZMod P → ℝ) (u : ZMod P),
      S.card = T.card ∧ IsRegularBohr S ρ ∧ IsLocQuad S ρ ψ ∧
      ∀ h : ZMod P, bohrCutoff T ρ κ (2*h + 1 - t) = bohrCutoff S ρ κ (h - u) ∧
        φ (2*h + 1 - t) = ψ (h - u) := by
  obtain ⟨S, ψ, u, hs, hr, hψ, he⟩ := odd_bohr_transfer hp hp3 T ρ κ φ t hq
  exact ⟨S, ψ, u, hs, hr hreg, hψ, he⟩

/-- A Fourier character, including its translation, preserves local quadraticity. -/
theorem locQuad_add_eP {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    {ψ : ZMod P → ℝ} (hq : IsLocQuad S ρ ψ) (a u : ZMod P) :
    IsLocQuad S ρ (fun z => ψ z + ((a * (z + u)).val : ℝ) / P) := by
  let ℓ := fun z : ZMod P => ((a * (z + u)).val : ℝ) / P
  have hℓ (z) : eR (ℓ z) = eP P (a * (z + u)) := rfl
  intro x i j k hv
  have hz : eR (cubeDiff3 ℓ x i j k) = 1 := by
    simp only [cubeDiff3, sub_eq_add_neg, eR_add, eR_neg, hℓ, ← eP_neg, ← eP_add]
    refine (congrArg (eP P) ?_).trans (eP_zero P)
    ring
  have he : cubeDiff3 (fun z => ψ z + ℓ z) x i j k =
      cubeDiff3 ψ x i j k + cubeDiff3 ℓ x i j k := by
    unfold cubeDiff3
    ring
  rw [he, eR_add, hq x i j k hv, hz, one_mul]

theorem eR_mul_shift {P : ℕ} [NeZero P] (a u : ZMod P) (h : ℕ) :
    eR (((a * (((h : ZMod P) - u) + u)).val : ℝ) / P) = eR ((a.val : ℝ) * (h : ℝ) / P) := by
  rw [sub_add_cancel]
  change eP P (a * h) = _
  rw [eP_nat_mul_eq_eR, div_mul_eq_mul_div]

end BilateralAnchor

open Finset MrtTt2018

namespace BilateralAnchor

/-- Bounds on all locally quadratic twists of the odd progression control the
prime-weighted phase on the dyadic interval, with the higher-prime-power error
and the Fourier cost of the interval restriction displayed separately. -/
theorem phase_bound (H P R : ℕ) [NeZero P] (hp : P.Prime) (hH : 2 ≤ H)
    (hP : 10 * H < P) (hR : 3 ≤ R) (T : Finset (ZMod P))
    (ρ κ : ℝ) (φ : ZMod P → ℝ) (t : ZMod P)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hq : IsLocQuad T ρ φ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ (S : Finset (ZMod P)) (ψ : ZMod P → ℝ) (u : ZMod P),
      S.card ≤ T.card → IsLocQuad S ρ ψ →
      ‖((H : ℝ) : ℂ)⁻¹ * ∑ n ∈ Icc 1 H,
        ((ArithmeticFunction.vonMangoldt (2*n+1) - lambdaQ R (2*n+1) : ℝ) : ℂ) *
          (bohrCutoff S ρ κ ((n : ZMod P) - u) : ℂ) * eR (ψ ((n : ZMod P) - u))‖ ≤ ε) :
    ‖∑ n ∈ Ioc H (2 * H), ((w n - roughWeight R n : ℝ) : ℂ) *
      (bohrCutoff T ρ κ ((n : ZMod P) - t) : ℂ) * eR (φ ((n : ZMod P) - t))‖ ≤
      2 * Real.sqrt (2 * (H : ℝ)) * Real.log (2 * (H : ℝ)) +
        4 * Real.log P * ((H : ℝ) * ε) := by
  let F := fun n : ℕ => (bohrCutoff T ρ κ ((n : ZMod P) - t) : ℂ) * eR (φ ((n : ZMod P) - t))
  have hF (n : ℕ) : ‖F n‖ ≤ 1 := by
    unfold F
    rw [norm_mul, norm_eR, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (bohrCutoff_nonneg _ _ _ _)]
    exact bohrCutoff_le_one T (mul_pos hρ hκ).le _
  let G := fun n : ℕ =>
    ((ArithmeticFunction.vonMangoldt (2*n+1) - lambdaQ R (2*n+1) : ℝ) : ℂ) * F (2*n+1)
  obtain ⟨S, ψ, u, hs, hψ, he⟩ := phase_odd hp (by omega) T ρ κ φ t hq
  have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hG (a : ZMod P) : ‖∑ n ∈ Icc 1 H, G n * eR ((a.val : ℝ) * (n : ℝ) / P)‖ ≤
      (H : ℝ) * ε := by
    have ha := h S _ u hs (locQuad_add_eP hψ a u)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH',
      inv_mul_le_iff₀ hH'] at ha
    refine le_trans (le_of_eq (congrArg norm ?_)) ha
    refine sum_congr rfl fun n _ => ?_
    obtain ⟨hcut, hphase⟩ := he n
    unfold G F
    rw [show ((2*n+1 : ℕ) : ZMod P) = 2 * (n : ZMod P) + 1 by push_cast; rfl,
      hcut, hphase, eR_add, eR_mul_shift]
    simp only [mul_assoc]
  have hodd := odd_restrict_sharp H P hH hP G (H * ε) (by positivity) hG
  let A := ∑ n ∈ Ioc H (2 * H), ((w n - roughWeight R n : ℝ) : ℂ) * F n
  let B := ∑ n ∈ Icc 1 H, if 2*n+1 ∈ Ioc H (2 * H) then G n else 0
  have hsum : ‖A‖ ≤ 2 * Real.sqrt (2 * (H : ℝ)) * Real.log (2 * (H : ℝ)) +
      4 * Real.log P * ((H : ℝ) * ε) := by
    calc
      _ = ‖A - B + B‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - B‖ + ‖B‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (prime_odd_compare H R hH hR F hF) hodd
  simpa only [A, F, mul_assoc] using hsum

end BilateralAnchor
