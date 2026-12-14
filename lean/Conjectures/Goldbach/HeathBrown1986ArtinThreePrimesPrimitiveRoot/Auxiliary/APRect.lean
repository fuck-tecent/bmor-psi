import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APCommonDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedW
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part006
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part012

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APRect.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# From fixed residue rectangles to the bilinear test

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 005,
006, 011 and 012, at ff8607e35d06ec684a7780f05b7d294d93a72f90
(Apache-2.0).

Only the nonvanishing dyadic slices need estimates. On these slices the
shorter support of the second coefficient gives the required bound on R.
For the numerator congruence, restrict the long coefficient according to
the class of the short variable and keep the original short coefficient
in the distribution hypothesis.
-/

noncomputable section
namespace HBFixedSieve
open Filter Finset ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace Rect

private lemma factor {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ} (h : APFactor J k x α β) :
    FactorPair J k x α β := by
  refine ⟨h.1, fun n => ⟨(h.2 n).1, fun hn => (h.2 n).2 ?_⟩⟩
  have hH : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)
  exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (55 : ℝ) / 100 - x ≤ 14 / 25 - x by linarith))).trans_lt hn

private lemma rmax {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : APFactor J k x α β)
    (hn : r4Sum k (Q,D,R) piece α β u v ≠ 0) :
    (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x) := by
  unfold r4Sum hbTest at hn
  obtain ⟨p, hsl, hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp, htag⟩ := mem_filter.mp hsl
  have hb := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hh := (mem_Ioc.mp hb).1
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta, he] at hw
  obtain ⟨hd, _, ht, _, _⟩ := r3_factors (2^k) hh
  obtain ⟨_, h₆, _⟩ := r4_dyad_range ht
  simp only [r4Tag, Prod.mk.injEq] at htag
  rw [← htag.2.2]
  exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
    (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))

private lemma bound {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x) →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
      ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : APFactor J k x α β)
    (u v : ℕ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v‖ ≤
      ((k:ℝ)+1)^3 * C := by
  rw [r4_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r4Sum k t piece α β u v‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r4Sum k (Q,D,R) piece α β u v = 0
    · rwa [hn, norm_zero]
    have hs := r4_scale_of_ne (factor hf) hn
    obtain ⟨h₁, h₂⟩ := r4_coefficients (D := D) (R := R) (factor hf) hu hv
    rw [r4_form_eq (factor hf) hs]
    exact h Q D R hs (rmax hf hn) _ _ (fun q _ d _ => h₁ q d) h₂
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, R4Scale (2^k) x Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (55 / 100 - x) →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered (2^k) h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      APTest J k x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk x F hf α β hα u v hu hv
  have := Real.log_natCast_nonneg (2^k)
  exact (bound (by positivity) hf α β hα u v hu hv).trans hk

private def classes : Finset ℕ := (range 120).filter (fun j => j.Coprime 120)

private def longClass (j : ℕ) (B : ℕ → ℝ) (m : ℕ) : ℝ :=
  if (m * j) % 120 = 53 then B m else 0

private lemma physical {H P M N : ℕ} {B A : ℕ → ℝ} (hp : R4Physical H P M N B A)
    (hL : 1 ≤ Real.log H) (j : ℕ) : R4Physical H P M N (longClass j B) A := by
  have h (m : ℕ) (hm : longClass j B m ≠ 0) : B m ≠ 0 := by
    intro he
    exact hm (by simp [longClass, he])
  refine ⟨hp.short, hp.order, hp.lower, hp.upper, hp.exponent, hp.half,
    fun m hm => hp.left m (h m hm), hp.right, fun n m hn hm => hp.inside n m hn (h m hm),
    hp.rough, ?_, hp.shortWeight⟩
  intro m
  unfold longClass
  split
  · exact hp.longWeight m
  · rw [abs_zero]
    exact pow_nonneg (mul_nonneg (zero_le_one.trans hL) (Nat.cast_nonneg _)) _

private lemma classes_eq (m n : ℕ) (B A : ℕ → ℝ) (z : ℝ) :
    B m * A n * (if (m*n) % 120 = 53 then z else 0) =
      ∑ j ∈ classes, longClass j B m * onClass j A n * z := by
  rw [sum_eq_single (n % 120)]
  · simp only [longClass, onClass, ite_true, Nat.mul_mod_mod]
    split <;> simp
  · intro j _ hj
    simp [onClass, Ne.symm hj]
  · intro hn
    have hne : (m * (n % 120)) % 120 ≠ 53 := by
      intro he
      have hcop : Nat.Coprime (m * (n % 120)) 120 := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm, Nat.gcd_rec 120 _, he]
        decide
      exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
        hcop.of_dvd_left (dvd_mul_left _ _)⟩)
    rw [longClass, ite_eq_right hne, zero_mul, zero_mul]

private def masked (H r n : ℕ) : ℝ :=
  if n < H ∧ Odd n then apKernel H r n else 0

private lemma unfold_pair (H r : ℕ) (B A : ArithmeticFunction ℝ) :
    apCentered H r (B * A) =
      ∑ m ∈ Ioc 0 H, ∑ n ∈ Ioc 0 H, B m * A n * masked H r (m * n) := by
  rw [← hb_unfold H B A (masked H r) (fun _ hn => by simp [masked, not_lt.mpr hn.le])]
  unfold apCentered masked
  simp only [mul_ite, mul_zero, ← sum_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_Ico, mem_Ioc, Nat.odd_iff]
  omega

private lemma rectangle {H M N : ℕ} (hM : 2*M ≤ H) (hN : 2*N ≤ H)
    {B A : ArithmeticFunction ℝ} (hA : ∀ n, A n ≠ 0 → n ∈ Ioc N (2*N))
    (hB : ∀ m, B m ≠ 0 → m ∈ Ioc M (2*M))
    (ho : ∀ n, A n ≠ 0 → Odd n)
    (hprod : ∀ n m, A n ≠ 0 → B m ≠ 0 → m*n < H) {r : ℕ} (hr : Nat.Coprime 30 r) :
    apCentered H r (B*A) = ∑ j ∈ classes, r4Rect 1 M N (longClass j B) (onClass j A) r := by
  have hs : (Ioc M (2*M)).filter Odd ⊆ Ioc 0 H := by
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl, hu.trans hM⟩
  have ht : Ioc N (2*N) ⊆ Ioc 0 H := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hl, hu.trans hN⟩
  unfold r4Rect
  conv_rhs => rw [sum_comm]
  rw [unfold_pair, ← sum_subset hs]
  · refine sum_congr rfl fun m hm => ?_
    conv_rhs => rw [sum_comm]
    rw [← sum_subset ht]
    · refine sum_congr rfl fun n _ => ?_
      by_cases ha : A n = 0
      · simp [ha, onClass]
      by_cases hb : B m = 0
      · simp [hb, longClass]
      have hmn := Nat.odd_mul.mpr ⟨(mem_filter.mp hm).2, ho n ha⟩
      rw [masked, ite_eq_left ⟨hprod n m ha hb, hmn⟩, apKernel, ← classes_eq]
      exact congrArg (B m * A n * ·) (if_congr (and_iff_left hr) rfl rfl)
    · intro n _ hn
      have ha : A n = 0 := by_contra fun h => hn (hA n h)
      simp [ha]
  · intro m _ hm
    refine sum_eq_zero fun n _ => ?_
    by_cases hb : B m = 0
    · simp [hb]
    have hmo : ¬ Odd m := fun h => hm (mem_filter.mpr ⟨hB m hb, h⟩)
    simp [masked, Nat.odd_mul, hmo]

private lemma cut (H Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) (F : ArithmeticFunction ℝ) :
    r4Form H Q D R γ ell (fun r => apCentered H r F) =
      artinForm H Q D R γ ell (fun r => apCentered H r F) := by
  unfold r4Form artinForm artinBand artinDs
  simp only [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : Nat.Coprime 30 q
  · rw [ite_eq_left hq]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Nat.Coprime 30 d
    · rw [ite_eq_left hd]
    rw [ite_eq_right hd]
    refine sum_eq_zero fun r _ => ?_
    have h : ¬ Nat.Coprime 30 (q*(d*r)) :=
      fun hc => hd (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hc).2).1
    simp [apCentered, apKernel, h]
  rw [ite_eq_right hq]
  refine sum_eq_zero fun d _ => sum_eq_zero fun r _ => ?_
  have h : ¬ Nat.Coprime 30 (q*(d*r)) := fun hc => hq (Nat.coprime_mul_iff_right.mp hc).1
  simp [apCentered, apKernel, h]

private lemma form_eq {H P M N : ℕ} {B A : ArithmeticFunction ℝ}
    (hM : 2*M ≤ H) (hN : 2*N ≤ H)
    (h₂ : 2 ∈ r3Primes H) (hlarge : 30 ≤ ablRoughPrimeBound H)
    (hp : R4Physical H P M N B A)
    (Q D R : ℕ) (γ ell : ℕ → ℕ → ℂ) :
    r4Form H Q D R γ ell (fun r => apCentered H r (B*A)) =
      ∑ j ∈ classes, artinForm H Q D R γ ell (r4Rect 1 M N (longClass j B) (onClass j A)) := by
  have ho : ∀ n, A n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  rw [cut]
  unfold artinForm
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hrc : Nat.Coprime 30 r := by
    refine Nat.coprime_of_dvd fun p hpp hp30 hpr => ?_
    exact (r5_large_prime hr hpp hpr).not_ge
      ((Nat.le_of_dvd (by decide : 0 < 30) hp30).trans hlarge)
  have hc : Nat.Coprime 30 (q * (d * r)) :=
    Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hq).2,
      Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hd).2, hrc⟩⟩
  dsimp only
  rw [rectangle hM hN hp.right hp.left ho hp.inside hc, Complex.ofReal_sum, mul_sum]

private lemma absorb {H : ℕ} (hL : 120 ≤ Real.log H) (a : ℕ) :
    (classes.card : ℝ) * ((H : ℝ) / (Real.log H)^(a+1)) ≤ (H : ℝ) / (Real.log H)^a := by
  have hl : 0 < Real.log H := lt_of_lt_of_le (by norm_num) hL
  have hc : classes.card ≤ 120 := (card_filter_le _ _).trans_eq (card_range _)
  calc _ ≤ Real.log H * ((H : ℝ) / (Real.log H)^(a+1)) :=
            mul_le_mul_of_nonneg_right ((show (classes.card : ℝ) ≤ 120 by
              exact_mod_cast hc).trans hL) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

end Rect

/-- The fixed-class bound implies the common test for the two- and
four-variable convolutions in the shifted progression. -/
theorem ap_common_of_fixed (h : FixedW) : APCommon := by
  intro hgrh J P a
  obtain ⟨Good, hgood, hw⟩ := h hgrh J P (a+4+1)
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hreal := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hp
  have hlog := Real.tendsto_log_atTop.comp hreal
  have hlarge : ∀ᶠ k : ℕ in atTop, 30 ≤ ablRoughPrimeBound ((2^k:ℕ):ℝ) := by
    filter_upwards [hreal.eventually (abl_eventually_logPower_le_roughCutoff 0
      (C := 30) (by norm_num))] with k hk
    apply Nat.le_floor
    simpa only [Function.comp_apply, pow_zero, mul_one, Nat.cast_ofNat] using hk
  filter_upwards [hw, Rect.collect J a, hp.eventually hgood, hp.eventually r4_two_mem,
    hp.eventually_gt_atTop 1, hlog.eventually_ge_atTop 120, hlarge] with k hw hc hv h₂ hh hl hz
  dsimp only [APCommonAt]
  intro d _ p t j hg f g hf hg'
  apply hc
  intro Q D R hs hR γ ell hγ he
  have hl₁ : 1 ≤ Real.log ((2^k:ℕ):ℝ) := le_trans (by norm_num) hl
  have hphys := hg.physical hh hl₁ hf hg'
  have hshort := hv d P p t j hg g hg'
  rw [Rect.form_eq hg.ranges.1 hg.ranges.2 h₂ hz hphys Q D R γ ell]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : ℕ) (hi : i ∈ Rect.classes) :
      ‖artinForm (2^k) Q D R γ ell (r4Rect 1 (r3MSize (2^k) P p univ t)
        (r3N (2^k) P p t) (Rect.longClass i (r3LongSide (2^k) (P+2) p univ t f g))
        (onClass i (r3ShortSide (2^k) (P+2) p t g)))‖ ≤
        ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+4+1) := by
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    exact hw _ _ _ _ (Rect.physical hphys hl₁ i) hshort i (mem_range.mp hi₁) hi₂
      Q D R hs hR γ ell hγ he
  apply (sum_le_sum hb).trans
  rw [sum_const, nsmul_eq_mul]
  exact Rect.absorb hl (a+4)

end HBFixedSieve
