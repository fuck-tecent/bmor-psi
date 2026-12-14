import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.DispersionSimplify

open scoped BigOperators Classical
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropZhangExp















lemma h5PropZhangExp_eC_conj (θ : ℝ) : starRingEnd ℂ (SwitchSqrt.eC θ) = SwitchSqrt.eC (-θ) := by
  unfold SwitchSqrt.eC
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

lemma h5PropZhangExp_sqrt_add3_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c :=
  (sqrt_add_le (add_nonneg ha hb) hc).trans (add_le_add (sqrt_add_le ha hb) le_rfl)

lemma h5PropZhangExp_sqrt_add5_le {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.sqrt (a + b + c + d + e) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d + Real.sqrt e :=
  (sqrt_add_le (by linarith only [ha, hb, hc, hd]) he).trans
    (add_le_add ((sqrt_add_le (by linarith only [ha, hb, hc]) hd).trans
      (add_le_add (h5PropZhangExp_sqrt_add3_le ha hb hc) le_rfl)) le_rfl)

lemma h5PropZhangExp_sqrt_mul4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a * b * c * d) = Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d := by
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg ha hb) hc), Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_mul ha]

lemma h5PropZhangExp_sqrt_mul5 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * b * c * d * e) = Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d * Real.sqrt e := by
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd), h5PropZhangExp_sqrt_mul4 ha hb hc]

lemma h5PropZhangExp_sqrt_mul6 {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.sqrt (a * b * c * d * e * f) =
      Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d * Real.sqrt e * Real.sqrt f := by
  rw [Real.sqrt_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) hd) he), h5PropZhangExp_sqrt_mul5 ha hb hc hd]

lemma h5PropZhangExp_gcd_mul_left_le {a : ℕ} (ha : 1 ≤ a) (b m : ℕ) : Nat.gcd (a * b) m ≤ a * Nat.gcd b m := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hb : b = 0
  · subst hb; simp; exact Nat.le_mul_of_pos_left m ha
  have h1 : Nat.gcd (a * b) m ∣ a * Nat.gcd b m := by
    have hmul : a * Nat.gcd b m = Nat.gcd (a * b) (a * m) := (Nat.gcd_mul_left a b m).symm
    rw [hmul]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left m a))
  exact Nat.le_of_dvd (Nat.mul_pos ha (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hm))) h1

lemma h5PropZhangExp_gcd_mul_right_le (x a b : ℕ) : Nat.gcd x (a * b) ≤ Nat.gcd x a * Nat.gcd x b := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases ha : a = 0
  · subst ha; simp; exact Nat.le_mul_of_pos_right x (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hx))
  by_cases hb : b = 0
  · subst hb; simp; exact Nat.le_mul_of_pos_left x (Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx))
  have h1 : Nat.gcd x (a * b) ∣ Nat.gcd x a * Nat.gcd x b := by
    have h2 : Nat.gcd x a * Nat.gcd x b = Nat.gcd (Nat.gcd (x * x) (a * x)) (Nat.gcd (x * b) (a * b)) := by
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    rw [h2]
    refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right x (a * b)))
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_right x x)
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_left x a)
    · exact (Nat.gcd_dvd_left x (a * b)).trans (dvd_mul_right x b)
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hx))
    (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hx))) h1

lemma h5PropZhangExp_nat_le_totient_mul_divisors_card : ∀ m : ℕ, 1 ≤ m → m ≤ m.totient * m.divisors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; norm_num
    have hm2 : 2 ≤ m := by omega
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    set k : ℕ := m.factorization p
    have hk_pos : 1 ≤ k := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
    have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
    set r : ℕ := m / p ^ k
    have hmr : m = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have hr_pos : 1 ≤ r := by
      by_contra h0; push Not at h0; have hz : r = 0 := Nat.lt_one_iff.mp h0
      rw [hz, mul_zero] at hmr; omega
    have hr_lt : r < m := by
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      calc r = 1 * r := (one_mul r).symm
        _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
        _ = m := hmr.symm
    have hcop : Nat.Coprime (p ^ k) r := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro hpr
      have hpow_dvd : p ^ (k + 1) ∣ m := by
        rw [hmr, pow_succ]
        obtain ⟨t, ht⟩ := hpr
        exact ⟨t, by rw [ht]; ring⟩
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
      omega
    have htot : m.totient = (p ^ k).totient * r.totient := by
      rw [hmr, Nat.totient_mul hcop]
    have hdiv : m.divisors.card = (p ^ k).divisors.card * r.divisors.card := by
      rw [hmr, hcop.card_divisors_mul]
    have hpk_tot : (p ^ k).totient = p ^ (k - 1) * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by omega)]
    have hpk_div : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hpk_le : p ^ k ≤ (p ^ k).totient * (p ^ k).divisors.card := by
      rw [hpk_tot, hpk_div]
      have hp_le : p ≤ (p - 1) * (k + 1) := by
        have hp2 : 2 ≤ p := hp.two_le
        have h1 : p ≤ (p - 1) * 2 := by omega
        exact h1.trans (Nat.mul_le_mul_left (p - 1) (by omega : 2 ≤ k + 1))
      have hpow : p ^ k = p ^ (k - 1) * p := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      rw [hpow, mul_assoc]
      exact Nat.mul_le_mul_left (p ^ (k - 1)) hp_le
    have hr_le : r ≤ r.totient * r.divisors.card := ih r hr_lt hr_pos
    rw [htot, hdiv, hmr]
    calc p ^ k * r
        ≤ ((p ^ k).totient * (p ^ k).divisors.card) * (r.totient * r.divisors.card) :=
          Nat.mul_le_mul hpk_le hr_le
      _ = ((p ^ k).totient * r.totient) * ((p ^ k).divisors.card * r.divisors.card) := by ring

lemma h5PropZhangExp_sum_gcd_Icc_le {m : ℕ} (hm : 1 ≤ m) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (Nat.gcd m n : ℝ)) ≤ (X : ℝ) * (m.divisors.card : ℝ) := by
  have hpt : ∀ n ∈ Finset.Icc 1 X,
      (Nat.gcd m n : ℝ) ≤ ∑ d ∈ m.divisors, if d ∣ n then (d : ℝ) else 0 := by
    intro n _
    have hd_mem : Nat.gcd m n ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m n, by omega⟩
    have hle := Finset.single_le_sum (f := fun d => if d ∣ n then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hd_mem
    simpa [Nat.gcd_dvd_right m n] using hle
  calc (∑ n ∈ Finset.Icc 1 X, (Nat.gcd m n : ℝ))
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ m.divisors, if d ∣ n then (d : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ d ∈ m.divisors, ∑ n ∈ Finset.Icc 1 X, if d ∣ n then (d : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ m.divisors, (X : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
          have hinj : ∀ a ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n), a / d ∈ Finset.Icc 1 (X / d) := by
            intro a ha
            obtain ⟨haI, hdvd⟩ := Finset.mem_filter.mp ha
            obtain ⟨ha1, haX⟩ := Finset.mem_Icc.mp haI
            obtain ⟨t, rfl⟩ := hdvd
            have ht1 : 1 ≤ t := by nlinarith
            rw [Nat.mul_div_cancel_left _ hd1]
            exact Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact haX)⟩
          have hcard' := Finset.card_le_card_of_injOn (fun a => a / d) hinj (by
            intro a ha b hb hab
            dsimp only at hab
            have hda := (Finset.mem_filter.mp ha).2
            have hdb := (Finset.mem_filter.mp hb).2
            rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab])
          simpa [Nat.card_Icc] using hcard'
        have hmul : (((Finset.Icc 1 X).filter (fun n => d ∣ n)).card : ℝ) * (d : ℝ) ≤ (X : ℝ) := by
          have h1 : ((Finset.Icc 1 X).filter (fun n => d ∣ n)).card * d ≤ X :=
            (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self X d)
          exact_mod_cast h1
        exact hmul
    _ = (X : ℝ) * (m.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma h5PropZhangExp_sum_gcd_Icc_int_le {m : ℕ} (hm : 1 ≤ m) (H : ℕ) :
    (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, (Nat.gcd h.natAbs m : ℝ)) ≤
      2 * (H : ℝ) * (m.divisors.card : ℝ) := by
  have hsplit : (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 =
      (Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ)) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hz0, hlo, hhi⟩
      rcases lt_or_gt_of_ne hz0 with hlt | hgt
      · right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨k, ⟨hk1, hkH⟩, rfl⟩ | ⟨k, ⟨hk1, hkH⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
  rw [hsplit]
  have hdisj : Disjoint ((Finset.Icc 1 H).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 H).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp hz2
    have h1 := (Finset.mem_Icc.mp hk1).1
    have h2 := (Finset.mem_Icc.mp hk2).1
    omega
  have hinj1 : Set.InjOn (fun k : ℕ => (k : ℤ)) (Finset.Icc 1 H) := fun a _ b _ h => Int.ofNat.inj h
  have hinj2 : Set.InjOn (fun k : ℕ => -(k : ℤ)) (Finset.Icc 1 H) := fun a _ b _ h => Int.ofNat.inj (neg_inj.mp h)
  rw [Finset.sum_union hdisj, Finset.sum_image hinj1, Finset.sum_image hinj2]
  have hs1 : (∑ k ∈ Finset.Icc 1 H, (Nat.gcd (k : ℤ).natAbs m : ℝ)) =
      ∑ k ∈ Finset.Icc 1 H, (Nat.gcd m k : ℝ) :=
    Finset.sum_congr rfl fun k _ => by simp [Nat.gcd_comm]
  have hs2 : (∑ k ∈ Finset.Icc 1 H, (Nat.gcd (-(k : ℤ)).natAbs m : ℝ)) =
      ∑ k ∈ Finset.Icc 1 H, (Nat.gcd m k : ℝ) :=
    Finset.sum_congr rfl fun k _ => by simp [Nat.gcd_comm]
  rw [hs1, hs2]
  have hbd := h5PropZhangExp_sum_gcd_Icc_le hm H
  linarith only [hbd]

private lemma card_dyadic_multiples_le {R : ℝ} (hR : 0 ≤ R) {g : ℕ} (hg : 1 ≤ g) :
    (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ≤ 2 * R / (g : ℝ) := by
  have hsub : (dyadicIoc R).filter (fun r => g ∣ r) ⊆ (Finset.Icc 1 ⌊2 * R⌋₊).filter (fun r => g ∣ r) := by
    intro r hr
    obtain ⟨hdy, hdvd⟩ := Finset.mem_filter.mp hr
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hdy
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hdvd⟩
  have hcard : ((Finset.Icc 1 ⌊2 * R⌋₊).filter (fun r => g ∣ r)).card ≤ ⌊2 * R⌋₊ / g := by
    have hinj : ∀ a ∈ (Finset.Icc 1 ⌊2 * R⌋₊).filter (fun r => g ∣ r), a / g ∈ Finset.Icc 1 (⌊2 * R⌋₊ / g) := by
      intro a ha
      obtain ⟨haI, hdvd⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, haX⟩ := Finset.mem_Icc.mp haI
      obtain ⟨t, rfl⟩ := hdvd
      have ht1 : 1 ≤ t := by nlinarith
      rw [Nat.mul_div_cancel_left _ hg]
      exact Finset.mem_Icc.mpr ⟨ht1, (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm]; exact haX)⟩
    have hcard' := Finset.card_le_card_of_injOn (fun a => a / g) hinj (by
      intro a ha b hb hab
      dsimp only at hab
      have hda := (Finset.mem_filter.mp ha).2
      have hdb := (Finset.mem_filter.mp hb).2
      rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hab])
    simpa [Nat.card_Icc] using hcard'
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  rw [le_div_iff₀ hg_pos]
  have h1 : ((dyadicIoc R).filter (fun r => g ∣ r)).card * g ≤ ⌊2 * R⌋₊ :=
    (Nat.mul_le_mul_right g ((Finset.card_le_card hsub).trans hcard)).trans (Nat.div_mul_le_self _ g)
  exact (by exact_mod_cast h1 : (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) * (g : ℝ) ≤ (⌊2 * R⌋₊ : ℝ)).trans
    (Nat.floor_le (by positivity))

lemma h5PropZhangExp_sum_gcd_pairs_dyadic_le {R : ℝ} (hR : (1 : ℝ) / 2 ≤ R) :
    (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ)) ≤
      4 * R ^ 2 * (1 + Real.log (2 * R)) := by
  have hR_pos : 0 < R := by linarith only [hR]
  have h2R_ge1 : 1 ≤ ⌊2 * R⌋₊ := Nat.le_floor (by norm_num; linarith only [hR])
  have hpt : ∀ r₁ ∈ dyadicIoc R, ∀ r₂ ∈ dyadicIoc R,
      (Nat.gcd r₁ r₂ : ℝ) ≤ ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0 := by
    intro r₁ hr₁ r₂ hr₂
    have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
    have hr₁_le : r₁ ≤ ⌊2 * R⌋₊ := (Finset.mem_Ioc.mp hr₁).2
    have hg_mem : Nat.gcd r₁ r₂ ∈ Finset.Icc 1 ⌊2 * R⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r₂ hr₁1, (Nat.gcd_le_left r₂ hr₁1).trans hr₁_le⟩
    have hle := Finset.single_le_sum (f := fun g => if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0)
      (fun g _ => by split_ifs <;> positivity) hg_mem
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using hle
  have hstep1 : (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ)) ≤
      ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (g : ℝ) * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt r₁ hr₁ r₂ hr₂).trans_eq ?_
    have hsw : ∀ r₁, (∑ r₂ ∈ dyadicIoc R, ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0) =
        ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, ∑ r₂ ∈ dyadicIoc R, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    have hfac : ∀ r₁ ∈ dyadicIoc R,
        (∑ r₂ ∈ dyadicIoc R, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0) =
        (if g ∣ r₁ then (1 : ℝ) else 0) * ((g : ℝ) * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ)) := by
      intro r₁ _
      by_cases h1 : g ∣ r₁
      · rw [ite_eq_left h1, one_mul]
        have h2 : ∀ r₂ ∈ dyadicIoc R, (if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) else 0) = if g ∣ r₂ then (g : ℝ) else 0 :=
          fun r₂ _ => by by_cases hr2 : g ∣ r₂ <;> simp [h1, hr2]
        rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right h1, zero_mul]
        apply Finset.sum_eq_zero; intro r₂ _; exact ite_eq_right (fun hc => h1 hc.1)
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hstep2 : (∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (g : ℝ) * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2) ≤
      4 * R ^ 2 * ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (1 : ℝ) / (g : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hc := card_dyadic_multiples_le hR_pos.le hg1
    have hsq : (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2 ≤ (2 * R / (g : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
    have hm := mul_le_mul_of_nonneg_left hsq hg_pos.le
    refine hm.trans_eq ?_; field_simp [hg_pos.ne']; ring
  have hharm : (∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (1 : ℝ) / (g : ℝ)) ≤ 1 + Real.log (2 * R) := by
    have h1 := sum_divisors_rpow_div_le (B := 0) (X := ⌊2 * R⌋₊) le_rfl h2R_ge1
    simp only [Real.rpow_zero, Nat.ceil_zero, pow_zero, pow_one] at h1
    have hlog_le : Real.log (⌊2 * R⌋₊ : ℝ) ≤ Real.log (2 * R) :=
      Real.log_le_log (by exact_mod_cast h2R_ge1) (Nat.floor_le (by positivity))
    linarith only [h1, hlog_le]
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hharm (by positivity)))

lemma h5PropZhangExp_sum_gcd_sq_div_pairs_dyadic_le {R : ℝ} (hR : (1 : ℝ) / 2 ≤ R) :
    (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ((Nat.gcd r₁ r₂ : ℝ) ^ 2 / ((r₁ : ℝ) * (r₂ : ℝ)))) ≤
      8 * R := by
  have hR_pos : 0 < R := by linarith only [hR]
  have hstep0 : (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, ((Nat.gcd r₁ r₂ : ℝ) ^ 2 / ((r₁ : ℝ) * (r₂ : ℝ)))) ≤
      (1 / R ^ 2) * ∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r₂ hr₂ => ?_
    have hr₁_gt : R < (r₁ : ℝ) := by
      have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁).1
      linarith [Nat.lt_floor_add_one R]
    have hr₂_gt : R < (r₂ : ℝ) := by
      have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₂).1
      linarith [Nat.lt_floor_add_one R]
    have hprod : R ^ 2 ≤ (r₁ : ℝ) * (r₂ : ℝ) := by rw [sq]; exact (mul_lt_mul'' hr₁_gt hr₂_gt hR_pos.le hR_pos.le).le
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hR_pos) hprod
  have hpt : ∀ r₁ ∈ dyadicIoc R, ∀ r₂ ∈ dyadicIoc R,
      (Nat.gcd r₁ r₂ : ℝ) ^ 2 ≤ ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0 := by
    intro r₁ hr₁ r₂ _
    have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
    have hr₁_le : r₁ ≤ ⌊2 * R⌋₊ := (Finset.mem_Ioc.mp hr₁).2
    have hg_mem : Nat.gcd r₁ r₂ ∈ Finset.Icc 1 ⌊2 * R⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left r₂ hr₁1, (Nat.gcd_le_left r₂ hr₁1).trans hr₁_le⟩
    have hle := Finset.single_le_sum (f := fun g => if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0)
      (fun g _ => by split_ifs <;> positivity) hg_mem
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using hle
  have hstep1 : (∑ r₁ ∈ dyadicIoc R, ∑ r₂ ∈ dyadicIoc R, (Nat.gcd r₁ r₂ : ℝ) ^ 2) ≤
      ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (g : ℝ) ^ 2 * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt r₁ hr₁ r₂ hr₂).trans_eq ?_
    have hsw : ∀ r₁, (∑ r₂ ∈ dyadicIoc R, ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0) =
        ∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, ∑ r₂ ∈ dyadicIoc R, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro g _
    have hfac : ∀ r₁ ∈ dyadicIoc R,
        (∑ r₂ ∈ dyadicIoc R, if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0) =
        (if g ∣ r₁ then (1 : ℝ) else 0) * ((g : ℝ) ^ 2 * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ)) := by
      intro r₁ _
      by_cases h1 : g ∣ r₁
      · rw [ite_eq_left h1, one_mul]
        have h2 : ∀ r₂ ∈ dyadicIoc R, (if g ∣ r₁ ∧ g ∣ r₂ then (g : ℝ) ^ 2 else 0) = if g ∣ r₂ then (g : ℝ) ^ 2 else 0 :=
          fun r₂ _ => by by_cases hr2 : g ∣ r₂ <;> simp [h1, hr2]
        rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [ite_eq_right h1, zero_mul]
        apply Finset.sum_eq_zero; intro r₂ _; exact ite_eq_right (fun hc => h1 hc.1)
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hstep2 : (∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (g : ℝ) ^ 2 * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2) ≤
      8 * R ^ 3 := by
    have hle : (∑ g ∈ Finset.Icc 1 ⌊2 * R⌋₊, (g : ℝ) ^ 2 * (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2) ≤
        ∑ _g ∈ Finset.Icc 1 ⌊2 * R⌋₊, 4 * R ^ 2 := by
      refine Finset.sum_le_sum fun g hg => ?_
      have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg).1
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      have hsq : (((dyadicIoc R).filter (fun r => g ∣ r)).card : ℝ) ^ 2 ≤ (2 * R / (g : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (card_dyadic_multiples_le hR_pos.le hg1) 2
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (g : ℝ))
      refine hm.trans_eq ?_; field_simp [hg_pos.ne']; ring
    refine hle.trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hfl : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
    have hm := mul_le_mul_of_nonneg_right hfl (show (0 : ℝ) ≤ 4 * R ^ 2 by positivity)
    linarith only [hm, show 2 * R * (4 * R ^ 2) = 8 * R ^ 3 by ring]
  refine hstep0.trans ((mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)).trans_eq ?_)
  field_simp [hR_pos.ne']

end PropZhangExp
end Conjectures.Goldbach.Maynard11over21
