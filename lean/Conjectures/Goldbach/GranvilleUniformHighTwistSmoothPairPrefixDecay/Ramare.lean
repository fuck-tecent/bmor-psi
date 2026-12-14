import Mathlib
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A finite form of Ramaré's identity. The argument follows the prime-factor
weight of Matomäki–Radziwiłł (2016), Lemma 12. The factorisation here is
over an exact moving interval, with the diagonal prime squares counted directly.
-/

noncomputable section
namespace GranTwist.Ramare

open Finset

private def hits (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter (fun p => p ∣ n)

private def layer (S : Finset ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  f m / (((hits S m).card + 1 : ℕ) : ℂ)

private lemma hits_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hp : p ∈ S) (m : ℕ) : hits S (p*m) = insert p (hits S m) := by
  ext r
  simp only [hits, mem_insert, mem_filter]
  by_cases hr : r ∈ S
  · rw [(hS r hr).dvd_mul, Nat.prime_dvd_prime_iff_eq (hS r hr) (hS p hp)]
    simp [hr]
  · simp [hr, show r ≠ p from fun e => hr (e ▸ hp)]

private lemma weighted_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) : ‖f n / (k : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt hk)]
  rw [one_mul]
  exact (hf n).trans (by exact_mod_cast hk)

private lemma split_mark (S : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    (if (hits S n).Nonempty then f n else 0) =
      ∑ p ∈ S, if p ∣ n then f n / ((hits S n).card : ℂ) else 0 := by
  rw [← sum_filter, show S.filter (fun p => p ∣ n) = hits S n from rfl]
  by_cases hh : (hits S n).Nonempty
  · have hc : ((hits S n).card : ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hh).ne'
    rw [ite_eq_left hh, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc]
  · simp [not_nonempty_iff_eq_empty.mp hh]

private lemma split_error {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, f (m*n) = f m * f n)
    {p : ℕ} (hp : p ∈ S) (n : ℕ) :
    ‖(if p ∣ n then f n / ((hits S n).card : ℂ) else 0) -
      (if p ∣ n then f p * layer S f (n / p) else 0)‖ ≤
        if p^2 ∣ n then (2:ℝ) else 0 := by
  by_cases hn : p ∣ n
  · rw [ite_eq_left hn, ite_eq_left hn]
    have hmul := Nat.mul_div_cancel' hn
    have he : f p * layer S f (n / p) = f n / (((hits S (n / p)).card + 1 : ℕ) : ℂ) := by
      rw [layer, ← mul_div_assoc, ← hm, hmul]
    rw [he]
    by_cases hs : p^2 ∣ n
    · have hpos : 1 ≤ (hits S n).card := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hn⟩⟩
      rw [ite_eq_left hs]
      exact (norm_sub_le _ _).trans (by
        simpa only [one_add_one_eq_two] using add_le_add (weighted_le hf n hpos)
          (weighted_le hf n (Nat.succ_pos (hits S (n / p)).card)))
    · have he' := hits_mul hS hp (n / p)
      rw [hmul] at he'
      have hn' : p ∉ hits S (n / p) := by
        intro h
        apply hs
        rw [sq]
        exact dvd_trans (mul_dvd_mul_left p (mem_filter.mp h).2) (dvd_of_eq hmul)
      rw [he', card_insert_of_notMem hn', sub_self, norm_zero, ite_eq_right hs]
  · rw [ite_eq_right hn, ite_eq_right hn, sub_self, norm_zero]
    split <;> norm_num

private lemma square_count (p x h : ℕ) (hp : 0 < p) :
    (∑ n ∈ Ioc x (x+h), if p^2 ∣ n then (2 : ℝ) else 0) ≤
      2 * ((x+h : ℕ) : ℝ) / (p:ℝ)^2 := by
  have hp' : 0 < p^2 := by positivity
  have hi : ((Ioc x (x+h)).filter (fun n => p^2 ∣ n)).card ≤
      (Icc 1 ((x+h) / p^2)).card := by
    apply card_le_card_of_injOn (fun n => n / p^2)
    · intro n hn
      obtain ⟨hn, hd⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp',
        Nat.div_le_div_right hn₂⟩
    · intro n hn m hm hnm
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (fun t => t * p^2) hnm).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hi
  have hb := (Nat.le_div_iff_mul_le hp').mp hi
  rw [← sum_filter, sum_const, nsmul_eq_mul, le_div_iff₀ (by positivity),
    mul_comm _ (2:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast hb

private lemma reindex {p : ℕ} (hp : 0 < p) (x h : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Ioc x (x+h), if p ∣ n then a (n / p) else 0) =
      ∑ m ∈ Icc 1 (x+h), if x < p*m ∧ p*m ≤ x+h then a m else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun n => n / p) (fun m => p*m) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
    rw [mem_filter, mem_Icc, Nat.mul_div_cancel' hd]
    exact ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp,
      (Nat.div_le_self n p).trans hn₂⟩, hn₁, hn₂⟩
  · intro m hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_filter.mp hm).2, dvd_mul_right _ _⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp

/-- A prime factor is counted with the reciprocal of the number of choices.
Replacing this denominator by its value on the complementary factor costs
at most twice the total number of multiples of the prime squares. -/
theorem decomp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, f (m*n) = f m * f n)
    (x h : ℕ) :
    ‖∑ n ∈ Ioc x (x+h), if (S.filter (fun p => p ∣ n)).Nonempty then f n else 0‖ ≤
    (∑ p ∈ S, 2 * ((x+h : ℕ) : ℝ) / (p:ℝ)^2) +
    ∑ m ∈ Icc 1 (x+h), ‖∑ p ∈ S.filter (fun p => x < p*m ∧ p*m ≤ x+h), f p‖ := by
  change ‖∑ n ∈ Ioc x (x+h), if (hits S n).Nonempty then f n else 0‖ ≤ _
  simp_rw [split_mark]
  rw [sum_comm]
  refine (norm_le_norm_sub_add _
    (∑ p ∈ S, ∑ n ∈ Ioc x (x+h), if p ∣ n then f p * layer S f (n / p) else 0)).trans
      (add_le_add ?_ ?_)
  · rw [← sum_sub_distrib]
    refine norm_sum_le_of_le _ fun p hp => ?_
    rw [← sum_sub_distrib]
    exact (norm_sum_le_of_le _ (fun n _ => split_error hS hf hm hp n)).trans
      (square_count p x h (hS p hp).pos)
  · have he := sum_congr (s₁ := S) rfl (fun p hp =>
      reindex (hS p hp).pos x h (fun m => f p * layer S f m))
    rw [he, sum_comm]
    refine norm_sum_le_of_le _ fun m _ => ?_
    rw [← sum_filter, ← sum_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (weighted_le hf m (Nat.succ_pos (hits S m).card))

private lemma fourth_root {t y : ℝ} (ht : 0 < t) (hy : (t^6)^4 ≤ y) :
    y ^ (-(1/4:ℝ)) ≤ 1 / t^6 := by
  have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [Real.rpow_neg hpos.le, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h := Real.rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 1/4)
  rwa [← Real.rpow_natCast_mul (show 0 ≤ t^6 from by positivity), Nat.cast_ofNat,
    show (4:ℝ) * (1/4) = 1 from by norm_num, Real.rpow_one] at h

private lemma inner {P Q t : ℝ} (ht : 1 ≤ t) (hP : 2*(t^6)^4 ≤ P) (hQ : 0 < Q)
    {f : ℕ → ℂ}
    (hpr : ∀ y y' : ℝ, P/2 ≤ y → y ≤ Q → y ≤ y' → y' ≤ 2*y → y' ≤ Q →
      ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p‖ ≤ 2*y*y^(-(1/4:ℝ)))
    {m x h : ℕ} (hm : 1 ≤ m) (hh : h ≤ x) :
    ‖∑ p ∈ ((Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime).filter
        (fun p => x < p*m ∧ p*m ≤ x+h), f p‖ ≤
      (4*(x:ℝ)/t^6) * (m:ℝ)⁻¹ := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let y := max ((x:ℝ) / m) ((⌈P⌉₊ : ℝ) - 1)
  let z := min (((x+h:ℕ):ℝ) / m) Q
  have hy : P / 2 ≤ y := by
    refine le_trans ?_ (le_max_right _ _)
    linarith only [Nat.le_ceil P, hP, one_le_pow₀ (one_le_pow₀ ht : 1 ≤ t^6) (n:=4)]
  have hy0 : 0 < y := by linarith only [hP, hy, show 0 < (t^6)^4 from by positivity]
  have hz0 : 0 ≤ z := le_min (by positivity) hQ.le
  have hz : z ≤ 2*((x:ℝ) / m) := by
    refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hm'.le
    exact_mod_cast (show x+h ≤ 2*x from by omega)
  have heq : ((Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime).filter (fun p => x < p*m ∧ p*m ≤ x+h)
      = (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime := by
    ext p
    have h1 : (⌈P⌉₊ : ℝ) - 1 < (p:ℝ) ↔ ⌈P⌉₊ ≤ p := by
      rw [sub_lt_iff_lt_add]
      exact_mod_cast Nat.lt_succ_iff
    have h2 : (x:ℝ)/m < p ↔ x < p*m := by
      rw [div_lt_iff₀ hm']
      norm_cast
    have h3 : (p:ℝ) ≤ ((x+h:ℕ):ℝ) / m ↔ p*m ≤ x+h := by
      rw [le_div_iff₀ hm']
      norm_cast
    simp only [mem_filter, mem_Icc, mem_Ioc, Nat.floor_lt hy0.le, Nat.le_floor_iff hz0,
      Nat.le_floor_iff hQ.le, y, z, max_lt_iff, le_min_iff, h1, h2, h3]
    tauto
  rw [heq]
  by_cases hyz : y ≤ z
  · refine (hpr y z hy (hyz.trans (min_le_right _ _)) hyz
      (hz.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      (min_le_right _ _)).trans ?_
    calc 2*y*y^(-(1/4:ℝ))
        ≤ 2*(2*((x:ℝ)/m))*(1/t^6) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hyz.trans hz) (by norm_num))
            (fourth_root ht' (by linarith only [hy, hP])) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono (le_of_not_ge hyz)), filter_empty, sum_empty, norm_zero]
    positivity

private lemma harmonic_weight {S : Finset ℕ} {R c : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ R) (a : ℕ → ℝ)
    (ha : ∀ n ∈ S, a n ≤ c * (n:ℝ)⁻¹) : (∑ n ∈ S, a n) ≤ c * (1 + Real.log R) := by
  have hs : S ⊆ Icc 1 ⌊R⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(hS n hn).1, Nat.le_floor (hS n hn).2⟩
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity)).trans ?_
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_floor_le_one_add_log R hR

/-- A sharp cutoff is harmless on the long interval: fixing the complementary
factor leaves a single prime interval of ratio at most two. -/
theorem estimate {P Q t R : ℝ} (ht : 1 ≤ t) (hP : 2*(t^6)^4 ≤ P)
    (hQ : 0 < Q) (hR : 1 ≤ R) (hQR : Q ≤ R)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, f (m*n) = f m * f n)
    (hpr : ∀ y y' : ℝ, P/2 ≤ y → y ≤ Q → y ≤ y' → y' ≤ 2*y → y' ≤ Q →
      ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p‖ ≤ 2*y*y^(-(1/4:ℝ)))
    {x h : ℕ} (hh : h ≤ x) (hx : ((x+h:ℕ):ℝ) ≤ R) :
    ‖∑ n ∈ Ioc x (x+h), if (((Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime).filter
        (fun p => p ∣ n)).Nonempty then f n else 0‖ ≤
      8*(x:ℝ)/t^6 * (1 + Real.log R) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  let S := (Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime
  have hs : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hs' : ∀ p ∈ S, P ≤ (p:ℝ) ∧ (p:ℝ) ≤ Q := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact ⟨Nat.ceil_le.mp h₁, (Nat.le_floor_iff hQ.le).mp h₂⟩
  have hc : 0 ≤ 4*(x:ℝ)/t^6 := by positivity
  have hbs : ∀ p ∈ S, 1 ≤ p ∧ (p:ℝ) ≤ R :=
    fun p hp => ⟨(hs p hp).one_lt.le, (hs' p hp).2.trans hQR⟩
  have hbm : ∀ m ∈ Icc 1 (x+h), 1 ≤ m ∧ (m:ℝ) ≤ R :=
    fun m hm => ⟨(mem_Icc.mp hm).1, (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hx⟩
  refine (decomp hs hf hm x h).trans ?_
  rw [show 8*(x:ℝ)/t^6 * (1+Real.log R) =
    4*x/t^6 * (1+Real.log R) + 4*x/t^6 * (1+Real.log R) by ring]
  refine add_le_add (harmonic_weight hR hc hbs _ ?_)
    (harmonic_weight hR hc hbm _ (fun m hm => inner ht hP hQ hpr (mem_Icc.mp hm).1 hh))
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
  have htp : t^6 ≤ (p:ℝ) := by
    have hd : t^6 ≤ (t^6)^4 := le_self_pow₀ (one_le_pow₀ ht) (by decide)
    linarith only [hd, hP, (hs' p hp).1, show 0 ≤ t^6 from by positivity]
  calc 2*((x+h:ℕ):ℝ) / (p:ℝ)^2
      ≤ 4*(x:ℝ) / (t^6*p) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
        · exact_mod_cast (show 2*(x+h) ≤ 4*x by omega)
        · rw [sq]
          exact mul_le_mul_of_nonneg_right htp hp0.le
    _ = _ := by ring

end GranTwist.Ramare
