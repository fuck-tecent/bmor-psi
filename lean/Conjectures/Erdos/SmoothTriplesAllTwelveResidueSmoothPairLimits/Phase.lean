import Mathlib
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier

namespace PhaseMask

open Finset Filter

noncomputable section

private def wave (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma root_wave {Q : ℕ} (hQ : 0 < Q) :
    IsPrimitiveRoot (wave (1 / (Q : ℝ))) Q := by
  convert Complex.isPrimitiveRoot_exp Q hQ.ne' using 1
  unfold wave
  push_cast
  ring_nf

private lemma wave_shift (α : ℝ) (m k Q : ℕ) :
    wave ((α + (k : ℝ) / Q) * m) =
      wave (α * m) * (wave (1 / (Q : ℝ)) ^ m) ^ k := by
  unfold wave
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma orthogonal {Q r : ℕ} {z : ℂ} (hQ : 0 < Q) (hr : r < Q)
    (hz : IsPrimitiveRoot z Q) (n : ℕ) :
    (∑ k ∈ range Q, (z ^ n / z ^ r) ^ k) = if n % Q = r then (Q : ℂ) else 0 := by
  have hmod : z ^ (n % Q) = z ^ n := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf z n
  have hne := pow_ne_zero r (hz.ne_zero hQ.ne')
  split_ifs with h
  · rw [h] at hmod
    simp [← hmod, div_self hne]
  · have hdiff : z ^ n / z ^ r ≠ 1 := by
      intro heq
      exact h (hz.pow_inj (Nat.mod_lt n hQ) hr (hmod.trans ((div_eq_one_iff_eq hne).mp heq)))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hdiff)
    rw [geom_sum_mul, div_pow, pow_right_comm z n Q, pow_right_comm z r Q, hz.pow_eq_one]
    simp

private def mass (N D : ℕ) (a u : ℕ → ℂ) (α : ℝ) : ℝ :=
  ∑ v ∈ Icc 1 N, ‖∑ m ∈ Icc 1 D, a (v+m) * u (v+m) * wave (α * m)‖

private def progression (Q r : ℕ) (w : ℂ) (n : ℕ) : ℂ :=
  if n % Q = r then w else 0

private lemma progression_sum {Q r : ℕ} (hQ : 0 < Q) (hr : r < Q)
    (a : ℕ → ℂ) (w : ℂ) (α : ℝ) (v D : ℕ) :
    let z := wave (1 / (Q : ℝ))
    (Q : ℂ) * (∑ m ∈ Icc 1 D,
        a (v+m) * progression Q r w (v+m) * wave (α * m)) =
      ∑ k ∈ range Q, (w * (z ^ v / z ^ r) ^ k) *
        (∑ m ∈ Icc 1 D, a (v+m) * wave ((α + (k : ℝ) / Q) * m)) := by
  intro z
  simp only [mul_sum]
  rw [sum_comm (s := range Q)]
  apply sum_congr rfl
  intro m _
  calc
    _ = (a (v+m) * w * wave (α * m)) *
        (∑ k ∈ range Q, (z ^ (v+m) / z ^ r) ^ k) := by
      rw [orthogonal hQ hr (root_wave hQ)]
      unfold progression
      split <;> ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [wave_shift, pow_add, mul_div_right_comm, mul_pow]
      unfold z
      ring

private lemma progression_bound {N D Q r : ℕ} {a : ℕ → ℂ} {B : ℝ}
    (hQ : 0 < Q) (hr : r < Q) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hf : ∀ β : ℝ, (∑ v ∈ Icc 1 N,
      ‖∑ m ∈ Icc 1 D, a (v+m) * wave (β * m)‖) ≤ B)
    (α : ℝ) : mass N D a (progression Q r w) α ≤ B := by
  apply le_of_mul_le_mul_left _ (show 0 < (Q : ℝ) by exact_mod_cast hQ)
  unfold mass
  rw [mul_sum]
  calc
    _ ≤ ∑ v ∈ Icc 1 N, ∑ k ∈ range Q,
        ‖∑ m ∈ Icc 1 D, a (v+m) * wave ((α + (k : ℝ) / Q) * m)‖ := by
      apply sum_le_sum
      intro v _
      conv_lhs => rw [← Complex.norm_natCast, ← norm_mul, progression_sum hQ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro k _
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      simpa only [norm_mul, norm_pow, norm_div, norm_wave, one_pow, div_one, mul_one] using hw
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_const, card_range, nsmul_eq_mul] using
        (sum_le_sum (s := range Q) (fun k _ => hf (α + (k : ℝ) / Q)))

private lemma mass_sum {N D K : ℕ} {a : ℕ → ℂ} {B α : ℝ} {f : ℕ → ℕ → ℂ}
    (hf : ∀ k ∈ range K, mass N D a (f k) α ≤ B) :
    mass N D a (fun n => ∑ k ∈ range K, f k n) α ≤ (K : ℝ) * B := by
  calc
    _ ≤ ∑ v ∈ Icc 1 N, ∑ k ∈ range K,
        ‖∑ m ∈ Icc 1 D, a (v+m) * f k (v+m) * wave (α * m)‖ := by
      apply sum_le_sum
      intro v _
      simp only [mul_sum, sum_mul]
      rw [sum_comm (s := Icc 1 D)]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [mass, sum_const, card_range, nsmul_eq_mul] using (sum_le_sum hf)

private def layer (u : ℕ → ℂ) (M q : ℕ) (n : ℕ) : ℂ :=
  ∑ r ∈ range (6*M), progression (q*(6*M)) (q*r)
    (if Nat.Coprime r 6 then u q * u r else 0) n

private lemma coprime_mod (w M : ℕ) :
    Nat.Coprime (w % (6*M)) 6 ↔ Nat.Coprime w 6 := by
  rw [Nat.coprime_comm, Nat.coprime_comm (n := w), Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec 6 (w % (6*M)), Nat.gcd_rec 6 w,
    Nat.mod_mul_right_mod]

private lemma coprime_pos {w : ℕ} (h : Nat.Coprime w 6) : 0 < w := by
  by_contra! h0
  have hw := Nat.eq_zero_of_le_zero h0
  subst w
  norm_num at h

private lemma layer_eq {u : ℕ → ℂ} {M q n : ℕ} (hM : 0 < M) (hq : 0 < q) (hn : 0 < n)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b)
    (hper : ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
        a % M = b % M → u a = u b) :
    layer u M q n = if q ∣ n ∧ Nat.Coprime (n/q) 6 then u n else 0 := by
  unfold layer progression
  by_cases hd : q ∣ n
  · obtain ⟨w, rfl⟩ := hd
    have hw : 0 < w := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    simp only [Nat.mul_mod_mul_left, mul_right_inj' hq.ne', sum_ite_eq,
      mem_range, Nat.mod_lt w (show 0 < 6*M by positivity), ite_true,
      Nat.mul_div_cancel_left _ hq, dvd_mul_right, true_and]
    by_cases hc : Nat.Coprime w 6
    · have hr := (coprime_mod w M).mpr hc
      rw [ite_eq_left hr, ite_eq_left hc, hmul _ _ hq hw, hper _ _ hr hc
        (Nat.mod_mod_of_dvd w (dvd_mul_left M 6))]
    · rw [ite_eq_right hc, ite_eq_right (mt (coprime_mod w M).mp hc)]
  · rw [ite_eq_right (fun h => hd h.1)]
    apply sum_eq_zero
    intro r _
    refine ite_eq_right (fun h => hd (Nat.dvd_of_mod_eq_zero ?_))
    rw [← Nat.mod_mul_right_mod n q (6*M), h, Nat.mul_mod_right]

private lemma exact_layer {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    2^i * 3^j ∣ n ∧ Nat.Coprime (n / (2^i * 3^j)) 6 ↔
      n.factorization 2 = i ∧ n.factorization 3 = j := by
  have hp : (2:ℕ).Coprime 3 := by decide
  have hd : 2^i * 3^j ∣ n ↔ i ≤ n.factorization 2 ∧ j ≤ n.factorization 3 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',
        ← Nat.prime_three.pow_dvd_iff_le_factorization hn.ne']
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · exact fun h => (hp.pow i j).mul_dvd_of_dvd_of_dvd h.1 h.2
  by_cases h : 2^i * 3^j ∣ n
  · have hw : 0 < n / (2^i * 3^j) := Nat.div_pos (Nat.le_of_dvd hn h) (by positivity)
    have hle := hd.mp h
    rw [and_iff_right h, show 6 = 2*3 by rfl, Nat.coprime_mul_iff_right,
      Nat.coprime_comm, Nat.coprime_comm (m := 3), Nat.prime_two.coprime_iff_not_dvd,
      Nat.prime_three.coprime_iff_not_dvd, Nat.prime_two.dvd_iff_one_le_factorization hw.ne',
      Nat.prime_three.dvd_iff_one_le_factorization hw.ne', Nat.factorization_div h,
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
    norm_num only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, ite_true, ite_false, smul_eq_mul, mul_one, mul_zero]
    omega
  · exact iff_of_false (fun hh => h hh.1)
      (fun hh => h (hd.mpr ⟨hh.1.ge, hh.2.ge⟩))

private def truncated (u : ℕ → ℂ) (M K n : ℕ) : ℂ :=
  ∑ i ∈ range K, ∑ j ∈ range K, layer u M (2^i * 3^j) n

private lemma truncated_eq {u : ℕ → ℂ} {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    (hmul : ∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b)
    (hper : ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
        a % M = b % M → u a = u b) (K : ℕ) :
    truncated u M K n = if 2^K ∣ n ∨ 3^K ∣ n then 0 else u n := by
  unfold truncated
  have heq (i j : ℕ) :
      layer u M (2^i * 3^j) n =
      if n.factorization 2 = i then (if n.factorization 3 = j then u n else 0) else 0 := by
    rw [layer_eq hM (by positivity) hn hmul hper]
    simp only [exact_layer hn, ite_and]
  simp only [heq, ← ite_sum_zero, sum_ite_eq, mem_range,
    Nat.prime_two.pow_dvd_iff_le_factorization hn.ne',
    Nat.prime_three.pow_dvd_iff_le_factorization hn.ne']
  split_ifs <;> first | rfl | omega

private lemma truncated_bound {N D M : ℕ} {a u : ℕ → ℂ} {B : ℝ}
    (hM : 0 < M) (hu : ∀ n : ℕ, 0 < n → ‖u n‖ = 1)
    (hf : ∀ β : ℝ, (∑ v ∈ Icc 1 N,
      ‖∑ m ∈ Icc 1 D, a (v+m) * wave (β * m)‖) ≤ B)
    (α : ℝ) (K : ℕ) :
    mass N D a (truncated u M K) α ≤ (K : ℝ) * (K * (↑(6*M) * B)) := by
  unfold truncated
  apply mass_sum
  intro i _
  apply mass_sum
  intro j _
  unfold layer
  apply mass_sum
  intro r hr
  have hq : 0 < 2^i * 3^j := by positivity
  apply progression_bound (by positivity) (Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) hq) _ hf
  split_ifs with hc
  · rw [norm_mul, hu _ hq, hu _ (coprime_pos hc), one_mul]
  · simp

private def multiple (q n : ℕ) : ℝ := if q ∣ n then 1 else 0

private lemma count_fixed {N D m q : ℕ} (hq : 0 < q) (hm : m ≤ D) :
    (∑ v ∈ Icc 1 N, multiple q (v+m)) ≤ ((N : ℝ) + D) / q := by
  let S := (Icc 1 N).filter (fun v => q ∣ v+m)
  have hcard : S.card ≤ (N+D) / q := by
    have hle : S.card ≤ (Icc 1 ((N+D) / q)).card := by
      apply card_le_card_of_injOn (fun v => (v+m)/q)
      · intro v hv
        obtain ⟨hv, hd⟩ := mem_filter.mp hv
        obtain ⟨hv1, hvN⟩ := mem_Icc.mp hv
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hq,
          Nat.div_le_div_right (Nat.add_le_add hvN hm)⟩
      · intro v hv w hw heq
        have hvd := (mem_filter.mp hv).2
        have hwd := (mem_filter.mp hw).2
        change (v+m)/q = (w+m)/q at heq
        apply Nat.add_right_cancel (m := m)
        rw [← Nat.div_mul_cancel hvd, ← Nat.div_mul_cancel hwd, heq]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
  unfold multiple
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  calc
    _ ≤ (↑((N+D) / q) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by simpa only [Nat.cast_add] using (Nat.cast_div_le (m := N+D) (n := q) (α := ℝ))

private lemma count_all {N D q : ℕ} (hq : 0 < q) :
    (∑ v ∈ Icc 1 N, ∑ m ∈ Icc 1 D, multiple q (v+m)) ≤
      (D : ℝ) * (((N : ℝ) + D) / q) := by
  rw [sum_comm]
  have h (m : ℕ) (hm : m ∈ Icc 1 D) :=
    count_fixed (N := N) hq (mem_Icc.mp hm).2
  simpa only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using (sum_le_sum h)


private lemma mass_error {a u t : ℕ → ℂ} {q r : ℕ}
    (hq : 0 < q) (hr : 0 < r) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hu : ∀ n : ℕ, 0 < n → ‖u n‖ = 1)
    (ht : ∀ n : ℕ, 0 < n → t n = if q ∣ n ∨ r ∣ n then 0 else u n)
    (N D : ℕ) (α : ℝ) :
    mass N D a u α ≤ mass N D a t α +
      (D : ℝ) * (((N : ℝ) + D) / q) + (D : ℝ) * (((N : ℝ) + D) / r) := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (count_all (N := N) (D := D) hq))
    (count_all (N := N) (D := D) hr))
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  rw [add_assoc, ← sum_add_distrib, ← sub_le_iff_le_add']
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro m _
  have hn : 0 < v+m := Nat.add_pos_left (mem_Icc.mp hv).1 m
  rw [← sub_mul, ← mul_sub, norm_mul, norm_wave, mul_one, norm_mul, ht _ hn]
  have h1 := ha (v+m)
  unfold multiple
  split_ifs <;> simp only [sub_zero, hu _ hn, mul_one, sub_self, norm_zero, mul_zero] <;>
    first | lia | linarith

private lemma D_le_Y {L X Y : ℝ} {D : ℕ} (hL : 3 ≤ L)
    (hX : Real.exp (L ^ (10000 : ℕ)) ≤ X) (hY : X/2 ≤ Y)
    (hD : (D : ℝ) ≤ Real.exp (2*L)) : (D : ℝ) ≤ Y := by
  have hlarge : 2 * L + 1 ≤ L ^ (10000 : ℕ) := by
    calc
      _ ≤ L ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have htwice : Real.exp (2*L) * 2 ≤ Real.exp (L ^ (10000 : ℕ)) := by
    calc
      _ ≤ Real.exp (2*L) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hlarge
  exact le_trans hD (le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (htwice.trans hX)) hY)

private lemma choose_cut :
    ∀ᶠ L : ℝ in atTop, ∃ K : ℕ,
      (K : ℝ) ≤ 3 * L ^ (1/200 : ℝ) ∧ L ≤ (↑(2^K : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (isLittleO_log_rpow_atTop (r := (1/200 : ℝ)) (by norm_num)).bound
      (show (0:ℝ) < 1 by norm_num)] with L hL hlog
  let K := ⌈2 * Real.log L⌉₊
  have hl := Real.log_nonneg hL
  have hL0 : 0 < L := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_pos (Real.rpow_pos_of_pos hL0 (1/200 : ℝ)), one_mul] at hlog
  refine ⟨K, ?_, ?_⟩
  · have hceil : (K : ℝ) < 2 * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hL (show (0:ℝ) ≤ 1/200 by norm_num)]
  · push_cast
    rw [← Real.log_le_log_iff hL0 (by positivity), Real.log_pow]
    have hceil : 2 * Real.log L ≤ (K : ℝ) := Nat.le_ceil _
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) K]

private lemma tail_bound {D q : ℕ} {L Y : ℝ} (hL : 1 ≤ L) (hq : L ≤ (q : ℝ))
    (hD : (D : ℝ) ≤ Y) :
    (D : ℝ) * (((⌊Y⌋₊ : ℝ) + D) / q) ≤
      2 * Y * D * L ^ (-2/25 : ℝ) := by
  have hY : 0 ≤ Y := (Nat.cast_nonneg D).trans hD
  have hL0 : 0 < L := by linarith
  have hpow : L⁻¹ ≤ L ^ (-2/25 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  calc
    _ ≤ (D : ℝ) * ((2 * Y) / L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_div_of_nonneg_left (by positivity) hL0 hq).trans
        (div_le_div_of_nonneg_right (by linarith [Nat.floor_le hY]) hL0.le)
    _ = 2 * Y * D * L⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma main_bound {D K M : ℕ} {C L Y : ℝ} (hL : 1 ≤ L)
    (hK : (K : ℝ) ≤ 3 * L ^ (1/200 : ℝ)) (hC : 0 < C) (hY : 0 ≤ Y) :
    (K : ℝ) * (K * (↑(6*M) * (C * Y * D * L ^ (-9/100 : ℝ)))) ≤
      (9 * ↑(6*M) * C) * Y * D * L ^ (-2/25 : ℝ) := by
  have hL0 : 0 < L := by linarith
  calc
    _ = (K : ℝ)^2 * (↑(6*M) * (C * Y * D * L ^ (-9/100 : ℝ))) := by ring
    _ ≤ (3 * L ^ (1/200 : ℝ))^2 * (↑(6*M) * (C * Y * D * L ^ (-9/100 : ℝ))) := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK 2) (by positivity)
    _ = (9 * ↑(6*M) * C) * Y * D *
        (L ^ (1/200 : ℝ) * L ^ (1/200 : ℝ) * L ^ (-9/100 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      norm_num

private lemma centered_norm (x : ℝ) (hx : x = 1 ∨ x = 0) :
    ‖((x - (1 - Real.log 2) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  rcases hx with rfl | rfl <;> constructor <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

end

end PhaseMask

open PhaseMask

theorem Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Phase : (by
  classical
  exact let allowed : (ℕ → ℂ) → Prop := fun u =>
      (∀ n : ℕ, 0 < n → ‖u n‖ = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
        a % M = b % M → u a = u b
    ∀ u : ℕ → ℂ, allowed u →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X Y : ℝ, Real.exp (L ^ (10000 : ℕ)) ≤ X → X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
    ∀ D : ℕ, Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2*L) → ∀ α : ℝ,
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let e : ℝ → ℂ := fun t => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
      ((f (v+m) - s : ℝ) : ℂ) * u (v+m) * e (α * (m : ℝ))‖) ≤
       C * Y * (D : ℝ) * L ^ (-2/25 : ℝ)) := by
  classical
  intro allowed u hu
  obtain ⟨hu, hmul, M, hM, hper⟩ := hu
  obtain ⟨C, hC, hF⟩ := Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier
  refine ⟨9 * ↑(6*M) * C + 4, by positivity, ?_⟩
  filter_upwards [hF, choose_cut, Filter.eventually_ge_atTop (3 : ℝ)] with L hf hcut hL
  obtain ⟨K, hK, htwo⟩ := hcut
  have hL1 : 1 ≤ L := by linarith
  have hthree : L ≤ (↑(3^K : ℕ) : ℝ) := by
    refine htwo.trans ?_
    exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 3) K)
  intro X Y hX hY hY' D hD hD' α s f e
  have hDY := D_le_Y hL hX hY hD'
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg D).trans hDY
  let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ)
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    apply centered_norm
    unfold f
    split <;> simp
  have hbase (β : ℝ) :
      (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
        a (v+m) * wave (β * m)‖) ≤ C * Y * D * L ^ (-9/100 : ℝ) :=
    hf X Y hX hY hY' D hD hD' β
  have htrunc := (truncated_bound hM hu hbase α K).trans (main_bound hL1 hK hC hY0)
  have ht (n : ℕ) (hn : 0 < n) := truncated_eq hM hn hmul hper K
  change mass ⌊Y⌋₊ D a u α ≤ _
  refine (mass_error (by positivity) (by positivity) ha hu ht ⌊Y⌋₊ D α).trans ?_
  refine (add_le_add (add_le_add htrunc (tail_bound hL1 htwo hDY))
    (tail_bound hL1 hthree hDY)).trans ?_
  exact le_of_eq (by ring)
