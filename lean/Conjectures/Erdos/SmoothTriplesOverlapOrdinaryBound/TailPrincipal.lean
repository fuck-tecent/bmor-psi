import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.PrincipalSmoothShortMeanPositivePart

/- Adapted from SmoothTriplesAllTwelveResidueSmoothPairLimits.Fourier.PrincipalSmoothShortMeanPositivePart.
   We use its arithmetic and short-interval lemmas, replacing the square-root cutoff
   by a power in [25/28, 1). -/
open Finset Real Filter MeasureTheory Principal
noncomputable section
namespace OrdinaryTailInput

private lemma powerMass {a : ℝ} (ha : 25/28 ≤ a) (ha' : a < 1) {K N : ℕ} {M C W : ℝ} (hC : 0 < C) (hw : 10 ≤ W)
    (hm : ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ n.primesLE, 1 / (p:ℝ)) - (log (log n) + M)| ≤ C / log n)
    (hkn : K ≤ N) (hk : |log K - a*W^3| ≤ 2*W) (hn : |log N - W^3| ≤ 2*W) :
    |mass K N + log a| ≤ (8*C+32) / W := by
  have hw0 : 0 < W := by linarith
  have h3 : 10*W^2 ≤ W^3 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  have h2 : 10*W ≤ W^2 := by nlinarith
  obtain ⟨hka₁,hka₂⟩ := abs_le.mp hk
  obtain ⟨hc,hd⟩ := abs_le.mp hn
  have ha0 : 0 < a := by linarith
  have hka : 25/28 * W^3 ≤ a*W^3 := mul_le_mul_of_nonneg_right ha (by positivity)
  have hkk : W^2 ≤ log K := by linarith
  have hnn : W^2 ≤ log N := by linarith
  have big (k : ℕ) (h : W^2 ≤ log k) : 3 ≤ k := by
    by_contra! he
    interval_cases k <;> norm_num at h <;> linarith [log_two_lt_d9]
  have hk3 := big K hkk
  have hn3 := big N hnn
  have hK0 : (0:ℝ) < K := by norm_cast; omega
  have hN0 : (0:ℝ) < N := by norm_cast; omega
  have fact {a b : ℝ} (ha' : W^2 ≤ a) (hb' : W^2 ≤ b) (hab : a-b ≤ 6*W) :
      log a - log b ≤ 6/W := by
    have pa : 0 < a := by linarith
    have pb : 0 < b := by linarith
    rw [← log_div pa.ne' pb.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ pb]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hab hw0.le]
  have hlk : 0 < log K := by linarith
  have hln : 0 < log N := by linarith
  have hna : W^2 ≤ a * log N := by
    linarith [mul_le_mul_of_nonneg_right ha hln.le]
  have hc' := mul_le_mul_of_nonneg_left hc ha0.le
  have hd' := mul_le_mul_of_nonneg_left hd ha0.le
  have hw' := mul_le_mul_of_nonneg_right ha'.le hw0.le
  have hf := fact hna hkk (by linarith)
  have hg := fact hkk hna (by linarith)
  rw [log_mul ha0.ne' hln.ne'] at hf hg
  obtain ⟨hm1,hm2⟩ := abs_le.mp ((hm K hk3).trans
    (div_le_div_of_nonneg_left hC.le hw0 (by linarith : W ≤ log K)))
  obtain ⟨hm3,hm4⟩ := abs_le.mp ((hm N hn3).trans
    (div_le_div_of_nonneg_left hC.le hw0 (by linarith : W ≤ log N)))
  have hsum := sum_sdiff (Nat.primesLE_mono hkn) (f := fun p : ℕ => 1/(p:ℝ))
  change mass K N + _ = _ at hsum
  have hpos : 0 < C / W := by positivity
  have hpos' : 0 < 1 / W := by positivity
  simp only [div_eq_mul_inv] at hsum hf hg hm1 hm2 hm3 hm4 hpos hpos' ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma powerHit {d : ℝ} {q K : ℕ} {Z C W : ℝ} (hz : 0 < Z) (hw : 10 ≤ W)
    (hq : 0 < q) (hqk : q ≤ K) (hqw : (q:ℝ) ≤ W)
    (hp : (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ 12*Z/W^2)
    (hm : |mass K ⌊2*Z⌋₊ - d| ≤ (8*C+32)/W) :
    |win (hits q K ⌊2*Z⌋₊) Z (2*Z) - dens q * Z * d| ≤ (8*C+80)*Z/W := by
  have hw0 : 0 < W := by linarith
  let P := primes K ⌊2*Z⌋₊
  have hcard : (P.card : ℝ) ≤ 12*Z/W^2 := by
    apply le_trans _ hp
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast card_le_card (show P ⊆ Nat.primesLE ⌊2*Z⌋₊ from sdiff_subset)
  have hdiff : |win (hits q K ⌊2*Z⌋₊) Z (2*Z) - dens q * Z * mass K ⌊2*Z⌋₊| ≤ 48*Z/W := by
    rw [hit_sum hz hq hqk, mass, mul_sum, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b := ∑ _p ∈ P, 4*W)
    · apply sum_le_sum
      intro p hp
      have hp0 := (prime_mem.mp hp).1.pos
      have h := mask_win hq (by positivity : 0 ≤ Z/(p:ℝ))
        (show Z/(p:ℝ) ≤ 2*Z/p from div_le_div_of_nonneg_right (by linarith) (by positivity))
      rw [show dens q * Z * (1/(p:ℝ)) = dens q * (2*Z/p - Z/p) by ring]
      exact h.trans (by linarith)
    · rw [sum_const, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*W)).trans
      exact le_of_eq (by field_simp; ring)
  have hd := dens01 hq
  have he : |dens q * Z * mass K ⌊2*Z⌋₊ - dens q * Z * d| ≤ Z * ((8*C+32)/W) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hd.1 hz.le)]
    exact mul_le_mul (by nlinarith [hd.2]) hm (abs_nonneg _) hz.le
  apply (abs_sub_le _ (dens q * Z * mass K ⌊2*Z⌋₊) _).trans
  exact (add_le_add hdiff he).trans (le_of_eq (by ring))

private lemma powerGood {d : ℝ} {q K J : ℕ} {Z C W : ℝ} (hz : 0 < Z) (hw : 10 ≤ W)
    (hq : 0 < q) (hqk : q ≤ K) (hqw : (q:ℝ) ≤ W) (hwz : W^2 ≤ Z)
    (hkj : K ≤ J) (hj : ⌊2*Z⌋₊ < (J+1)^2)
    (hp : (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ 12*Z/W^2)
    (hm : ∀ i ∈ ({K,J} : Finset ℕ), |mass i ⌊2*Z⌋₊ - d| ≤ (8*C+32)/W) :
    |win (good q K) Z (2*Z) - (1-d)*dens q * Z| ≤ (8*C+84)*Z/W := by
  have hw0 : 0 < W := by linarith
  have hi (n : ℕ) (hn : n ∈ Ioc ⌊Z⌋₊ ⌊2*Z⌋₊) :=
    hit_bounds (q := q) (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1)
      (mem_Ioc.mp hn).2 hkj hj
  have hl := sum_le_sum (fun n hn => (hi n hn).1)
  have hu := sum_le_sum (fun n hn => (hi n hn).2)
  rw [sum_sub_distrib] at hl hu
  have hs := mask_win hq hz.le (show Z ≤ 2*Z by linarith)
  rw [show 2*Z-Z = Z by ring] at hs
  have hs' := abs_le.mp (hs.trans (show 4*(q:ℝ) ≤ 4*Z/W by
    rw [le_div_iff₀ hw0]; nlinarith))
  have h1 := abs_le.mp (powerHit hz hw hq hqk hqw hp (hm K (by simp)))
  have h2 := abs_le.mp (powerHit hz hw hq (hqk.trans hkj) hqw hp (hm J (by simp)))
  unfold win at *
  rw [show (8*C+84)*Z/W = (8*C+80)*Z/W + 4*Z/W by ring]
  exact abs_le.mpr ⟨by linarith [hs'.1,h1.2], by linarith [hs'.2,h2.1]⟩

private lemma powerTransfer {d : ℝ} (hden : |d| ≤ 1) {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {q : ℕ} (hq : 0 < q) {Z H R A B t : ℝ} (hz : 0 < Z) (hh : 1 ≤ H) (hr : 0 < R)
    (hqr : (q:ℝ) ≤ 4*H*R) (hhz : H ≤ Z*R)
    (hm : |win f Z (2*Z) - d*dens q * Z| ≤ A*Z*R)
    (hv : (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ B*Z*R^2) :
    (∫ x in Z..2*Z, |win f x (x+H) - d*win (mask q) x (x+H)|) ≤
      (2*B + A + 22)*Z*H*R := by
  have hh0 : 0 < H := by linarith
  let m := win f Z (2*Z)/Z
  have hm' : |m - d*dens q| ≤ A*R := by
    dsimp [m]
    rw [show win f Z (2*Z)/Z - d*dens q =
      (win f Z (2*Z) - d*dens q * Z)/Z by field_simp,
      abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact hm.trans (le_of_eq (by ring))
  have he := err_int hf hz hh0 t
  have hw := win_int (Z := Z) hf hh0
  have hc := (win_int (Z := Z) (mask01 q) hh0).const_mul d
  have hi : IntervalIntegrable
      (fun x => |win f x (x+H) - d*win (mask q) x (x+H)|) volume Z (2*Z) := by
    simpa only [Real.norm_eq_abs] using (hw.sub hc).norm
  have hA := he.const_mul (2*H/R)
  have hB : IntervalIntegrable (fun _ => H*m + (A+16+4)*H*R) volume Z (2*Z) :=
    intervalIntegrable_const
  apply (intervalIntegral.integral_mono_on (by linarith : Z ≤ 2*Z) hi
    ((hA.add hB).sub hw) ?_).trans
  · rw [intervalIntegral.integral_sub (hA.add hB) hw, intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hv' : (2*H/R) * (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ 2*B*Z*H*R := by
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*H/R)).trans
      exact le_of_eq (by field_simp)
    have hmZ : m * Z = win f Z (2*Z) := div_mul_cancel₀ _ hz.ne'
    have hl := conservation hf hz hh
    rw [← hmZ] at hl
    linarith only [hv',hl,mul_le_mul_of_nonneg_left hhz hh0.le]
  · intro x hx
    apply pointwise (e := err f Z H t x) (m := m) (A := A+16) hh0 hr
    · apply (short_le hf hz hh0 t x).trans
      have h1 : 1/Z ≤ R := (div_le_iff₀ hz).mpr (by linarith)
      dsimp [m]
      rw [add_div, mul_add H]
      linarith only [mul_le_mul_of_nonneg_left h1 hh0.le]
    · have h0 := mask_win hq (hz.le.trans hx.1) (show x ≤ x+H by linarith)
      rw [show x+H-x = H by ring] at h0
      have hs := hden
      rw [show H*m - d*win (mask q) x (x+H) =
        H*(m - d*dens q) - d*(win (mask q) x (x+H) - dens q * H) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hh0]
      have hl := mul_le_mul_of_nonneg_left hm' hh0.le
      have hu := mul_le_mul hs h0 (abs_nonneg _) (by norm_num)
      linarith only [hl,hu,hqr]

theorem principal (a : ℝ) (ha : 25/28 ≤ a) (ha' : a < 1) : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    let s : ℝ := 1 + Real.log a
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊X ^ a⌋₊ + 1) then 1 else 0
    let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
    (∫ t in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n|) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  have varBound := Conjectures.Erdos.EpsMrtL2ShortVariance
  have mertens := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  classical
  obtain ⟨B,hB,hv⟩ := varBound
  obtain ⟨M,γ,C,hC,_,hmert⟩ := mertens
  have hm : ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ n.primesLE, 1 / (p:ℝ)) - (log (log n) + M)| ≤ C / log n := by
    intro n hn
    have he : (@Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Icc 2 n)) = n.primesLE := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
    rw [← he]
    exact (hmert n hn).2.1
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hwlim : Tendsto (fun X : ℝ => (log X)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨2*(B*26) + (8*C+84) + 22, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hwlim.eventually (eventually_ge_atTop 10), hwlim.eventually (eventually_ge_atTop Y),
    hwlim.eventually (eventually_ge_atTop (1/(1-a)))]
      with X hx hl hw hy hgap
  intro Z H hz hlog hh ht q hq hqt
  let W := (log X)^(1/3:ℝ)
  let K := ⌊X ^ a⌋₊
  let R := (log H)^(-4/5:ℝ)
  change 10 ≤ W at hw
  change Y ≤ W at hy
  change 1 ≤ log X at hl
  have hw0 : 0 < W := by linarith only [hw]
  have hw3 : W^3 = log X := by
    unfold W
    rw [← rpow_mul_natCast (by linarith : 0 ≤ log X),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num, rpow_one]
  have htw : log H ≤ W := ht.trans (rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hh0 : 0 < H := by linarith only [hh]
  obtain ⟨hlz,hwz,hhw,hkw,hj,hl2z,hn,_⟩ := geometry hx hz hw hw3 hlog hh0 htw
  obtain ⟨hr,hrw,htr,hrate⟩ := rate hh hl ht hlz
  have hhz : H ≤ Z*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hrw hz.le)
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hw0).mpr hhw
  have hhz' : H ≤ Z := by nlinarith only [hw,hh0,hhw]
  have h3 : 10*W^2 ≤ W^3 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  have h2 : 10*W ≤ W^2 := by nlinarith
  have ha0 : 0 < a := by linarith
  have hka := mul_le_mul_of_nonneg_right ha (show 0 ≤ W^3 by positivity)
  have hpow : log (X ^ a) = a*W^3 := by rw [log_rpow hx, hw3]
  have hrp : 0 < X ^ a := by positivity
  have hhlog := floor_log hrp (by linarith only [hpow,hka,h3,h2,hw])
  have hk : |log K - a*W^3| ≤ 2*W := by
    dsimp only [K]
    exact abs_le.mpr ⟨by linarith only [hhlog.1,hpow,hw], by linarith only [hhlog.2,hpow,hw]⟩
  change |log (Z/X)| ≤ W at hlog
  change 1/(1-a) ≤ W at hgap
  have hz' := abs_le.mp hlog
  rw [log_div hz.ne' hx.ne', ← hw3] at hz'
  have hkn : K ≤ ⌊2*Z⌋₊ := by
    have h1 := (div_le_iff₀ (sub_pos.mpr ha')).mp hgap
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg W)
    apply Nat.floor_mono
    apply (log_le_log_iff hrp (by positivity : 0 < 2*Z)).mp
    rw [hpow, log_mul (by norm_num) hz.ne']
    linarith only [h4,h2,hw,hz'.1,log_two_gt_d9]
  have hdom : max ⌊√X⌋₊ ⌊√(2*Z)⌋₊ ≤ K := by
    apply max_le <;> apply Nat.floor_mono
    · apply (log_le_log_iff (sqrt_pos_of_pos hx) hrp).mp
      rw [log_sqrt hx.le, hpow, ← hw3]
      linarith only [hka,hl,hw3]
    · apply (log_le_log_iff (by positivity : 0 < √(2*Z)) hrp).mp
      rw [log_sqrt (by positivity), hpow, log_mul (by norm_num) hz.ne']
      linarith only [hz'.2,hka,h3,h2,hw,log_two_lt_d9]
  have hqk : q ≤ K := (show q ≤ ⌊√X⌋₊ by exact_mod_cast ((hqt.trans htw).trans hkw)).trans
    ((le_max_left _ _).trans hdom)
  have hsq : ⌊2*Z⌋₊ < (K+1)^2 := hj.trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ hdom) 2)
  have hp := count_bound hz hw hl2z (hY (2*Z) (by nlinarith only [hy,hw,hwz]))
  have hm' := powerMass ha ha' hC hw hm hkn hk hn
  rw [← sub_neg_eq_add] at hm'
  have hlong := powerGood hz hw hq hqk (hqt.trans htw) hwz le_rfl hsq hp
    (C := C) (d := -log a) (by simpa using hm')
  rw [sub_neg_eq_add] at hlong
  have hlong' : |win (good q K) Z (2*Z) - (1+log a)*dens q*Z| ≤ (8*C+84)*Z*R := by
    apply hlong.trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrw (by positivity)
  obtain ⟨t,_,hv'⟩ := hv Z H (by linarith only [hh]) hhz' (fun n => (good q K n : ℂ))
    (good_one q K) (fun n _ => good_norm q K n) (fun a b _ _ _ => good_mul q K a b)
  have hv'' : (∫ x in Z..2*Z, err (good q K) Z H t x ^ 2) ≤ (B*26)*Z*R^2 := by
    simp only [err, closed, approxMean, twist, wave, Complex.ofReal_sum]
    apply hv'.trans
    exact (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ B*Z)).trans
      (le_of_eq (by unfold R; ring))
  have hden : |1 + log a| ≤ 1 := by
    have hl' := log_le_log (by positivity : (0:ℝ)<1/2) (show 1/2 ≤ a by linarith)
    rw [one_div, log_inv] at hl'
    exact abs_le.mpr ⟨by linarith only [hl',log_two_lt_d9], by linarith only [log_nonpos ha0.le ha'.le]⟩
  have bound := powerTransfer hden (good01 q K) hq hz (by linarith only [hh] : 1 ≤ H) hr
    (hqt.trans htr) hhz hlong' hv''
  intro s f g
  have hs (n : ℕ) : g n = good q K n - (1+log a)*mask q n := by
    dsimp only [g,f,s,good,mask,K]
    split_ifs <;> ring
  simp_rw [hs, sum_sub_distrib, ← mul_sum]
  exact bound

end OrdinaryTailInput
