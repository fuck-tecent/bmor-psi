import Mathlib

theorem Conjectures.Erdos.SmoothTriplesBinomialPoissonSpectralTail : (by
  classical
  exact
    ∀ (V r : ℝ), 0 < V → 0 < r → ∀ (M h : ℕ) (I : Finset ℕ) (c : ℕ → ℝ),
    (∀ n ∈ I, h ≤ n) →
    let lam := fun (i : ℕ) =>
      ((Nat.choose M i : ℕ) : ℝ) / (2 : ℝ) ^ M
    let u := fun (k : ℕ) =>
      ∑ j ∈ Finset.range (k+1), lam (k-j) *
        (Real.exp (-r * V) * (r * V) ^ j / (j.factorial : ℝ))
    let τ := r * Real.sqrt (V / (1+r))
    let v := fun (n k : ℕ) =>
      τ ^ n / Real.sqrt (n.factorial : ℝ) *
        ∑ i ∈ Finset.range (min n k + 1), (n.choose i : ℝ) * (-1 : ℝ) ^ (n-i) * u (k-i)
    ∀ K : ℕ, (∑ k ∈ Finset.range (K+1), (∑ n ∈ I, c n * v n k)^2) ≤
      (∑ n ∈ I, (c n)^2) * (τ^2 / (r * V + (M : ℝ) / 4))^h) := by
  classical
  intro V r hV hr M h I c hI lam u τ v K
  let a := r * V
  let d := a + (M : ℝ) / 4
  have ha : 0 < a := mul_pos hr hV
  have hd : 0 < d := by unfold d; positivity
  have ht : τ ^ 2 ≤ a := by
    dsimp [τ, a]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 1 + r)).2
    nlinarith only [mul_pos hr hV]
  have htd : τ ^ 2 ≤ d := ht.trans (le_add_of_nonneg_right (by positivity))
  let b := fun k : ℕ => Real.exp (-a) * a ^ k / (k.factorial : ℝ)
  let f := fun k : ℕ => ∑ n ∈ I, c n * v n k
  let g := fun z : ℂ =>
    ((z + 1) / 2) ^ M * Complex.exp ((a : ℂ) * (z - 1)) *
      ∑ n ∈ I, (c n : ℂ) * ((τ : ℂ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) *
        (z - 1) ^ n)
  have hconv (m : ℕ) (A B : ℕ → ℝ) (z S : ℂ)
      (hs : HasSum (fun k : ℕ => (B k : ℂ) * z ^ k) S) :
      HasSum (fun k : ℕ =>
        ((∑ i ∈ Finset.range (min m k + 1), A i * B (k - i) : ℝ) : ℂ) * z ^ k)
        ((∑ i ∈ Finset.range (m + 1), (A i : ℂ) * z ^ i) * S) := by
    let F := fun i k : ℕ =>
      if i ≤ k then (A i : ℂ) * (B (k-i) : ℂ) * z ^ k else 0
    have hshift (i : ℕ) : HasSum (F i) ((A i : ℂ) * z ^ i * S) := by
      have hi : Function.Injective (fun k : ℕ => k + i) := by
        intro x y he
        exact Nat.add_right_cancel he
      have hz : ∀ k ∉ Set.range (fun j : ℕ => j + i), F i k = 0 := by
        intro k hk
        have hn : ¬ i ≤ k := fun he => hk ⟨k-i, Nat.sub_add_cancel he⟩
        simp [F, hn]
      apply (hi.hasSum_iff hz).mp
      convert hs.mul_left ((A i : ℂ) * z ^ i) using 1
      funext k
      simp only [Function.comp_apply, F, ite_eq_left (Nat.le_add_left i k), Nat.add_sub_cancel,
        pow_add]
      ring
    have H (T : Finset ℕ) : HasSum (fun k => ∑ i ∈ T, F i k)
        ((∑ i ∈ T, (A i : ℂ) * z ^ i) * S) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        simp only [Finset.sum_insert hi, add_mul]
        exact (hshift i).add ih
    convert H (Finset.range (m+1)) using 1
    funext k
    rw [Complex.ofReal_sum, Finset.sum_mul]
    trans ∑ i ∈ Finset.range (min m k + 1), F i k
    · apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (min_le_right m k)
      simp [F, hik]
    · refine Finset.sum_subset
        (Finset.range_mono (Nat.succ_le_succ (min_le_left m k))) ?_
      intro i hi hn
      simp only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hi hn
      have hik : ¬ i ≤ k := fun he => hn ⟨hi, he⟩
      simp [F, hik]
  have hgen (z : ℂ) : HasSum (fun k : ℕ => (f k : ℂ) * z ^ k) (g z) := by
    have hb : HasSum (fun k : ℕ => (b k : ℂ) * z ^ k)
        (Complex.exp ((a : ℂ) * (z - 1))) := by
      have he : HasSum (fun k : ℕ => ((a : ℂ) * z) ^ k / (k.factorial : ℂ))
          (Complex.exp ((a : ℂ) * z)) := by
        rw [Complex.exp_eq_exp_ℂ]
        apply NormedSpace.expSeries_div_hasSum_exp
      rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add,
        mul_comm (Complex.exp ((a : ℂ) * z))]
      convert he.mul_left (Complex.exp (-(a : ℂ))) using 1
      funext k
      dsimp [b]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
      ring
    have hu : HasSum (fun k : ℕ => (u k : ℂ) * z ^ k)
        (((z + 1) / 2) ^ M * Complex.exp ((a : ℂ) * (z - 1))) := by
      have hl : (∑ i ∈ Finset.range (M + 1), (lam i : ℂ) * z ^ i) =
          ((z + 1) / 2) ^ M := by
        rw [div_pow, add_pow, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [lam]
        simp only [one_pow]
        push_cast
        ring
      have hc := hconv M lam b z _ hb
      rw [hl] at hc
      convert hc using 1
      funext k
      suffices hku : u k =
          ∑ i ∈ Finset.range (min M k + 1), lam i * b (k-i) by rw [hku]
      dsimp [u]
      rw [← Finset.sum_range_reflect]
      trans ∑ i ∈ Finset.range (k+1), lam i * b (k-i)
      · apply Finset.sum_congr rfl
        intro i hi
        have hil : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [Nat.add_sub_cancel, Nat.sub_sub_self hil]
        simp [b, a, neg_mul]
      · symm
        refine Finset.sum_subset
          (Finset.range_mono (Nat.succ_le_succ (min_le_right M k))) ?_
        intro i hi hn
        simp only [Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hi hn
        have hmi : M < i := lt_of_not_ge fun he => hn ⟨he, hi⟩
        simp [lam, Nat.choose_eq_zero_of_lt hmi]
    let U := ((z + 1) / 2) ^ M * Complex.exp ((a : ℂ) * (z - 1))
    have hv (n : ℕ) : HasSum (fun k : ℕ => ((c n * v n k : ℝ) : ℂ) * z ^ k)
        (U * ((c n : ℂ) * ((τ : ℂ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) *
          (z - 1) ^ n))) := by
      let A := fun i : ℕ => (n.choose i : ℝ) * (-1 : ℝ) ^ (n-i)
      have hp : (∑ i ∈ Finset.range (n+1), (A i : ℂ) * z ^ i) = (z-1)^n := by
        rw [sub_eq_add_neg, add_pow]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [A]
        push_cast
        ring
      have hc := hconv n A u z U hu
      rw [hp] at hc
      convert hc.mul_left (((c n * (τ ^ n / Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ)) using 1
      · funext k
        dsimp [v, A]
        simp only [Complex.ofReal_mul]
        ring
      · push_cast
        ring
    have Hall (T : Finset ℕ) : HasSum
        (fun k : ℕ => ((∑ n ∈ T, c n * v n k : ℝ) : ℂ) * z ^ k)
        (U * ∑ n ∈ T, (c n : ℂ) * ((τ : ℂ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) *
          (z - 1) ^ n)) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert n T hn ih =>
        simp only [Finset.sum_insert hn, Complex.ofReal_add, add_mul, mul_add]
        exact (hv n).add ih
    exact Hall I
  let C := ∑ n ∈ I, (c n)^2
  let q := τ^2 / d
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hq : 0 ≤ q := div_nonneg (sq_nonneg _) hd.le
  have hq1 : q ≤ 1 := (div_le_one hd).2 htd
  have hunit (z : ℂ) (hz : ‖z‖ = 1) : ‖g z‖ ^ 2 ≤ C * q ^ h := by
    let t := ‖z - 1‖ ^ 2
    have ht0 : 0 ≤ t := sq_nonneg _
    have hzz : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
    have ht' : t = 2 - 2 * z.re := by
      dsimp [t]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith only [hzz]
    have hplus : ‖(z + 1) / 2‖ ^ 2 = 1 - t / 4 := by
      rw [norm_div, div_pow, Complex.sq_norm (z + 1), Complex.normSq_apply, ht']
      norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
      nlinarith only [hzz]
    have hbin : ‖((z + 1) / 2) ^ M‖ ^ 2 ≤ Real.exp ((M : ℝ) * (-(t/4))) := by
      rw [norm_pow, ← pow_mul, Nat.mul_comm M, pow_mul, Real.exp_nat_mul]
      apply pow_le_pow_left₀ (sq_nonneg _)
      rw [hplus]
      linarith only [Real.add_one_le_exp (-(t/4))]
    have hk : ‖((z + 1) / 2) ^ M * Complex.exp ((a : ℂ) * (z - 1))‖ ^ 2 ≤
        Real.exp (-(d * t)) := by
      rw [norm_mul, mul_pow, Complex.norm_exp]
      refine (mul_le_mul_of_nonneg_right hbin (sq_nonneg _)).trans_eq ?_
      rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.one_re]
      dsimp [d]
      rw [ht']
      ring
    let w := fun n : ℕ => (τ : ℂ) ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) * (z - 1) ^ n
    have hw (n : ℕ) : ‖w n‖ ^ 2 = q ^ n * ((d * t) ^ n / (n.factorial : ℝ)) := by
      have hs (x : ℝ) : (x^n)^2 = (x^2)^n := by
        rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
      dsimp [w]
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, div_pow, Real.sq_sqrt (by positivity), hs, hs, sq_abs]
      have he : q * (d*t) = τ^2 * t := by
        rw [← mul_assoc, show q * d = τ^2 from div_mul_cancel₀ _ hd.ne']
      rw [← mul_div_assoc, ← mul_pow, he, mul_pow]
      dsimp [t]
      ring
    have hseries : (∑ n ∈ I, (d*t)^n / (n.factorial : ℝ)) ≤ Real.exp (d*t) := by
      have he : HasSum (fun n : ℕ => (d*t)^n / (n.factorial : ℝ)) (Real.exp (d*t)) := by
        rw [Real.exp_eq_exp_ℝ]
        apply NormedSpace.expSeries_div_hasSum_exp
      exact (he.summable.sum_le_tsum I (fun _ _ => by positivity)).trans_eq he.tsum_eq
    have hwI : (∑ n ∈ I, ‖w n‖ ^ 2) ≤ q ^ h * Real.exp (d * t) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hseries (pow_nonneg hq h))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      rw [hw]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1 (hI n hn))
        (by positivity)
    have hcs : ‖∑ n ∈ I, (c n : ℂ) * w n‖ ^ 2 ≤ C * (q ^ h * Real.exp (d*t)) := by
      calc
        _ ≤ (∑ n ∈ I, |c n| * ‖w n‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
            (norm_sum_le I (fun n => (c n : ℂ) * w n))
        _ ≤ (∑ n ∈ I, |c n| ^ 2) * ∑ n ∈ I, ‖w n‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq I (fun n => |c n|) (fun n => ‖w n‖)
        _ ≤ _ := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_left hwI hC
    dsimp only [g]
    rw [norm_mul, mul_pow]
    refine (mul_le_mul hk hcs (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    calc
      _ = C * q ^ h * (Real.exp (-(d*t)) * Real.exp (d*t)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let P := fun (N : ℕ) (z : ℂ) => ∑ k ∈ Finset.range N, (f k : ℂ) * z ^ k
  have hparseval (N : ℕ) (hN : 0 < N) (B : ℝ)
      (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖P N z‖ ^ 2 ≤ B) :
      (∑ i ∈ Finset.range N, (f i)^2) ≤ B := by
    let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
    let : NeZero N := ⟨hN.ne'⟩
    have hw : IsPrimitiveRoot w N := by
      apply Complex.isPrimitiveRoot_exp
      exact hN.ne'
    have hn : ‖w‖ = 1 := by
      dsimp [w]
      rw [Complex.norm_exp]
      simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hconj (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * (starRingEnd ℂ) x := by
      rw [Complex.sq_norm, Complex.mul_conj]
    have hwc (i : ℕ) : w^i * (starRingEnd ℂ) (w^i) = 1 := by
      rw [← hconj, norm_pow, hn, one_pow, one_pow, Complex.ofReal_one]
    have hswap (i j : ℕ) : (w ^ i) ^ j = (w ^ j) ^ i := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    have hdiff (i j : ℕ) (hij : i < j) (hj : j < N) (he : w^i = w^j) : False := by
      have hdiv : N ∣ (j-i) := by
        apply hw.dvd_of_pow_eq_one
        apply mul_right_cancel₀ (pow_ne_zero i hw0)
        rw [← pow_add, Nat.sub_add_cancel hij.le, one_mul, he]
      have hl := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hdiv
      omega
    have hort (i j : ℕ) (hi : i ∈ Finset.range N) (hj : j ∈ Finset.range N) :
        (∑ l ∈ Finset.range N, (w^l)^i * (starRingEnd ℂ) ((w^l)^j)) =
          if i = j then (N : ℂ) else 0 := by
      have hpow (l : ℕ) : (w^l)^i * (starRingEnd ℂ) ((w^l)^j) =
          (w^i * (starRingEnd ℂ) (w^j)) ^ l := by
        rw [hswap l i, hswap l j, map_pow, mul_pow]
      simp only [hpow]
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left (rfl : i = i)]
        simp only [hwc i, one_pow]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [ite_eq_right hij]
      have hne : w ^ i * (starRingEnd ℂ) (w ^ j) ≠ 1 := by
        intro he
        have heq : w^i = w^j := by
          have hnz : (starRingEnd ℂ) (w^j) ≠ 0 := by
            intro hx
            have hc := hwc j
            rw [hx, mul_zero] at hc
            exact zero_ne_one hc
          exact mul_right_cancel₀ hnz (he.trans (hwc j).symm)
        rcases lt_or_gt_of_ne hij with hij' | hij'
        · exact hdiff i j hij' (Finset.mem_range.mp hj) heq
        · exact hdiff j i hij' (Finset.mem_range.mp hi) heq.symm
      apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      rw [geom_sum_mul, zero_mul, mul_pow, ← map_pow, hswap i N, hswap j N,
        hw.pow_eq_one, one_pow, one_pow, map_one, mul_one, sub_self]
    have hgram :
        (∑ l ∈ Finset.range N, ‖P N (w^l)‖ ^ 2) =
          (N : ℝ) * ∑ i ∈ Finset.range N, (f i)^2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
      calc
        _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              (f i : ℂ) * (f j : ℂ) *
                ∑ l ∈ Finset.range N, (w^l)^i * (starRingEnd ℂ) ((w^l)^j) := by
            simp only [hconj, P, map_sum, map_mul, Complex.conj_ofReal]
            simp only [Finset.sum_mul]
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro l _
            ring
        _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.sum_eq_single_of_mem i hi]
            · rw [hort i i hi hi, ite_eq_left (rfl : i = i), Complex.ofReal_pow]
              ring
            · intro j hj hji
              rw [hort i j hi hj, ite_eq_right (Ne.symm hji), mul_zero]
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    refine le_of_mul_le_mul_left ?_ hNR
    rw [← hgram]
    calc
      _ ≤ ∑ _l ∈ Finset.range N, B :=
        Finset.sum_le_sum fun l _ => hB (w^l) (by rw [norm_pow, hn, one_pow])
      _ = _ := by simp [nsmul_eq_mul]
  have habs : Summable (fun k : ℕ => ‖(f k : ℂ)‖) := by
    simpa only [one_pow, mul_one] using (hgen 1).summable.norm
  let R := fun N : ℕ =>
    (∑' k : ℕ, ‖(f k : ℂ)‖) - ∑ k ∈ Finset.range N, ‖(f k : ℂ)‖
  exact open Filter Topology in by
    have htail (N : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖g z - P N z‖ ≤ R N := by
      apply le_of_tendsto_of_tendsto
        (((hgen z).tendsto_sum_nat.sub (tendsto_const_nhds (x := P N z))).norm)
        (habs.hasSum.tendsto_sum_nat.sub
          (tendsto_const_nhds (x := ∑ k ∈ Finset.range N, ‖(f k : ℂ)‖)))
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
      dsimp only [P]
      rw [Finset.sum_range_add, Finset.sum_range_add, add_sub_cancel_left, add_sub_cancel_left]
      simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using
        (norm_sum_le (Finset.range l) (fun k => (f (N+k) : ℂ) * z ^ (N+k)))
    have hR : Filter.Tendsto R Filter.atTop (nhds 0) := by
      simpa only [R, sub_self] using
        ((tendsto_const_nhds (x := ∑' k : ℕ, ‖(f k : ℂ)‖)).sub habs.hasSum.tendsto_sum_nat)
    let L := Real.sqrt (C * q ^ h)
    have hL : L ^ 2 = C * q ^ h := Real.sq_sqrt (mul_nonneg hC (pow_nonneg hq h))
    change (∑ k ∈ Finset.range (K+1), (f k)^2) ≤ C * q ^ h
    rw [← hL, ← add_zero L]
    refine ge_of_tendsto (((tendsto_const_nhds (x := L)).add hR).pow 2) ?_
    filter_upwards [Filter.eventually_ge_atTop (K+1)] with N hN
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun i _ _ => sq_nonneg (f i))).trans ?_
    apply hparseval N (by omega)
    intro z hz
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hg : ‖g z‖ ≤ L := by
      have h1 := hunit z hz
      rw [← hL] at h1
      exact le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
    calc
      ‖P N z‖ = ‖g z - (g z - P N z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g z‖ + ‖g z - P N z‖ := norm_sub_le _ _
      _ ≤ L + R N := add_le_add hg (htail N z hz)
