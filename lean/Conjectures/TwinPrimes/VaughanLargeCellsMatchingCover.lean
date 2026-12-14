import Mathlib

open Finset Filter Asymptotics Real
open scoped Classical Topology

-- The scaled prime counts follow the argument in VaughanProductBackgroundObstruction.
private theorem cellsPrimeScaledCount (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x/c⌋₊ : ℝ)*log x/x) atTop (𝓝 (1/c)) := by
  have hp : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)*log x/x) atTop (𝓝 1) := by
    have h := (isEquivalent_iff_tendsto_one (v := fun x : ℝ => x / log x) (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      exact div_ne_zero (by linarith) (log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
    apply h.congr'
    filter_upwards with x
    simp [Pi.div_apply, div_div_eq_mul_div]
  have hd : Tendsto (fun x : ℝ => x/c) atTop atTop := tendsto_id.atTop_div_const hc
  have hlog : Tendsto (fun x : ℝ => log x / log (x/c)) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun x : ℝ => log c / log (x/c)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hd)
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).add hsmall
    rw [add_zero] at h1
    apply h1.congr'
    filter_upwards [hd.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ)] with x hxc hx
    have h := Real.log_div hx.ne' hc.ne'
    field_simp [(log_pos hxc).ne']
    linarith
  have hh := ((hp.comp hd).mul hlog).div_const c
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hd.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ)] with x hxc hx
  dsimp only [Function.comp_def]
  field_simp [hc.ne', hx.ne', (log_pos hxc).ne']

private theorem cellsPrimeIocCard (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = b.primeCounting-a.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  have he : (Finset.Ioc a b).filter Nat.Prime =
      ((Finset.range (b+1)).filter Nat.Prime) \ ((Finset.range (a+1)).filter Nat.Prime) := by
    ext n
    by_cases h : n.Prime <;> simp [h]
    omega
  rw [he, Finset.card_sdiff_of_subset]
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

private theorem cellsPrimeCount :
    ∀ᶠ N : ℕ in atTop,
      let P := (Icc (2 : ℕ) N).filter
        (fun (p : ℕ) => p.Prime ∧ Real.sqrt N / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N / 3)
      Real.sqrt N ≤ 12 * (P.card : ℝ) * Real.log N := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := ((cellsPrimeScaledCount 3 (by norm_num)).sub (cellsPrimeScaledCount 4 (by norm_num))).comp ht
  have h1 := hlim.eventually_const_lt (show (1/24:ℝ) < 1/3-1/4 by norm_num)
  filter_upwards [h1, eventually_gt_atTop (4:ℕ)] with N h1 hN
  dsimp only
  let t := Real.sqrt N
  let a := ⌊t/4⌋₊
  let b := ⌊t/3⌋₊
  let P := (Finset.Icc (2 : ℕ) N).filter (fun (p : ℕ) => p.Prime ∧ t/4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ t/3)
  change t ≤ 12 * (P.card : ℝ) * Real.log N
  have ht0 : 0 < t := Real.sqrt_pos_of_pos (by positivity)
  have ht2 : t^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hab : a ≤ b := Nat.floor_mono (by linarith : t/4 ≤ t/3)
  have hsub : (Finset.Ioc a b).filter Nat.Prime ⊆ P := by
    intro p hp
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hi
    have hpa : t/4 < (p:ℝ) := (Nat.floor_lt (by positivity)).mp ha
    have hpb : (p:ℝ) ≤ t/3 := (Nat.le_floor_iff (by positivity)).mp hb
    have hnr : (4:ℝ) < N := by exact_mod_cast hN
    have hpn : (p:ℝ) ≤ N := by nlinarith [sq_nonneg (t-1)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by exact_mod_cast hpn⟩, hp, hpa.le, hpb⟩
  have hcount := Finset.card_le_card hsub
  rw [cellsPrimeIocCard a b hab] at hcount
  have hdiff : (b.primeCounting:ℝ)-(a.primeCounting:ℝ) ≤ P.card := by
    have h : ((b.primeCounting-a.primeCounting:ℕ):ℝ) ≤ P.card := by exact_mod_cast hcount
    rwa [Nat.cast_sub (Nat.monotone_primeCounting hab)] at h
  change (1/24:ℝ) < (b.primeCounting:ℝ)*log t/t-(a.primeCounting:ℝ)*log t/t at h1
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogt : log t = log N/2 := Real.log_sqrt (Nat.cast_nonneg _)
  have hlogt0 : 0 ≤ log t / t := div_nonneg (by linarith) ht0.le
  have h := mul_le_mul_of_nonneg_right hdiff hlogt0
  have hP : 1/24 < (P.card:ℝ)*(log t / t) := h1.trans_le (by
    simpa only [sub_mul, mul_div_assoc] using h)
  rw [← mul_div_assoc, lt_div_iff₀ ht0] at hP
  rw [hlogt] at hP
  linarith

private theorem cellsTotientSquare (n : ℕ) (hn : 0 < n) : n ≤ 2 * n.totient ^ 2 := by
  let e (p : ℕ) := if p = 2 then 2 else 1
  have hprime (p : ℕ) (hp : p.Prime) : p ≤ e p * (p - 1) ^ 2 := by
    by_cases h : p = 2
    · subst p
      decide
    · obtain ⟨d, hd⟩ : ∃ d, p = 3 + d := ⟨p - 3, by have := hp.two_le; omega⟩
      simp only [e, ite_eq_right h, one_mul]
      rw [hd, show 3 + d - 1 = 2 + d by omega]
      nlinarith
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      p ^ n.factorization p ≤ e p * (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    obtain ⟨j, hj⟩ : ∃ j, n.factorization p = j + 1 := ⟨n.factorization p - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel, pow_succ p j, mul_pow]
    calc
      _ ≤ (p ^ j) ^ 2 * (e p * (p - 1) ^ 2) := Nat.mul_le_mul
        (le_self_pow₀ (Nat.succ_le_of_lt (pow_pos hpr.pos _)) (by decide)) (hprime p hpr)
      _ = _ := by ring
  have he : (∏ p ∈ n.primeFactors, e p) ≤ 2 := by
    simp only [e, prod_ite_eq']
    split_ifs <;> norm_num
  have h := Finset.prod_le_prod hlocal
  have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn.ne'
  have hφ : n.totient = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) :=
    Nat.totient_eq_prod_factorization hn.ne'
  rw [Finset.prod_mul_distrib, Finset.prod_pow, hnprod, ← hφ] at h
  exact h.trans (Nat.mul_le_mul_right _ he)

private theorem cellsParameters :
    ∀ᶠ N : ℕ in atTop,
      let Q := ⌊(N : ℝ) ^ (4 / 5 : ℝ)⌋₊
      let k := (N + Q - 1) / Q
      let V := ⌊(N : ℝ) ^ (1 / 80 : ℝ)⌋₊
      let P := (Icc (2 : ℕ) N).filter
        (fun (p : ℕ) => p.Prime ∧ Real.sqrt N / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N / 3)
      16 ≤ N ∧ 0 < k ∧ 4 * k ≤ Q ∧ 128 * k ^ 2 ≤ Q ∧
        (32 : ℝ) * k ≤ Real.sqrt N / 4 ∧
        (V : ℝ) < Real.sqrt N / 4 ∧ Real.log N / 4 ≤ Real.log (Real.sqrt N / 4) ∧
        2 * k ≤ P.card := by
  have hx := ((tendsto_rpow_atTop (y := (1 / 20 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4096
  have hsmall := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (r := (1 / 20 : ℝ)) (by norm_num)).def
      (show (0 : ℝ) < 1 / 72 by norm_num))
  filter_upwards [hx, hsmall, cellsPrimeCount, eventually_ge_atTop (16 : ℕ)] with N hx hsmall hP h16
  dsimp only at hx hsmall hP ⊢
  let x := (N : ℝ) ^ (1 / 20 : ℝ)
  change (4096 : ℝ) ≤ x at hx
  let Q := ⌊(N : ℝ) ^ (4 / 5 : ℝ)⌋₊
  let k := (N + Q - 1) / Q
  let V := ⌊(N : ℝ) ^ (1 / 80 : ℝ)⌋₊
  let P := (Icc (2 : ℕ) N).filter
    (fun (p : ℕ) => p.Prime ∧ Real.sqrt N / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N / 3)
  have hP' : Real.sqrt N ≤ 12 * (P.card : ℝ) * Real.log N := hP
  have hN1 : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans hN1
  have hlog := Real.log_pos hN1
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hxpow (m : ℕ) (hm : m ≠ 0) : x ≤ x ^ m := le_self_pow₀ hx1 hm
  have hpower (m : ℕ) : x ^ m = (N : ℝ) ^ ((1 / 20 : ℝ) * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hxN : x ^ 20 = (N : ℝ) := by rw [hpower]; norm_num
  have hxQ : x ^ 16 = (N : ℝ) ^ (4 / 5 : ℝ) := by rw [hpower]; norm_num
  have hxS : x ^ 10 = Real.sqrt N := by rw [hpower, Real.sqrt_eq_rpow]; norm_num
  have hQlo : x ^ 16 / 2 ≤ (Q : ℝ) := by
    have hf := Nat.lt_floor_add_one ((N : ℝ) ^ (4 / 5 : ℝ))
    change (N : ℝ) ^ (4 / 5 : ℝ) < (Q : ℝ) + 1 at hf
    rw [← hxQ] at hf
    linarith only [hf, hxpow 16 (by decide), hx]
  have hQposR : 0 < (Q : ℝ) := (by positivity : 0 < x ^ 16 / 2).trans_le hQlo
  have hQpos : 0 < Q := by exact_mod_cast hQposR
  have hk : 0 < k := Nat.div_pos (by omega) hQpos
  have hkQ : (k : ℝ) * Q ≤ (N : ℝ) + Q := by
    exact_mod_cast (Nat.div_mul_le_self (N + Q - 1) Q).trans (Nat.sub_le _ _)
  have hkR : (k : ℝ) ≤ 3 * x ^ 4 := by
    apply (le_of_mul_le_mul_right ?_ hQposR)
    have h4 : 1 ≤ x ^ 4 := hx1.trans (hxpow 4 (by decide))
    have hm := mul_le_mul_of_nonneg_left hQlo (show 0 ≤ 2 * x ^ 4 by positivity)
    rw [← hxN] at hkQ
    have he : 2 * x ^ 4 * (x ^ 16 / 2) = x ^ 20 := by ring
    rw [he] at hm
    nlinarith only [hkQ, hm, mul_le_mul_of_nonneg_right h4 hQposR.le]
  have hQsq : (128 : ℝ) * (k : ℝ) ^ 2 ≤ Q := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg k) hkR 2
    have hm := mul_le_mul_of_nonneg_left
      (show (2304 : ℝ) ≤ x ^ 8 by linarith only [hx, hxpow 8 (by decide)])
      (show 0 ≤ x ^ 8 / 2 by positivity)
    calc
      _ ≤ 1152 * x ^ 8 := by nlinarith only [hsq]
      _ ≤ x ^ 16 / 2 := by nlinarith only [hm]
      _ ≤ _ := hQlo
  have hQsq' : 128 * k ^ 2 ≤ Q := by exact_mod_cast hQsq
  have h4k : 4 * k ≤ Q := by
    have hkk : k ≤ k ^ 2 := le_self_pow₀ (by omega : 1 ≤ k) (by decide)
    omega
  have hS : (32 : ℝ) * k ≤ Real.sqrt N / 4 := by
    rw [← hxS]
    have hm := mul_le_mul_of_nonneg_right
      (show (384 : ℝ) ≤ x ^ 6 by linarith only [hx, hxpow 6 (by decide)])
      (show 0 ≤ x ^ 4 by positivity)
    nlinarith only [hkR, hm]
  have hv : (V : ℝ) ≤ x := (Nat.floor_le (Real.rpow_nonneg hN0.le _)).trans
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hx5 : x ^ 5 < Real.sqrt N / 4 := by
    rw [← hxS]
    have hm := mul_lt_mul_of_pos_right
      (show (4 : ℝ) < x ^ 5 by linarith only [hx, hxpow 5 (by decide)])
      (show 0 < x ^ 5 by positivity)
    nlinarith only [hm]
  have hlower := Real.log_le_log (show 0 < x ^ 5 by positivity) hx5.le
  rw [hpower, show (1 / 20 : ℝ) * (5 : ℕ) = 1 / 4 by norm_num, Real.log_rpow hN0] at hlower
  have hlogUpper : 72 * Real.log N ≤ x ^ 6 := by
    have hs : ‖Real.log (N : ℝ)‖ ≤ 1 / 72 * ‖x‖ := hsmall
    rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity : 0 ≤ x)] at hs
    linarith only [hs, hxpow 6 (by decide)]
  have hcount : (2 : ℝ) * k ≤ P.card := by
    apply le_of_mul_le_mul_right _ (show 0 < 12 * Real.log N by positivity)
    calc
      _ ≤ x ^ 4 * (72 * Real.log N) := by
        have hm := mul_le_mul_of_nonneg_right hkR hlog.le
        linarith only [hm]
      _ ≤ Real.sqrt N := by rw [← hxS]; simpa only [← pow_add] using
            mul_le_mul_of_nonneg_left hlogUpper (show 0 ≤ x ^ 4 by positivity)
      _ ≤ _ := by linarith only [hP']
  exact ⟨h16, hk, h4k, hQsq', hS, hv.trans_lt ((hxpow 5 (by decide)).trans_lt hx5),
    by linarith only [hlower], by exact_mod_cast hcount⟩

private theorem cellsCover {E : Finset (ℕ × ℕ)}
    (hrow : Set.InjOn Prod.fst (E : Set (ℕ × ℕ)))
    (hcol : Set.InjOn Prod.snd (E : Set (ℕ × ℕ))) (rows cols : Finset ℕ)
    (h : ∀ v ∈ E, v.1 ∈ rows ∨ v.2 ∈ cols) : E.card ≤ rows.card + cols.card := by
  let R := E.filter (fun v => v.1 ∈ rows)
  let C := E.filter (fun v => v.2 ∈ cols)
  have hsub : E ⊆ R ∪ C := by
    intro v hv
    simpa [R, C, hv] using h v hv
  have hR : R.card ≤ rows.card := Finset.card_le_card_of_injOn Prod.fst
    (fun _ hv => (mem_filter.mp hv).2) (hrow.mono (fun _ hv => (mem_filter.mp hv).1))
  have hC : C.card ≤ cols.card := Finset.card_le_card_of_injOn Prod.snd
    (fun _ hv => (mem_filter.mp hv).2) (hcol.mono (fun _ hv => (mem_filter.mp hv).1))
  exact (card_le_card hsub).trans ((card_union_le R C).trans (Nat.add_le_add hR hC))

private theorem cellsBuckets {Q k : ℕ} (hk : 0 < k) (i : Fin k) :
    ∃ T : Finset ℕ, T ⊆ Ioc Q (2 * Q) ∧ T.card = Q / k ∧
      ∀ q ∈ T, Nat.mod (q - (Q + 1)) k = i.val := by
  let f (j : ℕ) := Q + 1 + (i.val + k * j)
  refine ⟨(range (Q / k)).image f, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    have hj' : k * (j + 1) ≤ k * (Q / k) :=
      Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hbound : k * (Q / k) ≤ Q := by simpa [mul_comm] using Nat.div_mul_le_self Q k
    rw [Nat.mul_succ] at hj'
    have hi := i.isLt
    exact mem_Ioc.mpr (by dsimp [f]; omega)
  · rw [card_image_of_injective _ (fun a b h => ?_), card_range]
    exact Nat.eq_of_mul_eq_mul_left hk (by simpa [f] using h)
  · intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    have hf : f j - (Q + 1) = i.val + k * j := by simp [f]
    rw [hf]
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt i.isLt)

private theorem cellsBadMultiples {Q k p : ℕ} {T : Finset ℕ}
    (hk : 0 < k) (hT : T ⊆ Ioc Q (2 * Q)) (hp : 32 * k ≤ p) :
    ((T.filter (fun q => p ∣ q)).card : ℝ) ≤ (Q : ℝ) / k / 16 := by
  have hsub : T.filter (fun q => p ∣ q) ⊆ (Ioc 0 (2 * Q)).filter (fun q => p ∣ q) :=
    filter_subset_filter _ (hT.trans (Ioc_subset_Ioc_left (Nat.zero_le _)))
  have hcnt := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
  have hmul := (Nat.mul_le_mul hcnt hp).trans (Nat.div_mul_le_self (2 * Q) p)
  have hcast : ((T.filter (fun q => p ∣ q)).card : ℝ) * (32 * (k : ℝ)) ≤ 2 * Q := by
    exact_mod_cast hmul
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [div_div, le_div_iff₀ (by positivity)]
  linarith only [hcast]

private theorem cellsGoodBucket {Q k p r : ℕ} {T : Finset ℕ}
    (hk : 0 < k) (hQ : 4 * k ≤ Q) (hT : T ⊆ Ioc Q (2 * Q)) (hcard : T.card = Q / k)
    (hp : p.Prime) (hr : r.Prime) (hpk : 32 * k ≤ p) (hrk : 32 * k ≤ r) :
    (Q : ℝ) / k * (5 / 8) ≤ ((T.filter (fun q => (p * r).Coprime q)).card : ℝ) := by
  let G := T.filter (fun q => (p * r).Coprime q)
  let B := T.filter (fun q => ¬(p * r).Coprime q)
  have hB : B ⊆ (T.filter (fun q => p ∣ q)) ∪ (T.filter (fun q => r ∣ q)) := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    simp only [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hr.coprime_iff_not_dvd] at hn
    simp [hq]
    tauto
  have hbc := (card_le_card hB).trans (card_union_le ..)
  have hbc' : (B.card : ℝ) ≤ ((T.filter (fun q => p ∣ q)).card : ℝ) +
      ((T.filter (fun q => r ∣ q)).card : ℝ) := by exact_mod_cast hbc
  have h1 := cellsBadMultiples hk hT hpk
  have h2 := cellsBadMultiples hk hT hrk
  have hsplit : (G.card : ℝ) + (B.card : ℝ) = ((Q / k : ℕ) : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := T) (fun q => (p * r).Coprime q)).trans hcard
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf : (Q : ℝ) / k < ((Q / k : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hk').mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (Q / k))
  have hlarge : (4 : ℝ) ≤ (Q : ℝ) / k := (le_div_iff₀ hk').mpr (by exact_mod_cast hQ)
  change _ ≤ (G.card : ℝ)
  linarith only [hbc', h1, h2, hsplit, hf, hlarge]

private theorem cellsBackground {Q k : ℕ} (hk : 0 < k) (hQ : 128 * k ^ 2 ≤ Q) :
    (∑ q ∈ Ioc Q (2 * Q), (1 : ℝ) / q.totient) ≤ (Q : ℝ) / k / 8 := by
  have hterm (q : ℕ) (hq : q ∈ Ioc Q (2 * Q)) :
      (1 : ℝ) / q.totient ≤ 1 / (8 * (k : ℝ)) := by
    have hqq := (mem_Ioc.mp hq).1
    have hq0 : 0 < q := Nat.zero_lt_of_lt hqq
    have hpow : 2 * (8 * k) ^ 2 ≤ 2 * q.totient ^ 2 := by
      rw [show 2 * (8 * k) ^ 2 = 128 * k ^ 2 by ring]
      exact hQ.trans (hqq.le.trans (cellsTotientSquare q hq0))
    have hφ : 8 * k ≤ q.totient := by
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
      omega
    have hpos : 0 < (8 * (k : ℝ)) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 8) hk
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hφ)
  calc
    _ ≤ ∑ _q ∈ Ioc Q (2 * Q), (1 : ℝ) / (8 * (k : ℝ)) := sum_le_sum hterm
    _ = _ := by
      simp only [sum_const, Nat.card_Ioc, show 2 * Q - Q = Q by omega, nsmul_eq_mul]
      ring

private theorem cellsResponses {Q k : ℕ} (hk : 0 < k) (hQ : 4 * k ≤ Q)
    (hQsq : 128 * k ^ 2 ≤ Q) (p r : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hr : ∀ i, (r i).Prime)
    (hp' : ∀ i, 32 * k ≤ p i) (hr' : ∀ i, 32 * k ≤ r i) :
    ∃ a : ℕ → ℕ, ∃ c : ℕ → ℝ,
      (∀ q, (a q).Coprime q ∧ (c q = 0 ∨ c q = 1)) ∧
      ∀ i : Fin k, (Q : ℝ) / k / 2 ≤ ∑ q ∈ Ioc Q (2 * Q), c q *
        ((if Nat.mod (p i * r i) q = Nat.mod (a q) q then (1 : ℝ) else 0) -
          (if (p i * r i).Coprime q then 1 / (q.totient : ℝ) else 0)) := by
  let b (q : ℕ) : Fin k := ⟨Nat.mod (q - (Q + 1)) k, Nat.mod_lt _ hk⟩
  let m (q : ℕ) := p (b q) * r (b q)
  let a (q : ℕ) := if (m q).Coprime q then m q else 1
  let c (q : ℕ) : ℝ := if (m q).Coprime q then 1 else 0
  have hac (q : ℕ) : (a q).Coprime q ∧ (c q = 0 ∨ c q = 1) := by
    by_cases hq : (m q).Coprime q
    · exact ⟨by simpa only [a, ite_eq_left hq] using hq, Or.inr (ite_eq_left hq)⟩
    · exact ⟨by simpa only [a, ite_eq_right hq] using Nat.coprime_one_left q, Or.inl (ite_eq_right hq)⟩
  refine ⟨a, c, hac, ?_⟩
  intro i
  let I := Ioc Q (2 * Q)
  let hit (q : ℕ) : ℝ := c q * (if Nat.mod (p i * r i) q = Nat.mod (a q) q then 1 else 0)
  let bg (q : ℕ) : ℝ := c q * (if (p i * r i).Coprime q then 1 / (q.totient : ℝ) else 0)
  obtain ⟨T, hT, hcard, hbucket⟩ := cellsBuckets (Q := Q) hk i
  let G := T.filter (fun q => (p i * r i).Coprime q)
  have hG : G ⊆ I := (filter_subset _ _).trans hT
  have hgood : (Q : ℝ) / k * (5 / 8) ≤ G.card :=
    cellsGoodBucket hk hQ hT hcard (hp i) (hr i) (hp' i) (hr' i)
  have hhit (q : ℕ) (hq : q ∈ G) : hit q = 1 := by
    obtain ⟨hqT, hcop⟩ := mem_filter.mp hq
    have hb : b q = i := Fin.ext (hbucket q hqT)
    have hm : m q = p i * r i := by dsimp only [m]; rw [hb]
    have hcop' : (m q).Coprime q := hm.symm ▸ hcop
    have ha : a q = m q := ite_eq_left hcop'
    have hc : c q = 1 := ite_eq_left hcop'
    simp only [hit, hc, ha, hm, ite_true, one_mul]
  have hpos (q : ℕ) : 0 ≤ hit q := by
    rcases (hac q).2 with h | h
    · simp [hit, h]
    · simp only [hit, h, one_mul]
      split_ifs <;> norm_num
  have hlow : (Q : ℝ) / k * (5 / 8) ≤ ∑ q ∈ I, hit q :=
    hgood.trans (by
      calc
        (G.card : ℝ) = ∑ _q ∈ G, (1 : ℝ) := by simp
        _ = ∑ q ∈ G, hit q := sum_congr rfl (fun q hq => (hhit q hq).symm)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hG (fun q _ _ => hpos q))
  have hhigh : ∑ q ∈ I, bg q ≤ (Q : ℝ) / k / 8 := by
    refine le_trans (sum_le_sum fun q _ => ?_) (cellsBackground hk hQsq)
    rcases (hac q).2 with h | h <;> simp only [bg, h, zero_mul, one_mul]
    · positivity
    · split_ifs <;> first | exact le_rfl | positivity
  simp only [mul_sub, Finset.sum_sub_distrib]
  change _ ≤ (∑ q ∈ I, hit q) - ∑ q ∈ I, bg q
  linarith only [hlow, hhigh]

private theorem cellsWeight {N V k Q p r : ℕ} (hN : 16 ≤ N) (hk : 0 < k)
    (hp : p.Prime) (hr : r.Prime) (hVr : V < r) (hV : 1 ≤ V)
    (hlo : Real.sqrt N / 4 ≤ (r : ℝ))
    (hpHi : (p : ℝ) ≤ Real.sqrt N / 3) (hrHi : (r : ℝ) ≤ Real.sqrt N / 3)
    (hlogLo : Real.log N / 4 ≤ Real.log (Real.sqrt N / 4))
    {S : ℝ} (hS : (Q : ℝ) / k / 2 ≤ S) :
    (1 / 100 : ℝ) * Q * Real.log N / k ≤
      |(ArithmeticFunction.moebius p : ℝ) *
        (∑ d ∈ r.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d) *
        ((p * r : ℕ) : ℝ) ^ (-(1 / Real.log N)) * S| := by
  have hset : r.divisors.filter (fun d => V < d) = {r} := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hr.ne_zero, ne_eq, not_false_eq_true, and_true,
      Nat.dvd_prime hr, mem_singleton]
    omega
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr.pos
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hprod0 : 0 < ((p * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hr.pos
  have hprod : ((p * r : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Nat.cast_mul]
    have h := mul_le_mul hpHi hrHi hr0.le (by positivity)
    nlinarith only [h, Real.sq_sqrt hN0.le, hN0]
  have hbase : (1 / 3 : ℝ) ≤ ((p * r : ℕ) : ℝ) ^ (-(1 / Real.log N)) := by
    rw [Real.rpow_def_of_pos hprod0]
    have hlog := Real.log_le_log hprod0 hprod
    have he : -1 ≤ Real.log (((p * r : ℕ) : ℝ)) * -(1 / Real.log N) := by
      have hd := (div_le_one hL).mpr hlog
      rw [mul_neg, mul_one_div]
      linarith only [hd]
    refine le_trans ?_ (Real.exp_le_exp.mpr he)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) Real.exp_one_lt_three.le
  have hlogr := hlogLo.trans (Real.log_le_log (by positivity) hlo)
  have hS0 : 0 ≤ S := (by positivity : 0 ≤ (Q : ℝ) / k / 2).trans hS
  simp only [hset, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_prime hr,
    ArithmeticFunction.moebius_apply_prime hp, Int.cast_neg, Int.cast_one, neg_one_mul,
    abs_mul, abs_neg, abs_of_nonneg hS0, abs_of_nonneg (Real.rpow_nonneg hprod0.le _),
    abs_of_nonneg (by linarith only [hlogr, hL] : 0 ≤ Real.log (r : ℝ))]
  calc
    _ ≤ (Real.log N / 4) * (1 / 3) * ((Q : ℝ) / k / 2) := by
      have hnonneg : 0 ≤ (Q : ℝ) / k := by positivity
      calc
        _ = ((Q : ℝ) / k) * (Real.log N / 100) := by ring
        _ ≤ ((Q : ℝ) / k) * (Real.log N / 24) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL]) hnonneg
        _ = _ := by ring
    _ ≤ _ := by gcongr

theorem Conjectures.TwinPrimes.VaughanLargeCellsMatchingCover : (by
  classical
  exact
    let K := fun (q a n : ℕ) => (if n % q = a % q then (1 : ℝ) else 0) -
      (if n.Coprime q then (1 : ℝ)/(q.totient : ℝ) else 0)
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
    ∃ c₀ : ℝ, 0<c₀ ∧ ∃ N₀ : ℕ, 16≤N₀ ∧ ∀ N≥N₀,
      let Q := ⌊(N : ℝ)^(4/5 : ℝ)⌋₊
      let k := (N+Q-1)/Q
      let V := ⌊(N : ℝ)^(1/80 : ℝ)⌋₊
      let primes := (Finset.Icc (2 : ℕ) N).filter (fun (p : ℕ) => p.Prime ∧ Real.sqrt N/4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N/3)
      ∃ (a : ℕ → ℕ) (c : ℕ → ℝ) (E : Finset (ℕ × ℕ)),
        (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q ∧ (c q=0 ∨ c q=1)) ∧
        E ⊆ primes.product primes ∧ E.card=k ∧
        (∀ v ∈ E, ∀ w ∈ E, (v.1=w.1 ∨ v.2=w.2 ∨ v.1*v.2=w.1*w.2) → v=w) ∧
        (∀ v ∈ E, v.1 ≠ v.2 ∧
          c₀*(Q : ℝ)*Real.log (N : ℝ)/(k : ℝ) ≤
          |(ArithmeticFunction.moebius v.1 : ℝ)*β V v.2*((v.1*v.2 : ℕ) : ℝ)^(-(1/Real.log (N : ℝ)))*
            (∑ q ∈ Finset.Ioc Q (2*Q), c q*K q (a q) (v.1*v.2))|) ∧
        (∀ rows cols : Finset ℕ, (∀ v ∈ E, v.1 ∈ rows ∨ v.2 ∈ cols) → k≤rows.card+cols.card)) := by
  classical
  dsimp only
  obtain ⟨M, hM⟩ := eventually_atTop.mp cellsParameters
  refine ⟨1 / 100, by norm_num, max 16 M, le_max_left _ _, ?_⟩
  intro N hN
  let Q := ⌊(N : ℝ) ^ (4 / 5 : ℝ)⌋₊
  let k := (N + Q - 1) / Q
  let V := ⌊(N : ℝ) ^ (1 / 80 : ℝ)⌋₊
  let P := (Icc (2 : ℕ) N).filter
    (fun (p : ℕ) => p.Prime ∧ Real.sqrt N / 4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N / 3)
  obtain ⟨h16, hk, hQ, hQsq, hpLo, hV, hlogLo, hP⟩ :=
    hM N ((le_max_right 16 M).trans hN)
  let idx : Fin (2 * k) → ℕ := fun i => P.orderEmbOfFin rfl (i.castLE hP)
  have hidx : Function.Injective idx := by
    intro i j hij
    have he := (P.orderEmbOfFin rfl).injective hij
    exact Fin.ext (congrArg (Fin.val : Fin P.card → ℕ) he)
  have hmem (i : Fin (2 * k)) : idx i ∈ P := P.orderEmbOfFin_mem rfl _
  let ip (i : Fin k) : Fin (2 * k) := ⟨i.val, by have := i.isLt; omega⟩
  let ir (i : Fin k) : Fin (2 * k) := ⟨k + i.val, by have := i.isLt; omega⟩
  let p (i : Fin k) := idx (ip i)
  let r (i : Fin k) := idx (ir i)
  have Pinj : Function.Injective p := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * k) → ℕ) (hidx h))
  have Rinj : Function.Injective r := by
    intro i j h
    have h' : k + i.val = k + j.val := congrArg (Fin.val : Fin (2 * k) → ℕ) (hidx h)
    exact Fin.ext (Nat.add_left_cancel h')
  have hne (i j : Fin k) : p i ≠ r j := by
    intro h
    have h' : i.val = k + j.val := congrArg (Fin.val : Fin (2 * k) → ℕ) (hidx h)
    have := i.isLt
    omega
  have hp (i : Fin k) : (p i).Prime := (mem_filter.mp (hmem (ip i))).2.1
  have hr (i : Fin k) : (r i).Prime := (mem_filter.mp (hmem (ir i))).2.1
  have hpl (i : Fin k) : Real.sqrt N / 4 ≤ (p i : ℝ) := (mem_filter.mp (hmem (ip i))).2.2.1
  have hrl (i : Fin k) : Real.sqrt N / 4 ≤ (r i : ℝ) := (mem_filter.mp (hmem (ir i))).2.2.1
  have hph (i : Fin k) : (p i : ℝ) ≤ Real.sqrt N / 3 := (mem_filter.mp (hmem (ip i))).2.2.2
  have hrh (i : Fin k) : (r i : ℝ) ≤ Real.sqrt N / 3 := (mem_filter.mp (hmem (ir i))).2.2.2
  obtain ⟨a, c, hac, hS⟩ := cellsResponses hk hQ hQsq p r hp hr
    (fun i => by exact_mod_cast hpLo.trans (hpl i)) (fun i => by exact_mod_cast hpLo.trans (hrl i))
  let pair (i : Fin k) := (p i, r i)
  let E := univ.image pair
  have hE : E.card = k := by
    rw [card_image_of_injective _ (fun _ _ h => Pinj (congrArg Prod.fst h)), card_univ,
      Fintype.card_fin]
  have hrow : Set.InjOn Prod.fst (E : Set (ℕ × ℕ)) := by
    intro v hv w hw he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    exact congrArg pair (Pinj he)
  have hcol : Set.InjOn Prod.snd (E : Set (ℕ × ℕ)) := by
    intro v hv w hw he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    exact congrArg pair (Rinj he)
  refine ⟨a, c, E, fun q _ => hac q, ?_, hE, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨hmem (ip i), hmem (ir i)⟩
  · intro v hv w hw h
    rcases h with h | h | h
    · exact hrow hv hw h
    · exact hcol hv hw h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    have hd : p i ∣ p j * r j := h ▸ dvd_mul_right (p i) (r i)
    rcases (hp i).dvd_mul.mp hd with hd | hd
    · exact congrArg pair (Pinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd))
    · exact (hne i j ((Nat.prime_dvd_prime_iff_eq (hp i) (hr j)).mp hd)).elim
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    have hVr : V < r i := by exact_mod_cast hV.trans_le (hrl i)
    have hV1 : 1 ≤ V := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      simpa only [Nat.cast_one] using
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 80)
    exact ⟨hne i i, cellsWeight h16 hk (hp i) (hr i) hVr hV1 (hrl i) (hph i) (hrh i)
      hlogLo (hS i)⟩
  · intro rows cols hc
    change k ≤ rows.card + cols.card
    rw [← hE]
    exact cellsCover hrow hcol rows cols hc
