import Mathlib

theorem Conjectures.Goldbach.Ms03RoughVaughanIdentityAndShiftDivisorTail : (letI := Classical.propDecidable;
(∀ (Z U0 : ℕ),
  1 ≤ Z → 1 ≤ U0 →
  let R_Z : ℕ → ℤ := fun n =>
    if 1 ≤ n ∧ (∀ p ∈ n.primeFactors, Z < p) then 1 else 0
  let F : ℕ → ℤ := fun n => ArithmeticFunction.moebius n * R_Z n
  let M : ℕ → ℤ := fun n => if n ≤ U0 then F n else 0
  let mu0 : ℕ → ℤ := fun n => if n ≤ U0 then ArithmeticFunction.moebius n else 0
  let e0 : ℕ → ℤ := fun n =>
    (if n = 1 then (1 : ℤ) else 0) - (Nat.divisors n).sum mu0
  let dconv : (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) := fun A B n =>
    (Nat.divisors n).sum (fun d => A d * B (n / d))
  ∀ n : ℕ, 1 ≤ n →
    dconv F R_Z n = (if n = 1 then 1 else 0) ∧
    F n = 2 * M n - dconv (dconv M M) R_Z n +
      dconv (fun k => (ArithmeticFunction.moebius k - mu0 k) * R_Z k)
        (fun k => e0 k * R_Z k) n) ∧
(let d4 : ℕ → ℕ := fun y =>
  ((Finset.univ : Finset (Fin 4 → Finset.Icc 1 y)).filter
    (fun f => Finset.prod Finset.univ (fun i : Fin 4 => ((f i : Finset.Icc 1 y) : ℕ)) = y)).card
 ∀ (nu N : ℕ) (Y0 : ℝ),
  1 ≤ nu → 1 ≤ N → 1 ≤ Y0 →
  (((Finset.Icc (1 : ℕ) N).filter
    (fun y0 : ℕ => (∀ p ∈ y0.primeFactors, p ∣ nu) ∧ Y0 < (y0 : ℝ))).sum
      (fun y0 : ℕ => (d4 y0 : ℝ) / (y0 : ℝ))) ≤
    Y0 ^ (- (1 / 2 : ℝ)) * ((256 : ℝ) ^ nu.primeFactors.card))) := by
  refine ⟨?_, ?_⟩
  · intro Z U0 hZ hU R_Z F M mu0 e0 dconv
    have hR1 : R_Z 1 = 1 := by simp [R_Z]
    have hRpos : ∀ n : ℕ, 1 ≤ n → (∀ p ∈ n.primeFactors, Z < p) → R_Z n = 1 := by
      intro n h1 h2
      simp only [R_Z]
      exact if_pos ⟨h1, h2⟩
    have hRneg : ∀ n : ℕ, ¬ (∀ p ∈ n.primeFactors, Z < p) → R_Z n = 0 := by
      intro n h
      simp only [R_Z]
      exact if_neg (fun hh => h hh.2)
    have hRmul : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → R_Z (a * b) = R_Z a * R_Z b := by
      intro a b ha hb
      have hab : a * b ≠ 0 := mul_ne_zero ha hb
      have hpf := Nat.primeFactors_mul ha hb
      by_cases h1 : ∀ p ∈ a.primeFactors, Z < p
      · by_cases h2 : ∀ p ∈ b.primeFactors, Z < p
        · rw [hRpos a (by omega) h1, hRpos b (by omega) h2, hRpos (a * b) (by omega)]
          · ring
          · intro p hp
            rw [hpf] at hp
            exact (Finset.mem_union.mp hp).elim (h1 p) (h2 p)
        · rw [hRneg b h2, hRneg (a * b)]
          · ring
          · intro h; apply h2; intro p hp; apply h p; rw [hpf]; exact Finset.mem_union_right _ hp
      · rw [hRneg a h1, hRneg (a * b)]
        · ring
        · intro h; apply h1; intro p hp; apply h p; rw [hpf]; exact Finset.mem_union_left _ hp
    have hmu : ∀ n : ℕ, ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
      intro n
      have := congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
      exact this
    have hdiv : ∀ n d : ℕ, n ≠ 0 → d ∈ n.divisors → R_Z d * R_Z (n / d) = R_Z n := by
      intro n d hn hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (Nat.eq_zero_of_zero_dvd hdn)
      have hq0 : n / d ≠ 0 := by
        intro h0
        rw [Nat.div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · exact hd0 h0
        · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) (by omega)
      rw [← hRmul d (n / d) hd0 hq0, Nat.mul_div_cancel' hdn]
    have hconvF : ∀ n : ℕ, n ≠ 0 → dconv F R_Z n = if n = 1 then 1 else 0 := by
      intro n hn
      show ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d * R_Z d) * R_Z (n / d) = _
      rw [Finset.sum_congr rfl (g := fun d => (ArithmeticFunction.moebius d : ℤ) * R_Z n)
        (fun d hd => by rw [mul_assoc, hdiv n d hn hd])]
      rw [← Finset.sum_mul, hmu n]
      split_ifs with h1
      · rw [h1, hR1]; ring
      · ring
    let A : (ℕ → ℤ) → ArithmeticFunction ℤ := fun f => ⟨fun n => if n = 0 then 0 else f n, by simp⟩
    have hA : ∀ (f : ℕ → ℤ) (n : ℕ), n ≠ 0 → A f n = f n := by
      intro f n hn
      show (if n = 0 then 0 else f n) = f n
      rw [if_neg hn]
    have hconv : ∀ (f g : ℕ → ℤ) (FA FB : ArithmeticFunction ℤ),
        (∀ n, n ≠ 0 → f n = FA n) → (∀ n, n ≠ 0 → g n = FB n) →
        ∀ n, n ≠ 0 → dconv f g n = (FA * FB) n := by
      intro f g FA FB hf hg n hn
      rw [ArithmeticFunction.mul_apply]
      show ∑ d ∈ n.divisors, f d * g (n / d) = _
      rw [← Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have h1 : x.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hx; exact hn hx.1.symm
      have h2 : x.2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hx; exact hn hx.1.symm
      rw [hf _ h1, hg _ h2]
    have hsubap : ∀ (f g : ArithmeticFunction ℤ) (n : ℕ), (f - g) n = f n - g n := by
      intro f g n
      rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]
    have hFR : A F * A R_Z = 1 := by
      ext n
      by_cases hn : n = 0
      · rw [hn, ArithmeticFunction.map_zero, ArithmeticFunction.map_zero]
      · rw [← hconv F R_Z (A F) (A R_Z) (fun m hm => (hA F m hm).symm)
          (fun m hm => (hA R_Z m hm).symm) n hn, hconvF n hn, ArithmeticFunction.one_apply]
    have hE : ∀ n, n ≠ 0 → e0 n * R_Z n = (1 - A M * A R_Z) n := by
      intro n hn
      rw [hsubap,
        ← hconv M R_Z (A M) (A R_Z) (fun m hm => (hA M m hm).symm)
          (fun m hm => (hA R_Z m hm).symm) n hn, ArithmeticFunction.one_apply]
      have hdc : dconv M R_Z n = ∑ d ∈ n.divisors, M d * R_Z (n / d) := rfl
      rw [hdc]
      have hs : ∑ d ∈ n.divisors, M d * R_Z (n / d) = (Nat.divisors n).sum mu0 * R_Z n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [M, F]
        split_ifs
        · rw [mul_assoc, hdiv n d hn hd]
        · ring
      rw [hs]
      simp only [e0]
      split_ifs with h1
      · rw [h1, hR1]; ring
      · ring
    have hFM : ∀ n, n ≠ 0 → (ArithmeticFunction.moebius n - mu0 n) * R_Z n = (A F - A M) n := by
      intro n hn
      rw [hsubap, hA F n hn, hA M n hn]
      simp only [M, mu0, F]
      split_ifs <;> ring
    have hMM : ∀ n, n ≠ 0 → dconv M M n = (A M * A M) n :=
      hconv M M (A M) (A M) (fun m hm => (hA M m hm).symm) (fun m hm => (hA M m hm).symm)
    have key : A F = 2 * A M - A M * A M * A R_Z + (A F - A M) * (1 - A M * A R_Z) := by
      linear_combination (A M) * hFR
    intro n hn
    have hn0 : n ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · rw [hconvF n hn0]
      split_ifs <;> rfl
    rw [hconv (dconv M M) R_Z (A M * A M) (A R_Z) hMM (fun m hm => (hA R_Z m hm).symm) n hn0,
      hconv _ _ (A F - A M) (1 - A M * A R_Z) hFM hE n hn0]
    have := congrArg (fun f => f n) key
    simp only [two_mul, hsubap, ArithmeticFunction.add_apply] at this
    rw [hA F n hn0, hA M n hn0] at this
    rw [this]
    ring
  · intro d4 nu N Y0 hnu hN hY0
    have hsqpow : ∀ (x : ℝ), 0 ≤ x → ∀ k : ℕ, √(x ^ k) = (√x) ^ k := by
      intro x hx k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]
    have hgeo : ∀ p : ℕ, 2 ≤ p → ∑ k ∈ Finset.range (N + 1), (1 / √(p : ℝ)) ^ k ≤ 4 := by
      intro p hp
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
      have hs : (4 / 3 : ℝ) ≤ √(p : ℝ) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
      have hx0 : 0 ≤ 1 / √(p : ℝ) := by positivity
      have hx1 : 1 / √(p : ℝ) ≤ 3 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hx0 (by linarith)
      rw [Finset.range_eq_Ico]
      calc _ ≤ _ := h
        _ ≤ 4 := by
          rw [pow_zero, div_le_iff₀ (by linarith)]; linarith
    have hT : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ s), 1 / √(a : ℝ) ≤ 4 ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        have hsub : (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ ∅) ⊆ {1} := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
            Nat.primeFactors_eq_empty] at ha
          simp only [Finset.mem_singleton]; omega
        calc _ ≤ ∑ a ∈ ({1} : Finset ℕ), 1 / √(a : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = 4 ^ (∅ : Finset ℕ).card := by simp
      | insert p s hps ih =>
        intro hprime
        have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
        have ih' := ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
        set Ts := (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ s) with hTs
        have hsub : (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ insert p s) ⊆
            (Finset.range (N + 1) ×ˢ Ts).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha
          obtain ⟨⟨ha1, haN⟩, hapf⟩ := ha
          have ha0 : a ≠ 0 := by omega
          rw [Finset.mem_image]
          refine ⟨(a.factorization p, a / p ^ a.factorization p), ?_,
            Nat.ordProj_mul_ordCompl_eq_self a p⟩
          rw [Finset.mem_product, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · have h1 : a.factorization p < p ^ a.factorization p := Nat.lt_pow_self hp.one_lt
            have h2 := Nat.ordProj_le p ha0
            simp only at h1 h2 ⊢
            omega
          · rw [hTs, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.ordCompl_pos p ha0, (Nat.ordCompl_le a p).trans haN⟩, ?_⟩
            intro q hq
            have hqa : q ∈ a.primeFactors := Nat.primeFactors_mono (Nat.ordCompl_dvd a p) ha0 hq
            have hq' := hapf hqa
            rcases Finset.mem_insert.mp hq' with h | h
            · exfalso
              rw [h] at hq
              exact Nat.not_dvd_ordCompl hp ha0 (Nat.dvd_of_mem_primeFactors hq)
            · exact h
        calc ∑ a ∈ (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ insert p s), 1 / √(a : ℝ)
            ≤ ∑ a ∈ (Finset.range (N + 1) ×ˢ Ts).image (fun x : ℕ × ℕ => p ^ x.1 * x.2),
                1 / √(a : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ Ts, 1 / √(((p ^ x.1 * x.2 : ℕ)) : ℝ) :=
              Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
          _ = (∑ k ∈ Finset.range (N + 1), (1 / √(p : ℝ)) ^ k) * ∑ b ∈ Ts, 1 / √(b : ℝ) := by
              rw [Finset.sum_product, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              push_cast
              rw [Real.sqrt_mul (by positivity), hsqpow _ (by positivity)]
              rw [div_pow, one_pow, one_div_mul_one_div]
          _ ≤ 4 * 4 ^ s.card := mul_le_mul (hgeo p hp.two_le) ih'
              (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
          _ = 4 ^ (insert p s).card := by rw [Finset.card_insert_of_notMem hps, pow_succ]; ring
    have hnu0 : nu ≠ 0 := by omega
    have hY0pos : (0 : ℝ) < Y0 := by linarith
    have hrw : Y0 ^ (-(1 / 2 : ℝ)) = (√Y0)⁻¹ := by
      rw [Real.rpow_neg hY0pos.le, ← Real.sqrt_eq_rpow]
    rw [hrw]
    have hprodsqrt : ∀ g : Fin 4 → ℕ, ∏ i, 1 / √(g i : ℝ) = 1 / √(((∏ i, g i : ℕ)) : ℝ) := by
      intro g
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      push_cast
      simp only [Real.sqrt_mul' _ (Nat.cast_nonneg _)]
      field_simp
    have hTb := hT nu.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    set T := (Finset.Icc 1 N).filter (fun a => a.primeFactors ⊆ nu.primeFactors) with hT_def
    have main : ∀ S : Finset ℕ, (∀ y ∈ S, y ∈ T ∧ Y0 < (y : ℝ)) →
        ∑ y ∈ S, (d4 y : ℝ) / (y : ℝ) ≤ (√Y0)⁻¹ * (256 : ℝ) ^ nu.primeFactors.card := by
      intro S hS
      have step1 : ∀ y ∈ S, (d4 y : ℝ) / (y : ℝ) ≤ (√Y0)⁻¹ * ((d4 y : ℝ) * (1 / √(y : ℝ))) := by
        intro y hy
        have hyY := (hS y hy).2
        have hypos : (0 : ℝ) < y := by linarith
        have hsy : √Y0 ≤ √(y : ℝ) := Real.sqrt_le_sqrt hyY.le
        have hsY : 0 < √Y0 := Real.sqrt_pos.mpr hY0pos
        have hsy0 : 0 < √(y : ℝ) := Real.sqrt_pos.mpr hypos
        have hyy : (y : ℝ) = √(y : ℝ) * √(y : ℝ) := (Real.mul_self_sqrt hypos.le).symm
        have hd : (0 : ℝ) ≤ d4 y := Nat.cast_nonneg _
        have h1 : 1 / √(y : ℝ) ≤ (√Y0)⁻¹ := by
          rw [← one_div]; exact one_div_le_one_div_of_le hsY hsy
        have hsq : (1 / √(y : ℝ)) * (1 / √(y : ℝ)) = 1 / (y : ℝ) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hypos.le]
        calc (d4 y : ℝ) / (y : ℝ) = (d4 y : ℝ) * (1 / √(y : ℝ)) * (1 / √(y : ℝ)) := by
              rw [mul_assoc, hsq, div_eq_mul_one_div]
          _ ≤ (d4 y : ℝ) * (1 / √(y : ℝ)) * (√Y0)⁻¹ :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hd (one_div_nonneg.mpr (Real.sqrt_nonneg _)))
          _ = _ := by ring
      let s4 : Finset (Fin 4 → ℕ) :=
        (Fintype.piFinset fun _ : Fin 4 => T).filter (fun g => ∏ i, g i ∈ S)
      have step2 : ∀ y ∈ S, d4 y ≤ (s4.filter (fun g => ∏ i, g i = y)).card := by
        intro y hy
        obtain ⟨hyT, _⟩ := hS y hy
        have hyT' := hyT
        rw [hT_def, Finset.mem_filter, Finset.mem_Icc] at hyT'
        obtain ⟨⟨hy1, hyN⟩, hypf⟩ := hyT'
        have hy0 : y ≠ 0 := by omega
        simp only [d4]
        apply Finset.card_le_card_of_injOn (fun f => fun i => ((f i : Finset.Icc 1 y) : ℕ))
        · intro f hf
          simp only [Finset.mem_coe, Finset.mem_filter] at hf
          have hprod : ∏ i, ((f i : Finset.Icc 1 y) : ℕ) = y := hf.2
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨⟨?_, ?_⟩, hprod⟩
          · intro i
            have hfi := (f i).2
            rw [Finset.mem_Icc] at hfi
            rw [hT_def, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨hfi.1, hfi.2.trans hyN⟩, ?_⟩
            have hdvd : ((f i : Finset.Icc 1 y) : ℕ) ∣ y := by
              calc ((f i : Finset.Icc 1 y) : ℕ) ∣ ∏ j, ((f j : Finset.Icc 1 y) : ℕ) :=
                    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
                _ = y := hprod
            exact (Nat.primeFactors_mono hdvd hy0).trans hypf
          · show ∏ i, ((f i : Finset.Icc 1 y) : ℕ) ∈ S
            rw [hprod]; exact hy
        · intro f1 _ f2 _ h
          funext i
          exact Subtype.ext (congrFun h i)
      have hTnn : 0 ≤ ∑ a ∈ T, 1 / √(a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      calc ∑ y ∈ S, (d4 y : ℝ) / (y : ℝ)
          ≤ ∑ y ∈ S, (√Y0)⁻¹ * ((d4 y : ℝ) * (1 / √(y : ℝ))) := Finset.sum_le_sum step1
        _ = (√Y0)⁻¹ * ∑ y ∈ S, (d4 y : ℝ) * (1 / √(y : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ (√Y0)⁻¹ * ∑ y ∈ S, ((s4.filter (fun g => ∏ i, g i = y)).card : ℝ) * (1 / √(y : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum
            intro y hy
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast step2 y hy
        _ = (√Y0)⁻¹ * ∑ y ∈ S, ∑ g ∈ s4.filter (fun g => ∏ i, g i = y), ∏ i, 1 / √(g i : ℝ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_congr rfl (fun g hg => by
              rw [hprodsqrt g, (Finset.mem_filter.mp hg).2])]
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (√Y0)⁻¹ * ∑ g ∈ s4, ∏ i, 1 / √(g i : ℝ) := by
            rw [Finset.sum_fiberwise_of_maps_to (fun g hg => (Finset.mem_filter.mp hg).2)]
        _ ≤ (√Y0)⁻¹ * ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => T), ∏ i, 1 / √(g i : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        _ = (√Y0)⁻¹ * (∑ a ∈ T, 1 / √(a : ℝ)) ^ 4 := by
            rw [← Finset.prod_univ_sum (fun _ : Fin 4 => T) (fun _ a => 1 / √(a : ℝ))]
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (√Y0)⁻¹ * ((4 : ℝ) ^ nu.primeFactors.card) ^ 4 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ hTnn hTb 4
        _ = (√Y0)⁻¹ * (256 : ℝ) ^ nu.primeFactors.card := by
            rw [← pow_mul, show nu.primeFactors.card * 4 = 4 * nu.primeFactors.card by ring, pow_mul]
            norm_num
    apply main
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hyN⟩, hdv, hyY⟩ := hy
    refine ⟨?_, hyY⟩
    rw [hT_def, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hy1, hyN⟩, ?_⟩
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdv p hp, hnu0⟩
