import Mathlib

namespace SharpTransfer

theorem DivisorCountPrimeMultiplicity : (by
  classical
  exact ∀ u : ℕ, 0 < u → u.divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors u) := by
  intro u hu
  rw [Nat.card_divisors hu.ne', ArithmeticFunction.cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p _ => (u.factorization p).lt_two_pow_self
theorem ShortDivisorProductBand : (by
  classical
  exact ∀ (m ℓ : ℕ) (M : ℝ), 0 < m → 0 < ℓ → 0 < M →
    M ≤ (m : ℝ) → (m : ℝ) ≤ 3 * M / 2 →
    let Δ := fun u : ℕ => sSup {k : ℕ | ∃ t : ℝ,
      k = (u.divisors.filter (fun g : ℕ => Real.exp t < (g : ℝ) ∧
        (g : ℝ) ≤ Real.exp (t + 1))).card}
    (((m * ℓ).divisors.filter (fun z : ℕ => M ≤ (z : ℝ) ∧ (z : ℝ) ≤ 3 * M / 2)).card)
      ≤ Δ m * ℓ.divisors.card) := by
  intro m ℓ M hm hℓ hM _ _ Δ
  let window (t : ℝ) := m.divisors.filter (fun g : ℕ =>
    Real.exp t < (g : ℝ) ∧ (g : ℝ) ≤ Real.exp (t + 1))
  have hwindow (t : ℝ) : (window t).card ≤ Δ m := by
    refine le_csSup ?_ ⟨t, rfl⟩
    refine ⟨m.divisors.card, ?_⟩
    rintro k ⟨s, rfl⟩
    exact Finset.card_filter_le _ _
  let cutoff (v : ℕ) := Real.log (3 * M / 2 / (v : ℝ)) - 1
  let values (v : ℕ) := (window (cutoff v)).image (fun g => g * v)
  have hsub : ((m * ℓ).divisors.filter (fun z : ℕ =>
      M ≤ (z : ℝ) ∧ (z : ℝ) ≤ 3 * M / 2)) ⊆ ℓ.divisors.biUnion values := by
    intro z hz
    obtain ⟨hd, hlo, hhi⟩ := Finset.mem_filter.mp hz
    obtain ⟨g, v, hg, hv, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    have hvm := Nat.mem_divisors.mpr ⟨hv, hℓ.ne'⟩
    have hvp : 0 < (v : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hvm
    have hgp : 0 < (g : ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hg hm
    refine Finset.mem_biUnion.mpr ⟨v, hvm, Finset.mem_image.mpr ⟨g, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg, hm.ne'⟩, ?_⟩
    rw [Nat.cast_mul] at hlo hhi
    have he : Real.exp (Real.log (3 * M / 2 / (v : ℝ))) = 3 * M / 2 / (v : ℝ) :=
      Real.exp_log (by positivity)
    dsimp only [cutoff]
    rw [sub_add_cancel, Real.exp_sub, he]
    refine ⟨(div_lt_iff₀ (Real.exp_pos _)).mpr ?_, (le_div_iff₀ hvp).mpr hhi⟩
    apply (div_lt_iff₀ hvp).mpr
    linarith only [hlo, hM, mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
      (mul_pos hgp hvp).le]
  calc
    _ ≤ (ℓ.divisors.biUnion values).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ ℓ.divisors, (values v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ ℓ.divisors, Δ m :=
      Finset.sum_le_sum fun v _ => Finset.card_image_le.trans (hwindow (cutoff v))
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
theorem PrunedSmoothProductFibers : (by
  classical
  exact ∀ (N c : ℝ) (y : ℕ) (P : Finset (ℕ × ℕ)) (F G : Finset ℕ),
    0 < N → 0 < c → Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) →
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) →
    (∀ z ∈ P, z.1 ∈ Nat.smoothNumbers y ∧ z.2 ∈ Nat.smoothNumbers y ∧
      N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c * N) →
    let R := P.filter (fun z => z.1 ∉ F ∧ z.2 ∉ G)
    let U := (Finset.Icc (⌊N ^ 2⌋₊ + 1) ⌊N ^ 2 + c * N⌋₊).filter
      (fun n : ℕ => n ∈ Nat.smoothNumbers y)
    P.card ≤ F.card + G.card + R.card ∧
    (∀ K : ℝ, 0 < K →
      (∀ r ∈ R.image (fun z => z.1 * z.2),
        (((R.filter (fun z => z.1 * z.2 = r)).card : ℝ)) ≤ K) →
      (P.card : ℝ) ≤ (F.card : ℝ) + (G.card : ℝ) + K * (U.card : ℝ))) := by
  intro N c y P F G hN _ hfst hsnd hp R U
  let A := P.filter (fun z => z.1 ∈ F)
  let B := P.filter (fun z => z.2 ∈ G)
  have hA : A.card ≤ F.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h _ h' => hfst (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h').1)
  have hB : B.card ≤ G.card :=
    Finset.card_le_card_of_injOn Prod.snd (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h _ h' => hsnd (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h').1)
  have hsub : P ⊆ A ∪ B ∪ R := by
    intro z hz
    simp only [A, B, R, Finset.mem_union, Finset.mem_filter, hz, true_and]
    tauto
  have hcount : P.card ≤ F.card + G.card + R.card := by
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)) le_rfl))
  refine ⟨hcount, ?_⟩
  intro K hK hbound
  let prod := fun z : ℕ × ℕ => z.1 * z.2
  have hU : R.image prod ⊆ U := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha, hb, hlo, hhi⟩ := hp z (Finset.mem_filter.mp hz).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_mem_smoothNumbers ha hb⟩
    · apply Nat.succ_le_of_lt
      apply (Nat.floor_lt (sq_nonneg N)).mpr
      simpa only [prod, Nat.cast_mul] using hlo
    · apply Nat.le_floor
      simpa only [prod, Nat.cast_mul] using hhi
  have hf : R.card ≤ ⌊K⌋₊ * (R.image prod).card :=
    Finset.card_le_mul_card_image_of_maps_to (f := prod)
      (fun _ hz => Finset.mem_image_of_mem _ hz) _ (fun r hr => Nat.le_floor (hbound r hr))
  apply le_trans (by exact_mod_cast hcount :
    (P.card : ℝ) ≤ (F.card : ℝ) + (G.card : ℝ) + (R.card : ℝ))
  apply add_le_add_right
  refine le_trans (Nat.cast_le.mpr (hf.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hU)))) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hK.le) (by positivity)

end SharpTransfer

open SharpTransfer Filter Finset


private theorem windowGrowth (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, (Real.log (Real.log N)) ^ 4 ≤ (Real.log N) ^ (ε / 2) := by
  apply Real.tendsto_log_atTop.eventually
    (p := fun t : ℝ => (Real.log t) ^ 4 ≤ t ^ (ε / 2))
  filter_upwards [(isLittleO_log_rpow_atTop (show 0 < ε / 8 by positivity)).def
    (by norm_num : (0 : ℝ) < 1), eventually_gt_atTop (1 : ℝ)] with t ht h1
  have ht0 : 0 < t := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos h1), one_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht0 _)] at ht
  calc
    _ ≤ (t ^ (ε / 8)) ^ 4 := pow_le_pow_left₀ (Real.log_pos h1).le ht _
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      norm_num
      congr 1
      ring

private theorem fibreGrowth {N ε : ℝ} {D m : ℕ} (hN : 1 < N)
    (hg : (Real.log (Real.log N)) ^ 4 ≤ (Real.log N) ^ (ε / 2))
    (hd : (D : ℝ) ≤ Real.log (Real.log N) ^ 4)
    (hm : (m : ℝ) ≤ (1 + ε / (2 * Real.log 2)) * Real.log (Real.log N)) :
    (D : ℝ) * (2 : ℝ) ^ m ≤ (Real.log N) ^ (Real.log 2 + ε) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_pos hN
  have hv : (2 : ℝ) ^ m ≤ (Real.log N) ^ (Real.log 2 + ε / 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hlog, Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left hm hl.le).trans (le_of_eq ?_)
    field_simp
  refine (mul_le_mul (hd.trans hg) hv (by positivity) (by positivity)).trans ?_
  rw [← Real.rpow_add hlog, show ε / 2 + (Real.log 2 + ε / 2) = Real.log 2 + ε by ring]

theorem Conjectures.Goldbach.GranvilleSharpSmoothIntervalCountTransfer : (by
  classical
  exact ∀ (α c ε : ℝ), 0 < α → 0 < c → 0 < ε →
    let c₀ := min c 1
    (
      ∃ (H : ℕ) (B κ : ℝ), 5 ≤ H ∧ 0 < B ∧ 0 < κ ∧
        ∀ᶠ N : ℝ in Filter.atTop,
          ∃ P : Finset (ℕ × ℕ),
            κ * N ≤ (P.card : ℝ) ∧
            Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
            ∀ z ∈ P,
              1 ≤ z.1 ∧ 1 ≤ z.2 ∧ (z.1 : ℝ) ≤ B * N ∧ (z.2 : ℝ) ≤ B * N ∧
              c₀ * N / (3 * H) ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ c₀ * N / (2 * H) ∧
              z.1 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              z.2 ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1) ∧
              N ^ 2 < (z.1 : ℝ) * z.2 ∧ (z.1 : ℝ) * z.2 ≤ N ^ 2 + c₀ * N
    ) →
    (
      ∀ (B δ : ℝ), 0 < B → 0 < δ →
        Filter.Tendsto (fun N : ℝ =>
          ((((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
            (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ))).card : ℝ) / N))
          Filter.atTop (nhds 0)
    ) →
    let Δ := fun u : ℕ => sSup {k : ℕ | ∃ t : ℝ,
      k = (u.divisors.filter (fun g : ℕ => Real.exp t < (g : ℝ) ∧
        (g : ℝ) ≤ Real.exp (t + 1))).card}
    let bad := fun (B N : ℝ) => ((Finset.Icc 1 ⌊B * N⌋₊).filter (fun u : ℕ =>
      (Real.log (Real.log N)) ^ 4 < (Δ u : ℝ))).card
    (∀ B : ℝ, 0 < B → Filter.Tendsto (fun N : ℝ => (bad B N : ℝ) / N)
      Filter.atTop (nhds 0)) →
    ∃ A X : ℝ, 0 < A ∧ 1 < X ∧ ∀ x : ℝ, X ≤ x →
      let targets := (Finset.Icc (⌊x⌋₊ + 1) ⌊x + c * Real.sqrt x⌋₊).filter
        (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊x ^ α⌋₊ + 1))
      A * Real.sqrt x / (Real.log x) ^ (Real.log 2 + ε) ≤ (targets.card : ℝ)) := by
  intro α c ε _ hc hε c₀ hpair hΩ Δ bad hΔ
  obtain ⟨H, B, κ, hH, hB, hκ, hP⟩ := hpair
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀ : 0 < c₀ := lt_min hc zero_lt_one
  let δ := ε / (2 * Real.log 2)
  have hd : 0 < δ := by unfold δ; positivity
  have hs := (hΔ B hB).eventually (gt_mem_nhds (show 0 < κ / 4 by positivity))
  have ht := (hΩ B δ hB hd).eventually (gt_mem_nhds (show 0 < κ / 4 by positivity))
  let count (N : ℝ) := ((Icc (⌊N ^ 2⌋₊ + 1) ⌊N ^ 2 + c * N⌋₊).filter
    (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊N ^ (2 * α)⌋₊ + 1))).card
  have main : ∀ᶠ N : ℝ in atTop,
      κ / 2 * N ≤ (count N : ℝ) * (Real.log N) ^ (Real.log 2 + ε) := by
    filter_upwards [hP, hs, ht, windowGrowth ε hε, eventually_gt_atTop (1 : ℝ)]
      with N hp hsN htN hg hN
    obtain ⟨P, hsize, hf, hj, hp⟩ := hp
    have hN0 : 0 < N := by linarith
    let F := (Icc 1 ⌊B * N⌋₊).filter fun u : ℕ => (Real.log (Real.log N)) ^ 4 < (Δ u : ℝ)
    let G := (Icc 1 ⌊B * N⌋₊).filter fun u : ℕ =>
      (1 + δ) * Real.log (Real.log N) < (ArithmeticFunction.cardFactors u : ℝ)
    have hF : (F.card : ℝ) < κ / 4 * N := (div_lt_iff₀ hN0).mp hsN
    have hG : (G.card : ℝ) < κ / 4 * N := (div_lt_iff₀ hN0).mp htN
    have hlog := Real.log_pos hN
    have hbound : (P.card : ℝ) ≤ (F.card : ℝ) + (G.card : ℝ) +
        (Real.log N) ^ (Real.log 2 + ε) * (count N : ℝ) := by
      apply (PrunedSmoothProductFibers N c (⌊N ^ (2 * α)⌋₊ + 1) P F G hN0 hc hf hj
        (fun z hz => by
          obtain ⟨_, _, _, _, _, _, ha, hb, hlt, hle⟩ := hp z hz
          exact ⟨ha, hb, hlt, hle.trans (add_le_add_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hN0.le) _)⟩)).2 _ (by positivity)
      intro r hr
      let R := P.filter fun z => z.1 ∉ F ∧ z.2 ∉ G
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
      obtain ⟨hzP, hzF, hzG⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2, hzB, hzB', hlo, hhi, _⟩ := hp z hzP
      have hD : (Δ z.1 : ℝ) ≤ (Real.log (Real.log N)) ^ 4 := by
        exact le_of_not_gt fun he => hzF (mem_filter.mpr ⟨mem_Icc.mpr ⟨hz1, Nat.le_floor hzB⟩, he⟩)
      have hO : (ArithmeticFunction.cardFactors z.2 : ℝ) ≤ (1 + δ) * Real.log (Real.log N) :=
        le_of_not_gt fun he => hzG (mem_filter.mpr ⟨mem_Icc.mpr ⟨hz2, Nat.le_floor hzB'⟩, he⟩)
      let M := c₀ * N / (3 * H)
      have hHp : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
      have hM : 0 < M := by unfold M; positivity
      have htop : c₀ * N / (2 * H) = 3 * M / 2 := by
        unfold M
        field_simp
      have hband := ShortDivisorProductBand z.1 z.2 M hz1 hz2 hM hlo (hhi.trans_eq htop)
      have hinj : (R.filter (fun w => w.1 * w.2 = z.1 * z.2)).card ≤
          ((z.1 * z.2).divisors.filter (fun a : ℕ => M ≤ (a : ℝ) ∧ (a : ℝ) ≤ 3 * M / 2)).card := by
        refine card_le_card_of_injOn Prod.fst ?_ ?_
        · intro w hw
          obtain ⟨hw, he⟩ := mem_filter.mp hw
          obtain ⟨_, _, _, _, h1, h2, _⟩ := hp w (mem_filter.mp hw).1
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨w.2, he.symm⟩,
            (Nat.mul_pos hz1 hz2).ne'⟩, h1, h2.trans_eq htop⟩
        · intro w hw v hv
          exact hf (mem_filter.mp (mem_filter.mp hw).1).1 (mem_filter.mp (mem_filter.mp hv).1).1
      have hcard := (hinj.trans hband).trans
        (Nat.mul_le_mul_left _ (DivisorCountPrimeMultiplicity z.2 hz2))
      refine (Nat.cast_le.mpr hcard).trans ?_
      push_cast
      exact fibreGrowth hN hg hD hO
    linarith only [hsize, hF, hG, hbound]
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Real.tendsto_sqrt_atTop.eventually main)
  refine ⟨κ / 2, max 2 X, by positivity, by exact lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx targets
  have h1 : 1 < x := by linarith [(le_max_left 2 X).trans hx]
  have h0 : 0 < x := by linarith
  have he : count (Real.sqrt x) = targets.card := by
    have he' : (Real.sqrt x) ^ (2 * α) = x ^ α := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0.le, show 1 / 2 * (2 * α) = α by ring]
    unfold count
    rw [Real.sq_sqrt h0.le, he']
  have hw := hX x ((le_max_right _ _).trans hx)
  rw [he, Real.log_sqrt h0.le] at hw
  have hlog := Real.log_pos h1
  apply (div_le_iff₀ (by positivity : 0 < (Real.log x) ^ (Real.log 2 + ε))).mpr
  exact hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) (by positivity))
