import Mathlib

open Filter Topology Finset

private lemma sum_sq_range_real (M : ℕ) :
    6 * ∑ j ∈ Finset.range M, ((j : ℝ) ^ 2) =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma card_modEq_Ioc_bounds (q u L R : ℕ) (hq : 0 < q) (hu : u < q) (hLR : L ≤ R) :
    let c := ((Finset.Ioc L R).filter (fun a => Nat.ModEq q a u)).card
    ((R : ℝ) - (L : ℝ)) / (q : ℝ) - 1 ≤ (c : ℝ) ∧ (c : ℝ) ≤ ((R : ℝ) - (L : ℝ)) / (q : ℝ) + 1 := by
  intro c
  have card_block : ∀ k : ℕ,
      ((Finset.Ioc (L + k * q) (L + (k + 1) * q)).filter (fun a => Nat.ModEq q a u)).card = 1 := by
    intro k
    have huniq : ∃! a ∈ Finset.Ioc (L + k * q) (L + (k + 1) * q), Nat.ModEq q a u := by
      let r := (L + k * q) % q
      have hr : r < q := Nat.mod_lt _ hq
      let d := if r < u then u - r else q + u - r
      have hd_pos : 0 < d := by
        dsimp only [d]
        split_ifs <;> omega
      have hd_le : d ≤ q := by
        dsimp only [d]
        split_ifs <;> omega
      let a₀ := L + k * q + d
      have ha₀_mod : a₀ % q = u := by
        dsimp only [a₀, d, r]
        have hdm := Nat.div_add_mod (L + k * q) q
        have hmul1 : q * ((L + k * q) / q + 1) = q * ((L + k * q) / q) + q := by ring
        split_ifs with hlt
        · have heq : L + k * q + (u - (L + k * q) % q) = q * ((L + k * q) / q) + u := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
        · have heq : L + k * q + (q + u - (L + k * q) % q) = q * ((L + k * q) / q + 1) + u := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      have hk1 : (k + 1) * q = k * q + q := by ring
      have ha₀1 : L + k * q < a₀ := by dsimp only [a₀]; omega
      have ha₀2 : a₀ ≤ L + (k + 1) * q := by dsimp only [a₀]; omega
      refine ⟨a₀, ?_, ?_⟩
      · refine ⟨Finset.mem_Ioc.mpr ⟨ha₀1, ha₀2⟩, ?_⟩
        rw [Nat.ModEq, ha₀_mod, Nat.mod_eq_of_lt hu]
      · rintro a ⟨ha_mem, ha_mod⟩
        obtain ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp ha_mem
        have hmod_eq : a % q = a₀ % q := by
          rw [ha₀_mod, ← Nat.mod_eq_of_lt hu]
          exact ha_mod
        have ha_dm := Nat.div_add_mod a q
        have ha₀_dm := Nat.div_add_mod a₀ q
        have hdiff1 : a / q ≤ a₀ / q := by nlinarith
        have hdiff2 : a₀ / q ≤ a / q := by nlinarith
        have hdiv : a / q = a₀ / q := by omega
        rw [← ha_dm, ← ha₀_dm, hdiv, hmod_eq]
    rcases huniq with ⟨a₀, ⟨ha₀m, ha₀p⟩, huniq'⟩
    have hfilt : (Finset.Ioc (L + k * q) (L + (k + 1) * q)).filter (fun a => Nat.ModEq q a u) = {a₀} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => huniq' a h, fun h => h ▸ ⟨ha₀m, ha₀p⟩⟩
    rw [hfilt, Finset.card_singleton]
  have card_full : ∀ m : ℕ,
      ((Finset.Ioc L (L + m * q)).filter (fun a => Nat.ModEq q a u)).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ioc L (L + (m + 1) * q) =
          Finset.Ioc L (L + m * q) ∪ Finset.Ioc (L + m * q) (L + (m + 1) * q) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : x ≤ L + m * q
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by nlinarith⟩
          · exact ⟨by omega, h2⟩
      have hdisj : Disjoint (Finset.Ioc L (L + m * q)) (Finset.Ioc (L + m * q) (L + (m + 1) * q)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Ioc] at hx1 hx2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ih, card_block m]
  let m := (R - L) / q
  let rem := (R - L) % q
  have hRL : R = L + m * q + rem := by
    have hdm := Nat.div_add_mod (R - L) q
    have hcm : m * q = q * m := mul_comm m q
    dsimp only [m, rem] at hcm ⊢
    omega
  have hrem_lt : rem < q := Nat.mod_lt _ hq
  have hsplit : Finset.Ioc L R = Finset.Ioc L (L + m * q) ∪ Finset.Ioc (L + m * q) R := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hle : x ≤ L + m * q
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint (Finset.Ioc L (L + m * q)) (Finset.Ioc (L + m * q) R) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ioc] at hx1 hx2
    omega
  have hc_eq : c = m + ((Finset.Ioc (L + m * q) R).filter (fun a => Nat.ModEq q a u)).card := by
    dsimp only [c]
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_full m]
  have hrem_card : ((Finset.Ioc (L + m * q) R).filter (fun a => Nat.ModEq q a u)).card ≤ 1 := by
    rw [← card_block m]
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro x hx
    rw [Finset.mem_Ioc] at hx ⊢
    exact ⟨hx.1, by nlinarith⟩
  have hlo : (m : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show m ≤ c by omega)
  have hhi : (c : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show c ≤ m + 1 by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hRL_real : (R : ℝ) - (L : ℝ) = (m : ℝ) * (q : ℝ) + (rem : ℝ) := by
    have h1 : (R : ℝ) = (L : ℝ) + (m : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hRL
    linarith
  have hrem_ge : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg _
  have hrem_lt_r : (rem : ℝ) < (q : ℝ) := by exact_mod_cast hrem_lt
  have hdiv : ((R : ℝ) - (L : ℝ)) / (q : ℝ) = (m : ℝ) + (rem : ℝ) / (q : ℝ) := by
    rw [hRL_real, add_div, mul_div_cancel_right₀ _ hqpos.ne']
  have hfrac0 : 0 ≤ (rem : ℝ) / (q : ℝ) := div_nonneg hrem_ge hqpos.le
  have hfrac1 : (rem : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr hrem_lt_r
  rw [hdiv]
  constructor <;> linarith

private lemma tendsto_pi_ap_real (q b : ℕ) [NeZero q] (hcop : Nat.Coprime b q) :
    let π := fun N : ℕ => ((Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ Nat.ModEq q p b)).card
    Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  intro π
  have hθ := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := q) hcop
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo : ∀ᶠ x : ℝ in atTop, (q.totient : ℝ)⁻¹ - ε < (π ⌊x⌋₊ : ℝ) * Real.log x / x := by
    have hsub : Tendsto (fun x : ℝ =>
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log p) / x -
          Real.log 2 / x) atTop (𝓝 ((q.totient : ℝ)⁻¹ - 0)) := by
      refine hθ.sub ?_
      exact tendsto_const_nhds.div_atTop tendsto_id
    rw [sub_zero] at hsub
    have hsub' := (Metric.tendsto_nhds.mp hsub) ε hε
    filter_upwards [hsub', eventually_ge_atTop (4 : ℝ)] with x hx hx4
    rw [Real.dist_eq, abs_lt] at hx
    have hxpos : (0 : ℝ) < x := by linarith
    let S_all := (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q])
    let S_ge3 := (Finset.Icc 3 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q])
    have hsub_set : S_all ⊆ insert 2 S_ge3 := by
      intro p hp
      simp only [S_all, S_ge3, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
        Finset.mem_insert] at hp ⊢
      rcases hp with ⟨⟨_, hle⟩, hpr, hmod⟩
      have hp2 := hpr.two_le
      by_cases h2 : p = 2
      · exact Or.inl h2
      · exact Or.inr ⟨⟨by omega, hle⟩, hpr, hmod⟩
    have hθ_le : ∑ p ∈ S_all, Real.log (p : ℝ) ≤ Real.log 2 + (π ⌊x⌋₊ : ℝ) * Real.log x := by
      have h1 : ∑ p ∈ S_all, Real.log (p : ℝ) ≤ ∑ p ∈ insert 2 S_ge3, Real.log (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub_set
        intro p hp _
        apply Real.log_nonneg
        simp only [S_ge3, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hp
        rcases hp with rfl | ⟨⟨h3, _⟩, _, _⟩
        · norm_num
        · exact_mod_cast (by omega : 1 ≤ p)
      have h2 : ∑ p ∈ insert 2 S_ge3, Real.log (p : ℝ) ≤ Real.log 2 + ∑ p ∈ S_ge3, Real.log (p : ℝ) := by
        by_cases h2m : 2 ∈ S_ge3
        · rw [Finset.insert_eq_of_mem h2m]
          linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        · rw [Finset.sum_insert h2m]
          norm_num
      have h3 : ∑ p ∈ S_ge3, Real.log (p : ℝ) ≤ (π ⌊x⌋₊ : ℝ) * Real.log x := by
        calc ∑ p ∈ S_ge3, Real.log (p : ℝ)
            ≤ ∑ _p ∈ S_ge3, Real.log x := by
              refine Finset.sum_le_sum fun p hp => ?_
              simp only [S_ge3, Finset.mem_filter, Finset.mem_Icc] at hp
              apply Real.log_le_log (by exact_mod_cast (by omega : 0 < p))
              exact (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hxpos.le)
          _ = (π ⌊x⌋₊ : ℝ) * Real.log x := by
              simp [S_ge3, π]
      linarith
    have hdiv_le : (∑ p ∈ S_all, Real.log (p : ℝ)) / x - Real.log 2 / x ≤ (π ⌊x⌋₊ : ℝ) * Real.log x / x := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hxpos.le
    linarith [hx.1]
  have hhi : ∀ᶠ x : ℝ in atTop, (π ⌊x⌋₊ : ℝ) * Real.log x / x < (q.totient : ℝ)⁻¹ + ε := by
    let C : ℝ := (q.totient : ℝ)⁻¹
    have hCpos : 0 < C := inv_pos.mpr hφpos
    let δ : ℝ := min (1 / 4) (ε / (4 * (C + ε)))
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδlt : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h1mδ : 0 < 1 - δ := by linarith
    have hinv_lt : (1 - δ)⁻¹ * C < C + ε / 2 := by
      have hδle : δ ≤ ε / (4 * (C + ε)) := min_le_right _ _
      have hmul : δ * (4 * (C + ε)) ≤ ε := (le_div_iff₀ (by positivity)).mp hδle
      have h1 : C < (1 - δ) * (C + ε / 2) := by nlinarith
      exact (inv_mul_lt_iff₀ h1mδ).mpr h1
    have hgap : 0 < (C + ε) - (1 - δ)⁻¹ * C := by linarith
    have hlog_o : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hδpos).tendsto_div_nhds_zero
    have hcomb : Tendsto (fun x : ℝ =>
        Real.log x / x ^ δ + (1 - δ)⁻¹ *
          ((∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log p) / x))
        atTop (𝓝 (0 + (1 - δ)⁻¹ * C)) :=
      hlog_o.add (hθ.const_mul (1 - δ)⁻¹)
    rw [zero_add] at hcomb
    have hcomb' := (Metric.tendsto_nhds.mp hcomb) ((C + ε) - (1 - δ)⁻¹ * C) hgap
    filter_upwards [hcomb', eventually_ge_atTop (4 : ℝ)] with x hx hx4
    rw [Real.dist_eq, abs_lt] at hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    let y : ℝ := x ^ (1 - δ)
    have hypos : 0 < y := Real.rpow_pos_of_pos hxpos _
    let S_ge3 := (Finset.Icc 3 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q])
    let S_lo := S_ge3.filter (fun p => p ≤ ⌊y⌋₊)
    let S_hi := S_ge3.filter (fun p => ¬ (p ≤ ⌊y⌋₊))
    have hcard_split : (π ⌊x⌋₊ : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
      have : π ⌊x⌋₊ = S_lo.card + S_hi.card := by
        dsimp only [π, S_lo, S_hi, S_ge3]
        exact (Finset.card_filter_add_card_filter_not _).symm
      exact_mod_cast this
    have hlo_card : (S_lo.card : ℝ) ≤ y := by
      have hsub : S_lo ⊆ Finset.Icc 1 ⌊y⌋₊ := by
        intro p hp
        simp only [S_lo, S_ge3, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        omega
      have hc : S_lo.card ≤ ⌊y⌋₊ := (Finset.card_le_card hsub).trans (by simp)
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hypos.le)
    have hhi_card : (S_hi.card : ℝ) * ((1 - δ) * Real.log x) ≤
        ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ) := by
      have hsub : S_hi ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]) := by
        intro p hp
        simp only [S_hi, S_ge3, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2⟩
      calc (S_hi.card : ℝ) * ((1 - δ) * Real.log x)
          = ∑ _p ∈ S_hi, Real.log y := by
            rw [Finset.sum_const, nsmul_eq_mul, Real.log_rpow hxpos]
        _ ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgt : ⌊y⌋₊ < p := by
              simp only [S_hi, Finset.mem_filter] at hp
              omega
            have hyltp : y < (p : ℝ) := (Nat.lt_floor_add_one y).trans_le (by exact_mod_cast hgt)
            exact Real.log_le_log hypos hyltp.le
        _ ≤ ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p hp _
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
            exact Real.log_nonneg (by exact_mod_cast hp.1.1)
    have hhi_bound : (S_hi.card : ℝ) * Real.log x / x ≤
        (1 - δ)⁻¹ * ((∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)) / x) := by
      have h1 : (S_hi.card : ℝ) * Real.log x ≤
          (1 - δ)⁻¹ * (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)) := by
        rw [le_inv_mul_iff₀ h1mδ]
        linarith
      have h2 := div_le_div_of_nonneg_right h1 hxpos.le
      calc (S_hi.card : ℝ) * Real.log x / x
          ≤ (1 - δ)⁻¹ * (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)) / x := h2
        _ = (1 - δ)⁻¹ * ((∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)) / x) := by ring
    have hlo_bound : (S_lo.card : ℝ) * Real.log x / x ≤ Real.log x / x ^ δ := by
      have hdiv_rpow : y / x = (x ^ δ)⁻¹ := by
        dsimp only [y]
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        have hxδ : (x ^ δ) ≠ 0 := (Real.rpow_pos_of_pos hxpos δ).ne'
        field_simp
      calc (S_lo.card : ℝ) * Real.log x / x
          ≤ y * Real.log x / x := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlo_card hlogx.le) hxpos.le
        _ = (y / x) * Real.log x := by ring
        _ = Real.log x / x ^ δ := by rw [hdiv_rpow]; ring
    have htot : (π ⌊x⌋₊ : ℝ) * Real.log x / x ≤
        Real.log x / x ^ δ + (1 - δ)⁻¹ *
          ((∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p ≡ b [MOD q]), Real.log (p : ℝ)) / x) := by
      rw [hcard_split, add_mul, add_div]
      linarith
    linarith [hx.2]
  filter_upwards [hlo, hhi] with x h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_pi_ap_quad (q b : ℕ) [NeZero q] (hcop : Nat.Coprime b q) {c : ℝ} (hc : 0 < c) :
    let π := fun N : ℕ => ((Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ Nat.ModEq q p b)).card
    Tendsto (fun H : ℕ => (π ⌊c * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 2)
      atTop (𝓝 (c / (2 * (q.totient : ℝ)))) := by
  intro π
  have hpi := tendsto_pi_ap_real q b hcop
  have hg : Tendsto (fun H : ℕ => c * (H : ℝ) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun H : ℕ => (H : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact Tendsto.const_mul_atTop hc hsq
  have h1 := hpi.comp hg
  have hlog_ratio : Tendsto (fun H : ℕ => Real.log (H : ℝ) / Real.log (c * (H : ℝ) ^ 2))
      atTop (𝓝 (1 / 2)) := by
    have hlogH : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun H : ℕ => (Real.log c / Real.log (H : ℝ) + 2)⁻¹) atTop (𝓝 ((0 + 2)⁻¹)) := by
      refine ((tendsto_const_nhds.div_atTop hlogH).add tendsto_const_nhds).inv₀ (by norm_num)
    rw [zero_add, ← one_div] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hlogH_ne : Real.log (H : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < H))).ne'
    rw [Real.log_mul hc.ne' (pow_ne_zero 2 hHpos.ne'), Real.log_pow]
    push_cast
    field_simp
  have hprod := (h1.const_mul c).mul hlog_ratio
  have hlim : c * (q.totient : ℝ)⁻¹ * (1 / 2) = c / (2 * (q.totient : ℝ)) := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (Real.sqrt (2 / c)) + 1))] with H hH
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hsq_ge : 2 / c < (H : ℝ) ^ 2 := by
    have h1' : Real.sqrt (2 / c) < (H : ℝ) := by
      have hceil : Nat.ceil (Real.sqrt (2 / c)) + 1 ≤ H := (le_max_right _ _).trans hH
      have hceil' : Real.sqrt (2 / c) ≤ (Nat.ceil (Real.sqrt (2 / c)) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (Real.sqrt (2 / c)) + 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hceil
      push_cast at hcast
      linarith
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / c)]) h1'
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hcx : 2 < c * (H : ℝ) ^ 2 := by
    have := (div_lt_iff₀ hc).mp hsq_ge
    linarith
  have hlogcx_ne : Real.log (c * (H : ℝ) ^ 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
  dsimp only [Function.comp, π]
  field_simp

set_option maxHeartbeats 800000 in
theorem Conjectures.GoldbachOther.PrimeColumn : (by
  classical
  exact ∀ q b u : ℕ, 0 < q → b < q → u < q → Nat.Coprime b q →
    Filter.Tendsto (fun H : ℕ =>
      ((∑ a ∈ Finset.Icc 1 H, if Nat.ModEq q a u then
        ((Finset.Icc 3 (2 * (H ^ 2 - a ^ 2))).filter
          (fun p => Nat.Prime p ∧ Nat.ModEq q p b)).card else 0 : ℕ) : ℝ)
        * Real.log H / (H : ℝ) ^ 3)
      Filter.atTop (nhds (2 / (3 * (q : ℝ) * Nat.totient q)))) := by
  classical
  intro q b u hq hb hu hcop
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  let π := fun N : ℕ => ((Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ Nat.ModEq q p b)).card
  have hπ_mono : Monotone π := by
    intro x y hxy
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    intro p hp
    rw [Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1, hp.2.trans hxy⟩
  let F : ℕ → ℝ := fun H =>
    ((∑ a ∈ Finset.Icc 1 H, if Nat.ModEq q a u then π (2 * (H ^ 2 - a ^ 2)) else 0 : ℕ) : ℝ) *
      Real.log (H : ℝ) / (H : ℝ) ^ 3
  change Tendsto F atTop (𝓝 (2 / (3 * (q : ℝ) * (q.totient : ℝ))))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℕ := max 2 (Nat.ceil (4 / (ε * (q : ℝ) * (q.totient : ℝ))) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMerr : 1 / ((M : ℝ) * (q : ℝ) * (q.totient : ℝ)) < ε / 2 := by
    have h1 : 4 / (ε * (q : ℝ) * (q.totient : ℝ)) < (M : ℝ) := by
      have hceil : Nat.ceil (4 / (ε * (q : ℝ) * (q.totient : ℝ))) + 1 ≤ M := le_max_right _ _
      have hceil' : 4 / (ε * (q : ℝ) * (q.totient : ℝ)) ≤
          (Nat.ceil (4 / (ε * (q : ℝ) * (q.totient : ℝ))) : ℝ) := Nat.le_ceil _
      have hcast : ((Nat.ceil (4 / (ε * (q : ℝ) * (q.totient : ℝ))) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hceil
      push_cast at hcast
      linarith
    have h2 : 4 < (M : ℝ) * (ε * (q : ℝ) * (q.totient : ℝ)) := by
      have := (div_lt_iff₀ (by positivity)).mp h1
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let E : ℕ → ℕ → ℕ := fun H j => (j * H) / M
  have hE_mono : ∀ H j, E H j ≤ E H (j + 1) := fun H j =>
    Nat.div_le_div_right (by nlinarith)
  have hslice_cnt : ∀ j ∈ Finset.range M,
      Tendsto (fun H : ℕ =>
        (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) / (H : ℝ))
        atTop (𝓝 (1 / ((M : ℝ) * (q : ℝ)))) := by
    intro j _
    have hlo_t : Tendsto (fun H : ℕ => ((H : ℝ) / (M : ℝ) - 1) / (q : ℝ) / (H : ℝ) - 1 / (H : ℝ))
        atTop (𝓝 (1 / ((M : ℝ) * (q : ℝ)))) := by
      have hlim : Tendsto (fun H : ℕ => 1 / ((M : ℝ) * (q : ℝ)) - (1 / (q : ℝ) + 1) / (H : ℝ))
          atTop (𝓝 (1 / ((M : ℝ) * (q : ℝ)) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with H hH
      have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
      field_simp; ring
    have hhi_t : Tendsto (fun H : ℕ => ((H : ℝ) / (M : ℝ) + 1) / (q : ℝ) / (H : ℝ) + 1 / (H : ℝ))
        atTop (𝓝 (1 / ((M : ℝ) * (q : ℝ)))) := by
      have hlim : Tendsto (fun H : ℕ => 1 / ((M : ℝ) * (q : ℝ)) + (1 / (q : ℝ) + 1) / (H : ℝ))
          atTop (𝓝 (1 / ((M : ℝ) * (q : ℝ)) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with H hH
      have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
      field_simp; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with H hH
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hbnd := (card_modEq_Ioc_bounds q u (E H j) (E H (j + 1)) hq hu (hE_mono H j)).1
      have hdiff_lo : (H : ℝ) / (M : ℝ) - 1 ≤ (E H (j + 1) : ℝ) - (E H j : ℝ) := by
        have h1 : ((j * H : ℕ) : ℝ) / (M : ℝ) ≥ (E H j : ℝ) := by
          rw [ge_iff_le, le_div_iff₀ hMpos]
          exact_mod_cast Nat.div_mul_le_self (j * H) M
        have h2 : (((j + 1) * H : ℕ) : ℝ) / (M : ℝ) - 1 < (E H (j + 1) : ℝ) := by
          have hlt := Nat.lt_div_mul_add (a := (j + 1) * H) (b := M) (by omega)
          have hlt' : (((j + 1) * H : ℕ) : ℝ) < (E H (j + 1) : ℝ) * (M : ℝ) + (M : ℝ) := by
            exact_mod_cast hlt
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
          linarith
        push_cast at h1 h2
        have hsub_eq : ((j : ℝ) + 1) * (H : ℝ) / (M : ℝ) - (j : ℝ) * (H : ℝ) / (M : ℝ) = (H : ℝ) / (M : ℝ) := by
          ring
        linarith
      have hstep : ((H : ℝ) / (M : ℝ) - 1) / (q : ℝ) - 1 ≤
          (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) := by
        have := div_le_div_of_nonneg_right hdiff_lo hqpos.le
        linarith
      have := div_le_div_of_nonneg_right hstep hHpos.le
      rwa [sub_div] at this
    · filter_upwards [eventually_ge_atTop 1] with H hH
      have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have hbnd := (card_modEq_Ioc_bounds q u (E H j) (E H (j + 1)) hq hu (hE_mono H j)).2
      have hdiff_hi : (E H (j + 1) : ℝ) - (E H j : ℝ) ≤ (H : ℝ) / (M : ℝ) + 1 := by
        have h1 : (((j + 1) * H : ℕ) : ℝ) / (M : ℝ) ≥ (E H (j + 1) : ℝ) := by
          rw [ge_iff_le, le_div_iff₀ hMpos]
          exact_mod_cast Nat.div_mul_le_self ((j + 1) * H) M
        have h2 : ((j * H : ℕ) : ℝ) / (M : ℝ) - 1 < (E H j : ℝ) := by
          have hlt := Nat.lt_div_mul_add (a := j * H) (b := M) (by omega)
          have hlt' : ((j * H : ℕ) : ℝ) < (E H j : ℝ) * (M : ℝ) + (M : ℝ) := by
            exact_mod_cast hlt
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
          linarith
        push_cast at h1 h2
        have hsub_eq : ((j : ℝ) + 1) * (H : ℝ) / (M : ℝ) - (j : ℝ) * (H : ℝ) / (M : ℝ) = (H : ℝ) / (M : ℝ) := by
          ring
        linarith
      have hstep : (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) ≤
          ((H : ℝ) / (M : ℝ) + 1) / (q : ℝ) + 1 := by
        have := div_le_div_of_nonneg_right hdiff_hi hqpos.le
        linarith
      have := div_le_div_of_nonneg_right hstep hHpos.le
      rwa [add_div] at this
  let cHi : ℕ → ℝ := fun j => 2 * (1 - ((j : ℝ) / (M : ℝ)) ^ 2)
  let cLo : ℕ → ℝ := fun j => 2 * (1 - (((j : ℝ) + 1) / (M : ℝ)) ^ 2)
  let U_sum : ℕ → ℝ := fun H =>
    ∑ j ∈ Finset.range M,
      ((((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) / (H : ℝ)) *
      ((π ⌊cHi j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 2)
  let L_sum : ℕ → ℝ := fun H =>
    ∑ j ∈ Finset.range (M - 1),
      ((((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) / (H : ℝ)) *
      ((π ⌊cLo j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 2)
  have hU_tendsto : Tendsto U_sum atTop
      (𝓝 (∑ j ∈ Finset.range M, (1 / ((M : ℝ) * (q : ℝ))) * (cHi j / (2 * (q.totient : ℝ))))) := by
    apply tendsto_sum_finset
    intro j hj
    have hjlt : j < M := Finset.mem_range.mp hj
    have hcHi_pos : 0 < cHi j := by
      dsimp only [cHi]
      have hlt : (j : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast hjlt)
      have hnn : 0 ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hMpos.le
      nlinarith
    exact (hslice_cnt j hj).mul (tendsto_pi_ap_quad q b hcop hcHi_pos)
  have hL_tendsto : Tendsto L_sum atTop
      (𝓝 (∑ j ∈ Finset.range (M - 1), (1 / ((M : ℝ) * (q : ℝ))) * (cLo j / (2 * (q.totient : ℝ))))) := by
    apply tendsto_sum_finset
    intro j hj
    have hjlt : j < M - 1 := Finset.mem_range.mp hj
    have hjltM : j ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hcLo_pos : 0 < cLo j := by
      dsimp only [cLo]
      have hlt : ((j : ℝ) + 1) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 < M))
      have hnn : 0 ≤ ((j : ℝ) + 1) / (M : ℝ) := by positivity
      nlinarith
    exact (hslice_cnt j hjltM).mul (tendsto_pi_ap_quad q b hcop hcLo_pos)
  have hU_val :
      ∑ j ∈ Finset.range M, (1 / ((M : ℝ) * (q : ℝ))) * (cHi j / (2 * (q.totient : ℝ))) ≤
        2 / (3 * (q : ℝ) * (q.totient : ℝ)) + 1 / ((M : ℝ) * (q : ℝ) * (q.totient : ℝ)) := by
    have hsum_eq : ∑ j ∈ Finset.range M, cHi j =
        2 * (M : ℝ) - 2 * (∑ j ∈ Finset.range M, (j : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      dsimp only [cHi]
      simp_rw [mul_sub, mul_one, div_pow]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      ring
    have hsq := sum_sq_range_real M
    have hrew : ∑ j ∈ Finset.range M, (1 / ((M : ℝ) * (q : ℝ))) * (cHi j / (2 * (q.totient : ℝ))) =
        (∑ j ∈ Finset.range M, cHi j) / (2 * (M : ℝ) * (q : ℝ) * (q.totient : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hsum_eq]
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    have hφne : (q.totient : ℝ) ≠ 0 := hφpos.ne'
    have hsq' : ∑ j ∈ Finset.range M, (j : ℝ) ^ 2 =
        (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by linarith
    rw [hsq']
    have hdiff :
        2 / (3 * (q : ℝ) * (q.totient : ℝ)) + 1 / ((M : ℝ) * (q : ℝ) * (q.totient : ℝ)) -
        (2 * (M : ℝ) - 2 * ((M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) / (M : ℝ) ^ 2) /
          (2 * (M : ℝ) * (q : ℝ) * (q.totient : ℝ)) =
        (3 * (M : ℝ) + 1) / (6 * (M : ℝ) ^ 2 * (q : ℝ) * (q.totient : ℝ)) := by
      field_simp
      ring
    have hpos_diff : 0 ≤ (3 * (M : ℝ) + 1) / (6 * (M : ℝ) ^ 2 * (q : ℝ) * (q.totient : ℝ)) := by
      positivity
    linarith
  have hL_val :
      2 / (3 * (q : ℝ) * (q.totient : ℝ)) - 1 / ((M : ℝ) * (q : ℝ) * (q.totient : ℝ)) ≤
        ∑ j ∈ Finset.range (M - 1), (1 / ((M : ℝ) * (q : ℝ))) * (cLo j / (2 * (q.totient : ℝ))) := by
    have hshift : ∑ j ∈ Finset.range (M - 1), ((j : ℝ) + 1) ^ 2 =
        ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 := by
      have hMsucc : M = (M - 1) + 1 := by omega
      conv_rhs => rw [hMsucc, Finset.sum_range_succ']
      simp
    have hsum_eq : ∑ j ∈ Finset.range (M - 1), cLo j =
        2 * ((M : ℝ) - 1) - 2 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
      dsimp only [cLo]
      simp_rw [mul_sub, mul_one, div_pow]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc, hshift]
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]; ring
    have hsq := sum_sq_range_real M
    have hrew : ∑ j ∈ Finset.range (M - 1), (1 / ((M : ℝ) * (q : ℝ))) * (cLo j / (2 * (q.totient : ℝ))) =
        (∑ j ∈ Finset.range (M - 1), cLo j) / (2 * (M : ℝ) * (q : ℝ) * (q.totient : ℝ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, hsum_eq]
    have hsq' : ∑ j ∈ Finset.range M, (j : ℝ) ^ 2 =
        (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by linarith
    rw [hsq']
    have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
    have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
    have hφne : (q.totient : ℝ) ≠ 0 := hφpos.ne'
    have hdiff :
        (2 * ((M : ℝ) - 1) - 2 * ((M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) / (M : ℝ) ^ 2) /
          (2 * (M : ℝ) * (q : ℝ) * (q.totient : ℝ)) -
        (2 / (3 * (q : ℝ) * (q.totient : ℝ)) - 1 / ((M : ℝ) * (q : ℝ) * (q.totient : ℝ))) =
        (3 * (M : ℝ) - 1) / (6 * (M : ℝ) ^ 2 * (q : ℝ) * (q.totient : ℝ)) := by
      field_simp
      ring
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hpos_diff : 0 ≤ (3 * (M : ℝ) - 1) / (6 * (M : ℝ) ^ 2 * (q : ℝ) * (q.totient : ℝ)) := by
      apply div_nonneg (by linarith) (by positivity)
    linarith
  have hpart : ∀ H : ℕ, ∀ f : ℕ → ℕ,
      (∑ a ∈ Finset.Icc 1 H, f a) = ∑ j ∈ Finset.range M, ∑ a ∈ Finset.Ioc (E H j) (E H (j + 1)), f a := by
    intro H f
    have hIcc : Finset.Icc 1 H = Finset.Ioc 0 H := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc]
    have hstep : ∀ k ≤ M,
        (∑ a ∈ Finset.Ioc 0 (E H k), f a) =
          ∑ j ∈ Finset.range k, ∑ a ∈ Finset.Ioc (E H j) (E H (j + 1)), f a := by
      intro k hk
      induction k with
      | zero => simp [E]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hsplit : Finset.Ioc 0 (E H (k + 1)) =
            Finset.Ioc 0 (E H k) ∪ Finset.Ioc (E H k) (E H (k + 1)) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Ioc]
          have hle := hE_mono H k
          constructor
          · intro ⟨h1, h2⟩
            by_cases hx : x ≤ E H k
            · exact Or.inl ⟨h1, hx⟩
            · exact Or.inr ⟨by omega, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hle⟩
            · exact ⟨by omega, h2⟩
        have hdisj : Disjoint (Finset.Ioc 0 (E H k)) (Finset.Ioc (E H k) (E H (k + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ioc] at hx1 hx2
          omega
        rw [hsplit, Finset.sum_union hdisj]
    have hEM : E H M = H := by
      dsimp only [E]
      exact Nat.mul_div_cancel_left H (by omega)
    simpa only [hEM] using hstep M le_rfl
  have hU_ev := (Metric.tendsto_nhds.mp hU_tendsto) (ε / 2) (by linarith)
  have hL_ev := (Metric.tendsto_nhds.mp hL_tendsto) (ε / 2) (by linarith)
  filter_upwards [hU_ev, hL_ev, eventually_ge_atTop 2] with H hUH hLH hH2
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hlogH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  let sliceSum : ℕ → ℕ := fun j =>
    ∑ a ∈ Finset.Ioc (E H j) (E H (j + 1)), if Nat.ModEq q a u then π (2 * (H ^ 2 - a ^ 2)) else 0
  have hF_eq : F H = ∑ j ∈ Finset.range M, (sliceSum j : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 3 := by
    dsimp only [F, sliceSum]
    rw [hpart H, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  have hF_le : F H ≤ U_sum H := by
    rw [hF_eq]
    dsimp only [U_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < M := Finset.mem_range.mp hj
    have hslice_le :
        sliceSum j ≤
        ((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card * π ⌊cHi j * (H : ℝ) ^ 2⌋₊ := by
      dsimp only [sliceSum]
      rw [← Finset.sum_filter]
      calc ∑ a ∈ (Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u), π (2 * (H ^ 2 - a ^ 2))
          ≤ ∑ _a ∈ (Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u), π ⌊cHi j * (H : ℝ) ^ 2⌋₊ := by
            refine Finset.sum_le_sum fun a ha => hπ_mono ?_
            have ha1 : E H j < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
            have ha2 : a ≤ H := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2.trans (by
              have : (j + 1) * H ≤ M * H := Nat.mul_le_mul_right H (by omega)
              exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel_left H (by omega)))
            have hlt : j * H < M * a := by
              have hdiv_lt : j * H < (E H j + 1) * M := by
                dsimp only [E]
                have := Nat.lt_div_mul_add (a := j * H) (b := M) (by omega)
                nlinarith
              nlinarith
            have hle_real : ((j : ℝ) / (M : ℝ)) * (H : ℝ) ≤ (a : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
              have : ((j * H : ℕ) : ℝ) ≤ ((M * a : ℕ) : ℝ) := by exact_mod_cast hlt.le
              push_cast at this
              linarith
            have hsq_le : ((j : ℝ) / (M : ℝ)) ^ 2 * (H : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 := by
              have hnn : 0 ≤ (j : ℝ) / (M : ℝ) * (H : ℝ) := by positivity
              have := mul_self_le_mul_self hnn hle_real
              linarith
            have ha2sq : a ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left ha2 2
            apply Nat.le_floor
            dsimp only [cHi]
            have hcast : ((2 * (H ^ 2 - a ^ 2) : ℕ) : ℝ) = 2 * ((H : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
              rw [Nat.cast_mul, Nat.cast_sub ha2sq]
              push_cast; ring
            rw [hcast]
            nlinarith
        _ = _ := by simp
    have hslice_le_r : (sliceSum j : ℝ) ≤
        (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) *
          (π ⌊cHi j * (H : ℝ) ^ 2⌋₊ : ℝ) := by
      exact_mod_cast hslice_le
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hslice_le_r hlogH) (pow_nonneg hHpos.le 3)
    have hrhs :
        (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) *
          (π ⌊cHi j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 3 =
        ((((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) / (H : ℝ)) *
          ((π ⌊cHi j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 2) := by
      ring
    linarith
  have hL_le : L_sum H ≤ F H := by
    rw [hF_eq]
    dsimp only [L_sum]
    have hsub_range : Finset.range (M - 1) ⊆ Finset.range M :=
      Finset.range_mono (by omega)
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_range
        (fun j _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogH) (pow_nonneg hHpos.le 3)))
    have hjlt : j < M - 1 := Finset.mem_range.mp hj
    have hslice_ge :
        ((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card * π ⌊cLo j * (H : ℝ) ^ 2⌋₊ ≤
        sliceSum j := by
      dsimp only [sliceSum]
      rw [← Finset.sum_filter]
      calc ((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card * π ⌊cLo j * (H : ℝ) ^ 2⌋₊
          = ∑ _a ∈ (Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u), π ⌊cLo j * (H : ℝ) ^ 2⌋₊ := by
            simp
        _ ≤ ∑ a ∈ (Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u), π (2 * (H ^ 2 - a ^ 2)) := by
            refine Finset.sum_le_sum fun a ha => hπ_mono ?_
            have ha2 : a ≤ E H (j + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).2
            have haH : a ≤ H := ha2.trans (by
              have : (j + 1) * H ≤ M * H := Nat.mul_le_mul_right H (by omega)
              exact (Nat.div_le_div_right this).trans_eq (Nat.mul_div_cancel_left H (by omega)))
            have hle_real : (a : ℝ) ≤ (((j : ℝ) + 1) / (M : ℝ)) * (H : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
              have h1 : a * M ≤ (j + 1) * H := (Nat.mul_le_mul_right M ha2).trans (Nat.div_mul_le_self _ _)
              have h1r : ((a * M : ℕ) : ℝ) ≤ (((j + 1) * H : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at h1r
              linarith
            have hsq_le : (a : ℝ) ^ 2 ≤ (((j : ℝ) + 1) / (M : ℝ)) ^ 2 * (H : ℝ) ^ 2 := by
              have := mul_self_le_mul_self (Nat.cast_nonneg a) hle_real
              linarith
            have ha2sq : a ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left haH 2
            have hfloor_le : (⌊cLo j * (H : ℝ) ^ 2⌋₊ : ℝ) ≤ ((2 * (H ^ 2 - a ^ 2) : ℕ) : ℝ) := by
              have hnn : 0 ≤ cLo j * (H : ℝ) ^ 2 := by
                dsimp only [cLo]
                have hlt : ((j : ℝ) + 1) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : j + 1 < M))
                have h0 : 0 ≤ ((j : ℝ) + 1) / (M : ℝ) := by positivity
                exact mul_nonneg (by nlinarith) (sq_nonneg (H : ℝ))
              have hf := Nat.floor_le hnn
              have hcast : ((2 * (H ^ 2 - a ^ 2) : ℕ) : ℝ) = 2 * ((H : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
                rw [Nat.cast_mul, Nat.cast_sub ha2sq]
                push_cast; ring
              rw [hcast]
              dsimp only [cLo] at hf
              nlinarith
            exact_mod_cast hfloor_le
    have hslice_ge_r :
        (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) *
          (π ⌊cLo j * (H : ℝ) ^ 2⌋₊ : ℝ) ≤ (sliceSum j : ℝ) := by
      exact_mod_cast hslice_ge
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hslice_ge_r hlogH) (pow_nonneg hHpos.le 3)
    have hlhs :
        (((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) *
          (π ⌊cLo j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 3 =
        ((((Finset.Ioc (E H j) (E H (j + 1))).filter (fun a => Nat.ModEq q a u)).card : ℝ) / (H : ℝ)) *
          ((π ⌊cLo j * (H : ℝ) ^ 2⌋₊ : ℝ) * Real.log (H : ℝ) / (H : ℝ) ^ 2) := by
      ring
    linarith
  rw [Real.dist_eq, abs_lt] at hUH hLH ⊢
  exact ⟨by linarith, by linarith⟩
