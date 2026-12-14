import Mathlib

namespace AsymCurve

open Polynomial

/-! ### Ramification homomorphism on LaurentSeries ℂ -/

noncomputable def expandL (m : ℕ) (hm : 0 < m) : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  HahnSeries.embDomainRingHom
    { toFun := fun k : ℤ => (m : ℤ) * k
      map_zero' := mul_zero _
      map_add' := fun a b => mul_add _ _ _ }
    (fun a b hab => mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) hab)
    (fun a b => mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < m))

lemma expandL_single (m : ℕ) (hm : 0 < m) (k : ℤ) (c : ℂ) :
    expandL m hm (HahnSeries.single k c) = HahnSeries.single ((m : ℤ) * k) c := by
  exact HahnSeries.embDomain_single

lemma expandL_C (m : ℕ) (hm : 0 < m) (c : ℂ) :
    expandL m hm (HahnSeries.C c) = HahnSeries.C c := by
  exact HahnSeries.embDomainRingHom_C

lemma expandL_injective (m : ℕ) (hm : 0 < m) : Function.Injective (expandL m hm) :=
  (expandL m hm).injective

lemma expandL_one (f : LaurentSeries ℂ) : expandL 1 zero_lt_one f = f := by
  ext k
  change (HahnSeries.embDomain _ f).coeff k = f.coeff k
  have hk : k = (1 : ℤ) * k := (one_mul k).symm
  conv_lhs => rw [hk]
  exact HahnSeries.embDomain_coeff

lemma expandL_comp (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (f : LaurentSeries ℂ) :
    expandL m hm (expandL n hn f) = expandL (m * n) (Nat.mul_pos hm hn) f := by
  ext k
  by_cases hd : ((m * n : ℕ) : ℤ) ∣ k
  · obtain ⟨r, rfl⟩ := hd
    have h1 : (expandL (m * n) (Nat.mul_pos hm hn) f).coeff (((m * n : ℕ) : ℤ) * r) = f.coeff r :=
      HahnSeries.embDomain_coeff
    rw [h1]
    have heq : ((m * n : ℕ) : ℤ) * r = (m : ℤ) * ((n : ℤ) * r) := by push_cast; ring
    rw [heq]
    have h2 : (expandL m hm (expandL n hn f)).coeff ((m : ℤ) * ((n : ℤ) * r)) =
        (expandL n hn f).coeff ((n : ℤ) * r) := HahnSeries.embDomain_coeff
    rw [h2]
    exact HahnSeries.embDomain_coeff
  · have hnot1 : k ∉ Set.range (fun r : ℤ => ((m * n : ℕ) : ℤ) * r) := by
      rintro ⟨r, rfl⟩; exact hd ⟨r, rfl⟩
    have hrhs : (expandL (m * n) (Nat.mul_pos hm hn) f).coeff k = 0 :=
      HahnSeries.embDomain_notin_range hnot1
    rw [hrhs]
    by_cases hdm : (m : ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hdm
      have h2 : (expandL m hm (expandL n hn f)).coeff ((m : ℤ) * q) = (expandL n hn f).coeff q :=
        HahnSeries.embDomain_coeff
      rw [h2]
      have hnot2 : q ∉ Set.range (fun r : ℤ => (n : ℤ) * r) := by
        rintro ⟨r, rfl⟩
        apply hd
        exact ⟨r, by push_cast; ring⟩
      exact HahnSeries.embDomain_notin_range hnot2
    · have hnotm : k ∉ Set.range (fun r : ℤ => (m : ℤ) * r) := by
        rintro ⟨r, rfl⟩; exact hdm ⟨r, rfl⟩
      exact HahnSeries.embDomain_notin_range hnotm

lemma expandL_order (m : ℕ) (hm : 0 < m) {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    (expandL m hm f).order = (m : ℤ) * f.order := by
  have hne : expandL m hm f ≠ 0 := fun h => hf (expandL_injective m hm (by simpa using h))
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    have hc : (expandL m hm f).coeff ((m : ℤ) * f.order) = f.coeff f.order :=
      HahnSeries.embDomain_coeff
    rw [hc]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hf
  · by_contra hlt
    push Not at hlt
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr hne
    set k := (expandL m hm f).order
    have hmem : k ∈ Set.range (fun r : ℤ => (m : ℤ) * r) := by
      by_contra hnot
      exact hc (HahnSeries.embDomain_notin_range hnot)
    obtain ⟨r, hr⟩ := hmem
    dsimp only at hr
    have hcr : f.coeff r ≠ 0 := by
      have h1 : (expandL m hm f).coeff ((m : ℤ) * r) = f.coeff r := HahnSeries.embDomain_coeff
      rw [← h1, hr]; exact hc
    have hle : f.order ≤ r := HahnSeries.order_le_of_coeff_ne_zero hcr
    have hmul : (m : ℤ) * f.order ≤ (m : ℤ) * r :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    rw [hr] at hmul
    omega

lemma expandL_congr {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m = n) (f : LaurentSeries ℂ) :
    expandL m hm f = expandL n hn f := by
  subst h; rfl

lemma expandL_coeff_mul (m : ℕ) (hm : 0 < m) (f : LaurentSeries ℂ) (k : ℤ) :
    (expandL m hm f).coeff ((m : ℤ) * k) = f.coeff k :=
  HahnSeries.embDomain_coeff

/-! ### Lifting PowerSeries to LaurentSeries -/

noncomputable abbrev psToL : PowerSeries ℂ →+* LaurentSeries ℂ :=
  HahnSeries.ofPowerSeries ℤ ℂ

lemma psToL_injective : Function.Injective psToL :=
  HahnSeries.ofPowerSeries_injective

lemma psToL_coeff (p : PowerSeries ℂ) (k : ℤ) :
    (psToL p).coeff k = if 0 ≤ k then PowerSeries.coeff k.toNat p else 0 := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact HahnSeries.ofPowerSeries_apply_coeff p n
  | negSucc n =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    rw [if_neg hneg]
    rw [psToL, HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_notin_range
    rintro ⟨m, hm⟩
    change (m : ℤ) = Int.negSucc n at hm
    omega

lemma exists_ps_of_order_nonneg (f : LaurentSeries ℂ) (hf : f = 0 ∨ 0 ≤ f.order) :
    ∃ p : PowerSeries ℂ, psToL p = f := by
  rcases hf with rfl | hord
  · exact ⟨0, map_zero _⟩
  · refine ⟨PowerSeries.mk fun n => f.coeff (n : ℤ), ?_⟩
    ext k
    rw [psToL_coeff]
    cases k with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        PowerSeries.coeff_mk]
    | negSucc n =>
      have hlt : Int.negSucc n < f.order := lt_of_lt_of_le (Int.negSucc_lt_zero n) hord
      have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
      rw [if_neg hneg]
      exact (HahnSeries.coeff_eq_zero_of_lt_order hlt).symm

lemma psToL_constantCoeff (p : PowerSeries ℂ) :
    PowerSeries.constantCoeff p = (psToL p).coeff 0 := by
  rw [psToL_coeff]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

/-! ### Hensel's Lemma for monic polynomials over PowerSeries ℂ -/

private lemma poly_sum_coeff' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change Polynomial.lcoeff R k (∑ i ∈ s, f i) = _
  exact map_sum (Polynomial.lcoeff R k) f s

private noncomputable def polyAtCoeff (F : Polynomial (PowerSeries ℂ)) (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.monomial j (PowerSeries.coeff n (F.coeff j))

private lemma polyAtCoeff_coeff (F : Polynomial (PowerSeries ℂ)) (n j : ℕ) :
    (polyAtCoeff F n).coeff j = PowerSeries.coeff n (F.coeff j) := by
  unfold polyAtCoeff
  rw [poly_sum_coeff']
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · intro i hi
      have hlt := Finset.mem_range.mp hi
      simp [Polynomial.coeff_monomial, show i ≠ j by omega]

private lemma polyAtCoeff_zero_eq_map (F : Polynomial (PowerSeries ℂ)) :
    polyAtCoeff F 0 = F.map PowerSeries.constantCoeff := by
  ext j
  rw [polyAtCoeff_coeff, Polynomial.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma polyAtCoeff_natDegree_lt_of_monic {F : Polynomial (PowerSeries ℂ)}
    (hmon : F.Monic) {n : ℕ} (hn : 0 < n) :
    (polyAtCoeff F n).natDegree < F.natDegree ∨ polyAtCoeff F n = 0 := by
  by_cases hz : polyAtCoeff F n = 0
  · exact Or.inr hz
  left
  have hle : (polyAtCoeff F n).natDegree ≤ F.natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [polyAtCoeff_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  have htop : (polyAtCoeff F n).coeff F.natDegree = 0 := by
    rw [polyAtCoeff_coeff, Polynomial.coeff_natDegree, hmon.leadingCoeff]
    simp [PowerSeries.coeff_one, hn.ne']
  by_contra hge
  have heq : (polyAtCoeff F n).natDegree = F.natDegree := by omega
  have hne : (polyAtCoeff F n).coeff F.natDegree ≠ 0 := by
    rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hz
  exact hne htop

private lemma degree_lt_of_natDegree_lt_or_zero {p : Polynomial ℂ} {d : ℕ} (hd : 0 < d)
    (h : p.natDegree < d ∨ p = 0) : p.degree < d := by
  rcases h with hlt | rfl
  · by_cases hp : p = 0
    · rw [hp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · rw [Polynomial.degree_eq_natDegree hp]; exact_mod_cast hlt
  · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe d

private lemma coeff_eq_zero_of_degree_lt {p : Polynomial ℂ} {d j : ℕ}
    (h : p.degree < d) (hj : d ≤ j) : p.coeff j = 0 := by
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact lt_of_lt_of_le h (by exact_mod_cast hj)

theorem hensel_powerSeries (F : Polynomial (PowerSeries ℂ)) (hmon : F.Monic)
    (g₀ h₀ : Polynomial ℂ) (hg₀ : g₀.Monic) (hh₀ : h₀.Monic)
    (hd₁ : 0 < g₀.natDegree) (hd₂ : 0 < h₀.natDegree)
    (hcop : IsCoprime g₀ h₀) (hfac : F.map PowerSeries.constantCoeff = g₀ * h₀) :
    ∃ g h : Polynomial (PowerSeries ℂ),
      g.Monic ∧ h.Monic ∧
      g.natDegree = g₀.natDegree ∧ h.natDegree = h₀.natDegree ∧
      F = g * h := by
  classical
  set d₁ := g₀.natDegree
  set d₂ := h₀.natDegree
  have hdF : F.natDegree = d₁ + d₂ := by
    have h1 : (F.map PowerSeries.constantCoeff).natDegree = F.natDegree := by
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hmon.leadingCoeff, map_one]
      exact one_ne_zero
    rw [← h1, hfac, hg₀.natDegree_mul hh₀]
  obtain ⟨u₀, v₀, huv⟩ := hcop
  -- Recursively construct sequences gSeq, hSeq : ℕ → Polynomial ℂ
  -- Step function: given history up to n-1, produce (g_n, h_n)
  let step : (n : ℕ) → ((k : ℕ) → k < n → Polynomial ℂ × Polynomial ℂ) → Polynomial ℂ × Polynomial ℂ :=
    fun n prev =>
      if h0 : n = 0 then (g₀, h₀)
      else
        let r := polyAtCoeff F n -
          ∑ k ∈ (Finset.Ioo 0 n).attach, (prev k.1 (Finset.mem_Ioo.mp k.2).2).1 *
            (prev (n - k.1) (by have := (Finset.mem_Ioo.mp k.2).1; omega)).2
        let hn := (u₀ * r) %ₘ h₀
        let qn := (u₀ * r) /ₘ h₀
        let gn := v₀ * r + qn * g₀
        (gn, hn)
  let seq : ℕ → Polynomial ℂ × Polynomial ℂ := WellFounded.fix Nat.lt_wfRel.wf step
  have hseq_eq : ∀ n, seq n = step n (fun k _ => seq k) := fun n => WellFounded.fix_eq _ _ n
  have hseq0 : seq 0 = (g₀, h₀) := by rw [hseq_eq 0]; simp [step]
  have hseq_succ : ∀ n, 0 < n →
      let r := polyAtCoeff F n - ∑ k ∈ Finset.Ioo 0 n, (seq k).1 * (seq (n - k)).2
      (seq n).2 = (u₀ * r) %ₘ h₀ ∧ (seq n).1 = v₀ * r + ((u₀ * r) /ₘ h₀) * g₀ := by
    intro n hn
    have h1 := hseq_eq n
    simp only [step, hn.ne', ↓reduceDIte] at h1
    have hsum : ∑ k ∈ (Finset.Ioo 0 n).attach, (seq k.1).1 * (seq (n - k.1)).2 =
        ∑ k ∈ Finset.Ioo 0 n, (seq k).1 * (seq (n - k)).2 :=
      Finset.sum_attach (Finset.Ioo 0 n) (fun k => (seq k).1 * (seq (n - k)).2)
    rw [hsum] at h1
    exact ⟨congrArg Prod.snd h1, congrArg Prod.fst h1⟩
  have hspec : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (seq k).1 * (seq (n - k)).2 = polyAtCoeff F n) ∧
      (0 < n → (seq n).1.degree < d₁ ∧ (seq n).2.degree < d₂) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h0 : n = 0
      · subst h0
        refine ⟨?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
        simp [hseq0, polyAtCoeff_zero_eq_map, hfac]
      · have hn : 0 < n := Nat.pos_of_ne_zero h0
        obtain ⟨hhn, hgn⟩ := hseq_succ n hn
        set r := polyAtCoeff F n - ∑ k ∈ Finset.Ioo 0 n, (seq k).1 * (seq (n - k)).2
        have hbez : g₀ * (seq n).2 + (seq n).1 * h₀ = r := by
          rw [hhn, hgn]
          have hdiv := Polynomial.modByMonic_add_div (u₀ * r) h₀
          calc g₀ * ((u₀ * r) %ₘ h₀) + (v₀ * r + (u₀ * r) /ₘ h₀ * g₀) * h₀
              = g₀ * ((u₀ * r) %ₘ h₀ + h₀ * ((u₀ * r) /ₘ h₀)) + h₀ * v₀ * r := by ring
            _ = g₀ * (u₀ * r) + h₀ * v₀ * r := by rw [hdiv]
            _ = (u₀ * g₀ + v₀ * h₀) * r := by ring
            _ = 1 * r := by rw [huv]
            _ = r := one_mul r
        have hsum_split : ∑ k ∈ Finset.range (n + 1), (seq k).1 * (seq (n - k)).2 =
            g₀ * (seq n).2 + (seq n).1 * h₀ +
              ∑ k ∈ Finset.Ioo 0 n, (seq k).1 * (seq (n - k)).2 := by
          have hU : Finset.range (n + 1) = insert 0 (insert n (Finset.Ioo 0 n)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
          have h0not : (0 : ℕ) ∉ insert n (Finset.Ioo 0 n) := by
            simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
          have hnnot : n ∉ Finset.Ioo 0 n := by simp
          rw [hU, Finset.sum_insert h0not, Finset.sum_insert hnnot]
          simp [hseq0]; ring
        have hsum_eq : ∑ k ∈ Finset.range (n + 1), (seq k).1 * (seq (n - k)).2 = polyAtCoeff F n := by
          rw [hsum_split, hbez]; simp [r]
        have hdeg_r : r.degree < (d₁ + d₂ : ℕ) := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · have hFlt := polyAtCoeff_natDegree_lt_of_monic hmon hn
            rw [hdF] at hFlt
            exact degree_lt_of_natDegree_lt_or_zero (by omega) hFlt
          · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
            refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (d₁ + d₂))).mpr fun k hk => ?_
            obtain ⟨hk0, hkn⟩ := Finset.mem_Ioo.mp hk
            have hd1k := ((ih k hkn).2 hk0).1
            have hd2k := ((ih (n - k) (by omega)).2 (by omega)).2
            refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
            cases ha : (seq k).1.degree with
            | bot => simp
            | coe a =>
              cases hb : (seq (n - k)).2.degree with
              | bot => simp
              | coe b =>
                rw [ha] at hd1k
                rw [hb] at hd2k
                have ha' : a < d₁ := WithBot.coe_lt_coe.mp hd1k
                have hb' : b < d₂ := WithBot.coe_lt_coe.mp hd2k
                change ((a + b : ℕ) : WithBot ℕ) < ((d₁ + d₂ : ℕ) : WithBot ℕ)
                exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add ha' hb')
        have hdeg_hn : (seq n).2.degree < d₂ := by
          rw [hhn]
          have hlt := Polynomial.degree_modByMonic_lt (u₀ * r) hh₀
          rwa [Polynomial.degree_eq_natDegree hh₀.ne_zero] at hlt
        have hdeg_gn : (seq n).1.degree < d₁ := by
          have hprod : ((seq n).1 * h₀).degree < (d₁ + d₂ : ℕ) := by
            have heq : (seq n).1 * h₀ = r - g₀ * (seq n).2 := eq_sub_of_add_eq' hbez
            rw [heq]
            refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_r ?_)
            refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
            rw [Polynomial.degree_eq_natDegree hg₀.ne_zero]
            have hadd : (d₁ : WithBot ℕ) + (seq n).2.degree < (d₁ : WithBot ℕ) + (d₂ : WithBot ℕ) :=
              WithBot.add_lt_add_left (WithBot.coe_ne_bot) hdeg_hn
            simpa [Nat.cast_add] using hadd
          by_cases hgn0 : (seq n).1 = 0
          · rw [hgn0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d₁
          · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hgn0,
              Polynomial.degree_eq_natDegree hh₀.ne_zero] at hprod
            have hlt : (seq n).1.natDegree + d₂ < d₁ + d₂ := by exact_mod_cast hprod
            rw [Polynomial.degree_eq_natDegree hgn0]
            exact_mod_cast (by omega : (seq n).1.natDegree < d₁)
        exact ⟨hsum_eq, fun _ => ⟨hdeg_gn, hdeg_hn⟩⟩
  -- Assemble g, h : Polynomial (PowerSeries ℂ)
  let g : Polynomial (PowerSeries ℂ) :=
    ∑ j ∈ Finset.range (d₁ + 1), Polynomial.monomial j (PowerSeries.mk fun n => (seq n).1.coeff j)
  let h : Polynomial (PowerSeries ℂ) :=
    ∑ j ∈ Finset.range (d₂ + 1), Polynomial.monomial j (PowerSeries.mk fun n => (seq n).2.coeff j)
  have hg_coeff : ∀ j n, PowerSeries.coeff n (g.coeff j) = (seq n).1.coeff j := by
    intro j n
    unfold g
    rw [poly_sum_coeff']
    by_cases hj : j ≤ d₁
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]
        by_cases hn : n = 0
        · subst hn; rw [hseq0]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (show g₀.natDegree < j by change d₁ < j; omega)).symm
        · exact (coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).1 (by omega)).symm
      · intro i hi; simp [Polynomial.coeff_monomial, show i ≠ j by have := Finset.mem_range.mp hi; omega]
  have hh_coeff : ∀ j n, PowerSeries.coeff n (h.coeff j) = (seq n).2.coeff j := by
    intro j n
    unfold h
    rw [poly_sum_coeff']
    by_cases hj : j ≤ d₂
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · rw [Finset.sum_eq_zero]
      · rw [map_zero]
        by_cases hn : n = 0
        · subst hn; rw [hseq0]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt (show h₀.natDegree < j by change d₂ < j; omega)).symm
        · exact (coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).2 (by omega)).symm
      · intro i hi; simp [Polynomial.coeff_monomial, show i ≠ j by have := Finset.mem_range.mp hi; omega]
  have hg_top : g.coeff d₁ = 1 := by
    ext n
    rw [hg_coeff, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, hseq0]; exact hg₀.leadingCoeff
    · rw [if_neg hn]
      exact coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).1 le_rfl
  have hh_top : h.coeff d₂ = 1 := by
    ext n
    rw [hh_coeff, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; rw [if_pos rfl, hseq0]; exact hh₀.leadingCoeff
    · rw [if_neg hn]
      exact coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).2 le_rfl
  have hg_deg : g.natDegree = d₁ := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      ext n; rw [hg_coeff, map_zero]
      by_cases hn : n = 0
      · subst hn; rw [hseq0]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
      · exact coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).1 (le_of_lt hj)
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hg_top]; exact one_ne_zero)
  have hh_deg : h.natDegree = d₂ := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      ext n; rw [hh_coeff, map_zero]
      by_cases hn : n = 0
      · subst hn; rw [hseq0]; exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
      · exact coeff_eq_zero_of_degree_lt ((hspec n).2 (Nat.pos_of_ne_zero hn)).2 (le_of_lt hj)
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hh_top]; exact one_ne_zero)
  have hmul : F = g * h := by
    ext j n
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => g.coeff a * h.coeff b) j, map_sum]
    have hterm : ∀ i ∈ Finset.range (j + 1),
        PowerSeries.coeff n (g.coeff i * h.coeff (j - i)) =
        ∑ k ∈ Finset.range (n + 1), (seq k).1.coeff i * (seq (n - k)).2.coeff (j - i) := by
      intro i _
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (g.coeff i) * PowerSeries.coeff b (h.coeff (j - i))) n]
      apply Finset.sum_congr rfl
      intro k _
      rw [hg_coeff, hh_coeff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.range (j + 1), (seq k).1.coeff i * (seq (n - k)).2.coeff (j - i) =
        ((seq k).1 * (seq (n - k)).2).coeff j := fun k _ => by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (seq k).1.coeff a * (seq (n - k)).2.coeff b) j]
    rw [Finset.sum_congr rfl hinner, ← poly_sum_coeff', (hspec n).1, polyAtCoeff_coeff]
  exact ⟨g, h, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_top],
    by rw [Polynomial.Monic, Polynomial.leadingCoeff, hh_deg, hh_top], hg_deg, hh_deg, hmul⟩

/-! ### Formal Newton-Puiseux Splitting Theorem in LaurentSeries ℂ -/

private lemma splits_multiset_prod {R : Type*} [Field R] (s : Multiset (Polynomial R))
    (hs : ∀ p ∈ s, p.Splits) : s.prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simpa using Polynomial.Splits.C (1 : R)
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul (ih fun p hp => hs p (Multiset.mem_cons_of_mem hp))

private lemma splits_of_scale {Φ : Polynomial (LaurentSeries ℂ)} (c : LaurentSeries ℂ) (hc : c ≠ 0)
    (hsp : (Polynomial.C (c⁻¹ ^ Φ.natDegree) * Φ.comp (Polynomial.C c * Polynomial.X)).Splits) :
    Φ.Splits := by
  have h0 : c⁻¹ ^ Φ.natDegree ≠ 0 := pow_ne_zero _ (inv_ne_zero hc)
  have hsp1 : (Φ.comp (Polynomial.C c * Polynomial.X)).Splits := by
    have h1 := hsp.mul (Polynomial.Splits.C (c ^ Φ.natDegree))
    have heq : Polynomial.C (c⁻¹ ^ Φ.natDegree) * Φ.comp (Polynomial.C c * Polynomial.X) *
        Polynomial.C (c ^ Φ.natDegree) = Φ.comp (Polynomial.C c * Polynomial.X) := by
      rw [mul_comm _ (Polynomial.C (c ^ Φ.natDegree)), ← mul_assoc, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ hc, one_pow, map_one, one_mul]
    rwa [heq] at h1
  -- Undo linear substitution Y = c * Z -> Z = c⁻¹ * Y
  have hcomp : Φ = (Φ.comp (Polynomial.C c * Polynomial.X)).comp (Polynomial.C c⁻¹ * Polynomial.X) := by
    rw [Polynomial.comp_assoc]
    have : (Polynomial.C c * Polynomial.X).comp (Polynomial.C c⁻¹ * Polynomial.X) = Polynomial.X := by
      simp [Polynomial.mul_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc]
    rw [this, Polynomial.comp_X]
  rw [hcomp]
  -- If Q splits, then Q.comp (C a * X) splits!
  have hlin : ∀ (Q : Polynomial (LaurentSeries ℂ)) (a : LaurentSeries ℂ), a ≠ 0 →
      Q.Splits → (Q.comp (Polynomial.C a * Polynomial.X)).Splits := by
    intro Q a ha hQ
    rw [hQ.eq_prod_roots]
    rw [Polynomial.mul_comp, Polynomial.C_comp]
    apply (Polynomial.Splits.C _).mul
    rw [Polynomial.multiset_prod_comp]
    apply splits_multiset_prod
    intro p hp
    rw [Multiset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [Multiset.mem_map] at hq
    obtain ⟨r, _, rfl⟩ := hq
    have hlin2 : (Polynomial.X - Polynomial.C r).comp (Polynomial.C a * Polynomial.X) =
        Polynomial.C a * (Polynomial.X - Polynomial.C (a⁻¹ * r)) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hC : Polynomial.C a * Polynomial.C (a⁻¹ * r) = Polynomial.C r := by
        rw [← map_mul, mul_inv_cancel_left₀ ha]
      linear_combination hC
    rw [hlin2]
    exact (Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)
  exact hlin _ c⁻¹ (inv_ne_zero hc) hsp1

private lemma splits_of_shift {Φ : Polynomial (LaurentSeries ℂ)} (a : LaurentSeries ℂ)
    (hsp : (Φ.comp (Polynomial.X - Polynomial.C a)).Splits) : Φ.Splits := by
  have hcomp : Φ = (Φ.comp (Polynomial.X - Polynomial.C a)).comp (Polynomial.X + Polynomial.C a) := by
    rw [Polynomial.comp_assoc]; simp
  rw [hcomp]
  rw [hsp.eq_prod_roots]
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  apply (Polynomial.Splits.C _).mul
  rw [Polynomial.multiset_prod_comp]
  apply splits_multiset_prod
  intro p hp
  rw [Multiset.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [Multiset.mem_map] at hq
  obtain ⟨r, _, rfl⟩ := hq
  have : (Polynomial.X - Polynomial.C r).comp (Polynomial.X + Polynomial.C a) =
      Polynomial.X - Polynomial.C (r - a) := by
    simp [map_sub]; ring
  rw [this]
  exact Polynomial.Splits.X_sub_C _

private lemma tschirnhaus_shift_coeff {Φ : Polynomial (LaurentSeries ℂ)} (hmon : Φ.Monic)
    {d : ℕ} (hd : Φ.natDegree = d) (hd2 : 2 ≤ d) :
    let shift : LaurentSeries ℂ := Φ.coeff (d - 1) / (d : LaurentSeries ℂ)
    let Ψ : Polynomial (LaurentSeries ℂ) := Φ.comp (Polynomial.X - Polynomial.C shift)
    Ψ.Monic ∧ Ψ.natDegree = d ∧ Ψ.coeff (d - 1) = 0 := by
  intro shift Ψ
  have hΨ_mon : Ψ.Monic := hmon.comp (Polynomial.monic_X_sub_C shift) (by simp)
  have hΨ_deg : Ψ.natDegree = d := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, hd]
  refine ⟨hΨ_mon, hΨ_deg, ?_⟩
  have hterm : ∀ k ∈ Finset.range (d + 1),
      ((Polynomial.C (Φ.coeff k)) * (Polynomial.X - Polynomial.C shift) ^ k).coeff (d - 1) =
      if k = d then -(d : LaurentSeries ℂ) * shift
      else if k = d - 1 then Φ.coeff (d - 1) else 0 := by
    intro k hk
    have hkle : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul]
    by_cases hkd : k = d
    · subst hkd
      rw [if_pos rfl, ← hd, hmon.coeff_natDegree, one_mul]
      have hpow : ((Polynomial.X - Polynomial.C shift) ^ Φ.natDegree).coeff (Φ.natDegree - 1) =
          -(Φ.natDegree : LaurentSeries ℂ) * shift := by
        have hpos : 0 < Φ.natDegree := by omega
        clear hΨ_mon hΨ_deg
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm, Nat.succ_sub_one]
        clear hm
        induction m with
        | zero =>
          rw [pow_one, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
          push_cast; ring
        | succ r ihr =>
          have hstep : (Polynomial.X - Polynomial.C shift) ^ (r + 1).succ =
              (Polynomial.X - Polynomial.C shift) ^ (r + 1) * Polynomial.X -
              (Polynomial.X - Polynomial.C shift) ^ (r + 1) * Polynomial.C shift := by
            rw [pow_succ]; ring
          rw [hstep, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
          have hmonr : ((Polynomial.X - Polynomial.C shift) ^ (r + 1)).Monic :=
            (Polynomial.monic_X_sub_C _).pow _
          have hdegr : ((Polynomial.X - Polynomial.C shift) ^ (r + 1)).natDegree = r + 1 := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
          have hleadr : ((Polynomial.X - Polynomial.C shift) ^ (r + 1)).coeff (r + 1) = 1 := by
            simpa [hdegr] using hmonr.coeff_natDegree
          rw [ihr, hleadr]; push_cast; ring
      rw [hpow, hd]
    · rw [if_neg hkd]
      by_cases hkd1 : k = d - 1
      · subst hkd1
        rw [if_pos rfl]
        have hmonk : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).Monic :=
          (Polynomial.monic_X_sub_C _).pow _
        have hdegk : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).natDegree = d - 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hleadk : ((Polynomial.X - Polynomial.C shift) ^ (d - 1)).coeff (d - 1) = 1 := by
          simpa [hdegk] using hmonk.coeff_natDegree
        rw [hleadk, mul_one]
      · rw [if_neg hkd1]
        have hdegk : ((Polynomial.X - Polynomial.C shift) ^ k).natDegree = k := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hlt : ((Polynomial.X - Polynomial.C shift) ^ k).natDegree < d - 1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  have hΨ_sum : Ψ = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (Φ.coeff k) * (Polynomial.X - Polynomial.C shift) ^ k := by
    unfold Ψ
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    rw [Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (hd ▸ Polynomial.le_natDegree_of_mem_supp k hk)))
      (fun k _ hk => by rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul])]
  rw [hΨ_sum, poly_sum_coeff', Finset.sum_congr rfl hterm]
  rw [Finset.sum_range_succ, if_pos rfl]
  have hprev : ∑ k ∈ Finset.range d,
      (if k = d then -(d : LaurentSeries ℂ) * shift else if k = d - 1 then Φ.coeff (d - 1) else 0) =
      Φ.coeff (d - 1) := by
    rw [Finset.sum_eq_single (d - 1)]
    · rw [if_neg (by omega), if_pos rfl]
    · intro k hk hne
      rw [if_neg (by have := Finset.mem_range.mp hk; omega), if_neg hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hprev]
  have hdne : (d : LaurentSeries ℂ) ≠ 0 := by
    intro h0
    have hcoeff0 := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) h0
    have hnat0 : ∀ n : ℕ, ((n : LaurentSeries ℂ).coeff 0) = (n : ℂ) := fun n => by
      induction n with
      | zero => simp
      | succ k ihk => simp [ihk]
    rw [hnat0 d, HahnSeries.coeff_zero] at hcoeff0
    exact (by omega : d ≠ 0) (Nat.cast_eq_zero.mp hcoeff0)
  simp only [shift]
  field_simp
  ring

theorem formal_puiseux_splits (Φ : Polynomial (LaurentSeries ℂ)) (hmon : Φ.Monic) :
    ∃ (m : ℕ) (hm : 0 < m), (Φ.map (expandL m hm)).Splits := by
  classical
  generalize hd : Φ.natDegree = d
  induction d using Nat.strong_induction_on generalizing Φ with
  | ind d ih =>
    by_cases hd1 : d ≤ 1
    · refine ⟨1, zero_lt_one, ?_⟩
      have heq : Φ.map (expandL 1 zero_lt_one) = Φ := by
        ext k; rw [Polynomial.coeff_map, expandL_one]
      rw [heq]
      exact Polynomial.Splits.of_natDegree_le_one (by omega)
    have hd2 : 2 ≤ d := by omega
    -- Step 1: Tschirnhaus shift to kill coeff (d - 1)
    let shift : LaurentSeries ℂ := Φ.coeff (d - 1) / (d : LaurentSeries ℂ)
    let Ψ : Polynomial (LaurentSeries ℂ) := Φ.comp (Polynomial.X - Polynomial.C shift)
    obtain ⟨hΨ_mon, hΨ_deg, hΨ_sub1⟩ := tschirnhaus_shift_coeff hmon hd hd2
    -- Step 2: Check if all lower coefficients of Ψ are zero
    set S := (Finset.range d).filter (fun j => Ψ.coeff j ≠ 0)
    by_cases hS : S = ∅
    · refine ⟨1, zero_lt_one, ?_⟩
      have heq : Φ.map (expandL 1 zero_lt_one) = Φ := by
        ext k; rw [Polynomial.coeff_map, expandL_one]
      rw [heq]
      apply splits_of_shift shift
      have hΨ_X : Ψ = Polynomial.X ^ d := by
        apply Polynomial.ext
        intro j
        rw [Polynomial.coeff_X_pow]
        by_cases hjd : j = d
        · rw [if_pos hjd, hjd, ← hΨ_deg, hΨ_mon.coeff_natDegree]
        · rw [if_neg hjd]
          by_cases hlt : j < d
          · by_contra hne
            have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩
            rw [hS] at this; exact Finset.notMem_empty j this
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hΨ_deg]; omega)
      change Ψ.Splits
      rw [hΨ_X]
      exact (Polynomial.Splits.X).pow d
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    -- Step 3: Minimum Newton slope μ = min_{j ∈ S} order(Ψ.coeff j) / (d - j)
    let slope : ℕ → ℚ := fun j => ((Ψ.coeff j).order : ℚ) / ((d - j : ℕ) : ℚ)
    obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S slope hSne
    have hj₀_lt : j₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hj₀S).1
    have hj₀_ne : Ψ.coeff j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    set μ : ℚ := slope j₀
    set q : ℕ := μ.den
    have hq : 0 < q := μ.den_pos
    set p : ℤ := μ.num
    have hμ_eq : μ = (p : ℚ) / (q : ℚ) := (Rat.num_div_den μ).symm
    -- Step 4: Ramify by q and rescale by t^p to get monic polynomial over PowerSeries ℂ
    let Ψq := Ψ.map (expandL q hq)
    let tp : LaurentSeries ℂ := HahnSeries.single p 1
    have htp_ne : tp ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    let Θ := Polynomial.C (tp⁻¹ ^ d) * Ψq.comp (Polynomial.C tp * Polynomial.X)
    have hΘ_coeff : ∀ j : ℕ, Θ.coeff j =
        HahnSeries.single (p * ((j : ℤ) - (d : ℤ))) 1 * expandL q hq (Ψ.coeff j) := by
      intro j
      have hCtp_pow : ∀ k : ℕ, (Polynomial.C tp * Polynomial.X) ^ k = Polynomial.C (tp ^ k) * Polynomial.X ^ k := by
        intro k; induction k with
        | zero => simp
        | succ m ihm => rw [pow_succ, pow_succ, pow_succ, ihm, map_mul]; ring
      have hcomp_coeff : (Ψq.comp (Polynomial.C tp * Polynomial.X)).coeff j =
          Ψq.coeff j * tp ^ j := by
        rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, poly_sum_coeff']
        by_cases hj : j ∈ Ψq.support
        · rw [Finset.sum_eq_single j]
          · rw [hCtp_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
          · intro k _ hkj
            rw [hCtp_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (Ne.symm hkj), mul_zero]
          · intro hnot; exact absurd hj hnot
        · rw [Polynomial.notMem_support_iff.mp hj, zero_mul]
          apply Finset.sum_eq_zero
          intro k hk
          have hkj : k ≠ j := fun h => hj (h ▸ hk)
          rw [hCtp_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (Ne.symm hkj), mul_zero]
      rw [Polynomial.coeff_C_mul, hcomp_coeff]
      have hΨq_j : Ψq.coeff j = expandL q hq (Ψ.coeff j) := Polynomial.coeff_map _ _
      rw [hΨq_j]
      have htp_inv : tp⁻¹ = HahnSeries.single (-p) 1 := by
        symm
        apply eq_inv_of_mul_eq_one_left
        simp [tp, HahnSeries.single_mul_single]
      have htp_pow : ∀ k : ℕ, tp ^ k = HahnSeries.single (k * p) 1 := by
        intro k; induction k with
        | zero => simp [HahnSeries.single_zero_one]
        | succ m ihm =>
          rw [pow_succ, ihm, HahnSeries.single_mul_single]
          congr 1; push_cast; ring; simp
      have htpi_pow : tp⁻¹ ^ d = HahnSeries.single (-(d : ℤ) * p) 1 := by
        rw [htp_inv]
        have : ∀ k : ℕ, (HahnSeries.single (-p) (1 : ℂ)) ^ k = HahnSeries.single (-(k : ℤ) * p) 1 := by
          intro k; induction k with
          | zero => simp [HahnSeries.single_zero_one]
          | succ m ihm =>
            rw [pow_succ, ihm, HahnSeries.single_mul_single]
            congr 1; push_cast; ring; simp
        exact this d
      rw [htpi_pow, htp_pow]
      calc HahnSeries.single (-(d : ℤ) * p) 1 * (expandL q hq (Ψ.coeff j) * HahnSeries.single (j * p) 1)
          = (HahnSeries.single (-(d : ℤ) * p) 1 * HahnSeries.single (j * p) 1) *
              expandL q hq (Ψ.coeff j) := by ring
        _ = HahnSeries.single (p * ((j : ℤ) - (d : ℤ))) 1 * expandL q hq (Ψ.coeff j) := by
            rw [HahnSeries.single_mul_single, one_mul]; congr 2; ring
    have hΘ_ord_nonneg : ∀ j : ℕ, Θ.coeff j = 0 ∨ 0 ≤ (Θ.coeff j).order := by
      intro j
      by_cases hjd : j = d
      · right
        rw [hjd, hΘ_coeff, sub_self, mul_zero, HahnSeries.single_zero_one, one_mul,
          ← hΨ_deg, hΨ_mon.coeff_natDegree, map_one]
        simp
      by_cases hjgt : d < j
      · left
        rw [hΘ_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hΨ_deg]; omega),
          map_zero, mul_zero]
      have hjlt : j < d := by omega
      by_cases hj0 : Ψ.coeff j = 0
      · left; rw [hΘ_coeff, hj0, map_zero, mul_zero]
      right
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, hj0⟩
      have hmin : μ ≤ slope j := hj₀_min j hjS
      have hdj_pos : (0 : ℚ) < ((d - j : ℕ) : ℚ) := by exact_mod_cast (show 0 < d - j by omega)
      have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
      have hineq : p * ((d - j : ℕ) : ℤ) ≤ (q : ℤ) * (Ψ.coeff j).order := by
        have h1 : (p : ℚ) / (q : ℚ) ≤ ((Ψ.coeff j).order : ℚ) / ((d - j : ℕ) : ℚ) := by
          rwa [← hμ_eq]
        rw [div_le_div_iff₀ hq_pos hdj_pos] at h1
        rw [mul_comm (q : ℤ)]
        exact_mod_cast h1
      have hne_exp : expandL q hq (Ψ.coeff j) ≠ 0 :=
        fun h => hj0 (expandL_injective q hq (by simpa using h))
      rw [hΘ_coeff, HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hne_exp,
        HahnSeries.order_single one_ne_zero, expandL_order q hq hj0]
      have hcast : ((d - j : ℕ) : ℤ) = (d : ℤ) - (j : ℤ) := by omega
      rw [hcast] at hineq
      linarith
    -- Lift Θ to Θ_ps : Polynomial (PowerSeries ℂ)
    choose psCoeff hpsCoeff using fun j => exists_ps_of_order_nonneg (Θ.coeff j) (hΘ_ord_nonneg j)
    let Θps : Polynomial (PowerSeries ℂ) := ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (psCoeff j)
    have hΘps_map : Θps.map psToL = Θ := by
      ext j
      rw [Polynomial.coeff_map]
      unfold Θps
      rw [poly_sum_coeff']
      by_cases hj : j ≤ d
      · rw [Finset.sum_eq_single j]
        · simp [hpsCoeff j]
        · intro i _ hij; simp [Polynomial.coeff_monomial, hij]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
      · rw [Finset.sum_eq_zero, map_zero]
        · rw [hΘ_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hΨ_deg]; omega),
            map_zero, mul_zero]
        · intro i hi; simp [Polynomial.coeff_monomial, show i ≠ j by have := Finset.mem_range.mp hi; omega]
    have hΘps_deg : Θps.natDegree = d := by
      have htop : Θ.coeff d = 1 := by
        rw [hΘ_coeff, sub_self, mul_zero, HahnSeries.single_zero_one, one_mul,
          ← hΨ_deg, hΨ_mon.coeff_natDegree, map_one]
      have hps_top : psCoeff d = 1 := psToL_injective (by rw [hpsCoeff d, htop, map_one])
      apply le_antisymm
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      · apply Polynomial.le_natDegree_of_ne_zero
        have : Θps.coeff d = psCoeff d := by
          unfold Θps; rw [poly_sum_coeff', Finset.sum_eq_single d]
          · simp
          · intro i _ hid; simp [Polynomial.coeff_monomial, hid]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
        rw [this, hps_top]; exact one_ne_zero
    have hΘps_mon : Θps.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hΘps_deg]
      have : Θps.coeff d = psCoeff d := by
        unfold Θps; rw [poly_sum_coeff', Finset.sum_eq_single d]
        · simp
        · intro i _ hid; simp [Polynomial.coeff_monomial, hid]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
      rw [this]
      apply psToL_injective
      rw [hpsCoeff d, map_one, hΘ_coeff, sub_self, mul_zero, HahnSeries.single_zero_one, one_mul,
        ← hΨ_deg, hΨ_mon.coeff_natDegree, map_one]
    -- Step 5: Inspect Θ₀ = Θps.map constantCoeff ∈ ℂ[Z]
    let Θ₀ : Polynomial ℂ := Θps.map PowerSeries.constantCoeff
    have hΘ₀_mon : Θ₀.Monic := hΘps_mon.map _
    have hΘ₀_deg : Θ₀.natDegree = d := by
      have h1 : Θ₀.natDegree = Θps.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hΘps_mon.leadingCoeff, map_one]
        exact one_ne_zero
      rw [h1, hΘps_deg]
    have hΘ₀_sub1 : Θ₀.coeff (d - 1) = 0 := by
      rw [Polynomial.coeff_map, psToL_constantCoeff, ← Polynomial.coeff_map, hΘps_map, hΘ_coeff,
        hΨ_sub1, map_zero, mul_zero, HahnSeries.coeff_zero]
    have hΘ₀_j₀ : Θ₀.coeff j₀ ≠ 0 := by
      rw [Polynomial.coeff_map, psToL_constantCoeff, ← Polynomial.coeff_map, hΘps_map, hΘ_coeff]
      have hne_exp : expandL q hq (Ψ.coeff j₀) ≠ 0 :=
        fun h => hj₀_ne (expandL_injective q hq (by simpa using h))
      have hdj₀_pos : (0 : ℚ) < ((d - j₀ : ℕ) : ℚ) := by exact_mod_cast (show 0 < d - j₀ by omega)
      have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
      have heq_ord : p * ((d - j₀ : ℕ) : ℤ) = (q : ℤ) * (Ψ.coeff j₀).order := by
        have h1 : (p : ℚ) / (q : ℚ) = ((Ψ.coeff j₀).order : ℚ) / ((d - j₀ : ℕ) : ℚ) := hμ_eq.symm
        rw [div_eq_div_iff hq_pos.ne' hdj₀_pos.ne'] at h1
        rw [mul_comm (q : ℤ)]
        exact_mod_cast h1
      have hcast : ((d - j₀ : ℕ) : ℤ) = (d : ℤ) - (j₀ : ℤ) := by omega
      rw [hcast] at heq_ord
      have hord0 : (HahnSeries.single (p * ((j₀ : ℤ) - (d : ℤ))) 1 * expandL q hq (Ψ.coeff j₀)).order = 0 := by
        rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hne_exp,
          HahnSeries.order_single one_ne_zero, expandL_order q hq hj₀_ne]
        linarith
      have hc := HahnSeries.coeff_order_eq_zero.not.mpr
        (mul_ne_zero (HahnSeries.single_ne_zero (a := p * ((j₀ : ℤ) - (d : ℤ))) (one_ne_zero : (1 : ℂ) ≠ 0)) hne_exp)
      rwa [hord0] at hc
    -- Step 6: Split Θ₀ into two coprime non-constant monic factors g₀ * h₀
    have hsp₀ : Θ₀.Splits := IsAlgClosed.splits Θ₀
    have hroots_card : Θ₀.roots.card = d := by rw [← hΘ₀_deg, hsp₀.natDegree_eq_card_roots]
    have hroots_ne : Θ₀.roots ≠ 0 := fun h => by rw [h, Multiset.card_zero] at hroots_card; omega
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hnot_all_α : ∃ β ∈ Θ₀.roots, β ≠ α := by
      by_contra hall
      push Not at hall
      have hrep : Θ₀.roots = Multiset.replicate d α :=
        Multiset.eq_replicate.mpr ⟨hroots_card, hall⟩
      have hΘ₀_eq : Θ₀ = (Polynomial.X - Polynomial.C α) ^ d := by
        rw [hsp₀.eq_prod_roots, hΘ₀_mon.leadingCoeff, map_one, one_mul,
          hrep, Multiset.map_replicate, Multiset.prod_replicate]
      have hα0 : α = 0 := by
        have hsub1 : ((Polynomial.X - Polynomial.C α) ^ d).coeff (d - 1) = -(d : ℂ) * α := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          rw [hm, Nat.succ_sub_one]
          clear hm
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
            have hmonr : ((Polynomial.X - Polynomial.C α) ^ (r + 1)).Monic :=
              (Polynomial.monic_X_sub_C _).pow _
            have hdegr : ((Polynomial.X - Polynomial.C α) ^ (r + 1)).natDegree = r + 1 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
            have hleadr : ((Polynomial.X - Polynomial.C α) ^ (r + 1)).coeff (r + 1) = 1 := by
              simpa [hdegr] using hmonr.coeff_natDegree
            rw [ihr, hleadr]; push_cast; ring
        rw [hΘ₀_eq, hsub1] at hΘ₀_sub1
        have hdne : -(d : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
        exact (mul_eq_zero.mp hΘ₀_sub1).resolve_left hdne
      rw [hα0, map_zero, sub_zero] at hΘ₀_eq
      rw [hΘ₀_eq, Polynomial.coeff_X_pow, if_neg hj₀_lt.ne] at hΘ₀_j₀
      exact hΘ₀_j₀ rfl
    obtain ⟨β, hβ, hβα⟩ := hnot_all_α
    let r₁ := Θ₀.roots.filter (· = α)
    let r₂ := Θ₀.roots.filter (· ≠ α)
    let g₀ : Polynomial ℂ := (r₁.map fun r => Polynomial.X - Polynomial.C r).prod
    let h₀ : Polynomial ℂ := (r₂.map fun r => Polynomial.X - Polynomial.C r).prod
    have hg₀_mon : g₀.Monic := Polynomial.monic_multiset_prod_of_monic r₁ _ (fun r _ =>
      Polynomial.monic_X_sub_C r)
    have hh₀_mon : h₀.Monic := Polynomial.monic_multiset_prod_of_monic r₂ _ (fun r _ =>
      Polynomial.monic_X_sub_C r)
    have hg₀_deg : g₀.natDegree = r₁.card := by
      have : ∀ s : Multiset ℂ, ((s.map fun r => Polynomial.X - Polynomial.C r).prod).natDegree = s.card := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have hms : ((s.map fun r => Polynomial.X - Polynomial.C r).prod).Monic :=
            Polynomial.monic_multiset_prod_of_monic s _ (fun r _ => Polynomial.monic_X_sub_C r)
          rw [(Polynomial.monic_X_sub_C a).natDegree_mul hms, Polynomial.natDegree_X_sub_C, ih]; omega
      exact this r₁
    have hh₀_deg : h₀.natDegree = r₂.card := by
      have : ∀ s : Multiset ℂ, ((s.map fun r => Polynomial.X - Polynomial.C r).prod).natDegree = s.card := by
        intro s; induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
          have hms : ((s.map fun r => Polynomial.X - Polynomial.C r).prod).Monic :=
            Polynomial.monic_multiset_prod_of_monic s _ (fun r _ => Polynomial.monic_X_sub_C r)
          rw [(Polynomial.monic_X_sub_C a).natDegree_mul hms, Polynomial.natDegree_X_sub_C, ih]; omega
      exact this r₂
    have hd₁_pos : 0 < g₀.natDegree := by
      rw [hg₀_deg]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨α, Multiset.mem_filter.mpr ⟨hα, rfl⟩⟩
    have hd₂_pos : 0 < h₀.natDegree := by
      rw [hh₀_deg]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨β, Multiset.mem_filter.mpr ⟨hβ, hβα⟩⟩
    have hΘ₀_fac : Θ₀ = g₀ * h₀ := by
      rw [hsp₀.eq_prod_roots, hΘ₀_mon.leadingCoeff, map_one, one_mul]
      have hpart := (Multiset.filter_add_not (· = α) Θ₀.roots).symm
      conv_lhs => rw [hpart]
      rw [Multiset.map_add, Multiset.prod_add]
    have hcop : IsCoprime g₀ h₀ := by
      have hcop_lin : ∀ a ∈ r₁, ∀ b ∈ r₂, IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
        intro a ha b hb
        have hne : a ≠ b := by
          have ha' := (Multiset.mem_filter.mp ha).2
          have hb' := (Multiset.mem_filter.mp hb).2
          subst ha'; exact hb'.symm
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
      have hprod_cop : ∀ (s t : Multiset ℂ),
          (∀ a ∈ s, ∀ b ∈ t, IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b)) →
          IsCoprime (s.map fun r => Polynomial.X - Polynomial.C r).prod
            (t.map fun r => Polynomial.X - Polynomial.C r).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro t _; simpa using isCoprime_one_left
        | cons a s ih =>
          intro t hst
          rw [Multiset.map_cons, Multiset.prod_cons]
          refine IsCoprime.mul_left ?_ (ih t fun x hx b hb => hst x (Multiset.mem_cons_of_mem hx) b hb)
          induction t using Multiset.induction_on with
          | empty => simpa using isCoprime_one_right
          | cons b t iht =>
            rw [Multiset.map_cons, Multiset.prod_cons]
            exact IsCoprime.mul_right (hst a (Multiset.mem_cons_self a s) b (Multiset.mem_cons_self b t))
              (iht fun x hx y hy => hst x hx y (Multiset.mem_cons_of_mem hy))
      exact hprod_cop r₁ r₂ hcop_lin
    -- Step 7: Apply Hensel's Lemma and strong induction!
    obtain ⟨gps, hps, hgm, hhm, hgd, hhd, hfac_ps⟩ :=
      hensel_powerSeries Θps hΘps_mon g₀ h₀ hg₀_mon hh₀_mon hd₁_pos hd₂_pos hcop hΘ₀_fac
    have hsum_deg : g₀.natDegree + h₀.natDegree = d := by
      rw [← hΘ₀_deg, hΘ₀_fac, hg₀_mon.natDegree_mul hh₀_mon]
    have hgd_lt : (gps.map psToL).natDegree < d := by
      rw [Polynomial.natDegree_map_eq_of_injective psToL_injective, hgd]; omega
    have hhd_lt : (hps.map psToL).natDegree < d := by
      rw [Polynomial.natDegree_map_eq_of_injective psToL_injective, hhd]; omega
    obtain ⟨m₁, hm₁, hsp₁⟩ := ih (gps.map psToL).natDegree hgd_lt (gps.map psToL) (hgm.map psToL) rfl
    obtain ⟨m₂, hm₂, hsp₂⟩ := ih (hps.map psToL).natDegree hhd_lt (hps.map psToL) (hhm.map psToL) rfl
    let M := q * (m₁ * m₂)
    have hM : 0 < M := Nat.mul_pos hq (Nat.mul_pos hm₁ hm₂)
    refine ⟨M, hM, ?_⟩
    -- Push splitting of gps and hps up to m₁ * m₂, then compose with q
    have hΘ_fac : Θ = gps.map psToL * hps.map psToL := by
      rw [← Polynomial.map_mul, ← hfac_ps, hΘps_map]
    have hsp_Θ : (Θ.map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂))).Splits := by
      rw [hΘ_fac, Polynomial.map_mul]
      have h1 : ((gps.map psToL).map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂))).Splits := by
        have heq : (gps.map psToL).map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂)) =
            ((gps.map psToL).map (expandL m₁ hm₁)).map (expandL m₂ hm₂) := by
          rw [Polynomial.map_map]
          apply Polynomial.ext; intro k; simp only [Polynomial.coeff_map, RingHom.comp_apply]
          rw [expandL_comp m₂ m₁ hm₂ hm₁]
          exact expandL_congr (Nat.mul_pos hm₁ hm₂) (Nat.mul_pos hm₂ hm₁) (mul_comm m₁ m₂) _
        rw [heq]
        exact hsp₁.map (expandL m₂ hm₂)
      have h2 : ((hps.map psToL).map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂))).Splits := by
        have heq : (hps.map psToL).map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂)) =
            ((hps.map psToL).map (expandL m₂ hm₂)).map (expandL m₁ hm₁) := by
          rw [Polynomial.map_map]
          apply Polynomial.ext; intro k; simp only [Polynomial.coeff_map, RingHom.comp_apply]
          rw [expandL_comp m₁ m₂ hm₁ hm₂]
        rw [heq]
        exact hsp₂.map (expandL m₁ hm₁)
      exact h1.mul h2
    -- Undo rescaling and shift on Φ.map (expandL M hM)
    apply splits_of_shift (expandL M hM shift)
    have hΨM : (Φ.map (expandL M hM)).comp (Polynomial.X - Polynomial.C (expandL M hM shift)) =
        Ψ.map (expandL M hM) := by
      have hlin : Polynomial.X - Polynomial.C (expandL M hM shift) =
          (Polynomial.X - Polynomial.C shift).map (expandL M hM) := by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [hlin, ← Polynomial.map_comp]
    rw [hΨM]
    have hΨM_deg : (Ψ.map (expandL M hM)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (expandL_injective M hM), hΨ_deg]
    apply splits_of_scale (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) tp)
      (fun h => htp_ne (expandL_injective (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) (by simpa using h)))
    rw [hΨM_deg]
    have hΨq_exp : Ψq.map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂)) = Ψ.map (expandL M hM) := by
      unfold Ψq
      rw [Polynomial.map_map]
      apply Polynomial.ext; intro k; simp only [Polynomial.coeff_map, RingHom.comp_apply]
      rw [expandL_comp (m₁ * m₂) q (Nat.mul_pos hm₁ hm₂) hq]
      exact expandL_congr (Nat.mul_pos (Nat.mul_pos hm₁ hm₂) hq) hM (mul_comm (m₁ * m₂) q) _
    have heq_ΘM : Polynomial.C ((expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) tp)⁻¹ ^ d) *
        (Ψ.map (expandL M hM)).comp (Polynomial.C (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂) tp) * Polynomial.X) =
        Θ.map (expandL (m₁ * m₂) (Nat.mul_pos hm₁ hm₂)) := by
      unfold Θ
      conv_rhs =>
        rw [Polynomial.map_mul, Polynomial.map_C, map_pow, map_inv₀, Polynomial.map_comp,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, hΨq_exp]
    rw [heq_ΘM]
    exact hsp_Θ

/-! ### Formal inversion of a negative-order Laurent series -/

/-- Formal r-th root of a unit power series in PowerSeries ℂ. -/
lemma exists_pow_eq_unit_ps (u : PowerSeries ℂ) (hu : PowerSeries.constantCoeff u ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    ∃ v : PowerSeries ℂ, PowerSeries.constantCoeff v ≠ 0 ∧ v ^ r = u := by
  by_cases hr1 : r = 1
  · subst hr1; exact ⟨u, hu, pow_one u⟩
  have hr2 : 2 ≤ r := by omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff u) hr
  have hc0 : c ≠ 0 := fun h => hu (by rw [← hc, h, zero_pow hr.ne'])
  -- Apply Hensel to F(Z) = Z^r - u, whose mod-X reduction is Z^r - c^r = (Z - c) * ∑ c^{r-1-i} Z^i
  let F : Polynomial (PowerSeries ℂ) := Polynomial.X ^ r - Polynomial.C u
  have hFmon : F.Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    rw [Polynomial.degree_C (fun h => hu (by rw [h, map_zero]))]
    exact_mod_cast hr
  let g₀ : Polynomial ℂ := Polynomial.X - Polynomial.C c
  let h₀ : Polynomial ℂ := ∑ i ∈ Finset.range r, Polynomial.C (c ^ (r - 1 - i)) * Polynomial.X ^ i
  have hfac0 : g₀ * h₀ = Polynomial.X ^ r - Polynomial.C (c ^ r) := by
    have hh₀_eq : h₀ = ∑ i ∈ Finset.range r, Polynomial.X ^ i * (Polynomial.C c) ^ (r - 1 - i) := by
      unfold h₀
      apply Finset.sum_congr rfl
      intro i _; rw [map_pow, mul_comm]
    rw [hh₀_eq, mul_comm, geom_sum₂_mul, ← map_pow]
  have hFmap : F.map PowerSeries.constantCoeff = g₀ * h₀ := by
    rw [hfac0, hc]
    simp [F]
  have hh₀_eval : h₀.eval c ≠ 0 := by
    have hev : h₀.eval c = (r : ℂ) * c ^ (r - 1) := by
      unfold h₀
      change Polynomial.evalRingHom c (∑ i ∈ Finset.range r, _) = _
      rw [map_sum]
      have ht : ∀ i ∈ Finset.range r,
          Polynomial.evalRingHom c (Polynomial.C (c ^ (r - 1 - i)) * Polynomial.X ^ i) = c ^ (r - 1) := by
        intro i hi
        have hlt := Finset.mem_range.mp hi
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← pow_add, show r - 1 - i + i = r - 1 by omega]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hev]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ hc0)
  have hcop : IsCoprime g₀ h₀ := by
    refine ⟨Polynomial.C (-(h₀.eval c)⁻¹) * ((h₀ - Polynomial.C (h₀.eval c)) /ₘ g₀),
            Polynomial.C (h₀.eval c)⁻¹, ?_⟩
    have hdvd : g₀ ∣ h₀ - Polynomial.C (h₀.eval c) := by
      rw [Polynomial.dvd_iff_isRoot]; simp [Polynomial.IsRoot]
    have hrem : (h₀ - Polynomial.C (h₀.eval c)) %ₘ g₀ = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C c)).mpr hdvd
    have hq := Polynomial.modByMonic_add_div (h₀ - Polynomial.C (h₀.eval c)) g₀
    rw [hrem, zero_add] at hq
    calc Polynomial.C (-(h₀.eval c)⁻¹) * ((h₀ - Polynomial.C (h₀.eval c)) /ₘ g₀) * g₀ +
          Polynomial.C (h₀.eval c)⁻¹ * h₀
        = Polynomial.C (-(h₀.eval c)⁻¹) * (g₀ * ((h₀ - Polynomial.C (h₀.eval c)) /ₘ g₀)) +
          Polynomial.C (h₀.eval c)⁻¹ * h₀ := by ring
      _ = Polynomial.C (-(h₀.eval c)⁻¹) * (h₀ - Polynomial.C (h₀.eval c)) +
          Polynomial.C (h₀.eval c)⁻¹ * h₀ := by rw [hq]
      _ = Polynomial.C ((h₀.eval c)⁻¹ * h₀.eval c) := by simp [map_neg, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hh₀_eval, map_one]
  have hh₀_deg : h₀.natDegree = r - 1 := by
    have h1 : (g₀ * h₀).natDegree = r := by
      rw [hfac0, Polynomial.natDegree_X_pow_sub_C]
    have hh₀_ne : h₀ ≠ 0 := fun h => hh₀_eval (by rw [h, Polynomial.eval_zero])
    rw [(Polynomial.monic_X_sub_C c).natDegree_mul' hh₀_ne, Polynomial.natDegree_X_sub_C] at h1
    omega
  have hh₀_mon : h₀.Monic := by
    have h1 : (g₀ * h₀).Monic := by
      rw [hfac0]
      refine Polynomial.monic_X_pow_sub ?_
      rw [Polynomial.degree_C (pow_ne_zero _ hc0)]
      exact_mod_cast hr
    have hlc : (g₀ * h₀).leadingCoeff = g₀.leadingCoeff * h₀.leadingCoeff := Polynomial.leadingCoeff_mul _ _
    rw [h1.leadingCoeff, (Polynomial.monic_X_sub_C c).leadingCoeff, one_mul] at hlc
    exact hlc.symm
  obtain ⟨g, h, hgm, _, hgd, _, hfac⟩ := hensel_powerSeries F hFmon g₀ h₀
    (Polynomial.monic_X_sub_C c) hh₀_mon (by simp [g₀]) (by omega) hcop hFmap
  -- g is monic of degree 1, so g = X - C v with F.eval v = 0, i.e., v^r = u!
  have hg1 : g.natDegree = 1 := by simpa [g₀] using hgd
  let v : PowerSeries ℂ := -(g.coeff 0)
  have hg_eq : g = Polynomial.X - Polynomial.C v := by
    ext j
    rcases j with _ | j
    · simp [v]
    · rcases j with _ | j
      · have : g.coeff 1 = 1 := by rw [← hg1]; exact hgm.coeff_natDegree
        simp [this]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp [Polynomial.coeff_X, Polynomial.coeff_C]
  have hvr : v ^ r = u := by
    have hev := congrArg (Polynomial.eval v) hfac
    simp only [F, hg_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul, sub_self, zero_mul] at hev
    exact sub_eq_zero.mp hev
  have hv0 : PowerSeries.constantCoeff v ≠ 0 := by
    intro h0
    apply hu
    have := congrArg PowerSeries.constantCoeff hvr
    rw [map_pow, h0, zero_pow hr.ne'] at this
    exact this.symm
  exact ⟨v, hv0, hvr⟩

/-- Formal compositional inverse of a power series s = c₁ X + c₂ X² + ... with c₁ ≠ 0. -/
lemma exists_subst_inv_ps (s : PowerSeries ℂ) (hs0 : PowerSeries.constantCoeff s = 0)
    (hs1 : PowerSeries.coeff 1 s ≠ 0) :
    ∃ τ : PowerSeries ℂ,
      PowerSeries.constantCoeff τ = 0 ∧
      PowerSeries.coeff 1 τ ≠ 0 ∧
      PowerSeries.subst τ s = PowerSeries.X := by
  classical
  set c₁ := PowerSeries.coeff 1 s
  have hc₁ : c₁ ≠ 0 := hs1
  -- Build coefficients a n recursively so that coeff n (subst (mk a) s) = if n = 1 then 1 else 0
  -- Note coeff n (subst τ s) depends ONLY on τ.coeff 1..n (since constantCoeff τ = 0)!
  -- Specifically, coeff n (subst τ s) = c₁ * τ.coeff n + coeff n (subst (trunc n τ) s) for n ≥ 2.
  let step : (n : ℕ) → ((k : ℕ) → k < n → ℂ) → ℂ := fun n prev =>
    if h0 : n = 0 then 0
    else if h1 : n = 1 then c₁⁻¹
    else
      let τprev : PowerSeries ℂ := PowerSeries.mk fun k => if hk : k < n then prev k hk else 0
      (-c₁⁻¹) * PowerSeries.coeff n (PowerSeries.subst τprev s)
  let a : ℕ → ℂ := WellFounded.fix Nat.lt_wfRel.wf step
  let τ : PowerSeries ℂ := PowerSeries.mk a
  have ha_eq : ∀ n, a n = step n (fun k _ => a k) := fun n => WellFounded.fix_eq _ _ n
  have ha0 : a 0 = 0 := by rw [ha_eq 0]; simp [step]
  have ha1 : a 1 = c₁⁻¹ := by rw [ha_eq 1]; simp [step]
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ha0]
  have hτ1 : PowerSeries.coeff 1 τ ≠ 0 := by
    rw [PowerSeries.coeff_mk, ha1]; exact inv_ne_zero hc₁
  have hτ_subst : PowerSeries.HasSubst τ := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  -- Key truncation lemma: for any f, g with constCoeff 0 and agreeing below n,
  -- coeff m (subst f s) = coeff m (subst g s) for m < n, and
  -- coeff n (subst f s) - coeff n (subst g s) = c₁ * (f.coeff n - g.coeff n)!
  have hcoeff_subst_eq : ∀ (f : PowerSeries ℂ) (hf0 : PowerSeries.constantCoeff f = 0) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.subst f s) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k s * PowerSeries.coeff n (f ^ k) := by
    intro f hf0 n
    have hhs : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
    have hsum := PowerSeries.coeff_subst' hhs s n
    -- Wait: PowerSeries.coeff_subst' uses finsum; restrict to k ≤ n since coeff n (f^k) = 0 for k > n!
    have hpow0 : ∀ k : ℕ, n < k → PowerSeries.coeff n (f ^ k) = 0 := by
      intro k hk
      have hord : (1 : ℕ∞) ≤ f.order := PowerSeries.nat_le_order f 1 (fun i hi => by
        have : i = 0 := by omega
        subst this
        rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
      have hordk : (k : ℕ∞) ≤ (f ^ k).order := by
        calc (k : ℕ∞) = k • (1 : ℕ∞) := by simp
          _ ≤ k • f.order := nsmul_le_nsmul_right hord k
          _ ≤ (f ^ k).order := PowerSeries.le_order_pow f k
      exact PowerSeries.coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hk) hordk)
    rw [hsum, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl; intro k _; rfl
    · intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hk (by rw [hpow0 k (by omega), smul_zero])
  have hpow_agree : ∀ (f g : PowerSeries ℂ), PowerSeries.constantCoeff f = 0 →
      PowerSeries.constantCoeff g = 0 → ∀ (m : ℕ), (∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) →
      ∀ (k : ℕ), 2 ≤ k → PowerSeries.coeff m (f ^ k) = PowerSeries.coeff m (g ^ k) := by
    intro f g hf0 hg0 m hfg k hk
    -- f^k - g^k = (f - g) * ∑ f^i g^{k-1-i}, and order(f - g) ≥ m, order(other) ≥ k - 1 ≥ 1!
    have hsub_ord : (m : ℕ∞) ≤ (f - g).order := PowerSeries.nat_le_order _ m fun i hi => by
      rw [map_sub, hfg i hi, sub_self]
    have hf1 : (1 : ℕ∞) ≤ f.order := PowerSeries.nat_le_order f 1 fun i hi => by
      have : i = 0 := by omega
      subst this
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hg1 : (1 : ℕ∞) ≤ g.order := PowerSeries.nat_le_order g 1 fun i hi => by
      have : i = 0 := by omega
      subst this
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hfac : f ^ k - g ^ k = (f - g) * ∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i) := by
      have : (∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i)) * (f - g) = f ^ k - g ^ k :=
        geom_sum₂_mul f g k
      rw [mul_comm]; exact this.symm
    have hord_sum : (1 : ℕ∞) ≤ (∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i)).order := by
      apply PowerSeries.nat_le_order _ 1
      intro i hi
      have : i = 0 := by omega
      subst this
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [map_mul, map_pow, map_pow, hf0, hg0]
      by_cases hj0 : j = 0
      · subst hj0; rw [zero_pow (by omega : k - 1 - 0 ≠ 0), mul_zero]
      · rw [zero_pow hj0, zero_mul]
    have hord_diff : ((m + 1 : ℕ) : ℕ∞) ≤ (f ^ k - g ^ k).order := by
      rw [hfac]
      calc ((m + 1 : ℕ) : ℕ∞) = (m : ℕ∞) + (1 : ℕ∞) := by simp
        _ ≤ (f - g).order + (∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i)).order := by
            exact add_le_add hsub_ord hord_sum
        _ ≤ ((f - g) * ∑ i ∈ Finset.range k, f ^ i * g ^ (k - 1 - i)).order :=
            PowerSeries.le_order_mul _ _
    have hzero : PowerSeries.coeff m (f ^ k - g ^ k) = 0 :=
      PowerSeries.coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) hord_diff)
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero
  refine ⟨τ, hτ0, hτ1, ?_⟩
  ext n
  rw [hcoeff_subst_eq τ hτ0 n, PowerSeries.coeff_X]
  by_cases hn0 : n = 0
  · subst hn0
    rw [if_neg (by omega)]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0]
  by_cases hn1 : n = 1
  · subst hn1
    rw [if_pos rfl, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, zero_mul, zero_add]
    have hτ1_eq : PowerSeries.coeff 1 τ = c₁⁻¹ := by rw [PowerSeries.coeff_mk, ha1]
    rw [hτ1_eq]
    exact mul_inv_cancel₀ hc₁
  · rw [if_neg hn1]
    have hn2 : 2 ≤ n := by omega
    let τprev : PowerSeries ℂ := PowerSeries.mk fun k => if k < n then a k else 0
    have hτp0 : PowerSeries.constantCoeff τprev = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos (by omega), ha0]
    have han : a n = -c₁⁻¹ * PowerSeries.coeff n (PowerSeries.subst τprev s) := by
      have h1 := ha_eq n
      simp only [step, hn0, hn1, ↓reduceDIte] at h1
      exact h1
    have hsub_prev := hcoeff_subst_eq τprev hτp0 n
    -- Split both sums into k = 0, k = 1, and k ≥ 2!
    have hsplit : ∀ f : PowerSeries ℂ,
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k s * PowerSeries.coeff n (f ^ k) =
        c₁ * PowerSeries.coeff n f +
        ∑ k ∈ Finset.Ico 2 (n + 1), PowerSeries.coeff k s * PowerSeries.coeff n (f ^ k) := by
      intro f
      have hU : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hc0 : PowerSeries.coeff 0 s = 0 := by
        rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      rw [hc0, zero_mul, zero_add, pow_one]
    rw [hsplit τ]
    rw [hsplit τprev] at hsub_prev
    have hτp_n : PowerSeries.coeff n τprev = 0 := by simp [τprev]
    rw [hτp_n, mul_zero, zero_add] at hsub_prev
    have htail_eq : ∑ k ∈ Finset.Ico 2 (n + 1), PowerSeries.coeff k s * PowerSeries.coeff n (τ ^ k) =
        ∑ k ∈ Finset.Ico 2 (n + 1), PowerSeries.coeff k s * PowerSeries.coeff n (τprev ^ k) := by
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      apply hpow_agree τ τprev hτ0 hτp0 n (fun i hi => by simp [τ, τprev, hi]) k (Finset.mem_Ico.mp hk).1
    rw [htail_eq, ← hsub_prev]
    have hτn : PowerSeries.coeff n τ = a n := PowerSeries.coeff_mk n a
    rw [hτn, han]
    field_simp
    ring

open Classical in
/-- Substitution of a positive-order power series τ (with order 1) into a Laurent series. -/
noncomputable def substL (τ : PowerSeries ℂ) (hτ0 : PowerSeries.constantCoeff τ = 0)
    (hτ1 : PowerSeries.coeff 1 τ ≠ 0) : LaurentSeries ℂ →+* LaurentSeries ℂ where
  toFun f :=
    if hf : f = 0 then 0
    else (psToL τ) ^ f.order * psToL (PowerSeries.subst τ (LaurentSeries.powerSeriesPart f))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceDIte]
    have hord : (1 : LaurentSeries ℂ).order = 0 := HahnSeries.order_one
    have hps : LaurentSeries.powerSeriesPart (1 : LaurentSeries ℂ) = 1 := by
      ext n; rw [LaurentSeries.powerSeriesPart_coeff, hord, zero_add]
      rw [PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn, HahnSeries.coeff_one]
    have hsub1 : PowerSeries.subst τ (1 : PowerSeries ℂ) = 1 := by
      simpa using PowerSeries.subst_C (a := τ) (1 : ℂ)
    rw [hord, zpow_zero, one_mul, hps, hsub1, map_one]
  map_mul' := by
    intro f g
    by_cases hf : f = 0
    · subst hf; simp
    by_cases hg : g = 0
    · subst hg; simp
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    simp only [hf, hg, hfg, ↓reduceDIte]
    have hord : (f * g).order = f.order + g.order := HahnSeries.order_mul hf hg
    have hps : LaurentSeries.powerSeriesPart (f * g) =
        LaurentSeries.powerSeriesPart f * LaurentSeries.powerSeriesPart g := by
      apply psToL_injective
      have hmul : HahnSeries.single (f.order + g.order) (1 : ℂ) *
          (psToL (LaurentSeries.powerSeriesPart f) * psToL (LaurentSeries.powerSeriesPart g)) =
          HahnSeries.single (f.order + g.order) (1 : ℂ) *
          psToL (LaurentSeries.powerSeriesPart (f * g)) := by
        calc HahnSeries.single (f.order + g.order) (1 : ℂ) *
              (psToL (LaurentSeries.powerSeriesPart f) * psToL (LaurentSeries.powerSeriesPart g))
            = (HahnSeries.single f.order (1 : ℂ) * psToL (LaurentSeries.powerSeriesPart f)) *
              (HahnSeries.single g.order (1 : ℂ) * psToL (LaurentSeries.powerSeriesPart g)) := by
                have hs : HahnSeries.single f.order (1 : ℂ) * HahnSeries.single g.order 1 =
                    HahnSeries.single (f.order + g.order) 1 := by
                  rw [HahnSeries.single_mul_single, one_mul]
                rw [← hs]; ring
          _ = f * g := by
                rw [LaurentSeries.single_order_mul_powerSeriesPart,
                  LaurentSeries.single_order_mul_powerSeriesPart]
          _ = HahnSeries.single (f.order + g.order) (1 : ℂ) *
                psToL (LaurentSeries.powerSeriesPart (f * g)) := by
                rw [← hord, LaurentSeries.single_order_mul_powerSeriesPart]
      rw [map_mul]
      exact (mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) hmul).symm
    have hτne : psToL τ ≠ 0 := fun h => hτ1 (by
      have h0 : τ = 0 := psToL_injective (by rw [h, map_zero])
      rw [h0, map_zero])
    rw [hord, zpow_add₀ hτne, hps,
      PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0), map_mul]
    ring
  map_add' := by
    intro f g
    by_cases hf : f = 0
    · subst hf; simp
    by_cases hg : g = 0
    · subst hg; simp
    have hτne : psToL τ ≠ 0 := fun h => hτ1 (by
      have h0 : τ = 0 := psToL_injective (by rw [h, map_zero])
      rw [h0, map_zero])
    set m : ℤ := min f.order g.order
    have hfm : 0 ≤ f.order - m := sub_nonneg.mpr (min_le_left _ _)
    have hgm : 0 ≤ g.order - m := sub_nonneg.mpr (min_le_right _ _)
    let pf : PowerSeries ℂ := PowerSeries.X ^ (f.order - m).toNat * LaurentSeries.powerSeriesPart f
    let pg : PowerSeries ℂ := PowerSeries.X ^ (g.order - m).toNat * LaurentSeries.powerSeriesPart g
    have hf_eq : f = HahnSeries.single m 1 * psToL pf := by
      have h1 := LaurentSeries.single_order_mul_powerSeriesPart f
      rw [← h1]
      simp only [pf, map_mul, HahnSeries.ofPowerSeries_X_pow]
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : m + ((f.order - m).toNat : ℤ) = f.order := by omega
      rw [this]
    have hg_eq : g = HahnSeries.single m 1 * psToL pg := by
      have h1 := LaurentSeries.single_order_mul_powerSeriesPart g
      rw [← h1]
      simp only [pg, map_mul, HahnSeries.ofPowerSeries_X_pow]
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul]
      have : m + ((g.order - m).toNat : ℤ) = g.order := by omega
      rw [this]
    have hhs := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
    have hpf_eval : (psToL τ) ^ m * psToL (PowerSeries.subst τ pf) =
        (psToL τ) ^ f.order * psToL (PowerSeries.subst τ (LaurentSeries.powerSeriesPart f)) := by
      simp only [pf, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
        map_mul, map_pow]
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hτne]
      have : m + ((f.order - m).toNat : ℤ) = f.order := by omega
      rw [this]
    have hpg_eval : (psToL τ) ^ m * psToL (PowerSeries.subst τ pg) =
        (psToL τ) ^ g.order * psToL (PowerSeries.subst τ (LaurentSeries.powerSeriesPart g)) := by
      simp only [pg, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
        map_mul, map_pow]
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hτne]
      have : m + ((g.order - m).toNat : ℤ) = g.order := by omega
      rw [this]
    simp only [hf, hg, ↓reduceDIte]
    rw [← hpf_eval, ← hpg_eval, ← mul_add, ← map_add, ← PowerSeries.subst_add hhs]
    by_cases hfg : f + g = 0
    · rw [dif_pos hfg]
      have hsum0 : pf + pg = 0 := by
        apply psToL_injective
        have h1 : HahnSeries.single m (1 : ℂ) * psToL (pf + pg) = 0 := by
          rw [map_add, mul_add, ← hf_eq, ← hg_eq, hfg]
        rw [map_zero]
        exact mul_left_cancel₀ (HahnSeries.single_ne_zero (a := m) (one_ne_zero : (1 : ℂ) ≠ 0)) (by simpa using h1)
      have hsub0 : PowerSeries.subst τ (0 : PowerSeries ℂ) = 0 := by
        simpa using PowerSeries.subst_C (a := τ) (0 : ℂ)
      rw [hsum0, hsub0, map_zero, mul_zero]
    · rw [dif_neg hfg]
      have hord_ge : m ≤ (f + g).order := HahnSeries.min_order_le_order_add hfg
      have hsum_eq : pf + pg = PowerSeries.X ^ ((f + g).order - m).toNat *
          LaurentSeries.powerSeriesPart (f + g) := by
        apply psToL_injective
        apply mul_left_cancel₀ (HahnSeries.single_ne_zero (a := m) (one_ne_zero : (1 : ℂ) ≠ 0))
        rw [map_add, mul_add, ← hf_eq, ← hg_eq]
        rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc,
          HahnSeries.single_mul_single, one_mul]
        have : m + (((f + g).order - m).toNat : ℤ) = (f + g).order := by omega
        rw [this, LaurentSeries.single_order_mul_powerSeriesPart]
      rw [hsum_eq, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
        map_mul, map_pow, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hτne]
      have : m + (((f + g).order - m).toNat : ℤ) = (f + g).order := by omega
      rw [this]

lemma substL_C (τ : PowerSeries ℂ) (hτ0 : PowerSeries.constantCoeff τ = 0)
    (hτ1 : PowerSeries.coeff 1 τ ≠ 0) (c : ℂ) :
    substL τ hτ0 hτ1 (HahnSeries.C c) = HahnSeries.C c := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  have hCne : HahnSeries.C (Γ := ℤ) c ≠ 0 := by
    intro h; exact hc (by have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) h; simpa using this)
  have hdef : substL τ hτ0 hτ1 (HahnSeries.C c) =
      (psToL τ) ^ (HahnSeries.C (Γ := ℤ) c).order *
      psToL (PowerSeries.subst τ (LaurentSeries.powerSeriesPart (HahnSeries.C (Γ := ℤ) c))) := by
    simp only [substL, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dif_neg hCne]
  rw [hdef]
  have hord : (HahnSeries.C (Γ := ℤ) c).order = 0 := HahnSeries.order_C
  have hps : LaurentSeries.powerSeriesPart (HahnSeries.C (Γ := ℤ) c) = PowerSeries.C c := by
    ext n; rw [LaurentSeries.powerSeriesPart_coeff, hord, zero_add]
    cases n with
    | zero => simp
    | succ k =>
      have h1 : (HahnSeries.C (Γ := ℤ) c).coeff ((k + 1 : ℕ) : ℤ) = 0 := by
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)]
      rw [h1, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k)]
  have hsubC : PowerSeries.subst τ (PowerSeries.C c) = PowerSeries.C c :=
    PowerSeries.subst_C (a := τ) c
  rw [hord, zpow_zero, one_mul, hps, hsubC, HahnSeries.ofPowerSeries_C]

lemma substL_ps (τ : PowerSeries ℂ) (hτ0 : PowerSeries.constantCoeff τ = 0)
    (hτ1 : PowerSeries.coeff 1 τ ≠ 0) (p : PowerSeries ℂ) :
    substL τ hτ0 hτ1 (psToL p) = psToL (PowerSeries.subst τ p) := by
  classical
  have hhs := PowerSeries.HasSubst.of_constantCoeff_zero' hτ0
  by_cases hp : p = 0
  · subst hp
    have hsub0 : PowerSeries.subst τ (0 : PowerSeries ℂ) = 0 := by
      simpa using PowerSeries.subst_C (a := τ) (0 : ℂ)
    rw [map_zero, map_zero, hsub0, map_zero]
  have hne : psToL p ≠ 0 := fun h => hp (psToL_injective (by rw [h, map_zero]))
  have hdef : substL τ hτ0 hτ1 (psToL p) =
      (psToL τ) ^ (psToL p).order *
      psToL (PowerSeries.subst τ (LaurentSeries.powerSeriesPart (psToL p))) := by
    simp only [substL, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, dif_neg hne]
  rw [hdef]
  have hord_nn : 0 ≤ (psToL p).order := by
    rw [HahnSeries.le_order_iff_forall hne]
    intro k hk
    rw [psToL_coeff, if_neg (not_le.mpr hk)]
  have hp_eq : p = PowerSeries.X ^ (psToL p).order.toNat * LaurentSeries.powerSeriesPart (psToL p) := by
    apply psToL_injective
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow]
    have : ((psToL p).order.toNat : ℤ) = (psToL p).order := Int.toNat_of_nonneg hord_nn
    rw [this, LaurentSeries.single_order_mul_powerSeriesPart]
  conv_rhs => rw [hp_eq, PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
    map_mul, map_pow]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg hord_nn]

/-- Formal inversion of a negative-order Laurent series x(t) = c t^{-r} (1 + ...):
there exists a ring hom σ = substL τ fixing ℂ such that σ(x) = t^{-r}. -/
theorem formal_invert_neg_order (x : LaurentSeries ℂ) (r : ℕ) (hr : 0 < r)
    (hx_ne : x ≠ 0) (hx_ord : x.order = -(r : ℤ)) :
    ∃ (τ : PowerSeries ℂ) (hτ0 : PowerSeries.constantCoeff τ = 0)
      (hτ1 : PowerSeries.coeff 1 τ ≠ 0),
      substL τ hτ0 hτ1 x = HahnSeries.single (-(r : ℤ)) 1 := by
  let u : PowerSeries ℂ := LaurentSeries.powerSeriesPart x
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx_ne
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr hu0.isUnit
  obtain ⟨uinv, huinv⟩ := hu_unit.exists_left_inv
  have huinv0 : PowerSeries.constantCoeff uinv ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff huinv
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨v, hv0, hvr⟩ := exists_pow_eq_unit_ps uinv huinv0 r hr
  let s : PowerSeries ℂ := PowerSeries.X * v
  have hs0 : PowerSeries.constantCoeff s = 0 := by simp [s]
  have hs1 : PowerSeries.coeff 1 s ≠ 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hv0
  obtain ⟨τ, hτ0, hτ1, hsubst⟩ := exists_subst_inv_ps s hs0 hs1
  refine ⟨τ, hτ0, hτ1, ?_⟩
  have hxinv : x⁻¹ = psToL (s ^ r) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    have hx_eq := LaurentSeries.single_order_mul_powerSeriesPart x
    rw [hx_ord] at hx_eq
    rw [← hx_eq]
    have hsr : s ^ r = PowerSeries.X ^ r * uinv := by
      simp only [s, mul_pow, hvr]
    rw [hsr, map_mul, HahnSeries.ofPowerSeries_X_pow]
    calc HahnSeries.single (r : ℤ) 1 * psToL uinv * (HahnSeries.single (-(r : ℤ)) 1 * psToL u)
        = (HahnSeries.single (r : ℤ) 1 * HahnSeries.single (-(r : ℤ)) 1) * psToL (uinv * u) := by
          rw [map_mul]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one,
            huinv, map_one, one_mul]
  have hsub_inv : substL τ hτ0 hτ1 (x⁻¹) = HahnSeries.single (r : ℤ) 1 := by
    rw [hxinv, substL_ps, PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero' hτ0),
      hsubst, HahnSeries.ofPowerSeries_X_pow]
  have hprod : substL τ hτ0 hτ1 x * HahnSeries.single (r : ℤ) 1 = 1 := by
    rw [← hsub_inv, ← map_mul, mul_inv_cancel₀ hx_ne, map_one]
  calc substL τ hτ0 hτ1 x
      = substL τ hτ0 hτ1 x * (HahnSeries.single (r : ℤ) 1 * HahnSeries.single (-(r : ℤ)) 1) := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul, HahnSeries.single_zero_one, mul_one]
    _ = (substL τ hτ0 hτ1 x * HahnSeries.single (r : ℤ) 1) * HahnSeries.single (-(r : ℤ)) 1 := by ring
    _ = HahnSeries.single (-(r : ℤ)) 1 := by rw [hprod, one_mul]

end AsymCurve
