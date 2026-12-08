import Mathlib

theorem Conjectures.Goldbach.KcOmegaWeightIndicatorV2 : (by
  classical
  exact
    ∀ (b : ℤ) (x lam ζ : ℝ) (B k j : ℕ), b ≠ 0 → (Int.natAbs b : ℝ) ≤ x → 1 ≤ lam → 1 ≤ k → k ≤ B → 0 < x → 0 < ζ → ζ < 1 → 1 ≤ j →
      Real.exp (((2:ℕ)^B : ℝ) * lam) ≤ Real.exp ((Real.log x)^ζ) →
      (Real.exp ((Real.log x)^ζ))^2 * x^(1/5:ℝ) < x^(1/2:ℝ) →
      let P : ℕ → Finset ℕ := fun i => (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b))
      let omega : ℕ → ℕ → ℕ := fun i n => ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b) ∧ p ∣ n)).card
      let Hn : ℕ → Finset ℕ := fun n => (Finset.Icc 1 B).filter (fun i => 1 ≤ omega i n)
      let gr : ℕ → ℕ → ℕ := fun n t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn n}) (fun t' gt => sInf {h : ℕ | h ∈ Hn n ∧ gt + 3 ≤ h}) t
      let chains : Finset (Finset ℕ) := (Finset.powersetCard k (Finset.Icc 1 B)).filter (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)
      let AJ : Finset ℕ → Finset ℕ := fun J => (Fintype.piFinset (fun i : J => P i)).image (fun f => ∏ i : J, f i)
      let ZJ : Finset ℕ → Finset ℕ := fun J => (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)
      let cstar : Finset ℕ → ℕ → ℝ := fun J d => if Squarefree d ∧ d.primeFactors.card + k = j - 1 ∧ Nat.Coprime d (Int.natAbs b) ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧ (∀ i ∈ J ∪ ZJ J, omega i d = 0) then 1 else 0
      let cJ : Finset ℕ → ℕ → ℝ := fun J m => ∑ d ∈ Finset.range (m + 1), if 1 ≤ d ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧ d ∣ m ∧ Nat.Prime (m / d) ∧ x^(1/2:ℝ) < ((m / d : ℕ) : ℝ) then cstar J d else 0
      let W : ℕ → ℝ := fun n => ∑ J ∈ chains, ∑ a ∈ (AJ J).filter (fun a => a ∣ n), cJ J (n / a)
      ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ 3 * x →
        ((W n = 0 ∨ W n = 1) ∧ (W n ≠ 0 → Squarefree n ∧ n.primeFactors.card = j)) ∧
        (∀ d0 q : ℕ, n = d0 * q → Nat.Prime q → x^(1/2:ℝ) < (q:ℝ) → (d0:ℝ) ≤ x^(1/5:ℝ) → Nat.Coprime d0 (Int.natAbs b) → Squarefree d0 → d0.primeFactors.card = j - 1 → (∀ i ∈ Finset.range k, gr d0 i ∈ Hn d0) → (∀ i ∈ Finset.Icc 1 B, omega i d0 ≤ 1) → W n = 1)) := by
  classical
  let primeBlock (b : ℤ) (lam : ℝ) (i : ℕ) : Finset ℕ := by
    classical
    exact (Finset.range (Nat.floor (Real.exp (((2:ℕ)^i : ℝ) * lam)) + 1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b))

  let blockCount (b : ℤ) (lam : ℝ) (i n : ℕ) : ℕ := by
    classical
    exact ((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧ Real.exp (((2:ℕ)^(i-1) : ℝ) * lam) < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam) ∧ ¬ ((p:ℤ) ∣ b) ∧ p ∣ n)).card

  let choiceProducts (T : ℕ → Finset ℕ) (J : Finset ℕ) : Finset ℕ := by
    classical
    exact (Fintype.piFinset (fun i : J => T i)).image (fun f => ∏ i : J, f i)

  have prime_of_mem_block {b lam i p} (hp : p ∈ primeBlock b lam i) : Nat.Prime p :=
    (Finset.mem_filter.mp hp).2.1

  have blocks_disjoint_of_lt {b lam i j} (hlam : 1 ≤ lam) (hij : i < j) :
      Disjoint (primeBlock b lam i) (primeBlock b lam j) := by
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hup := (Finset.mem_filter.mp hpi).2.2.2.1
    have hlo := (Finset.mem_filter.mp hpj).2.2.1
    have ht : i ≤ j - 1 := by omega
    have hpow : ((2:ℕ)^i : ℝ) ≤ ((2:ℕ)^(j-1) : ℝ) := by
      exact pow_le_pow_right₀ (by norm_num) ht
    exact (not_lt_of_ge (hup.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hpow (by linarith))))) hlo

  have blocks_disjoint {b lam i j} (hlam : 1 ≤ lam) (hne : i ≠ j) :
      Disjoint (primeBlock b lam i) (primeBlock b lam j) := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact blocks_disjoint_of_lt hlam hij
    · exact (blocks_disjoint_of_lt hlam hji).symm

  have blockCount_eq_card {b lam i n} (hn : 0 < n) :
      blockCount b lam i n = ((primeBlock b lam i).filter (· ∣ n)).card := by
    classical
    unfold blockCount
    congr 1
    ext p
    simp only [primeBlock, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hp, hlo, hup, hb, hd⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hup), hp, hlo, hup, hb⟩, hd⟩
    · rintro ⟨⟨_, hp, hlo, hup, hb⟩, hd⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), hp, hlo, hup, hb, hd⟩

  have sum_two_pow_le (B : ℕ) :
      ∑ i ∈ Finset.range (B+1), ((2:ℕ)^i : ℝ) ≤ 2 * ((2:ℕ)^B : ℝ) := by
    induction B with
    | zero => norm_num
    | succ B ih =>
      rw [Finset.sum_range_succ, pow_succ]
      push_cast at *
      linarith

  have choiceProduct_le {b lam B J a} (hlam : 1 ≤ lam) (hJ : J ⊆ Finset.Icc 1 B)
      (ha : a ∈ choiceProducts (primeBlock b lam) J) :
      (a : ℝ) ≤ (Real.exp (((2:ℕ)^B : ℝ) * lam))^2 := by
    classical
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
    have hmem := Fintype.mem_piFinset.mp hf
    have hsub : J ⊆ Finset.range (B+1) := by
      intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hJ hi)).2)
    have hsum : ∑ i : J, ((2:ℕ)^(i:ℕ) : ℝ) ≤ 2 * ((2:ℕ)^B : ℝ) := by
      rw [Finset.sum_coe_sort]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_two_pow_le B)
    push_cast
    calc
      ∏ i : J, (f i : ℝ) ≤ ∏ i : J, Real.exp (((2:ℕ)^(i:ℕ) : ℝ) * lam) := by
        apply Finset.prod_le_prod₀
        · intros
          positivity
        · intro i _
          exact (Finset.mem_filter.mp (hmem i)).2.2.2.1
      _ = Real.exp ((∑ i : J, ((2:ℕ)^(i:ℕ) : ℝ)) * lam) := by
        rw [Finset.sum_mul, Real.exp_sum]
      _ ≤ Real.exp ((2 * ((2:ℕ)^B : ℝ)) * lam) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum (by linarith))
      _ = (Real.exp (((2:ℕ)^B : ℝ) * lam))^2 := by
        rw [show (2 * ((2:ℕ)^B : ℝ)) * lam =
          ((2:ℕ)^B : ℝ) * lam + ((2:ℕ)^B : ℝ) * lam by ring, Real.exp_add, pow_two]
  let blockDivisors (P : ℕ → Finset ℕ) (i n : ℕ) : Finset ℕ := (P i).filter (· ∣ n)

  have no_blockDivisors_iff {P : ℕ → Finset ℕ} {i n : ℕ} :
      (blockDivisors P i n).card = 0 ↔ ∀ p ∈ P i, ¬ p ∣ n := by
    simp [blockDivisors, Finset.filter_eq_empty_iff]

  have choiceProduct_factors {P : ℕ → Finset ℕ} {S J : Finset ℕ}
      (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
      (hs : ∀ i ∈ S, ∀ l ∈ S, ∀ p ∈ P i, p ∈ P l → i = l)
      (hJ : J ⊆ S) {f : J → ℕ} (hf : ∀ i : J, f i ∈ P i) :
      Squarefree (∏ i, f i) ∧ (∏ i, f i).primeFactors.card = J.card := by
    classical
    have hinj : Function.Injective f := by
      intro i l h
      exact Subtype.ext (hs i (hJ i.property) l (hJ l.property) (f i) (hf i) (h ▸ hf l))
    let A := Finset.univ.image f
    have hApr : ∀ p ∈ A, Nat.Prime p := by
      intro p h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact hp i _ (hf i)
    have hA : ∏ p ∈ A, p = ∏ i, f i :=
      Finset.prod_image (f := fun p : ℕ => p) hinj.injOn
    have hpf : (∏ i, f i).primeFactors = A := hA ▸ Nat.primeFactors_prod hApr
    constructor
    · have ht := Nat.squarefree_prod_primeFactors (∏ i, f i)
      rwa [hpf, hA] at ht
    · rw [hpf, Finset.card_image_of_injective _ hinj]
      simp

  have locate_prime_divisor {P : ℕ → Finset ℕ} {S J : Finset ℕ}
      (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
      (hs : ∀ i ∈ S, ∀ l ∈ S, ∀ p ∈ P i, p ∈ P l → i = l)
      (hJ : J ⊆ S) {f : J → ℕ} (hf : ∀ i : J, f i ∈ P i)
      {i p : ℕ} (hi : i ∈ S) (hpi : p ∈ P i) (hpa : p ∣ ∏ l, f l) :
      ∃ l : J, i = l.val ∧ p = f l := by
    classical
    obtain ⟨l, _, hl⟩ := ((hp i p hpi).prime.dvd_finsetProd_iff f).mp hpa
    have he := (Nat.prime_dvd_prime_iff_eq (hp i p hpi) (hp l _ (hf l))).mp hl
    exact ⟨l, hs i hi l (hJ l.property) p hpi (he ▸ hf l), he⟩

  have factors_of_choice_mul {P : ℕ → Finset ℕ} {S J : Finset ℕ} {a d : ℕ}
      (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
      (hs : ∀ i ∈ S, ∀ l ∈ S, ∀ p ∈ P i, p ∈ P l → i = l)
      (hJ : J ⊆ S) (ha : a ∈ choiceProducts P J) (hz : ∀ i ∈ J, (blockDivisors P i d).card = 0) :
      Nat.Coprime a d ∧ Squarefree a ∧ a.primeFactors.card = J.card ∧
      (∀ i ∈ J, 1 ≤ (blockDivisors P i (a*d)).card) ∧
      (∀ i ∈ S, i ∉ J → (blockDivisors P i d).card = 0 → (blockDivisors P i (a*d)).card = 0) := by
    classical
    obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.mp ha
    have hf := Fintype.mem_piFinset.mp hfm
    have hinfo := choiceProduct_factors hp hs hJ hf
    refine ⟨?_, hinfo.1, hinfo.2, ?_, ?_⟩
    · apply Nat.coprime_fintype_prod_left_iff.mpr
      intro i
      apply (hp i _ (hf i)).coprime_iff_not_dvd.mpr
      exact no_blockDivisors_iff.mp (hz i i.property) _ (hf i)
    · intro i hi
      let l : J := ⟨i, hi⟩
      apply Finset.card_pos.mpr
      exact ⟨f l, Finset.mem_filter.mpr ⟨hf l,
        (Finset.dvd_prod_of_mem f (Finset.mem_univ l)).trans (dvd_mul_right _ _)⟩⟩
    · intro i hi hn hz'
      apply no_blockDivisors_iff.mpr
      intro p hpi hdvd
      rcases (hp i p hpi).dvd_mul.mp hdvd with hpa | hpd
      · obtain ⟨l, rfl, _⟩ := locate_prime_divisor hp hs hJ hf hi hpi hpa
        exact hn l.property
      · exact no_blockDivisors_iff.mp hz' p hpi hpd

  have choiceProduct_unique {P : ℕ → Finset ℕ} {S J : Finset ℕ} {a₁ a₂ d₁ d₂ : ℕ}
      (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
      (hs : ∀ i ∈ S, ∀ l ∈ S, ∀ p ∈ P i, p ∈ P l → i = l)
      (hJ : J ⊆ S) (ha₁ : a₁ ∈ choiceProducts P J) (ha₂ : a₂ ∈ choiceProducts P J)
      (_hz₁ : ∀ i ∈ J, (blockDivisors P i d₁).card = 0) (hz₂ : ∀ i ∈ J, (blockDivisors P i d₂).card = 0)
      (he : a₁*d₁ = a₂*d₂) : a₁ = a₂ := by
    classical
    obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨g, hgm, rfl⟩ := Finset.mem_image.mp ha₂
    have hf := Fintype.mem_piFinset.mp hfm
    have hg := Fintype.mem_piFinset.mp hgm
    apply Finset.prod_congr rfl
    intro i _
    have hd := (Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans (dvd_mul_right _ d₁)
    rw [he] at hd
    have hq := ((hp i _ (hf i)).dvd_mul.mp hd).resolve_right (no_blockDivisors_iff.mp (hz₂ i i.property) _ (hf i))
    obtain ⟨l, hil, hfl⟩ := locate_prime_divisor hp hs hJ hg (hJ i.property) (hf i) hq
    exact (Subtype.ext hil : i = l) ▸ hfl

  have extract_choiceProduct {P : ℕ → Finset ℕ} {S J : Finset ℕ} {m : ℕ}
      (hp : ∀ i, ∀ p ∈ P i, Nat.Prime p)
      (hs : ∀ i ∈ S, ∀ l ∈ S, ∀ p ∈ P i, p ∈ P l → i = l)
      (hJ : J ⊆ S) (hsf : Squarefree m) (hone : ∀ i ∈ J, (blockDivisors P i m).card = 1) :
      ∃ a d, a ∈ choiceProducts P J ∧ m = a*d ∧ (∀ i ∈ J, (blockDivisors P i d).card = 0) ∧
        d.primeFactors.card + J.card = m.primeFactors.card := by
    classical
    have lone (i : J) : ∃ p, blockDivisors P i m = {p} := Finset.card_eq_one.mp (hone i i.property)
    choose f hsing using lone
    have hmem (i : J) : f i ∈ blockDivisors P i m := by simp [hsing]
    have hf (i : J) : f i ∈ P i := (Finset.mem_filter.mp (hmem i)).1
    have hdiv (i : J) : f i ∣ m := (Finset.mem_filter.mp (hmem i)).2
    let a := ∏ i, f i
    have ha : a ∈ choiceProducts P J := Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
    have hinj : Function.Injective f := by
      intro i l h
      exact Subtype.ext (hs i (hJ i.property) l (hJ l.property) (f i) (hf i) (h ▸ hf l))
    have had : a ∣ m := by
      apply Fintype.prod_dvd_of_isRelPrime _ hdiv
      intro i l h
      exact Nat.coprime_iff_isRelPrime.mp <| (Nat.coprime_primes (hp i _ (hf i)) (hp l _ (hf l))).mpr (hinj.ne h)
    obtain ⟨d, he⟩ := had
    have hc : Nat.Coprime a d := Nat.coprime_of_squarefree_mul (he ▸ hsf)
    refine ⟨a, d, ha, he, ?_, ?_⟩
    · intro i hi
      apply no_blockDivisors_iff.mpr
      intro p hpi hpd
      let l : J := ⟨i, hi⟩
      have hpm : p ∣ m := he ▸ hpd.trans (dvd_mul_left _ _)
      have hm : p ∈ blockDivisors P l m := Finset.mem_filter.mpr ⟨hpi, hpm⟩
      rw [hsing] at hm
      have heq := Finset.mem_singleton.mp hm
      have hpa : p ∣ a := heq ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ l)
      exact Nat.not_coprime_of_dvd_of_dvd (hp i p hpi).one_lt hpa hpd hc
    · rw [he, hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors]
      have hcard : a.primeFactors.card = J.card := (choiceProduct_factors hp hs hJ hf).2
      omega
  -- Greedy enumeration adapted from KcOmegaChainPattern by orangentle.
  let greedyIndex (H : Finset ℕ) : ℕ → ℕ :=
    fun t => Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ H})
      (fun _ gt => sInf {h : ℕ | h ∈ H ∧ gt + 3 ≤ h}) t

  have greedyIndex_zero (H : Finset ℕ) :
      greedyIndex H 0 = sInf {h : ℕ | h ∈ H} := rfl

  have greedyIndex_succ (H : Finset ℕ) (t : ℕ) :
      greedyIndex H (t + 1) = sInf {h : ℕ | h ∈ H ∧ greedyIndex H t + 3 ≤ h} := rfl

  have greedyIndex_gap {H : Finset ℕ} (h0 : 0 ∉ H) {t : ℕ}
      (hmem : greedyIndex H (t + 1) ∈ H) : greedyIndex H t + 3 ≤ greedyIndex H (t + 1) := by
    let S : Set ℕ := {h : ℕ | h ∈ H ∧ greedyIndex H t + 3 ≤ h}
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hz : greedyIndex H (t + 1) = 0 := by
        rw [greedyIndex_succ]
        change sInf S = 0
        rw [hemp, Nat.sInf_empty]
      rw [hz] at hmem
      exact h0 hmem
    exact (Nat.sInf_mem hne).2

  have greedyIndex_increasing {H : Finset ℕ} (h0 : 0 ∉ H) {k : ℕ}
      (hall : ∀ i ∈ Finset.range k, greedyIndex H i ∈ H) {i j : ℕ}
      (hij : i < j) (hjk : j < k) : greedyIndex H i < greedyIndex H j := by
    induction j with
    | zero => omega
    | succ m ih =>
      have hm_mem : greedyIndex H (m + 1) ∈ H := hall (m + 1) (Finset.mem_range.mpr hjk)
      have hstep : greedyIndex H m + 3 ≤ greedyIndex H (m + 1) := greedyIndex_gap h0 hm_mem
      by_cases him : i = m
      · subst him
        omega
      · have him' : i < m := by omega
        have h1 := ih him' (by omega)
        omega

  have greedyIndex_eq_orderEmb {H J : Finset ℕ} {k : ℕ} (h0 : 0 ∉ H)
      (hcard : J.card = k) (hall : ∀ i ∈ Finset.range k, greedyIndex H i ∈ H)
      (himg : (Finset.range k).image (greedyIndex H) = J) :
      ∀ t (ht : t < k), greedyIndex H t = (J.orderEmbOfFin hcard) ⟨t, ht⟩ := by
    let f : Fin k ↪o ℕ :=
      OrderEmbedding.ofStrictMono (fun i : Fin k => greedyIndex H i.val) (fun i j hij =>
        greedyIndex_increasing h0 hall hij j.isLt)
    have hrange : Set.range f = (J : Set ℕ) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, ← himg, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    have heq : ⇑f = ⇑(J.orderEmbOfFin hcard) := Finset.orderEmbOfFin_unique hcard (fun i => by
      have : f i ∈ Set.range f := ⟨i, rfl⟩
      rw [hrange] at this
      exact this) f.strictMono
    intro t ht
    exact congrFun heq ⟨t, ht⟩

  have greedy_image_iff {B k : ℕ} {H J : Finset ℕ}
      (hHsub : H ⊆ Finset.Icc 1 B)
      (hJsub : J ⊆ Finset.Icc 1 B) (hJcard : J.card = k)
      (hJgap : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i) :
      ((∀ i ∈ Finset.range k, greedyIndex H i ∈ H) ∧ (Finset.range k).image (greedyIndex H) = J) ↔
        (J ⊆ H ∧ ∀ i ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j), i ∉ H) := by
    have h0H : 0 ∉ H := fun h => by
      have := Finset.mem_Icc.mp (hHsub h)
      omega
    let e : Fin k ↪o ℕ := J.orderEmbOfFin hJcard
    have he_mem : ∀ t : Fin k, e t ∈ J := fun t => Finset.orderEmbOfFin_mem J hJcard t
    have he_gap : ∀ {a b : Fin k}, a < b → e a + 3 ≤ e b := by
      intro a b hab
      have hlt : e a < e b := e.strictMono hab
      have hne : e a ≠ e b := ne_of_lt hlt
      rcases hJgap (e a) (he_mem a) (e b) (he_mem b) hne with h1 | h2
      · omega
      · omega
    constructor
    · rintro ⟨hall, himg⟩
      have hgr_eq := greedyIndex_eq_orderEmb h0H hJcard hall himg
      constructor
      · intro j hj
        rw [← himg] at hj
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
        exact hall t ht
      · intro i hi hiH
        rcases Finset.mem_filter.mp hi with ⟨_, hgap_i, j₀, hj₀J, hij₀⟩
        have hex : ∃ t : Fin k, i < e t := by
          have hmem_range : j₀ ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hj₀J
          obtain ⟨t, rfl⟩ := hmem_range
          exact ⟨t, hij₀⟩
        let S : Set ℕ := {t : ℕ | ∃ ht : t < k, i < e ⟨t, ht⟩}
        have hSne : S.Nonempty := by
          obtain ⟨⟨t, ht⟩, hlt⟩ := hex
          exact ⟨t, ht, hlt⟩
        let t₀ := sInf S
        obtain ⟨ht₀k, hit₀⟩ := Nat.sInf_mem hSne
        cases ht₀ : t₀ with
        | zero =>
          have hlt0 : i < greedyIndex H 0 := by
            rw [hgr_eq 0 (by omega)]
            have hsub : (⟨t₀, ht₀k⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext ht₀
            rw [← hsub]
            exact hit₀
          have hle0 : greedyIndex H 0 ≤ i := Nat.sInf_le hiH
          omega
        | succ m =>
          have hm_lt : m < k := by omega
          have hnot_lt : ¬ (i < e ⟨m, hm_lt⟩) := by
            intro hlt
            have hmemS : m ∈ S := ⟨hm_lt, hlt⟩
            have hle : t₀ ≤ m := Nat.sInf_le hmemS
            omega
          have hge_m : e ⟨m, hm_lt⟩ ≤ i := by omega
          have hgap_m : i < e ⟨m, hm_lt⟩ ∨ e ⟨m, hm_lt⟩ + 3 ≤ i := hgap_i (e ⟨m, hm_lt⟩) (he_mem ⟨m, hm_lt⟩)
          have hge3 : greedyIndex H m + 3 ≤ i := by
            rw [hgr_eq m hm_lt]
            change e ⟨m, hm_lt⟩ + 3 ≤ i
            omega
          have hle_succ : greedyIndex H (m + 1) ≤ i := by
            rw [greedyIndex_succ]
            exact Nat.sInf_le ⟨hiH, hge3⟩
          have hlt_succ : i < greedyIndex H (m + 1) := by
            rw [hgr_eq (m + 1) (by omega)]
            have hsub : (⟨t₀, ht₀k⟩ : Fin k) = ⟨m + 1, by omega⟩ := Fin.ext ht₀
            rw [← hsub]
            exact hit₀
          omega
    · rintro ⟨hJH, hZdisj⟩
      have hgr_eq : ∀ t (ht : t < k), greedyIndex H t = e ⟨t, ht⟩ := by
        intro t
        induction t with
        | zero =>
          intro h0k
          have he0H : e ⟨0, h0k⟩ ∈ H := hJH (he_mem ⟨0, h0k⟩)
          have hle : greedyIndex H 0 ≤ e ⟨0, h0k⟩ := Nat.sInf_le he0H
          have hge : e ⟨0, h0k⟩ ≤ greedyIndex H 0 := by
            apply le_csInf ⟨e ⟨0, h0k⟩, he0H⟩
            intro h hh
            by_contra hlt
            have hlt' : h < e ⟨0, h0k⟩ := by omega
            have hlt_all : ∀ j ∈ J, h < j := by
              intro j hj
              have hmem_r : j ∈ Set.range e := by
                rw [Finset.range_orderEmbOfFin]
                exact hj
              obtain ⟨u, rfl⟩ := hmem_r
              have h0le : (⟨0, h0k⟩ : Fin k) ≤ u := Nat.zero_le u.val
              have he0le : e ⟨0, h0k⟩ ≤ e u := e.monotone h0le
              omega
            have hmemZ : h ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j) := by
              exact Finset.mem_filter.mpr ⟨hHsub hh, fun j hj => Or.inl (hlt_all j hj), e ⟨0, h0k⟩, he_mem ⟨0, h0k⟩, hlt'⟩
            exact hZdisj h hmemZ hh
          omega
        | succ m ih =>
          intro hm1k
          have hm_eq : greedyIndex H m = e ⟨m, by omega⟩ := ih (by omega)
          have hstep : greedyIndex H m + 3 ≤ e ⟨m + 1, hm1k⟩ := by
            rw [hm_eq]
            exact he_gap (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm1k⟩ by simp)
          have he_m1H : e ⟨m + 1, hm1k⟩ ∈ H := hJH (he_mem ⟨m + 1, hm1k⟩)
          have hle : greedyIndex H (m + 1) ≤ e ⟨m + 1, hm1k⟩ := by
            rw [greedyIndex_succ]
            exact Nat.sInf_le ⟨he_m1H, hstep⟩
          have hge : e ⟨m + 1, hm1k⟩ ≤ greedyIndex H (m + 1) := by
            rw [greedyIndex_succ]
            have hne : ({h : ℕ | h ∈ H ∧ greedyIndex H m + 3 ≤ h}).Nonempty := ⟨e ⟨m + 1, hm1k⟩, he_m1H, hstep⟩
            apply le_csInf hne
            rintro h ⟨hhH, hhge⟩
            by_contra hlt
            have hlt' : h < e ⟨m + 1, hm1k⟩ := by omega
            have hgap_all : ∀ j ∈ J, h < j ∨ j + 3 ≤ h := by
              intro j hj
              have hmem_r : j ∈ Set.range e := by
                rw [Finset.range_orderEmbOfFin]
                exact hj
              obtain ⟨u, rfl⟩ := hmem_r
              by_cases hum : u.val ≤ m
              · right
                have hule : u ≤ ⟨m, by omega⟩ := hum
                have heule : e u ≤ e ⟨m, by omega⟩ := e.monotone hule
                rw [hm_eq] at hhge
                omega
              · left
                have hm1le : (⟨m + 1, hm1k⟩ : Fin k) ≤ u := by
                  show m + 1 ≤ u.val
                  omega
                have hem1le : e ⟨m + 1, hm1k⟩ ≤ e u := e.monotone hm1le
                omega
            have hmemZ : h ∈ (Finset.Icc 1 B).filter (fun i => (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j) :=
              Finset.mem_filter.mpr ⟨hHsub hhH, hgap_all, e ⟨m + 1, hm1k⟩, he_mem ⟨m + 1, hm1k⟩, hlt'⟩
            exact hZdisj h hmemZ hhH
          omega
      constructor
      · intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        rw [hgr_eq i hik]
        exact hJH (he_mem ⟨i, hik⟩)
      · ext x
        simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩
          rw [hgr_eq i hi]
          exact he_mem ⟨i, hi⟩
        · intro hx
          have hmem_r : x ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hx
          obtain ⟨⟨i, hi⟩, rfl⟩ := hmem_r
          exact ⟨i, hi, hgr_eq i hi⟩

  let spacedChains (B k : ℕ) : Finset (Finset ℕ) :=
    (Finset.powersetCard k (Finset.Icc 1 B)).filter (fun J =>
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 3 ≤ i - j ∨ 3 ≤ j - i)

  let excludedIndices (B : ℕ) (J : Finset ℕ) : Finset ℕ :=
    (Finset.Icc 1 B).filter (fun i =>
      (∀ j ∈ J, i < j ∨ j + 3 ≤ i) ∧ ∃ j ∈ J, i < j)

  have recover_chain {B k : ℕ} {H J : Finset ℕ} (hHsub : H ⊆ Finset.Icc 1 B)
      (hJ : J ∈ spacedChains B k) (hJH : J ⊆ H) (hdis : ∀ i ∈ excludedIndices B J, i ∉ H) :
      J = (Finset.range k).image (greedyIndex H) := by
    obtain ⟨hs, hgap⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
    exact ((greedy_image_iff hHsub hsub hcard hgap).mpr ⟨hJH, hdis⟩).2.symm

  have construct_chain {B k : ℕ} {H : Finset ℕ} (hHsub : H ⊆ Finset.Icc 1 B)
      (hall : ∀ i ∈ Finset.range k, greedyIndex H i ∈ H) :
      ∃ J ∈ spacedChains B k, J ⊆ H ∧ ∀ i ∈ excludedIndices B J, i ∉ H := by
    let J := (Finset.range k).image (greedyIndex H)
    have h0 : 0 ∉ H := fun hm => by have := (Finset.mem_Icc.mp (hHsub hm)).1; omega
    have hJH : J ⊆ H := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact hall i hi
    have hsep {i j : ℕ} (hij : i < j) (hj : j < k) : greedyIndex H i + 3 ≤ greedyIndex H j := by
      cases j with
      | zero => omega
      | succ m =>
        have hlast := greedyIndex_gap h0 (hall (m+1) (Finset.mem_range.mpr hj))
        by_cases he : i = m
        · simpa [he] using hlast
        · have hlt := greedyIndex_increasing h0 hall (show i < m by omega) (show m < k by omega)
          omega
    have hinj : Set.InjOn (greedyIndex H) (Finset.range k) := by
      intro i hi j hj heq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with hij | hij | hji
      · have := hsep hij hj'; omega
      · exact hij
      · have := hsep hji hi'; omega
    have hcard : J.card = k := (Finset.card_image_of_injOn hinj).trans (Finset.card_range k)
    have hgap : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 3 ≤ x - y ∨ 3 ≤ y - x := by
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := hsep hij (Finset.mem_range.mp hj); omega
      · contradiction
      · have := hsep hji (Finset.mem_range.mp hi); omega
    have hsub := Finset.Subset.trans hJH hHsub
    refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hgap⟩, ?_⟩
    exact (greedy_image_iff hHsub hsub hcard hgap).mp ⟨hall, rfl⟩
  have sum_eq_zero_of_no_witness (C : Finset (Finset ℕ)) (A : Finset ℕ → Finset ℕ)
      (D : ℕ → Finset ℕ) (V : Finset ℕ → ℕ → ℕ → ℝ) (G : Finset ℕ → ℕ → ℕ → Prop)
      (hV : ∀ J ∈ C, ∀ a ∈ A J, ∀ d ∈ D a, V J a d = if G J a d then 1 else 0)
      (hn : ∀ J a d, ¬ G J a d) :
      (∑ J ∈ C, ∑ a ∈ A J, ∑ d ∈ D a, V J a d) = 0 := by
    apply Finset.sum_eq_zero
    intro J hJ
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro d hd
    rw [hV J hJ a ha d hd, ite_eq_right (hn J a d)]
  have sum_eq_one_of_unique_witness (C : Finset (Finset ℕ)) (A : Finset ℕ → Finset ℕ)
      (D : ℕ → Finset ℕ) (V : Finset ℕ → ℕ → ℕ → ℝ) (G : Finset ℕ → ℕ → ℕ → Prop)
      (hV : ∀ J ∈ C, ∀ a ∈ A J, ∀ d ∈ D a, V J a d = if G J a d then 1 else 0)
      (J0 : Finset ℕ) (a0 d0 : ℕ) (hJC : J0 ∈ C) (haA : a0 ∈ A J0) (hdD : d0 ∈ D a0)
      (hG : G J0 a0 d0) (huniq : ∀ J a d, G J a d → J = J0 ∧ a = a0 ∧ d = d0) :
      (∑ J ∈ C, ∑ a ∈ A J, ∑ d ∈ D a, V J a d) = 1 := by
    rw [Finset.sum_eq_single_of_mem J0 hJC]
    · rw [Finset.sum_eq_single_of_mem a0 haA]
      · rw [Finset.sum_eq_single_of_mem d0 hdD]
        · rw [hV J0 hJC a0 haA d0 hdD, ite_eq_left hG]
        · intro d hd hne
          rw [hV J0 hJC a0 haA d hd, ite_eq_right (fun hg => hne (huniq J0 a0 d hg).2.2)]
      · intro a ha hne
        apply Finset.sum_eq_zero
        intro d hd
        rw [hV J0 hJC a ha d hd, ite_eq_right (fun hg => hne (huniq J0 a d hg).2.1)]
    · intro J hJ hne
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro d hd
      rw [hV J hJ a ha d hd, ite_eq_right (fun hg => hne (huniq J a d hg).1)]
  intro b x lam ζ B k j _ _ hlam _ _ hx _ _ hj hcap hgap P count Hn gr chains AJ ZJ cstar cJ W n hn _
  let A (J : Finset ℕ) := (AJ J).filter (fun a => a ∣ n)
  let D (a : ℕ) := Finset.range (n/a + 1)
  let outer (m d : ℕ) : Prop := 1 ≤ d ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧ d ∣ m ∧
    Nat.Prime (m/d) ∧ x^(1/2:ℝ) < ((m/d : ℕ) : ℝ)
  let star (J : Finset ℕ) (d : ℕ) : Prop := Squarefree d ∧
    d.primeFactors.card + k = j - 1 ∧ Nat.Coprime d b.natAbs ∧ (d:ℝ) ≤ x^(1/5:ℝ) ∧
    ∀ i ∈ J ∪ ZJ J, count i d = 0
  let good (J : Finset ℕ) (a d : ℕ) : Prop :=
    J ∈ chains ∧ a ∈ A J ∧ d ∈ D a ∧ outer (n/a) d ∧ star J d
  let V (J : Finset ℕ) (a d : ℕ) : ℝ := if outer (n/a) d then cstar J d else 0
  have hW : W n = ∑ J ∈ chains, ∑ a ∈ A J, ∑ d ∈ D a, V J a d := rfl
  have hV : ∀ J ∈ chains, ∀ a ∈ A J, ∀ d ∈ D a,
      V J a d = @ite ℝ (good J a d) (Classical.propDecidable _) 1 0 := by
    intro J hJ a ha d hd
    change (if outer (n/a) d then (if star J d then 1 else 0) else 0 : ℝ) = _
    by_cases ho : outer (n/a) d <;> simp [good, hJ, ha, hd, ho]
  have Hsub (m : ℕ) : Hn m ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
  have chain_info {J : Finset ℕ} (hJ : J ∈ chains) : J ⊆ Finset.Icc 1 B ∧ J.card = k :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1
  have hc {i m : ℕ} (hm : 0 < m) : count i m = (blockDivisors P i m).card :=
    blockCount_eq_card (b := b) (lam := lam) (i := i) hm
  have hprime : ∀ i, ∀ p ∈ P i, Nat.Prime p :=
    fun i p hp => prime_of_mem_block (b := b) (lam := lam) (i := i) hp
  have hsep : ∀ i ∈ Finset.Icc 1 B, ∀ l ∈ Finset.Icc 1 B, ∀ p ∈ P i, p ∈ P l → i = l := by
    intro i _ l _ p hi hl
    by_contra hne
    exact Finset.disjoint_left.mp (blocks_disjoint (b := b) hlam hne) hi hl
  have cofactor_lt_threshold {J : Finset ℕ} {a d : ℕ} (hJ : J ∈ chains) (ha : a ∈ AJ J)
      (hd : (d:ℝ) ≤ x^(1/5:ℝ)) : ((a*d : ℕ) : ℝ) < x^(1/2:ℝ) := by
    have hbase := choiceProduct_le (b := b) (a := a) hlam (chain_info hJ).1 ha
    have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hcap 2
    have hprod := mul_le_mul (hbase.trans hpow) hd (Nat.cast_nonneg d) (sq_nonneg _)
    simpa only [Nat.cast_mul] using hprod.trans_lt hgap
  have active_factorization {J : Finset ℕ} {a d : ℕ} (hg : good J a d) :
      n = (a*d)*((n/a)/d) ∧ Nat.Prime ((n/a)/d) ∧ (a*d : ℕ) ≠ 0 ∧
      ((a*d : ℕ) : ℝ) < x^(1/2:ℝ) ∧ x^(1/2:ℝ) < (((n/a)/d : ℕ) : ℝ) ∧
      J = (Finset.range k).image (gr (a*d)) ∧ Squarefree n ∧ n.primeFactors.card = j := by
    obtain ⟨hJ, hA, _, houter, hstar⟩ := hg
    obtain ⟨ha, han⟩ := Finset.mem_filter.mp hA
    obtain ⟨hdpos, hdsmall, hdm, hq, hqbig⟩ := houter
    obtain ⟨hsd, hdc, _, _, hzone⟩ := hstar
    obtain ⟨hsub, hcard⟩ := chain_info hJ
    let q := (n/a)/d
    have hdec : n = (a*d)*q := by
      calc
        n = a * (n/a) := (Nat.mul_div_cancel' han).symm
        _ = a * (d*q) := congrArg (a * ·) (Nat.mul_div_cancel' hdm).symm
        _ = (a*d)*q := (Nat.mul_assoc _ _ _).symm
    have hne : a*d ≠ 0 := by
      intro h
      rw [h, Nat.zero_mul] at hdec
      omega
    have hsmall := cofactor_lt_threshold hJ ha hdsmall
    have hlt : a*d < q := by exact_mod_cast hsmall.trans hqbig
    have hadq : Nat.Coprime (a*d) q :=
      (hq.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h))).symm
    have hz (i : ℕ) (hi : i ∈ J ∪ ZJ J) : (blockDivisors P i d).card = 0 :=
      (hc hdpos).symm.trans (hzone i hi)
    obtain ⟨hcop, hsa, hac, hhit, hmiss⟩ :=
      factors_of_choice_mul hprime hsep hsub ha (fun i hi => hz i (Finset.mem_union_left _ hi))
    have hJH : J ⊆ Hn (a*d) := by
      intro i hi
      apply Finset.mem_filter.mpr
      exact ⟨hsub hi, (hc (Nat.pos_of_ne_zero hne)).symm ▸ hhit i hi⟩
    have hdis : ∀ i ∈ ZJ J, i ∉ Hn (a*d) := by
      intro i hi hH
      obtain ⟨hiS, hiAll, _⟩ := Finset.mem_filter.mp hi
      have hiJ : i ∉ J := by
        intro hm
        rcases hiAll i hm with h | h <;> omega
      have h0 := hmiss i hiS hiJ (hz i (Finset.mem_union_right _ hi))
      have hH' : 1 ≤ count i (a*d) := (Finset.mem_filter.mp hH).2
      rw [hc (Nat.pos_of_ne_zero hne), h0] at hH'
      omega
    have horder : J = (Finset.range k).image (gr (a*d)) :=
      recover_chain (B := B) (k := k) (Hsub (a*d)) hJ hJH hdis
    refine ⟨hdec, hq, hne, hsmall, hqbig, horder, ?_, ?_⟩
    · rw [hdec]
      exact (Nat.squarefree_mul hadq).mpr ⟨(Nat.squarefree_mul hcop).mpr ⟨hsa, hsd⟩, hq.squarefree⟩
    · rw [hdec, hadq.primeFactors_mul, Finset.card_union_of_disjoint hadq.disjoint_primeFactors,
          hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
          hq.primeFactors, Finset.card_singleton, hac, hcard]
      omega
  have unique_good {J K : Finset ℕ} {a d u v : ℕ} (h₁ : good J a d) (h₂ : good K u v) :
      J = K ∧ a = u ∧ d = v := by
    obtain ⟨hn₁, hp₁, hpos₁, hlt₁, _, hJ, _⟩ := active_factorization h₁
    obtain ⟨hn₂, hp₂, _, _, hlt₂, hK, _⟩ := active_factorization h₂
    -- The second large prime cannot divide the first small cofactor.
    have hlt : a*d < (n/u)/v := by exact_mod_cast hlt₁.trans hlt₂
    have hnd : ¬ (n/u)/v ∣ a*d :=
      fun hd => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos₁) hd)
    have hdiv : (n/u)/v ∣ (a*d)*((n/a)/d) := by
      calc
        (n/u)/v ∣ (u*v)*((n/u)/v) := dvd_mul_left _ _
        _ = n := hn₂.symm
        _ = (a*d)*((n/a)/d) := hn₁
    have hq := (Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp ((hp₂.dvd_mul.mp hdiv).resolve_left hnd)
    have he : a*d = u*v := by
      apply Nat.eq_of_mul_eq_mul_right hp₁.pos
      calc
        (a*d)*((n/a)/d) = n := hn₁.symm
        _ = (u*v)*((n/u)/v) := hn₂
        _ = (u*v)*((n/a)/d) := by rw [hq]
    have hJK : J = K := hJ.trans ((congrArg (fun m => (Finset.range k).image (gr m)) he).trans hK.symm)
    cases hJK
    have zero_selected {w z : ℕ} (h : good J w z) : ∀ i ∈ J, (blockDivisors P i z).card = 0 := by
      intro i hi
      obtain ⟨_, _, _, hout, hstar⟩ := h
      rw [← hc hout.1]
      exact hstar.2.2.2.2 i (Finset.mem_union_left _ hi)
    have ha : a = u := choiceProduct_unique hprime hsep (chain_info h₁.1).1
      (Finset.mem_filter.mp h₁.2.1).1 (Finset.mem_filter.mp h₂.2.1).1
      (zero_selected h₁) (zero_selected h₂) he
    subst u
    exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero (fun hz => hpos₁ (by rw [hz, Nat.zero_mul]))) he⟩
  have weight_one (J : Finset ℕ) (a d : ℕ) (hg : good J a d) : W n = 1 := by
    rw [hW]
    exact sum_eq_one_of_unique_witness chains A D V good hV J a d hg.1 hg.2.1 hg.2.2.1 hg
      (fun _ _ _ hw => unique_good hw hg)
  constructor
  · by_cases hex : ∃ J a d, good J a d
    · obtain ⟨J, a, d, hg⟩ := hex
      exact ⟨Or.inr (weight_one J a d hg), fun _ => (active_factorization hg).2.2.2.2.2.2⟩
    · have hw : W n = 0 := by
        rw [hW]
        exact sum_eq_zero_of_no_witness chains A D V good hV (fun J a d hg => hex ⟨J, a, d, hg⟩)
      exact ⟨Or.inl hw, fun h => (h hw).elim⟩
  -- Recover a contributing term from the prescribed factorization.
  intro d0 q he hp hlarge hsmall hcop hsf hcard hgr hle
  have hd0 : 0 < d0 := Nat.pos_of_mul_pos_right (he ▸ hn)
  obtain ⟨J, hJ, hJH, hZH⟩ := construct_chain (B := B) (k := k) (Hsub d0) hgr
  have hinfo := chain_info hJ
  have hone : ∀ i ∈ J, (blockDivisors P i d0).card = 1 := by
    intro i hi
    rw [← hc hd0]
    exact le_antisymm (hle i (hinfo.1 hi)) (Finset.mem_filter.mp (hJH hi)).2
  obtain ⟨a, d, ha, had, hzero, hcnt⟩ := extract_choiceProduct hprime hsep hinfo.1 hsf hone
  have hadpos : 0 < a * d := had ▸ hd0
  have haPos := Nat.pos_of_mul_pos_right hadpos
  have hdPos := Nat.pos_of_mul_pos_left hadpos
  have hdvd : d ∣ d0 := had ▸ dvd_mul_left _ _
  have hna : n = a * (d * q) := by rw [he, had, Nat.mul_assoc]
  have hdiv : n / a = d * q := by rw [hna, Nat.mul_div_cancel_left _ haPos]
  have hqdiv : (n / a) / d = q := by rw [hdiv, Nat.mul_div_cancel_left _ hdPos]
  have hdd : d ∣ n / a := hdiv ▸ dvd_mul_right _ _
  have hsize : (d : ℝ) ≤ x^(1/5:ℝ) := by
    exact (show (d : ℝ) ≤ (d0 : ℝ) by exact_mod_cast Nat.le_of_dvd hd0 hdvd).trans hsmall
  have hnDivPos : 0 < n / a := hdiv ▸ Nat.mul_pos hdPos hp.pos
  apply weight_one J a d
  refine ⟨hJ, Finset.mem_filter.mpr ⟨ha, ⟨d * q, hna⟩⟩, ?_, ?_, ?_⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hnDivPos hdd))
  · exact ⟨hdPos, hsize, hdd, hqdiv ▸ hp, hqdiv ▸ hlarge⟩
  · refine ⟨Squarefree.squarefree_of_dvd hdvd hsf, ?_, hcop.coprime_dvd_left hdvd, hsize, ?_⟩
    · simpa only [hinfo.2, hcard] using hcnt
    · intro i hi
      rw [hc hdPos]
      rcases Finset.mem_union.mp hi with hij | hiz
      · exact hzero i hij
      · have hnot := hZH i hiz
        have hiB := (Finset.mem_filter.mp hiz).1
        have hempty : count i d0 = 0 := by
          by_contra! h
          exact hnot (Finset.mem_filter.mpr ⟨hiB, Nat.pos_of_ne_zero h⟩)
        have hinc : blockDivisors P i d ⊆ blockDivisors P i d0 := by
          intro p hpd
          obtain ⟨hpi, hdivp⟩ := Finset.mem_filter.mp hpd
          exact Finset.mem_filter.mpr ⟨hpi, hdivp.trans hdvd⟩
        exact Nat.eq_zero_of_le_zero (Finset.card_le_card hinc |>.trans_eq ((hc hd0).symm.trans hempty))
