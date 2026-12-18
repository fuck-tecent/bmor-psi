import Mathlib

open Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def sf3_mu (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)

lemma sf3_mu_abs (n : ℕ) : |sf3_mu n| ≤ 1 := by
  unfold sf3_mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma sf3_mu_sq_eq_sum_sq_dvd {n M : ℕ} (hn : 1 ≤ n) (hM : n ≤ M ^ 2) :
    (sf3_mu n) ^ 2 = ∑ r ∈ Icc 1 M, if r ^ 2 ∣ n then sf3_mu r else 0 := by
  have hn0 : n ≠ 0 := by omega
  let b : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hb_pos : 0 < b := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have hb_fac (p : ℕ) : b.factorization p = n.factorization p / 2 := by
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
      Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ n.primeFactors, (q ^ (n.factorization q / 2)).factorization p =
        if q = p then n.factorization p / 2 else 0 := by
      intro q hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hp
    · rfl
    · have hzero : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      simp [hzero]
  have hdvd_iff (r : ℕ) : r ^ 2 ∣ n ↔ r ∣ b := by
    constructor
    · intro hr
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hr
        exact hn0 (zero_dvd_iff.mp hr)
      rw [← Nat.factorization_le_iff_dvd hr0 hb_ne]
      intro p
      rw [hb_fac p]
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr0) hn0).mpr hr p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · intro hr
      have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hb_ne hr
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr0) hn0]
      intro p
      have hle := (Nat.factorization_le_iff_dvd hr0 hb_ne).mpr hr p
      rw [hb_fac p] at hle
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      omega
  have hb_sq_dvd : b ^ 2 ∣ n := (hdvd_iff b).mpr dvd_rfl
  have hb_le : b ≤ M := by
    have hb2 : b ^ 2 ≤ M ^ 2 := (Nat.le_of_dvd hn hb_sq_dvd).trans hM
    nlinarith
  have hsum : (∑ r ∈ Icc 1 M, if r ^ 2 ∣ n then sf3_mu r else 0) = ∑ r ∈ b.divisors, sf3_mu r := by
    simp_rw [hdvd_iff]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hr⟩; exact ⟨hr, hb_ne⟩
    · rintro ⟨hr, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hr hb_pos, (Nat.le_of_dvd hb_pos hr).trans hb_le⟩, hr⟩
  rw [hsum]
  have hzeta : (∑ r ∈ b.divisors, sf3_mu r) = if b = 1 then 1 else 0 := by
    have hz : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) b) =
        (if b = 1 then 1 else 0) := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
      simp [ArithmeticFunction.one_apply]
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hz
    have hcast : (∑ r ∈ b.divisors, sf3_mu r) =
        ((∑ r ∈ b.divisors, ArithmeticFunction.moebius r : ℤ) : ℝ) := by
      unfold sf3_mu; push_cast; rfl
    rw [hcast, hz]
    split_ifs <;> simp
  rw [hzeta]
  have hsqf : b = 1 ↔ Squarefree n := by
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    constructor
    · intro hb1 p
      have hbp : b.factorization p = 0 := by rw [hb1, Nat.factorization_one]; simp
      rw [hb_fac p] at hbp
      omega
    · intro hle
      apply Nat.eq_of_factorization_eq hb_ne one_ne_zero
      intro p
      rw [hb_fac p, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply]
      have := hle p
      omega
  by_cases hsf : Squarefree n
  · rw [ite_eq_left (hsqf.mpr hsf)]
    unfold sf3_mu
    exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf)
  · rw [ite_eq_right (fun h => hsf (hsqf.mp h))]
    unfold sf3_mu
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    norm_num

lemma sf3_nat_floor_div {y : ℝ} (hy : 0 ≤ y) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    k * d ≤ ⌊y⌋₊ ↔ k ≤ ⌊y / (d : ℝ)⌋₊ := by
  have hd' : (0 : ℝ) < d := by positivity
  rw [Nat.le_floor_iff hy, Nat.le_floor_iff (div_nonneg hy hd'.le), le_div_iff₀ hd']
  exact_mod_cast Iff.rfl

lemma sf3_count_dvd_Ioc (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) {d : ℕ} (hd : 0 < d) :
    (((Ioc ⌊x⌋₊ ⌊x + u⌋₊).filter (fun n => d ∣ n)).card : ℝ) =
      (⌊(x + u) / (d : ℝ)⌋ : ℝ) - (⌊x / (d : ℝ)⌋ : ℝ) := by
  have hxu : 0 ≤ x + u := add_nonneg hx hu
  have heq : (Ioc ⌊x⌋₊ ⌊x + u⌋₊).filter (fun n => d ∣ n) =
      (Ioc ⌊x / (d : ℝ)⌋₊ ⌊(x + u) / (d : ℝ)⌋₊).image (fun k => k * d) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, mul_comm k d⟩
      · rw [mul_comm] at h1; exact not_le.mp fun h => h1.not_ge ((sf3_nat_floor_div hx hd k).mpr h)
      · rw [mul_comm] at h2; exact (sf3_nat_floor_div hxu hd k).mp h2
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_left d k⟩
      · exact not_le.mp fun h => h1.not_ge ((sf3_nat_floor_div hx hd k).mp h)
      · exact (sf3_nat_floor_div hxu hd k).mpr h2
  rw [heq, card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab)]
  rw [Nat.card_Ioc]
  have hmono : ⌊x / (d : ℝ)⌋₊ ≤ ⌊(x + u) / (d : ℝ)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu) (Nat.cast_nonneg d))
  rw [Nat.cast_sub hmono]
  have hf1 : (⌊(x + u) / (d : ℝ)⌋₊ : ℝ) = (⌊(x + u) / (d : ℝ)⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg hxu (Nat.cast_nonneg d))
  have hf2 : (⌊x / (d : ℝ)⌋₊ : ℝ) = (⌊x / (d : ℝ)⌋ : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor (div_nonneg hx (Nat.cast_nonneg d))
  rw [hf1, hf2]

lemma sf3_inv_sq_sum_le (K L : ℕ) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑ r ∈ Ioc K L, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have heq : Ioc K L = (Ico K L).image (fun k => k + 1) := by
    ext r
    simp only [mem_Ioc, mem_image, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨r - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
  rw [heq, sum_image (fun a _ b _ hab => by omega)]
  have h1 (k : ℕ) (hk : K ≤ k) : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [Nat.cast_add, Nat.cast_one]
    rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  calc
    ∑ k ∈ Ico K L, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Ico K L, (-(1 / ((k + 1 : ℕ) : ℝ)) - -(1 / (k : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have := h1 k (mem_Ico.mp hk).1
        linarith
    _ = -(1 / (L : ℝ)) - -(1 / (K : ℝ)) := by
        have := sum_Ico_sub (fun n : ℕ => -(1 / (n : ℝ))) hKL
        simpa only [Nat.cast_add, Nat.cast_one] using this
    _ ≤ 1 / (K : ℝ) := by
        have : 0 ≤ (1 : ℝ) / (L : ℝ) := by positivity
        linarith

lemma sf3_zeta_two_inv :
    Tendsto (fun K : ℕ => ∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else sf3_mu n / (n : ℝ) ^ 2
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else 1 / (n : ℝ) ^ 2
  have hg_eq : g = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by
    ext n; by_cases hn : n = 0 <;> simp [g, hn]
  have hg_has : HasSum g (Real.pi ^ 2 / 6) := hg_eq ▸ hasSum_zeta_two
  have hg_tend : Tendsto (fun K : ℕ => ∑ k ∈ Icc 1 K, g k) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have h1 : ∀ K : ℕ, ∑ k ∈ Icc 1 K, g k = ∑ k ∈ range (K + 1), g k := by
      intro K
      rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ K + 1), sum_range_one]
      have he : Ico 1 (K + 1) = Icc 1 K := by ext n; simp only [mem_Ico, mem_Icc]; omega
      simp [g, he]
    simp_rw [h1]
    exact hg_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hprod : Tendsto (fun K : ℕ => (∑ r ∈ Icc 1 K, f r) * (∑ k ∈ Icc 1 K, g k)) atTop (𝓝 1) := by
    have hdiff (K : ℕ) (hK : 1 ≤ K) :
        |(∑ r ∈ Icc 1 K, f r) * (∑ k ∈ Icc 1 K, g k) - 1| ≤
          2 * (1 / (Nat.sqrt K : ℝ)) * (Real.pi ^ 2 / 6) := by
      have hsq : (∑ r ∈ Icc 1 K, f r) * (∑ k ∈ Icc 1 K, g k) =
          ∑ p ∈ Icc 1 K ×ˢ Icc 1 K, f p.1 * g p.2 := by
        rw [sum_mul_sum, ← sum_product']
      rw [hsq, ← sum_filter_add_sum_filter_not (Icc 1 K ×ˢ Icc 1 K) (fun p => p.1 * p.2 ≤ K)]
      have hmain : (∑ p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 * p.2 ≤ K), f p.1 * g p.2) = 1 := by
        have hmaps : ∀ p ∈ (Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 * p.2 ≤ K), p.1 * p.2 ∈ Icc 1 K := by
          intro p hp
          obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
          obtain ⟨h1, h2⟩ := mem_product.mp hp1
          exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1, hp2⟩
        rw [← sum_fiberwise_of_maps_to hmaps]
        have hfib (n : ℕ) (hn : n ∈ Icc 1 K) :
            (∑ p ∈ ((Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 * p.2 ≤ K)).filter (fun p => p.1 * p.2 = n),
              f p.1 * g p.2) = (if n = 1 then 1 else 0) := by
          have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
          have hnK : n ≤ K := (mem_Icc.mp hn).2
          have hbij : (((Icc 1 K ×ˢ Icc 1 K).filter (fun p => p.1 * p.2 ≤ K)).filter (fun p => p.1 * p.2 = n)) =
              n.divisors.image (fun d => (d, n / d)) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_product, mem_Icc, mem_image, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨⟨⟨ha1, haK⟩, ⟨hb1, hbK⟩⟩, _⟩, hab⟩
              refine ⟨a, ⟨⟨b, hab.symm⟩, by omega⟩, ?_⟩
              ext
              · rfl
              · simp [← hab, Nat.mul_div_cancel_left _ ha1]
            · rintro ⟨d, ⟨⟨k, hdk⟩, _⟩, hpair⟩
              have hpa : a = d := (congrArg Prod.fst hpair).symm
              have hpb : b = n / d := (congrArg Prod.snd hpair).symm
              rw [hpa, hpb]
              have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos ⟨k, hdk⟩ (by omega)
              have hdk' : d * (n / d) = n := Nat.mul_div_cancel' ⟨k, hdk⟩
              have hdK : d ≤ K := (Nat.le_of_dvd (by omega) ⟨k, hdk⟩).trans hnK
              have hk1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) ⟨k, hdk⟩) hd1
              have hkK : n / d ≤ K := (Nat.div_le_self n d).trans hnK
              exact ⟨⟨⟨⟨hd1, hdK⟩, ⟨hk1, hkK⟩⟩, hdk'.le.trans hnK⟩, hdk'⟩
          rw [hbij, sum_image (fun d1 _ d2 _ h => congrArg Prod.fst h)]
          have hterm (d : ℕ) (hd : d ∈ n.divisors) :
              f d * g (n / d) = sf3_mu d / (n : ℝ) ^ 2 := by
            obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
            have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hdvd
            have hq0 : n / d ≠ 0 := by
              have := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero hd0)
              omega
            simp only [f, g, hd0, hq0, ↓reduceIte]
            have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hdvd
            field_simp
            rw [← hmul, mul_pow]
            ring
          rw [sum_congr rfl hterm, ← sum_div]
          have hz : (∑ d ∈ n.divisors, sf3_mu d) = if n = 1 then 1 else 0 := by
            have hz' : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n) =
                (if n = 1 then 1 else 0) := by
              rw [ArithmeticFunction.moebius_mul_coe_zeta]; simp [ArithmeticFunction.one_apply]
            rw [ArithmeticFunction.coe_mul_zeta_apply] at hz'
            have hcast : (∑ d ∈ n.divisors, sf3_mu d) =
                ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
              unfold sf3_mu; push_cast; rfl
            rw [hcast, hz']
            split_ifs <;> simp
          rw [hz]
          split_ifs with h1
          · subst h1; norm_num
          · simp
        rw [sum_congr rfl hfib, sum_ite_eq' (Icc 1 K) 1 (fun _ => (1 : ℝ))]
        simp [mem_Icc, hK]
      rw [hmain, add_sub_cancel_left]
      have hsub : (Icc 1 K ×ˢ Icc 1 K).filter (fun p => ¬ p.1 * p.2 ≤ K) ⊆
          (Ioc (Nat.sqrt K) K ×ˢ Icc 1 K) ∪ (Icc 1 K ×ˢ Ioc (Nat.sqrt K) K) := by
        intro ⟨a, b⟩ hp
        obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
        obtain ⟨ha, hb⟩ := mem_product.mp hp1
        rw [not_le] at hp2
        simp only [mem_union, mem_product, mem_Ioc, mem_Icc]
        by_cases ha' : Nat.sqrt K < a
        · left; exact ⟨⟨ha', (mem_Icc.mp ha).2⟩, mem_Icc.mp hb⟩
        · right
          have ha_le : a ≤ Nat.sqrt K := by omega
          have hb' : Nat.sqrt K < b := by
            by_contra hb_le
            have hb_le' : b ≤ Nat.sqrt K := by omega
            have h1 : a * b ≤ Nat.sqrt K * Nat.sqrt K := Nat.mul_le_mul ha_le hb_le'
            have h2 : a * b ≤ K := h1.trans (Nat.sqrt_le K)
            linarith
          exact ⟨mem_Icc.mp ha, ⟨hb', (mem_Icc.mp hb).2⟩⟩
      have hnorm_le : ∀ p : ℕ × ℕ, ‖f p.1 * g p.2‖ ≤ g p.1 * g p.2 := by
        intro ⟨a, b⟩
        rw [Real.norm_eq_abs, abs_mul]
        have hgb : 0 ≤ g b := by by_cases hb : b = 0 <;> (simp [g, hb]; try positivity)
        rw [abs_of_nonneg hgb]
        refine mul_le_mul_of_nonneg_right ?_ hgb
        by_cases ha : a = 0
        · simp [f, g, ha]
        · simp only [f, g, ha, ↓reduceIte, abs_div, abs_sq, abs_of_nonneg (sq_nonneg (a : ℝ))]
          exact div_le_div_of_nonneg_right (sf3_mu_abs a) (sq_nonneg _)
      have hgs : ∀ s : Finset (ℕ × ℕ), ‖∑ p ∈ s, f p.1 * g p.2‖ ≤ ∑ p ∈ s, g p.1 * g p.2 :=
        fun s => (norm_sum_le s _).trans (sum_le_sum fun p _ => hnorm_le p)
      refine (hgs _).trans ((sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
        by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> simp [g, h1, h2] <;> positivity)).trans ?_)
      have hunion : ∑ p ∈ (Ioc (Nat.sqrt K) K ×ˢ Icc 1 K) ∪ (Icc 1 K ×ˢ Ioc (Nat.sqrt K) K),
          g p.1 * g p.2 ≤
          ∑ p ∈ Ioc (Nat.sqrt K) K ×ˢ Icc 1 K, g p.1 * g p.2 +
          ∑ p ∈ Icc 1 K ×ˢ Ioc (Nat.sqrt K) K, g p.1 * g p.2 := by
        have h := Finset.sum_union_inter (s₁ := Ioc (Nat.sqrt K) K ×ˢ Icc 1 K)
          (s₂ := Icc 1 K ×ˢ Ioc (Nat.sqrt K) K) (f := fun p : ℕ × ℕ => g p.1 * g p.2)
        have hnn : 0 ≤ ∑ p ∈ (Ioc (Nat.sqrt K) K ×ˢ Icc 1 K) ∩ (Icc 1 K ×ˢ Ioc (Nat.sqrt K) K),
            g p.1 * g p.2 := sum_nonneg fun p _ => by
          by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> (simp [g, h1, h2]; try positivity)
        linarith
      refine hunion.trans ?_
      have hsqrt1 : 1 ≤ Nat.sqrt K := Nat.sqrt_pos.mpr hK
      have hsqrtK : Nat.sqrt K ≤ K := Nat.sqrt_le_self K
      have hsq1 : (∑ d ∈ Ioc (Nat.sqrt K) K, g d) ≤ 1 / (Nat.sqrt K : ℝ) := by
        calc
          ∑ d ∈ Ioc (Nat.sqrt K) K, g d
            = ∑ d ∈ Ioc (Nat.sqrt K) K, (1 : ℝ) / (d : ℝ) ^ 2 := by
              refine sum_congr rfl fun d hd => ?_
              have hd0 : d ≠ 0 := by have := (mem_Ioc.mp hd).1; omega
              simp [g, hd0]
          _ ≤ 1 / (Nat.sqrt K : ℝ) := sf3_inv_sq_sum_le (Nat.sqrt K) K hsqrt1 hsqrtK
      have hsq2 : (∑ k ∈ Icc 1 K, g k) ≤ Real.pi ^ 2 / 6 := by
        rw [← hg_has.tsum_eq]
        exact hg_has.summable.sum_le_tsum _ fun n _ => by
          by_cases hn : n = 0 <;> (simp [g, hn]; try positivity)
      have hg_nn (n : ℕ) : 0 ≤ g n := by
        by_cases hn : n = 0 <;> (simp [g, hn]; try positivity)
      have hs1 : (∑ p ∈ Ioc (Nat.sqrt K) K ×ˢ Icc 1 K, g p.1 * g p.2) ≤
          (1 / (Nat.sqrt K : ℝ)) * (Real.pi ^ 2 / 6) := by
        rw [Finset.sum_product, ← sum_mul_sum]
        exact mul_le_mul hsq1 hsq2 (sum_nonneg fun _ _ => hg_nn _) (by positivity)
      have hs2 : (∑ p ∈ Icc 1 K ×ˢ Ioc (Nat.sqrt K) K, g p.1 * g p.2) ≤
          (1 / (Nat.sqrt K : ℝ)) * (Real.pi ^ 2 / 6) := by
        rw [Finset.sum_product, ← sum_mul_sum, mul_comm]
        exact mul_le_mul hsq1 hsq2 (sum_nonneg fun _ _ => hg_nn _) (by positivity)
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun K : ℕ => 2 * (1 / (Nat.sqrt K : ℝ)) * (Real.pi ^ 2 / 6))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK
      exact hdiff K hK
    · have hsqrt : Tendsto (fun K : ℕ => (Nat.sqrt K : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun n hn =>
          Nat.le_sqrt.mpr hn⟩)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt).const_mul (2 : ℝ)).mul_const (Real.pi ^ 2 / 6)
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hdiv := hprod.div hg_tend hpi
  have heq : (fun K : ℕ => ((∑ r ∈ Icc 1 K, f r) * (∑ k ∈ Icc 1 K, g k)) / (∑ k ∈ Icc 1 K, g k)) =ᶠ[atTop]
      (fun K : ℕ => ∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hpos : 0 < ∑ k ∈ Icc 1 K, g k := by
      refine lt_of_lt_of_le (show (0 : ℝ) < g 1 by simp [g]) ?_
      exact single_le_sum (fun k _ => by by_cases hk : k = 0 <;> (simp [g, hk]; try positivity))
        (mem_Icc.mpr ⟨le_rfl, hK⟩)
    rw [mul_div_cancel_right₀ _ hpos.ne']
    refine sum_congr rfl fun r hr => ?_
    have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
    simp [f, hr0]
  rw [show (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 by ring] at hdiv
  exact hdiv.congr' heq

lemma sf3_zeta_two_tail {K : ℕ} (hK : 1 ≤ K) :
    |6 / Real.pi ^ 2 - ∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2| ≤ 1 / (K : ℝ) := by
  have hL (L : ℕ) (hKL : K ≤ L) :
      |(∑ r ∈ Icc 1 L, sf3_mu r / (r : ℝ) ^ 2) - (∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2)| ≤ 1 / (K : ℝ) := by
    have heq : (∑ r ∈ Icc 1 L, sf3_mu r / (r : ℝ) ^ 2) - (∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2) =
        ∑ r ∈ Ioc K L, sf3_mu r / (r : ℝ) ^ 2 := by
      have hs : Icc 1 L \ Icc 1 K = Ioc K L := by ext n; simp; omega
      have hsub : Icc 1 K ⊆ Icc 1 L := Icc_subset_Icc_right hKL
      rw [← sum_sdiff hsub, add_sub_cancel_right, hs]
    rw [heq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ r ∈ Ioc K L, |sf3_mu r / (r : ℝ) ^ 2|
        ≤ ∑ r ∈ Ioc K L, (1 : ℝ) / (r : ℝ) ^ 2 := by
          refine sum_le_sum fun r _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
          exact div_le_div_of_nonneg_right (sf3_mu_abs r) (sq_nonneg _)
      _ ≤ 1 / (K : ℝ) := sf3_inv_sq_sum_le K L hK hKL
  have hlim : Tendsto (fun L : ℕ => |(∑ r ∈ Icc 1 L, sf3_mu r / (r : ℝ) ^ 2) -
      (∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2)|) atTop
      (𝓝 |6 / Real.pi ^ 2 - ∑ r ∈ Icc 1 K, sf3_mu r / (r : ℝ) ^ 2|) :=
    (sf3_zeta_two_inv.sub_const _).abs
  exact le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop K] with L hKL; exact hL L hKL)

def sf3_D (u : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (⌊(x + u) / (p : ℝ)⌋ : ℝ) - (⌊x / (p : ℝ)⌋ : ℝ) - u / (p : ℝ)

lemma sf3_D_abs (u : ℝ) (p : ℕ) (x : ℝ) : |sf3_D u p x| ≤ 1 := by
  have heq : sf3_D u p x = Int.fract (x / (p : ℝ)) - Int.fract ((x + u) / (p : ℝ)) := by
    unfold sf3_D Int.fract; ring
  rw [heq]
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x / (p : ℝ)), Int.fract_lt_one ((x + u) / (p : ℝ))],
    by linarith [Int.fract_lt_one (x / (p : ℝ)), Int.fract_nonneg ((x + u) / (p : ℝ))]⟩

lemma sf3_D_decomp (R x u : ℝ) (A Z M : ℕ)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hA : A = ⌊Real.sqrt R⌋₊)
    (hAZ : A ≤ Z) (hZM : Z ≤ M) (hxM : x + u ≤ (M : ℝ) ^ 2) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf3_mu n) ^ 2) - 6 * u / Real.pi ^ 2 -
      (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, sf3_mu r * sf3_D u (r ^ 2) x) =
    (∑ r ∈ Ioc A Z, sf3_mu r * sf3_D u (r ^ 2) x) +
    (∑ r ∈ Ioc Z M, sf3_mu r * ((⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) -
    u * (6 / Real.pi ^ 2 - ∑ r ∈ Icc 1 Z, sf3_mu r / (r : ℝ) ^ 2) := by
  have h1 : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf3_mu n) ^ 2) =
      ∑ r ∈ Icc 1 M, sf3_mu r * ((⌊(x + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊x / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)) := by
    have hsub (n : ℕ) (hn : n ∈ Ioc ⌊x⌋₊ ⌊x + u⌋₊) :
        (sf3_mu n) ^ 2 = ∑ r ∈ Icc 1 M, if r ^ 2 ∣ n then sf3_mu r else 0 := by
      refine sf3_mu_sq_eq_sum_sq_dvd ?_ ?_
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1)
      · have hn1 : (n : ℝ) ≤ ⌊x + u⌋₊ := by exact_mod_cast (mem_Ioc.mp hn).2
        have hn2 : (n : ℝ) ≤ (M : ℝ) ^ 2 := hn1.trans ((Nat.floor_le (add_nonneg hx hu)).trans hxM)
        exact_mod_cast hn2
    rw [sum_congr rfl hsub, sum_comm]
    refine sum_congr rfl fun r hr => ?_
    have hr0 : 0 < r ^ 2 := pow_pos (mem_Icc.mp hr).1 2
    rw [← sf3_count_dvd_Ioc x u hx hu hr0, sum_ite, sum_const_zero, add_zero, sum_const,
      nsmul_eq_mul, mul_comm]
  rw [h1, ← hA]
  have hsplit1 : Icc 1 M = Icc 1 A ∪ Ioc A Z ∪ Ioc Z M := by
    ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj1 : Disjoint (Icc 1 A) (Ioc A Z) := by
    rw [disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hdisj2 : Disjoint (Icc 1 A ∪ Ioc A Z) (Ioc Z M) := by
    rw [disjoint_left]; intro r h1 h2
    simp only [mem_union, mem_Icc, mem_Ioc] at h1 h2; omega
  have hsplit2 : Icc 1 Z = Icc 1 A ∪ Ioc A Z := by
    ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  rw [hsplit1, sum_union hdisj2, sum_union hdisj1, hsplit2, sum_union hdisj1]
  have hcast : ∀ r : ℕ, ((r ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 := fun r => by push_cast; rfl
  unfold sf3_D
  simp_rw [hcast]
  have h_pull (S0 : Finset ℕ) :
      (∑ r ∈ S0, sf3_mu r * (u / (r : ℝ) ^ 2)) = u * ∑ r ∈ S0, sf3_mu r / (r : ℝ) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
  simp only [mul_sub, sum_sub_distrib, h_pull]
  ring

lemma sf3_spacing_card (F : Finset ℝ) (L W D : ℝ) (hW : 0 ≤ W) (hD : 0 < D)
    (hmem : ∀ x ∈ F, x ∈ Set.Icc L (L + W))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → D ≤ |x - y|) :
    (F.card : ℝ) ≤ W / D + 1 := by
  by_cases hcard : F.card ≤ 1
  · have : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    exact this.trans (le_add_of_nonneg_left (div_nonneg hW hD.le))
  have h2 : 2 ≤ F.card := by omega
  let f := F.orderEmbOfFin rfl
  have hstep : ∀ k : ℕ, (hk : k < F.card) → L + (k : ℝ) * D ≤ f ⟨k, hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact (hmem _ (F.orderEmbOfFin_mem rfl ⟨0, hk⟩)).1
    | succ k ih =>
      have hk' : k < F.card := Nat.lt_of_succ_lt hk
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := f.strictMono (by simp)
      have hne : f ⟨k, hk'⟩ ≠ f ⟨k + 1, hk⟩ := hlt.ne
      have hgap := hsep _ (F.orderEmbOfFin_mem rfl ⟨k, hk'⟩) _ (F.orderEmbOfFin_mem rfl ⟨k + 1, hk⟩) hne
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
      have ih' := ih hk'
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hlast := hstep (F.card - 1) (by omega)
  have htop := (hmem _ (F.orderEmbOfFin_mem rfl ⟨F.card - 1, by omega⟩)).2
  have hsub : ((F.card - 1 : ℕ) : ℝ) * D ≤ W := by linarith
  have hdiv : ((F.card - 1 : ℕ) : ℝ) ≤ W / D := (le_div_iff₀ hD).mpr hsub
  have hcard1 : (F.card : ℝ) = ((F.card - 1 : ℕ) : ℝ) + 1 := by
    have : 1 ≤ F.card := by omega
    exact_mod_cast (Nat.sub_add_cancel this).symm
  linarith

open Classical in
lemma sf3_coprime_mod_count (p q : ℕ) (hp : 0 < p) (hcop : p.Coprime q)
    (W : ℝ) (hW : 0 ≤ W) :
    (((Icc 1 (p ^ 2)).filter (fun k : ℕ =>
      ∃ j : ℤ, (k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 ≠ (j : ℝ) ∧
        |(k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (j : ℝ)| < W)).card : ℝ) ≤
    2 * (p : ℝ) ^ 2 * W := by
  classical
  by_cases hWbig : 1 / 2 ≤ W
  · have hle : ((Icc 1 (p ^ 2)).filter (fun k : ℕ =>
        ∃ j : ℤ, (k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 ≠ (j : ℝ) ∧
          |(k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (j : ℝ)| < W)).card ≤ p ^ 2 := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]; omega
    have hle' : ((((Icc 1 (p ^ 2)).filter (fun k : ℕ =>
        ∃ j : ℤ, (k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 ≠ (j : ℝ) ∧
          |(k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (j : ℝ)| < W)).card : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
      exact_mod_cast hle
    nlinarith [sq_nonneg (p : ℝ)]
  have hWlt : W < 1 / 2 := not_le.mp hWbig
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hcop2 : (p ^ 2).Coprime (q ^ 2) := hcop.pow 2 2
  let S := (Icc 1 (p ^ 2)).filter (fun k : ℕ =>
    ∃ j : ℤ, (k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 ≠ (j : ℝ) ∧
      |(k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 - (j : ℝ)| < W)
  let M_u : ℕ := ⌊(p : ℝ) ^ 2 * W⌋₊
  have hM_u : (M_u : ℝ) ≤ (p : ℝ) ^ 2 * W := Nat.floor_le (by positivity)
  have hmod_inj : Set.InjOn (fun k : ℕ => Nat.mod (k * q ^ 2) (p ^ 2)) (S : Set ℕ) := by
    have h_ord (k1 k2 : ℕ) (hk1 : k1 ∈ S) (hk2 : k2 ∈ S) (h12 : k1 ≤ k2)
        (heq : Nat.mod (k1 * q ^ 2) (p ^ 2) = Nat.mod (k2 * q ^ 2) (p ^ 2)) : k1 = k2 := by
      have hk1' := mem_Icc.mp (mem_filter.mp hk1).1
      have hk2' := mem_Icc.mp (mem_filter.mp hk2).1
      have hmod_eq : k1 * q ^ 2 ≡ k2 * q ^ 2 [MOD p ^ 2] := heq
      have hdvd1 : p ^ 2 ∣ k2 * q ^ 2 - k1 * q ^ 2 :=
        (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ h12)).mp hmod_eq
      rw [← Nat.sub_mul] at hdvd1
      have hdvd2 : p ^ 2 ∣ k2 - k1 := hcop2.dvd_of_dvd_mul_right hdvd1
      by_cases hne : k2 - k1 = 0
      · omega
      · have hle : p ^ 2 ≤ k2 - k1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd2
        omega
    intro k1 hk1 k2 hk2 heq
    rcases le_total k1 k2 with h12 | h12
    · exact h_ord k1 k2 hk1 hk2 h12 heq
    · exact (h_ord k2 k1 hk2 hk1 h12 heq.symm).symm
  have himg_sub : S.image (fun k : ℕ => Nat.mod (k * q ^ 2) (p ^ 2)) ⊆
      Icc 1 M_u ∪ Icc (p ^ 2 - M_u) (p ^ 2 - 1) := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    obtain ⟨_, j, hjne, hdist⟩ := mem_filter.mp hk
    let m : ℕ := (k * q ^ 2) / (p ^ 2)
    let rem : ℕ := Nat.mod (k * q ^ 2) (p ^ 2)
    have hdiv_eq : k * q ^ 2 = m * p ^ 2 + rem := (Nat.div_add_mod' (k * q ^ 2) (p ^ 2)).symm
    have hrem_lt : rem < p ^ 2 := Nat.mod_lt _ hp2
    have hreal : (k : ℝ) * (q : ℝ) ^ 2 / (p : ℝ) ^ 2 = (m : ℝ) + (rem : ℝ) / (p : ℝ) ^ 2 := by
      have hp2r : (p : ℝ) ^ 2 ≠ 0 := by positivity
      have hcast : (k : ℝ) * (q : ℝ) ^ 2 = (m : ℝ) * (p : ℝ) ^ 2 + (rem : ℝ) := by
        exact_mod_cast hdiv_eq
      rw [hcast, add_div, mul_div_cancel_right₀ _ hp2r]
    rw [hreal] at hdist hjne
    have hrem0 : rem ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_div, add_zero] at hdist hjne
      have hne : (m : ℤ) ≠ j := fun h => hjne (by exact_mod_cast h)
      have h1 : (1 : ℝ) ≤ |(m : ℝ) - (j : ℝ)| := by
        have : 1 ≤ |(m : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      linarith
    have hfrac_pos : (0 : ℝ) < (rem : ℝ) / (p : ℝ) ^ 2 := by positivity
    have hfrac_lt : (rem : ℝ) / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hrem_lt
    rcases le_or_gt j (m : ℤ) with hjm | hmj
    · have hmj' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
      have hge : (rem : ℝ) / (p : ℝ) ^ 2 ≤ (m : ℝ) + (rem : ℝ) / (p : ℝ) ^ 2 - (j : ℝ) := by linarith
      have hlt' : (m : ℝ) + (rem : ℝ) / (p : ℝ) ^ 2 - (j : ℝ) < W := (abs_lt.mp hdist).2
      have hm_eq : (m : ℤ) = j := by
        have hsub : ((m : ℤ) - j : ℝ) < 1 / 2 := by push_cast; linarith
        have hsubz : (m : ℤ) - j < 1 := by
          by_contra h
          have : (1 : ℝ) ≤ ((m : ℤ) - j : ℝ) := by exact_mod_cast not_lt.mp h
          linarith
        omega
      have hrem_lt_w : (rem : ℝ) < (p : ℝ) ^ 2 * W := by
        have hm_eq' : (m : ℝ) = (j : ℝ) := by exact_mod_cast hm_eq
        rw [hm_eq', add_sub_cancel_left, div_lt_iff₀ (by positivity)] at hlt'
        linarith
      have hrem_le : rem ≤ M_u := Nat.le_floor hrem_lt_w.le
      exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hrem0, hrem_le⟩)
    · have hm1 : (m : ℝ) + 1 ≤ (j : ℝ) := by
        have : (m : ℤ) + 1 ≤ j := hmj
        exact_mod_cast this
      have hlt' : (j : ℝ) - ((m : ℝ) + (rem : ℝ) / (p : ℝ) ^ 2) < W :=
        (abs_lt.mp (by rwa [abs_sub_comm])).2
      have hj_eq : j = (m : ℤ) + 1 := by
        have hsub : (j : ℝ) - (m : ℝ) < 3 / 2 := by linarith
        have hsubz : j - (m : ℤ) ≤ 1 := by
          by_contra h
          have : (2 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ j - (m : ℤ))
          linarith
        omega
      have hcomp_lt : ((p ^ 2 - rem : ℕ) : ℝ) < (p : ℝ) ^ 2 * W := by
        have h1 : (j : ℝ) = (m : ℝ) + 1 := by rw [hj_eq]; push_cast; ring
        rw [h1] at hlt'
        have h2 : 1 - (rem : ℝ) / (p : ℝ) ^ 2 < W := by linarith
        have h3 : ((p ^ 2 - rem : ℕ) : ℝ) = (p : ℝ) ^ 2 - (rem : ℝ) := by
          rw [Nat.cast_sub hrem_lt.le]; push_cast; rfl
        rw [h3]
        have hfac : (p : ℝ) ^ 2 - (rem : ℝ) = (p : ℝ) ^ 2 * (1 - (rem : ℝ) / (p : ℝ) ^ 2) := by
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hfac]
        exact mul_lt_mul_of_pos_left h2 (by positivity)
      have hcomp_le : p ^ 2 - rem ≤ M_u := Nat.le_floor hcomp_lt.le
      exact mem_union_right _ (mem_Icc.mpr ⟨by omega, by omega⟩)
  calc
    (S.card : ℝ)
      = ((S.image (fun k : ℕ => Nat.mod (k * q ^ 2) (p ^ 2))).card : ℝ) := by
        rw [card_image_of_injOn hmod_inj]
    _ ≤ ((Icc 1 M_u ∪ Icc (p ^ 2 - M_u) (p ^ 2 - 1)).card : ℝ) := by
        exact_mod_cast card_le_card himg_sub
    _ ≤ ((Icc 1 M_u).card : ℝ) + ((Icc (p ^ 2 - M_u) (p ^ 2 - 1)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ (M_u : ℝ) + (M_u : ℝ) := by
        have hc1 : (Icc 1 M_u).card ≤ M_u := by rw [Nat.card_Icc]; omega
        have hc2 : (Icc (p ^ 2 - M_u) (p ^ 2 - 1)).card ≤ M_u := by rw [Nat.card_Icc]; omega
        exact add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)
    _ ≤ 2 * (p : ℝ) ^ 2 * W := by linarith

lemma sf3_inv_sqrt_sum_le (N : ℕ) :
    ∑ a ∈ Icc 1 N, (1 : ℝ) / Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have he : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext k; simp; omega
    rw [he, sum_insert (by simp)]
    have h1 : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by positivity
      have hdiff : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) =
          1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        have hsq1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
        have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn0
        nlinarith
      rw [show 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) =
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) by ring, hdiff]
      rw [show 2 * (1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) =
          2 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) by ring]
      rw [div_le_div_iff₀ hpos hsum_pos]
      have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      linarith
    linarith

lemma sf3_nat_log_rpow_le (n : ℕ) :
    (n : ℝ) + 1 ≤ 200 * ((2 ^ n : ℕ) : ℝ) ^ (1 / 100 : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hexp
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h1
    linarith
  have hx : (n : ℝ) * Real.log 2 / 100 + 1 ≤ Real.exp ((n : ℝ) * Real.log 2 / 100) :=
    Real.add_one_le_exp _
  have hexp_eq : Real.exp ((n : ℝ) * Real.log 2 / 100) = ((2 ^ n : ℕ) : ℝ) ^ (1 / 100 : ℝ) := by
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) by rw [Real.rpow_natCast]; norm_cast]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    ring_nf
  rw [hexp_eq] at hx
  have h1 : (n : ℝ) + 1 ≤ 200 * ((n : ℝ) * Real.log 2 / 100 + 1) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : 200 * ((n : ℝ) * (1 / 2) / 100) ≤ 200 * ((n : ℝ) * Real.log 2 / 100) := by gcongr
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left hx (by norm_num))

def sf3_lfQ (d n : ℕ) : ℝ := if d ∣ n then ((d : ℝ) / (n : ℝ)) ^ 2 else 0

lemma sf3_lfQ0 (d n : ℕ) : 0 ≤ sf3_lfQ d n := by unfold sf3_lfQ; split_ifs <;> positivity

lemma sf3_lfTail (A B d : ℕ) (hd : 0 < d) (hB : A ≤ B) :
    (∑ n ∈ Ioc A B, sf3_lfQ d n) ≤ 2 / ((↑(A / d : ℕ) : ℝ) + 1) := by
  let g (k : ℕ) := 2 / (k : ℝ) - 2 / ((k : ℝ) + 1)
  have h1 (k : ℕ) (hk : 1 ≤ k) : (1 / (k : ℝ)) ^ 2 ≤ g k := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold g; field_simp; nlinarith
  unfold sf3_lfQ
  rw [← sum_filter]
  have he : (∑ k ∈ Ico (A / d + 1) (B / d + 1), g k) ≤ 2 / ((↑(A / d : ℕ) : ℝ) + 1) := by
    have hi := sum_Ico_sub (fun n : ℕ => -(2 / (n : ℝ)))
      (show A / d + 1 ≤ B / d + 1 by exact Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
    simp only [Nat.cast_add, Nat.cast_one, neg_sub_neg] at hi
    unfold g; rw [hi]; exact sub_le_self _ (by positivity)
  refine le_trans (sum_le_sum_of_injOn (fun n => n / d) ?_ ?_ ?_ ?_) he
  · intro n hn m hm h
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨hi, hj⟩ := mem_filter.mp hn
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    have h₃ : A / d < n / d := by rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hj]; exact h₁
    exact mem_Ico.mpr ⟨h₃, Nat.lt_succ_of_le (Nat.div_le_div_right h₂)⟩
  · intro n hn
    obtain ⟨hi, hj⟩ := mem_filter.mp hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
    have hk : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; exact Nat.le_of_dvd hn0 hj)
    have he' : (↑(n / d : ℕ) : ℝ) * d = n := by exact_mod_cast Nat.div_mul_cancel hj
    rw [show (d : ℝ) / n = 1 / (↑(n / d : ℕ) : ℝ) by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr; rw [mul_comm, he', one_mul]]
    exact h1 _ hk
  · intro k hk _
    exact (sq_nonneg _).trans (h1 k ((Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Ico.mp hk).1))

lemma sf3_lfDom (Z M : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (F : ℕ → ℕ → ℝ) (hf : ∀ i ∈ Ioc Z M, ∀ j ∈ Ioc Z M,
      F i j ≤ w (i.gcd j) * sf3_lfQ (i.gcd j) i * sf3_lfQ (i.gcd j) j) :
    ∑ i ∈ Ioc Z M, ∑ j ∈ Ioc Z M, F i j ≤
      ∑ d ∈ Icc 1 M, w d * (∑ i ∈ Ioc Z M, sf3_lfQ d i) * (∑ j ∈ Ioc Z M, sf3_lfQ d j) := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s := Ioc Z M) (t := Ioc Z M)]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi', hi''⟩ := mem_Ioc.mp hi
  have hi1 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hi'
  have hd : i.gcd j ∈ Icc 1 M := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left j hi1, (Nat.le_of_dvd hi1 (Nat.gcd_dvd_left i j)).trans hi''⟩
  refine (hf i hi j hj).trans ?_
  exact single_le_sum (f := fun d => w d * sf3_lfQ d i * sf3_lfQ d j)
    (fun d _ => mul_nonneg (mul_nonneg (hw d) (sf3_lfQ0 _ _)) (sf3_lfQ0 _ _)) hd

lemma sf3_gcd_sq {r s : ℕ} (hr : 0 < r) :
    (r ^ 2).gcd (s ^ 2) = (r.gcd s) ^ 2 := by
  have hc := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)).pow 2 2
  calc
    (r ^ 2).gcd (s ^ 2)
      = ((r.gcd s * (r / r.gcd s)) ^ 2).gcd ((r.gcd s * (s / r.gcd s)) ^ 2) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = (r.gcd s) ^ 2 := by rw [mul_pow, mul_pow, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

lemma sf3_lcm_sq {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (r ^ 2).lcm (s ^ 2) = (r.lcm s) ^ 2 := by
  have hgcd_pos : 0 < (r.gcd s) ^ 2 := pow_pos (Nat.gcd_pos_of_pos_left s hr) 2
  have h1 : (r ^ 2).gcd (s ^ 2) * (r ^ 2).lcm (s ^ 2) = r ^ 2 * s ^ 2 := Nat.gcd_mul_lcm _ _
  have h2 : r.gcd s * r.lcm s = r * s := Nat.gcd_mul_lcm _ _
  rw [sf3_gcd_sq hr] at h1
  have h3 : (r.gcd s) ^ 2 * (r.lcm s) ^ 2 = r ^ 2 * s ^ 2 := by
    rw [← mul_pow, h2, mul_pow]
  exact Nat.eq_of_mul_eq_mul_left hgcd_pos (h1.trans h3.symm)

lemma sf3_sum_lcm_inv_sq (Z M : ℕ) (hZ : 1 ≤ Z) (hZM : Z ≤ M) :
    ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, (1 : ℝ) / ((r.lcm s : ℝ) ^ 2) ≤ 8 / (Z : ℝ) := by
  have hdom : ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, (1 : ℝ) / ((r.lcm s : ℝ) ^ 2) ≤
      ∑ d ∈ Icc 1 M, ((1 : ℝ) / (d : ℝ) ^ 2) *
        (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s) := by
    refine sf3_lfDom Z M (fun d => (1 : ℝ) / (d : ℝ) ^ 2) (fun _ => by positivity) _ ?_
    intro r hr s hs
    have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
    have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hs).1
    have hg0 : 0 < r.gcd s := Nat.gcd_pos_of_pos_left s hr0
    have hlcm : (r.lcm s : ℝ) * (r.gcd s : ℝ) = (r : ℝ) * (s : ℝ) := by
      exact_mod_cast Nat.lcm_mul_gcd r s
    rw [sf3_lfQ, sf3_lfQ, if_pos (Nat.gcd_dvd_left _ _), if_pos (Nat.gcd_dvd_right _ _)]
    have heq : (1 : ℝ) / (r.lcm s : ℝ) ^ 2 =
        (1 / (r.gcd s : ℝ) ^ 2) * ((r.gcd s : ℝ) / r) ^ 2 * ((r.gcd s : ℝ) / s) ^ 2 := by
      have h1 : (r.lcm s : ℝ) = (r : ℝ) * (s : ℝ) / (r.gcd s : ℝ) := by
        rw [eq_div_iff (by positivity)]; exact hlcm
      rw [h1]
      field_simp
    exact le_of_eq heq
  refine hdom.trans ?_
  have hsplit : Icc 1 M = Icc 1 Z ∪ Ioc Z M := by
    ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 Z) (Ioc Z M) := by
    rw [disjoint_left]; intro d h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hs1 : ∑ d ∈ Icc 1 Z, ((1 : ℝ) / (d : ℝ) ^ 2) *
      (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s) ≤ 4 / (Z : ℝ) := by
    calc
      ∑ d ∈ Icc 1 Z, ((1 : ℝ) / (d : ℝ) ^ 2) *
          (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)
        ≤ ∑ d ∈ Icc 1 Z, (4 / (Z : ℝ) ^ 2) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 0 < d := (mem_Icc.mp hd).1
          have ht : ∑ r ∈ Ioc Z M, sf3_lfQ d r ≤ 2 * (d : ℝ) / (Z : ℝ) := by
            refine (sf3_lfTail Z M d hd1 hZM).trans ?_
            have hlt : (Z : ℝ) < ((↑(Z / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
              have hnat : Z < (Z / d + 1) * d := by
                have := Nat.lt_div_mul_add hd1 (a := Z)
                linarith
              exact_mod_cast hnat
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hnn : 0 ≤ ∑ r ∈ Ioc Z M, sf3_lfQ d r := sum_nonneg fun _ _ => sf3_lfQ0 _ _
          have hsq : (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s) ≤
              (2 * (d : ℝ) / (Z : ℝ)) ^ 2 := by
            rw [sq]; exact mul_le_mul ht ht hnn (by positivity)
          calc
            ((1 : ℝ) / (d : ℝ) ^ 2) * (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)
              = ((1 : ℝ) / (d : ℝ) ^ 2) * ((∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)) := by
                ring
            _ ≤ ((1 : ℝ) / (d : ℝ) ^ 2) * (2 * (d : ℝ) / (Z : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 4 / (Z : ℝ) ^ 2 := by field_simp; ring
      _ = (Z : ℝ) * (4 / (Z : ℝ) ^ 2) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ = 4 / (Z : ℝ) := by field_simp
  have hs2 : ∑ d ∈ Ioc Z M, ((1 : ℝ) / (d : ℝ) ^ 2) *
      (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s) ≤ 4 / (Z : ℝ) := by
    calc
      ∑ d ∈ Ioc Z M, ((1 : ℝ) / (d : ℝ) ^ 2) *
          (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)
        ≤ ∑ d ∈ Ioc Z M, 4 * ((1 : ℝ) / (d : ℝ) ^ 2) := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hd).1
          have ht : ∑ r ∈ Ioc Z M, sf3_lfQ d r ≤ 2 := by
            refine (sf3_lfTail Z M d hd1 hZM).trans ?_
            rw [div_le_iff₀ (by positivity)]
            linarith [show (0 : ℝ) ≤ ↑(Z / d : ℕ) from Nat.cast_nonneg _]
          have hnn : 0 ≤ ∑ r ∈ Ioc Z M, sf3_lfQ d r := sum_nonneg fun _ _ => sf3_lfQ0 _ _
          have hsq : (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s) ≤ 4 := by
            nlinarith
          calc
            ((1 : ℝ) / (d : ℝ) ^ 2) * (∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)
              = ((1 : ℝ) / (d : ℝ) ^ 2) * ((∑ r ∈ Ioc Z M, sf3_lfQ d r) * (∑ s ∈ Ioc Z M, sf3_lfQ d s)) := by
                ring
            _ ≤ ((1 : ℝ) / (d : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 4 * ((1 : ℝ) / (d : ℝ) ^ 2) := by ring
      _ = 4 * ∑ d ∈ Ioc Z M, (1 : ℝ) / (d : ℝ) ^ 2 := by rw [← mul_sum]
      _ ≤ 4 * (1 / (Z : ℝ)) := mul_le_mul_of_nonneg_left (sf3_inv_sq_sum_le Z M hZ hZM) (by norm_num)
      _ = 4 / (Z : ℝ) := by ring
  exact (add_le_add hs1 hs2).trans_eq (by ring)

lemma sf3_tail_offdiag_bd (Y u : ℝ) (Z M A_max : ℕ)
    (hY : 0 ≤ Y) (hu0 : 0 ≤ u) (hZ : 1 ≤ Z) (hZM : Z ≤ M)
    (hAmax : (A_max : ℝ) ≤ 3 * Y / (Z : ℝ) ^ 2) :
    ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
      (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) ≤
    ((Nat.log 2 M : ℝ) + 1) *
      (128 * u * (3 * Y / (Z : ℝ) ^ 2) + (3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) := by
  have hinner (a b : ℕ) (ha : a ∈ Icc 1 A_max) (hb : b ∈ Icc 1 A_max) :
      (∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
        if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) ≤
      ((Nat.log 2 M : ℝ) + 1) * (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + Real.sqrt u) := by
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have hdyad : (∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
        if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) ≤
        ∑ j ∈ range (Nat.log 2 M + 1), ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
          ((((Ioc Z M ×ˢ Ioc Z M).filter (fun rs => 2 ^ j ≤ rs.2 ∧ rs.2 < 2 ^ (j + 1) ∧
            rs.1.gcd rs.2 = t ∧ a * rs.1 ^ 2 ≠ b * rs.2 ^ 2 ∧
            |(a * rs.1 ^ 2 : ℝ) - (b * rs.2 ^ 2 : ℝ)| < u)).card : ℕ) : ℝ) := by
      rw [← sum_product']
      have hstep1 : ∀ rs ∈ Ioc Z M ×ˢ Ioc Z M,
          (if a * rs.1 ^ 2 ≠ b * rs.2 ^ 2 ∧ |(a * rs.1 ^ 2 : ℝ) - (b * rs.2 ^ 2 : ℝ)| < u then (1 : ℝ) else 0) ≤
          ∑ j ∈ range (Nat.log 2 M + 1), ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
            if 2 ^ j ≤ rs.2 ∧ rs.2 < 2 ^ (j + 1) ∧ rs.1.gcd rs.2 = t ∧
              a * rs.1 ^ 2 ≠ b * rs.2 ^ 2 ∧ |(a * rs.1 ^ 2 : ℝ) - (b * rs.2 ^ 2 : ℝ)| < u
            then (1 : ℝ) else 0 := by
        intro ⟨r, s⟩ hrs
        split_ifs with hcond
        · have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp hrs).1).1
          have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp hrs).2).1
          have hsM : s ≤ M := (mem_Ioc.mp (mem_product.mp hrs).2).2
          let j0 := Nat.log 2 s
          let t0 := r.gcd s
          have hj0 : j0 ∈ range (Nat.log 2 M + 1) :=
            mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hsM))
          have ht0_pos : 1 ≤ t0 := Nat.gcd_pos_of_pos_left s hr0
          have ht0_le : t0 ≤ ⌊Real.sqrt u⌋₊ := by
            rw [Nat.le_floor_iff (Real.sqrt_nonneg u), ← Real.sqrt_sq (Nat.cast_nonneg t0)]
            refine Real.sqrt_le_sqrt ?_
            have hdvd : (t0 ^ 2 : ℤ) ∣ (a * r ^ 2 : ℤ) - (b * s ^ 2 : ℤ) := by
              have htr : t0 ∣ r := Nat.gcd_dvd_left r s
              have hts : t0 ∣ s := Nat.gcd_dvd_right r s
              have htr2 : (t0 ^ 2 : ℤ) ∣ (a * r ^ 2 : ℤ) := by
                exact_mod_cast dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd htr 2) a
              have hts2 : (t0 ^ 2 : ℤ) ∣ (b * s ^ 2 : ℤ) := by
                exact_mod_cast dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hts 2) b
              exact dvd_sub htr2 hts2
            have hnz : (a * r ^ 2 : ℤ) - (b * s ^ 2 : ℤ) ≠ 0 := by
              intro h0; apply hcond.1; exact_mod_cast sub_eq_zero.mp h0
            have hle_z : (t0 ^ 2 : ℤ) ≤ |(a * r ^ 2 : ℤ) - (b * s ^ 2 : ℤ)| := by
              rcases le_or_gt 0 ((a * r ^ 2 : ℤ) - (b * s ^ 2 : ℤ)) with hnonneg | hneg
              · rw [abs_of_nonneg hnonneg]; exact Int.le_of_dvd (by omega) hdvd
              · rw [abs_of_neg hneg]; exact Int.le_of_dvd (by omega) hdvd.neg_right
            have hle_z' : (t0 : ℤ) ^ 2 ≤ |(a * r ^ 2 : ℤ) - (b * s ^ 2 : ℤ)| := by simpa using hle_z
            have hle_r : (t0 : ℝ) ^ 2 ≤ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| := by exact_mod_cast hle_z'
            exact (hle_r.trans_lt hcond.2).le
          have ht0_mem : t0 ∈ Icc 1 ⌊Real.sqrt u⌋₊ := mem_Icc.mpr ⟨ht0_pos, ht0_le⟩
          have hs_lo : 2 ^ j0 ≤ s := Nat.pow_log_le_self 2 hs0.ne'
          have hs_hi : s < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two s
          calc
            (1 : ℝ)
              ≤ ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
                  if 2 ^ j0 ≤ s ∧ s < 2 ^ (j0 + 1) ∧ r.gcd s = t ∧
                    a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u
                  then (1 : ℝ) else 0 := by
                refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) ht0_mem)
                simp [hs_lo, hs_hi, t0, hcond.1, hcond.2]
            _ ≤ ∑ j ∈ range (Nat.log 2 M + 1), ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
                  if 2 ^ j ≤ s ∧ s < 2 ^ (j + 1) ∧ r.gcd s = t ∧
                    a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u
                  then (1 : ℝ) else 0 := by
                refine single_le_sum (f := fun j => ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
                  if 2 ^ j ≤ s ∧ s < 2 ^ (j + 1) ∧ r.gcd s = t ∧
                    a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u
                  then (1 : ℝ) else 0) (fun _ _ => sum_nonneg fun _ _ => by positivity) hj0
        · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine (sum_le_sum hstep1).trans_eq ?_
      rw [sum_comm]
      conv_lhs => enter [2, j]; rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
      simp only [card_filter, Nat.cast_sum]
      push_cast; rfl
    refine hdyad.trans ?_
    have hjt (j : ℕ) (t : ℕ) (ht : t ∈ Icc 1 ⌊Real.sqrt u⌋₊) :
        ((((Ioc Z M ×ˢ Ioc Z M).filter (fun rs => 2 ^ j ≤ rs.2 ∧ rs.2 < 2 ^ (j + 1) ∧
          rs.1.gcd rs.2 = t ∧ a * rs.1 ^ 2 ≠ b * rs.2 ^ 2 ∧
          |(a * rs.1 ^ 2 : ℝ) - (b * rs.2 ^ 2 : ℝ)| < u)).card : ℕ) : ℝ) ≤
        8 * u / ((t : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) + 1 := by
      let S_f := (Ioc Z M ×ˢ Ioc Z M).filter (fun rs => 2 ^ j ≤ rs.2 ∧ rs.2 < 2 ^ (j + 1) ∧
        rs.1.gcd rs.2 = t ∧ a * rs.1 ^ 2 ≠ b * rs.2 ^ 2 ∧
        |(a * rs.1 ^ 2 : ℝ) - (b * rs.2 ^ 2 : ℝ)| < u)
      let S_r : ℝ := (2 ^ j : ℝ)
      have hS_r : 0 < S_r := by positivity
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      let φ : ℕ × ℕ → ℝ := fun rs => ((rs.1 / t : ℕ) : ℝ) / ((rs.2 / t : ℕ) : ℝ)
      have hinj : Set.InjOn φ (S_f : Set (ℕ × ℕ)) := by
        intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
        obtain ⟨h1p, _, _, hg1, _, _⟩ := mem_filter.mp h1
        obtain ⟨h2p, _, _, hg2, _, _⟩ := mem_filter.mp h2
        have hr1_pos : 0 < r1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp h1p).1).1
        have hs1_pos : 0 < s1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp h1p).2).1
        have hr2_pos : 0 < r2 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp h2p).1).1
        have hs2_pos : 0 < s2 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp h2p).2).1
        have hc1 : (r1 / t).Coprime (s1 / t) := by
          rw [← hg1]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s1 hr1_pos)
        have hc2 : (r2 / t).Coprime (s2 / t) := by
          rw [← hg2]; exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s2 hr2_pos)
        have hq1_pos : 0 < s1 / t := by
          have hd : t ∣ s1 := hg1 ▸ Nat.gcd_dvd_right r1 s1
          exact Nat.div_pos (Nat.le_of_dvd hs1_pos hd) ht1
        have hq2_pos : 0 < s2 / t := by
          have hd : t ∣ s2 := hg2 ▸ Nat.gcd_dvd_right r2 s2
          exact Nat.div_pos (Nat.le_of_dvd hs2_pos hd) ht1
        have hmul_r : ((r1 / t : ℕ) : ℝ) * ((s2 / t : ℕ) : ℝ) =
            ((r2 / t : ℕ) : ℝ) * ((s1 / t : ℕ) : ℝ) := by
          dsimp [φ] at heq
          rwa [div_eq_div_iff (by positivity) (by positivity)] at heq
        have hmul_n : (r1 / t) * (s2 / t) = (r2 / t) * (s1 / t) := by exact_mod_cast hmul_r
        have hq12 : s1 / t ∣ s2 / t := hc1.symm.dvd_of_dvd_mul_left ⟨r2 / t, hmul_n.trans (mul_comm _ _)⟩
        have hq21 : s2 / t ∣ s1 / t := hc2.symm.dvd_of_dvd_mul_left ⟨r1 / t, hmul_n.symm.trans (mul_comm _ _)⟩
        have hq_eq : s1 / t = s2 / t := Nat.dvd_antisymm hq12 hq21
        have hp_eq : r1 / t = r2 / t := Nat.eq_of_mul_eq_mul_right hq2_pos (hq_eq ▸ hmul_n)
        have hr_eq : r1 = r2 := by
          have hd1 : t ∣ r1 := hg1 ▸ Nat.gcd_dvd_left r1 s1
          have hd2 : t ∣ r2 := hg2 ▸ Nat.gcd_dvd_left r2 s2
          rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hp_eq]
        have hs_eq : s1 = s2 := by
          have hd1 : t ∣ s1 := hg1 ▸ Nat.gcd_dvd_right r1 s1
          have hd2 : t ∣ s2 := hg2 ▸ Nat.gcd_dvd_right r2 s2
          rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hq_eq]
        exact Prod.ext hr_eq hs_eq
      rw [← card_image_of_injOn hinj]
      let L_0 := Real.sqrt ((b : ℝ) / (a : ℝ)) - u / (Real.sqrt ((a : ℝ) * (b : ℝ)) * S_r ^ 2)
      let W_0 := 2 * u / (Real.sqrt ((a : ℝ) * (b : ℝ)) * S_r ^ 2)
      let D_0 := (t : ℝ) ^ 2 / (4 * S_r ^ 2)
      have hW_0 : 0 ≤ W_0 := by positivity
      have hD_0 : 0 < D_0 := by positivity
      refine (sf3_spacing_card (S_f.image φ) L_0 W_0 D_0 hW_0 hD_0 ?_ ?_).trans_eq ?_
      · intro x hx
        obtain ⟨⟨r, s⟩, hrs, rfl⟩ := mem_image.mp hx
        obtain ⟨hp, hs_lo, hs_hi, hg, _, hdist⟩ := mem_filter.mp hrs
        have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp hp).2).1
        have hdr : t ∣ r := hg ▸ Nat.gcd_dvd_left r s
        have hds : t ∣ s := hg ▸ Nat.gcd_dvd_right r s
        have htr : ((r / t : ℕ) : ℝ) * t = r := by exact_mod_cast Nat.div_mul_cancel hdr
        have hts : ((s / t : ℕ) : ℝ) * t = s := by exact_mod_cast Nat.div_mul_cancel hds
        have hq_pos : (0 : ℝ) < ((s / t : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs0 hds) ht1
        have hφ_eq : φ (r, s) = (r : ℝ) / (s : ℝ) := by
          dsimp [φ]; rw [← htr, ← hts]; field_simp
        rw [hφ_eq]
        have hs_ge : S_r ≤ (s : ℝ) := by dsimp [S_r]; exact_mod_cast hs_lo
        have hsq_dist : |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (b : ℝ) / (a : ℝ)| ≤ u / ((a : ℝ) * S_r ^ 2) := by
          have ha0 : (0 : ℝ) < a := by positivity
          have hs0r : (0 : ℝ) < s := by positivity
          have h1 : (r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (b : ℝ) / (a : ℝ) =
              ((a : ℝ) * (r : ℝ) ^ 2 - (b : ℝ) * (s : ℝ) ^ 2) / ((a : ℝ) * (s : ℝ) ^ 2) := by
            field_simp
          rw [h1, abs_div, abs_of_pos (by positivity : 0 < (a : ℝ) * (s : ℝ) ^ 2)]
          calc
            |(a : ℝ) * (r : ℝ) ^ 2 - (b : ℝ) * (s : ℝ) ^ 2| / ((a : ℝ) * (s : ℝ) ^ 2)
              ≤ u / ((a : ℝ) * (s : ℝ) ^ 2) := div_le_div_of_nonneg_right hdist.le (by positivity)
            _ ≤ u / ((a : ℝ) * S_r ^ 2) := by gcongr
        have hrt_diff : |φ (r, s) - Real.sqrt ((b : ℝ) / (a : ℝ))| ≤
            u / (Real.sqrt ((a : ℝ) * (b : ℝ)) * S_r ^ 2) := by
          rw [hφ_eq]
          have hba_pos : 0 < Real.sqrt ((b : ℝ) / (a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
          have hsum_pos : 0 < (r : ℝ) / (s : ℝ) + Real.sqrt ((b : ℝ) / (a : ℝ)) := by positivity
          have hfac : ((r : ℝ) / (s : ℝ) - Real.sqrt ((b : ℝ) / (a : ℝ))) *
              ((r : ℝ) / (s : ℝ) + Real.sqrt ((b : ℝ) / (a : ℝ))) =
              (r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (b : ℝ) / (a : ℝ) := by
            ring_nf; rw [Real.sq_sqrt (by positivity)]
          have h1 : |(r : ℝ) / (s : ℝ) - Real.sqrt ((b : ℝ) / (a : ℝ))| =
              |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (b : ℝ) / (a : ℝ)| /
                ((r : ℝ) / (s : ℝ) + Real.sqrt ((b : ℝ) / (a : ℝ))) := by
            rw [← hfac, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
          rw [h1]
          calc
            |(r : ℝ) ^ 2 / (s : ℝ) ^ 2 - (b : ℝ) / (a : ℝ)| /
                ((r : ℝ) / (s : ℝ) + Real.sqrt ((b : ℝ) / (a : ℝ)))
              ≤ (u / ((a : ℝ) * S_r ^ 2)) / Real.sqrt ((b : ℝ) / (a : ℝ)) := by
                refine div_le_div₀ (by positivity) hsq_dist hba_pos
                  (by linarith [show (0 : ℝ) ≤ (r : ℝ) / s by positivity])
            _ = u / (Real.sqrt ((a : ℝ) * (b : ℝ)) * S_r ^ 2) := by
                rw [div_div, Real.sqrt_div (by positivity)]
                have hsqa : (a : ℝ) / Real.sqrt (a : ℝ) = Real.sqrt (a : ℝ) := by
                  rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
                rw [show (a : ℝ) * S_r ^ 2 * (Real.sqrt (b : ℝ) / Real.sqrt (a : ℝ)) =
                    ((a : ℝ) / Real.sqrt (a : ℝ)) * Real.sqrt (b : ℝ) * S_r ^ 2 by ring, hsqa,
                  ← Real.sqrt_mul (by positivity)]
        have hmem := abs_sub_le_iff.mp hrt_diff
        have hw2 : W_0 = 2 * (u / (Real.sqrt ((a : ℝ) * (b : ℝ)) * S_r ^ 2)) := by
          dsimp [W_0]; ring
        exact ⟨by dsimp [L_0]; linarith, by dsimp [L_0]; linarith⟩
      · intro x hx y hy hxy
        obtain ⟨⟨r1, s1⟩, h1, rfl⟩ := mem_image.mp hx
        obtain ⟨⟨r2, s2⟩, h2, rfl⟩ := mem_image.mp hy
        obtain ⟨hp1, _, hs1_hi, hg1, _, _⟩ := mem_filter.mp h1
        obtain ⟨hp2, _, hs2_hi, hg2, _, _⟩ := mem_filter.mp h2
        have hs1_pos : 0 < s1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp hp1).2).1
        have hs2_pos : 0 < s2 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_product.mp hp2).2).1
        have hds1 : t ∣ s1 := hg1 ▸ Nat.gcd_dvd_right r1 s1
        have hds2 : t ∣ s2 := hg2 ▸ Nat.gcd_dvd_right r2 s2
        have hq1_pos : (0 : ℝ) < ((s1 / t : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs1_pos hds1) ht1
        have hq2_pos : (0 : ℝ) < ((s2 / t : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd hs2_pos hds2) ht1
        have hq1_le : ((s1 / t : ℕ) : ℝ) ≤ 2 * S_r / (t : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hts : ((s1 / t : ℕ) : ℝ) * t = s1 := by exact_mod_cast Nat.div_mul_cancel hds1
          rw [hts]
          have h2s : (s1 : ℝ) < 2 * S_r := by
            rw [show (2 : ℝ) * S_r = ((2 ^ (j + 1) : ℕ) : ℝ) by
              simp only [S_r, pow_succ']; push_cast; ring]
            exact_mod_cast hs1_hi
          exact h2s.le
        have hq2_le : ((s2 / t : ℕ) : ℝ) ≤ 2 * S_r / (t : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hts : ((s2 / t : ℕ) : ℝ) * t = s2 := by exact_mod_cast Nat.div_mul_cancel hds2
          rw [hts]
          have h2s : (s2 : ℝ) < 2 * S_r := by
            rw [show (2 : ℝ) * S_r = ((2 ^ (j + 1) : ℕ) : ℝ) by
              simp only [S_r, pow_succ']; push_cast; ring]
            exact_mod_cast hs2_hi
          exact h2s.le
        let p1 := r1 / t; let q1 := s1 / t; let p2 := r2 / t; let q2 := s2 / t
        have hdiff : φ (r1, s1) - φ (r2, s2) =
            ((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
          change (p1 : ℝ) / (q1 : ℝ) - (p2 : ℝ) / (q2 : ℝ) = _
          rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
            Int.cast_natCast, Int.cast_natCast]
          have hq1_ne : (q1 : ℝ) ≠ 0 := hq1_pos.ne'
          have hq2_ne : (q2 : ℝ) ≠ 0 := hq2_pos.ne'
          field_simp [hq1_ne, hq2_ne]
        have hnz : (p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) ≠ 0 := by
          intro h0; apply hxy; rw [← sub_eq_zero, hdiff]
          have h1' : ((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ) = 0 := by exact_mod_cast h0
          rw [h1', zero_div]
        have hnum : (1 : ℝ) ≤ |((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hnz
        dsimp only [D_0]
        rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (q1 : ℝ) * (q2 : ℝ))]
        have hden : (q1 : ℝ) * (q2 : ℝ) ≤ 4 * S_r ^ 2 / (t : ℝ) ^ 2 := by
          have := mul_le_mul hq1_le hq2_le hq2_pos.le (by positivity)
          linarith [show (2 * S_r / (t : ℝ)) * (2 * S_r / (t : ℝ)) = 4 * S_r ^ 2 / (t : ℝ) ^ 2 by ring]
        calc
          (t : ℝ) ^ 2 / (4 * S_r ^ 2)
            = 1 / (4 * S_r ^ 2 / (t : ℝ) ^ 2) := by field_simp
          _ ≤ 1 / ((q1 : ℝ) * (q2 : ℝ)) := one_div_le_one_div_of_le (by positivity) hden
          _ ≤ |((((p1 : ℤ) * (q2 : ℤ) - (p2 : ℤ) * (q1 : ℤ) : ℤ)) : ℝ)| / ((q1 : ℝ) * (q2 : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
      · unfold W_0 D_0; field_simp; ring
    calc
      ∑ j ∈ range (Nat.log 2 M + 1), ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
          ((((Ioc Z M ×ˢ Ioc Z M).filter _).card : ℕ) : ℝ)
        ≤ ∑ j ∈ range (Nat.log 2 M + 1), ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊,
            (8 * u / ((t : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) + 1) :=
          sum_le_sum fun j _ => sum_le_sum fun t ht => hjt j t ht
      _ ≤ ∑ j ∈ range (Nat.log 2 M + 1),
            (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + Real.sqrt u) := by
          refine sum_le_sum fun j _ => ?_
          rw [sum_add_distrib]
          have hs1 : ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊, 8 * u / ((t : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) ≤
              16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
            have hinv : ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊, (1 : ℝ) / (t : ℝ) ^ 2 ≤ 2 := by
              by_cases h0 : ⌊Real.sqrt u⌋₊ = 0
              · simp [h0]
              have h1 : 1 ≤ ⌊Real.sqrt u⌋₊ := Nat.pos_of_ne_zero h0
              have hsp : Icc 1 ⌊Real.sqrt u⌋₊ = insert 1 (Ioc 1 ⌊Real.sqrt u⌋₊) := by
                ext k; simp only [mem_insert, mem_Icc, mem_Ioc]; omega
              rw [hsp, sum_insert (by simp)]
              have := sf3_inv_sq_sum_le 1 ⌊Real.sqrt u⌋₊ le_rfl h1
              norm_num at this ⊢; linarith
            calc
              ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊, 8 * u / ((t : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ)))
                = (8 * u / Real.sqrt ((a : ℝ) * (b : ℝ))) *
                    ∑ t ∈ Icc 1 ⌊Real.sqrt u⌋₊, (1 : ℝ) / (t : ℝ) ^ 2 := by
                  rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
              _ ≤ (8 * u / Real.sqrt ((a : ℝ) * (b : ℝ))) * 2 :=
                  mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = 16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) := by ring
          have hs2 : ∑ _t ∈ Icc 1 ⌊Real.sqrt u⌋₊, (1 : ℝ) ≤ Real.sqrt u := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            simpa using Nat.floor_le (Real.sqrt_nonneg u)
          linarith
      _ = ((Nat.log 2 M : ℝ) + 1) * (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + Real.sqrt u) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc
    ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
        (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0)
      ≤ ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
          ((Nat.log 2 M : ℝ) + 1) * (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + Real.sqrt u) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hinner a b ha hb
    _ = ((Nat.log 2 M : ℝ) + 1) * ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
          (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + Real.sqrt u) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => by rw [mul_sum]
    _ ≤ ((Nat.log 2 M : ℝ) + 1) *
          (128 * u * (3 * Y / (Z : ℝ) ^ 2) + (3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
            (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ))) ≤ 128 * u * (3 * Y / (Z : ℝ) ^ 2) := by
          have hfac : ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ))) =
              16 * u * ((∑ a ∈ Icc 1 A_max, (1 : ℝ) / Real.sqrt (a : ℝ)) *
                (∑ b ∈ Icc 1 A_max, (1 : ℝ) / Real.sqrt (b : ℝ))) := by
            rw [sum_mul_sum, mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            rw [Real.sqrt_mul (Nat.cast_nonneg a)]; ring
          rw [hfac]
          have hs := sf3_inv_sqrt_sum_le A_max
          have hsq : (∑ a ∈ Icc 1 A_max, (1 : ℝ) / Real.sqrt (a : ℝ)) *
              (∑ b ∈ Icc 1 A_max, (1 : ℝ) / Real.sqrt (b : ℝ)) ≤ 4 * (A_max : ℝ) := by
            have hnn : 0 ≤ ∑ a ∈ Icc 1 A_max, (1 : ℝ) / Real.sqrt (a : ℝ) :=
              sum_nonneg fun _ _ => by positivity
            calc
              _ ≤ (2 * Real.sqrt (A_max : ℝ)) * (2 * Real.sqrt (A_max : ℝ)) :=
                  mul_le_mul hs hs hnn (by positivity)
              _ = 4 * (Real.sqrt (A_max : ℝ)) ^ 2 := by ring
              _ = 4 * (A_max : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          calc
            16 * u * _ ≤ 16 * u * (4 * (A_max : ℝ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 64 * u * (A_max : ℝ) := by ring
            _ ≤ 128 * u * (3 * Y / (Z : ℝ) ^ 2) := by nlinarith
        have h2 : ∑ _a ∈ Icc 1 A_max, ∑ _b ∈ Icc 1 A_max, Real.sqrt u ≤
            (3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right]
          have : (A_max : ℝ) * (A_max : ℝ) ≤ (3 * Y / (Z : ℝ) ^ 2) ^ 2 := by
            rw [sq]; exact mul_le_mul hAmax hAmax (Nat.cast_nonneg _) (by positivity)
          nlinarith [Real.sqrt_nonneg u]
        have hadd : ∀ x, ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
            (16 * u / Real.sqrt ((a : ℝ) * (b : ℝ)) + x) =
            (∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, 16 * u / Real.sqrt ((a : ℝ) * (b : ℝ))) +
            (∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, x) := by
          intro x; simp_rw [sum_add_distrib]
        rw [hadd]
        linarith

lemma sf3_tail_L2 (Y u : ℝ) (Z M : ℕ)
    (hY : 2 ≤ Y) (hu1 : 1 ≤ u) (huY : u ≤ Y / 2)
    (hZ : 1 ≤ Z) (hZM : Z ≤ M) :
    (∫ y in Set.Icc (Y / 2) (2 * Y),
      (∑ r ∈ Ioc Z M, sf3_mu r *
        ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) ^ 2) ≤
      24 * Y * u / (Z : ℝ) +
      u * ((Nat.log 2 M : ℝ) + 1) *
        (128 * u * (3 * Y / (Z : ℝ) ^ 2) + (3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) := by
  let J := Set.Icc (Y / 2) (2 * Y)
  let N_hi := ⌊3 * Y⌋₊
  let S_m := Ioc ⌊Y / 2⌋₊ N_hi
  let h_tail : ℕ → ℝ := fun m => ∑ r ∈ Ioc Z M, if r ^ 2 ∣ m then 1 else 0
  have hu0 : 0 ≤ u := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hpoint : ∀ y ∈ J,
      (∑ r ∈ Ioc Z M, sf3_mu r *
        ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) ^ 2 ≤
      ∑ m ∈ S_m, ∑ n ∈ S_m, (h_tail m * h_tail n) *
        (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ)).indicator (fun _ => (1 : ℝ)) y := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hyu : y + u ≤ 3 * Y := by linarith [hy.2]
    have hsub : Ioc ⌊y⌋₊ ⌊y + u⌋₊ ⊆ S_m := fun m hm =>
      mem_Ioc.mpr ⟨(Nat.floor_mono hy.1).trans_lt (mem_Ioc.mp hm).1,
        (mem_Ioc.mp hm).2.trans (Nat.floor_mono hyu)⟩
    have hmem_ind : ∀ m ∈ Ioc ⌊y⌋₊ ⌊y + u⌋₊, y ∈ Set.Ico ((m : ℝ) - u) (m : ℝ) := by
      intro m hm
      have hlt : y < (m : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hm).1
      have hle : (m : ℝ) ≤ y + u := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by linarith))
      exact ⟨by linarith, hlt⟩
    have h1 : |∑ r ∈ Ioc Z M, sf3_mu r *
        ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))| ≤
        ∑ m ∈ S_m, h_tail m * (Set.Ico ((m : ℝ) - u) (m : ℝ)).indicator (fun _ => (1 : ℝ)) y := by
      calc
        |∑ r ∈ Ioc Z M, sf3_mu r *
            ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))|
          ≤ ∑ r ∈ Ioc Z M, |sf3_mu r| *
              |((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_); rw [abs_mul]
        _ ≤ ∑ r ∈ Ioc Z M, (((Ioc ⌊y⌋₊ ⌊y + u⌋₊).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := by
            refine sum_le_sum fun r hr => ?_
            have hr0 : 0 < r ^ 2 := pow_pos (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1) 2
            rw [← sf3_count_dvd_Ioc y u hy0 hu0 hr0]
            have hnn : 0 ≤ (((Ioc ⌊y⌋₊ ⌊y + u⌋₊).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := Nat.cast_nonneg _
            have hle1 : |(((Ioc ⌊y⌋₊ ⌊y + u⌋₊).filter (fun m => r ^ 2 ∣ m)).card : ℝ)| =
                (((Ioc ⌊y⌋₊ ⌊y + u⌋₊).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := abs_of_nonneg hnn
            rw [hle1]
            exact mul_le_of_le_one_left hnn (sf3_mu_abs r)
        _ = ∑ m ∈ Ioc ⌊y⌋₊ ⌊y + u⌋₊, h_tail m := by
            simp_rw [h_tail, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            exact sum_comm
        _ = ∑ m ∈ Ioc ⌊y⌋₊ ⌊y + u⌋₊,
              h_tail m * (Set.Ico ((m : ℝ) - u) (m : ℝ)).indicator (fun _ => (1 : ℝ)) y := by
            refine sum_congr rfl fun m hm => ?_
            rw [Set.indicator_of_mem (hmem_ind m hm), mul_one]
        _ ≤ ∑ m ∈ S_m,
              h_tail m * (Set.Ico ((m : ℝ) - u) (m : ℝ)).indicator (fun _ => (1 : ℝ)) y := by
            refine sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
            exact mul_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have htail_nn (m : ℕ) : 0 ≤ h_tail m := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hrhs_nn : 0 ≤ ∑ m ∈ S_m, h_tail m * (Set.Ico ((m : ℝ) - u) (m : ℝ)).indicator (fun _ => (1 : ℝ)) y :=
      sum_nonneg fun m _ => mul_nonneg (htail_nn m) (Set.indicator_nonneg (fun _ _ => zero_le_one) y)
    have hsq := sq_le_sq' (by linarith [abs_nonneg (∑ r ∈ Ioc Z M, sf3_mu r *
      ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))), hrhs_nn]) h1
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h1 : y ∈ Set.Ico ((m : ℝ) - u) (m : ℝ) <;>
      by_cases h2 : y ∈ Set.Ico ((n : ℝ) - u) (n : ℝ) <;>
      simp [Set.indicator, h1, h2]; try ring
  have hint_lhs : IntegrableOn (fun y => (∑ r ∈ Ioc Z M, sf3_mu r *
      ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) ^ 2) J := by
    have hm : Measurable (fun y : ℝ => (∑ r ∈ Ioc Z M, sf3_mu r *
        ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) ^ 2) := by
      refine Measurable.pow_const (Finset.measurable_sum _ fun r _ => ?_) 2
      have hm1 : Measurable (fun y : ℝ => (⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)) :=
        measurable_from_top.comp (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))
      have hm2 : Measurable (fun y : ℝ => (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)) :=
        measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const _))
      exact measurable_const.mul (hm1.sub hm2)
    refine (integrableOn_const (C := (((Ioc Z M).card : ℝ) * (u + 1)) ^ 2)
      measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_sq]
    have hbd : |∑ r ∈ Ioc Z M, sf3_mu r *
        ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))| ≤
        ((Ioc Z M).card : ℝ) * (u + 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ r ∈ Ioc Z M, |sf3_mu r *
            ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))|
          ≤ ∑ r ∈ Ioc Z M, (u + 1) := by
            refine sum_le_sum fun r hr => ?_
            have hr1 : (1 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (pow_pos (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1) 2)
            rw [abs_mul]
            have h_abs : |((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))| ≤ u + 1 := by
              rw [abs_le]
              have hf1 : y / ((r ^ 2 : ℕ) : ℝ) - 1 < (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) := Int.sub_one_lt_floor _
              have hf3 : (⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) ≤ (y + u) / ((r ^ 2 : ℕ) : ℝ) := Int.floor_le _
              have hf4 : (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) ≤ (⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) := by
                exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
              have hdiv : u / ((r ^ 2 : ℕ) : ℝ) ≤ u := div_le_self hu0 hr1
              have hsub_div : (y + u) / ((r ^ 2 : ℕ) : ℝ) - y / ((r ^ 2 : ℕ) : ℝ) = u / ((r ^ 2 : ℕ) : ℝ) := by ring
              constructor <;> linarith
            calc
              |sf3_mu r| * |((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))|
                ≤ 1 * (u + 1) := mul_le_mul (sf3_mu_abs r) h_abs (abs_nonneg _) zero_le_one
              _ = u + 1 := one_mul _
        _ = ((Ioc Z M).card : ℝ) * (u + 1) := by rw [sum_const, nsmul_eq_mul]
    have := sq_le_sq' (by linarith [abs_nonneg (∑ r ∈ Ioc Z M, sf3_mu r *
      ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ)))]) hbd
    simpa [abs_sq] using this
  have hint_term (m n : ℕ) : IntegrableOn (fun y : ℝ => (h_tail m * h_tail n) *
      (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ)).indicator (fun _ => (1 : ℝ)) y) J := by
    refine Integrable.const_mul ?_ _
    refine (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne).mono'
      ((measurable_const.indicator (measurableSet_Ico.inter measurableSet_Ico)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
    exact Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) y
  have hint_rhs : IntegrableOn (fun y => ∑ m ∈ S_m, ∑ n ∈ S_m, (h_tail m * h_tail n) *
      (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ)).indicator (fun _ => (1 : ℝ)) y) J :=
    integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hint_term m n
  have hint_le : (∫ y in J, (∑ r ∈ Ioc Z M, sf3_mu r *
      ((⌊(y + u) / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ) - (⌊y / ((r ^ 2 : ℕ) : ℝ)⌋ : ℝ))) ^ 2) ≤
      ∑ m ∈ S_m, ∑ n ∈ S_m, (h_tail m * h_tail n) *
        (if |(m : ℝ) - (n : ℝ)| < u then u else 0) := by
    refine (setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hpoint y hy
    · rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hint_term m n))]
      refine sum_le_sum fun m _ => ?_
      rw [integral_finsetSum _ (fun n _ => hint_term m n)]
      refine sum_le_sum fun n _ => ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
        (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      rw [setIntegral_indicator (measurableSet_Ico.inter measurableSet_Ico),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Set.inter_comm]
      by_cases hne : (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ) ∩ J).Nonempty
      · obtain ⟨x₀, ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩, _⟩ := hne
        have hdist : |(m : ℝ) - (n : ℝ)| < u := abs_lt.mpr ⟨by linarith, by linarith⟩
        rw [if_pos hdist]
        have hsub_vol : (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ) ∩ J) ⊆
            Set.Ico ((m : ℝ) - u) (m : ℝ) := Set.inter_subset_left.trans Set.inter_subset_left
        have hvol : volume (Set.Ico ((m : ℝ) - u) (m : ℝ) ∩ Set.Ico ((n : ℝ) - u) (n : ℝ) ∩ J) ≤
            volume (Set.Ico ((m : ℝ) - u) (m : ℝ)) := measure_mono hsub_vol
        rw [Real.volume_Ico, sub_sub_cancel] at hvol
        exact ENNReal.toReal_le_of_le_ofReal hu0 hvol
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, ENNReal.toReal_zero]
        split_ifs <;> linarith
  refine hint_le.trans ?_
  have hsplit_sum : (∑ m ∈ S_m, ∑ n ∈ S_m, (h_tail m * h_tail n) *
      (if |(m : ℝ) - (n : ℝ)| < u then u else 0)) =
      u * (∑ m ∈ S_m, (h_tail m) ^ 2) +
      u * (∑ m ∈ S_m, ∑ n ∈ S_m, if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) := by
    have h1 : ∀ m ∈ S_m, (∑ n ∈ S_m, (h_tail m * h_tail n) * (if |(m : ℝ) - (n : ℝ)| < u then u else 0)) =
        u * (h_tail m) ^ 2 +
        u * (∑ n ∈ S_m, if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) := by
      intro m hm
      rw [← add_sum_erase S_m _ hm]
      have hdiag : (h_tail m * h_tail m) * (if |(m : ℝ) - (m : ℝ)| < u then u else 0) = u * (h_tail m) ^ 2 := by
        have h0 : |(m : ℝ) - (m : ℝ)| < u := by simp; linarith
        rw [if_pos h0]; ring
      rw [hdiag]
      conv_rhs => rw [← add_sum_erase S_m _ hm]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, mul_zero, zero_add]
      congr 1; rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have hne : m ≠ n := (mem_erase.mp hn).1.symm
      by_cases hd : |(m : ℝ) - (n : ℝ)| < u <;> simp [hne, hd]; try ring
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [hsplit_sum]
  have hdiag_bd : u * (∑ m ∈ S_m, (h_tail m) ^ 2) ≤ 24 * Y * u / (Z : ℝ) := by
    have hsub_m : S_m ⊆ Icc 1 N_hi := fun m hm =>
      mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1),
        (mem_Ioc.mp hm).2⟩
    have hsum_m : ∑ m ∈ S_m, (h_tail m) ^ 2 ≤ ∑ m ∈ Icc 1 N_hi, (h_tail m) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub_m fun _ _ _ => sq_nonneg _
    have hsq_m : ∑ m ∈ Icc 1 N_hi, (h_tail m) ^ 2 =
        ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
          ∑ m ∈ Icc 1 N_hi, (if (r.lcm s) ^ 2 ∣ m then (1 : ℝ) else 0) := by
      have h1 (m : ℕ) : (h_tail m) ^ 2 = ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
          (if (r.lcm s) ^ 2 ∣ m then (1 : ℝ) else 0) := by
        unfold h_tail; rw [sq, sum_mul]
        refine sum_congr rfl fun r hr => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s hs => ?_
        have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
        have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hs).1
        have hiff : r ^ 2 ∣ m ∧ s ^ 2 ∣ m ↔ (r.lcm s) ^ 2 ∣ m := by
          rw [← sf3_lcm_sq hr0 hs0, Nat.lcm_dvd_iff]
        by_cases h1' : (r.lcm s) ^ 2 ∣ m
        · have h2' := hiff.mpr h1'
          simp [h1', h2'.1, h2'.2]
        · have h2' : ¬ (r ^ 2 ∣ m ∧ s ^ 2 ∣ m) := fun h => h1' (hiff.mp h)
          by_cases hr' : r ^ 2 ∣ m <;> by_cases hs' : s ^ 2 ∣ m
          · exact (h2' ⟨hr', hs'⟩).elim
          · simp [hr', hs', h1']
          · simp [hr', hs', h1']
          · simp [hr', hs', h1']
      simp_rw [h1]; rw [sum_comm]; refine sum_congr rfl fun r _ => sum_comm
    have hmult (d : ℕ) (hd : 0 < d) :
        (∑ m ∈ Icc 1 N_hi, if d ∣ m then (1 : ℝ) else 0) ≤ 3 * Y / (d : ℝ) := by
      have heq : (∑ m ∈ Icc 1 N_hi, if d ∣ m then (1 : ℝ) else 0) =
          (((Ioc (⌊(0 : ℝ)⌋₊) ⌊0 + 3 * Y⌋₊).filter (fun m => d ∣ m)).card : ℝ) := by
        rw [Nat.floor_zero, zero_add]
        have hI : Ioc 0 N_hi = Icc 1 N_hi := by ext k; simp only [mem_Ioc, mem_Icc, N_hi]; omega
        rw [hI, card_filter, Nat.cast_sum]; push_cast; rfl
      rw [heq, sf3_count_dvd_Ioc 0 (3 * Y) le_rfl (by linarith) hd, zero_add]
      have h0 : ⌊(0 : ℝ) / (d : ℝ)⌋ = 0 := by simp
      rw [h0, Int.cast_zero, sub_zero]
      exact Int.floor_le _
    have hlcm_sum : ∑ m ∈ Icc 1 N_hi, (h_tail m) ^ 2 ≤ 24 * Y / (Z : ℝ) := by
      rw [hsq_m]
      calc
        ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, ∑ m ∈ Icc 1 N_hi, (if (r.lcm s) ^ 2 ∣ m then (1 : ℝ) else 0)
          ≤ ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, 3 * Y / ((r.lcm s : ℝ) ^ 2) := by
            refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
            have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
            have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hs).1
            simpa only [Nat.cast_pow] using hmult ((r.lcm s) ^ 2) (pow_pos (Nat.lcm_pos hr0 hs0) 2)
        _ = 3 * Y * ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, (1 : ℝ) / ((r.lcm s : ℝ) ^ 2) := by
            rw [mul_sum]; refine sum_congr rfl fun r _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
        _ ≤ 3 * Y * (8 / (Z : ℝ)) :=
            mul_le_mul_of_nonneg_left (sf3_sum_lcm_inv_sq Z M hZ hZM) (by linarith)
        _ = 24 * Y / (Z : ℝ) := by ring
    calc
      u * (∑ m ∈ S_m, (h_tail m) ^ 2)
        ≤ u * (24 * Y / (Z : ℝ)) := mul_le_mul_of_nonneg_left (hsum_m.trans hlcm_sum) hu0
      _ = 24 * Y * u / (Z : ℝ) := by ring
  let A_max : ℕ := ⌊3 * Y / (Z : ℝ) ^ 2⌋₊
  have hA_max : (A_max : ℝ) ≤ 3 * Y / (Z : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hoff_bd : ∑ m ∈ S_m, ∑ n ∈ S_m,
      (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) ≤
      ((Nat.log 2 M : ℝ) + 1) *
        (128 * u * (3 * Y / (Z : ℝ) ^ 2) + (3 * Y / (Z : ℝ) ^ 2) ^ 2 * Real.sqrt u) := by
    have hexpand : (∑ m ∈ S_m, ∑ n ∈ S_m,
        if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) ≤
        ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
          (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) := by
      have h1 : (∑ m ∈ S_m, ∑ n ∈ S_m,
          if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) =
          ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, ∑ m ∈ S_m, ∑ n ∈ S_m,
            (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) := by
        have hm_eq (m n : ℕ) : (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0) =
            ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
              if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0 := by
          by_cases hmn : m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u
          · rw [if_pos hmn]; dsimp [h_tail]; rw [sum_mul]; refine sum_congr rfl fun r _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun s _ => ?_
            by_cases hr : r ^ 2 ∣ m <;> by_cases hs : s ^ 2 ∣ n <;> simp [hmn, hr, hs]
          · rw [if_neg hmn]; symm; refine sum_eq_zero fun r _ => sum_eq_zero fun s _ => if_neg (fun h => hmn ⟨h.1, h.2.1⟩)
        calc
          ∑ m ∈ S_m, ∑ n ∈ S_m, (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u then h_tail m * h_tail n else 0)
            = ∑ m ∈ S_m, ∑ n ∈ S_m, ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
                (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) :=
              sum_congr rfl fun m _ => sum_congr rfl fun n _ => hm_eq m n
          _ = ∑ m ∈ S_m, ∑ r ∈ Ioc Z M, ∑ n ∈ S_m, ∑ s ∈ Ioc Z M,
                (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ r ∈ Ioc Z M, ∑ m ∈ S_m, ∑ n ∈ S_m, ∑ s ∈ Ioc Z M,
                (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) := sum_comm
          _ = ∑ r ∈ Ioc Z M, ∑ m ∈ S_m, ∑ s ∈ Ioc Z M, ∑ n ∈ S_m,
                (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
          _ = ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, ∑ m ∈ S_m, ∑ n ∈ S_m,
                (if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) :=
              sum_congr rfl fun _ _ => sum_comm
      rw [h1]
      have hcomm_rhs :
          (∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M,
            (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0)) =
          ∑ r ∈ Ioc Z M, ∑ s ∈ Ioc Z M, ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
            (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) := by
        calc
          _ = ∑ a ∈ Icc 1 A_max, ∑ r ∈ Ioc Z M, ∑ b ∈ Icc 1 A_max, ∑ s ∈ Ioc Z M,
                (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) :=
              sum_congr rfl fun _ _ => sum_comm
          _ = ∑ r ∈ Ioc Z M, ∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max, ∑ s ∈ Ioc Z M,
                (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) := sum_comm
          _ = ∑ r ∈ Ioc Z M, ∑ a ∈ Icc 1 A_max, ∑ s ∈ Ioc Z M, ∑ b ∈ Icc 1 A_max,
                (if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_congr rfl fun _ _ => sum_comm
      rw [hcomm_rhs]
      refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
      have hs0 : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hs).1
      let P := (S_m ×ˢ S_m).filter (fun mn => mn.1 ≠ mn.2 ∧ |(mn.1 : ℝ) - (mn.2 : ℝ)| < u ∧
        r ^ 2 ∣ mn.1 ∧ s ^ 2 ∣ mn.2)
      let Q := (Icc 1 A_max ×ˢ Icc 1 A_max).filter (fun ab => ab.1 * r ^ 2 ≠ ab.2 * s ^ 2 ∧
        |(ab.1 * r ^ 2 : ℝ) - (ab.2 * s ^ 2 : ℝ)| < u)
      have hP_eq : (∑ m ∈ S_m, ∑ n ∈ S_m,
          if m ≠ n ∧ |(m : ℝ) - (n : ℝ)| < u ∧ r ^ 2 ∣ m ∧ s ^ 2 ∣ n then (1 : ℝ) else 0) =
          (P.card : ℝ) := by
        symm; rw [card_filter, Nat.cast_sum, Finset.sum_product]; simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hQ_eq : (∑ a ∈ Icc 1 A_max, ∑ b ∈ Icc 1 A_max,
          if a * r ^ 2 ≠ b * s ^ 2 ∧ |(a * r ^ 2 : ℝ) - (b * s ^ 2 : ℝ)| < u then (1 : ℝ) else 0) =
          (Q.card : ℝ) := by
        symm; rw [card_filter, Nat.cast_sum, Finset.sum_product]; simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [hP_eq, hQ_eq]; norm_cast
      refine card_le_card_of_injOn (fun mn => (mn.1 / r ^ 2, mn.2 / s ^ 2)) ?_ ?_
      · intro ⟨m, n⟩ hmn
        obtain ⟨hm_prod, hne, hdist, hrd, hsd⟩ := mem_filter.mp hmn
        obtain ⟨hm, hn⟩ := mem_product.mp hm_prod
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1)
        have hn1 : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1)
        have hmM : m ≤ N_hi := (mem_Ioc.mp hm).2
        have hnM : n ≤ N_hi := (mem_Ioc.mp hn).2
        have ha_eq : (m / r ^ 2) * r ^ 2 = m := Nat.div_mul_cancel hrd
        have hb_eq : (n / s ^ 2) * s ^ 2 = n := Nat.div_mul_cancel hsd
        have ha1 : 1 ≤ m / r ^ 2 := Nat.div_pos (Nat.le_of_dvd hm1 hrd) (pow_pos hr0 2)
        have hb1 : 1 ≤ n / s ^ 2 := Nat.div_pos (Nat.le_of_dvd hn1 hsd) (pow_pos hs0 2)
        have ha_max : m / r ^ 2 ≤ A_max := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have hmY : (m : ℝ) ≤ 3 * Y := (Nat.cast_le.mpr hmM).trans (Nat.floor_le (by positivity))
          have hrZ : (Z : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr; exact_mod_cast (mem_Ioc.mp hr).1.le
          have h1' : ((m / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast ha_eq
          nlinarith [show (0 : ℝ) ≤ (m / r ^ 2 : ℕ) from Nat.cast_nonneg _]
        have hb_max : n / s ^ 2 ≤ A_max := by
          rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
          have hnY : (n : ℝ) ≤ 3 * Y := (Nat.cast_le.mpr hnM).trans (Nat.floor_le (by positivity))
          have hsZ : (Z : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by gcongr; exact_mod_cast (mem_Ioc.mp hs).1.le
          have h1' : ((n / s ^ 2 : ℕ) : ℝ) * (s : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hb_eq
          nlinarith [show (0 : ℝ) ≤ (n / s ^ 2 : ℕ) from Nat.cast_nonneg _]
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, ha_max⟩,
          mem_Icc.mpr ⟨hb1, hb_max⟩⟩, ?_, ?_⟩)
        · rw [ha_eq, hb_eq]; exact hne
        · have h1' : (((m / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2) = (m : ℝ) := by exact_mod_cast ha_eq
          have h2' : (((n / s ^ 2 : ℕ) : ℝ) * (s : ℝ) ^ 2) = (n : ℝ) := by exact_mod_cast hb_eq
          rw [h1', h2']; exact hdist
      · intro ⟨m1, n1⟩ h1 ⟨m2, n2⟩ h2 heq
        obtain ⟨_, _, _, hrd1, hsd1⟩ := mem_filter.mp h1
        obtain ⟨_, _, _, hrd2, hsd2⟩ := mem_filter.mp h2
        have hm := congrArg Prod.fst heq
        have hn := congrArg Prod.snd heq
        exact Prod.ext
          ((Nat.div_mul_cancel hrd1).symm.trans ((congrArg (· * r ^ 2) hm).trans (Nat.div_mul_cancel hrd2)))
          ((Nat.div_mul_cancel hsd1).symm.trans ((congrArg (· * s ^ 2) hn).trans (Nat.div_mul_cancel hsd2)))
    exact hexpand.trans (sf3_tail_offdiag_bd Y u Z M A_max hY0 hu0 hZ hZM hA_max)
  have hsum := add_le_add hdiag_bd (mul_le_mul_of_nonneg_left hoff_bd hu0); linarith


end
