import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part028
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part032
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part034
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part035

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped BigOperators

noncomputable def typeIPrefixMax (X d : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) : ℝ :=
  (Finset.range (X / d + 1)).sup' ⟨0, by simp⟩
    (fun k => ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖)

theorem norm_divisorCorrelation_prefix_le_typeIPrefixMax {X d k : ℕ}
    (hk : k ≤ X / d) (A : Finset ℕ) (F : ℕ → ℂ) :
    ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖ ≤ typeIPrefixMax X d A F := by
  unfold typeIPrefixMax
  exact Finset.le_sup' (fun j : ℕ => ‖divisorCorrelation (A.filter (· ≤ d * j)) F d‖)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem exists_typeIPrefixMax (X d : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) :
    ∃ k ≤ X / d, typeIPrefixMax X d A F = ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖ := by
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (X / d + 1))
    (H := ⟨0, by simp⟩) (fun k => ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖)
  exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), he⟩

private theorem typeIPrefixMax_nonneg (X d : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) :
    0 ≤ typeIPrefixMax X d A F :=
  (norm_nonneg _).trans (norm_divisorCorrelation_prefix_le_typeIPrefixMax (Nat.zero_le _) A F)

theorem typeIPrefixMax_le {X d : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 X) (F : ℕ → ℂ)
    (hF : ∀ n ∈ A, ‖F n‖ ≤ 1) : typeIPrefixMax X d A F ≤ ((X / d : ℕ) : ℝ) := by
  obtain ⟨k, _, hk⟩ := exists_typeIPrefixMax X d A F
  rw [hk]
  let S := (A.filter (· ≤ d * k)).filter (d ∣ ·)
  change ‖∑ n ∈ S, F n‖ ≤ _
  have hsub : S ⊆ (Finset.Ioc 0 X).filter (d ∣ ·) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn', hd⟩
    exact Finset.mem_filter.mpr ⟨hA (Finset.mem_filter.mp hn').1, hd⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.Ioc_filter_dvd_card_eq_div X d)

def DenseTypeIPrefixes (X D : ℕ) (A : Finset ℕ) (F : ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ i ≤ Nat.log 2 D, let B := dyadicFactorBlock 0 D i
      let E := B.filter (fun d => (δ / 2) * ((X : ℝ) / 2 ^ i) ≤ typeIPrefixMax X d A F)
      (δ / 2) * (2 : ℝ) ^ i ≤ (E.card : ℝ) ∧
      ∀ d ∈ E, ∃ k ≤ X / d, (δ / 2) * ((X : ℝ) / 2 ^ i) ≤
        ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖

theorem exists_dense_large_typeIPrefixes {X D : ℕ} (hX : 0 < X) (A : Finset ℕ)
    (hA : A ⊆ Finset.Ioc 0 X) (F : ℕ → ℂ) (hF : ∀ n ∈ A, ‖F n‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : ((Nat.log 2 D + 1 : ℕ) : ℝ) * (δ * X) <
      ∑ d ∈ Finset.Ioc 0 D, typeIPrefixMax X d A F) :
    DenseTypeIPrefixes X D A F δ := by
  obtain ⟨i, hi, hsum⟩ : ∃ i ∈ Finset.range (Nat.log 2 D + 1),
      δ * (X : ℝ) < ∑ d ∈ dyadicFactorBlock 0 D i, typeIPrefixMax X d A F := by
    by_contra! h
    apply (not_le_of_gt hlarge)
    rw [sum_eq_dyadicFactorBlocks 0 D]
    calc
      _ ≤ ∑ _i ∈ Finset.range (Nat.log 2 D + 1), δ * (X : ℝ) := Finset.sum_le_sum h
      _ = _ := by simp [nsmul_eq_mul]
  let B := dyadicFactorBlock 0 D i
  let b (d : ℕ) := typeIPrefixMax X d A F
  let H := (X : ℝ) / (2 : ℝ) ^ i
  let T := (δ / 2) * H
  have hH : 0 < H := div_pos (by exact_mod_cast hX) (by positivity)
  have hcard : (B.card : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast card_dyadicFactorBlock_le 0 D i
  have hb (d : ℕ) (hd : d ∈ B) : b d ≤ H := by
    have hd' : (2 : ℝ) ^ i ≤ (d : ℝ) := by exact_mod_cast (mem_dyadicFactorBlock.mp hd).2.2.1
    exact (typeIPrefixMax_le A hA F hF).trans
      (Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd'))
  have hT : 0 ≤ T := mul_nonneg (by positivity) hH.le
  have hbn (d : ℕ) : 0 ≤ b d := typeIPrefixMax_nonneg X d A F
  have hbnorm (d : ℕ) : ‖b d‖ = b d := Real.norm_of_nonneg (hbn d)
  have hbound := norm_sum_mul_le_card_threshold B (fun _ => (1 : ℂ)) (fun d => (b d : ℂ))
    (W := 1) (M := H) (T := T) zero_le_one hT (by simp)
    (fun d hd => by simpa only [Complex.norm_real, hbnorm] using hb d hd)
  have hnonneg : 0 ≤ ∑ d ∈ B, b d := Finset.sum_nonneg fun d _ => hbn d
  simp only [one_mul, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg hnonneg, hbnorm] at hbound
  let E := B.filter (fun d => T ≤ b d)
  have hbound' : δ * (X : ℝ) ≤ ((2 : ℝ) ^ i * (δ / 2) + (E.card : ℝ)) * H := by
    calc
      _ ≤ ∑ d ∈ B, b d := hsum.le
      _ ≤ (B.card : ℝ) * T + (E.card : ℝ) * H := hbound
      _ ≤ (2 : ℝ) ^ i * T + (E.card : ℝ) * H :=
        (add_le_add) (mul_le_mul_of_nonneg_right hcard hT) le_rfl
      _ = _ := by dsimp only [T]; ring
  have hXeq : (2 : ℝ) ^ i * H = (X : ℝ) := by
    dsimp [H]
    field_simp
  rw [← hXeq, ← mul_assoc] at hbound'
  have hcancel := (mul_le_mul_iff_left₀ hH).mp hbound'
  refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), by linarith, ?_⟩
  intro d hd
  obtain ⟨k, hk, heq⟩ := exists_typeIPrefixMax X d A F
  exact ⟨k, hk, heq ▸ (Finset.mem_filter.mp hd).2⟩

theorem prime_cramer_large_correlation_cases {X U V Q D : ℕ} (hX : 0 < X)
    (hU : U ≤ D) (hUV : U * V ≤ D) (hD : D ≤ X)
    (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 X) (F : ℕ → ℂ) (hF : ∀ n ∈ A, ‖F n‖ ≤ 1)
    {δ E : ℝ} (hδ : 0 ≤ δ)
    (hlarge :
      (3 * Real.log (X : ℝ) + cramerNormalization Q) *
          (((Nat.log 2 D + 1 : ℕ) : ℝ) * (δ * X)) +
        (V : ℝ) * Real.log (X : ℝ) + ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ 2 * E +
        (∑ n ∈ Finset.Ioc 0 X, |cramerWeight Q n - cramerTruncatedWeight Q D n|) <
        ‖∑ n ∈ A, ((ArithmeticFunction.vonMangoldt n - cramerWeight Q n : ℝ) : ℂ) * F n‖) :
    DenseTypeIPrefixes X D A F δ ∨
      ∃ i ≤ Nat.log 2 X, ∃ j ≤ Nat.log 2 X, E < ‖vaughanTypeIIBlock X U V i j A F‖ := by
  let b (d : ℕ) := typeIPrefixMax X d A F
  by_cases hI : ((Nat.log 2 D + 1 : ℕ) : ℝ) * (δ * X) < ∑ d ∈ Finset.Ioc 0 D, b d
  · exact Or.inl (exists_dense_large_typeIPrefixes hX A hA F hF hδ hI)
  · apply Or.inr
    apply exists_large_vaughanTypeIIBlock
    by_contra! hII
    have hC : 0 ≤ 3 * Real.log (X : ℝ) + cramerNormalization Q :=
      (add_nonneg) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hX)))
        (cramerNormalization_positive Q).le
    have hnorm := norm_prime_cramer_correlation_le (Q := Q) hX hU hUV hD A hA F hF b (fun _ _ _ hk =>
      norm_divisorCorrelation_prefix_le_typeIPrefixMax hk A F)
    exact (not_le_of_gt hlarge) (hnorm.trans (add_le_add
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_of_not_gt hI) hC) le_rfl) hII)
      le_rfl))

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped BigOperators

private theorem typeIPrefixProgression_eq_image {U V q r d k : ℕ} (hd : 0 < d) :
    (((Finset.Ioc U V).filter (fun n => n % q = r)).filter (· ≤ d * k)).filter (d ∣ ·) =
      ((Finset.Icc (U / d + 1) (min k (V / d))).filter (fun m => (d * m) % q = r)).image
        (d * ·) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc, le_min_iff]
  have hlow (m : ℕ) : U / d + 1 ≤ m ↔ U < d * m := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm m d]
  have hhigh (m : ℕ) : m ≤ V / d ↔ d * m ≤ V := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm m d]
  constructor
  · rintro ⟨⟨⟨⟨hU, hV⟩, hr⟩, hk⟩, m, rfl⟩
    exact ⟨m, ⟨⟨(hlow m).mpr hU,
      Nat.le_of_mul_le_mul_left hk hd, (hhigh m).mpr hV⟩, hr⟩, rfl⟩
  · rintro ⟨m, ⟨⟨hU, hk, hV⟩, hr⟩, rfl⟩
    exact ⟨⟨⟨⟨(hlow m).mp hU, (hhigh m).mp hV⟩, hr⟩,
      Nat.mul_le_mul_left d hk⟩, ⟨m, rfl⟩⟩

theorem typeIPrefix_progression_image {U V q r d k : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hS : ((((Finset.Ioc U V).filter (fun n => n % q = r)).filter (· ≤ d * k)).filter
      (d ∣ ·)).Nonempty) :
    let Q := q / Nat.gcd q d
    ∃ b < Q, ∃ lo hi : ℕ,
      (((Finset.Ioc U V).filter (fun n => n % q = r)).filter (· ≤ d * k)).filter (d ∣ ·) =
        (Finset.Icc lo hi).image (fun x => d * (Q * x + b)) := by
  intro Q
  let I := Finset.Icc (U / d + 1) (min k (V / d))
  have himage := typeIPrefixProgression_eq_image (U := U) (V := V) (q := q) (r := r)
    (k := k) hd
  rw [himage] at hS ⊢
  obtain ⟨n, hn⟩ := hS
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hn
  have hr₀ : (d * m₀) % q = r := (Finset.mem_filter.mp hm₀).2
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left d hq) (Nat.gcd_pos_of_pos_left d hq)
  let b := m₀ % Q
  have hb : b < Q := Nat.mod_lt _ hQ
  have hdQ : q ∣ d * Q := by
    have hg : q ∣ Nat.gcd q d * Q := by
      dsimp only [Q]
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)]
    exact hg.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right q d) Q)
  have hres (m : ℕ) : (d * m) % q = r ↔ m % Q = b := by
    rw [← hr₀]
    change (d * m ≡ d * m₀ [MOD q]) ↔ (m ≡ m₀ [MOD Q])
    exact ⟨Nat.ModEq.cancel_left_div_gcd hq, fun h => (h.mul_left' d).of_dvd hdQ⟩
  have hfilter : I.filter (fun m => (d * m) % q = r) = I.filter (fun m => m % Q = b) :=
    Finset.filter_congr fun m _ => hres m
  obtain ⟨lo, hi, hcell⟩ := residueClass_Icc_reindex (U / d + 1) (min k (V / d)) Q b hb
  refine ⟨b, hb, lo, hi, ?_⟩
  change (I.filter (fun m => (d * m) % q = r)).image (d * ·) = _
  rw [hfilter, hcell, Finset.image_image]
  rfl

theorem typeIPrefix_progression_subsum {X U V q r d k : ℕ}
    (hVX : V ≤ X) (hd : 0 < d) (hq : 0 < q) (F : ℕ → ℂ) {H : ℝ} (hH : 0 < H) :
    let A := (Finset.Ioc U V).filter (fun n => n % q = r)
    let Q := q / Nat.gcd q d
    (∀ n ∈ A, ‖F n‖ ≤ 1) →
    H ≤ ‖divisorCorrelation (A.filter (· ≤ d * k)) F d‖ →
    ∃ b < Q, ∃ lo hi : ℕ,
      (∀ x ∈ Finset.Icc lo hi, d * (Q * x + b) ∈ A.filter (· ≤ d * k)) ∧
      divisorCorrelation (A.filter (· ≤ d * k)) F d =
        (∑ x ∈ Finset.Icc lo hi, F (d * (Q * x + b))) ∧
      H ≤ ‖∑ x ∈ Finset.Icc lo hi, F (d * (Q * x + b))‖ ∧
      H ≤ ((Finset.Icc lo hi).card : ℝ) ∧
      (Finset.Icc lo hi).card ≤ X / d := by
  intro A Q hF hlarge
  let S := (A.filter (· ≤ d * k)).filter (d ∣ ·)
  have hS : S.Nonempty := by
    by_contra h
    have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change H ≤ ‖∑ n ∈ S, F n‖ at hlarge
    simp only [hz, Finset.sum_empty, norm_zero] at hlarge
    exact (not_le_of_gt hH) hlarge
  obtain ⟨b, hb, lo, hi, himage⟩ := typeIPrefix_progression_image hd hq hS
  let g (x : ℕ) := d * (Q * x + b)
  change S = (Finset.Icc lo hi).image g at himage
  have hQ : 0 < Q := (Nat.zero_le b).trans_lt hb
  have hg : Function.Injective g := fun _ _ he =>
    Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd he))
  have hmem (x : ℕ) (hx : x ∈ Finset.Icc lo hi) : g x ∈ A.filter (· ≤ d * k) := by
    have hm : g x ∈ S := himage.symm ▸ Finset.mem_image_of_mem g hx
    exact (Finset.mem_filter.mp hm).1
  have heq : divisorCorrelation (A.filter (· ≤ d * k)) F d =
      ∑ x ∈ Finset.Icc lo hi, F (g x) := by
    change (∑ n ∈ S, F n) = _
    rw [himage, Finset.sum_image hg.injOn]
  have hnorm : ‖∑ x ∈ Finset.Icc lo hi, F (g x)‖ ≤ ((Finset.Icc lo hi).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ Finset.Icc lo hi, (1 : ℝ) :=
        Finset.sum_le_sum fun x hx => hF _ (Finset.mem_filter.mp (hmem x hx)).1
      _ = _ := by simp
  have hsub : S ⊆ (Finset.Ioc 0 X).filter (d ∣ ·) := by
    intro n hn
    obtain ⟨hnUV, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    obtain ⟨hU, hV⟩ := Finset.mem_Ioc.mp hnUV
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hU, hV.trans hVX⟩,
      (Finset.mem_filter.mp hn).2⟩
  have hcard : (Finset.Icc lo hi).card = S.card := by
    rw [himage, Finset.card_image_of_injective _ hg]
  rw [heq] at hlarge
  refine ⟨b, hb, lo, hi, hmem, heq, hlarge, hlarge.trans hnorm, ?_⟩
  exact (hcard.trans_le (Finset.card_le_card hsub)).trans_eq (Nat.Ioc_filter_dvd_card_eq_div X d)

theorem exists_dense_large_typeI_dilation_subsums {X D U V q r : ℕ}
    (hX : 0 < X) (hVX : V ≤ X) (hq : 0 < q) (F : ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    let A := (Finset.Ioc U V).filter (fun n => n % q = r)
    (∀ n ∈ A, ‖F n‖ ≤ 1) →
    DenseTypeIPrefixes X D A F δ →
    ∃ i ≤ Nat.log 2 D, ∃ T ⊆ dyadicFactorBlock 0 D i, (δ / 2) * (2 : ℝ) ^ i ≤ (T.card : ℝ) ∧
      ∀ d ∈ T, let Q := q / Nat.gcd q d
        ∃ b < Q, ∃ lo hi : ℕ,
          (∀ x ∈ Finset.Icc lo hi, d * (Q * x + b) ∈ A) ∧
          (δ / 2) * ((X : ℝ) / 2 ^ i) ≤ ((Finset.Icc lo hi).card : ℝ) ∧
          (Finset.Icc lo hi).card ≤ X / d ∧
          δ / 2 ≤ ‖∑ x ∈ Finset.Icc lo hi, F (d * (Q * x + b))‖ /
            ((Finset.Icc lo hi).card : ℝ) := by
  intro A hF hDense
  obtain ⟨i, hi, hcard, hlarge⟩ := hDense
  let B := dyadicFactorBlock 0 D i
  let H := (δ / 2) * ((X : ℝ) / 2 ^ i)
  let T := B.filter (fun d => H ≤ typeIPrefixMax X d A F)
  have hH : 0 < H := by
    have hXR : (0 : ℝ) < X := by exact_mod_cast hX
    dsimp only [H]
    positivity
  refine ⟨i, hi, T, Finset.filter_subset _ _, hcard, ?_⟩
  intro d hdT
  obtain ⟨hd, _, hdi, _⟩ := mem_dyadicFactorBlock.mp (Finset.mem_filter.mp hdT).1
  obtain ⟨k, _, hk⟩ := hlarge d hdT
  obtain ⟨b, hb, lo, hi, hmem, _, hnorm, hlen, hlen'⟩ :=
    typeIPrefix_progression_subsum hVX hd hq F hH hF hk
  refine ⟨b, hb, lo, hi, fun x hx => (Finset.mem_filter.mp (hmem x hx)).1, hlen, hlen', ?_⟩
  have hpos : (0 : ℝ) < (Finset.Icc lo hi).card := hH.trans_le hlen
  apply (le_div_iff₀ hpos).mpr
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ δ / 2)).trans hnorm
  refine (show ((Finset.Icc lo hi).card : ℝ) ≤ ((X / d : ℕ) : ℝ) by exact_mod_cast hlen').trans ?_
  exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast hdi))

end PrimeUniformity

end

section
namespace PrimeUniformity

open Filter
open scoped BigOperators

noncomputable def intervalCorrelation (X : ℕ) (w : ℤ → ℝ) (F : ℤ → ℂ) : ℝ :=
  ‖𝔼 n ∈ Finset.Ico (1 : ℤ) (1 + (X : ℤ)), (w n : ℂ) * star (F n)‖

noncomputable def strictVonMangoldtCramerDifference (X : ℕ) (n : ℤ) : ℝ :=
  vonMangoldtWeight n - cramerWeight (strictPrimeUniformityCutoff X) n

def IntervalCorrelationInverse (order : ℕ) (tests : ℕ → ℝ → Set (ℤ → ℂ)) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ (X : ℕ), 0 < X → ∀ p : ℝ, 2 ≤ p →
    ∀ w : ℤ → ℝ, (∀ n ∈ Finset.Ico (1 : ℤ) (1 + (X : ℤ)), |w n| ≤ 1) →
    Real.exp (-p) ≤ intervalGowersNorm order X w →
    ∃ F ∈ tests X ((p + C) ^ C), Real.exp (-((p + C) ^ C)) ≤ intervalCorrelation X w F

private theorem intervalCorrelation_mul_const (X : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (w : ℤ → ℝ) (F : ℤ → ℂ) :
    intervalCorrelation X (fun n => a * w n) F = a * intervalCorrelation X w F := by
  simp only [intervalCorrelation, Complex.ofReal_mul, mul_assoc, ← Finset.mul_expect,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]

theorem eventually_abs_strictVonMangoldtCramerDifference :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop,
      ∀ n ∈ Finset.Ico (1 : ℤ) (1 + (X : ℤ)),
        |strictVonMangoldtCramerDifference X n| ≤ B * Real.log (X : ℝ) ^ (8 : ℕ) := by
  obtain ⟨B, hB, hcramer⟩ := eventually_abs_cramerWeight_le_log_pow
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1 + B, by linarith, ?_⟩
  filter_upwards [hcramer, hlog.eventually_ge_atTop 1] with X hcramer hlog
  intro n hn
  have hn' := Finset.mem_Ico.mp hn
  have hprime : |vonMangoldtWeight n| ≤ Real.log (X : ℝ) := by
    rw [vonMangoldtWeight, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast (show 0 < n.toNat by omega))
        (by exact_mod_cast (show n.toNat ≤ X by omega)))
  calc
    _ ≤ |vonMangoldtWeight n| + |cramerWeight (strictPrimeUniformityCutoff X) n| := abs_sub _ _
    _ ≤ Real.log (X : ℝ) + B * Real.log (X : ℝ) ^ (8 : ℕ) :=
      (add_le_add) hprime (hcramer _ (strictPrimeUniformityCutoff_le X) n)
    _ ≤ _ := by
      rw [add_mul, one_mul]
      have hpow := pow_le_pow_right₀ hlog (show (1 : ℕ) ≤ 8 by decide)
      exact add_le_add (by simpa only [pow_one] using hpow) le_rfl

theorem gowersUniformityEstimate_of_inverse_and_correlation (d A : ℕ)
    (tests : ℕ → ℝ → Set (ℤ → ℂ))
    (hinverse : IntervalCorrelationInverse d.succ tests)
    (horthogonal : ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ᶠ X : ℕ in atTop,
      ∀ p : ℝ, p ≤ Real.log (X : ℝ) ^ b → ∀ F ∈ tests X p,
        intervalCorrelation X (strictVonMangoldtCramerDifference X) F ≤
          M * Real.exp (-(Real.log (X : ℝ) ^ b))) :
    GowersUniformityEstimate d.succ A := by
  obtain ⟨C, hC, hinverse⟩ := hinverse
  obtain ⟨b, M, hb, hM, horthogonal⟩ := horthogonal
  obtain ⟨B, hB, hbounded⟩ := eventually_abs_strictVonMangoldtCramerDifference
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  let r := b / (4 * C)
  have hr : 0 < r := div_pos hb (by positivity)
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hS := (tendsto_rpow_atTop hr).comp hlog
  have hT := (tendsto_rpow_atTop (show 0 < b / 2 by positivity)).comp hlog
  apply gowersUniformityEstimate_of_vonMangoldt_strict_cramer d A one_pos hr
  filter_upwards [horthogonal, hbounded, hlog.eventually_ge_atTop B,
    hS.eventually_ge_atTop (max (C : ℝ) 3), hT.eventually_ge_atTop (max 2 M),
    eventually_log_pow_le_exp_log_rpow 9 hr,
    eventually_ge_atTop (2 * (d.succ + 1))] with X horthogonal hbounded hL hS hT hpoly hX
  let L := Real.log (X : ℝ)
  let S := L ^ r
  let T := L ^ (b / 2)
  let p := 2 * S
  let R := B * L ^ (8 : ℕ)
  let w := strictVonMangoldtCramerDifference X
  have hLpos : 0 < L := zero_lt_one.trans_le (hB.trans hL)
  have hR : 1 ≤ R := by
    apply one_le_mul_of_one_le_of_one_le hB
    exact one_le_pow₀ (hB.trans hL)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hRle : R ≤ Real.exp S := by
    refine (mul_le_mul_of_nonneg_right hL (pow_nonneg hLpos.le 8)).trans ?_
    simpa only [pow_succ'] using hpoly
  have hSthree : 3 ≤ S := (le_max_right (C : ℝ) 3).trans hS
  have hSC : (C : ℝ) ≤ S := (le_max_left (C : ℝ) 3).trans hS
  have hTtwo : 2 ≤ T := (le_max_left (2 : ℝ) M).trans hT
  have hTM : M ≤ T := (le_max_right (2 : ℝ) M).trans hT
  have hTsq : T ^ (2 : ℕ) = L ^ b := by
    dsimp [T]
    rw [← Real.rpow_mul_natCast hLpos.le]
    norm_num
  have hbudget : (p + C) ^ C ≤ T := by
    calc
      _ ≤ (S ^ (2 : ℕ)) ^ C := by
        apply pow_le_pow_left₀ (by dsimp [p]; linarith)
        calc
          p + C ≤ 3 * S := by dsimp [p]; linarith
          _ ≤ S ^ (2 : ℕ) := by nlinarith
      _ = T := by
        dsimp only [S, T]
        rw [← pow_mul, ← Real.rpow_mul_natCast hLpos.le]
        congr 1
        push_cast
        dsimp [r]
        field_simp
        norm_num
  have hdecay : M * Real.exp (-(L ^ b)) < Real.exp (-T) := by
    calc
      _ < Real.exp T * Real.exp (-(L ^ b)) := by
        apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
        exact hTM.trans_lt (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp T))
      _ = Real.exp (T - L ^ b) := by rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hTsq]; nlinarith)
  have hnorm : intervalGowersNorm d.succ X w ≤ Real.exp (-S) := by
    have hscaled : intervalGowersNorm d.succ X (fun n => R⁻¹ * w n) < Real.exp (-p) := by
      by_contra! hlarge
      have hcap (n : ℤ) (hn : n ∈ Finset.Ico (1 : ℤ) (1 + (X : ℤ))) :
          |R⁻¹ * w n| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hRpos), ← div_eq_inv_mul]
        exact (div_le_one hRpos).mpr (hbounded n hn)
      obtain ⟨F, hF, hcorrelation⟩ := hinverse X (by omega) p (by dsimp [p]; linarith)
        (fun n => R⁻¹ * w n) hcap hlarge
      rw [intervalCorrelation_mul_const X R⁻¹ (inv_nonneg.mpr hRpos.le)] at hcorrelation
      have hu := horthogonal _ (hbudget.trans (by rw [← hTsq]; nlinarith)) F hF
      have hge := (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans hcorrelation
      have hupper : R⁻¹ * intervalCorrelation X w F ≤ M * Real.exp (-(L ^ b)) := by
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hu
        exact (inv_le_one₀ hRpos).mpr hR
      exact (not_lt_of_ge (hge.trans hupper)) hdecay
    rw [intervalGowersNorm_mul_const d X R⁻¹ (inv_nonneg.mpr hRpos.le), ← div_eq_inv_mul] at hscaled
    calc
      _ ≤ Real.exp (-p) * R := (div_lt_iff₀ hRpos).mp hscaled |>.le
      _ ≤ Real.exp (-p) * Real.exp S := mul_le_mul_of_nonneg_left hRle (Real.exp_pos _).le
      _ = Real.exp (-S) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [p]
        ring
  have hunitNonneg : 0 ≤ intervalCubeSum d.succ X (fun _ => 1) := by
    rw [intervalCubeSum_one_eq_card]
    positivity
  have hunitPos : 0 < intervalCubeSum d.succ X (fun _ => 1) := by
    by_contra! he
    have hzero := le_antisymm he hunitNonneg
    have hh := intervalCubeSum_one_ge (d := d.succ) hX
    rw [hzero, mul_zero] at hh
    exact (not_le_of_gt (pow_pos (by exact_mod_cast (show 0 < X by omega) : (0 : ℝ) < X) _)) hh
  have hnormNonneg : 0 ≤ intervalGowersNorm d.succ X w :=
    Real.rpow_nonneg (div_nonneg (intervalCubeSum_succ_nonneg d X w) hunitNonneg) _
  have hpows := pow_le_pow_left₀ hnormNonneg hnorm (2 ^ d.succ : ℕ)
  rw [intervalGowersNorm_pow, ← Real.exp_nat_mul] at hpows
  have hlast : Real.exp ((2 ^ d.succ : ℕ) * -S) ≤ Real.exp (-S) := by
    apply Real.exp_le_exp.mpr
    have hm : (1 : ℝ) ≤ (2 ^ d.succ : ℕ) := by exact_mod_cast Nat.one_le_pow d.succ 2 (by decide)
    nlinarith
  change intervalCubeSum d.succ X w ≤ (1 * Real.exp (-S)) * _
  simpa only [one_mul] using (div_le_iff₀ hunitPos).mp (hpows.trans hlast)

end PrimeUniformity

end
