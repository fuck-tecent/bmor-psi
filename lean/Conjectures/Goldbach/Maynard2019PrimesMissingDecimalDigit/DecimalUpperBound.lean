import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeI
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalSelbergSieve
import Mathlib.Data.Nat.Log

/-!
# Selberg Lambda^2 Upper Bound for Primes Missing a Decimal Digit

Combines `DecimalTypeI` and `DecimalSelbergSieve` to prove the sharp upper bound of
Maynard (2019, Theorem 1.1) for every forbidden decimal digit `a₀ < 10`:
- `upper_bound_primes_digitSet10`: `((digitSet10 a₀ k).filter Nat.Prime).card ≤ C * 9^k / k`.
- `upper_bound_primes_missing_digit`: for all `X ≥ 10`,
  `# {p ∈ [2, ⌊X⌋] : p.Prime ∧ missingDigitPred a₀ p} ≤ c₂ * X^(log 9 / log 10) / log X`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators
open Finset

section MultiplicityAndDivisorBounds

/-- Existence of a divisor-power constant `C > 0` with `3 ^ ω(n) ≤ C * n^(1/200)`. -/
lemma exists_three_pow_primeFactors_le_rpow200 :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (3 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ((1 : ℝ) / 200) := by
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, P0 = 3 ^ 200 := ⟨3 ^ 200, rfl⟩
  refine ⟨(3 : ℝ) ^ P0, pow_pos (by norm_num) P0, fun n hn => ?_⟩
  let S_small := n.primeFactors.filter (· < P0)
  let S_big := n.primeFactors.filter (fun p => ¬ (p < P0))
  have hcard : n.primeFactors.card = S_small.card + S_big.card := by
    have hdisj : Disjoint S_small S_big :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hunion : S_small ∪ S_big = n.primeFactors := by
      ext p; simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall : S_small.card ≤ P0 := by
    calc S_small.card ≤ (Finset.range P0).card :=
          Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = P0 := Finset.card_range P0
  have hbig_pow : ((3 : ℝ) ^ S_big.card) ^ 200 ≤ (n : ℝ) := by
    have h1 : ((3 : ℝ) ^ S_big.card) ^ 200 = ∏ _p ∈ S_big, ((3 : ℝ) ^ 200) := by
      rw [Finset.prod_const, ← pow_mul, mul_comm, pow_mul]
    have h2 : ∏ _p ∈ S_big, ((3 : ℝ) ^ 200) ≤ ∏ p ∈ S_big, (p : ℝ) := by
      have hprod_le : ∀ T : Finset ℕ, (∀ p ∈ T, P0 ≤ p) →
          ∏ _p ∈ T, ((3 : ℝ) ^ 200) ≤ ∏ p ∈ T, (p : ℝ) := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haP : (3 : ℝ) ^ 200 ≤ (a : ℝ) := by
            have hnat : 3 ^ 200 ≤ a := hP0 ▸ hT a (Finset.mem_insert_self a T)
            have hR : ((3 ^ 200 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
            rwa [Nat.cast_pow, Nat.cast_ofNat] at hR
          exact mul_le_mul haP (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      exact hprod_le S_big (fun p hp => by
        have := (Finset.mem_filter.mp hp).2; omega)
    have h3 : ∏ p ∈ S_big, (p : ℝ) ≤ (n : ℝ) := by
      have hdvd : (∏ p ∈ S_big, p) ∣ (∏ p ∈ n.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      have hdvd_n : (∏ p ∈ S_big, p) ∣ n := dvd_trans hdvd (Nat.prod_primeFactors_dvd n)
      have hnat : ∏ p ∈ S_big, p ≤ n := Nat.le_of_dvd hn hdvd_n
      simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ).mpr hnat)
    linarith
  have hbig : (3 : ℝ) ^ S_big.card ≤ (n : ℝ) ^ ((1 : ℝ) / 200) := by
    have hpow := Real.rpow_le_rpow (by positivity) hbig_pow (by norm_num : (0 : ℝ) ≤ 1 / 200)
    have hlhs : (((3 : ℝ) ^ S_big.card) ^ (200 : ℕ)) ^ ((1 : ℝ) / 200) = (3 : ℝ) ^ S_big.card := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((200 : ℕ) : ℝ) * ((1 : ℝ) / 200) = 1 by norm_num, Real.rpow_one]
    linarith
  rw [hcard, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hsmall) hbig
    (by positivity) (pow_nonneg (by norm_num) P0)

/-- Constant `C > 0` from `exists_three_pow_primeFactors_le_rpow200` (unexpanded). -/
noncomputable def bigThreeConst200 : ℝ :=
  Classical.choose exists_three_pow_primeFactors_le_rpow200

lemma bigThreeConst200_pos : 0 < bigThreeConst200 :=
  (Classical.choose_spec exists_three_pow_primeFactors_le_rpow200).1

/-- Divisor-power bound: `3 ^ ω(n) ≤ bigThreeConst200 * n^(1/200)` for all `n ≥ 1`. -/
lemma three_pow_primeFactors_le_rpow200 {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ n.primeFactors.card ≤
      bigThreeConst200 * (n : ℝ) ^ ((1 : ℝ) / 200) :=
  (Classical.choose_spec exists_three_pow_primeFactors_le_rpow200).2 n hn

/-- For squarefree `d' ≥ 1`, there are at most `3 ^ ω(d')` ordered triples `(a, b, c)`
of divisors of `d'` with `a * b * c = d'`. -/
lemma card_lcm_triples_of_squarefree {d' : ℕ} (hd' : Squarefree d') :
    ((d'.divisors ×ˢ d'.divisors ×ˢ d'.divisors).filter
      (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2 = d')).card ≤ 3 ^ d'.primeFactors.card := by
  have hd'0 : d' ≠ 0 := hd'.ne_zero
  let f : (ℕ × ℕ × ℕ) → (d'.primeFactors → Fin 3) := fun t p =>
    if p.1 ∣ t.1 then 0 else if p.1 ∣ t.2.1 then 1 else 2
  let T := (d'.divisors ×ˢ d'.divisors ×ˢ d'.divisors).filter
    (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2 = d')
  have hinj : Set.InjOn f T := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht₁ ht₂
    have hprod₁ := ht₁.2
    have hprod₂ := ht₂.2
    have hsq1 : Squarefree t₁.1 ∧ Squarefree t₁.2.1 ∧ Squarefree t₁.2.2 :=
      ⟨hd'.squarefree_of_dvd ht₁.1.1.1, hd'.squarefree_of_dvd ht₁.1.2.1.1,
       hd'.squarefree_of_dvd ht₁.1.2.2.1⟩
    have hsq2 : Squarefree t₂.1 ∧ Squarefree t₂.2.1 ∧ Squarefree t₂.2.2 :=
      ⟨hd'.squarefree_of_dvd ht₂.1.1.1, hd'.squarefree_of_dvd ht₂.1.2.1.1,
       hd'.squarefree_of_dvd ht₂.1.2.2.1⟩
    have hcop12 : ∀ {a b c : ℕ}, a * b * c = d' →
        Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c := by
      intro a b c habc
      have hsq_abc : Squarefree (a * b * c) := habc ▸ hd'
      have hcop_ab_c : Nat.Coprime (a * b) c :=
        (Nat.squarefree_mul_iff.mp hsq_abc).1
      have hsq_ab : Squarefree (a * b) := (Nat.squarefree_mul_iff.mp hsq_abc).2.1
      have hcop_ab : Nat.Coprime a b := (Nat.squarefree_mul_iff.mp hsq_ab).1
      have hcop_ac_bc := Nat.coprime_mul_iff_left.mp hcop_ab_c
      exact ⟨hcop_ab, hcop_ac_bc.1, hcop_ac_bc.2⟩
    have hc1 := hcop12 hprod₁
    have hc2 := hcop12 hprod₂
    have heq_of_pf : ∀ {u v : ℕ}, Squarefree u → Squarefree v →
        (∀ p : ℕ, p.Prime → (p ∣ u ↔ p ∣ v)) → u = v := by
      intro u v hu hv hiff
      have hpf : u.primeFactors = v.primeFactors := by
        ext p
        simp only [Nat.mem_primeFactors, ne_eq, hu.ne_zero, hv.ne_zero, not_false_eq_true,
          and_true]
        exact ⟨fun ⟨hp, hdu⟩ => ⟨hp, (hiff p hp).mp hdu⟩,
               fun ⟨hp, hdv⟩ => ⟨hp, (hiff p hp).mpr hdv⟩⟩
      rw [← Nat.prod_primeFactors_of_squarefree hu, ← Nat.prod_primeFactors_of_squarefree hv, hpf]
    have ha : t₁.1 = t₂.1 := heq_of_pf hsq1.1 hsq2.1 fun p hp => by
      constructor
      · intro hdu
        have hpd : p ∈ d'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdu ht₁.1.1.1, hd'0⟩
        have hf0 := congrFun hfeq ⟨p, hpd⟩
        simp only [f, hdu, ↓reduceIte] at hf0
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hf0
        split_ifs at hf0 <;> simp at hf0
      · intro hdu
        have hpd : p ∈ d'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdu ht₂.1.1.1, hd'0⟩
        have hf0 := congrFun hfeq ⟨p, hpd⟩
        simp only [f, hdu, ↓reduceIte] at hf0
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hf0
        split_ifs at hf0 <;> simp at hf0
    have hb : t₁.2.1 = t₂.2.1 := heq_of_pf hsq1.2.1 hsq2.2.1 fun p hp => by
      constructor
      · intro hdu
        have hpd : p ∈ d'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdu ht₁.1.2.1.1, hd'0⟩
        have hna1 : ¬ p ∣ t₁.1 := fun h => hp.not_dvd_one (hc1.1.gcd_eq_one ▸ Nat.dvd_gcd h hdu)
        have hna2 : ¬ p ∣ t₂.1 := ha ▸ hna1
        have hf0 := congrFun hfeq ⟨p, hpd⟩
        simp only [f, hna1, hna2, hdu, ↓reduceIte] at hf0
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hf0
        simp at hf0
      · intro hdu
        have hpd : p ∈ d'.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdu ht₂.1.2.1.1, hd'0⟩
        have hna2 : ¬ p ∣ t₂.1 := fun h => hp.not_dvd_one (hc2.1.gcd_eq_one ▸ Nat.dvd_gcd h hdu)
        have hna1 : ¬ p ∣ t₁.1 := ha.symm ▸ hna2
        have hf0 := congrFun hfeq ⟨p, hpd⟩
        simp only [f, hna1, hna2, hdu, ↓reduceIte] at hf0
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hf0
        simp at hf0
    have hc : t₁.2.2 = t₂.2.2 := by
      have hpos : 0 < t₁.1 * t₁.2.1 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hsq1.1.ne_zero) (Nat.pos_of_ne_zero hsq1.2.1.ne_zero)
      rw [ha, hb] at hprod₁
      exact Nat.eq_of_mul_eq_mul_left (by rw [← ha, ← hb]; exact hpos) (hprod₁.trans hprod₂.symm)
    ext <;> simp [ha, hb, hc]
  calc T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (d'.primeFactors → Fin 3)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 3 ^ d'.primeFactors.card := by simp

/-- Reciprocal LCM multiplicity sum over `selbergSet q D` restricted to `d' ∣ lcm(d₁, d₂)`. -/
theorem sum_inv_lcm_dvd_le {q D d' : ℕ} (hD : 1 ≤ D) (hd'1 : 1 ≤ d') (hd'sq : Squarefree d') :
    ∑ d₁ ∈ selbergSet q D,
      ∑ d₂ ∈ (selbergSet q D).filter (fun d₂ => d' ∣ Nat.lcm d₁ d₂),
        (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) ≤
      ((3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)) * (Real.log (D : ℝ) + 1) ^ 3 := by
  let P : Finset (ℕ × ℕ) :=
    (selbergSet q D ×ˢ selbergSet q D).filter (fun p => d' ∣ Nat.lcm p.1 p.2)
  have hsum_P :
      ∑ d₁ ∈ selbergSet q D,
        ∑ d₂ ∈ (selbergSet q D).filter (fun d₂ => d' ∣ Nat.lcm d₁ d₂),
          (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) =
      ∑ p ∈ P, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_filter]
  rw [hsum_P]
  let T : Finset (ℕ × ℕ × ℕ) :=
    (d'.divisors ×ˢ d'.divisors ×ˢ d'.divisors).filter
      (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2 = d')
  let B : Finset (ℕ × ℕ × ℕ) := Finset.Icc 1 D ×ˢ Finset.Icc 1 D ×ˢ Finset.Icc 1 D
  let φ : ℕ × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := fun p =>
    let g := Nat.gcd p.1 p.2
    let u := p.1 / g
    let v := p.2 / g
    let a₁ := Nat.gcd d' g
    let b₁ := Nat.gcd d' u
    let c₁ := Nat.gcd d' v
    ((a₁, b₁, c₁), (g / a₁, u / b₁, v / c₁))
  have hφ_mem : ∀ p ∈ P, φ p ∈ T ×ˢ B := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, mem_selbergSet] at hp
    rcases hp with ⟨⟨⟨h1p, hpD, hsq1, _⟩, ⟨h2p, hp2D, hsq2, _⟩⟩, hd'lcm⟩
    set g := Nat.gcd p.1 p.2
    set u := p.1 / g
    set v := p.2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 h1p
    have hgu : g * u = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hgv : g * v = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hu_pos : 0 < u := by nlinarith
    have hv_pos : 0 < v := by nlinarith
    have hcop_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_gu : Nat.Coprime g u := (Nat.squarefree_mul_iff.mp (hgu.symm ▸ hsq1)).1
    have hcop_gv : Nat.Coprime g v := (Nat.squarefree_mul_iff.mp (hgv.symm ▸ hsq2)).1
    have hlcm_eq : Nat.lcm p.1 p.2 = g * u * v := by
      have h1 : g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
      have h2 : g * (g * u * v) = p.1 * p.2 := by
        calc g * (g * u * v) = (g * u) * (g * v) := by ring
          _ = p.1 * p.2 := by rw [hgu, hgv]
      exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
    rw [hlcm_eq] at hd'lcm
    set a₁ := Nat.gcd d' g
    set b₁ := Nat.gcd d' u
    set c₁ := Nat.gcd d' v
    have hcop_g_uv : Nat.Coprime g (u * v) := hcop_gu.mul_right hcop_gv
    have hprod_gcd : a₁ * b₁ * c₁ = d' := by
      have h1 : Nat.gcd d' (g * (u * v)) = a₁ * Nat.gcd d' (u * v) :=
        Nat.Coprime.gcd_mul d' hcop_g_uv
      have h2 : Nat.gcd d' (u * v) = b₁ * c₁ := Nat.Coprime.gcd_mul d' hcop_uv
      have h3 : Nat.gcd d' (g * (u * v)) = d' := by
        rw [Nat.gcd_eq_left]
        rwa [mul_assoc] at hd'lcm
      nlinarith
    have hd'0 : d' ≠ 0 := by omega
    have ha₁_pos : 0 < a₁ := Nat.gcd_pos_of_pos_left g hd'1
    have hb₁_pos : 0 < b₁ := Nat.gcd_pos_of_pos_left u hd'1
    have hc₁_pos : 0 < c₁ := Nat.gcd_pos_of_pos_left v hd'1
    have hga : a₁ * (g / a₁) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' g)
    have hub : b₁ * (u / b₁) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' u)
    have hvc : c₁ * (v / c₁) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' v)
    have hgD : g ≤ D := le_trans (Nat.le_of_dvd h1p (Nat.gcd_dvd_left p.1 p.2)) hpD
    have huD : u ≤ D := le_trans (Nat.div_le_self p.1 g) hpD
    have hvD : v ≤ D := le_trans (Nat.div_le_self p.2 g) hp2D
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨Nat.gcd_dvd_left d' g, hd'0⟩, ⟨Nat.gcd_dvd_left d' u, hd'0⟩,
        ⟨Nat.gcd_dvd_left d' v, hd'0⟩⟩, hprod_gcd⟩
    · simp only [B, Finset.mem_product, Finset.mem_Icc]
      dsimp only [φ]
      have hga_pos : 1 ≤ g / a₁ :=
        Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hga; omega)
      have hub_pos : 1 ≤ u / b₁ :=
        Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hub; omega)
      have hvc_pos : 1 ≤ v / c₁ :=
        Nat.one_le_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hvc; omega)
      refine ⟨⟨hga_pos, le_trans (Nat.div_le_self g a₁) hgD⟩,
        ⟨hub_pos, le_trans (Nat.div_le_self u b₁) huD⟩,
        ⟨hvc_pos, le_trans (Nat.div_le_self v c₁) hvD⟩⟩
  have hφ_inj : Set.InjOn φ P := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_selbergSet] at hp₁ hp₂
    have hpair := Prod.mk.inj hfeq
    have ht1 := Prod.mk.inj hpair.1
    have ht2 := Prod.mk.inj ht1.2
    have hb1 := Prod.mk.inj hpair.2
    have hb2 := Prod.mk.inj hb1.2
    have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (Nat.gcd p₁.1 p₁.2))
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (Nat.gcd p₂.1 p₂.2))
      rw [← h1, ← h2, hb1.1, ht1.1]
    have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (p₁.1 / Nat.gcd p₁.1 p₁.2))
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (p₂.1 / Nat.gcd p₂.1 p₂.2))
      rw [← h1, ← h2, hb2.1, ht2.1]
    have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := by
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (p₁.2 / Nat.gcd p₁.1 p₁.2))
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' (p₂.2 / Nat.gcd p₂.1 p₂.2))
      rw [← h1, ← h2, hb2.2, ht2.2]
    have h1eq : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2), hu, hg]
    have h2eq : p₁.2 = p₂.2 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2), hv, hg]
    exact Prod.ext h1eq h2eq
  have hval : ∀ p ∈ P,
      (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) =
      (1 : ℝ) / ((d' : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2.1 : ℝ) * ((φ p).2.2.2 : ℝ)) := by
    intro p hp
    have hmem := hφ_mem p hp
    simp only [Finset.mem_product, T, Finset.mem_filter] at hmem
    have hprod_gcd : (φ p).1.1 * (φ p).1.2.1 * (φ p).1.2.2 = d' := hmem.1.2
    simp only [P, Finset.mem_filter, Finset.mem_product, mem_selbergSet] at hp
    set g := Nat.gcd p.1 p.2
    set u := p.1 / g
    set v := p.2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp.1.1.1
    have hgu : g * u = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hgv : g * v = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hlcm_eq : Nat.lcm p.1 p.2 = g * u * v := by
      have h1 : g * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
      have h2 : g * (g * u * v) = p.1 * p.2 := by
        calc g * (g * u * v) = (g * u) * (g * v) := by ring
          _ = p.1 * p.2 := by rw [hgu, hgv]
      exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
    have hga : (φ p).1.1 * (φ p).2.1 = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' g)
    have hub : (φ p).1.2.1 * (φ p).2.2.1 = u := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' u)
    have hvc : (φ p).1.2.2 * (φ p).2.2.2 = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right d' v)
    have hnat : Nat.lcm p.1 p.2 = d' * (φ p).2.1 * (φ p).2.2.1 * (φ p).2.2.2 := by
      rw [hlcm_eq, ← hprod_gcd, ← hga, ← hub, ← hvc]; ring
    rw [hnat]; push_cast; ring
  have hsum_le :
      ∑ p ∈ P, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) ≤
      ∑ x ∈ T ×ˢ B,
        (1 : ℝ) / ((d' : ℝ) * (x.2.1 : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) := by
    calc ∑ p ∈ P, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)
        = ∑ p ∈ P, (1 : ℝ) / ((d' : ℝ) * ((φ p).2.1 : ℝ) * ((φ p).2.2.1 : ℝ) * ((φ p).2.2.2 : ℝ)) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ P.image φ, (1 : ℝ) / ((d' : ℝ) * (x.2.1 : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) := by
          rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ x ∈ T ×ˢ B, (1 : ℝ) / ((d' : ℝ) * (x.2.1 : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
              exact hφ_mem p hp)
            (fun _ _ _ => by positivity)
  have hprod_eval :
      ∑ x ∈ T ×ˢ B, (1 : ℝ) / ((d' : ℝ) * (x.2.1 : ℝ) * (x.2.2.1 : ℝ) * (x.2.2.2 : ℝ)) =
      ((T.card : ℝ) / (d' : ℝ)) * (∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ)) ^ 3 := by
    rw [Finset.sum_product]
    have hinner : ∀ _t ∈ T,
        ∑ b ∈ B, (1 : ℝ) / ((d' : ℝ) * (b.1 : ℝ) * (b.2.1 : ℝ) * (b.2.2 : ℝ)) =
        (1 : ℝ) / (d' : ℝ) * (∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ)) ^ 3 := by
      intro _ _
      simp only [B, Finset.sum_product]
      rw [pow_three, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hT_card : (T.card : ℝ) ≤ (3 : ℝ) ^ d'.primeFactors.card := by
    exact_mod_cast card_lcm_triples_of_squarefree hd'sq
  have hH := harmonic_sum_le_log_add_one hD
  have hH_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ p ∈ P, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)
      ≤ ((T.card : ℝ) / (d' : ℝ)) * (∑ m ∈ Finset.Icc 1 D, (1 : ℝ) / (m : ℝ)) ^ 3 :=
        hprod_eval ▸ hsum_le
    _ ≤ ((3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)) * (Real.log (D : ℝ) + 1) ^ 3 :=
        mul_le_mul (div_le_div_of_nonneg_right hT_card (by positivity))
          (pow_le_pow_left₀ hH_nn hH 3) (by positivity) (by positivity)

end MultiplicityAndDivisorBounds

section WeightedFareyDecay

private lemma pow_311_div_100_le_ten_rpow :
    ∀ k₁ : ℕ, ((311 / 100 : ℝ) ^ k₁) ≤ (10 : ℝ) ^ ((198 : ℝ) / 400 * (k₁ : ℝ)) := by
  intro k₁
  have hbase : ((311 / 100 : ℝ) ^ 400) ≤ (10 : ℝ) ^ 198 := by
    have h1 : (311 / 100 : ℝ) ^ 2 ≤ 97 / 10 := by norm_num
    have h2 : ((311 / 100 : ℝ) ^ 2) ^ 200 ≤ (97 / 10 : ℝ) ^ 200 :=
      pow_le_pow_left₀ (by positivity) h1 200
    have h3 : (97 / 100 : ℝ) ^ 80 ≤ 1 / 10 := by
      have ha : (97 / 100 : ℝ) ^ 5 ≤ 86 / 100 := by norm_num
      have hb : (86 / 100 : ℝ) ^ 4 ≤ 55 / 100 := by norm_num
      have hc : (55 / 100 : ℝ) ^ 4 ≤ 1 / 10 := by norm_num
      calc (97 / 100 : ℝ) ^ 80 = (((97 / 100 : ℝ) ^ 5) ^ 4) ^ 4 := by ring
        _ ≤ ((86 / 100 : ℝ) ^ 4) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha 4) 4
        _ ≤ (55 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hb 4
        _ ≤ 1 / 10 := hc
    have h4 : (97 / 100 : ℝ) ^ 200 ≤ 1 / 100 := by
      have h80 : ((97 / 100 : ℝ) ^ 80) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h40 : (97 / 100 : ℝ) ^ 40 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmul : (97 / 100 : ℝ) ^ 200 = ((97 / 100 : ℝ) ^ 80) ^ 2 * (97 / 100 : ℝ) ^ 40 := by ring
      rw [hmul]
      calc ((97 / 100 : ℝ) ^ 80) ^ 2 * (97 / 100 : ℝ) ^ 40
          ≤ (1 / 10 : ℝ) ^ 2 * 1 := mul_le_mul h80 h40 (by positivity) (by positivity)
        _ = 1 / 100 := by norm_num
    have h5 : (97 / 10 : ℝ) ^ 200 = (97 / 100 : ℝ) ^ 200 * (10 : ℝ) ^ 200 := by
      rw [← mul_pow]; norm_num
    have h6 : (311 / 100 : ℝ) ^ 400 = ((311 / 100 : ℝ) ^ 2) ^ 200 := by rw [← pow_mul]
    have h7 : (1 / 100 : ℝ) * (10 : ℝ) ^ 200 = (10 : ℝ) ^ 198 := by
      rw [show (200 : ℕ) = 198 + 2 by norm_num, pow_add]; ring
    calc (311 / 100 : ℝ) ^ 400
        = ((311 / 100 : ℝ) ^ 2) ^ 200 := h6
      _ ≤ (97 / 10 : ℝ) ^ 200 := h2
      _ = (97 / 100 : ℝ) ^ 200 * (10 : ℝ) ^ 200 := h5
      _ ≤ (1 / 100 : ℝ) * (10 : ℝ) ^ 200 :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (10 : ℝ) ^ 198 := h7
  have h1 : (311 / 100 : ℝ) ≤ (10 : ℝ) ^ ((198 : ℝ) / 400) := by
    have h := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 400)
    rw [← Real.rpow_natCast (311 / 100 : ℝ) 400, ← Real.rpow_mul (by positivity),
      show ((400 : ℕ) : ℝ) * ((1 : ℝ) / 400) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (10 : ℝ) 198, ← Real.rpow_mul (by positivity)] at h
    simpa [div_eq_mul_inv] using h
  calc (311 / 100 : ℝ) ^ k₁
      ≤ ((10 : ℝ) ^ ((198 : ℝ) / 400)) ^ k₁ := pow_le_pow_left₀ (by positivity) h1 k₁
    _ = (10 : ℝ) ^ ((198 : ℝ) / 400 * (k₁ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]

/-- Dyadic Farey sum weighted by `q^(-199/200)`:
if `1 ≤ Q` and `4 * Q^2 ≤ 10^k`, then
`∑_{Q < q ≤ 2Q} q^(-199/200) * ∑_{(a,q)=1} F10 a₀ k (a/q) ≤ 100 * (4 + 3 * k) * Q^(-1/200)`. -/
lemma dyadic_farey_weighted_le {a₀ k Q : ℕ} (ha₀ : a₀ < 10)
    (hQ : 1 ≤ Q) (hQ_le : 4 * Q ^ 2 ≤ 10 ^ k) :
    ∑ q ∈ Finset.Ioc Q (2 * Q),
        ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      100 * (4 + 3 * (k : ℝ)) * (Q : ℝ) ^ (-(1 : ℝ) / 200) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hex : ∃ m ≤ k, 4 * Q ^ 2 ≤ 10 ^ m := ⟨k, le_rfl, hQ_le⟩
  let k₁ := Nat.find hex
  have hk₁_spec : k₁ ≤ k ∧ 4 * Q ^ 2 ≤ 10 ^ k₁ := Nat.find_spec hex
  have hk₁_upper : (10 : ℝ) ^ k₁ ≤ 40 * (Q : ℝ) ^ 2 := by
    cases hk₁_eq : k₁ with
    | zero =>
      have : (1 : ℝ) ≤ 40 * (Q : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ]
      simpa using this
    | succ m =>
      have hm_lt : m < k₁ := by omega
      have hnot : ¬ (m ≤ k ∧ 4 * Q ^ 2 ≤ 10 ^ m) := Nat.find_min hex hm_lt
      have hmk : m ≤ k := by omega
      have hlt : 10 ^ m < 4 * Q ^ 2 := by omega
      have h10 : 10 ^ (m + 1) ≤ 40 * Q ^ 2 := by rw [pow_succ]; omega
      exact_mod_cast h10
  have hstep1 :
      ∑ q ∈ Finset.Ioc Q (2 * Q),
          ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
        (Q : ℝ) ^ (-(199 : ℝ) / 200) *
          ∑ q ∈ Finset.Ioc Q (2 * Q),
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hQq : (Q : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (le_of_lt (Finset.mem_Ioc.mp hq).1)
    have hrpow : (q : ℝ) ^ (-(199 : ℝ) / 200) ≤ (Q : ℝ) ^ (-(199 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_nonpos hQpos hQq (by norm_num)
    exact mul_le_mul_of_nonneg_right hrpow
      (Finset.sum_nonneg fun _ _ => F10_nonneg a₀ k _)
  have hfarey := sum_F10_farey_dyadic_le (k := k) (k₁ := k₁) (Q := Q) ha₀ hQ hk₁_spec.2 hk₁_spec.1
  have hk₁k : (4 + 3 * (k₁ : ℝ)) ≤ 4 + 3 * (k : ℝ) := by
    have : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁_spec.1
    linarith
  have hpow_bound :
      (Q : ℝ) ^ (-(199 : ℝ) / 200) * (311 / 100 : ℝ) ^ k₁ ≤
        100 * (Q : ℝ) ^ (-(1 : ℝ) / 200) := by
    have h1 := pow_311_div_100_le_ten_rpow k₁
    have h2 : (10 : ℝ) ^ ((198 : ℝ) / 400 * (k₁ : ℝ)) =
        ((10 : ℝ) ^ k₁) ^ ((198 : ℝ) / 400) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    have h3 : ((10 : ℝ) ^ k₁) ^ ((198 : ℝ) / 400) ≤ (40 * (Q : ℝ) ^ 2) ^ ((198 : ℝ) / 400) :=
      Real.rpow_le_rpow (by positivity) hk₁_upper (by norm_num)
    have h4 : (40 * (Q : ℝ) ^ 2) ^ ((198 : ℝ) / 400) =
        (40 : ℝ) ^ ((198 : ℝ) / 400) * (Q : ℝ) ^ ((198 : ℝ) / 200) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (Q : ℝ) 2,
        ← Real.rpow_mul hQpos.le]
      congr 2; norm_num
    have h40 : (40 : ℝ) ^ ((198 : ℝ) / 400) ≤ 100 := by
      calc (40 : ℝ) ^ ((198 : ℝ) / 400)
          ≤ (40 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 40 := Real.rpow_one 40
        _ ≤ 100 := by norm_num
    have hQexp : (Q : ℝ) ^ (-(199 : ℝ) / 200) * (Q : ℝ) ^ ((198 : ℝ) / 200) =
        (Q : ℝ) ^ (-(1 : ℝ) / 200) := by
      rw [← Real.rpow_add hQpos]; congr 1; norm_num
    calc (Q : ℝ) ^ (-(199 : ℝ) / 200) * (311 / 100 : ℝ) ^ k₁
        ≤ (Q : ℝ) ^ (-(199 : ℝ) / 200) * ((40 : ℝ) ^ ((198 : ℝ) / 400) * (Q : ℝ) ^ ((198 : ℝ) / 200)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 (by linarith [h2, h3, h4])) (by positivity)
      _ = (40 : ℝ) ^ ((198 : ℝ) / 400) * ((Q : ℝ) ^ (-(199 : ℝ) / 200) * (Q : ℝ) ^ ((198 : ℝ) / 200)) := by
          ring
      _ = (40 : ℝ) ^ ((198 : ℝ) / 400) * (Q : ℝ) ^ (-(1 : ℝ) / 200) := by rw [hQexp]
      _ ≤ 100 * (Q : ℝ) ^ (-(1 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_right h40 (by positivity)
  calc ∑ q ∈ Finset.Ioc Q (2 * Q),
          ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ (Q : ℝ) ^ (-(199 : ℝ) / 200) * ((4 + 3 * (k₁ : ℝ)) * (311 / 100 : ℝ) ^ k₁) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hfarey (by positivity))
    _ = (4 + 3 * (k₁ : ℝ)) * ((Q : ℝ) ^ (-(199 : ℝ) / 200) * (311 / 100 : ℝ) ^ k₁) := by ring
    _ ≤ (4 + 3 * (k : ℝ)) * (100 * (Q : ℝ) ^ (-(1 : ℝ) / 200)) :=
        mul_le_mul hk₁k hpow_bound (by positivity) (by positivity)
    _ = 100 * (4 + 3 * (k : ℝ)) * (Q : ℝ) ^ (-(1 : ℝ) / 200) := by ring

/-- Weighted Farey tail bound over `q ∈ (Q₀, M]` with `4 * M^2 ≤ 10^k`. -/
lemma sum_farey_weighted_tail_le {a₀ k Q₀ M : ℕ} (ha₀ : a₀ < 10)
    (hQ₀ : 1 ≤ Q₀) (hM : 4 * M ^ 2 ≤ 10 ^ k) :
    ∑ q ∈ (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10),
        ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ)) * (Q₀ : ℝ) ^ (-(1 : ℝ) / 200)) := by
  let g : ℕ → ℝ := fun q =>
    ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
      ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
        F10 a₀ k ((a : ℝ) / (q : ℝ))
  have hg_nn : ∀ q, 0 ≤ g q := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => F10_nonneg a₀ k _)
  have hcover : (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10) ⊆
      (Finset.range (4 * k + 1)).biUnion
        (fun j => Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀))) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hq_le_10k : q ≤ 10 ^ k := le_trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) q) (by nlinarith)
    have h10_le_2 : 10 ^ k < 2 ^ (4 * k + 1) := by
      have h10 : 10 ^ k ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have h16 : 16 ^ k = 2 ^ (4 * k) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
      rw [pow_succ]; omega
    have hex : ∃ j, q ≤ 2 ^ (j + 1) * Q₀ := ⟨4 * k, by
      have : 2 ^ (4 * k + 1) ≤ 2 ^ (4 * k + 1) * Q₀ := Nat.le_mul_of_pos_right _ hQ₀
      omega⟩
    let j := Nat.find hex
    have hj_hi : q ≤ 2 ^ (j + 1) * Q₀ := Nat.find_spec hex
    have hj_lo : 2 ^ j * Q₀ < q := by
      cases hj_eq : j with
      | zero => simpa using hq.1.1
      | succ m =>
        have hnot := Nat.find_min hex (show m < j by omega)
        omega
    have hj_lt : j < 4 * k + 1 := by
      by_contra hge
      have h1 : 2 ^ (4 * k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ (4 * k + 1) ≤ 2 ^ j * Q₀ := le_trans h1 (Nat.le_mul_of_pos_right _ hQ₀)
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨hj_lo, ?_⟩⟩
    rw [pow_succ'] at hj_hi; linarith
  have hstep : ∑ q ∈ (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10), g q ≤
      ∑ j ∈ Finset.range (4 * k + 1),
        if 2 ^ j * Q₀ < M then ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)), g q else 0 := by
    have hsub2 : (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10) ⊆
        (Finset.range (4 * k + 1)).biUnion
          (fun j => if 2 ^ j * Q₀ < M then Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)) else ∅) := by
      intro q hq
      have hm := hcover hq
      rcases Finset.mem_biUnion.mp hm with ⟨j, hj, hqI⟩
      have hqM : q ≤ M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
      have hjM : 2 ^ j * Q₀ < M := lt_of_lt_of_le (Finset.mem_Ioc.mp hqI).1 hqM
      exact Finset.mem_biUnion.mpr ⟨j, hj, by simpa [hjM] using hqI⟩
    calc ∑ q ∈ (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10), g q
        ≤ ∑ q ∈ (Finset.range (4 * k + 1)).biUnion
            (fun j => if 2 ^ j * Q₀ < M then Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)) else ∅), g q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => hg_nn _)
      _ ≤ ∑ j ∈ Finset.range (4 * k + 1),
            ∑ q ∈ (if 2 ^ j * Q₀ < M then Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)) else ∅), g q :=
          sum_biUnion_le_of_nonneg _ _ hg_nn
      _ = ∑ j ∈ Finset.range (4 * k + 1),
            if 2 ^ j * Q₀ < M then ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)), g q else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
  have hterm : ∀ j ∈ Finset.range (4 * k + 1),
      (if 2 ^ j * Q₀ < M then ∑ q ∈ Finset.Ioc (2 ^ j * Q₀) (2 * (2 ^ j * Q₀)), g q else 0) ≤
      100 * (4 + 3 * (k : ℝ)) * (Q₀ : ℝ) ^ (-(1 : ℝ) / 200) := by
    intro j _
    split_ifs with hlt
    · have hQj : 1 ≤ 2 ^ j * Q₀ := Nat.mul_pos (by positivity) hQ₀
      have hQj_le : 4 * (2 ^ j * Q₀) ^ 2 ≤ 10 ^ k := by
        have : (2 ^ j * Q₀) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hlt.le 2
        omega
      have hd := dyadic_farey_weighted_le ha₀ hQj hQj_le
      have hQ0_le : (Q₀ : ℝ) ≤ ((2 ^ j * Q₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left Q₀ (by positivity : 0 < 2 ^ j)
      have hrpow : ((2 ^ j * Q₀ : ℕ) : ℝ) ^ (-(1 : ℝ) / 200) ≤ (Q₀ : ℝ) ^ (-(1 : ℝ) / 200) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hQ₀) hQ0_le (by norm_num)
      exact le_trans hd (mul_le_mul_of_nonneg_left hrpow (by positivity))
    · positivity
  calc ∑ q ∈ (Finset.Ioc Q₀ M).filter (fun q => Nat.Coprime q 10), g q
      ≤ ∑ j ∈ Finset.range (4 * k + 1),
          (100 * (4 + 3 * (k : ℝ)) * (Q₀ : ℝ) ^ (-(1 : ℝ) / 200)) :=
        le_trans hstep (Finset.sum_le_sum hterm)
    _ = ((4 * k + 1 : ℕ) : ℝ) * (100 * (4 + 3 * (k : ℝ)) * (Q₀ : ℝ) ^ (-(1 : ℝ) / 200)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ)) * (Q₀ : ℝ) ^ (-(1 : ℝ) / 200)) := by
        push_cast; ring

/-- Small-denominator bound for the weighted Farey sum: for `L ≤ k / 3` and `q ≤ 10^L`. -/
lemma sum_farey_weighted_small_le {a₀ k L : ℕ} (ha₀ : a₀ < 10) (hLk : L ≤ k / 3) :
    ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
        ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
          ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
            F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      (10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
  have hle :
      ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
      ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hq1 : 1 < q := hq.1.1
    have hq_le_L : (q : ℝ) ≤ (10 : ℝ) ^ L := by exact_mod_cast hq.1.2
    have hq_le_k3 : (q : ℝ) ≤ (10 : ℝ) ^ (k / 3) :=
      le_trans hq_le_L (pow_le_pow_right₀ (by norm_num) hLk)
    have hq_rpow_le1 : (q : ℝ) ^ (-(199 : ℝ) / 200) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1.le) (by norm_num)
    have hinner :
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
        (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
      have hterm : ∀ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤
          Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        intro a ha
        have hcopa : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
        have hbound := F10_linfty_bound (a₀ := a₀) (k := k) (q₁ := q) (q₂ := 1) (a := (a : ℤ))
          (η := 0) ha₀ hq1 (by norm_num) hq.2
          (by simpa [Int.gcd_natCast_natCast] using hcopa.gcd_eq_one)
          (by simpa using hq_le_k3) (by simp) L (by simpa using hq_le_L)
        simpa using hbound
      calc ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))
          ≤ ∑ _a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
              Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : ((Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q)) ⊆ Finset.range q :=
              fun a ha => Finset.mem_range.mpr (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
            exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
    calc ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))
        ≤ 1 * ((q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) :=
          mul_le_mul hq_rpow_le1 hinner (Finset.sum_nonneg fun _ _ => F10_nonneg a₀ k _) (by positivity)
      _ = (q : ℝ) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := one_mul _
  have hcard : (((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card : ℝ) ≤ (10 : ℝ) ^ L := by
    have h1 : ((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card ≤
        (Finset.Ioc 1 (10 ^ L)).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Ioc 1 (10 ^ L)).card ≤ 10 ^ L := by simp
    exact_mod_cast le_trans h1 h2
  calc ∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ))
      ≤ ∑ _q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10),
          (10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) :=
        le_trans hle (Finset.sum_le_sum fun q hq =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2)
            (by positivity))
    _ = (((Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10)).card : ℝ) *
          ((10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 : ℝ) ^ L * ((10 : ℝ) ^ L * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) := by
        rw [two_mul, pow_add, mul_assoc]

/-- Elementary lower bound `2 ≤ Real.log 10`. -/
lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  have hexp2 : Real.exp 2 ≤ 10 := by
    have h1 : Real.exp 1 ≤ 3 := by
      have hb := Real.exp_bound (x := 1) (by norm_num) (n := 4) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at hb
      linarith [(abs_le.mp hb).2]
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (Real.exp 1) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ 10 := by norm_num
  have h := Real.log_le_log (Real.exp_pos 2) hexp2
  rwa [Real.log_exp] at h

set_option maxHeartbeats 600000 in
/-- Combined weighted Farey decay: for any `C_pref > 0`, there exists `k₀ ≥ 100` such that
for all `k ≥ k₀` and `4 * M^2 ≤ 10^k`,
`C_pref * (k : ℝ)^3 * ∑_{1 < q ≤ M, (q,10)=1} q^(-199/200) * ∑_{(a,q)=1} F10 a₀ k (a/q) ≤ 1 / k`. -/
theorem sum_farey_weighted_decay {a₀ : ℕ} (ha₀ : a₀ < 10) {C_pref : ℝ} (hC : 0 < C_pref) :
    ∃ k₀ : ℕ, 100 ≤ k₀ ∧ ∀ k M : ℕ, k₀ ≤ k → 4 * M ^ 2 ≤ 10 ^ k →
      C_pref * (k : ℝ) ^ 3 *
        ∑ q ∈ (Finset.Ioc 1 M).filter (fun q => Nat.Coprime q 10),
          ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
            ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
              F10 a₀ k ((a : ℝ) / (q : ℝ)) ≤ 1 / (k : ℝ) := by
  obtain ⟨u₀, _, hu₀⟩ := exp_neg_linear_le_inv_pow (by norm_num : (0 : ℝ) < 1 / 1000) 30
  obtain ⟨v₀, _, hv₀⟩ := exp_neg_linear_le_inv_pow (by norm_num : (0 : ℝ) < 1 / 100) 30
  let C_big : ℕ := ⌈max C_pref 1⌉₊ + 1
  let L_min : ℕ := max (max u₀ v₀) (max 100 (1000 * C_big))
  let k₀ : ℕ := 100000000 * (L_min + 1) ^ 2
  have hk₀_ge : 100 ≤ k₀ := by
    have h1 : 1 ≤ (L_min + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    dsimp only [k₀]
    omega
  refine ⟨k₀, hk₀_ge, ?_⟩
  intro k M hk hM
  let L : ℕ := Nat.sqrt (k / 100000000)
  have hL_ge : L_min + 1 ≤ L := by
    have hdiv : (L_min + 1) ^ 2 ≤ k / 100000000 := by
      have : 100000000 * (L_min + 1) ^ 2 ≤ k := hk
      omega
    exact Nat.le_sqrt.mpr (by rwa [← sq])
  have hL_min_le : L_min ≤ L := by omega
  have hL_pos : 100 ≤ L :=
    le_trans (le_trans (le_max_left 100 (1000 * C_big)) (le_max_right _ _)) hL_min_le
  have hL_u0 : u₀ ≤ L :=
    le_trans (le_trans (le_max_left u₀ v₀) (le_max_left _ _)) hL_min_le
  have hL_v0 : v₀ ≤ L :=
    le_trans (le_trans (le_max_right u₀ v₀) (le_max_left _ _)) hL_min_le
  have hL_C : 1000 * C_big ≤ L :=
    le_trans (le_trans (le_max_right 100 (1000 * C_big)) (le_max_right _ _)) hL_min_le
  have hL_sq_le : L ^ 2 ≤ k / 100000000 := by rw [sq]; exact Nat.sqrt_le (k / 100000000)
  have hk_ge_Lsq : 100000000 * L ^ 2 ≤ k := by omega
  have hk_le_Lsq : k ≤ 100000000 * (L + 1) ^ 2 + 100000000 := by
    have h1 : k / 100000000 < (L + 1) ^ 2 := by
      rw [sq]; exact Nat.lt_succ_sqrt (k / 100000000)
    omega
  have hLk : L ≤ k / 3 := by
    have hLL : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by nlinarith : 0 < k)
  have hL2000 : (2000 : ℝ) ≤ (L : ℝ) := by
    have hCb : 2 ≤ C_big := by
      dsimp [C_big]
      have : 1 ≤ ⌈max C_pref 1⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have hle := Nat.le_ceil (max C_pref 1)
        rw [h0, Nat.cast_zero] at hle
        have : (1 : ℝ) ≤ max C_pref 1 := le_max_right _ _
        linarith)
      omega
    exact_mod_cast (by omega : 2000 ≤ L)
  let g : ℕ → ℝ := fun q =>
    ((q : ℝ) ^ (-(199 : ℝ) / 200)) *
      ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
        F10 a₀ k ((a : ℝ) / (q : ℝ))
  have hg_nn : ∀ q, 0 ≤ g q := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => F10_nonneg a₀ k _)
  have hsplit :
      ∑ q ∈ (Finset.Ioc 1 M).filter (fun q => Nat.Coprime q 10), g q ≤
      (∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10), g q) +
      (∑ q ∈ (Finset.Ioc (10 ^ L) M).filter (fun q => Nat.Coprime q 10), g q) := by
    have hsub : (Finset.Ioc 1 M).filter (fun q => Nat.Coprime q 10) ⊆
        (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10) ∪
        (Finset.Ioc (10 ^ L) M).filter (fun q => Nat.Coprime q 10) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union] at hq ⊢
      by_cases hle : q ≤ 10 ^ L
      · exact Or.inl ⟨⟨hq.1.1, hle⟩, hq.2⟩
      · exact Or.inr ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg_nn _)
      (sum_union_le_of_nonneg _ _ hg_nn)
  have hsmall_raw := sum_farey_weighted_small_le ha₀ hLk
  have htail_raw := sum_farey_weighted_tail_le (Q₀ := 10 ^ L) ha₀ (Nat.one_le_pow L 10 (by norm_num)) hM
  have hk_le_R : (k : ℝ) ≤ 200000000 * (L : ℝ) ^ 2 := by
    have hnat : k ≤ 200000000 * L ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hC_le_L : C_pref ≤ (L : ℝ) / 1000 := by
    have h1 : C_pref ≤ (C_big : ℝ) := by
      have := Nat.le_ceil (max C_pref 1)
      have h2 : max C_pref 1 ≤ (C_big : ℝ) := by
        dsimp [C_big]; push_cast; linarith
      exact le_trans (le_max_left _ _) h2
    have h2 : (1000 * C_big : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_C
    linarith
  have hL30pos : (0 : ℝ) < (L : ℝ) ^ 30 := by positivity
  have hsmall_final :
      C_pref * (k : ℝ) ^ 3 *
        ((10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) ≤
      1 / (2 * (k : ℝ)) := by
    have hdiv_ge : 16000000 * L ≤ (k / 3) / (L + 1) := by
      have hk3 : 33000000 * L ^ 2 ≤ k / 3 := by omega
      have hmul : 16000000 * L * (L + 1) ≤ 33000000 * L ^ 2 := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans hmul hk3)
    have hexp_le :
        (10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000)) ≤
        Real.exp (-(1 / 1000 : ℝ) * (L : ℝ)) := by
      have h10 : (10 : ℝ) ^ (2 * L) = Real.exp ((2 * (L : ℝ)) * Real.log 10) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
        congr 1; push_cast; ring
      rw [h10, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdivR : (16000000 : ℝ) * (L : ℝ) ≤ (((k / 3) / (L + 1) : ℕ) : ℝ) := by
        exact_mod_cast hdiv_ge
      nlinarith [log_ten_le_three]
    have hu := hu₀ L hL_u0
    have hpow : C_pref * (k : ℝ) ^ 3 * (2 * (k : ℝ)) ≤ (L : ℝ) ^ 30 := by
      have h1 : (k : ℝ) ^ 4 ≤ (200000000 * (L : ℝ) ^ 2) ^ 4 :=
        pow_le_pow_left₀ hk_pos.le hk_le_R 4
      have h2 : C_pref * (k : ℝ) ^ 3 * (2 * (k : ℝ)) = 2 * C_pref * (k : ℝ) ^ 4 := by ring
      rw [h2]
      have h3 : 2 * C_pref * (k : ℝ) ^ 4 ≤ 2 * ((L : ℝ) / 1000) * (200000000 * (L : ℝ) ^ 2) ^ 4 :=
        mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      have h4 : 2 * ((L : ℝ) / 1000) * (200000000 * (L : ℝ) ^ 2) ^ 4 =
          3200000000000000000000000000000 * (L : ℝ) ^ 9 := by ring
      have hL21 : (3200000000000000000000000000000 : ℝ) ≤ (L : ℝ) ^ 21 := by
        have h1000 : (1000 : ℝ) ≤ (L : ℝ) := by linarith
        have h1 : (3200000000000000000000000000000 : ℝ) ≤ (10 : ℝ) ^ 63 := by
          have : (3200000000000000000000000000000 : ℝ) = 32 * (10 : ℝ) ^ 29 := by norm_num
          rw [this]
          calc 32 * (10 : ℝ) ^ 29 ≤ (10 : ℝ) ^ 2 * (10 : ℝ) ^ 29 := by
                have : (32 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
                exact mul_le_mul_of_nonneg_right this (by positivity)
            _ = (10 : ℝ) ^ 31 := by ring
            _ ≤ (10 : ℝ) ^ 63 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have h2 : (10 : ℝ) ^ 63 = (1000 : ℝ) ^ 21 := by
          rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul]
        calc (3200000000000000000000000000000 : ℝ) ≤ (1000 : ℝ) ^ 21 := h2 ▸ h1
          _ ≤ (L : ℝ) ^ 21 := pow_le_pow_left₀ (by norm_num) h1000 21
      have h5 : 3200000000000000000000000000000 * (L : ℝ) ^ 9 ≤ (L : ℝ) ^ 21 * (L : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_right hL21 (by positivity)
      have h6 : (L : ℝ) ^ 21 * (L : ℝ) ^ 9 = (L : ℝ) ^ 30 := by ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc C_pref * (k : ℝ) ^ 3 *
            ((10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) *
            (2 * (k : ℝ))
        = (C_pref * (k : ℝ) ^ 3 * (2 * (k : ℝ))) *
            ((10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) := by ring
      _ ≤ (L : ℝ) ^ 30 * (1 / (L : ℝ) ^ 30) :=
          mul_le_mul hpow (le_trans hexp_le hu) (by positivity) (by positivity)
      _ = 1 := mul_one_div_cancel hL30pos.ne'
  have htail_final :
      C_pref * (k : ℝ) ^ 3 *
        ((4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ)) * ((10 ^ L : ℕ) : ℝ) ^ (-(1 : ℝ) / 200))) ≤
      1 / (2 * (k : ℝ)) := by
    have h10rpow : ((10 ^ L : ℕ) : ℝ) ^ (-(1 : ℝ) / 200) ≤ Real.exp (-(1 / 100 : ℝ) * (L : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
      apply Real.exp_le_exp.mpr
      nlinarith [two_le_log_ten]
    have hv := hv₀ L hL_v0
    have hpow : C_pref * (k : ℝ) ^ 3 * (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ))) * (2 * (k : ℝ)) ≤
        (L : ℝ) ^ 30 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ k)
      have hfac1 : 4 * (k : ℝ) + 1 ≤ 5 * (k : ℝ) := by linarith
      have hfac2 : 4 + 3 * (k : ℝ) ≤ 7 * (k : ℝ) := by linarith
      have hcomb : C_pref * (k : ℝ) ^ 3 * (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ))) * (2 * (k : ℝ)) ≤
          7000 * C_pref * (k : ℝ) ^ 6 := by
        have h1 : (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ))) ≤ (5 * (k : ℝ)) * (100 * (7 * (k : ℝ))) :=
          mul_le_mul hfac1 (mul_le_mul_of_nonneg_left hfac2 (by norm_num)) (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ C_pref * (k : ℝ) ^ 3)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
        linarith
      have hk6 : (k : ℝ) ^ 6 ≤ (200000000 * (L : ℝ) ^ 2) ^ 6 :=
        pow_le_pow_left₀ hk_pos.le hk_le_R 6
      have hstep : 7000 * C_pref * (k : ℝ) ^ 6 ≤ 7 * (L : ℝ) * (200000000 * (L : ℝ) ^ 2) ^ 6 := by
        have h7 : 7000 * C_pref ≤ 7 * (L : ℝ) := by linarith
        exact mul_le_mul h7 hk6 (by positivity) (by positivity)
      have heq : 7 * (L : ℝ) * (200000000 * (L : ℝ) ^ 2) ^ 6 =
          448 * (10 : ℝ) ^ 48 * (L : ℝ) ^ 13 := by ring
      have hL17 : (448 : ℝ) * (10 : ℝ) ^ 48 ≤ (L : ℝ) ^ 17 := by
        have h1000 : (1000 : ℝ) ≤ (L : ℝ) := by linarith
        have h1 : (448 : ℝ) * (10 : ℝ) ^ 48 ≤ (10 : ℝ) ^ 51 := by
          have : (448 : ℝ) ≤ (10 : ℝ) ^ 3 := by norm_num
          calc (448 : ℝ) * (10 : ℝ) ^ 48 ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ 48 :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ = (10 : ℝ) ^ 51 := by ring
        have h2 : (10 : ℝ) ^ 51 = (1000 : ℝ) ^ 17 := by
          rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul]
        calc (448 : ℝ) * (10 : ℝ) ^ 48 ≤ (1000 : ℝ) ^ 17 := h2 ▸ h1
          _ ≤ (L : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) h1000 17
      have h5 : 448 * (10 : ℝ) ^ 48 * (L : ℝ) ^ 13 ≤ (L : ℝ) ^ 17 * (L : ℝ) ^ 13 :=
        mul_le_mul_of_nonneg_right hL17 (by positivity)
      have h6 : (L : ℝ) ^ 17 * (L : ℝ) ^ 13 = (L : ℝ) ^ 30 := by ring
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc C_pref * (k : ℝ) ^ 3 *
            ((4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ)) * ((10 ^ L : ℕ) : ℝ) ^ (-(1 : ℝ) / 200))) *
            (2 * (k : ℝ))
        = (C_pref * (k : ℝ) ^ 3 * (4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ))) * (2 * (k : ℝ))) *
            ((10 ^ L : ℕ) : ℝ) ^ (-(1 : ℝ) / 200) := by ring
      _ ≤ (L : ℝ) ^ 30 * (1 / (L : ℝ) ^ 30) :=
          mul_le_mul hpow (le_trans h10rpow hv) (Real.rpow_nonneg (Nat.cast_nonneg _) _) hL30pos.le
      _ = 1 := mul_one_div_cancel hL30pos.ne'
  calc C_pref * (k : ℝ) ^ 3 *
          ∑ q ∈ (Finset.Ioc 1 M).filter (fun q => Nat.Coprime q 10), g q
      ≤ C_pref * (k : ℝ) ^ 3 *
          ((∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10), g q) +
           (∑ q ∈ (Finset.Ioc (10 ^ L) M).filter (fun q => Nat.Coprime q 10), g q)) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = C_pref * (k : ℝ) ^ 3 *
          (∑ q ∈ (Finset.Ioc 1 (10 ^ L)).filter (fun q => Nat.Coprime q 10), g q) +
        C_pref * (k : ℝ) ^ 3 *
          (∑ q ∈ (Finset.Ioc (10 ^ L) M).filter (fun q => Nat.Coprime q 10), g q) := by ring
    _ ≤ C_pref * (k : ℝ) ^ 3 *
          ((10 : ℝ) ^ (2 * L) * Real.exp (-((((k / 3) / (L + 1) : ℕ) : ℝ) / 800000))) +
        C_pref * (k : ℝ) ^ 3 *
          ((4 * (k : ℝ) + 1) * (100 * (4 + 3 * (k : ℝ)) * ((10 ^ L : ℕ) : ℝ) ^ (-(1 : ℝ) / 200))) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hsmall_raw (by positivity))
          (mul_le_mul_of_nonneg_left htail_raw (by positivity))
    _ ≤ 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) := by linarith [hsmall_final, htail_final]
    _ = 1 / (k : ℝ) := by rw [← add_div]; ring

end WeightedFareyDecay

section PrimeUpperBound

/-- Upper bound for primes in `digitSet10 a₀ k` for all `k ≥ 1`. -/
theorem upper_bound_primes_digitSet10 {a₀ : ℕ} (ha₀ : a₀ < 10) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ) ≤ C * (9 : ℝ) ^ k / (k : ℝ) := by
  let C3 : ℝ := bigThreeConst200
  have hC3_pos : 0 < C3 := bigThreeConst200_pos
  obtain ⟨k₀, hk₀100, hdecay⟩ := sum_farey_weighted_decay ha₀ (C_pref := 64 * C3) (mul_pos (by norm_num) hC3_pos)
  have hlarge : ∀ k : ℕ, k₀ ≤ k →
      (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ) ≤ 103 * (9 : ℝ) ^ k / (k : ℝ) := by
    intro k hk
    have hk100 : 100 ≤ k := le_trans hk₀100 hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let D : ℕ := 10 ^ (k / 10)
    have hD10 : 10 ≤ D := by
      have : 1 ≤ k / 10 := by omega
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (k / 10) := Nat.pow_le_pow_right (by norm_num) this
    have hD1 : 1 ≤ D := by omega
    have h4D4 : 4 * (D ^ 2) ^ 2 ≤ 10 ^ k := by
      have h1 : (D ^ 2) ^ 2 = 10 ^ (4 * (k / 10)) := by
        dsimp [D]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [h1]
      have h2 : 4 * (k / 10) + 1 ≤ k := by omega
      calc 4 * 10 ^ (4 * (k / 10)) ≤ 10 * 10 ^ (4 * (k / 10)) := by omega
        _ = 10 ^ (4 * (k / 10) + 1) := by rw [pow_succ']
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) h2
    -- Split primes into `p ≤ D` and `p > D`.
    let A : Finset ℕ := (digitSet10 a₀ k).erase 0
    have hA_pos : ∀ n ∈ A, 1 ≤ n := by
      intro n hn
      have hne : n ≠ 0 := (Finset.mem_erase.mp hn).1
      omega
    have hsplit_primes :
        (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ) ≤
        (D : ℝ) + (((A.filter (fun p => p.Prime ∧ D < p)).card : ℝ)) := by
      have hsub : (digitSet10 a₀ k).filter Nat.Prime ⊆
          Finset.Icc 1 D ∪ A.filter (fun p => p.Prime ∧ D < p) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, A, Finset.mem_erase] at hp ⊢
        by_cases hle : p ≤ D
        · exact Or.inl ⟨hp.2.one_le, hle⟩
        · exact Or.inr ⟨⟨hp.2.ne_zero, hp.1⟩, hp.2, by omega⟩
      have hcard := Finset.card_le_card hsub
      have hunion := Finset.card_union_le (Finset.Icc 1 D) (A.filter (fun p => p.Prime ∧ D < p))
      have hIcc : (Finset.Icc 1 D).card = D := by simp
      have hnat : ((digitSet10 a₀ k).filter Nat.Prime).card ≤
          D + (A.filter (fun p => p.Prime ∧ D < p)).card := by omega
      exact_mod_cast hnat
    -- Apply Selberg sieve to `A`.
    have hselb := selberg_prime_upper_bound (q := 10) hD1 A hA_pos
    -- Rewrite the Selberg quadratic form as Main Term + Error Term.
    have hquad_split :
        ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
            (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) ≤
        (9 : ℝ) ^ k / selbergG 10 D +
        ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          (1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0) := by
      have hmain := selberg_main_term_eq (q := 10) hD1
      have hdiff :
          (∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
              (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ))) -
          (9 : ℝ) ^ k / selbergG 10 D =
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
              ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
        have h9 : (9 : ℝ) ^ k / selbergG 10 D =
            ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
              selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
                ((9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
          rw [show (9 : ℝ) ^ k / selbergG 10 D = (9 : ℝ) ^ k * (1 / selbergG 10 D) by ring,
            ← hmain, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by ring
        rw [h9, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d₂ _ => by ring
      have herr_le :
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
              ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            (1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0) := by
        refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
        have hw1 : |selbergWeight 10 D d₁| ≤ 1 := abs_selbergWeight_le_one hD1 d₁
        have hw2 : |selbergWeight 10 D d₂| ≤ 1 := abs_selbergWeight_le_one hD1 d₂
        have hw12 : |selbergWeight 10 D d₁ * selbergWeight 10 D d₂| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (selbergWeight 10 D d₁), abs_nonneg (selbergWeight 10 D d₂)]
        have hcard_diff :
            |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (((digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ)| ≤ 1 := by
          have hfilt_eq :
              (digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0)) =
              (digitSet10 a₀ k).filter (fun n => Nat.lcm d₁ d₂ ∣ n) := by
            ext n; simp [Int.natCast_dvd_natCast]
          rw [hfilt_eq]
          have hA_eq : A.filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
              ((digitSet10 a₀ k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).erase 0 := by
            ext n; simp only [A, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hA_eq]
          by_cases h0 : 0 ∈ (digitSet10 a₀ k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)
          · rw [Finset.card_erase_of_mem h0]
            have hpos : 1 ≤ ((digitSet10 a₀ k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card :=
              Finset.card_pos.mpr ⟨0, h0⟩
            rw [Nat.cast_sub hpos, Nat.cast_one]
            norm_num
          · rw [Finset.erase_eq_of_notMem h0]; norm_num
        have htri :
            |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)| ≤
            1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0 := by
          dsimp [typeIDisc]
          have h := abs_add_le
            ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (((digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ))
            ((((digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ) -
              (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))
          have hsum_eq :
              ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (((digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ)) +
              ((((digitSet10 a₀ k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ) -
                (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
              (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by ring
          rw [← hsum_eq]
          linarith [h, hcard_diff]
        calc selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
                ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                  (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))
            ≤ |selbergWeight 10 D d₁ * selbergWeight 10 D d₂ *
                ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                  (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| := le_abs_self _
          _ = |selbergWeight 10 D d₁ * selbergWeight 10 D d₂| *
                |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                  (9 : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)| := abs_mul _ _
          _ ≤ 1 * (1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0) :=
              mul_le_mul hw12 htri (abs_nonneg _) (by positivity)
          _ = 1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0 := one_mul _
      linarith
    -- Bound Main Term: `9^k / selbergG 10 D ≤ 100 * 9^k / k`.
    have hG_lower : (k : ℝ) / 100 ≤ selbergG 10 D := by
      have hG := selbergG_ge_log (q := 10) (D := D) (by norm_num) hD10
      have hlogD : Real.log ((D : ℝ) / 10) = ((k / 10 - 1 : ℕ) : ℝ) * Real.log 10 := by
        have hdiv : (D : ℝ) / 10 = (10 : ℝ) ^ (k / 10 - 1) := by
          dsimp [D]
          have h1 : 1 ≤ k / 10 := by omega
          have hpow : (10 : ℝ) ^ (k / 10) = (10 : ℝ) ^ (k / 10 - 1) * 10 := by
            rw [← pow_succ, Nat.sub_add_cancel h1]
          rw [Nat.cast_pow, Nat.cast_ofNat, hpow, mul_div_cancel_right₀ _ (by norm_num)]
        rw [hdiv, Real.log_pow]
      have hk10 : (k : ℝ) / 20 ≤ ((k / 10 - 1 : ℕ) : ℝ) := by
        have hnat : k ≤ 20 * (k / 10 - 1) := by omega
        have hR : (k : ℝ) ≤ 20 * ((k / 10 - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hlog_ge : (k : ℝ) / 10 ≤ Real.log ((D : ℝ) / 10) := by
        rw [hlogD]
        nlinarith [two_le_log_ten]
      linarith
    have hmain_le : (9 : ℝ) ^ k / selbergG 10 D ≤ 100 * (9 : ℝ) ^ k / (k : ℝ) := by
      have h1 : (9 : ℝ) ^ k / selbergG 10 D ≤ (9 : ℝ) ^ k / ((k : ℝ) / 100) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lower
      linarith [show (9 : ℝ) ^ k / ((k : ℝ) / 100) = 100 * (9 : ℝ) ^ k / (k : ℝ) by ring]
    -- Bound `D ≤ D^2 ≤ 9^k / k`.
    have hD2_le : (D : ℝ) ^ 2 ≤ (9 : ℝ) ^ k / (k : ℝ) := by
      have hD_pow : (D : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
        have h1 : D ^ 2 = 10 ^ (2 * (k / 10)) := by dsimp [D]; rw [← pow_mul, mul_comm]
        have h2 : 10 ^ (2 * (k / 10)) ≤ 16 ^ (2 * (k / 10)) := Nat.pow_le_pow_left (by norm_num) _
        have h3 : 16 ^ (2 * (k / 10)) = 2 ^ (8 * (k / 10)) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
        have h4 : 2 ^ (8 * (k / 10)) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast (by rw [h1]; exact le_trans h2 (by rw [h3]; exact h4))
      have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self.le
      rw [le_div_iff₀ hk_pos]
      calc (D : ℝ) ^ 2 * (k : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul hD_pow hk_le_2k hk_pos.le (by positivity)
        _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ (9 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hD_le : (D : ℝ) ≤ (9 : ℝ) ^ k / (k : ℝ) := by
      have h1 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        nlinarith
      linarith
    -- Bound `∑_{d₁, d₂ ∈ selbergSet 10 D} 1 ≤ D^2 ≤ 9^k / k`.
    have hones_le :
        (∑ _d₁ ∈ selbergSet 10 D, ∑ _d₂ ∈ selbergSet 10 D, (1 : ℝ)) ≤ (9 : ℝ) ^ k / (k : ℝ) := by
      have hcardS : ((selbergSet 10 D).card : ℝ) ≤ (D : ℝ) := by
        have h1 : (selbergSet 10 D).card ≤ (Finset.Icc 1 D).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Finset.Icc 1 D).card = D := by simp
        exact_mod_cast (h2 ▸ h1)
      have heq : (∑ _d₁ ∈ selbergSet 10 D, ∑ _d₂ ∈ selbergSet 10 D, (1 : ℝ)) =
          ((selbergSet 10 D).card : ℝ) ^ 2 := by
        simp [sq]
      rw [heq]
      exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS 2) hD2_le
    -- Bound `∑_{d₁, d₂ ∈ selbergSet 10 D} typeIDisc a₀ k (lcm d₁ d₂) 0 ≤ 9^k / k`.
    have hdisc_le :
        ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          typeIDisc a₀ k (Nat.lcm d₁ d₂) 0 ≤ (9 : ℝ) ^ k / (k : ℝ) := by
      let g : ℕ → ℝ := fun q =>
        ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
          F10 a₀ k ((a : ℝ) / (q : ℝ))
      have hg_nn : ∀ q, 0 ≤ g q := fun q =>
        Finset.sum_nonneg fun _ _ => F10_nonneg a₀ k _
      have hstep1 :
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            typeIDisc a₀ k (Nat.lcm d₁ d₂) 0 ≤
          (9 : ℝ) ^ k *
            ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
              (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
                ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d₁ hd₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d₂ hd₂ => ?_
        have hd1p := (mem_selbergSet.mp hd₁).1
        have hd2p := (mem_selbergSet.mp hd₂).1
        have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd1p hd2p
        have htd := typeIDisc_le_sum_F10 (k := k) ha₀ hlcm_pos 0
        rw [sum_Ioo_div_eq_sum_divisors_coprime hlcm_pos] at htd
        simpa [g, div_eq_mul_inv, mul_assoc] using htd
      -- Swap sum over `q ∈ Ioc 1 (D^2)` coprime to `10` and squarefree.
      let Qset := (Finset.Ioc 1 (D ^ 2)).filter (fun q => Squarefree q ∧ Nat.Coprime q 10)
      have hswap :
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q =
          ∑ q ∈ Qset,
            (∑ d₁ ∈ selbergSet 10 D,
              ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q := by
        have hinner : ∀ d₁ ∈ selbergSet 10 D, ∀ d₂ ∈ selbergSet 10 D,
            (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
              ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q =
            ∑ q ∈ Qset, if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 := by
          intro d₁ hd₁ d₂ hd₂
          rcases mem_selbergSet.mp hd₁ with ⟨h1p, h1D, hsq1, hcop1⟩
          rcases mem_selbergSet.mp hd₂ with ⟨h2p, h2D, hsq2, hcop2⟩
          have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos h1p h2p
          have hlcm_le : Nat.lcm d₁ d₂ ≤ D ^ 2 := by
            have h1 : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos h1p h2p) (Nat.lcm_dvd_mul d₁ d₂)
            nlinarith
          have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
            have hmul_div : Nat.lcm d₁ d₂ ∣ d₁ * (d₂ / Nat.gcd d₁ d₂) := by
              have h1 : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
              have h2 : Nat.gcd d₁ d₂ * (d₁ * (d₂ / Nat.gcd d₁ d₂)) = d₁ * d₂ := by
                have := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
                calc Nat.gcd d₁ d₂ * (d₁ * (d₂ / Nat.gcd d₁ d₂))
                    = d₁ * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by ring
                  _ = d₁ * d₂ := by rw [this]
              have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1p
              have heq := Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
              exact heq ▸ dvd_refl _
            have hcop_d1_u : Nat.Coprime d₁ (d₂ / Nat.gcd d₁ d₂) := by
              have hgu : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ :=
                Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
              have hgv : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ :=
                Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
              have hcop_gv : Nat.Coprime (Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂) :=
                (Nat.squarefree_mul_iff.mp (hgv.symm ▸ hsq2)).1
              have hcop_uv : Nat.Coprime (d₁ / Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂) :=
                Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d₂ h1p)
              have hcop_prod : Nat.Coprime (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) (d₂ / Nat.gcd d₁ d₂) :=
                hcop_gv.mul_left hcop_uv
              rwa [hgu] at hcop_prod
            have hsq_u : Squarefree (d₂ / Nat.gcd d₁ d₂) :=
              hsq2.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))
            exact (Nat.squarefree_mul_iff.mpr ⟨hcop_d1_u, hsq1, hsq_u⟩).squarefree_of_dvd hmul_div
          have hlcm_cop : Nat.Coprime (Nat.lcm d₁ d₂) 10 :=
            (hcop1.mul_left hcop2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q
          simp only [Qset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hq1⟩
            exact ⟨⟨⟨hq1, le_trans (Nat.le_of_dvd hlcm_pos hdvd) hlcm_le⟩,
              hlcm_sq.squarefree_of_dvd hdvd, hlcm_cop.coprime_dvd_left hdvd⟩, hdvd⟩
          · rintro ⟨⟨⟨hq1, _⟩, _, _⟩, hdvd⟩
            exact ⟨⟨hdvd, hlcm_pos.ne'⟩, hq1⟩
        calc ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
              (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
                ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q
            = ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D, ∑ q ∈ Qset,
                if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 :=
              Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hinner d₁ hd₁ d₂ hd₂
          _ = ∑ q ∈ Qset, ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
                if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 := by
              rw [Finset.sum_comm]
              trans ∑ d₁ ∈ selbergSet 10 D, ∑ q ∈ Qset, ∑ d₂ ∈ selbergSet 10 D,
                  if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0
              · rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
          _ = ∑ q ∈ Qset,
                (∑ d₁ ∈ selbergSet 10 D,
                  ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                    (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun d₁ _ => ?_
              rw [Finset.sum_mul, Finset.sum_filter]
      have hlogD_le : Real.log (D : ℝ) + 1 ≤ 4 * (k : ℝ) := by
        have h1 : Real.log (D : ℝ) ≤ (k : ℝ) * Real.log 10 := by
          dsimp [D]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have : ((k / 10 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 10
          nlinarith [two_le_log_ten]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [log_ten_le_three]
      have hQ_bound :
          ∑ q ∈ Qset,
            (∑ d₁ ∈ selbergSet 10 D,
              ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q ≤
          (64 * C3) * (k : ℝ) ^ 3 *
            ∑ q ∈ (Finset.Ioc 1 (D ^ 2)).filter (fun q => Nat.Coprime q 10),
              ((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q := by
        have hterm : ∀ q ∈ Qset,
            (∑ d₁ ∈ selbergSet 10 D,
              ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q ≤
            (64 * C3) * (k : ℝ) ^ 3 * (((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q) := by
          intro q hq
          simp only [Qset, Finset.mem_filter, Finset.mem_Ioc] at hq
          have hq1 : 1 ≤ q := by omega
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          have hlcm := sum_inv_lcm_dvd_le (q := 10) hD1 hq1 hq.2.1
          have h3 := three_pow_primeFactors_le_rpow200 hq1
          have hrpow_eq : (q : ℝ) ^ ((1 : ℝ) / 200) / (q : ℝ) = (q : ℝ) ^ (-(199 : ℝ) / 200) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hqpos]
            congr 1; norm_num
          have hcoeff :
              ((3 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * (Real.log (D : ℝ) + 1) ^ 3 ≤
              (64 * C3) * (k : ℝ) ^ 3 * (q : ℝ) ^ (-(199 : ℝ) / 200) := by
            have hA : (3 : ℝ) ^ q.primeFactors.card / (q : ℝ) ≤
                C3 * (q : ℝ) ^ (-(199 : ℝ) / 200) := by
              calc (3 : ℝ) ^ q.primeFactors.card / (q : ℝ)
                  ≤ (C3 * (q : ℝ) ^ ((1 : ℝ) / 200)) / (q : ℝ) :=
                    div_le_div_of_nonneg_right h3 hqpos.le
                _ = C3 * ((q : ℝ) ^ ((1 : ℝ) / 200) / (q : ℝ)) := by ring
                _ = C3 * (q : ℝ) ^ (-(199 : ℝ) / 200) := by rw [hrpow_eq]
            have hB : (Real.log (D : ℝ) + 1) ^ 3 ≤ (4 * (k : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hD1 : (1 : ℝ) ≤ D); linarith)
                hlogD_le 3
            calc ((3 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * (Real.log (D : ℝ) + 1) ^ 3
                ≤ (C3 * (q : ℝ) ^ (-(199 : ℝ) / 200)) * (4 * (k : ℝ)) ^ 3 :=
                  mul_le_mul hA hB (by positivity) (by positivity)
              _ = (64 * C3) * (k : ℝ) ^ 3 * (q : ℝ) ^ (-(199 : ℝ) / 200) := by ring
          calc (∑ d₁ ∈ selbergSet 10 D,
                ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                  (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q
              ≤ (((3 : ℝ) ^ q.primeFactors.card / (q : ℝ)) * (Real.log (D : ℝ) + 1) ^ 3) * g q :=
                mul_le_mul_of_nonneg_right hlcm (hg_nn q)
            _ ≤ ((64 * C3) * (k : ℝ) ^ 3 * (q : ℝ) ^ (-(199 : ℝ) / 200)) * g q :=
                mul_le_mul_of_nonneg_right hcoeff (hg_nn q)
            _ = (64 * C3) * (k : ℝ) ^ 3 * (((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q) := by ring
        have hsub : Qset ⊆ (Finset.Ioc 1 (D ^ 2)).filter (fun q => Nat.Coprime q 10) := by
          intro q hq
          simp only [Qset, Finset.mem_filter] at hq ⊢
          exact ⟨hq.1, hq.2.2⟩
        calc ∑ q ∈ Qset,
              (∑ d₁ ∈ selbergSet 10 D,
                ∑ d₂ ∈ (selbergSet 10 D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                  (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q
            ≤ ∑ q ∈ Qset, (64 * C3) * (k : ℝ) ^ 3 * (((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q) :=
              Finset.sum_le_sum hterm
          _ = (64 * C3) * (k : ℝ) ^ 3 * ∑ q ∈ Qset, ((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q := by
              rw [Finset.mul_sum]
          _ ≤ (64 * C3) * (k : ℝ) ^ 3 *
                ∑ q ∈ (Finset.Ioc 1 (D ^ 2)).filter (fun q => Nat.Coprime q 10),
                  ((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (hg_nn _))
                (by positivity)
      have hdec := hdecay k (D ^ 2) hk h4D4
      calc ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            typeIDisc a₀ k (Nat.lcm d₁ d₂) 0
          ≤ (9 : ℝ) ^ k *
              ((64 * C3) * (k : ℝ) ^ 3 *
                ∑ q ∈ (Finset.Ioc 1 (D ^ 2)).filter (fun q => Nat.Coprime q 10),
                  ((q : ℝ) ^ (-(199 : ℝ) / 200)) * g q) :=
            le_trans hstep1 (mul_le_mul_of_nonneg_left (hswap ▸ hQ_bound) (by positivity))
        _ ≤ (9 : ℝ) ^ k * (1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = (9 : ℝ) ^ k / (k : ℝ) := by ring
    have hsum_err :
        ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          (1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0) ≤ 2 * (9 : ℝ) ^ k / (k : ℝ) := by
      have hrew :
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
            (1 + typeIDisc a₀ k (Nat.lcm d₁ d₂) 0) =
          (∑ _d₁ ∈ selbergSet 10 D, ∑ _d₂ ∈ selbergSet 10 D, (1 : ℝ)) +
          ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D, typeIDisc a₀ k (Nat.lcm d₁ d₂) 0 := by
        simp_rw [Finset.sum_add_distrib]
      have h2 : (9 : ℝ) ^ k / (k : ℝ) + (9 : ℝ) ^ k / (k : ℝ) = 2 * (9 : ℝ) ^ k / (k : ℝ) := by ring
      rw [hrew]
      linarith [hones_le, hdisc_le, h2]
    have h103 : 100 * (9 : ℝ) ^ k / (k : ℝ) + (9 : ℝ) ^ k / (k : ℝ) + 2 * (9 : ℝ) ^ k / (k : ℝ) =
        103 * (9 : ℝ) ^ k / (k : ℝ) := by ring
    linarith [hsplit_primes, hselb, hquad_split, hmain_le, hD_le, hsum_err, h103]
  -- Extend to all `k ≥ 1` by increasing the constant to cover `1 ≤ k < k₀`.
  let C : ℝ := max 103 ((10 : ℝ) ^ k₀ * (k₀ : ℝ))
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 103) (le_max_left _ _), fun k hk1 => ?_⟩
  by_cases hge : k₀ ≤ k
  · have h1 := hlarge k hge
    have hC : (103 : ℝ) ≤ C := le_max_left _ _
    have hnn : 0 ≤ (9 : ℝ) ^ k / (k : ℝ) := by positivity
    calc (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ)
        ≤ 103 * (9 : ℝ) ^ k / (k : ℝ) := h1
      _ = 103 * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
      _ ≤ C * ((9 : ℝ) ^ k / (k : ℝ)) := mul_le_mul_of_nonneg_right hC hnn
      _ = C * (9 : ℝ) ^ k / (k : ℝ) := by ring
  · have hlt : k < k₀ := by omega
    have hcard : (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ) ≤ (10 : ℝ) ^ k₀ := by
      have h1 : ((digitSet10 a₀ k).filter Nat.Prime).card ≤ (digitSet10 a₀ k).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (digitSet10 a₀ k).card = 9 ^ k := card_digitSet10 ha₀ k
      have h3 : 9 ^ k ≤ 10 ^ k₀ := le_trans (Nat.pow_le_pow_left (by norm_num) k)
        (Nat.pow_le_pow_right (by norm_num) hlt.le)
      exact_mod_cast le_trans (h2 ▸ h1) h3
    have hC : (10 : ℝ) ^ k₀ * (k₀ : ℝ) ≤ C := le_max_right _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have h9ge1 : (1 : ℝ) ≤ (9 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hkle : (k : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hlt.le
    calc (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ)
        ≤ (10 : ℝ) ^ k₀ := hcard
      _ = ((10 : ℝ) ^ k₀ * (k : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ ((10 : ℝ) ^ k₀ * (k₀ : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkle (by positivity)) hk_pos.le
      _ ≤ C / (k : ℝ) := div_le_div_of_nonneg_right hC hk_pos.le
      _ ≤ C * (9 : ℝ) ^ k / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          have hCpos : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
          nlinarith

/-- Geometric-series bound `∑_{m=1}^k 9^m / m ≤ 2 * 9^k / k` for all `k ≥ 1`. -/
lemma sum_nine_pow_div_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, (9 : ℝ) ^ m / (m : ℝ) ≤ 2 * (9 : ℝ) ^ k / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hterm : ∀ m ∈ Finset.Icc 1 k,
      (9 : ℝ) ^ m / (m : ℝ) ≤ ((9 : ℝ) ^ k / (k : ℝ)) * (2 / 9 : ℝ) ^ (k - m) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpow2 : k - m + 1 ≤ 2 ^ (k - m) := by
      clear hm1 hmk hm_pos hk_pos hk
      induction (k - m) with
      | zero => norm_num
      | succ d ih =>
        rw [pow_succ]
        have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
        omega
    have hk_le : (k : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (k - m) := by
      have hnat : k ≤ m * 2 ^ (k - m) := by
        calc k = m + (k - m) := by omega
          _ ≤ m * (k - m + 1) := by nlinarith
          _ ≤ m * 2 ^ (k - m) := Nat.mul_le_mul_left m hpow2
      exact_mod_cast hnat
    have h9split : (9 : ℝ) ^ k = (9 : ℝ) ^ m * (9 : ℝ) ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmk]
    rw [div_pow, h9split]
    have h9pos : (0 : ℝ) < (9 : ℝ) ^ (k - m) := by positivity
    have hrew :
        ((9 : ℝ) ^ m * (9 : ℝ) ^ (k - m) / (k : ℝ)) * ((2 : ℝ) ^ (k - m) / (9 : ℝ) ^ (k - m)) =
        (9 : ℝ) ^ m * (2 : ℝ) ^ (k - m) / (k : ℝ) := by
      field_simp [hk_pos.ne', h9pos.ne']
    rw [hrew, div_le_div_iff₀ hm_pos hk_pos]
    calc (9 : ℝ) ^ m * (k : ℝ)
        ≤ (9 : ℝ) ^ m * ((m : ℝ) * (2 : ℝ) ^ (k - m)) :=
          mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (9 : ℝ) ^ m * (2 : ℝ) ^ (k - m) * (m : ℝ) := by ring
  have hgeom : ∑ m ∈ Finset.Icc 1 k, (2 / 9 : ℝ) ^ (k - m) ≤ 2 := by
    have hsub : (Finset.Icc 1 k).image (fun m => k - m) ⊆ Finset.range k := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmk⟩
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun m => k - m) (Finset.Icc 1 k) := by
      intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
      dsimp only at heq
      omega
    calc ∑ m ∈ Finset.Icc 1 k, (2 / 9 : ℝ) ^ (k - m)
        = ∑ d ∈ (Finset.Icc 1 k).image (fun m => k - m), (2 / 9 : ℝ) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ d ∈ Finset.range k, (2 / 9 : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ((2 / 9 : ℝ) ^ k - 1) / (2 / 9 - 1) := geom_sum_eq (by norm_num) k
      _ ≤ 2 := by
          have hnn : (0 : ℝ) ≤ (2 / 9 : ℝ) ^ k := by positivity
          have heq : ((2 / 9 : ℝ) ^ k - 1) / (2 / 9 - 1) = (9 / 7 : ℝ) * (1 - (2 / 9 : ℝ) ^ k) := by ring
          linarith
  calc ∑ m ∈ Finset.Icc 1 k, (9 : ℝ) ^ m / (m : ℝ)
      ≤ ∑ m ∈ Finset.Icc 1 k, ((9 : ℝ) ^ k / (k : ℝ)) * (2 / 9 : ℝ) ^ (k - m) :=
        Finset.sum_le_sum hterm
    _ = ((9 : ℝ) ^ k / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 k, (2 / 9 : ℝ) ^ (k - m) := by
        rw [← Finset.mul_sum]
    _ ≤ ((9 : ℝ) ^ k / (k : ℝ)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * (9 : ℝ) ^ k / (k : ℝ) := by ring

/-- Complete Theorem 1.1 upper bound for every forbidden decimal digit `a₀ < 10` and all `X ≥ 10`. -/
theorem upper_bound_primes_missing_digit {a₀ : ℕ} (ha₀ : a₀ < 10) :
    letI := Classical.propDecidable;
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ X : ℝ, 10 ≤ X →
      ((((Finset.Icc 2 ⌊X⌋₊).filter
          (fun p : ℕ => p.Prime ∧ missingDigitPred a₀ p)).card : ℝ)) ≤
        c₂ * (X ^ (Real.log 9 / Real.log 10)) / Real.log X := by
  obtain ⟨C, hC_pos, hC⟩ := upper_bound_primes_digitSet10 ha₀
  refine ⟨54 * C, by positivity, fun X hX => ?_⟩
  let N : ℕ := ⌊X⌋₊
  have hN10 : 10 ≤ N := Nat.le_floor (by norm_num; linarith)
  let k : ℕ := Nat.log 10 N + 1
  have hk2 : 2 ≤ k := by
    have : 1 ≤ Nat.log 10 N := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hk1 : 1 ≤ k := by omega
  have hN_lt : N < 10 ^ k := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpow_le_N : 10 ^ (k - 1) ≤ N := by
    have heq : k - 1 = Nat.log 10 N := by omega
    rw [heq]
    exact Nat.pow_log_le_self 10 (by omega)
  have hpow_le_X : (10 : ℝ) ^ (k - 1) ≤ X :=
    le_trans (by exact_mod_cast hpow_le_N) (Nat.floor_le (by linarith))
  have hX_lt : X < (10 : ℝ) ^ k := by
    have h1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (N : ℝ) + 1 ≤ (10 : ℝ) ^ k := by exact_mod_cast hN_lt
    linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_le : Real.log X ≤ 3 * (k : ℝ) := by
    have h1 : Real.log X ≤ Real.log ((10 : ℝ) ^ k) := Real.log_le_log (by linarith) hX_lt.le
    rw [Real.log_pow] at h1
    nlinarith [log_ten_le_three]
  have h9pow : (9 : ℝ) ^ (k - 1) ≤ X ^ (Real.log 9 / Real.log 10) := by
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hlog9_nn : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    have h1 : ((10 : ℝ) ^ (k - 1)) ^ (Real.log 9 / Real.log 10) ≤ X ^ (Real.log 9 / Real.log 10) :=
      Real.rpow_le_rpow (by positivity) hpow_le_X (div_nonneg hlog9_nn hlog10_pos.le)
    have h2 : ((10 : ℝ) ^ (k - 1)) ^ (Real.log 9 / Real.log 10) = (9 : ℝ) ^ (k - 1) := by
      rw [← Real.rpow_natCast (10 : ℝ) (k - 1), ← Real.rpow_mul (by positivity),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
        show Real.log 10 * (((k - 1 : ℕ) : ℝ) * (Real.log 9 / Real.log 10)) =
          ((k - 1 : ℕ) : ℝ) * Real.log 9 by field_simp [hlog10_pos.ne'],
        mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast]
    linarith
  have hscale : (9 : ℝ) ^ k / (k : ℝ) ≤ 27 * (X ^ (Real.log 9 / Real.log 10)) / Real.log X := by
    have h9k : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [h9k, div_le_div_iff₀ hk_pos hlogX_pos]
    calc 9 * (9 : ℝ) ^ (k - 1) * Real.log X
        ≤ 9 * X ^ (Real.log 9 / Real.log 10) * (3 * (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h9pow (by norm_num)) hlogX_le hlogX_pos.le (by positivity)
      _ = 27 * X ^ (Real.log 9 / Real.log 10) * (k : ℝ) := by ring
  -- Bound the filtered prime count by `2 * C * 9^k / k` uniformly for `a₀ = 0` and `a₀ ≠ 0`.
  letI := Classical.propDecidable
  have hC' : ∀ m : ℕ, 1 ≤ m →
      (((digitSet10 a₀ m).filter Nat.Prime).card : ℝ) ≤ C * (9 : ℝ) ^ m / (m : ℝ) := by
    intro m hm
    convert hC m hm
  have hcount :
      ((((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred a₀ p)).card : ℝ)) ≤
      2 * C * (9 : ℝ) ^ k / (k : ℝ) := by
    by_cases ha0_zero : a₀ = 0
    · subst ha0_zero
      have hsub : (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred 0 p) ⊆
          (Finset.Icc 1 k).biUnion (fun m => (digitSet10 0 m).filter Nat.Prime) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion] at hp ⊢
        obtain ⟨m, hm1, hmk, hpm⟩ := missingDigitPred_zero_imp_exists_digitSet10
          (Nat.le_trans (Nat.le_succ 1) hp.1.1) (lt_of_le_of_lt hp.1.2 hN_lt) hp.2.2
        exact ⟨m, ⟨hm1, hmk⟩, hpm, hp.2.1⟩
      have hcard_le :
          ((((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred 0 p)).card : ℝ)) ≤
          ∑ m ∈ Finset.Icc 1 k, (((digitSet10 0 m).filter Nat.Prime).card : ℝ) := by
        have h1 : ((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred 0 p)).card ≤
            ((Finset.Icc 1 k).biUnion (fun m => (digitSet10 0 m).filter Nat.Prime)).card :=
          Finset.card_le_card hsub
        have h2 := Finset.card_biUnion_le (s := Finset.Icc 1 k)
          (t := fun m => (digitSet10 0 m).filter Nat.Prime)
        exact_mod_cast le_trans h1 h2
      calc ((((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred 0 p)).card : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 k, (((digitSet10 0 m).filter Nat.Prime).card : ℝ) := hcard_le
        _ ≤ ∑ m ∈ Finset.Icc 1 k, C * (9 : ℝ) ^ m / (m : ℝ) :=
            Finset.sum_le_sum fun m hm => hC' m (Finset.mem_Icc.mp hm).1
        _ = C * ∑ m ∈ Finset.Icc 1 k, (9 : ℝ) ^ m / (m : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ C * (2 * (9 : ℝ) ^ k / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_nine_pow_div_le hk1) hC_pos.le
        _ = 2 * C * (9 : ℝ) ^ k / (k : ℝ) := by ring
    · have hsub : (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred a₀ p) ⊆
          (digitSet10 a₀ k).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc, mem_digitSet10_iff] at hp ⊢
        refine ⟨⟨lt_of_le_of_lt hp.1.2 hN_lt, fun j _ => ?_⟩, hp.2.1⟩
        by_cases hpow : 10 ^ j ≤ p
        · exact hp.2.2 j hpow
        · have hdiv : p / 10 ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hpow)
          rw [hdiv, Nat.zero_mod]
          exact fun h => ha0_zero h.symm
      have hcard_le :
          ((((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred a₀ p)).card : ℝ)) ≤
          (((digitSet10 a₀ k).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h1 := hC' k hk1
      have hnn : 0 ≤ C * (9 : ℝ) ^ k / (k : ℝ) := by positivity
      have h2C : 2 * C * (9 : ℝ) ^ k / (k : ℝ) = 2 * (C * (9 : ℝ) ^ k / (k : ℝ)) := by ring
      linarith
  calc ((((Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ missingDigitPred a₀ p)).card : ℝ))
      ≤ 2 * C * (9 : ℝ) ^ k / (k : ℝ) := hcount
    _ = (2 * C) * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
    _ ≤ (2 * C) * (27 * (X ^ (Real.log 9 / Real.log 10)) / Real.log X) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = 54 * C * (X ^ (Real.log 9 / Real.log 10)) / Real.log X := by ring

end PrimeUpperBound

end Maynard2019PrimesMissingDecimalDigit
