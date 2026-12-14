import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Selberg

namespace AlpogeAquilaSmoothTail

open Finset BigOperators Filter
open scoped Topology

noncomputable section

/-- Radical-multiplicative product `∏_{p ∣ n} w p`. -/
def radProd (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, w p

lemma radProd_one (w : ℕ → ℝ) : radProd w 1 = 1 := by
  simp [radProd]

lemma radProd_nonneg {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℕ) :
    0 ≤ radProd w n :=
  Finset.prod_nonneg fun p _ => hw p

lemma radProd_mul_of_coprime (w : ℕ → ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    radProd w (a * b) = radProd w a * radProd w b := by
  unfold radProd
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hft : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hga : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hft hga

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (f i) ^ δ = (∏ i ∈ s, f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma radProd_le_pow_card {w : ℕ → ℝ} {B : ℝ} (hw0 : ∀ p, 0 ≤ w p)
    (hwB : ∀ p, w p ≤ B) (n : ℕ) :
    radProd w n ≤ B ^ n.primeFactors.card := by
  unfold radProd
  calc ∏ p ∈ n.primeFactors, w p
      ≤ ∏ _p ∈ n.primeFactors, B :=
        prod_le_prod_of_nonneg (fun p _ => hw0 p) (fun p _ => hwB p)
    _ = B ^ n.primeFactors.card := by simp

lemma radProd_prime_pow {w : ℕ → ℝ} {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    radProd w (p ^ k) = w p := by
  unfold radProd
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]

/-- Elementary divisor-growth bound: `B ^ ω(n) ≤ C * n ^ δ` for any `B ≥ 1` and `δ > 0`. -/
lemma pow_card_primeFactors_le_rpow {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → B ^ n.primeFactors.card ≤ C * (n : ℝ) ^ δ := by
  classical
  set M : ℕ := ⌈B ^ (1 / δ)⌉₊
  refine ⟨B ^ M, by positivity, ?_⟩
  intro n hn
  have hsplit : n.primeFactors =
      n.primeFactors.filter (fun p : ℕ => p ≤ M) ∪
      n.primeFactors.filter (fun p : ℕ => M < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp; by_cases hpM : p ≤ M
      · exact Or.inl ⟨hp, hpM⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (n.primeFactors.filter (fun p : ℕ => p ≤ M))
      (n.primeFactors.filter (fun p : ℕ => M < p)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hcard1 : (n.primeFactors.filter (fun p : ℕ => p ≤ M)).card ≤ M := by
    have hsub : n.primeFactors.filter (fun p : ℕ => p ≤ M) ⊆ Finset.Icc 1 M := by
      intro p hp
      obtain ⟨hpF, hpM⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpF).pos, hpM⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hprod_le : (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => M < p), B) ≤ (n : ℝ) ^ δ := by
    have h1 : ∏ _p ∈ n.primeFactors.filter (fun p : ℕ => M < p), B ≤
        ∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), (p : ℝ) ^ δ := by
      refine prod_le_prod_of_nonneg (fun _ _ => by linarith) fun p hp => ?_
      have hpM : M < p := (Finset.mem_filter.mp hp).2
      have hp_ge : B ^ (1 / δ) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hpM.le)
      have hpow := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
      rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
    have h2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), (p : ℝ) ^ δ =
        ((∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), p : ℕ) : ℝ) ^ δ := by
      rw [Nat.cast_prod, prod_rpow_eq_rpow_prod _ _ δ (fun p _ => Nat.cast_nonneg p)]
    have h3 : (∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), p) ≤ n := by
      have hdvd1 : (∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), p) ∣
          (∏ p ∈ n.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact Nat.le_of_dvd (by omega) (hdvd1.trans (Nat.prod_primeFactors_dvd n))
    calc ∏ _p ∈ n.primeFactors.filter (fun p : ℕ => M < p), B
        ≤ ((∏ p ∈ n.primeFactors.filter (fun p : ℕ => M < p), p : ℕ) : ℝ) ^ δ := h1.trans_eq h2
      _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3) hδ.le
  calc B ^ n.primeFactors.card
      = ∏ _p ∈ n.primeFactors, B := by simp
    _ = (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => p ≤ M), B) *
        (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => M < p), B) := by
        conv_lhs => rw [hsplit]
        exact Finset.prod_union hdisj
    _ = B ^ (n.primeFactors.filter (fun p : ℕ => p ≤ M)).card *
        (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => M < p), B) := by simp
    _ ≤ B ^ M * (n : ℝ) ^ δ :=
        mul_le_mul (pow_le_pow_right₀ hB hcard1) hprod_le (by positivity) (by positivity)

/-- Elementary `3^ω(n) ≤ τ₃(n)` bound for summing `radProd w n` over `1..M`. -/
lemma three_pow_omega_le_tau3 (n : ℕ) (hn : 1 ≤ n) :
    (3 : ℝ) ^ n.primeFactors.card ≤
      ∑ d₁ ∈ n.divisors, ((n / d₁).divisors.card : ℝ) := by
  classical
  -- Map each pair of disjoint subsets (A, B) of n.primeFactors (3^ω(n) choices) to (∏ A, ∏ B).
  let P := n.primeFactors
  let T : Finset (Finset ℕ × Finset ℕ) :=
    (P.powerset ×ˢ P.powerset).filter (fun ab => Disjoint ab.1 ab.2)
  have hT_card : T.card = 3 ^ P.card := by
    have hbi : T.card = ∑ A ∈ P.powerset, (P \ A).powerset.card := by
      have heq : T = P.powerset.biUnion (fun A => (P \ A).powerset.map
          ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨A, B⟩
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨hA, hB⟩, hdisj⟩
          refine ⟨A, hA, B, ?_, rfl⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hB hx, Finset.disjoint_right.mp hdisj hx⟩
        · rintro ⟨A', hA', B', hB', hpair⟩
          have hAeq : A' = A := (Prod.mk.inj hpair).1
          have hBeq : B' = B := (Prod.mk.inj hpair).2
          subst hAeq; subst hBeq
          refine ⟨⟨hA', fun x hx => (Finset.mem_sdiff.mp (hB' hx)).1⟩, ?_⟩
          rw [Finset.disjoint_right]
          intro x hx
          exact (Finset.mem_sdiff.mp (hB' hx)).2
      rw [heq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun A _ => Finset.card_map _
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
        obtain ⟨B₁, _, rfl⟩ := hx1
        obtain ⟨B₂, _, h2⟩ := hx2
        exact hne (Prod.mk.inj h2).1.symm
    rw [hbi]
    calc ∑ A ∈ P.powerset, (P \ A).powerset.card
        = ∑ A ∈ P.powerset, 2 ^ (P \ A).card := by
          refine Finset.sum_congr rfl fun A _ => Finset.card_powerset _
      _ = ∑ A ∈ P.powerset, 2 ^ (P.card - A.card) := by
          refine Finset.sum_congr rfl fun A hA => by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA)]
      _ = ∑ k ∈ Finset.range (P.card + 1), P.card.choose k * 2 ^ (P.card - k) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (P.card + 1))
            (fun A hA => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA))))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : ∑ A ∈ P.powerset.filter (fun A => A.card = k), 2 ^ (P.card - A.card) =
              ∑ _A ∈ P.powerset.filter (fun A => A.card = k), 2 ^ (P.card - k) :=
            Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
          rw [h1, Finset.sum_const, smul_eq_mul]
          have hcard_eq : (P.powerset.filter (fun A => A.card = k)).card = P.card.choose k := by
            rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
          rw [hcard_eq]
      _ = (1 + 2) ^ P.card := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun k _ => by
            simp [mul_comm]
      _ = 3 ^ P.card := by norm_num
  let Q : Finset (ℕ × ℕ) :=
    n.divisors.biUnion (fun d₁ => (n / d₁).divisors.map
      ⟨fun d₂ => (d₁, d₂), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hQ_card : Q.card = ∑ d₁ ∈ n.divisors, (n / d₁).divisors.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d₁ _ => Finset.card_map _
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      obtain ⟨b₁, _, rfl⟩ := hx1
      obtain ⟨b₂, _, h2⟩ := hx2
      exact hne (Prod.mk.inj h2).1.symm
  have hprod_inj : ∀ S₁ S₂ : Finset ℕ, S₁ ⊆ P → S₂ ⊆ P → (∏ p ∈ S₁, p) = (∏ p ∈ S₂, p) → S₁ = S₂ := by
    intro S₁ S₂ hS₁ hS₂ heq
    ext p
    have hpr : ∀ S : Finset ℕ, S ⊆ P → ∀ q, q.Prime → (q ∣ ∏ r ∈ S, r ↔ q ∈ S) := by
      intro S hS q hq
      constructor
      · intro hdvd
        obtain ⟨r, hrS, hqr⟩ := AlpogeAquilaHingeAux.prime_dvd_finset_prod hq S hdvd
        have hrpr := Nat.prime_of_mem_primeFactors (hS hrS)
        have : q = r := (Nat.prime_dvd_prime_iff_eq hq hrpr).mp hqr
        exact this ▸ hrS
      · intro hqS; exact Finset.dvd_prod_of_mem _ hqS
    constructor
    · intro hp1
      have hqp := Nat.prime_of_mem_primeFactors (hS₁ hp1)
      have hdvd : p ∣ ∏ r ∈ S₂, r := heq ▸ Finset.dvd_prod_of_mem _ hp1
      exact (hpr S₂ hS₂ p hqp).mp hdvd
    · intro hp2
      have hqp := Nat.prime_of_mem_primeFactors (hS₂ hp2)
      have hdvd : p ∣ ∏ r ∈ S₁, r := heq.symm ▸ Finset.dvd_prod_of_mem _ hp2
      exact (hpr S₁ hS₁ p hqp).mp hdvd
  have hinj : Set.InjOn (fun ab : Finset ℕ × Finset ℕ => (∏ p ∈ ab.1, p, ∏ p ∈ ab.2, p)) T := by
    intro ab₁ h1 ab₂ h2 heq
    obtain ⟨hP1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨hA1, hB1⟩ := Finset.mem_product.mp hP1
    obtain ⟨hP2, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    obtain ⟨hA2, hB2⟩ := Finset.mem_product.mp hP2
    have hA : ab₁.1 = ab₂.1 := hprod_inj _ _ (Finset.mem_powerset.mp hA1)
      (Finset.mem_powerset.mp hA2) (Prod.mk.inj heq).1
    have hB : ab₁.2 = ab₂.2 := hprod_inj _ _ (Finset.mem_powerset.mp hB1)
      (Finset.mem_powerset.mp hB2) (Prod.mk.inj heq).2
    exact Prod.ext hA hB
  have hmaps : Set.MapsTo (fun ab : Finset ℕ × Finset ℕ => (∏ p ∈ ab.1, p, ∏ p ∈ ab.2, p)) T Q := by
    intro ab hab
    obtain ⟨hPab, hdisj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hab)
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hPab
    rw [Finset.mem_coe]
    have hA' := Finset.mem_powerset.mp hA
    have hB' := Finset.mem_powerset.mp hB
    have hAB_sub : ab.1 ∪ ab.2 ⊆ P := Finset.union_subset hA' hB'
    have hprod_dvd : (∏ p ∈ ab.1, p) * (∏ p ∈ ab.2, p) ∣ n := by
      rw [← Finset.prod_union hdisj]
      exact (Finset.prod_dvd_prod_of_subset _ _ _ hAB_sub).trans (Nat.prod_primeFactors_dvd n)
    have hd1_dvd : (∏ p ∈ ab.1, p) ∣ n := dvd_trans (dvd_mul_right _ _) hprod_dvd
    have hd1_pos : 0 < ∏ p ∈ ab.1, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hA' hp)).pos
    have hd2_dvd : (∏ p ∈ ab.2, p) ∣ (n / ∏ p ∈ ab.1, p) := by
      obtain ⟨c, hc⟩ := hprod_dvd
      refine ⟨c, ?_⟩
      have heq : n = (∏ p ∈ ab.1, p) * ((∏ p ∈ ab.2, p) * c) := by linarith
      rw [heq, Nat.mul_div_cancel_left _ hd1_pos]
    have hdiv_ne : n / ∏ p ∈ ab.1, p ≠ 0 := by
      have hle : ∏ p ∈ ab.1, p ≤ n := Nat.le_of_dvd (by omega) hd1_dvd
      exact (Nat.div_pos hle hd1_pos).ne'
    exact Finset.mem_biUnion.mpr ⟨∏ p ∈ ab.1, p, Nat.mem_divisors.mpr ⟨hd1_dvd, by omega⟩,
      Finset.mem_map.mpr ⟨∏ p ∈ ab.2, p, Nat.mem_divisors.mpr ⟨hd2_dvd, hdiv_ne⟩, rfl⟩⟩
  have hle_nat : 3 ^ P.card ≤ ∑ d₁ ∈ n.divisors, (n / d₁).divisors.card := by
    rw [← hT_card, ← hQ_card]
    exact Finset.card_le_card_of_injOn _ hmaps hinj
  exact_mod_cast hle_nat

/-- Elementary bound `∑_{n=1}^M (1/n) ≤ log M + 1` for `M ≥ 1`. -/
lemma harmonic_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih (by omega)
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        have heq : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one]; field_simp; ring
        linarith
      linarith

/-- Elementary sum bound: `∑_{b=1}^M radProd w b ≤ M * (log M + 1)^2` whenever `0 ≤ w p ≤ 11/5`. -/
lemma sum_radProd_Icc_le {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {M : ℕ} (hM : 1 ≤ M) :
    ∑ b ∈ Finset.Icc 1 M, radProd w b ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 2 := by
  classical
  have h1 : ∑ b ∈ Finset.Icc 1 M, radProd w b ≤
      ∑ b ∈ Finset.Icc 1 M, ∑ d₁ ∈ b.divisors, ((b / d₁).divisors.card : ℝ) := by
    refine Finset.sum_le_sum fun b hb => ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    calc radProd w b ≤ (11 / 5 : ℝ) ^ b.primeFactors.card := radProd_le_pow_card hw0 hwB b
      _ ≤ (3 : ℝ) ^ b.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ ∑ d₁ ∈ b.divisors, ((b / d₁).divisors.card : ℝ) := three_pow_omega_le_tau3 b hb1
  -- Swap sum: ∑_{b=1}^M ∑_{d₁ ∣ b} ∑_{d₂ ∣ b/d₁} 1 = ∑_{d₁=1}^M ∑_{d₂=1}^{M/d₁} ⌊M/(d₁ d₂)⌋
  have h2 : ∑ b ∈ Finset.Icc 1 M, ∑ d₁ ∈ b.divisors, ((b / d₁).divisors.card : ℝ) ≤
      (M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ^ 2 := by
    have hcount : ∀ b ∈ Finset.Icc 1 M,
        ∑ d₁ ∈ b.divisors, ((b / d₁).divisors.card : ℝ) =
        ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
          if d₁ * d₂ ∣ b then (1 : ℝ) else 0 := by
      intro b hb
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hbM : b ≤ M := (Finset.mem_Icc.mp hb).2
      have hf : (Finset.Icc 1 M).filter (fun d₁ => d₁ ∣ b) = b.divisors := by
        ext d₁; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hbM⟩, hd⟩
      have hstep : ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (if d₁ * d₂ ∣ b then (1 : ℝ) else 0) =
          ∑ d₁ ∈ (Finset.Icc 1 M).filter (fun d₁ => d₁ ∣ b),
            ∑ d₂ ∈ Finset.Icc 1 M, (if d₁ * d₂ ∣ b then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        split_ifs with hd1
        · rfl
        · apply Finset.sum_eq_zero; intro d₂ _
          rw [ite_eq_right_iff]; intro hmul; exact absurd (dvd_trans (dvd_mul_right d₁ d₂) hmul) hd1
      rw [hstep, hf]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      obtain ⟨hd1_dvd, _⟩ := Nat.mem_divisors.mp hd₁
      have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd1_dvd (by omega)
      have hdiv_pos : 0 < b / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd1_dvd) hd1_pos
      have hf2 : (Finset.Icc 1 M).filter (fun d₂ => d₁ * d₂ ∣ b) = (b / d₁).divisors := by
        ext d₂; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        have heq_dvd : d₁ * d₂ ∣ b ↔ d₂ ∣ b / d₁ := by
          obtain ⟨q, hq⟩ := hd1_dvd
          rw [hq, Nat.mul_div_cancel_left _ hd1_pos]
          exact mul_dvd_mul_iff_left hd1_pos.ne'
        rw [heq_dvd]
        constructor
        · rintro ⟨_, hd2⟩; exact ⟨hd2, hdiv_pos.ne'⟩
        · rintro ⟨hd2, _⟩
          have hle1 : d₂ ≤ b / d₁ := Nat.le_of_dvd hdiv_pos hd2
          have hle2 : b / d₁ ≤ M := (Nat.div_le_self b d₁).trans hbM
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd2 hdiv_pos, hle1.trans hle2⟩, hd2⟩
      rw [← Finset.sum_filter, hf2, Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ∑ b ∈ Finset.Icc 1 M, ∑ d₁ ∈ b.divisors, ((b / d₁).divisors.card : ℝ)
        = ∑ b ∈ Finset.Icc 1 M, ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
            if d₁ * d₂ ∣ b then (1 : ℝ) else 0 := Finset.sum_congr rfl hcount
      _ = ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
            ∑ b ∈ Finset.Icc 1 M, if d₁ * d₂ ∣ b then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ ≤ ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (M : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
          have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
          have hm_pos : 0 < d₁ * d₂ := Nat.mul_pos hd1_pos hd2_pos
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hsub : (Finset.Icc 1 M).filter (fun b => d₁ * d₂ ∣ b) ⊆
              (Finset.Icc 1 (M / (d₁ * d₂))).image (fun q => (d₁ * d₂) * q) := by
            intro b hb
            obtain ⟨hbI, q, rfl⟩ := Finset.mem_filter.mp hb
            obtain ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hbI
            have hq1 : 1 ≤ q := by by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; omega
            have hqM : q ≤ M / (d₁ * d₂) := (Nat.le_div_iff_mul_le hm_pos).mpr (by linarith)
            exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqM⟩, rfl⟩
          have hcard : ((Finset.Icc 1 M).filter (fun b => d₁ * d₂ ∣ b)).card ≤ M / (d₁ * d₂) :=
            (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have hdiv_le : ((M / (d₁ * d₂) : ℕ) : ℝ) ≤ (M : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have : (M / (d₁ * d₂)) * (d₁ * d₂) ≤ M := Nat.div_mul_le_self M (d₁ * d₂)
            exact_mod_cast this
          have hcardR : (((Finset.Icc 1 M).filter (fun b => d₁ * d₂ ∣ b)).card : ℝ) ≤
              ((M / (d₁ * d₂) : ℕ) : ℝ) := by exact_mod_cast hcard
          exact hcardR.trans hdiv_le
      _ = (M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by ring
  have h3 := harmonic_le_log_add_one hM
  have h3_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ b ∈ Finset.Icc 1 M, radProd w b
      ≤ (M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ^ 2 := h1.trans h2
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3_nn h3 2) (Nat.cast_nonneg M)

/-- Unified Euler-product upper bound: for `0 ≤ α ≤ 1/4` and `α * log Y ≤ 20`,
`∑_{a ≤ X, P⁺(a) ≤ Y} radProd w a * oddEuler a * a^α / a ≤ C_eul * exp(∑_{p ≤ Y} w p / p)`. -/
lemma sum_radProd_oddEuler_rpow_div_le {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {X Y : ℕ} (hX : 1 ≤ X) (hY : 2 ≤ Y) {α : ℝ} (hα0 : 0 ≤ α) (hα4 : α ≤ 1 / 4)
    (hαY : α * Real.log (Y : ℝ) ≤ 20) :
    ∑ a ∈ (Finset.Icc 1 X).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ≤ Y),
      radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ) ≤
      225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
        Real.exp (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, w p / (p : ℝ)) := by
  classical
  let PY : Finset ℕ := (Finset.Icc 1 Y).filter Nat.Prime
  let S : Finset ℕ := (Finset.Icc 1 X).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ≤ Y)
  set K : ℕ := Nat.log 2 X + 1
  -- Multiplicative function f(a) = radProd w a * oddEuler a * a^(α - 1)
  let f : ℕ → ℝ := fun a => radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)
  have hf_nn : ∀ a, 0 ≤ f a := fun a => by
    dsimp only [f]
    exact div_nonneg (mul_nonneg (mul_nonneg (radProd_nonneg hw0 a) (AlpogeAquilaHingeAux.oddEuler_pos a).le)
      (Real.rpow_nonneg (Nat.cast_nonneg a) α)) (Nat.cast_nonneg a)
  have hf_one : f 1 = 1 := by
    simp [f, radProd_one, AlpogeAquilaHingeAux.oddEuler]
  have hf_mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b ha hb hcop
    simp only [f]
    rw [radProd_mul_of_coprime w ha hb hcop]
    have hoe_mul : AlpogeAquilaHingeAux.oddEuler (a * b) =
        AlpogeAquilaHingeAux.oddEuler a * AlpogeAquilaHingeAux.oddEuler b := by
      unfold AlpogeAquilaHingeAux.oddEuler
      rw [Nat.primeFactors_mul ha hb, Finset.filter_union,
        Finset.prod_union (Finset.disjoint_filter_filter hcop.disjoint_primeFactors)]
    rw [hoe_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  -- Factor every a ∈ S as ∏_{p ∈ PY} p^(a.factorization p) with exponent ≤ K
  let localSum : ℕ → ℝ := fun p => 1 + ∑ k ∈ Finset.Icc 1 K, f (p ^ k)
  have hprod_expand :
      ∏ p ∈ PY, localSum p =
        ∑ e ∈ Fintype.piFinset (fun _ : PY => Finset.range (K + 1)),
          ∏ p : PY, (if e p = 0 then (1 : ℝ) else f (p.1 ^ (e p))) := by
    have hloc : ∀ p ∈ PY, localSum p =
        ∑ k ∈ Finset.range (K + 1), (if k = 0 then (1 : ℝ) else f (p ^ k)) := by
      intro p _
      have hr : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0 : 0 ∉ Finset.Icc 1 K := by simp
      rw [hr, Finset.sum_insert h0]
      simp only [ite_true]
      dsimp only [localSum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk1]
    calc ∏ p ∈ PY, localSum p
        = ∏ p : PY, ∑ k ∈ Finset.range (K + 1), (if k = 0 then (1 : ℝ) else f (p.1 ^ k)) := by
          rw [← Finset.prod_coe_sort PY localSum]
          refine Finset.prod_congr rfl fun p _ => hloc p.1 p.2
      _ = ∑ e ∈ Fintype.piFinset (fun _ : PY => Finset.range (K + 1)),
            ∏ p : PY, (if e p = 0 then (1 : ℝ) else f (p.1 ^ (e p))) := by
          exact Finset.prod_univ_sum (t := fun _ : PY => Finset.range (K + 1))
            (f := fun (p : PY) (k : ℕ) => if k = 0 then (1 : ℝ) else f (p.1 ^ k))
  -- Inject S into the piFinset via a ↦ (fun p : PY => a.factorization p.1)
  have hsum_le_prod : ∑ a ∈ S, f a ≤ ∏ p ∈ PY, localSum p := by
    rw [hprod_expand]
    let emb : ℕ → (PY → ℕ) := fun a p => a.factorization p.1
    have hmaps : ∀ a ∈ S, emb a ∈ Fintype.piFinset (fun _ : PY => Finset.range (K + 1)) := by
      intro a ha
      rw [Fintype.mem_piFinset]
      intro p
      rw [Finset.mem_range]
      obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha1, haX⟩ := Finset.mem_Icc.mp haI
      have hpr : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
      have hpow_le : 2 ^ (a.factorization p.1) ≤ X :=
        (Nat.pow_le_pow_left hpr.two_le _).trans
          ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p.1)).trans haX)
      have hle_log : a.factorization p.1 ≤ Nat.log 2 X :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow_le
      have hKdef : K = Nat.log 2 X + 1 := rfl
      dsimp only [emb]
      omega
    have hval : ∀ a ∈ S, f a = ∏ p : PY, (if emb a p = 0 then (1 : ℝ) else f (p.1 ^ (emb a p))) := by
      intro a ha
      obtain ⟨haI, haY⟩ := Finset.mem_filter.mp ha
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp haI).1; omega
      have hsub : a.primeFactors ⊆ PY := by
        intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, haY p hp⟩,
            Nat.prime_of_mem_primeFactors hp⟩
      -- By induction on Finset, f (∏ p ∈ t, p^(a.factorization p)) = ∏ p ∈ t, f (p^(a.factorization p))
      have hf_prod : ∀ t : Finset ℕ, t ⊆ a.primeFactors →
          f (∏ p ∈ t, p ^ (a.factorization p)) = ∏ p ∈ t, f (p ^ (a.factorization p)) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp [hf_one]
        | insert q s hqs ih =>
          intro hsub'
          rw [Finset.prod_insert hqs, Finset.prod_insert hqs]
          have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors (hsub' (Finset.mem_insert_self q s))
          have hs_sub : s ⊆ a.primeFactors := fun x hx => hsub' (Finset.mem_insert_of_mem hx)
          have hq0 : q ^ (a.factorization q) ≠ 0 := pow_ne_zero _ hq_pr.ne_zero
          have hs0 : (∏ p ∈ s, p ^ (a.factorization p)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).ne_zero
          have hcop : Nat.Coprime (q ^ (a.factorization q)) (∏ p ∈ s, p ^ (a.factorization p)) := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hp_pr := Nat.prime_of_mem_primeFactors (hs_sub hp)
            have hne : q ≠ p := fun heq => hqs (heq ▸ hp)
            exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow _ _
          rw [hf_mul hq0 hs0 hcop, ih hs_sub]
      have hfac_eq : a = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
        have h1 : a.factorization.prod (fun p k => p ^ k) = a :=
          Nat.prod_factorization_pow_eq_self ha0
        rw [Finsupp.prod, Nat.support_factorization] at h1
        exact h1.symm
      calc f a = f (∏ p ∈ a.primeFactors, p ^ (a.factorization p)) := by rw [← hfac_eq]
        _ = ∏ p ∈ a.primeFactors, f (p ^ (a.factorization p)) := hf_prod a.primeFactors subset_rfl
        _ = ∏ p ∈ PY, (if a.factorization p = 0 then (1 : ℝ) else f (p ^ (a.factorization p))) := by
            symm
            rw [← Finset.prod_subset hsub]
            · refine Finset.prod_congr rfl fun p hp => ?_
              have hne : a.factorization p ≠ 0 := by
                have hd := (Nat.mem_primeFactors.mp hp).2.1
                exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) ha0 hd).ne'
              rw [if_neg hne]
            · intro p hpPY hpnot
              have h0 : a.factorization p = 0 := by
                by_contra hne
                exact hpnot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hpPY).2,
                  Nat.dvd_of_factorization_pos hne, ha0⟩)
              rw [if_pos h0]
        _ = ∏ p : PY, (if emb a p = 0 then (1 : ℝ) else f (p.1 ^ (emb a p))) :=
            (Finset.prod_coe_sort PY _).symm
    have hinj : Set.InjOn emb S := by
      intro a₁ h1 a₂ h2 heq
      have ha1 : a₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1; omega
      have ha2 : a₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hY1 := (Finset.mem_filter.mp h1).2
      have hY2 := (Finset.mem_filter.mp h2).2
      apply Nat.eq_of_factorization_eq ha1 ha2
      intro p
      by_cases hpPY : p ∈ PY
      · exact congr_fun heq ⟨p, hpPY⟩
      · have hz1 : a₁.factorization p = 0 := by
          by_contra hne
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h =>
            Nat.support_factorization a₁ ▸ h)
          have hmem : p ∈ a₁.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hpPY (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hY1 p hmem⟩, hpr⟩)
        have hz2 : a₂.factorization p = 0 := by
          by_contra hne
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h =>
            Nat.support_factorization a₂ ▸ h)
          have hmem : p ∈ a₂.primeFactors := by rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hpPY (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hY2 p hmem⟩, hpr⟩)
        rw [hz1, hz2]
    calc ∑ a ∈ S, f a
        = ∑ a ∈ S, ∏ p : PY, (if emb a p = 0 then (1 : ℝ) else f (p.1 ^ (emb a p))) :=
          Finset.sum_congr rfl hval
      _ = ∑ e ∈ S.image emb, ∏ p : PY, (if e p = 0 then (1 : ℝ) else f (p.1 ^ (e p))) := by
          rw [Finset.sum_image (fun a₁ h1 a₂ h2 he => hinj h1 h2 he)]
      _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : PY => Finset.range (K + 1)),
            ∏ p : PY, (if e p = 0 then (1 : ℝ) else f (p.1 ^ (e p))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro e he
            obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp he
            exact hmaps a haS
          · intro e _ _
            refine Finset.prod_nonneg fun p _ => ?_
            split_ifs
            · exact zero_le_one
            · exact hf_nn _
  -- Now bound localSum p for p ∈ PY!
  have hlocal_eq : ∀ p ∈ PY, ∀ k : ℕ, 1 ≤ k →
      f (p ^ k) = w p * AlpogeAquilaHingeAux.oddEuler p * ((p : ℝ) ^ α / (p : ℝ)) ^ k := by
    intro p hp k hk
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    simp only [f]
    rw [radProd_prime_pow hpr hk]
    have hoe : AlpogeAquilaHingeAux.oddEuler (p ^ k) = AlpogeAquilaHingeAux.oddEuler p := by
      unfold AlpogeAquilaHingeAux.oddEuler
      rw [Nat.primeFactors_pow p (by omega)]
    rw [hoe, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k,
      ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm (k : ℝ) α,
      Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Real.rpow_natCast, div_pow]
    ring
  have hlocal_geom : ∀ p ∈ PY,
      localSum p ≤ 1 + w p * AlpogeAquilaHingeAux.oddEuler p *
        (((p : ℝ) ^ α / (p : ℝ)) / (1 - (p : ℝ) ^ α / (p : ℝ))) := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set r : ℝ := (p : ℝ) ^ α / (p : ℝ)
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt : r < 1 := by
      have h1 : (p : ℝ) ^ α ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hα4
      have h2 : (p : ℝ) ^ (1 / 4 : ℝ) < (p : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      exact (div_lt_one (by linarith)).mpr (lt_of_le_of_lt h1 h2)
    have hsum_r : ∑ k ∈ Finset.Icc 1 K, r ^ k ≤ r / (1 - r) := by
      have hIcc : ∑ k ∈ Finset.Icc 1 K, r ^ k = r * ∑ j ∈ Finset.range K, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hk; omega
        · intro k₁ h1 k₂ h2 heq
          dsimp only at heq
          have h1' := Finset.mem_Icc.mp (Finset.mem_coe.mp h1)
          have h2' := Finset.mem_Icc.mp (Finset.mem_coe.mp h2)
          omega
        · intro j hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp (Finset.mem_coe.mp hj); omega⟩, by dsimp only; omega⟩
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [← pow_succ', Nat.sub_add_cancel hk1]
      rw [hIcc, geom_sum_eq hr_lt.ne]
      have hfrac : (r ^ K - 1) / (r - 1) ≤ 1 / (1 - r) := by
        rw [show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by rw [← neg_div_neg_eq]; ring_nf]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (by linarith)
      calc r * ((r ^ K - 1) / (r - 1)) ≤ r * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hfrac hr_nn
        _ = r / (1 - r) := by ring
    dsimp only [localSum]
    have heq : ∑ k ∈ Finset.Icc 1 K, f (p ^ k) =
        w p * AlpogeAquilaHingeAux.oddEuler p * ∑ k ∈ Finset.Icc 1 K, r ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => hlocal_eq p hp k (Finset.mem_Icc.mp hk).1
    rw [heq]
    have hcoeff : 0 ≤ w p * AlpogeAquilaHingeAux.oddEuler p :=
      mul_nonneg (hw0 p) (AlpogeAquilaHingeAux.oddEuler_pos p).le
    linarith [mul_le_mul_of_nonneg_left hsum_r hcoeff]
  -- Split PY into p ≤ 3 and p ≥ 5!
  have hPY_split : ∏ p ∈ PY, localSum p =
      (∏ p ∈ PY.filter (fun p : ℕ => p ≤ 3), localSum p) *
      (∏ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), localSum p) := by
    have hunion : PY = PY.filter (fun p : ℕ => p ≤ 3) ∪ PY.filter (fun p : ℕ => 5 ≤ p) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hpr (by decide)
        by_cases h3 : p ≤ 3
        · exact Or.inl ⟨hp, h3⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (PY.filter (fun p : ℕ => p ≤ 3)) (PY.filter (fun p : ℕ => 5 ≤ p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  -- Small primes p ∈ {2, 3}: each localSum p ≤ 15, at most 2 primes, so prod ≤ 225!
  have hsmall_prod : ∏ p ∈ PY.filter (fun p : ℕ => p ≤ 3), localSum p ≤ 225 := by
    have hsub : PY.filter (fun p : ℕ => p ≤ 3) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpPY, hp3⟩ := Finset.mem_filter.mp hp
      have hp2 := (Finset.mem_filter.mp hpPY).2.two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hterm15 : ∀ p ∈ PY.filter (fun p : ℕ => p ≤ 3), localSum p ≤ 15 := by
      intro p hp
      obtain ⟨hpPY, _⟩ := Finset.mem_filter.mp hp
      have hpr := (Finset.mem_filter.mp hpPY).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      set r : ℝ := (p : ℝ) ^ α / (p : ℝ)
      have hr_le : r ≤ 3 / 4 := by
        have h1 : (p : ℝ) ^ α ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hα4
        have hpow4 : ((p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ)) ^ 4 = 1 / (p : ℝ) ^ 3 := by
          rw [div_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)) 4,
            ← Real.rpow_mul (by linarith)]
          norm_num
          field_simp [(by linarith : (p : ℝ) ≠ 0)]
        have hlt4 : ((p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ)) ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := by
          rw [hpow4]
          have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp2 3
            linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
          have : 1 / (p : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hp3
          linarith [show (1 / 8 : ℝ) ≤ (3 / 4 : ℝ) ^ 4 by norm_num]
        have hfrac_le : (p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ) ≤ 3 / 4 := by
          by_contra hgt; push Not at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
          linarith
        exact (div_le_div_of_nonneg_right h1 (by linarith)).trans hfrac_le
      have hr_ratio : r / (1 - r) ≤ 3 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hoe_le : AlpogeAquilaHingeAux.oddEuler p ≤ 2 := by
        unfold AlpogeAquilaHingeAux.oddEuler
        rw [hpr.primeFactors]
        by_cases h2 : 2 < p
        · have hf : ({p} : Finset ℕ).filter (fun q => 2 < q) = {p} := by simp [h2]
          rw [hf, Finset.prod_singleton]
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          rw [div_le_iff₀ (by linarith)]; linarith
        · have hf : ({p} : Finset ℕ).filter (fun q => 2 < q) = ∅ := by
            ext q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hgt⟩; exact h2 hgt
          rw [hf, Finset.prod_empty]; norm_num
      have hloc := hlocal_geom p hpPY
      have hw1 := hwB p
      have hw0' := hw0 p
      have hoe0 := (AlpogeAquilaHingeAux.oddEuler_pos p).le
      have hmul1 : w p * AlpogeAquilaHingeAux.oddEuler p ≤ 22 / 5 := by nlinarith only [hw1, hw0', hoe_le, hoe0]
      have hrr_nn : 0 ≤ r / (1 - r) := div_nonneg (by positivity) (by linarith)
      have hmul2 : w p * AlpogeAquilaHingeAux.oddEuler p * (r / (1 - r)) ≤ (22 / 5) * 3 :=
        mul_le_mul hmul1 hr_ratio hrr_nn (by norm_num)
      linarith only [hloc, hmul2]
    calc ∏ p ∈ PY.filter (fun p : ℕ => p ≤ 3), localSum p
        ≤ ∏ _p ∈ PY.filter (fun p : ℕ => p ≤ 3), (15 : ℝ) :=
          prod_le_prod_of_nonneg (fun p _ =>
            (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hf_nn (p ^ k))))
            hterm15
      _ = (15 : ℝ) ^ (PY.filter (fun p : ℕ => p ≤ 3)).card := by simp
      _ ≤ (15 : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hsub).trans (by decide))
      _ = 225 := by norm_num
  -- Large primes p ≥ 5: bound localSum p ≤ exp(w p / p + error(p))!
  have hlarge_term : ∀ p ∈ PY.filter (fun p : ℕ => 5 ≤ p),
      localSum p ≤ Real.exp (w p / (p : ℝ) +
        (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
        (10 * Real.exp 40 + 10) * (1 / ((p : ℝ) - 1) ^ 2)) := by
    intro p hp
    obtain ⟨hpPY, hp5⟩ := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hpPY).2
    have hpY : p ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPY).1).2
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    set r : ℝ := (p : ℝ) ^ α / (p : ℝ)
    -- Bound p^α ≤ exp 20 and p^α - 1 ≤ exp 20 * (α * log p)
    have hαlogp : α * Real.log (p : ℝ) ≤ 20 := by
      have hlogpY : Real.log (p : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hpY)
      exact (mul_le_mul_of_nonneg_left hlogpY hα0).trans hαY
    have hpα_eq : (p : ℝ) ^ α = Real.exp (α * Real.log (p : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    have hpα_le : (p : ℝ) ^ α ≤ Real.exp 20 := by
      rw [hpα_eq]; exact Real.exp_le_exp.mpr hαlogp
    have hpα_sub : (p : ℝ) ^ α - 1 ≤ Real.exp 20 * (α * Real.log (p : ℝ)) := by
      rw [hpα_eq]
      -- exp u - 1 ≤ u * exp u for u ≥ 0 (since 1 - exp(-u) ≤ u, multiply by exp u!)
      set u : ℝ := α * Real.log (p : ℝ)
      have hu0 : 0 ≤ u := mul_nonneg hα0 (Real.log_nonneg (by linarith))
      have h1 : 1 - Real.exp (-u) ≤ u := by
        have := Real.add_one_le_exp (-u); linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      have hexp : Real.exp u ≤ Real.exp 20 := Real.exp_le_exp.mpr hαlogp
      nlinarith [hu0, hexp]
    -- Bound r ≤ 1/2 for p ≥ 5 since p^(1/4)/p = p^(-3/4) ≤ 5^(-3/4) < 1/2 (as 2^4 = 16 < 125 = 5^3)!
    have hr_half : r ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ α ≤ (p : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hα4
      have hpow4 : ((p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ)) ^ 4 = 1 / (p : ℝ) ^ 3 := by
        rw [div_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by linarith)]
        norm_num
        field_simp [(by linarith : (p : ℝ) ≠ 0)]
      have hlt4 : ((p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
        rw [hpow4]
        have hp3 : (125 : ℝ) ≤ (p : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hp5R 3
          linarith [show (5 : ℝ) ^ 3 = 125 by norm_num]
        have : 1 / (p : ℝ) ^ 3 ≤ 1 / 125 := one_div_le_one_div_of_le (by norm_num) hp3
        linarith [show (1 / 125 : ℝ) ≤ (1 / 2 : ℝ) ^ 4 by norm_num]
      have hfrac_le : (p : ℝ) ^ (1 / 4 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
        linarith
      exact (div_le_div_of_nonneg_right h1 (by linarith)).trans hfrac_le
    -- oddEuler p = (p - 1)/(p - 2) = 1 + 1/(p - 2) ≤ 4/3 ≤ 2
    have hoe_eq : AlpogeAquilaHingeAux.oddEuler p = 1 + 1 / ((p : ℝ) - 2) := by
      unfold AlpogeAquilaHingeAux.oddEuler
      rw [hpr.primeFactors]
      have hf : ({p} : Finset ℕ).filter (fun q => 2 < q) = {p} := by simp; omega
      rw [hf, Finset.prod_singleton]
      field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring
    have hoe_le2 : AlpogeAquilaHingeAux.oddEuler p ≤ 2 := by
      rw [hoe_eq]
      have : 1 / ((p : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    -- Now split r / (1 - r) = r + r^2 / (1 - r) ≤ r + 2 * r^2
    have hr_split : r / (1 - r) ≤ r + 2 * r ^ 2 := by
      have heq : r / (1 - r) - r = r ^ 2 / (1 - r) := by
        field_simp [(by linarith : 1 - r ≠ 0)]; ring
      have hle : r ^ 2 / (1 - r) ≤ 2 * r ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg r]
      linarith
    -- Bound oddEuler p * r = (1 + 1/(p-2)) * (1/p + (p^α - 1)/p)
    --   = 1/p + (p^α - 1)/p + 1/(p(p-2)) + (p^α - 1)/(p(p-2))
    --   ≤ 1/p + 2 * (p^α - 1)/p + 2 / (p - 1)^2
    have hoe_r : AlpogeAquilaHingeAux.oddEuler p * r ≤
        1 / (p : ℝ) + 2 * ((p : ℝ) ^ α - 1) / (p : ℝ) + 2 / ((p : ℝ) - 1) ^ 2 := by
      rw [hoe_eq]
      have hr_eq : r = 1 / (p : ℝ) + ((p : ℝ) ^ α - 1) / (p : ℝ) := by
        simp only [r]; ring
      rw [hr_eq]
      have h1 : (1 / ((p : ℝ) - 2)) * (1 / (p : ℝ)) ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
        rw [one_div_mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
      have h2 : (1 / ((p : ℝ) - 2)) * (((p : ℝ) ^ α - 1) / (p : ℝ)) ≤ ((p : ℝ) ^ α - 1) / (p : ℝ) := by
        have hnn : 0 ≤ ((p : ℝ) ^ α - 1) / (p : ℝ) := by
          apply div_nonneg _ (by linarith)
          have : 1 ≤ (p : ℝ) ^ α := Real.one_le_rpow (by linarith) hα0
          linarith
        have hinv : 1 / ((p : ℝ) - 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        simpa using mul_le_mul_of_nonneg_right hinv hnn
      have hexp_eq : (1 + 1 / ((p : ℝ) - 2)) * (1 / (p : ℝ) + ((p : ℝ) ^ α - 1) / (p : ℝ)) =
          1 / (p : ℝ) + ((p : ℝ) ^ α - 1) / (p : ℝ) +
          (1 / ((p : ℝ) - 2)) * (1 / (p : ℝ)) +
          (1 / ((p : ℝ) - 2)) * (((p : ℝ) ^ α - 1) / (p : ℝ)) := by ring
      have h2eq : 2 * ((p : ℝ) ^ α - 1) / (p : ℝ) =
          ((p : ℝ) ^ α - 1) / (p : ℝ) + ((p : ℝ) ^ α - 1) / (p : ℝ) := by ring
      linarith only [hexp_eq, h1, h2, h2eq]
    have hr_sq : r ^ 2 ≤ Real.exp 40 / ((p : ℝ) - 1) ^ 2 := by
      have h1 : r ≤ Real.exp 20 / ((p : ℝ) - 1) := by
        calc r = (p : ℝ) ^ α / (p : ℝ) := rfl
          _ ≤ Real.exp 20 / ((p : ℝ) - 1) :=
              div_le_div₀ (Real.exp_pos 20).le hpα_le (by linarith) (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow (Real.exp 20), ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 20 = 40 by norm_num] at hsq
      exact hsq
    have hloc := hlocal_geom p hpPY
    have hw0' := hw0 p
    have hw1 := hwB p
    have hstep : w p * AlpogeAquilaHingeAux.oddEuler p * (r / (1 - r)) ≤
        w p / (p : ℝ) + (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
        (10 * Real.exp 40 + 10) * (1 / ((p : ℝ) - 1) ^ 2) := by
      have hA : w p * AlpogeAquilaHingeAux.oddEuler p * (r / (1 - r)) ≤
          w p * (AlpogeAquilaHingeAux.oddEuler p * r) +
          w p * AlpogeAquilaHingeAux.oddEuler p * (2 * r ^ 2) := by
        have hnn : 0 ≤ w p * AlpogeAquilaHingeAux.oddEuler p :=
          mul_nonneg hw0' (AlpogeAquilaHingeAux.oddEuler_pos p).le
        have hmul := mul_le_mul_of_nonneg_left hr_split hnn
        have heq : w p * AlpogeAquilaHingeAux.oddEuler p * (r + 2 * r ^ 2) =
            w p * (AlpogeAquilaHingeAux.oddEuler p * r) +
            w p * AlpogeAquilaHingeAux.oddEuler p * (2 * r ^ 2) := by ring
        linarith only [hmul, heq]
      have hB : w p * (AlpogeAquilaHingeAux.oddEuler p * r) ≤
          w p / (p : ℝ) + (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
          10 * (1 / ((p : ℝ) - 1) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hoe_r hw0'
        have ht1 : w p * (2 * ((p : ℝ) ^ α - 1) / (p : ℝ)) ≤
            (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) := by
          have hnn_p : 0 ≤ 2 * ((p : ℝ) ^ α - 1) / (p : ℝ) := by
            apply div_nonneg _ (by linarith)
            linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (p : ℝ)) hα0]
          calc w p * (2 * ((p : ℝ) ^ α - 1) / (p : ℝ))
              ≤ (11 / 5 : ℝ) * (2 * (Real.exp 20 * (α * Real.log (p : ℝ))) / (p : ℝ)) := by
                apply mul_le_mul hw1 _ hnn_p (by norm_num)
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpα_sub (by norm_num)) (by linarith)
            _ = (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        have ht2 : w p * (2 / ((p : ℝ) - 1) ^ 2) ≤ 10 * (1 / ((p : ℝ) - 1) ^ 2) := by
          have hinv_nn : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          calc w p * (2 / ((p : ℝ) - 1) ^ 2) = (2 * w p) * (1 / ((p : ℝ) - 1) ^ 2) := by ring
            _ ≤ 10 * (1 / ((p : ℝ) - 1) ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [hw1]) hinv_nn
        have heqB : w p * (1 / (p : ℝ) + 2 * ((p : ℝ) ^ α - 1) / (p : ℝ) + 2 / ((p : ℝ) - 1) ^ 2) =
            w p / (p : ℝ) + w p * (2 * ((p : ℝ) ^ α - 1) / (p : ℝ)) + w p * (2 / ((p : ℝ) - 1) ^ 2) := by ring
        linarith only [hmul, heqB, ht1, ht2]
      have hC : w p * AlpogeAquilaHingeAux.oddEuler p * (2 * r ^ 2) ≤
          (10 * Real.exp 40) * (1 / ((p : ℝ) - 1) ^ 2) := by
        have h1 : w p * AlpogeAquilaHingeAux.oddEuler p ≤ 22 / 5 := by
          have hoe0 := (AlpogeAquilaHingeAux.oddEuler_pos p).le
          exact (mul_le_mul hw1 hoe_le2 hoe0 (by norm_num)).trans_eq (by norm_num)
        have hnn_e : 0 ≤ Real.exp 40 * (1 / ((p : ℝ) - 1) ^ 2) := by positivity
        calc w p * AlpogeAquilaHingeAux.oddEuler p * (2 * r ^ 2)
            ≤ (22 / 5 : ℝ) * (2 * (Real.exp 40 / ((p : ℝ) - 1) ^ 2)) :=
              mul_le_mul h1 (mul_le_mul_of_nonneg_left hr_sq (by norm_num)) (by positivity) (by norm_num)
          _ = (44 / 5 : ℝ) * (Real.exp 40 * (1 / ((p : ℝ) - 1) ^ 2)) := by ring
          _ ≤ 10 * (Real.exp 40 * (1 / ((p : ℝ) - 1) ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) hnn_e
          _ = (10 * Real.exp 40) * (1 / ((p : ℝ) - 1) ^ 2) := by ring
      linarith only [hA, hB, hC]
    have hexp_bd := Real.add_one_le_exp
      (w p / (p : ℝ) + (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
        (10 * Real.exp 40 + 10) * (1 / ((p : ℝ) - 1) ^ 2))
    linarith only [hloc, hstep, hexp_bd]
  have hlarge_prod : ∏ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), localSum p ≤
      Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
        Real.exp (∑ p ∈ PY, w p / (p : ℝ)) := by
    calc ∏ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), localSum p
        ≤ ∏ p ∈ PY.filter (fun p : ℕ => 5 ≤ p),
            Real.exp (w p / (p : ℝ) +
              (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
              (10 * Real.exp 40 + 10) * (1 / ((p : ℝ) - 1) ^ 2)) :=
          prod_le_prod_of_nonneg (fun p _ =>
            (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hf_nn (p ^ k))))
            hlarge_term
      _ = Real.exp (∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p),
            (w p / (p : ℝ) +
              (22 / 5 : ℝ) * Real.exp 20 * α * (Real.log (p : ℝ) / (p : ℝ)) +
              (10 * Real.exp 40 + 10) * (1 / ((p : ℝ) - 1) ^ 2))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((200 * Real.exp 20 + 20 * Real.exp 40 + 20) + ∑ p ∈ PY, w p / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hS1 : ∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), w p / (p : ℝ) ≤ ∑ p ∈ PY, w p / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun p _ _ => div_nonneg (hw0 p) (Nat.cast_nonneg p))
          have hS2 : ∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), Real.log (p : ℝ) / (p : ℝ) ≤
              2 * Real.log (Y : ℝ) := by
            calc ∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), Real.log (p : ℝ) / (p : ℝ)
                ≤ ∑ p ∈ PY, Real.log (p : ℝ) / (p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun p hp _ => div_nonneg
                      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
                      (Nat.cast_nonneg p))
              _ ≤ 2 * Real.log (Y : ℝ) := AlpogeAquilaHingeAux.sum_log_div_prime_le Y hY
          have hS3 : ∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
            have hsub : PY.filter (fun p : ℕ => 5 ≤ p) ⊆ Finset.Ioc 3 Y := by
              intro p hp
              obtain ⟨hpPY, hp5⟩ := Finset.mem_filter.mp hp
              exact Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpPY).1).2⟩
            have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / ((p : ℝ) - 1) ^ 2) hsub (fun _ _ _ => by positivity)
            have htel : ∑ k ∈ Finset.Ioc 3 Y, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 := by
              have hterm : ∀ k ∈ Finset.Ioc 3 Y,
                  (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
                intro k hk
                have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
                  have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 4 ≤ k)
                have hdiff : (1 : ℝ) / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) =
                    1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
                  field_simp [(by linarith : (k : ℝ) - 2 ≠ 0), (by linarith : (k : ℝ) - 1 ≠ 0)]; ring
                rw [hdiff]
                exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
              refine (Finset.sum_le_sum hterm).trans ?_
              by_cases h3Y : 3 < Y
              · obtain ⟨m, rfl⟩ : ∃ m, Y = 3 + m + 1 := ⟨Y - 4, by omega⟩
                have ht : ∀ n : ℕ,
                    ∑ k ∈ Finset.Ioc 3 (3 + n + 1), (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
                      1 / 2 - 1 / (((3 + n + 1 : ℕ) : ℝ) - 1) := by
                  intro n
                  induction n with
                  | zero =>
                    have h1 : Finset.Ioc 3 4 = {4} := by
                      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
                    rw [show 3 + 0 + 1 = 4 by omega, h1, Finset.sum_singleton]; norm_num
                  | succ n ih =>
                    have hI : Finset.Ioc 3 (3 + (n + 1) + 1) =
                        insert (3 + n + 2) (Finset.Ioc 3 (3 + n + 1)) := by
                      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                    have hnt : 3 + n + 2 ∉ Finset.Ioc 3 (3 + n + 1) := by simp
                    rw [hI, Finset.sum_insert hnt, ih]; push_cast; ring
                rw [ht m]
                have hpos : (0 : ℝ) < (((3 + m + 1 : ℕ) : ℝ) - 1) := by
                  have : (4 : ℝ) ≤ ((3 + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 3 + m + 1)
                  linarith
                linarith [one_div_nonneg.mpr hpos.le]
              · have hemp : Finset.Ioc 3 Y = ∅ := by
                  ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
                rw [hemp, Finset.sum_empty]; norm_num
            exact hle1.trans htel
          have hT2 : (22 / 5 : ℝ) * Real.exp 20 * α *
              (∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), Real.log (p : ℝ) / (p : ℝ)) ≤
              200 * Real.exp 20 := by
            calc _ ≤ (22 / 5 : ℝ) * Real.exp 20 * α * (2 * Real.log (Y : ℝ)) :=
                  mul_le_mul_of_nonneg_left hS2 (by positivity)
              _ = (44 / 5 : ℝ) * Real.exp 20 * (α * Real.log (Y : ℝ)) := by ring
              _ ≤ (44 / 5 : ℝ) * Real.exp 20 * 20 :=
                  mul_le_mul_of_nonneg_left hαY (by positivity)
              _ ≤ 200 * Real.exp 20 := by linarith only [Real.exp_pos 20]
          have hT3 : (10 * Real.exp 40 + 10) *
              (∑ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
              20 * Real.exp 40 + 20 := by
            have hmul := mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 10 * Real.exp 40 + 10)
            linarith only [hmul, Real.exp_pos 40]
          linarith only [hS1, hT2, hT3]
      _ = Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
            Real.exp (∑ p ∈ PY, w p / (p : ℝ)) := Real.exp_add _ _
  calc ∑ a ∈ S, f a ≤ ∏ p ∈ PY, localSum p := hsum_le_prod
    _ = (∏ p ∈ PY.filter (fun p : ℕ => p ≤ 3), localSum p) *
        (∏ p ∈ PY.filter (fun p : ℕ => 5 ≤ p), localSum p) := hPY_split
    _ ≤ 225 * (Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
          Real.exp (∑ p ∈ PY, w p / (p : ℝ))) :=
        mul_le_mul hsmall_prod hlarge_prod
          (Finset.prod_nonneg fun p _ => (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hf_nn (p ^ k))))
          (by norm_num)
    _ = 225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
          Real.exp (∑ p ∈ PY, w p / (p : ℝ)) := by ring



/-! ## Part 2: Canonical Factorization and Shifted-Prime Henriot Upper Bound -/

/-- Canonical factorization `n = a * b` with `a ≤ U`, `gcd(a, b) = 1`, all prime factors of `a`
strictly smaller than all prime factors of `b`, and if `b > 1` then `U < a * b.minFac ^ v_q(n)`. -/
lemma factor_split (n U : ℕ) (hn : 2 ≤ n) (hU : 1 ≤ U) :
    ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ n ∧
      (∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors, p < q) ∧
      (1 < b → U < a * b.minFac ^ (n.factorization b.minFac)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  let P := n.primeFactors
  let pref : ℕ → ℕ := fun q => ∏ p ∈ P.filter (fun p => p ≤ q), p ^ (n.factorization p)
  let T : Finset ℕ := P.filter (fun q => pref q ≤ U)
  by_cases hT : T.Nonempty
  · set q₀ : ℕ := T.max' hT
    have hq₀T : q₀ ∈ T := Finset.max'_mem T hT
    have hq₀P : q₀ ∈ P := (Finset.mem_filter.mp hq₀T).1
    have hq₀_le : pref q₀ ≤ U := (Finset.mem_filter.mp hq₀T).2
    let Aset := P.filter (fun p => p ≤ q₀)
    let Bset := P.filter (fun p => q₀ < p)
    let a : ℕ := ∏ p ∈ Aset, p ^ (n.factorization p)
    let b : ℕ := ∏ p ∈ Bset, p ^ (n.factorization p)
    have hAB_union : Aset ∪ Bset = P := by
      ext p; simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases h : p ≤ q₀
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
    have hAB_disj : Disjoint Aset Bset := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Aset, Bset, Finset.mem_filter] at h1 h2; omega
    have hfac_n : ∏ p ∈ P, p ^ (n.factorization p) = n := by
      have h1 : n.factorization.prod (fun p k => p ^ k) = n :=
        Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at h1
    have hab : a * b = n := by
      dsimp only [a, b]
      rw [← Finset.prod_union hAB_disj, hAB_union, hfac_n]
    have ha_pos : 1 ≤ a :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hb_pos : 1 ≤ b :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    have hprime_prod : ∀ {p : ℕ} (_ : Nat.Prime p) (S : Finset ℕ) (g : ℕ → ℕ),
        p ∣ ∏ r ∈ S, g r → ∃ r ∈ S, p ∣ g r := by
      intro p hp S g
      refine Finset.induction_on S (by intro h; exact absurd h hp.not_dvd_one) ?_
      intro x s hxs ih hdvd
      rw [Finset.prod_insert hxs] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨x, Finset.mem_insert_self x s, h1⟩
      · obtain ⟨r, hr, hpr⟩ := ih h2
        exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
    have ha_pf : ∀ p ∈ a.primeFactors, p ∈ Aset := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨r, hrA, hpr_dvd⟩ := hprime_prod hpr Aset (fun q => q ^ (n.factorization q)) hdvd
      have hpr_r := hpr.dvd_of_dvd_pow hpr_dvd
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrA).1
      have : p = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hpr_r
      exact this ▸ hrA
    have hb_pf : ∀ q ∈ b.primeFactors, q ∈ Bset := by
      intro q hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      have hdvd := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨r, hrB, hqr_dvd⟩ := hprime_prod hpr Bset (fun q => q ^ (n.factorization q)) hdvd
      have hqr_r := hpr.dvd_of_dvd_pow hqr_dvd
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrB).1
      have : q = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp hqr_r
      exact this ▸ hrB
    have hcop : Nat.Coprime a b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd a b).minFac
      have hpr : Nat.Prime p := Nat.minFac_prime hne
      have hp_a : p ∣ a := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left a b)
      have hp_b : p ∣ b := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right a b)
      have h1 := ha_pf p (Nat.mem_primeFactors.mpr ⟨hpr, hp_a, by omega⟩)
      have h2 := hb_pf p (Nat.mem_primeFactors.mpr ⟨hpr, hp_b, by omega⟩)
      exact Finset.disjoint_left.mp hAB_disj h1 h2
    refine ⟨a, b, hab, hcop, ha_pos, hq₀_le, hb_pos, ?_, ?_, ?_⟩
    · exact Nat.le_of_dvd (by omega) ⟨a, by rw [mul_comm]; exact hab.symm⟩
    · intro p hp q hq
      have h1 := (Finset.mem_filter.mp (ha_pf p hp)).2
      have h2 := (Finset.mem_filter.mp (hb_pf q hq)).2
      omega
    · intro hb1
      set q := b.minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_b : q ∈ b.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.minFac_dvd b, by omega⟩
      have hq_B : q ∈ Bset := hb_pf q hq_b
      have hq_P : q ∈ P := (Finset.mem_filter.mp hq_B).1
      have hq_gt : q₀ < q := (Finset.mem_filter.mp hq_B).2
      have hq_notT : q ∉ T := fun hqT => by
        have := Finset.le_max' T q hqT
        omega
      have hpref_gt : U < pref q := by
        by_contra hle; push Not at hle
        exact hq_notT (Finset.mem_filter.mpr ⟨hq_P, hle⟩)
      have hset_eq : P.filter (fun p => p ≤ q) = insert q Aset := by
        ext p; simp only [Aset, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hpP, hpq⟩
          by_cases hpq0 : p ≤ q₀
          · exact Or.inr ⟨hpP, hpq0⟩
          · left
            have hpB : p ∈ Bset := Finset.mem_filter.mpr ⟨hpP, by omega⟩
            have hp_dvd_b : p ∣ b := by
              have hfac_pos : 1 ≤ n.factorization p :=
                Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpP) hn0
                  (Nat.dvd_of_mem_primeFactors hpP)
              exact (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hpB)
            have hq_le_p : q ≤ p :=
              Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hpP).two_le hp_dvd_b
            omega
        · rintro (rfl | ⟨hpP, hpq0⟩)
          · exact ⟨hq_P, le_rfl⟩
          · exact ⟨hpP, by omega⟩
      have hq_notA : q ∉ Aset := by simp only [Aset, Finset.mem_filter]; omega
      have hpref_eq : pref q = a * q ^ (n.factorization q) := by
        dsimp only [pref, a]
        rw [hset_eq, Finset.prod_insert hq_notA, mul_comm]
      rwa [hpref_eq] at hpref_gt
  · -- T is empty: take a = 1, b = n!
    refine ⟨1, n, one_mul n, Nat.coprime_one_left n, le_rfl, hU, by omega, le_rfl, ?_, ?_⟩
    · intro p hp; simp at hp
    · intro _
      set q := n.minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_P : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_pr, Nat.minFac_dvd n, hn0⟩
      have hq_notT : q ∉ T := fun hqT => hT ⟨q, hqT⟩
      have hpref_gt : U < pref q := by
        by_contra hle; push Not at hle
        exact hq_notT (Finset.mem_filter.mpr ⟨hq_P, hle⟩)
      have hset_eq : P.filter (fun p => p ≤ q) = {q} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hpP, hpq⟩
          have hq_le_p : q ≤ p :=
            Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hpP).two_le
              (Nat.dvd_of_mem_primeFactors hpP)
          omega
        · rintro rfl; exact ⟨hq_P, le_rfl⟩
      have hpref_eq : pref q = 1 * q ^ (n.factorization q) := by
        dsimp only [pref]; rw [hset_eq, Finset.prod_singleton, one_mul]
      rwa [hpref_eq] at hpref_gt

open Classical in
/-- Count of proper prime powers `p^e ≤ N` (`e ≥ 2`) is `≤ √N * (2 log N + 1)`. -/
lemma card_proper_prime_pows_le (N : ℕ) (hN : 4 ≤ N) :
    (((Finset.Icc 1 N).filter (fun m : ℕ => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)).card : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) := by
  classical
  let P := Finset.Icc 1 (Nat.sqrt N)
  let E := Finset.Icc 2 (Nat.log 2 N)
  let S := (Finset.Icc 1 N).filter (fun m : ℕ => ∃ p e : ℕ, Nat.Prime p ∧ 2 ≤ e ∧ m = p ^ e)
  have hsub : S ⊆ (P ×ˢ E).image (fun pe => pe.1 ^ pe.2) := by
    intro m hm
    obtain ⟨hmI, p, e, hp, he2, rfl⟩ := Finset.mem_filter.mp hm
    have hmN : p ^ e ≤ N := (Finset.mem_Icc.mp hmI).2
    have hp_sq : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.pos he2).trans hmN
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq)
    have h2e : 2 ^ e ≤ N := (Nat.pow_le_pow_left hp.two_le e).trans hmN
    have he_le : e ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h2e
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩, Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hcard : S.card ≤ Nat.sqrt N * Nat.log 2 N := by
    calc S.card ≤ ((P ×ˢ E).image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ (P ×ˢ E).card := Finset.card_image_le
      _ = P.card * E.card := Finset.card_product P E
      _ ≤ Nat.sqrt N * Nat.log 2 N := by
        simp only [P, E, Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)
  have hsqrt : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le N))
  have hlog2 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 ≤ 4 := by
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2)]
      have h2 := Real.log_le_log (Real.exp_pos (1 / 2)) h1
      rwa [Real.log_exp] at h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ) + 1) :=
        mul_le_mul hsqrt hlog2 (Nat.cast_nonneg _) (by positivity)

open Classical in
/-- Count of `n ∈ Ico 2 N` divisible by a prime power `q^e > N^(1/8)` with `q ≤ N^(1/12)` is `≤ N^(23/24)`. -/
lemma card_high_prime_pow_mult_le (N : ℕ) (hN : 16 ≤ N) :
    (((Finset.Ico 2 N).filter (fun n : ℕ =>
        ∃ q e : ℕ, Nat.Prime q ∧ q ≤ ⌊(N : ℝ) ^ (1 / 12 : ℝ)⌋₊ ∧
          (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) ∧ q ^ e ∣ n)).card : ℝ) ≤
      (N : ℝ) ^ (23 / 24 : ℝ) := by
  classical
  set Q := ⌊(N : ℝ) ^ (1 / 12 : ℝ)⌋₊
  let S := (Finset.Ico 2 N).filter (fun n : ℕ =>
    ∃ q e : ℕ, Nat.Prime q ∧ q ≤ Q ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) ∧ q ^ e ∣ n)
  let B : ℕ → Finset ℕ := fun q =>
    (Finset.Ico 2 N).filter (fun n : ℕ =>
      ∃ e : ℕ, (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) ∧ q ^ e ∣ n)
  have hcov : S ⊆ ((Finset.Icc 2 Q).filter Nat.Prime).biUnion B := by
    intro n hn
    obtain ⟨hnI, q, e, hq, hqQ, hgt, hdvd⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.two_le, hqQ⟩, hq⟩,
      Finset.mem_filter.mpr ⟨hnI, e, hgt, hdvd⟩⟩
  have hB_card : ∀ q ∈ (Finset.Icc 2 Q).filter Nat.Prime,
      ((B q).card : ℝ) ≤ (N : ℝ) ^ (7 / 8 : ℝ) := by
    intro q hq
    have hpr := (Finset.mem_filter.mp hq).2
    have hex : ∃ e : ℕ, (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e : ℕ) : ℝ) := by
      refine ⟨N, ?_⟩
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have h1 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 8 : ℝ) ≤ 1)
      have h2 : N < 2 ^ N := Nat.lt_two_pow_self
      have h3 : 2 ^ N ≤ q ^ N := Nat.pow_le_pow_left hpr.two_le N
      have h4 : (N : ℝ) < ((q ^ N : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le h2 h3
      linarith
    set e₀ := Nat.find hex
    have he₀ : (N : ℝ) ^ (1 / 8 : ℝ) < ((q ^ e₀ : ℕ) : ℝ) := Nat.find_spec hex
    have hsub : B q ⊆ (Finset.Icc 1 (N / q ^ e₀)).image (fun m => q ^ e₀ * m) := by
      intro n hn
      obtain ⟨hnI, e, hgt, hdvd⟩ := Finset.mem_filter.mp hn
      have he₀_le : e₀ ≤ e := Nat.find_min' hex hgt
      have hdvd0 : q ^ e₀ ∣ n := (Nat.pow_dvd_pow q he₀_le).trans hdvd
      obtain ⟨m, rfl⟩ := hdvd0
      have hn2 : 2 ≤ q ^ e₀ * m := (Finset.mem_Ico.mp hnI).1
      have hnN : q ^ e₀ * m < N := (Finset.mem_Ico.mp hnI).2
      have hm1 : 1 ≤ m := by by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; subst h0; omega
      have hpos : 0 < q ^ e₀ := pow_pos hpr.pos e₀
      have hm_le : m ≤ N / q ^ e₀ := (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, rfl⟩
    have hcard : (B q).card ≤ N / q ^ e₀ :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcardR : ((B q).card : ℝ) ≤ ((N / q ^ e₀ : ℕ) : ℝ) := by exact_mod_cast hcard
    have hdiv : ((N / q ^ e₀ : ℕ) : ℝ) ≤ (N : ℝ) / ((q ^ e₀ : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast pow_pos hpr.pos e₀)]
      exact_mod_cast Nat.div_mul_le_self N (q ^ e₀)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc ((B q).card : ℝ) ≤ (N : ℝ) / ((q ^ e₀ : ℕ) : ℝ) := hcardR.trans hdiv
      _ ≤ (N : ℝ) / (N : ℝ) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_left hNpos.le (by positivity) he₀.le
      _ = (N : ℝ) ^ (7 / 8 : ℝ) := by
          rw [div_eq_iff (by positivity), ← Real.rpow_add hNpos]
          norm_num
  have hcard_S : (S.card : ℝ) ≤ ∑ q ∈ (Finset.Icc 2 Q).filter Nat.Prime, ((B q).card : ℝ) := by
    have h1 : S.card ≤ ∑ q ∈ (Finset.Icc 2 Q).filter Nat.Prime, (B q).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hQ_card : (((Finset.Icc 2 Q).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) ^ (1 / 12 : ℝ) := by
    have h1 : ((Finset.Icc 2 Q).filter Nat.Prime).card ≤ Q :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact (by exact_mod_cast h1 : _ ≤ (Q : ℝ)).trans (Nat.floor_le (by positivity))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc (S.card : ℝ) ≤ ∑ q ∈ (Finset.Icc 2 Q).filter Nat.Prime, ((B q).card : ℝ) := hcard_S
    _ ≤ ∑ _q ∈ (Finset.Icc 2 Q).filter Nat.Prime, (N : ℝ) ^ (7 / 8 : ℝ) :=
        Finset.sum_le_sum hB_card
    _ = (((Finset.Icc 2 Q).filter Nat.Prime).card : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) := by simp
    _ ≤ (N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hQ_card (by positivity)
    _ = (N : ℝ) ^ (23 / 24 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num

/-- Unified Selberg-sieved block bound for `n ∈ E` factored as `n = a * b`. -/
lemma sieved_block_bound {w : ℕ → ℝ} (hw0 : ∀ p, 0 ≤ w p) (hwB : ∀ p, w p ≤ 11 / 5)
    {N U Y D B_max : ℕ} (hN : Even N) (hN16 : 16 ≤ N) (hU1 : 1 ≤ U) (hY2 : 2 ≤ Y) (hYN : Y ≤ N)
    (hD2 : 2 ≤ D) {A_lo α : ℝ} (hAlo : 1 ≤ A_lo) (hα0 : 0 ≤ α) (hα4 : α ≤ 1 / 4)
    (hαY : α * Real.log (Y : ℝ) ≤ 20)
    (E : Finset ℕ) (hE_sub : E ⊆ Finset.Ico 2 N)
    (hE_spec : ∀ n ∈ E, Nat.Prime (N - n) ∧ D < N - n ∧
      ∃ a b : ℕ, a * b = n ∧ Nat.Coprime a b ∧ 1 ≤ a ∧ a ≤ U ∧ A_lo ≤ (a : ℝ) ∧
        Nat.Coprime a N ∧ (∀ p ∈ a.primeFactors, p ≤ Y) ∧
        1 < b ∧ D < b.minFac ∧ b.primeFactors.card ≤ B_max) :
    ∑ n ∈ E, radProd w n ≤
      (11 / 5 : ℝ) ^ B_max * (
        12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 *
          A_lo ^ (-α) * (225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20)) *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
        (D : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2) := by
  classical
  let Aset := (Finset.Icc 1 U).filter (fun a : ℕ =>
    Nat.Coprime a N ∧ A_lo ≤ (a : ℝ) ∧ ∀ p ∈ a.primeFactors, p ≤ Y)
  let Bset : ℕ → Finset ℕ := fun a =>
    (Finset.Icc 1 (N / a)).filter (fun b : ℕ =>
      ∀ p ≤ D, Nat.Prime p → ¬ ((p : ℤ) ∣ (b : ℤ) * ((N : ℤ) - (a : ℤ) * (b : ℤ))))
  -- Map each n ∈ E to its pair (a, b) with a ∈ Aset, b ∈ Bset a, a * b = n
  have hchoose : ∀ n : ℕ, n ∈ E →
      ∃ ab : ℕ × ℕ, ab.1 ∈ Aset ∧ ab.2 ∈ Bset ab.1 ∧ ab.1 * ab.2 = n ∧
        Nat.Coprime ab.1 ab.2 ∧ ab.2.primeFactors.card ≤ B_max := by
    intro n hn
    obtain ⟨hpr_sub, hD_lt, a, b, hab, hcop, ha1, haU, haAlo, haN, haY, hb1, hbD, hbcard⟩ :=
      hE_spec n hn
    have hnN : n < N := (Finset.mem_Ico.mp (hE_sub hn)).2
    have hb_le : b ≤ N / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hab.le.trans hnN.le)
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haU⟩, haN, haAlo, haY⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_le⟩, ?_⟩, hab, hcop, hbcard⟩
    intro p hpD hp_pr hdvd
    have hprZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_pr
    rcases hprZ.dvd_or_dvd hdvd with hp_b | hp_sub
    · have hp_bN : p ∣ b := Int.natCast_dvd_natCast.mp hp_b
      have hmin : b.minFac ≤ p := Nat.minFac_le_of_dvd hp_pr.two_le hp_bN
      omega
    · have hsubZ : ((N - n : ℕ) : ℤ) = (N : ℤ) - (a : ℤ) * (b : ℤ) := by
        rw [Nat.cast_sub hnN.le, ← hab, Nat.cast_mul]
      rw [← hsubZ] at hp_sub
      have hp_subN : p ∣ N - n := Int.natCast_dvd_natCast.mp hp_sub
      have heq : p = N - n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr_sub).mp hp_subN
      omega
  -- Sum over E ≤ (11/5)^B_max * ∑_{a ∈ Aset} radProd w a * (Bset a).card
  let Pset : Finset (ℕ × ℕ) := Aset.biUnion (fun a => (Bset a).map
    ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hE_le : ∑ n ∈ E, radProd w n ≤
      (11 / 5 : ℝ) ^ B_max * ∑ a ∈ Aset, radProd w a * ((Bset a).card : ℝ) := by
    -- Inject E into Pset via choosing (a, b) with a * b = n
    choose f hf using hchoose
    let g : ℕ → ℕ × ℕ := fun n => if h : n ∈ E then f n h else (0, 0)
    have hinj : Set.InjOn g E := by
      intro n₁ h1 n₂ h2 heq
      have h1' := Finset.mem_coe.mp h1
      have h2' := Finset.mem_coe.mp h2
      have hg1 : g n₁ = f n₁ h1' := dif_pos h1'
      have hg2 : g n₂ = f n₂ h2' := dif_pos h2'
      have he1 := (hf n₁ h1').2.2.1
      have he2 := (hf n₂ h2').2.2.1
      rw [← he1, ← he2, ← hg1, ← hg2, heq]
    have hmaps : ∀ n ∈ E, g n ∈ Pset := by
      intro n hn
      have hgn : g n = f n hn := dif_pos hn
      rw [hgn]
      exact Finset.mem_biUnion.mpr ⟨(f n hn).1, (hf n hn).1,
        Finset.mem_map.mpr ⟨(f n hn).2, (hf n hn).2.1, rfl⟩⟩
    have hterm : ∀ n ∈ E, radProd w n ≤ (11 / 5 : ℝ) ^ B_max * radProd w (g n).1 := by
      intro n hn
      have hgn : g n = f n hn := dif_pos hn
      rw [hgn]
      obtain ⟨haA, hbB, hab, hcop, hbcard⟩ := hf n hn
      have ha0 : (f n hn).1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1; omega
      have hb0 : (f n hn).2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hbB).1).1; omega
      have hrad_eq : radProd w n = radProd w (f n hn).1 * radProd w (f n hn).2 := by
        conv_lhs => rw [← hab]
        exact radProd_mul_of_coprime w ha0 hb0 hcop
      rw [hrad_eq, mul_comm]
      have hb_le : radProd w (f n hn).2 ≤ (11 / 5 : ℝ) ^ B_max :=
        (radProd_le_pow_card hw0 hwB _).trans (pow_le_pow_right₀ (by norm_num) hbcard)
      exact mul_le_mul_of_nonneg_right hb_le (radProd_nonneg hw0 _)
    have hsum_P : ∑ ab ∈ Pset, radProd w ab.1 = ∑ a ∈ Aset, radProd w a * ((Bset a).card : ℝ) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_map]
        change ∑ _b ∈ Bset a, radProd w a = radProd w a * ((Bset a).card : ℝ)
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_map] at hx1 hx2
        obtain ⟨b₁, _, rfl⟩ := hx1
        obtain ⟨b₂, _, h2⟩ := hx2
        exact hne (Prod.mk.inj h2).1.symm
    calc ∑ n ∈ E, radProd w n
        ≤ ∑ n ∈ E, (11 / 5 : ℝ) ^ B_max * radProd w (g n).1 := Finset.sum_le_sum hterm
      _ = (11 / 5 : ℝ) ^ B_max * ∑ n ∈ E, radProd w (g n).1 := (Finset.mul_sum _ _ _).symm
      _ = (11 / 5 : ℝ) ^ B_max * ∑ ab ∈ E.image g, radProd w ab.1 := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ (11 / 5 : ℝ) ^ B_max * ∑ ab ∈ Pset, radProd w ab.1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ab hab
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hab
            exact hmaps n hn
          · intro ab _ _; exact radProd_nonneg hw0 _
      _ = (11 / 5 : ℝ) ^ B_max * ∑ a ∈ Aset, radProd w a * ((Bset a).card : ℝ) := by rw [hsum_P]
  -- Apply selberg_two_form_upper to each (Bset a).card!
  have hinner : ∑ a ∈ Aset, radProd w a * ((Bset a).card : ℝ) ≤
      12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 *
        A_lo ^ (-α) * (225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20)) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) +
      (D : ℝ) ^ 4 * (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2 := by
    have hsel : ∀ a ∈ Aset, radProd w a * ((Bset a).card : ℝ) ≤
        (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
          (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) +
        (D : ℝ) ^ 4 * radProd w a := by
      intro a ha
      obtain ⟨haI, haN, haAlo, _⟩ := Finset.mem_filter.mp ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haI).1
      have hsb := AlpogeAquilaHingeAux.selberg_two_form_upper (N := N) (r := a) (X := N / a) (D := D)
        hN (by omega) (by omega) haN hD2
      have hoe_mul := AlpogeAquilaHingeAux.oddEuler_le_mul N a (by omega) (by omega)
      have hdiv_le : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < a))]
        exact_mod_cast Nat.div_mul_le_self N a
      have ha_pow : 1 ≤ A_lo ^ (-α) * (a : ℝ) ^ α := by
        rw [Real.rpow_neg (by linarith), inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.rpow_le_rpow (by linarith) haAlo hα0
      have hmain : 12 * AlpogeAquilaHingeAux.oddEuler (N * a) * ((N / a : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 ≤
          (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
            (AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) := by
        have h1 : 12 * AlpogeAquilaHingeAux.oddEuler (N * a) * ((N / a : ℕ) : ℝ) ≤
            12 * (AlpogeAquilaHingeAux.oddEuler N * AlpogeAquilaHingeAux.oddEuler a) * ((N : ℝ) / (a : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hoe_mul (by norm_num)) hdiv_le (Nat.cast_nonneg _)
          exact mul_nonneg (by norm_num) (mul_nonneg (AlpogeAquilaHingeAux.oddEuler_pos N).le
            (AlpogeAquilaHingeAux.oddEuler_pos a).le)
        have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (Real.log (D : ℝ)))
        have h3 : 12 * (AlpogeAquilaHingeAux.oddEuler N * AlpogeAquilaHingeAux.oddEuler a) *
            ((N : ℝ) / (a : ℝ)) / (Real.log (D : ℝ)) ^ 2 =
            (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2) *
              (AlpogeAquilaHingeAux.oddEuler a / (a : ℝ)) := by ring
        rw [h3] at h2
        have hnn : 0 ≤ (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2) *
            (AlpogeAquilaHingeAux.oddEuler a / (a : ℝ)) :=
          mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (AlpogeAquilaHingeAux.oddEuler_pos N).le)
            (Nat.cast_nonneg N)) (sq_nonneg _)) (div_nonneg (AlpogeAquilaHingeAux.oddEuler_pos a).le (Nat.cast_nonneg a))
        calc _ ≤ (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2) *
              (AlpogeAquilaHingeAux.oddEuler a / (a : ℝ)) * 1 := by linarith
          _ ≤ (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2) *
              (AlpogeAquilaHingeAux.oddEuler a / (a : ℝ)) * (A_lo ^ (-α) * (a : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left ha_pow hnn
          _ = _ := by ring
      have hmul := mul_le_mul_of_nonneg_left (hsb.trans (add_le_add hmain le_rfl)) (radProd_nonneg hw0 a)
      linarith [show radProd w a * ((12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
          (AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) + (D : ℝ) ^ 4) =
          (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
          (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) +
          (D : ℝ) ^ 4 * radProd w a by ring]
    have hA_sub1 : Aset ⊆ (Finset.Icc 1 U).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ≤ Y) := by
      intro a ha; obtain ⟨haI, _, _, haY⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haI, haY⟩
    have hA_sub2 : Aset ⊆ Finset.Icc 1 U := Finset.filter_subset _ _
    have hsum1 : ∑ a ∈ Aset, radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ) ≤
        225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) := by
      have h1 : ∑ a ∈ Aset, radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ) ≤
          ∑ a ∈ (Finset.Icc 1 U).filter (fun a : ℕ => ∀ p ∈ a.primeFactors, p ≤ Y),
            radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub1 (fun a _ _ =>
          div_nonneg (mul_nonneg (mul_nonneg (radProd_nonneg hw0 a) (AlpogeAquilaHingeAux.oddEuler_pos a).le)
            (Real.rpow_nonneg (Nat.cast_nonneg a) α)) (Nat.cast_nonneg a))
      have h2 := sum_radProd_oddEuler_rpow_div_le hw0 hwB hU1 hY2 hα0 hα4 hαY
      have hsub_p : (Finset.Icc 1 Y).filter Nat.Prime ⊆ (Finset.Icc 1 N).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hYN)
      have hexp_le : Real.exp (∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, w p / (p : ℝ)) ≤
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ)) :=
        Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub_p
          (fun p _ _ => div_nonneg (hw0 p) (Nat.cast_nonneg p)))
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hsum2 : ∑ a ∈ Aset, radProd w a ≤ (U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hA_sub2 (fun a _ _ => radProd_nonneg hw0 a)).trans
        (sum_radProd_Icc_le hw0 hwB hU1)
    calc ∑ a ∈ Aset, radProd w a * ((Bset a).card : ℝ)
        ≤ ∑ a ∈ Aset,
            ((12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
              (radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) +
            (D : ℝ) ^ 4 * radProd w a) := Finset.sum_le_sum hsel
      _ = (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
            (∑ a ∈ Aset, radProd w a * AlpogeAquilaHingeAux.oddEuler a * (a : ℝ) ^ α / (a : ℝ)) +
          (D : ℝ) ^ 4 * ∑ a ∈ Aset, radProd w a := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (12 * AlpogeAquilaHingeAux.oddEuler N * (N : ℝ) / (Real.log (D : ℝ)) ^ 2 * A_lo ^ (-α)) *
            (225 * Real.exp (200 * Real.exp 20 + 20 * Real.exp 40 + 20) *
              Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, w p / (p : ℝ))) +
          (D : ℝ) ^ 4 * ((U : ℝ) * (Real.log (U : ℝ) + 1) ^ 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hsum1
                (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (AlpogeAquilaHingeAux.oddEuler_pos N).le)
                  (Nat.cast_nonneg N)) (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _))
            · exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = _ := by ring
  exact hE_le.trans (mul_le_mul_of_nonneg_left hinner (by positivity))


end

end AlpogeAquilaSmoothTail
