import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Mertens
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7ChenDefs

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen (Zneg2ChenSieveCore,
Zneg2ChenAssembly) in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Chen weighted sieve core in `𝓞 K7` on the symmetric thin box `boxW w`:
1. `IsShanksP2`, sifting prime sets `chenSiftPrimes w u`, and norm scale bounds on `boxWX w`.
2. Exact Chen weighted-sieve combinatorial lower bound (`chen_weighted_sieve_ineq`) on `boxWPrimes w`.
3. Elementary `O(X^{7/8})` upper bound on `chenBadK` (`chen_bad_card_bound`).
4. Closed-form Chen integrals (`chen_integral_margin`) establishing the `≥ 1 / 50` margin.
5. Eventual parameter asymptotics (`chen_param_asymptotics`) and sifting product bounds (`chen_V_bounds`). -/

namespace Shanks7

open NumberField Filter Topology Finset BigOperators CMGold
open scoped Classical

noncomputable section

/-! ### Section 1: Almost-primes `IsShanksP2`, Sifting Primes, and Box Norm Scales -/

/-- An element `q : 𝓞 K7` is a `P₂` almost-prime if it is prime or a product of two primes. -/
def IsShanksP2 (q : 𝓞 K7) : Prop :=
  Prime q ∨ ∃ a b : 𝓞 K7, Prime a ∧ Prime b ∧ q = a * b

/-- Sifting prime set `P_w(u)`: primary primes of `𝓞 K7` of norm `< u` not dividing `w`. -/
def chenSiftPrimes (w : 𝓞 K7) (u : ℕ) : Finset (𝓞 K7) :=
  (kPrimaryPrimes (u - 1)).filter (fun p => ¬ p ∣ w)

lemma mem_chenSiftPrimes {w : 𝓞 K7} {u : ℕ} (hu : 1 ≤ u) {p : 𝓞 K7} :
    p ∈ chenSiftPrimes w u ↔ IsPrimaryPrime p ∧ CMGold.nrm p < u ∧ ¬ p ∣ w := by
  simp only [chenSiftPrimes, Finset.mem_filter, mem_kPrimaryPrimes]
  constructor
  · rintro ⟨⟨hpp, hle⟩, hnd⟩
    have h7 := nrm_prime_ge_seven hpp.2
    exact ⟨hpp, by omega, hnd⟩
  · rintro ⟨hpp, hlt, hnd⟩
    exact ⟨⟨hpp, by omega⟩, hnd⟩

/-- Helper: coprimality of `w` with any primary `d` whose prime factors lie in `chenSiftPrimes w u`. -/
lemma isCoprime_of_sift_factors {w d : 𝓞 K7} {u : ℕ}
    (hw0 : w ≠ 0) (hd_p : IsPrimary d) (hpf : ∀ p ∈ kPrimeFactors d, p ∈ chenSiftPrimes w u) :
    IsCoprime w d := by
  have hd0 := isPrimary_ne_zero hd_p
  refine (kCoprime_iff_isCoprime hw0 hd0).1 ⟨hw0, hd0, Finset.disjoint_right.2 fun p hpd hpw => ?_⟩
  exact (Finset.mem_filter.1 (hpf p hpd)).2 (mem_kPrimeFactors.1 hpw).2.2

/-- Every `n : 𝓞 K7` of norm `≥ 2` whose prime-power multiplicity sum `Ω(n) ≤ 2` is `IsShanksP2`. -/
lemma isShanksP2_of_omega_le_two {n : 𝓞 K7} (hn2 : 2 ≤ CMGold.nrm n)
    (hΩ : ∑ r ∈ kPrimeFactors n, kVal n r ≤ 2) : IsShanksP2 n := by
  have hn : n ≠ 0 := (nrm_pos_iff n).1 (by omega)
  have hassoc := associated_prod_kPrimeFactors n hn
  rcases hassoc.symm with ⟨u, hu⟩
  have hn_eq : n = (u : 𝓞 K7) * ∏ r ∈ kPrimeFactors n, r ^ kVal n r := by
    rw [mul_comm]; exact hu.symm
  have hval_pos : ∀ r ∈ kPrimeFactors n, 1 ≤ kVal n r := fun r hr => by
    have hmem := mem_kPrimeFactors.1 hr
    exact (kVal_pos_iff hn hmem.2.1.2).2 hmem.2.2
  have hcard_le : (kPrimeFactors n).card ≤ 2 := by
    have h1 : (kPrimeFactors n).card ≤ ∑ r ∈ kPrimeFactors n, kVal n r := by
      calc (kPrimeFactors n).card = ∑ _r ∈ kPrimeFactors n, 1 := by simp
        _ ≤ ∑ r ∈ kPrimeFactors n, kVal n r := Finset.sum_le_sum hval_pos
    omega
  have hprime_u : ∀ a : 𝓞 K7, Prime a → Prime ((u : 𝓞 K7) * a) := fun a ha => by
    have hass : Associated a ((u : 𝓞 K7) * a) := ⟨u, mul_comm _ _⟩
    exact hass.prime ha
  by_cases hc0 : (kPrimeFactors n).card = 0
  · rw [Finset.card_eq_zero.1 hc0, Finset.prod_empty, mul_one] at hn_eq
    have hn1 : CMGold.nrm n = 1 := by rw [hn_eq]; exact nrm_unit u.isUnit
    omega
  · by_cases hc1 : (kPrimeFactors n).card = 1
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hc1
      have ha_mem : a ∈ kPrimeFactors n := by rw [ha_eq]; simp
      have ha_p : Prime a := (mem_kPrimeFactors.1 ha_mem).2.1.2
      have hva_pos : 1 ≤ kVal n a := hval_pos a ha_mem
      rw [ha_eq, Finset.sum_singleton] at hΩ
      rw [ha_eq, Finset.prod_singleton] at hn_eq
      have hva_cases : kVal n a = 1 ∨ kVal n a = 2 := by omega
      rcases hva_cases with h1 | h2
      · rw [h1, pow_one] at hn_eq
        rw [hn_eq]
        exact Or.inl (hprime_u a ha_p)
      · rw [h2, sq, ← mul_assoc] at hn_eq
        exact Or.inr ⟨(u : 𝓞 K7) * a, a, hprime_u a ha_p, ha_p, hn_eq⟩
    · have hc2 : (kPrimeFactors n).card = 2 := by omega
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hc2
      have ha_mem : a ∈ kPrimeFactors n := by rw [hab_eq]; simp
      have hb_mem : b ∈ kPrimeFactors n := by rw [hab_eq]; simp
      have ha_p : Prime a := (mem_kPrimeFactors.1 ha_mem).2.1.2
      have hb_p : Prime b := (mem_kPrimeFactors.1 hb_mem).2.1.2
      have hva : 1 ≤ kVal n a := hval_pos a ha_mem
      have hvb : 1 ≤ kVal n b := hval_pos b hb_mem
      rw [hab_eq, Finset.sum_pair hab] at hΩ
      have hva1 : kVal n a = 1 := by omega
      have hvb1 : kVal n b = 1 := by omega
      rw [hab_eq, Finset.prod_pair hab, hva1, hvb1, pow_one, pow_one, ← mul_assoc] at hn_eq
      exact Or.inr ⟨(u : 𝓞 K7) * a, b, hprime_u a ha_p, hb_p, hn_eq⟩

/-- Scale comparison between `CMGold.nrm w`, `boxWX w`, and `boxWXtilde w` for `10^9 ≤ N(w)`. -/
lemma boxWX_scale_bounds {w : 𝓞 K7} (hw : 1000000000 ≤ CMGold.nrm w) :
    10000000 ≤ boxWX w ∧
    boxWX w ≤ boxWXtilde w ∧
    (boxWXtilde w : ℝ) ≤ (1002001 / 1000000 : ℝ) * (boxWX w : ℝ) ∧
    7 * boxWXtilde w ≤ CMGold.nrm w ∧
    CMGold.nrm w ≤ 9 * boxWX w := by
  have hw_r : (1000000000 : ℝ) ≤ (CMGold.nrm w : ℝ) := by exact_mod_cast hw
  have hX_ge : 10000000 ≤ boxWX w := by
    unfold boxWX
    refine Nat.le_floor ?_
    push_cast
    nlinarith only [hw_r]
  have hX_le_Xt : boxWX w ≤ boxWXtilde w := by
    have h1 : (boxWX w : ℝ) ≤ (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) :=
      Nat.floor_le (by positivity)
    have h2 : (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤
        (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    have h3 : (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) ≤ (boxWXtilde w : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast (h1.trans (h2.trans h3))
  have hmargin : (boxWXtilde w : ℝ) ≤ (1002001 / 1000000 : ℝ) * (boxWX w : ℝ) :=
    boxWXtilde_le_margin hX_ge
  have h7Xt : 7 * boxWXtilde w ≤ CMGold.nrm w := by
    have hhi : (boxWXtilde w : ℝ) < (5001 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcoef : 7 * (5001 / 10000 : ℝ) ^ 3 ≤ 9 / 10 := by norm_num
    have h1 : 7 * (boxWXtilde w : ℝ) ≤ (CMGold.nrm w : ℝ) := by nlinarith only [hhi, hcoef, hw_r]
    exact_mod_cast h1
  have h9X : CMGold.nrm w ≤ 9 * boxWX w := by
    have hlt1 : (4999 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) < (boxWX w : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hcoef : (11 / 10 : ℝ) ≤ 9 * (4999 / 10000 : ℝ) ^ 3 := by norm_num
    have h1 : (CMGold.nrm w : ℝ) ≤ 9 * (boxWX w : ℝ) := by nlinarith only [hlt1, hcoef, hw_r]
    exact_mod_cast h1
  exact ⟨hX_ge, hX_le_Xt, hmargin, h7Xt, h9X⟩

/-! ### Section 2: Chen Weighted Sieve Combinatorial Inequality on `boxWPrimes w` -/

/-- Exceptional primes `p ∈ boxWPrimes w` excluded from Chen's combinatorial weighting. -/
def chenBadK (w : 𝓞 K7) (z y : ℕ) : Finset (𝓞 K7) :=
  (boxWPrimes w).filter (fun p =>
    (∃ r ∈ kPrimeFactors w, r ∣ w - p) ∨
    (∃ q ∈ kPrimeAnnulus z y, q ^ 2 ∣ w - p))

/-- Exact combinatorial inequality of Chen's weighted sieve on `boxWPrimes w` in `𝓞 K7`. -/
theorem chen_weighted_sieve_ineq (w : 𝓞 K7) (z z' y : ℕ)
    (hw_tp : ∀ v, 0 < realVal w v)
    (hz : 2 ≤ z) (hzz' : z ≤ z') (hz'X : z' ≤ boxWX w)
    (hzy : z ≤ y) (hXt_lt : boxWXtilde w < y ^ 3) :
    let S1 := ((boxWPrimes w).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
    let Qw := (kPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
    let S2 := fun q => (((boxWPrimes w).filter (fun p => q ∣ w - p)).filter
      (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
    let S3 := ((chenPairs w z y).filter
      (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.2)).card
    let P2 := ((boxWPrimes w).filter (fun p => IsShanksP2 (w - p))).card
    (S1 : ℝ) - (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) - (1 / 2 : ℝ) * (S3 : ℝ) -
        ((chenBadK w z y).card : ℝ) ≤ (P2 : ℝ) := by
  intro S1 Qw S2 S3 P2
  have hw0 : w ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hw_tp v0; simp at this
  set S1_set := (boxWPrimes w).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)
  set Bad := chenBadK w z y
  set Good := S1_set \ Bad
  set F_mid : 𝓞 K7 → Finset (𝓞 K7) := fun n => (kPrimeFactors n).filter (fun r => CMGold.nrm r < y)
  set G_P2 := Good.filter (fun p => IsShanksP2 (w - p))
  set G_one := Good.filter (fun p => ¬ IsShanksP2 (w - p) ∧ (F_mid (w - p)).card = 1)
  set G_ge2 := Good.filter (fun p => ¬ IsShanksP2 (w - p) ∧ 2 ≤ (F_mid (w - p)).card)
  -- Step 1: Properties of every p ∈ Good
  have hgood_props : ∀ p ∈ Good,
      p ∈ boxWPrimes w ∧ w - p ∈ boxW w ∧ 2 ≤ CMGold.nrm (w - p) ∧
      w - p ≠ 0 ∧ z' ≤ CMGold.nrm p ∧
      (∀ r ∈ kPrimeFactors (w - p), z ≤ CMGold.nrm r ∧ ¬ r ∣ w) ∧
      (∀ r ∈ F_mid (w - p), r ∈ Qw ∧ kVal (w - p) r = 1) := by
    intro p hp
    have hpS1 : p ∈ S1_set := (Finset.mem_sdiff.1 hp).1
    have hpNB : p ∉ Bad := (Finset.mem_sdiff.1 hp).2
    have hpB : p ∈ boxWPrimes w := (Finset.mem_filter.1 hpS1).1
    have hpBox : p ∈ boxW w := (Finset.mem_filter.1 hpB).1
    have hwpBox : w - p ∈ boxW w := mem_boxW_sub_iff.2 hpBox
    have hp_nrm_ge : boxWX w ≤ CMGold.nrm p := (boxW_nrm_bounds hw_tp hpBox).1
    have hwp_nrm_ge : boxWX w ≤ CMGold.nrm (w - p) := (boxW_nrm_bounds hw_tp hwpBox).1
    have hwp_ge2 : 2 ≤ CMGold.nrm (w - p) := by omega
    have hwp0 : w - p ≠ 0 := (nrm_pos_iff (w - p)).1 (by omega)
    have hpz' : z' ≤ CMGold.nrm p := by omega
    have hpSift : ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p := (Finset.mem_filter.1 hpS1).2
    have hnotBad : ¬ ((∃ r ∈ kPrimeFactors w, r ∣ w - p) ∨
        (∃ q ∈ kPrimeAnnulus z y, q ^ 2 ∣ w - p)) := fun h =>
      hpNB (Finset.mem_filter.2 ⟨hpB, h⟩)
    push Not at hnotBad
    rcases hnotBad with ⟨hno_w, hno_sq⟩
    have hpf_ge : ∀ r ∈ kPrimeFactors (w - p), z ≤ CMGold.nrm r ∧ ¬ r ∣ w := by
      intro r hr
      have hrm := mem_kPrimeFactors.1 hr
      have hnd_w : ¬ r ∣ w := fun hrw =>
        hno_w r (mem_kPrimeFactors.2 ⟨hw0, hrm.2.1, hrw⟩) hrm.2.2
      have hge_z : z ≤ CMGold.nrm r := by
        by_contra hlt; push Not at hlt
        exact hpSift r ((mem_chenSiftPrimes (by omega)).2 ⟨hrm.2.1, hlt, hnd_w⟩) hrm.2.2
      exact ⟨hge_z, hnd_w⟩
    refine ⟨hpB, hwpBox, hwp_ge2, hwp0, hpz', hpf_ge, fun r hr => ?_⟩
    have hr_pf : r ∈ kPrimeFactors (w - p) := (Finset.mem_filter.1 hr).1
    have hr_lt : CMGold.nrm r < y := (Finset.mem_filter.1 hr).2
    have hrm := mem_kPrimeFactors.1 hr_pf
    have hge := hpf_ge r hr_pf
    have hr_ann : r ∈ kPrimeAnnulus z y :=
      mem_kPrimeAnnulus.2 ⟨hrm.2.1, hge.1, hr_lt⟩
    have hv_pos : 1 ≤ kVal (w - p) r := (kVal_pos_iff hwp0 hrm.2.1.2).2 hrm.2.2
    have hv_le1 : kVal (w - p) r ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hno_sq r hr_ann ((pow_dvd_iff_le_kVal hwp0 hrm.2.1.2 2).2 hgt)
    exact ⟨Finset.mem_filter.2 ⟨hr_ann, hge.2⟩, by omega⟩
  have hgood_hi : ∀ p ∈ Good,
      ∑ r ∈ (kPrimeFactors (w - p)).filter (fun r => y ≤ CMGold.nrm r), kVal (w - p) r ≤ 2 := by
    intro p hp
    rcases hgood_props p hp with ⟨_, hwpBox, _, hwp0, _, _, _⟩
    set n := w - p
    set F_hi := (kPrimeFactors n).filter (fun r => y ≤ CMGold.nrm r)
    set l := ∑ r ∈ F_hi, kVal n r
    have hpow_le : y ^ l ≤ CMGold.nrm n := by
      have h1 : y ^ l = ∏ r ∈ F_hi, y ^ kVal n r := by
        dsimp only [l]; rw [Finset.prod_pow_eq_pow_sum]
      have h2 : ∏ r ∈ F_hi, y ^ kVal n r ≤ ∏ r ∈ F_hi, CMGold.nrm r ^ kVal n r :=
        Finset.prod_le_prod fun r hr => Nat.pow_le_pow_left (Finset.mem_filter.1 hr).2 _
      have h3 : ∏ r ∈ F_hi, CMGold.nrm r ^ kVal n r ≤
          ∏ r ∈ kPrimeFactors n, CMGold.nrm r ^ kVal n r := by
        have hsub : F_hi ⊆ kPrimeFactors n := Finset.filter_subset _ _
        rw [← Finset.prod_sdiff hsub]
        have hpos : 1 ≤ ∏ r ∈ kPrimeFactors n \ F_hi, CMGold.nrm r ^ kVal n r :=
          Finset.one_le_prod fun r hr =>
            Nat.one_le_pow _ _
              (by have := nrm_prime_ge_two (mem_kPrimeFactors.1 (Finset.mem_sdiff.1 hr).1).2.1.2; omega)
        exact Nat.le_mul_of_pos_left _ hpos
      rw [← nrm_eq_prod_kPrimeFactors hwp0] at h3
      exact (h1 ▸ h2).trans h3
    have hlt3 : y ^ l < y ^ 3 :=
      lt_of_le_of_lt (hpow_le.trans (boxW_nrm_bounds hw_tp hwpBox).2) hXt_lt
    by_contra hge3; push Not at hge3
    have hge_pow : y ^ 3 ≤ y ^ l := Nat.pow_le_pow_right (by omega) hge3
    omega
  have hgood_split : Good.card ≤ G_P2.card + G_one.card + G_ge2.card := by
    have hsub : Good ⊆ G_P2 ∪ (G_one ∪ G_ge2) := by
      intro p hp
      by_cases hP2 : IsShanksP2 (w - p)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hP2⟩)
      · refine Finset.mem_union_right _ ?_
        rcases hgood_props p hp with ⟨_, _, hwp_ge2, _, _, _, hmid⟩
        set n := w - p
        set F_hi := (kPrimeFactors n).filter (fun r => y ≤ CMGold.nrm r)
        have hΩ_ge3 : 3 ≤ ∑ r ∈ kPrimeFactors n, kVal n r := by
          by_contra hle2; push Not at hle2
          exact hP2 (isShanksP2_of_omega_le_two hwp_ge2 (by omega))
        have hpart : ∑ r ∈ kPrimeFactors n, kVal n r =
            (∑ r ∈ F_mid n, kVal n r) + (∑ r ∈ F_hi, kVal n r) := by
          have hdisj : Disjoint (F_mid n) F_hi :=
            Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
          have hunion : F_mid n ∪ F_hi = kPrimeFactors n := by
            ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases hlt : CMGold.nrm r < y
              · exact Or.inl ⟨h, hlt⟩
              · exact Or.inr ⟨h, by omega⟩
          rw [← Finset.sum_union hdisj, hunion]
        have hmid_eq : ∑ r ∈ F_mid n, kVal n r = (F_mid n).card := by
          calc ∑ r ∈ F_mid n, kVal n r = ∑ _r ∈ F_mid n, 1 :=
                Finset.sum_congr rfl fun r hr => (hmid r hr).2
            _ = (F_mid n).card := by simp
        have hhi_le2 : ∑ r ∈ F_hi, kVal n r ≤ 2 := hgood_hi p hp
        dsimp only [n] at hΩ_ge3 hpart hmid_eq hhi_le2
        by_cases hc1 : (F_mid (w - p)).card = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hP2, hc1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, hP2, by omega⟩)
    calc Good.card ≤ (G_P2 ∪ (G_one ∪ G_ge2)).card := Finset.card_le_card hsub
      _ ≤ G_P2.card + (G_one ∪ G_ge2).card := Finset.card_union_le _ _
      _ ≤ G_P2.card + (G_one.card + G_ge2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = G_P2.card + G_one.card + G_ge2.card := by omega
  -- Step 2: G_P2.card ≤ P2
  have hP2_le : G_P2.card ≤ P2 := by
    refine Finset.card_le_card fun p hp => ?_
    have hpG := (Finset.mem_filter.1 hp).1
    have hp2 := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨(hgood_props p hpG).1, hp2⟩
  -- Step 3: 2 * G_ge2.card + G_one.card ≤ ∑ q ∈ Qw, S2 q
  have hS2_ge : 2 * G_ge2.card + G_one.card ≤ ∑ q ∈ Qw, S2 q := by
    have hdisj : Disjoint G_ge2 G_one :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have h1 : 2 * G_ge2.card + G_one.card ≤
        ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card := by
      rw [Finset.sum_union hdisj]
      have ha : 2 * G_ge2.card ≤ ∑ p ∈ G_ge2, (F_mid (w - p)).card := by
        calc 2 * G_ge2.card = ∑ _p ∈ G_ge2, 2 := by simp [mul_comm]
          _ ≤ ∑ p ∈ G_ge2, (F_mid (w - p)).card :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.2
      have hb : G_one.card ≤ ∑ p ∈ G_one, (F_mid (w - p)).card := by
        calc G_one.card = ∑ _p ∈ G_one, 1 := by simp
          _ ≤ ∑ p ∈ G_one, (F_mid (w - p)).card :=
              Finset.sum_le_sum fun p hp => by have := (Finset.mem_filter.1 hp).2.2; omega
      omega
    have h2 : ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card ≤
        ∑ p ∈ S1_set, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 := by
      have hsub : G_ge2 ∪ G_one ⊆ S1_set := fun p hp => by
        rcases Finset.mem_union.1 hp with h | h
        · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1
        · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1
      calc ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card
          ≤ ∑ p ∈ G_ge2 ∪ G_one, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpG : p ∈ Good := by
              rcases Finset.mem_union.1 hp with h | h <;> exact (Finset.mem_filter.1 h).1
            rw [← Finset.card_filter]
            refine Finset.card_le_card fun q hq => ?_
            exact Finset.mem_filter.2 ⟨((hgood_props p hpG).2.2.2.2.2.2 q hq).1,
              (mem_kPrimeFactors.1 (Finset.mem_filter.1 hq).1).2.2⟩
        _ ≤ ∑ p ∈ S1_set, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 :=
            Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ p ∈ S1_set, ∑ q ∈ Qw, (if q ∣ w - p then 1 else 0) = ∑ q ∈ Qw, S2 q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext p
      simp only [S1_set, Finset.mem_filter]; tauto
    omega
  -- Step 4: G_one.card ≤ S3 via injective map p ↦ (m_bi, w - p) into chenPairs w z y
  have hS3_ge : G_one.card ≤ S3 := by
    have hex : ∀ p ∈ G_one, ∃ m_bi : 𝓞 K7,
        (m_bi, w - p) ∈ (chenPairs w z y).filter
          (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.2) := by
      intro p hp
      have hpG := (Finset.mem_filter.1 hp).1
      have hpNP2 := (Finset.mem_filter.1 hp).2.1
      have hpF1 := (Finset.mem_filter.1 hp).2.2
      rcases hgood_props p hpG with ⟨hpB, hwpBox, hwp_ge2, hwp0, hpz', hpf_ge, hmid⟩
      set n := w - p
      set F_hi := (kPrimeFactors n).filter (fun r => y ≤ CMGold.nrm r)
      obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.1 hpF1
      have hq₁_mid : q₁ ∈ F_mid n := by rw [hq₁_eq]; simp
      have hq₁_pf : q₁ ∈ kPrimeFactors n := (Finset.mem_filter.1 hq₁_mid).1
      have hq₁_pp : IsPrimaryPrime q₁ := (mem_kPrimeFactors.1 hq₁_pf).2.1
      have hq₁_lt : CMGold.nrm q₁ < y := (Finset.mem_filter.1 hq₁_mid).2
      have hq₁_ge : z ≤ CMGold.nrm q₁ := (hpf_ge q₁ hq₁_pf).1
      have hq₁_val : kVal n q₁ = 1 := (hmid q₁ hq₁_mid).2
      have hhi_sum : ∑ r ∈ F_hi, kVal n r = 2 := by
        have hΩ_ge3 : 3 ≤ ∑ r ∈ kPrimeFactors n, kVal n r := by
          by_contra hle2; push Not at hle2
          exact hpNP2 (isShanksP2_of_omega_le_two hwp_ge2 (by omega))
        have hdisj : Disjoint (F_mid n) F_hi := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
        have hunion : F_mid n ∪ F_hi = kPrimeFactors n := by
          ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt : CMGold.nrm r < y
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        have hpart : ∑ r ∈ kPrimeFactors n, kVal n r =
            (∑ r ∈ F_mid n, kVal n r) + (∑ r ∈ F_hi, kVal n r) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hmid1 : ∑ r ∈ F_mid n, kVal n r = 1 := by
          rw [hq₁_eq, Finset.sum_singleton, hq₁_val]
        have hhi_le : ∑ r ∈ F_hi, kVal n r ≤ 2 := hgood_hi p hpG
        omega
      have hval_hi_pos : ∀ r ∈ F_hi, 1 ≤ kVal n r := fun r hr => by
        have hrm := mem_kPrimeFactors.1 (Finset.mem_filter.1 hr).1
        exact (kVal_pos_iff hwp0 hrm.2.1.2).2 hrm.2.2
      have hhi_card_le : F_hi.card ≤ 2 := by
        have : F_hi.card ≤ ∑ r ∈ F_hi, kVal n r := by
          calc F_hi.card = ∑ _r ∈ F_hi, 1 := by simp
            _ ≤ ∑ r ∈ F_hi, kVal n r := Finset.sum_le_sum hval_hi_pos
        omega
      have hhi_ne0 : F_hi.card ≠ 0 := by
        intro hc0; rw [Finset.card_eq_zero.1 hc0, Finset.sum_empty] at hhi_sum; omega
      have hex_q23 : ∃ q₂ q₃ : 𝓞 K7,
          IsPrimaryPrime q₂ ∧ IsPrimaryPrime q₃ ∧ y ≤ CMGold.nrm q₂ ∧ CMGold.nrm q₂ ≤ CMGold.nrm q₃ ∧
          ∏ r ∈ F_hi, r ^ kVal n r = q₂ * q₃ := by
        by_cases hc1 : F_hi.card = 1
        · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hc1
          have ha_mem : a ∈ F_hi := by rw [ha_eq]; simp
          have ha_pp : IsPrimaryPrime a := (mem_kPrimeFactors.1 (Finset.mem_filter.1 ha_mem).1).2.1
          have ha_ge : y ≤ CMGold.nrm a := (Finset.mem_filter.1 ha_mem).2
          rw [ha_eq, Finset.sum_singleton] at hhi_sum
          refine ⟨a, a, ha_pp, ha_pp, ha_ge, le_rfl, ?_⟩
          rw [ha_eq, Finset.prod_singleton, hhi_sum, sq]
        · have hc2 : F_hi.card = 2 := by omega
          obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hc2
          have ha_mem : a ∈ F_hi := by rw [hab_eq]; simp
          have hb_mem : b ∈ F_hi := by rw [hab_eq]; simp
          have ha_pp : IsPrimaryPrime a := (mem_kPrimeFactors.1 (Finset.mem_filter.1 ha_mem).1).2.1
          have hb_pp : IsPrimaryPrime b := (mem_kPrimeFactors.1 (Finset.mem_filter.1 hb_mem).1).2.1
          have ha_ge : y ≤ CMGold.nrm a := (Finset.mem_filter.1 ha_mem).2
          have hb_ge : y ≤ CMGold.nrm b := (Finset.mem_filter.1 hb_mem).2
          have hva := hval_hi_pos a ha_mem
          have hvb := hval_hi_pos b hb_mem
          rw [hab_eq, Finset.sum_pair hab] at hhi_sum
          have hva1 : kVal n a = 1 := by omega
          have hvb1 : kVal n b = 1 := by omega
          have hprod : ∏ r ∈ F_hi, r ^ kVal n r = a * b := by
            rw [hab_eq, Finset.prod_pair hab, hva1, hvb1, pow_one, pow_one]
          rcases le_total (CMGold.nrm a) (CMGold.nrm b) with hle | hle
          · exact ⟨a, b, ha_pp, hb_pp, ha_ge, hle, hprod⟩
          · exact ⟨b, a, hb_pp, ha_pp, hb_ge, hle, by rw [hprod, mul_comm]⟩
      obtain ⟨q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, hprod_hi⟩ := hex_q23
      set m_bi := primary (q₂ * q₃)
      have hm_prim : IsPrimary m_bi :=
        isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hq₂_pp.1) (isPrimary_ne_zero hq₃_pp.1))
      have hm_chen : IsChenBimoduleK y m_bi := ⟨hm_prim, q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, rfl⟩
      have hass_n : Associated (m_bi * q₁) n := by
        have hdisj : Disjoint (F_mid n) F_hi := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
        have hunion : F_mid n ∪ F_hi = kPrimeFactors n := by
          ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt : CMGold.nrm r < y
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        have hprod_all : ∏ r ∈ kPrimeFactors n, r ^ kVal n r = q₁ * (q₂ * q₃) := by
          rw [← hunion, Finset.prod_union hdisj, hq₁_eq, Finset.prod_singleton, hq₁_val, pow_one,
            hprod_hi]
        have h1 : Associated (m_bi * q₁) ((q₂ * q₃) * q₁) :=
          (primary_associated (q₂ * q₃)).mul_right q₁
        have h2 : Associated ((q₂ * q₃) * q₁) (∏ r ∈ kPrimeFactors n, r ^ kVal n r) := by
          rw [hprod_all, mul_comm]
        exact h1.trans (h2.trans (associated_prod_kPrimeFactors n hwp0).symm)
      rcases hass_n with ⟨u, hu⟩
      let k : 𝓞 K7 := q₁ * (u : 𝓞 K7)
      have hass_k : Associated q₁ k := ⟨u, rfl⟩
      have hk_prime : Prime k := hass_k.prime hq₁_pp.2
      have hk_nrm : CMGold.nrm k = CMGold.nrm q₁ := by
        dsimp only [k]; rw [CMGold.nrm_mul, nrm_unit u.isUnit, mul_one]
      have hn_eq : n = m_bi * k := by
        dsimp only [k]; rw [← mul_assoc]; exact hu.symm
      have hm_le : CMGold.nrm m_bi ≤ boxWXtilde w := by
        have hn_le : CMGold.nrm n ≤ boxWXtilde w := (boxW_nrm_bounds hw_tp hwpBox).2
        have hprod : CMGold.nrm m_bi * CMGold.nrm q₁ = CMGold.nrm n := by
          rw [hn_eq, CMGold.nrm_mul, hk_nrm]
        exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < CMGold.nrm q₁)) (hprod ▸ hn_le)
      refine ⟨m_bi, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨mem_kPrimaryBall.2 ⟨hm_prim, hm_le⟩, hwpBox⟩,
          hm_chen, k, hk_prime, hk_nrm ▸ hq₁_ge, hk_nrm ▸ hq₁_lt, hn_eq⟩
      · intro r hr hdiv
        rcases (mem_chenSiftPrimes (by omega)).1 hr with ⟨hr_pp, hr_lt, _⟩
        have hwp_sub : w - (w - p) = p := by ring
        rw [hwp_sub] at hdiv
        have hp_prime : Prime p := (Finset.mem_filter.1 hpB).2
        obtain ⟨c, hc⟩ := hdiv
        have hcu : IsUnit c := by
          rcases hp_prime.irreducible.isUnit_or_isUnit hc with h1 | h2
          · exact absurd h1 hr_pp.2.not_isUnit
          · exact h2
        have hnrm_eq : CMGold.nrm p = CMGold.nrm r := by
          rw [hc, CMGold.nrm_mul, nrm_unit hcu, mul_one]
        omega
    choose m_of hm_mem using hex
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ G_one then (m_of p hp, w - p) else (1, 1)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe] at hp ⊢
      rw [dite_eq_left hp]
      exact hm_mem p hp
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe] at hp₁ hp₂
      dsimp only at heq
      rw [dite_eq_left hp₁, dite_eq_left hp₂] at heq
      have hsub : w - p₁ = w - p₂ := congrArg Prod.snd heq
      have := congrArg (fun x => w - x) hsub
      simpa using this
  -- Step 5: Combine all 4 Nat inequalities into the target ℝ inequality
  have hS1_le : S1 ≤ Good.card + Bad.card := by
    have hsub : S1_set ⊆ Good ∪ Bad := fun p hp => by
      by_cases hb : p ∈ Bad
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hp, hb⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS1_real : (S1 : ℝ) ≤ (P2 : ℝ) + (G_one.card : ℝ) + (G_ge2.card : ℝ) + (Bad.card : ℝ) := by
    have hnat : S1 ≤ P2 + G_one.card + G_ge2.card + Bad.card := by omega
    exact_mod_cast hnat
  have hS2_real : 2 * (G_ge2.card : ℝ) + (G_one.card : ℝ) ≤ ∑ q ∈ Qw, (S2 q : ℝ) := by
    exact_mod_cast hS2_ge
  have hS3_real : (G_one.card : ℝ) ≤ (S3 : ℝ) := by exact_mod_cast hS3_ge
  linarith only [hS1_real, hS2_real, hS3_real]

/-! ### Section 3: Elementary `O(X^{7/8})` Bound on `chenBadK` -/

/-- Number of primary prime factors of `w` (`N(w) ≥ 2`) is at most `2 * log N(w)`. -/
lemma card_kPrimeFactors_le_two_mul_log {w : 𝓞 K7} (hw : 2 ≤ CMGold.nrm w) :
    ((kPrimeFactors w).card : ℝ) ≤ 2 * Real.log (CMGold.nrm w : ℝ) := by
  have hw0 : w ≠ 0 := (nrm_pos_iff w).1 (by omega)
  have hpow : 2 ^ (kPrimeFactors w).card ≤ CMGold.nrm w := by
    calc 2 ^ (kPrimeFactors w).card = ∏ _p ∈ kPrimeFactors w, 2 := by simp
      _ ≤ ∏ p ∈ kPrimeFactors w, CMGold.nrm p ^ kVal w p := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hpm := mem_kPrimeFactors.1 hp
          have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hpm.2.1.2
          have hv : 1 ≤ kVal w p := (kVal_pos_iff hw0 hpm.2.1.2).2 hpm.2.2
          calc 2 ≤ CMGold.nrm p := h2
            _ = CMGold.nrm p ^ 1 := (pow_one _).symm
            _ ≤ CMGold.nrm p ^ kVal w p := Nat.pow_le_pow_right (by omega) hv
      _ = CMGold.nrm w := (nrm_eq_prod_kPrimeFactors hw0).symm
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ (kPrimeFactors w).card : ℕ) : ℝ))
    (by exact_mod_cast hpow : ((2 ^ (kPrimeFactors w).card : ℕ) : ℝ) ≤ (CMGold.nrm w : ℝ))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2,
    (Nat.cast_nonneg (kPrimeFactors w).card : (0 : ℝ) ≤ (kPrimeFactors w).card)]

/-- Elementary upper bound on `chenBadK w z y` for balanced totally-positive `w`. -/
theorem chen_bad_card_bound (w : 𝓞 K7) (z y : ℕ)
    (hw_tp : ∀ v, 0 < realVal w v)
    (hw_hi : ∀ v, realVal w v ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)))
    (hw2 : 2 ≤ CMGold.nrm w) (hz : 2 ≤ z) (hzy : z ≤ y) :
    let C_cong : ℝ := 500 * (1 + 1 / cmin7 ^ 2)
    ((chenBadK w z y).card : ℝ) ≤
      2 * Real.log (CMGold.nrm w : ℝ) +
      (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) +
      (C_cong * kBallConst) * (y : ℝ) +
      (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
        (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by
  intro C_cong
  set B3 := (boxWPrimes w).filter (fun p => ∃ r ∈ kPrimeFactors w, r ∣ w - p)
  set B4 := (boxWPrimes w).filter (fun p => ∃ q ∈ kPrimeAnnulus z y, q ^ 2 ∣ w - p)
  have hsub : chenBadK w z y ⊆ B3 ∪ B4 := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpB, h3 | h4⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpB, h3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpB, h4⟩)
  have hcard_split : ((chenBadK w z y).card : ℝ) ≤ (B3.card : ℝ) + (B4.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Bound B3 ≤ 2 * log N(w) using primary_injOn_embBox on boxW w
  have hB3 : (B3.card : ℝ) ≤ 2 * Real.log (CMGold.nrm w : ℝ) := by
    have hinj_box : Set.InjOn primary (boxW w : Set (𝓞 K7)) :=
      primary_injOn_embBox (fun v => by unfold boxWLo; have := hw_tp v; positivity)
        (fun v => by unfold boxWLo boxWHi; linarith [hw_tp v])
    have hcard : B3.card ≤ (kPrimeFactors w).card := by
      refine Finset.card_le_card_of_injOn primary ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, B3, Finset.mem_filter] at hp ⊢
        rcases hp with ⟨hpB, r, hrw, hrdvd⟩
        have hr_m := mem_kPrimeFactors.1 hrw
        have hp_p : Prime p := (Finset.mem_filter.1 hpB).2
        have hrp : r ∣ p := by
          have hsub' : r ∣ w - (w - p) := dvd_sub hr_m.2.2 hrdvd
          simpa using hsub'
        obtain ⟨k, hk⟩ := hrp
        have hku : IsUnit k := by
          rcases hp_p.irreducible.isUnit_or_isUnit hk with h1 | h2
          · exact absurd h1 hr_m.2.1.2.not_isUnit
          · exact h2
        rcases hku with ⟨u, rfl⟩
        have hass : Associated p r := ⟨u⁻¹, by rw [hk, mul_assoc, Units.mul_inv, mul_one]⟩
        rw [associated_iff_primary_eq.1 hass, primary_eq_self hr_m.2.1.1]
        exact hrw
      · intro p₁ hp₁ p₂ hp₂ hp_eq
        refine hinj_box ?_ ?_ hp_eq
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).1
        · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).1
    have hcard_r : (B3.card : ℝ) ≤ ((kPrimeFactors w).card : ℝ) := by exact_mod_cast hcard
    exact hcard_r.trans (card_kPrimeFactors_le_two_mul_log hw2)
  -- Bound B4 via card_embBox_cong_approx and sum_kPrimeAnnulus_inv_sq_le
  have hB4 : (B4.card : ℝ) ≤
      (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) +
      (C_cong * kBallConst) * (y : ℝ) +
      (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
        (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by
    have h1 : B4 ⊆ (kPrimeAnnulus z y).biUnion
        (fun q => (boxW w).filter (fun p => primary (q ^ 2) ∣ p - w)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpB, q, hq, hdvd⟩
      refine Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hpB).1, ?_⟩⟩
      have hneg : p - w = -(w - p) := by ring
      rw [hneg]
      exact (primary_associated (q ^ 2)).dvd_iff_dvd_left.2 (dvd_neg.2 hdvd)
    have hsum_r : (B4.card : ℝ) ≤
        ∑ q ∈ kPrimeAnnulus z y,
          (((boxW w).filter (fun p => primary (q ^ 2) ∣ p - w)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    let S : ℝ := (2 / 10000 : ℝ) * cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))
    have hcmax_pos := cmax7_pos
    have hcmin_pos := cmin7_pos
    have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
    have hS_sq_le : S ^ 2 ≤ cmax7 ^ 2 * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) := by
      have hS_le : S ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by
        dsimp only [S]
        have hnn : 0 ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by positivity
        linarith only [hnn]
      have hpow : (cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))) ^ 2 =
          cmax7 ^ 2 * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      exact (pow_le_pow_left₀ hS_nn hS_le 2).trans_eq hpow
    have hLU : ∀ v, boxWLo w v ≤ boxWHi w v ∧ boxWHi w v - boxWLo w v ≤ S := by
      intro v
      refine ⟨by unfold boxWLo boxWHi; linarith [hw_tp v], ?_⟩
      have hsub_v : boxWHi w v - boxWLo w v = (2 / 10000 : ℝ) * realVal w v := by
        unfold boxWHi boxWLo; ring
      rw [hsub_v]
      have hmul := mul_le_mul_of_nonneg_left (hw_hi v) (by norm_num : (0 : ℝ) ≤ 2 / 10000)
      dsimp only [S]
      linarith only [hmul]
    have hCcong_nn : 0 ≤ C_cong := by dsimp only [C_cong]; positivity
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hterm : ∀ q ∈ kPrimeAnnulus z y,
        (((boxW w).filter (fun p => primary (q ^ 2) ∣ p - w)).card : ℝ) ≤
          (CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) +
          C_cong +
          (C_cong * cmax7 ^ 2) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by
      intro q hq
      rcases mem_kPrimeAnnulus.1 hq with ⟨hqp, hq_ge, _⟩
      have hq0 : q ≠ 0 := isPrimary_ne_zero hqp.1
      have hd_p : IsPrimary (primary (q ^ 2)) := isPrimary_primary (pow_ne_zero 2 hq0)
      have hnrm_d : (CMGold.nrm (primary (q ^ 2)) : ℝ) = (CMGold.nrm q : ℝ) ^ 2 := by
        rw [nrm_primary, nrm_pow]; push_cast; rfl
      have hcong := (abs_le.1 (card_embBox_cong_approx hS_nn hLU hd_p w)).2
      change (((boxW w).filter (fun p => primary (q ^ 2) ∣ p - w)).card : ℝ) - _ ≤ _ at hcong
      rw [prod_boxW_width hw_tp, hnrm_d] at hcong
      have hmain_le : ((2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)) /
          (7 * ((CMGold.nrm q : ℝ) ^ 2)) ≤
          (CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) := by
        have hrew : ((2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)) / (7 * ((CMGold.nrm q : ℝ) ^ 2)) =
            ((2 / 10000 : ℝ) ^ 3 / 7) * ((CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2)) := by ring
        rw [hrew]
        have hnn : 0 ≤ (CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) := by positivity
        have hc1 : ((2 / 10000 : ℝ) ^ 3 / 7) ≤ 1 := by norm_num
        nlinarith only [hnn, hc1]
      have hz_le_rpow : (z : ℝ) ≤ (((CMGold.nrm q : ℝ) ^ 2) ^ (2 / (3 : ℝ))) := by
        have hpow : (((CMGold.nrm q : ℝ) ^ 2) ^ (2 / (3 : ℝ))) =
            (CMGold.nrm q : ℝ) ^ (4 / (3 : ℝ)) := by
          rw [← Real.rpow_natCast (CMGold.nrm q : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
        rw [hpow]
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        have h1 : (z : ℝ) ≤ (z : ℝ) ^ (4 / (3 : ℝ)) := by
          conv_lhs => rw [← Real.rpow_one (z : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num)
        have h2 : (z : ℝ) ^ (4 / (3 : ℝ)) ≤ (CMGold.nrm q : ℝ) ^ (4 / (3 : ℝ)) :=
          Real.rpow_le_rpow hz_pos.le (by exact_mod_cast hq_ge) (by norm_num)
        exact h1.trans h2
      have hdiv_le : S ^ 2 / (((CMGold.nrm q : ℝ) ^ 2) ^ (2 / (3 : ℝ))) ≤
          (cmax7 ^ 2 * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ))) / (z : ℝ) :=
        div_le_div₀ (by positivity) hS_sq_le hz_pos hz_le_rpow
      have hmul_c := mul_le_mul_of_nonneg_left hdiv_le hCcong_nn
      have hrew_c : C_cong * ((cmax7 ^ 2 * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ))) / (z : ℝ)) =
          (C_cong * cmax7 ^ 2) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by ring
      change (((boxW w).filter (fun p => primary (q ^ 2) ∣ p - w)).card : ℝ) -
          (2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ) / (7 * (CMGold.nrm q : ℝ) ^ 2) ≤
        C_cong * (1 + S ^ 2 / ((CMGold.nrm q : ℝ) ^ 2) ^ (2 / (3 : ℝ))) at hcong
      linarith only [hcong, hmain_le, hmul_c, hrew_c]
    have hsum_bd := hsum_r.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd
    have hp1 : ∑ q ∈ kPrimeAnnulus z y, (CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) ≤
        (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) := by
      have hrew : ∑ q ∈ kPrimeAnnulus z y, (CMGold.nrm w : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) =
          (CMGold.nrm w : ℝ) * ∑ q ∈ kPrimeAnnulus z y, (1 : ℝ) / ((CMGold.nrm q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have hinv := sum_kPrimeAnnulus_inv_sq_le z y hz hzy
      have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (CMGold.nrm w))
      have hrew2 : (CMGold.nrm w : ℝ) * (4 * kBallConst / (z : ℝ)) =
          (4 * kBallConst) * (CMGold.nrm w : ℝ) / (z : ℝ) := by ring
      linarith only [hmul, hrew2]
    have hann_card : ((kPrimeAnnulus z y).card : ℝ) ≤ kBallConst * (y : ℝ) := by
      have hsub_y : kPrimeAnnulus z y ⊆ kPrimaryBall y := fun q hq => by
        rcases mem_kPrimeAnnulus.1 hq with ⟨hqp, _, hq_lt⟩
        exact mem_kPrimaryBall.2 ⟨hqp.1, hq_lt.le⟩
      have hle : ((kPrimeAnnulus z y).card : ℝ) ≤ ((kPrimaryBall y).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_y
      exact hle.trans (card_kPrimaryBall_le y)
    have hp2 : ∑ _q ∈ kPrimeAnnulus z y, C_cong ≤ (C_cong * kBallConst) * (y : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hann_card hCcong_nn
      linarith only [hmul,
        (show kBallConst * (y : ℝ) * C_cong = (C_cong * kBallConst) * (y : ℝ) by ring)]
    have hp3 : ∑ _q ∈ kPrimeAnnulus z y,
          (C_cong * cmax7 ^ 2) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) ≤
        (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
          (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hann_card
        (by positivity : 0 ≤ (C_cong * cmax7 ^ 2) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ))
      have hrew2 : (kBallConst * (y : ℝ)) *
          ((C_cong * cmax7 ^ 2) * (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ)) =
        (C_cong * kBallConst * cmax7 ^ 2) * (y : ℝ) *
          (CMGold.nrm w : ℝ) ^ (2 / (3 : ℝ)) / (z : ℝ) := by ring
      linarith only [hmul, hrew2]
    linarith only [hsum_bd, hp1, hp2, hp3]
  linarith only [hcard_split, hB3, hB4]

/-! ### Section 4: Exact Closed-Form Chen Integrals and Positive Margin `≥ 1 / 50` -/

/-- Exact Chen bucket parameters: `u_lo = 3333/10000`, `T_lo = 1249/10000`, `T_hi = 3334/10000`. -/
def chenULo : ℝ := 3333 / 10000
def chenTLo : ℝ := 1249 / 10000
def chenTHi : ℝ := 3334 / 10000

/-- Inner Chen integrand factor `g_chen(t) = log((1 - t - u_lo) / u_lo) / (1 - t)`. -/
def chenOuterFn (t : ℝ) : ℝ :=
  Real.log ((1 - t - chenULo) / chenULo) / (1 - t)

/-- Elementary cubic upper bound `log y ≤ (y - 1) - (y - 1)^2 / 2 + (y - 1)^3 / 3` for `y ≥ 1`. -/
lemma log_le_cubic {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ (y - 1) - (y - 1) ^ 2 / 2 + (y - 1) ^ 3 / 3 := by
  let h : ℝ → ℝ := fun t => (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3 - Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt h ((t - 1) ^ 3 / t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith only [show (1 : ℝ) ≤ t from ht]
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      have hd : HasDerivAt (fun x : ℝ => x - 1) (1 - 0) t :=
        (hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))
      convert hd using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) ((2 * (t - 1) ^ 1 * 1) / 2) t :=
      (h1.pow 2).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 3 / 3) ((3 * (t - 1) ^ 2 * 1) / 3) t :=
      (h1.pow 3).div_const 3
    have h4 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have htot := ((h1.sub h2).add h3).sub h4
    convert htot using 1
    field_simp [ht_pos.ne']; ring
  have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hderiv t ht1).deriv]
        exact div_nonneg (pow_nonneg (by linarith only [ht1]) 3) (by linarith only [ht1])
  have hle := hmono Set.self_mem_Ici hy hy
  dsimp only [h] at hle
  have h0 : (1 - 1) - (1 - 1) ^ 2 / 2 + (1 - 1) ^ 3 / 3 - Real.log 1 = 0 := by
    rw [Real.log_one]; ring
  linarith only [hle, h0]

/-- Exact evaluation of the Term 2 integral: `4 * ∫_{T_lo}^{T_hi} dt / (t * (4 - 8 * t))`. -/
lemma chen_term2_integral_eq :
    4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) =
      Real.log ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) := by
  let F : ℝ → ℝ := fun t => Real.log (t / (1 - 2 * t))
  have hlo : chenTLo ≤ chenTHi := by unfold chenTLo chenTHi; norm_num
  have hderiv : ∀ t ∈ Set.uIcc chenTLo chenTHi, HasDerivAt F (4 * ((1 / (4 - 8 * t)) / t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hlo] at ht
    have ht_lo : 1249 / 10000 ≤ t := ht.1
    have ht_hi : t ≤ 3334 / 10000 := ht.2
    have ht_pos : 0 < t := by linarith only [ht_lo]
    have h1m2t : 0 < 1 - 2 * t := by linarith only [ht_hi]
    have hd_den : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - 2 * x) (0 - 2 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)
      convert h using 1; ring
    have hd_q : HasDerivAt (fun x : ℝ => x / (1 - 2 * x))
        ((1 * (1 - 2 * t) - t * (-2)) / (1 - 2 * t) ^ 2) t :=
      (hasDerivAt_id' t).div hd_den h1m2t.ne'
    have hd_log := hd_q.log (div_pos ht_pos h1m2t).ne'
    convert hd_log using 1
    rw [show 4 - 8 * t = 4 * (1 - 2 * t) by ring]
    field_simp [ht_pos.ne', h1m2t.ne']; ring
  have hcont : ContinuousOn (fun t : ℝ => 4 * ((1 / (4 - 8 * t)) / t)) (Set.uIcc chenTLo chenTHi) := by
    rw [Set.uIcc_of_le hlo]
    refine continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun t ht => by
        change 4 - 8 * t ≠ 0
        have : t ≤ 3334 / 10000 := ht.2; linarith only [this]).div continuousOn_id
      fun t ht => by
        change t ≠ 0
        have : 1249 / 10000 ≤ t := ht.1; linarith only [this])
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [← Real.log_div]
  · unfold chenTHi; norm_num
  · unfold chenTLo; norm_num

/-- Exact evaluation of the Term 3 inner integral for `t₁ ∈ [chenTLo, chenTHi]`. -/
lemma chen_term3_inner_integral_eq {t₁ : ℝ} (ht₁_lo : chenTLo ≤ t₁) (ht₁_hi : t₁ ≤ chenTHi) :
    ∫ t₂ in chenULo..((1 - t₁) / 2), (1 / (1 - t₁ - t₂)) / t₂ = chenOuterFn t₁ := by
  have _ := ht₁_lo
  have hlo : chenULo ≤ (1 - t₁) / 2 := by
    unfold chenULo chenTHi at *; linarith only [ht₁_hi]
  have h1mt₁ : 0 < 1 - t₁ := by unfold chenTHi at ht₁_hi; linarith only [ht₁_hi]
  let F : ℝ → ℝ := fun t₂ => Real.log (t₂ / (1 - t₁ - t₂)) / (1 - t₁)
  have hderiv : ∀ t₂ ∈ Set.uIcc chenULo ((1 - t₁) / 2),
      HasDerivAt F ((1 / (1 - t₁ - t₂)) / t₂) t₂ := by
    intro t₂ ht₂
    rw [Set.uIcc_of_le hlo] at ht₂
    have ht₂_pos : 0 < t₂ := by unfold chenULo at ht₂; linarith only [ht₂.1]
    have hden_pos : 0 < 1 - t₁ - t₂ := by linarith only [ht₂.2, h1mt₁]
    have hd_den : HasDerivAt (fun x : ℝ => 1 - t₁ - x) (-1) t₂ := by
      have h : HasDerivAt (fun x : ℝ => 1 - t₁ - x) (0 - 1) t₂ :=
        (hasDerivAt_const t₂ (1 - t₁)).sub (hasDerivAt_id' t₂)
      convert h using 1; ring
    have hd_q : HasDerivAt (fun x : ℝ => x / (1 - t₁ - x))
        ((1 * (1 - t₁ - t₂) - t₂ * (-1)) / (1 - t₁ - t₂) ^ 2) t₂ :=
      (hasDerivAt_id' t₂).div hd_den hden_pos.ne'
    have hd_f := (hd_q.log (div_pos ht₂_pos hden_pos).ne').div_const (1 - t₁)
    convert hd_f using 1
    field_simp [ht₂_pos.ne', hden_pos.ne', h1mt₁.ne']; ring
  have hcont : ContinuousOn (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂)
      (Set.uIcc chenULo ((1 - t₁) / 2)) := by
    rw [Set.uIcc_of_le hlo]
    refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t₂ ht₂ => by
      change 1 - t₁ - t₂ ≠ 0; linarith only [ht₂.2, h1mt₁]).div continuousOn_id fun t₂ ht₂ => by
        change t₂ ≠ 0; unfold chenULo at ht₂; linarith only [ht₂.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F, chenOuterFn]
  have htop : (1 - t₁) / 2 / (1 - t₁ - (1 - t₁) / 2) = 1 := by
    have : 1 - t₁ - (1 - t₁) / 2 = (1 - t₁) / 2 := by ring
    rw [this, div_self (by positivity)]
  rw [htop, Real.log_one, zero_div, zero_sub, ← neg_div, ← Real.log_inv, inv_div]

/-- Exact positive Chen constant margin:
`log 9 - 4 * I₂ - (1002001 / 1000000) * I_chen ≥ 1 / 50`. -/
theorem chen_integral_margin :
    (1 / 50 : ℝ) ≤
      Real.log 9 - 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) -
        (1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) := by
  have hlo : chenTLo ≤ chenTHi := by unfold chenTLo chenTHi; norm_num
  have hdiff_ge : (402 / 1000 : ℝ) ≤
      Real.log 9 - 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) := by
    rw [chen_term2_integral_eq, ← Real.log_div (by norm_num) (by unfold chenTLo chenTHi; norm_num)]
    have hexp_le : Real.exp (402 / 1000 : ℝ) ≤
        9 / ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) := by
      have hb := Real.exp_bound (x := (402 / 1000 : ℝ)) (n := 5) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      unfold chenTLo chenTHi
      norm_num at hup ⊢
      linarith only [hup]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hlog
  let d : ℝ → ℝ := fun t => (chenTHi - t) / chenULo
  let Q : ℝ → ℝ := fun t => d t - (d t) ^ 2 / 2 + (d t) ^ 3 / 3
  let A : ℝ := Q 0
  let B : ℝ := -(20 / 3 : ℝ)
  let q3 : ℝ := -(1 / 3 : ℝ) / chenULo ^ 3
  let q2 : ℝ := -(1 / 2 : ℝ) / chenULo ^ 2 + chenTHi / chenULo ^ 3
  let D_c : ℝ := -q3
  let C_c : ℝ := -q2 - q3
  have hQ_pf : ∀ t ∈ Set.Icc chenTLo chenTHi,
      Q t / (t * (1 - t)) = A / t + B / (1 - t) + C_c + D_c * t := by
    intro t ht
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    dsimp only [Q, d, A, B, C_c, D_c, q2, q3]
    unfold chenULo chenTHi
    field_simp [ht_pos.ne', h1mt.ne']
    ring
  have hchen_le_Q : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤
      ∫ t in chenTLo..chenTHi, (A / t + B / (1 - t) + C_c + D_c * t) := by
    have hcont1 : ContinuousOn (fun t : ℝ => chenOuterFn t / t) (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) fun t ht => by
        change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2]).div continuousOn_id fun t ht => by
          change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]
      exact ContinuousOn.log
        (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const _)
        fun t ht => by
          unfold chenULo chenTHi at *; linarith only [ht.2]
    have hcont2 : ContinuousOn (fun t : ℝ => A / t + B / (1 - t) + C_c + D_c * t)
        (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (((continuousOn_const.div continuousOn_id fun t ht => by
        change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2])).add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)
    refine intervalIntegral.integral_mono_on hlo
      hcont1.intervalIntegrable hcont2.intervalIntegrable fun t ht => ?_
    rw [← hQ_pf t ht]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have hy_ge1 : 1 ≤ (1 - t - chenULo) / chenULo := by
      unfold chenULo chenTHi at *; linarith only [ht.2]
    have hy_sub : (1 - t - chenULo) / chenULo - 1 = d t := by
      dsimp only [d]; unfold chenULo chenTHi; ring
    have hlog_bd := log_le_cubic hy_ge1
    rw [hy_sub] at hlog_bd
    dsimp only [chenOuterFn]
    rw [div_div, mul_comm (1 - t) t]
    exact div_le_div_of_nonneg_right hlog_bd (mul_pos ht_pos h1mt).le
  have hQ_int : ∫ t in chenTLo..chenTHi, (A / t + B / (1 - t) + C_c + D_c * t) =
      A * Real.log (chenTHi / chenTLo) + B * Real.log ((1 - chenTLo) / (1 - chenTHi)) +
        C_c * (chenTHi - chenTLo) + (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2) := by
    let G : ℝ → ℝ := fun t => A * Real.log t - B * Real.log (1 - t) + C_c * t + (D_c / 2) * t ^ 2
    have hderiv : ∀ t ∈ Set.uIcc chenTLo chenTHi,
        HasDerivAt G (A / t + B / (1 - t) + C_c + D_c * t) t := by
      intro t ht
      rw [Set.uIcc_of_le hlo] at ht
      have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
      have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
      have h1 : HasDerivAt (fun x : ℝ => A * Real.log x) (A * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul A
      have h2 : HasDerivAt (fun x : ℝ => B * Real.log (1 - x)) (B * ((-1) / (1 - t))) t := by
        have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          have h : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          convert h using 1; ring
        exact (hd.log h1mt.ne').const_mul B
      have h3 : HasDerivAt (fun x : ℝ => C_c * x) (C_c * 1) t := (hasDerivAt_id' t).const_mul C_c
      have h4 : HasDerivAt (fun x : ℝ => (D_c / 2) * x ^ 2) ((D_c / 2) * (2 * t ^ 1)) t := by
        have h : HasDerivAt (fun x : ℝ => (D_c / 2) * x ^ 2)
            ((D_c / 2) * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1)) t :=
          ((hasDerivAt_id' t).pow 2).const_mul (D_c / 2)
        convert h using 1; push_cast; ring
      have htot := ((h1.sub h2).add h3).add h4
      convert htot using 1
      field_simp [ht_pos.ne', h1mt.ne']; ring
    have hcont : ContinuousOn (fun t : ℝ => A / t + B / (1 - t) + C_c + D_c * t)
        (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (((continuousOn_const.div continuousOn_id fun t ht => by
        change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2])).add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [G]
    have hl1 : Real.log (chenTHi / chenTLo) = Real.log chenTHi - Real.log chenTLo :=
      Real.log_div (by unfold chenTHi; norm_num) (by unfold chenTLo; norm_num)
    have hl2 : Real.log ((1 - chenTLo) / (1 - chenTHi)) =
        Real.log (1 - chenTLo) - Real.log (1 - chenTHi) :=
      Real.log_div (by unfold chenTLo; norm_num) (by unfold chenTHi; norm_num)
    rw [hl1, hl2]; ring
  have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 983 / 1000 := by
    have hexp : chenTHi / chenTLo ≤ Real.exp (983 / 1000 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (983 / 1000 : ℝ)) (by norm_num) 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      unfold chenTHi chenTLo; norm_num at h ⊢; linarith only [h]
    have hlog := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp
    rwa [Real.log_exp] at hlog
  have hlog_rb : (271 / 1000 : ℝ) ≤ Real.log ((1 - chenTLo) / (1 - chenTHi)) := by
    have hexp : Real.exp (271 / 1000 : ℝ) ≤ (1 - chenTLo) / (1 - chenTHi) := by
      have hb := Real.exp_bound (x := (271 / 1000 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      unfold chenTLo chenTHi; norm_num at hup ⊢; linarith only [hup]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  have hA_pos : 0 ≤ A := by dsimp only [A, Q, d]; unfold chenULo chenTHi; norm_num
  have hB_neg : B ≤ 0 := by dsimp only [B]; norm_num
  have hI_chen_le : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤
      A * (983 / 1000) + B * (271 / 1000) + C_c * (chenTHi - chenTLo) +
        (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2) := by
    refine hchen_le_Q.trans ?_
    rw [hQ_int]
    have h1 := mul_le_mul_of_nonneg_left hlog_ra hA_pos
    have h2 : B * Real.log ((1 - chenTLo) / (1 - chenTHi)) ≤ B * (271 / 1000) :=
      mul_le_mul_of_nonpos_left hlog_rb hB_neg
    linarith only [h1, h2]
  have hnum_bound : (1002001 / 1000000 : ℝ) *
      (A * (983 / 1000) + B * (271 / 1000) + C_c * (chenTHi - chenTLo) +
        (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2)) ≤ 382 / 1000 := by
    dsimp only [A, Q, d, B, C_c, D_c, q2, q3]
    unfold chenULo chenTLo chenTHi
    norm_num
  have hterm3_le : (1002001 / 1000000 : ℝ) *
      (∫ t in chenTLo..chenTHi, chenOuterFn t / t) ≤ 382 / 1000 :=
    (mul_le_mul_of_nonneg_left hI_chen_le (by norm_num)).trans hnum_bound
  linarith only [hdiff_ge, hterm3_le]

/-- Elementary upper bound `∫_{chenTLo}^{chenTHi} chenOuterFn t / t ≤ 1`. -/
lemma chen_outer_integral_le_one :
    ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤ 1 := by
  have hmar := chen_integral_margin
  have hlog9_le : Real.log (9 : ℝ) ≤ 23 / 10 := by
    have h1 : (9 : ℝ) ≤ Real.exp (23 / 10 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (23 / 10 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have h2 := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at h2
  have hI2_ge : (17 / 10 : ℝ) ≤ 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) := by
    rw [chen_term2_integral_eq]
    have hexp : Real.exp (17 / 10 : ℝ) ≤
        (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
      have hb := Real.exp_bound (x := (17 / 20 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      norm_num at hup
      have hsq : Real.exp (17 / 10 : ℝ) = (Real.exp (17 / 20 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hsq_le : (Real.exp (17 / 20 : ℝ)) ^ 2 ≤ (24 / 10 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [hup]) 2
      have hrat : (24 / 10 : ℝ) ^ 2 ≤
          (chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo)) := by
        unfold chenTLo chenTHi; norm_num
      linarith only [hsq, hsq_le, hrat]
    have h := Real.log_le_log (Real.exp_pos _) hexp; rwa [Real.log_exp] at h
  linarith only [hmar, hlog9_le, hI2_ge]

/-! ### Section 5: Eventual Parameter Bounds and `chenV` Comparison -/

/-- Sifting product `V_w(u) = ∏_{p ∈ chenSiftPrimes w u} (1 - 1 / (N(p) - 1))`. -/
def chenV (w : 𝓞 K7) (u : ℕ) : ℝ :=
  ∏ p ∈ chenSiftPrimes w u, (1 - 1 / ((CMGold.nrm p : ℝ) - 1))

lemma eventually_mul_rpow_le_rpow {α β : ℝ} (hαβ : α < β) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ α ≤ x ^ β := by
  have h1 := tendsto_rpow_atTop (sub_pos.2 hαβ)
  filter_upwards [h1.eventually (eventually_ge_atTop (max C 1)), eventually_ge_atTop (1 : ℝ)]
    with x hx h1x
  have hpos : 0 < x := by linarith only [h1x]
  have hsplit : x ^ β = x ^ (β - α) * x ^ α := by
    rw [← Real.rpow_add hpos]; congr 1; ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (le_trans (le_max_left C 1) hx) (Real.rpow_nonneg hpos.le α)

lemma eventually_log_rpow_le_rpow (B α : ℝ) (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ B ≤ x ^ α := by
  have hB' : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε : 0 < α / (2 * max B 1) := by positivity
  have hC : ∀ᶠ x : ℝ in atTop,
      ((1 / (α / (2 * max B 1))) ^ (max B 1)) * x ^ (α / 2) ≤ x ^ α :=
    eventually_mul_rpow_le_rpow (by linarith only [hα]) _
  filter_upwards [hC, eventually_ge_atTop (Real.exp 1)] with x hx hexp
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hlog_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
  have hlog_le : Real.log x ≤ (1 / (α / (2 * max B 1))) * x ^ (α / (2 * max B 1)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (α / (2 * max B 1)))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (α / (2 * max B 1)) * Real.log x ≤ x ^ (α / (2 * max B 1)) := by linarith only [h1]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hε, mul_comm]; exact h2
  calc (Real.log x) ^ B ≤ (Real.log x) ^ (max B 1) :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_max_left B 1)
    _ ≤ ((1 / (α / (2 * max B 1))) * x ^ (α / (2 * max B 1))) ^ (max B 1) :=
        Real.rpow_le_rpow (by linarith only [hlog_ge1]) hlog_le hB'.le
    _ = (1 / (α / (2 * max B 1))) ^ (max B 1) * x ^ (α / 2) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_mul hx_pos.le]
        congr 2; field_simp [hB'.ne']
    _ ≤ x ^ α := hx

/-- Unified eventual parameter bounds for any `(X, Xtilde)` with `X ≤ Xtilde ≤ (1002001/1000000) * X`,
`z = ⌊X^(1/8)⌋₊`, `z' = ⌊X^(1/4)⌋₊`, `y = ⌊((1003/1000) * X)^(1/3)⌋₊`, `D = √X / (log X)^B`. -/
lemma chen_param_asymptotics (B : ℝ) (hB : 1 ≤ B) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ (X Xtilde : ℕ), N ≤ X →
      X ≤ Xtilde → (Xtilde : ℝ) ≤ (1002001 / 1000000 : ℝ) * (X : ℝ) →
      ∀ (z z' y : ℕ) (D : ℝ),
      z = ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊ →
      z' = ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊ →
      y = ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊ →
      D = Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
      10 ≤ z ∧ z < z' ∧ z' < y ∧ y < X ∧ Xtilde < y ^ 3 ∧
      (9 * (X : ℝ)) ^ (1 / 10 : ℝ) ≤ (z : ℝ) ∧ (y : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) ∧
      (X : ℝ) ^ chenTLo ≤ (z : ℝ) ∧ (y : ℝ) ≤ (X : ℝ) ^ chenTHi ∧
      (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ) ∧ (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi ∧
      (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ) ∧
      Real.exp 2 ≤ (X : ℝ) ∧ 2 ≤ (X : ℝ) ^ chenTLo ∧ 2 ≤ (Xtilde : ℝ) ^ chenULo ∧
      1 ≤ ⌊D⌋₊ ∧ ⌊D⌋₊ ≤ X ∧ (z : ℝ) * (y : ℝ) ≤ D ∧ (z' : ℝ) ≤ D ∧
      ⌊D⌋₊ < z ^ 5 ∧ 10 * X < z ^ 9 ∧
      (4 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z : ℝ) ∧ Real.log D / Real.log (z : ℝ) ≤ 4 ∧
      (2 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z' : ℝ) ∧ Real.log D / Real.log (z' : ℝ) ≤ 2 ∧
      (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) ∧
      Real.log (z : ℝ) ≤ Real.log (X : ℝ) / 8 ∧
      (1 / 4 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) ∧
      Real.log (z' : ℝ) ≤ Real.log (X : ℝ) / 4 ∧
      Real.log (X : ℝ) / 8 ≤ Real.log (D / (y : ℝ)) ∧
      (∀ q : ℕ, z ≤ q → q < y →
        (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
          (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000)) := by
  have hBpos : 0 < B := by linarith only [hB]
  have hev_all : ∀ᶠ x : ℝ in atTop,
      Real.exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)) ≤ x ∧
      (Real.log x) ^ B ≤ x ^ (1 / 1000 : ℝ) ∧
      2 * (9 * x) ^ (1 / 10 : ℝ) ≤ x ^ (1 / 8 : ℝ) ∧
      2 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) ∧
      2 * x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) ∧
      2 * (2 * x) ^ chenTLo ≤ x ^ (1 / 8 : ℝ) ∧
      2 * ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ≤ x ^ chenTHi ∧
      2 * (2 * x) ^ chenULo ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ∧
      ((10025 / 10000 : ℝ) * x) ^ (1 / 3 : ℝ) + 1 ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) ∧
      11 * x ≤ x ^ (chenTLo * ((9 : ℕ) : ℝ)) ∧
      4 ≤ x ^ (1 / 100000 : ℝ) ∧
      1000 ≤ x ^ (1 / 8 : ℝ) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)) ≤ x :=
      eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ B ≤ x ^ (1 / 1000 : ℝ) :=
      eventually_log_rpow_le_rpow B (1 / 1000) (by norm_num)
    have h3 : ∀ᶠ x : ℝ in atTop, (2 * (9 : ℝ) ^ (1 / 10 : ℝ)) * x ^ (1 / 10 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h4 : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h5 : ∀ᶠ x : ℝ in atTop, 2 * x ^ (1 / 8 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
      eventually_mul_rpow_le_rpow (by norm_num) _
    have h6 : ∀ᶠ x : ℝ in atTop, (2 * (2 : ℝ) ^ chenTLo) * x ^ chenTLo ≤ x ^ (1 / 8 : ℝ) :=
      eventually_mul_rpow_le_rpow (by unfold chenTLo; norm_num) _
    have h7 : ∀ᶠ x : ℝ in atTop, (2 * (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) ≤ x ^ chenTHi :=
      eventually_mul_rpow_le_rpow (by unfold chenTHi; norm_num) _
    have h8 : ∀ᶠ x : ℝ in atTop,
        (2 * (2 : ℝ) ^ chenULo / (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ)) * x ^ chenULo ≤ x ^ (1 / 3 : ℝ) :=
      eventually_mul_rpow_le_rpow (by unfold chenULo; norm_num) _
    have h9 : ∀ᶠ x : ℝ in atTop,
        ((10025 / 10000 : ℝ) * x) ^ (1 / 3 : ℝ) + 1 ≤ ((1003 / 1000 : ℝ) * x) ^ (1 / 3 : ℝ) := by
      have hc : (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ) < (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      have hpos : 0 < (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) - (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ) :=
        sub_pos.2 hc
      have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).eventually
        (eventually_ge_atTop
          (1 / ((1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) - (10025 / 10000 : ℝ) ^ (1 / 3 : ℝ))))
      filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with x hx h1x
      rw [Real.mul_rpow (by norm_num) (by linarith only [h1x]),
        Real.mul_rpow (by norm_num) (by linarith only [h1x])]
      have hmul := (div_le_iff₀ hpos).1 hx
      nlinarith only [hmul]
    have h9b : ∀ᶠ x : ℝ in atTop, 11 * x ^ (1 : ℝ) ≤ x ^ (chenTLo * ((9 : ℕ) : ℝ)) :=
      eventually_mul_rpow_le_rpow (by unfold chenTLo; norm_num) _
    have h10 : ∀ᶠ x : ℝ in atTop, 4 ≤ x ^ (1 / 100000 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).eventually (eventually_ge_atTop 4)
    have h11 : ∀ᶠ x : ℝ in atTop, 1000 ≤ x ^ (1 / 8 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop 1000)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h9b, h10, h11] with
      x hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx9 hx9b hx10 hx11
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx1
    refine ⟨hx1, hx2, ?_, hx4, hx5, ?_, ?_, ?_, hx9, ?_, hx10, hx11⟩
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx3]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx6]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le]; linarith only [hx7]
    · rw [Real.mul_rpow (by norm_num) hx_pos.le, Real.mul_rpow (by norm_num) hx_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hx8
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1003 / 1000) (1 / 3 : ℝ))
      have hrew : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) *
          (2 * (2 : ℝ) ^ chenULo / (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) * x ^ chenULo) =
          2 * ((2 : ℝ) ^ chenULo * x ^ chenULo) := by
        have hp : (1003 / 1000 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hp]
      linarith only [hmul, hrew]
    · rwa [Real.rpow_one] at hx9b
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨X0, hX0⟩ := hev_all
  refine ⟨max 100 (⌈X0⌉₊ + 1), le_max_left _ _,
    fun X Xtilde hX_ge hX_le_Xt hXt_mar z z' y D hzeq hz'eq hyeq hDeq => ?_⟩
  subst hzeq hz'eq hyeq hDeq
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B
  have hX_ge_X0 : X0 ≤ (X : ℝ) := by
    have h1 : X0 ≤ (⌈X0⌉₊ : ℝ) := Nat.le_ceil X0
    have h2 : (⌈X0⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right 100 _) hX_ge; omega : ⌈X0⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx9b, hx10, hx11⟩ := hX0 (X : ℝ) hX_ge_X0
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx1
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ))
    linarith only [this, le_max_right (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)]) hx1
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := hX_gt1.le
  have hlogX_ge : max (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hx1; rwa [Real.log_exp] at this
  have hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_big]
  have hXt_ge_X : (X : ℝ) ≤ (Xtilde : ℝ) := by exact_mod_cast hX_le_Xt
  have hXt_le_2X : (Xtilde : ℝ) ≤ 2 * (X : ℝ) := by linarith only [hXt_mar, hX_pos]
  have hXt_pos : (0 : ℝ) < (Xtilde : ℝ) := lt_of_lt_of_le hX_pos hXt_ge_X
  have hlogXt_pos : 0 < Real.log (Xtilde : ℝ) :=
    lt_of_lt_of_le hlogX_pos (Real.log_le_log hX_pos hXt_ge_X)
  have hz_le : (z : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hz_ge_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
  have hz_ge_half : (X : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (z : ℝ) := by linarith only [hz_ge_sub, hx11]
  have hz_ge10 : 10 ≤ z := by
    have : (10 : ℝ) ≤ (z : ℝ) := by linarith only [hz_ge_half, hx11]
    exact_mod_cast this
  have hz'_le : (z' : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hz'_ge_sub : (X : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ (z' : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 4 : ℝ))]
  have hz'_ge_half : (X : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (z' : ℝ) := by
    linarith only [hz'_ge_sub, hx5, hx11]
  have hy_le : (y : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hy_ge_sub : ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) - 1 ≤ (y : ℝ) := by
    linarith only [Nat.lt_floor_add_one (((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ))]
  have hy_ge_half : ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) / 2 ≤ (y : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le (by linarith only [hX_pos]) (by norm_num)
    linarith only [hy_ge_sub, h1, hx4, hx5, hx11]
  have hz_lt_z' : z < z' := by
    have : (z : ℝ) < (z' : ℝ) := by linarith only [hz_le, hz'_ge_sub, hx5, hx11]
    exact_mod_cast this
  have hz'_lt_y : z' < y := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hX_pos.le (by linarith only [hX_pos]) (by norm_num)
    have : (z' : ℝ) < (y : ℝ) := by linarith only [hz'_le, hy_ge_sub, h1, hx4, hx5, hx11]
    exact_mod_cast this
  have hy_le_XTHi : (y : ℝ) ≤ (X : ℝ) ^ chenTHi :=
    hy_le.trans
      (by linarith only [hx7, (by positivity : 0 ≤ ((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ))])
  have hy_lt_X : y < X := by
    have h2 : (X : ℝ) ^ chenTHi < (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by unfold chenTHi; norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast (lt_of_le_of_lt hy_le_XTHi h2)
  have hXt_lt_y3 : Xtilde < y ^ 3 := by
    have h1 : ((10025 / 10000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := by
      linarith only [hx9, hy_ge_sub]
    have h2 := pow_le_pow_left₀ (by positivity) h1 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have h3 : (Xtilde : ℝ) < (10025 / 10000 : ℝ) * (X : ℝ) := by
      linarith only [hXt_mar, hX_pos]
    exact_mod_cast (lt_of_lt_of_le h3 h2)
  have h9X10_le_z : (9 * (X : ℝ)) ^ (1 / 10 : ℝ) ≤ (z : ℝ) := by
    have hnn : 0 ≤ (9 * (X : ℝ)) ^ (1 / 10 : ℝ) := by positivity
    linarith only [hx3, hz_ge_half, hnn]
  have hy_le_X910 : (y : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) :=
    hy_le_XTHi.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num))
  have hXtTLo_le_z : (Xtilde : ℝ) ^ chenTLo ≤ (z : ℝ) := by
    have h1 : (Xtilde : ℝ) ^ chenTLo ≤ (2 * (X : ℝ)) ^ chenTLo :=
      Real.rpow_le_rpow hXt_pos.le hXt_le_2X (by unfold chenTLo; norm_num)
    linarith only [h1, hx6, hz_ge_half]
  have hXTLo_le_z : (X : ℝ) ^ chenTLo ≤ (z : ℝ) :=
    (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTLo; norm_num)).trans hXtTLo_le_z
  have hy_le_XtTHi : (y : ℝ) ≤ (Xtilde : ℝ) ^ chenTHi :=
    hy_le_XTHi.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenTHi; norm_num))
  have hXtULo_le_y : (Xtilde : ℝ) ^ chenULo ≤ (y : ℝ) := by
    have h1 : (Xtilde : ℝ) ^ chenULo ≤ (2 * (X : ℝ)) ^ chenULo :=
      Real.rpow_le_rpow hXt_pos.le hXt_le_2X (by unfold chenULo; norm_num)
    linarith only [h1, hx8, hy_ge_half]
  have hExp2_le_X : Real.exp 2 ≤ (X : ℝ) :=
    (Real.exp_le_exp.2 (by linarith only [le_max_right (10 ^ 16 * (B + 1) ^ 2) (10 ^ 6 : ℝ)])).trans hx1
  have h2_le_XTLo : 2 ≤ (X : ℝ) ^ chenTLo := by
    have h1 : (X : ℝ) ^ (1 / 100000 : ℝ) ≤ (X : ℝ) ^ chenTLo :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTLo; norm_num)
    linarith only [hx10, h1]
  have h2_le_XtULo : 2 ≤ (Xtilde : ℝ) ^ chenULo := by
    have h1 : (X : ℝ) ^ chenTLo ≤ (X : ℝ) ^ chenULo :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTLo chenULo; norm_num)
    have h2 : (X : ℝ) ^ chenULo ≤ (Xtilde : ℝ) ^ chenULo :=
      Real.rpow_le_rpow hX_pos.le hXt_ge_X (by unfold chenULo; norm_num)
    linarith only [h2_le_XTLo, h1, h2]
  have hD_ge : (X : ℝ) ^ (499 / 1000 : ℝ) ≤ D := by
    dsimp only [D]
    rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hX_pos.le (499 / 1000 : ℝ))
    rw [← Real.rpow_add hX_pos, show (499 / 1000 : ℝ) + 1 / 1000 = 1 / 2 by norm_num] at hmul
    exact hmul
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hD_ge
  have hzy_le_D : (z : ℝ) * (y : ℝ) ≤ D := by
    have h1 : (z : ℝ) * (y : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ chenTHi :=
      mul_le_mul hz_le hy_le_XTHi (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _)
    rw [← Real.rpow_add hX_pos] at h1
    have h2 : (X : ℝ) ^ ((1 / 8 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num)
    exact h1.trans (h2.trans hD_ge)
  have hz'_le_D : (z' : ℝ) ≤ D := by
    have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    exact hz'_le.trans (h1.trans hD_ge)
  have hD_ge1 : 1 ≤ ⌊D⌋₊ :=
    (Nat.one_le_floor_iff D).2 (le_trans (by exact_mod_cast (by omega : 1 ≤ z')) hz'_le_D)
  have hD_le_X : ⌊D⌋₊ ≤ X := by
    have h1 : D ≤ (X : ℝ) := by
      dsimp only [D]
      have hlog1 : 1 ≤ (Real.log (X : ℝ)) ^ B :=
        Real.one_le_rpow (by linarith only [hlogX_big]) hBpos.le
      have hdiv : Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B ≤ Real.sqrt (X : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) hlog1
      have hsq : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨hX_pos.le, by nlinarith only [hX_ge1]⟩
      exact hdiv.trans hsq
    exact Nat.floor_le_of_le h1
  have hD_lt_z5 : ⌊D⌋₊ < z ^ 5 := by
    have hD_le_sqrt : D ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [D]
      rw [Real.sqrt_eq_rpow]
      exact div_le_self (Real.rpow_nonneg hX_pos.le _)
        (Real.one_le_rpow (by linarith only [hlogX_big]) hBpos.le)
    have h1 : ((X : ℝ) ^ chenTLo) ^ 5 ≤ (z : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hXTLo_le_z 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    have h2 : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) ^ (chenTLo * ((5 : ℕ) : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by unfold chenTLo; norm_num)
    have h3 : (⌊D⌋₊ : ℝ) < (z ^ 5 : ℕ) := by
      push_cast; exact (Nat.floor_le hD_pos.le).trans_lt (hD_le_sqrt.trans_lt (h2.trans_le h1))
    exact_mod_cast h3
  have h10X_lt_z9 : 10 * X < z ^ 9 := by
    have h1 : ((X : ℝ) ^ chenTLo) ^ 9 ≤ (z : ℝ) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hXTLo_le_z 9
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    have h2 : (10 * (X : ℝ)) < (z : ℝ) ^ 9 := by linarith only [hx9b, h1, hX_pos]
    exact_mod_cast h2
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) / 8 := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hlogz_ge : (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 8 : ℝ) / 2) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by positivity) hz_ge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    linarith only [h1, hlog2_le, hlogX_big]
  have hlogz'_le : Real.log (z' : ℝ) ≤ Real.log (X : ℝ) / 4 := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < z')) hz'_le
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hlogz'_ge : (1 / 4 - 1 / 1000000 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z' : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ (1 / 4 : ℝ) / 2) ≤ Real.log (z' : ℝ) :=
      Real.log_le_log (by positivity) hz'_ge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos] at h1
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    linarith only [h1, hlog2_le, hlogX_big]
  have hlogD_eq : Real.log D = Real.log (X : ℝ) / 2 - B * Real.log (Real.log (X : ℝ)) := by
    dsimp only [D]
    rw [Real.log_div (Real.sqrt_pos.2 hX_pos).ne' (Real.rpow_pos_of_pos hlogX_pos _).ne',
      Real.log_sqrt hX_pos.le, Real.log_rpow hlogX_pos]
  have hBll_le : B * Real.log (Real.log (X : ℝ)) ≤ (1 / 10000000 : ℝ) * Real.log (X : ℝ) := by
    have h1 : 10 ^ 16 * (B + 1) ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
    have hsq : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hlogX_pos)
      rw [Real.log_sqrt hlogX_pos.le] at h; linarith only [h]
    have hsq2 : (Real.sqrt (Real.log (X : ℝ))) ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlogX_pos.le
    have hB_le : 2 * B ≤ (1 / 10 ^ 7 : ℝ) * Real.sqrt (Real.log (X : ℝ)) := by
      have hsq_b : (2 * 10 ^ 7 * B) ^ 2 ≤ Real.log (X : ℝ) := by nlinarith only [h1, hBpos]
      have hsr := Real.sqrt_le_sqrt hsq_b
      rw [Real.sqrt_sq (by positivity)] at hsr
      linarith only [hsr]
    have hmul := mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg (Real.log (X : ℝ)))
    have hmul2 := mul_le_mul_of_nonneg_left hsq hBpos.le
    nlinarith only [hmul, hmul2, hsq2]
  have hBll_ge1 : (1 : ℝ) ≤ B * Real.log (Real.log (X : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (X : ℝ) := by
      have := Real.exp_one_lt_d9; linarith only [this, hlogX_big]
    have h2 : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    nlinarith only [hB, h2]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_big]
  have hlogz'_pos : 0 < Real.log (z' : ℝ) := by linarith only [hlogz'_ge, hlogX_big]
  have hs1_ge : (4 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z : ℝ) := by
    rw [le_div_iff₀ hlogz_pos, hlogD_eq]
    nlinarith only [hlogz_le, hBll_le, hlogX_big]
  have hs1_le : Real.log D / Real.log (z : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hlogz_pos, hlogD_eq]
    have hz_pos_r : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hdiff_z : Real.log (X : ℝ) / 8 - Real.log (z : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 8 : ℝ) := by
      have hl : Real.log ((X : ℝ) ^ (1 / 8 : ℝ)) = Real.log (X : ℝ) / 8 := by
        rw [Real.log_rpow hX_pos]; ring
      rw [← hl, ← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hz_pos_r.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) hz_pos_r)
      have h2 : (X : ℝ) ^ (1 / 8 : ℝ) / (z : ℝ) - 1 ≤ 1 / (z : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one hz_pos_r.ne', div_le_div_iff_of_pos_right hz_pos_r]
        linarith only [hz_ge_sub]
      have h3 : 1 / (z : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 8 : ℝ) := by
        rw [div_le_div_iff₀ hz_pos_r (Real.rpow_pos_of_pos hX_pos _)]
        linarith only [hz_ge_half]
      linarith only [h1, h2, h3]
    have hsmall : 2 / (X : ℝ) ^ (1 / 8 : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]; linarith only [hx11]
    linarith only [hdiff_z, hsmall, hBll_ge1]
  have hs2_ge : (2 - 1 / 100000 : ℝ) ≤ Real.log D / Real.log (z' : ℝ) := by
    rw [le_div_iff₀ hlogz'_pos, hlogD_eq]
    nlinarith only [hlogz'_le, hBll_le, hlogX_big]
  have hs2_le : Real.log D / Real.log (z' : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hlogz'_pos, hlogD_eq]
    have hz'_pos_r : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast (by omega : 0 < z')
    have hdiff_z' : Real.log (X : ℝ) / 4 - Real.log (z' : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 4 : ℝ) := by
      have hl : Real.log ((X : ℝ) ^ (1 / 4 : ℝ)) = Real.log (X : ℝ) / 4 := by
        rw [Real.log_rpow hX_pos]; ring
      rw [← hl, ← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hz'_pos_r.ne']
      have h1 := Real.log_le_sub_one_of_pos
        (div_pos (Real.rpow_pos_of_pos hX_pos (1 / 4 : ℝ)) hz'_pos_r)
      have h2 : (X : ℝ) ^ (1 / 4 : ℝ) / (z' : ℝ) - 1 ≤ 1 / (z' : ℝ) := by
        rw [sub_le_iff_le_add, div_add_one hz'_pos_r.ne', div_le_div_iff_of_pos_right hz'_pos_r]
        linarith only [hz'_ge_sub]
      have h3 : 1 / (z' : ℝ) ≤ 2 / (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ hz'_pos_r (Real.rpow_pos_of_pos hX_pos _)]
        linarith only [hz'_ge_half]
      linarith only [h1, h2, h3]
    have hsmall : 2 / (X : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 100 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]; linarith only [hx5, hx11]
    linarith only [hdiff_z', hsmall, hBll_ge1]
  have hlogDy : Real.log (X : ℝ) / 8 ≤ Real.log (D / (y : ℝ)) := by
    have hy_pos_r : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have h1 : (X : ℝ) ^ (1 / 8 : ℝ) ≤ D / (y : ℝ) := by
      rw [le_div_iff₀ hy_pos_r]
      have h2 : (X : ℝ) ^ (1 / 8 : ℝ) * (y : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ chenTHi :=
        mul_le_mul_of_nonneg_left hy_le_XTHi (Real.rpow_nonneg hX_pos.le _)
      rw [← Real.rpow_add hX_pos] at h2
      have h3 : (X : ℝ) ^ ((1 / 8 : ℝ) + chenTHi) ≤ (X : ℝ) ^ (499 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by unfold chenTHi; norm_num)
      exact h2.trans (h3.trans hD_ge)
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) h1
    rw [Real.log_rpow hX_pos] at h; linarith only [h]
  have hsqrt_q : ∀ q : ℕ, z ≤ q → q < y →
      (Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) + 1 : ℝ) ≤
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2 + 1 / 100000) := by
    intro q hqz hqy
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsqrt_eq : Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) =
        (Xtilde : ℝ) ^ ((1 - Real.log (q : ℝ) / Real.log (Xtilde : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hXt_pos hq_pos),
        Real.rpow_def_of_pos hXt_pos, Real.log_div hXt_pos.ne' hq_pos.ne']
      congr 1; field_simp [hlogXt_pos.ne']
    have hsqrt_ge1 : 1 ≤ Real.sqrt ((Xtilde : ℝ) / (q : ℝ)) := by
      rw [Real.one_le_sqrt, one_le_div hq_pos]
      exact_mod_cast (show q ≤ Xtilde by omega)
    have h4_Xt : (4 : ℝ) ≤ (Xtilde : ℝ) ^ (1 / 100000 : ℝ) :=
      hx10.trans (Real.rpow_le_rpow hX_pos.le hXt_ge_X (by norm_num))
    rw [Real.rpow_add hXt_pos, ← hsqrt_eq]
    nlinarith only [hsqrt_ge1, h4_Xt]
  exact ⟨hz_ge10, hz_lt_z', hz'_lt_y, hy_lt_X, hXt_lt_y3, h9X10_le_z, hy_le_X910,
    hXTLo_le_z, hy_le_XTHi, hXtTLo_le_z, hy_le_XtTHi, hXtULo_le_y, hExp2_le_X, h2_le_XTLo,
    h2_le_XtULo, hD_ge1, hD_le_X, hzy_le_D, hz'_le_D, hD_lt_z5, h10X_lt_z9, hs1_ge, hs1_le,
    hs2_ge, hs2_le, hlogz_ge, hlogz_le, hlogz'_ge, hlogz'_le, hlogDy, hsqrt_q⟩

/-- Lower bound on `chenV w z` and ratio upper bound `chenV w z' ≤ (1/2 + 1/5000) * chenV w z`. -/
lemma chen_V_bounds :
    ∃ c_M : ℝ, 0 < c_M ∧ ∃ N : ℕ, 1000000000 ≤ N ∧ ∀ w : 𝓞 K7,
      N ≤ CMGold.nrm w →
      let X : ℕ := boxWX w
      let z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
      let z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
      0 < chenV w z ∧
      c_M / Real.log (z : ℝ) ≤ chenV w z ∧
      chenV w z' ≤ (1 / 2 + 1 / 5000 : ℝ) * chenV w z := by
  obtain ⟨c_M, hcM, hlow⟩ := kMertens_prod_lower
  obtain ⟨C_m, hCm, hmert⟩ := kMertens_sum_inv_error
  obtain ⟨N₀, _, hpar⟩ := chen_param_asymptotics 1 le_rfl
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.exp (C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)) ≤ 1 + 1 / 10000 ∧
      160000 ≤ x ^ (1 / 8 : ℝ) / 2 := by
    have h1 : Tendsto
        (fun x : ℝ => Real.exp (C_m / ((1 / 8 - 1 / 1000000 : ℝ) * Real.log x)))
        atTop (nhds (Real.exp 0)) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hden : Tendsto (fun x : ℝ => (1 / 8 - 1 / 1000000 : ℝ) * Real.log x) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
      exact tendsto_const_nhds.div_atTop hden
    rw [Real.exp_zero] at h1
    have h1' := h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 1 + 1 / 10000))
    have h2' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (eventually_ge_atTop (320000 : ℝ))
    filter_upwards [h1', h2'] with x hx1 hx2
    exact ⟨hx1.le, by linarith only [hx2]⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  let N_req : ℕ := max 1000000000 (9 * max N₀ (⌈X1⌉₊ + 1))
  refine ⟨c_M, hcM, N_req, le_max_left _ _, fun w hw_ge => ?_⟩
  have hw_1e9 : 1000000000 ≤ CMGold.nrm w := le_trans (le_max_left _ _) hw_ge
  obtain ⟨_, hX_le_Xt, hXt_mar, _, hnw_le_9X⟩ := boxWX_scale_bounds hw_1e9
  set X : ℕ := boxWX w
  set Xtilde : ℕ := boxWXtilde w
  set z : ℕ := ⌊(X : ℝ) ^ (1 / 8 : ℝ)⌋₊
  set z' : ℕ := ⌊(X : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set y : ℕ := ⌊((1003 / 1000 : ℝ) * (X : ℝ)) ^ (1 / 3 : ℝ)⌋₊
  set D : ℝ := Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℝ)
  have hX_ge_max : max N₀ (⌈X1⌉₊ + 1) ≤ X := by
    have h1 : 9 * max N₀ (⌈X1⌉₊ + 1) ≤ CMGold.nrm w :=
      le_trans (le_max_right 1000000000 _) hw_ge
    omega
  have hp := hpar X Xtilde (le_trans (le_max_left _ _) hX_ge_max) hX_le_Xt hXt_mar
    z z' y D rfl rfl rfl rfl
  rcases hp with ⟨hz10, hz_lt_z', _, _, _, _, _, _, _, _, _, _, hExp2, _, _, _, _, _, _, _,
    h10X_lt_z9, _, _, _, _, hlogz_ge, hlogz_le, hlogz'_ge, hlogz'_le, _, _⟩
  have hX_ge_X1 : X1 ≤ (X : ℝ) := by
    have h1 : X1 ≤ (⌈X1⌉₊ : ℝ) := Nat.le_ceil X1
    have h2 : (⌈X1⌉₊ : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (by have := le_trans (le_max_right N₀ _) hX_ge_max; omega : ⌈X1⌉₊ ≤ X)
    linarith only [h1, h2]
  obtain ⟨hexp_Cm, hz_big⟩ := hX1 (X : ℝ) hX_ge_X1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 2) hExp2; rw [Real.log_exp] at this; linarith only [this]
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith only [hlogz_ge, hlogX_pos]
  have hlogz'_pos : 0 < Real.log (z' : ℝ) := by linarith only [hlogz'_ge, hlogX_pos]
  -- 1. Lower bound on chenV w z via kMertens_prod_lower
  have hsub_low : chenSiftPrimes w z ⊆ kPrimaryPrimes (z - 1) := Finset.filter_subset _ _
  have hfac_in : ∀ p ∈ kPrimaryPrimes (z - 1),
      0 < 1 - 1 / ((CMGold.nrm p : ℝ) - 1) ∧ 1 - 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 := by
    intro p hp
    have h3 : (3 : ℝ) ≤ (CMGold.nrm p : ℝ) := by
      exact_mod_cast nrm_prime_ge_three (mem_kPrimaryPrimes.1 hp).1.2
    have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    have h0 : 0 ≤ 1 / ((CMGold.nrm p : ℝ) - 1) := div_nonneg zero_le_one (by linarith only [h3])
    exact ⟨by linarith only [h1], by linarith only [h0]⟩
  have hV_ge_all : ∏ p ∈ kPrimaryPrimes (z - 1), (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) ≤
      chenV w z := by
    unfold chenV
    rw [← Finset.prod_sdiff hsub_low]
    have hdiff_le1 : ∏ p ∈ kPrimaryPrimes (z - 1) \ chenSiftPrimes w z,
        (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp => (hfac_in p (Finset.mem_sdiff.1 hp).1).1.le)
        (fun p hp => (hfac_in p (Finset.mem_sdiff.1 hp).1).2)
    have hV_nn : 0 ≤ ∏ p ∈ chenSiftPrimes w z, (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) :=
      Finset.prod_nonneg fun p hp => (hfac_in p (hsub_low hp)).1.le
    nlinarith only [hdiff_le1, hV_nn]
  have hV_low : c_M / Real.log (z : ℝ) ≤ chenV w z := (hlow z (by omega)).trans hV_ge_all
  have hV_pos : 0 < chenV w z := lt_of_lt_of_le (div_pos hcM hlogz_pos) hV_low
  -- 2. Ratio upper bound chenV w z' ≤ (1/2 + 1/5000) * chenV w z
  have hsub_zz' : chenSiftPrimes w z ⊆ chenSiftPrimes w z' := fun p hp => by
    rcases (mem_chenSiftPrimes (by omega)).1 hp with ⟨hpp, hlt, hnd⟩
    exact (mem_chenSiftPrimes (by omega)).2 ⟨hpp, by omega, hnd⟩
  have hsdiff_eq : chenSiftPrimes w z' \ chenSiftPrimes w z =
      (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w) := by
    ext p
    simp only [Finset.mem_sdiff, mem_chenSiftPrimes (by omega : 1 ≤ z'),
      mem_chenSiftPrimes (by omega : 1 ≤ z), Finset.mem_filter, mem_kPrimeAnnulus]
    constructor
    · rintro ⟨⟨hpp, hlt', hnd⟩, hnot⟩
      have hge : z ≤ CMGold.nrm p := by
        by_contra hlt; push Not at hlt; exact hnot ⟨hpp, hlt, hnd⟩
      exact ⟨⟨hpp, hge, hlt'⟩, hnd⟩
    · rintro ⟨⟨hpp, hge, hlt'⟩, hnd⟩
      exact ⟨⟨hpp, hlt', hnd⟩, fun ⟨_, hlt, _⟩ => by omega⟩
  have hV_split : chenV w z' =
      (∏ p ∈ (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w),
        (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) * chenV w z := by
    unfold chenV
    rw [← hsdiff_eq, Finset.prod_sdiff hsub_zz']
  have hann_split : (∏ p ∈ kPrimeAnnulus z z', (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) =
      (∏ p ∈ (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w),
        (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) *
      (∏ p ∈ (kPrimeAnnulus z z').filter (fun p => p ∣ w),
        (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (kPrimeAnnulus z z') (fun p => ¬ p ∣ w)]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_filter, not_not]
  have hann_le : ∏ p ∈ kPrimeAnnulus z z', (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) ≤
      (Real.log (z : ℝ) / Real.log (z' : ℝ)) * Real.exp (C_m / Real.log (z : ℝ)) := by
    have hpt : ∀ p ∈ kPrimeAnnulus z z',
        1 - 1 / ((CMGold.nrm p : ℝ) - 1) ≤ Real.exp (-(1 : ℝ) / (CMGold.nrm p : ℝ)) := by
      intro p hp
      have hge : (10 : ℝ) ≤ (CMGold.nrm p : ℝ) := by
        have := (mem_kPrimeAnnulus.1 hp).2.1; exact_mod_cast (by omega : 10 ≤ CMGold.nrm p)
      have h1 : 1 / (CMGold.nrm p : ℝ) ≤ 1 / ((CMGold.nrm p : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith only [hge]) (by linarith only [hge])
      have h2 := Real.add_one_le_exp (-(1 : ℝ) / (CMGold.nrm p : ℝ))
      have hneg : -(1 : ℝ) / (CMGold.nrm p : ℝ) = -(1 / (CMGold.nrm p : ℝ)) := by ring
      linarith only [h1, h2, hneg]
    have hprod_le : ∏ p ∈ kPrimeAnnulus z z', (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) ≤
        ∏ p ∈ kPrimeAnnulus z z', Real.exp (-(1 : ℝ) / (CMGold.nrm p : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) hpt
      have hge : (10 : ℝ) ≤ (CMGold.nrm p : ℝ) := by
        have := (mem_kPrimeAnnulus.1 hp).2.1; exact_mod_cast (by omega : 10 ≤ CMGold.nrm p)
      have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 9 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hge])
      linarith only [h1]
    rw [← Real.exp_sum] at hprod_le
    have hsum_neg : ∑ p ∈ kPrimeAnnulus z z', -(1 : ℝ) / (CMGold.nrm p : ℝ) =
        -(∑ p ∈ kPrimeAnnulus z z', (1 : ℝ) / (CMGold.nrm p : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_neg] at hprod_le
    have hm := (abs_le.1 (hmert z z' (by omega) hz_lt_z'.le)).1
    have hneg_le : -(∑ p ∈ kPrimeAnnulus z z', (1 : ℝ) / (CMGold.nrm p : ℝ)) ≤
        -Real.log (Real.log (z' : ℝ) / Real.log (z : ℝ)) + C_m / Real.log (z : ℝ) := by
      linarith only [hm]
    refine hprod_le.trans ((Real.exp_le_exp.2 hneg_le).trans ?_)
    rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hlogz'_pos hlogz_pos), inv_div]
  set S_div := (kPrimeAnnulus z z').filter (fun p => p ∣ w)
  have hSdiv_card : S_div.card ≤ 8 := by
    have hw0 : w ≠ 0 := (nrm_pos_iff w).1 (by omega)
    have hsub_pf : S_div ⊆ kPrimeFactors w := fun p hp => by
      have h1 := Finset.mem_filter.1 hp
      exact mem_kPrimeFactors.2 ⟨hw0, (mem_kPrimeAnnulus.1 h1.1).1, h1.2⟩
    have hpow : z ^ S_div.card ≤ CMGold.nrm w := by
      calc z ^ S_div.card = ∏ _p ∈ S_div, z := by simp
        _ ≤ ∏ p ∈ S_div, CMGold.nrm p :=
            Finset.prod_le_prod fun p hp => (mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hp).1).2.1
        _ ≤ ∏ p ∈ S_div, CMGold.nrm p ^ kVal w p := Finset.prod_le_prod fun p hp => by
            have hpm := mem_kPrimeFactors.1 (hsub_pf hp)
            have hv : 1 ≤ kVal w p := (kVal_pos_iff hw0 hpm.2.1.2).2 hpm.2.2
            calc CMGold.nrm p = CMGold.nrm p ^ 1 := (pow_one _).symm
              _ ≤ CMGold.nrm p ^ kVal w p :=
                  Nat.pow_le_pow_right (by have := nrm_prime_ge_two hpm.2.1.2; omega) hv
        _ ≤ ∏ p ∈ kPrimeFactors w, CMGold.nrm p ^ kVal w p := by
            rw [← Finset.prod_sdiff hsub_pf]
            have h1 : 1 ≤ ∏ p ∈ kPrimeFactors w \ S_div, CMGold.nrm p ^ kVal w p :=
              Finset.one_le_prod fun p hp =>
                Nat.one_le_pow _ _
                  (by have := nrm_prime_ge_two (mem_kPrimeFactors.1 (Finset.mem_sdiff.1 hp).1).2.1.2; omega)
            exact Nat.le_mul_of_pos_left _ h1
        _ = CMGold.nrm w := (nrm_eq_prod_kPrimeFactors hw0).symm
    have hlt : CMGold.nrm w < z ^ 9 := by omega
    by_contra hgt; push Not at hgt
    have hge9 : z ^ 9 ≤ z ^ S_div.card := Nat.pow_le_pow_right (by omega) hgt
    omega
  have hz_ge_160k : (160000 : ℝ) ≤ (z : ℝ) := by
    have hz_ge_sub : (X : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (z : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 8 : ℝ))]
    linarith only [hz_ge_sub, hz_big]
  have hSdiv_ge : (1 - 1 / 10000 : ℝ) ≤ ∏ p ∈ S_div, (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
    have hpt : ∀ p ∈ S_div, (1 - 2 / (z : ℝ) : ℝ) ≤ 1 - 1 / ((CMGold.nrm p : ℝ) - 1) := by
      intro p hp
      have hge : (z : ℝ) ≤ (CMGold.nrm p : ℝ) := by
        exact_mod_cast (mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hp).1).2.1
      have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / ((z : ℝ) - 1) :=
        one_div_le_one_div_of_le (by linarith only [hz_ge_160k]) (by linarith only [hge])
      have h2 : 1 / ((z : ℝ) - 1) ≤ 2 / (z : ℝ) := by
        rw [div_le_div_iff₀ (by linarith only [hz_ge_160k]) (by linarith only [hz_ge_160k])]
        linarith only [hz_ge_160k]
      linarith only [h1, h2]
    have hbase_nn : (0 : ℝ) ≤ 1 - 2 / (z : ℝ) := by
      have : 2 / (z : ℝ) ≤ 1 / 80000 := by
        rw [div_le_iff₀ (by linarith only [hz_ge_160k])]; linarith only [hz_ge_160k]
      linarith only [this]
    have hbase_le1 : 1 - 2 / (z : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 2 / (z : ℝ) := by positivity
      linarith only [this]
    have hprod_ge : (1 - 2 / (z : ℝ)) ^ S_div.card ≤
        ∏ p ∈ S_div, (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hbase_nn) hpt
    have hpow_ge : (1 - 2 / (z : ℝ)) ^ 8 ≤ (1 - 2 / (z : ℝ)) ^ S_div.card :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hSdiv_card
    have h2z : 2 / (z : ℝ) ≤ 1 / 80000 := by
      rw [div_le_iff₀ (by linarith only [hz_ge_160k])]; linarith only [hz_ge_160k]
    have hnum : (1 - 1 / 10000 : ℝ) ≤ (1 - 1 / 80000 : ℝ) ^ 8 := by norm_num
    have h8 : (1 - 1 / 80000 : ℝ) ^ 8 ≤ (1 - 2 / (z : ℝ)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [h2z]) 8
    exact hnum.trans (h8.trans (hpow_ge.trans hprod_ge))
  have hlog_ratio : Real.log (z : ℝ) / Real.log (z' : ℝ) ≤ 1 / 2 + 1 / 100000 := by
    rw [div_le_iff₀ hlogz'_pos]
    nlinarith only [hlogz_le, hlogz'_ge, hlogX_pos]
  have hexp_le : Real.exp (C_m / Real.log (z : ℝ)) ≤ 1 + 1 / 10000 := by
    refine (Real.exp_le_exp.2 (div_le_div_of_nonneg_left hCm.le
      (by linarith only [hlogX_pos] : 0 < (1 / 8 - 1 / 1000000 : ℝ) * Real.log (X : ℝ))
      hlogz_ge)).trans hexp_Cm
  have hprod_notw_le : ∏ p ∈ (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w),
      (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) ≤ 1 / 2 + 1 / 5000 := by
    have hmul_le : (∏ p ∈ (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w),
        (1 - 1 / ((CMGold.nrm p : ℝ) - 1))) * (1 - 1 / 10000 : ℝ) ≤
        (1 / 2 + 1 / 100000) * (1 + 1 / 10000) := by
      have hnn_notw : 0 ≤ ∏ p ∈ (kPrimeAnnulus z z').filter (fun p => ¬ p ∣ w),
          (1 - 1 / ((CMGold.nrm p : ℝ) - 1)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hge : (10 : ℝ) ≤ (CMGold.nrm p : ℝ) := by
          have := (mem_kPrimeAnnulus.1 (Finset.mem_filter.1 hp).1).2.1
          exact_mod_cast (by omega : 10 ≤ CMGold.nrm p)
        have h1 : 1 / ((CMGold.nrm p : ℝ) - 1) ≤ 1 / 9 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hge])
        linarith only [h1]
      have h1 := mul_le_mul_of_nonneg_left hSdiv_ge hnn_notw
      rw [← hann_split] at h1
      have h2 := mul_le_mul hlog_ratio hexp_le (Real.exp_pos _).le (by norm_num)
      exact h1.trans (hann_le.trans h2)
    nlinarith only [hmul_le]
  refine ⟨hV_pos, hV_low, ?_⟩
  rw [hV_split]
  exact mul_le_mul_of_nonneg_right hprod_notw_le hV_pos.le

end
end Shanks7
