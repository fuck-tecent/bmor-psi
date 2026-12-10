import Mathlib
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.GramCaseBS

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC Classical KcThm16.LatticeStrip KcThm16.ShortRect

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-! ## Section 4: Equations (C.17) and (C.11) -/

private theorem one_add_pow_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k - 1 ≤ (2 : ℝ) ^ k * x := by
  have strong (n : ℕ) : (1 + x) ^ n - 1 ≤ ((2 : ℝ) ^ n - 1) * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : (1 + x) ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith) n
      have hprod := mul_le_mul_of_nonneg_right hpow hx0
      rw [pow_succ, pow_succ]
      linarith only [ih, hprod]
  linarith only [strong k, hx0]

private theorem isActive_sqfree {lam : ℕ → ℝ} {H : ℕ} {Jp : Finset ℕ} {x : ℕ}
    (hH : 4 ≤ H) (hact : IsActiveProd lam H Jp x) : Squarefree x := by
  have hsp := factors_spec hact
  have hinj : Set.InjOn (factors lam H Jp x) (Jp : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hfeq => by
    by_contra hne
    have h1 := hsp.1 j₁ hj₁; have h2 := hsp.1 j₂ hj₂; rw [hfeq] at h1
    exact ADPARAMS_inInt_disjoint hH hne h1.2.2 h2.2.2
  rw [hsp.2]
  exact (ADPARAMS_sqfree_prod Jp (factors lam H Jp x) (fun j hj => (hsp.1 j hj).1) hinj).1

/-- Equation (C.17): divisors `e ∣ d` with `≤ 1` prime per interval `i ∈ P.Jp` number at most
`(J + 1)^k`, and for `J * exp(-firstScale) ≤ 1`, `∑_{e > 1} 1 / e ≤ 2^k * J * exp(-firstScale)`. -/
theorem divisor_card_and_recip_sum {d : ℕ} (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hd : IsProdCard P.lam P.H P.Jp P.Jn d)
    (hJexp : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1) :
    ∃ E : Finset ℕ,
      (∀ e : ℕ, e ∣ d → (∀ i ∈ P.Jp, (e.primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1) → e ∈ E) ∧
      E.card ≤ (P.Jn + 1) ^ P.k ∧
      (∑ e ∈ E.erase 1, (1 : ℝ) / (e : ℝ)) ≤ (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) := by
  obtain ⟨hd_sqf, hmem_d, hd_prod⟩ := prodcard_members hH hd
  let opts : P.Jp → Finset ℕ := fun i => insert 1 (members P.lam P.H d i.val)
  let piSet : Finset ((i : P.Jp) → ℕ) := Fintype.piFinset opts
  let prodOf : ((i : P.Jp) → ℕ) → ℕ := fun f => ∏ i : P.Jp, f i
  let E : Finset ℕ := piSet.image prodOf
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he_dvd he_one
    have hd_ne0 : d ≠ 0 := hd_sqf.ne_zero
    have he_sqf : Squarefree e := hd_sqf.squarefree_of_dvd he_dvd
    have he_ne0 : e ≠ 0 := he_sqf.ne_zero
    have hdis_e : Set.PairwiseDisjoint (P.Jp : Set ℕ) (fun i => e.primeFactors.filter (inIntP P.lam P.H i)) := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun p hpi hpj =>
        ADPARAMS_inInt_disjoint hH hij (Finset.mem_filter.mp hpi).2.2.2 (Finset.mem_filter.mp hpj).2.2.2
    have hdis_d : Set.PairwiseDisjoint (P.Jp : Set ℕ) (members P.lam P.H d) := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun q hqi hqj =>
        ADPARAMS_inInt_disjoint hH hij (Finset.mem_filter.mp hqi).2.2.2 (Finset.mem_filter.mp hqj).2.2.2
    have hd_pf : d.primeFactors = P.Jp.biUnion (members P.lam P.H d) := by
      have heq : d = ∏ q ∈ P.Jp.biUnion (members P.lam P.H d), q := by
        rw [Finset.prod_biUnion hdis_d]; exact hd_prod
      have hpr : ∀ q ∈ P.Jp.biUnion (members P.lam P.H d), q.Prime := fun q hq => by
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq; exact (Finset.mem_filter.mp hj).2.1
      have h1 := (ADPARAMS_sqfree_prod _ id hpr (Set.injOn_id _)).2.1
      simp only [id_eq, Finset.image_id] at h1; rwa [← heq] at h1
    have hpf_cov : e.primeFactors = P.Jp.biUnion (fun i => e.primeFactors.filter (inIntP P.lam P.H i)) := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hp
        have hpd : p ∈ d.primeFactors := Nat.primeFactors_mono he_dvd hd_ne0 hp
        rw [hd_pf] at hpd
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpd
        exact ⟨i, hi, hp, (Finset.mem_filter.mp hpi).2⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    let f : (i : P.Jp) → ℕ := fun i =>
      if h : (e.primeFactors.filter (inIntP P.lam P.H i.val)).Nonempty then h.choose else 1
    refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · dsimp only [f, opts]
      split_ifs with hne
      · apply Finset.mem_insert_of_mem
        set p := hne.choose
        obtain ⟨hpe, hpi⟩ := Finset.mem_filter.mp hne.choose_spec
        have hpd : p ∈ d.primeFactors := Nat.primeFactors_mono he_dvd hd_ne0 hpe
        rw [hd_pf] at hpd
        obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hpd
        have hji : j = i.val := by
          by_contra hne'
          exact ADPARAMS_inInt_disjoint hH hne' (Finset.mem_filter.mp hpj).2.2.2 hpi.2.2
        exact hji ▸ hpj
      · exact Finset.mem_insert_self 1 _
    · have hprod_i : ∀ i : P.Jp, ∏ p ∈ e.primeFactors.filter (inIntP P.lam P.H i.val), p = f i := by
        intro i; dsimp only [f]
        split_ifs with hne
        · have hcard1 : (e.primeFactors.filter (inIntP P.lam P.H i.val)).card = 1 :=
            le_antisymm (he_one i.val i.property) (Finset.card_pos.mpr hne)
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
          have hch : hne.choose = q := Finset.mem_singleton.mp (hq ▸ hne.choose_spec)
          calc ∏ p ∈ e.primeFactors.filter (inIntP P.lam P.H i.val), p
              = ∏ p ∈ ({q} : Finset ℕ), p := by rw [hq]
            _ = q := Finset.prod_singleton _ _
            _ = hne.choose := hch.symm
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      calc prodOf f = ∏ i : P.Jp, ∏ p ∈ e.primeFactors.filter (inIntP P.lam P.H i.val), p :=
            Finset.prod_congr rfl fun i _ => (hprod_i i).symm
        _ = ∏ i ∈ P.Jp, ∏ p ∈ e.primeFactors.filter (inIntP P.lam P.H i), p :=
            Finset.prod_coe_sort P.Jp (fun i => ∏ p ∈ e.primeFactors.filter (inIntP P.lam P.H i), p)
        _ = ∏ p ∈ P.Jp.biUnion (fun i => e.primeFactors.filter (inIntP P.lam P.H i)), p :=
            (Finset.prod_biUnion hdis_e).symm
        _ = ∏ p ∈ e.primeFactors, p := by rw [← hpf_cov]
        _ = e := Nat.prod_primeFactors_of_squarefree he_sqf
  · calc E.card ≤ piSet.card := Finset.card_image_le
      _ = ∏ i : P.Jp, (opts i).card := Fintype.card_piFinset opts
      _ ≤ ∏ _i : P.Jp, (P.Jn + 1) := Finset.prod_le_prod' fun i _ => by
            dsimp only [opts]
            exact (Finset.card_insert_le 1 _).trans
              (by rw [(Finset.mem_powersetCard.mp (hmem_d i.val i.property)).2])
      _ = (P.Jn + 1) ^ P.k := by simp [Fintype.card_coe, hJ]
  · have h1_mem : 1 ∈ E := Finset.mem_image.mpr
      ⟨fun _ => 1, Fintype.mem_piFinset.mpr fun i => Finset.mem_insert_self 1 _, by simp [prodOf]⟩
    have hE_sum : (1 : ℝ) + ∑ e ∈ E.erase 1, (1 : ℝ) / (e : ℝ) = ∑ e ∈ E, (1 : ℝ) / (e : ℝ) := by
      have := Finset.add_sum_erase E (fun e : ℕ => (1 : ℝ) / (e : ℝ)) h1_mem
      simpa using this
    have hsum_le_pi : ∑ e ∈ E, (1 : ℝ) / (e : ℝ) ≤ ∑ f ∈ piSet, (1 : ℝ) / (prodOf f : ℝ) :=
      Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    have hpi_eq : ∑ f ∈ piSet, (1 : ℝ) / (prodOf f : ℝ) =
        ∏ i : P.Jp, ∑ p ∈ opts i, (1 : ℝ) / (p : ℝ) := by
      have hterm : ∀ f ∈ piSet, (1 : ℝ) / (prodOf f : ℝ) = ∏ i : P.Jp, ((1 : ℝ) / (f i : ℝ)) := by
        intro f _; dsimp only [prodOf]; rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        simp only [one_div]
      rw [Finset.sum_congr rfl hterm]; dsimp only [piSet]
      exact (Finset.prod_univ_sum opts (fun _ p => (1 : ℝ) / (p : ℝ))).symm
    have hper_i : ∀ i : P.Jp, ∑ p ∈ opts i, (1 : ℝ) / (p : ℝ) ≤
        1 + (P.Jn : ℝ) * Real.exp (-P.firstScale) := by
      intro i
      have h1_not : 1 ∉ members P.lam P.H d i.val := fun h =>
        Nat.not_prime_one (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      rw [show opts i = insert 1 (members P.lam P.H d i.val) from rfl, Finset.sum_insert h1_not]
      simp only [Nat.cast_one, div_one]
      have hsub : ∑ p ∈ members P.lam P.H d i.val, (1 : ℝ) / (p : ℝ) ≤
          ∑ _p ∈ members P.lam P.H d i.val, Real.exp (-P.firstScale) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpi := (Finset.mem_filter.mp hp).2
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (P.firstScale_le i.property)).trans hpi.2.2.1.le)
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp (hmem_d i.val i.property)).2, nsmul_eq_mul] at hsub
      linarith only [hsub]
    have hprod_le : ∏ i : P.Jp, ∑ p ∈ opts i, (1 : ℝ) / (p : ℝ) ≤
        (1 + (P.Jn : ℝ) * Real.exp (-P.firstScale)) ^ P.k := by
      calc _ ≤ ∏ _i : P.Jp, (1 + (P.Jn : ℝ) * Real.exp (-P.firstScale)) :=
            Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (fun i _ => hper_i i)
        _ = (1 + (P.Jn : ℝ) * Real.exp (-P.firstScale)) ^ P.k := by simp [Fintype.card_coe, hJ]
    have hpow_le := one_add_pow_sub_one_le (by positivity : 0 ≤ (P.Jn : ℝ) * Real.exp (-P.firstScale))
      hJexp P.k
    linarith

/-- Equation (C.11): active products `b' ∈ P.active` whose prime factors all lie in `P.stored n`
number at most `(P.support n).card ^ P.k`. -/
theorem stored_active_card_le (n : P.Memory) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) :
    (P.active.filter fun b' => ∀ p ∈ b'.primeFactors, p ∈ P.stored n).card ≤
      (P.support n).card ^ P.k := by
  let S := P.active.filter fun b' => ∀ p ∈ b'.primeFactors, p ∈ P.stored n
  let piSet := Fintype.piFinset (fun _ : P.Jp => P.stored n)
  let toF : ℕ → (i : P.Jp) → ℕ := fun b' i => factors P.lam P.H P.Jp b' i.val
  have hmaps : Set.MapsTo toF (S : Set ℕ) (piSet : Set _) := by
    intro b' hb'
    obtain ⟨hb'A, hb'st⟩ := Finset.mem_filter.mp hb'
    have hact := (Finset.mem_filter.mp hb'A).2
    refine Fintype.mem_piFinset.mpr fun i => hb'st _ ?_
    rw [factors_image hH hact]
    exact Finset.mem_image_of_mem _ i.property
  have hinj : Set.InjOn toF (S : Set ℕ) := by
    intro a ha b hb heq
    have ha' := (factors_spec (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2).2
    have hb' := (factors_spec (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2).2
    rw [ha', hb']
    refine Finset.prod_congr rfl fun i hi => congrFun heq ⟨i, hi⟩
  calc S.card ≤ piSet.card := Finset.card_le_card_of_injOn toF hmaps hinj
    _ = ∏ _i : P.Jp, (P.stored n).card := Fintype.card_piFinset _
    _ = (P.support n).card ^ P.k := by rw [P.stored_card]; simp [Fintype.card_coe, hJ]

/-! ## Section 5: Lemma C.2 — Full Gram row bound -/

set_option maxHeartbeats 1200000 in
/-- **Lemma C.2** (Karalis-Cleveland Zenodo v4, Appendix C):
There exist absolute constants `Y₀ ≥ 10^6` and `C_base > 0` such that whenever `P.Y ≥ Y₀`,
the interval-separation property `(C.1)` holds, and the saving condition `(C.2)` holds,
the Gram row sum `(P.gramPairs n r).card` is bounded by `(220 + 2 * 10^17 + C_base * 2^P.k) * P.Y`. -/
theorem gram_count_exists :
    ∃ Y₀ : ℕ, 10 ^ 6 ≤ Y₀ ∧ ∃ C_base : ℝ, 0 < C_base ∧
      ∀ (P : SMP) (n : P.Memory) (r : ↥P.states × ℕ) (hJp : P.Jp.Nonempty),
        4 ≤ P.H →
        ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r →
        4 * P.Y ≤ P.H →
        40 ≤ P.firstScale →
        Y₀ ≤ P.Y →
        (∀ x : ℕ, Squarefree x →
          (∀ p ∈ x.primeFactors, ∃ i ∈ P.Jp.erase (P.Jp.max' hJp), inIntP P.lam P.H i p) →
          (∀ i ∈ P.Jp.erase (P.Jp.max' hJp), (x.primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1) →
          (x : ℝ) ≤ Real.exp (P.logScale (P.Jp.max' hJp) / 3)) →
        ((P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1) →
        (((P.support n).card : ℝ) ^ P.k *
          ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1) →
        ((P.gramPairs n r).card : ℝ) ≤
          (220 + 2 * 10 ^ 17 + C_base * (2 : ℝ) ^ P.k) * (P.Y : ℝ) := by
  obtain ⟨Y₀, hY₀_106, C_B, hC_B, hCaseB⟩ := gram_diff_top_exists
  refine ⟨Y₀, hY₀_106, max (10 ^ 8) C_B, by positivity, ?_⟩
  intro P n r hJp hH sc hYH h40 hY₀ hC1 hJexp hC2
  set C₄ : ℝ := max (10 ^ 8) C_B
  set G_all := P.gramPairs n r
  by_cases hGe : G_all.Nonempty
  · obtain ⟨cr₀, hcr₀⟩ := hGe
    obtain ⟨_, hlr0, _⟩ := P.mem_gramPairs.mp hcr₀
    have hfr0 := P.rowColLive_data hH hlr0
    have hs : 0 < P.s := by linarith [sc.sRange.1]
    have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
    set i_max := P.Jp.max' hJp
    have himax_mem : i_max ∈ P.Jp := P.Jp.max'_mem hJp
    set d := r.2
    set b := r.1.val.2 / d
    set p_b := factors P.lam P.H P.Jp b i_max
    have hp_b_in : inIntP P.lam P.H i_max p_b := (factors_spec hfr0.hb_act).1 i_max himax_mem
    have hp_b_dvd : p_b ∣ b := factor_dvd hfr0.hb_act himax_mem
    -- Split G_all into 3 parts:
    -- G1: same top prime (factors b' i_max = p_b)
    -- G2: different top prime, d' = d
    -- G3: different top prime, d' ≠ d
    let isTopSame : ↥P.states × (↥P.states × ℕ) → Prop :=
      fun cr' => factors P.lam P.H P.Jp (cr'.2.1.val.2 / cr'.2.2) i_max = p_b
    let G1 := G_all.filter isTopSame
    let G_rest := G_all.filter fun cr' => ¬ isTopSame cr'
    let G2 := G_rest.filter fun cr' => cr'.2.2 = d
    let G3 := G_rest.filter fun cr' => cr'.2.2 ≠ d
    have hcard_split : (G_all.card : ℝ) = (G1.card : ℝ) + (G2.card : ℝ) + (G3.card : ℝ) := by
      have h1 := Finset.card_filter_add_card_filter_not (s := G_all) (p := isTopSame)
      have h2 := Finset.card_filter_add_card_filter_not (s := G_rest) (p := fun cr' => cr'.2.2 = d)
      have hnat : G_all.card = G1.card + G2.card + G3.card := by
        dsimp only [G1, G2, G3, G_rest] at h1 h2 ⊢; simp only [ne_eq] at h1 h2 ⊢; omega
      exact_mod_cast hnat
    -- Part 1: (C.10)
    have hG1 : (G1.card : ℝ) ≤ 132 * (P.Y : ℝ) :=
      P.gram_same_top_prime_le n r hH hYH sc.yOne hs h40 hJp
    -- Common set Bset of stored active products b'
    let Bset : Finset ℕ := P.active.filter fun b' => ∀ p ∈ b'.primeFactors, p ∈ P.stored n
    have hBset_card : (Bset.card : ℝ) ≤ ((P.support n).card : ℝ) ^ P.k := by
      exact_mod_cast P.stored_active_card_le n hH sc.card
    have hmaps_b' : ∀ cr' ∈ G_all, cr'.2.1.val.2 / cr'.2.2 ∈ Bset := by
      intro cr' hcr'
      have hfr' := P.rowColLive_data hH (P.mem_gramPairs.mp hcr').2.2
      exact Finset.mem_filter.mpr ⟨hfr'.hb_mem, fun p hp =>
        (P.stored_iff n p).mpr (by rw [(hfr'.hlines p hp).1]; exact Option.some_ne_none _)⟩
    -- Part 2: (C.14)
    have hG2 : (G2.card : ℝ) ≤ ((P.support n).card : ℝ) ^ P.k * (2 * 10 ^ 17 * (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by
      have hfib2 := Finset.sum_fiberwise_of_maps_to
        (g := fun cr' : ↥P.states × (↥P.states × ℕ) => cr'.2.1.val.2 / cr'.2.2)
        (s := G2) (t := Bset) (fun cr' h => hmaps_b' cr' (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1)
        (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib2
      rw [← hfib2, Nat.cast_sum]
      calc ∑ b' ∈ Bset, ((G2.filter fun cr' => cr'.2.1.val.2 / cr'.2.2 = b').card : ℝ)
          ≤ ∑ _b' ∈ Bset, (2 * 10 ^ 17 * (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by
            refine Finset.sum_le_sum fun b' _ => ?_
            by_cases hb'_eq : b' = b
            · subst hb'_eq
              have hemp : (G2.filter fun cr' => cr'.2.1.val.2 / cr'.2.2 = b).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro cr' hcr'
                obtain ⟨hcr'2, hbe⟩ := Finset.mem_filter.mp hcr'
                have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hcr'2).1).2
                exact hnot (by dsimp only [isTopSame]; rw [hbe])
              rw [hemp, Nat.cast_zero]; positivity
            · have hsub : G2.filter (fun cr' => cr'.2.1.val.2 / cr'.2.2 = b') ⊆
                  G_all.filter (fun cr' => cr'.2.2 = d ∧ cr'.2.1.val.2 / cr'.2.2 = b') := by
                intro cr' hcr'
                obtain ⟨hcr'2, hbe⟩ := Finset.mem_filter.mp hcr'
                obtain ⟨hcr'r, hde⟩ := Finset.mem_filter.mp hcr'2
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcr'r).1, hde, hbe⟩
              exact (by exact_mod_cast Finset.card_le_card hsub :
                ((G2.filter _).card : ℝ) ≤ _).trans (P.gram_same_shared_part_le n r b' hH sc hb'_eq)
        _ = (Bset.card : ℝ) * (2 * 10 ^ 17 * (P.Y : ℝ) ^ ((4 : ℝ) / 5)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hBset_card (by positivity)
    -- Part 3: different shared part (Cases A & B + (C.17))
    obtain ⟨Eset, hE_mem, hE_card, hE_recip⟩ := P.divisor_card_and_recip_sum hH sc.card hfr0.hd_card hJexp
    have hG3 : (G3.card : ℝ) ≤ ((P.support n).card : ℝ) ^ P.k * C₄ *
        ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) +
          (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) * (P.Y : ℝ)) := by
      have hmaps_be : ∀ cr' ∈ G3, (cr'.2.1.val.2 / cr'.2.2, d / d.gcd cr'.2.2) ∈ Bset ×ˢ Eset.erase 1 := by
        intro cr' hcr'
        obtain ⟨hcr'r, hne⟩ := Finset.mem_filter.mp hcr'
        have hcr'm := (Finset.mem_filter.mp hcr'r).1
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne
        exact Finset.mem_product.mpr ⟨hmaps_b' cr' hcr'm,
          Finset.mem_erase.mpr ⟨by have : 1 < d / d.gcd cr'.2.2 := hd'.he_gt1; omega,
            hE_mem _ hd'.he_dvd_d hd'.he_one_per_int⟩⟩
      have hfib3 := Finset.sum_fiberwise_of_maps_to
        (g := fun cr' : ↥P.states × (↥P.states × ℕ) => (cr'.2.1.val.2 / cr'.2.2, d / d.gcd cr'.2.2))
        (s := G3) (t := Bset ×ˢ Eset.erase 1) hmaps_be (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib3
      have hper_be : ∀ be ∈ Bset ×ˢ Eset.erase 1,
          ((G3.filter fun cr' => (cr'.2.1.val.2 / cr'.2.2, d / d.gcd cr'.2.2) = be).card : ℝ) ≤
            C₄ * ((P.Y : ℝ) ^ ((199 : ℝ) / 200) + (P.Y : ℝ) / (be.2 : ℝ)) := by
        intro ⟨b', e⟩ hbe
        set Fbe := G3.filter fun cr' => (cr'.2.1.val.2 / cr'.2.2, d / d.gcd cr'.2.2) = (b', e)
        by_cases hFe : Fbe.Nonempty
        · obtain ⟨cr₁, hcr₁⟩ := hFe
          obtain ⟨hcr₁3, hbe₁⟩ := Finset.mem_filter.mp hcr₁
          obtain ⟨hcr₁r, hne₁⟩ := Finset.mem_filter.mp hcr₁3
          obtain ⟨hcr₁m, hnot_top⟩ := Finset.mem_filter.mp hcr₁r
          have hb'₁ : cr₁.2.1.val.2 / cr₁.2.2 = b' := congrArg Prod.fst hbe₁
          have he₁ : d / d.gcd cr₁.2.2 = e := congrArg Prod.snd hbe₁
          obtain ⟨_, hlr₁, hlr₁'⟩ := P.mem_gramPairs.mp hcr₁m
          have hfr₁' := P.rowColLive_data hH hlr₁'
          have hd₁ := P.diff_shared_data hH hs hlr₁ hlr₁' hne₁
          have hsub : Fbe ⊆ G_all.filter fun cr' =>
              cr'.2.2 ≠ d ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ d / d.gcd cr'.2.2 = e := by
            intro cr' hcr'
            obtain ⟨hcr'3, hbe'⟩ := Finset.mem_filter.mp hcr'
            obtain ⟨hcr'r, hne'⟩ := Finset.mem_filter.mp hcr'3
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcr'r).1, hne',
              congrArg Prod.fst hbe', congrArg Prod.snd hbe'⟩
          -- Helper: exp(logScale i_max / 3) < p^(1/3) for any p in i_max
          have hexp_lt_p : ∀ p, inIntP P.lam P.H i_max p →
              Real.exp (P.logScale i_max / 3) < (p : ℝ) ^ ((1 : ℝ) / 3) := by
            intro p hp
            have h1 : Real.exp (P.logScale i_max / 3) = (Real.exp (P.logScale i_max)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.exp_mul, show P.logScale i_max * ((1 : ℝ) / 3) = P.logScale i_max / 3 by ring]
            rw [h1]; exact Real.rpow_lt_rpow (Real.exp_pos _).le hp.2.2.1 (by norm_num)
          -- Helper: if x is active on P.Jp and p = factors x i_max, then Y^(3/4) < p
          have hact_top_gt : ∀ x, x ∈ P.active →
              (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (factors P.lam P.H P.Jp x i_max : ℝ) := by
            intro x hx
            have hact := (Finset.mem_filter.mp hx).2
            have hxY : (P.Y : ℝ) ≤ (x : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
            set px := factors P.lam P.H P.Jp x i_max
            have hpx_in : inIntP P.lam P.H i_max px := (factors_spec hact).1 i_max himax_mem
            have hpx_dvd : px ∣ x := factor_dvd hact himax_mem
            have hx_sqf : Squarefree x := isActive_sqfree hH hact
            have hq_sqf : Squarefree (x / px) := hx_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpx_dvd)
            have hq_eq : x / px = ∏ i ∈ P.Jp.erase i_max, factors P.lam P.H P.Jp x i := by
              have hprod := (factors_spec hact).2
              have hm : px * (x / px) = px * ∏ i ∈ P.Jp.erase i_max, factors P.lam P.H P.Jp x i := by
                rw [Nat.mul_div_cancel' hpx_dvd]
                conv_lhs => rw [hprod]
                dsimp only [px]
                exact (Finset.mul_prod_erase P.Jp (fun i => factors P.lam P.H P.Jp x i) himax_mem).symm
              exact Nat.eq_of_mul_eq_mul_left hpx_in.1.pos hm
            have hq_pf : ∀ q ∈ (x / px).primeFactors, ∃ i ∈ P.Jp.erase i_max, inIntP P.lam P.H i q := by
              intro q hq
              have hq_x : q ∈ x.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpx_dvd) hx_sqf.ne_zero hq
              rw [factors_image hH hact] at hq_x
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq_x
              have hine : i ≠ i_max := by
                intro heq; subst heq
                have hq_dvd_q : px ∣ x / px := Nat.dvd_of_mem_primeFactors hq
                have hcop := (Nat.squarefree_mul_iff.mp
                  (show Squarefree (px * (x / px)) by rwa [Nat.mul_div_cancel' hpx_dvd])).1
                exact hpx_in.1.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hq_dvd_q)
              exact ⟨i, Finset.mem_erase.mpr ⟨hine, hi⟩, (factors_spec hact).1 i hi⟩
            have hq_one : ∀ i ∈ P.Jp.erase i_max,
                ((x / px).primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1 := by
              intro i hi
              have hsub' : (x / px).primeFactors.filter (inIntP P.lam P.H i) ⊆ {factors P.lam P.H P.Jp x i} := by
                intro q hq
                obtain ⟨hqm, hqi⟩ := Finset.mem_filter.mp hq
                have hqx := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpx_dvd) hx_sqf.ne_zero hqm
                rw [factors_image hH hact] at hqx
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqx
                have hij : j = i := by
                  by_contra hne'
                  exact ADPARAMS_inInt_disjoint hH hne' ((factors_spec hact).1 j hj).2.2 hqi.2.2
                rw [hij]; exact Finset.mem_singleton_self _
              exact (Finset.card_le_card hsub').trans (by simp)
            have hq_le : ((x / px : ℕ) : ℝ) < (px : ℝ) ^ ((1 : ℝ) / 3) :=
              (hC1 (x / px) hq_sqf hq_pf hq_one).trans_lt (hexp_lt_p px hpx_in)
            have hpx_pos : (0 : ℝ) < (px : ℝ) := by exact_mod_cast hpx_in.1.pos
            have hx_lt : (x : ℝ) < (px : ℝ) ^ ((4 : ℝ) / 3) := by
              have hx_mul : (x : ℝ) = (px : ℝ) * ((x / px : ℕ) : ℝ) := by
                exact_mod_cast (Nat.mul_div_cancel' hpx_dvd).symm
              rw [hx_mul]
              calc (px : ℝ) * ((x / px : ℕ) : ℝ) < (px : ℝ) * (px : ℝ) ^ ((1 : ℝ) / 3) :=
                    mul_lt_mul_of_pos_left hq_le hpx_pos
                _ = (px : ℝ) ^ ((4 : ℝ) / 3) := by
                    conv_lhs => lhs; rw [← Real.rpow_one (px : ℝ)]
                    rw [← Real.rpow_add hpx_pos, show (1 : ℝ) + (1 : ℝ) / 3 = (4 : ℝ) / 3 by norm_num]
            have hY_lt := hxY.trans_lt hx_lt
            have hpow := Real.rpow_lt_rpow hYpos.le hY_lt (by norm_num : (0 : ℝ) < 3 / 4)
            rwa [← Real.rpow_mul hpx_pos.le, show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num, Real.rpow_one] at hpow
          -- Case split: does e have a prime in interval i_max?
          by_cases he_top : ∃ p_e ∈ e.primeFactors, inIntP P.lam P.H i_max p_e
          · -- Case B!
            obtain ⟨p_e, hpe_mem, hpe_in⟩ := he_top
            have ha'1_mem : cr₁.1.val.2 / cr₁.2.2 ∈ P.active := hfr₁'.ha_mem
            have ha'1_act := hfr₁'.ha_act
            have hpe_dvd_e : p_e ∣ e := Nat.dvd_of_mem_primeFactors hpe_mem
            have hpe_dvd_a' : p_e ∣ cr₁.1.val.2 / cr₁.2.2 := hpe_dvd_e.trans (he₁ ▸ hd₁.he_dvd_a')
            have ha'_ne0 : cr₁.1.val.2 / cr₁.2.2 ≠ 0 := (isActive_sqfree hH ha'1_act).ne_zero
            have hpe_eq : factors P.lam P.H P.Jp (cr₁.1.val.2 / cr₁.2.2) i_max = p_e := by
              have hpa' : p_e ∈ (cr₁.1.val.2 / cr₁.2.2).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hpe_in.1, hpe_dvd_a', ha'_ne0⟩
              rw [factors_image hH ha'1_act] at hpa'
              obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hpa'
              have hj_eq : j = i_max := by
                by_contra hne'
                exact ADPARAMS_inInt_disjoint hH hne' ((factors_spec ha'1_act).1 j hj).2.2
                  (hjeq ▸ hpe_in).2.2
              rwa [hj_eq] at hjeq
            have hpe_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p_e : ℝ) := by
              rw [← hpe_eq]; exact hact_top_gt _ ha'1_mem
            set p' := factors P.lam P.H P.Jp b' i_max
            have hp'_in : inIntP P.lam P.H i_max p' := (factors_spec (hb'₁ ▸ hfr₁'.hb_act)).1 i_max himax_mem
            have hp'_dvd : p' ∣ b' := factor_dvd (hb'₁ ▸ hfr₁'.hb_act) himax_mem
            have hp'_gt : (P.Y : ℝ) ^ ((3 : ℝ) / 4) < (p' : ℝ) := hact_top_gt b' (hb'₁ ▸ hfr₁'.hb_mem)
            have hB := hCaseB P n r b' e p_e p' hH sc hY₀ hpe_in.1 hpe_dvd_e hpe_gt hp'_in.1 hp'_dvd hp'_gt
            have hFbe_le : (Fbe.card : ℝ) ≤ C_B * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
              (by exact_mod_cast Finset.card_le_card hsub : (Fbe.card : ℝ) ≤ _).trans hB
            have hC_le : C_B ≤ C₄ := le_max_right _ _
            calc (Fbe.card : ℝ) ≤ C₄ * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
                  hFbe_le.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
              _ ≤ C₄ * ((P.Y : ℝ) ^ ((199 : ℝ) / 200) + (P.Y : ℝ) / (e : ℝ)) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
          · -- Case A!
            push Not at he_top
            have he_small : (e : ℝ) < (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3) := by
              have ha'1_act := hfr₁'.ha_act
              have ha'_ne0 : cr₁.1.val.2 / cr₁.2.2 ≠ 0 := (isActive_sqfree hH ha'1_act).ne_zero
              have he_pf : ∀ p ∈ e.primeFactors, ∃ i ∈ P.Jp.erase i_max, inIntP P.lam P.H i p := by
                intro p hp
                have hpa' := Nat.primeFactors_mono (he₁ ▸ hd₁.he_dvd_a') ha'_ne0 hp
                rw [factors_image hH ha'1_act] at hpa'
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpa'
                have hine : i ≠ i_max := fun heq => he_top _ hp (heq ▸ (factors_spec ha'1_act).1 i hi)
                exact ⟨i, Finset.mem_erase.mpr ⟨hine, hi⟩, (factors_spec ha'1_act).1 i hi⟩
              have he_one' : ∀ i ∈ P.Jp.erase i_max, (e.primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1 :=
                fun i hi => (he₁ ▸ hd₁.he_one_per_int) i (Finset.mem_erase.mp hi).2
              have h1 := hC1 e (he₁ ▸ hd₁.hsq_e) he_pf he_one'
              have h2 := hexp_lt_p p_b hp_b_in
              have h3 : (p_b : ℝ) ≤ 4 * (P.Y : ℝ) := by
                have hb_le4Y : b ≤ 4 * P.Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0.hb_mem).1).2
                have hb_pos : 0 < b := Nat.pos_of_ne_zero (isActive_sqfree hH hfr0.hb_act).ne_zero
                exact_mod_cast (Nat.le_of_dvd hb_pos hp_b_dvd).trans hb_le4Y
              exact (h1.trans_lt h2).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num))
            have hbb'_small : ((b.gcd b' : ℕ) : ℝ) < (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3) := by
              have hb_ne0 : b ≠ 0 := (isActive_sqfree hH hfr0.hb_act).ne_zero
              have hg_sqf : Squarefree (b.gcd b') := hfr0.hb_sqf.squarefree_of_dvd (Nat.gcd_dvd_left b b')
              have hg_pf : ∀ p ∈ (b.gcd b').primeFactors, ∃ i ∈ P.Jp.erase i_max, inIntP P.lam P.H i p := by
                intro p hp
                have hpb := Nat.primeFactors_mono (Nat.gcd_dvd_left b b') hb_ne0 hp
                rw [factors_image hH hfr0.hb_act] at hpb
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpb
                have hine : i ≠ i_max := by
                  intro heq; subst heq
                  have hpb'_dvd : p_b ∣ b' := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right b b')
                  have hb'_ne0 : b' ≠ 0 := (isActive_sqfree hH (hb'₁ ▸ hfr₁'.hb_act)).ne_zero
                  have hpb'_mem : p_b ∈ b'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_b_in.1, hpb'_dvd, hb'_ne0⟩
                  rw [factors_image hH (hb'₁ ▸ hfr₁'.hb_act)] at hpb'_mem
                  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hpb'_mem
                  have hj_eq : j = i_max := by
                    by_contra hne'
                    exact ADPARAMS_inInt_disjoint hH hne'
                      ((factors_spec (hb'₁ ▸ hfr₁'.hb_act)).1 j hj).2.2 (hjeq ▸ hp_b_in).2.2
                  rw [hj_eq] at hjeq
                  exact hnot_top (by dsimp only [isTopSame]; rwa [hb'₁])
                exact ⟨i, Finset.mem_erase.mpr ⟨hine, hi⟩, (factors_spec hfr0.hb_act).1 i hi⟩
              have hg_one : ∀ i ∈ P.Jp.erase i_max,
                  ((b.gcd b').primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1 := by
                intro i hi
                have hsub' : (b.gcd b').primeFactors.filter (inIntP P.lam P.H i) ⊆
                    {factors P.lam P.H P.Jp b i} := by
                  intro q hq
                  obtain ⟨hqm, hqi⟩ := Finset.mem_filter.mp hq
                  have hqb := Nat.primeFactors_mono (Nat.gcd_dvd_left b b') hb_ne0 hqm
                  rw [factors_image hH hfr0.hb_act] at hqb
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqb
                  have hij : j = i := by
                    by_contra hne'
                    exact ADPARAMS_inInt_disjoint hH hne' ((factors_spec hfr0.hb_act).1 j hj).2.2 hqi.2.2
                  rw [hij]; exact Finset.mem_singleton_self _
                exact (Finset.card_le_card hsub').trans (by simp)
              have h1 := hC1 (b.gcd b') hg_sqf hg_pf hg_one
              have h2 := hexp_lt_p p_b hp_b_in
              have h3 : (p_b : ℝ) ≤ 4 * (P.Y : ℝ) := by
                have hb_le4Y : b ≤ 4 * P.Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0.hb_mem).1).2
                exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hb_ne0) hp_b_dvd).trans hb_le4Y
              exact (h1.trans_lt h2).trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _) h3 (by norm_num))
            have hA := P.gram_diff_not_top_le n r b' e hH sc (hY₀_106.trans hY₀) he_small hbb'_small
            have hFbe_le := (by exact_mod_cast Finset.card_le_card hsub : (Fbe.card : ℝ) ≤ _).trans hA
            exact hFbe_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, Nat.cast_zero]; positivity
      rw [← hfib3, Nat.cast_sum]
      calc ∑ be ∈ Bset ×ˢ Eset.erase 1,
              ((G3.filter fun cr' => (cr'.2.1.val.2 / cr'.2.2, d / d.gcd cr'.2.2) = be).card : ℝ)
          ≤ ∑ be ∈ Bset ×ˢ Eset.erase 1, C₄ * ((P.Y : ℝ) ^ ((199 : ℝ) / 200) + (P.Y : ℝ) / (be.2 : ℝ)) :=
            Finset.sum_le_sum hper_be
        _ = (Bset.card : ℝ) * ∑ e ∈ Eset.erase 1,
              C₄ * ((P.Y : ℝ) ^ ((199 : ℝ) / 200) + (P.Y : ℝ) / (e : ℝ)) := by
            rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Bset.card : ℝ) * C₄ * (((Eset.erase 1).card : ℝ) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) +
              (∑ e ∈ Eset.erase 1, (1 : ℝ) / (e : ℝ)) * (P.Y : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              show ∑ e ∈ Eset.erase 1, (P.Y : ℝ) / (e : ℝ) =
                (∑ e ∈ Eset.erase 1, (1 : ℝ) / (e : ℝ)) * (P.Y : ℝ) by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e _ => by ring]
            ring
        _ ≤ ((P.support n).card : ℝ) ^ P.k * C₄ *
              ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) +
                ((2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale)) * (P.Y : ℝ)) := by
            have hE_sub : ((Eset.erase 1).card : ℝ) ≤ (((P.Jn + 1) ^ P.k : ℕ) : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.erase_subset 1 Eset)).trans hE_card
            have hinner : ((Eset.erase 1).card : ℝ) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) +
                (∑ e ∈ Eset.erase 1, (1 : ℝ) / (e : ℝ)) * (P.Y : ℝ) ≤
                (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ ((199 : ℝ) / 200) +
                ((2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale)) * (P.Y : ℝ) := by
              exact add_le_add (mul_le_mul_of_nonneg_right hE_sub (by positivity))
                (mul_le_mul_of_nonneg_right hE_recip hYpos.le)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hBset_card (by positivity)) hinner
              (by positivity) (by positivity)
        _ = _ := by ring
    -- Combine Parts 1, 2, 3 using (C.2)
    have hY45 : (P.Y : ℝ) ^ ((4 : ℝ) / 5) = (P.Y : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by
      conv_lhs => rw [show (4 : ℝ) / 5 = 1 + -(1 : ℝ) / 5 by norm_num]
      rw [Real.rpow_add hYpos, Real.rpow_one]
    have hY199 : (P.Y : ℝ) ^ ((199 : ℝ) / 200) = (P.Y : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) := by
      conv_lhs => rw [show (199 : ℝ) / 200 = 1 + -(1 : ℝ) / 200 by norm_num]
      rw [Real.rpow_add hYpos, Real.rpow_one]
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ P.k := one_le_pow₀ (by norm_num)
    have hG2_Y : (G2.card : ℝ) ≤ (2 * 10 ^ 17) *
        (((P.support n).card : ℝ) ^ P.k * (P.Y : ℝ) ^ (-(1 : ℝ) / 5)) * (P.Y : ℝ) := by
      rw [hY45] at hG2
      have hrw : ((P.support n).card : ℝ) ^ P.k * (2 * 10 ^ 17 * ((P.Y : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) =
          (2 * 10 ^ 17) * (((P.support n).card : ℝ) ^ P.k * (P.Y : ℝ) ^ (-(1 : ℝ) / 5)) * (P.Y : ℝ) := by ring
      linarith only [hG2, hrw]
    have hG3_Y : (G3.card : ℝ) ≤ C₄ * (2 : ℝ) ^ P.k *
        (((P.support n).card : ℝ) ^ P.k *
          ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale))) * (P.Y : ℝ) := by
      rw [hY199] at hG3
      have h1 : (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * ((P.Y : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200)) +
          (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) * (P.Y : ℝ) ≤
          (2 : ℝ) ^ P.k * ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) * (P.Y : ℝ) := by
        set A : ℝ := (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) * (P.Y : ℝ)
        have hAnn : 0 ≤ A := by positivity
        have hAle : A ≤ (2 : ℝ) ^ P.k * A := le_mul_of_one_le_left hAnn h2k
        have hr1 : (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * ((P.Y : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200)) +
            (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) * (P.Y : ℝ) =
            A + (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) * (P.Y : ℝ) := by dsimp only [A]; ring
        have hr2 : (2 : ℝ) ^ P.k * ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) * (P.Y : ℝ) =
            (2 : ℝ) ^ P.k * A + (2 : ℝ) ^ P.k * (P.Jn : ℝ) * Real.exp (-P.firstScale) * (P.Y : ℝ) := by
          dsimp only [A]; ring
        linarith only [hAle, hr1, hr2]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((P.support n).card : ℝ) ^ P.k * C₄)
      have hrw : ((P.support n).card : ℝ) ^ P.k * C₄ *
          ((2 : ℝ) ^ P.k * ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) * (P.Y : ℝ)) =
          C₄ * (2 : ℝ) ^ P.k * (((P.support n).card : ℝ) ^ P.k *
            ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
              (P.Jn : ℝ) * Real.exp (-P.firstScale))) * (P.Y : ℝ) := by ring
      linarith only [hG3, h2, hrw]
    have hC2_split : ((P.support n).card : ℝ) ^ P.k *
        ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
          (P.Jn : ℝ) * Real.exp (-P.firstScale)) =
        ((P.support n).card : ℝ) ^ P.k * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) +
        ((P.support n).card : ℝ) ^ P.k *
          ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) := by ring
    have hm1 : ((P.support n).card : ℝ) ^ P.k * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 := by
      have hnn : 0 ≤ ((P.support n).card : ℝ) ^ P.k *
          ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
            (P.Jn : ℝ) * Real.exp (-P.firstScale)) := by positivity
      linarith only [hC2, hC2_split, hnn]
    have hm2 : ((P.support n).card : ℝ) ^ P.k *
        ((((P.Jn + 1) ^ P.k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
          (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1 := by
      have hnn : 0 ≤ ((P.support n).card : ℝ) ^ P.k * (P.Y : ℝ) ^ (-(1 : ℝ) / 5) := by positivity
      linarith only [hC2, hC2_split, hnn]
    have hG2_fin : (G2.card : ℝ) ≤ 2 * 10 ^ 17 * (P.Y : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 17)) hYpos.le
      rw [mul_one] at hstep; linarith only [hG2_Y, hstep]
    have hG3_fin : (G3.card : ℝ) ≤ C₄ * (2 : ℝ) ^ P.k * (P.Y : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm2 (by positivity : 0 ≤ C₄ * (2 : ℝ) ^ P.k)) hYpos.le
      rw [mul_one] at hstep; linarith only [hG3_Y, hstep]
    have hrhs : (220 + 2 * 10 ^ 17 + C₄ * (2 : ℝ) ^ P.k) * (P.Y : ℝ) =
        220 * (P.Y : ℝ) + 2 * 10 ^ 17 * (P.Y : ℝ) + C₄ * (2 : ℝ) ^ P.k * (P.Y : ℝ) := by ring
    linarith only [hcard_split, hG1, hG2_fin, hG3_fin, hYpos, hrhs]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.card_empty, Nat.cast_zero]; positivity

end SMP

end

end KcThm26.CM.KcShiftSharp
