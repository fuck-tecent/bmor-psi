import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Interface
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PrepLemmas
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.SmoothPoisson
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.IncompleteKloosterman

















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section



section FouvrySplit

private def coversPair (U : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  p.1.primeFactors ⊆ U ∧ Disjoint p.2.primeFactors U

private lemma card_powerset_covering (P : Finset ℕ) (p : ℕ × ℕ)
    (hp1 : p.1.primeFactors ⊆ P) (hp2 : p.2.primeFactors ⊆ P)
    (hcop : Nat.Coprime p.1 p.2) (K : ℕ)
    (hk1 : p.1.primeFactors.card ≤ K) (hk2 : p.2.primeFactors.card ≤ K) :
    P.powerset.card ≤ (P.powerset.filter (fun U => coversPair U p)).card * 2 ^ (2 * K) := by
  have hdisj : Disjoint p.1.primeFactors p.2.primeFactors := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have hpr := Nat.prime_of_mem_primeFactors hr1
    have hd1 := Nat.dvd_of_mem_primeFactors hr1
    have hd2 := Nat.dvd_of_mem_primeFactors hr2
    exact hpr.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
  set Rest := P \ (p.1.primeFactors ∪ p.2.primeFactors)
  have hsub_union : p.1.primeFactors ∪ p.2.primeFactors ⊆ P := Finset.union_subset hp1 hp2
  have hcard_union : (p.1.primeFactors ∪ p.2.primeFactors).card =
      p.1.primeFactors.card + p.2.primeFactors.card := Finset.card_union_of_disjoint hdisj
  have hcard_rest : Rest.card + (p.1.primeFactors.card + p.2.primeFactors.card) = P.card := by
    rw [← hcard_union]
    exact Finset.card_sdiff_add_card_eq_card hsub_union

  set img := Rest.powerset.image (fun V => p.1.primeFactors ∪ V)
  have himg_sub : img ⊆ P.powerset.filter (fun U => coversPair U p) := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
    have hVR : V ⊆ Rest := Finset.mem_powerset.mp hV
    have hVP : V ⊆ P := hVR.trans Finset.sdiff_subset
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hp1 hVP), ?_, ?_⟩
    · exact Finset.subset_union_left
    · rw [Finset.disjoint_left]
      intro r hr2 hru
      rcases Finset.mem_union.mp hru with hr1 | hrV
      · exact Finset.disjoint_left.mp hdisj hr1 hr2
      · have hrRest := hVR hrV
        exact (Finset.mem_sdiff.mp hrRest).2 (Finset.mem_union_right _ hr2)
  have hinj : Set.InjOn (fun V => p.1.primeFactors ∪ V) Rest.powerset := by
    intro V₁ hV₁ V₂ hV₂ heq
    dsimp only at heq
    have hD1 : Disjoint p.1.primeFactors V₁ := by
      rw [Finset.disjoint_left]
      intro r hr1 hrV
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV₁ hrV)).2 (Finset.mem_union_left _ hr1)
    have hD2 : Disjoint p.1.primeFactors V₂ := by
      rw [Finset.disjoint_left]
      intro r hr1 hrV
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV₂ hrV)).2 (Finset.mem_union_left _ hr1)
    ext r
    constructor
    · intro hr
      have h1 : r ∈ p.1.primeFactors ∪ V₂ := heq ▸ Finset.mem_union_right _ hr
      rcases Finset.mem_union.mp h1 with hr1 | hr2
      · exact absurd hr (Finset.disjoint_left.mp hD1 hr1)
      · exact hr2
    · intro hr
      have h1 : r ∈ p.1.primeFactors ∪ V₁ := heq.symm ▸ Finset.mem_union_right _ hr
      rcases Finset.mem_union.mp h1 with hr1 | hr2
      · exact absurd hr (Finset.disjoint_left.mp hD2 hr1)
      · exact hr2
  have hcard_cov : 2 ^ Rest.card ≤ (P.powerset.filter (fun U => coversPair U p)).card := by
    calc 2 ^ Rest.card
        = Rest.powerset.card := (Finset.card_powerset Rest).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (P.powerset.filter (fun U => coversPair U p)).card := Finset.card_le_card himg_sub
  rw [Finset.card_powerset]
  have hexp : P.card ≤ Rest.card + 2 * K := by omega
  calc 2 ^ P.card
      ≤ 2 ^ (Rest.card + 2 * K) := Nat.pow_le_pow_right (by decide) hexp
    _ = 2 ^ Rest.card * 2 ^ (2 * K) := pow_add 2 Rest.card (2 * K)
    _ ≤ (P.powerset.filter (fun U => coversPair U p)).card * 2 ^ (2 * K) :=
        Nat.mul_le_mul_right _ hcard_cov

private lemma exists_good_cover (P : Finset ℕ) (R : Finset (ℕ × ℕ)) (K : ℕ)
    (hR : ∀ p ∈ R, p.1.primeFactors ⊆ P ∧ p.2.primeFactors ⊆ P ∧
      Nat.Coprime p.1 p.2 ∧ p.1.primeFactors.card ≤ K ∧ p.2.primeFactors.card ≤ K) :
    ∃ U ∈ P.powerset, R.card ≤ (R.filter (coversPair U)).card * 2 ^ (2 * K) := by
  have hdouble : ∑ U ∈ P.powerset, (R.filter (coversPair U)).card =
      ∑ p ∈ R, (P.powerset.filter (fun U => coversPair U p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge : P.powerset.card * R.card ≤
      (∑ U ∈ P.powerset, (R.filter (coversPair U)).card) * 2 ^ (2 * K) := by
    rw [hdouble, Finset.sum_mul]
    calc P.powerset.card * R.card
        = ∑ _p ∈ R, P.powerset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ R, (P.powerset.filter (fun U => coversPair U p)).card * 2 ^ (2 * K) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := hR p hp
          exact card_powerset_covering P p h1 h2 h3 K h4 h5
  by_contra hnone
  push Not at hnone
  have hlt : ∀ U ∈ P.powerset, (R.filter (coversPair U)).card * 2 ^ (2 * K) < R.card := hnone
  have hne : P.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset P⟩
  have hsum_lt : ∑ U ∈ P.powerset, (R.filter (coversPair U)).card * 2 ^ (2 * K) <
      ∑ _U ∈ P.powerset, R.card := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at hsum_lt
  omega

private lemma greedy_cover_steps (P : Finset ℕ) (K : ℕ) :
    ∀ (t : ℕ) (R : Finset (ℕ × ℕ)),
      (∀ p ∈ R, p.1.primeFactors ⊆ P ∧ p.2.primeFactors ⊆ P ∧
        Nat.Coprime p.1 p.2 ∧ p.1.primeFactors.card ≤ K ∧ p.2.primeFactors.card ≤ K) →
      ∃ (Us : List (Finset ℕ)) (Rem : Finset (ℕ × ℕ)),
        Us.length ≤ t ∧
        Rem ⊆ R ∧
        (∀ p ∈ R, p ∉ Rem → ∃ U ∈ Us, coversPair U p) ∧
        (Rem.card : ℝ) ≤ (R.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) ^ t := by
  intro t
  induction t with
  | zero =>
    intro R _
    exact ⟨[], R, le_rfl, Subset.rfl, fun _ _ h => absurd h (by tauto), by simp⟩
  | succ t ih =>
    intro R hR
    obtain ⟨U, _, hU⟩ := exists_good_cover P R K hR
    set Rem1 := R.filter (fun p => ¬ coversPair U p)
    have hRem1_sub : Rem1 ⊆ R := Finset.filter_subset _ _
    have hcard_split : (R.filter (coversPair U)).card + Rem1.card = R.card :=
      Finset.card_filter_add_card_filter_not _
    have hM_pos : (0 : ℝ) < ((2 ^ (2 * K) : ℕ) : ℝ) := by positivity
    have hRem1_card : (Rem1.card : ℝ) ≤ (R.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) := by
      have hU' : (R.card : ℝ) ≤ ((R.filter (coversPair U)).card : ℝ) * ((2 ^ (2 * K) : ℕ) : ℝ) := by
        exact_mod_cast hU
      have hsplitR : ((R.filter (coversPair U)).card : ℝ) + (Rem1.card : ℝ) = (R.card : ℝ) := by
        exact_mod_cast hcard_split
      have hdiv : (R.card : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ) ≤ ((R.filter (coversPair U)).card : ℝ) :=
        (div_le_iff₀ hM_pos).mpr hU'
      have hrew : (R.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) =
          (R.card : ℝ) - (R.card : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨Us, Rem, hlen, hsub, hcov, hrem_le⟩ := ih Rem1 (fun p hp => hR p (hRem1_sub hp))
    refine ⟨U :: Us, Rem, by simp; omega, hsub.trans hRem1_sub, ?_, ?_⟩
    · intro p hp hpnot
      by_cases hcp : coversPair U p
      · exact ⟨U, by simp, hcp⟩
      · have hpRem1 : p ∈ Rem1 := Finset.mem_filter.mpr ⟨hp, hcp⟩
        obtain ⟨V, hV, hVp⟩ := hcov p hpRem1 hpnot
        exact ⟨V, List.mem_cons_of_mem U hV, hVp⟩
    · have hbase_nn : (0 : ℝ) ≤ 1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow (2 * K) 2 (by decide)
        have : (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 hM_pos.le
        linarith
      calc (Rem.card : ℝ)
          ≤ (Rem1.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) ^ t := hrem_le
        _ ≤ ((R.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ))) *
              (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) ^ t :=
            mul_le_mul_of_nonneg_right hRem1_card (pow_nonneg hbase_nn t)
        _ = (R.card : ℝ) * (1 - (1 : ℝ) / ((2 ^ (2 * K) : ℕ) : ℝ)) ^ (t + 1) := by
            rw [pow_succ']; ring





theorem fouvry_coprime_partition (S : Finset (ℕ × ℕ)) (K : ℕ)
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧
      p.1.primeFactors.card ≤ K ∧ p.2.primeFactors.card ≤ K) :
    ∃ (J : ℕ) (parts : Fin J → Finset (ℕ × ℕ)),
      J ≤ 2 ^ (2 * K) * (Nat.clog 2 (S.card + 1) + 1) ∧
      (∀ p ∈ S, ∃! j : Fin J, p ∈ parts j) ∧
      (∀ j : Fin J, parts j ⊆ S) ∧
      (∀ j : Fin J, ∀ p ∈ parts j, ∀ q ∈ parts j,
        Nat.Coprime p.1 q.2 ∧ Nat.Coprime q.1 p.2) := by
  set P := S.biUnion (fun p => p.1.primeFactors ∪ p.2.primeFactors)
  set M := 2 ^ (2 * K)
  set m := Nat.clog 2 (S.card + 1) + 1
  set t := M * m
  have hS_P : ∀ p ∈ S, p.1.primeFactors ⊆ P ∧ p.2.primeFactors ⊆ P ∧
      Nat.Coprime p.1 p.2 ∧ p.1.primeFactors.card ≤ K ∧ p.2.primeFactors.card ≤ K := by
    intro p hp
    obtain ⟨_, _, hcop, hk1, hk2⟩ := hS p hp
    refine ⟨?_, ?_, hcop, hk1, hk2⟩
    · intro r hr; exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hr⟩
    · intro r hr; exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ hr⟩
  obtain ⟨Us, Rem, hlen, hRem_sub, hcov, hrem_le⟩ := greedy_cover_steps P K t S hS_P

  have hRem_empty : Rem = ∅ := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ (Rem.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hbase_nn : (0 : ℝ) ≤ 1 - (1 : ℝ) / (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.one_le_pow (2 * K) 2 (by decide)
      have : (1 : ℝ) / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
      linarith
    have hstep_exp : (1 - (1 : ℝ) / (M : ℝ)) ≤ Real.exp (-(1 : ℝ) / (M : ℝ)) := by
      have hrew : -(1 : ℝ) / (M : ℝ) + 1 = 1 - (1 : ℝ) / (M : ℝ) := by ring
      linarith [Real.add_one_le_exp (-(1 : ℝ) / (M : ℝ)), hrew]
    have hpowM : (1 - (1 : ℝ) / (M : ℝ)) ^ M ≤ (1 : ℝ) / 2 := by
      calc (1 - (1 : ℝ) / (M : ℝ)) ^ M
          ≤ (Real.exp (-(1 : ℝ) / (M : ℝ))) ^ M := pow_le_pow_left₀ hbase_nn hstep_exp M
        _ = Real.exp ((M : ℝ) * (-(1 : ℝ) / (M : ℝ))) := (Real.exp_nat_mul _ M).symm
        _ = Real.exp (-1) := by congr 1; field_simp [hM_pos.ne']
        _ ≤ (1 : ℝ) / 2 := by
            rw [Real.exp_neg, inv_eq_one_div]
            apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
            have := Real.exp_one_gt_d9
            linarith
    have hpow_t : (1 - (1 : ℝ) / (M : ℝ)) ^ t ≤ ((1 : ℝ) / 2) ^ m := by
      dsimp only [t]
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hbase_nn M) hpowM m
    have h2m : (S.card : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
      have hclog : S.card + 1 ≤ 2 ^ Nat.clog 2 (S.card + 1) :=
        Nat.le_pow_clog (by decide : 1 < 2) (S.card + 1)
      have hle : S.card + 1 ≤ 2 ^ m := hclog.trans (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast hle
    have hlt1 : (S.card : ℝ) * ((1 : ℝ) / 2) ^ m < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    have hfinal : (Rem.card : ℝ) ≤ (S.card : ℝ) * ((1 : ℝ) / 2) ^ m :=
      hrem_le.trans (mul_le_mul_of_nonneg_left hpow_t (Nat.cast_nonneg _))
    linarith

  have hex_idx : ∀ p ∈ S, ∃ j : Fin Us.length, coversPair (Us.get j) p := by
    intro p hp
    have hpnot : p ∉ Rem := by rw [hRem_empty]; simp
    obtain ⟨U, hUmem, hUp⟩ := hcov p hp hpnot
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hUmem
    exact ⟨j, hUp⟩

  let firstIdx (p : ℕ × ℕ) (hp : p ∈ S) : Fin Us.length :=
    let hEx : ∃ i : ℕ, ∃ hi : i < Us.length, coversPair (Us.get ⟨i, hi⟩) p := by
      obtain ⟨⟨i, hi⟩, h⟩ := hex_idx p hp
      exact ⟨i, hi, h⟩
    ⟨Nat.find hEx, (Nat.find_spec hEx).1⟩
  have hfirst_cov : ∀ p (hp : p ∈ S), coversPair (Us.get (firstIdx p hp)) p := by
    intro p hp
    exact (Nat.find_spec (show ∃ i : ℕ, ∃ hi : i < Us.length, coversPair (Us.get ⟨i, hi⟩) p by
      obtain ⟨⟨i, hi⟩, h⟩ := hex_idx p hp; exact ⟨i, hi, h⟩)).2
  refine ⟨Us.length, fun j => S.filter (fun p => ∃ hp : p ∈ S, firstIdx p hp = j), hlen, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨firstIdx p hp, Finset.mem_filter.mpr ⟨hp, hp, rfl⟩, ?_⟩
    intro j hj
    obtain ⟨_, _, rfl⟩ := Finset.mem_filter.mp hj
    rfl
  · intro j
    exact Finset.filter_subset _ _
  · intro j p hp q hq
    obtain ⟨hpS, _, hpj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS, _, hqj⟩ := Finset.mem_filter.mp hq
    have hcp : coversPair (Us.get j) p := hpj ▸ hfirst_cov p hpS
    have hcq : coversPair (Us.get j) q := hqj ▸ hfirst_cov q hqS
    have hp1 : 1 ≤ p.1 := (hS p hpS).1
    have hp2 : 1 ≤ p.2 := (hS p hpS).2.1
    have hq1 : 1 ≤ q.1 := (hS q hqS).1
    have hq2 : 1 ≤ q.2 := (hS q hqS).2.1
    constructor
    · refine Nat.coprime_of_dvd fun r hr hrd1 hrd2 => ?_
      have hr1 : r ∈ p.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd1, by omega⟩
      have hr2 : r ∈ q.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd2, by omega⟩
      exact Finset.disjoint_left.mp hcq.2 hr2 (hcp.1 hr1)
    · refine Nat.coprime_of_dvd fun r hr hrd1 hrd2 => ?_
      have hr1 : r ∈ q.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd1, by omega⟩
      have hr2 : r ∈ p.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrd2, by omega⟩
      exact Finset.disjoint_left.mp hcp.2 hr2 (hcq.1 hr1)


lemma omega_le_of_rough {x C : ℝ} {n : ℕ} (hx : 16 ≤ x) (_hC : 0 < C)
    (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x ^ C) (hrough : IsRoughGe (z0Param x) n) :
    n.primeFactors.card ≤ ⌊C * (Real.log (Real.log x)) ^ 3⌋₊ := by
  have hx1 : 1 < x := by linarith
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hllx : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  have hz0_gt1 : 1 < z0Param x := Real.one_lt_rpow hx1 (by positivity)
  have hprod_le : (z0Param x) ^ n.primeFactors.card ≤ (n : ℝ) := by
    have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hleN : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    calc (z0Param x) ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, z0Param x := by simp
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
          have haux : ∀ S : Finset ℕ, (∀ p ∈ S, 0 ≤ z0Param x ∧ z0Param x ≤ (p : ℝ)) →
              ∏ _p ∈ S, z0Param x ≤ ∏ p ∈ S, (p : ℝ) := by
            intro S
            induction S using Finset.cons_induction with
            | empty => intro _; simp
            | cons a s ha ih =>
              intro h
              rw [Finset.prod_cons, Finset.prod_cons]
              have ha' := h a (Finset.mem_cons_self a s)
              have hs' := ih (fun p hp => h p (Finset.mem_cons_of_mem hp))
              have hsnn : 0 ≤ ∏ _p ∈ s, z0Param x := Finset.prod_nonneg (fun p hp => (h p (Finset.mem_cons_of_mem hp)).1)
              exact mul_le_mul ha'.2 hs' hsnn (ha'.1.trans ha'.2)
          exact haux _ (fun p hp => ⟨by linarith, hrough p (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)⟩)
      _ ≤ (n : ℝ) := hleN
  have hexp_le : (n.primeFactors.card : ℝ) * (1 / (Real.log (Real.log x)) ^ 3) ≤ C := by
    have hpow : (z0Param x) ^ n.primeFactors.card =
        x ^ ((n.primeFactors.card : ℝ) * (1 / (Real.log (Real.log x)) ^ 3)) := by
      unfold z0Param
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
    rw [hpow] at hprod_le
    by_contra hgt
    have := Real.rpow_lt_rpow_of_exponent_lt hx1 (not_le.mp hgt)
    linarith
  have hcard_le : (n.primeFactors.card : ℝ) ≤ C * (Real.log (Real.log x)) ^ 3 := by
    have hll3 : 0 < (Real.log (Real.log x)) ^ 3 := pow_pos hllx 3
    have hmul := mul_le_mul_of_nonneg_right hexp_le hll3.le
    have hcancel : (n.primeFactors.card : ℝ) * (1 / (Real.log (Real.log x)) ^ 3) *
        (Real.log (Real.log x)) ^ 3 = (n.primeFactors.card : ℝ) := by
      field_simp [hll3.ne']
    linarith
  exact Nat.le_floor hcard_le



lemma fouvry_partition_card_le_rpow {ε C_exp : ℝ} (hε : 0 < ε) (hC : 0 < C_exp) :
    ∃ C_f : ℝ, 0 < C_f ∧ ∀ x : ℝ, 16 ≤ x →
      let K : ℕ := ⌊C_exp * (Real.log (Real.log x)) ^ 3⌋₊
      ((2 ^ (2 * K) * (Nat.clog 2 (⌊x ^ (2 * C_exp)⌋₊ + 1) + 1) : ℕ) : ℝ) ≤ C_f * x ^ ε := by

  have hlog3_o : Tendsto (fun x : ℝ => (2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3 -
      (ε / 2) * Real.log x) atTop atBot := by

    have hpow0 : Tendsto (fun y : ℝ => (Real.log y) ^ 3 / y) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have h3 := h1.pow 3
      rw [zero_pow (by decide)] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [div_pow, ← Real.rpow_natCast (y ^ (1 / 3 : ℝ)), ← Real.rpow_mul hy.le]
      norm_num
    have hcomp : Tendsto (fun x : ℝ => (Real.log (Real.log x)) ^ 3 / Real.log x) atTop (𝓝 0) :=
      hpow0.comp Real.tendsto_log_atTop
    have hneg : Tendsto (fun x : ℝ => (2 * C_exp * Real.log 2) *
        ((Real.log (Real.log x)) ^ 3 / Real.log x) - ε / 2) atTop (𝓝 (-(ε / 2))) := by
      simpa using (hcomp.const_mul (2 * C_exp * Real.log 2)).sub tendsto_const_nhds
    have hprod := Tendsto.atTop_mul_neg (show -(ε / 2) < 0 by linarith) Real.tendsto_log_atTop hneg
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (16 : ℝ)] with x hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hlogx]
  have hlin_o : Tendsto (fun x : ℝ => ((2 * C_exp / Real.log 2) * Real.log x + 4) / x ^ (ε / 2))
      atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (4 : ℝ) / x ^ (ε / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have hsum := (h1.const_mul (2 * C_exp / Real.log 2)).add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    ring
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hlog3_o.eventually (eventually_le_atBot (0 : ℝ)))
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hlin_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set X₀ := max 16 (max X₁ X₂)

  have hbound_le : ∀ x : ℝ, 16 ≤ x →
      let K : ℕ := ⌊C_exp * (Real.log (Real.log x)) ^ 3⌋₊
      ((2 ^ (2 * K) * (Nat.clog 2 (⌊x ^ (2 * C_exp)⌋₊ + 1) + 1) : ℕ) : ℝ) ≤
        Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) *
          ((2 * C_exp / Real.log 2) * Real.log x + 4) := by
    intro x hx
    dsimp only
    set K : ℕ := ⌊C_exp * (Real.log (Real.log x)) ^ 3⌋₊
    have hx1 : 1 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hllx : 0 < Real.log (Real.log x) := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      exact Real.log_pos (by simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx))
    have hK_le : (K : ℝ) ≤ C_exp * (Real.log (Real.log x)) ^ 3 := Nat.floor_le (by positivity)
    have h2K : ((2 ^ (2 * K) : ℕ) : ℝ) ≤
        Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) := by
      have h1 : ((2 ^ (2 * K) : ℕ) : ℝ) = Real.exp ((2 * (K : ℝ)) * Real.log 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        push_cast; ring_nf
      rw [h1]
      apply Real.exp_le_exp.mpr
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have hclog_le : ((Nat.clog 2 (⌊x ^ (2 * C_exp)⌋₊ + 1) + 1 : ℕ) : ℝ) ≤
        (2 * C_exp / Real.log 2) * Real.log x + 4 := by

      set M := ⌊x ^ (2 * C_exp)⌋₊ + 1
      have hM_le : (M : ℝ) ≤ 2 * x ^ (2 * C_exp) := by
        have h1 : (⌊x ^ (2 * C_exp)⌋₊ : ℝ) ≤ x ^ (2 * C_exp) := Nat.floor_le (by positivity)
        have h2 : (1 : ℝ) ≤ x ^ (2 * C_exp) := Real.one_le_rpow hx1.le (by positivity)
        push_cast [M]; linarith
      have hclog_ub : Nat.clog 2 M ≤ Nat.log 2 M + 1 := by
        apply Nat.clog_le_iff_le_pow (by decide : 1 < 2) |>.mpr
        exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
      have hlog2_le : (Nat.log 2 M : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
        have hpow : (2 : ℝ) ^ Nat.log 2 M ≤ (M : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [le_div_iff₀ hlog2]
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hlogM : Real.log (M : ℝ) ≤ Real.log 2 + (2 * C_exp) * Real.log x := by
        calc Real.log (M : ℝ)
            ≤ Real.log (2 * x ^ (2 * C_exp)) := Real.log_le_log (by positivity) hM_le
          _ = Real.log 2 + Real.log (x ^ (2 * C_exp)) :=
              Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).ne'
          _ = Real.log 2 + (2 * C_exp) * Real.log x := by rw [Real.log_rpow (by linarith)]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hdiv : Real.log (M : ℝ) / Real.log 2 ≤ 1 + (2 * C_exp / Real.log 2) * Real.log x := by
        rw [div_le_iff₀ hlog2_pos]
        have : (1 + (2 * C_exp / Real.log 2) * Real.log x) * Real.log 2 =
            Real.log 2 + (2 * C_exp) * Real.log x := by field_simp [hlog2_pos.ne']
        linarith
      have hcast : ((Nat.clog 2 M + 1 : ℕ) : ℝ) ≤ (Nat.log 2 M : ℝ) + 2 := by
        exact_mod_cast (show Nat.clog 2 M + 1 ≤ Nat.log 2 M + 2 by omega)
      linarith
    rw [Nat.cast_mul]
    exact mul_le_mul h2K hclog_le (by positivity) (Real.exp_pos _).le
  set B_small : ℝ := Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log X₀)) ^ 3) *
      ((2 * C_exp / Real.log 2) * Real.log X₀ + 4)
  refine ⟨max 1 B_small, by positivity, ?_⟩
  intro x hx
  have hstep := hbound_le x hx
  by_cases hbig : X₀ ≤ x
  · have hxX1 : X₁ ≤ x := (le_max_left X₁ X₂).trans ((le_max_right 16 _).trans hbig)
    have hxX2 : X₂ ≤ x := (le_max_right X₁ X₂).trans ((le_max_right 16 _).trans hbig)
    have h1 := hX₁ x hxX1
    have h2 := hX₂ x hxX2
    have hx0 : 0 < x := by linarith
    have hexp_le : Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) ≤ x ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.mpr
      linarith
    have hlin_le : (2 * C_exp / Real.log 2) * Real.log x + 4 ≤ x ^ (ε / 2) := by
      exact ((div_lt_one (Real.rpow_pos_of_pos hx0 _)).mp h2).le
    have hprod : Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) *
        ((2 * C_exp / Real.log 2) * Real.log x + 4) ≤ x ^ ε := by
      have hadd : x ^ (ε / 2) * x ^ (ε / 2) = x ^ ε := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [← hadd]
      have hlin_nn : 0 ≤ (2 * C_exp / Real.log 2) * Real.log x + 4 := by
        have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      exact mul_le_mul hexp_le hlin_le hlin_nn (Real.rpow_pos_of_pos hx0 _).le
    have h1_le : (1 : ℝ) ≤ max 1 B_small := le_max_left _ _
    have hxe : (0 : ℝ) ≤ x ^ ε := Real.rpow_nonneg hx0.le _
    exact hstep.trans (hprod.trans (by nlinarith))
  · have hxle : x ≤ X₀ := (not_le.mp hbig).le
    have hx0 : 0 < x := by linarith
    have hlogx_le : Real.log x ≤ Real.log X₀ := Real.log_le_log hx0 hxle
    have hlogx_gt1 : 1 < Real.log x := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
    have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log X₀) :=
      Real.log_le_log (by linarith) hlogx_le
    have hll_nn : 0 ≤ Real.log (Real.log x) := (Real.log_pos hlogx_gt1).le
    have hpow3 : (Real.log (Real.log x)) ^ 3 ≤ (Real.log (Real.log X₀)) ^ 3 :=
      pow_le_pow_left₀ hll_nn hll_le 3
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have he1 : Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) ≤
        Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log X₀)) ^ 3) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow3 (by positivity))
    have he2 : (2 * C_exp / Real.log 2) * Real.log x + 4 ≤
        (2 * C_exp / Real.log 2) * Real.log X₀ + 4 := by
      have := mul_le_mul_of_nonneg_left hlogx_le (show 0 ≤ 2 * C_exp / Real.log 2 by positivity)
      linarith
    have hB : Real.exp ((2 * C_exp * Real.log 2) * (Real.log (Real.log x)) ^ 3) *
        ((2 * C_exp / Real.log 2) * Real.log x + 4) ≤ B_small :=
      mul_le_mul he1 he2 (by positivity) (Real.exp_pos _).le
    have hxe1 : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    have hB_le : B_small ≤ max 1 B_small := le_max_right _ _
    have hlogX0 : 0 ≤ Real.log X₀ := Real.log_nonneg (by linarith [le_max_left 16 (max X₁ X₂)])
    have hB_nn : 0 ≤ B_small := by dsimp [B_small]; positivity
    exact hstep.trans (hB.trans (by nlinarith))

end FouvrySplit



section PoissonAndCompletion

private lemma tsum_inv_one_add_mul_sq_le {α : ℝ} (hα : 0 < α) :
    Summable (fun h : ℤ => (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) ∧
    α * (∑' h : ℤ, if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) ≤ 6 := by

  have hnat_summable : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) := by
    have hbase : Summable (fun n : ℕ => ((1 / α ^ 2 : ℝ)) * (1 / ((n : ℝ) ^ 2))) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
    have h0_sum : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        have hne : n ≠ 0 := by simpa using hn
        simp [hne])
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hbase.add h0_sum)
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hden : (n : ℝ) * α ≤ 1 + (n : ℝ) * α := by linarith
      have hsq : ((n : ℝ) * α) ^ 2 ≤ (1 + (n : ℝ) * α) ^ 2 := pow_le_pow_left₀ (by positivity) hden 2
      have h1 : (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2 ≤ (1 / α ^ 2) * (1 / (n : ℝ) ^ 2) := by
        have hrew : (1 / α ^ 2) * (1 / (n : ℝ) ^ 2) = 1 / ((n : ℝ) * α) ^ 2 := by field_simp
        rw [hrew]
        exact one_div_le_one_div_of_le (by positivity) hsq
      have : (0 : ℝ) ≤ (if n = 0 then (1 : ℝ) else 0) := by simp [hn]
      linarith
  have hz_summable : Summable (fun h : ℤ => (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hnat_summable.congr fun n => ?_
      simp [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine hnat_summable.congr fun n => ?_
      simp [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨hz_summable, ?_⟩

  have hsum_nat_le : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) ≤ 3 / α := by
    intro N
    have htele : ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) ≤
        (1 / α) * (1 - 1 / (1 + (m : ℝ) * α)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit' : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
        rw [hsplit', Finset.sum_insert hnot]
        have hstep : (1 : ℝ) / (1 + ((m + 1 : ℕ) : ℝ) * α) ^ 2 ≤
            (1 / α) * (1 / (1 + (m : ℝ) * α) - 1 / (1 + ((m + 1 : ℕ) : ℝ) * α)) := by
          have h1 : (0 : ℝ) < 1 + (m : ℝ) * α := by positivity
          have h2 : (0 : ℝ) < 1 + ((m + 1 : ℕ) : ℝ) * α := by positivity
          have hdiff : (1 / α) * (1 / (1 + (m : ℝ) * α) - 1 / (1 + ((m + 1 : ℕ) : ℝ) * α)) =
              1 / ((1 + (m : ℝ) * α) * (1 + ((m + 1 : ℕ) : ℝ) * α)) := by
            push_cast
            field_simp [hα.ne', h1.ne', h2.ne']
            ring
          rw [hdiff]
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          nlinarith
        linarith
    have hm := htele N
    have hnn : (0 : ℝ) ≤ 1 / (1 + (N : ℝ) * α) := by positivity
    have h1a : (1 / α) * (1 - 1 / (1 + (N : ℝ) * α)) ≤ 1 / α := by
      have := mul_le_mul_of_nonneg_left (show 1 - 1 / (1 + (N : ℝ) * α) ≤ 1 by linarith) (by positivity : 0 ≤ 1 / α)
      simpa using this
    have h13 : (1 : ℝ) / α ≤ 3 / α := by
      have hpos : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
      have hrew : (3 : ℝ) / α = 3 * (1 / α) := by ring
      linarith
    exact (hm.trans h1a).trans h13

  have hsum_pos_le : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) ≤ 3 / α := by
    have hsm : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl]) hnat_summable
    refine hsm.tsum_le_of_sum_range_le ?_
    intro N
    have hsub : (Finset.range N).filter (· ≠ 0) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have := Finset.mem_range.mp h1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2)
        = ∑ n ∈ (Finset.range N).filter (· ≠ 0), (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro n _; split_ifs <;> simp_all
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 3 / α := hsum_nat_le N
  have htsum_z : (∑' h : ℤ, if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) =
      2 * (∑' n : ℕ, if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) := by
    have hsm_z : Summable (fun h : ℤ => if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) :=
      Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) (fun h => by split_ifs <;> [positivity; exact le_rfl]) hz_summable
    rw [tsum_int_eq_zero_add_tsum_pnat hsm_z]
    simp only [ite_true, zero_add]
    have h1 : (∑' n : ℕ+, if ((n : ℕ) : ℤ) = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(((n : ℕ) : ℤ) : ℝ)| * α) ^ 2) =
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2 := by
      have hsm_n : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (1 : ℝ) / (1 + (n : ℝ) * α) ^ 2) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl]) hnat_summable
      rw [hsm_n.tsum_eq_zero_add]
      simp only [ite_true, zero_add]
      rw [← Equiv.tsum_eq (Equiv.pnatEquivNat.symm)]
      apply tsum_congr; intro n
      have hneZ : ((n : ℤ) + 1) ≠ 0 := by omega
      have hnnR : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      simp [Equiv.pnatEquivNat, hneZ, abs_of_nonneg hnnR]
    have h2 : (∑' n : ℕ+, if -((n : ℕ) : ℤ) = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |((-((n : ℕ) : ℤ) : ℤ) : ℝ)| * α) ^ 2) =
        ∑' n : ℕ+, if ((n : ℕ) : ℤ) = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(((n : ℕ) : ℤ) : ℝ)| * α) ^ 2 := by
      apply tsum_congr; intro n
      simp [Int.cast_neg, abs_neg]
    rw [h2, h1]; ring
  rw [htsum_z]
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_pos_le (by norm_num : (0 : ℝ) ≤ 2)) hα.le
  have hrew : α * (2 * (3 / α)) = 6 := by field_simp [hα.ne']; norm_num
  linarith



theorem tsum_bumpHat_scaled_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (L : ℝ), 0 < L →
      Summable (fun h : ℤ => ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖) ∧
      (L / (d : ℝ)) * (∑' h : ℤ, if h = 0 then (0 : ℝ) else
          ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖) ≤ C := by
  obtain ⟨C₂, hC₂, hdec⟩ := SwitchSqrt.bumpHat_decay 2
  refine ⟨6 * C₂, by positivity, ?_⟩
  intro d hd L hL
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set α := L / (d : ℝ)
  have hα : 0 < α := div_pos hL hdpos
  obtain ⟨hsm_base, hle_base⟩ := tsum_inv_one_add_mul_sq_le hα
  have hpt : ∀ h : ℤ, ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖ ≤
      C₂ * ((1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
    intro h
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = |(h : ℝ)| * α := by
      dsimp [α]; rw [mul_div_assoc, abs_mul, abs_of_pos hα]
    rw [habs] at h1
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1
  have hsm : Summable (fun h : ℤ => ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hsm_base.mul_left C₂)
  refine ⟨hsm, ?_⟩
  have hsm_nz : Summable (fun h : ℤ => if h = 0 then (0 : ℝ) else
      ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) (fun h => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hsm
  have hsm_b_nz : Summable (fun h : ℤ => if h = 0 then (0 : ℝ) else
      (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) :=
    Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) (fun h => by split_ifs <;> [positivity; exact le_rfl]) hsm_base
  have htsum_le : (∑' h : ℤ, if h = 0 then (0 : ℝ) else
      ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖) ≤
      C₂ * (∑' h : ℤ, if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2) := by
    rw [← tsum_mul_left]
    refine hsm_nz.tsum_le_tsum (fun h => ?_) (hsm_b_nz.mul_left C₂)
    split_ifs
    · simp
    · exact hpt h
  calc α * (∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * L / (d : ℝ))‖)
      ≤ α * (C₂ * (∑' h : ℤ, if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2)) :=
        mul_le_mul_of_nonneg_left htsum_le hα.le
    _ = C₂ * (α * (∑' h : ℤ, if h = 0 then (0 : ℝ) else (1 : ℝ) / (1 + |(h : ℝ)| * α) ^ 2)) := by ring
    _ ≤ C₂ * 6 := mul_le_mul_of_nonneg_left hle_base hC₂.le
    _ = 6 * C₂ := by ring


lemma poisson_ap_bump_exact_finset (d : ℕ) (hd : 1 ≤ d) (a : ℤ) (M : ℝ) (hM : 0 < M)
    (N : ℕ) (hN : 3 * M ≤ (N : ℝ)) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
        SwitchSqrt.bumpC ((m : ℝ) / M)) =
      ((M / (d : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hd0)
  have hr_lt : r < d := by
    have hlt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hd)
    exact_mod_cast hr_eq ▸ hlt
  have hfilt : (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)) =
      (Finset.Icc 1 N).filter (fun m : ℕ => m % d = r) := by
    ext m
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [← Int.modEq_iff_dvd, Int.ModEq, eq_comm]
    constructor
    · intro h
      have h1 : ((m % d : ℕ) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod, hr_eq]; exact h
      exact_mod_cast h1
    · intro h
      rw [← hr_eq, ← h, Int.natCast_emod]
  rw [hfilt]
  have hfin := SwitchSqrt.finset_ap_bump_eq_tsum d r N hd hr_lt 0 M le_rfl hM (by linarith)
  simp only [sub_zero] at hfin
  have hpois := SwitchSqrt.poisson_ap_bump d hd (r : ℤ) 0 M hM
  simp only [Int.cast_natCast, sub_zero] at hpois
  rw [hfin, hpois]
  refine congrArg (((M / (d : ℝ) : ℝ) : ℂ) * ·) ?_
  apply tsum_congr
  intro h
  refine congrArg (SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) * ·) ?_

  have hdvd : (d : ℤ) ∣ (a - (r : ℤ)) := by
    rw [hr_eq, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := hdvd
  have hdiff : ((h : ℝ) * (a : ℝ)) / (d : ℝ) =
      ((h : ℝ) * ((r : ℤ) : ℝ)) / (d : ℝ) + ((h * k : ℤ) : ℝ) := by
    have hkR : (a : ℝ) = ((r : ℤ) : ℝ) + (d : ℝ) * (k : ℝ) := by
      have : a = (r : ℤ) + (d : ℤ) * k := by linarith
      exact_mod_cast this
    rw [hkR]
    push_cast
    field_simp [hdpos.ne']
  rw [hdiff, SwitchSqrt.eC_add, SwitchSqrt.eC_int, mul_one]
  simp only [Int.cast_natCast]



theorem poisson_ap_bump_finset :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (M : ℝ), 0 < M →
      ∀ (N : ℕ), 3 * M ≤ (N : ℝ) → ∀ (H : ℕ), 1 ≤ H →
        ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)),
            SwitchSqrt.bumpC ((m : ℝ) / M)) -
          ((M / (d : ℝ) : ℝ) : ℂ) *
            (SwitchSqrt.bumpHat 0 +
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
                SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
                  SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))‖ ≤
          C * ((d : ℝ) / ((H : ℝ) * M)) ^ 59 := by
  obtain ⟨C, hC, htrunc⟩ := SwitchSqrt.poisson_ap_bump_trunc
  refine ⟨C, hC, ?_⟩
  intro d hd a M hM N hN H hH
  have hd0 : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let r : ℕ := (a % (d : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hd0)
  have hr_lt : r < d := by
    have hlt : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hd)
    exact_mod_cast hr_eq ▸ hlt
  have h1 := htrunc d hd (r : ℤ) 0 M hM H hH
  simp only [sub_zero, Int.cast_natCast] at h1
  have hfin := SwitchSqrt.finset_ap_bump_eq_tsum d r N hd hr_lt 0 M le_rfl hM (by linarith)
  simp only [sub_zero] at hfin
  have hfilt : (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - a)) =
      (Finset.Icc 1 N).filter (fun m : ℕ => m % d = r) := by
    ext m; simp only [Finset.mem_filter]; refine and_congr_right fun _ => ?_
    rw [← Int.modEq_iff_dvd, Int.ModEq, eq_comm]
    constructor
    · intro h; have : ((m % d : ℕ) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod, hr_eq]; exact h
      exact_mod_cast this
    · intro h; rw [← hr_eq, ← h, Int.natCast_emod]
  rw [hfilt, hfin]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by simp
  have hsplit_H :
      (∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((r : ℤ) : ℝ)) / (d : ℝ))) =
      SwitchSqrt.bumpHat 0 +
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [Int.cast_zero, zero_mul, zero_div, SwitchSqrt.eC_zero, mul_one]
    · apply Finset.sum_congr rfl
      intro h _
      congr 1
      have hdvd : (d : ℤ) ∣ (a - (r : ℤ)) := by
        rw [hr_eq, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
      obtain ⟨k, hk⟩ := hdvd
      have hdiff : ((h : ℝ) * (a : ℝ)) / (d : ℝ) =
          ((h : ℝ) * ((r : ℤ) : ℝ)) / (d : ℝ) + ((h * k : ℤ) : ℝ) := by
        have hkR : (a : ℝ) = ((r : ℤ) : ℝ) + (d : ℝ) * (k : ℝ) := by
          have : a = (r : ℤ) + (d : ℤ) * k := by linarith
          exact_mod_cast this
        rw [hkR]; push_cast; field_simp [hdpos.ne']
      rw [hdiff, SwitchSqrt.eC_add, SwitchSqrt.eC_int, mul_one]
  simp only [Int.cast_natCast] at hsplit_H
  simpa only [hsplit_H] using h1



theorem trivial_completion_bump :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (M : ℝ), 0 < M →
      ∀ (N : ℕ), 3 * M ≤ (N : ℝ) →
        ‖(∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q),
            SwitchSqrt.bumpC ((m : ℝ) / M)) -
          ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ ≤
          C * ((q.divisors.card : ℝ)) := by
  obtain ⟨C, hC, htail⟩ := tsum_bumpHat_scaled_le
  refine ⟨C, hC, ?_⟩
  intro q hq M hM N hN
  have hq0 : q ≠ 0 := by omega

  have hmu_sum_div : ∀ k : ℕ, 1 ≤ k →
      (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) = if k = 1 then 1 else 0 := by
    intro k hk
    have hconv := congrArg (fun f : ArithmeticFunction ℤ => f k)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun d e =>
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hconv
    have hsimp : (∑ d ∈ k.divisors,
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (k / d)) =
        ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl
      intro d hd
      have hne : k / d ≠ 0 := by
        have hle : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
        have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) (Nat.dvd_of_mem_divisors hd))
        exact (Nat.div_pos hle hd0).ne'
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
    rw [hsimp, ArithmeticFunction.one_apply] at hconv
    exact hconv

  have hmob : (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q),
        SwitchSqrt.bumpC ((m : ℝ) / M)) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - 0)),
          SwitchSqrt.bumpC ((m : ℝ) / M)) := by
    have hstep : (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => Nat.Coprime m q),
          SwitchSqrt.bumpC ((m : ℝ) / M)) =
        ∑ m ∈ Finset.Icc 1 N,
          (∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℂ) else 0) *
            SwitchSqrt.bumpC ((m : ℝ) / M) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      have hgcd_div : q.divisors.filter (fun d => d ∣ m) = (Nat.gcd m q).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdq, _⟩, hdm⟩
          exact ⟨⟨hdm, hdq⟩, Nat.gcd_ne_zero_right hq0⟩
        · rintro ⟨⟨hdm, hdq⟩, _⟩
          exact ⟨⟨hdq, hq0⟩, hdm⟩
      rw [← Finset.sum_filter, hgcd_div]
      have hsum_mu : (∑ d ∈ (Nat.gcd m q).divisors, (ArithmeticFunction.moebius d : ℂ)) =
          if Nat.Coprime m q then 1 else 0 := by
        have h1 := hmu_sum_div (Nat.gcd m q) (Nat.gcd_pos_of_pos_right m (by omega))
        have h2 : (∑ d ∈ (Nat.gcd m q).divisors, (ArithmeticFunction.moebius d : ℂ)) =
            ((∑ d ∈ (Nat.gcd m q).divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
          push_cast; rfl
        rw [h2, h1]
        unfold Nat.Coprime
        split_ifs <;> simp
      rw [hsum_mu]
      split_ifs <;> simp
    rw [hstep]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have hd_iff : ((d : ℤ) ∣ (m : ℤ) - 0) ↔ d ∣ m := by simp [Int.natCast_dvd_natCast]
    simp only [hd_iff]
    split_ifs <;> ring

  have hphi_id : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((M / (d : ℝ) : ℝ) : ℂ)) =
      ((((q.totient : ℝ) / (q : ℝ)) * M : ℝ) : ℂ) := by
    have hphi_nat : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ)) =
        (q.totient : ℝ) := by

      have hZ : (∑ d ∈ q.divisors, ArithmeticFunction.moebius d * ((q / d : ℕ) : ℤ)) = (q.totient : ℤ) := by
        calc (∑ d ∈ q.divisors, ArithmeticFunction.moebius d * ((q / d : ℕ) : ℤ))
            = ∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
                ∑ e ∈ (q / d).divisors, (e.totient : ℤ) := by
              apply Finset.sum_congr rfl
              intro d _
              have htot := Nat.sum_totient (q / d)
              have htotZ : (∑ e ∈ (q / d).divisors, (e.totient : ℤ)) = ((q / d : ℕ) : ℤ) := by
                exact_mod_cast htot
              rw [htotZ]
          _ = ∑ d ∈ q.divisors, ∑ e ∈ q.divisors,
                if d * e ∣ q then ArithmeticFunction.moebius d * (e.totient : ℤ) else 0 := by
              apply Finset.sum_congr rfl
              intro d hd
              have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
              have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq0 hdvd)
              have hqd0 : q / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd0).ne'
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext e
              simp only [Finset.mem_filter, Nat.mem_divisors]
              constructor
              · rintro ⟨hed, _⟩
                have hde : d * e ∣ q := by
                  obtain ⟨k, hk⟩ := hed
                  refine ⟨k, ?_⟩
                  calc q = d * (q / d) := (Nat.mul_div_cancel' hdvd).symm
                    _ = d * (e * k) := by rw [hk]
                    _ = d * e * k := (mul_assoc _ _ _).symm
                exact ⟨⟨(dvd_mul_left e d).trans hde, hq0⟩, hde⟩
              · rintro ⟨_, hde⟩
                refine ⟨?_, hqd0⟩
                obtain ⟨k, hk⟩ := hde
                refine ⟨k, ?_⟩
                apply Nat.eq_of_mul_eq_mul_left hd0
                rw [Nat.mul_div_cancel' hdvd, ← mul_assoc, hk]
          _ = ∑ e ∈ q.divisors, ∑ d ∈ q.divisors,
                if d * e ∣ q then ArithmeticFunction.moebius d * (e.totient : ℤ) else 0 := Finset.sum_comm
          _ = ∑ e ∈ q.divisors, (e.totient : ℤ) * ∑ d ∈ (q / e).divisors, ArithmeticFunction.moebius d := by
              apply Finset.sum_congr rfl
              intro e he
              have hevd : e ∣ q := Nat.dvd_of_mem_divisors he
              have he0 : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq0 hevd)
              have hqe0 : q / e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hevd) he0).ne'
              rw [← Finset.sum_filter, Finset.mul_sum]
              have hfeq : q.divisors.filter (fun d => d * e ∣ q) = (q / e).divisors := by
                ext d
                simp only [Finset.mem_filter, Nat.mem_divisors]
                constructor
                · rintro ⟨_, hde⟩
                  refine ⟨?_, hqe0⟩
                  obtain ⟨k, hk⟩ := hde
                  refine ⟨k, ?_⟩
                  apply Nat.eq_of_mul_eq_mul_left he0
                  rw [Nat.mul_div_cancel' hevd]
                  linarith
                · rintro ⟨hdq, _⟩
                  have hde : d * e ∣ q := by
                    obtain ⟨k, hk⟩ := hdq
                    refine ⟨k, ?_⟩
                    calc q = e * (q / e) := (Nat.mul_div_cancel' hevd).symm
                      _ = e * (d * k) := by rw [hk]
                      _ = d * e * k := by ring
                  exact ⟨⟨(dvd_mul_right d e).trans hde, hq0⟩, hde⟩
              rw [hfeq]
              apply Finset.sum_congr rfl
              intro d _; ring
          _ = (q.totient : ℤ) := by
              rw [Finset.sum_eq_single q]
              · have hqq : q / q = 1 := Nat.div_self (by omega)
                rw [hqq, hmu_sum_div 1 le_rfl]; simp
              · intro e he hne
                have hevd : e ∣ q := Nat.dvd_of_mem_divisors he
                have he0 : 0 < e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq0 hevd)
                have hqe1 : 1 ≤ q / e := Nat.div_pos (Nat.le_of_dvd (by omega) hevd) he0
                have hqe_ne1 : q / e ≠ 1 := by
                  intro h1
                  have : q = e := by
                    calc q = e * (q / e) := (Nat.mul_div_cancel' hevd).symm
                      _ = e * 1 := by rw [h1]
                      _ = e := mul_one e
                  exact hne this.symm
                rw [hmu_sum_div (q / e) hqe1, ite_eq_right hqe_ne1, mul_zero]
              · intro hqmem; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl q, hq0⟩) hqmem
      have hR := congrArg ((↑) : ℤ → ℝ) hZ
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hR
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have hreal : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (M / (d : ℝ))) =
        ((q.totient : ℝ) / (q : ℝ)) * M := by
      have hdiv : (∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (M / (d : ℝ))) =
          (M / (q : ℝ)) * ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdpos : (d : ℝ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero hq0 hdvd
        have hqdiv : ((q / d : ℕ) : ℝ) = (q : ℝ) / (d : ℝ) := by
          rw [eq_div_iff hdpos]; exact_mod_cast Nat.div_mul_cancel hdvd
        rw [hqdiv]; field_simp [hqR, hdpos]
      rw [hdiv, hphi_nat]; ring
    rw [← hreal]
    push_cast; rfl
  rw [hmob, ← hphi_id, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc ‖∑ d ∈ q.divisors,
        ((ArithmeticFunction.moebius d : ℂ) *
            (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - 0)),
              SwitchSqrt.bumpC ((m : ℝ) / M)) -
          (ArithmeticFunction.moebius d : ℂ) * ((M / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0)‖
      ≤ ∑ d ∈ q.divisors,
        ‖(ArithmeticFunction.moebius d : ℂ) *
            (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => (d : ℤ) ∣ ((m : ℤ) - 0)),
              SwitchSqrt.bumpC ((m : ℝ) / M)) -
          (ArithmeticFunction.moebius d : ℂ) * ((M / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0‖ :=
        norm_sum_le ..
    _ ≤ ∑ _d ∈ q.divisors, C := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hq0 (Nat.dvd_of_mem_divisors hd))
        have hpois := poisson_ap_bump_exact_finset d hd1 0 M hM N hN
        rw [hpois]
        have hmu_le : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
          by_cases hsf : Squarefree d
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
            simp
          · have h0 : ArithmeticFunction.moebius d = 0 := by
              rw [ArithmeticFunction.moebius]; simp [hsf]
            rw [h0]; simp
        obtain ⟨hsm, htsum_le⟩ := htail d hd1 M hM
        have hsm_C : Summable (fun h : ℤ => SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
            SwitchSqrt.eC (((h : ℝ) * ((0 : ℤ) : ℝ)) / (d : ℝ))) := by
          refine Summable.of_norm ?_
          simpa [norm_mul, SwitchSqrt.norm_eC] using hsm
        have hdiff_tsum :
            (∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((0 : ℤ) : ℝ)) / (d : ℝ))) - SwitchSqrt.bumpHat 0 =
            ∑' h : ℤ, if h = 0 then (0 : ℂ) else SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) := by
          have hsplit0 : (∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * ((0 : ℤ) : ℝ)) / (d : ℝ))) =
              SwitchSqrt.bumpHat 0 + ∑' h : ℤ, if h = 0 then (0 : ℂ) else
                SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) := by
            have h0 : (fun h : ℤ => SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((0 : ℤ) : ℝ)) / (d : ℝ))) =
                (fun h : ℤ => (if h = 0 then SwitchSqrt.bumpHat 0 else 0) +
                  (if h = 0 then 0 else SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)))) := by
              ext h
              by_cases hh : h = 0
              · subst hh; simp [SwitchSqrt.eC_zero]
              · simp [hh, SwitchSqrt.eC_zero]
            rw [h0, Summable.tsum_add]
            · simp
            · exact summable_of_ne_finset_zero (s := {0}) (fun h hh => by
                have hne : h ≠ 0 := by simpa using hh
                simp [hne])
            · refine Summable.of_norm ?_
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_) hsm
              split_ifs <;> simp
          rw [hsplit0]; ring
        have hrew : (ArithmeticFunction.moebius d : ℂ) *
              (((M / (d : ℝ) : ℝ) : ℂ) * ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ)) *
                SwitchSqrt.eC (((h : ℝ) * ((0 : ℤ) : ℝ)) / (d : ℝ))) -
            (ArithmeticFunction.moebius d : ℂ) * ((M / (d : ℝ) : ℝ) : ℂ) * SwitchSqrt.bumpHat 0 =
            (ArithmeticFunction.moebius d : ℂ) * ((M / (d : ℝ) : ℝ) : ℂ) *
              (∑' h : ℤ, if h = 0 then (0 : ℂ) else SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))) := by
          rw [← hdiff_tsum]; ring
        rw [hrew, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hnorm_tsum : ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else
            SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖ ≤
            ∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖ := by
          have hsm' : Summable (fun h : ℤ => ‖if h = 0 then (0 : ℂ) else
              SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by split_ifs <;> simp) hsm
          have hle := norm_tsum_le_tsum_norm hsm'
          refine hle.trans_eq ?_
          apply tsum_congr; intro h; split_ifs <;> simp
        calc ‖(ArithmeticFunction.moebius d : ℂ)‖ * (M / (d : ℝ)) *
              ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖
            ≤ 1 * (M / (d : ℝ)) *
              (∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖) := by
              have h1 := mul_le_mul_of_nonneg_right hmu_le (show (0 : ℝ) ≤ M / (d : ℝ) by positivity)
              exact mul_le_mul h1 hnorm_tsum (norm_nonneg _) (by positivity)
          _ = (M / (d : ℝ)) *
              (∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (d : ℝ))‖) := by rw [one_mul]
          _ ≤ C := htsum_le
    _ = C * ((q.divisors.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]




def kloostermanSum (q : ℕ) [NeZero q] (A B : ℤ) : ℂ :=
  ∑ x : (ZMod q)ˣ,
    SwitchSqrt.eC ((((A : ℝ) * ((x : ZMod q).val : ℝ)) +
      ((B : ℝ) * (((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℝ))) / (q : ℝ))

lemma norm_kloostermanSum_le (q : ℕ) [NeZero q] (A B : ℤ) :
    ‖kloostermanSum q A B‖ ≤
      ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd (Nat.gcd A.natAbs B.natAbs) q : ℝ) * (q : ℝ)) :=
  SwitchSqrt.norm_complete_kloosterman_int_le q A B





theorem inverse_completion_bump_exact (d q : ℕ) [NeZero d] [NeZero q]
    (hcop : Nat.Coprime d q) (n₀ b : ℤ) (M : ℝ) (hM : 0 < M) (N : ℕ) (hN : 3 * M ≤ (N : ℝ)) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)),
        SwitchSqrt.bumpC ((n : ℝ) / M) *
          SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) =
      ((M / ((d * q : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ, SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
          SwitchSqrt.eC (((n₀ : ℝ) * (((q : ZMod d)⁻¹).val : ℝ) * (h : ℝ)) / (d : ℝ)) *
          kloostermanSum q (h * ((((d : ZMod q)⁻¹).val : ℕ) : ℤ)) b := by
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hdq1 : 1 ≤ d * q := Nat.mul_pos hd1 hq1
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1

  set inv_q_d : ℕ := ((q : ZMod d)⁻¹).val
  set inv_d_q : ℕ := ((d : ZMod q)⁻¹).val
  have hq_inv : ((q : ZMod d) * (inv_q_d : ZMod d)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime q d).mpr hcop.symm)
  have hd_inv : ((d : ZMod q) * (inv_d_q : ZMod q)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d q).mpr hcop)
  let liftClass (x : (ZMod q)ˣ) : ℤ :=
    (((x : ZMod q).val : ℤ)) * (d : ℤ) * (inv_d_q : ℤ) + n₀ * (q : ℤ) * (inv_q_d : ℤ)
  have hlift_iff : ∀ (n : ℕ) (x : (ZMod q)ˣ),
      ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x) ↔
        (n : ZMod q) = (x : ZMod q) ∧ (d : ℤ) ∣ ((n : ℤ) - n₀) := by
    intro n x
    have hcopZ : IsCoprime (d : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hdq_iff : ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x) ↔
        (d : ℤ) ∣ ((n : ℤ) - liftClass x) ∧ (q : ℤ) ∣ ((n : ℤ) - liftClass x) := by
      rw [Nat.cast_mul]
      exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun ⟨h1, h2⟩ => hcopZ.mul_dvd h1 h2⟩
    rw [hdq_iff]
    constructor
    · rintro ⟨hd_dvd, hq_dvd⟩
      constructor
      · rw [← sub_eq_zero]
        have hq0 : ((n : ZMod q) - (liftClass x : ZMod q)) = 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - liftClass x) q).mpr hq_dvd
        have hlift_q : ((liftClass x : ℤ) : ZMod q) = (x : ZMod q) := by
          dsimp [liftClass]; push_cast
          rw [ZMod.natCast_self, mul_zero, zero_mul, add_zero, mul_assoc, hd_inv, mul_one,
              ZMod.natCast_zmod_val]
        simpa [hlift_q] using hq0
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hd0 : ((n : ZMod d) - (liftClass x : ZMod d)) = 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - liftClass x) d).mpr hd_dvd
        have hlift_d : ((liftClass x : ℤ) : ZMod d) = (n₀ : ZMod d) := by
          dsimp [liftClass]; push_cast
          rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add, mul_assoc, hq_inv, mul_one]
        simpa [hlift_d] using hd0
    · rintro ⟨hnq, hnd⟩
      constructor
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hlift_d : ((liftClass x : ℤ) : ZMod d) = (n₀ : ZMod d) := by
          dsimp [liftClass]; push_cast
          rw [ZMod.natCast_self, mul_zero, zero_mul, zero_add, mul_assoc, hq_inv, mul_one]
        have hd0 : ((n : ZMod d) - (n₀ : ZMod d)) = 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - n₀) d).mpr hnd
        simpa [hlift_d] using hd0
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hlift_q : ((liftClass x : ℤ) : ZMod q) = (x : ZMod q) := by
          dsimp [liftClass]; push_cast
          rw [ZMod.natCast_self, mul_zero, zero_mul, add_zero, mul_assoc, hd_inv, mul_one,
              ZMod.natCast_zmod_val]
        simp [hlift_q, hnq]

  have hpart : (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)),
        SwitchSqrt.bumpC ((n : ℝ) / M) *
          SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))) =
      ∑ x : (ZMod q)ˣ,
        SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x)),
            SwitchSqrt.bumpC ((n : ℝ) / M)) := by
    have hrhs : ∀ x : (ZMod q)ˣ,
        SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x)),
            SwitchSqrt.bumpC ((n : ℝ) / M)) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (x : ZMod q) ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)),
          SwitchSqrt.bumpC ((n : ℝ) / M) *
            SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) := by
      intro x
      rw [Finset.mul_sum]
      have hfeq : (Finset.Icc 1 N).filter (fun n : ℕ => ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x)) =
          (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (x : ZMod q) ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)) := by
        ext n; simp only [Finset.mem_filter, hlift_iff]
      rw [hfeq]
      apply Finset.sum_congr rfl
      intro n hn
      have hnx : (n : ZMod q) = (x : ZMod q) := (Finset.mem_filter.mp hn).2.1
      have hinv_eq : (n : ZMod q)⁻¹ = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        rw [hnx]
        have h1 : (x : ZMod q) * (x : ZMod q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ x.isUnit
        have h2 : ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * (x : ZMod q) = 1 := by exact_mod_cast x.inv_mul
        calc (x : ZMod q)⁻¹ = 1 * (x : ZMod q)⁻¹ := (one_mul _).symm
          _ = (((x⁻¹ : (ZMod q)ˣ) : ZMod q) * (x : ZMod q)) * (x : ZMod q)⁻¹ := by rw [h2]
          _ = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) * ((x : ZMod q) * (x : ZMod q)⁻¹) := mul_assoc _ _ _
          _ = ((x⁻¹ : (ZMod q)ˣ) : ZMod q) := by rw [h1, mul_one]
      rw [hinv_eq, mul_comm]
    simp_rw [hrhs, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcond : Nat.Coprime n q ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)
    · rw [ite_eq_left hcond]
      have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hcond.1
      obtain ⟨x₀, hx₀⟩ := hu
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀, hcond.2]
      · intro x _ hne
        have : (n : ZMod q) ≠ (x : ZMod q) := fun h => hne (Units.ext (hx₀.trans h).symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · rw [ite_eq_right hcond]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ ((n : ZMod q) = (x : ZMod q) ∧ (d : ℤ) ∣ ((n : ℤ) - n₀)) := by
        rintro ⟨hnx, hnd⟩
        apply hcond
        refine ⟨?_, hnd⟩
        exact (ZMod.isUnit_iff_coprime n q).mp (hnx ▸ x.isUnit)
      simp [hnot]
  rw [hpart]

  obtain ⟨_, _, hsm_base⟩ := tsum_bumpHat_scaled_le
  have hsm_all : ∀ x : (ZMod q)ˣ, Summable (fun h : ℤ =>
      SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
        (SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
          SwitchSqrt.eC (((h : ℝ) * (liftClass x : ℝ)) / ((d * q : ℕ) : ℝ)))) := by
    intro x
    obtain ⟨hsm_bh, _⟩ := hsm_base (d * q) hdq1 M hM
    refine Summable.of_norm ?_
    simpa [norm_mul, SwitchSqrt.norm_eC] using hsm_bh
  have hexpand : ∀ x : (ZMod q)ˣ,
      SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ((d * q : ℕ) : ℤ) ∣ ((n : ℤ) - liftClass x)),
          SwitchSqrt.bumpC ((n : ℝ) / M)) =
      ((M / ((d * q : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ,
          SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
            (SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
              SwitchSqrt.eC (((h : ℝ) * (liftClass x : ℝ)) / ((d * q : ℕ) : ℝ))) := by
    intro x
    rw [poisson_ap_bump_exact_finset (d * q) hdq1 (liftClass x) M hM N hN,
        ← mul_assoc, mul_comm (SwitchSqrt.eC _), mul_assoc, ← tsum_mul_left]
  simp_rw [hexpand, ← Finset.mul_sum]
  congr 1
  rw [← Summable.tsum_finsetSum (fun x _ => hsm_all x)]
  apply tsum_congr
  intro h
  unfold kloostermanSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _

  have hphase : ((h : ℝ) * (liftClass x : ℝ)) / ((d * q : ℕ) : ℝ) =
      (((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ) +
      ((n₀ : ℝ) * (inv_q_d : ℝ) * (h : ℝ)) / (d : ℝ) := by
    dsimp [liftClass]; push_cast
    field_simp [hdpos.ne', hqpos.ne']
  rw [hphase, SwitchSqrt.eC_add]
  have hcombine : SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
      SwitchSqrt.eC ((((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) =
      SwitchSqrt.eC (((((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) +
        ((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ))) / (q : ℝ)) := by
    rw [← SwitchSqrt.eC_add]; congr 1; ring
  calc SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
        (SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
          (SwitchSqrt.eC ((((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) *
            SwitchSqrt.eC (((n₀ : ℝ) * (inv_q_d : ℝ) * (h : ℝ)) / (d : ℝ))))
      = SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
          SwitchSqrt.eC (((n₀ : ℝ) * (inv_q_d : ℝ) * (h : ℝ)) / (d : ℝ)) *
          (SwitchSqrt.eC (((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ)) / (q : ℝ)) *
            SwitchSqrt.eC ((((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ))) := by ring
    _ = SwitchSqrt.bumpHat ((h : ℝ) * M / ((d * q : ℕ) : ℝ)) *
          SwitchSqrt.eC (((n₀ : ℝ) * (inv_q_d : ℝ) * (h : ℝ)) / (d : ℝ)) *
          SwitchSqrt.eC (((((h * (inv_d_q : ℤ) : ℤ) : ℝ) * ((x : ZMod q).val : ℝ)) +
            ((b : ℝ) * ((((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ))) / (q : ℝ)) := by rw [hcombine]



theorem weil_bump_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (b : ℤ) (M : ℝ), 0 < M →
      ∀ (N : ℕ), 3 * M ≤ (N : ℝ) →
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q),
            SwitchSqrt.bumpC ((n : ℝ) / M) *
              SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ))‖ ≤
          C * ((q.divisors.card : ℝ)) *
            ((M / (q : ℝ)) * (Nat.gcd b.natAbs q : ℝ) +
              Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ))) := by
  obtain ⟨C₁, hC₁, htail⟩ := tsum_bumpHat_scaled_le
  obtain ⟨c₀, hc₀_1, hc₀_le, hc₀_eq⟩ := SwitchSqrt.bumpHat_zero_real
  refine ⟨max 2 C₁, by positivity, ?_⟩
  intro q _ b M hM N hN
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q) =
      (Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q ∧ ((1 : ℕ) : ℤ) ∣ ((n : ℤ) - 0)) := by
    ext n; simp
  rw [hfilt, inverse_completion_bump_exact 1 q (Nat.coprime_one_left q) 0 b M hM N hN]
  simp only [one_mul, Nat.cast_one, Int.cast_zero, zero_mul, zero_div, SwitchSqrt.eC_zero, mul_one]
  obtain ⟨hsm_bh, htsum_bh⟩ := htail q hq1 M hM

  set f : ℤ → ℂ := fun h => SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ)) *
      kloostermanSum q (h * ((((1 : ZMod q)⁻¹).val : ℕ) : ℤ)) b
  have hK_bd : ∀ h : ℤ, ‖kloostermanSum q (h * ((((1 : ZMod q)⁻¹).val : ℕ) : ℤ)) b‖ ≤
      ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) := by
    intro h
    have h1 := norm_kloostermanSum_le q (h * ((((1 : ZMod q)⁻¹).val : ℕ) : ℤ)) b
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq1)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  have hsm_f : Summable (fun h : ℤ => ‖f h‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_)
      (hsm_bh.mul_right (((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ))))
    dsimp [f]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK_bd h) (norm_nonneg _)
  have hsplit : (∑' h : ℤ, f h) = f 0 + ∑' h : ℤ, if h = 0 then (0 : ℂ) else f h := by
    have heq : f = fun h => (if h = 0 then f 0 else 0) + (if h = 0 then 0 else f h) := by
      ext h; by_cases hh : h = 0 <;> simp [hh]
    conv_lhs => rw [heq]
    rw [Summable.tsum_add]
    · simp
    · exact summable_of_ne_finset_zero (s := {0}) (fun h hh => by
        have hne : h ≠ 0 := by simpa using hh
        simp [hne])
    · refine Summable.of_norm ?_
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by split_ifs <;> simp) hsm_f
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h0_bound : ‖f 0‖ ≤ 2 * ((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ) := by
    dsimp [f]
    rw [Int.cast_zero, zero_mul, zero_div, zero_mul, norm_mul, hc₀_eq, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hram : ‖kloostermanSum q 0 b‖ ≤ ((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ) := by

      have heq_ram : kloostermanSum q 0 b =
          ∑ x : (ZMod q)ˣ, SwitchSqrt.eC (((b : ℝ) * ((x : ZMod q).val : ℝ)) / (q : ℝ)) := by
        unfold kloostermanSum
        refine Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ) _ _ ?_
        intro x
        simp
      rw [heq_ram]
      exact SwitchSqrt.norm_ramanujan_sum_le q b
    calc c₀ * ‖kloostermanSum q 0 b‖
        ≤ 2 * (((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ)) :=
          mul_le_mul hc₀_le hram (norm_nonneg _) (by norm_num)
      _ = 2 * ((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ) := by ring
  have hnz_bound : (M / (q : ℝ)) * ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else f h‖ ≤
      C₁ * ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) := by
    have hsm_nz : Summable (fun h : ℤ => ‖if h = 0 then (0 : ℂ) else f h‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => by split_ifs <;> simp) hsm_f
    have hsm_bh_nz : Summable (fun h : ℤ => if h = 0 then (0 : ℝ) else
        ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ))‖) :=
      Summable.of_nonneg_of_le (fun h => by split_ifs <;> positivity) (fun h => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hsm_bh
    have h1 := norm_tsum_le_tsum_norm hsm_nz
    have h2 : (∑' h : ℤ, ‖if h = 0 then (0 : ℂ) else f h‖) ≤
        ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) *
          (∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ))‖) := by
      rw [← tsum_mul_left]
      refine hsm_nz.tsum_le_tsum (fun h => ?_) (hsm_bh_nz.mul_left _)
      split_ifs
      · simp
      · dsimp [f]; rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK_bd h) (norm_nonneg _)
    calc (M / (q : ℝ)) * ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else f h‖
        ≤ (M / (q : ℝ)) * (((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) *
            (∑' h : ℤ, if h = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ))‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) *
            ((M / (q : ℝ)) * (∑' h : ℤ, if h = 0 then (0 : ℝ) else
              ‖SwitchSqrt.bumpHat ((h : ℝ) * M / (q : ℝ))‖)) := by ring
      _ ≤ ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) * C₁ :=
          mul_le_mul_of_nonneg_left htsum_bh (by positivity)
      _ = C₁ * ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) := by ring
  calc (M / (q : ℝ)) * ‖f 0 + ∑' h : ℤ, if h = 0 then (0 : ℂ) else f h‖
      ≤ (M / (q : ℝ)) * (‖f 0‖ + ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else f h‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)
    _ = (M / (q : ℝ)) * ‖f 0‖ + (M / (q : ℝ)) * ‖∑' h : ℤ, if h = 0 then (0 : ℂ) else f h‖ := by ring
    _ ≤ (M / (q : ℝ)) * (2 * ((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ)) +
          C₁ * ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) := add_le_add (mul_le_mul_of_nonneg_left h0_bound (by positivity)) hnz_bound

    _ ≤ max 2 C₁ * ((q.divisors.card : ℝ)) *
          ((M / (q : ℝ)) * (Nat.gcd b.natAbs q : ℝ) +
            Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ))) := by
        have h2le : (2 : ℝ) ≤ max 2 C₁ := le_max_left _ _
        have hCle : C₁ ≤ max 2 C₁ := le_max_right _ _
        nlinarith [show (0 : ℝ) ≤ (M / (q : ℝ)) * ((q.divisors.card : ℝ)) * (Nat.gcd b.natAbs q : ℝ) by positivity,
          show (0 : ℝ) ≤ ((q.divisors.card : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs q : ℝ) * (q : ℝ)) by positivity]

end PoissonAndCompletion

end

end Conjectures.Goldbach.Maynard11over21
