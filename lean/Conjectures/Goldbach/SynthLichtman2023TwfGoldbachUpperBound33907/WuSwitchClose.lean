import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchCells
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsScale

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, WeakChenUnrestrictedComplementMass/ChenCoverEdge.lean.
Revision acd786e73c02e7cfeba4e7cda998230a839c7413, Apache-2.0.
Modified by Tazocin for a variable number of prime factors and a second exceptional
set containing all coincident primes and all pairs close on the multiplicative scale.

At a fixed product all coordinates lie in the image of any one representation.
The resulting bounded multiplicity lets us count exceptional integers directly.
-/

noncomputable section

namespace WuChen.Cells

open Finset Filter
open scoped Classical
open ChenMass.Bins (denom)

variable {j k N K : ℕ} {v w : Family j}

private theorem value_bounds (hv : v ∈ pool j N) : 0 < prod v ∧ prod v < N := by
  constructor
  · rw [← coords_prod]
    exact prod_pos fun i _ => (coords_mem hv i).1.pos
  · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := (mem_filter.mp hv).2
    exact hp

private theorem coords_of_eq (hv : v ∈ pool j N) (hw : w ∈ pool j N)
    (he : prod v = prod w) (i : Fin (j+3)) :
    coords v i ∈ univ.image (coords w) := by
  have hd : coords v i ∣ ∏ l, coords w l := by
    rw [coords_prod, ← he, ← coords_prod]
    exact dvd_prod_of_mem _ (mem_univ i)
  have hp := (coords_mem hv i).1
  by_contra hn
  apply hp.coprime_iff_not_dvd.mp _ hd
  refine Nat.coprime_fintype_prod_right_iff.mpr fun l => hp.coprime_iff_not_dvd.mpr fun hl => ?_
  exact hn (mem_image.mpr ⟨l, mem_univ _, ((Nat.prime_dvd_prime_iff_eq hp
    (coords_mem hw l).1).mp hl).symm⟩)

/-- A coarse multiplicity bound that also allows repeated primes. -/
theorem card_by_products {S : Finset (Family j)} {T : Finset ℕ}
    (hs : S ⊆ pool j N) (ht : ∀ v ∈ S, prod v ∈ T) :
    S.card ≤ (j+3)^(j+3) * T.card := by
  refine card_le_mul_card_image_of_maps_to ht _ fun m _ => ?_
  by_cases h : (S.filter (fun v => prod v = m)).Nonempty
  · obtain ⟨w, hw⟩ := h
    obtain ⟨hw, hm⟩ := mem_filter.mp hw
    let A := univ.image (coords w)
    have ha : A.card ≤ j+3 := card_image_le.trans (by simp)
    have hu : (S.filter (fun v => prod v = m)).image coords ⊆
        Fintype.piFinset (fun _ : Fin (j+3) => A) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      obtain ⟨hv, hm'⟩ := mem_filter.mp hv
      exact Fintype.mem_piFinset.mpr (coords_of_eq (hs hv) (hs hw) (hm'.trans hm.symm))
    have hc := card_le_card hu
    rw [card_image_of_injective _ coords_injective, Fintype.card_piFinset_const] at hc
    exact hc.trans (Nat.pow_le_pow_left ha _)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

private def ends (N K : ℕ) : Finset ℕ :=
  Icc 1 (N/K) ∪ Ico (N - (2*N)/K) N

private theorem mem_ends (hv : v ∈ pool j N) (hK : 0 < K)
    (hn : ¬ Middle N K v) : prod v ∈ ends N K := by
  obtain ⟨hp, hu⟩ := value_bounds hv
  by_cases h : N ≤ prod v * K
  · have ht : N*K < prod v*K + 2*N := lt_of_not_ge fun hh => hn ⟨h, hh⟩
    have hs : N - prod v ≤ (2*N)/K := by
      apply (Nat.le_div_iff_mul_le hK).mpr
      rw [Nat.sub_mul]
      omega
    exact mem_union.mpr (.inr (mem_Ico.mpr ⟨by omega, hu⟩))
  · exact mem_union.mpr (.inl (mem_Icc.mpr ⟨hp, (Nat.le_div_iff_mul_le hK).mpr
      (le_of_not_ge h)⟩))

private theorem ends_card (N K : ℕ) (hK : 0 < K) :
    ((ends N K).card : ℝ) ≤ 3 * (N : ℝ) / K := by
  have hc : (ends N K).card ≤ N/K + (2*N)/K := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Ico]
    exact Nat.add_le_add le_rfl ((show ∀ x y : ℕ, x - (x - y) ≤ y from
      fun x y => by omega) N ((2*N)/K))
  have hb : (ends N K).card * K ≤ 3*N := by
    refine (Nat.mul_le_mul_right K hc).trans ?_
    rw [Nat.add_mul]
    have h₁ := Nat.div_mul_le_self N K
    have h₂ := Nat.div_mul_le_self (2*N) K
    omega
  exact (le_div_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)).mpr (by exact_mod_cast hb)

/-- The first two factors are q and t. The remaining product is at most N/q². -/
private def slice (N K q : ℕ) : Finset ℕ :=
  (Icc q (q + q/K)).biUnion fun t =>
    (Ioc 0 (N/(q*q))).image (fun u => q*t*u)

private def near (N K : ℕ) : Finset ℕ := (Icc K N).biUnion (slice N K)

private theorem mem_near (hv : v ∈ pool j N)
    (hk : (((k+1)^4 : ℕ) : ℝ) ≤ (N : ℝ)^b) (hn : ¬ Far k v) :
    prod v ∈ near N ((k+1)^4) := by
  unfold Far at hn
  push Not at hn
  obtain ⟨i, l, hil, htl, hclose⟩ := hn
  let q := coords v i
  let t := coords v l
  let K := (k+1)^4
  have hK : 0 < K := by unfold K; positivity
  have hq : K ≤ q := by exact_mod_cast hk.trans (coords_mem hv i).2.1
  have hp : 0 < q := hK.trans_le hq
  have ht : q ≤ t := htl
  have hs : t - q ≤ q/K := by
    apply (Nat.le_div_iff_mul_le hK).mpr
    rw [Nat.sub_mul]
    change t * K ≤ q * (1 + K) at hclose
    rw [Nat.mul_add, Nat.mul_one] at hclose
    omega
  have ht' : t ≤ q + q/K := by
    simpa only [Nat.add_sub_of_le ht] using Nat.add_le_add_left hs q
  have hd : q*t ∣ prod v := by
    rw [← coords_prod]
    have hh := prod_dvd_prod_of_subset {i,l} univ (coords v) (subset_univ _)
    simpa only [prod_pair hil] using hh
  obtain ⟨hpv, hnv⟩ := value_bounds hv
  obtain ⟨u, hu⟩ := hd
  have h0 : 0 < u := Nat.pos_of_ne_zero fun hz => by simp [hu, hz] at hpv
  have hu' : u ≤ N/(q*q) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp hp)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right u (Nat.mul_le_mul_left q ht)).trans (hu.ge.trans hnv.le)
  exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨hq, (coords_mem hv i).2.2.le⟩,
    mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨ht, ht'⟩, mem_image.mpr
      ⟨u, mem_Ioc.mpr ⟨h0, hu'⟩, hu.symm⟩⟩⟩

private theorem slice_card (N K q : ℕ) (hK : 0 < K) (hq : K ≤ q) :
    ((slice N K q).card : ℝ) ≤ 2 * (N : ℝ) / K * (q : ℝ)⁻¹ := by
  have hs : (slice N K q).card ≤ (q/K + 1) * (N/(q*q)) := by
    unfold slice
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _t ∈ Icc q (q + q/K), N/(q*q) := sum_le_sum fun _ _ =>
        card_image_le.trans (by rw [Nat.card_Ioc, Nat.sub_zero])
      _ = _ := by
        rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_assoc q (q/K) 1,
          Nat.add_sub_cancel_left]
  have hmul : (q/K+1)*K ≤ 2*q := by
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.div_mul_le_self q K
    omega
  have hb : (slice N K q).card * q * K ≤ 2*N := calc
    _ ≤ (q/K + 1) * (N/(q*q)) * q * K :=
      Nat.mul_le_mul_right K (Nat.mul_le_mul_right q hs)
    _ = ((q/K + 1)*K) * q * (N/(q*q)) := by ring
    _ ≤ (2*q) * q * (N/(q*q)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    _ = 2 * (N/(q*q)*(q*q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hK.trans_le hq : (0 : ℝ) < q),
    le_div_iff₀ (by exact_mod_cast hK : (0 : ℝ) < K)]
  exact_mod_cast hb

private theorem near_card (hN : 0 < N) (hi : N ≤ 2^k) :
    ((near N ((k+1)^4)).card : ℝ) ≤ 4 * (N : ℝ) / ((k : ℝ)+1)^3 := by
  let K := (k+1)^4
  have hK : 0 < K := by unfold K; positivity
  have hsub : Icc K N ⊆ Icc 1 N := fun q hq => mem_Icc.mpr
    ⟨hK.trans_le (mem_Icc.mp hq).1, (mem_Icc.mp hq).2⟩
  have hhar : (∑ q ∈ Icc K N, (q : ℝ)⁻¹) ≤ 2 * ((k : ℝ)+1) := calc
    _ ≤ ∑ q ∈ Icc 1 N, (q : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
    _ ≤ 1 + ChenMass.Bins.R k := by
      exact add_le_add_right (Real.log_le_log (by positivity) (Nat.cast_le.mpr hi)) 1
    _ ≤ _ := by linarith [ChenMass.Bins.Good.r_le k, Nat.cast_nonneg (α := ℝ) k]
  calc
    _ ≤ ∑ q ∈ Icc K N, ((slice N K q).card : ℝ) := by
      unfold near
      exact_mod_cast card_biUnion_le (s := Icc K N) (t := slice N K)
    _ ≤ ∑ q ∈ Icc K N, 2 * (N : ℝ) / K * (q : ℝ)⁻¹ :=
      sum_le_sum fun q hq => slice_card N K q hK (mem_Icc.mp hq).1
    _ = 2 * (N : ℝ) / K * (∑ q ∈ Icc K N, (q : ℝ)⁻¹) := (mul_sum ..).symm
    _ ≤ 2 * (N : ℝ) / K * (2 * ((k : ℝ)+1)) := mul_le_mul_of_nonneg_left hhar (by positivity)
    _ = _ := by
      simp only [K, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

/-- The closeness denominator is eventually no larger than any coordinate. -/
private theorem denom_four_le :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → (((k+1)^4 : ℕ) : ℝ) ≤ (N : ℝ)^b := by
  have hb : 0 < b := by unfold b; norm_num
  have hr : 1 < (2 : ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  have he := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 hr).def
    (by norm_num : (0 : ℝ) < 1/32)
  filter_upwards [he, eventually_ge_atTop 1] with k hk hk1 N hN
  change ‖(k : ℝ)^4‖ ≤ 1/32 * ‖((2 : ℝ)^b)^k‖ at hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hk
  have hpow : ((2 : ℝ)^b)^k ≤ 2 * (N : ℝ)^b := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm b, Real.rpow_natCast_mul (by norm_num)]
    refine (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN :
      (2 : ℝ)^k ≤ 2 * N) hb.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h₂ : (2 : ℝ)^b ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) (by unfold b; norm_num : b ≤ 1)
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have hinc : (k : ℝ) + 1 ≤ 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine (pow_le_pow_left₀ (by positivity) hinc 4).trans ?_
  rw [mul_pow]
  linarith only [hk, hpow]

theorem close_bound (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      (((pool j N).filter fun v => ¬ (Middle N (denom k) v ∧ Far k v)).card : ℝ) ≤
        C * ((2^k : ℕ) : ℝ) / ((k : ℝ) + 1)^3 := by
  let M := (j+3)^(j+3)
  refine ⟨7 * (M : ℝ), by unfold M; positivity, ?_⟩
  filter_upwards [denom_four_le] with k hk N hlow hhigh
  have hN : 0 < N := by
    have : 0 < 2^k := by positivity
    omega
  have hden : 0 < denom k := by unfold denom; positivity
  let S := (pool j N).filter fun v => ¬ (Middle N (denom k) v ∧ Far k v)
  let T := ends N (denom k) ∪ near N ((k+1)^4)
  have ht : ∀ v ∈ S, prod v ∈ T := by
    intro v hv
    obtain ⟨hp, hb⟩ := mem_filter.mp hv
    by_cases hm : Middle N (denom k) v
    · exact mem_union_right _ (mem_near hp (hk N hlow) (fun hf => hb ⟨hm, hf⟩))
    · exact mem_union_left _ (mem_ends hp hden hm)
  have hm : S.card ≤ M * T.card := card_by_products (N := N) (filter_subset _ _) ht
  have he := ends_card N (denom k) hden
  simp only [denom, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at he
  have hb : (T.card : ℝ) ≤ 7 * (N : ℝ) / ((k : ℝ)+1)^3 := calc
    _ ≤ ((ends N (denom k)).card : ℝ) + ((near N ((k+1)^4)).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    _ ≤ _ := by
      refine (add_le_add he (near_card hN hhigh)).trans_eq ?_
      ring
  calc
    _ ≤ (M : ℝ) * T.card := by exact_mod_cast hm
    _ ≤ (M : ℝ) * (7 * N / ((k : ℝ)+1)^3) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 7 * (M : ℝ) * N / ((k : ℝ)+1)^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhigh) (by positivity)) (by positivity)

end WuChen.Cells

end
