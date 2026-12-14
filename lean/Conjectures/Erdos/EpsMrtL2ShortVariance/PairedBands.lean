import Conjectures.Erdos.EpsMrtL2ShortVariance.PairSieve

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private theorem disjoint_prime_pair_avoidance (P Q : Finset ℕ) (hdis : Disjoint P Q)
    (Y : ℝ) (hY : 0 ≤ Y)
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ (p : ℝ) ≤ Y)
    (A N d r : ℕ) [NeZero N] :
    (uniformFiniteLaw (Fin N)).probability
      (fun j => mrtPrimeAvoids P (A + j.val) ∧ mrtPrimeAvoids Q (A + j.val + d)) ≤
      Real.exp (-(∑ p ∈ P ∪ Q, 1 / (p : ℝ))) +
        Real.exp (2 * ∑ p ∈ P ∪ Q, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) +
        1 / (N : ℝ) * (2 * r + 1 : ℕ) * (((P ∪ Q).card : ℝ) * Y + 1) ^ (2 * r) := by
  let (p : (P ∪ Q : Finset ℕ)) : NeZero (p : ℕ) := ⟨(hP p p.property).1.ne_zero⟩
  let E := fun (p : (P ∪ Q : Finset ℕ)) (x : ZMod (p : ℕ)) =>
    if (p : ℕ) ∈ P then x = 0 else x + (d : ZMod (p : ℕ)) = 0
  have hdens (p : (P ∪ Q : Finset ℕ)) :
      (uniformZModLaw (p : ℕ)).probability (E p) = 1 / (p : ℝ) := by
    unfold E
    by_cases h : (p : ℕ) ∈ P
    · simp only [h, ite_true]
      exact oneFormBadDensity p
    · simp [h, add_eq_zero_iff_eq_neg, FiniteLaw.probability, FiniteLaw.average, uniformZModLaw]
  have he : avoidsEvents univ
      (fun p : (P ∪ Q : Finset ℕ) => fun j : Fin N => E p ((A + j.val : ℕ) : ZMod (p : ℕ))) =
      fun j => mrtPrimeAvoids P (A + j.val) ∧ mrtPrimeAvoids Q (A + j.val + d) := by
    funext j
    apply propext
    simp only [avoidsEvents, mem_univ, forall_true_left, mrtPrimeAvoids]
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · simpa only [E, hp, ite_true, ZMod.natCast_eq_zero_iff] using
          h ⟨p, mem_union_left Q hp⟩
      · have hp' : p ∉ P := fun hp' => disjoint_left.mp hdis hp' hp
        simpa only [E, hp', ite_false, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] using
          h ⟨p, mem_union_right P hp⟩
    · rintro ⟨hp, hq⟩ p
      by_cases hp' : (p : ℕ) ∈ P
      · simpa only [E, hp', ite_true, ZMod.natCast_eq_zero_iff] using hp p hp'
      · have hq' := (mem_union.mp p.property).resolve_left hp'
        simpa only [E, hp', ite_false, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] using hq p hq'
  have hs := finite_interval_sieve (fun p : (P ∪ Q : Finset ℕ) => (p : ℕ))
    (primeSet_pairwise_coprime (P ∪ Q) (fun p hp => (hP p hp).1)) A N E r Y hY
    (fun p => (hP p p.property).2)
  simp_rw [he, hdens, Fintype.card_coe] at hs
  have hm := one_sub_product_le_exp (fun p : (P ∪ Q : Finset ℕ) => 1 / (p : ℝ)) (fun p => by
    have hh : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (hP p p.property).1.two_le
    exact (div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
  have ht := elementarySymmetric_exp_bound (univ : Finset (P ∪ Q : Finset ℕ))
    (fun p => 1 / (p : ℝ)) (fun _ _ => by positivity) (2 * r + 1) 2 (by norm_num)
  have hsum : (∑ p : (P ∪ Q : Finset ℕ), 1 / (p : ℝ)) = ∑ p ∈ P ∪ Q, 1 / (p : ℝ) :=
    (sum_subtype (p := fun p : ℕ => p ∈ P ∪ Q) (P ∪ Q) (fun _ => Iff.rfl)
      (fun p : ℕ => (1 : ℝ) / p)).symm
  rw [hsum] at hm ht
  exact hs.trans (add_le_add (add_le_add hm ht) le_rfl)

set_option maxHeartbeats 900000 in
theorem paired_prime_bands :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (P₁ Q₁ P₂ Q₂ : ℝ), 2 ≤ P₁ → 2 ≤ P₂ → P₁ ≤ Q₁ → P₂ ≤ Q₂ →
      let S := mrtPrimeBand P₁ Q₁
      let U := mrtPrimeBand P₂ Q₂
      let Y := max Q₁ Q₂
      Y ≤ Real.exp (L ^ (99 / 100 : ℝ)) →
      ∀ (A N d : ℕ) [NeZero N],
      (1 / 2 : ℝ) * Real.exp (L ^ (199 / 200 : ℝ)) ≤ (N : ℝ) →
      0 < d →
      (Disjoint S U ∨ (P₁ = P₂ ∧ Q₁ = Q₂ ∧ Real.log (d : ℝ) ≤ P₁ * Real.log 2)) →
      (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids S (A + j.val) ∧ mrtPrimeAvoids U (A + j.val + d)) ≤
        C * (Real.log P₁ / Real.log Q₁) * (Real.log P₂ / Real.log Q₂) + 2 * L ^ (-100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := mrt_prime_band_product
  obtain ⟨_, _, hMert⟩ := PrimeReciprocalInput.rough_scale primeReciprocalInput
  refine ⟨Real.exp 1 * C ^ 2, by positivity, ?_⟩
  filter_upwards [hMert, eventually_sieve_boundary_cost 222 1 (by norm_num) (by norm_num),
    eventually_ge_atTop (Real.exp 1)] with L hMert hrem hL
  intro P₁ Q₁ P₂ Q₂ hP₁ hP₂ hPQ₁ hPQ₂
  dsimp only
  let S := mrtPrimeBand P₁ Q₁
  let U := mrtPrimeBand P₂ Q₂
  let Y := max Q₁ Q₂
  intro hY A N d _ hN hd hcase
  let r : ℕ := ⌈110 * Real.log L⌉₊
  let W := Real.exp (L ^ (99 / 100 : ℝ))
  have hL₁ : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hL
  have hLlog : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hY₀ : 0 ≤ Y := (by linarith : (0 : ℝ) ≤ Q₁).trans (le_max_left _ _)
  have hSU : S ∪ U ⊆ sievePrimesUpTo Y := union_subset
    (sdiff_subset.trans (mrt_sievePrimesUpTo_mono (le_max_left _ _)))
    (sdiff_subset.trans (mrt_sievePrimesUpTo_mono (le_max_right _ _)))
  have hsum (V : Finset ℕ) (hV : V ⊆ S ∪ U) :
      (∑ p ∈ V, 1 / (p : ℝ)) ≤ (5 / 4 : ℝ) * Real.log L :=
    (sum_le_sum_of_subset_of_nonneg (hV.trans (hSU.trans (mrt_sievePrimesUpTo_mono hY)))
      (fun _ _ _ => by positivity)).trans hMert.2
  have hrlo : 110 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 110 * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hR : ((2 * r : ℕ) : ℝ) ≤ 222 * Real.log L := by push_cast; linarith
  have hj : 220 * Real.log L ≤ ((2 * r + 1 : ℕ) : ℝ) := by push_cast; linarith
  have htail (V : Finset ℕ) (hV : V ⊆ S ∪ U) {v : ℝ} (hv : v ≤ 4) (hv₀ : 0 ≤ v) :
      Real.exp (v * ∑ p ∈ V, 1 / (p : ℝ)) / (2 : ℝ) ^ (2 * r + 1) ≤
        L ^ (-100 : ℝ) := by
    let M := ∑ p ∈ V, 1 / (p : ℝ)
    have hM : 2 * M ≤ 5 * Real.log L := by linarith only [hsum V hV, hLlog]
    apply le_trans _ (mrt_exponential_sieve_tail (2 * M) L (2 * r + 1) hL₁ hM hj)
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr _) (by positivity)
    have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ M by unfold M; positivity)
    change v * M ≤ _
    linarith
  have hboundary (V : Finset ℕ) (hV : V ⊆ S ∪ U) :
      1 / (N : ℝ) * (2 * r + 1 : ℕ) * (((V.card : ℝ) * Y + 1) ^ (2 * r)) ≤
        L ^ (-100 : ℝ) := by
    have hc : (V.card : ℝ) ≤ Y := by
      have hh : (V.card : ℝ) ≤ (sievePrimesUpTo Y).card := by
        exact_mod_cast card_le_card (hV.trans hSU)
      exact hh.trans (sievePrimesUpTo_card_le Y hY₀)
    exact hrem Y (V.card : ℝ) N (2 * r) hY₀ (Nat.cast_nonneg _) hc hY hR hN
  have hp₁ := hprod P₁ Q₁ hP₁ hPQ₁
  have hp₂ := hprod P₂ Q₂ hP₂ hPQ₂
  change _ ≤ _ at hp₁ hp₂
  have hmul := mul_le_mul hp₁ hp₂ (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans hp₁)
  have hmul' :
      Real.exp (-(∑ p ∈ S, 1 / (p : ℝ))) * Real.exp (-(∑ p ∈ U, 1 / (p : ℝ))) ≤
        C ^ 2 * (Real.log P₁ / Real.log Q₁) * (Real.log P₂ / Real.log Q₂) :=
    hmul.trans_eq (by ring)
  rcases hcase with hdis | ⟨hP, hQ, hl⟩
  · have hs := disjoint_prime_pair_avoidance S U hdis Y hY₀ (fun p hp =>
      ⟨sievePrimesUpTo_prime Y p (hSU hp), sievePrimesUpTo_le Y hY₀ p (hSU hp)⟩) A N d r
    have hh : Real.exp (-(∑ p ∈ S ∪ U, 1 / (p : ℝ))) ≤
        Real.exp 1 * C ^ 2 * (Real.log P₁ / Real.log Q₁) * (Real.log P₂ / Real.log Q₂) := by
      rw [sum_union hdis, neg_add, Real.exp_add]
      have hnon : 0 ≤ C ^ 2 * (Real.log P₁ / Real.log Q₁) * (Real.log P₂ / Real.log Q₂) :=
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).trans hmul'
      apply hmul'.trans
      nlinarith only [mul_le_mul_of_nonneg_right (Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)) hnon]
    exact hs.trans ((add_le_add (add_le_add hh (htail _ Subset.rfl (by norm_num) (by norm_num)))
      (hboundary _ Subset.rfl)).trans_eq (by ring))
  · have he : U = S := by dsimp [U, S]; rw [← hP, ← hQ]
    have ha : 0 < P₁ := by linarith
    have hb : 0 < P₁ * Real.log 2 := mul_pos ha (Real.log_pos (by norm_num))
    have hlog : Real.log (d : ℝ) / (P₁ * Real.log 2) ≤ 1 := (div_le_one hb).mpr hl
    have hs := prime_pair_avoidance_probability S P₁ Y ha hY₀ (fun p hp => by
      obtain ⟨hlo, hhi⟩ := mrtPrimeBand_bounds ha.le (by linarith : 0 ≤ Q₁) hp
      exact ⟨mrtPrimeBand_prime hp, hlo.le, hhi.trans (le_max_left _ _)⟩) A N d r hd
    have hh : Real.exp (-(2 * ∑ p ∈ S, 1 / (p : ℝ)) + Real.log (d : ℝ) / (P₁ * Real.log 2)) ≤
        Real.exp 1 * C ^ 2 * (Real.log P₁ / Real.log Q₁) * (Real.log P₂ / Real.log Q₂) := by
      have hb' : Real.exp (-(2 * ∑ p ∈ S, 1 / (p : ℝ)) + Real.log (d : ℝ) / (P₁ * Real.log 2)) ≤
          Real.exp (-(2 * ∑ p ∈ S, 1 / (p : ℝ)) + 1) := Real.exp_le_exp.mpr (by linarith)
      apply hb'.trans
      rw [show -(2 * ∑ p ∈ S, 1 / (p : ℝ)) + 1 =
        1 + (-(∑ p ∈ S, 1 / (p : ℝ)) + -(∑ p ∈ U, 1 / (p : ℝ))) by rw [he]; ring,
        Real.exp_add 1, Real.exp_add]
      exact (mul_le_mul_of_nonneg_left hmul' (Real.exp_pos _).le).trans_eq (by ring)
    change (uniformFiniteLaw (Fin N)).probability
        (fun j => mrtPrimeAvoids S (A + j.val) ∧ mrtPrimeAvoids U (A + j.val + d)) ≤ _
    rw [he]
    exact hs.trans ((add_le_add (add_le_add hh (htail S subset_union_left (by norm_num) (by norm_num)))
      (hboundary S subset_union_left)).trans_eq (by ring))

end

end MrtShortVariance
