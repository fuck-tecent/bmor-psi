import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APCommonDefs
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.APBeta

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/APCommon.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Reduction of the retained weights to the common bilinear test

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 009–011,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The cut for the factors stops at 11/20. The larger ambient index sets
in the finite sums and all estimates for the grid are unchanged.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

/-- A product cut and a test that covers every required pair of factors. -/
def APOneTest (J k : ℕ) (piece : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 55/100 ∧ ∀ α β : ℕ → ℝ,
    APFactor J k x α β →
    ∃ (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ),
      S ⊆ hbPairs (hbD k) ∧
      (∀ p ∈ hbPairs (hbD k), hbT k < p.1*p.2 → p ∈ S) ∧
      (∀ b : ℕ, 0 < b → b = s b * t b) ∧
      ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
        ‖hbTest S s t piece α (r3SmallBeta (2^k) β) u v‖ ≤ C

theorem ap_one_piece (J K V A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (f c : ℕ → ℝ) (C : ℝ),
      (∀ n ∈ Ico 1 (2^k), |f n| ≤ Real.log ((2^k:ℕ):ℝ)^V * (n.divisors.card:ℝ)^K) →
      APSplit J k c → 0 ≤ C →
      APOneTest J k (fun r => ∑ n ∈ (Ico 1 (2^k)).filter Odd, f n * apKernel (2^k) r n) C →
      |weightedError (highModuliAbove (49999/100000) k) c
        (fun r => ∑ n ∈ (Ico 1 (2^k)).filter Odd, f n * apKernel (2^k) r n)| ≤
        hbCost J k C + (1+(k:ℝ))^J * (((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^A) := by
  have hpow : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hpow.eventually (ap_beta_tail J K V A)] with k hk f c C hf hc hC ht
  obtain ⟨hT,hTD,hsub⟩ := hb_modulus_ranges k
  obtain ⟨x,hx,hx',h⟩ := ht
  obtain ⟨N,b,α,β,hb,hm,hn,hs⟩ := hc x hx hx'
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1 : ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ ((2^k:ℕ):ℝ) by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2)))
  have hsub' : highModuliAbove (49999/100000) k ⊆ Ioc 0 (2^k) := by
    intro r hr
    obtain ⟨ha, hb'⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ha, hb'.trans (r3_hbD_le k)⟩
  unfold hbCost
  rw [← mul_add]
  refine abs_weightedError_le_of_factorization (b := b) (α := α) (β := β)
    (fun r hr => hs r (hsub hr)) hb (by positivity) ?_
  intro i
  obtain ⟨S,s,t,hS,hkeep,hst,htest⟩ := h (α i) (β i) ⟨hm i,hn i⟩
  rw [r3_beta_split hsub']
  exact (abs_add_le _ _).trans (add_le_add
    (hb_remove_lower hT hTD S hS hkeep s t hst _ (α i) (r3SmallBeta (2^k) (β i)) hC htest)
    (hk f (α i) (β i) _ hf (hm i)))

variable {α : Type}

/-- A uniform single-piece estimate on all retained, nonzero cells. -/
def APLocal (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ i ∈ r3Keep H P d x, (∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0) →
      APOneTest J k (fun r => apCentered H r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

private theorem ap_cost_pos (J k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ hbCost J k C := by
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost; positivity

private theorem apSum_retained (H P d : ℕ) (x : R3Tiles α) (r : ℕ) :
    apSum H (r3Retained H P d x) r = ∑ i ∈ r3Keep H P d x, apCentered H r (x.wt i) := by
  simp only [apSum,r3Retained,sum_mul,apCentered]
  rw [sum_comm]

private theorem ap_sum_pieces {S : Finset ℕ} {H P d : ℕ} {x : R3Tiles α} {c : ℕ → ℝ}
    {C : ℝ} (h : ∀ i ∈ r3Keep H P d x,
      |weightedError S c (fun r => apCentered H r (x.wt i))| ≤ C) :
    |weightedError S c (apSum H (r3Retained H P d x))| ≤ ((r3Keep H P d x).card:ℝ)*C := by
  have he : weightedError S c (apSum H (r3Retained H P d x)) =
      ∑ i ∈ r3Keep H P d x, weightedError S c (fun r => apCentered H r (x.wt i)) := by
    simp only [weightedError,apSum_retained,mul_sum]
    rw [sum_comm]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem ap_reduced_of_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : APLocal b d X) : APReduced b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,ap_one_piece J b 1 A, r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hpiece hsum hwidth hw hH hl
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let L := Real.log H
  have hl' : 3 ≤ L := hl
  have hl₀ : 0 < L := by linarith
  have hcov := hc hH (P+2)
  refine ⟨r3Retained H P d x, r3_kept_valid hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/L^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ r3Keep H P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => apCentered H r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0
    · refine hpiece (x.wt i) c C ?_ hsplit hC (htest i hi hne)
      intro n hn
      rw [pow_one]
      exact r3_individual_mass hcov (mem_filter.mp hi).1 hn
    push Not at hne
    have hz (r : ℕ) : apCentered H r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((r3Keep H P d x).card:ℝ) ≤ L^(r3GridLoss J b d) := by
    have hc₁ : (r3Keep H P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((r3Keep H P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul L (P+2+2) d).symm)
  exact (ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

private theorem ap_mesh_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A+B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Both logarithmic terms use the same cut. The bound on the short side
puts this cut below 11/20. -/
theorem ap_joint {J k : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : APTest J k (hbSplit ν) A (C/2)) (hb : APTest J k (hbSplit ν) B (C/2)) :
    APOneTest J k (fun r => apCentered (2^k) r F) C := by
  obtain ⟨hl,_,hcut,_⟩ := hbSplit_admissible (by linarith [hν.1]) hν.2
  have hu : hbSplit ν ≤ 55 / 100 := by linarith only [hcut, hν.2]
  refine ⟨_,hl,hu,fun α β hf => ⟨r4Pairs k,r3S (2^k),r3T (2^k),filter_subset _ _,
    r4_all_required k,fun b h => (r3_factors (2^k) h).2.2.2.1.symm,?_⟩⟩
  intro u v hu hv
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered (2^k) r G) α (r3SmallBeta (2^k) β) u v
  have hsum (r : ℕ) : apCentered (2^k) r F = apCentered (2^k) r A + apCentered (2^k) r B := by
    rw [← ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf u v hu hv)
    (hb α β hf u v hu hv)).trans_eq (add_halves C))

theorem ap_to_single {J P A k d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (h : APCommonAt J P A k) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping (2^k) P univ p t j) {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    APOneTest J k (fun r => apCentered (2^k) r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact ap_joint hg.box.exponent he (h d hd p t j hg _ _ hl hu) (h d hd p t j hg _ _ hu hl)

theorem ap_local_two (h : APCommon) : APLocal 1 4 r3TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro i hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi hn
  exact ap_to_single (w := r4w₂) htest (.inl rfl) ht r4_kind₂
    (r4_two_sep hH (mem_filter.mp hi).1)

theorem ap_local_four (h : APCommon) : APLocal 3 8 r3FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro i hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi hn
  exact ap_to_single (w := r4w₄) htest (.inr rfl) ht r4_kind₄
    (r4_four_sep hH (mem_filter.mp hi).1)

/-- The common bilinear bound suffices for both retained products. -/
theorem ap_reduced_of_common (hc : APCommon) :
    APReduced 1 r3PairClean ∧ APReduced 3 r3QuadClean :=
  ⟨ap_reduced_of_local (by decide) r3_two_cover r3_two_card (ap_local_two hc),
    ap_reduced_of_local (by decide) r3_four_cover r3_four_card (ap_local_four hc)⟩

end HBFixedSieve
