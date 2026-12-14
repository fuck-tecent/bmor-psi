import Conjectures.Goldbach.OaildGoldRough.Long
import Conjectures.Goldbach.OaildGoldRough.FI.APCommon
import Conjectures.Goldbach.OaildGoldRough.FI.APSparse

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open ArithmeticFunction
open private FIGold.ap_cost_pos from Conjectures.Goldbach.OaildGoldRough.FI.APCommon
open private FIGold.bad_card FIGold.ap_sparse_saving FIGold.moduli_below_target from Conjectures.Goldbach.OaildGoldRough.FI.APSparse

variable (e : Edge) {α : Type}

/- Retain a subset of the original cells. Their product supports lie
   entirely below the new endpoint, so the same full tests apply. -/
private theorem sum_retained (H L P d : ℕ) (x : R3Tiles α) (r : ℕ) :
    cutSum e L (apRetained H (e.atN L) P d x) r = ∑ i ∈ apKeep H (e.atN L) P d x, centered e L r (x.wt i) := by
  simp only [cutSum,apRetained,sum_mul,centered]
  rw [sum_comm]

private theorem sum_pieces {S : Finset ℕ} {H L P d : ℕ} {x : R3Tiles α} {c : ℕ → ℝ}
    {C : ℝ} (h : ∀ i ∈ apKeep H (e.atN L) P d x,
      |weightedError S c (fun r => centered e L r (x.wt i))| ≤ C) :
    |weightedError S c (cutSum e L (apRetained H (e.atN L) P d x))| ≤ ((apKeep H (e.atN L) P d x).card:ℝ)*C := by
  have he : weightedError S c (cutSum e L (apRetained H (e.atN L) P d x)) =
      ∑ i ∈ apKeep H (e.atN L) P d x, weightedError S c (fun r => centered e L r (x.wt i)) := by
    simp only [weightedError,sum_retained,mul_sum]
    rw [sum_comm]
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem reduce_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : APLocal b d X) : Reduced e b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,ap_one_piece J b 1 A, r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hpiece hsum hwidth hw hH hl L heL hHL hLH
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let W := Real.log H
  have hl' : 3 ≤ W := hl
  have hl₀ : 0 < W := by linarith
  have hcov := hc hH (P+2)
  refine ⟨apRetained H (e.atN L) P d x, ap_kept_valid ((e.le L).trans hLH) hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/W^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (FIGold.ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H (e.atN L) P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => centered e L r (x.wt i))| ≤ G := by
    have hiL : i ∈ apKeep H L P d x := by
      obtain ⟨hi,hl,hu⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hl,hu.trans_le (Nat.cast_le.mpr (e.le L))⟩
    have eqr (r : ℕ) : centered e L r (x.wt i) = apCentered L r (x.wt i) := by
      apply sum_subset (filter_subset_filter _ (Ico_subset_Ico_right (e.le L)))
      intro n hn hout
      by_cases hn0 : x.wt i n = 0
      · rw [hn0,zero_mul]
      have lt := (hcov.band i (mem_filter.mp hi).1 n hn0).2.2.trans_lt (mem_filter.mp hi).2.2
      exact False.elim (hout (mem_filter.mpr ⟨mem_Ico.mpr
        ⟨(mem_Ico.mp (mem_filter.mp hn).1).1,Nat.cast_lt.mp lt⟩,(mem_filter.mp hn).2⟩))
    simp only [eqr]
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · refine hpiece L heL hHL hLH (x.wt i) c C ?_ hsplit hC (htest L heL hHL hLH i hiL hne)
      intro n hn
      rw [pow_one]
      exact r3_individual_mass hcov (mem_filter.mp hi).1 hn
    push Not at hne
    have hz (r : ℕ) : apCentered L r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((apKeep H (e.atN L) P d x).card:ℝ) ≤ W^(r3GridLoss J b d) := by
    have hc₁ : (apKeep H (e.atN L) P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((apKeep H (e.atN L) P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  exact (sum_pieces e hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

theorem transfer (J b : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ H →
      ∀ (S : Finset ℕ) (c : ℕ → ℝ) (A B : ArithmeticFunction ℝ) (f : ℕ → ℝ),
      S ⊆ Ioc 0 L → (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
      r3Near H (Real.log H) b A B → APValid H (e.atN L) (r3Power J b) b B f →
      |weightedError S c (fun r => centered e L r A) - weightedError S c (cutSum e L f)| ≤
        ε * ((H:ℝ)/Real.log H) := by
  classical
  let P := r3Power J b
  filter_upwards [FIGold.ap_sparse_saving J b he, r3_rare_card P, eventually_gt_atTop 1]
    with H h hr hH L hL hLH S c A B f hs hc hn hf
  obtain ⟨hfb,E,hE,hgood⟩ := hf
  let I := (Ico 1 (e.atN L)).filter Odd
  let V := I.filter (fun n => A n ≠ f n)
  have hvi : V ⊆ Ico 1 (e.atN L) := (filter_subset _ _).trans (filter_subset _ _)
  have hcard : (V.card:ℝ) ≤ 4*(H:ℝ) / (Real.log H)^P := by
    refine FIGold.bad_card ((e.le L).trans hLH) hvi hH hr hE ?_
    intro n ha hcore hfar
    by_contra he'
    obtain ⟨hi,hne⟩ := mem_filter.mp ha
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact hne (((hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans ((e.le L).trans hLH)⟩)).2.2 hcore.2.2).trans
      (hgood n hi ho hcore hfar he').symm)
  let g (n : ℕ) := A n - f n
  have hg (n : ℕ) (ha : n ∈ V) : |g n| ≤ (2*Real.log H)*(n.divisors.card:ℝ)^b := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hvi ha)
    exact (abs_sub _ _).trans ((add_le_add (hn.2 n (mem_Ioc.mpr ⟨h₁,h₂.le.trans ((e.le L).trans hLH)⟩)).1
      (hfb n (mem_Ico.mpr ⟨h₁,h₂.trans_le ((e.le L).trans hLH)⟩))).trans_eq (by ring))
  have hw : weightedError S c (fun r => centered e L r A) - weightedError S c (cutSum e L f) =
      weightedError S c (fun r => ∑ n ∈ V, g n * apKernel L r n) := by
    unfold weightedError
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    dsimp only [centered,cutSum]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    simp only [← sub_mul]
    exact (sum_subset (show V ⊆ I from filter_subset _ _) (fun n hi hv' => by
      have he' : A n = f n := by by_contra hne; exact hv' (mem_filter.mpr ⟨hi,hne⟩)
      simp [he'])).symm
  rw [hw]
  exact h L hL hLH S V c g hs (hvi.trans (Ico_subset_Ico_right (e.le L))) hc hg hcard

theorem of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : Reduced e b B) : APSaving (fun H L r => centered e L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (transfer e J b (half_pos he)),
    FIGold.moduli_below_target] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => centered e L r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (cutSum e L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))


theorem tuples (hc : APCommon) : APSaving (pairSum e) ∧ APSaving (quadSum e) := by
  have hp := reduce_local e (by decide) r3_two_cover r3_two_card (ap_local_two hc)
  have hq := reduce_local e (by decide) r3_four_cover r3_four_card (ap_local_four hc)
  exact ⟨pair_long e (of_reduced e (A := r3Pair) r3_pair_near hp),
    quad_long e (of_reduced e (A := r3Quad) r3_quad_near hq)⟩

end OaildInterior
