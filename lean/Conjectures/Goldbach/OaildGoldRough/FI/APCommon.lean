import Conjectures.Goldbach.OaildGoldRough.FI.APCommonDefs
import Conjectures.Goldbach.OaildGoldRough.FI.APBeta

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/APCommon.lean, Apache-2.0. -/

/-!
# Reduction of the retained weights to the common bilinear test

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 009–011,
commit ff8607e35d06ec684a7780f05b7d294d93a72f90 (Apache-2.0).

The cut for the factors stops at 53/100. The mesh and all loss factors
use the same dyadic endpoint H for the whole block. The retained cells
are selected using the actual endpoint L, as are the progression sums.
-/

noncomputable section
namespace FIGold
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

/-- A product cut and a test that covers every required pair of factors. -/
def APOneTest (J k : ℕ) (piece : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ x : ℝ, 332/1000 ≤ x ∧ x ≤ 53/100 ∧ ∀ α β : ℕ → ℝ,
    APFactor J k x α β →
    ∃ (S : Finset (ℕ × ℕ)) (s t : ℕ → ℕ),
      S ⊆ hbPairs (hbD k) ∧
      (∀ p ∈ hbPairs (hbD k), hbT k < p.1*p.2 → p ∈ S) ∧
      (∀ b : ℕ, 0 < b → b = s b * t b) ∧
      ∀ u v : ℕ → ℂ, (∀ a, ‖u a‖ ≤ 1) → (∀ a, ‖v a‖ ≤ 1) →
        ‖hbTest S s t piece α (r3SmallBeta (2^k) β) u v‖ ≤ C

theorem ap_one_piece (J K V A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
      ∀ (f c : ℕ → ℝ) (C : ℝ),
      (∀ n ∈ Ico 1 (2^k), |f n| ≤ Real.log ((2^k:ℕ):ℝ)^V * (n.divisors.card:ℝ)^K) →
      APSplit J k c → 0 ≤ C →
      APOneTest J k (apSum L f) C →
      |weightedError (highModuliAbove (49999/100000) k) c
        (apSum L f)| ≤
        hbCost J k C + (1+(k:ℝ))^J * (((2^k:ℕ):ℝ)/Real.log ((2^k:ℕ):ℝ)^A) := by
  have hpow : Tendsto (fun k : ℕ => 2^k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hpow.eventually (ap_beta_tail J K V A)] with k hk L he hHL hLH f c C hf hc hC ht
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
  have hsub' := r3_moduli_le k
  unfold hbCost
  rw [← mul_add]
  refine abs_weightedError_le_of_factorization (b := b) (α := α) (β := β)
    (fun r hr => hs r (hsub hr)) hb (by positivity) ?_
  intro i
  obtain ⟨S,s,t,hS,hkeep,hst,htest⟩ := h (α i) (β i) ⟨hm i,hn i⟩
  rw [r3_beta_split hsub']
  exact (abs_add_le _ _).trans (add_le_add
    (hb_remove_lower hT hTD S hS hkeep s t hst _ (α i) (r3SmallBeta (2^k) (β i)) hC htest)
    (hk L he hHL hLH f (α i) (β i) _ hf (hm i)))

variable {α : Type}

/-- The lower cutoff controls the grid loss. The upper cutoff keeps
every product in the cell below the target L. -/
def apKeep (H L P d : ℕ) (x : R3Tiles α) : Finset α :=
  x.cells.filter (fun i => (H:ℝ) / (Real.log H)^P ≤ 2*x.base i ∧
    (1+r3Rho H (P+2))^d*x.base i < L)

def apRetained (H L P d : ℕ) (x : R3Tiles α) (n : ℕ) : ℝ :=
  ∑ i ∈ apKeep H L P d x, x.wt i n

private theorem ap_retained_mass {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hc : R3Cover H (P+2) b d (Real.log H) B x) {n : ℕ} (hn : n ∈ Ico 1 H) :
    |apRetained H L P d x n| ≤ Real.log H * (n.divisors.card:ℝ)^b := by
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
      (hc.mass n hn))

/-- Outside the grid walls, the additional distance to L suffices
to keep every nonzero cell in the sum. -/
theorem ap_kept_valid {H L P b d : ℕ} {x : R3Tiles α} {B : ArithmeticFunction ℝ}
    (hLH : L ≤ H) (hc : R3Cover H (P+2) b d (Real.log H) B x) (hd : d ≤ 8)
    (hw : ((r3Walls H (P+2)).card:ℝ) ≤ (H:ℝ)/(Real.log H)^P)
    (hmesh : (1+r3Rho H (P+2))^8 ≤ 2 ∧
      (1+r3Rho H (P+2))^8 ≤ 1+(Real.log H ^ P)⁻¹) :
    APValid H L P b B (apRetained H L P d x) := by
  refine ⟨fun _ hn => ap_retained_mass hc hn,r3Walls H (P+2),hw,?_⟩
  intro n hn _ hcore hu hs
  unfold apRetained
  have hnH : n ∈ Ico 1 H := Ico_subset_Ico_right hLH hn
  rw [← hc.agree n hnH hs]
  refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
  by_contra hne
  obtain ⟨ha,hb,hd'⟩ := hc.band i hi n hne
  have ha₀ := zero_lt_one.trans_le ha
  have hl := Real.log_natCast_nonneg H
  have hr : 0 ≤ r3Rho H (P+2) := by unfold r3Rho; positivity
  have hz := pow_le_pow_right₀ (show 1 ≤ 1+r3Rho H (P+2) by linarith) hd
  have hm := hcore.1
  have hnH' := (mem_Ico.mp hnH).2
  rw [Nat.cast_sub (mem_Ico.mp hn).2.le, div_eq_mul_inv] at hu
  refine hbad (mem_filter.mpr ⟨hi,hm.le.trans (hd'.trans
    (mul_le_mul_of_nonneg_right (hz.trans hmesh.1) ha₀.le)),?_⟩)
  calc
    _ ≤ (1+(Real.log H ^ P)⁻¹)*(n:ℝ) := mul_le_mul (hz.trans hmesh.2) hb ha₀.le (by positivity)
    _ = (n:ℝ) + n*(Real.log H ^ P)⁻¹ := by ring
    _ ≤ (n:ℝ) + H*(Real.log H ^ P)⁻¹ := by gcongr
    _ < L := by linarith only [hu]

private theorem ap_groupable {H L P d : ℕ} {x : R3Tiles α} (hLH : L ≤ H)
    {i : α} (hi : i ∈ apKeep H L P d x)
    (hn : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) :
    i ∈ r3Keep H P d x ∧ ∃ n ∈ (Ico 1 H).filter Odd, x.wt i n ≠ 0 := by
  obtain ⟨hc, hl, hu⟩ := mem_filter.mp hi
  obtain ⟨n, hm, hne⟩ := hn
  refine ⟨mem_filter.mpr ⟨hc, hl, hu.trans_le (Nat.cast_le.mpr hLH)⟩, n, ?_, hne⟩
  exact filter_subset_filter _ (Ico_subset_Ico_right hLH) hm

/-- A uniform single-piece estimate on all retained, nonzero cells. -/
def APLocal (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
    ∀ i ∈ apKeep H L P d x, (∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) →
      APOneTest J k (fun r => apCentered L r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

private theorem ap_cost_pos (J k : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ hbCost J k C := by
  have hp : 1 ≤ productCutoffModulus (hbT k) 2 (hbD k) := by
    unfold productCutoffModulus
    exact Nat.succ_le_of_lt (by positivity)
  have hh := Real.log_nonneg (show (1:ℝ) ≤ (productCutoffModulus (hbT k) 2 (hbD k) : ℝ)
    by exact_mod_cast hp)
  unfold hbCost; positivity

private theorem apSum_retained (H L P d : ℕ) (x : R3Tiles α) (r : ℕ) :
    apSum L (apRetained H L P d x) r = ∑ i ∈ apKeep H L P d x, apCentered L r (x.wt i) := by
  simp only [apSum,apRetained,sum_mul,apCentered]
  rw [sum_comm]

private theorem ap_sum_pieces {S : Finset ℕ} {H L P d : ℕ} {x : R3Tiles α} {c : ℕ → ℝ}
    {C : ℝ} (h : ∀ i ∈ apKeep H L P d x,
      |weightedError S c (fun r => apCentered L r (x.wt i))| ≤ C) :
    |weightedError S c (apSum L (apRetained H L P d x))| ≤ ((apKeep H L P d x).card:ℝ)*C := by
  have he : weightedError S c (apSum L (apRetained H L P d x)) =
      ∑ i ∈ apKeep H L P d x, weightedError S c (fun r => apCentered L r (x.wt i)) := by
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
    hlog.eventually_ge_atTop 3] with k htest hpiece hsum hwidth hw hH hl L heL hHL hLH
  let H := (2:ℕ)^k
  let x := X H (P+2)
  let W := Real.log H
  have hl' : 3 ≤ W := hl
  have hl₀ : 0 < W := by linarith
  have hcov := hc hH (P+2)
  refine ⟨apRetained H L P d x, ap_kept_valid hLH hcov hd hw hwidth,fun c hsplit => ?_⟩
  let C := (H:ℝ)/W^A
  let G := hbCost J k C + (1+(k:ℝ))^J*C
  have hC : 0 ≤ C := by unfold C; positivity
  have hG : 0 ≤ G := add_nonneg (ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H L P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => apCentered L r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · refine hpiece L heL hHL hLH (x.wt i) c C ?_ hsplit hC (htest L heL hHL hLH i hi hne)
      intro n hn
      rw [pow_one]
      exact r3_individual_mass hcov (mem_filter.mp hi).1 hn
    push Not at hne
    have hz (r : ℕ) : apCentered L r (x.wt i) = 0 :=
      sum_eq_zero fun n hn => by rw [hne n hn,zero_mul]
    simpa only [weightedError,hz,mul_zero,sum_const_zero,abs_zero] using hG
  have hcard : ((apKeep H L P d x).card:ℝ) ≤ W^(r3GridLoss J b d) := by
    have hc₁ : (apKeep H L P d x).card ≤ r3Count H (P+2)^d :=
      (card_filter_le _ _).trans (hcount _ _)
    have hc₂ : ((apKeep H L P d x).card:ℝ) ≤ (r3Count H (P+2):ℝ)^d := by exact_mod_cast hc₁
    exact hc₂.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) (r3_count_le hl' (P+2)) d).trans_eq
      (pow_mul W (P+2+2) d).symm)
  exact (ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

private theorem ap_mesh_add (H r : ℕ) (A B : ArithmeticFunction ℝ) :
    apCentered H r (A+B) = apCentered H r A + apCentered H r B := by
  simp only [apCentered, dyadicClosureGlobalAddApply, add_mul, sum_add_distrib]

/-- Both logarithmic terms use the same cut. The bound on the short side
puts this cut below 53/100. -/
theorem ap_joint {J k L : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hLH : L ≤ 2 ^ k) (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : APTest J k L (hbSplit ν) A (C/2)) (hb : APTest J k L (hbSplit ν) B (C/2)) :
    APOneTest J k (fun r => apCentered L r F) C := by
  obtain ⟨hl,_,hcut,_⟩ := hbSplit_admissible (by linarith [hν.1]) hν.2
  have hu : hbSplit ν ≤ 53 / 100 := by linarith only [hcut, hν.2]
  refine ⟨_,hl,hu,fun α β hf => ⟨r4Pairs k,r3S (2^k),r3T (2^k),filter_subset _ _,
    r4_all_required k,fun b h => (r3_factors (2^k) h).2.2.2.1.symm,?_⟩⟩
  intro u v hu hv
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered L r G) α (r3SmallBeta (2^k) β) u v
  have hsum (r : ℕ) : apCentered L r F = apCentered L r A + apCentered L r B := by
    rw [← ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf u v hu hv)
    (hb α β hf u v hu hv)).trans_eq (add_halves C))

theorem ap_to_single {J P A k L d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (hLH : L ≤ 2 ^ k) (h : APCommonAt J P A k L) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping (2^k) P univ p t j)
    (hi : (1 + r3Rho (2^k) (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size (2^k) (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    APOneTest J k (fun r => apCentered L r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact ap_joint hLH hg.box.exponent he (h d hd p t j hg hi _ _ hl hu) (h d hd p t j hg hi _ _ hu hl)

theorem ap_local_two (h : APCommon) : APLocal 1 4 r3TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) = (r3TwoTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  refine ap_to_single (w := r4w₂) hLH (htest L heL hHL hLH) (.inl rfl) ht ?_ r4_kind₂
    (r4_two_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

theorem ap_local_four (h : APCommon) : APLocal 3 8 r3FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) = (r3FourTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← mul_assoc]
    rfl
  refine ap_to_single (w := r4w₄) hLH (htest L heL hHL hLH) (.inr rfl) ht ?_ r4_kind₄
    (r4_four_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

/-- The common bilinear bound suffices for both retained products. -/
theorem ap_reduced_of_common (hc : APCommon) :
    APReduced 1 r3PairClean ∧ APReduced 3 r3QuadClean :=
  ⟨ap_reduced_of_local (by decide) r3_two_cover r3_two_card (ap_local_two hc),
    ap_reduced_of_local (by decide) r3_four_cover r3_four_card (ap_local_four hc)⟩

end FIGold
