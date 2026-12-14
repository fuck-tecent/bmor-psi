import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Movement
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

section

/-!
Independent right factors in the moving residue argument.
Adapted from the modules BlockCommon and APDefs of
FouvryIwaniec1983GoldbachUpperBound34over9 and the dyadic closure by
logtrusoul (Apache-2.0, project revision 1ae6af01).
The bound uses the shorter variable's exponent. The dyadic shape
is kept throughout, including after imposing coprimality.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open private FIGold.ap_groupable from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_cost_pos from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_sum_pieces from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_mesh_add from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
def BlockSaving (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      ((∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        FlexWindow J k c) →
      |weightedError (highModuliAbove (49999/100000) k) c (F (2 ^ k) L)| ≤ ε * scale k

def BlockReduced (b : ℕ) (B : ℕ → ArithmeticFunction ℝ) : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∃ f : ℕ → ℝ, APValid (2^k) L (r3Power J b) b (B (2^k)) f ∧
      ∀ c : ℕ → ℝ, FlexWindow J k c →
        |weightedError (highModuliAbove (49999/100000) k) c (apSum L f)| ≤ ε * scale k


def CellTest (J k : ℕ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ ν : ℝ, 333/1000 ≤ ν ∧ ν ≤ 1/2 ∧
    ∀ α β : ℕ → ℝ, APFactor J k ν α β → Available (2^k) J ν α β →
      ‖hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k)) G α (r3SmallBeta (2^k) β) 1 1‖ ≤ C

variable {α : Type}

def BlockLocal (b d : ℕ) (X : ℕ → ℕ → R3Tiles α) : Prop :=
  DirichletGRH → ∀ J : ℕ, ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2^k
    let P := r3Power J b
    let x := X H (P+2)
    ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
    ∀ i ∈ apKeep H L P d x, (∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0) →
      CellTest J k (fun r => apCentered L r (x.wt i))
        ((H:ℝ)/(Real.log H)^r3TestLoss J b d)

theorem reduced_local {b d : ℕ} {B : ℕ → ArithmeticFunction ℝ}
    {X : ℕ → ℕ → R3Tiles α} (hd : d ≤ 8)
    (hc : ∀ {H : ℕ}, 1 < H → ∀ W : ℕ, R3Cover H W b d (Real.log H) (B H) (X H W))
    (hcount : ∀ H W : ℕ, (X H W).cells.card ≤ (r3Count H W)^d)
    (ht : BlockLocal b d X) : BlockReduced b B := by
  classical
  intro hg J ε he
  let P := r3Power J b
  let A := r3TestLoss J b d
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hp
  filter_upwards [ht hg J,r3_beta_budget_explicit J (r3GridLoss J b d) he,
    hp.eventually (r3_grid_width P),hp.eventually (r3_walls_card P),hp.eventually_gt_atTop 1,
    hlog.eventually_ge_atTop 3] with k htest hsum hwidth hw hH hl L heL hHL hLH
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
  have hG : 0 ≤ G := add_nonneg (FIGold.ap_cost_pos J k hC) (by positivity)
  have hbound (i : α) (hi : i ∈ apKeep H L P d x) :
      |weightedError (highModuliAbove (49999/100000) k) c (fun r => apCentered L r (x.wt i))| ≤ G := by
    by_cases hne : ∃ n ∈ (Ico 1 L).filter Odd, x.wt i n ≠ 0
    · obtain ⟨ν,h₁,h₂,htest'⟩ := htest L heL hHL hLH i hi hne
      exact (hsplit ν h₁ h₂ _ C hC htest').trans
        (le_add_of_nonneg_left (FIGold.ap_cost_pos J k hC))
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
  exact (FIGold.ap_sum_pieces hbound).trans ((mul_le_mul_of_nonneg_right hcard hG).trans hsum)

theorem joint_estimate {J k L : ℕ} {ν C : ℝ} {A B F : ArithmeticFunction ℝ}
    (hLH : L ≤ 2 ^ k) (hν : 333/1000 ≤ ν ∧ ν ≤ 1/2)
    (he : ∀ n ∈ Ioc 0 (2^k), F n = (A + B) n)
    (ha : BlockTest J k L ν A (C/2)) (hb : BlockTest J k L ν B (C/2)) :
    CellTest J k (fun r => apCentered L r F) C := by
  refine ⟨ν,hν.1,hν.2,?_⟩
  intro α β hf hbins
  let T (G : ArithmeticFunction ℝ) := hbTest (r4Pairs k) (r3S (2^k)) (r3T (2^k))
    (fun r => apCentered L r G) α (r3SmallBeta (2^k) β) 1 1
  have hsum (r : ℕ) : apCentered L r F = apCentered L r A + apCentered L r B := by
    rw [← FIGold.ap_mesh_add]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
    rw [he n (mem_Ioc.mpr ⟨h₁,h₂.le.trans hLH⟩)]
  have hT : T F = T A + T B := by
    simp only [T,hbTest,hsum,mul_add,Complex.ofReal_add,add_mul,sum_add_distrib]
  change ‖T F‖ ≤ C
  rw [hT]
  exact (norm_add_le _ _).trans ((add_le_add (ha α β hf hbins)
    (hb α β hf hbins)).trans_eq (add_halves C))

theorem single_test {J P A k L d : ℕ} {p : Fin d → ℕ × ℕ}
    {t : Finset (Fin d)} {j : Fin d}
    (hLH : L ≤ 2 ^ k) (h : BlockCommonAt J P A k L) (hd : d = 2 ∨ d = 4)
    (hg : R3Grouping (2^k) P univ p t j)
    (hi : (1 + r3Rho (2^k) (P+2)) ^ (2 * (univ : Finset (Fin d)).card) *
      (∏ i ∈ univ, r3Size (2^k) (P+2) (p i)) < L)
    {w : (ℕ → ℝ) → Fin d → ℕ → ℝ}
    (hw : ∀ {f}, R4Kind f → ∀ i, R4Kind (w f i))
    {F : ArithmeticFunction ℝ}
    (he : R4Eq (2^k) F
      (r4Terms (2^k) (P+2) p (w r3Log) (w r3U) + r4Terms (2^k) (P+2) p (w r3U) (w r3Log))) :
    CellTest J k (fun r => apCentered L r F)
      (((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A) := by
  have hl := hw (f := r3Log) (.inr (.inr rfl))
  have hu := hw (f := r3U) (.inl rfl)
  unfold r4Terms at he
  rw [r3_group_eq hg.sub,r3_group_eq hg.sub] at he
  exact joint_estimate hLH hg.box.exponent he (h d hd p t j hg hi _ _ hl hu) (h d hd p t j hg hi _ _ hu hl)

theorem two_cells (h : BlockCommon) : BlockLocal 1 4 r3TwoTiles := by
  intro hg J
  let P := r3Power J 1
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 1 4),hp.eventually (r3_two_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3TwoKeys i a)) = (r3TwoTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  refine single_test (w := r4w₂) hLH (htest L heL hHL hLH) (.inl rfl) ht ?_ r4_kind₂
    (r4_two_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

theorem four_cells (h : BlockCommon) : BlockLocal 3 8 r3FourTiles := by
  intro hg J
  let P := r3Power J 3
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J P (r3TestLoss J 3 8),hp.eventually (r3_four_grouping P),
    hp.eventually_gt_atTop 1] with k htest hgrp hH
  dsimp only
  intro L heL hHL hLH i hi hn
  obtain ⟨hi', hn'⟩ := FIGold.ap_groupable hLH hi hn
  obtain ⟨t,j,ht⟩ := hgrp i hi' hn'
  have hbase : (∏ a, r3Size (2^k) (P+2) (r3FourKeys i a)) = (r3FourTiles (2^k) (P+2)).base i := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rw [← mul_assoc]
    rfl
  refine single_test (w := r4w₄) hLH (htest L heL hHL hLH) (.inr rfl) ht ?_ r4_kind₄
    (r4_four_sep hH (mem_filter.mp hi).1)
  rw [hbase, card_univ, Fintype.card_fin]
  exact (mem_filter.mp hi).2.2

/-- The common bilinear bound suffices for both retained products. -/
theorem reduced_of_blocks (hc : BlockCommon) :
    BlockReduced 1 r3PairClean ∧ BlockReduced 3 r3QuadClean :=
  ⟨reduced_local (by decide) r3_two_cover r3_two_card (two_cells hc),
    reduced_local (by decide) r3_four_cover r3_four_card (four_cells hc)⟩

end WangS1

end
end

section

/-!
Independent right factors in the moving residue argument.
Adapted from the modules APType, APSparse and APClosure of
FouvryIwaniec1983GoldbachUpperBound34over9 and the dyadic closure by
logtrusoul (Apache-2.0, project revision 1ae6af01).
The bound uses the shorter variable's exponent. The dyadic shape
is kept throughout, including after imposing coprimality.
-/

noncomputable section
namespace WangS1
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped ArithmeticFunction.zeta
open private FIGold.moduli_below_target from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.type_pointwise from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.short_cofactor from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.ap_centered_add from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.mass_saving from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.weighted_eq_tuples from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.block_large from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.hbD_le_target from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.above_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
def WindowHigh : Prop :=
  DirichletGRH → ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2 ^ k ≤ 2 * L → L ≤ 2 ^ k →
    ∀ c : ℕ → ℝ,
      (∀ r ∈ highModuli k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) ∧
        FlexWindow J k c →
      |weightedError (largeMods k L) c (progressionError L)| ≤ ε * scale k

theorem window_ap_of_reduced {b : ℕ} {A B : ℕ → ArithmeticFunction ℝ}
    (hn : ∀ {H : ℕ}, 0 < H → r3Near H (Real.log H) b (A H) (B H))
    (h : BlockReduced b B) : BlockSaving (fun H L r => apCentered L r (A H)) := by
  intro hg J ε he
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h hg J _ (half_pos he),ht.eventually (ap_eventually_transfer J b (half_pos he)),
    FIGold.moduli_below_target] with k hk htr hmod L heven hlo hhi c hc
  obtain ⟨f,hf,hw⟩ := hk L heven hlo hhi
  have hL : 0 < L := by
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have h₁ := htr L hL hhi _ c _ _ f (hmod L hlo)
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr)) (hn (by positivity)) hf
  have h₂ := hw c hc.2
  have hsum := (abs_sub_le (weightedError (highModuliAbove (49999/100000) k) c
    (fun r => apCentered L r (A (2^k))))
    (weightedError (highModuliAbove (49999/100000) k) c (apSum L f)) 0)
  rw [sub_zero,sub_zero] at hsum
  exact hsum.trans ((add_le_add h₁ h₂).trans_eq (by unfold scale; ring))

private lemma window_ap_long_saving (A : ArithmeticFunction ℝ) (B : ℕ → ArithmeticFunction ℝ)
    (ha : R3Increasing A) (hb : ∀ H L, R3Cofactor L (B H) 2) :
    BlockSaving (fun H L r => apCentered L r (B H * r3Long H A)) := by
  intro _ J ε he
  filter_upwards [r3_typeI_log_saving J 1 he] with k hk L hL hlo hle c hc
  have hpos : 0 < L := by
    have h : 0 < (2:ℕ)^k := by positivity
    omega
  have hs : highModuliAbove (49999/100000) k ⊆ oddInterval 0 (hbD k) := by
    intro r hr
    obtain ⟨hr,ho⟩ := mem_filter.mp hr
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu⟩,ho⟩
  have hf : R3Pointwise k (fun r => apCentered L r (B (2^k) * r3Long (2^k) A)) :=
    fun _ hr => FIGold.type_pointwise hL hpos hle hr ha (hb _ _)
  simpa only [pow_one,scale] using hk _ hf _ hs c
    (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 hr))

private lemma window_ap_saving_add {F G K : ℕ → ℕ → ℕ → ℝ}
    (he : ∀ H L r, K H L r = F H L r + G H L r)
    (hf : BlockSaving F) (hg : BlockSaving G) : BlockSaving K := by
  intro h J ε hε
  filter_upwards [hf h J _ (half_pos hε), hg h J _ (half_pos hε)] with k hk hk' L hL hlo hle c hc
  let S := highModuliAbove (49999/100000) k
  have he' : weightedError S c (K (2^k) L) =
      weightedError S c (F (2^k) L) + weightedError S c (G (2^k) L) := by
    simp only [weightedError, he, mul_add, sum_add_distrib]
  rw [he']
  exact (abs_add_le _ _).trans ((add_le_add (hk L hL hlo hle c hc)
    (hk' L hL hlo hle c hc)).trans_eq (by ring))

theorem window_ap_pair_long (hp : BlockSaving (fun H L r => apCentered L r (r3Pair H))) :
    BlockSaving apPair := by
  refine window_ap_saving_add ?_ hp (window_ap_long_saving log r3M r3_log_increasing
    (fun _ L => r3_moebius_cofactor L _ _))
  intro H L r
  unfold apPair r3Pair r3L r3M
  rw [← FIGold.ap_centered_add, mul_comm _ (r3Long H log), ← add_mul, r3Short_add_long]

/-- The quadruple has two long cases, separated according to the logarithmic factor. -/
theorem window_ap_quad_long (hq : BlockSaving (fun H L r => apCentered L r (r3Quad H))) :
    BlockSaving apQuad := by
  have hl := window_ap_long_saving log (fun H => ((ζ : ArithmeticFunction ℝ) * r3M H) * r3M H)
    r3_log_increasing (fun _ L => r3_triple_cofactor r3_zeta_increasing L _)
  have hz := window_ap_long_saving (ζ : ArithmeticFunction ℝ) (fun H => r3Pair H * r3M H)
    r3_zeta_increasing FIGold.short_cofactor
  refine window_ap_saving_add ?_ hq (window_ap_saving_add (fun _ _ _ => rfl) hl hz)
  intro H L r
  let M := r3M H
  change apCentered L r ((log * M) * ((ζ : ArithmeticFunction ℝ) * M)) = _
  rw [← FIGold.ap_centered_add, ← FIGold.ap_centered_add]
  congr 1
  unfold r3Quad r3Pair r3L r3Z
  calc
    _ = ((r3Short H log + r3Long H log) * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long]
    _ = (r3Short H log * M) * ((r3Short H (ζ : ArithmeticFunction ℝ) +
        r3Long H (ζ : ArithmeticFunction ℝ)) * M) +
        (r3Long H log * M) * ((ζ : ArithmeticFunction ℝ) * M) := by
      rw [r3Short_add_long H (ζ : ArithmeticFunction ℝ), add_mul, add_mul]
    _ = _ := by dsimp [M]; ring

theorem window_high_of_tuples (hp : BlockSaving apPair) (hq : BlockSaving apQuad) : WindowHigh := by
  intro hg J ε hε
  have he : 0 < ε / 5 := by positivity
  filter_upwards [hp hg J _ he, hq hg J _ he, FIGold.mass_saving hg J he, small_error hg J _ he,
    eventually_ge_atTop 4] with k h₂ h₄ hm hlo hk
  intro L hL hl hu c hc
  let H : ℕ := 2 ^ k
  let T := highModuliAbove (49999 / 100000) k
  let S := T.filter (fun r => Nat.Coprime L r)
  let R := (largeMods k L).filter (fun r => ¬ hbT k < r)
  have hs : S ⊆ Ioc 0 L := by
    intro r hr
    have hI := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hr).1).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt hI.1, hI.2.trans (FIGold.hbD_le_target hk hl)⟩
  have hpair : |weightedError T c (apPair H L)| ≤ ε / 5 * scale k := h₂ L hL hl hu c hc
  have hquad : |weightedError T c (apQuad H L)| ≤ ε / 5 * scale k := h₄ L hL hl hu c hc
  have hmass : |weightedError S c (hbMass L)| ≤ ε / 5 * scale k := by
    have hL₂ : 2 ≤ L := by have := FIGold.block_large hk; omega
    exact hm L hL hL₂ hu S c hs
      (fun r hr => hc.1 r ((hb_modulus_ranges k).2.2 (mem_filter.mp hr).1))
  have hlow : |weightedError R c (progressionError L)| ≤ ε / 5 * scale k := by
    refine hlo L hL hl hu R c ?_ ?_
    · intro r hr
      obtain ⟨hlarge, ht⟩ := mem_filter.mp hr
      obtain ⟨hhigh, hcop⟩ := mem_filter.mp hlarge
      obtain ⟨hI, ho⟩ := mem_filter.mp hhigh
      exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hI).1, ho, hcop, le_of_not_gt ht⟩
    · exact fun r hr => hc.1 r (mem_filter.mp (mem_filter.mp hr).1).1
  have hdecomp : weightedError (largeMods k L) c (progressionError L) =
      weightedError S c (progressionError L) + weightedError R c (progressionError L) := by
    have h := sum_filter_add_sum_filter_not (largeMods k L) (fun r => hbT k < r)
      (fun r => c r * progressionError L r)
    rw [FIGold.above_eq] at h
    exact h.symm
  dsimp only [S] at hdecomp
  rw [FIGold.weighted_eq_tuples hu T c] at hdecomp
  rw [hdecomp, abs_le]
  rw [abs_le] at hpair hquad hmass hlow
  dsimp only [S, H] at hpair hquad hmass
  constructor <;> linarith only [hpair.1, hpair.2, hquad.1, hquad.2, hmass.1, hmass.2,
    hlow.1, hlow.2]


theorem distribution_of_good (h : AdaptedBound goodCost) : WindowHigh := by
  obtain ⟨hp,hq⟩ := reduced_of_blocks (common_of_mixed (adjusted_move h))
  exact window_high_of_tuples
    (window_ap_pair_long (window_ap_of_reduced (A := r3Pair) r3_pair_near hp))
    (window_ap_quad_long (window_ap_of_reduced (A := r3Quad) r3_quad_near hq))
end WangS1

end
end
