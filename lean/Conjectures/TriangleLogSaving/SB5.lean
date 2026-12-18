import Conjectures.TriangleLogSaving.SB5.Helpers

open scoped BigOperators Classical

namespace SB5Proof

/-! ### Part 6: Scale parameters and block geometry for k ≥ 20 -/

private def mS (k : ℕ) : ℕ := 20 * k + 1
private def MS (k : ℕ) : ℕ := 2 ^ (20 * k)
private def YS (k : ℕ) : ℕ := 2 ^ (19 * k)
private def BS (k : ℕ) : ℕ := 2 ^ (2 * k)
private def LS (k : ℕ) : ℕ := 13 * BS k
private def KS (k : ℕ) : ℕ := (MS k - 1 - YS k) / LS k
private def bBlk (k r : ℕ) : ℕ := MS k - 1 - r * LS k
private def aBlk (k r : ℕ) : ℕ := MS k - 1 - (r + 1) * LS k
private def T0 (k r : ℕ) : Finset ℕ := Finset.Ioc (aBlk k r) (aBlk k r + 4 * BS k)
private def T123 (k r : ℕ) : Finset ℕ := Finset.Ioc (aBlk k r + 4 * BS k) (bBlk k r)
private def SminusBlk (k r : ℕ) : Finset ℕ := (T123 k r).filter Nat.Prime

private lemma h2m (k : ℕ) : 2 ^ mS k = 2 * MS k := by
  unfold mS MS; rw [pow_succ, mul_comm]

private lemma hB_ge {k : ℕ} (hk : 20 ≤ k) : 1000 ≤ BS k := by
  unfold BS
  calc 1000 ≤ 2 ^ 10 := by norm_num
    _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma hY_ge {k : ℕ} (hk : 20 ≤ k) : 1000 ≤ YS k := by
  unfold YS
  calc 1000 ≤ 2 ^ 10 := by norm_num
    _ ≤ 2 ^ (19 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma hY_lt_M {k : ℕ} (hk : 20 ≤ k) : 2 * YS k < MS k := by
  unfold YS MS
  have h1 : 2 * 2 ^ (19 * k) = 2 ^ (19 * k + 1) := by rw [pow_succ, mul_comm]
  rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

private lemma hY2_gt {k : ℕ} (hk : 20 ≤ k) : 2 * MS k < (YS k + 1) ^ 2 := by
  have h1 : 2 * MS k < (YS k) ^ 2 := by
    unfold MS YS
    rw [← pow_mul, show 2 * 2 ^ (20 * k) = 2 ^ (20 * k + 1) by rw [pow_succ, mul_comm]]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact h1.trans (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by norm_num))

private lemma hL_lt_Y {k : ℕ} (hk : 20 ≤ k) : LS k < YS k := by
  unfold LS BS YS
  calc 13 * 2 ^ (2 * k) < 16 * 2 ^ (2 * k) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 2 ^ (2 * k + 4) := by rw [pow_add]; norm_num; ring
    _ ≤ 2 ^ (19 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma hblk_bounds {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    YS k ≤ aBlk k r ∧ aBlk k r + LS k = bBlk k r ∧ bBlk k r < MS k := by
  have hYlt := hY_lt_M hk
  have hYge := hY_ge hk
  have hKL : KS k * LS k ≤ MS k - 1 - YS k := Nat.div_mul_le_self (MS k - 1 - YS k) (LS k)
  have hr1 : (r + 1) * LS k ≤ KS k * LS k := Nat.mul_le_mul_right (LS k) (by omega)
  have hmul : (r + 1) * LS k = r * LS k + LS k := by ring
  unfold aBlk bBlk
  exact ⟨by omega, by omega, by omega⟩

private lemma hT123_eq {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    T123 k r = Finset.Ioc (aBlk k r + 4 * BS k) ((aBlk k r + 4 * BS k) + 9 * BS k) := by
  have hb := hblk_bounds hk hr
  unfold T123
  have hL : LS k = 13 * BS k := rfl
  congr 1; omega

private lemma hSminus_le_4B {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    (SminusBlk k r).card ≤ 4 * BS k := by
  have hb := hblk_bounds hk hr
  have hYge := hY_ge hk
  have hBge := hB_ge hk
  rw [show SminusBlk k r = (T123 k r).filter Nat.Prime from rfl, hT123_eq hk hr]
  have h1 := card_primes_Ioc_le (a := aBlk k r + 4 * BS k) (w := 9 * BS k) (by omega)
  omega

private lemma hSminus_le_comp0 {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    (SminusBlk k r).card ≤ ((T0 k r).filter (fun c => ¬ c.Prime)).card := by
  have hb := hblk_bounds hk hr
  have hYge := hY_ge hk
  have hBge := hB_ge hk
  have h1 : (SminusBlk k r).card ≤ 8 * (9 * BS k / 30 + 2) := by
    rw [show SminusBlk k r = (T123 k r).filter Nat.Prime from rfl, hT123_eq hk hr]
    exact card_primes_Ioc_le (by omega)
  have h2 : ((T0 k r).filter Nat.Prime).card ≤ 8 * (4 * BS k / 30 + 2) :=
    card_primes_Ioc_le (by omega)
  have hT0_card : (T0 k r).card = 4 * BS k := by
    unfold T0; rw [Nat.card_Ioc]; omega
  have hcomp_card : ((T0 k r).filter Nat.Prime).card + ((T0 k r).filter (fun c => ¬ c.Prime)).card = 4 * BS k := by
    rw [Finset.card_filter_add_card_filter_not, hT0_card]
  omega

/-! ### Part 7: Perturbed sets P, Qplus, Qminus and block disjointness -/

private noncomputable def SplusBlk (k r : ℕ) : Finset ℕ :=
  if h : 20 ≤ k ∧ r < KS k then
    Classical.choose (Finset.exists_subset_card_eq (hSminus_le_comp0 h.1 h.2))
  else ∅

private lemma hSplus_sub {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    SplusBlk k r ⊆ (T0 k r).filter (fun c => ¬ c.Prime) := by
  unfold SplusBlk
  have h : 20 ≤ k ∧ r < KS k := ⟨hk, hr⟩
  simp only [h]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq (hSminus_le_comp0 hk hr))).1

private lemma hSplus_card {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    (SplusBlk k r).card = (SminusBlk k r).card := by
  unfold SplusBlk
  have h : 20 ≤ k ∧ r < KS k := ⟨hk, hr⟩
  simp only [h]
  exact (Classical.choose_spec (Finset.exists_subset_card_eq (hSminus_le_comp0 hk hr))).2

private noncomputable def Splus (k : ℕ) : Finset ℕ := (Finset.range (KS k)).biUnion (SplusBlk k)
private def Sminus (k : ℕ) : Finset ℕ := (Finset.range (KS k)).biUnion (SminusBlk k)

private noncomputable def PS (k : ℕ) : ℕ → Bool := fun n =>
  if n ≤ MS k then (decide n.Prime && !decide (n ∈ Sminus k)) || decide (n ∈ Splus k) else false

private def isClean (k r : ℕ) : Prop := ∀ a ∈ T123 k r, ¬ isProperPrimePower a
private noncomputable def cleanBlocks (k : ℕ) : Finset ℕ := (Finset.range (KS k)).filter (isClean k)

private def IBlk (k r : ℕ) : Finset ℕ := Finset.Ico (2 * MS k - bBlk k r) (2 * MS k - aBlk k r)
private def mBlk (k r : ℕ) : ℕ := ((IBlk k r).filter Nat.Prime).card

private def JplusBlk (k r : ℕ) : Finset ℕ :=
  Finset.Ico (2 * MS k - (aBlk k r + 8 * BS k)) (2 * MS k - (aBlk k r + 8 * BS k) + mBlk k r)
private def JminusBlk (k r : ℕ) : Finset ℕ :=
  Finset.Ico (2 * MS k - (aBlk k r + 13 * BS k)) (2 * MS k - (aBlk k r + 13 * BS k) + mBlk k r)

private noncomputable def cleanUnion (k : ℕ) : Finset ℕ := (cleanBlocks k).biUnion (IBlk k)
private noncomputable def outsidePrimes (k : ℕ) : Finset ℕ :=
  ((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime) \ cleanUnion k
private noncomputable def Jplus (k : ℕ) : Finset ℕ :=
  outsidePrimes k ∪ (cleanBlocks k).biUnion (JplusBlk k)
private noncomputable def Jminus (k : ℕ) : Finset ℕ :=
  outsidePrimes k ∪ (cleanBlocks k).biUnion (JminusBlk k)

private noncomputable def Qplus (k : ℕ) : ℕ → Bool :=
  fun n => if n ≤ MS k then PS k n else decide (n ∈ Jplus k)
private noncomputable def Qminus (k : ℕ) : ℕ → Bool :=
  fun n => if n ≤ MS k then PS k n else decide (n ∈ Jminus k)
private noncomputable def EP (k : ℕ) : ℕ → ℝ :=
  fun y => ∑ a ∈ Finset.Icc 1 y, (LP (PS k) a - 1)

private lemma hPmax (k n : ℕ) (hn : MS k < n) : PS k n = false := by
  unfold PS; simp [show ¬ n ≤ MS k by omega]

private lemma hSplus_in {k : ℕ} (hk : 20 ≤ k) {g : ℕ} (hg : g ∈ Splus k) :
    YS k < g ∧ g ≤ MS k ∧ ¬ g.Prime := by
  rcases Finset.mem_biUnion.mp hg with ⟨r, hr, hgr⟩
  have hrK : r < KS k := Finset.mem_range.mp hr
  have hb := hblk_bounds hk hrK
  have hmem := hSplus_sub hk hrK hgr
  simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hmem
  have hL : LS k = 13 * BS k := rfl
  exact ⟨by omega, by omega, hmem.2⟩

private lemma hSminus_in {k : ℕ} (hk : 20 ≤ k) {p : ℕ} (hp : p ∈ Sminus k) :
    YS k < p ∧ p ≤ MS k ∧ p.Prime := by
  rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
  have hrK : r < KS k := Finset.mem_range.mp hr
  have hb := hblk_bounds hk hrK
  simp only [SminusBlk, T123, Finset.mem_filter, Finset.mem_Ioc] at hpr
  exact ⟨by omega, by omega, hpr.2⟩

private lemma hPY {k : ℕ} (hk : 20 ≤ k) {p : ℕ} (hp : p ≤ YS k) :
    PS k p = decide p.Prime := by
  have hYlt := hY_lt_M hk
  have hpM : p ≤ MS k := by omega
  have hnot1 : p ∉ Splus k := fun h => by have := (hSplus_in hk h).1; omega
  have hnot2 : p ∉ Sminus k := fun h => by have := (hSminus_in hk h).1; omega
  unfold PS; simp [hpM, hnot1, hnot2]

private lemma hP_comp_eq {k : ℕ} (hk : 20 ≤ k) :
    (Finset.Ioc (YS k) (MS k)).filter (fun g => PS k g = true ∧ ¬ g.Prime) = Splus k := by
  ext g; simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hgM⟩, hPg, hnp⟩
    unfold PS at hPg
    simp [hgM, hnp] at hPg
    exact hPg
  · intro hg
    have hi := hSplus_in hk hg
    refine ⟨⟨hi.1, hi.2.1⟩, ?_, hi.2.2⟩
    unfold PS; simp [hi.2.1, hg]

private lemma hP_rem_eq {k : ℕ} (hk : 20 ≤ k) :
    (Finset.Ioc (YS k) (MS k)).filter (fun p => PS k p = false ∧ p.Prime) = Sminus k := by
  ext p; simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hpM⟩, hPp, hpr⟩
    unfold PS at hPp
    simp [hpM, hpr] at hPp
    exact hPp.1
  · intro hp
    have hi := hSminus_in hk hp
    have hnotp : p ∉ Splus k := fun h => (hSplus_in hk h).2.2 hi.2.2
    refine ⟨⟨hi.1, hi.2.1⟩, ?_, hi.2.2⟩
    unfold PS; simp [hi.2.1, hp, hnotp]

private lemma hU_disj {k : ℕ} (hk : 20 ≤ k) :
    Set.PairwiseDisjoint (Finset.range (KS k) : Set ℕ) (fun r => Finset.Icc (aBlk k r + 1) (bBlk k r)) := by
  intro r1 hr1 r2 hr2 hne
  have h1 := hblk_bounds hk (Finset.mem_range.mp hr1)
  have h2 := hblk_bounds hk (Finset.mem_range.mp hr2)
  show Disjoint _ _
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_Icc] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r1 + 1) * LS k ≤ r2 * LS k := Nat.mul_le_mul_right (LS k) (by omega)
    unfold aBlk bBlk at hx1 hx2; omega
  · have : (r2 + 1) * LS k ≤ r1 * LS k := Nat.mul_le_mul_right (LS k) (by omega)
    unfold aBlk bBlk at hx1 hx2; omega

private lemma hSplus_disj {k : ℕ} (hk : 20 ≤ k) :
    Set.PairwiseDisjoint (Finset.range (KS k) : Set ℕ) (SplusBlk k) := by
  intro r1 hr1 r2 hr2 hne
  refine (hU_disj hk hr1 hr2 hne).mono ?_ ?_
  · intro x hx
    have hm := hSplus_sub hk (Finset.mem_range.mp hr1) hx
    simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hm
    have hb := hblk_bounds hk (Finset.mem_range.mp hr1)
    have hL : LS k = 13 * BS k := rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx
    have hm := hSplus_sub hk (Finset.mem_range.mp hr2) hx
    simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hm
    have hb := hblk_bounds hk (Finset.mem_range.mp hr2)
    have hL : LS k = 13 * BS k := rfl
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma hSminus_disj {k : ℕ} (hk : 20 ≤ k) :
    Set.PairwiseDisjoint (Finset.range (KS k) : Set ℕ) (SminusBlk k) := by
  intro r1 hr1 r2 hr2 hne
  refine (hU_disj hk hr1 hr2 hne).mono ?_ ?_
  · intro x hx
    simp only [SminusBlk, T123, Finset.mem_filter, Finset.mem_Ioc] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx.1.2⟩
  · intro x hx
    simp only [SminusBlk, T123, Finset.mem_filter, Finset.mem_Ioc] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, hx.1.2⟩

private lemma hS_disc {k : ℕ} (hk : 20 ≤ k) (Z : ℕ) :
    |((((Splus k).filter (· ≤ Z)).card : ℤ) - (((Sminus k).filter (· ≤ Z)).card : ℤ))| ≤ (4 * BS k : ℤ) := by
  have hP_card : ((Splus k).filter (· ≤ Z)).card = ∑ r ∈ Finset.range (KS k), ((SplusBlk k r).filter (· ≤ Z)).card := by
    unfold Splus
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    intro r1 hr1 r2 hr2 hne
    exact (hSplus_disj hk hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hM_card : ((Sminus k).filter (· ≤ Z)).card = ∑ r ∈ Finset.range (KS k), ((SminusBlk k r).filter (· ≤ Z)).card := by
    unfold Sminus
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    intro r1 hr1 r2 hr2 hne
    exact (hSminus_disj hk hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hP_card, hM_card, Nat.cast_sum, Nat.cast_sum]
  exact block_count_diff_le (Finset.range (KS k)) (SplusBlk k) (SminusBlk k)
    (fun r => aBlk k r + 1) (bBlk k) (hU_disj hk)
    (fun r hr x hx => by
      have hm := hSplus_sub hk (Finset.mem_range.mp hr) hx
      simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hm
      have hb := hblk_bounds hk (Finset.mem_range.mp hr)
      have hL : LS k = 13 * BS k := rfl
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r _ x hx => by
      simp only [SminusBlk, T123, Finset.mem_filter, Finset.mem_Ioc] at hx
      exact Finset.mem_Icc.mpr ⟨by omega, hx.1.2⟩)
    (fun r hr => hSplus_card hk (Finset.mem_range.mp hr))
    (4 * BS k)
    (fun r hr => by rw [hSplus_card hk (Finset.mem_range.mp hr)]; exact hSminus_le_4B hk (Finset.mem_range.mp hr))
    Z

private lemma hmBlk_le_4B {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    mBlk k r ≤ 4 * BS k := by
  have hb := hblk_bounds hk hr
  have hYge := hY_ge hk
  have hBge := hB_ge hk
  have hI_eq : IBlk k r = Finset.Ico (2 * MS k - bBlk k r) ((2 * MS k - bBlk k r) + LS k) := by
    unfold IBlk; congr 1; omega
  unfold mBlk; rw [hI_eq]
  have h1 := card_primes_Ico_le (a := 2 * MS k - bBlk k r) (w := LS k) (by omega)
  have hL : LS k = 13 * BS k := rfl
  omega

private lemma hI_disj {k : ℕ} (hk : 20 ≤ k) :
    Set.PairwiseDisjoint (Finset.range (KS k) : Set ℕ)
      (fun r => Finset.Icc (2 * MS k - bBlk k r) (2 * MS k - aBlk k r - 1)) := by
  intro r1 hr1 r2 hr2 hne
  have h1 := hblk_bounds hk (Finset.mem_range.mp hr1)
  have h2 := hblk_bounds hk (Finset.mem_range.mp hr2)
  show Disjoint _ _
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_Icc] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r1 + 1) * LS k ≤ r2 * LS k := Nat.mul_le_mul_right (LS k) (by omega)
    unfold aBlk bBlk at hx1 hx2 h1 h2; omega
  · have : (r2 + 1) * LS k ≤ r1 * LS k := Nat.mul_le_mul_right (LS k) (by omega)
    unfold aBlk bBlk at hx1 hx2 h1 h2; omega

private lemma hJp_sub_I {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    JplusBlk k r ⊆ IBlk k r := fun x hx => by
  have hb := hblk_bounds hk hr; have hm := hmBlk_le_4B hk hr
  have hL : LS k = 13 * BS k := rfl
  simp only [JplusBlk, IBlk, Finset.mem_Ico] at hx ⊢; omega

private lemma hJm_sub_I {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    JminusBlk k r ⊆ IBlk k r := fun x hx => by
  have hb := hblk_bounds hk hr; have hm := hmBlk_le_4B hk hr
  have hL : LS k = 13 * BS k := rfl
  simp only [JminusBlk, IBlk, Finset.mem_Ico] at hx ⊢; omega

private lemma hI_sub_Ioc {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r < KS k) :
    IBlk k r ⊆ Finset.Ioc (MS k) (2 * MS k) := fun x hx => by
  have hb := hblk_bounds hk hr
  simp only [IBlk, Finset.mem_Ico, Finset.mem_Ioc] at hx ⊢; omega

private lemma hJ_sub_Ioc {k : ℕ} (hk : 20 ≤ k) {J : Finset ℕ} {JBlk : ℕ → Finset ℕ}
    (hJeq : J = outsidePrimes k ∪ (cleanBlocks k).biUnion JBlk)
    (hJsub : ∀ r < KS k, JBlk r ⊆ IBlk k r) :
    J ⊆ Finset.Ioc (MS k) (2 * MS k) := by
  rw [hJeq]; intro x hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
  · rcases Finset.mem_biUnion.mp h2 with ⟨r, hr, hxr⟩
    have hrK := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact hI_sub_Ioc hk hrK (hJsub r hrK hxr)

private lemma hQplus_J {k : ℕ} (hk : 20 ≤ k) :
    (Finset.Ioc (MS k) (2 * MS k)).filter (fun n => Qplus k n = true) = Jplus k := by
  have hsub := hJ_sub_Ioc hk (J := Jplus k) (JBlk := JplusBlk k) rfl (fun r hr => hJp_sub_I hk hr)
  rw [Finset.ext_iff]; intro n
  rw [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnM, _⟩, hQ⟩; unfold Qplus at hQ; simp [show ¬ n ≤ MS k by omega] at hQ; exact hQ
  · intro hn; have h := Finset.mem_Ioc.mp (hsub hn)
    exact ⟨h, by unfold Qplus; simp [show ¬ n ≤ MS k by omega, hn]⟩

private lemma hQminus_J {k : ℕ} (hk : 20 ≤ k) :
    (Finset.Ioc (MS k) (2 * MS k)).filter (fun n => Qminus k n = true) = Jminus k := by
  have hsub := hJ_sub_Ioc hk (J := Jminus k) (JBlk := JminusBlk k) rfl (fun r hr => hJm_sub_I hk hr)
  rw [Finset.ext_iff]; intro n
  rw [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnM, _⟩, hQ⟩; unfold Qminus at hQ; simp [show ¬ n ≤ MS k by omega] at hQ; exact hQ
  · intro hn; have h := Finset.mem_Ioc.mp (hsub hn)
    exact ⟨h, by unfold Qminus; simp [show ¬ n ≤ MS k by omega, hn]⟩

/-! ### Part 8: Discrepancy bound |AP Q x - x| ≤ 100 * x^(1/5) -/

private lemma hdiv_sum_eq (X : ℕ) (S : Finset ℕ) (hS1 : ∀ g ∈ S, 1 ≤ g) :
    (∑ n ∈ Finset.Icc 1 X, ((S.filter (fun g => g ∣ n)).card : ℤ)) =
    ∑ g ∈ S, ((X / g : ℕ) : ℤ) := by
  have hnat : (∑ n ∈ Finset.Icc 1 X, (S.filter (fun g => g ∣ n)).card) = ∑ g ∈ S, X / g := by
    simp_rw [Finset.card_eq_sum_ones]
    have h1 : ∀ n ∈ Finset.Icc 1 X, (∑ _ ∈ S.filter (fun g => g ∣ n), 1) =
        ∑ g ∈ S, if g ∣ n then 1 else 0 := fun n _ => by rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hbij : (Finset.Icc 1 X).filter (fun n => g ∣ n) = (Finset.Icc 1 (X / g)).image (fun q => g * q) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0; simp [show q = 0 by omega] at hn1
        · exact (Nat.le_div_iff_mul_le (hS1 g hg)).mpr (by rw [mul_comm]; exact hnX)
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        have := (Nat.le_div_iff_mul_le (hS1 g hg)).mp hqle
        exact ⟨⟨by nlinarith [hS1 g hg], by linarith⟩, dvd_mul_right g q⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (hS1 g hg) h),
      Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast hnat

private lemma hsum_dQ_eq {k : ℕ} (hk : 20 ≤ k)
    (J : Finset ℕ) (JBlk : ℕ → Finset ℕ) (Q : ℕ → Bool)
    (hJeq : J = outsidePrimes k ∪ (cleanBlocks k).biUnion JBlk)
    (hJblk : ∀ r < KS k, JBlk r ⊆ IBlk k r ∧ (JBlk r).card = mBlk k r)
    (hQdef : ∀ n, Q n = if n ≤ MS k then PS k n else decide (n ∈ J))
    {X : ℕ} (hX2M : X ≤ 2 * MS k) :
    (∑ n ∈ Finset.Icc 1 X, (dP Q n : ℤ)) - (X : ℤ) =
      ((∑ g ∈ Splus k, ((X / g : ℕ) : ℤ)) - (∑ p ∈ Sminus k, ((X / p : ℕ) : ℤ))) +
      (((J.filter (· ≤ X)).card : ℤ) - ((((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).filter (· ≤ X)).card : ℤ)) := by
  have hYlt := hY_lt_M hk
  have hYge := hY_ge hk
  have hPQ : ∀ n : ℕ, n ≤ MS k → Q n = PS k n := fun n hn => by rw [hQdef n]; simp [hn]
  have hJsub : J ⊆ Finset.Ioc (MS k) (2 * MS k) := hJ_sub_Ioc hk hJeq (fun r hr => (hJblk r hr).1)
  have hterm : ∀ n ∈ Finset.Icc 1 X, (dP Q n : ℤ) - 1 =
      ((((Splus k).filter (fun g => g ∣ n)).card : ℤ) - (((Sminus k).filter (fun p => p ∣ n)).card : ℤ)) +
      ((if n ∈ J then (1 : ℤ) else 0) - (if MS k < n ∧ n.Prime then (1 : ℤ) else 0)) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hstep := dQ_step (PS k) Q hPQ (hPmax k) hn.1 (hn.2.trans hX2M)
    have hpert := dP_eq_of_high_pert (by omega) (hY2_gt hk) (PS k) (fun p hp => hPY hk hp) (hPmax k) hn.1 (hn.2.trans hX2M)
    have hS1 : (Finset.Ioc (YS k) (MS k)).filter (fun g => PS k g = true ∧ ¬ g.Prime ∧ g ∣ n) =
        (Splus k).filter (fun g => g ∣ n) := by
      rw [← hP_comp_eq hk]; ext g; simp only [Finset.mem_filter]; tauto
    have hS2 : (Finset.Ioc (YS k) (MS k)).filter (fun p => PS k p = false ∧ p.Prime ∧ p ∣ n) =
        (Sminus k).filter (fun p => p ∣ n) := by
      rw [← hP_rem_eq hk]; ext p; simp only [Finset.mem_filter]; tauto
    rw [hS1, hS2] at hpert
    have hQn_iff : MS k < n ∧ Q n = true ↔ n ∈ J := by
      constructor
      · rintro ⟨hMn, hQ⟩; rw [hQdef n] at hQ; simp [show ¬ n ≤ MS k by omega] at hQ; exact hQ
      · intro hmem
        have hMn := (Finset.mem_Ioc.mp (hJsub hmem)).1
        exact ⟨hMn, by rw [hQdef n]; simp [show ¬ n ≤ MS k by omega, hmem]⟩
    have hstepZ : (dP Q n : ℤ) = (dP (PS k) n : ℤ) + if n ∈ J then 1 else 0 := by
      have : (if MS k < n ∧ Q n = true then (1 : ℕ) else 0) = if n ∈ J then 1 else 0 := by
        by_cases h : n ∈ J <;> simp [h, hQn_iff]
      rw [this] at hstep; exact_mod_cast hstep
    rw [hstepZ, hpert]
    split_ifs <;> ring
  have hX_sum : (∑ n ∈ Finset.Icc 1 X, (dP Q n : ℤ)) - (X : ℤ) =
      ∑ n ∈ Finset.Icc 1 X, ((dP Q n : ℤ) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hX_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hJ_sum : (∑ n ∈ Finset.Icc 1 X, if n ∈ J then (1 : ℤ) else 0) = ((J.filter (· ≤ X)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hnX⟩, hnJ⟩; exact ⟨hnJ, hnX⟩
    · rintro ⟨hnJ, hnX⟩
      have hMn := (Finset.mem_Ioc.mp (hJsub hnJ)).1
      exact ⟨⟨by omega, hnX⟩, hnJ⟩
  have hP_sum : (∑ n ∈ Finset.Icc 1 X, if MS k < n ∧ n.Prime then (1 : ℤ) else 0) =
      ((((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).filter (· ≤ X)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; apply Finset.ext; intro n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, hnX⟩, hMn, hnp⟩; exact ⟨⟨⟨hMn, by omega⟩, hnp⟩, hnX⟩
    · rintro ⟨⟨⟨hMn, _⟩, hnp⟩, hnX⟩; exact ⟨⟨by omega, hnX⟩, hMn, hnp⟩
  rw [hdiv_sum_eq X (Splus k) (fun g hg => by have := (hSplus_in hk hg).1; omega),
    hdiv_sum_eq X (Sminus k) (fun p hp => by have := (hSminus_in hk hp).1; omega), hJ_sum, hP_sum]

private lemma hpart2_bound {k : ℕ} (hk : 20 ≤ k)
    (J : Finset ℕ) (JBlk : ℕ → Finset ℕ)
    (hJeq : J = outsidePrimes k ∪ (cleanBlocks k).biUnion JBlk)
    (hJblk : ∀ r < KS k, JBlk r ⊆ IBlk k r ∧ (JBlk r).card = mBlk k r) (X : ℕ) :
    |(((J.filter (· ≤ X)).card : ℤ) - ((((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).filter (· ≤ X)).card : ℤ))| ≤
      (4 * BS k : ℤ) := by
  have hdisj_J : Disjoint (outsidePrimes k) ((cleanBlocks k).biUnion JBlk) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_biUnion.mp hz2 with ⟨r, hr, hzr⟩
    have hrK := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_biUnion.mpr ⟨r, hr, (hJblk r hrK).1 hzr⟩)
  have hJ_card : (J.filter (· ≤ X)).card = ((outsidePrimes k).filter (· ≤ X)).card +
      ∑ r ∈ cleanBlocks k, ((JBlk r).filter (· ≤ X)).card := by
    rw [hJeq, Finset.filter_union, Finset.card_union_of_disjoint (hdisj_J.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_biUnion, Finset.card_biUnion]
    intro r1 hr1 r2 hr2 hne
    have hd := hI_disj hk (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 hne
    have h1 := (hJblk r1 (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)).1
    have h2 := (hJblk r2 (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)).1
    exact hd.mono
      (fun z hz => by have h := h1 (Finset.mem_filter.mp hz).1; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
      (fun z hz => by have h := h2 (Finset.mem_filter.mp hz).1; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
  have hPr_eq : (Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime =
      outsidePrimes k ∪ (cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime) := by
    ext z; simp only [outsidePrimes, cleanUnion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hz
      by_cases hc : ∃ r ∈ cleanBlocks k, z ∈ IBlk k r
      · right; rcases hc with ⟨r, hr, hzr⟩; exact ⟨r, hr, hzr, hz.2⟩
      · left; exact ⟨hz, hc⟩
    · rintro (⟨hz, _⟩ | ⟨r, hr, hzr, hzp⟩)
      · exact hz
      · exact ⟨hI_sub_Ioc hk (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hzr, hzp⟩
  have hdisj_P : Disjoint (outsidePrimes k) ((cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_biUnion.mp hz2 with ⟨r, hr, hzr⟩
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_biUnion.mpr ⟨r, hr, (Finset.mem_filter.mp hzr).1⟩)
  have hP_card : (((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).filter (· ≤ X)).card =
      ((outsidePrimes k).filter (· ≤ X)).card +
      ∑ r ∈ cleanBlocks k, (((IBlk k r).filter Nat.Prime).filter (· ≤ X)).card := by
    rw [hPr_eq, Finset.filter_union, Finset.card_union_of_disjoint (hdisj_P.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_biUnion, Finset.card_biUnion]
    intro r1 hr1 r2 hr2 hne
    have hd := hI_disj hk (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 hne
    exact hd.mono
      (fun z hz => by have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
      (fun z hz => by have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
  rw [hJ_card, hP_card]; push_cast
  have hcancel : ((((outsidePrimes k).filter (· ≤ X)).card : ℤ) + ∑ r ∈ cleanBlocks k, (((JBlk r).filter (· ≤ X)).card : ℤ)) -
      ((((outsidePrimes k).filter (· ≤ X)).card : ℤ) + ∑ r ∈ cleanBlocks k, ((((IBlk k r).filter Nat.Prime).filter (· ≤ X)).card : ℤ)) =
      (∑ r ∈ cleanBlocks k, (((JBlk r).filter (· ≤ X)).card : ℤ)) -
      (∑ r ∈ cleanBlocks k, ((((IBlk k r).filter Nat.Prime).filter (· ≤ X)).card : ℤ)) := by ring
  rw [hcancel]
  exact block_count_diff_le (cleanBlocks k) JBlk (fun r => (IBlk k r).filter Nat.Prime)
    (fun r => 2 * MS k - bBlk k r) (fun r => 2 * MS k - aBlk k r - 1)
    ((hI_disj hk).subset (Finset.filter_subset _ _))
    (fun r hr z hz => by
      have h := (hJblk r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1 hz
      simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
    (fun r _ z hz => by
      have h := (Finset.mem_filter.mp hz).1
      simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
    (fun r hr => (hJblk r (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).2)
    (4 * BS k)
    (fun r hr => by
      have hrK := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [(hJblk r hrK).2]; exact hmBlk_le_4B hk hrK)
    X

private lemma hA_bound {k : ℕ} (hk : 20 ≤ k)
    (J : Finset ℕ) (JBlk : ℕ → Finset ℕ) (Q : ℕ → Bool)
    (hJeq : J = outsidePrimes k ∪ (cleanBlocks k).biUnion JBlk)
    (hJblk : ∀ r < KS k, JBlk r ⊆ IBlk k r ∧ (JBlk r).card = mBlk k r)
    (hQdef : ∀ n, Q n = if n ≤ MS k then PS k n else decide (n ∈ J))
    (x : ℝ) (hx1 : 1 ≤ x) (hxm : x ≤ (2 : ℝ) ^ mS k) :
    |AP Q x - x| ≤ (100 : ℝ) * x ^ ((1 / 5 : ℚ) : ℝ) := by
  have hYlt := hY_lt_M hk
  have hJsub : J ⊆ Finset.Ioc (MS k) (2 * MS k) := hJ_sub_Ioc hk hJeq (fun r hr => (hJblk r hr).1)
  set X : ℕ := ⌊x⌋₊
  have hX2M : X ≤ 2 * MS k := by
    have hxm' : x ≤ ((2 * MS k : ℕ) : ℝ) := by rw [← h2m k]; exact_mod_cast hxm
    exact Nat.floor_le_of_le hxm'
  have hfx : (X : ℝ) ≤ x ∧ x < (X : ℝ) + 1 := ⟨Nat.floor_le (by linarith), Nat.lt_floor_add_one x⟩
  have hAQ_int : AP Q x - (X : ℝ) = (((∑ n ∈ Finset.Icc 1 X, (dP Q n : ℤ)) - (X : ℤ) : ℤ) : ℝ) := by
    unfold AP; push_cast; rfl
  have hsum_dQ := hsum_dQ_eq hk J JBlk Q hJeq hJblk hQdef hX2M
  by_cases hXY : X ≤ YS k
  · have hS1_0 : ∑ g ∈ Splus k, ((X / g : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun g hg => by
        have : X / g = 0 := Nat.div_eq_of_lt (by have := (hSplus_in hk hg).1; omega)
        simp [this]
    have hS2_0 : ∑ p ∈ Sminus k, ((X / p : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have : X / p = 0 := Nat.div_eq_of_lt (by have := (hSminus_in hk hp).1; omega)
        simp [this]
    have hJ0 : J.filter (· ≤ X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n hn
      have hMn := (Finset.mem_Ioc.mp (hJsub hn)).1; omega
    have hP0 : ((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).filter (· ≤ X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n hn
      have hMn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega
    rw [hS1_0, hS2_0, hJ0, hP0] at hsum_dQ
    simp only [Finset.card_empty, Nat.cast_zero, sub_self, add_zero] at hsum_dQ
    have hAP_eq : AP Q x = (X : ℝ) := by
      linarith [hAQ_int, show ((((∑ n ∈ Finset.Icc 1 X, (dP Q n : ℤ)) - (X : ℤ) : ℤ) : ℝ)) = 0 by exact_mod_cast hsum_dQ]
    rw [hAP_eq]
    have habs : |(X : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hfx.1, hfx.2]
    have hrp : (1 : ℝ) ≤ x ^ ((1 / 5 : ℚ) : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  · push Not at hXY
    let Tmax : ℕ := 2 * 2 ^ k
    have hMT : 2 * MS k = YS k * Tmax := by
      unfold MS YS; dsimp only [Tmax]
      calc 2 * 2 ^ (20 * k) = 2 * 2 ^ (19 * k + k) := by rw [show 19 * k + k = 20 * k by omega]
        _ = 2 * (2 ^ (19 * k) * 2 ^ k) := by rw [pow_add]
        _ = 2 ^ (19 * k) * (2 * 2 ^ k) := by ring
    have hdiv_to_t : ∀ S : Finset ℕ, (∀ g ∈ S, YS k < g) →
        (∑ g ∈ S, ((X / g : ℕ) : ℤ)) = ∑ t ∈ Finset.Icc 1 Tmax, ((S.filter (· ≤ X / t)).card : ℤ) := by
      intro S hSY
      have hnat : (∑ g ∈ S, X / g) = ∑ t ∈ Finset.Icc 1 Tmax, (S.filter (· ≤ X / t)).card := by
        have h1 : ∀ g ∈ S, X / g = ∑ t ∈ Finset.Icc 1 Tmax, if g ≤ X / t then 1 else 0 := by
          intro g hg
          have hgY := hSY g hg
          have hleT : X / g ≤ Tmax :=
            (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hEq : (Finset.Icc 1 Tmax).filter (fun t => g ≤ X / t) = Finset.Icc 1 (X / g) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨ht1, _⟩, hgle⟩
              have := (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp hgle
              exact ⟨ht1, (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm]; exact this)⟩
            · rintro ⟨ht1, htle⟩
              have := (Nat.le_div_iff_mul_le (by omega : 0 < g)).mp htle
              exact ⟨⟨ht1, htle.trans hleT⟩, (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr (by rw [mul_comm]; exact this)⟩
          rw [hEq, Nat.card_Icc, Nat.add_sub_cancel]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact_mod_cast hnat
    have hpart1 : |(∑ g ∈ Splus k, ((X / g : ℕ) : ℤ)) - (∑ p ∈ Sminus k, ((X / p : ℕ) : ℤ))| ≤ (Tmax : ℤ) * (4 * BS k : ℤ) := by
      rw [hdiv_to_t (Splus k) (fun g hg => (hSplus_in hk hg).1),
        hdiv_to_t (Sminus k) (fun p hp => (hSminus_in hk hp).1), ← Finset.sum_sub_distrib]
      calc |∑ t ∈ Finset.Icc 1 Tmax, ((((Splus k).filter (· ≤ X / t)).card : ℤ) - (((Sminus k).filter (· ≤ X / t)).card : ℤ))|
          ≤ ∑ t ∈ Finset.Icc 1 Tmax, |((((Splus k).filter (· ≤ X / t)).card : ℤ) - (((Sminus k).filter (· ≤ X / t)).card : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 Tmax, (4 * BS k : ℤ) := Finset.sum_le_sum fun t _ => hS_disc hk (X / t)
        _ = (Tmax : ℤ) * (4 * BS k : ℤ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hpart2 := hpart2_bound hk J JBlk hJeq hJblk X
    have htot_Z : |(∑ n ∈ Finset.Icc 1 X, (dP Q n : ℤ)) - (X : ℤ)| ≤ (Tmax : ℤ) * (4 * BS k : ℤ) + (4 * BS k : ℤ) := by
      rw [hsum_dQ]
      exact (abs_add_le _ _).trans (Int.add_le_add hpart1 hpart2)
    have htot_R : |AP Q x - (X : ℝ)| ≤ ((Tmax * (4 * BS k) + 4 * BS k : ℕ) : ℝ) := by
      rw [hAQ_int, ← Int.cast_abs]
      exact_mod_cast htot_Z
    have h3k_bd : ((Tmax * (4 * BS k) + 4 * BS k : ℕ) : ℝ) + 1 ≤ 13 * ((2 ^ (3 * k) : ℕ) : ℝ) := by
      have hnat : Tmax * (4 * BS k) + 4 * BS k + 1 ≤ 13 * 2 ^ (3 * k) := by
        have hTB : Tmax * (4 * BS k) = 8 * 2 ^ (3 * k) := by
          unfold BS; dsimp only [Tmax]
          rw [show 2 * 2 ^ k * (4 * 2 ^ (2 * k)) = 8 * (2 ^ k * 2 ^ (2 * k)) by ring,
            ← pow_add, show k + 2 * k = 3 * k by omega]
        have hB3 : BS k ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h13 : 1 ≤ 2 ^ (3 * k) := Nat.one_le_pow _ _ (by norm_num)
        omega
      exact_mod_cast hnat
    have hxY : ((2 ^ (19 * k) : ℕ) : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hXY) hfx.1
    have hrp := rpow_fifth_ge_pow3 hxY
    have htri : |AP Q x - x| ≤ |AP Q x - (X : ℝ)| + |(X : ℝ) - x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (AP Q x - (X : ℝ)) ((X : ℝ) - x)
    have habs_fx : |(X : ℝ) - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hfx.1, hfx.2]
    linarith

/-! ### Part 9: Upper bound on |EP y| and clean-block zeroing of LP P -/

private lemma hLP_nn (k a : ℕ) : 0 ≤ LP (PS k) a :=
  Finset.sum_nonneg fun p hp => by
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by have := (Finset.mem_Icc.mp hp).1; omega))
    · exact le_rfl

private lemma hLP_le {k : ℕ} (hk : 20 ≤ k) {a : ℕ} (ha : a ∈ Finset.Icc 1 (MS k)) :
    LP (PS k) a ≤ ArithmeticFunction.vonMangoldt a + if a ∈ Splus k then Real.log (a : ℝ) else 0 := by
  have hY2 := hY2_gt hk
  have hYge := hY_ge hk
  simp only [Finset.mem_Icc] at ha
  unfold LP
  by_cases ha_pow : IsPrimePow a
  · rcases ha_pow with ⟨p0, e0, hp0, he0, hpe⟩
    have hp0_pr : p0.Prime := Nat.prime_iff.mpr hp0
    have hvm : ArithmeticFunction.vonMangoldt a = Real.log (p0 : ℝ) := by
      rw [← hpe, ArithmeticFunction.vonMangoldt_apply_pow he0.ne', ArithmeticFunction.vonMangoldt_apply_prime hp0_pr]
    rw [hvm]
    have hterm_zero : ∀ p ∈ Finset.Icc 2 a, p ≠ p0 → p ≠ a →
        (if PS k p ∧ ((Finset.Icc 1 a).filter (fun m : ℕ => p ^ m = a)).card > 0 then Real.log p else 0) = 0 := by
      intro p hp hpne0 hpnea
      simp only [Finset.mem_Icc] at hp
      by_cases hleY : p ≤ YS k
      · rw [hPY hk hleY]
        split_ifs with hcond
        · have hpp : p.Prime := of_decide_eq_true hcond.1
          rcases Finset.card_pos.mp hcond.2 with ⟨e, he⟩
          simp only [Finset.mem_filter, Finset.mem_Icc] at he
          have hdvd : p ∣ p0 ^ e0 := by rw [hpe, ← he.2]; exact dvd_pow_self p (by omega)
          have := (Nat.prime_dvd_prime_iff_eq hpp hp0_pr).mp (hpp.prime.dvd_of_dvd_pow hdvd)
          exact absurd this hpne0
        · rfl
      · have hno : ((Finset.Icc 1 a).filter (fun m : ℕ => p ^ m = a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hpeq; simp only [Finset.mem_Icc] at he
          rcases eq_or_lt_of_le he.1 with rfl | he2
          · rw [pow_one] at hpeq; exact hpnea hpeq
          · have : (YS k + 1) ^ 2 ≤ p ^ e :=
              (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) he2)
            omega
        simp [hno]
    by_cases ha_eq_p0 : a = p0
    · subst ha_eq_p0
      have ha_not_Splus : a ∉ Splus k := fun h => (hSplus_in hk h).2.2 hp0_pr
      simp only [ha_not_Splus, ↓reduceIte, add_zero]
      have ha_mem : a ∈ Finset.Icc 2 a := Finset.mem_Icc.mpr ⟨hp0_pr.two_le, le_rfl⟩
      rw [Finset.sum_eq_single a (fun p hp hne => hterm_zero p hp hne hne) (fun hnot => absurd ha_mem hnot)]
      split_ifs
      · exact le_rfl
      · exact Real.log_nonneg (by exact_mod_cast hp0_pr.one_lt.le)
    · have hp0_mem : p0 ∈ Finset.Icc 2 a :=
        Finset.mem_Icc.mpr ⟨hp0_pr.two_le, by rw [← hpe]; exact Nat.le_self_pow he0.ne' p0⟩
      have ha_mem : a ∈ Finset.Icc 2 a := by
        have h1 : 2 ≤ p0 := hp0_pr.two_le
        have h2 : p0 ≤ a := by rw [← hpe]; exact Nat.le_self_pow he0.ne' p0
        exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hsub : ({p0, a} : Finset ℕ) ⊆ Finset.Icc 2 a := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun p hp hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hterm_zero p hp hnot.1 hnot.2)]
      rw [Finset.sum_pair (Ne.symm ha_eq_p0)]
      have h1 : (if PS k p0 ∧ ((Finset.Icc 1 a).filter (fun m : ℕ => p0 ^ m = a)).card > 0 then Real.log p0 else 0) ≤ Real.log (p0 : ℝ) := by
        split_ifs
        · exact le_rfl
        · exact Real.log_nonneg (by exact_mod_cast hp0_pr.one_lt.le)
      have h2 : (if PS k a ∧ ((Finset.Icc 1 a).filter (fun m : ℕ => a ^ m = a)).card > 0 then Real.log a else 0) ≤
          if a ∈ Splus k then Real.log (a : ℝ) else 0 := by
        have ha_not_pr : ¬ a.Prime := by
          intro hpr
          have hdvd : p0 ∣ a := by rw [← hpe]; exact dvd_pow_self p0 he0.ne'
          exact ha_eq_p0 ((Nat.prime_dvd_prime_iff_eq hp0_pr hpr).mp hdvd).symm
        by_cases haS : a ∈ Splus k
        · simp only [haS, ↓reduceIte]; split_ifs
          · exact le_rfl
          · exact Real.log_nonneg (by exact_mod_cast ha.1)
        · have hPa : PS k a = false := by unfold PS; simp [ha.2, ha_not_pr, haS]
          simp [haS, hPa]
      linarith
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ha_pow, zero_add]
    have hterm_zero : ∀ p ∈ Finset.Icc 2 a, p ≠ a →
        (if PS k p ∧ ((Finset.Icc 1 a).filter (fun m : ℕ => p ^ m = a)).card > 0 then Real.log p else 0) = 0 := by
      intro p hp hpnea
      simp only [Finset.mem_Icc] at hp
      by_cases hleY : p ≤ YS k
      · rw [hPY hk hleY]
        split_ifs with hcond
        · have hpp : p.Prime := of_decide_eq_true hcond.1
          rcases Finset.card_pos.mp hcond.2 with ⟨e, he⟩
          simp only [Finset.mem_filter, Finset.mem_Icc] at he
          exact absurd ⟨p, e, hpp.prime, by omega, he.2⟩ ha_pow
        · rfl
      · have hno : ((Finset.Icc 1 a).filter (fun m : ℕ => p ^ m = a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hpeq; simp only [Finset.mem_Icc] at he
          rcases eq_or_lt_of_le he.1 with rfl | he2
          · rw [pow_one] at hpeq; exact hpnea hpeq
          · have : (YS k + 1) ^ 2 ≤ p ^ e :=
              (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) he2)
            omega
        simp [hno]
    rcases eq_or_lt_of_le ha.1 with rfl | ha2
    · have hnot : (1 : ℕ) ∉ Splus k := fun h => by have := (hSplus_in hk h).1; omega
      simp [hnot]
    · have ha_mem : a ∈ Finset.Icc 2 a := Finset.mem_Icc.mpr ⟨ha2, le_rfl⟩
      rw [Finset.sum_eq_single a hterm_zero (fun hnot => absurd ha_mem hnot)]
      have ha_not_pr : ¬ a.Prime := fun hpr => ha_pow hpr.isPrimePow
      by_cases haS : a ∈ Splus k
      · simp only [haS, ↓reduceIte]; split_ifs
        · exact le_rfl
        · exact Real.log_nonneg (by exact_mod_cast ha.1)
      · have hPa : PS k a = false := by unfold PS; simp [ha.2, ha_not_pr, haS]
        simp [haS, hPa]

private lemma hEP_bd {k : ℕ} (hk : 20 ≤ k) {y : ℕ} (hy : y ∈ Finset.Icc 1 (MS k)) :
    |EP k y| ≤ 4 * (MS k : ℝ) := by
  have hYge := hY_ge hk
  have hYlt := hY_lt_M hk
  simp only [Finset.mem_Icc] at hy
  have hsum_L_le : ∑ a ∈ Finset.Icc 1 y, LP (PS k) a ≤ 4 * (MS k : ℝ) := by
    have h1 : ∑ a ∈ Finset.Icc 1 y, LP (PS k) a ≤ ∑ a ∈ Finset.Icc 1 (MS k), LP (PS k) a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hy.2) fun a _ _ => hLP_nn k a
    have h2 : ∑ a ∈ Finset.Icc 1 (MS k), LP (PS k) a ≤
        (∑ a ∈ Finset.Icc 1 (MS k), ArithmeticFunction.vonMangoldt a) + ∑ a ∈ Splus k, Real.log (a : ℝ) := by
      have hSsub : Splus k ⊆ Finset.Icc 1 (MS k) := fun g hg => by
        have := hSplus_in hk hg; exact Finset.mem_Icc.mpr ⟨by omega, this.2.1⟩
      calc ∑ a ∈ Finset.Icc 1 (MS k), LP (PS k) a
          ≤ ∑ a ∈ Finset.Icc 1 (MS k), (ArithmeticFunction.vonMangoldt a + if a ∈ Splus k then Real.log (a : ℝ) else 0) :=
            Finset.sum_le_sum fun a ha => hLP_le hk ha
        _ = (∑ a ∈ Finset.Icc 1 (MS k), ArithmeticFunction.vonMangoldt a) +
            ∑ a ∈ Finset.Icc 1 (MS k), if a ∈ Splus k then Real.log (a : ℝ) else 0 := Finset.sum_add_distrib
        _ = (∑ a ∈ Finset.Icc 1 (MS k), ArithmeticFunction.vonMangoldt a) + ∑ a ∈ Splus k, Real.log (a : ℝ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSsub]
    have htheta_M : ∑ p ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log 4 * (MS k : ℝ) := by
      have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (MS k))
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at hth
      have hEq : (Finset.Icc 1 (MS k)).filter Nat.Prime = (Finset.Icc 0 (MS k)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨Nat.zero_le _, h2⟩, hp⟩
        · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
      rw [hEq]; exact hth
    have hlog4 : Real.log 4 ≤ 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_two_lt_d9]
    have hpsi_le : ∑ a ∈ Finset.Icc 1 (MS k), ArithmeticFunction.vonMangoldt a ≤ 2 * (MS k : ℝ) := by
      have hsplit : ∑ a ∈ Finset.Icc 1 (MS k), ArithmeticFunction.vonMangoldt a =
          (∑ a ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, ArithmeticFunction.vonMangoldt a) +
          (∑ a ∈ (Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime), ArithmeticFunction.vonMangoldt a) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hpr_part : ∑ a ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, ArithmeticFunction.vonMangoldt a ≤ (3 / 2) * (MS k : ℝ) := by
        have hEq : ∑ a ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, ArithmeticFunction.vonMangoldt a =
            ∑ p ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
        rw [hEq]; nlinarith [htheta_M, hlog4, Nat.cast_nonneg (α := ℝ) (MS k)]
      have hpow_part : ∑ a ∈ (Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime), ArithmeticFunction.vonMangoldt a ≤
          (1 / 2) * (MS k : ℝ) := by
        have hsub : ((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower ⊆
            (Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime) := Finset.filter_subset _ _
        have hzero : ∀ a ∈ (Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime),
            a ∉ ((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower →
            ArithmeticFunction.vonMangoldt a = 0 := by
          intro a ha hnot
          rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
          rintro ⟨p, e, hp, he, rfl⟩
          have hpp : p.Prime := Nat.prime_iff.mpr hp
          have he2 : 2 ≤ e := by
            by_contra hlt; have : e = 1 := by omega
            rw [this, pow_one] at ha; exact (Finset.mem_filter.mp ha).2 hpp
          exact hnot (Finset.mem_filter.mpr ⟨ha, ⟨p, e, hpp, he2, rfl⟩⟩)
        rw [← Finset.sum_subset hsub hzero]
        have hterm_le : ∀ a ∈ ((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower,
            ArithmeticFunction.vonMangoldt a ≤ Real.log (MS k : ℝ) := by
          intro a ha
          have haM : a ≤ MS k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1) (by exact_mod_cast haM))
        have hcard_le : (((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower).card ≤
            2 ^ (10 * k) * (20 * k) := by
          refine (Finset.card_le_card fun a ha => ?_).trans (card_proper_prime_powers_le (by omega))
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
        have hlogM : Real.log (MS k : ℝ) ≤ 20 * (k : ℝ) := by
          unfold MS; rw [Nat.cast_pow, Real.log_pow]; push_cast
          nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) k]
        have hbig : (2 ^ (10 * k) * (20 * k) : ℝ) * (20 * (k : ℝ)) ≤ (1 / 2) * (MS k : ℝ) := by
          have hnat : 2 * (2 ^ (10 * k) * (20 * k) * (20 * k)) ≤ MS k := by
            have hstep : ∀ t : ℕ, 20 ≤ t → 800 * t ^ 2 ≤ 2 ^ (10 * t) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => norm_num
              | succ s hs ih =>
                  rw [show 10 * (s + 1) = 10 * s + 10 by omega, pow_add]
                  have : 2 ^ 10 = 1024 := by norm_num
                  nlinarith
            have h1 := hstep k hk
            have hMfac : MS k = 2 ^ (10 * k) * 2 ^ (10 * k) := by
              unfold MS; rw [← pow_add, show 10 * k + 10 * k = 20 * k by omega]
            rw [hMfac]
            calc 2 * (2 ^ (10 * k) * (20 * k) * (20 * k)) = 800 * k ^ 2 * 2 ^ (10 * k) := by ring
              _ ≤ 2 ^ (10 * k) * 2 ^ (10 * k) := Nat.mul_le_mul_right _ h1
          have hcast : ((2 * (2 ^ (10 * k) * (20 * k) * (20 * k)) : ℕ) : ℝ) ≤ (MS k : ℝ) := by exact_mod_cast hnat
          push_cast at hcast; linarith
        calc ∑ a ∈ ((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower, ArithmeticFunction.vonMangoldt a
            ≤ ∑ _ ∈ ((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower, Real.log (MS k : ℝ) :=
              Finset.sum_le_sum hterm_le
          _ = (((((Finset.Icc 1 (MS k)).filter (fun a => ¬ a.Prime)).filter isProperPrimePower).card : ℕ) : ℝ) * Real.log (MS k : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 ^ (10 * k) * (20 * k) : ℕ) : ℝ) * (20 * (k : ℝ)) :=
              mul_le_mul (by exact_mod_cast hcard_le) hlogM (Real.log_nonneg (by exact_mod_cast (show 1 ≤ MS k by omega))) (by positivity)
          _ ≤ (1 / 2) * (MS k : ℝ) := by push_cast; exact hbig
      linarith
    have hSplus_log : ∑ a ∈ Splus k, Real.log (a : ℝ) ≤ 2 * (MS k : ℝ) := by
      have h1 : ∑ a ∈ Splus k, Real.log (a : ℝ) ≤ ∑ p ∈ Sminus k, Real.log (p : ℝ) := by
        unfold Splus Sminus
        rw [Finset.sum_biUnion (hSplus_disj hk), Finset.sum_biUnion (hSminus_disj hk)]
        refine Finset.sum_le_sum fun r hr => ?_
        have hrK := Finset.mem_range.mp hr
        calc ∑ a ∈ SplusBlk k r, Real.log (a : ℝ)
            ≤ ∑ _ ∈ SplusBlk k r, Real.log ((aBlk k r + 4 * BS k : ℕ) : ℝ) :=
              Finset.sum_le_sum fun a ha => by
                have hm := hSplus_sub hk hrK ha; simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hm
                exact Real.log_le_log (by exact_mod_cast (by have := (hblk_bounds hk hrK).1; omega : 0 < a)) (by exact_mod_cast hm.1.2)
          _ = ((SminusBlk k r).card : ℝ) * Real.log ((aBlk k r + 4 * BS k : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hSplus_card hk hrK]
          _ = ∑ _ ∈ SminusBlk k r, Real.log ((aBlk k r + 4 * BS k : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ SminusBlk k r, Real.log (p : ℝ) :=
              Finset.sum_le_sum fun p hp => by
                simp only [SminusBlk, T123, Finset.mem_filter, Finset.mem_Ioc] at hp
                exact Real.log_le_log (by exact_mod_cast (by have := (hblk_bounds hk hrK).1; omega : 0 < aBlk k r + 4 * BS k))
                  (by exact_mod_cast hp.1.1.le)
      have h2 : ∑ p ∈ Sminus k, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 (MS k)).filter Nat.Prime, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => by have hi := hSminus_in hk hp; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2.1⟩, hi.2.2⟩)
          (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
      nlinarith [h1, h2, htheta_M, hlog4, Nat.cast_nonneg (α := ℝ) (MS k)]
    linarith
  have hsum_L_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 y, LP (PS k) a := Finset.sum_nonneg fun a _ => hLP_nn k a
  have hEP_eq : EP k y = (∑ a ∈ Finset.Icc 1 y, LP (PS k) a) - (y : ℝ) := by
    unfold EP; rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hyM : (y : ℝ) ≤ (MS k : ℝ) := by exact_mod_cast hy.2
  rw [hEP_eq, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) y]

private lemma hLP_clean_zero {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r ∈ cleanBlocks k)
    {a : ℕ} (ha : a ∈ T123 k r) : LP (PS k) a = 0 := by
  have hY2 := hY2_gt hk
  have hrK := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hcl := (Finset.mem_filter.mp hr).2
  have hb := hblk_bounds hk hrK
  have ha_bounds := Finset.mem_Ioc.mp ha
  have ha_not_Splus : a ∉ Splus k := by
    intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨r', hr', har'⟩
    have hr'K := Finset.mem_range.mp hr'
    have hm := hSplus_sub hk hr'K har'
    simp only [Finset.mem_filter, T0, Finset.mem_Ioc] at hm
    by_cases heq : r' = r
    · subst heq; omega
    · have hd := hU_disj hk hr' (Finset.mem_filter.mp hr).1 heq
      have hb' := hblk_bounds hk hr'K
      have hL : LS k = 13 * BS k := rfl
      have h1 : a ∈ Finset.Icc (aBlk k r' + 1) (bBlk k r') := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h2 : a ∈ Finset.Icc (aBlk k r + 1) (bBlk k r) := Finset.mem_Icc.mpr ⟨by omega, ha_bounds.2⟩
      exact Finset.disjoint_left.mp hd h1 h2
  have hPa_false : PS k a = false := by
    unfold PS
    have haM : a ≤ MS k := by omega
    by_cases hap : a.Prime
    · have haSm : a ∈ Sminus k := Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrK, Finset.mem_filter.mpr ⟨ha, hap⟩⟩
      simp [haM, hap, haSm, ha_not_Splus]
    · simp [haM, hap, ha_not_Splus]
  unfold LP
  apply Finset.sum_eq_zero; intro p hp
  simp only [Finset.mem_Icc] at hp
  split_ifs with hcond
  · rcases Finset.card_pos.mp hcond.2 with ⟨e, he⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at he
    rcases eq_or_lt_of_le he.1.1 with rfl | he2
    · rw [pow_one] at he; rw [he.2, hPa_false] at hcond; exact absurd hcond.1 Bool.false_ne_true
    · have hpY : p ≤ YS k := by
        by_contra hgt; push Not at hgt
        have : (YS k + 1) ^ 2 ≤ p ^ e :=
          (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) he2)
        omega
      have hPp := hcond.1; rw [hPY hk hpY] at hPp
      exact absurd ⟨p, e, of_decide_eq_true hPp, he2, he.2⟩ (hcl a ha)
  · rfl

private lemma hEP_drop {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r ∈ cleanBlocks k)
    {y1 y3 : ℕ} (hy1 : aBlk k r + 4 * BS k < y1) (hy13 : y1 ≤ y3) (hy3 : y3 ≤ bBlk k r) :
    EP k y1 - EP k y3 = ((y3 - y1 : ℕ) : ℝ) := by
  have hsplit : Finset.Icc 1 y3 = Finset.Icc 1 y1 ∪ Finset.Ioc y1 y3 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 y1) (Finset.Ioc y1 y3) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  unfold EP
  rw [hsplit, Finset.sum_union hdisj]
  have hIoc : ∑ a ∈ Finset.Ioc y1 y3, (LP (PS k) a - 1) = -((y3 - y1 : ℕ) : ℝ) := by
    have hterm : ∀ a ∈ Finset.Ioc y1 y3, LP (PS k) a - 1 = (-1 : ℝ) := fun a ha => by
      have haT : a ∈ T123 k r := Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp ha).1; omega, (Finset.mem_Ioc.mp ha).2.trans hy3⟩
      rw [hLP_clean_zero hk hr haT]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
  rw [hIoc]; ring

/-! ### Part 10: Clean-block prime count lower bound and SF gap -/

private lemma hclean_primes {k : ℕ} (hk : 20 ≤ k) :
    MS k ≤ 100 * k * ∑ r ∈ cleanBlocks k, mBlk k r := by
  have hYge := hY_ge hk
  have hYlt := hY_lt_M hk
  have hBge := hB_ge hk
  have hLlt := hL_lt_Y hk
  have htot_primes : MS k ≤ 2 * (20 * k + 1) * ((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).card :=
    card_primes_Ioc_M_two_M hk
  let allUnion := (Finset.range (KS k)).biUnion (IBlk k)
  let uncleanBlocks := (Finset.range (KS k)).filter (fun r => ¬ isClean k r)
  have hsub : (Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime ⊆
      ((cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime)) ∪
      (uncleanBlocks.biUnion (IBlk k)) ∪
      ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion) := by
    intro p hp
    have hpIoc := (Finset.mem_filter.mp hp).1
    have hppr := (Finset.mem_filter.mp hp).2
    by_cases hall : p ∈ allUnion
    · rcases Finset.mem_biUnion.mp hall with ⟨r, hr, hpr⟩
      by_cases hcl : isClean k r
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hcl⟩, Finset.mem_filter.mpr ⟨hpr, hppr⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hcl⟩, hpr⟩))
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpIoc, hall⟩)
  have hcard_le : ((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).card ≤
      (∑ r ∈ cleanBlocks k, mBlk k r) + uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card := by
    have hu1 := Finset.card_union_le
      (((cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime)) ∪ (uncleanBlocks.biUnion (IBlk k)))
      ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion)
    have hu2 := Finset.card_union_le
      ((cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime))
      (uncleanBlocks.biUnion (IBlk k))
    have h0 := Finset.card_le_card hsub
    have h1 : ((cleanBlocks k).biUnion (fun r => (IBlk k r).filter Nat.Prime)).card ≤ ∑ r ∈ cleanBlocks k, mBlk k r :=
      Finset.card_biUnion_le
    have h2 : (uncleanBlocks.biUnion (IBlk k)).card ≤ uncleanBlocks.card * LS k := by
      calc (uncleanBlocks.biUnion (IBlk k)).card ≤ ∑ r ∈ uncleanBlocks, (IBlk k r).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ uncleanBlocks, LS k := Finset.sum_congr rfl fun r hr => by
            have hb := hblk_bounds hk (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
            unfold IBlk; rw [Nat.card_Ico]; omega
        _ = uncleanBlocks.card * LS k := by rw [Finset.sum_const, smul_eq_mul]
    omega
  have hunclean_le : uncleanBlocks.card ≤ 2 ^ (10 * k) * (20 * k) := by
    have hex : ∀ r ∈ uncleanBlocks, ∃ a ∈ T123 k r, isProperPrimePower a := fun r hr => by
      have hnot := (Finset.mem_filter.mp hr).2
      dsimp only [isClean] at hnot; push Not at hnot; exact hnot
    let f_wit : ℕ → ℕ := fun r => if hr : r ∈ uncleanBlocks then Classical.choose (hex r hr) else 0
    have hf_spec : ∀ r ∈ uncleanBlocks, f_wit r ∈ T123 k r ∧ isProperPrimePower (f_wit r) := by
      intro r hr
      dsimp only [f_wit]
      split_ifs
      exact Classical.choose_spec (hex r hr)
    have hinj : Set.InjOn f_wit (uncleanBlocks : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      by_contra hne
      have hr1' : r1 ∈ uncleanBlocks := hr1
      have hr2' : r2 ∈ uncleanBlocks := hr2
      have hm1 := (hf_spec r1 hr1').1
      have hm2 := (hf_spec r2 hr2').1
      have hd := hU_disj hk (Finset.mem_filter.mp hr1').1 (Finset.mem_filter.mp hr2').1 hne
      have h1 : f_wit r1 ∈ Finset.Icc (aBlk k r1 + 1) (bBlk k r1) := by
        simp only [T123, Finset.mem_Ioc] at hm1; exact Finset.mem_Icc.mpr ⟨by omega, hm1.2⟩
      have h2 : f_wit r1 ∈ Finset.Icc (aBlk k r2 + 1) (bBlk k r2) := by
        rw [heq]; simp only [T123, Finset.mem_Ioc] at hm2; exact Finset.mem_Icc.mpr ⟨by omega, hm2.2⟩
      exact Finset.disjoint_left.mp hd h1 h2
    have hmaps : Set.MapsTo f_wit (uncleanBlocks : Set ℕ) (((Finset.Icc 1 (MS k)).filter isProperPrimePower) : Set ℕ) := by
      intro r hr
      have hr' : r ∈ uncleanBlocks := hr
      have hsp := hf_spec r hr'
      have hb := hblk_bounds hk (Finset.mem_range.mp (Finset.mem_filter.mp hr').1)
      have hm := Finset.mem_Ioc.mp hsp.1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hsp.2⟩
    exact (Finset.card_le_card_of_injOn f_wit hmaps hinj).trans (card_proper_prime_powers_le (by omega))
  have hout_le : ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card ≤ YS k + LS k + 1 := by
    have hall_card : allUnion.card = KS k * LS k := by
      dsimp only [allUnion]
      rw [Finset.card_biUnion]
      · have hconst : ∑ r ∈ Finset.range (KS k), (IBlk k r).card = ∑ _ ∈ Finset.range (KS k), LS k :=
          Finset.sum_congr rfl fun r hr => by
            have hb := hblk_bounds hk (Finset.mem_range.mp hr)
            unfold IBlk; rw [Nat.card_Ico]; omega
        rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
      · intro r1 hr1 r2 hr2 hne
        have hd := hI_disj hk hr1 hr2 hne
        exact hd.mono
          (fun z hz => by simp only [IBlk, Finset.mem_Ico] at hz; exact Finset.mem_Icc.mpr ⟨hz.1, by omega⟩)
          (fun z hz => by simp only [IBlk, Finset.mem_Ico] at hz; exact Finset.mem_Icc.mpr ⟨hz.1, by omega⟩)
    have hall_sub : allUnion ⊆ Finset.Ioc (MS k) (2 * MS k) := fun z hz => by
      rcases Finset.mem_biUnion.mp hz with ⟨r, hr, hzr⟩
      exact hI_sub_Ioc hk (Finset.mem_range.mp hr) hzr
    rw [Finset.card_sdiff_of_subset hall_sub, hall_card, Nat.card_Ioc]
    have hKL : MS k - 1 - YS k - LS k < KS k * LS k := by
      have hdm := Nat.div_add_mod (MS k - 1 - YS k) (LS k)
      have hcomm : KS k * LS k = LS k * ((MS k - 1 - YS k) / LS k) := by unfold KS; ring
      have hLpos : 0 < LS k := by unfold LS; omega
      have hmod : (MS k - 1 - YS k) % LS k < LS k := Nat.mod_lt _ hLpos
      omega
    omega
  have herr_small : 100 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card) ≤ MS k / 2 := by
    have h1 : uncleanBlocks.card * LS k ≤ 260 * k * 2 ^ (12 * k) := by
      calc uncleanBlocks.card * LS k ≤ (2 ^ (10 * k) * (20 * k)) * (13 * 2 ^ (2 * k)) :=
            Nat.mul_le_mul_right (LS k) hunclean_le
        _ = 260 * k * (2 ^ (10 * k) * 2 ^ (2 * k)) := by ring
        _ = 260 * k * 2 ^ (12 * k) := by rw [← pow_add, show 10 * k + 2 * k = 12 * k by omega]
    have h2 : ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card ≤ 2 * 2 ^ (19 * k) := by
      have : YS k = 2 ^ (19 * k) := rfl
      omega
    have h3 : 260 * k * 2 ^ (12 * k) ≤ 2 ^ (19 * k) := by
      have hstep : ∀ t : ℕ, 20 ≤ t → 260 * t ≤ 2 ^ (7 * t) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => norm_num
        | succ s hs ih =>
            rw [show 7 * (s + 1) = 7 * s + 7 by omega, pow_add]
            have : 2 ^ 7 = 128 := by norm_num
            omega
      calc 260 * k * 2 ^ (12 * k) ≤ 2 ^ (7 * k) * 2 ^ (12 * k) := Nat.mul_le_mul_right _ (hstep k hk)
        _ = 2 ^ (19 * k) := by rw [← pow_add, show 7 * k + 12 * k = 19 * k by omega]
    have h4 : 600 * k ≤ 2 ^ k := by
      have hstep : ∀ t : ℕ, 20 ≤ t → 600 * t ≤ 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => norm_num
        | succ s hs ih => rw [pow_succ]; omega
      exact hstep k hk
    have hM_eq : MS k = 2 ^ k * 2 ^ (19 * k) := by
      unfold MS; rw [← pow_add, show k + 19 * k = 20 * k by omega]
    have hcomb : 2 * (100 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card)) ≤ MS k := by
      calc 2 * (100 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card))
          ≤ 2 * (100 * k * (2 ^ (19 * k) + 2 * 2 ^ (19 * k))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (100 * k) (Nat.add_le_add (h1.trans h3) h2))
        _ = 600 * k * 2 ^ (19 * k) := by ring
        _ ≤ 2 ^ k * 2 ^ (19 * k) := Nat.mul_le_mul_right _ h4
        _ = MS k := hM_eq.symm
    omega
  have hmul_le : MS k ≤ 2 * (20 * k + 1) * ((∑ r ∈ cleanBlocks k, mBlk k r) +
      (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card)) := by
    have hcard_le' : ((Finset.Ioc (MS k) (2 * MS k)).filter Nat.Prime).card ≤
        (∑ r ∈ cleanBlocks k, mBlk k r) + (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card) := by
      omega
    exact htot_primes.trans (Nat.mul_le_mul_left (2 * (20 * k + 1)) hcard_le')
  have h2k : 2 * (20 * k + 1) ≤ 50 * k := by omega
  have h50 : MS k ≤ 50 * k * (∑ r ∈ cleanBlocks k, mBlk k r) +
      50 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card) := by
    have h1 : 2 * (20 * k + 1) * ((∑ r ∈ cleanBlocks k, mBlk k r) +
        (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card)) ≤
        50 * k * ((∑ r ∈ cleanBlocks k, mBlk k r) +
        (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card)) :=
      Nat.mul_le_mul_right _ h2k
    linarith
  have h100A : 100 * k * (∑ r ∈ cleanBlocks k, mBlk k r) = 2 * (50 * k * (∑ r ∈ cleanBlocks k, mBlk k r)) := by ring
  have h100B : 100 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card) =
      2 * (50 * k * (uncleanBlocks.card * LS k + ((Finset.Ioc (MS k) (2 * MS k)) \ allUnion).card)) := by ring
  omega

private lemma hblk_SF_lb {k : ℕ} (hk : 20 ≤ k) {r : ℕ} (hr : r ∈ cleanBlocks k) :
    (50 * (k : ℝ) * (BS k : ℝ)) * (mBlk k r : ℝ) ≤
      (∑ n ∈ JplusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) -
      (∑ n ∈ JminusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) := by
  have hrK := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  have hb := hblk_bounds hk hrK
  have hm := hmBlk_le_4B hk hrK
  have hYge := hY_ge hk
  have hYlt := hY_lt_M hk
  have hL : LS k = 13 * BS k := rfl
  have hlogM_ge : 13 * (k : ℝ) ≤ Real.log (MS k : ℝ) := by
    unfold MS; rw [Nat.cast_pow, Real.log_pow]; push_cast
    nlinarith [Real.log_two_gt_d9, show (20 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hsum_p : (∑ n ∈ JplusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) =
      ∑ t ∈ Finset.range (mBlk k r),
        Real.log ((2 * MS k - (aBlk k r + 8 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 8 * BS k - t) := by
    apply Finset.sum_bij (fun n _ => n - (2 * MS k - (aBlk k r + 8 * BS k)))
    · intro n hn; simp only [JplusBlk, Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hbm eq; simp only [JplusBlk, Finset.mem_Ico] at ha hbm; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      refine ⟨2 * MS k - (aBlk k r + 8 * BS k) + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [JplusBlk, Finset.mem_Ico] at hn
      have h1 : 2 * MS k - (aBlk k r + 8 * BS k) + (n - (2 * MS k - (aBlk k r + 8 * BS k))) = n := by omega
      have h2 : aBlk k r + 8 * BS k - (n - (2 * MS k - (aBlk k r + 8 * BS k))) = 2 * MS k - n := by omega
      rw [h1, h2]
  have hsum_m : (∑ n ∈ JminusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) =
      ∑ t ∈ Finset.range (mBlk k r),
        Real.log ((2 * MS k - (aBlk k r + 13 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 13 * BS k - t) := by
    apply Finset.sum_bij (fun n _ => n - (2 * MS k - (aBlk k r + 13 * BS k)))
    · intro n hn; simp only [JminusBlk, Finset.mem_Ico] at hn; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hbm eq; simp only [JminusBlk, Finset.mem_Ico] at ha hbm; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      refine ⟨2 * MS k - (aBlk k r + 13 * BS k) + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      simp only [JminusBlk, Finset.mem_Ico] at hn
      have h1 : 2 * MS k - (aBlk k r + 13 * BS k) + (n - (2 * MS k - (aBlk k r + 13 * BS k))) = n := by omega
      have h2 : aBlk k r + 13 * BS k - (n - (2 * MS k - (aBlk k r + 13 * BS k))) = 2 * MS k - n := by omega
      rw [h1, h2]
  rw [hsum_p, hsum_m, ← Finset.sum_sub_distrib]
  have hterm_lb : ∀ t ∈ Finset.range (mBlk k r),
      50 * (k : ℝ) * (BS k : ℝ) ≤
        Real.log ((2 * MS k - (aBlk k r + 8 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 8 * BS k - t) -
        Real.log ((2 * MS k - (aBlk k r + 13 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 13 * BS k - t) := by
    intro t ht
    have htm : t < mBlk k r := Finset.mem_range.mp ht
    set np : ℕ := 2 * MS k - (aBlk k r + 8 * BS k) + t
    set nm : ℕ := 2 * MS k - (aBlk k r + 13 * BS k) + t
    set yp : ℕ := aBlk k r + 8 * BS k - t
    set ym : ℕ := aBlk k r + 13 * BS k - t
    have hM_le_nm : MS k ≤ nm := by dsimp only [nm]; omega
    have hnm_le_np : nm ≤ np := by dsimp only [nm, np]; omega
    have hdiff_n : np - nm = 5 * BS k := by dsimp only [nm, np]; omega
    have hdrop : EP k yp - EP k ym = ((5 * BS k : ℕ) : ℝ) := by
      have := hEP_drop hk hr (y1 := yp) (y3 := ym) (by dsimp only [yp]; omega) (by dsimp only [yp, ym]; omega) (by dsimp only [ym]; omega)
      rw [show ym - yp = 5 * BS k by dsimp only [yp, ym]; omega] at this
      exact this
    have hlog_np_ge : Real.log (MS k : ℝ) ≤ Real.log (np : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < MS k by omega)) (by exact_mod_cast (hM_le_nm.trans hnm_le_np))
    have hlog_diff : 0 ≤ Real.log (np : ℝ) - Real.log (nm : ℝ) ∧
        Real.log (np : ℝ) - Real.log (nm : ℝ) ≤ ((5 * BS k : ℕ) : ℝ) / (MS k : ℝ) := by
      refine ⟨sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < nm)) (by exact_mod_cast hnm_le_np)), ?_⟩
      have h1 := log_diff_le_div (a := nm) (b := np) (by omega) hnm_le_np
      rw [hdiff_n] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < MS k by omega)) (by exact_mod_cast hM_le_nm))
    have hEP_ym : |EP k ym| ≤ 4 * (MS k : ℝ) :=
      hEP_bd hk (Finset.mem_Icc.mpr ⟨by dsimp only [ym]; omega, by dsimp only [ym]; omega⟩)
    have hprod_err : |(Real.log (np : ℝ) - Real.log (nm : ℝ)) * EP k ym| ≤ 20 * (BS k : ℝ) := by
      rw [abs_mul, abs_of_nonneg hlog_diff.1]
      have hMpos : (0 : ℝ) < (MS k : ℝ) := by exact_mod_cast (show 0 < MS k by omega)
      calc (Real.log (np : ℝ) - Real.log (nm : ℝ)) * |EP k ym|
          ≤ (((5 * BS k : ℕ) : ℝ) / (MS k : ℝ)) * (4 * (MS k : ℝ)) :=
            mul_le_mul hlog_diff.2 hEP_ym (abs_nonneg _) (by positivity)
        _ = 20 * (BS k : ℝ) := by push_cast; field_simp [hMpos.ne']; ring
    have hid : Real.log (np : ℝ) * EP k yp - Real.log (nm : ℝ) * EP k ym =
        Real.log (np : ℝ) * (EP k yp - EP k ym) + (Real.log (np : ℝ) - Real.log (nm : ℝ)) * EP k ym := by ring
    rw [hid, hdrop]
    have herr_lo : -(20 * (BS k : ℝ)) ≤ (Real.log (np : ℝ) - Real.log (nm : ℝ)) * EP k ym := (abs_le.mp hprod_err).1
    have hmain_lo : 5 * (BS k : ℝ) * (13 * (k : ℝ)) ≤ Real.log (np : ℝ) * ((5 * BS k : ℕ) : ℝ) := by
      push_cast; nlinarith only [hlog_np_ge, hlogM_ge, Nat.cast_nonneg (α := ℝ) (BS k)]
    have hkR : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [herr_lo, hmain_lo, hkR, Nat.cast_nonneg (α := ℝ) (BS k)]
  calc (50 * (k : ℝ) * (BS k : ℝ)) * (mBlk k r : ℝ)
      = ∑ _ ∈ Finset.range (mBlk k r), 50 * (k : ℝ) * (BS k : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ Finset.range (mBlk k r),
        (Real.log ((2 * MS k - (aBlk k r + 8 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 8 * BS k - t) -
         Real.log ((2 * MS k - (aBlk k r + 13 * BS k) + t : ℕ) : ℝ) * EP k (aBlk k r + 13 * BS k - t)) :=
        Finset.sum_le_sum hterm_lb

private lemma hS_diff {k : ℕ} (hk : 20 ≤ k) :
    ((2 ^ (22 * k) : ℕ) : ℝ) ≤ SF (LP (Qplus k)) (2 * MS k) - SF (LP (Qminus k)) (2 * MS k) := by
  have h1 := SF_step (PS k) (Qplus k) (fun n hn => by unfold Qplus; simp [hn]) (hPmax k)
  have h2 := SF_step (PS k) (Qminus k) (fun n hn => by unfold Qminus; simp [hn]) (hPmax k)
  rw [hQplus_J hk] at h1
  rw [hQminus_J hk] at h2
  have hdiff : SF (LP (Qplus k)) (2 * MS k) - SF (LP (Qminus k)) (2 * MS k) =
      2 * ((∑ n ∈ Jplus k, Real.log (n : ℝ) * EP k (2 * MS k - n)) -
           (∑ n ∈ Jminus k, Real.log (n : ℝ) * EP k (2 * MS k - n))) := by
    unfold EP; linarith
  rw [hdiff]
  have hdisj_p : Disjoint (outsidePrimes k) ((cleanBlocks k).biUnion (JplusBlk k)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_biUnion.mp hz2 with ⟨r, hr, hzr⟩
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_biUnion.mpr ⟨r, hr, hJp_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hzr⟩)
  have hdisj_m : Disjoint (outsidePrimes k) ((cleanBlocks k).biUnion (JminusBlk k)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_biUnion.mp hz2 with ⟨r, hr, hzr⟩
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_biUnion.mpr ⟨r, hr, hJm_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) hzr⟩)
  have hJp_disj : Set.PairwiseDisjoint (cleanBlocks k : Set ℕ) (JplusBlk k) := fun r1 hr1 r2 hr2 hne =>
    (hI_disj hk (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 hne).mono
      (fun z hz => by have h := hJp_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1) hz; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
      (fun z hz => by have h := hJp_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1) hz; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
  have hJm_disj : Set.PairwiseDisjoint (cleanBlocks k : Set ℕ) (JminusBlk k) := fun r1 hr1 r2 hr2 hne =>
    (hI_disj hk (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 hne).mono
      (fun z hz => by have h := hJm_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1) hz; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
      (fun z hz => by have h := hJm_sub_I hk (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1) hz; simp only [IBlk, Finset.mem_Ico] at h; exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩)
  unfold Jplus Jminus
  rw [Finset.sum_union hdisj_p, Finset.sum_union hdisj_m,
    Finset.sum_biUnion hJp_disj, Finset.sum_biUnion hJm_disj]
  have hcancel : ((∑ n ∈ outsidePrimes k, Real.log (n : ℝ) * EP k (2 * MS k - n)) +
        ∑ r ∈ cleanBlocks k, ∑ n ∈ JplusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) -
      ((∑ n ∈ outsidePrimes k, Real.log (n : ℝ) * EP k (2 * MS k - n)) +
        ∑ r ∈ cleanBlocks k, ∑ n ∈ JminusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) =
      ∑ r ∈ cleanBlocks k, ((∑ n ∈ JplusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) -
        (∑ n ∈ JminusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hcancel]
  have hsum_lb : 2 * (50 * (k : ℝ) * (BS k : ℝ) * ((∑ r ∈ cleanBlocks k, mBlk k r : ℕ) : ℝ)) ≤
      2 * ∑ r ∈ cleanBlocks k, ((∑ n ∈ JplusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n)) -
        (∑ n ∈ JminusBlk k r, Real.log (n : ℝ) * EP k (2 * MS k - n))) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hblk_SF_lb hk hr
  refine le_trans ?_ hsum_lb
  have hcleanR : (MS k : ℝ) ≤ 100 * (k : ℝ) * ((∑ r ∈ cleanBlocks k, mBlk k r : ℕ) : ℝ) := by
    exact_mod_cast hclean_primes hk
  have h22 : ((2 ^ (22 * k) : ℕ) : ℝ) = (MS k : ℝ) * (BS k : ℝ) := by
    have : 2 ^ (22 * k) = MS k * BS k := by
      unfold MS BS; rw [← pow_add, show 20 * k + 2 * k = 22 * k by omega]
    exact_mod_cast this
  rw [h22]
  nlinarith [Nat.cast_nonneg (α := ℝ) (BS k)]

private lemma hR_of_S {k : ℕ} (hk : 20 ≤ k) (j : ℕ) (hjk : k = j + 20) (Q : ℕ → Bool)
    (hSQ : ((2 ^ (22 * k) : ℕ) : ℝ) / 2 ≤
      |SF (LP Q) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)|) :
    (j : ℝ) < RP Q (2 ^ mS k) := by
  have hYge := hY_ge hk
  have hYlt := hY_lt_M hk
  unfold RP
  rw [h2m k]
  have h2M_pos : (0 : ℝ) < ((2 * MS k : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * MS k by omega)
  have hlog_pos : 0 < Real.log ((2 * MS k : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 2 * MS k by omega))
  have hden_pos : 0 < ((2 * MS k : ℕ) : ℝ) * Real.log ((2 * MS k : ℕ) : ℝ) ^ 2 := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hlog_le : Real.log ((2 * MS k : ℕ) : ℝ) ≤ 21 * (k : ℝ) := by
    rw [← h2m k, Nat.cast_pow, Real.log_pow]; unfold mS; push_cast
    nlinarith only [Real.log_two_lt_d9, show (20 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  have hlog_sq : Real.log ((2 * MS k : ℕ) : ℝ) ^ 2 ≤ 441 * (k : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hlog_pos.le hlog_le 2
    linarith only [this, show (21 * (k : ℝ)) ^ 2 = 441 * (k : ℝ) ^ 2 by ring]
  have h22_eq : ((2 ^ (22 * k) : ℕ) : ℝ) = ((2 * MS k : ℕ) : ℝ) * (((4 ^ k : ℕ) : ℝ) / 2) := by
    have hnat : 2 * 2 ^ (22 * k) = 2 * MS k * 4 ^ k := by
      unfold MS
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      calc 2 * 2 ^ (22 * k) = 2 * (2 ^ (20 * k) * 2 ^ (2 * k)) := by rw [← pow_add, show 20 * k + 2 * k = 22 * k by omega]
        _ = 2 * 2 ^ (20 * k) * 2 ^ (2 * k) := by ring
    have hcast : ((2 * 2 ^ (22 * k) : ℕ) : ℝ) = ((2 * MS k * 4 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul] at hcast
    rw [Nat.cast_mul]
    push_cast at hcast ⊢
    linarith only [hcast]
  have hexp : (j : ℝ) * (441 * (k : ℝ) ^ 2) < ((4 ^ k : ℕ) : ℝ) / 4 := by
    have h := exp_beats_quad j
    dsimp only at h
    rw [hjk]
    linarith only [h]
  have hstep1 : (j : ℝ) * (((2 * MS k : ℕ) : ℝ) * Real.log ((2 * MS k : ℕ) : ℝ) ^ 2) ≤
      ((2 * MS k : ℕ) : ℝ) * ((j : ℝ) * (441 * (k : ℝ) ^ 2)) := by
    have hmul : (j : ℝ) * (Real.log ((2 * MS k : ℕ) : ℝ) ^ 2) ≤ (j : ℝ) * (441 * (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg j)
    nlinarith only [hmul, h2M_pos]
  have hstep2 : ((2 * MS k : ℕ) : ℝ) * ((j : ℝ) * (441 * (k : ℝ) ^ 2)) < ((2 ^ (22 * k) : ℕ) : ℝ) / 2 := by
    rw [h22_eq]
    nlinarith only [hexp, h2M_pos]
  exact (hstep1.trans_lt hstep2).trans_le hSQ

private lemma exists_large_R_at_scale_aux (j k : ℕ) (hjk : k = j + 20) :
    ∃ (m : ℕ) (P : ℕ → Bool), j + 2 ≤ m ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ (2 : ℝ) ^ m → |AP P x - x| ≤ (100 : ℝ) * x ^ ((1 / 5 : ℚ) : ℝ)) ∧
      (j : ℝ) < RP P (2 ^ m) := by
  have hk : 20 ≤ k := by omega
  have hA_plus : ∀ x : ℝ, 1 ≤ x → x ≤ (2 : ℝ) ^ mS k → |AP (Qplus k) x - x| ≤ (100 : ℝ) * x ^ ((1 / 5 : ℚ) : ℝ) :=
    fun x hx1 hxm => hA_bound hk (Jplus k) (JplusBlk k) (Qplus k) rfl
      (fun r hr => ⟨hJp_sub_I hk hr, by unfold JplusBlk; rw [Nat.card_Ico]; omega⟩) (fun _ => rfl) x hx1 hxm
  have hA_minus : ∀ x : ℝ, 1 ≤ x → x ≤ (2 : ℝ) ^ mS k → |AP (Qminus k) x - x| ≤ (100 : ℝ) * x ^ ((1 / 5 : ℚ) : ℝ) :=
    fun x hx1 hxm => hA_bound hk (Jminus k) (JminusBlk k) (Qminus k) rfl
      (fun r hr => ⟨hJm_sub_I hk hr, by unfold JminusBlk; rw [Nat.card_Ico]; omega⟩) (fun _ => rfl) x hx1 hxm
  have hdiff := hS_diff hk
  have htri : SF (LP (Qplus k)) (2 * MS k) - SF (LP (Qminus k)) (2 * MS k) ≤
      |SF (LP (Qplus k)) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)| +
      |SF (LP (Qminus k)) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)| := by
    have h1 : SF (LP (Qplus k)) (2 * MS k) - SF (LP (Qminus k)) (2 * MS k) =
        (SF (LP (Qplus k)) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)) -
        (SF (LP (Qminus k)) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)) := by ring
    rw [h1]; exact (le_abs_self _).trans (abs_sub _ _)
  by_cases h : ((2 ^ (22 * k) : ℕ) : ℝ) / 2 ≤
      |SF (LP (Qplus k)) (2 * MS k) - SF (fun n => ArithmeticFunction.vonMangoldt n) (2 * MS k)|
  · exact ⟨mS k, Qplus k, by unfold mS; omega, hA_plus, hR_of_S hk j hjk (Qplus k) h⟩
  · exact ⟨mS k, Qminus k, by unfold mS; omega, hA_minus, hR_of_S hk j hjk (Qminus k) (by linarith only [hdiff, htri, h])⟩

private lemma exists_large_R_at_scale (j : ℕ) :
    ∃ (m : ℕ) (P : ℕ → Bool), j + 2 ≤ m ∧
      (∀ x : ℝ, 1 ≤ x → x ≤ (2 : ℝ) ^ m → |AP P x - x| ≤ (100 : ℝ) * x ^ ((1 / 5 : ℚ) : ℝ)) ∧
      (j : ℝ) < RP P (2 ^ m) :=
  exists_large_R_at_scale_aux j (j + 20) rfl

end SB5Proof

theorem Conjectures.TriangleLogSaving.SB5 : (let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let R : (ℕ → Bool) → ℕ → ℝ := fun P N =>
  |S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N| / ((N:ℝ)*Real.log N^2)
∃ (θ : ℚ) (C : ℕ), 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧
∀ j : ℕ, ∃ (m : ℕ) (P : ℕ → Bool), j+2 ≤ m ∧
  (∀ x : ℝ, 1 ≤ x → x ≤ (2:ℝ)^m → |A P x-x| ≤ (C:ℝ)*x^(θ:ℝ)) ∧
  (j:ℝ) < R P (2^m)) := by
  exact ⟨1 / 5, 100, by norm_num, by norm_num, by norm_num, SB5Proof.exists_large_R_at_scale⟩
