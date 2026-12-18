import Conjectures.ArxivProblems.BayesSecurity.GroupQuotas

/- Adapted for Goldbach from Open Math Agents PR 167944 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidGrouping

section
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A : Type*} {G : ℕ}
abbrev IntervalGroup (D : J → QuotePartition G) := (j : J) × Fin (D j).groups
def intervalLayout (real : A ↪ (I × J × Quote G)) (D : J → QuotePartition G) :
    Layout I J G A (IntervalGroup D) where
  real := real
  representative := ⟨fun h => (h.1, (D h.1).representative h.2), by
    rintro ⟨j,h⟩ ⟨l,k⟩ he
    obtain e : j = l := congrArg Prod.fst he
    subst l
    exact congrArg (Sigma.mk j) ((D j).representative_injective (congrArg Prod.snd he))⟩
  size h := (D h.1).size h.2
/-- The analytic regrouping enumerates elementary gaps in descending rank
inside each of the consecutive intervals. The executable layout stores
only `representative` and `size`. -/
noncomputable def intervalGroups (D : J → QuotePartition G) :
    Grouping.Partition (J × Fin G) (IntervalGroup D) where
  size h := (D h.1).size h.2
  enumerate :=
    { toFun := fun jk =>
        let t := (D jk.1).equivalence.symm jk.2
        ⟨⟨jk.1,t.1⟩,t.2⟩
      invFun := fun p => (p.1.1, (D p.1.1).gapAt ⟨p.1.2, p.2⟩)
      left_inv := by
        rintro ⟨j,k⟩
        exact congrArg (Prod.mk j) ((D j).equivalence.apply_symm_apply k)
      right_inv := by
        rintro ⟨⟨j,h⟩,k⟩
        have he := (D j).equivalence.symm_apply_apply ⟨h,k⟩
        exact congrArg (fun a : (h : Fin (D j).groups) × Fin ((D j).size h) =>
          (⟨⟨j,a.1⟩,a.2⟩ : (u : IntervalGroup D) × Fin ((D u.1).size u.2))) he }
noncomputable def groupIndex (D : QuotePartition G) (k : Fin G) : Fin D.groups :=
  (D.equivalence.symm k).1
noncomputable def position (D : QuotePartition G) (k : Fin G) : ℕ :=
  (D.equivalence.symm k).2.val
theorem gap_in_group (D : QuotePartition G) (k : Fin G) :
    D.lo (groupIndex D k) ≤ k.val ∧ k.val < D.hi (groupIndex D k) := by
  have hb := D.gapAt_bounds (D.equivalence.symm k)
  have he : D.gapAt (D.equivalence.symm k) = k := D.equivalence.apply_symm_apply k
  rw [he] at hb
  exact hb
theorem representative_in_group (D : QuotePartition G) (h : Fin D.groups) :
    D.lo h ≤ (D.representative h).val ∧ (D.representative h).val < D.hi h :=
  D.gapAt_bounds ⟨h, ⟨0, Nat.sub_pos_of_lt (D.lo_lt_hi h)⟩⟩
theorem representative_lt_cut_iff (D : QuotePartition G) (k : Fin G)
    (q : Fin (D.groups+1)) :
    (D.representative (groupIndex D k)).val < D.cut q ↔ k.val < D.cut q := by
  have hk := gap_in_group D k
  have hr := representative_in_group D (groupIndex D k)
  rcases D.cut_outside_open (groupIndex D k) q with h | h <;> omega
theorem representative_strict (D : QuotePartition G) {k l : Fin G}
    (hne : groupIndex D k ≠ groupIndex D l) (h : k < l) :
    D.representative (groupIndex D k) < D.representative (groupIndex D l) := by
  have hk := gap_in_group D k
  have hl := gap_in_group D l
  have hrk := representative_in_group D (groupIndex D k)
  have hrl := representative_in_group D (groupIndex D l)
  rcases lt_or_gt_of_ne hne with horder | horder
  · exact hrk.2.trans_le ((D.separated horder).trans hrl.1)
  · have sep := D.separated horder
    exact False.elim (not_lt_of_ge (hk.1.trans' (sep.trans' hl.2.le)) h)
theorem position_strict (D : QuotePartition G) {k l : Fin G}
    (he : groupIndex D k = groupIndex D l) (h : k < l) : position D l < position D k := by
  have hk := congrArg Fin.val (D.equivalence.apply_symm_apply k)
  have hl := congrArg Fin.val (D.equivalence.apply_symm_apply l)
  change D.hi (groupIndex D k) - 1 - position D k = k.val at hk
  change D.hi (groupIndex D l) - 1 - position D l = l.val at hl
  rw [he] at hk
  change k.val < l.val at h
  omega
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.SparseRefinement
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A : Type*} {G : ℕ}
/-- A retained real quote is a boundary of its own site's partition.
This guarantees comparison with every individual gap gives the same
answer as comparison with that group's representative. -/
theorem interval_geometry (real : A ↪ (I × J × Quote G)) (D : J → QuotePartition G)
    (boundaries : ∀ a, ∃ i, (D (real a).2.1).cut i = (real a).2.2.val) :
    Geometry (intervalLayout real D) (intervalGroups D) where
  size_eq _ := rfl
  same_site _ := rfl
  quote_side := by
    rintro a ⟨j,k⟩ hs
    change (real a).2.1 = j at hs
    subst j
    obtain ⟨i,hi⟩ := boundaries a
    have he := representative_lt_cut_iff (D (real a).2.1) k i
    change (real a).2.2.val ≤ k.val ↔
      (real a).2.2.val ≤ ((D (real a).2.1).representative (groupIndex (D (real a).2.1) k)).val
    omega
  group_order := by
    rintro ⟨j,k⟩ ⟨j',l⟩ hs hn hl
    change j = j' at hs
    subst j'
    have hdiff : groupIndex (D j) k ≠ groupIndex (D j) l :=
      fun he => hn (congrArg (Sigma.mk j) he)
    exact representative_strict (D j) hdiff hl
  internal_order := by
    rintro ⟨j,k⟩ ⟨j',l⟩ he hl
    have hs : j = j' := congrArg Sigma.fst he
    subst j'
    have eq : groupIndex (D j) k = groupIndex (D j) l := by
      change Sigma.mk (β:=fun b => Fin (D b).groups) j (groupIndex (D j) k) = Sigma.mk j (groupIndex (D j) l) at he
      simpa using he
    exact position_strict (D j) eq.symm hl
end Kintali.ExactRecovery.Sparse
end

-- IntervalTable
section
namespace Extraction
open Arxiv.BayesGames Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
open BudgetPadding (left)
abbrev CellQuery := (ExIn × ℕ) × ℕ
def pairOf (v : CellQuery) : PairQuery := (v.1.1.1.1,v.1.2,v.2)
def matrix (buy sell : CellQuery × ℕ → Bool) (s : ExIn) : List (List (ℕ × ℕ)) :=
  let g := s.1.1.1
  (List.range g.numTypes).map fun i => (List.range g.numTargets).map fun j =>
    let cell := ((s,i),j)
    QuoteInterval.interval (fun z => buy (cell,z)) (fun z => sell (cell,z)) (eligibleLength (pairOf cell))
theorem matrixP {buy sell : CellQuery × ℕ → Bool} (hb : IsPolyTime buy) (hs : IsPolyTime sell) :
    IsPolyTime (matrix buy sell) := by
  have loc := isPolyTime_fst (α:=ExIn × ℕ) (β:=ℕ)
  have pairP : IsPolyTime pairOf := isPolyTime_pair (fstP (fstP (fstP loc))) (isPolyTime_pair (sndP loc) isPolyTime_snd)
  have boundsP := QuoteInterval.intervalP hb hs (isPolyTime_comp pairP eligibleLengthP)
  have gg := fstP (fstP (isPolyTime_fst (α:=In) (β:=ℚ × List ℚ)))
  exact isPolyTime_mapCtx (BudgetPadding.typeIds gg) (isPolyTime_mapCtx (BudgetPadding.targetIds (left gg)) boundsP)
theorem matrix_eq {buy sell : CellQuery × ℕ → Bool} (g : GameInput) (η : ℚ) (Q : Selection)
    (t : ℚ) (a : List ℚ) (valid : g.Valid) (tol : 0<η)
    {X : R (Fin g.numTypes) (Fin g.numTargets) (width g η) → ℚ}
    (v : View (model g) (fallback g valid.1) X)
    (hb : ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) z,
      buy ((((((g,η),Q),t,a),i.val),j.val),z)=v.buyer i j z)
    (hs : ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) z,
      sell ((((((g,η),Q),t,a),i.val),j.val),z)=v.site i j z) :
    matrix buy sell (((g,η),Q),t,a) = table v := by
  simp only [matrix,FlowMachine.range_map,table,bounds,pairOf,eligibleLength_eq g η valid tol,hb,hs]
end Extraction
end

-- ContactRecords
section
namespace Extraction
open QuotaMarket Kintali Kintali.QuotaSweep BigOperators
variable {z : Input} (h : Valid z) (t : ℚ) (a : List ℚ)
def spent (u : ℕ) := ∑ i : Edge z, if buyer z i=u then edgeVal a i else 0
def sold (v : ℕ) := ∑ i : Edge z, if site z i=v then edgeVal a i else 0
end Extraction
end

-- GroupedFields
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.BayesGames BigOperators
open ComplexityTheory PolyTimeLib
structure GroupedFields (bd : In → QuotaMarket.Input) (cov : ExIn → List ℚ)
    (buy sell : CellQuery × ℕ → Bool) : Prop where
  buildP : IsPolyTime bd
  coverageP : IsPolyTime cov
  buyerP : IsPolyTime buy
  siteP : IsPolyTime sell
  valid : ∀ g η, g.Valid → 0<η → ¬(model g).DirectCase → ∀ Q, QuotaMarket.Valid (bd ((g,η),Q))
  expand : ∀ g η (hg : g.Valid), 0<η → ¬(model g).DirectCase → ∀ Q t a,
    FlatContact (bd ((g,η),Q)) t a →
    let G := width g η
    let red := fallback g hg.1
    let σ := scale g η
    let arg : ExIn := (((g,η),Q),t,a)
    ∃ (u : ℚ) (X : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ),
      Stable (model g) Fin.val Fin.val red (selected Q) σ u X ∧
      (∑ j, (holdings X).physical (model g) σ j)=g.1 ∧
      cov arg = List.ofFn ((holdings X).physical (model g) σ) ∧
      ∀ i j (z : Fin G), Holdings.Eligible (model g) red i j z.castSucc →
        let bidRecord := QuotaSweep.bid (realBid i j z.castSucc)
        (buy (((arg,i.val),j.val),z.val)=true ↔ (market (model g) Fin.val Fin.val).Accepts X (.inl (.inl i)) bidRecord) ∧
        (sell (((arg,i.val),j.val),z.val)=true ↔ (market (model g) Fin.val Fin.val).Accepts X (.inr j) bidRecord)
theorem compiler_of_fields {bd cov buy sell} (f : GroupedFields bd cov buy sell) :
    InteriorCompiler bd (fun s => (cov s,matrix buy sell s)) := by
  refine ⟨f.buildP,isPolyTime_pair f.coverageP (matrixP f.buyerP f.siteP),f.valid,?_⟩
  intro g η hg pos nd Q t a ok
  let arg : ExIn := (((g,η),Q),t,a)
  obtain ⟨u,X,st,budget,covered,acc⟩ := f.expand g η hg pos nd Q t a ok
  let v : View (model g) (fallback g hg.1) X :=
    ⟨fun i j z => buy (((arg,i.val),j.val),z),fun i j z => sell (((arg,i.val),j.val),z),
      fun i j z e => (acc i j z e).1,fun i j z e => (acc i j z e).2⟩
  exact ⟨u,X,v,st,budget,Prod.ext covered (matrix_eq g η Q t a hg pos v (fun _ _ _ => rfl) (fun _ _ _ => rfl))⟩
theorem board_of_fields {bd cov buy sell} (f : GroupedFields bd cov buy sell) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 :=
  board_of_interior_compiler (compiler_of_fields f)
end Extraction
end

-- Kintali.ExactRecovery.Cutoff
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery
namespace Holdings
variable {I J : Type*} [Fintype I] [Fintype J] {G : ℕ} {a : Holdings I J G}
variable {g : Game I J} {redirect : I → J} {σ t : ℚ}
/-- A positive private holding *strictly* below p puts physical coverage
strictly below p: all G−z gaps above p are already full. -/
theorem above_physical_of_private_below (h : a.Contact g redirect σ t) {j : J}
    (site : 0 < g.gain j) {z : Quote G} {k : Fin G} (low : k.val < z.val)
    (positive : 0 < a.privateBuy j k) : a.physical g σ j < price z := by
  have mass : σ * (1 - price z) < a.privateTotal j := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_lt_sum
    · intro u _
      split_ifs with higher
      · exact (higher_gap_filled h site (low.trans_le higher) positive).ge
      · exact (h.private_bounds j u).1
    · exact ⟨k,Finset.mem_univ _,by simpa [low.not_ge] using positive⟩
  apply (mul_lt_mul_iff_left₀ h.sigma_pos).mp
  rw [physical_mul h site]
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
end Holdings
namespace Expanded
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
theorem site_same_quote_better (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    {i b : I} (j : J) (z : Quote G) (lowerIndex : bi i < bi b) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (realBid b j z)) := by
  apply rank_strict
  exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,Prod.Lex.lt_iff.mpr (Or.inl lowerIndex)⟩)
theorem site_real_better_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (unique : Function.Injective bi) (i b : I) (j : J) (z w : Quote G) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (realBid b j w)) ↔
      w < z ∨ w = z ∧ bi i < bi b := by
  have byQuote (a c : I) {p q : Quote G} (lt : p < q) :
      rank g bi si (.inr j) (bid (realBid a j q)) < rank g bi si (.inr j) (bid (realBid c j p)) := by
    apply rank_lt_of_primary
    apply WithTop.coe_lt_coe.mpr
    change -(2 * (q.val : ℚ)) < -(2 * (p.val : ℚ))
    have h : (p.val : ℚ) < q.val := by exact_mod_cast lt
    linarith
  constructor
  · intro better
    rcases lt_trichotomy w z with lower | eq | higher
    · exact Or.inl lower
    · subst w
      refine Or.inr ⟨rfl,?_⟩
      rcases lt_trichotomy (bi i) (bi b) with yes | same | no
      · exact yes
      · obtain rfl := unique same
        exact (lt_irrefl _ better).elim
      · exact (lt_asymm better (site_same_quote_better g bi si j z no)).elim
    · exact (lt_asymm better (byQuote b i higher)).elim
  · rintro (lower | ⟨rfl,lowerIndex⟩)
    · exact byQuote i b lower
    · exact site_same_quote_better g bi si j w lowerIndex
variable [DecidableEq I] [DecidableEq J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {X : R I J G → ℚ}
variable {redirect : I → J} {σ t : ℚ}
theorem site_accepts_iff_records (unique : Function.Injective bi) (i : I) (j : J) (z : Quote G) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) ↔
    0 < (holdings X).vacancy j ∨
      (∃ k : Fin G, k.val < z.val ∧ 0 < (holdings X).privateBuy j k) ∨
      ∃ b w, (w < z ∨ w = z ∧ bi i < bi b) ∧ 0 < (holdings X).real b j w := by
  constructor
  · rintro ⟨r,inc,better,pos⟩
    rcases r with (⟨b,k,w⟩ | ⟨k,u⟩) | (v | k)
    · have eq : j = k := by simpa [market, ends, site] using inc
      subst k
      exact Or.inr (Or.inr ⟨b,w,(site_real_better_iff g bi si unique i b j z w).mp better,pos⟩)
    · have eq : j = k := by simpa [market, ends, site] using inc
      subst k
      have lower : u.val < z.val := lt_of_not_ge (fun le =>
        lt_asymm better (gap_before_lower_real g bi si i j le))
      exact Or.inr (Or.inl ⟨u,lower,pos⟩)
    · simp [market, ends] at inc
    · have eq : j = k := by simpa [market, ends] using inc
      subst k
      exact Or.inl pos
  · rintro (vac | ⟨k,lower,pos⟩ | ⟨b,w,order,pos⟩)
    · exact ⟨vacancy j, by simp [market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (privateBid j k), by simp [market, ends, site], real_before_lower_gap g bi si i j lower,pos⟩
    · exact ⟨bid (realBid b j w), by simp [market, ends, site],
        (site_real_better_iff g bi si unique i b j z w).mpr order,pos⟩
/-- Section 2's exact cutoff, including omitted real bids: above coverage
the site always accepts, below it always refuses, and at equality only a
vacancy or a lower-priority real holding suffices. -/
theorem site_accepts_iff_cutoff (h : (holdings X).Contact g redirect σ t) (unique : Function.Injective bi)
    (i : I) (j : J) (site : 0 < g.gain j) (z : Quote G) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) ↔
      (holdings X).physical g σ j < price z ∨
        (holdings X).physical g σ j = price z ∧
        (0 < (holdings X).vacancy j ∨ ∃ b, bi i < bi b ∧ 0 < (holdings X).real b j z) := by
  rw [site_accepts_iff_records unique]
  constructor
  · rintro (vac | ⟨k,lower,pos⟩ | ⟨b,w,order,pos⟩)
    · have zero := Holdings.vacancy_implies_zero h vac
      have le : (holdings X).physical g σ j ≤ price z := by
        rw [zero]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact le.lt_or_eq.imp_right (fun eq => ⟨eq,Or.inl vac⟩)
    · exact Or.inl (Holdings.above_physical_of_private_below h site lower pos)
    · have le := Holdings.purchased_quote_ge h pos
      rcases order with low | ⟨rfl,index⟩
      · exact Or.inl (le.trans_lt (div_lt_div_of_pos_right
          (by exact_mod_cast low : (w.val : ℚ) < z.val)
          (by exact_mod_cast h.grid_pos : (0 : ℚ) < G)))
      · exact le.lt_or_eq.imp_right (fun eq => ⟨eq,Or.inr ⟨b,index,pos⟩⟩)
  · rintro (above | ⟨_,vac | ⟨b,index,pos⟩⟩)
    · exact (Holdings.siteAccepts_of_above h site above).imp_right Or.inl
    · exact Or.inl vac
    · exact Or.inr (Or.inr ⟨b,z,Or.inr ⟨rfl,index⟩,pos⟩)
end Expanded
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.SparseView
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
/-- The real and slack records needed to evaluate the trial. -/
structure RepresentsReal (L : Layout I J G A H) (x : R I J A H → ℚ) (Y : Expanded.R I J G → ℚ) : Prop where
  listed : ∀ a, Y (bid (.inl (L.real a))) = x (bid (.inl a))
  omitted : ∀ d, (∀ a, L.real a ≠ d) → Y (bid (.inl d)) = 0
  outside : ∀ i, Y (QuotaSweep.outside (.inl i)) = x (QuotaSweep.outside (.inl i))
  vacancy : ∀ j, Y (QuotaSweep.vacancy j) = x (QuotaSweep.vacancy j)
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype I] [Fintype J] [Fintype A]
theorem represents_expansion (L : Layout I J G A H) (P : Grouping.Partition (J × Fin G) H)
    (unit : H → ℚ) (x : R I J A H → ℚ) :
    RepresentsReal L x (Restriction.extend L.elementary.embedRecord (P.expand unit x)) := by
  let E := L.elementary.embedRecord
  constructor
  · intro a
    exact Restriction.extend_image E (P.expand unit x) (bid (.inl a))
  · intro d absent
    apply Restriction.extend_zero
    rintro ((a | f) | v) eq
    · exact absent a (Sum.inl.inj (Sum.inl.inj eq))
    · exact Sum.inr_ne_inl (show (Sum.inr f : Expanded.Bid I J G) = Sum.inl d from Sum.inl.inj eq)
    · exact Sum.inr_ne_inl eq
  · intro i
    exact Restriction.extend_image E (P.expand unit x) (outside (.inl i))
  · intro j
    exact Restriction.extend_image E (P.expand unit x) (vacancy j)
theorem represents_expandedAllocation (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) :
    RepresentsReal L x (expandedAllocation g σ L P x) :=
  represents_expansion L P (groupUnit g σ L) x
variable {L : Layout I J G A H} {x : R I J A H → ℚ} {Y : Expanded.R I J G → ℚ}
omit [DecidableEq I] [DecidableEq J] [DecidableEq A] [Fintype I] [Fintype J] [Fintype A] in
theorem positive_real_image (rep : RepresentsReal L x Y) {d : I × (J × Quote G)}
    (pos : 0 < Y (bid (.inl d))) : ∃ a, L.real a = d ∧ 0 < x (bid (.inl a)) := by
  by_cases yes : ∃ a, L.real a = d
  · obtain ⟨a,rfl⟩ := yes
    exact ⟨a,rfl,(rep.listed a) ▸ pos⟩
  · exact (pos.ne' (rep.omitted d (fun a eq => yes ⟨a,eq⟩))).elim
variable [Encodable I] [Encodable J]
/-- A real buyer checks outside and its positive real purchases; private
groups and other buyers' records never enter the comparison. -/
def buyerAcceptsQuote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (i : I) (j : J) (z : Quote G) : Bool :=
  decide (0 < x (outside (.inl i)) ∨ ∃ a : A, (L.real a).1 = i ∧ 0 < x (bid (.inl a)) ∧
    Expanded.key g bi si (.inl (.inl i)) (bid (Expanded.realBid i j z)) <
      Expanded.key g bi si (.inl (.inl i)) (bid (.inl (L.real a))))
omit [DecidableEq A] in
theorem buyerAcceptsQuote_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (rep : RepresentsReal L x Y) (i : I) (j : J) (z : Quote G) :
    buyerAcceptsQuote g bi si L x i j z = true ↔
      (Expanded.market g bi si).Accepts Y (.inl (.inl i)) (bid (Expanded.realBid i j z)) := by
  simp only [buyerAcceptsQuote, decide_eq_true_eq]
  constructor
  · rintro (out | ⟨a,owner,pos,preference⟩)
    · exact ⟨outside (.inl i), by simp [Expanded.market, Expanded.ends],
        Expanded.ordinary_before_slack ..,(rep.outside i).symm ▸ out⟩
    · refine ⟨bid (.inl (L.real a)), ?_, Expanded.rank_strict g bi si _ preference, (rep.listed a).symm ▸ pos⟩
      simp [Expanded.market, Expanded.ends, Expanded.buyer, owner]
  · rintro ⟨r,inc,better,pos⟩
    rcases r with (d | f) | ((b | f) | k)
    · obtain ⟨a,rfl,purchased⟩ := positive_real_image rep pos
      refine Or.inr ⟨a,?_,purchased,(Expanded.rank_lt_iff_key ..).mp better⟩
      simpa [Expanded.market, Expanded.ends, Expanded.buyer, eq_comm] using inc
    · simp [Expanded.market, Expanded.ends, Expanded.buyer] at inc
    · have eq : i = b := by simpa [Expanded.market, Expanded.ends] using inc
      subst b
      exact Or.inl ((rep.outside i) ▸ pos)
    · simp [Expanded.market, Expanded.ends] at inc
    · simp [Expanded.market, Expanded.ends] at inc
/-- The site checks its coverage cutoff and, only at equality, vacancy or
a same-quote positive real purchase with lower buyer priority. -/
def siteAcceptsQuote (coverage : J → ℚ) (bi : I → ℕ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (i : I) (j : J) (z : Quote G) : Bool :=
  decide (coverage j < price z ∨ coverage j = price z ∧
    (0 < x (vacancy j) ∨ ∃ a : A, (L.real a).2 = (j,z) ∧ bi i < bi (L.real a).1 ∧ 0 < x (bid (.inl a))))
omit [DecidableEq A] in
theorem siteAcceptsQuote_iff {g : Game I J} {redirect : I → J} {σ t : ℚ}
    (bi : I → ℕ) (si : J → ℕ) (unique : Function.Injective bi) (rep : RepresentsReal L x Y)
    (contact : (Expanded.holdings Y).Contact g redirect σ t) (coverage : J → ℚ)
    (correct : coverage = (Expanded.holdings Y).physical g σ) (i : I) (j : J)
    (site : 0 < g.gain j) (z : Quote G) :
    siteAcceptsQuote coverage bi L x i j z = true ↔
      (Expanded.market g bi si).Accepts Y (.inr j) (bid (Expanded.realBid i j z)) := by
  rw [Expanded.site_accepts_iff_cutoff contact unique i j site z]
  simp only [siteAcceptsQuote, decide_eq_true_eq, correct, Expanded.holdings, rep.vacancy]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
  constructor
  · rintro ⟨a,equal,index,pos⟩
    refine ⟨(L.real a).1,index,?_⟩
    have d : L.real a = ((L.real a).1,j,z) := Prod.ext rfl equal
    have purchase := (rep.listed a).symm ▸ pos
    rwa [d] at purchase
  · rintro ⟨b,index,pos⟩
    obtain ⟨a,ha,hp⟩ := positive_real_image rep pos
    exact ⟨a,congrArg Prod.snd ha,by simpa only [ha] using index,hp⟩
end Kintali.ExactRecovery.Sparse
end

-- ListRanking

section

/- Binary finite-machine sorting with an input-dependent comparison.
The initial storage bound is the exact bit length of the original entries. -/
namespace GroupMarket
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP notP)
open BudgetPadding (left)
variable {A T : Type} 

def put (pre : T → T → Bool) (xs : List T) (a : T) :=
  (xs.filter fun b => pre b a) ++ a :: (xs.filter fun b => !(pre b a))
def arrange (pre : T → T → Bool) (xs : List T) := xs.foldl (put pre) []

theorem put_perm (p : T → T → Bool) (xs : List T) (a : T) :
    (put p xs a).Perm (a::xs) := by
  exact (List.perm_middle ..).trans ((List.filter_append_perm (p · a) xs).cons a)

theorem fold_perm (p : T → T → Bool) (xs acc : List T) :
    (xs.foldl (put p) acc).Perm (acc++xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.foldl_cons] using (ih (put p acc a)).trans
      (((put_perm p acc a).append_right xs).trans (List.perm_middle ..).symm)

theorem arrange_perm (p : T → T → Bool) (xs : List T) : (arrange p xs).Perm xs :=
  (fold_perm p xs []).trans (by simp)

theorem perm_bits [BitstringEncoding T] {xs ys : List T} (perm : xs.Perm ys) : PinWalk.bits xs = PinWalk.bits ys := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simpa [PinWalk.bits,bitEncode_cons] using ih
  | swap a b xs => simp [PinWalk.bits,bitEncode_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem arrangeP [BitstringEncoding A] [BitstringEncoding T] {xs : A → List T} {p : (A × T) × T → Bool} (hx : IsPolyTime xs) (hp : IsPolyTime p) :
    IsPolyTime fun a => arrange (fun b c => p ((a,b),c)) (xs a) := by
  let f (u : (A × List T) × T) := put (fun b c => p ((u.1.1,b),c)) u.1.2 u.2
  have arg := isPolyTime_fst (α:=(A × List T) × T) (β:=T)
  have pred := combineP (isPolyTime_pair (fstP (fstP arg)) isPolyTime_snd) (sndP arg) hp
  have data := sndP (isPolyTime_fst (α:=A × List T) (β:=T))
  have sc : IsPolyTime f := StaticBook.catP (PivotMachine.filterCtx data pred) (StaticBook.catP
    (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (PivotMachine.filterCtx data (notP pred)))
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List T)) sc Polynomial.X (by
    intro a done rem
    change PinWalk.bits (arrange (fun b c => p ((a,b),c)) done) ≤ _
    rw [perm_bits (arrange_perm ..),Polynomial.eval_X]
    change _ ≤ PinWalk.bits (a,done++rem)
    rw [PinWalk.pair_bits]
    simp only [PinWalk.bits,bitEncode_append,List.length_append]
    omega)
  exact combineP isPolyTime_id hx fold

theorem arrange_order {S : Type*} [LinearOrder S] (key : T → S) (xs : List T) :
    (arrange (fun a b => decide (key a < key b)) xs).Pairwise (fun a b => key a ≤ key b) := by
  let p := fun a b => decide (key a < key b)
  have step (ys : List T) (v : T) (h : ys.Pairwise fun a b => key a ≤ key b) :
      (put p ys v).Pairwise fun a b => key a ≤ key b := by
    rw [put,List.pairwise_append,List.pairwise_cons]
    refine ⟨h.filter _,⟨?_,h.filter _⟩,?_⟩
    · intro b hb
      simpa [p] using (List.mem_filter.mp hb).2
    · intro a ha b hb
      have lt : key a < key v := by simpa [p] using (List.mem_filter.mp ha).2
      rcases List.mem_cons.mp hb with rfl|h₂
      · exact lt.le
      · exact lt.le.trans (by simpa [p] using (List.mem_filter.mp h₂).2)
  have run (ys acc : List T) (h : acc.Pairwise fun a b => key a ≤ key b) :
      (ys.foldl (put p) acc).Pairwise fun a b => key a ≤ key b := by
    induction ys generalizing acc with
    | nil => exact h
    | cons v ys ih => exact ih _ (step _ v h)
  exact run xs [] .nil
end GroupMarket

end

-- GroupCuts

section

/- Sorted distinct cut levels on the board's serialized selections. Their
consecutive intervals instantiate the companion's private-group geometry. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP eqP)
open BudgetPadding (left)
abbrev Triple := ℕ × ℕ × ℕ

def levels (s : In) (j : ℕ) : List ℕ :=
  0 :: width s.1.1 s.1.2 :: (((realBook s).filter (fun e => decide (e.2.1=j))).map fun e => e.2.2)
def cuts (s : In) (j : ℕ) :=
  arrange (fun a b : ℕ => decide (a<b)) (unique (levels s j))

theorem unique_aux (xs acc : List ℕ) (ok : acc.Nodup) :
    (xs.foldl insertNew acc).Nodup ∧ ∀ z, z ∈ xs.foldl insertNew acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [ok]
  | cons a xs ih =>
    rw [List.foldl_cons]
    by_cases mem : a ∈ acc
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih acc ok
      exact ⟨n,fun z => by rw [iff]; by_cases same : z=a <;> simp_all⟩
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih (a::acc) (List.nodup_cons.mpr ⟨mem,ok⟩)
      exact ⟨n,fun z => by simp only [iff,List.mem_cons]; tauto⟩

theorem unique_eq (xs : List ℕ) : (unique xs).Nodup ∧ ∀ v, v ∈ unique xs ↔ v ∈ xs := by
  simpa [unique] using unique_aux xs [] .nil

theorem mem_cuts (s : In) (j x : ℕ) : x ∈ cuts s j ↔ x ∈ levels s j :=
  (arrange_perm ..).mem_iff.trans ((unique_eq _).2 x)
theorem cuts_strict (s : In) (j : ℕ) : (cuts s j).SortedLT := by
  have nd := (arrange_perm (fun a b : ℕ => decide (a<b)) (unique (levels s j))).nodup_iff.mpr (unique_eq _).1
  have ord := arrange_order (fun x : ℕ => x) (unique (levels s j))
  apply List.Pairwise.sortedLT
  exact (ord.and nd).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem cutsP : IsPolyTime (fun x : In × ℕ => cuts x.1 x.2) := by
  have s := isPolyTime_fst (α:=In) (β:=ℕ)
  have rows := isPolyTime_comp s realBookP
  have hs := PivotMachine.filterCtx rows (eqP (fstP (sndP isPolyTime_snd)) (sndP isPolyTime_fst))
  have zs := isPolyTime_comp hs (isPolyTime_map (sndP (isPolyTime_snd (α:=ℕ) (β:=ℕ × ℕ))))
  have w := isPolyTime_comp (fstP s) widthP
  have initialP := StaticBook.catP (isPolyTime_comp w isPolyTime_singleton) zs
  have data := isPolyTime_comp (StaticBook.catP (isPolyTime_const [0]) initialP) uniqueP
  apply arrangeP (p := fun y : ((In × ℕ) × ℕ) × ℕ => decide (y.1.2 < y.2)) data
  simpa only [← decide_not,not_le] using BoundedMachine.notP (combineP (isPolyTime_snd (α:=(In × ℕ) × ℕ) (β:=ℕ)) (sndP isPolyTime_fst) isPolyTime_leNat)

abbrev Query (g : GameInput) (η : ℚ) (Q : Selection) : In := ((g,η),Q)
section Valid
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

include hg pos in
theorem end_bounds (j : ℕ) : 0 ∈ cuts (Query g η Q) j ∧ (width g η) ∈ cuts (Query g η Q) j ∧ ∀ x ∈ cuts (Query g η Q) j, x ≤ (width g η) := by
  simp only [mem_cuts,levels,List.mem_cons,List.mem_map,List.mem_filter,decide_eq_true_eq]
  refine ⟨Or.inl trivial,Or.inr (Or.inl trivial),?_⟩
  rintro x (rfl|rfl|⟨w,⟨hw,_⟩,rfl⟩)
  · exact Nat.zero_le _
  · rfl
  · exact ((realBook_spec g η hg pos Q).2.1 _ hw).2.2

def partition (j : Fin g.numTargets) : QuotePartition (width g η) :=
  let ls := cuts (Query g η Q) j.val
  let ends := end_bounds hg pos Q j.val
  let cs := ls.toFinset
  QuotePartition.ofCuts cs (by simpa [cs,ls] using ends.1) (by simpa [cs,ls] using ends.2.1)
    (by simpa [cs,ls] using ends.2.2)

theorem sorted_levels (j : ℕ) : (cuts (Query g η Q) j).toFinset.sort = cuts (Query g η Q) j := by
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) (cuts_strict ..)
  simp

theorem groups_eq (j : Fin g.numTargets) :
    (partition hg pos Q j).groups = (cuts (Query g η Q) j.val).length-1 := by
  change (cuts (Query g η Q) j.val).toFinset.sort.length-1=_
  rw [sorted_levels]

theorem cut_get (j : Fin g.numTargets) (i : Fin ((partition hg pos Q j).groups+1)) :
    (partition hg pos Q j).cut i = (cuts (Query g η Q) j.val)[i.val]?.getD 0 := by
  change (cuts (Query g η Q) j.val).toFinset.sort.get _ = _
  have e : (cuts (Query g η Q) j.val).toFinset.sort = cuts (Query g η Q) j.val := sorted_levels Q j.val
  have ii : i.val < (cuts (Query g η Q) j.val).toFinset.sort.length := by
    have h := i.isLt
    change i.val < (cuts (Query g η Q) j.val).toFinset.sort.length-1+1 at h
    have nn := List.length_pos_of_mem (end_bounds hg pos Q j.val).1
    rw [e] at h ⊢
    omega
  calc
    _ = (cuts (Query g η Q) j.val).toFinset.sort[i.val]?.getD 0 := by rw [List.getElem?_eq_getElem ii]; rfl
    _ = _ := by rw [e]

abbrev RealIndex := Fin (realBook (Query g η Q)).length
def encodeReal : RealIndex (g:=g) (η:=η) (Q:=Q) ↪ (Fin g.numTypes × Fin g.numTargets × Quote (width g η)) where
  toFun a :=
    let x := (realBook (Query g η Q)).get a
    let h := (realBook_spec g η hg pos Q).2.1 _ (List.get_mem _ a)
    (⟨x.1,h.1⟩,⟨x.2.1,h.2.1⟩,⟨x.2.2,Nat.lt_succ_of_le h.2.2⟩)
  inj' := by
    intro a b he
    apply (List.nodup_iff_injective_get.mp (realBook_spec g η hg pos Q).1)
    exact congrArg (fun v : Fin g.numTypes × Fin g.numTargets × Quote (width g η) => (v.1.val,v.2.1.val,v.2.2.val)) he

def layout := Sparse.intervalLayout (encodeReal hg pos Q) (partition hg pos Q)
theorem geometry : Sparse.Geometry (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) := by
  apply Sparse.interval_geometry
  intro a
  let j := ((encodeReal hg pos Q) a).2.1
  have ends := end_bounds hg pos Q j.val
  apply QuotePartition.exists_cut_of_mem (cuts (Query g η Q) j.val).toFinset (List.mem_toFinset.mpr ends.1)
    (List.mem_toFinset.mpr ends.2.1) (fun v h => ends.2.2 v (List.mem_toFinset.mp h))
  apply List.mem_toFinset.mpr
  apply (mem_cuts ..).mpr
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.get_mem _ a,by exact decide_eq_true rfl⟩,rfl⟩

theorem lists_real : Sparse.ListsReal (layout hg pos Q) (model g) Fin.val Fin.val
    (fallback g hg.1) (selected Q) := by
  rintro ⟨i,j,z⟩
  rw [← (realBook_spec g η hg pos Q).2.2 i j z]
  constructor
  · rintro ⟨a,eq⟩
    exact (congrArg (fun v : Fin g.numTypes × Fin g.numTargets × Quote (width g η) => (v.1.val,v.2.1.val,v.2.2.val)) eq) ▸ List.get_mem _ a
  · intro mem
    obtain ⟨a,eq⟩ := List.mem_iff_get.mp mem
    refine ⟨a,?_⟩
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Prod.ext (Fin.ext (congrArg (fun e : Triple => e.2.1) eq))
      (Fin.ext (congrArg (fun e : Triple => e.2.2) eq)))
end Valid
end GroupMarket

end

-- PrivateRows

section

/- The board machine lists one private record (site, lower cut, upper cut)
per interval. The number of iterations depends on the cut list, even when
the binary grid width is exponentially larger. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP lenP)
theorem natLtP {A : Type} [BitstringEncoding A] {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x < g x)) := by
  simpa only [← decide_not,not_le] using BoundedMachine.notP (combineP b a isPolyTime_leNat)

def positions (xs : List ℕ) := (List.range xs.length).filter fun i => decide (i+1 < xs.length)
theorem positions_eq (xs : List ℕ) : positions xs = List.range (xs.length-1) := by
  unfold positions
  cases h : xs.length with
  | zero => rfl
  | succ n =>
    rw [List.range_succ, List.filter_append]
    have all : (List.range n).filter (fun i => decide (i+1<n+1)) = List.range n := by
      apply List.filter_eq_self.mpr
      intro i h
      simpa using List.mem_range.mp h
    simp

theorem positionsP : IsPolyTime positions :=
  PivotMachine.filterCtx (idsP isPolyTime_id) (natLtP
    (combineP isPolyTime_snd (isPolyTime_const 1) isPolyTime_addNat)
    (lenP isPolyTime_fst))

def privateAt (s : In) (j : ℕ) : List Triple :=
  let xs := cuts s j
  (positions xs).map fun i => (j,xs[i]?.getD 0,xs[i+1]?.getD 0)
def privateRows (s : In) : List Triple := (List.range s.1.1.numTargets).flatMap (privateAt s)

theorem privateAtP : IsPolyTime (fun y : In × ℕ => privateAt y.1 y.2) := by
  have src := isPolyTime_comp (isPolyTime_fst (α:=In × ℕ) (β:=ℕ)) cutsP
  have i := isPolyTime_snd (α:=In × ℕ) (β:=ℕ)
  have hi := combineP i (isPolyTime_const 1) isPolyTime_addNat
  exact isPolyTime_mapCtx (isPolyTime_comp cutsP positionsP)
    (isPolyTime_pair (sndP isPolyTime_fst) (isPolyTime_pair (getP 0 src i) (getP 0 src hi)))

theorem privateRowsP : IsPolyTime privateRows :=
  isPolyTime_flatMapCtx (BudgetPadding.targetIds (fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection)))) privateAtP

section
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
def privateCode (h : (Sparse.IntervalGroup (partition hg pos Q))) : Triple := (h.1.val,((partition hg pos Q) h.1).lo h.2,((partition hg pos Q) h.1).hi h.2)

theorem rows_at (j : Fin g.numTargets) : privateAt (Query g η Q) j.val =
    List.ofFn (fun k : Fin ((partition hg pos Q) j).groups => privateCode hg pos Q ⟨j,k⟩) := by
  dsimp only [privateAt]
  rw [positions_eq,← groups_eq hg pos Q j, FlowMachine.range_map]
  congr 1
  funext k
  exact Prod.ext rfl (Prod.ext (cut_get hg pos Q j k.castSucc).symm (cut_get hg pos Q j k.succ).symm)

theorem privateCode_inj : Function.Injective (privateCode hg pos Q) := by
  rintro ⟨j,k⟩ ⟨l,u⟩ eq
  obtain rfl : j=l := Fin.ext (congrArg Prod.fst eq)
  have same := ((partition hg pos Q) j).increasing.injective (show ((partition hg pos Q) j).cut k.castSucc = ((partition hg pos Q) j).cut u.castSucc from congrArg (fun a : Triple => a.2.1) eq)
  exact congrArg (Sigma.mk j) (Fin.castSucc_injective _ same)

theorem mem_privateRows (r : Triple) : r ∈ privateRows (Query g η Q) ↔ ∃ h : (Sparse.IntervalGroup (partition hg pos Q)), privateCode hg pos Q h = r := by
  simp only [privateRows,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨j,hj,mem⟩
    rw [rows_at hg pos Q (⟨j,hj⟩ : Fin g.numTargets),List.mem_ofFn] at mem
    obtain ⟨k,eq⟩ := mem
    exact ⟨⟨⟨j,hj⟩,k⟩,eq⟩
  · rintro ⟨⟨j,k⟩,rfl⟩
    exact ⟨j.val,j.isLt,by rw [rows_at hg pos Q j]; exact List.mem_ofFn.mpr ⟨k,rfl⟩⟩

include hg pos in
theorem privateRows_nodup : (privateRows (Query g η Q)).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    rw [rows_at hg pos Q (⟨j,List.mem_range.mp hj⟩ : Fin g.numTargets)]
    apply List.nodup_ofFn.mpr
    intro k u eq
    exact Sigma.mk.inj_iff.mp (privateCode_inj hg pos Q eq) |>.2 |>.eq
  · apply List.nodup_range.imp
    intro j l ne r hr hs
    have owner (j) (h : r ∈ privateAt (Query g η Q) j) : r.1 = j := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      rfl
    exact ne ((owner j hr).symm.trans (owner l hs))
end
end GroupMarket

end

-- OfferRanks

section

/- Complete binary comparison keys for ordinary real and grouped private bids.
The last component reproduces the companion's encodable-record tie break.
This permits global sorting even for nonincident bids. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
abbrev Offer := Bool × Triple
abbrev Fields := ℚ × ℕ × ℕ × ℕ
def orderKey (f : Fields) : ℚ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) := toLex (f.1,toLex (f.2.1,toLex f.2.2))
def fullKey (f : Fields) : Expanded.Key := toLex (↑f.1,toLex (f.2.1,toLex f.2.2))
def repr (r : Triple) := r.2.2-1
def realCost (u : GameInput × ℚ) (r : Triple) := costAt u.1 r.1 r.2.1 ((r.2.2:ℚ)*scale u.1 u.2)
def fields (site : Bool) (u : GameInput × ℚ) (e : Offer) : Fields :=
  let r := e.2
  if e.1 then
    (if site then -(2*(repr r : ℚ)+1) else 0,0,0,2*(2*Nat.pair r.1 (repr r)+1))
  else
    (if site then -(2*(r.2.2:ℚ)) else realCost u r,
      if site then r.1 else r.2.1, if site then 0 else r.2.2,2*(2*Nat.pair r.1 (Nat.pair r.2.1 r.2.2)))

variable {A : Type} [BitstringEncoding A]
theorem nlt {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => decide (f x<g x)) := by
  simpa only [← decide_not,not_le] using notP (combineP b a isPolyTime_leNat)
theorem plus {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => f x+g x) := combineP a b isPolyTime_addNat
theorem times {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => f x*g x) := combineP a b isPolyTime_mulNat
theorem pairP {f g : A → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) :
    IsPolyTime (fun x => Nat.pair (f x) (g x)) := by
  simpa only [Nat.pair, decide_eq_true_eq] using isPolyTime_ite (nlt a b)
    (plus (times b b) a) (plus (plus (times a a) a) b)
theorem costMachine {u : A → GameInput × ℚ} {r : A → Triple} (a : IsPolyTime u) (b : IsPolyTime r) :
    IsPolyTime (fun x => realCost (u x) (r x)) := by
  have g := fstP a
  have pay := getP ((0,0):PayoffPair) (sndP (getP ((0,[]):ℚ × List PayoffPair) (sndP (sndP g)) (fstP b))) (fstP (sndP b))
  have c := PinWalk.mulP (isPolyTime_comp (sndP (sndP b)) isPolyTime_natToRat) (isPolyTime_comp a scaleP)
  exact combineP (isPolyTime_comp (fstP pay) isPolyTime_negRat)
    (PinWalk.mulP (combineP (fstP pay) (sndP pay) isPolyTime_subRat) c) isPolyTime_addRat

theorem fieldsP (site : Bool) {u : A → GameInput × ℚ} {e : A → Offer} (a : IsPolyTime u) (b : IsPolyTime e) :
    IsPolyTime (fun x => fields site (u x) (e x)) := by
  have r := sndP b
  have i := fstP r
  have j := fstP (sndP r)
  have z := sndP (sndP r)
  have k := combineP z (isPolyTime_const 1) isPolyTime_subNat
  have twoN : IsPolyTime (fun _ : A => (2:ℕ)) := isPolyTime_const _
  have twoQ : IsPolyTime (fun _ : A => (2:ℚ)) := isPolyTime_const _
  have pcode := times twoN (plus (times twoN (pairP i k)) (isPolyTime_const 1))
  have rcode := times twoN (times twoN (pairP i (pairP j z)))
  have pk := isPolyTime_comp (combineP (PinWalk.mulP twoQ (isPolyTime_comp k isPolyTime_natToRat)) (isPolyTime_const (1:ℚ)) isPolyTime_addRat) isPolyTime_negRat
  have rk := isPolyTime_comp (PinWalk.mulP twoQ (isPolyTime_comp z isPolyTime_natToRat)) isPolyTime_negRat
  cases site
  · exact isPolyTime_ite (fstP b) (isPolyTime_pair (isPolyTime_const (0:ℚ)) (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 0) pcode)))
      (isPolyTime_pair (costMachine a r) (isPolyTime_pair j (isPolyTime_pair z rcode)))
  · exact isPolyTime_ite (fstP b) (isPolyTime_pair pk (isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair (isPolyTime_const 0) pcode)))
      (isPolyTime_pair rk (isPolyTime_pair i (isPolyTime_pair (isPolyTime_const 0) rcode)))

def less (a b : Fields) := decide (orderKey a < orderKey b)
theorem lessP {a b : A → Fields} (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => less (a x) (b x)) := by
  have lt := notP (PinWalk.ratLeP (fstP hb) (fstP ha))
  have eq := combineP (fstP ha) (fstP hb) isPolyTime_eqRat
  let join {a b : A → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) := combineP ha hb isPolyTime_or
  have a := sndP ha
  have b := sndP hb
  have u := sndP a
  have v := sndP b
  have p := join lt (andP eq (join (nlt (fstP a) (fstP b)) (andP (eqP (fstP a) (fstP b))
    (join (nlt (fstP u) (fstP v)) (andP (eqP (fstP u) (fstP v)) (nlt (sndP u) (sndP v)))))))
  convert p using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [less,orderKey,Prod.Lex.lt_iff]

theorem less_iff (a b : Fields) : less a b=true ↔ fullKey a < fullKey b := by
  simp [less,orderKey,fullKey,Prod.Lex.lt_iff]

section
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
abbrev OfferIndex := Sparse.E (RealIndex (g:=g) (η:=η) Q) (Sparse.IntervalGroup (partition hg pos Q))
def offerCode : OfferIndex hg pos Q → Offer
  | .inl a => (false,(realBook (Query g η Q)).get a)
  | .inr h => (true,privateCode hg pos Q h)
def atSite {B S : Type} : B ⊕ S → Bool | .inl _ => false | .inr _ => true

theorem key_spec (v : Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))
    (e : OfferIndex hg pos Q) :
    fullKey (fields (atSite v) (g,η) (offerCode hg pos Q e)) =
    Expanded.key (model g) Fin.val Fin.val (((layout hg pos Q)).embedVertex v) (((layout hg pos Q)).embedRecord (bid e)) := by
  have cost (a : RealIndex (g:=g) (η:=η) Q) : realCost (g,η) ((realBook (Query g η Q)).get a) =
      Holdings.quoteCost (model g) (((layout hg pos Q)).real a).1 (((layout hg pos Q)).real a).2.1 (((layout hg pos Q)).real a).2.2 := by
    change costAt g (((layout hg pos Q)).real a).1.val (((layout hg pos Q)).real a).2.1.val (((((layout hg pos Q)).real a).2.2.val : ℚ)*scale g η) = (model g).cost _ _ _
    simp only [costAt,BudgetPadding.pay_eq,scale,price,div_eq_mul_inv,one_mul]
    rfl
  rcases e with a|h
  · cases v <;> simp only [offerCode,fields,atSite,Bool.false_eq_true,↓reduceIte,cost] <;> rfl
  · cases v <;> rfl

theorem less_rank (v : Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))
    (a b : OfferIndex hg pos Q) :
    less (fields (atSite v) (g,η) (offerCode hg pos Q a)) (fields (atSite v) (g,η) (offerCode hg pos Q b)) = true ↔
      Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid a) < Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid b) := by
  rw [less_iff,key_spec,key_spec,Sparse.rank_lt_iff,Expanded.rank_lt_iff_key]
end
end GroupMarket

end

-- MarketLists

section

/- A candidate compiler into the exact registered list interface. Rank at a
buyer is the occurrence in the buyer sort. Rank at a site is the occurrence
in the final site sort. Positive dummy slots have no incident bids. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.ExactRecovery
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP idsP lenP getP)
open FixedCoverage (priorAt delta)
abbrev Named := ℕ × Offer
abbrev Ranked := ℕ × Named
def addr {A : Type} (d : A) (xs : List A) := (List.range xs.length).map fun i => (i,xs[i]?.getD d)
theorem addrP {A T : Type} [BitstringEncoding A] [BitstringEncoding T] (d : T) {f : A → List T} (hf : IsPolyTime f) :
    IsPolyTime (fun x => addr d (f x)) :=
  isPolyTime_mapCtx (idsP hf) (isPolyTime_pair isPolyTime_snd (getP d (isPolyTime_comp isPolyTime_fst hf) isPolyTime_snd))
def privateEntries (s : In) : List Named :=
  (addr (0,0,0) (privateRows s)).map fun p => (s.1.1.numTypes+p.1,true,p.2)
def entries (s : In) : List Named :=
  ((realBook s).map fun r => (r.1,false,r)) ++ privateEntries s
def live (s : In) (n : Named) := if n.2.1 then active s.1.1 n.2.2.1 else decide (0 < priorAt s.1.1 n.1)
def siteOf (e : Offer) := if e.1 then e.2.1 else e.2.2.1
def buyerOrder (s : In) := arrange (fun a b : Named => less (fields false s.1 a.2) (fields false s.1 b.2))
  ((entries s).filter (live s))
def orders (s : In) := arrange (fun a b : Ranked => less (fields true s.1 a.2.2) (fields true s.1 b.2.2))
  (addr (0,false,0,0,0) (buyerOrder s))
def privateSupply (s : In) (r : Triple) : ℚ := ((r.2.2-r.2.1 : ℕ) : ℚ) * (scale s.1.1 s.1.2 * scale s.1.1 s.1.2)
def posSlot (a : ℚ) := if decide (0<a) then a else 1
def positiveInverse (q : ℚ) := ((q.den : ℤ) : ℚ) / (q.num.toNat : ℚ)
def rate (g : GameInput) (j : ℕ) := if active g j then positiveInverse (delta g j) else 1
def compile (s : In) : QuotaMarket.Input :=
  let g := s.1.1
  (g.numTypes, (g.2.2.map fun p => posSlot p.1) ++ (privateRows s).map (privateSupply s),
   (List.range g.numTargets).map (rate g), (orders s).map (fun p => (p.2.1,siteOf p.2.2,p.1)),
   scale g s.1.2 * (((sites g).length:ℚ) - (g.1:ℚ)))

variable {A : Type} [BitstringEncoding A]
theorem priorP {g : A → GameInput} {i : A → ℕ} (hg : IsPolyTime g) (hi : IsPolyTime i) :
    IsPolyTime (fun x => priorAt (g x) (i x)) :=
  fstP (getP ((0:ℚ),([]:List PayoffPair)) (sndP (sndP hg)) hi)
theorem siteOfP : IsPolyTime siteOf :=
  isPolyTime_ite isPolyTime_fst (fstP isPolyTime_snd) (fstP (sndP isPolyTime_snd))
theorem entriesP : IsPolyTime entries := by
  have u := isPolyTime_fst (α:=In) (β:=ℕ × Triple)
  have k := lenP (sndP (sndP (fstP (fstP u))))
  have owner := combineP k (fstP isPolyTime_snd) isPolyTime_addNat
  have priv := isPolyTime_mapCtx (addrP (0,0,0) privateRowsP)
    (isPolyTime_pair owner (isPolyTime_pair (isPolyTime_const true) (sndP isPolyTime_snd)))
  exact StaticBook.catP (isPolyTime_comp realBookP (isPolyTime_map (isPolyTime_pair isPolyTime_fst
    (isPolyTime_pair (isPolyTime_const false) isPolyTime_id)))) priv

theorem buyerOrderP : IsPolyTime buyerOrder := by
  have s := isPolyTime_fst (α:=In) (β:=Named)
  have n := isPolyTime_snd (α:=In) (β:=Named)
  have g := fstP (fstP s)
  have alive := isPolyTime_ite (fstP (sndP n)) (combineP g (fstP (sndP (sndP n))) activeP)
    (PivotMachine.ltP (isPolyTime_const (0:ℚ)) (priorP g (fstP n)))
  have u := fstP (fstP (isPolyTime_fst (α:=In × Named) (β:=Named)))
  exact arrangeP (PivotMachine.filterCtx entriesP alive)
    (lessP (fieldsP false u (sndP (sndP isPolyTime_fst))) (fieldsP false u (sndP isPolyTime_snd)))

theorem ordersP : IsPolyTime orders := by
  have u := fstP (fstP (isPolyTime_fst (α:=In × Ranked) (β:=Ranked)))
  exact arrangeP (addrP (0,false,0,0,0) buyerOrderP)
    (lessP (fieldsP true u (sndP (sndP (sndP isPolyTime_fst)))) (fieldsP true u (sndP (sndP isPolyTime_snd))))

theorem privateSupplyP : IsPolyTime (fun p : In × Triple => privateSupply p.1 p.2) := by
  have r := isPolyTime_snd (α:=In) (β:=Triple)
  have sz := combineP (sndP (sndP r)) (fstP (sndP r)) isPolyTime_subNat
  have sc := isPolyTime_comp (fstP (isPolyTime_fst (α:=In) (β:=Triple))) scaleP
  exact PinWalk.mulP (isPolyTime_comp sz isPolyTime_natToRat) (PinWalk.mulP sc sc)

theorem compileP : IsPolyTime compile := by
  have g := fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection))
  have gg := isPolyTime_comp (isPolyTime_fst (α:=In) (β:=ℕ)) g
  have p := getP ((0,0):PayoffPair) (fstP (sndP gg)) isPolyTime_snd
  have gain := combineP (sndP p) (fstP p) isPolyTime_subRat
  have inv : IsPolyTime positiveInverse := isPolyTime_comp (g := fun x : ℤ × ℕ => (x.1:ℚ)/(x.2:ℚ))
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
  have rates := isPolyTime_mapCtx (BudgetPadding.targetIds g) (isPolyTime_ite
    (combineP gg isPolyTime_snd activeP) (isPolyTime_comp gain inv) (isPolyTime_const (1:ℚ)))
  have buys := sndP (sndP g)
  have q := isPolyTime_fst (α:=ℚ) (β:=List PayoffPair)
  have slot := isPolyTime_ite (PivotMachine.ltP (isPolyTime_const (0:ℚ)) q) q (isPolyTime_const (1:ℚ))
  have bs := StaticBook.catP (isPolyTime_comp buys (isPolyTime_map slot)) (isPolyTime_mapCtx privateRowsP privateSupplyP)
  have row := isPolyTime_id (α:=Ranked)
  have es := isPolyTime_comp ordersP (isPolyTime_map (isPolyTime_pair (fstP (sndP row))
    (isPolyTime_pair (isPolyTime_comp (sndP (sndP row)) siteOfP) (fstP row))))
  have count := isPolyTime_comp (lenP (isPolyTime_comp g sitesP)) isPolyTime_natToRat
  have tar := PinWalk.mulP (isPolyTime_comp isPolyTime_fst scaleP) (combineP count (isPolyTime_comp (fstP g) isPolyTime_natToRat) isPolyTime_subRat)
  exact isPolyTime_pair (lenP buys) (isPolyTime_pair bs (isPolyTime_pair rates (isPolyTime_pair es tar)))
end GroupMarket

end

-- MarketIndices

section

/- Correspondence between actual bid occurrences in the two serialized orders
and the positive-mass, retained ordinary edges in the companion market. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery
variable {T : Type}

theorem addr_mem (d : T) (xs : List T) (r : ℕ × T) : r ∈ addr d xs ↔
    ∃ i : Fin xs.length, (i.val,xs.get i)=r := by
  rw [addr,FlowMachine.range_map,List.mem_ofFn]
  simp

theorem addr_values (d : T) (xs : List T) : (addr d xs).map Prod.snd = xs := by
  apply List.ext_getElem
  · simp [addr]
  · intro i _ h
    simp [addr,h]

variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
def slot : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)) → ℕ
  | .inl i => i.val
  | .inr h => g.numTypes + (privateRows (Query g η Q)).idxOf (privateCode hg pos Q h)
def named (e : (OfferIndex hg pos Q)) : Named := (slot hg pos Q (((layout hg pos Q)).buyer e),offerCode hg pos Q e)

theorem rows_mem (h : (Sparse.IntervalGroup (partition hg pos Q))) : privateCode hg pos Q h ∈ privateRows (Query g η Q) :=
  (mem_privateRows hg pos Q _).mpr ⟨h,rfl⟩
theorem slot_inj : Function.Injective (slot hg pos Q) := by
  rintro (i|h) (j|k) eq
  · exact congrArg Sum.inl (Fin.ext eq)
  · change i.val = g.numTypes + _ at eq
    have := i.isLt
    omega
  · change g.numTypes + _ = j.val at eq
    have := j.isLt
    omega
  · change g.numTypes + _ = g.numTypes + _ at eq
    have same := Nat.add_left_cancel eq
    have val (h : (Sparse.IntervalGroup (partition hg pos Q))) : (privateRows (Query g η Q))[(privateRows (Query g η Q)).idxOf (privateCode hg pos Q h)]?.getD (0,0,0)
        = privateCode hg pos Q h := by simp [List.getElem?_idxOf,rows_mem hg pos Q h]
    exact congrArg Sum.inr (privateCode_inj hg pos Q ((val h).symm.trans ((congrArg (fun i : ℕ => (privateRows (Query g η Q))[i]?.getD (0,0,0)) same).trans (val k))))

theorem code_inj : Function.Injective (offerCode hg pos Q) := by
  rintro (a|h) (b|k) eq
  · apply congrArg Sum.inl
    exact List.nodup_iff_injective_get.mp (realBook_spec g η hg pos Q).1 (congrArg Prod.snd eq)
  · cases eq
  · cases eq
  · exact congrArg Sum.inr (privateCode_inj hg pos Q (congrArg Prod.snd eq))
theorem named_inj : Function.Injective (named hg pos Q) :=
  fun _ _ eq => code_inj hg pos Q (congrArg Prod.snd eq)

theorem entries_spec (n : Named) : n ∈ entries (Query g η Q) ↔ ∃ e : (OfferIndex hg pos Q), named hg pos Q e=n := by
  simp only [entries,List.mem_append,List.mem_map,privateEntries]
  constructor
  · rintro (⟨r,mem,rfl⟩ | ⟨p,mem,rfl⟩)
    · obtain ⟨a,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨.inl a,rfl⟩
    · obtain ⟨i,rfl⟩ := (addr_mem ..).mp mem
      obtain ⟨h,he⟩ := (mem_privateRows hg pos Q _).mp (List.get_mem _ i)
      refine ⟨.inr h,?_⟩
      change (g.numTypes + (privateRows (Query g η Q)).idxOf (privateCode hg pos Q h),true,privateCode hg pos Q h) = _
      rw [he]
      simp only [List.get_eq_getElem, (privateRows_nodup hg pos Q).idxOf_getElem]
  · rintro ⟨a,rfl⟩
    cases a with
    | inl a => exact Or.inl ⟨_,List.get_mem _ a,rfl⟩
    | inr h =>
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (rows_mem hg pos Q h)
      refine Or.inr ⟨_,(addr_mem ..).mpr ⟨i,rfl⟩,?_⟩
      change (g.numTypes + i.val,true,(privateRows (Query g η Q)).get i) = (g.numTypes + (privateRows (Query g η Q)).idxOf _,true,_)
      rw [←hi]
      simp [(privateRows_nodup hg pos Q).idxOf_getElem]

include hg pos in
theorem entries_unique : (entries (Query g η Q)).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨(realBook_spec g η hg pos Q).1.map (fun _ _ h => congrArg (fun n : Named => n.2.2) h),?_,?_⟩
  · unfold privateEntries
    apply List.Nodup.map
    · intro a b eq
      exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst eq)) (congrArg (fun n : Named => n.2.2) eq)
    · unfold addr
      apply List.Nodup.map _ List.nodup_range
      exact fun _ _ h => congrArg Prod.fst h
  · intro a ha b hb eq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    exact Bool.false_ne_true (congrArg (fun n : Named => n.2.1) eq)

def issued (e : (OfferIndex hg pos Q)) : Prop := live (Query g η Q) (named hg pos Q e) = true
theorem buyerOrder_spec (n : Named) :
    n ∈ buyerOrder (Query g η Q) ↔ ∃ e : (OfferIndex hg pos Q), issued hg pos Q e ∧ named hg pos Q e=n := by
  rw [buyerOrder,(arrange_perm ..).mem_iff,List.mem_filter,entries_spec hg pos Q]
  constructor
  · rintro ⟨⟨e,rfl⟩,ok⟩; exact ⟨e,ok,rfl⟩
  · rintro ⟨e,ok,rfl⟩; exact ⟨⟨e,rfl⟩,ok⟩

theorem orders_values : ((orders (Query g η Q)).map Prod.snd).Perm (buyerOrder (Query g η Q)) :=
  ((arrange_perm ..).map Prod.snd).trans (addr_values _ _ ▸ List.Perm.refl _)

abbrev Signed := {e : (OfferIndex hg pos Q) // issued hg pos Q e}
def namedAt (i : QuotaMarket.Edge (compile (Query g η Q))) := (orders (Query g η Q)).get ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩

theorem namedAt_spec (i : QuotaMarket.Edge (compile (Query g η Q))) : ∃ e : Signed hg pos Q, named hg pos Q e.val = (namedAt Q i).2 := by
  have mem := List.mem_map_of_mem (f:=Prod.snd) (List.get_mem (orders (Query g η Q)) (⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩ : Fin _))
  obtain ⟨e,ok,eq⟩ := (buyerOrder_spec hg pos Q _).mp ((orders_values Q).mem_iff.mp mem)
  exact ⟨⟨e,ok⟩,eq⟩

noncomputable def readEdge (i : QuotaMarket.Edge (compile (Query g η Q))) := (namedAt_spec hg pos Q i).choose
theorem read_spec (i : QuotaMarket.Edge (compile (Query g η Q))) : named hg pos Q (readEdge hg pos Q i).val = (namedAt Q i).2 :=
  (namedAt_spec hg pos Q i).choose_spec

theorem read_bijective : Function.Bijective (readEdge hg pos Q) := by
  have nod : (buyerOrder (Query g η Q)).Nodup := (arrange_perm ..).nodup_iff.mpr ((entries_unique hg pos Q).filter _)
  have no := (orders_values Q).nodup_iff.mpr nod
  constructor
  · intro i j e
    have h := (read_spec hg pos Q i).symm.trans ((congrArg (fun k : Signed hg pos Q => named hg pos Q k.val) e).trans (read_spec hg pos Q j))
    let ij (i : QuotaMarket.Edge (compile (Query g η Q))) : Fin ((orders (Query g η Q)).map Prod.snd).length :=
      ⟨i.val,by simpa [QuotaMarket.bids,compile] using i.isLt⟩
    have v (i : QuotaMarket.Edge (compile (Query g η Q))) : ((orders (Query g η Q)).map Prod.snd).get (ij i) = (namedAt Q i).2 := by simp [ij,namedAt]
    have h' := congrArg Fin.val (List.nodup_iff_injective_get.mp no ((v i).trans (h.trans (v j).symm)))
    exact Fin.ext h'
  · rintro ⟨e,ok⟩
    have m := (orders_values Q).mem_iff.mpr ((buyerOrder_spec hg pos Q _).mpr ⟨e,ok,rfl⟩)
    obtain ⟨a,mem,h⟩ := List.mem_map.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    let j : QuotaMarket.Edge (compile (Query g η Q)) := ⟨i.val,by simp [QuotaMarket.bids,compile]⟩
    exact ⟨j,Subtype.ext (named_inj hg pos Q ((read_spec hg pos Q j).trans h))⟩
end GroupMarket

end

-- SerializedRanks

section

/- Both board preference coordinates agree with the grouped market's rank on
the ordinary bids which occur in the emitted list. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

theorem bid_fields (i : QuotaMarket.Edge (compile (Query g η Q))) :
    QuotaMarket.buyer (compile (Query g η Q)) i = slot hg pos Q (((layout hg pos Q)).buyer ((readEdge hg pos Q) i).val) ∧
    QuotaMarket.site (compile (Query g η Q)) i = (((layout hg pos Q)).site ((readEdge hg pos Q) i).val).val ∧ QuotaMarket.rank (compile (Query g η Q)) i = (namedAt Q i).1 := by
  have eq := read_spec hg pos Q i
  have site (a : OfferIndex hg pos Q) : siteOf (offerCode hg pos Q a) = (((layout hg pos Q)).site a).val := by cases a <;> rfl
  have hi : ((QuotaMarket.bids (compile (Query g η Q))).get i) = ((namedAt Q i).2.1,siteOf (namedAt Q i).2.2,(namedAt Q i).1) := by
    change ((orders (Query g η Q)).map _)[i.val] = _
    rw [List.getElem_map]
    rfl
  simp only [QuotaMarket.buyer,QuotaMarket.site,QuotaMarket.rank,hi,←eq]
  exact ⟨rfl,site _,trivial⟩

include hg pos in
theorem buyer_at (i : QuotaMarket.Edge (compile (Query g η Q))) :
    ∃ k : Fin (buyerOrder (Query g η Q)).length, k.val=QuotaMarket.rank (compile (Query g η Q)) i ∧ (buyerOrder (Query g η Q)).get k = (namedAt Q i).2 := by
  let ii : Fin (orders (Query g η Q)).length := ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩
  have m : (namedAt Q i) ∈ addr (0,false,0,0,0) (buyerOrder (Query g η Q)) := (arrange_perm ..).mem_iff.mp (List.get_mem _ ii)
  obtain ⟨k,eq⟩ := (addr_mem ..).mp m
  exact ⟨k,(congrArg Prod.fst eq).trans (bid_fields hg pos Q i).2.2.symm,congrArg Prod.snd eq⟩

include hg pos in
theorem board_rank_inj : Function.Injective (QuotaMarket.rank (compile (Query g η Q))) := by
  intro i j eq
  obtain ⟨a,ha,va⟩ := buyer_at hg pos Q i
  obtain ⟨b,hb,vb⟩ := buyer_at hg pos Q j
  obtain rfl : a=b := Fin.ext (ha.trans (eq.trans hb.symm))
  apply (read_bijective hg pos Q).injective
  exact Subtype.ext (named_inj hg pos Q ((read_spec hg pos Q i).trans (va.symm.trans (vb.trans (read_spec hg pos Q j).symm))))

theorem pos_of_lt {T S : Type} [LinearOrder S] (f : T → S) {xs : List T}
    (ord : xs.Pairwise fun a b => f a ≤ f b) {i j : Fin xs.length} (h : f (xs.get i) < f (xs.get j)) : i.val<j.val := by
  rcases lt_trichotomy i j with yes | rfl | no
  · exact yes
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (ord.rel_get_of_lt no) h).elim

theorem board_preference (i j : QuotaMarket.Edge (compile (Query g η Q))) (v : (Sparse.V (Fin g.numTypes) (Fin g.numTargets) (Sparse.IntervalGroup (partition hg pos Q)))) :
    Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid ((readEdge hg pos Q) i).val) <
        Sparse.rank (model g) Fin.val Fin.val (layout hg pos Q) v (bid ((readEdge hg pos Q) j).val) →
    if atSite v then i.val<j.val else QuotaMarket.rank (compile (Query g η Q)) i < QuotaMarket.rank (compile (Query g η Q)) j := by
  intro before
  have cmp := (less_rank hg pos Q v _ _).mpr before
  have proj (i : QuotaMarket.Edge (compile (Query g η Q))) : offerCode hg pos Q ((readEdge hg pos Q) i).val = (namedAt Q i).2.2 := congrArg Prod.snd (read_spec hg pos Q i)
  rw [proj,proj] at cmp
  rcases v with b|j'
  · obtain ⟨m,hm,vm⟩ := buyer_at hg pos Q i
    obtain ⟨n,hn,vn⟩ := buyer_at hg pos Q j
    change QuotaMarket.rank (compile (Query g η Q)) i < QuotaMarket.rank (compile (Query g η Q)) j
    rw [←hm,←hn]
    let f (p : Named) := orderKey (fields false (Query g η Q).1 p.2)
    apply pos_of_lt f (arrange_order f _) (i:=m) (j:=n)
    change orderKey (fields false _ ((buyerOrder (Query g η Q)).get m).2) < orderKey (fields false _ ((buyerOrder (Query g η Q)).get n).2)
    rw [vm,vn]
    exact of_decide_eq_true cmp
  · let ix (i : QuotaMarket.Edge (compile (Query g η Q))) : Fin (orders (Query g η Q)).length := ⟨i.val,by simpa [compile,QuotaMarket.bids] using i.isLt⟩
    let f (p : Ranked) := orderKey (fields true (Query g η Q).1 p.2.2)
    apply pos_of_lt f (arrange_order f _) (i:=ix i) (j:=ix j)
    exact of_decide_eq_true cmp
end GroupMarket

end

-- ContactExpansion

section

/- Apply Kintali's grouped-contact expansion to the partitions computed from
the board input. The budget equality here is the purchased-private-mass
condition of the list interface, transported to the indexed coarse bids. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.ExactRecovery Kintali.QuotaSweep BigOperators
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0 < η) (Q : Selection)
abbrev Coarse := Sparse.R (Fin g.numTypes) (Fin g.numTargets) (RealIndex (g:=g) (η:=η) Q) (Sparse.IntervalGroup (partition hg pos Q))
abbrev CoarseStable (t : ℚ) (x : Coarse hg pos Q → ℚ) :=
  ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).market.StableOn ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).retainedRecords (Book.quota (Expanded.siteRate (model g)) (Sparse.mass (model g) (scale g η) (layout hg pos Q)) t) x
def capacityCount (g : GameInput) : ℚ :=
  ∑ j : Fin g.numTargets, if 0 < (model g).gain j then (1:ℚ) else 0

theorem site_balance {t : ℚ} {x : Coarse hg pos Q → ℚ} (st : CoarseStable hg pos Q t x) (j : Fin g.numTargets) :
    (scale g η) * Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x j + (∑ k : Fin ((partition hg pos Q) j).groups, x (bid (.inr ⟨j,k⟩))) =
      (scale g η) * (if 0 < ((model g)).gain j then (1:ℚ) else 0) := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have hb (h : (Sparse.IntervalGroup (partition hg pos Q))) : x (bid (.inr h)) + x (outside (.inr h)) = Sparse.mass (model g) (scale g η) (layout hg pos Q) (.inr h) := by
    have eq := ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).buyer_balance st (.inr h)
    change (∑ e : Sparse.E _ _, if ((layout hg pos Q)).buyer e = Sum.inr h then x (bid e) else 0) + _ = _ at eq
    simpa [Fintype.sum_sum_type,Sparse.Layout.buyer] using eq
  have bal := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => hb ⟨j,k⟩)
  rw [Finset.sum_add_distrib] at bal
  have out : Sparse.siteOutside (layout hg pos Q) x j = ∑ k : Fin ((partition hg pos Q) j).groups, x (outside (.inr ⟨j,k⟩)) := by
    change (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), if h.1=j then x (outside (.inr h)) else 0) = _
    rw [Fintype.sum_sigma,Finset.sum_eq_single j]
    · simp
    · intro a _ ne; simp [ne]
    · simp
  by_cases act : 0 < ((model g)).gain j
  · have mass : (∑ k : Fin ((partition hg pos Q) j).groups, Sparse.mass (model g) (scale g η) (layout hg pos Q) (.inr ⟨j,k⟩)) = (scale g η) := by
      change (∑ k, if 0 < ((model g)).gain j then (((partition hg pos Q) j).size k : ℚ) * ((scale g η)/(width g η)) else 0) = (scale g η)
      have sizes : (∑ k, (((partition hg pos Q) j).size k : ℚ)) = ((width g η) : ℚ) := by exact_mod_cast ((partition hg pos Q) j).size_sum
      simp only [act,↓reduceIte,← Finset.sum_mul,sizes]
      field_simp [show ((width g η) : ℚ) ≠ 0 by exact_mod_cast grid.ne']
    rw [mass] at bal
    simp only [Sparse.siteCoverage,act,↓reduceIte,mul_one,out]
    field_simp [hs.ne']
    linarith
  · have zero (k : Fin ((partition hg pos Q) j).groups) : x (bid (.inr ⟨j,k⟩)) = 0 := by
      have e := hb ⟨j,k⟩
      change _ + _ = (if 0 < ((model g)).gain j then _ else 0) at e
      rw [ite_eq_right act] at e
      linarith [st.nonneg (bid (.inr ⟨j,k⟩)), st.nonneg (outside (.inr ⟨j,k⟩))]
    simp [Sparse.siteCoverage,act,zero]

theorem budget_of_purchases {t : ℚ} {x : Coarse hg pos Q → ℚ} (st : CoarseStable hg pos Q t x)
    (purchases : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), x (bid (.inr h))) = (scale g η) * (capacityCount g - g.1)) :
    (∑ j, Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x j) = g.1 := by
  have hs := (grid_parameters g hg pos).2.1
  have hj := site_balance hg pos Q st
  have all := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => hj j)
  rw [Fintype.sum_sigma] at purchases
  rw [Finset.sum_add_distrib,← Finset.mul_sum, purchases,← Finset.mul_sum] at all
  change _ = (scale g η) * capacityCount g at all
  apply (mul_left_cancel₀ hs.ne' : ∀ {a b : ℚ}, (scale g η)*a = (scale g η)*b → a=b)
  linear_combination all

theorem expand_contact {t : ℚ} {x : Coarse hg pos Q → ℚ} (press : 0 ≤ t) (st : CoarseStable hg pos Q t x)
    (purchases : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), x (bid (.inr h))) = (scale g η) * (capacityCount g - g.1)) :
    let X := Sparse.expandedAllocation (model g) (scale g η) (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) x
    let C := Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) x
    Expanded.Stable (model g) Fin.val Fin.val (fallback g hg.1) (selected Q) (scale g η) t X ∧
    (∑ j, (Expanded.holdings X).physical (model g) (scale g η) j) = g.1 ∧
    C = (Expanded.holdings X).physical (model g) (scale g η) ∧
    ∀ i j (z : Quote (width g η)), 0 < ((model g)).gain j →
      (Sparse.buyerAcceptsQuote (model g) Fin.val Fin.val (layout hg pos Q) x i j z = true ↔
        (Expanded.market (model g) Fin.val Fin.val).Accepts X (.inl (.inl i)) (bid (Expanded.realBid i j z))) ∧
      (Sparse.siteAcceptsQuote C Fin.val (layout hg pos Q) x i j z = true ↔
        (Expanded.market (model g) Fin.val Fin.val).Accepts X (.inr j) (bid (Expanded.realBid i j z))) := by
  dsimp only
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have geo := geometry hg pos Q
  have listed := lists_real hg pos Q
  have stable := Sparse.expanded_stable geo listed hs.le st
  have cov := funext (Sparse.siteCoverage_eq_physical geo listed grid hs st)
  have budget := budget_of_purchases hg pos Q st purchases
  rw [cov] at budget
  have outsideMin (i : Fin g.numTypes) (j : Fin g.numTargets) :
      Holdings.outsideCost (model g) (fallback g hg.1) i ≤ ((model g)).cost i j (Holdings.endpoint (model g) j) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,hg.1⟩⟩
    exact outsideTarget_min _ _ _
  have contact := Expanded.stableContact stable grid hs press outsideMin budget
  have rep := Sparse.represents_expandedAllocation (model g) (scale g η) (layout hg pos Q) (Sparse.intervalGroups (partition hg pos Q)) x
  exact ⟨stable,budget,cov,fun i j z act => ⟨Sparse.buyerAcceptsQuote_iff (model g) Fin.val Fin.val rep i j z,
    Sparse.siteAcceptsQuote_iff Fin.val Fin.val Fin.val_injective rep contact _ cov i j act z⟩⟩
end GroupMarket

end

-- MarketCapacity

section

/- Shared finite-index transport and quota identities for the emitted lists. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

noncomputable def matching : QuotaMarket.Edge (compile (Query g η Q)) ≃ Signed hg pos Q := Equiv.ofBijective _ (read_bijective hg pos Q)

theorem sum_issued (f : (OfferIndex hg pos Q) → ℚ) (zero : ∀ e, ¬issued hg pos Q e → f e=0) :
    (∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val) = ∑ e, f e := by
  classical
  have iso := (matching hg pos Q).sum_comp (fun y => f y.val)
  have split := Fintype.sum_subtype_add_sum_subtype (issued hg pos Q) f
  have nils : (∑ y : {e : (OfferIndex hg pos Q) // ¬issued hg pos Q e}, f y.val) = 0 := Finset.sum_eq_zero fun y _ => zero y.val y.property
  rw [nils,add_zero] at split
  exact iso.trans split

theorem private_get (h : (Sparse.IntervalGroup (partition hg pos Q))) : (buys (compile (Query g η Q)))[slot hg pos Q (.inr h)]?.getD 0 =
    privateSupply (Query g η Q) (privateCode hg pos Q h) := by
  let r := privateCode hg pos Q h
  have mem : r ∈ privateRows (Query g η Q) := (mem_privateRows hg pos Q r).mpr ⟨h,rfl⟩
  change (_ ++ (privateRows (Query g η Q)).map (privateSupply (Query g η Q)))[g.numTypes+(privateRows (Query g η Q)).idxOf r]?.getD 0 = _
  rw [List.getElem?_append_right (by simp [GameInput.numTypes])]
  simp [GameInput.numTypes,List.getElem?_idxOf mem,r]

theorem real_get (i : Fin g.numTypes) : (buys (compile (Query g η Q)))[slot hg pos Q (.inl i)]?.getD 0 = posSlot (g.prior i) := by
  change (_ ++ (privateRows (Query g η Q)).map _)[i.val]?.getD 0 = _
  rw [List.getElem?_append_left (by rw [List.length_map]; exact i.isLt)]
  change ((g.2.2.map (fun p => posSlot p.1))[i.val]?).getD 0 = _
  simp [GameInput.prior,List.getElem?_eq_getElem i.isLt]
  rfl

theorem private_value (h : (Sparse.IntervalGroup (partition hg pos Q))) : privateSupply (Query g η Q) (privateCode hg pos Q h) =
    ((((partition hg pos Q) h.1).size h.2 : ℕ) : ℚ) * ((scale g η) / (width g η)) := by
  simp only [privateSupply,privateCode,QuotePartition.size,scale,div_eq_mul_inv,one_mul]

theorem issued_real (a : RealIndex (g:=g) (η:=η) Q) : issued hg pos Q (.inl a) ↔ 0 < ((model g)).prior (((layout hg pos Q)).real a).1 := by
  change decide (0 < FixedCoverage.priorAt g (((layout hg pos Q)).real a).1.val) = true ↔ _
  rw [FixedCoverage.prior_eq,decide_eq_true_eq]
  rfl
theorem issued_private (h : (Sparse.IntervalGroup (partition hg pos Q))) : issued hg pos Q (.inr h) ↔ 0 < ((model g)).gain h.1 := by
  change active g h.1.val=true ↔ _
  rw [active_fin,decide_eq_true_eq]

theorem target_count (g : GameInput) : ((sites g).length : ℚ) = capacityCount g := by
  let f := fun j : Fin g.numTargets => 0 < (model g).gain j
  have nd : ((model g).positiveTargets).Nodup := (List.nodup_finRange _).filter _
  have eq : (model g).positiveTargets.toFinset = Finset.univ.filter f := by ext i; simp [Game.positiveTargets,f]
  rw [sites_eq,List.length_map,← List.toFinset_card_of_nodup nd,eq]
  simp [capacityCount,f]

theorem private_total : (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (.inr h)) = (scale g η) * capacityCount g := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  rw [Fintype.sum_sigma,capacityCount,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : Fin ((partition hg pos Q) j).groups, if 0 < ((model g)).gain j then (((partition hg pos Q) j).size k : ℚ)*((scale g η)/(width g η)) else 0) = _
  by_cases act : 0 < ((model g)).gain j
  · have sizes : (∑ k, (((partition hg pos Q) j).size k : ℚ)) = ((width g η) : ℚ) := by exact_mod_cast ((partition hg pos Q) j).size_sum
    simp only [act,↓reduceIte,mul_one,← Finset.sum_mul,sizes]
    field_simp [show ((width g η) : ℚ) ≠ 0 by exact_mod_cast grid.ne']
  · simp [act]

theorem flag (e : (OfferIndex hg pos Q)) : (g.numTypes ≤ slot hg pos Q (((layout hg pos Q)).buyer e)) ↔ e.isRight := by
  cases e with
  | inl a => exact iff_of_false (Nat.not_le.mpr (((layout hg pos Q)).real a).1.isLt) Bool.false_ne_true
  | inr h => exact iff_of_true (Nat.le_add_right ..) rfl

theorem mass_list (e : (OfferIndex hg pos Q)) (ok : issued hg pos Q e) :
    (buys (compile (Query g η Q)))[slot hg pos Q (((layout hg pos Q)).buyer e)]?.getD 0 = (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (((layout hg pos Q)).buyer e) := by
  cases e with
  | inl a =>
    rw [show ((layout hg pos Q)).buyer (.inl a)=Sum.inl (((layout hg pos Q)).real a).1 from rfl,real_get]
    have yes := (issued_real hg pos Q a).mp ok
    exact ite_eq_left (decide_eq_true yes)
  | inr h =>
    rw [show ((layout hg pos Q)).buyer (.inr h)=Sum.inr h from rfl,private_get,private_value]
    exact (ite_eq_left ((issued_private hg pos Q h).mp ok)).symm

include hg pos in
theorem private_sum_list : (∑ i : QuotaMarket.Edge (compile (Query g η Q)), if (compile (Query g η Q)).1 ≤ buyer (compile (Query g η Q)) i then (buys (compile (Query g η Q)))[buyer (compile (Query g η Q)) i]?.getD 0 else 0) = (scale g η) * capacityCount g := by
  let f (e : (OfferIndex hg pos Q)) : ℚ := if e.isRight then (Sparse.mass (model g) (scale g η) (layout hg pos Q)) (((layout hg pos Q)).buyer e) else 0
  calc
    _ = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(bid_fields hg pos Q i).1,mass_list hg pos Q _ ((readEdge hg pos Q) i).property]
      change (if g.numTypes ≤ _ then _ else 0) = _
      simp only [f,flag hg pos Q]
    _ = ∑ e, f e := sum_issued hg pos Q f (by
      rintro (a|h) no
      · rfl
      · have dead := fun yes => no ((issued_private hg pos Q h).mpr yes)
        exact ite_eq_right dead)
    _ = _ := by simp [f,Fintype.sum_sum_type,Sparse.Layout.buyer,private_total hg pos Q]
end GroupMarket

end

-- ValidCompiler

section

/- Strictly positive list slots, distinct ordinary ranks and the interior private budget. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

theorem inv_correct {q : ℚ} (h : 0 ≤ q) : positiveInverse q = q⁻¹ := by
  have hn := Rat.num_nonneg.mpr h
  have hn' : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  calc
    _ = (q.den : ℚ)/(q.num:ℚ) := by simp [positiveInverse,hn']
    _ = ((q.num : ℚ)/q.den)⁻¹ := (inv_div ..).symm
    _ = _ := by rw [Rat.num_div_den]

theorem rate_get (j : Fin g.numTargets) : (rates (compile (Query g η Q)))[j.val]?.getD 0 =
    if 0 < ((model g)).gain j then (((model g)).gain j)⁻¹ else 1 := by
  change (((List.range g.numTargets).map (rate g))[j.val]?).getD 0 = _
  simp only [FlowMachine.range_map,List.getElem?_ofFn,j.isLt,↓reduceDIte,Option.getD_some]
  simp only [rate,active_fin,decide_eq_true_eq]
  have d : FixedCoverage.delta g j = ((model g)).gain j := FixedCoverage.delta_eq g j
  rw [d]
  split
  · exact inv_correct (le_of_lt ‹_›)
  · rfl

theorem slot_lt (b : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q))) : slot hg pos Q b < (buys (compile (Query g η Q))).length := by
  have len : (buys (compile (Query g η Q))).length=g.numTypes+(privateRows (Query g η Q)).length := by simp [buys,compile,GameInput.numTypes]
  rw [len]
  cases b with
  | inl i => exact lt_of_lt_of_le i.isLt (Nat.le_add_right ..)
  | inr h =>
    apply Nat.add_lt_add_left
    exact List.idxOf_lt_length_of_mem ((mem_privateRows hg pos Q _).mpr ⟨h,rfl⟩)

include hg pos in
theorem valid_compiler (nd : ¬((model g)).DirectCase) : QuotaMarket.Valid (compile (Query g η Q)) := by
  obtain ⟨grid,hs,-⟩ := grid_parameters g hg pos
  have bounds : 0 < g.1 ∧ g.1 < (sites g).length := by
    rw [sites_eq,List.length_map]
    change ¬(g.1=0 ∨ g.1=g.numTargets ∨ ((model g)).positiveTargets.length ≤ g.1) at nd
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a m
    change a ∈ List.map _ _ ++ List.map _ _ at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      by_cases yes : 0<p.1 <;> simp [posSlot,yes]
    · obtain ⟨r,inside,rfl⟩ := List.mem_map.mp m
      obtain ⟨h,rfl⟩ := (mem_privateRows hg pos Q r).mp inside
      rw [private_value hg pos Q]
      apply mul_pos _ (div_pos hs (by exact_mod_cast grid))
      exact_mod_cast Nat.sub_pos_of_lt (((partition hg pos Q) h.1).lo_lt_hi h.2)
  · intro a mem
    change a ∈ (List.range g.numTargets).map _ at mem
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mem
    let k : Fin g.numTargets := ⟨j,List.mem_range.mp m⟩
    change 0 < rate g k.val
    simp only [rate,active_fin,decide_eq_true_eq,show FixedCoverage.delta g k=((model g)).gain k from FixedCoverage.delta_eq g k]
    split
    · exact (inv_correct (le_of_lt ‹_›)).symm ▸ inv_pos.mpr ‹_›
    · exact zero_lt_one
  · intro i
    have eq := bid_fields hg pos Q i
    rw [eq.1,eq.2.1]
    exact ⟨slot_lt hg pos Q _,by simp [rates,compile]⟩
  · intro i j diff owner
    refine ⟨fun eq => diff (board_rank_inj hg pos Q eq),?_⟩
    rw [(bid_fields hg pos Q i).1,(bid_fields hg pos Q j).1] at owner
    have same := slot_inj hg pos Q owner
    rw [(bid_fields hg pos Q i).1]
    cases ei : ((readEdge hg pos Q) i).val with
    | inl a => exact (((layout hg pos Q)).real a).1.isLt
    | inr h =>
      exfalso
      cases ej : ((readEdge hg pos Q) j).val with
      | inl a => rw [ei,ej] at same; contradiction
      | inr k =>
        have eq : h=k := Sum.inr.inj (by simpa only [ei,ej,Sparse.Layout.buyer] using same : (Sum.inr h : Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))=.inr k)
        exact diff ((read_bijective hg pos Q).injective (Subtype.ext (ei.trans ((congrArg Sum.inr eq).trans ej.symm))))
  · exact mul_pos hs (sub_pos.mpr (by exact_mod_cast bounds.2))
  · rw [private_sum_list hg pos Q,← target_count]
    change (scale g η)*(_-_) < (scale g η)*_
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (by exact_mod_cast bounds.1)) hs
end GroupMarket

end

-- FlatLift

section

/- Pull back every flat stable contact, extending discarded zero-mass bids
by zero and reconstructing the true outside and vacancy holdings. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buys rates buyer site edgeVal)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)

section
open Classical in
noncomputable def pulled (a : List ℚ) (e : (OfferIndex hg pos Q)) : ℚ :=
  if h : issued hg pos Q e then edgeVal a ((matching hg pos Q).symm ⟨e,h⟩) else 0
theorem pulled_read (a : List ℚ) (i : QuotaMarket.Edge (compile (Query g η Q))) : pulled hg pos Q a ((readEdge hg pos Q) i).val = edgeVal a i := by
  simp only [pulled,dite_eq_left ((readEdge hg pos Q) i).property]
  exact congrArg (edgeVal a) ((matching hg pos Q).symm_apply_apply i)
theorem pulled_dead (a : List ℚ) (e : (OfferIndex hg pos Q)) (no : ¬issued hg pos Q e) : pulled hg pos Q a e=0 := dite_eq_right no
noncomputable def allocation (t : ℚ) (a : List ℚ) : Coarse hg pos Q → ℚ
  | .inl e => pulled hg pos Q a e
  | .inr (.inl b) => (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b - spent (z:=(compile (Query g η Q))) a (slot hg pos Q b)
  | .inr (.inr j) => t*Expanded.siteRate (model g) j - sold (z:=(compile (Query g η Q))) a j.val

theorem site_active (e : (OfferIndex hg pos Q)) (ok : issued hg pos Q e) : 0 < ((model g)).gain (((layout hg pos Q)).site e) := by
  cases e with
  | inr h => exact (issued_private hg pos Q h).mp ok
  | inl a =>
    have h := (lists_real hg pos Q (((layout hg pos Q)).real a)).mp ⟨a,rfl⟩
    exact ((Expanded.retained_real ..).mp h).1.1

theorem grouped_spent (a : List ℚ) (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) :
    (∑ e : (OfferIndex hg pos Q), if ((layout hg pos Q)).buyer e=b then pulled hg pos Q a e else 0) = spent (z:=(compile (Query g η Q))) a (slot hg pos Q b) := by
  rw [← sum_issued hg pos Q _ (fun e no => by simp [pulled_dead hg pos Q a e no])]
  apply Finset.sum_congr rfl
  intro i _
  rw [pulled_read,(bid_fields hg pos Q i).1]
  simp only [(slot_inj hg pos Q).eq_iff]

theorem grouped_sold (a : List ℚ) (j : Fin g.numTargets) :
    (∑ e : (OfferIndex hg pos Q), if ((layout hg pos Q)).site e=j then pulled hg pos Q a e else 0) = sold (z:=(compile (Query g η Q))) a j.val := by
  rw [← sum_issued hg pos Q _ (fun e no => by simp [pulled_dead hg pos Q a e no])]
  apply Finset.sum_congr rfl
  intro i _
  rw [pulled_read,(bid_fields hg pos Q i).2.1]
  simp only [Fin.val_inj]

theorem grouped_purchases {t : ℚ} {a : List ℚ} (c : FlatContact (compile (Query g η Q)) t a) :
    (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), allocation hg pos Q t a (bid (.inr h))) = (scale g η)*(capacityCount g - g.1) := by
  let f (e : (OfferIndex hg pos Q)) := if e.isRight then pulled hg pos Q a e else 0
  have paid : (∑ e, f e) = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), if (compile (Query g η Q)).1 ≤ buyer (compile (Query g η Q)) i then edgeVal a i else 0 := by
    rw [← sum_issued hg pos Q _ (fun e no => by simp [f,pulled_dead hg pos Q a e no])]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,pulled_read,(bid_fields hg pos Q i).1]
    change (if _ then _ else _) = if g.numTypes ≤ _ then _ else _
    simp only [flag hg pos Q]
  have budget := paid.trans c.2.2.2.2.1
  change (∑ h : (Sparse.IntervalGroup (partition hg pos Q)), pulled hg pos Q a (.inr h)) = _
  simpa [f,Fintype.sum_sum_type,QuotaMarket.target,compile,target_count] using budget

theorem mass_nonneg (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) : 0 ≤ (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b := by
  cases b with
  | inl i => exact (model_valid hg).prior_nonneg i
  | inr h =>
    change 0 ≤ if 0 < ((model g)).gain h.1 then (((partition hg pos Q) h.1).size h.2:ℚ)*((scale g η) / width g η) else 0
    split
    · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (grid_parameters g hg pos).2.1.le (Nat.cast_nonneg _))
    · rfl

theorem bought_nonneg {t a} (c : FlatContact (compile (Query g η Q)) t a) (e : (OfferIndex hg pos Q)) : 0 ≤ pulled hg pos Q a e := by
  unfold pulled
  split
  · exact c.2.1 _
  · rfl

theorem spend_bound {t a} (c : FlatContact (compile (Query g η Q)) t a) (b : (Fin g.numTypes ⊕ (Sparse.IntervalGroup (partition hg pos Q)))) :
    spent (z:=(compile (Query g η Q))) a (slot hg pos Q b) ≤ (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b := by
  by_cases used : ∃ i : QuotaMarket.Edge (compile (Query g η Q)), ((layout hg pos Q)).buyer ((readEdge hg pos Q) i).val=b
  · obtain ⟨i,rfl⟩ := used
    exact (c.2.2.1 _).trans_eq (mass_list hg pos Q _ ((readEdge hg pos Q) i).property)
  · have zero : spent (z:=(compile (Query g η Q))) a (slot hg pos Q b)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [(bid_fields hg pos Q i).1,ite_eq_right (fun eq => used ⟨i,slot_inj hg pos Q eq⟩)]
    rw [zero]
    exact mass_nonneg hg pos Q b

include hg pos in
theorem sale_bound {t a} (c : FlatContact (compile (Query g η Q)) t a) (j : Fin g.numTargets) :
    sold (z:=(compile (Query g η Q))) a j.val ≤ t*Expanded.siteRate (model g) j := by
  by_cases act : 0 < ((model g)).gain j
  · have h := c.2.2.2.1 j.val
    change sold (z:=(compile (Query g η Q))) a j.val ≤ t*(rates (compile (Query g η Q)))[j.val]?.getD 0 at h
    simpa only [rate_get Q j,act,↓reduceIte,Expanded.siteRate,one_div] using h
  · have zero : sold (z:=(compile (Query g η Q))) a j.val=0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      intro eq
      rw [(bid_fields hg pos Q i).2.1] at eq
      exact act ((Fin.ext eq : ((layout hg pos Q)).site ((readEdge hg pos Q) i).val=j) ▸ site_active hg pos Q _ ((readEdge hg pos Q) i).property)
    simp [zero,Expanded.siteRate,act]

theorem lifted_stable {t a} (c : FlatContact (compile (Query g η Q)) t a) : CoarseStable hg pos Q t (allocation hg pos Q t a) := by
  let x := allocation hg pos Q t a
  have nonneg : ∀ r, 0 ≤ x r := by
    rintro (e|b|j)
    · exact bought_nonneg hg pos Q c e
    · exact sub_nonneg.mpr (spend_bound hg pos Q c b)
    · exact sub_nonneg.mpr (sale_bound hg pos Q c j)
  refine ⟨nonneg,?_,?_,?_⟩
  · rintro (b|j)
    · change (∑ r : Coarse hg pos Q, if Sum.inl b ∈ ((layout hg pos Q)).ends r then x r else 0) = (Sparse.mass (model g) (scale g η) (layout hg pos Q)) b
      have eq := grouped_spent hg pos Q a b
      simp only [Fintype.sum_sum_type] at eq
      simp [Fintype.sum_sum_type,Sparse.Layout.ends,x,allocation,eq_comm (a:=b)]
      linarith
    · change (∑ r : Coarse hg pos Q, if Sum.inr j ∈ ((layout hg pos Q)).ends r then x r else 0) = Expanded.siteRate (model g) j*t
      have eq := grouped_sold hg pos Q a j
      simp only [Fintype.sum_sum_type] at eq
      simp [Fintype.sum_sum_type,Sparse.Layout.ends,x,allocation,eq_comm (a:=j)]
      linarith
  · rintro ((a'|h)|v) deg positive
    · exact ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).mem_retainedRecords.mpr (Sparse.real_retained ..)
    · apply ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).mem_retainedRecords.mpr
      apply (Sparse.group_retained ..).mpr
      by_contra dead
      exact positive.ne' (pulled_dead hg pos Q a _ (fun ok => dead ((issued_private hg pos Q h).mp ok)))
    · change (((layout hg pos Q)).ends (.inr v)).card=2 at deg
      simp [Sparse.Layout.ends] at deg
  · intro r ret block
    obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp ret
    have leftEnd := block.2 (.inl (((layout hg pos Q)).buyer e)) (by simp [Sparse.book,Sparse.market,Sparse.Layout.ends])
    have rightEnd := block.2 (.inr (((layout hg pos Q)).site e)) (by simp [Sparse.book,Sparse.market,Sparse.Layout.ends])
    have buyerReject (i : QuotaMarket.Edge (compile (Query g η Q))) (ei : ((readEdge hg pos Q) i).val=e)
        (full : spent (z:=(compile (Query g η Q))) a (buyer (compile (Query g η Q)) i) = (buys (compile (Query g η Q)))[buyer (compile (Query g η Q)) i]?.getD 0)
        (worse : ∀ j : QuotaMarket.Edge (compile (Query g η Q)), buyer (compile (Query g η Q)) j=buyer (compile (Query g η Q)) i → QuotaMarket.rank (compile (Query g η Q)) i<QuotaMarket.rank (compile (Query g η Q)) j → edgeVal a j=0) : False := by
      obtain ⟨r,inc,prio,hp⟩ := leftEnd
      rcases r with f|v
      · change (Sum.inl (((layout hg pos Q)).buyer e)) ∈ ((layout hg pos Q)).ends (.inl f) at inc
        have same : ((layout hg pos Q)).buyer e=((layout hg pos Q)).buyer f := by simpa [Sparse.Layout.ends] using inc
        by_cases ok : issued hg pos Q f
        · obtain ⟨j,hj⟩ := (read_bijective hg pos Q).surjective ⟨f,ok⟩
          have ej : ((readEdge hg pos Q) j).val=f := congrArg Subtype.val hj
          have pref := board_preference hg pos Q i j (.inl (((layout hg pos Q)).buyer e)) (by rw [ei,ej]; exact prio)
          have val := worse j (by rw [(bid_fields hg pos Q j).1,(bid_fields hg pos Q i).1,ei,ej,same]) pref
          exact hp.ne' (show pulled hg pos Q a f=0 by rw [←ej,pulled_read]; exact val)
        · exact hp.ne' (pulled_dead hg pos Q a f ok)
      · have same : Sum.inl (((layout hg pos Q)).buyer e)=v := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inr v) from inc)
        subst v
        rw [(bid_fields hg pos Q i).1,mass_list hg pos Q _ ((readEdge hg pos Q) i).property,ei] at full
        exact hp.ne' (sub_eq_zero.mpr full.symm)
    by_cases ok : issued hg pos Q e
    · obtain ⟨i,hi⟩ := (read_bijective hg pos Q).surjective ⟨e,ok⟩
      have ei := congrArg Subtype.val hi
      rcases c.2.2.2.2.2 i with ⟨full,worse⟩|⟨full,worse⟩
      · exact buyerReject i ei full worse
      · obtain ⟨r,inc,prio,hp⟩ := rightEnd
        rcases r with f|v
        · have same : ((layout hg pos Q)).site e=((layout hg pos Q)).site f := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inl f) from inc)
          by_cases yes : issued hg pos Q f
          · obtain ⟨j,hj⟩ := (read_bijective hg pos Q).surjective ⟨f,yes⟩
            have ej : ((readEdge hg pos Q) j).val=f := congrArg Subtype.val hj
            have pref := board_preference hg pos Q i j (.inr (((layout hg pos Q)).site e)) (by rw [ei,ej]; exact prio)
            have val := worse j (by rw [(bid_fields hg pos Q j).2.1,(bid_fields hg pos Q i).2.1,ei,ej,same]) pref
            exact hp.ne' (show pulled hg pos Q a f=0 by rw [←ej,pulled_read]; exact val)
          · exact hp.ne' (pulled_dead hg pos Q a f yes)
        · have same : Sum.inr (((layout hg pos Q)).site e)=v := by simpa [Sparse.Layout.ends] using (show _ ∈ ((layout hg pos Q)).ends (.inr v) from inc)
          subst v
          have act := site_active hg pos Q e ok
          change sold (z:=(compile (Query g η Q))) a (site (compile (Query g η Q)) i) = t*(rates (compile (Query g η Q)))[site (compile (Query g η Q)) i]?.getD 0 at full
          rw [(bid_fields hg pos Q i).2.1,ei,rate_get Q,ite_eq_left act] at full
          change 0 < t*Expanded.siteRate (model g) (((layout hg pos Q)).site e) - _ at hp
          simp [Expanded.siteRate,act,one_div,full] at hp
    · cases e with
      | inr h =>
        exact ok ((issued_private hg pos Q h).mpr ((Sparse.group_retained ..).mp ‹_ ∈ ((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).retained›))
      | inl a' =>
        let b := (((layout hg pos Q)).real a').1
        have zero : ((model g)).prior b=0 := le_antisymm (le_of_not_gt (fun yes => ok ((issued_real hg pos Q a').mpr yes))) ((model_valid hg).prior_nonneg _)
        obtain ⟨r,inc,_,hp⟩ := leftEnd
        rcases r with f|v
        · have own : ((layout hg pos Q)).buyer f = Sum.inl b := by exact Eq.symm (((Sparse.book (model g) Fin.val Fin.val (layout hg pos Q))).buyer_mem_bid _ _ |>.mp inc)
          cases f with
          | inl k =>
            have same : (((layout hg pos Q)).real k).1=b := Sum.inl.inj own
            exact hp.ne' (pulled_dead hg pos Q a _ (fun yes => by have t' := (issued_real hg pos Q k).mp yes; rw [same,zero] at t'; exact lt_irrefl _ t'))
          | inr h => contradiction
        · have same : Sum.inl (Sum.inl b)=v := by exact Finset.mem_singleton.mp inc
          subst v
          change 0 < ((model g)).prior b - spent (z:=(compile (Query g η Q))) a _ at hp
          rw [zero] at hp
          have nn : 0 ≤ spent (z:=(compile (Query g η Q))) a (slot hg pos Q (.inl b)) := Finset.sum_nonneg (fun i _ => by split <;> first | exact c.2.1 _ | rfl)
          linarith
end
end GroupMarket

end

-- DecodeValues

section

/- Board-list coverage and acceptance decoders. They scan only emitted bids;
the queried real quote can be absent from the selection. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
abbrev Observation := Named × ℚ
def observations (u : ExIn) : List Observation :=
  (addr (0,0,false,0,0,0) (orders u.1)).map fun p => (p.2.2,u.2.2[p.1]?.getD 0)
def amounts (u : ExIn) (p : Named → Bool) := ((observations u).map (fun w => if p w.1 then w.2 else 0)).sum
def positiveReal (u : ExIn) (p : Triple → Bool) := (observations u).any fun w =>
  !(w.1.2.1) && decide (0<w.2) && p w.1.2.2
def privateBought (u : ExIn) (j : ℕ) := amounts u fun n => n.2.1 && decide (siteOf n.2=j)
def coverage (u : ExIn) (j : ℕ) := if active u.1.1.1 j then 1 - (width u.1.1.1 u.1.1.2 : ℚ)*privateBought u j else 0
def decoded (u : ExIn) := (List.range u.1.1.1.numTargets).map (coverage u)
def freeBuyer (u : ExIn) (i : ℕ) := FixedCoverage.priorAt u.1.1.1 i - amounts u (fun n => decide (n.1=i))
def freeSite (u : ExIn) (j : ℕ) := u.2.1 * ((QuotaMarket.rates (compile u.1))[j]?.getD 0) - amounts u (fun n => decide (siteOf n.2=j))
def worseReal (u : ExIn) (r a : Triple) := decide (a.1=r.1) &&
  less (fields false u.1.1 (false,r)) (fields false u.1.1 (false,a))
def lowerTie (r a : Triple) := decide (a.2.1=r.2.1) && decide (a.2.2=r.2.2) && decide (r.1<a.1)
def buyTest (u : ExIn) (r : Triple) := decide (0<freeBuyer u r.1) || positiveReal u (worseReal u r)
def sellTest (u : ExIn) (r : Triple) :=
  let c := coverage u r.2.1
  let p := (r.2.2:ℚ)*scale u.1.1.1 u.1.1.2
  decide (c<p) || (decide (c=p) && (decide (0<freeSite u r.2.1) || positiveReal u (lowerTie r)))
def queryArg (q : CellQuery × ℕ) : ExIn × Triple := (q.1.1.1,q.1.1.2,q.1.2,q.2)
def buyQuery (q : CellQuery × ℕ) := buyTest (queryArg q).1 (queryArg q).2
def sellQuery (q : CellQuery × ℕ) := sellTest (queryArg q).1 (queryArg q).2

end GroupMarket

end

-- DecodeContact

section

/- Exact values read by the list decoder at an arbitrary flat contact. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
open QuotaMarket (buyer site edgeVal)
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
variable (t : ℚ) (a : List ℚ)

theorem observations_eq : observations ((((Query g η Q),t,a) : ExIn)) = List.ofFn (fun i : QuotaMarket.Edge (compile (Query g η Q)) => ((namedAt Q i).2,edgeVal a i)) := by
  apply List.ext_getElem
  · rw [List.length_ofFn]
    simp [observations,addr,compile,QuotaMarket.bids]
  · intro i hi _
    have hi' : i < (orders (Query g η Q)).length := by simpa [observations,addr] using hi
    simp [observations,addr,namedAt,edgeVal,hi']

theorem amounts_eq (p : Named → Bool) : amounts ((((Query g η Q),t,a) : ExIn)) p =
    ∑ i : QuotaMarket.Edge (compile (Query g η Q)), if p (named hg pos Q ((readEdge hg pos Q) i).val) then edgeVal a i else 0 := by
  rw [amounts,observations_eq]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,read_spec]

theorem paid_private (j : Fin g.numTargets) : privateBought ((((Query g η Q),t,a) : ExIn)) j.val =
    ∑ k : Fin ((partition hg pos Q) j).groups, (allocation hg pos Q t a) (bid (.inr ⟨j,k⟩)) := by
  let f (e : (OfferIndex hg pos Q)) := if e.isRight && decide (((layout hg pos Q)).site e=j) then pulled hg pos Q a e else 0
  have coded (e : (OfferIndex hg pos Q)) : (offerCode hg pos Q e).1=e.isRight ∧ siteOf (offerCode hg pos Q e)=(((layout hg pos Q)).site e).val := by cases e <;> exact ⟨rfl,rfl⟩
  calc
    _ = ∑ i : QuotaMarket.Edge (compile (Query g η Q)), f ((readEdge hg pos Q) i).val := by
      rw [privateBought,amounts_eq hg pos Q]
      apply Finset.sum_congr rfl
      intro i _
      simp only [named,coded,f,pulled_read,Fin.val_inj]
    _ = ∑ e, f e := sum_issued hg pos Q f (fun e no => by simp [f,pulled_dead hg pos Q a e no])
    _ = _ := by
      simp only [Fintype.sum_sum_type,f,Sum.isRight_inl,Sum.isRight_inr,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,Finset.sum_const_zero,zero_add,decide_eq_true_eq,Fintype.sum_sigma]
      change (∑ j' : Fin g.numTargets, ∑ k : Fin ((partition hg pos Q) j').groups, if j'=j then pulled hg pos Q a (.inr ⟨j',k⟩) else 0) = _
      rw [Finset.sum_eq_single j]
      · simp [allocation]
      · intro j' _ ne; simp [ne]
      · simp

theorem coverage_eq (c : FlatContact (compile (Query g η Q)) t a) (j : Fin g.numTargets) :
    coverage ((((Query g η Q),t,a) : ExIn)) j.val = Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a) j := by
  have st := lifted_stable hg pos Q c
  have eq := site_balance hg pos Q st j
  have sz := (grid_parameters g hg pos).1
  have sc : ((width g η):ℚ)*(scale g η)=1 := by
    change ((width g η):ℚ)*(1/((width g η):ℚ))=1
    field_simp [show ((width g η):ℚ) ≠ 0 by exact_mod_cast sz.ne']
  by_cases act : 0 < ((model g)).gain j
  · simp only [coverage,active_fin,act,decide_true,↓reduceIte,paid_private hg pos Q]
    simp only [act,↓reduceIte,mul_one] at eq
    linear_combination -((width g η):ℚ)*eq + (1-Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a) j)*(- (sc))
  · simp [coverage,active_fin,act,Sparse.siteCoverage]

theorem positive_iff (p : Triple → Bool) : positiveReal ((((Query g η Q),t,a) : ExIn)) p=true ↔
    ∃ b : (RealIndex (g:=g) (η:=η) Q), 0 < (allocation hg pos Q t a) (bid (.inl b)) ∧ p ((realBook (Query g η Q)).get b)=true := by
  simp only [positiveReal,observations_eq Q t a,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨w,⟨i,rfl⟩,ok⟩
    rw [← read_spec hg pos Q i] at ok
    generalize eq : ((readEdge hg pos Q) i).val=e at ok
    cases e with
    | inl b =>
      have raw : 0<edgeVal a i ∧ p ((realBook (Query g η Q)).get b)=true := by
        simpa [named,offerCode] using ok
      refine ⟨b,?_,raw.2⟩
      change 0 < pulled hg pos Q a (.inl b)
      rw [←eq,pulled_read]
      exact raw.1
    | inr h => simp [named,offerCode] at ok
  · rintro ⟨b,positive,test⟩
    have yes : issued hg pos Q (.inl b) := by
      by_contra no
      exact positive.ne' (pulled_dead hg pos Q a _ no)
    obtain ⟨i,hi⟩ := (read_bijective hg pos Q).surjective ⟨.inl b,yes⟩
    have eq : ((readEdge hg pos Q) i).val = .inl b := congrArg Subtype.val hi
    have hp : 0 < edgeVal a i := by rw [←pulled_read hg pos Q a i,eq]; exact positive
    exact ⟨_,⟨i,rfl⟩,by simp [← read_spec hg pos Q i,eq,named,offerCode,hp]; exact test⟩

set_option maxHeartbeats 1000000 in
theorem free_buyer_eq (i : Fin g.numTypes) : freeBuyer ((((Query g η Q),t,a) : ExIn)) i.val = (allocation hg pos Q t a) (outside (.inl i)) := by
  unfold freeBuyer
  rw [FixedCoverage.prior_eq,amounts_eq hg pos Q]
  change _ - _ = _ - spent (z:=(compile (Query g η Q))) a i.val
  apply congrArg (fun v : ℚ => g.prior i-v)
  apply Finset.sum_congr rfl
  intro k _
  simp only [(bid_fields hg pos Q k).1,named]
  by_cases same : slot hg pos Q (((layout hg pos Q)).buyer ((readEdge hg pos Q) k).val)=i.val <;> simp [same]

set_option maxHeartbeats 1000000 in
theorem free_site_eq (j : Fin g.numTargets) (act : 0 < ((model g)).gain j) :
    freeSite ((((Query g η Q),t,a) : ExIn)) j.val = (allocation hg pos Q t a) (vacancy j) := by
  unfold freeSite
  rw [rate_get Q j,ite_eq_left act,amounts_eq hg pos Q]
  change t * _ - _ = t * Expanded.siteRate (model g) j - sold (z:=(compile (Query g η Q))) a j.val
  simp only [Expanded.siteRate,act,↓reduceIte,one_div]
  apply congrArg (fun v : ℚ => t*(((model g)).gain j)⁻¹-v)
  apply Finset.sum_congr rfl
  intro k _
  have e := bid_fields hg pos Q k
  have code (e : (OfferIndex hg pos Q)) : siteOf (offerCode hg pos Q e)=(((layout hg pos Q)).site e).val := by cases e <;> rfl
  simp only [named,code,e.2.1,decide_eq_true_eq]
end GroupMarket

end

-- DecodeMachine

section

/- Board-list coverage and acceptance decoders. They scan only emitted bids;
the queried real quote can be absent from the selection. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP eqP notP)
variable {A : Type} [BitstringEncoding A]
theorem observationsP : IsPolyTime observations := by
  have s := isPolyTime_fst (α:=In) (β:=ℚ × List ℚ)
  have loc := isPolyTime_fst (α:=ExIn) (β:=ℕ × Ranked)
  have mk := isPolyTime_mapCtx (addrP (0,0,false,0,0,0) (isPolyTime_comp s ordersP)) (isPolyTime_pair
    (sndP (sndP isPolyTime_snd)) (getP 0 (sndP (sndP loc)) (fstP isPolyTime_snd)))
  exact mk
theorem amountsP {u : A → ExIn} {p : A × Named → Bool} (hu : IsPolyTime u) (hp : IsPolyTime p) :
    IsPolyTime (fun x => amounts (u x) (fun n => p (x,n))) := by
  have test := combineP isPolyTime_fst (fstP (isPolyTime_snd (α:=A) (β:=Observation))) hp
  have mapped := isPolyTime_mapCtx (isPolyTime_comp hu observationsP)
    (isPolyTime_ite test (sndP isPolyTime_snd) (isPolyTime_const (0:ℚ)))
  exact isPolyTime_comp (g:=List.sum) mapped RecoveryMachine.ratSum_poly
theorem positiveRealP {u : A → ExIn} {p : A × Triple → Bool} (hu : IsPolyTime u) (hp : IsPolyTime p) :
    IsPolyTime (fun x => positiveReal (u x) (fun r => p (x,r))) := by
  have w := isPolyTime_snd (α:=A) (β:=Observation)
  have e := sndP (fstP w)
  have hit := andP (andP (notP (fstP e)) (PivotMachine.ltP (isPolyTime_const (0:ℚ)) (sndP w)))
    (combineP isPolyTime_fst (sndP e) hp)
  simpa only [positiveReal,List.any_eq_not_all_not] using notP (PinWalk.allP (isPolyTime_comp hu observationsP) (notP hit))

theorem coverageP {u : A → ExIn} {j : A → ℕ} (hu : IsPolyTime u) (hj : IsPolyTime j) :
    IsPolyTime (fun x => coverage (u x) (j x)) := by
  have g := fstP (fstP (fstP hu))
  have n := isPolyTime_snd (α:=A) (β:=Named)
  have b := amountsP hu (andP (fstP (sndP n)) (eqP (isPolyTime_comp (sndP n) siteOfP) (BudgetPadding.left hj)))
  have sz := isPolyTime_comp (isPolyTime_comp (fstP (fstP hu)) widthP) isPolyTime_natToRat
  exact isPolyTime_ite (combineP g hj activeP)
    (isPolyTime_comp (g:=fun v : ℚ × ℚ => v.1-v.2) (isPolyTime_pair (isPolyTime_const (1:ℚ)) (PinWalk.mulP sz b)) isPolyTime_subRat) (isPolyTime_const (0:ℚ))
theorem decodedP : IsPolyTime decoded := isPolyTime_mapCtx
  (BudgetPadding.targetIds (fstP (fstP (isPolyTime_fst (α:=In) (β:=ℚ × List ℚ))))) (coverageP isPolyTime_fst isPolyTime_snd)

theorem anyOr {f h : A → Bool} (a : IsPolyTime f) (b : IsPolyTime h) :
    IsPolyTime (fun x => f x || h x) := combineP a b isPolyTime_or
theorem queryP : IsPolyTime queryArg := by
  have c := isPolyTime_fst (α:=CellQuery) (β:=ℕ)
  exact isPolyTime_pair (fstP (fstP c)) (isPolyTime_pair (sndP (fstP c)) (isPolyTime_pair (sndP c) isPolyTime_snd))
set_option maxHeartbeats 2000000 in
theorem buyQueryP : IsPolyTime buyQuery := by
  have u := isPolyTime_fst (α:=ExIn) (β:=Triple)
  have r := isPolyTime_snd (α:=ExIn) (β:=Triple)
  have n := isPolyTime_snd (α:=ExIn × Triple) (β:=Named)
  have used := amountsP u (eqP (fstP n) (BudgetPadding.left (fstP r)))
  have free := combineP (priorP (fstP (fstP (fstP u))) (fstP r)) used isPolyTime_subRat
  have a := isPolyTime_snd (α:=ExIn × Triple) (β:=Triple)
  have v := BudgetPadding.left (C:=Triple) (fstP (fstP u))
  have pair := BudgetPadding.left (C:=Triple) r
  have hit := andP (eqP (fstP a) (fstP pair)) (lessP
    (fieldsP false v (isPolyTime_pair (isPolyTime_const false) pair))
    (fieldsP false v (isPolyTime_pair (isPolyTime_const false) a)))
  have anyHit := positiveRealP (p:=fun x : (ExIn × Triple) × Triple => worseReal x.1.1 x.1.2 x.2) u hit
  have machine := anyOr (PivotMachine.ltP (isPolyTime_const (0:ℚ)) free) anyHit
  exact isPolyTime_comp (g:=fun x : ExIn × Triple => buyTest x.1 x.2) queryP machine
set_option maxHeartbeats 2000000 in
theorem sellQueryP : IsPolyTime sellQuery := by
  have u := isPolyTime_fst (α:=ExIn) (β:=Triple)
  have r := isPolyTime_snd (α:=ExIn) (β:=Triple)
  have j := fstP (sndP r)
  have z := sndP (sndP r)
  have c := coverageP u j
  have p := PinWalk.mulP (isPolyTime_comp z isPolyTime_natToRat) (isPolyTime_comp (fstP (fstP u)) scaleP)
  have n := isPolyTime_snd (α:=ExIn × Triple) (β:=Named)
  have used := amountsP u (eqP (isPolyTime_comp (sndP n) siteOfP) (BudgetPadding.left j))
  have bd := isPolyTime_comp (fstP u) compileP
  have cap := PinWalk.mulP (fstP (sndP u)) (getP 0 (fstP (sndP (sndP bd))) j)
  have free := combineP cap used isPolyTime_subRat
  have a := isPolyTime_snd (α:=ExIn × Triple) (β:=Triple)
  have ii := BudgetPadding.left (C:=Triple) (fstP r)
  have ord := notP (combineP (fstP a) ii isPolyTime_leNat)
  have test : IsPolyTime (fun x : (ExIn × Triple) × Triple => lowerTie x.1.2 x.2) := by
    simpa only [lowerTie,←decide_not,not_le] using andP
      (andP (eqP (fstP (sndP a)) (BudgetPadding.left j)) (eqP (sndP (sndP a)) (BudgetPadding.left z))) ord
  have anyHit := positiveRealP (p:=fun x : (ExIn × Triple) × Triple => lowerTie x.1.2 x.2) u test
  have machine := anyOr (PivotMachine.ltP c p) (andP (BudgetPadding.ratEqP c p)
    (anyOr (PivotMachine.ltP (isPolyTime_const (0:ℚ)) free) anyHit))
  exact isPolyTime_comp (g:=fun x : ExIn × Triple => sellTest x.1 x.2) queryP machine
end GroupMarket

end

-- ExactTrial

section

/- Local composition for the two exact registered quota-market targets.
The game-theoretic construction is Kintali's; the grouped expansion and sparse
acceptance criteria use the Collins companion. -/
namespace GroupMarket
open Extraction Arxiv.BayesGames Kintali Kintali.QuotaSweep Kintali.ExactRecovery BigOperators
variable {g : GameInput} {η : ℚ} (hg : g.Valid) (pos : 0<η) (Q : Selection)
variable (t : ℚ) (a : List ℚ)

theorem quote_price (z : Quote (width g η)) : (z.val:ℚ)*(scale g η) = price z := by simp [scale,price,div_eq_mul_inv]
theorem real_key (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) (b : Fin g.numTypes) :
    fullKey (fields false (g,η) (false,i.val,j.val,z.val)) =
      Expanded.key (model g) Fin.val Fin.val (.inl (.inl b)) (bid (Expanded.realBid i j z)) := by
  have eq : realCost (g,η) (i.val,j.val,z.val) = Holdings.quoteCost (model g) i j z := by
    change costAt g i.val j.val _ = ((model g)).cost i j _
    rw [quote_price z]
    simp only [costAt,BudgetPadding.pay_eq]
    rfl
  simp only [fields,Bool.false_eq_true,↓reduceIte,eq]
  rfl

theorem buy_spec (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) :
    buyTest ((((Query g η Q),t,a) : ExIn)) (i.val,j.val,z.val) = Sparse.buyerAcceptsQuote (model g) Fin.val Fin.val (layout hg pos Q) (allocation hg pos Q t a) i j z := by
  apply Bool.eq_iff_iff.mpr
  simp only [buyTest,Bool.or_eq_true,decide_eq_true_eq,free_buyer_eq hg pos Q t a i,
    positive_iff hg pos Q t a,Sparse.buyerAcceptsQuote]
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  have fields_eq : (realBook (Query g η Q)).get b = ((((layout hg pos Q)).real b).1.val,(((layout hg pos Q)).real b).2.1.val,(((layout hg pos Q)).real b).2.2.val) := rfl
  simp only [fields_eq,worseReal,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,less_iff,real_key (b:=i)]
  tauto

theorem sell_spec (c : FlatContact (compile (Query g η Q)) t a) (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote (width g η)) (act : 0 < ((model g)).gain j) :
    sellTest ((((Query g η Q),t,a) : ExIn)) (i.val,j.val,z.val) = Sparse.siteAcceptsQuote (Sparse.siteCoverage (model g) (scale g η) (layout hg pos Q) (allocation hg pos Q t a)) Fin.val (layout hg pos Q) (allocation hg pos Q t a) i j z := by
  apply Bool.eq_iff_iff.mpr
  simp only [sellTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,coverage_eq hg pos Q t a c j,
    positive_iff hg pos Q t a,free_site_eq hg pos Q t a j act,quote_price,Sparse.siteAcceptsQuote]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply exists_congr
  intro b
  have fields_eq : (realBook (Query g η Q)).get b = ((((layout hg pos Q)).real b).1.val,(((layout hg pos Q)).real b).2.1.val,(((layout hg pos Q)).real b).2.2.val) := rfl
  simp only [fields_eq,lowerTie,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,Prod.ext_iff]
  tauto

theorem verified_fields : GroupedFields compile decoded buyQuery sellQuery := by
  refine ⟨compileP,decodedP,buyQueryP,sellQueryP,fun g η h p n q => valid_compiler h p q n,?_⟩
  intro g η hg pos _ Q t a c
  have st := lifted_stable hg pos Q c
  obtain ⟨expanded,budget,physical,tests⟩ := expand_contact hg pos Q c.1 st (grouped_purchases hg pos Q c)
  refine ⟨t,_,expanded,budget,?_,?_⟩
  · unfold decoded
    rw [FlowMachine.range_map]
    apply congrArg List.ofFn
    funext j
    exact (coverage_eq hg pos Q t a c j).trans (congrFun physical j)
  · intro i j z eligible
    change (buyTest (((g,η),Q),t,a) (i.val,j.val,z.castSucc.val) = true ↔ _) ∧
      (sellTest (((g,η),Q),t,a) (i.val,j.val,z.castSucc.val) = true ↔ _)
    rw [buy_spec hg pos Q t a i j z.castSucc,sell_spec hg pos Q t a c i j z.castSucc eligible.1]
    exact tests i j z.castSucc eligible.1

theorem game_to_market : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 :=
  board_of_fields verified_fields

end GroupMarket

end

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 := GroupMarket.game_to_market

end BidGrouping
