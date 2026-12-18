import Conjectures.ArxivProblems.BayesSecurity.AllocationStorage

/- Adapted for Goldbach from Open Math Agents PR 167719 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidMarket

section
namespace PinWalk
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
def bits {A : Type} [BitstringEncoding A] (a : A) := (bitEncode a).length
def Height (q : ℚ) (n : ℕ) := q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n
theorem pair_bits {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    bits (a,b) = 2*bits a+1+bits b := by simp [bits,bitEncode_pair,length_delimit]
theorem height_mono {q n m} (h : Height q n) (hn : n ≤ m) : Height q m :=
  let p := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  ⟨h.1.trans p,h.2.trans p⟩
theorem nat_bound (n : ℕ) : n < 2^(bits n) := by
  simpa [bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)
theorem height_bits (q : ℚ) : Height q (bits q) := by
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  have h (k : ℕ) (hk : bits k ≤ bits q) := (nat_bound k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  refine ⟨?_,h _ (by omega)⟩
  rcases le_total 0 q.num with hp|hp
  · rw [show q.num.natAbs=q.num.toNat by omega]; apply h; omega
  · rw [show q.num.natAbs=(-q.num).toNat by omega]; apply h; omega
theorem bits_height {q n} (h : Height q n) : bits q ≤ 7*(n+1)+3 := by
  have lt : 2^n < 2^(n+1) := by apply Nat.pow_lt_pow_right (by decide) (by omega)
  have enc (k : ℕ) (hk : k ≤ 2^n) : bits k ≤ n+1 :=
    encodeNat_length_le_of_lt_two_pow _ _ (hk.trans_lt lt)
  have hn := h.1
  have hp := enc q.num.toNat (by omega)
  have hm := enc (-q.num).toNat (by omega)
  have hd := enc q.den h.2
  have bq := pair_bits q.num q.den
  have bn := pair_bits q.num.toNat (-q.num).toNat
  change bits q=_ at bq
  change bits q.num=_ at bn
  omega
end PinWalk
end

-- PivotMachine
section
namespace PivotMachine
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem eqN {f h : A → ℕ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x=h x)) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_eqNat
theorem leP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x≤h x)) := by
  have hcomp := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
  exact hcomp
theorem ltP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => decide (f x<h x)) := by
  convert isPolyTime_comp (leP hh hf) isPolyTime_not using 1
  funext x; by_cases ht : h x ≤ f x <;> simp [ht,lt_of_not_ge,not_lt_of_ge]
theorem filterCtx {f : A → List B} {p : A × B → Bool} (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).filter (fun r => p (x,r))) := by
  have h := isPolyTime_flatMapCtx hf (isPolyTime_ite hp (isPolyTime_comp isPolyTime_snd isPolyTime_singleton)
    (isPolyTime_const ([] : List B)))
  convert h using 1
  funext x
  generalize f x = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => cases hh : p (x,r) <;> simp [hh,ih]

end PivotMachine
end

-- PinStepCost
section
namespace PinWalk
open BoundedMachine (fstP sndP)
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem allP {l : A → List B} {f : A × B → Bool} (hl : IsPolyTime l) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (l x).all fun b => f (x,b)) := by
  have h := PivotMachine.filterCtx hl (isPolyTime_comp hf isPolyTime_not)
  have w := PivotMachine.eqN (isPolyTime_comp h isPolyTime_listLength) (isPolyTime_const 0)
  convert w using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]
theorem ratLeP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => decide (f a ≤ h a)) := by
  have hcomp := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_leRat
  exact hcomp
theorem mulP {f h : A → ℚ} (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun a => f a * h a) := isPolyTime_comp (isPolyTime_pair hf hh) isPolyTime_mulRat
end PinWalk
end

-- ProfileCheck
section
namespace BudgetPadding
open Arxiv.BayesGames FixedCoverage
open ComplexityTheory PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP lenP andP eqP)
def total (n : ℕ) (f : ℕ → ℚ) := ((List.range n).map f).sum
theorem total_eq (n : ℕ) (f : ℕ → ℚ) : total n f=∑ j : Fin n, f j.val := by
  rw [total,FlowMachine.range_map,List.sum_ofFn]
variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
theorem left {f : A → B} (h : IsPolyTime f) {C : Type} [BitstringEncoding C] :
    IsPolyTime (fun x : A × C => f x.1) := isPolyTime_comp isPolyTime_fst h
theorem sumP {n : A → ℕ} {f : A × ℕ → ℚ} (hn : IsPolyTime (fun x => List.range (n x)))
    (hf : IsPolyTime f) : IsPolyTime (fun x => total (n x) fun i => f (x,i)) :=
  isPolyTime_comp (isPolyTime_mapCtx hn hf) RecoveryMachine.ratSum_poly
end BudgetPadding
end

-- Kintali.StableAllocation
section
open scoped BigOperators
namespace Kintali
/-- Ordinary records have two endpoints. Outside and vacancy records have one
endpoint and rank last there. Smaller ranks are preferred. -/
structure Market (Vertex Record : Type*) [DecidableEq Vertex] where
  ends : Record → Finset Vertex
  rank : Vertex → Record → ℕ
  degree : ∀ e, (ends e).card = 1 ∨ (ends e).card = 2
  rank_injective : ∀ v e f, v ∈ ends e → v ∈ ends f → rank v e = rank v f → e = f
  slack_last : ∀ e, (ends e).card = 1 → ∀ v ∈ ends e, ∀ f, v ∈ ends f →
    f ≠ e → rank v f < rank v e
namespace Market
variable {Vertex Record : Type*} [DecidableEq Vertex]
variable (M : Market Vertex Record)
/-- An incident endpoint accepts a bid when it holds some strictly worse record. -/
def Accepts (allocation : Record → ℚ) (v : Vertex) (e : Record) : Prop :=
  ∃ f, v ∈ M.ends f ∧ M.rank v e < M.rank v f ∧ 0 < allocation f
/-- Both endpoints of an ordinary record accept it. This also tests omitted bids. -/
def Blocks (allocation : Record → ℚ) (e : Record) : Prop :=
  (M.ends e).card = 2 ∧ ∀ v ∈ M.ends e, M.Accepts allocation v e
variable [Fintype Record]
/-- Stability on the retained ordinary bids. Slack records are always available. -/
structure StableOn (retained : Finset Record) (quota : Vertex → ℚ)
    (allocation : Record → ℚ) : Prop where
  nonneg : ∀ e, 0 ≤ allocation e
  balance : ∀ v, (∑ e, if v ∈ M.ends e then allocation e else 0) = quota v
  support : ∀ e, (M.ends e).card = 2 → 0 < allocation e → e ∈ retained
  stable : ∀ e ∈ retained, ¬M.Blocks allocation e
variable {M} {retained : Finset Record} {quota quotaX quotaY : Vertex → ℚ}
variable {x y : Record → ℚ}
omit [Fintype Record] in
theorem rejects_slack (M : Market Vertex Record) {e : Record}
    (he : (M.ends e).card = 1) {v : Vertex} (hv : v ∈ M.ends e) :
    ¬M.Accepts x v e := by
  rintro ⟨f, hfv, hbetter, _⟩
  exact (not_lt_of_ge (M.slack_last e he v hv f hfv (by rintro rfl; exact lt_irrefl _ hbetter)).le)
    hbetter
def Counted (M : Market Vertex Record) (x y : Record → ℚ) (v : Vertex)
    (e : Record) : Prop :=
  v ∈ M.ends e ∧
    ((y e < x e ∧ ¬M.Accepts y v e) ∨ (x e < y e ∧ ¬M.Accepts x v e))
noncomputable def rejectionWeight (M : Market Vertex Record)
    (x y : Record → ℚ) (v : Vertex) (e : Record) : ℚ := by
  classical
  exact if M.Counted x y v e then |x e - y e| else 0
omit [Fintype Record] in
theorem no_opposite_rejections (hx : ∀ e, 0 ≤ x e)
    (hy : ∀ e, 0 ≤ y e) {v : Vertex} {e f : Record}
    (he : v ∈ M.ends e) (hf : v ∈ M.ends f)
    (hxe : y e < x e) (hyf : x f < y f)
    (hre : ¬M.Accepts y v e) (hrf : ¬M.Accepts x v f) : False := by
  have hfe : M.rank v f ≤ M.rank v e :=
    le_of_not_gt (fun h => hre ⟨f, hf, h, (hx f).trans_lt hyf⟩)
  have hef : M.rank v e ≤ M.rank v f :=
    le_of_not_gt (fun h => hrf ⟨e, he, h, (hy e).trans_lt hxe⟩)
  have hef' := M.rank_injective v e f he hf (le_antisymm hef hfe)
  subst f
  exact lt_asymm hxe hyf
/-- Counted rejections have one sign. The imbalance between the two signs
is exactly the change in quota. -/
theorem vertex_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (v : Vertex) :
    2 * (∑ e, M.rejectionWeight x y v e) ≤
      (∑ e, if v ∈ M.ends e then |x e - y e| else 0) + |quotaX v - quotaY v| := by
  classical
  let pos (e : Record) := if v ∈ M.ends e then max (x e - y e) 0 else 0
  let neg (e : Record) := if v ∈ M.ends e then max (y e - x e) 0 else 0
  have hdiff (e : Record) : pos e - neg e =
      (if v ∈ M.ends e then x e else 0) - (if v ∈ M.ends e then y e else 0) := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
    · simp [pos, neg, hv]
  have habs (e : Record) :
      pos e + neg e = if v ∈ M.ends e then |x e - y e| else 0 := by
    by_cases hv : v ∈ M.ends e
    · by_cases h : y e ≤ x e
      · simp [pos, neg, hv, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
          abs_of_nonneg (sub_nonneg.mpr h)]
      · have h' := le_of_not_ge h
        simp [pos, neg, hv, max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h'),
          abs_of_nonpos (sub_nonpos.mpr h')]
    · simp [pos, neg, hv]
  have hbalance : (∑ e, pos e) - (∑ e, neg e) = quotaX v - quotaY v := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib, hx.balance, hy.balance]
  have habssum : (∑ e, if v ∈ M.ends e then |x e - y e| else 0) =
      (∑ e, pos e) + (∑ e, neg e) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [habs]
  by_cases hpositive : ∃ e, v ∈ M.ends e ∧ y e < x e ∧ ¬M.Accepts y v e
  · obtain ⟨f, hf, hxf, hrf⟩ := hpositive
    have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, pos e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, _⟩ | ⟨h, hr⟩
        · simp [rejectionWeight, he, pos, he.1, abs_of_nonneg (sub_nonneg.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
        · exact (no_opposite_rejections hx.nonneg hy.nonneg hf he.1 hxf h hrf hr).elim
      · simpa [rejectionWeight, he, pos] using
          (show 0 ≤ if v ∈ M.ends e then max (x e - y e) 0 else 0 from
            by split <;> simp)
    linarith [le_abs_self (quotaX v - quotaY v)]
  · have hsum : (∑ e, M.rejectionWeight x y v e) ≤ ∑ e, neg e := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : M.Counted x y v e
      · rcases he.2 with ⟨h, hr⟩ | ⟨h, _⟩
        · exact (hpositive ⟨e, he.1, h, hr⟩).elim
        · simp [rejectionWeight, he, neg, he.1, abs_of_nonpos (sub_nonpos.mpr h.le),
            max_eq_left (sub_nonneg.mpr h.le)]
      · simpa [rejectionWeight, he, neg] using
          (show 0 ≤ if v ∈ M.ends e then max (y e - x e) 0 else 0 from
            by split <;> simp)
    linarith [neg_le_abs (quotaX v - quotaY v)]
variable [Fintype Vertex]
theorem record_rejection_bound
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) (e : Record) :
    |x e - y e| ≤ ∑ v, M.rejectionWeight x y v e := by
  classical
  have hnonneg : ∀ v, 0 ≤ M.rejectionWeight x y v e := by
    intro v
    unfold rejectionWeight
    split <;> simp
  rcases lt_trichotomy (y e) (x e) with h | h | h
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts y v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inl ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hy.stable e (hx.support e hcard ((hy.nonneg e).trans_lt h)) ⟨hcard, hn⟩
  · simp [h, Finset.sum_nonneg (fun v _ => hnonneg v)]
  · suffices hrej : ∃ v, v ∈ M.ends e ∧ ¬M.Accepts x v e by
      obtain ⟨v, hv, hr⟩ := hrej
      have hc : M.Counted x y v e := ⟨hv, Or.inr ⟨h, hr⟩⟩
      simpa [rejectionWeight, hc] using
        (Finset.single_le_sum (f := fun v => M.rejectionWeight x y v e)
          (fun v _ => hnonneg v) (Finset.mem_univ v))
    rcases M.degree e with hcard | hcard
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (M.ends e).card)
      exact ⟨v, hv, M.rejects_slack hcard hv⟩
    · by_contra hn
      push Not at hn
      exact hx.stable e (hy.support e hcard ((hx.nonneg e).trans_lt h)) ⟨hcard, hn⟩
/-- The total variation in outside and vacancy records is bounded by the
total variation of the quotas, even when the quotas differ. -/
theorem slack_variation_le
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y) :
    (∑ e, if (M.ends e).card = 1 then |x e - y e| else 0) ≤
      ∑ v, |quotaX v - quotaY v| := by
  classical
  have hlower : (∑ f, |x f - y f|) ≤ ∑ f, ∑ v, M.rejectionWeight x y v f :=
    Finset.sum_le_sum (fun f _ => record_rejection_bound hx hy f)
  have hcount (f : Record) :
      (∑ v, if v ∈ M.ends f then |x f - y f| else 0) =
        ((M.ends f).card : ℚ) * |x f - y f| := by
    rw [← Finset.sum_filter]
    simp
  have hupper : 2 * (∑ f, ∑ v, M.rejectionWeight x y v f) ≤
      (∑ f, ((M.ends f).card : ℚ) * |x f - y f|) + ∑ v, |quotaX v - quotaY v| := by
    calc
      _ = 2 * (∑ v, ∑ f, M.rejectionWeight x y v f) := by rw [Finset.sum_comm]
      _ ≤ ∑ v, ((∑ f, if v ∈ M.ends f then |x f - y f| else 0) +
          |quotaX v - quotaY v|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun v _ => vertex_rejection_bound hx hy v)
      _ = _ := by
        rw [Finset.sum_add_distrib]
        refine congrArg (· + _) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun f _ => hcount f)
  have hsplit (f : Record) : (if (M.ends f).card = 1 then |x f - y f| else 0) =
      2 * |x f - y f| - ((M.ends f).card : ℚ) * |x f - y f| := by
    rcases M.degree f with h | h
    · simp [h]
      linarith
    · simp [h]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith
theorem signed_balance (hx : M.StableOn retained quota x) (side : Vertex → ℚ) :
    (∑ v, side v * quota v) = ∑ e, (∑ v ∈ M.ends e, side v) * x e := by
  calc
    _ = ∑ v, ∑ e, if v ∈ M.ends e then side v * x e else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← hx.balance v, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_mul, ← Finset.sum_filter]
      simp
/-- Orient each ordinary bid between opposite signs. When quotas change
in the direction of the signs, every slack moves in its endpoint's direction.
The market application uses sign −1 for buyers and +1 for sites. -/
theorem signed_slack_change
    (hx : M.StableOn retained quotaX x) (hy : M.StableOn retained quotaY y)
    (side : Vertex → ℚ) (hside : ∀ v, side v = 1 ∨ side v = -1)
    (hcancel : ∀ f, (M.ends f).card = 2 → (∑ v ∈ M.ends f, side v) = 0)
    (hquota : ∀ v, |quotaX v - quotaY v| = side v * (quotaX v - quotaY v))
    {e : Record} {v : Vertex} (he : M.ends e = {v}) :
    |x e - y e| = side v * (x e - y e) := by
  classical
  let signed (f : Record) := (∑ u ∈ M.ends f, side u) * (x f - y f)
  let gap (f : Record) := (if (M.ends f).card = 1 then |x f - y f| else 0) - signed f
  have haccount : (∑ u, |quotaX u - quotaY u|) = ∑ f, signed f := by
    simp_rw [hquota, mul_sub]
    rw [Finset.sum_sub_distrib, signed_balance hx, signed_balance hy, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    exact (mul_sub _ _ _).symm
  have hnonneg (f : Record) : 0 ≤ gap f := by
    rcases M.degree f with h | h
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
      rcases hside u with hs | hs
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using le_abs_self (x f - y f)
      · simpa [gap, signed, h, hu, hs, sub_nonneg] using neg_le_abs (x f - y f)
    · simp [gap, signed, h, hcancel f h]
  have htotal : (∑ f, gap f) ≤ 0 := by
    dsimp only [gap]
    rw [Finset.sum_sub_distrib, ← haccount]
    exact sub_nonpos.mpr (slack_variation_le hx hy)
  have hgap : gap e = 0 := le_antisymm
    ((Finset.single_le_sum (fun f _ => hnonneg f) (Finset.mem_univ e)).trans htotal) (hnonneg e)
  apply sub_eq_zero.mp
  simpa [gap, signed, he] using hgap
end Market
end Kintali
end

-- Kintali.ContactComparison
section
open scoped BigOperators
namespace Kintali
namespace Market
variable {Vertex Record Site : Type*}
variable [DecidableEq Vertex] [Fintype Record] [Fintype Vertex]
variable {M : Market Vertex Record}
/-- At variable pressure, buyer masses stay fixed and site quotas increase
linearly with pressure. Kintali uses rate `1 / dⱼ` at site `j`. -/
def pressureQuota (isSite : Vertex → Bool) (rate mass : Vertex → ℚ)
    (pressure : ℚ) (v : Vertex) : ℚ :=
  if isSite v then rate v * pressure else mass v
/-- Each site's private buyers have combined mass σ. Coverage equals
the sum of their outside balances divided by σ. -/
def coverage (outside : Site → Finset Record) (σ : ℚ)
    (allocation : Record → ℚ) (j : Site) : ℚ :=
  (∑ e ∈ outside j, allocation e) / σ
/-- Give sites sign +1 and buyers sign −1. A zero sum on a two-ended
record says that it is an ordinary buyer–site bid. -/
def side (isSite : Vertex → Bool) (v : Vertex) : ℚ :=
  if isSite v then 1 else -1
/-- Increasing all site quotas can only decrease each buyer's outside
balance. Apply this to the private buyers to compare coverage. -/
theorem coverage_antitone
    {retained : Finset Record} {x y : Record → ℚ} {low high σ : ℚ}
    {isSite : Vertex → Bool} {rate mass : Vertex → ℚ}
    {outside : Site → Finset Record}
    (hBipartite : ∀ e, (M.ends e).card = 2 → (∑ v ∈ M.ends e, side isSite v) = 0)
    (hRate : ∀ v, 0 ≤ rate v) (hPressure : low ≤ high) (hσ : 0 < σ)
    (hOutside : ∀ j e, e ∈ outside j → ∃ v, isSite v = false ∧ M.ends e = {v})
    (hx : M.StableOn retained (pressureQuota isSite rate mass high) x)
    (hy : M.StableOn retained (pressureQuota isSite rate mass low) y) :
    coverage outside σ x ≤ coverage outside σ y := by
  have hSide (v : Vertex) : side isSite v = 1 ∨ side isSite v = -1 := by
    cases h : isSite v <;> simp [side, h]
  have hQuota (v : Vertex) :
      |pressureQuota isSite rate mass high v - pressureQuota isSite rate mass low v| =
        side isSite v * (pressureQuota isSite rate mass high v -
          pressureQuota isSite rate mass low v) := by
    cases h : isSite v
    · simp [pressureQuota, side, h]
    · have hm := mul_le_mul_of_nonneg_left hPressure (hRate v)
      simp [pressureQuota, side, h, abs_of_nonneg (sub_nonneg.mpr hm)]
  intro j
  apply div_le_div_of_nonneg_right _ hσ.le
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨v, hv, hvend⟩ := hOutside j e he
  have hSlack := signed_slack_change hx hy (side isSite) hSide hBipartite hQuota hvend
  simp [side, hv] at hSlack
  linarith [le_abs_self (x e - y e)]
variable [DecidableEq Record]
end Market
end Kintali
end

-- Kintali.QuotaSweep.Choices
section
open scoped BigOperators
namespace Kintali.QuotaSweep
abbrev Vertex (B S : Type*) := B ⊕ S
abbrev Record (B S E : Type*) := E ⊕ (B ⊕ S)
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
abbrev bid (e : E) : Record B S E := .inl e
abbrev outside (b : B) : Record B S E := .inr (.inl b)
abbrev vacancy (s : S) : Record B S E := .inr (.inr s)
/-- The ordinal market together with its buyer and site indices. Its record
list can contain precisely the grouped private bids retained in the book. -/
structure Book (B S E : Type*) [DecidableEq B] [DecidableEq S] [DecidableEq E] where
  market : Market (Vertex B S) (Record B S E)
  buyer : E → B
  site : E → S
  ends_bid : ∀ e, market.ends (bid e) = {.inl (buyer e), .inr (site e)}
  ends_outside : ∀ b, market.ends (outside b) = {.inl b}
  ends_vacancy : ∀ s, market.ends (vacancy s) = {.inr s}
  records : List (Record B S E)
  complete : ∀ e, e ∈ records
  retained : Finset E
namespace Book
variable (K : Book B S E)
/-- The ordinary bids admitted by this restriction. -/
def retainedRecords : Finset (Record B S E) :=
  K.retained.map ⟨bid, Sum.inl_injective⟩
@[simp] theorem mem_retainedRecords {e : E} :
    bid e ∈ K.retainedRecords ↔ e ∈ K.retained := by
  simp [retainedRecords]
@[simp] theorem buyer_mem_bid (b : B) (e : E) :
    Sum.inl b ∈ K.market.ends (bid e) ↔ b = K.buyer e := by simp [K.ends_bid]
@[simp] theorem site_mem_bid (s : S) (e : E) :
    Sum.inr s ∈ K.market.ends (bid e) ↔ s = K.site e := by simp [K.ends_bid]
@[simp] theorem bid_degree (e : E) : (K.market.ends (bid e)).card = 2 := by
  simp [K.ends_bid]
/-- Executable strict acceptance test, including an outside balance. -/
def accepts (x : Record B S E → ℚ) (v : Vertex B S) (e : Record B S E) : Bool :=
  K.records.any fun f => decide (v ∈ K.market.ends f ∧ K.market.rank v e < K.market.rank v f ∧
    0 < x f)
@[simp] theorem accepts_iff {x : Record B S E → ℚ} {v : Vertex B S} {e : Record B S E} :
    K.accepts x v e = true ↔ K.market.Accepts x v e := by
  simp [accepts, Market.Accepts, K.complete]
def holdings (x : Record B S E → ℚ) (b : B) : List (Record B S E) :=
  K.records.filter fun e => decide (.inl b ∈ K.market.ends e ∧ 0 < x e)
@[simp] theorem mem_holdings {x : Record B S E → ℚ} {b : B} {e : Record B S E} :
    e ∈ K.holdings x b ↔ Sum.inl b ∈ K.market.ends e ∧ 0 < x e := by
  simp [holdings, K.complete]
/-- A buyer releases its worst positive record. The fallback covers a buyer
of mass zero, which the short paper removes before running the sweep. -/
def worst (x : Record B S E → ℚ) (b : B) : Record B S E :=
  ((K.holdings x b).argmax (K.market.rank (.inl b))).getD (outside b)
def offers (x : Record B S E → ℚ) (s : S) : List (Record B S E) :=
  K.records.filter fun r => match r with
    | .inl e => decide (e ∈ K.retained ∧ K.site e = s) && K.accepts x (.inl (K.buyer e)) (bid e)
    | .inr _ => false
@[simp] theorem bid_mem_offers {x : Record B S E → ℚ} {s : S} {e : E} :
    bid e ∈ K.offers x s ↔ e ∈ K.retained ∧ K.site e = s ∧
      K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  simp [offers, K.complete, and_assoc]
@[simp] theorem slack_not_mem_offers (x : Record B S E → ℚ) (s : S) (v : Vertex B S) :
    Sum.inr v ∉ K.offers x s := by simp [offers]
/-- A site increases its best buyer-accepted ordinary bid, or its vacancy. -/
def proposal (x : Record B S E → ℚ) (s : S) : Record B S E :=
  ((K.offers x s).argmin (K.market.rank (.inr s))).getD (vacancy s)
theorem worst_mem {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) : K.worst x b ∈ K.holdings x b := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.argmax_mem (m := f) (Option.mem_def.mpr h)
theorem worst_rank {x : Record B S E → ℚ} {b : B} {e : Record B S E}
    (he : e ∈ K.holdings x b) :
    K.market.rank (.inl b) e ≤ K.market.rank (.inl b) (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [List.argmax_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmax he (Option.mem_def.mpr h)
theorem worst_incident (x : Record B S E → ℚ) (b : B) :
    Sum.inl b ∈ K.market.ends (K.worst x b) := by
  unfold worst
  cases h : (K.holdings x b).argmax (K.market.rank (.inl b)) with
  | none => simp [K.ends_outside]
  | some f => exact (K.mem_holdings.mp (List.argmax_mem (Option.mem_def.mpr h))).1
theorem rejects_worst (x : Record B S E → ℚ) (b : B) :
    ¬K.market.Accepts x (.inl b) (K.worst x b) := by
  rintro ⟨e, hinc, hlt, hpos⟩
  exact (K.worst_rank (K.mem_holdings.mpr ⟨hinc, hpos⟩)).not_gt hlt
theorem proposal_cases (x : Record B S E → ℚ) (s : S) :
    K.proposal x s ∈ K.offers x s ∨ K.proposal x s = vacancy s := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => exact Or.inr rfl
  | some f => exact Or.inl (List.argmin_mem (Option.mem_def.mpr h))
theorem proposal_rank {x : Record B S E → ℚ} {s : S} {e : Record B S E}
    (he : e ∈ K.offers x s) :
    K.market.rank (.inr s) (K.proposal x s) ≤ K.market.rank (.inr s) e := by
  unfold proposal
  cases h : (K.offers x s).argmin (K.market.rank (.inr s)) with
  | none => simp [List.argmin_eq_none.mp h] at he
  | some f => exact List.le_of_mem_argmin he (Option.mem_def.mpr h)
theorem proposal_bid {x : Record B S E → ℚ} {s : S} {e : E}
    (h : K.proposal x s = bid e) :
    e ∈ K.retained ∧ K.site e = s ∧ K.market.Accepts x (.inl (K.buyer e)) (bid e) := by
  rcases K.proposal_cases x s with hoff | hvac
  · apply K.bid_mem_offers.mp
    simpa [h] using hoff
  · simp [h] at hvac
theorem proposal_incident (x : Record B S E → ℚ) (s : S) :
    Sum.inr s ∈ K.market.ends (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      exact (K.site_mem_bid s e).mpr he.2.1.symm
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy]
end Book
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.Routing
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Extend the routing function by an absorbing terminal. -/
def advance (next : V → Option V) (u : Option V) : Option V := u.bind next
/-- A bounded decidable test for a positive return time. -/
def cyclic (next : V → Option V) (u : V) : Bool :=
  decide (∃ n : Fin (Fintype.card (Option V)),
    (advance next)^[n.val + 1] (some u) = some u)
theorem cyclic_iff {next : V → Option V} {u : V} :
    cyclic next u = true ↔ some u ∈ periodicPts (advance next) := by
  simp only [cyclic, decide_eq_true_eq]
  constructor
  · rintro ⟨n, h⟩
    exact mk_mem_periodicPts (Nat.succ_pos _) h
  · intro h
    let p := minimalPeriod (advance next) (some u)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts h
    have hb : p ≤ Fintype.card (Option V) := minimalPeriod_le_card
    refine ⟨⟨p - 1, by omega⟩, ?_⟩
    change (advance next)^[p - 1 + 1] (some u) = some u
    rw [Nat.sub_add_cancel hp]
    exact isPeriodicPt_minimalPeriod _ _
/-- After at most the number of vertices, any orbit is periodic, including
an orbit absorbed at the terminal. -/
theorem periodic_after_card {W : Type*} [Fintype W] (f : W → W) (a : W) :
    f^[Fintype.card W] a ∈ periodicPts f := by
  let N := Fintype.card W
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) => f^[k.val] a) (by simp [N])
  have pair {i j : Fin (N + 1)} (hlt : i < j) (hij : f^[i.val] a = f^[j.val] a) :
      f^[N] a ∈ periodicPts f := by
    have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] a) := by
      change f^[j.val - i.val] (f^[i.val] a) = f^[i.val] a
      rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← hij]
    have hi : i.val ≤ N := by omega
    rw [← Nat.sub_add_cancel hi, iterate_add_apply]
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) (hp.apply_iterate _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact pair h heq
  · exact pair h heq.symm
def incoming (next : V → Option V) (q : V → ℚ) (v : V) : ℚ :=
  ∑ u, if next u = some v then q u else 0
/-- The rate arriving after exactly `k` arcs. This formula visits each
initial vertex once for the requested destination. -/
def arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) : ℚ :=
  ∑ u, if (advance next)^[k] (some u) = some v then inject u else 0
@[simp] theorem arrival_zero (next : V → Option V) (inject : V → ℚ) (v : V) :
    arrival next inject 0 v = inject v := by simp [arrival]
theorem incoming_arrival (next : V → Option V) (inject : V → ℚ) (k : ℕ) (v : V) :
    incoming next (arrival next inject k) v = arrival next inject (k + 1) v := by
  unfold incoming arrival
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [iterate_succ_apply']
  cases h : (advance next)^[k] (some a) with
  | none => simp [advance]
  | some b =>
    rw [Finset.sum_eq_single b]
    · by_cases hn : next b = some v <;> simp [advance, hn]
    · intro z _ hzb
      simp [Ne.symm hzb]
    · simp
/-- Total outgoing rates along the paths from each injection, evaluated
for at most the number of vertices including the terminal. -/
def pathRate (next : V → Option V) (inject : V → ℚ) (v : V) : ℚ :=
  ∑ k ∈ Finset.range (Fintype.card (Option V)), arrival next inject k v
theorem path_nonneg {next : V → Option V} {inject : V → ℚ} (h : ∀ u, 0 ≤ inject u) (v : V) :
    0 ≤ pathRate next inject v := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun u _ => by split <;> simp_all
theorem path_conservation {next : V → Option V} (h : ∀ v, cyclic next v ≠ true)
    (inject : V → ℚ) (v : V) :
    pathRate next inject v = inject v + incoming next (pathRate next inject) v := by
  let N := Fintype.card (Option V)
  have hfinal (a : V) : (advance next)^[N] (some a) ≠ some v := by
    intro heq
    exact h v (cyclic_iff.mpr (heq ▸ periodic_after_card (advance next) (some a)))
  have hz : arrival next inject N v = 0 := by simp [arrival, hfinal]
  have hin : incoming next (pathRate next inject) v =
      ∑ k ∈ Finset.range N, arrival next inject (k + 1) v := by
    unfold incoming pathRate
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => incoming_arrival next inject k v
  rw [hin, add_comm, ← arrival_zero next inject v]
  change (∑ k ∈ Finset.range N, arrival next inject k v) = _
  rw [← Finset.sum_range_succ' (fun k => arrival next inject k v), Finset.sum_range_succ, hz, add_zero]
end Kintali.QuotaSweep.Routing
end

-- Kintali.QuotaSweep.Cycle
section
open scoped BigOperators
open Function
namespace Kintali.QuotaSweep.Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Bounded orbit membership. A periodic seed visits every member of its
cycle within the number of graph vertices, including the terminal. -/
def onCycle (next : V → Option V) (seed v : V) : Bool :=
  decide (∃ k : Fin (Fintype.card (Option V)), (advance next)^[k.val] (some seed) = some v)
theorem onCycle_iff {next : V → Option V} {seed v : V} (hs : cyclic next seed = true) :
    onCycle next seed v = true ↔ ∃ k : ℕ, (advance next)^[k] (some seed) = some v := by
  simp only [onCycle, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, hi⟩
  · rintro ⟨i, hi⟩
    let p := minimalPeriod (advance next) (some seed)
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts (cyclic_iff.mp hs)
    refine ⟨⟨i % p, (Nat.mod_lt _ hp).trans_le minimalPeriod_le_card⟩, ?_⟩
    exact iterate_mod_minimalPeriod_eq.trans hi
def around (next : V → Option V) (seed v : V) : ℚ := if onCycle next seed v then 1 else 0
theorem around_seed {next : V → Option V} {seed : V} (hs : cyclic next seed = true) :
    around next seed seed = 1 := by
  simp [around, (onCycle_iff hs).mpr ⟨0, rfl⟩]
theorem around_conservation {next : V → Option V} {seed : V} (hs : cyclic next seed = true)
    (v : V) : incoming next (around next seed) v = around next seed v := by
  let f := advance next
  obtain ⟨n, hn, hp⟩ := mem_periodicPts.mp (cyclic_iff.mp hs)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hperiod {u : V} (hu : onCycle next seed u = true) : some u ∈ periodicPts f := by
    obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hu
    exact hk ▸ mk_mem_periodicPts hn (hp.apply_iterate k)
  by_cases hv : onCycle next seed v = true
  · obtain ⟨k, hk⟩ := (onCycle_iff hs).mp hv
    have hreach : f^[k+p+1] (some seed) = some v := by
      rw [Nat.add_assoc, iterate_add_apply, hp.eq]
      exact hk
    rw [iterate_succ_apply'] at hreach
    cases hu : f^[k+p] (some seed) with
    | none => rw [hu] at hreach; cases hreach
    | some u =>
      rw [hu] at hreach
      have hnext : next u = some v := hreach
      have hm := (onCycle_iff hs).mpr ⟨k+p, hu⟩
      unfold incoming
      rw [Finset.sum_eq_single u]
      · simp [hnext, around, hm, hv]
      · intro z _ hzu
        by_cases hz : onCycle next seed z = true
        · have hno : next z ≠ some v := fun he =>
            hzu (Option.some.inj ((bijOn_periodicPts f).injOn (hperiod hz) (hperiod hm)
              (he.trans hnext.symm)))
          simp [hno]
        · simp [around, hz]
      · simp
  · unfold incoming
    rw [Finset.sum_eq_zero]
    · simp [around, hv]
    · intro u _
      by_cases hu : onCycle next seed u = true
      · obtain ⟨k,hk⟩ := (onCycle_iff hs).mp hu
        have hno : next u ≠ some v := by
          intro he
          apply hv ((onCycle_iff hs).mpr ⟨k+1, ?_⟩)
          rw [iterate_succ_apply', hk]
          exact he
        simp [hno]
      · simp [around, hu]
end Kintali.QuotaSweep.Routing
end

-- RouteMachine
section
namespace StaticRouting
open Function BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP idsP getP eqP notP)
open Kintali.QuotaSweep.Routing
abbrev Graph := List ℕ
def jump (g : Graph) (v : ℕ) := (0::g)[v]?.getD 0
def ticks (g : Graph) := List.range (g.length+1)
def walk (g : Graph) (u k : ℕ) :=
  (ticks g).foldl (fun s i => if i<k then jump g s else s) u
theorem walk_eq (g : Graph) (u k : ℕ) : walk g u k = (jump g)^[min (g.length+1) k] u := by
  suffices aux : ∀ n, (List.range n).foldl (fun s i => if i<k then jump g s else s) u =
      (jump g)^[min n k] u by exact aux _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    by_cases hn : n<k
    · rw [ite_eq_left hn,min_eq_left hn.le,min_eq_left (show n+1≤k by omega),iterate_succ_apply']
    · rw [ite_eq_right hn,min_eq_right (by omega),min_eq_right (by omega)]
variable {A : Type} [BitstringEncoding A]
theorem initialedP {g : A → Graph} (hg : IsPolyTime g) : IsPolyTime (fun x => 0::g x) :=
  isPolyTime_comp (g:=fun p : Graph × Graph => p.1 ++ p.2) (isPolyTime_pair (isPolyTime_const [0]) hg) isPolyTime_append
theorem ticksP {g : A → Graph} (hg : IsPolyTime g) : IsPolyTime (fun x => ticks (g x)) := by
  simpa [ticks] using idsP (initialedP hg)
theorem jumpP {g : A → Graph} {v : A → ℕ} (hg : IsPolyTime g) (hv : IsPolyTime v) :
    IsPolyTime (fun x => jump (g x) (v x)) := getP 0 (initialedP hg) hv
theorem walkP {g : A → Graph} {u k : A → ℕ} (hg : IsPolyTime g) (hu : IsPolyTime u) (hk : IsPolyTime k) :
    IsPolyTime (fun x => walk (g x) (u x) (k x)) := by
  let step (p : (((Graph × ℕ × ℕ) × ℕ) × ℕ)) :=
    if p.2<p.1.1.2.2 then jump p.1.1.1 p.1.2 else p.1.2
  have c := fstP (isPolyTime_fst (α:=(Graph × ℕ × ℕ) × ℕ) (β:=ℕ))
  have s := sndP (isPolyTime_fst (α:=(Graph × ℕ × ℕ) × ℕ) (β:=ℕ))
  have cond := notP (isPolyTime_comp (isPolyTime_pair (sndP (sndP c)) isPolyTime_snd) isPolyTime_leNat)
  have stepCost : IsPolyTime step := by
    simpa only [step,← decide_not,not_le,decide_eq_true_eq] using isPolyTime_ite cond (jumpP (fstP c) s) s
  have cost := isPolyTime_foldlCtx (fstP (isPolyTime_snd (α:=Graph) (β:=ℕ × ℕ))) stepCost Polynomial.X (by
    intro ctx done rest
    have mem (d : List ℕ) (v : ℕ) : d.foldl (fun s i => step ((ctx,s),i)) v ∈ v::0::ctx.1 := by
      induction d generalizing v with
      | nil => simp
      | cons i ds ih =>
        rw [List.foldl_cons]
        rcases List.mem_cons.mp (ih _) with eqn|h
        · rw [eqn]
          by_cases lt : i<ctx.2.2
          · simp only [step,ite_eq_left lt,jump]
            cases get : (0::ctx.1)[v]? with
            | none => simp
            | some x => exact List.mem_cons_of_mem _ (List.mem_of_getElem? get)
          · simp [step,lt]
        · exact List.mem_cons_of_mem _ h
    have sz := mem done ctx.2.1
    have gb := PinWalk.pair_bits ctx.1 ctx.2
    have ub := PinWalk.pair_bits ctx.2.1 ctx.2.2
    have wb := PinWalk.pair_bits ctx (done++rest)
    change PinWalk.bits ctx = _ at gb
    change PinWalk.bits ctx.2 = _ at ub
    simp only [List.mem_cons] at sz
    change PinWalk.bits _ ≤ Polynomial.eval _ Polynomial.X
    rw [Polynomial.eval_X]
    change _ ≤ PinWalk.bits (ctx,done++rest)
    rcases sz with eqn|eqn|h
    · rw [eqn]; omega
    · rw [eqn]; change 0≤_; omega
    · exact (elem_bitEncode_le_list_bitEncode h).trans (by change PinWalk.bits ctx.1≤_; omega))
  exact isPolyTime_comp (isPolyTime_pair (isPolyTime_pair hg (isPolyTime_pair hu hk)) (ticksP hg)) cost
def code {V : Type} {n} (index : V ≃ Fin n) : Option V → ℕ
  | none => 0
  | some v => (index v).val+1
def graph {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) : Graph :=
  List.ofFn fun i => code index (next (index.symm i))
theorem code_inj {V : Type} {n} (index : V ≃ Fin n) : Function.Injective (code index) := by
  rintro (_|a) (_|b) h <;> simp_all [code]
  exact index.injective (Fin.ext h)
theorem jump_correct {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) (v) :
    jump (graph index next) (code index v) = code index (advance next v) := by
  cases v with
  | none => rfl
  | some a => simp [jump,graph,code,advance,(index a).isLt]
theorem walk_correct {V : Type} {n} (index : V ≃ Fin n) (next : V → Option V) (u : V) {k} (hk : k≤n+1) :
    walk (graph index next) (code index (some u)) k = code index ((advance next)^[k] (some u)) := by
  rw [walk_eq,show (graph index next).length=n by simp [graph],min_eq_right hk]
  exact ((show Function.Semiconj (code index) (advance next) (jump (graph index next)) from
    fun v => (jump_correct index next v).symm).iterate_right k (some u)).symm
end StaticRouting
end

-- RouteRates
section
namespace StaticRouting
open Function BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP idsP getP eqP notP)
open Kintali.QuotaSweep.Routing
def visits (g : Graph) (seed dest off : ℕ) :=
  !((ticks g).all fun k => !(decide (walk g seed (k+off) = dest)))
def arrivalAt (g : Graph) (a : List ℚ) (k v : ℕ) :=
  BudgetPadding.total g.length fun u => if walk g (u+1) k=v then a[u]?.getD 0 else 0
def outgoing (g : Graph) (a : List ℚ) (v : ℕ) :=
  BudgetPadding.total (g.length+1) fun k => arrivalAt g a k v
variable {A : Type} [BitstringEncoding A]
theorem visitsP {g : A → Graph} {src dst off : A → ℕ} (hg : IsPolyTime g)
    (hs : IsPolyTime src) (hd : IsPolyTime dst) (ho : IsPolyTime off) :
    IsPolyTime (fun x => visits (g x) (src x) (dst x) (off x)) := by
  have add := isPolyTime_comp (isPolyTime_pair isPolyTime_snd (BudgetPadding.left (C:=ℕ) ho)) isPolyTime_addNat
  exact notP (PinWalk.allP (ticksP hg) (notP (eqP (walkP (BudgetPadding.left hg) (BudgetPadding.left hs) add) (BudgetPadding.left hd))))
theorem arrivalP {g : A → Graph} {a : A → List ℚ} {k v : A → ℕ}
    (hg : IsPolyTime g) (ha : IsPolyTime a) (hk : IsPolyTime k) (hv : IsPolyTime v) :
    IsPolyTime (fun x => arrivalAt (g x) (a x) (k x) (v x)) := by
  have i := isPolyTime_snd (α:=A) (β:=ℕ)
  have src := isPolyTime_comp (isPolyTime_pair i (isPolyTime_const 1)) isPolyTime_addNat
  exact BudgetPadding.sumP (idsP hg) (by
    simpa only [decide_eq_true_eq] using isPolyTime_ite (eqP (walkP (BudgetPadding.left hg) src (BudgetPadding.left hk))
      (BudgetPadding.left hv)) (getP (0:ℚ) (BudgetPadding.left ha) i) (isPolyTime_const (0:ℚ)))
theorem outgoingP {g : A → Graph} {a : A → List ℚ} {v : A → ℕ}
    (hg : IsPolyTime g) (ha : IsPolyTime a) (hv : IsPolyTime v) :
    IsPolyTime (fun x => outgoing (g x) (a x) (v x)) :=
  BudgetPadding.sumP (ticksP hg) (arrivalP (BudgetPadding.left hg) (BudgetPadding.left ha) isPolyTime_snd (BudgetPadding.left hv))
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
variable (index : V ≃ Fin n) (next : V → Option V)
def amounts (index : V ≃ Fin n) (q : V → ℚ) := List.ofFn fun i => q (index.symm i)
omit [Fintype V] [DecidableEq V] in
theorem visits_iff (u v : V) (off : ℕ) (ho : off≤1) :
    visits (graph index next) (code index (some u)) (code index (some v)) off = true ↔
    ∃ k : Fin (n+1), (advance next)^[k.val+off] (some u)=some v := by
  rw [visits,← List.any_eq_not_all_not,List.any_eq_true]
  simp only [ticks,List.mem_range,show (graph index next).length=n by simp [graph],decide_eq_true_eq]
  constructor
  · rintro ⟨k,hk,hit⟩
    exact ⟨⟨k,hk⟩,code_inj index ((walk_correct index next u (by omega : k+off≤n+1)).symm.trans hit)⟩
  · rintro ⟨k,hk⟩
    exact ⟨k.val,k.isLt,(walk_correct index next u (by have h:=k.isLt; omega : k.val+off≤n+1)).trans (congrArg (code index) hk)⟩
theorem cycle_correct (u : V) :
    visits (graph index next) (code index (some u)) (code index (some u)) 1 = cyclic next u := by
  apply Bool.eq_iff_iff.mpr
  rw [visits_iff index next u u 1 le_rfl]
  rw [cyclic,decide_eq_true_eq]
  rw [show Fintype.card (Option V)=n+1 by rw [Fintype.card_option,Fintype.card_congr index,Fintype.card_fin]]
theorem membership_correct (u v : V) :
    visits (graph index next) (code index (some u)) (code index (some v)) 0 = onCycle next u v := by
  apply Bool.eq_iff_iff.mpr
  rw [visits_iff index next u v 0 (by decide)]
  rw [onCycle,decide_eq_true_eq]
  rw [show Fintype.card (Option V)=n+1 by rw [Fintype.card_option,Fintype.card_congr index,Fintype.card_fin]]
  simp only [Nat.add_zero]
theorem arrival_correct (q : V → ℚ) (v : V) {k} (hk : k≤n+1) :
    arrivalAt (graph index next) (amounts index q) k (code index (some v))=arrival next q k v := by
  unfold arrivalAt
  rw [show (graph index next).length=n by simp [graph],BudgetPadding.total_eq]
  unfold arrival
  apply Fintype.sum_equiv index.symm
  intro i
  have walkEq := walk_correct index next (index.symm i) hk
  rw [show code index (some (index.symm i))=i.val+1 by simp [code]] at walkEq
  change (if walk (graph index next) (i.val+1) k=code index (some v) then _ else _) = _
  rw [walkEq]
  simp [code_inj index |>.eq_iff,amounts,i.isLt]
theorem outgoing_correct (q : V → ℚ) (v : V) :
    outgoing (graph index next) (amounts index q) (code index (some v))=pathRate next q v := by
  unfold outgoing pathRate
  rw [show (graph index next).length=n by simp [graph],BudgetPadding.total_eq,
    Fintype.card_option,Fintype.card_congr index,Fintype.card_fin,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  exact arrival_correct index next q v k.isLt.le
end StaticRouting
end

-- Kintali.QuotaSweep.Preservation
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
theorem incident_buyers_eq {b c : B} {e : Record B S E}
    (hb : Sum.inl b ∈ K.market.ends e) (hc : Sum.inl c ∈ K.market.ends e) : b = c := by
  rcases e with e | b' | s
  · exact (K.buyer_mem_bid b e).mp hb |>.trans ((K.buyer_mem_bid c e).mp hc).symm
  · change Sum.inl b ∈ K.market.ends (outside b') at hb
    change Sum.inl c ∈ K.market.ends (outside b') at hc
    simp [K.ends_outside] at hb hc
    exact hb.trans hc.symm
  · change Sum.inl b ∈ K.market.ends (vacancy s) at hb
    simp [K.ends_vacancy] at hb
theorem incident_sites_eq {s t : S} {e : Record B S E}
    (hs : Sum.inr s ∈ K.market.ends e) (ht : Sum.inr t ∈ K.market.ends e) : s = t := by
  rcases e with e | b | s'
  · exact ((K.site_mem_bid s e).mp hs).trans ((K.site_mem_bid t e).mp ht).symm
  · change Sum.inr s ∈ K.market.ends (outside b) at hs
    simp [K.ends_outside] at hs
  · change Sum.inr s ∈ K.market.ends (vacancy s') at hs
    change Sum.inr t ∈ K.market.ends (vacancy s') at ht
    simp [K.ends_vacancy] at hs ht
    exact hs.trans ht.symm
theorem buyer_accepts_proposal {x : Record B S E → ℚ} {s : S} {b : B}
    (hb : Sum.inl b ∈ K.market.ends (K.proposal x s)) :
    K.market.Accepts x (.inl b) (K.proposal x s) := by
  rcases K.proposal_cases x s with hoff | hvac
  · cases h : K.proposal x s with
    | inl e =>
      have he := K.proposal_bid h
      rw [h] at hb
      rw [(K.buyer_mem_bid b e).mp hb]
      exact he.2.2
    | inr v => exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
  · simp [hvac, K.ends_vacancy] at hb
/-- A single update, including its endpoint, can create holdings only on
a proposal chosen at the start of the update. -/
def Purchases (x y : Record B S E → ℚ) : Prop :=
  ∀ e, 0 < y e → 0 < x e ∨ ∃ s, K.proposal x s = e
theorem buyer_support {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (he : Sum.inl b ∈ K.market.ends e) (hp : 0 < y e) :
    0 < x e ∨ K.market.Accepts x (.inl b) e := by
  rcases h e hp with h | ⟨s, rfl⟩
  · exact Or.inl h
  · exact Or.inr (K.buyer_accepts_proposal he)
theorem buyer_accepts_antitone {x y : Record B S E → ℚ} (h : K.Purchases x y)
    {b : B} {e : Record B S E} (hy : K.market.Accepts y (.inl b) e) :
    K.market.Accepts x (.inl b) e := by
  obtain ⟨f, hf, hef, hyf⟩ := hy
  rcases K.buyer_support h hf hyf with hxf | ⟨g, hg, hfg, hxg⟩
  · exact ⟨f, hf, hef, hxf⟩
  · exact ⟨g, hg, hef.trans hfg, hxg⟩
variable [Fintype B] [Fintype S] [Fintype E]
/-- Both cycle and pressure updates preserve stability. Conservation of the
computed direction and the exhaustion test supply the first two side conditions. -/
theorem stable_of_purchases
    {x y : Record B S E → ℚ} {q q' : Vertex B S → ℚ}
    (hx : K.market.StableOn K.retainedRecords q x) (hy : ∀ e, 0 ≤ y e)
    (hbalance : ∀ v, (∑ e, if v ∈ K.market.ends e then y e else 0) = q' v)
    (h : K.Purchases x y) : K.market.StableOn K.retainedRecords q' y := by
  refine ⟨hy, hbalance, ?_, ?_⟩
  · intro r hr hp
    rcases h r hp with hpos | ⟨s, hprop⟩
    · exact hx.support r hr hpos
    · rcases r with e | b | s'
      · exact K.mem_retainedRecords.mpr (K.proposal_bid hprop).1
      · change (K.market.ends (outside b)).card = 2 at hr
        simp [K.ends_outside] at hr
      · change (K.market.ends (vacancy s')).card = 2 at hr
        simp [K.ends_vacancy] at hr
  · intro r hr hblock
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hr
    change K.market.Blocks y (bid e) at hblock
    have hbuy := K.buyer_accepts_antitone h (hblock.2 (.inl (K.buyer e)) (by simp))
    obtain ⟨f, hsite, hbetter, hyf⟩ :=
      hblock.2 (.inr (K.site e)) (by simp)
    rcases h f hyf with hxf | ⟨s, hprop⟩
    · apply hx.stable (bid e) (K.mem_retainedRecords.mpr he)
      refine ⟨K.bid_degree e, ?_⟩
      intro v hv
      simp only [K.ends_bid, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hbuy
      · exact ⟨f, hsite, hbetter, hxf⟩
    · have hss : s = K.site e := K.incident_sites_eq (hprop ▸ K.proposal_incident x s) hsite
      subst s
      have hp := K.proposal_rank (K.bid_mem_offers.mpr ⟨he, rfl, hbuy⟩)
      rw [hprop] at hp
      exact hp.not_gt hbetter
/-- Records that could still be exhausted. A positive buyer holding is
present; a currently absent ordinary bid can enter only if the buyer accepts it. -/
def remaining (x : Record B S E → ℚ) : Finset (Record B S E) :=
  Finset.univ.filter fun e => ∃ b : B, Sum.inl b ∈ K.market.ends e ∧
    (0 < x e ∨ K.accepts x (.inl b) e = true)
@[simp] theorem mem_remaining {x : Record B S E → ℚ} {r : Record B S E} :
    r ∈ K.remaining x ↔ ∃ b : B, Sum.inl b ∈ K.market.ends r ∧
      (0 < x r ∨ K.market.Accepts x (.inl b) r) := by simp [remaining]
theorem remaining_subset {x y : Record B S E → ℚ} (h : K.Purchases x y) :
    K.remaining y ⊆ K.remaining x := by
  intro e he
  obtain ⟨b, hb, hp | ha⟩ := K.mem_remaining.mp he
  · exact K.mem_remaining.mpr ⟨b, hb, K.buyer_support h hb hp⟩
  · exact K.mem_remaining.mpr ⟨b, hb, Or.inr (K.buyer_accepts_antitone h ha)⟩
/-- Exhausting one worst holding strictly decreases an integer bounded
by the number of market records, including at simultaneous exhaustions. -/
theorem remaining_card_lt {x y : Record B S E → ℚ} (h : K.Purchases x y) {b : B}
    (hp : 0 < x (K.worst x b)) (hzero : y (K.worst x b) = 0) :
    (K.remaining y).card < (K.remaining x).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (K.remaining_subset h) |>.mpr ?_
  refine ⟨K.worst x b, K.mem_remaining.mpr ⟨b, K.worst_incident x b, Or.inl hp⟩, ?_⟩
  intro he
  obtain ⟨c, hc, hc' | hc'⟩ := K.mem_remaining.mp he
  · simp [hzero] at hc'
  · have hcb := K.incident_buyers_eq hc (K.worst_incident x b)
    subst c
    exact K.rejects_worst x b (K.buyer_accepts_antitone h hc')
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Rates
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
/-- The other endpoint of the record named by this vertex, with `none`
for an outside option or a vacancy. -/
def next (x : Record B S E → ℚ) : Vertex B S → Option (Vertex B S)
  | .inl b => match K.worst x b with
    | .inl e => some (.inr (K.site e))
    | .inr _ => none
  | .inr s => match K.proposal x s with
    | .inl e => some (.inl (K.buyer e))
    | .inr _ => none
theorem incoming_at_buyer (x : Record B S E → ℚ) (s : S) (b : B) :
    K.next x (.inr s) = some (.inl b) ↔ Sum.inl b ∈ K.market.ends (K.proposal x s) := by
  cases h : K.proposal x s with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    obtain hoff | hv := K.proposal_cases x s
    · exact False.elim (K.slack_not_mem_offers x s v (h ▸ hoff))
    · rw [hv] at h
      simp [next, hv, ← h, K.ends_vacancy]
theorem incoming_at_site (x : Record B S E → ℚ) (b : B) (s : S) :
    K.next x (.inl b) = some (.inr s) ↔ Sum.inr s ∈ K.market.ends (K.worst x b) := by
  cases h : K.worst x b with
  | inl e => simp [next, h, eq_comm]
  | inr v =>
    rcases v with c | t
    · simp [next, h, K.ends_outside]
    · have hi := K.worst_incident x b
      rw [h] at hi
      change Sum.inl b ∈ K.market.ends (vacancy t) at hi
      simp [K.ends_vacancy] at hi
@[simp] theorem no_buyer_to_buyer (x : Record B S E → ℚ) (b c : B) :
    K.next x (.inl b) ≠ some (.inl c) := by
  cases h : K.worst x b <;> simp [next, h]
@[simp] theorem no_site_to_site (x : Record B S E → ℚ) (s t : S) :
    K.next x (.inr s) ≠ some (.inr t) := by
  cases h : K.proposal x s <;> simp [next, h]
variable [Fintype B] [Fintype S] [Fintype E]
def received (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ s : S, if K.proposal x s = e then q (.inr s) else 0
def released (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  ∑ b : B, if K.worst x b = e then q (.inl b) else 0
def direction (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (e : Record B S E) : ℚ :=
  K.received x q e - K.released x q e
def move (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (e : Record B S E) : ℚ :=
  x e + δ * K.direction x q e
omit [Fintype B] [Fintype E] in
theorem received_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.received x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype S] [Fintype E] in
theorem released_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ}
    (hq : ∀ v, 0 ≤ q v) (e : Record B S E) : 0 ≤ K.released x q e :=
  Finset.sum_nonneg fun _ _ => by split <;> simp_all
omit [Fintype B] [Fintype E] in
theorem received_eq_zero_of_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.received x q (K.worst x b) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  have hne : K.proposal x s ≠ K.worst x b := by
    intro heq
    have ha := K.buyer_accepts_proposal (heq.symm ▸ K.worst_incident x b)
    rw [heq] at ha
    exact K.rejects_worst x b ha
  simp [hne]
omit [Fintype S] [Fintype E] in
theorem released_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (b : B) :
    K.released x q (K.worst x b) = q (.inl b) := by
  unfold released
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hne
    have hrec : K.worst x c ≠ K.worst x b := fun h =>
      hne (K.incident_buyers_eq (h ▸ K.worst_incident x c) (K.worst_incident x b))
    simp [hrec]
  · simp
omit [Fintype E] in
@[simp] theorem move_worst (x : Record B S E → ℚ) (q : Vertex B S → ℚ) (δ : ℚ) (b : B) :
    K.move x q δ (K.worst x b) = x (K.worst x b) - δ * q (.inl b) := by
  simp [move, direction, K.received_eq_zero_of_worst, K.released_worst, sub_eq_add_neg]
omit [Fintype E] in
theorem move_nonneg {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b)) (e : Record B S E) :
    0 ≤ K.move x q δ e := by
  by_cases he : ∃ b, K.worst x b = e
  · obtain ⟨b, rfl⟩ := he
    rw [K.move_worst]
    exact sub_nonneg.mpr (hmax b)
  · have hz : K.released x q e = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      simp [show K.worst x b ≠ e from fun h => he ⟨b, h⟩]
    simp only [move, direction, hz, sub_zero]
    exact add_nonneg (hx e) (mul_nonneg hδ (K.received_nonneg hq e))
omit [Fintype E] in
theorem move_purchases {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {δ : ℚ}
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ) : K.Purchases x (K.move x q δ) := by
  intro e hp
  by_cases he : ∃ s, K.proposal x s = e
  · exact Or.inr he
  · have hz : K.received x q e = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      simp [show K.proposal x s ≠ e from fun h => he ⟨s, h⟩]
    simp only [move, direction, hz, zero_sub, mul_neg, ← sub_eq_add_neg] at hp
    exact Or.inl (hp.trans_le (sub_le_self _ (mul_nonneg hδ (K.released_nonneg hq e))))
/-- Sum the quantities carried by a finite set of labelled arcs at an endpoint. -/
theorem sum_assign {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (label : A → R) (q : A → ℚ) (P : R → Prop) [DecidablePred P] :
    (∑ e : R, if P e then ∑ a : A, (if label a = e then q a else 0) else 0) =
    ∑ a : A, if P (label a) then q a else 0 := by
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (label a)]
  · simp
  · intro e _ hne
    simp [Ne.symm hne]
  · simp
def injection (rate : S → ℚ) : Vertex B S → ℚ := Sum.elim (fun _ => 0) rate
def quota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) : Vertex B S → ℚ :=
  Sum.elim mass (fun s => rate s * t)
omit [DecidableEq B] [DecidableEq S] [Fintype B] [Fintype S] in
theorem quota_eq_pressureQuota (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) :
    quota rate mass t = Market.pressureQuota (Sum.elim (fun _ => false) (fun _ => true))
      (injection rate) (Sum.elim mass (fun _ => 0)) t := by
  funext v
  cases v <;> rfl
theorem sum_direction {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ} {speed : ℚ}
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v)
    (v : Vertex B S) :
    (∑ e, if v ∈ K.market.ends e then K.direction x q e else 0) = speed * injection rate v := by
  have splitSub (p : Prop) [Decidable p] (a b : ℚ) :
      (if p then a - b else 0) = (if p then a else 0) - (if p then b else 0) := by
    by_cases h : p <;> simp [h]
  simp only [direction, splitSub, Finset.sum_sub_distrib, received, released, sum_assign]
  rcases v with b | s
  · have hown (c : B) : Sum.inl b ∈ K.market.ends (K.worst x c) ↔ c = b :=
      ⟨fun h => K.incident_buyers_eq (K.worst_incident x c) h,
       by rintro rfl; exact K.worst_incident x c⟩
    simp_rw [← K.incoming_at_buyer, hown]
    have h := hflow (.inl b)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
  · have hown (t : S) : Sum.inr s ∈ K.market.ends (K.proposal x t) ↔ t = s :=
      ⟨fun h => K.incident_sites_eq (K.proposal_incident x t) h,
       by rintro rfl; exact K.proposal_incident x t⟩
    simp_rw [hown, ← K.incoming_at_site]
    have h := hflow (.inr s)
    simp [injection, Routing.incoming, Fintype.sum_sum_type] at h
    simp [injection, h]
/-- All balances, feasibility, support and stability hold at each point of
the affine step up to and including its first exhaustion. -/
theorem stable_move {x : Record B S E → ℚ} {q : Vertex B S → ℚ} {rate : S → ℚ}
    {mass : B → ℚ} {t δ speed : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hq : ∀ v, 0 ≤ q v) (hδ : 0 ≤ δ)
    (hmax : ∀ b, δ * q (.inl b) ≤ x (K.worst x b))
    (hflow : ∀ v, q v = speed * injection rate v + Routing.incoming (K.next x) q v) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * speed)) (K.move x q δ) := by
  apply K.stable_of_purchases hx (K.move_nonneg hx.nonneg hq hδ hmax) _ (K.move_purchases hq hδ)
  intro v
  have splitMove (e : Record B S E) : (if v ∈ K.market.ends e then K.move x q δ e else 0) =
      (if v ∈ K.market.ends e then x e else 0) + δ *
        (if v ∈ K.market.ends e then K.direction x q e else 0) := by
    by_cases h : v ∈ K.market.ends e <;> simp [h, move]
  simp only [splitMove, Finset.sum_add_distrib, ← Finset.mul_sum, hx.balance, K.sum_direction hflow]
  cases v <;> simp [injection, quota]
  ring
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.GraphCycle
section
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
/-- Each buyer is listed by the position of its outside record. -/
def buyerOrder : List B :=
  K.records.filterMap fun r => match r with
    | .inr (.inl b) => some b
    | _ => none
omit [Fintype B] [Fintype S] in
theorem mem_buyerOrder (b : B) : b ∈ K.buyerOrder := by
  exact List.mem_filterMap.mpr ⟨outside b, K.complete _, rfl⟩
def cycleBuyer (x : Record B S E → ℚ) : Option B :=
  K.buyerOrder.find? fun b => Routing.cyclic (K.next x) (.inl b)
def hasCycle (x : Record B S E → ℚ) : Bool := (K.cycleBuyer x).isSome
def aroundCycle (x : Record B S E → ℚ) (v : Vertex B S) : ℚ :=
  match K.cycleBuyer x with
  | some b => Routing.around (K.next x) (.inl b) v
  | none => 0
theorem cyclic_buyer_of_vertex {x : Record B S E → ℚ} {v : Vertex B S}
    (hv : Routing.cyclic (K.next x) v = true) :
    ∃ b, Routing.cyclic (K.next x) (.inl b) = true := by
  rcases v with b | s
  · exact ⟨b, hv⟩
  · let f := Routing.advance (K.next x)
    have hb := Function.bijOn_periodicPts f
    have hp := Routing.cyclic_iff.mp hv
    have hnone : (none : Option (Vertex B S)) ∈ Function.periodicPts f :=
      Function.mk_mem_periodicPts (by decide : 0 < 1) (by rfl)
    cases hn : K.next x (.inr s) with
    | none =>
      have he : f (some (.inr s)) = f none := hn
      cases hb.injOn hp hnone he
    | some v =>
      rcases v with b | t
      · exact ⟨b, Routing.cyclic_iff.mpr (hn ▸ hb.mapsTo hp)⟩
      · exact False.elim (K.no_site_to_site x s t hn)
theorem no_cyclic_vertex {x : Record B S E → ℚ} (h : K.hasCycle x ≠ true)
    (v : Vertex B S) : Routing.cyclic (K.next x) v ≠ true := by
  intro hv
  obtain ⟨b, hb⟩ := K.cyclic_buyer_of_vertex hv
  cases hseed : K.cycleBuyer x with
  | none => exact (List.find?_eq_none.mp hseed b (K.mem_buyerOrder b)) hb
  | some c => simp [hasCycle, hseed] at h
theorem aroundCycle_conservation (x : Record B S E → ℚ) (v : Vertex B S) :
    Routing.incoming (K.next x) (K.aroundCycle x) v = K.aroundCycle x v := by
  cases hseed : K.cycleBuyer x with
  | none => simp [aroundCycle, Routing.incoming, hseed]
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    have he : K.aroundCycle x = Routing.around (K.next x) (.inl b) := by funext u; simp [aroundCycle, hseed]
    rw [he]
    exact Routing.around_conservation hs v
theorem aroundCycle_seed {x : Record B S E → ℚ} (hc : K.hasCycle x = true) :
    ∃ b, K.aroundCycle x (.inl b) = 1 := by
  cases hseed : K.cycleBuyer x with
  | none => simp [hasCycle, hseed] at hc
  | some b =>
    have hs : Routing.cyclic (K.next x) (.inl b) = true := List.find?_some (p := fun c => Routing.cyclic (K.next x) (.inl c)) hseed
    exact ⟨b, by simp [aroundCycle, hseed, Routing.around_seed hs]⟩
theorem aroundCycle_zero_or_one (x : Record B S E → ℚ) (v : Vertex B S) :
    K.aroundCycle x v = 0 ∨ K.aroundCycle x v = 1 := by
  cases h : K.cycleBuyer x with
  | none => simp [aroundCycle, h]
  | some b => by_cases hu : Routing.onCycle (K.next x) (.inl b) v <;> simp [aroundCycle, h, Routing.around, hu]
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Events
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
def speed (x : Record B S E → ℚ) : ℚ := if K.hasCycle x then 0 else 1
def through (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) : ℚ :=
  if K.hasCycle x then K.aroundCycle x v
  else Routing.pathRate (K.next x) (injection rate) v
theorem through_nonneg {rate : S → ℚ} (hr : ∀ s, 0 ≤ rate s) (x : Record B S E → ℚ)
    (v : Vertex B S) : 0 ≤ K.through x rate v := by
  unfold through
  split
  · rcases K.aroundCycle_zero_or_one x v with h | h <;> simp [h]
  · exact Routing.path_nonneg (fun u => by cases u <;> simp [injection, hr]) v
theorem through_conservation (x : Record B S E → ℚ) (rate : S → ℚ) (v : Vertex B S) :
    K.through x rate v = K.speed x * injection rate v +
      Routing.incoming (K.next x) (K.through x rate) v := by
  by_cases h : K.hasCycle x = true
  · have he : K.through x rate = K.aroundCycle x := funext fun z => by simp [through, h]
    simpa [he, speed, h] using (K.aroundCycle_conservation x v).symm
  · have h' := K.no_cyclic_vertex h
    have he : K.through x rate = Routing.pathRate (K.next x) (injection rate) :=
      funext fun z => by simp [through, h]
    simpa [he, speed, h] using Routing.path_conservation h' (injection rate) v
theorem cycle_buyer {x : Record B S E → ℚ} (hc : K.hasCycle x = true) (rate : S → ℚ) :
    ∃ b, 0 < K.through x rate (.inl b) := by
  obtain ⟨b, hb⟩ := K.aroundCycle_seed hc
  exact ⟨b, by simp [through, hc, hb]⟩
/-- Even a book with zero-mass dummy buyers works. Positive release flow at
a buyer comes from an ordinary proposal that the buyer accepts. -/
theorem worst_positive_of_flow {x : Record B S E → ℚ} {rate : S → ℚ}
    (hr : ∀ s, 0 ≤ rate s) {b : B} (hb : 0 < K.through x rate (.inl b)) :
    0 < x (K.worst x b) := by
  have hflow := K.through_conservation x rate (.inl b)
  simp [injection, Routing.incoming, Fintype.sum_sum_type] at hflow
  rw [hflow] at hb
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ => by
    split <;> simp [K.through_nonneg hr])).mp hb
  by_cases hn : K.next x (.inr s) = some (.inl b)
  · obtain ⟨e, he, _, hp⟩ := K.buyer_accepts_proposal ((K.incoming_at_buyer x s b).mp hn)
    exact (K.mem_holdings.mp (K.worst_mem (K.mem_holdings.mpr ⟨he, hp⟩))).2
  · simp [hn] at hs
def exhaustions (x : Record B S E → ℚ) (rate : S → ℚ) : Finset ℚ :=
  (Finset.univ.filter fun b => 0 < K.through x rate (.inl b)).image
    (fun b => x (K.worst x b) / K.through x rate (.inl b))
@[simp] theorem mem_exhaustions {x : Record B S E → ℚ} {rate : S → ℚ} {d : ℚ} :
    d ∈ K.exhaustions x rate ↔ ∃ b, 0 < K.through x rate (.inl b) ∧
      x (K.worst x b) / K.through x rate (.inl b) = d := by
  simp [exhaustions]
def times (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : Finset ℚ :=
  if K.hasCycle x then K.exhaustions x rate else insert (upper - t) (K.exhaustions x rate)
theorem times_nonempty (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    (K.times x rate t upper).Nonempty := by
  by_cases hc : K.hasCycle x = true
  · obtain ⟨b, hb⟩ := K.cycle_buyer hc rate
    refine ⟨x (K.worst x b) / K.through x rate (.inl b), ?_⟩
    simpa only [times, hc, ↓reduceIte, K.mem_exhaustions] using
      (show ∃ c, 0 < K.through x rate (.inl c) ∧
        x (K.worst x c) / K.through x rate (.inl c) =
          x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
  · simp [times, hc]
/-- Exact end of the current graph stage, before applying a budget stop. -/
def duration (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) : ℚ :=
  (K.times x rate t upper).min' (K.times_nonempty x rate t upper)
theorem duration_mem (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    K.duration x rate t upper ∈ K.times x rate t upper :=
  Finset.min'_mem _ _
theorem duration_pos {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (hw : ∀ b, 0 < K.through x rate (.inl b) → 0 < x (K.worst x b)) (ht : t < upper) :
    0 < K.duration x rate t upper := by
  have hp {d : ℚ} (hd : d ∈ K.exhaustions x rate) : 0 < d := by
    obtain ⟨b, hb, rfl⟩ := K.mem_exhaustions.mp hd
    exact div_pos (hw b hb) hb
  have hd := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact hp (by simpa [times, hc] using hd)
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    exact hd.elim (fun h => h ▸ sub_pos.mpr ht) hp
theorem no_overdraft {x : Record B S E → ℚ} {rate : S → ℚ} {t upper δ : ℚ}
    (hx : ∀ e, 0 ≤ x e) (hr : ∀ s, 0 ≤ rate s) (hδ : δ ≤ K.duration x rate t upper) (b : B) :
    δ * K.through x rate (.inl b) ≤ x (K.worst x b) := by
  by_cases hb : 0 < K.through x rate (.inl b)
  · apply (le_div_iff₀ hb).mp
    apply hδ.trans (Finset.min'_le _ _ ?_)
    have hm := K.mem_exhaustions.mpr (show ∃ c, 0 < K.through x rate (.inl c) ∧
      x (K.worst x c) / K.through x rate (.inl c) =
        x (K.worst x b) / K.through x rate (.inl b) from ⟨b, hb, rfl⟩)
    by_cases hc : K.hasCycle x = true <;> simp [times, hc, hm]
  · rw [le_antisymm (le_of_not_gt hb) (K.through_nonneg hr x (.inl b)), mul_zero]
    exact hx _
theorem pressure_le_upper {x : Record B S E → ℚ} {rate : S → ℚ} {t upper : ℚ}
    (ht : t ≤ upper) :
    t + K.duration x rate t upper * K.speed x ≤ upper := by
  by_cases hc : K.hasCycle x = true
  · simpa [speed, hc] using ht
  · have h : K.duration x rate t upper ≤ upper - t :=
      Finset.min'_le _ _ (by simp [times, hc])
    simpa [speed, hc] using (by linarith : t + K.duration x rate t upper ≤ upper)
theorem upper_or_exhaustion (x : Record B S E → ℚ) (rate : S → ℚ) (t upper : ℚ) :
    t + K.duration x rate t upper * K.speed x = upper ∨
    ∃ b, 0 < K.through x rate (.inl b) ∧
      K.move x (K.through x rate) (K.duration x rate t upper) (K.worst x b) = 0 := by
  let δ := K.duration x rate t upper
  have exhaustion (he : δ ∈ K.exhaustions x rate) :
      ∃ b, 0 < K.through x rate (.inl b) ∧ K.move x (K.through x rate) δ (K.worst x b) = 0 := by
    obtain ⟨b, hb, hδ⟩ := K.mem_exhaustions.mp he
    exact ⟨b, hb, by simp [← hδ, hb.ne']⟩
  have hd : δ ∈ K.times x rate t upper := K.duration_mem x rate t upper
  by_cases hc : K.hasCycle x = true
  · exact Or.inr (exhaustion (by simpa [times, hc] using hd))
  · simp only [times, Bool.not_eq_true _ |>.mp hc, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert] at hd
    rcases hd with h | he
    · exact Or.inl (by change t + δ * K.speed x = upper; simp [h, speed, hc])
    · exact Or.inr (exhaustion he)
theorem stable_segment [Fintype E] {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ}
    {t upper δ : ℚ} (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hr : ∀ s, 0 ≤ rate s) (hδ : 0 ≤ δ) (hle : δ ≤ K.duration x rate t upper) :
    K.market.StableOn K.retainedRecords (quota rate mass (t + δ * K.speed x))
      (K.move x (K.through x rate) δ) :=
  K.stable_move hx (K.through_nonneg hr x) hδ (K.no_overdraft hx.nonneg hr hle)
    (K.through_conservation x rate)
end Kintali.QuotaSweep.Book
end

-- RouteBranch
section
namespace StaticRouting
open Kintali.QuotaSweep Kintali.QuotaSweep.Book
open ComplexityTheory BitstringEncoding PolyTimeLib
open BoundedMachine (fstP sndP eqP getP)
def seedCode (g : Graph) (order : List ℕ) :=
  ((order.filter fun b => visits g b b 1)[0]?).getD 0
def speedCode (g : Graph) (order : List ℕ) : ℚ := if seedCode g order=0 then 1 else 0
def flowCode (g : Graph) (order : List ℕ) (a : List ℚ) (v : ℕ) : ℚ :=
  if seedCode g order=0 then outgoing g a v else if visits g (seedCode g order) v 0 then 1 else 0
variable {A : Type} [BitstringEncoding A]
theorem seedP {g : A → Graph} {order : A → List ℕ} (hg : IsPolyTime g) (ho : IsPolyTime order) :
    IsPolyTime (fun x => seedCode (g x) (order x)) :=
  getP 0 (PivotMachine.filterCtx ho (visitsP (BudgetPadding.left hg) isPolyTime_snd isPolyTime_snd (isPolyTime_const 1))) (isPolyTime_const 0)
theorem speedP {g : A → Graph} {order : A → List ℕ} (hg : IsPolyTime g) (ho : IsPolyTime order) :
    IsPolyTime (fun x => speedCode (g x) (order x)) := by
  simpa only [speedCode,decide_eq_true_eq] using isPolyTime_ite (eqP (seedP hg ho) (isPolyTime_const 0))
    (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
theorem flowP {g : A → Graph} {order : A → List ℕ} {a : A → List ℚ} {v : A → ℕ}
    (hg : IsPolyTime g) (ho : IsPolyTime order) (ha : IsPolyTime a) (hv : IsPolyTime v) :
    IsPolyTime (fun x => flowCode (g x) (order x) (a x) (v x)) := by
  have s := seedP hg ho
  simpa only [flowCode,decide_eq_true_eq] using isPolyTime_ite (eqP s (isPolyTime_const 0)) (outgoingP hg ha hv)
    (isPolyTime_ite (visitsP hg s hv (isPolyTime_const 0)) (isPolyTime_const (1:ℚ)) (isPolyTime_const 0))
variable {B S E : Type} [DecidableEq B] [DecidableEq S] [DecidableEq E] [Fintype B] [Fintype S]
variable {n : ℕ} (idx : Vertex B S ≃ Fin n) (K : Book B S E) (x : Record B S E → ℚ)
def orderCodes (idx : Vertex B S ≃ Fin n) (K : Book B S E) :=
  K.buyerOrder.map fun b => code idx (some (.inl b))
theorem seed_correct :
    seedCode (graph idx (K.next x)) (orderCodes idx K) =
      code idx ((K.cycleBuyer x).map Sum.inl) := by
  unfold seedCode orderCodes cycleBuyer
  induction K.buyerOrder with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.filter_cons,cycle_correct,List.find?_cons]
    cases Routing.cyclic (K.next x) (Sum.inl b) <;> simp [ih]
theorem speed_correct : speedCode (graph idx (K.next x)) (orderCodes idx K)=K.speed x := by
  rw [speedCode,seed_correct,speed,hasCycle]
  cases K.cycleBuyer x <;> simp [code]
theorem flow_correct (rate : S → ℚ) (v : Vertex B S) :
    flowCode (graph idx (K.next x)) (orderCodes idx K) (amounts idx (injection rate)) (code idx (some v)) =
      K.through x rate v := by
  rw [flowCode,seed_correct,through,hasCycle,aroundCycle]
  cases h : K.cycleBuyer x with
  | none => simpa [code] using outgoing_correct idx (K.next x) (injection rate) v
  | some b =>
    simp only [Option.map_some,Option.isSome_some,↓reduceIte]
    rw [ite_eq_right (show code idx (some (.inl b))≠0 by simp [code])]
    simp only [membership_correct,Routing.around]
end StaticRouting
end

-- EventArithmetic
section
namespace StaticRouting
open KintaliPolyExt ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP eqP)
open BudgetPadding (left)
abbrev Port := ℕ × ℕ
abbrev Network := (Graph × List ℕ × List ℚ) × (List Port × List Port)
abbrev RawFrame := Network × (ℚ × (ℚ × List ℚ))
def via (net : Network) (v : ℕ) := flowCode net.1.1 net.1.2.1 net.1.2.2 v
def holding (z : RawFrame) (i : ℕ) := z.2.2.2[i]?.getD 0
def candidates (z : RawFrame) :=
  (if seedCode z.1.1.1 z.1.1.2.1=0 then [z.2.1-z.2.2.1] else []) ++
  ((z.1.2.1.filter fun p => decide (0<via z.1 p.1)).map fun p => holding z p.2 / via z.1 p.1)
def minimum (xs : List ℚ) := xs.foldl min (xs[0]?.getD 0)
def duration (z : RawFrame) := minimum (candidates z)
def sumPorts (net : Network) (ps : List Port) (r : ℕ) :=
  (ps.map fun p => if p.2=r then via net p.1 else 0).sum
def moved (z : RawFrame) (r : ℕ) :=
  holding z r + duration z * (sumPorts z.1 z.1.2.2 r - sumPorts z.1 z.1.2.1 r)
def numericEvent (z : RawFrame) : ℚ × List ℚ :=
  if z.2.2.1 < z.2.1 then
    (z.2.2.1 + duration z * speedCode z.1.1.1 z.1.1.2.1, (List.range z.2.2.2.length).map (moved z))
  else z.2.2
variable {A : Type} [BitstringEncoding A]
theorem viaP {n : A → Network} {v : A → ℕ} (hn : IsPolyTime n) (hv : IsPolyTime v) :
    IsPolyTime (fun p => via (n p) (v p)) :=
  flowP (fstP (fstP hn)) (fstP (sndP (fstP hn))) (sndP (sndP (fstP hn))) hv
def posInv (q : ℚ) : ℚ := ((q.den:ℤ):ℚ)/(q.num.toNat:ℚ)
theorem posInvP : IsPolyTime posInv :=
  isPolyTime_comp (g:=fun p : ℤ × ℕ => (p.1:ℚ)/(p.2:ℚ))
    (isPolyTime_pair (isPolyTime_comp isPolyTime_ratDen isPolyTime_natToInt)
      (isPolyTime_comp isPolyTime_ratNum isPolyTime_intToNat)) isPolyTime_divIntRat
theorem posInv_eq {q : ℚ} (h : 0<q) : posInv q=q⁻¹ := by
  have hn := Rat.num_nonneg.mpr h.le
  have eqn : (q.num.toNat:ℚ)=(q.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
  calc
    _ = (q.den:ℚ)/(q.num:ℚ) := by simp [posInv,eqn]
    _ = ((q.num:ℚ)/q.den)⁻¹ := (inv_div _ _).symm
    _ = q⁻¹ := by rw [Rat.num_div_den]
theorem candidatesP : IsPolyTime candidates := by
  let z := isPolyTime_id (α:=RawFrame)
  have n := fstP z
  have hi := fstP (sndP z)
  have t := fstP (sndP (sndP z))
  have xs := sndP (sndP (sndP z))
  have a := seedP (fstP (fstP n)) (fstP (sndP (fstP n)))
  have sub := isPolyTime_comp (isPolyTime_pair hi t) isPolyTime_subRat
  have first := isPolyTime_ite (eqP a (isPolyTime_const 0)) (isPolyTime_comp sub isPolyTime_singleton) (isPolyTime_const ([] : List ℚ))
  have p := isPolyTime_snd (α:=RawFrame) (β:=Port)
  have speed := viaP (left n) (fstP p)
  have eligible := PivotMachine.filterCtx (fstP (sndP n)) (PivotMachine.ltP (isPolyTime_const 0) speed)
  have m := getP (0:ℚ) (left xs) (sndP p)
  have rest := isPolyTime_mapCtx eligible (PinWalk.mulP m (isPolyTime_comp speed posInvP))
  have cost := isPolyTime_comp (g:=fun p : List ℚ × List ℚ => p.1++p.2) (isPolyTime_pair first rest) isPolyTime_append
  convert cost using 1
  funext f
  unfold candidates
  simp only [decide_eq_true_eq]
  congr 1
  apply List.map_congr_left
  intro p hp
  have positive := of_decide_eq_true (List.mem_filter.mp hp).2
  change holding f p.2 / via f.1 p.1 = holding f p.2 * posInv (via f.1 p.1)
  rw [posInv_eq positive,div_eq_mul_inv]
theorem min_mem (xs : List ℚ) (a : ℚ) : xs.foldl min a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (min a b)) with eqn|mem
    · rw [eqn]; rcases le_total a b with h|h
      · simp [min_eq_left h]
      · simp [min_eq_right h]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
theorem minimumP : IsPolyTime minimum := by
  have prev := sndP (isPolyTime_fst (α:=ℚ × ℚ) (β:=ℚ))
  have new := isPolyTime_snd (α:=ℚ × ℚ) (β:=ℚ)
  have step : IsPolyTime (fun p : (ℚ × ℚ) × ℚ => min p.1.2 p.2) := by
    simpa only [min_def,decide_eq_true_eq] using isPolyTime_ite (PinWalk.ratLeP prev new) prev new
  have cost := isPolyTime_foldlCtx (isPolyTime_id (α:=ℚ)) step Polynomial.X (by
    intro a pre tail
    rw [Polynomial.eval_X]
    change PinWalk.bits (pre.foldl min a)≤PinWalk.bits (a,pre++tail)
    rw [PinWalk.pair_bits]
    rcases List.mem_cons.mp (min_mem pre a) with h|h
    · rw [h]; omega
    · have b : PinWalk.bits (pre.foldl min a)≤PinWalk.bits (pre++tail) := elem_bitEncode_le_list_bitEncode (List.mem_append_left tail h)
      omega)
  exact isPolyTime_comp (g:=fun p : ℚ × List ℚ => p.2.foldl min p.1) (isPolyTime_pair (getP (0:ℚ) (isPolyTime_id (α:=List ℚ)) (isPolyTime_const 0)) isPolyTime_id) cost
theorem sumPortsP {n : A → Network} {ps : A → List Port} {r : A → ℕ}
    (hn : IsPolyTime n) (hp : IsPolyTime ps) (hr : IsPolyTime r) :
    IsPolyTime (fun a => sumPorts (n a) (ps a) (r a)) := by
  have p := isPolyTime_snd (α:=A) (β:=Port)
  have vals := isPolyTime_mapCtx hp (isPolyTime_ite (eqP (sndP p) (left hr)) (viaP (left hn) (fstP p)) (isPolyTime_const (0:ℚ)))
  simpa only [sumPorts,decide_eq_true_eq] using isPolyTime_comp vals RecoveryMachine.ratSum_poly
theorem numericEventP : IsPolyTime numericEvent := by
  let z := isPolyTime_id (α:=RawFrame)
  have n := fstP z
  have t := fstP (sndP (sndP z))
  have xs := sndP (sndP (sndP z))
  have d : IsPolyTime duration := isPolyTime_comp (g:=minimum) candidatesP minimumP
  have speed := speedP (fstP (fstP n)) (fstP (sndP (fstP n)))
  have newT := isPolyTime_comp (isPolyTime_pair t (PinWalk.mulP d speed)) isPolyTime_addRat
  have i := isPolyTime_snd (α:=RawFrame) (β:=ℕ)
  have loss := sumPortsP (left n) (left (fstP (sndP n))) i
  have gain := sumPortsP (left n) (left (sndP (sndP n))) i
  have rate := isPolyTime_comp (isPolyTime_pair gain loss) isPolyTime_subRat
  have update := isPolyTime_comp (isPolyTime_pair (getP (0:ℚ) (left xs) i) (PinWalk.mulP (left d) rate)) isPolyTime_addRat
  have table := isPolyTime_mapCtx (idsP xs) update
  convert isPolyTime_ite (PivotMachine.ltP t (fstP (sndP z))) (isPolyTime_pair newT table) (sndP (sndP z)) using 1
  funext f
  by_cases more : f.2.2.1<f.2.1 <;> simp [numericEvent,moved,holding,BoundedMachine.get,more]
end StaticRouting
end

-- QuotaComparison
section
namespace QuotaComparison
open BigOperators
variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]
def used (side : E → L) (f : E → ℚ) (u : L) := ∑ e, if side e=u then f e else 0
def Reject (side : E → L) (rank : E → ℕ) (cap : L → ℚ) (f : E → ℚ) (e : E) :=
  used side f (side e)=cap (side e) ∧ ∀ d, side d=side e → rank e<rank d → f d=0
def Stable (l : E → L) (r : E → R) (br sr : E → ℕ) (a : L → ℚ) (b : R → ℚ) (x : E → ℚ) :=
  (∀ e, 0≤x e) ∧ (∀ i, used l x i≤a i) ∧ (∀ j, used r x j≤b j) ∧
    ∀ e, Reject l br a x e ∨ Reject r sr b x e
def Strict (side : E → L) (rank : E → ℕ) := ∀ e d, side e=side d → rank e=rank d → e=d
omit [Fintype L] in
theorem opposite {s : E → L} {rank : E → ℕ} (strict : Strict s rank)
    {a b : L → ℚ} {x y : E → ℚ} (xn : ∀ e, 0≤x e) (yn : ∀ e, 0≤y e)
    {i j : E} (same : s i=s j) (gain : x i<y i) (loss : y j<x j)
    (atX : Reject s rank a x i) : ¬Reject s rank b y j := by
  intro atY
  rcases lt_trichotomy (rank i) (rank j) with lt|eq|gt
  · have zero := atX.2 j same.symm lt
    linarith only [zero,loss,yn j]
  · have eqn := strict i j same eq
    subst j
    exact (not_lt_of_ge gain.le) loss
  · have zero := atY.2 i same gt
    linarith only [zero,gain,xn i]
theorem sum_used (s : E → L) (f : E → ℚ) (P : L → Prop) [DecidablePred P] :
    (∑ i, if P i then used s f i else 0) = ∑ e, if P (s e) then f e else 0 := by
  classical
  calc
    _ = ∑ i, ∑ e, if s e=i then (if P i then f e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [h,used]
    _ = _ := by rw [Finset.sum_comm]; simp
/-- If left capacities weakly decrease and right capacities weakly increase,
every left endpoint's unused balance weakly decreases, for any stable choices. -/
theorem outside_mono {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr)
    {a A : L → ℚ} {b B : R → ℚ} {x y : E → ℚ}
    (hx : Stable l r br sr a b x) (hy : Stable l r br sr A B y)
    (ac : ∀ i, A i ≤ a i) (bc : ∀ j, b j ≤ B j) (i₀ : L) :
    A i₀-used l y i₀ ≤ a i₀-used l x i₀ := by
  classical
  by_contra! bad
  let buyers (i : L) := (i=i₀) ∨ ∃ e, l e=i ∧ x e<y e ∧ Reject l br a x e
  let sites (j : R) := ∃ e, r e=j ∧ y e<x e ∧ Reject r sr B y e
  have smaller : used l y i₀ < used l x i₀ := by linarith only [bad,ac i₀]
  have short : used l y i₀ < A i₀ := by linarith only [bad,hx.2.1 i₀]
  have buyers_le i (hi : buyers i) : used l y i ≤ used l x i := by
    rcases hi with h|⟨e,h,_,rej⟩
    · exact h ▸ smaller.le
    · subst i; exact (hy.2.1 _).trans ((ac _).trans_eq rej.1.symm)
  have sites_ge j (hj : sites j) : used r x j ≤ used r y j := by
    obtain ⟨e,eqn,_,rej⟩ := hj
    subst j; exact (hx.2.2.1 _).trans ((bc _).trans_eq rej.1.symm)
  have lost e (h : y e<x e) (left : buyers (l e)) : sites (r e) := by
    apply Exists.intro e
    refine ⟨rfl,h,(hy.2.2.2 e).resolve_left ?_⟩
    rcases left with atBase|⟨d,hd,hg,reject⟩
    · intro reject
      exact short.ne (by simpa only [atBase] using reject.1)
    · exact opposite bl hx.1 hy.1 hd hg h reject
  have gained e (h : x e<y e) (right : sites (r e)) : buyers (l e) := by
    obtain ⟨d,hd,hl,reject⟩ := right
    exact Or.inr ⟨e,rfl,h,(hx.2.2.2 e).resolve_right (opposite sl hy.1 hx.1 hd hl h reject)⟩
  have inequality : (∑ e, if sites (r e) then y e-x e else 0) ≤
      ∑ e, if buyers (l e) then y e-x e else 0 := by
    apply Finset.sum_le_sum
    intro e _
    by_cases a' : buyers (l e) <;> by_cases b' : sites (r e) <;> simp [a',b']
    · exact le_of_not_gt (fun h => b' (lost e h a'))
    · exact le_of_not_gt (fun h => a' (gained e h b'))
  have leftneg : (∑ i, if buyers i then used l y i else 0) < ∑ i, if buyers i then used l x i else 0 := by
    apply Finset.sum_lt_sum
    · intro i _; by_cases hb : buyers i <;> simp [hb,buyers_le i]
    · exact ⟨i₀,Finset.mem_univ _,by simpa [buyers] using smaller⟩
  have rightpos : (∑ j, if sites j then used r x j else 0) ≤ ∑ j, if sites j then used r y j else 0 := by
    apply Finset.sum_le_sum
    intro j _; by_cases hs : sites j <;> simp [hs,sites_ge j]
  rw [sum_used,sum_used] at leftneg rightpos
  have split (P : E → Prop) [DecidablePred P] :
      (∑ e, if P e then y e-x e else 0) =
      (∑ e, if P e then y e else 0) - ∑ e, if P e then x e else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _; by_cases h : P e <;> simp [h]
  rw [split,split] at inequality
  linarith
end QuotaComparison
end

-- QuotaSensitivity
section
namespace QuotaComparison
open BigOperators
variable {E L R : Type} [Fintype E] [Fintype L] [Fintype R]
  [DecidableEq L] [DecidableEq R]
omit [Fintype L] [Fintype R] in
theorem swap {l : E → L} {r : E → R} {br sr a b x} (h : Stable l r br sr a b x) :
    Stable r l sr br b a x :=
  ⟨h.1,h.2.2.1,h.2.1,fun e => (h.2.2.2 e).symm⟩
def purchase (l : E → L) (selected : L → Bool) (x : E → ℚ) :=
  ∑ i, if selected i then used l x i else 0
theorem purchase_edges (l : E → L) (sel : L → Bool) (x : E → ℚ) :
    purchase l sel x = ∑ e, if sel (l e) then x e else 0 := by
  classical
  unfold purchase
  calc
    _ = ∑ i, ∑ e, if l e=i then (if sel i then x e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      cases sel i <;> simp [used]
    _ = _ := by rw [Finset.sum_comm]; simp
theorem sum_balance (l : E → L) (x : E → ℚ) : ∑ i, used l x i = ∑ e, x e := by
  simpa [purchase] using purchase_edges l (fun _ => true) x
theorem pressure_sensitivity {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr) {a : L → ℚ} {rate : R → ℚ}
    (hr : ∀ j, 0≤rate j) {s t : ℚ} (hst : s≤t) {x y : E → ℚ}
    (hx : Stable l r br sr a (fun j => s*rate j) x)
    (hy : Stable l r br sr a (fun j => t*rate j) y) (sel : L → Bool) :
    0 ≤ purchase l sel y - purchase l sel x ∧
    purchase l sel y - purchase l sel x ≤ (t-s)*(∑ j,rate j) := by
  have increase (j : R) := mul_le_mul_of_nonneg_right hst (hr j)
  have buyers (i : L) : 0 ≤ used l y i - used l x i := by
    have h := outside_mono bl sl hx hy (fun _ => le_rfl) increase i
    linarith
  have sites (j : R) : used r y j - used r x j ≤ (t-s)*rate j := by
    have h := outside_mono sl bl (swap hy) (swap hx) increase (fun _ => le_rfl) j
    linarith
  have diff : purchase l sel y - purchase l sel x =
      ∑ i, if sel i then used l y i - used l x i else 0 := by
    unfold purchase
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : sel i <;> simp
  rw [diff]
  constructor
  · exact Finset.sum_nonneg fun i _ => by cases sel i <;> simp [buyers]
  · calc
      _ ≤ ∑ i, (used l y i-used l x i) := by
        apply Finset.sum_le_sum
        intro i _; cases sel i <;> simp [buyers]
      _ = ∑ j, (used r y j-used r x j) := by simp only [Finset.sum_sub_distrib,sum_balance]
      _ ≤ ∑ j, (t-s)*rate j := Finset.sum_le_sum fun j _ => sites j
      _ = _ := (Finset.mul_sum ..).symm
theorem private_unique {l : E → L} {r : E → R} {br sr : E → ℕ}
    (bl : Strict l br) (sl : Strict r sr) {a : L → ℚ} {rate : R → ℚ}
    (hr : ∀ j, 0≤rate j) {t : ℚ} {x y : E → ℚ}
    (hx : Stable l r br sr a (fun j => t*rate j) x)
    (hy : Stable l r br sr a (fun j => t*rate j) y) (sel : L → Bool) :
    purchase l sel x = purchase l sel y := by
  have h := pressure_sensitivity bl sl hr (le_refl t) hx hy sel
  linarith [h.1,h.2]
end QuotaComparison
end

-- QuotaMarket
section
namespace QuotaMarket
open QuotaComparison BigOperators ComplexityTheory BitstringEncoding PolyTimeLib
abbrev Bid := ℕ × ℕ × ℕ
abbrev Input := ℕ × List ℚ × List ℚ × List Bid × ℚ
def buys (z : Input) := z.2.1
def rates (z : Input) := z.2.2.1
def bids (z : Input) := z.2.2.2.1
def target (z : Input) := z.2.2.2.2
abbrev Edge (z : Input) := Fin (bids z).length
def buyer (z : Input) (e : Edge z) := ((bids z).get e).1
def site (z : Input) (e : Edge z) := ((bids z).get e).2.1
def rank (z : Input) (e : Edge z) := ((bids z).get e).2.2
def supplyAt (z : Input) (i : Fin (buys z).length) := (buys z).get i
def rateAt (z : Input) (j : Fin (rates z).length) := (rates z).get j
def privateAt (z : Input) (i : Fin (buys z).length) := decide (z.1 ≤ i.val)
structure Valid (z : Input) : Prop where
  buys_pos : ∀ a ∈ buys z, 0<a
  sites_pos : ∀ d ∈ rates z, 0<d
  indices : ∀ e : Edge z, buyer z e<(buys z).length ∧ site z e<(rates z).length
  prefs : ∀ i j : Edge z, i≠j → buyer z i=buyer z j → rank z i≠rank z j ∧ buyer z i<z.1
  pos : 0<target z
  high : target z < ∑ e : Edge z, if z.1≤buyer z e then (buys z)[buyer z e]?.getD 0 else 0
def l {z} (h : Valid z) (e : Edge z) : Fin (buys z).length := ⟨buyer z e,(h.indices e).1⟩
def r {z} (h : Valid z) (e : Edge z) : Fin (rates z).length := ⟨site z e,(h.indices e).2⟩
def edgeVal {z : Input} (a : List ℚ) (e : Edge z) := a[e.val]?.getD 0
def Good {z : Input} (h : Valid z) (t : ℚ) (x : Edge z → ℚ) :=
  Stable (l h) (r h) (rank z) Fin.val (supplyAt z) (fun j => t*rateAt z j) x
theorem strict_left {z : Input} (h : Valid z) : Strict (l h) (rank z) := by
  intro i j eqn same
  by_contra ne
  exact (h.prefs i j ne (congrArg Fin.val eqn)).1 same
theorem strict_right {z : Input} (h : Valid z) : Strict (r h) Fin.val :=
  fun _ _ _ eqn => Fin.ext eqn
theorem nonneg {z : Input} (h : Valid z) (j) : 0≤rateAt z j :=
  (h.sites_pos _ (List.get_mem ..)).le
theorem edge_le_used {E L : Type} [Fintype E] [DecidableEq L] (s : E → L) {x : E → ℚ}
    (nn : ∀ e, 0≤x e) (e : E) : x e≤used s x (s e) := by
  have a := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun d => if s d=s e then x d else 0) (fun d _ => by split <;> simp_all) (Finset.mem_univ e)
  simpa [used] using a
def L (z : Input) := PinWalk.bits z
def B (z : Input) := 2^(L z)
def U (z : Input) := 4*(B z)^3
theorem lengths (z : Input) :
    PinWalk.bits (buys z)≤L z ∧ PinWalk.bits (rates z)≤L z ∧
    PinWalk.bits (bids z)≤L z ∧ PinWalk.bits (target z)≤L z := by
  rcases z with ⟨k,bs,ss,es,T⟩
  simp only [buys,rates,bids,target,L,PinWalk.pair_bits]
  omega
theorem size (z : Input) : (bids z).length≤L z := (list_length_le_bitEncode_length _).trans (lengths z).2.2.1
theorem supply_size (z : Input) (i) : PinWalk.Height (supplyAt z i) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) ((elem_bitEncode_le_list_bitEncode (List.get_mem ..)).trans (lengths z).1)
theorem rate_size (z : Input) (j) : PinWalk.Height (rateAt z j) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) ((elem_bitEncode_le_list_bitEncode (List.get_mem ..)).trans (lengths z).2.1)
theorem target_size (z : Input) : PinWalk.Height (target z) (L z) :=
  PinWalk.height_mono (PinWalk.height_bits _) (lengths z).2.2.2
theorem supply_le (z : Input) (i) : supplyAt z i ≤ (B z:ℚ) := by
  let a := supplyAt z i
  have n := (supply_size z i).1
  have up : (a.num:ℚ) ≤ B z := by
    exact_mod_cast (Int.le_natAbs (a:=a.num)).trans (Int.ofNat_le.mpr n)
  change a ≤ (B z:ℚ)
  rw [← Rat.num_div_den a]
  apply (div_le_iff₀ (by exact_mod_cast a.den_pos)).mpr
  have b0 : 0 ≤ (B z:ℚ) := Nat.cast_nonneg _
  have d1 : (1:ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  nlinarith only [up,mul_nonneg b0 (sub_nonneg.mpr d1)]
theorem rate_lower {z : Input} (h : Valid z) (j) : (1:ℚ)≤(B z:ℚ)*rateAt z j := by
  let d := rateAt z j
  have pos : 0<d := h.sites_pos _ (List.get_mem ..)
  have n : 1≤d.num := Rat.num_pos.mpr pos
  have den : (d.den:ℚ) ≤ B z := by exact_mod_cast (rate_size z j).2
  have one : (1:ℚ)≤(d.num:ℚ) := by exact_mod_cast n
  change 1≤(B z:ℚ)*d
  rw [← Rat.num_div_den d,← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast d.den_pos)).mpr
  nlinarith only [den,mul_nonneg (Nat.cast_nonneg (α:=ℚ) (B z)) (sub_nonneg.mpr one)]
theorem edge_bound {z : Input} {h : Valid z} {t x} (ok : Good h t x) (e : Edge z) : x e≤B z :=
  ((edge_le_used _ ok.1 e).trans (ok.2.1 _)).trans (supply_le z _)
theorem purchase_zero {z : Input} {h : Valid z} {x} (ok : Good h 0 x) :
    purchase (l h) (privateAt z) x=0 := by
  have zero (e : Edge z) : x e=0 := le_antisymm
    ((edge_le_used _ ok.1 e).trans (by simpa using ok.2.2.1 (r h e))) (ok.1 e)
  simp [purchase_edges,zero]
theorem end_purchase {z : Input} {h : Valid z} {x} (ok : Good h (U z) x) :
    target z < purchase (l h) (privateAt z) x := by
  have eb := edge_bound ok
  have bpos : 0<(B z:ℚ) := by exact_mod_cast Nat.two_pow_pos _
  have nb : (bids z).length≤B z := (size z).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have slack j : used (r h) x j < (U z:ℚ)*rateAt z j := by
    have le : used (r h) x j ≤ (∑ _ : Edge z, (B z:ℚ)) := by
      apply Finset.sum_le_sum
      intro e _; split <;> first | exact eb _ | exact bpos.le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    have below := mul_le_mul_of_nonneg_right (show ((bids z).length:ℚ)≤B z by exact_mod_cast nb) bpos.le
    have last := mul_le_mul_of_nonneg_left (rate_lower h j) (mul_nonneg bpos.le bpos.le)
    simp only [U,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    nlinarith only [le,below,last,mul_pos bpos bpos]
  rw [purchase_edges]
  apply h.high.trans_eq
  apply Finset.sum_congr rfl
  intro e _
  by_cases priv : z.1≤buyer z e
  · have full := ((ok.2.2.2 e).resolve_right (fun no => (slack _).ne no.1)).1
    have alone : used (l h) x (l h e) = x e := by
      unfold used
      rw [Finset.sum_eq_single e]
      · simp
      · intro k _ ne
        have diff : l h k≠l h e := by
          intro eqn
          have orig := congrArg Fin.val eqn
          have lt := (h.prefs e k (Ne.symm ne) orig.symm).2
          omega
        simp [diff]
      · simp
    simp only [privateAt,l,priv,decide_true,ite_true]
    rw [← alone,full]
    simp [supplyAt,l,List.getElem?_eq_getElem (h.indices e).1]
  · simp [privateAt,l,priv]
end QuotaMarket
end

-- QuotaFace
section
namespace QuotaComparison
open BigOperators
variable {n u v : ℕ}
structure Rule (n : ℕ) where
  first : ℤ
  mult : ℤ
  keep : Fin n → Bool
  rhs : ℤ
def Rule.coeff (r : Rule n) : Fin (n+1) → ℤ :=
  Fin.cases r.first (fun e => if r.keep e then r.mult else 0)
def Rule.test (r : Rule n) (t : ℚ) (x : Fin n → ℚ) :=
  (r.first:ℚ)*(-t) + (r.mult:ℚ)*(∑ e, if r.keep e then x e else 0) ≤ r.rhs
def Rule.neg (r : Rule n) : Rule n := ⟨-r.first,-r.mult,r.keep,-r.rhs⟩
def Rule.rev (r : Rule n) (t : ℚ) (x : Fin n → ℚ) :=
  (r.rhs:ℚ) ≤ (r.first:ℚ)*(-t) + (r.mult:ℚ)*(∑ e, if r.keep e then x e else 0)
theorem neg_test (r : Rule n) (t x) : r.neg.test t x ↔ r.rev t x := by
  unfold Rule.test Rule.rev Rule.neg
  push_cast
  constructor <;> intro h <;> nlinarith only [h]
theorem rule_dot {K : Type} [Field K] [CharZero K] (r : Rule n) (z : Fin (n+1) → K) :
    (∑ j, (r.coeff j : K)*z j) =
      (r.first:K)*z 0 + (r.mult:K)*(∑ e, if r.keep e then z e.succ else 0) := by
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  cases h : r.keep e <;> simp [Rule.coeff,h]
def emptyRule : Rule n := ⟨0,0,fun _ => false,0⟩
def timeLo : Rule n := ⟨1,0,fun _ => false,0⟩
def timeHi (U : ℕ) : Rule n := ⟨-1,0,fun _ => false,U⟩
def edge (i : Fin n) (b : ℤ) : Rule n := ⟨0,1,fun e => decide (e=i),b⟩
def supply (s : Fin n → Bool) (a : ℚ) : Rule n := ⟨0,a.den,s,a.num⟩
def quota (s : Fin n → Bool) (d : ℚ) : Rule n := ⟨d.num,d.den,s,0⟩
theorem mul_den (a : ℚ) : (a.den:ℚ)*a=a.num := by
  conv_lhs => rhs; rw [← Rat.num_div_den a]
  field_simp
@[simp] theorem supply_test (s : Fin n → Bool) (a t x) :
    (supply s a).test t x ↔ (∑ e, if s e then x e else 0) ≤ a := by
  simp only [Rule.test,supply,Int.cast_zero,zero_mul,zero_add,Int.cast_natCast]
  rw [← mul_den a]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast a.den_pos)
@[simp] theorem supply_rev (s : Fin n → Bool) (a t x) :
    (supply s a).rev t x ↔ a ≤ ∑ e, if s e then x e else 0 := by
  simp only [Rule.rev,supply,Int.cast_zero,zero_mul,zero_add,Int.cast_natCast]
  rw [← mul_den a]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast a.den_pos)
@[simp] theorem quota_test (s : Fin n → Bool) (a t x) :
    (quota s a).test t x ↔ (∑ e, if s e then x e else 0) ≤ t*a := by
  simp only [Rule.test,quota,Int.cast_natCast,Int.cast_zero]
  rw [← mul_den a,← mul_le_mul_iff_right₀ (a:= (a.den:ℚ)) (by exact_mod_cast a.den_pos) (b:= ∑ e, if s e then x e else 0) (c:=t*a)]
  rw [show (a.den:ℚ)*a*(-t) = -((a.den:ℚ)*(t*a)) by ring]
  rw [add_comm,← sub_eq_add_neg,sub_nonpos]
  exact Iff.rfl
@[simp] theorem quota_rev (s : Fin n → Bool) (a t x) :
    (quota s a).rev t x ↔ t*a ≤ ∑ e, if s e then x e else 0 := by
  simp only [Rule.rev,quota,Int.cast_natCast,Int.cast_zero]
  rw [← mul_den a,← mul_le_mul_iff_right₀ (a:= (a.den:ℚ)) (by exact_mod_cast a.den_pos) (b:=t*a) (c:= ∑ e, if s e then x e else 0)]
  rw [show (a.den:ℚ)*a*(-t) = -((a.den:ℚ)*(t*a)) by ring]
  rw [add_comm,← sub_eq_add_neg,sub_nonneg]
  exact Iff.rfl
inductive Row (n u v : ℕ)
  | lo | hi | low (e : Fin n) | high (e : Fin n) | zero (e : Fin n)
  | buy (i : Fin u) | buyEq (i : Fin u) | site (j : Fin v) | siteEq (j : Fin v)
  | target
  deriving DecidableEq, Fintype
structure Face (n u v : ℕ) where
  l : Fin n → Fin u
  r : Fin n → Fin v
  a : Fin u → ℚ
  d : Fin v → ℚ
  selected : Fin u → Bool
  T : ℚ
  U : ℕ
  x : Fin n → ℚ
  t : ℚ
def Face.rule (f : Face n u v) : Row n u v → Rule n
  | .lo => timeLo
  | .hi => timeHi f.U
  | .low e => (edge e 0).neg
  | .high e => edge e f.U
  | .zero e => if f.x e=0 then edge e 0 else emptyRule
  | .buy i => supply (fun e => decide (f.l e=i)) (f.a i)
  | .buyEq i => if used f.l f.x i=f.a i then (supply (fun e => decide (f.l e=i)) (f.a i)).neg else emptyRule
  | .site j => quota (fun e => decide (f.r e=j)) (f.d j)
  | .siteEq j => if used f.r f.x j=f.t*f.d j then (quota (fun e => decide (f.r e=j)) (f.d j)).neg else emptyRule
  | .target => supply (fun e => f.selected (f.l e)) f.T
def Face.OK (f : Face n u v) (t : ℚ) (x : Fin n → ℚ) := ∀ k, (f.rule k).test t x
@[simp] theorem simple_empty (t x) : (emptyRule (n:=n)).test t x := by simp [Rule.test,emptyRule]
@[simp] theorem simple_lo (t x) : (timeLo (n:=n)).test t x ↔ 0≤t := by simp [Rule.test,timeLo]
@[simp] theorem simple_hi (U t x) : (timeHi (n:=n) U).test t x ↔ t≤U := by simp [Rule.test,timeHi]
@[simp] theorem simple_edge (e : Fin n) (b t x) : (edge e b).test t x ↔ x e≤b := by simp [Rule.test,edge]
@[simp] theorem simple_edge_rev (e : Fin n) (b t x) : (edge e b).rev t x ↔ (b:ℚ)≤x e := by simp [Rule.rev,edge]
theorem Face.initial (f : Face n u v) {br sr} (h : Stable f.l f.r br sr f.a (fun j => f.t*f.d j) f.x)
    (time : 0≤f.t ∧ f.t≤f.U) (cap : ∀ e, f.x e≤f.U) (purchase_le : purchase f.l f.selected f.x≤f.T) :
    f.OK f.t f.x := by
  rw [purchase_edges] at purchase_le
  intro k
  cases k with
  | lo => exact simple_lo .. |>.mpr time.1
  | hi => exact simple_hi .. |>.mpr time.2
  | low e => simpa [Face.rule,neg_test] using h.1 e
  | high e => simpa [Face.rule] using cap e
  | zero e => by_cases eqn : f.x e=0 <;> simp [Face.rule,eqn]
  | buy i => simpa [Face.rule,used] using h.2.1 i
  | buyEq i =>
    by_cases eqn : used f.l f.x i=f.a i
    · simp only [Face.rule,ite_eq_left eqn,neg_test,supply_rev,decide_eq_true_eq]
      exact eqn.ge
    · simp [Face.rule,eqn]
  | site j => simpa [Face.rule,used] using h.2.2.1 j
  | siteEq j =>
    by_cases eqn : used f.r f.x j=f.t*f.d j
    · simp only [Face.rule,ite_eq_left eqn,neg_test,quota_rev,decide_eq_true_eq]
      exact eqn.ge
    · simp [Face.rule,eqn]
  | target => simpa [Face.rule] using purchase_le
theorem Face.preserve (f : Face n u v) {br sr} (h : Stable f.l f.r br sr f.a (fun j => f.t*f.d j) f.x)
    {t x} (feas : f.OK t x) : Stable f.l f.r br sr f.a (fun j => t*f.d j) x ∧
      0≤t ∧ t≤f.U ∧ purchase f.l f.selected x≤f.T := by
  have nn (e : Fin n) : 0≤x e := by simpa [Face.rule,neg_test] using feas (.low e)
  have zeros e (z : f.x e=0) : x e=0 := le_antisymm (by simpa [Face.rule,z] using feas (.zero e)) (nn e)
  have buyers (i : Fin u) : used f.l x i≤f.a i := by simpa [Face.rule,used] using feas (.buy i)
  have sites (j : Fin v) : used f.r x j≤t*f.d j := by simpa [Face.rule,used] using feas (.site j)
  refine ⟨⟨nn,buyers,sites,fun e => ?_⟩,by simpa [Face.rule] using feas .lo,
    by simpa [Face.rule] using feas .hi,by simpa [Face.rule,purchase_edges] using feas .target⟩
  rcases h.2.2.2 e with a|b
  · left
    exact ⟨le_antisymm (buyers _) (by unfold used; simpa only [Face.rule,ite_eq_left a.1,neg_test,supply_rev,decide_eq_true_eq] using feas (.buyEq (f.l e))),
      fun d eqn lt => zeros d (a.2 d eqn lt)⟩
  · right
    exact ⟨le_antisymm (sites _) (by unfold used; simpa only [Face.rule,ite_eq_left b.1,neg_test,quota_rev,decide_eq_true_eq] using feas (.siteEq (f.r e))),
      fun d eqn lt => zeros d (b.2 d eqn lt)⟩
end QuotaComparison
end

-- QuotaVertex
section
namespace QuotaComparison
open BigOperators
variable {n u v : ℕ}
def Small (r : Rule n) (B : ℕ) := r.first.natAbs ≤ B ∧ r.mult.natAbs ≤ B
theorem neg_small {r : Rule n} {B : ℕ} (h : Small r B) : Small r.neg B := by
  simpa only [Small,Rule.neg,Int.natAbs_neg] using h
theorem small (f : Face n u v) (B : ℕ) (hb : 1≤B)
    (bu : ∀ i,(f.a i).den≤B) (si : ∀ j,(f.d j).num.natAbs≤B ∧ (f.d j).den≤B)
    (tg : f.T.den≤B) (k : Row n u v) : Small (f.rule k) B := by
  have empty : Small (emptyRule (n:=n)) B := by simp [Small,emptyRule]
  have edge' (e : Fin n) (b : ℤ) : Small (edge e b) B := by simp [Small,edge,hb]
  have buy (i : Fin u) : Small (supply (fun e => decide (f.l e=i)) (f.a i)) B := by simp [Small,supply,bu]
  have site (j : Fin v) : Small (quota (fun e => decide (f.r e=j)) (f.d j)) B := si j
  cases k with
  | lo => simpa [Face.rule,Small,timeLo] using hb
  | hi => simpa [Face.rule,Small,timeHi] using hb
  | low e => exact neg_small (edge' e 0)
  | high e => exact edge' e _
  | zero e => simp only [Face.rule]; split <;> first | exact edge' e _ | exact empty
  | buy i => exact buy i
  | buyEq i => simp only [Face.rule]; split <;> first | exact neg_small (buy i) | exact empty
  | site j => exact site j
  | siteEq j => simp only [Face.rule]; split <;> first | exact neg_small (site j) | exact empty
  | target => simpa [Small,Face.rule,supply] using tg
theorem Face.vertex (f : Face n u v) (B : ℕ) (hb : 1≤B)
    (bu : ∀ i,(f.a i).den≤B) (si : ∀ j,(f.d j).num.natAbs≤B ∧ (f.d j).den≤B)
    (tg : f.T.den≤B) (start : f.OK f.t f.x) :
    ∃ t x, f.t≤t ∧ f.OK t x ∧ t.den≤(n+1).factorial * B^(n+1) := by
  classical
  let eqv := Fintype.equivFin (Row n u v)
  let rows := Fintype.card (Row n u v)
  let A (i : Fin rows) := (f.rule (eqv.symm i)).coeff
  let b (i : Fin rows) := (f.rule (eqv.symm i)).rhs
  have size (i j) : (A i j).natAbs≤B := by
    let r := f.rule (eqv.symm i)
    have h : Small r B := small f B hb bu si tg _
    change (r.coeff j).natAbs≤B
    cases j using Fin.cases with
    | zero => exact h.1
    | succ e => cases he : r.keep e <;> simp [Rule.coeff,he,h.2]
  let z : Fin (n+1) → ℚ := Fin.cases (-f.t) f.x
  have startQ (i : Fin rows) : ∑ j,(A i j : ℚ)*z j ≤ b i := by
    change ∑ j, ((f.rule (eqv.symm i)).coeff j : ℚ)*z j ≤ (f.rule (eqv.symm i)).rhs
    rw [rule_dot]
    exact start _
  have startR (i : Fin rows) : ∑ j,(A i j : ℝ)*(z j : ℝ) ≤ b i := by exact_mod_cast startQ i
  have box (w : Fin (n+1) → ℝ) (hw : ∀ i, ∑ j,(A i j : ℝ)*w j ≤ b i) (j) : |w j| ≤ f.U := by
    have raw (k : Row n u v) : (∑ j, ((f.rule k).coeff j : ℝ)*w j)≤(f.rule k).rhs := by
      simpa only [A,b,Equiv.symm_apply_apply] using hw (eqv k)
    cases j using Fin.cases with
    | zero =>
      have high := raw .lo
      have low := raw .hi
      simp [rule_dot,Face.rule,timeLo,timeHi] at high low
      exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) f.U]⟩
    | succ e =>
      have high := raw (.high e)
      have low := raw (.low e)
      simp [rule_dot,Face.rule,edge,Rule.neg] at high low
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) f.U],high⟩
  obtain ⟨w,hw,minimal,den⟩ := KintaliCramer.polytope_min_cramer A b 0 B size f.U
    ⟨fun j => (z j:ℝ),startR⟩ box
  have cmp : w 0≤z 0 := by exact_mod_cast minimal _ startR
  refine ⟨-w 0,fun e => w e.succ,by change w 0≤ -f.t at cmp; linarith,?_,by simpa using den⟩
  intro k
  have row := hw (eqv k)
  simp only [A,b,Equiv.symm_apply_apply,rule_dot] at row
  simpa only [Rule.test,neg_neg] using row
end QuotaComparison
end

-- QuotaContact
section
namespace QuotaComparison
open BigOperators
theorem last_small (P : ℚ → Prop) (U D : ℕ) (start : P 0)
    (range : ∀ t : ℚ, P t → 0 ≤ t ∧ t ≤ U)
    (extendP : ∀ t, P t → ∃ s, t ≤ s ∧ P s ∧ s.den ≤ D) :
    ∃ s, P s ∧ s.den ≤ D ∧ ∀ t, P t → t ≤ s := by
  classical
  let pairs := (Finset.range (U*D+1)) ×ˢ (Finset.range (D+1))
  let vals := (pairs.image fun z : ℕ × ℕ => (z.1:ℚ)/(z.2:ℚ)).filter (fun s => P s ∧ s.den ≤ D)
  have mem s (hp : P s) (hd : s.den ≤ D) : s ∈ vals := by
    obtain ⟨lo,hi⟩ := range s hp
    have sn : 0 ≤ s.num := Rat.num_nonneg.mpr lo
    have repr : (s.num.toNat:ℚ)/(s.den:ℚ)=s := by
      rw [← Int.cast_natCast (R:=ℚ) s.num.toNat,Int.toNat_of_nonneg sn,Rat.num_div_den]
    have bound := (div_le_iff₀ (by exact_mod_cast s.den_pos : (0:ℚ)<s.den)).mp (repr.trans_le hi)
    have bound' : s.num.toNat ≤ U*s.den := by exact_mod_cast bound
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(s.num.toNat,s.den),?_,repr⟩,hp,hd⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (bound'.trans (Nat.mul_le_mul_left U hd))),Finset.mem_range.mpr (by omega)⟩
  obtain ⟨a,_,ha,ad⟩ := extendP 0 start
  have ne : vals.Nonempty := ⟨a,mem a ha ad⟩
  let s := vals.max' ne
  have spec := (Finset.mem_filter.mp (vals.max'_mem ne)).2
  refine ⟨s,spec.1,spec.2,?_⟩
  intro t ht
  obtain ⟨b,le,pb,db⟩ := extendP t ht
  exact le.trans (vals.le_max' b (mem b pb db))
theorem static_contact {n u v : ℕ} (l : Fin n → Fin u) (r : Fin n → Fin v) (br sr : Fin n → ℕ)
    (bl : Strict l br) (sl : Strict r sr) (a : Fin u → ℚ) (d : Fin v → ℚ) (rates : ∀ j,0 ≤ d j)
    (selected : Fin u → Bool) (T : ℚ) (U B : ℕ) (hb : 1 ≤ B)
    (bu : ∀ i,(a i).den ≤ B) (si : ∀ j,(d j).num.natAbs ≤ B ∧ (d j).den ≤ B) (tg : T.den ≤ B)
    (F : ℚ → Fin n → ℚ) (valid : ∀ t, 0 ≤ t → Stable l r br sr a (fun j => t*d j) (F t))
    (cap : ∀ t : ℚ, 0 ≤ t → t ≤ U → ∀ e, F t e ≤ U)
    (beginAt : purchase l selected (F 0) ≤ T) (endAt : T<purchase l selected (F U)) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ U ∧ q.den ≤ (n+1).factorial*B^(n+1) ∧ purchase l selected (F q)=T ∧
      ∀ t, 0 ≤ t → (purchase l selected (F t) ≤ T ↔ t ≤ q) := by
  let m (t : ℚ) := purchase l selected (F t)
  let P (t : ℚ) := (0 ≤ t ∧ t ≤ U) ∧ m t ≤ T
  have mono {s t : ℚ} (hs : 0 ≤ s) (hst : s ≤ t) : m s ≤ m t :=
    sub_nonneg.mp (pressure_sensitivity bl sl rates hst (valid s hs) (valid t (hs.trans hst)) selected).1
  have dom (t : ℚ) (hp : P t) : ∃ q, t ≤ q ∧ P q ∧ q.den ≤ (n+1).factorial*B^(n+1) := by
    let face : Face n u v := ⟨l,r,a,d,selected,T,U,F t,t⟩
    have hf := valid t hp.1.1
    have init := face.initial hf hp.1 (cap t hp.1.1 hp.1.2) hp.2
    obtain ⟨q,x,hq,ok,den⟩ := face.vertex B hb bu si tg init
    obtain ⟨stable,lo,hi,below⟩ := face.preserve hf ok
    have ident := private_unique bl sl rates stable (valid q lo) selected
    exact ⟨q,hq,⟨⟨lo,hi⟩,ident.ge.trans below⟩,den⟩
  obtain ⟨q,hq,den,last⟩ := last_small P U _ ⟨⟨le_rfl,Nat.cast_nonneg _⟩,beginAt⟩ (fun _ h => h.1) dom
  obtain ⟨⟨qlo,qhi⟩,qval⟩ := hq
  have belowU : q<(U:ℚ) := lt_of_le_of_ne qhi (fun h => by subst q; exact (not_lt_of_ge qval) endAt)
  have eqn : m q=T := by
    apply le_antisymm qval
    by_contra! lt
    let C := ∑ j,d j
    have Cnn : 0 ≤ C := Finset.sum_nonneg fun j _ => rates j
    let step := min (((U:ℚ)-q)/2) ((T-m q)/(C+1))
    have pos : 0<step := lt_min (by linarith) (div_pos (sub_pos.mpr lt) (by linarith))
    have inRange : q+step ≤ U := by have h := min_le_left (((U:ℚ)-q)/2) ((T-m q)/(C+1)); dsimp [step]; linarith
    have cost : step*(C+1) ≤ T-m q := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have sens := (pressure_sensitivity bl sl rates (show q ≤ q+step by linarith)
      (valid q qlo) (valid (q+step) (by linarith)) selected).2
    change m (q+step)-m q ≤ (q+step-q)*C at sens
    have newVal : m (q+step) ≤ T := by nlinarith only [cost,sens,pos]
    have impossible := last _ ⟨⟨by linarith,inRange⟩,newVal⟩
    linarith
  refine ⟨q,qlo,qhi,den,eqn,fun t ht => ⟨?_,fun le => (mono ht le).trans_eq eqn⟩⟩
  intro accept
  by_cases h : t ≤ (U:ℚ)
  · exact last _ ⟨⟨ht,h⟩,accept⟩
  · exact False.elim ((not_lt_of_ge ((mono (Nat.cast_nonneg U) (le_of_not_ge h)).trans accept)) endAt)
end QuotaComparison
end

-- QuotaRoute

end BidMarket
