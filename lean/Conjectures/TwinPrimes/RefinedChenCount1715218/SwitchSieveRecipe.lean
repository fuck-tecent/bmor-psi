import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Bjs.Sieve.RosserIwaniecComb.MainTermIdentity
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveBoundary
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveColumn
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartSieveSigned

open Finset
open scoped BigOperators

namespace ChenTriangle

def noHits {ι : Type*} (P : Finset ι) (hit : ι → Prop) [DecidablePred hit] : ℝ :=
  if ∃ p ∈ P, hit p then 0 else 1

def hitFilter {ι : Type*} (P : Finset ι) (hit : ι → Prop) [DecidablePred hit] :=
  P.filter hit

/-- Partition the obstruction by its least member. -/
theorem noHits_split {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop) [DecidablePred hit] :
    noHits P hit =
      1 - ∑ p ∈ hitFilter P hit, noHits (P.filter (· < p)) hit := by
  let H := hitFilter P hit
  by_cases hem : H = ∅
  · have he : ¬ ∃ p ∈ P, hit p := by
      rintro ⟨p,hp,hh⟩
      have hp' : p ∈ H := mem_filter.mpr ⟨hp,hh⟩
      simp [hem] at hp'
    simp [noHits,he,show hitFilter P hit=∅ from hem]
  · have hh := nonempty_iff_ne_empty.mpr hem
    let a := H.min' hh
    have ha : a ∈ H := min'_mem H hh
    have hhit : ∃ p ∈ P, hit p := ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    have hbelow : ¬ ∃ p ∈ P.filter (· < a), hit p := by
      rintro ⟨p,hp,hp'⟩
      have hi : p ∈ H := mem_filter.mpr ⟨(mem_filter.mp hp).1,hp'⟩
      exact not_lt_of_ge (min'_le H p hi) (mem_filter.mp hp).2
    change _ = 1 - ∑ p ∈ H, _
    rw [noHits, ite_eq_left hhit]
    rw [sum_eq_single_of_mem a ha (fun p hp hpa => ?_), noHits, ite_eq_right hbelow, sub_self]
    unfold noHits
    refine ite_eq_left ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩,(mem_filter.mp ha).2⟩
    exact lt_of_le_of_ne (min'_le H p hp) (Ne.symm hpa)

/-- Signed upper/lower recursion valid for arbitrary certified child bounds. -/
theorem upper_of_children {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (L : ι → ℝ)
    (h : ∀ p ∈ hitFilter P hit, L p ≤ noHits (P.filter (· < p)) hit) :
    noHits P hit ≤ 1 - ∑ p ∈ hitFilter P hit, L p := by
  rw [noHits_split]
  exact sub_le_sub_left (sum_le_sum h) _

theorem lower_of_children {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (U : ι → ℝ)
    (h : ∀ p ∈ hitFilter P hit, noHits (P.filter (· < p)) hit ≤ U p) :
    1 - ∑ p ∈ hitFilter P hit, U p ≤ noHits P hit := by
  rw [noHits_split]
  exact sub_le_sub_left (sum_le_sum h) _

/-- Apply the least-prime split after certifiably discarding some children. -/
theorem upper_of_subchildren {ι : Type*} [LinearOrder ι] (P Q : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (hQ : Q ⊆ P) (L : ι → ℝ)
    (h : ∀ p ∈ hitFilter Q hit, L p ≤ noHits (P.filter (· < p)) hit) :
    noHits P hit ≤ 1 - ∑ p ∈ hitFilter Q hit, L p := by
  rw [noHits_split]
  apply sub_le_sub_left
  refine (sum_le_sum h).trans ?_
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hQ)
  intro _ _ _
  unfold noHits
  split <;> norm_num

private theorem noHits_nonneg {ι : Type*} (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] : 0 ≤ noHits P hit := by
  unfold noHits
  split <;> norm_num

/-- Split the larger prime contribution after presieving a smaller initial segment. -/
theorem noHits_cut {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (u : ι) :
    noHits P hit =
      noHits (P.filter (· < u)) hit - ∑ p ∈ hitFilter (P.filter (u ≤ ·)) hit,
        noHits (P.filter (· < p)) hit := by
  classical
  have hd : Disjoint (hitFilter (P.filter (· < u)) hit) (hitFilter (P.filter (u ≤ ·)) hit) := by
    rw [disjoint_left]
    intro a ha hb
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2
    exact lt_irrefl _ (lt_of_lt_of_le ha' hb')
  have he : hitFilter (P.filter (· < u)) hit ∪ hitFilter (P.filter (u ≤ ·)) hit = hitFilter P hit := by
    ext x
    unfold hitFilter
    simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨⟨hp,_⟩,hh⟩|⟨⟨hp,_⟩,hh⟩) <;> exact ⟨hp,hh⟩
    · rintro ⟨hp,hh⟩
      rcases lt_or_ge x u with hx|hx
      · exact Or.inl ⟨⟨hp,hx⟩,hh⟩
      · exact Or.inr ⟨⟨hp,hx⟩,hh⟩
  have hterm (p : ι) (hp : p ∈ hitFilter (P.filter (· < u)) hit) :
      ((P.filter (· < u)).filter (· < p)) = P.filter (· < p) := by
    have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hp'⟩,h.2⟩⟩
  have hp := noHits_split (P.filter (· < u)) hit
  have hp' : noHits (P.filter (· < u)) hit =
      1 - ∑ p ∈ hitFilter (P.filter (· < u)) hit, noHits (P.filter (· < p)) hit := by
    apply hp.trans
    congr 1
    exact sum_congr rfl (fun p hp => congrArg (fun Q => noHits Q hit) (hterm p hp))
  rw [noHits_split P hit, ← he, sum_union hd, hp']
  ring

theorem upper_of_cut_children {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (u : ι) (B : ℝ) (L : ι → ℝ)
    (hB : noHits (P.filter (· < u)) hit ≤ B)
    (h : ∀ p ∈ hitFilter (P.filter (u ≤ ·)) hit, L p ≤ noHits (P.filter (· < p)) hit) :
    noHits P hit ≤ B - ∑ p ∈ hitFilter (P.filter (u ≤ ·)) hit, L p := by
  rw [noHits_cut P hit u]
  exact sub_le_sub hB (sum_le_sum h)

theorem lower_of_cut_children {ι : Type*} [LinearOrder ι] (P : Finset ι) (hit : ι → Prop)
    [DecidablePred hit] (u : ι) (B : ℝ) (U : ι → ℝ)
    (hB : B ≤ noHits (P.filter (· < u)) hit)
    (h : ∀ p ∈ hitFilter (P.filter (u ≤ ·)) hit, noHits (P.filter (· < p)) hit ≤ U p) :
    B - ∑ p ∈ hitFilter (P.filter (u ≤ ·)) hit, U p ≤ noHits P hit := by
  rw [noHits_cut P hit u]
  exact sub_le_sub hB (sum_le_sum h)

end ChenTriangle

end PartSieveSigned

section PartSieveSplit

open Finset BuchstabSwitching

namespace ChenTriangle

noncomputable section

/-- Divide a powerset at a threshold, labeling the upper part by its unique maximum. -/
theorem powerset_cut (P : Finset ℕ) (u : ℕ) (w : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, w S =
      (∑ S ∈ (P.filter (· < u)).powerset, w S) +
      ∑ p ∈ P.filter (u ≤ ·), ∑ S ∈ (P.filter (· < p)).powerset, w (insert p S) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | @insert p P hmax ih =>
    have hp : p ∉ P := fun h => (hmax p h).false
    by_cases h : p < u
    · have hl : ∀ q ∈ insert p P, q < u := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact h
        · exact (hmax q hq).trans h
      rw [filter_true_of_mem hl, filter_false_of_mem (fun q hq => (hl q hq).not_ge)]
      simp
    · have hp' : p ∉ P.filter (u ≤ ·) := fun e => hp (mem_filter.mp e).1
      have he : (insert p P).filter (· < p) = P := by
        rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem hmax]
      have hs : (∑ q ∈ P.filter (u ≤ ·), ∑ S ∈ ((insert p P).filter (· < q)).powerset,
          w (insert q S)) =
          ∑ q ∈ P.filter (u ≤ ·), ∑ S ∈ (P.filter (· < q)).powerset, w (insert q S) := by
        refine sum_congr rfl fun q hq => ?_
        rw [filter_insert,ite_eq_right (hmax q (mem_filter.mp hq).1).asymm]
      rw [sum_powerset_insert hp,ih,filter_insert,ite_eq_right h,filter_insert,
        ite_eq_left (le_of_not_gt h),sum_insert hp',he,hs]
      ring

def signedMono (g : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p

theorem signedMono_insert (g : ℕ → ℝ) {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    signedMono g (insert p S) = -(g p * signedMono g S) := by
  rw [signedMono,signedMono,card_insert_of_notMem hp,prod_insert hp,pow_succ]
  ring

theorem signed_cut (g : ℕ → ℝ) (P : Finset ℕ) (u : ℕ)
    (A : Finset ℕ → Prop) (B : ℕ → Finset ℕ → Prop)
    [DecidablePred A] [∀ p, DecidablePred (B p)]
    (h : ∀ p ∈ P.filter (u ≤ ·), ∀ S ∈ (P.filter (· < p)).powerset,
      A (insert p S) ↔ B p S) :
    (∑ S ∈ P.powerset.filter A, signedMono g S) =
      (∑ S ∈ (P.filter (· < u)).powerset.filter A, signedMono g S) -
      ∑ p ∈ P.filter (u ≤ ·), g p *
        ∑ S ∈ (P.filter (· < p)).powerset.filter (B p), signedMono g S := by
  rw [sum_filter,sum_filter,powerset_cut P u,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [sum_filter,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hn : p ∉ S := fun e => (mem_filter.mp (mem_powerset.mp hS e)).2.false
  rw [signedMono_insert g hn]
  by_cases e : B p S <;> simp [h p hp S hS,e]

/-- Exact upper recursion. The cubic test is the only guard at this step. -/
theorem WPlus_cut (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) (u : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    WPlus g D P = WPlus g D (P.filter (· < u)) -
      ∑ p ∈ P.filter (u ≤ ·), g p *
        (if (p : ℝ)^3 < D then WMinus g (D / p) (P.filter (· < p)) else 0) := by
  classical
  let B (p : ℕ) (S : Finset ℕ) := (p : ℝ)^3 < D ∧ DMinus (D / p) S
  have h := signed_cut g P u (DPlus D) B (fun p hp S hS =>
    DPlus_insert (hP p (mem_filter.mp hp).1) (fun q hq => (mem_filter.mp (mem_powerset.mp hS hq)).2))
  refine h.trans ?_
  congr 1
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : (p:ℝ)^3 < D
  · simp only [B,hp,true_and,↓reduceIte,WMinus,signedMono]
  · simp [B,hp]

/-- Exact lower recursion. Every large prime leads to an upper node. -/
theorem WMinus_cut (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) (u : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) :
    WMinus g D P = WMinus g D (P.filter (· < u)) -
      ∑ p ∈ P.filter (u ≤ ·), g p * WPlus g (D / p) (P.filter (· < p)) := by
  exact signed_cut g P u (DMinus D) (fun p => DPlus (D / p)) (fun p hp S hS =>
    DMinus_insert (hP p (mem_filter.mp hp).1) (fun q hq => (mem_filter.mp (mem_powerset.mp hS hq)).2))

end

end ChenTriangle

end PartSieveSplit

section PartSieveTree

open Finset BuchstabSwitching

namespace ChenTriangle

noncomputable section

/-- Each split keeps a complete Rosser sieve below the threshold.
The children may depend on the whole initial product through their defining function. -/
inductive SieveTree where
  | endBranch
  | rosser (level : ℝ)
  | split (cut : ℕ) (seed : ℝ) (child : ℕ → SieveTree)

def hitWeight (hit : ℕ → Prop) [DecidablePred hit] (p : ℕ) : ℝ :=
  if hit p then 1 else 0

theorem sieveV_hits (hit : ℕ → Prop) [DecidablePred hit] (P : Finset ℕ) :
    sieveV (hitWeight hit) P = noHits P hit := by
  unfold sieveV noHits
  split
  · rename_i h
    obtain ⟨p,hp,hh⟩ := h
    exact prod_eq_zero hp (by simp [hitWeight,hh])
  · rename_i h
    exact prod_eq_one fun p hp => by simp [hitWeight,show ¬hit p from fun e => h ⟨p,hp,e⟩]

theorem signed_main_bounds (D : ℝ) (P : Finset ℕ) (g : ℕ → ℝ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) :
    sieveV g P ≤ WPlus g D P ∧ WMinus g D P ≤ sieveV g P := by
  rw [WPlus,WMinus,ri_main_term_upper_eq g D P hP,ri_main_term_lower_eq g D P hP]
  exact ⟨le_add_of_nonneg_right (sum_nonneg fun _ _ => Boundary.boundary_nonneg hg),
    sub_le_self _ (sum_nonneg fun _ _ => Boundary.boundary_nonneg hg)⟩

theorem signed_hit_bounds (D : ℝ) (P : Finset ℕ) (hit : ℕ → Prop)
    [DecidablePred hit] (hP : ∀ p ∈ P, 1 ≤ p) :
    noHits P hit ≤ WPlus (hitWeight hit) D P ∧
      WMinus (hitWeight hit) D P ≤ noHits P hit := by
  rw [← sieveV_hits]
  apply signed_main_bounds D P _ hP
  intro p _
  unfold hitWeight
  split <;> norm_num

namespace SieveTree

def base (upper : Bool) (g : ℕ → ℝ) (D : ℝ) (P : Finset ℕ) :=
  if upper then WPlus g D P else WMinus g D P

/-- Evaluate a signed tree. The upper orientation is true.
An omitted child contributes the trivial bound in its orientation. -/
def eval : SieveTree → Bool → (ℕ → ℝ) → Finset ℕ → ℝ
  | .endBranch, b, _, _ => if b then 1 else 0
  | .rosser D, b, g, P => base b g D P
  | .split u seed child, b, g, P =>
      base b g seed (P.filter (· < u)) -
      ∑ p ∈ P.filter (u ≤ ·), g p * (child p).eval (!b) g (P.filter (· < p))

theorem eval_hits (T : SieveTree) (P : Finset ℕ) (hit : ℕ → Prop)
    [DecidablePred hit] (hP : ∀ p ∈ P, 1 ≤ p) :
    noHits P hit ≤ T.eval true (hitWeight hit) P ∧
      T.eval false (hitWeight hit) P ≤ noHits P hit := by
  induction T generalizing P with
  | endBranch =>
    simp only [eval,Bool.false_eq_true,↓reduceIte]
    unfold noHits
    split <;> norm_num
  | rosser D =>
    simpa only [eval,base,Bool.false_eq_true,↓reduceIte] using signed_hit_bounds D P hit hP
  | split u seed child ih =>
    have h0 := signed_hit_bounds seed (P.filter (· < u)) hit
      (fun p hp => hP p (mem_filter.mp hp).1)
    have hr (b : Bool) :
        (∑ p ∈ P.filter (u ≤ ·), hitWeight hit p *
          (child p).eval b (hitWeight hit) (P.filter (· < p))) =
        ∑ p ∈ hitFilter (P.filter (u ≤ ·)) hit,
          (child p).eval b (hitWeight hit) (P.filter (· < p)) := by
      rw [hitFilter,sum_filter (s := P.filter (u ≤ ·))]
      simp only [hitWeight,ite_mul,one_mul,zero_mul]
    simp only [eval,Bool.not_true,Bool.not_false,hr,base,Bool.false_eq_true,↓reduceIte]
    constructor
    · exact upper_of_cut_children P hit u _ _ h0.1 (fun p _ =>
        (ih p _ (fun q hq => hP q (mem_filter.mp hq).1)).2)
    · exact lower_of_cut_children P hit u _ _ h0.2 (fun p _ =>
        (ih p _ (fun q hq => hP q (mem_filter.mp hq).1)).1)

/-- The excess of an upper node over its original Rosser level.
A newly opened lower child above the cubic cutoff enters with negative sign. -/
theorem split_upper_excess (u : ℕ) (seed D : ℝ) (child : ℕ → SieveTree)
    (g : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    (split u seed child).eval true g P - WPlus g D P =
      (WPlus g seed (P.filter (· < u)) - WPlus g D (P.filter (· < u))) +
      ∑ p ∈ P.filter (u ≤ ·), g p *
        ((if (p:ℝ)^3 < D then WMinus g (D / p) (P.filter (· < p)) else 0) -
          (child p).eval false g (P.filter (· < p))) := by
  rw [WPlus_cut g D P u hP,eval]
  simp only [base,↓reduceIte,Bool.not_true,mul_sub,sum_sub_distrib]
  ring

/-- The deficit of a lower node from its original Rosser level. -/
theorem split_lower_deficit (u : ℕ) (seed D : ℝ) (child : ℕ → SieveTree)
    (g : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) :
    WMinus g D P - (split u seed child).eval false g P =
      (WMinus g D (P.filter (· < u)) - WMinus g seed (P.filter (· < u))) +
      ∑ p ∈ P.filter (u ≤ ·), g p *
        ((child p).eval true g (P.filter (· < p)) -
          WPlus g (D / p) (P.filter (· < p))) := by
  rw [WMinus_cut g D P u hP,eval]
  simp only [base,Bool.false_eq_true,↓reduceIte,Bool.not_false,mul_sub,sum_sub_distrib]
  ring

end SieveTree

end

end ChenTriangle

end PartSieveTree

section PartSieveLocal

open Finset ChenCore Dyadic2k.RI TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

noncomputable section

def hitDiv (m : ℕ) := hitWeight (fun p : ℕ => p ∣ m)

lemma seed_sum_eq {m U : ℕ} {seed : ArithmeticFunction ℝ} (hm : m ≠ 0)
    (hs : ∀ d, ¬ (Odd d ∧ d ≤ U) → seed d = 0) :
    divisorSum seed m = ∑ d ∈ oddModuli U, seed d * hitDiv m d := by
  simp only [hitDiv,hitWeight,mul_ite,mul_one,mul_zero]
  rw [divisorSum,← sum_filter]
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm⟩) ?_
  intro d hd hn
  apply hs
  rintro ⟨ho,hD⟩
  have hdiv := (Nat.mem_divisors.mp hd).1
  have h₁ : 1 ≤ d := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm)
  exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hD⟩,ho⟩,hdiv⟩)

private theorem local_product {r : ℕ} {x : Fin r → ℕ} {d : ℕ}
    (hx : StrictAnti x) (hp : ∀ i, (x i).Prime) (hd : ∀ i, Nat.Coprime d (x i))
    (g : ℕ → ℝ) (h : ∀ a b, Nat.Coprime a b → g (a*b) = g a * g b) :
    g (d * ∏ i, x i) = g d * ∏ i, g (x i) := by
  generalize (univ : Finset (Fin r)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcp : Nat.Coprime (x i) (∏ j ∈ S, x j) := Nat.Coprime.prod_right fun j hj =>
      (hp i).coprime_iff_not_dvd.mpr fun hdiv =>
        hi (hx.injective ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hdiv) ▸ hj)
    have hdi : Nat.Coprime (x i) (d * ∏ j ∈ S, x j) :=
      Nat.coprime_mul_iff_right.mpr ⟨(hd i).symm,hcp⟩
    rw [prod_insert hi,prod_insert hi,mul_left_comm d,h _ _ hdi,ih,mul_left_comm (g d)]

lemma hitDiv_prod {r : ℕ} {x : Fin r → ℕ} {d : ℕ}
    (hx : StrictAnti x) (hp : ∀ i, (x i).Prime) (hd : ∀ i, Nat.Coprime d (x i)) (m : ℕ) :
    hitDiv m (d * ∏ i, x i) = hitDiv m d * ∏ i, hitDiv m (x i) := by
  apply local_product hx hp hd
  intro a b h
  have he : a*b ∣ m ↔ a ∣ m ∧ b ∣ m :=
    ⟨fun e => ⟨(dvd_mul_right a b).trans e,(dvd_mul_left b a).trans e⟩,
      fun e => h.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
  by_cases ha : a ∣ m <;> by_cases hb : b ∣ m <;> simp [hitDiv,hitWeight,he,ha,hb]

lemma totient_prod_eq {r : ℕ} {x : Fin r → ℕ} {d : ℕ}
    (hx : StrictAnti x) (hp : ∀ i, (x i).Prime) (ho : ∀ i, 2 < x i)
    (hd : ∀ i, Nat.Coprime d (x i)) :
    1 / ((d * ∏ i, x i).totient:ℝ) = 1 / (d.totient:ℝ) * ∏ i, chenG (x i) := by
  have h := local_product hx hp hd (fun n => 1 / (n.totient:ℝ))
    (fun a b hab => by rw [Nat.totient_mul hab,Nat.cast_mul,one_div,one_div,one_div,mul_inv])
  refine h.trans ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [chenG,ite_eq_left (ho i),Nat.totient_prime (hp i),Nat.cast_sub (hp i).one_le,Nat.cast_one]

lemma boxAllowed_prod {r : ℕ} {x : Fin r → ℕ} {d : ℕ} {H : Finset ℕ}
    (hd : boxAllowed H d) (hx : ∀ i, boxAllowed H (x i)) :
    boxAllowed H (d * ∏ i, x i) := by
  rw [boxAllowed_mul]
  exact ⟨hd,fun m hm => Nat.Coprime.prod_right fun i _ => hx i m hm⟩

lemma sum_hits_eq {I J : Finset ℕ} {d : ℕ} (h : boxAllowed (I ∪ J) d)
    (hmin : ∀ a ∈ I, ∀ b ∈ J, 2 < a*b) :
    (∑ y ∈ I ×ˢ J, hitDiv (y.1*y.2-2) d) =
      ((I ×ˢ J).card:ℝ)*(1/(d.totient:ℝ)) + (boxDisc I J d).re := by
  have hc : (I ×ˢ J).filter (fun x => Nat.Coprime (x.1*x.2) d) = I ×ˢ J := by
    exact filter_eq_self.mpr fun _ hm => Nat.coprime_mul_iff_left.mpr
      ⟨h _ (mem_union_left _ (mem_product.mp hm).1),h _ (mem_union_right _ (mem_product.mp hm).2)⟩
  have he : (∑ y ∈ I ×ˢ J, hitDiv (y.1*y.2-2) d) =
      ((I ×ˢ J).filter (fun x => (x.1 * x.2) % d = 2 % d)).card := by
    rw [card_filter,Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    have hd : d ∣ y.1*y.2-2 ↔ y.1*y.2 % d = 2 % d := by
      rw [← Nat.modEq_iff_dvd' (hmin _ (mem_product.mp hy).1 _ (mem_product.mp hy).2).le]
      exact eq_comm
    simp [hitDiv,hitWeight,hd]
  rw [he,boxDisc,ite_eq_left h,Complex.ofReal_re,discPrimeRect,hc]
  ring

lemma seeded_hits_eq {I J : Finset ℕ} {r d : ℕ} {x : Fin r → ℕ}
    (hx : StrictAnti x) (hp : ∀ i, (x i).Prime) (ho : ∀ i, 2 < x i)
    (hd : ∀ i, Nat.Coprime d (x i)) (hda : boxAllowed (I ∪ J) d)
    (hxa : ∀ i, boxAllowed (I ∪ J) (x i)) (hmin : ∀ a ∈ I, ∀ b ∈ J, 2 < a*b) :
    (∑ y ∈ I ×ˢ J, hitDiv (y.1*y.2-2) d * ∏ i, hitDiv (y.1*y.2-2) (x i)) =
      ((I ×ˢ J).card:ℝ)*(1/d.totient)*(∏ i, chenG (x i)) +
        (boxDisc I J (d * ∏ i, x i)).re := by
  simp_rw [← hitDiv_prod hx hp hd]
  rw [sum_hits_eq (boxAllowed_prod hda hxa) hmin,totient_prod_eq hx hp ho hd,mul_assoc]

end

end ChenTriangle

end PartSieveLocal

section PartSievePathTerms

open Finset ChenCore Dyadic2k.RI TwinSwitch.Sieve
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- A finished branch of the signed expansion. Coordinates may repeat
the same prime interval. Strict decrease is checked by the initial product mask. -/
structure SievePath where
  rank : ℕ
  primes : Fin rank → Finset ℕ
  levels : Fin rank → Option ℕ

namespace SievePath

def live (a : SievePath) : Finset (Fin a.rank → ℕ) :=
  (Fintype.piFinset a.primes).filter (PathCut a.levels)

def value (a : SievePath) (g : ℕ → ℝ) : ℝ :=
  (-1:ℝ)^a.rank * ∑ x ∈ a.live, ∏ i, g (x i)

def errorTerm (a : SievePath) (U : ℕ) (seed : ArithmeticFunction ℝ)
    (E : ℕ → ℂ) : ℝ :=
  (-1:ℝ)^a.rank * (rowSum a.primes U (PathCut a.levels) (rChen_asComplex seed) E).re

theorem errorTerm_eq (a : SievePath) (U : ℕ) (seed : ArithmeticFunction ℝ) (E : ℕ → ℂ) :
    a.errorTerm U seed E = (-1:ℝ)^a.rank *
      ∑ d ∈ oddModuli U, ∑ x ∈ a.live, seed d * (E (d * ∏ i, x i)).re := by
  rw [errorTerm,rowSum,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [Complex.re_sum,live,sum_filter (s:=Fintype.piFinset a.primes)]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp [asComplex_apply,Complex.mul_re]

theorem errorTerm_le {X U B : ℕ} {E : ℕ → ℂ} {z err : ℝ}
    (a : SievePath) {seed : ArithmeticFunction ℝ}
    (hX : 1 < X) (hD : ∀ i n, a.levels i = some n → 2 ≤ n ∧ n ≤ X)
    (herr : 0 ≤ err) (hB : a.rank+1 ≤ B)
    (hP : ∀ i p, p ∈ a.primes i → p.Prime ∧ Odd p ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, |seed n| ≤ 1)
    (hpack : ∀ x ∈ a.live, TupleCapacity E U B z err x) :
    a.errorTerm U seed E ≤ rosserExpansionCost X a.rank * err := by
  refine (le_abs_self _).trans ?_
  rw [errorTerm,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact path_degree_test a.levels a.primes (rChen_asComplex seed) hX hD herr hB hP
    (fun n hn => by rw [asComplex_apply,hseed n hn,Complex.ofReal_zero])
    (fun n => by simpa only [asComplex_apply,Complex.norm_real,Real.norm_eq_abs] using hbound n)
    (fun x hx h => hpack x (mem_filter.mpr ⟨hx,h⟩))

private theorem sum_seed_coordinate {I J : Finset ℕ} {U : ℕ}
    (a : SievePath) (seed : ArithmeticFunction ℝ)
    (hs : ∀ d, ¬ (Odd d ∧ d ≤ U) → seed d = 0)
    (hmin : ∀ p ∈ I, ∀ q ∈ J, 2 < p*q) :
    (∑ y ∈ I ×ˢ J, divisorSum seed (y.1*y.2-2) * a.value (hitDiv (y.1*y.2-2))) =
      (-1:ℝ)^a.rank * ∑ d ∈ oddModuli U, ∑ x ∈ a.live, seed d *
        ∑ y ∈ I ×ˢ J, hitDiv (y.1*y.2-2) d * ∏ i, hitDiv (y.1*y.2-2) (x i) := by
  have h (y : ℕ × ℕ) (hy : y ∈ I ×ˢ J) :
      divisorSum seed (y.1*y.2-2) * a.value (hitDiv (y.1*y.2-2)) =
        (-1:ℝ)^a.rank * ∑ d ∈ oddModuli U, ∑ x ∈ a.live,
          seed d * (hitDiv (y.1*y.2-2) d * ∏ i, hitDiv (y.1*y.2-2) (x i)) := by
    have hy₀ := hmin _ (mem_product.mp hy).1 _ (mem_product.mp hy).2
    rw [seed_sum_eq (by omega) hs,value,mul_left_comm, sum_mul]
    simp only [mul_sum,mul_assoc]
  rw [sum_congr rfl h,← mul_sum,sum_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

theorem count_eq {I J : Finset ℕ} {U : ℕ}
    (a : SievePath) (seed : ArithmeticFunction ℝ)
    (hs : ∀ d, ¬ (Odd d ∧ d ≤ U) → seed d = 0)
    (hmin : ∀ p ∈ I, ∀ q ∈ J, 2 < p*q)
    (hc : ∀ d, seed d ≠ 0 → boxAllowed (I ∪ J) d)
    (hP : ∀ i p, p ∈ a.primes i → p.Prime ∧ 2 < p ∧ boxAllowed (I ∪ J) p ∧
      ∀ d, seed d ≠ 0 → Nat.Coprime d p) :
    (∑ y ∈ I ×ˢ J, divisorSum seed (y.1*y.2-2) * a.value (hitDiv (y.1*y.2-2))) =
      ((I ×ˢ J).card:ℝ) * (oddTotientMass U seed * a.value chenG) +
        a.errorTerm U seed (boxDisc I J) := by
  rw [sum_seed_coordinate a seed hs hmin,errorTerm_eq,value,oddTotientMass]
  have hmain :
      ((I ×ˢ J).card:ℝ) * ((∑ d ∈ oddModuli U, seed d / (d.totient:ℝ)) *
        ((-1:ℝ)^a.rank * ∑ x ∈ a.live, ∏ i, chenG (x i))) =
      (-1:ℝ)^a.rank * ∑ d ∈ oddModuli U, ∑ x ∈ a.live,
        seed d * (((I ×ˢ J).card:ℝ)*(1/d.totient)*(∏ i, chenG (x i))) := by
    rw [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun x _ => ?_
    ring
  rw [hmain,← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hd : seed d = 0
  · simp [hd]
  have hx' := mem_filter.mp hx
  have hp (i : Fin a.rank) := hP _ _ (Fintype.mem_piFinset.mp hx'.1 i)
  rw [seeded_hits_eq hx'.2.1 (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i => (hp i).2.2.2 d hd) (hc d hd) (fun i => (hp i).2.2.1) hmin,mul_add]

end SievePath

end

end ChenTriangle

end PartSievePathTerms

section PartSieveFamily

open Finset ChenCore Dyadic2k.RI TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Distinct indices retain their multiplicity even if their labels agree. -/
structure PathFamily where
  index : Type
  terms : Finset index
  row : index → SievePath

namespace PathFamily

def value (F : PathFamily) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ F.terms, (F.row j).value g

def Represents (F : PathFamily) (T : SieveTree) (P : Finset ℕ) : Prop :=
  ∀ g, F.value g = T.eval true g P

/-- A finite table with fixed rank and size bounds. All prime bands may
depend on the source cell and the scale. -/
structure Valid (F : PathFamily) (X R K : ℕ) (P : Finset ℕ) : Prop where
  length : F.terms.card ≤ K
  rank : ∀ j ∈ F.terms, (F.row j).rank ≤ R
  levels : ∀ j ∈ F.terms, ∀ i n, (F.row j).levels i = some n → 2 ≤ n ∧ n ≤ X
  primes : ∀ j ∈ F.terms, ∀ i, (F.row j).primes i ⊆ P

theorem Represents.upper_hits {F : PathFamily} {T : SieveTree} {P : Finset ℕ}
    (h : F.Represents T P) (hP : ∀ p ∈ P, 1 ≤ p) (m : ℕ) :
    sieveSetIndicator P m ≤ F.value (hitDiv m) := by
  have he : sieveSetIndicator P m = noHits P (fun p => p ∣ m) := by
    unfold sieveSetIndicator noHits
    by_cases h₀ : ∀ p ∈ P, ¬ p ∣ m
    · rw [ite_eq_left h₀,ite_eq_right (by simpa using h₀)]
    · rw [ite_eq_right h₀,ite_eq_left (by simpa using h₀)]
  rw [h _,he]
  exact (T.eval_hits P (fun p => p ∣ m) hP).1

theorem value_sum {F : PathFamily} {X R K U : ℕ} {I J P : Finset ℕ}
    {seed : ArithmeticFunction ℝ}
    (hv : F.Valid X R K P) (hs : ∀ d, ¬ (Odd d ∧ d ≤ U) → seed d = 0)
    (hmin : ∀ p ∈ I, ∀ q ∈ J, 2 < p*q)
    (hc : ∀ d, seed d ≠ 0 → boxAllowed (I ∪ J) d)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ boxAllowed (I ∪ J) p ∧
      ∀ d, seed d ≠ 0 → Nat.Coprime d p) :
    (∑ y ∈ I ×ˢ J, divisorSum seed (y.1*y.2-2) * F.value (hitDiv (y.1*y.2-2))) =
      ((I ×ˢ J).card:ℝ) * (oddTotientMass U seed * F.value chenG) +
        ∑ j ∈ F.terms, (F.row j).errorTerm U seed (boxDisc I J) := by
  unfold value
  simp only [mul_sum]
  rw [sum_comm,← sum_add_distrib]
  exact sum_congr rfl fun j hj =>
    (F.row j).count_eq seed hs hmin hc (fun i p hp => hP p (hv.primes j hj i hp))

theorem error_sum_le {F : PathFamily} {X R K U B : ℕ} {P : Finset ℕ}
    {E : ℕ → ℂ} {z err C : ℝ} {seed : ArithmeticFunction ℝ}
    (hv : F.Valid X R K P) (hX : 1 < X) (herr : 0 ≤ err) (hB : R+1 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p ∧ z ≤ p ∧ p ≤ X)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, |seed n| ≤ 1)
    (hcost : ∑ j ∈ F.terms, rosserExpansionCost X (F.row j).rank ≤ C)
    (hpack : ∀ j ∈ F.terms, ∀ x ∈ (F.row j).live, TupleCapacity E U B z err x) :
    (∑ j ∈ F.terms, (F.row j).errorTerm U seed E) ≤ C*err := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost herr)
  rw [sum_mul]
  exact sum_le_sum fun j hj => (F.row j).errorTerm_le hX (hv.levels _ hj) herr
    ((Nat.succ_le_succ (hv.rank _ hj)).trans hB)
    (fun i p hp => hP p (hv.primes _ hj i hp)) hseed hbound (hpack j hj)

private theorem prime_hit_upper {I J P Q : Finset ℕ}
    {F : PathFamily} {seed : ArithmeticFunction ℝ}
    (hs : ∀ m, m ≠ 0 → sieveSetIndicator Q m ≤ divisorSum seed m)
    (h : ∀ m, sieveSetIndicator P m ≤ F.value (hitDiv m))
    (hp : ∀ p ∈ Q ∪ P, p.Prime)
    (hmin : ∀ a ∈ I, ∀ b ∈ J, 2 < a*b ∧ ∀ p ∈ Q ∪ P, p < a*b-2) :
    (((I ×ˢ J).filter (fun y => (y.1*y.2-2).Prime)).card:ℝ) ≤
      ∑ y ∈ I ×ˢ J, divisorSum seed (y.1*y.2-2) * F.value (hitDiv (y.1*y.2-2)) := by
  rw [card_filter,Nat.cast_sum]
  refine sum_le_sum fun y hy => ?_
  let m := y.1*y.2-2
  obtain ⟨hm,hp'⟩ := hmin _ (mem_product.mp hy).1 _ (mem_product.mp hy).2
  have hm' : m ≠ 0 := by dsimp only [m]; omega
  have hn (S : Finset ℕ) : 0 ≤ sieveSetIndicator S m := by unfold sieveSetIndicator; split <;> simp
  refine le_trans ?_ (vector_sieve_upper (hn Q) (hn P) (hs m hm') (h m))
  by_cases hpr : Nat.Prime m
  · have h₀ (p : ℕ) (hpm : p ∈ Q ∪ P) : ¬p ∣ m :=
      fun he => (hp' _ hpm).ne ((hpr.dvd_iff_eq (hp _ hpm).ne_one).mp he).symm
    have hQ : ∀ p ∈ Q, ¬p ∣ m := fun p hq => h₀ p (mem_union_left _ hq)
    have hP : ∀ p ∈ P, ¬p ∣ m := fun p hq => h₀ p (mem_union_right _ hq)
    rw [ite_eq_left hpr,sieveSetIndicator,sieveSetIndicator,ite_eq_left hQ,ite_eq_left hP]
    simp
  · rw [ite_eq_right hpr,Nat.cast_zero]
    exact mul_nonneg (hn Q) (hn P)

theorem prime_card_le {F : PathFamily} {X R K U B : ℕ} {I J P Q : Finset ℕ}
    {z err C W : ℝ} {seed : ArithmeticFunction ℝ}
    (hv : F.Valid X R K P) (hX : 1 < X) (herr : 0 ≤ err) (hB : R+1 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ z ≤ p ∧ p ≤ X)
    (hQ : ∀ p ∈ Q, p.Prime) (hdis : Disjoint Q P)
    (hmin : ∀ a ∈ I, ∀ b ∈ J, 2 < a*b ∧ ∀ p ∈ Q ∪ P, p < a*b-2)
    (hcop : ∀ p ∈ Q ∪ P, boxAllowed (I ∪ J) p)
    (hsupp : HasPrimeSupport Q seed)
    (hseed : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) (hbound : ∀ n, |seed n| ≤ 1)
    (hs : ∀ m, m ≠ 0 → sieveSetIndicator Q m ≤ divisorSum seed m)
    (hupper : ∀ m, sieveSetIndicator P m ≤ F.value (hitDiv m))
    (hmass : oddTotientMass U seed * F.value chenG ≤ W)
    (hcost : ∑ j ∈ F.terms, rosserExpansionCost X (F.row j).rank ≤ C)
    (hpack : ∀ j ∈ F.terms, ∀ x ∈ (F.row j).live, TupleCapacity (boxDisc I J) U B z err x) :
    (((I ×ˢ J).filter (fun y => (y.1*y.2-2).Prime)).card:ℝ) ≤
      ((I ×ˢ J).card:ℝ)*W + C*err := by
  have hp (p : ℕ) (hp : p ∈ Q ∪ P) : p.Prime := by
    rcases mem_union.mp hp with h|h
    · exact hQ _ h
    · exact (hP _ h).1
  have hc (d : ℕ) (hd : seed d ≠ 0) : boxAllowed (I ∪ J) d := by
    have hd' : d ≠ 0 := fun e => hd (by simp [e])
    intro m hm
    apply Nat.coprime_of_dvd
    intro p hp hpm hpd
    have hq := hsupp d hd (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd'⟩)
    exact hp.coprime_iff_not_dvd.mp (hcop p (mem_union_left _ hq) m hm).symm hpm
  have hcp (p : ℕ) (hp : p ∈ P) (d : ℕ) (hd : seed d ≠ 0) : Nat.Coprime d p := by
    have hd' : d ≠ 0 := fun e => hd (by simp [e])
    exact ((hP p hp).1.coprime_iff_not_dvd.mpr fun hpd =>
      disjoint_left.mp hdis (hsupp _ hd (Nat.mem_primeFactors.mpr ⟨(hP p hp).1,hpd,hd'⟩)) hp).symm
  refine (prime_hit_upper hs hupper hp hmin).trans ?_
  rw [value_sum hv hseed (fun a ha b hb => (hmin a ha b hb).1) hc
    (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1,hcop p (mem_union_right _ hp),hcp p hp⟩)]
  exact add_le_add (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _))
    (error_sum_le hv hX herr hB (fun p hp => ⟨(hP p hp).1,
      (hP p hp).1.odd_of_ne_two (hP p hp).2.1.ne',(hP p hp).2.2⟩)
      hseed hbound hcost hpack)

end PathFamily

end

end ChenTriangle

end PartSieveFamily

section PartSievePrepend

open Finset
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- Condition at the next prime, including the product of all earlier primes. -/
def guardPass (A p : ℕ) (D : Option ℕ) : Prop := ∀ n, D = some n → A * p^3 < n

namespace SievePath

def liveAt (a : SievePath) (A : ℕ) (P : Finset ℕ) : Finset (Fin a.rank → ℕ) :=
  (Fintype.piFinset a.primes).filter (fun x =>
    (∀ i, x i ∈ P) ∧ StrictAnti x ∧ ∀ i n, a.levels i = some n →
      A * (∏ j ∈ Iic i, x j) * x i^2 < n)

def atValue (a : SievePath) (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  (-1:ℝ)^a.rank * ∑ x ∈ a.liveAt A P, ∏ i, g (x i)

theorem liveAt_one (a : SievePath) {P : Finset ℕ} (hP : ∀ i, a.primes i ⊆ P) :
    a.liveAt 1 P = a.live := by
  ext x
  simp only [liveAt,live,mem_filter,PathCut,one_mul]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun i => hP i (Fintype.mem_piFinset.mp h.1 i),h.2⟩⟩

theorem atValue_one (a : SievePath) {P : Finset ℕ} (hP : ∀ i, a.primes i ⊆ P)
    (g : ℕ → ℝ) : a.atValue 1 P g = a.value g := by
  rw [atValue,liveAt_one a hP,value]

def prepend (Q : Finset ℕ) (D : Option ℕ) (a : SievePath) : SievePath :=
  ⟨a.rank+1,Fin.cons Q a.primes,Fin.cons D a.levels⟩

private theorem prod_cons_Iic {r : ℕ} (p : ℕ) (x : Fin r → ℕ) (i : Fin r) :
    (∏ j ∈ Iic i.succ, (Fin.cons p x : Fin (r+1) → ℕ) j) = p * ∏ j ∈ Iic i, x j := by
  have h (k : ℕ) (i : Fin k) : Iic i = univ.filter (· ≤ i) := by ext; simp
  rw [h _ i.succ,h _ i,prod_filter,Fin.prod_univ_succ,prod_filter]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.zero_le,ite_true,Fin.succ_le_succ_iff]

private theorem anti_cons {r : ℕ} (p : ℕ) (x : Fin r → ℕ) :
    StrictAnti (Fin.cons p x : Fin (r+1) → ℕ) ↔
      (∀ i, x i < p) ∧ StrictAnti x := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.succ_pos i),
      fun i j hij => by simpa using h (Fin.succ_lt_succ_iff.mpr hij)⟩
  · rintro ⟨h₁,h₂⟩ i j hij
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa using h₁ j
      | succ i => simpa using h₂ (Fin.succ_lt_succ_iff.mp hij)

theorem mem_prepend_at (a : SievePath) (Q : Finset ℕ) (D : Option ℕ)
    (A : ℕ) (P : Finset ℕ) (p : ℕ) (x : Fin a.rank → ℕ) :
    (Fin.cons p x : Fin (a.rank+1) → ℕ) ∈ (prepend Q D a).liveAt A P ↔
      p ∈ Q ∧ p ∈ P ∧ guardPass A p D ∧ x ∈ a.liveAt (A*p) (P.filter (· < p)) := by
  change (Fin.cons p x : Fin (a.rank+1) → ℕ) ∈
    ((Fintype.piFinset (Fin.cons Q a.primes : Fin (a.rank+1) → Finset ℕ)).filter
      (fun y => (∀ i, y i ∈ P) ∧ StrictAnti y ∧ ∀ i n,
        (Fin.cons D a.levels : Fin (a.rank+1) → Option ℕ) i = some n →
          A * (∏ j ∈ Iic i, y j) * y i^2 < n)) ↔ _
  simp only [liveAt,mem_filter,Fintype.mem_piFinset,anti_cons]
  constructor
  · rintro ⟨hb,hP,⟨hl,ha⟩,hg⟩
    refine ⟨by simpa using hb 0,by simpa using hP 0,?_,fun i => by simpa using hb i.succ,
      fun i => ⟨by simpa using hP i.succ,hl i⟩,ha,?_⟩
    · intro n hn
      have h₀ : (Iic (0 : Fin (a.rank+1))) = {0} := by ext; simp
      have hh := hg 0 n (by simpa using hn)
      rw [h₀,prod_singleton,Fin.cons_zero] at hh
      simpa only [pow_succ',pow_one,mul_assoc] using hh
    · intro i n hn
      have hh := hg i.succ n (by simpa using hn)
      rw [prod_cons_Iic,Fin.cons_succ,← mul_assoc] at hh
      exact hh
  · rintro ⟨hq,hp,hd,hb,hP,ha,hg⟩
    refine ⟨?_,?_,⟨fun i => (hP i).2,ha⟩,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hq
      | succ i => simpa using hb i
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hp
      | succ i => simpa using (hP i).1
    · intro i n hn
      cases i using Fin.cases with
      | zero =>
        have h₀ : (Iic (0 : Fin (a.rank+1))) = {0} := by ext; simp
        rw [h₀,prod_singleton,Fin.cons_zero]
        simpa only [pow_succ',pow_one,mul_assoc] using hd n (by simpa using hn)
      | succ i =>
        rw [prod_cons_Iic,Fin.cons_succ,← mul_assoc]
        exact hg i n (by simpa using hn)

theorem prepend_value (a : SievePath) (Q : Finset ℕ) (D : Option ℕ)
    (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (prepend Q D a).atValue A P g =
      -(∑ p ∈ P.filter (fun p => p ∈ Q ∧ guardPass A p D),
        g p * a.atValue (A*p) (P.filter (· < p)) g) := by
  let T := P.filter (fun p => p ∈ Q ∧ guardPass A p D)
  let B := fun p => a.liveAt (A*p) (P.filter (· < p))
  have hs : (∑ x ∈ (prepend Q D a).liveAt A P, ∏ i, g (x i)) =
      ∑ p ∈ T, ∑ x ∈ B p, g p * ∏ i, g (x i) := by
    rw [sum_sigma' T B (fun p x => g p * ∏ i, g (x i))]
    symm
    apply sum_bij (fun y _ => (Fin.cons y.1 y.2 : Fin (a.rank+1) → ℕ))
    · rintro ⟨p,x⟩ hy
      obtain ⟨hp,hx⟩ := mem_sigma.mp hy
      obtain ⟨hp,hq,hg⟩ := mem_filter.mp hp
      exact (mem_prepend_at a Q D A P p x).mpr ⟨hq,hp,hg,hx⟩
    · rintro ⟨p,x⟩ _ ⟨q,y⟩ _ he
      obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp he
      rfl
    · intro y hy
      have hm := (mem_prepend_at a Q D A P (y 0) (Fin.tail y)).mp (by
        rw [Fin.cons_self_tail]
        exact hy)
      exact ⟨⟨y 0,Fin.tail y⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨hm.2.1,hm.1,hm.2.2.1⟩,hm.2.2.2⟩,Fin.cons_self_tail y⟩
    · rintro ⟨p,x⟩ _
      change g p * ∏ i, g (x i) =
        ∏ i : Fin (a.rank+1), g ((Fin.cons p x : Fin (a.rank+1) → ℕ) i)
      rw [Fin.prod_univ_succ]
      simp
  rw [atValue,hs,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum,atValue]
  change (-1:ℝ)^(a.rank+1) * (g p * _) = _
  rw [pow_succ]
  ring

end SievePath

end

end ChenTriangle

end PartSievePrepend

section PartSieveCompose

open Finset
open scoped Classical

namespace ChenTriangle

noncomputable section

namespace PathFamily

def atValue (F : PathFamily) (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ F.terms, (F.row j).atValue A P g

theorem Valid.atValue_one {F : PathFamily} {X R K : ℕ} {P : Finset ℕ}
    (h : F.Valid X R K P) (g : ℕ → ℝ) : F.atValue 1 P g = F.value g :=
  sum_congr rfl fun j hj => SievePath.atValue_one _ (h.primes j hj) g

def unit (b : Bool) : PathFamily :=
  ⟨Unit,if b then {()} else ∅,fun _ => ⟨0,Fin.elim0,Fin.elim0⟩⟩

theorem unit_atValue (b : Bool) (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (unit b).atValue A P g = if b then 1 else 0 := by
  have hu : (⟨0,Fin.elim0,Fin.elim0⟩ : SievePath).liveAt A P =
      (univ : Finset (Fin 0 → ℕ)) := by
    ext x
    simp only [SievePath.liveAt,mem_filter,Fintype.mem_piFinset,mem_univ,iff_true]
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  cases b <;> simp [unit,atValue,SievePath.atValue,hu]
  exact prod_eq_one fun i _ => Fin.elim0 i

def add (F G : PathFamily) : PathFamily :=
  ⟨F.index ⊕ G.index,F.terms.disjSum G.terms,Sum.elim F.row G.row⟩

theorem add_atValue (F G : PathFamily) (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (F.add G).atValue A P g = F.atValue A P g + G.atValue A P g := by
  simp [atValue,add,sum_disjSum]

def join {ι : Type} [Fintype ι] (F : ι → PathFamily) : PathFamily :=
  ⟨Σ i, (F i).index,univ.sigma (fun i => (F i).terms),fun j => (F j.1).row j.2⟩

theorem join_atValue {ι : Type} [Fintype ι] (F : ι → PathFamily)
    (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (join F).atValue A P g = ∑ i, (F i).atValue A P g := by
  simp [atValue,join,sum_sigma]

def attach (Q : Finset ℕ) (D : Option ℕ) (F : PathFamily) : PathFamily :=
  ⟨F.index,F.terms,fun j => SievePath.prepend Q D (F.row j)⟩

theorem attach_atValue (Q : Finset ℕ) (D : Option ℕ) (F : PathFamily)
    (A : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :
    (attach Q D F).atValue A P g =
      -(∑ p ∈ P.filter (fun p => p ∈ Q ∧ guardPass A p D),
        g p * F.atValue (A*p) (P.filter (· < p)) g) := by
  simp only [atValue,attach,SievePath.prepend_value,sum_neg_distrib,mul_sum]
  rw [sum_comm]

theorem unit_valid (b : Bool) (X : ℕ) (P : Finset ℕ) :
    (unit b).Valid X 0 1 P := by
  refine ⟨by cases b <;> simp [unit],fun _ _ => le_rfl,
    fun _ _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩

theorem Valid.mono {F : PathFamily} {X R R' K K' : ℕ} {Q P : Finset ℕ}
    (h : F.Valid X R K Q) (hr : R ≤ R') (hk : K ≤ K') (hp : Q ⊆ P) :
    F.Valid X R' K' P :=
  ⟨h.length.trans hk,fun j hj => (h.rank j hj).trans hr,h.levels,
    fun j hj i => (h.primes j hj i).trans hp⟩

theorem Valid.add {F G : PathFamily} {X R K R' K' : ℕ} {P : Finset ℕ}
    (hf : F.Valid X R K P) (hg : G.Valid X R' K' P) :
    (F.add G).Valid X (max R R') (K+K') P := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [PathFamily.add] using Nat.add_le_add hf.length hg.length
  · rintro (j|j) hj
    · exact (hf.rank j (inl_mem_disjSum.mp hj)).trans (le_max_left _ _)
    · exact (hg.rank j (inr_mem_disjSum.mp hj)).trans (le_max_right _ _)
  · rintro (j|j) hj
    · exact hf.levels j (inl_mem_disjSum.mp hj)
    · exact hg.levels j (inr_mem_disjSum.mp hj)
  · rintro (j|j) hj
    · exact hf.primes j (inl_mem_disjSum.mp hj)
    · exact hg.primes j (inr_mem_disjSum.mp hj)

theorem join_valid {ι : Type} [Fintype ι] {F : ι → PathFamily}
    {X : ℕ} {R K : ι → ℕ} {P : Finset ℕ}
    (h : ∀ i, (F i).Valid X (R i) (K i) P) :
    (join F).Valid X (∑ i, R i) (∑ i, K i) P := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [join,card_sigma]
    exact sum_le_sum fun i _ => (h i).length
  · rintro ⟨i,j⟩ hj
    exact ((h i).rank j (mem_sigma.mp hj).2).trans
      (single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (mem_univ i))
  · rintro ⟨i,j⟩ hj
    exact (h i).levels j (mem_sigma.mp hj).2
  · rintro ⟨i,j⟩ hj
    exact (h i).primes j (mem_sigma.mp hj).2

theorem Valid.attach {F : PathFamily} {X R K : ℕ} {P Q : Finset ℕ} {D : Option ℕ}
    (h : F.Valid X R K P) (hQ : Q ⊆ P) (hD : ∀ n, D = some n → 2 ≤ n ∧ n ≤ X) :
    (PathFamily.attach Q D F).Valid X (R+1) K P := by
  refine ⟨h.length,fun j hj => Nat.succ_le_succ (h.rank j hj),?_,?_⟩
  · intro j hj i
    change Fin ((F.row j).rank+1) at i
    cases i using Fin.cases with
    | zero => simpa [PathFamily.attach,SievePath.prepend] using hD
    | succ i => simpa [PathFamily.attach,SievePath.prepend] using h.levels j hj i
  · intro j hj i
    change Fin ((F.row j).rank+1) at i
    cases i using Fin.cases with
    | zero => simpa [PathFamily.attach,SievePath.prepend] using hQ
    | succ i => simpa [PathFamily.attach,SievePath.prepend] using h.primes j hj i

end PathFamily

end

end ChenTriangle

end PartSieveCompose

section PartSieveLeaf

open Finset BuchstabSwitching
open scoped Classical

namespace ChenTriangle

noncomputable section

theorem guardPass_some (A p D : ℕ) : guardPass A p (some D) ↔ A*p^3 < D := by
  simp [guardPass]

theorem guardPass_none (A p : ℕ) : guardPass A p none := by
  simp [guardPass]

theorem guardPass_iff {A : ℕ} (hA : 0 < A) (p D : ℕ) :
    guardPass A p (some D) ↔ (p:ℝ)^3 < (D:ℝ)/A := by
  rw [guardPass_some,lt_div_iff₀ (Nat.cast_pos.mpr hA),mul_comm]
  exact_mod_cast Iff.rfl

theorem base_recursive (b : Bool) (g : ℕ → ℝ) (A D : ℕ) (P : Finset ℕ)
    (hA : 0 < A) (hP : ∀ p ∈ P, 1 ≤ p) :
    SieveTree.base b g ((D:ℝ)/A) P =
      1 - ∑ p ∈ P.filter (fun p => guardPass A p (if b then some D else none)),
         g p * SieveTree.base (!b) g ((D:ℝ)/(↑(A*p):ℝ)) (P.filter (· < p)) := by
  have h₁ : P.filter (· < 0) = ∅ := filter_false_of_mem (fun _ _ => Nat.not_lt_zero _)
  have h₂ : P.filter (0 ≤ ·) = P := filter_true_of_mem (fun _ _ => Nat.zero_le _)
  cases b
  · simp only [SieveTree.base,Bool.false_eq_true,↓reduceIte,Bool.not_false]
    rw [WMinus_cut g _ P 0 hP,h₁,h₂,filter_true_of_mem (fun p _ => guardPass_none A p)]
    have h₀ : WMinus g ((D:ℝ)/A) ∅ = 1 := by simp [WMinus,sum_filter,DMinus_empty]
    simp only [h₀,Nat.cast_mul,div_mul_eq_div_div]
  · simp only [SieveTree.base,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    rw [WPlus_cut g _ P 0 hP,h₁,h₂,sum_filter]
    have h₀ : WPlus g ((D:ℝ)/A) ∅ = 1 := by simp [WPlus,sum_filter,DPlus_empty]
    simp only [h₀,Nat.cast_mul,div_mul_eq_div_div,guardPass_iff hA,mul_ite,mul_zero]

namespace PathFamily

/-- The finite part of a Rosser leaf, with a rank cap independent of X. -/
def leaf : ℕ → Bool → ℕ → Finset ℕ → PathFamily
  | 0, _, _, _ => unit true
  | k+1, b, D, Q =>
      (unit true).add (attach Q (if b then some D else none) (leaf k (!b) D Q))

theorem leaf_valid {X D : ℕ} (hD : 2 ≤ D ∧ D ≤ X) (Q : Finset ℕ) (k : ℕ) (b : Bool) :
    (leaf k b D Q).Valid X k (k+1) Q := by
  induction k generalizing b with
  | zero => exact unit_valid true X Q
  | succ k ih =>
    rw [leaf]
    have ha : ∀ n, (if b then some D else none) = some n → 2 ≤ n ∧ n ≤ X := by
      cases b <;> simp [hD]
    exact ((unit_valid true X Q).add ((ih (!b)).attach Subset.rfl ha)).mono
      (by omega) (by omega) Subset.rfl

theorem leaf_succ_atValue (Q P : Finset ℕ) (k : ℕ) (b : Bool) (D A : ℕ)
    (g : ℕ → ℝ) (hPQ : P ⊆ Q) :
    (leaf (k+1) b D Q).atValue A P g =
      1 - ∑ p ∈ P.filter (fun p => guardPass A p (if b then some D else none)),
        g p * (leaf k (!b) D Q).atValue (A*p) (P.filter (· < p)) g := by
  have hf : P.filter (fun p => p ∈ Q ∧ guardPass A p (if b then some D else none)) =
      P.filter (fun p => guardPass A p (if b then some D else none)) := by
    exact filter_congr fun p hp => and_iff_right (hPQ hp)
  rw [leaf,add_atValue,unit_atValue,attach_atValue,hf,sub_eq_add_neg]
  simp

/-- A positive power presieve makes the finite rank cap exact. For a lower
leaf, the final unchecked prime is included in the cap. -/
theorem leaf_atValue {z : ℝ} (hz : 0 < z) (Q : Finset ℕ) (D : ℕ) (g : ℕ → ℝ)
    {k A : ℕ} {b : Bool} {P : Finset ℕ} (hA : 0 < A) (hPQ : P ⊆ Q)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ z ≤ p)
    (hsize : (D:ℝ) ≤ A*z^k) (hk : b = false → 0 < k) :
    (leaf k b D Q).atValue A P g = SieveTree.base b g ((D:ℝ)/A) P := by
  induction k generalizing b P A with
  | zero =>
    have hb : b = true := by cases b <;> simp_all
    subst b
    rw [leaf,unit_atValue,base_recursive _ _ _ _ P hA (fun p hp => (hP p hp).1)]
    have hda : D ≤ A := by simpa using hsize
    have hf : P.filter (fun p => guardPass A p (if true then some D else none)) = ∅ := by
      refine filter_false_of_mem ?_
      intro p hp h
      exact ((guardPass_some _ _ _).mp h).not_ge (hda.trans
        (Nat.le_mul_of_pos_right A (pow_pos (hP p hp).1 _)))
    rw [hf]; simp
  | succ k ih =>
    rw [leaf_succ_atValue _ _ _ _ _ _ _ hPQ,
      base_recursive _ _ _ _ P hA (fun p hp => (hP p hp).1)]
    congr 1
    refine sum_congr rfl ?_
    intro p hp
    obtain ⟨hp,hpass⟩ := mem_filter.mp hp
    have hsize' : (D:ℝ) ≤ (↑(A*p):ℝ)*z^k := by
      rw [pow_succ',← mul_assoc] at hsize
      rw [Nat.cast_mul]
      exact hsize.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP p hp).2 (Nat.cast_nonneg _)) (by positivity))
    have hk' : (!b) = false → 0 < k := by
      intro h
      by_contra! hk₀
      have hb : b = true := by simpa using h
      rw [hb] at hpass
      have hle : D ≤ A*p := by
        rw [Nat.eq_zero_of_le_zero hk₀,pow_zero,mul_one] at hsize'
        exact_mod_cast hsize'
      exact ((guardPass_some _ _ _).mp hpass).not_ge
        (hle.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
    rw [ih (Nat.mul_pos hA (hP p hp).1) ((filter_subset _ P).trans hPQ)
      (fun q hq => hP q (mem_filter.mp hq).1) hsize' hk']

end PathFamily

end

end ChenTriangle

end PartSieveLeaf

section PartSieveRecipe

open Finset
open scoped Classical

namespace ChenTriangle

noncomputable section

/-- A finite decision tree. The key chooses a fixed prime band and its local
price. At upper nodes the cubic test still uses the exact initial product product. -/
inductive SieveRecipe where
  | endBranch
  | leaf (D : ℕ)
  | step (cut seed k : ℕ) (key : ℕ → Fin k) (guard : Fin k → Option ℕ)
      (child : Fin k → SieveRecipe)

namespace SieveRecipe

def gate (b : Bool) (d : Option ℕ) : Option ℕ := if b then d else none

def toTree : SieveRecipe → ℕ → Bool → SieveTree
  | .endBranch, _, _ => .endBranch
  | .leaf D, A, _ => .rosser ((D:ℝ)/A)
  | .step cut seed _ key guard child, A, b => .split cut ((seed:ℝ)/A)
      (fun p => if guardPass A p (gate b (guard (key p))) then
        (child (key p)).toTree (A*p) (!b) else .endBranch)

def band {k : ℕ} (Q : Finset ℕ) (cut : ℕ) (key : ℕ → Fin k) (i : Fin k) : Finset ℕ :=
  Q.filter (fun p => cut ≤ p ∧ key p = i)

def compile : SieveRecipe → ℕ → Bool → Finset ℕ → PathFamily
  | .endBranch, _, b, _ => .unit b
  | .leaf D, K, b, Q => .leaf K b D Q
  | .step cut seed _ key guard child, K, b, Q =>
      (PathFamily.leaf K b seed (Q.filter (· < cut))).add
        (PathFamily.join fun i => PathFamily.attach (band Q cut key i) (gate b (guard i))
          ((child i).compile K (!b) Q))

def Levels (X : ℕ) : SieveRecipe → Prop
  | .endBranch => True
  | .leaf D => 2 ≤ D ∧ D ≤ X
  | .step _ seed _ _ guard child => (2 ≤ seed ∧ seed ≤ X) ∧
      (∀ i n, guard i = some n → 2 ≤ n ∧ n ≤ X) ∧ ∀ i, Levels X (child i)

/-- Counts slots in the decision tree, including the Rosser seed at each
split. It depends only on the branching pattern. -/
def slots : SieveRecipe → ℕ
  | .endBranch => 1
  | .leaf _ => 1
  | .step _ _ _ _ _ child => 1 + ∑ i, (child i).slots

theorem compile_valid {X : ℕ} {T : SieveRecipe} (h : Levels X T)
    (K : ℕ) (b : Bool) (Q : Finset ℕ) :
    (T.compile K b Q).Valid X ((K+1)*T.slots) ((K+1)*T.slots) Q := by
  induction T generalizing b with
  | endBranch =>
    rw [compile,slots,mul_one]
    exact (PathFamily.unit_valid b X Q).mono (Nat.zero_le _) (by omega) Subset.rfl
  | leaf D =>
    rw [compile,slots,mul_one]
    exact (PathFamily.leaf_valid h Q K b).mono (by omega) le_rfl Subset.rfl
  | step cut seed k key guard child ih =>
    rw [compile,slots,mul_add,mul_one,mul_sum]
    obtain ⟨hseed,hguard,hchild⟩ := h
    have hs := (PathFamily.leaf_valid hseed (Q.filter (· < cut)) K b).mono
      le_rfl le_rfl (filter_subset _ _)
    have hc (i : Fin k) :
        (PathFamily.attach (band Q cut key i) (gate b (guard i))
          ((child i).compile K (!b) Q)).Valid X
            ((K+1)*(child i).slots+1) ((K+1)*(child i).slots) Q := by
      apply (ih i (hchild i) (!b)).attach (filter_subset _ Q)
      cases b
      · simp [gate]
      · exact hguard i
    have hh (i : Fin k) :
        (PathFamily.attach (band Q cut key i) (gate b (guard i))
          ((child i).compile K (!b) Q)).Valid X
            (1 + ∑ j, (K+1)*(child j).slots) ((K+1)*(child i).slots) Q :=
      (hc i).mono (by
        rw [add_comm]
        exact Nat.add_le_add_left (single_le_sum (f := fun j => (K+1)*(child j).slots)
          (fun _ _ => Nat.zero_le _) (mem_univ i)) _) le_rfl Subset.rfl
    have hj := PathFamily.join_valid hc
    have hj' : (PathFamily.join fun i => PathFamily.attach (band Q cut key i)
        (gate b (guard i)) ((child i).compile K (!b) Q)).Valid X
        (1 + ∑ j, (K+1)*(child j).slots) (∑ j, (K+1)*(child j).slots) Q := by
      refine ⟨hj.length,?_,hj.levels,hj.primes⟩
      rintro ⟨i,j⟩ hj
      exact (hh i).rank j (mem_sigma.mp hj).2
    exact (hs.add hj').mono (by omega) le_rfl Subset.rfl

end SieveRecipe

end

end ChenTriangle

end PartSieveRecipe

section PartSieveRecipeEval

open Finset
open scoped Classical

namespace ChenTriangle.SieveRecipe

noncomputable section

private theorem sum_bands {k : ℕ} {P Q : Finset ℕ} (hPQ : P ⊆ Q) (cut A : ℕ)
    (key : ℕ → Fin k) (d : Fin k → Option ℕ) (w : Fin k → ℕ → ℝ) :
    (∑ i, ∑ p ∈ P.filter (fun p => p ∈ band Q cut key i ∧ guardPass A p (d i)), w i p) =
      ∑ p ∈ P.filter (cut ≤ ·), if guardPass A p (d (key p)) then w (key p) p else 0 := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_eq_single (key p)]
  · by_cases h : cut ≤ p <;> simp [band,h,hPQ hp]
  · intro i _ hi
    simp [band,Ne.symm hi]
  · simp

theorem compile_atValue {X K : ℕ} {z : ℝ} (hz : 0 < z)
    (hk : 0 < K) (hsize : (X:ℝ) ≤ z^K) (Q : Finset ℕ) (g : ℕ → ℝ)
    {T : SieveRecipe} (h : Levels X T) {P : Finset ℕ} {A : ℕ} {b : Bool}
    (hA : 0 < A) (hPQ : P ⊆ Q) (hP : ∀ p ∈ P, 1 ≤ p ∧ z ≤ p) :
    (T.compile K b Q).atValue A P g = (T.toTree A b).eval b g P := by
  induction T generalizing A P b with
  | endBranch => rw [compile,toTree,SieveTree.eval,PathFamily.unit_atValue]
  | leaf D =>
    rw [compile,toTree,SieveTree.eval]
    refine PathFamily.leaf_atValue hz Q D g hA hPQ hP ?_ (fun _ => hk)
    exact (Nat.cast_le.mpr h.2).trans (hsize.trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hA)))
  | step cut seed k key guard child ih =>
    obtain ⟨hseed,_,hchild⟩ := h
    have hl : (PathFamily.leaf K b seed (Q.filter (· < cut))).atValue A
        (P.filter (· < cut)) g =
        SieveTree.base b g ((seed:ℝ)/A) (P.filter (· < cut)) := by
      refine PathFamily.leaf_atValue hz _ seed g hA (filter_subset_filter _ hPQ)
        (fun p hp => hP p (mem_filter.mp hp).1) ?_ (fun _ => hk)
      exact (Nat.cast_le.mpr hseed.2).trans (hsize.trans
        (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hA)))
    have hl' : (PathFamily.leaf K b seed (Q.filter (· < cut))).atValue A P g =
        SieveTree.base b g ((seed:ℝ)/A) (P.filter (· < cut)) := by
      refine Eq.trans ?_ hl
      let F := PathFamily.leaf K b seed (Q.filter (· < cut))
      have hv := PathFamily.leaf_valid hseed (Q.filter (· < cut)) K b
      have hm (j : F.index) (hj : j ∈ F.terms) :
          (F.row j).liveAt A P = (F.row j).liveAt A (P.filter (· < cut)) := by
        ext x
        rw [SievePath.liveAt,SievePath.liveAt,mem_filter,mem_filter]
        refine ⟨fun h => ⟨h.1,?_,h.2.2⟩,
          fun h => ⟨h.1,fun i => (mem_filter.mp (h.2.1 i)).1,h.2.2⟩⟩
        exact fun i => mem_filter.mpr ⟨h.2.1 i,
          (mem_filter.mp (hv.primes _ hj i (Fintype.mem_piFinset.mp h.1 i))).2⟩
      change F.atValue A P g = F.atValue A (P.filter (· < cut)) g
      exact sum_congr rfl fun j hj => by
        rw [SievePath.atValue,SievePath.atValue,hm j hj]
    rw [compile,PathFamily.add_atValue,hl',PathFamily.join_atValue,toTree,SieveTree.eval]
    simp only [PathFamily.attach_atValue,sum_neg_distrib,sub_eq_add_neg]
    rw [sum_bands hPQ]
    congr 2
    refine sum_congr rfl fun p hp => ?_
    have hm := (mem_filter.mp hp).1
    split
    · rw [ih (key p) (hchild _) (Nat.mul_pos hA (hP _ hm).1)
        ((filter_subset _ _).trans hPQ) (fun q hq => hP q (mem_filter.mp hq).1)]
    · rename_i hn
      cases b
      · exact False.elim (hn (guardPass_none _ _))
      · simp [SieveTree.eval]

theorem compile_represents {X K : ℕ} {z : ℝ} (hz : 0 < z)
    (hk : 0 < K) (hsize : (X:ℝ) ≤ z^K)
    {T : SieveRecipe} (h : Levels X T) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p ∧ z ≤ p) :
    (T.compile K true P).Represents (T.toTree 1 true) P := by
  intro g
  rw [← (compile_valid h K true P).atValue_one]
  exact compile_atValue hz hk hsize P g h Nat.one_pos Subset.rfl hP

end

end ChenTriangle.SieveRecipe

end PartSieveRecipeEval
