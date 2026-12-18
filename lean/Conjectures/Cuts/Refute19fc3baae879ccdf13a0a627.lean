import Mathlib

/-!
## An obstruction for every aligned block of size at least two

Swap the two entries of each consecutive pair. All observed block counts
stay unchanged. If both samples win, nearly nine tenths of the sample size
must be covered when counting both possible positions in each pair.

To count these possible positions we charge each shift the reciprocal of
its load. For a fixed source cell the rival sets belonging to different
shifts are disjoint by uniqueness of the nonzero differences of powers
of two. Conditional on sampling an element, the number of empty rival
sets is typically at least M/10 and the total rival load at most 2.02 M.
This gives a charge of at least 3 M/8 per typical covered position.
The total charge at any destination is at most one. After accounting for
the endpoint and exceptional cells we get success probability at most 3/4.
-/

/-!
Sampling with limited revelation in the dyadic translation problem.
-/
noncomputable section
namespace Dbl
open Finset
open scoped Classical

def H (M : ℕ) : ℕ := 2 ^ M
def G (M : ℕ) := range (H M)
def D (M : ℕ) := (range M).image (fun i => 2 ^ i : ℕ → ℕ)
def T (M : ℕ) (X : Finset ℕ) :=
  (X.biUnion fun x => (D M).image (fun d => x+d)) ∩ G M
def k (M : ℕ) := H M / M
def U (M : ℕ) := (G M).powersetCard (k M)
def V (M : ℕ) := (G M).powerset.filter fun W => 3*W.card ≤ H M
abbrev win (M : ℕ) (Y W : Finset ℕ) : Prop :=
  9*k M ≤ 20*(Y.filter fun x => T M {x} ⊆ W).card

def obs (j : ℕ) (Y : Finset ℕ) (r : ℕ) := (Y.filter fun x => x/2^j = r).card
def ok (j : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
  ∃ f : (ℕ → ℕ) → Finset ℕ, (∀ a, f a ∈ V M) ∧
    (1-ε)*(U M).card < (((U M).filter fun Y => win M Y (f (obs j Y))).card:ℝ)

def I (M : ℕ) := range (M-16)
def swap (u : ℕ) := if u % 2 = 0 then u+1 else u-1

def rivals (M u i : ℕ) := (G M).filter fun v =>
  v/2 ≠ u/2 ∧ ∃ j ∈ I M, v/2 + 2^j = u/2 + 2^i

def exposed (M : ℕ) (S : ℕ → Finset ℕ) (Y : Finset ℕ) : ℕ :=
  ((I M).filter fun i => Disjoint Y (S i)).card
def traffic (M : ℕ) (S : ℕ → Finset ℕ) (Y : Finset ℕ) : ℕ :=
  ∑ i ∈ I M, (Y ∩ S i).card

def thin (M : ℕ) (S : ℕ → Finset ℕ) (Y : Finset ℕ) : Prop :=
  M ≤ 10*exposed M S Y ∧ 50*traffic M S Y ≤ 101*M

def anchored (M u : ℕ) := (U M).filter fun Y => u ∈ Y
def deep (M u : ℕ) := u + 2^(M-14) < H M
def good (M : ℕ) (Y : Finset ℕ) (u : ℕ) :=
  deep M u ∧ swap u ∉ Y ∧ thin M (rivals M u) Y

end Dbl
end

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

/-! A sampled cell shares each image position with other cells.
We charge the reciprocal of the number of contributors to a position. -/

def price (M : ℕ) (Y : Finset ℕ) (u i : ℕ) : ℝ :=
  1 / (1 + ((Y ∩ rivals M u i).card : ℝ))

lemma elementary (t : ℕ) :
    (5 - (t:ℝ) + (if t = 0 then 4 else 0)) ≤ 9 * (1 / (1+(t:ℝ))) := by
  by_cases h : t = 0
  · subst t
    norm_num
  rw [ite_eq_right h, add_zero, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ((t:ℝ)-2)]

lemma price_floor {M u : ℕ} {Y : Finset ℕ} (hM : 1000000000000 ≤ M)
    (hu : good M Y u) :
    3*(M:ℝ) ≤ 8 * ∑ i ∈ I M, price M Y u i := by
  let S := rivals M u
  have h : ∀ i ∈ I M, (5 - ((Y ∩ S i).card:ℝ) +
        (if Disjoint Y (S i) then (4:ℝ) else 0)) ≤ 9*price M Y u i := by
    intro i _
    have e : (Y ∩ S i).card = 0 ↔ Disjoint Y (S i) := by
      rw [card_eq_zero, disjoint_iff_inter_eq_empty]
    by_cases hz : Disjoint Y (S i)
    · rw [ite_eq_left hz]
      have he := elementary (Y ∩ S i).card
      rw [ite_eq_left (e.mpr hz)] at he
      exact he
    · rw [ite_eq_right hz]
      have he := elementary (Y ∩ S i).card
      rw [ite_eq_right (mt e.mp hz)] at he
      exact he
  have hs := sum_le_sum h
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
    sum_const, nsmul_eq_mul, ← mul_sum] at hs
  rw [← Nat.cast_sum] at hs
  have hi : M ≤ (I M).card + 16 := by rw [I, card_range]; omega
  have he : (M:ℝ) ≤ 10*exposed M S Y := by exact_mod_cast hu.2.2.1
  have ht : 50*(traffic M S Y:ℝ) ≤ 101*(M:ℝ) := by exact_mod_cast hu.2.2.2
  have hI : (M:ℝ) ≤ ((I M).card:ℝ)+16 := by exact_mod_cast hi
  have h0 : (1000000:ℝ) ≤ M := by exact_mod_cast (show 1000000 ≤ M by omega)
  unfold exposed at he
  unfold traffic at ht
  linarith only [hs, he, ht, hI, h0]


end Dbl.Prices
end

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

def pick (u : ℕ) (b : Bool) := if b then Dbl.swap u else u

def seeds (M : ℕ) (Y W : Finset ℕ) : Finset (ℕ × Bool) :=
  (Y ×ˢ univ).filter fun p => good M Y p.1 ∧ T M {pick p.1 p.2} ⊆ W

def routes (M : ℕ) (Y W : Finset ℕ) := seeds M Y W ×ˢ I M

def target (p : (ℕ × Bool) × ℕ) := pick p.1.1 p.1.2 + 2^(p.2+1)

def fiber (M : ℕ) (Y W : Finset ℕ) (y : ℕ) :=
  (routes M Y W).filter fun p => target p = y

lemma cell (p : (ℕ × Bool) × ℕ) :
    target p / 2 = p.1.1/2 + 2^p.2 := by
  rcases p with ⟨⟨u,b⟩,i⟩
  change (pick u b + 2^(i+1))/2 = u/2 + 2^i
  rw [pow_succ]
  cases b <;> simp only [pick, Dbl.swap, Bool.false_eq_true, ite_false, ite_true] <;>
    (try split_ifs) <;> omega

lemma target_in {M : ℕ} {Y W : Finset ℕ} {p : (ℕ × Bool) × ℕ}
    (hp : p ∈ routes M Y W) : target p ∈ W := by
  rcases p with ⟨⟨u,b⟩,i⟩
  obtain ⟨hu,hi⟩ := mem_product.mp hp
  obtain ⟨hg,ht⟩ := (mem_filter.mp hu).2
  have he : u + 2^(M-14) < H M := hg.1
  have hi' : i < M-16 := mem_range.mp hi
  have hs : (2:ℕ)^(i+1) < 2^(M-14) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpick : pick u b ≤ u+1 := by unfold pick Dbl.swap; split_ifs <;> omega
  refine ht (mem_inter.mpr ⟨?_, mem_range.mpr (show pick u b + 2^(i+1) < H M by omega)⟩)
  exact mem_biUnion.mpr ⟨_, mem_singleton_self _, mem_image.mpr
    ⟨_, mem_image.mpr ⟨i+1, mem_range.mpr (by omega), rfl⟩, rfl⟩⟩

lemma source_unique {p q : (ℕ × Bool) × ℕ}
    (he : target p = target q) (hs : p.1.1 = q.1.1) : p = q := by
  have h := congrArg (fun t => t/2) he
  rw [cell, cell, hs] at h
  have hij : p.2 = q.2 := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).injective
    (Nat.add_left_cancel h)
  unfold target at he
  rw [hs, hij] at he
  have hh := Nat.add_right_cancel he
  refine Prod.ext (Prod.ext hs ?_) hij
  generalize q.1.1 = u at hh
  cases h₁ : p.1.2 <;> cases h₂ : q.1.2 <;> try rfl
  all_goals
    simp only [h₁, h₂, pick, Dbl.swap, Bool.false_eq_true, ite_true, ite_false] at hh
    split_ifs at hh <;> omega

lemma rival_bound {M y : ℕ} {Y W : Finset ℕ} (hY : Y ⊆ G M)
    {p : (ℕ × Bool) × ℕ} (hp : p ∈ fiber M Y W y) :
    (fiber M Y W y).card ≤ ((Y ∩ rivals M p.1.1 p.2).card + 1) := by
  refine le_trans (b := (insert p.1.1 (Y ∩ rivals M p.1.1 p.2)).card)
    (card_le_card_of_injOn (fun q => q.1.1) ?_ ?_) (card_insert_le _ _)
  · intro q hq
    obtain ⟨hr,he⟩ := mem_filter.mp hq
    obtain ⟨hv,hj⟩ := mem_product.mp hr
    have hvY : q.1.1 ∈ Y := (mem_product.mp (mem_filter.mp hv).1).1
    have ht : target q = target p := he.trans (mem_filter.mp hp).2.symm
    have hs := congrArg (fun z => z/2) ht
    rw [cell, cell] at hs
    apply mem_insert.mpr
    by_cases hx : q.1.1 / 2 = p.1.1 / 2
    · left
      change q.1.1 = p.1.1
      have hg := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2.1
      have hneq : q.1.1 ≠ Dbl.swap p.1.1 := ne_of_mem_of_not_mem hvY hg.2.1
      unfold Dbl.swap at hneq
      split at hneq <;> omega
    · exact Or.inr (mem_inter.mpr ⟨hvY, mem_filter.mpr ⟨hY hvY, hx, q.2, hj, hs⟩⟩)
  · intro a ha b hb hh
    exact source_unique ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hh


end Dbl.Prices
end

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

def fee (M : ℕ) (Y : Finset ℕ) (p : (ℕ × Bool) × ℕ) := price M Y p.1.1 p.2

lemma fiber_budget {M : ℕ} {Y W : Finset ℕ} (hY : Y ⊆ G M) (y : ℕ) :
    ∑ p ∈ fiber M Y W y, fee M Y p ≤ 1 := by
  let F := fiber M Y W y
  by_cases h : F.Nonempty
  · have hp : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr h
    calc
      _ ≤ ∑ _p ∈ F, 1 / (F.card:ℝ) := by
        apply sum_le_sum
        intro p hh
        apply one_div_le_one_div_of_le hp
        rw [add_comm]
        exact_mod_cast rival_bound hY hh
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hp.ne']
  · change ∑ p ∈ F, fee M Y p ≤ 1
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact zero_le_one

lemma total_budget {M : ℕ} {Y W : Finset ℕ} (hY : Y ⊆ G M) :
    ∑ p ∈ routes M Y W, fee M Y p ≤ (W.card:ℝ) := by
  have h : ∀ p ∈ routes M Y W, target p ∈ W := fun _ hp => target_in hp
  rw [← sum_fiberwise_of_maps_to h]
  exact (sum_le_sum (fun y _ => fiber_budget (W := W) hY y)).trans_eq (by simp)

lemma lower_cost {M : ℕ} {Y W : Finset ℕ} (hM : 1000000000000 ≤ M) :
    3*(M:ℝ)*(seeds M Y W).card ≤ 8*(∑ p ∈ routes M Y W, fee M Y p) := by
  rw [routes, sum_product, mul_sum]
  calc
    _ = ∑ _r ∈ seeds M Y W, 3*(M:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum fun _ hd => price_floor hM (mem_filter.mp hd).2.1

theorem capacity {M : ℕ} {Y W : Finset ℕ} (hM : 1000000000000 ≤ M)
    (hY : Y ∈ U M) (hW : W ∈ V M) :
    9*M*(seeds M Y W).card ≤ 8*H M := by
  have h := (lower_cost (W := W) (Y := Y) hM).trans
    (mul_le_mul_of_nonneg_left (total_budget (mem_powersetCard.mp hY).1) (by norm_num))
  have hw : 3*(W.card:ℝ) ≤ H M := by exact_mod_cast (mem_filter.mp hW).2
  have hh : 9*(M:ℝ)*(seeds M Y W).card ≤ 8*(H M:ℝ) := by linarith only [h, hw]
  exact_mod_cast hh

end Dbl.Prices
end

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

lemma swap_id (u : ℕ) : Dbl.swap (Dbl.swap u) = u := by
  unfold Dbl.swap
  split_ifs <;> omega

lemma swaps : Function.Injective Dbl.swap := Function.LeftInverse.injective swap_id

lemma swap_inside {M u : ℕ} (hm : 1 ≤ M) (hu : u ∈ G M) : Dbl.swap u ∈ G M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [G, H, mem_range, pow_add, pow_one] at hu ⊢
  unfold Dbl.swap
  split <;> omega

lemma same_block {j : ℕ} (hj : 1 ≤ j) (u : ℕ) : Dbl.swap u / 2^j = u / 2^j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have he : Dbl.swap u / 2 = u/2 := by unfold Dbl.swap; split <;> omega
  rw [he]

def opposite (Y : Finset ℕ) := Y.image Dbl.swap

lemma mem_opposite {M : ℕ} (hm : 1 ≤ M) {Y : Finset ℕ} (hy : Y ∈ U M) :
    opposite Y ∈ U M := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
  apply mem_powersetCard.mpr
  constructor
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact swap_inside hm (hs hv)
  · exact (card_image_of_injective _ swaps).trans hc

lemma inv_opp : Function.Involutive opposite := by
  intro Y
  unfold opposite
  rw [image_image]
  have hh : (Dbl.swap ∘ Dbl.swap) = id := funext swap_id
  rw [hh, image_id]

lemma invariant {j : ℕ} (hj : 1 ≤ j) (Y : Finset ℕ) :
    obs j (opposite Y) = obs j Y := by
  funext r
  unfold obs opposite
  rw [filter_image, card_image_of_injective _ swaps]
  simp only [same_block hj]

lemma img_U {M : ℕ} (hm : 1 ≤ M) : (U M).image opposite = U M := by
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun Y hy => mem_opposite hm hy) ?_
  exact (card_image_of_injective _ inv_opp.injective).symm.le


end Dbl.Prices
end

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

def defects (M : ℕ) (Y : Finset ℕ) := (Y.filter fun u => ¬good M Y u).card

lemma side {M : ℕ} (Y W : Finset ℕ) (b : Bool) :
    (Y.filter fun u => T M {pick u b} ⊆ W).card ≤
      ((seeds M Y W).filter fun p => p.2 = b).card + defects M Y := by
  let A := Y.filter fun u => T M {pick u b} ⊆ W
  let P := good M Y
  have h1 : (A.filter P).card ≤ ((seeds M Y W).filter fun p => p.2 = b).card := by
    apply card_le_card_of_injOn (fun u => (u,b))
    · intro u hu
      obtain ⟨ha,hg⟩ := mem_filter.mp hu
      obtain ⟨hy,ht⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy, mem_univ _⟩, hg, ht⟩,rfl⟩
    · intro u _ v _ h
      exact (Prod.mk.inj h).1
  have h2 : (A.filter fun u => ¬P u).card ≤ defects M Y := by
    refine card_le_card fun u hu => ?_
    obtain ⟨ha,hg⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hg⟩
  exact (card_filter_add_card_filter_not P).symm.le.trans (Nat.add_le_add h1 h2)

lemma need {M : ℕ} {Y W : Finset ℕ} (hw : win M Y W) (hw' : win M (opposite Y) W) :
    18*k M ≤ 20*(seeds M Y W).card + 40*defects M Y := by
  unfold win at hw hw'
  unfold opposite at hw'
  rw [filter_image, card_image_of_injective _ swaps] at hw'
  have h1 := side (M := M) Y W false
  have h2 := side (M := M) Y W true
  have h3 := card_filter_add_card_filter_not (s := seeds M Y W) (fun p => p.2 = true)
  simp only [pick, Bool.false_eq_true, ite_false, ite_true] at h1 h2
  simp only [Bool.not_eq_true] at h3
  omega

lemma scale (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

lemma obstruction {M : ℕ} {Y W : Finset ℕ} (hM : 1000000000000 ≤ M)
    (hY : Y ∈ U M) (hW : W ∈ V M) (hw : win M Y W) (hw' : win M (opposite Y) W) :
    k M < 250 * defects M Y := by
  have h1 := Nat.mul_le_mul_left M (need hw hw')
  have h2 := capacity hM hY hW
  have h3 : H M < (k M + 1)*M :=
    (Nat.div_lt_iff_lt_mul (show 0 < M by omega)).mp (Nat.lt_succ_self _)
  have hk : M ≤ k M := by
    rw [k, Nat.le_div_iff_mul_le (by omega), ← sq]
    exact scale _ (by omega)
  by_contra! h
  have h4 := Nat.mul_le_mul_left M h
  have h5 : 1000*M ≤ k M*M := Nat.mul_le_mul_right M (by omega)
  nlinarith only [h1,h2,h3,h4,h5]


end Dbl.Prices
end

noncomputable section
namespace Dbl.DV
open Finset
open scoped Classical

lemma choose_step {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n-1).choose k * n = n.choose k * (n-k) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.choose_mul_succ_eq a k

lemma choose_corr {m n b k : ℕ} (hm : m ≤ n) (hb : b ≤ m) :
    (m-b).choose k * n.choose k ≤ m.choose k * (n-b).choose k := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hk : m - (b+1) < k
    · rw [Nat.choose_eq_zero_of_lt hk,zero_mul]; exact Nat.zero_le _
    have h₁ := choose_step (n := m-b) (by omega) k
    have h₂ := choose_step (n := n-b) (by omega) k
    have h₃ : (m-b-k)*(n-b) ≤ (m-b)*(n-b-k) := by
      have h₄ := Nat.mul_le_mul_left k (show m-b ≤ n-b by omega)
      have h₅ : (m-b-k)* (n-b) + k*(n-b) = (m-b)*(n-b) := by
        rw [← add_mul,Nat.sub_add_cancel (by omega)]
      have h₆ : (m-b)*(n-b-k)+k*(m-b) = (m-b)*(n-b) := by
        rw [mul_comm k,← mul_add,Nat.sub_add_cancel (by omega)]
      omega
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < (m-b)*(n-b) from Nat.mul_pos (by omega) (by omega))
    calc
      _ = ((m-b-1).choose k * (m-b)) * n.choose k * (n-b) := by ring
      _ = ((m-b).choose k * n.choose k) * ((m-b-k)*(n-b)) := by rw [h₁]; ring
      _ ≤ (m.choose k * (n-b).choose k) * ((m-b)*(n-b-k)) :=
        Nat.mul_le_mul (ih (by omega)) h₃
      _ = m.choose k * ((n-b).choose k * (n-b-k)) * (m-b) := by ring
      _ = _ := by rw [← h₂]; ring

lemma exp_floor : (1/3 : ℝ) ≤ Real.exp (-(21/20)) := by
  have h := Real.add_one_le_exp (-(1/20))
  rw [show (-(21/20) : ℝ) = -(1/20) + -1 by norm_num, Real.exp_add,
    Real.exp_neg 1, ← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  linarith [Real.exp_one_lt_d9]

lemma factor {n M k : ℕ} (hM : 100 ≤ M) (hN : 100*M ≤ n)
    (hk : M*k ≤ n) {b : ℕ} (hb : b < 2*M) :
    Real.exp (-(21/20/(M:ℝ))) * ((n-b).choose k : ℝ) ≤ ((n-b-1).choose k : ℝ) := by
  have kh : 100*k ≤ n := (Nat.mul_le_mul_right k hM).trans hk
  have hpos : 0 < n-b := by omega
  have e : (((n-b-1).choose k : ℕ) : ℝ) * (↑(n-b : ℕ) : ℝ) =
      ((n-b).choose k : ℝ) * (↑(n-b-k : ℕ) : ℝ) := by
    exact_mod_cast choose_step hpos k
  have hn : (0:ℝ) < ↑(n-b : ℕ) := by exact_mod_cast hpos
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h₀ : (↑(n-b : ℕ) : ℝ) ≤ ↑(n-b-k : ℕ) * (21/20/(M:ℝ)+1) := by
    have h₂ : 20*(M:ℝ)*k ≤ 21*(↑(n-b-k : ℕ) : ℝ) := by
      exact_mod_cast (show 20*M*k ≤ 21*(n-b-k) by rw [mul_assoc]; omega)
    have he : (↑(n-b : ℕ) : ℝ) = ↑(n-b-k : ℕ) + (k : ℝ) := by
      exact_mod_cast (show n-b = n-b-k+k by omega)
    rw [he]
    field_simp
    linarith
  have h₁ : Real.exp (-(21/20/(M:ℝ))) * (↑(n-b : ℕ) : ℝ) ≤ ↑(n-b-k : ℕ) := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
    exact h₀.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [e,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)

lemma choose_lower {n M k b : ℕ} (hM : 100 ≤ M) (hN : 100*M ≤ n) (hk : M*k ≤ n)
    (hb : b ≤ 2*M) : (1/9 : ℝ) * n.choose k ≤ ((n-b).choose k : ℝ) := by
  let t := Real.exp (-(21/20/(M:ℝ)))
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have h₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have he : t^M = Real.exp (-(21/20)) := by
    unfold t
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have hh : (1/9:ℝ) ≤ t^b := by
    refine le_trans ?_ (pow_le_pow_of_le_one ht h₁ hb)
    rw [mul_comm 2 M, pow_mul, he, show (1/9:ℝ) = (1/3:ℝ)^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) exp_floor _
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  clear hh
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ',mul_assoc,← Nat.sub_sub]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) ht).trans
      (factor hM hN hk (by omega))

end Dbl.DV
end

noncomputable section
namespace Dbl.DV
open Finset
open scoped Classical

variable {S A B I : Finset ℕ} {r : ℕ} {F : ℕ → Finset ℕ}

def miss (A Y : Finset ℕ) : ℝ := if Disjoint Y A then 1 else 0
def mass (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  ((S.card - A.card).choose r : ℝ)
def avg (S : Finset ℕ) (r : ℕ) (A : Finset ℕ) : ℝ :=
  mass S r A / (S.card.choose r : ℝ)
def emptyCount (I : Finset ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) : ℝ :=
  ∑ i ∈ I, miss (F i) Y
def center (S : Finset ℕ) (r : ℕ) (I : Finset ℕ) (F : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ I, avg S r (F i)

lemma miss_count (h : A ⊆ S) (r : ℕ) :
    ∑ Y ∈ S.powersetCard r, miss A Y = mass S r A := by
  have he : (S.powersetCard r).filter (fun Y => Disjoint Y A) = (S \ A).powersetCard r := by
    ext Y
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨fun y hy => mem_sdiff.mpr ⟨h₁ hy,disjoint_left.mp h₃ hy⟩,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨fun _ hy => (mem_sdiff.mp (h₁ hy)).1,h₂⟩,
        disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (h₁ hy)).2)⟩
  unfold miss
  rw [← sum_filter, he, sum_const,card_powersetCard,card_sdiff_of_subset h]
  simp [mass]

lemma miss_both (Y A B : Finset ℕ) : miss A Y * miss B Y = miss (A ∪ B) Y := by
  simp only [miss,disjoint_union_right]
  by_cases ha : Disjoint Y A <;> by_cases hb : Disjoint Y B <;> simp [ha,hb]

lemma mass_corr (h : A ⊆ S) (g : B ⊆ S) (hd : Disjoint A B) (r : ℕ) :
    mass S r (A ∪ B) * (S.card.choose r : ℝ) ≤ mass S r A * mass S r B := by
  have hh := card_le_card (union_subset h g)
  rw [card_union_of_disjoint hd] at hh
  unfold mass
  rw [card_union_of_disjoint hd, ← Nat.sub_sub]
  exact_mod_cast choose_corr (k := r) (m := S.card-A.card) (n := S.card) (b := B.card)
    (by omega) (by omega)

lemma covariance (hr : r ≤ S.card) (h : A ⊆ S) (g : B ⊆ S) :
    ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss B Y - avg S r B) =
      mass S r (A ∪ B) - mass S r A * mass S r B / (S.card.choose r : ℝ) := by
  have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
  simp only [sub_mul,mul_sub,miss_both,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_powersetCard,miss_count h,miss_count g,miss_count (union_subset h g),
    nsmul_eq_mul,avg]
  field_simp
  ring

lemma diagonal (hr : r ≤ S.card) (h : A ⊆ S) :
    ∑ Y ∈ S.powersetCard r, (miss A Y - avg S r A) * (miss A Y - avg S r A) ≤
      (S.card.choose r : ℝ) * (1 - avg S r A) := by
  have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
  have hm : 2*mass S r A - S.card.choose r ≤ mass S r A * mass S r A / (S.card.choose r : ℝ) :=
    (le_div_iff₀ hn).mpr (by nlinarith [sq_nonneg (mass S r A - S.card.choose r)])
  rw [covariance hr h h, union_idempotent, avg,mul_sub,mul_one,mul_div_cancel₀ _ hn.ne']
  linarith

theorem variance (hr : r ≤ S.card) (hF : ∀ i ∈ I, F i ⊆ S)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)) :
    ∑ Y ∈ S.powersetCard r, (emptyCount I F Y - center S r I F)^2 ≤
      (S.card.choose r : ℝ) * (I.card - center S r I F) := by
  let d := fun (i : ℕ) (Y : Finset ℕ) => miss (F i) Y - avg S r (F i)
  have eq (Y : Finset ℕ) : (emptyCount I F Y - center S r I F)^2 =
      ∑ i ∈ I, ∑ j ∈ I, d i Y * d j Y := by
    rw [emptyCount, center, ← sum_sub_distrib, sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ I, (S.card.choose r : ℝ) * (1 - avg S r (F i)) := by
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      calc
        _ ≤ ∑ j ∈ I, if i = j then (S.card.choose r : ℝ) * (1 - avg S r (F i)) else 0 := by
          apply sum_le_sum
          intro j hj
          split
          · rename_i e
            subst j; exact diagonal hr (hF i hi)
          · rename_i he
            unfold d
            rw [covariance hr (hF i hi) (hF j hj)]
            have hn : (0:ℝ) < S.card.choose r := by exact_mod_cast Nat.choose_pos hr
            exact sub_nonpos.mpr ((le_div_iff₀ hn).mpr
              (mass_corr (hF i hi) (hF j hj) (hD i hi j hj he) r))
        _ = _ := by simp [hi]
    _ = _ := by rw [← mul_sum,sum_sub_distrib]; simp [center]

lemma empty_eq (I : Finset ℕ) (F : ℕ → Finset ℕ) (Y : Finset ℕ) :
    emptyCount I F Y =
      (I.card : ℝ) - ((I.filter (fun i => ¬Disjoint Y (F i))).card : ℝ) := by
  have hh := card_filter_add_card_filter_not (s := I) (fun i => Disjoint Y (F i))
  unfold emptyCount miss
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,eq_sub_iff_add_eq]
  exact_mod_cast hh

end Dbl.DV
end

noncomputable section
namespace Dbl.DV
open Finset
open scoped Classical

variable {M r : ℕ} {Ω B : Finset ℕ} {S : ℕ → Finset ℕ}

lemma exposed_est (hM : 1000000000000 ≤ M) (hn : 100*M ≤ Ω.card)
    (hr : r ≤ Ω.card) (hk : M*r ≤ Ω.card)
    (hs : ∀ i ∈ I M, S i ⊆ Ω) (hc : ∀ i ∈ I M, (S i).card ≤ 2*M)
    (hd : ∀ i ∈ I M, ∀ j ∈ I M, i ≠ j → Disjoint (S i) (S j)) :
    ∃ μ : ℝ, 11*(M:ℝ) ≤ 100*μ ∧
      ∑ Y ∈ Ω.powersetCard r, ((exposed M S Y:ℝ) - μ)^2 ≤
        ((Ω.powersetCard r).card:ℝ)*M := by
  let μ := center Ω r (I M) S
  have hpos : (0:ℝ) < Ω.card.choose r := by exact_mod_cast Nat.choose_pos hr
  have hlo : ((I M).card:ℝ) * (1/9) ≤ μ := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    rw [avg,mass]
    exact (le_div_iff₀ hpos).mpr (choose_lower (by omega) hn hk (hc i hi))
  have hsize : 99*(M:ℝ) ≤ 100*(I M).card := by
    exact_mod_cast (show 99*M ≤ 100*(I M).card by rw [I,card_range]; omega)
  have hmu : 11*(M:ℝ) ≤ 100*μ := by linarith
  refine ⟨μ,hmu,?_⟩
  have he (Y : Finset ℕ) : (exposed M S Y:ℝ) = emptyCount (I M) S Y := by
    unfold emptyCount miss exposed
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he]
  rw [card_powersetCard]
  apply (variance hr hs hd).trans
  apply mul_le_mul_of_nonneg_left _ hpos.le
  have ht : ((I M).card:ℝ) ≤ M := by exact_mod_cast
    (show (I M).card ≤ M by rw [I,card_range]; omega)
  change ((I M).card:ℝ) - μ ≤ M
  linarith [Nat.cast_nonneg (α := ℝ) M]

def onePoint (x : ℕ) : Finset ℕ := {x}

lemma one_center (hn : 0 < Ω.card) (hr : r ≤ Ω.card) (B : Finset ℕ) :
    center Ω r B onePoint * (Ω.card:ℝ) =
      (B.card:ℝ) * ((Ω.card:ℝ)-r) := by
  have he : (((Ω.card-1).choose r : ℕ) : ℝ) * (Ω.card:ℝ) =
      (Ω.card.choose r : ℝ) * ((Ω.card:ℝ) - r) := by
    rw [← Nat.cast_sub hr]
    exact_mod_cast choose_step hn r
  have hz : (0:ℝ) < Ω.card.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [center,sum_mul]
  calc
    _ = ∑ _ ∈ B, ((Ω.card:ℝ)-r) := by
      apply sum_congr rfl
      intro i _
      rw [avg,mass,onePoint,card_singleton,div_mul_eq_mul_div,he]
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma one_est (hn : 0 < Ω.card) (hr : r ≤ Ω.card) (hk : M*r ≤ Ω.card)
    (hb : B ⊆ Ω) (ht : B.card ≤ M*(2*M)) :
    ∃ ν : ℝ, ν ≤ 2*M ∧ ∑ Y ∈ Ω.powersetCard r, (((Y ∩ B).card:ℝ)-ν)^2 ≤
      ((Ω.powersetCard r).card:ℝ)*(2*M) := by
  let ν := (B.card:ℝ) - center Ω r B onePoint
  have hs : ν ≤ 2*M := by
    have h₀ : (0:ℝ) < Ω.card := by exact_mod_cast hn
    apply (mul_le_mul_iff_left₀ h₀).mp
    have hh : (B.card:ℝ)*r ≤ 2*M*(Ω.card:ℝ) := by
      exact_mod_cast (show B.card*r ≤ 2*M*Ω.card from calc
        _ ≤ M*(2*M)*r := Nat.mul_le_mul_right _ ht
        _ = 2*M*(M*r) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hk)
    unfold ν
    linarith only [one_center hn hr B,hh]
  refine ⟨ν,hs,?_⟩
  have hf (i : ℕ) (hi : i ∈ B) : onePoint i ⊆ Ω := singleton_subset_iff.mpr (hb hi)
  have hd (i : ℕ) (_ : i ∈ B) (j : ℕ) (_ : j ∈ B) (he : i ≠ j) :
      Disjoint (onePoint i) (onePoint j) := by simp [onePoint,he]
  have he (Y : Finset ℕ) : (((Y ∩ B).card:ℝ) - ν)^2 =
      (emptyCount B onePoint Y - center Ω r B onePoint)^2 := by
    have eq : B.filter (fun i => ¬ Disjoint Y (onePoint i)) = Y ∩ B := by
      ext i
      simp [onePoint,and_comm]
    rw [empty_eq,eq]
    unfold ν; ring
  simp_rw [he]
  rw [card_powersetCard]
  exact (variance hr hf hd).trans (mul_le_mul_of_nonneg_left hs (by positivity))

lemma traffic_est (hn : 0 < Ω.card) (hr : r ≤ Ω.card) (hk : M*r ≤ Ω.card)
    (hs : ∀ i ∈ I M, S i ⊆ Ω) (hc : ∀ i ∈ I M, (S i).card ≤ 2*M)
    (hd : ∀ i ∈ I M, ∀ j ∈ I M, i ≠ j → Disjoint (S i) (S j)) :
    ∃ ν : ℝ, ν ≤ 2*M ∧ ∑ Y ∈ Ω.powersetCard r, ((traffic M S Y:ℝ)-ν)^2 ≤
      ((Ω.powersetCard r).card:ℝ)*(2*M) := by
  let B := (I M).biUnion S
  have hb : B ⊆ Ω := by
    intro x hx
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
    exact hs i hi he
  have ht : B.card ≤ M*(2*M) := by
    refine (card_biUnion_le_card_mul (I M) S (2*M) hc).trans (Nat.mul_le_mul_right _ ?_)
    rw [I,card_range]; omega
  have he (Y : Finset ℕ) : traffic M S Y = (Y ∩ B).card := by
    have eq : Y ∩ B = (I M).biUnion (fun i => Y ∩ S i) := by
      ext x
      simp only [B,mem_inter,mem_biUnion]
      constructor
      · rintro ⟨hx,i,hi,h⟩;exact ⟨i,hi,hx,h⟩
      · rintro ⟨i,hi,hx,h⟩;exact ⟨hx,i,hi,h⟩
    rw [eq,card_biUnion]
    · rfl
    intro i hi j hj hne
    exact (hd i hi j hj hne).mono inter_subset_right inter_subset_right
  simp_rw [he]
  exact one_est hn hr hk hb ht

end Dbl.DV
end

noncomputable section
namespace Dbl
open Finset
open scoped Classical
namespace DV

variable {M r u : ℕ} {Ω Y : Finset ℕ} {S : ℕ → Finset ℕ}

def error (M : ℕ) (S : ℕ → Finset ℕ) (μ ν : ℝ) (Y : Finset ℕ) :=
  ((exposed M S Y:ℝ)-μ)^2 + ((traffic M S Y:ℝ)-ν)^2

lemma unlikely {μ ν : ℝ} (hm : 11*(M:ℝ) ≤ 100*μ) (hn : ν ≤ 2*M)
    (h : ¬thin M S Y) : (M:ℝ)^2 ≤ 10000*error M S μ ν Y := by
  unfold error
  by_cases he : M ≤ 10*exposed M S Y
  · have ht : 101*(M:ℝ) < 50*traffic M S Y := by
      exact_mod_cast (lt_of_not_ge (fun hx => h ⟨he,hx⟩) : 101*M < 50*traffic M S Y)
    have hp : (M:ℝ) ≤ 100*((traffic M S Y:ℝ)-ν) := by
      linarith [Nat.cast_nonneg (α := ℝ) M]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2,sq_nonneg ((exposed M S Y:ℝ)-μ)]
  · have ht : 10*(exposed M S Y:ℝ) < M := by exact_mod_cast lt_of_not_ge he
    have hp : (M:ℝ) ≤ 100*(μ-(exposed M S Y:ℝ)) := by linarith
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2,sq_nonneg ((traffic M S Y:ℝ)-ν)]

theorem uniform (hM : 1000000000000 ≤ M) (hn : 100*M ≤ Ω.card)
    (hr : r ≤ Ω.card) (hk : M*r ≤ Ω.card)
    (hs : ∀ i ∈ I M, S i ⊆ Ω) (hc : ∀ i ∈ I M, (S i).card ≤ 2*M)
    (hd : ∀ i ∈ I M, ∀ j ∈ I M, i ≠ j → Disjoint (S i) (S j)) :
    1000*((Ω.powersetCard r).filter fun Y => ¬thin M S Y).card ≤ (Ω.powersetCard r).card := by
  obtain ⟨μ,hm,h₁⟩ := exposed_est hM hn hr hk hs hc hd
  obtain ⟨ν,hv,h₂⟩ := traffic_est (by omega) hr hk hs hc hd
  let P := Ω.powersetCard r
  let B := P.filter fun Y => ¬thin M S Y
  have hp : ∑ Y ∈ B, error M S μ ν Y ≤ (P.card:ℝ)*(3*M) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ P)
      (fun Y _ _ => show 0 ≤ error M S μ ν Y by unfold error; positivity)) ?_
    unfold error
    rw [sum_add_distrib]
    exact (add_le_add h₁ h₂).trans_eq (by unfold P;ring)
  have hlarge : (30000000:ℝ) ≤ M := by exact_mod_cast (show 30000000 ≤ M by omega)
  have hpos : (0:ℝ) < M := by linarith
  suffices 1000*(B.card:ℝ) ≤ P.card by exact_mod_cast this
  apply (mul_le_mul_iff_left₀ (pow_pos hpos 2)).mp
  calc
    _ = 1000 * ∑ _ ∈ B, (M:ℝ)^2 := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ 1000 * ∑ Y ∈ B, 10000*error M S μ ν Y :=
      mul_le_mul_of_nonneg_left (sum_le_sum
        fun Y hY => unlikely hm hv (mem_filter.mp hY).2) (by norm_num)
    _ = 1000 * (10000 * ∑ Y ∈ B, error M S μ ν Y) := by rw [← mul_sum]
    _ ≤ 1000 * (10000 * ((P.card:ℝ)*(3*M))) := by gcongr
    _ = ((P.card:ℝ)*M)*30000000 := by ring
    _ ≤ ((P.card:ℝ)*M)*M := mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by ring

lemma growth (hM : 16 ≤ M) : 100*M+1 ≤ H M := by
  unfold H
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma insert_thin (hs : ∀ i ∈ I M, S i ⊆ (G M).erase u) (Y : Finset ℕ) :
    thin M S (insert u Y) ↔ thin M S Y := by
  have hv (i : ℕ) (hi : i ∈ I M) : u ∉ S i :=
    fun hm => notMem_erase u (G M) (hs i hi hm)
  have he : exposed M S (insert u Y) = exposed M S Y := by
    unfold exposed
    apply congrArg card
    apply filter_congr
    exact fun i hi => by simp [hv i hi]
  have ht : traffic M S (insert u Y) = traffic M S Y := by
    apply sum_congr rfl
    intro i hi
    have hh : insert u Y ∩ S i = Y ∩ S i := by
      ext z
      by_cases h : z = u
      · simp [h,hv i hi]
      · simp [h]
    rw [hh]
  rw [thin,thin,he,ht]

lemma insert_inj (M u : ℕ) :
    Set.InjOn (fun Y => insert u Y) (↑(((G M).erase u).powersetCard (k M - 1)) : Set (Finset ℕ)) := by
  have he (Y : Finset ℕ) (hy : Y ∈ ((G M).erase u).powersetCard (k M - 1)) : u ∉ Y :=
    fun h => notMem_erase u (G M) ((mem_powersetCard.mp hy).1 h)
  intro Y hY Z hZ eq
  have hf := congrArg (fun X : Finset ℕ => X.erase u) eq
  simpa only [erase_insert (he Y hY),erase_insert (he Z hZ)] using hf

lemma anchored_image (hu : u ∈ G M) (hk : 1 ≤ k M) :
    anchored M u = (((G M).erase u).powersetCard (k M - 1)).image (fun Y => insert u Y) := by
  ext Y
  constructor
  · intro hY
    obtain ⟨hm,hh⟩ := mem_filter.mp hY
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
    exact mem_image.mpr ⟨Y.erase u,mem_powersetCard.mpr
      ⟨erase_subset_erase _ hs,by rw [card_erase_of_mem hh,hc]⟩,insert_erase hh⟩
  intro hY
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hX
  have he : u ∉ X := fun h => notMem_erase u (G M) (hs h)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu (hs.trans (erase_subset ..)),
    by rw [card_insert_of_notMem he,hc];omega⟩,mem_insert_self ..⟩

end DV

open DV in
theorem typical {M u : ℕ} (hM : 1000000000000 ≤ M) (hu : u ∈ G M)
    (S : ℕ → Finset ℕ) (hs : ∀ i ∈ I M, S i ⊆ (G M).erase u)
    (hc : ∀ i ∈ I M, (S i).card ≤ 2*M)
    (hd : ∀ i ∈ I M, ∀ j ∈ I M, i ≠ j → Disjoint (S i) (S j)) :
    1000*((anchored M u).filter fun Y => ¬thin M S Y).card ≤ (anchored M u).card := by
  have hi := growth (show 16 ≤ M by omega)
  have hz : 0 < M := by omega
  have hsize : ((G M).erase u).card = H M - 1 := by rw [card_erase_of_mem hu,G,card_range]
  have hk : 1 ≤ k M := (Nat.le_div_iff_mul_le hz).mpr (by rw [one_mul];omega)
  have hr : k M - 1 ≤ ((G M).erase u).card := by
    rw [hsize];exact Nat.sub_le_sub_right (Nat.div_le_self ..) _
  have hm : M*(k M-1) ≤ ((G M).erase u).card := by
    rw [hsize,Nat.mul_sub,mul_one]
    have he : M*k M ≤ H M := Nat.mul_div_le _ _
    omega
  rw [anchored_image hu hk, filter_image, card_image_of_injOn ((insert_inj M u).mono
    (filter_subset _ _)), card_image_of_injOn (insert_inj M u)]
  simp_rw [insert_thin hs]
  exact uniform hM (by omega) hr hm hs hc hd

end Dbl
end

noncomputable section
namespace Dbl.Geom
open Finset
open scoped Classical

variable {a b c d M u i j : ℕ}

theorem pairMax (h : (2:ℕ)^a+2^b = 2^c+2^d) : max a b ≤ max c d := by
  by_contra! he
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_left c d)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_right c d)
  have hs := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show max c d + 1 ≤ max a b by omega)
  rw [pow_succ] at hs
  have hh : (2:ℕ)^max a b < 2^a + 2^b := by
    rcases le_total a b with l|l
    · rw [max_eq_right l]
      exact Nat.lt_add_of_pos_left (by positivity)
    · rw [max_eq_left l]
      exact Nat.lt_add_of_pos_right (by positivity)
  omega

theorem pairEq (h : (2:ℕ)^a+2^b = 2^c+2^d) : a = c ∨ a = d := by
  have he := le_antisymm (pairMax h) (pairMax h.symm)
  have hin : StrictMono (fun i : ℕ => (2:ℕ)^i) := pow_right_strictMono₀ (by norm_num)
  rcases le_total b a with hb|hb
  · rw [max_eq_left hb] at he
    omega
  rw [max_eq_right hb] at he
  rcases le_total c d with hc|hc
  · rw [max_eq_right hc] at he
    rw [he] at h
    exact Or.inl (hin.injective (Nat.add_right_cancel h))
  rw [max_eq_left hc] at he
  rw [he,add_comm (2^a)] at h
  exact Or.inr (hin.injective (Nat.add_left_cancel h))

theorem rivalCover (M u i : ℕ) :
    rivals M u i ⊆ ((I M) ×ˢ range 2).image
      (fun p => (u/2 + 2^i - 2^p.1)*2 + p.2) := by
  intro v hv
  obtain ⟨_,_,j,hj,h⟩ := mem_filter.mp hv
  refine mem_image.mpr ⟨(j,v % 2),mem_product.mpr ⟨hj,mem_range.mpr (by omega)⟩,?_⟩
  dsimp only
  omega

theorem rivalCount (M u i : ℕ) : (rivals M u i).card ≤ 2*M := by
  refine (card_le_card (rivalCover M u i)).trans (card_image_le.trans ?_)
  rw [card_product,I,card_range,card_range]
  omega

theorem rivalSeparate (hne : i ≠ j) : Disjoint (rivals M u i) (rivals M u j) := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨_,he,k,hk,h⟩ := mem_filter.mp hv
  obtain ⟨_,_,r,hr,h'⟩ := mem_filter.mp hv'
  have hs : (2:ℕ)^i+2^r = 2^j+2^k := by omega
  have hh := (pairEq hs).resolve_left hne
  rw [hh] at h
  omega

end Dbl.Geom
end

namespace Dbl
open Finset
open scoped Classical

theorem rival_data {M u : ℕ} :
    (∀ i ∈ I M, rivals M u i ⊆ (G M).erase u) ∧
    (∀ i ∈ I M, (rivals M u i).card ≤ 2*M) ∧
    (∀ i ∈ I M, ∀ j ∈ I M, i ≠ j → Disjoint (rivals M u i) (rivals M u j)) := by
  refine ⟨?_,fun i _ => Geom.rivalCount M u i,fun _ _ _ _ hn => Geom.rivalSeparate hn⟩
  intro i _ v hv
  obtain ⟨hg,h⟩ := mem_filter.mp hv
  exact mem_erase.mpr ⟨fun he => h.1 (by rw [he]),hg⟩

end Dbl

noncomputable section
namespace Dbl.Geom
open Finset
open scoped Classical

variable {M u : ℕ}

def A (M : ℕ) := Nat.choose (H M - 1) (k M - 1)

theorem Hsplit (hM : 1 ≤ M) : H M = 2^(M-1)*2 := by
  rw [← pow_succ,Nat.sub_add_cancel hM]
  rfl

theorem kbig (hM : 1 ≤ M) : 2 ≤ k M := by
  have h : M ≤ 2^(M-1) := by
    have ht := Nat.lt_two_pow_self (n := M-1)
    omega
  rw [k,Nat.le_div_iff_mul_le hM,Hsplit hM,mul_comm]
  exact Nat.mul_le_mul_right _ h

theorem swap_ne (u : ℕ) : u ≠ swap u := by
  unfold swap
  split <;> omega

theorem swap_mem (hM : 1 ≤ M) (hu : u ∈ G M) : swap u ∈ G M := by
  rw [G,mem_range,Hsplit hM] at hu ⊢
  unfold swap
  split <;> omega

theorem anchorCount (hM : 1 ≤ M) (hu : u ∈ G M) :
    (anchored M u).card = A M := by
  have hb := kbig hM
  have hh := card_filter_powersetCard_subset {u} (G M) (k M)
    (singleton_subset_iff.mpr hu) (by simp;omega)
  simpa [anchored,U,A,G] using hh

theorem identity (hM : 1 ≤ M) : H M*A M = (U M).card*k M := by
  have hH : 1 ≤ H M := (by unfold H;positivity : 0 < H M)
  have hk := kbig hM
  have hh := Nat.add_one_mul_choose_eq (H M-1) (k M-1)
  rw [Nat.sub_add_cancel hH,Nat.sub_add_cancel (show 1 ≤ k M by omega)] at hh
  rw [U,card_powersetCard,G,card_range]
  exact hh

theorem twinCount (hM : 1 ≤ M) (hu : u ∈ G M) :
    ((anchored M u).filter fun Y => swap u ∈ Y).card =
      Nat.choose (H M-2) (k M-2) := by
  have hk := kbig hM
  have hs : ({u,swap u} : Finset ℕ) ⊆ G M :=
    insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr (swap_mem hM hu)⟩
  have ht : ({u,swap u} : Finset ℕ).card = 2 := by simp [swap_ne]
  have hh := card_filter_powersetCard_subset _ _ (k M) hs (by omega)
  rw [ht] at hh
  simpa [anchored,U,filter_filter,insert_subset_iff,G] using hh

theorem twinFew (hM : 1 ≤ M) (hu : u ∈ G M) :
    M*((anchored M u).filter fun Y => swap u ∈ Y).card ≤ A M := by
  rw [twinCount hM hu]
  have hk := kbig hM
  have hp : M*k M ≤ H M := by
    rw [k,mul_comm]
    exact Nat.div_mul_le_self _ _
  have hH : 2 ≤ H M := (Nat.mul_le_mul hM hk).trans hp
  have hu' : M*(k M-1) ≤ H M-1 := by
    rw [Nat.mul_sub,mul_one]
    omega
  have hh := Nat.add_one_mul_choose_eq (H M-2) (k M-2)
  rw [show H M-2+1 = H M-1 by omega,show k M-2+1 = k M-1 by omega] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H M-1 by omega)
  calc
    _ = M * ((H M-1)*Nat.choose (H M-2) (k M-2)) := by ring
    _ = M * (A M * (k M-1)) := by rw [hh];rfl
    _ = M*(k M-1)*A M := by ring
    _ ≤ (H M-1)*A M := Nat.mul_le_mul_right _ hu'

theorem shallow (hM : 14 ≤ M) :
    4000*((G M).filter fun v => ¬ deep M v).card ≤ H M := by
  let t := 2^(M-14)
  have hs : (G M).filter (fun v => ¬ deep M v) ⊆ Ico (H M-t) (H M) := by
    intro i hi
    simp only [G,mem_range,mem_filter,deep,not_lt] at hi
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hi.2,hi.1⟩
  have hc : ((G M).filter fun v => ¬deep M v).card ≤ t := by
    apply (card_le_card hs).trans
    rw [Nat.card_Ico]
    have ht : t ≤ H M := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self ht]
  have ht : H M = 2^14*t := by
    unfold H t
    rw [← pow_add,Nat.add_sub_of_le hM]
  exact (Nat.mul_le_mul (show 4000 ≤ 2^14 by decide) hc).trans_eq ht.symm

end Dbl.Geom
end

noncomputable section
namespace Dbl.Geom
open Finset
open scoped Classical

variable {M u : ℕ}

def defects (M u : ℕ) := (anchored M u).filter fun Y => ¬ good M Y u

theorem defect_subset (h : deep M u) : defects M u ⊆
    ((anchored M u).filter fun Y => swap u ∈ Y) ∪
    ((anchored M u).filter fun Y => ¬ thin M (rivals M u) Y) := by
  intro Y hY
  obtain ⟨ha,hb⟩ := mem_filter.mp hY
  by_cases hv : swap u ∈ Y
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,hv⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨ha,fun z => hb ⟨h,hv,z⟩⟩)

theorem defect_bound (hM : 4000 ≤ M) (hu : u ∈ G M)
    (htyp : 1000*((anchored M u).filter fun Y => ¬ thin M (rivals M u) Y).card ≤
      (anchored M u).card) :
    4000*(defects M u).card ≤ (if ¬ deep M u then 4000*A M else 0) + 5*A M := by
  have hm : 1 ≤ M := by omega
  rw [anchorCount hm hu] at htyp
  by_cases hd : deep M u
  · simp only [hd,not_true_eq_false,↓reduceIte,zero_add]
    have h₁ := (card_le_card (defect_subset hd)).trans (card_union_le _ _)
    have h₂ := (Nat.mul_le_mul_right _ hM).trans (twinFew hm hu)
    omega
  rw [ite_eq_left hd]
  have he : (defects M u).card ≤ A M := by
    rw [← anchorCount hm hu]
    exact card_le_card (filter_subset _ _)
  omega

theorem defects_sum (M : ℕ) :
    (∑ Y ∈ U M, (Y.filter fun u => ¬good M Y u).card) =
      ∑ u ∈ G M, (defects M u).card := by
  have he (Y : Finset ℕ) (hY : Y ∈ U M) :
      (Y.filter fun u => ¬ good M Y u).card =
      ∑ u ∈ G M, if u ∈ Y ∧ ¬good M Y u then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    have hs : Y ⊆ G M := (mem_powersetCard.mp hY).1
    congr 1
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨hs h.1,h⟩,And.right⟩
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_boole,Nat.cast_id,defects,anchored,filter_filter]

theorem defects_total (hM : 4000 ≤ M)
    (htyp : ∀ u ∈ G M, 1000*((anchored M u).filter fun Y =>
      ¬ thin M (rivals M u) Y).card ≤ (anchored M u).card) :
    4000*(∑ u ∈ G M, (defects M u).card) ≤ 6*(H M*A M) := by
  rw [mul_sum]
  refine (sum_le_sum fun u hu => defect_bound hM hu (htyp u hu)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,
    show (G M).card = H M from card_range _]
  have hh := Nat.mul_le_mul_right (A M) (shallow (M := M) (by omega))
  calc
    _ = 4000*((G M).filter fun u => ¬deep M u).card*A M + 5*(H M*A M) := by ring
    _ ≤ H M*A M + 5*(H M*A M) := Nat.add_le_add_right hh _
    _ = _ := by ring

end Dbl.Geom
end

namespace Dbl
open Finset
open scoped Classical

theorem rare {M : ℕ} (hM : 1000000000000 ≤ M)
    (htyp : ∀ u ∈ G M, 1000*((anchored M u).filter fun Y =>
      ¬ thin M (rivals M u) Y).card ≤ (anchored M u).card) :
    500*(∑ Y ∈ U M, (Y.filter fun u => ¬good M Y u).card) ≤ (U M).card*k M := by
  have ht := Geom.defects_total (M := M) (by omega) htyp
  rw [Geom.defects_sum,← Geom.identity (by omega : 1 ≤ M)]
  omega

end Dbl

noncomputable section
namespace Dbl.Prices
open Finset
open scoped Classical

lemma rare_all {M : ℕ} (hM : 1000000000000 ≤ M) :
    500*(∑ Y ∈ U M, defects M Y) ≤ (U M).card*k M := by
  apply rare hM
  intro u hu
  obtain ⟨hs,hc,hd⟩ := rival_data (M := M) (u := u)
  exact typical hM hu (rivals M u) hs hc hd

/-- For every nontrivial aligned observation, success has probability at most 3/4. -/
theorem ceiling {M j : ℕ} (hM : 1000000000000 ≤ M) (hj : 1 ≤ j)
    (f : (ℕ → ℕ) → Finset ℕ) (hf : ∀ a, f a ∈ V M) :
    4*((U M).filter fun Y => win M Y (f (obs j Y))).card ≤ 3*(U M).card := by
  let prize := fun Y => if win M Y (f (obs j Y)) then k M else 0
  have localBound : ∀ Y ∈ U M, prize Y + prize (opposite Y) ≤ k M + 250*defects M Y := by
    intro Y hY
    unfold prize
    rw [invariant hj]
    by_cases h : win M Y (f (obs j Y))
    · rw [ite_eq_left h]
      by_cases h' : win M (opposite Y) (f (obs j Y))
      · rw [ite_eq_left h']
        exact Nat.add_le_add_left (obstruction hM hY (hf _) h h').le _
      · rw [ite_eq_right h']
        omega
    · rw [ite_eq_right h]
      split <;> omega
  have total := sum_le_sum localBound
  have hs : (∑ Y ∈ U M, prize (opposite Y)) = ∑ Y ∈ U M, prize Y := by
    rw [← sum_image inv_opp.injective.injOn, img_U (by omega)]
  rw [sum_add_distrib, hs, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at total
  have ct : (∑ Y ∈ U M, prize Y) =
      ((U M).filter fun Y => win M Y (f (obs j Y))).card*k M := by
    unfold prize
    rw [← sum_filter, sum_const, smul_eq_mul]
  rw [ct] at total
  have hk : 0 < k M := by
    rw [k]
    exact Nat.div_pos ((Nat.le_self_pow (by decide : 2 ≠ 0) M).trans
      (scale M (by omega))) (by omega)
  have hr := rare_all hM
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [mul_assoc, mul_assoc]
  omega

end Dbl.Prices

namespace Dbl

theorem exclude {j : ℕ} (hj : 1 ≤ j) : ¬ ok j := by
  intro ho
  obtain ⟨m, -, hm⟩ := ho (1/4) (by norm_num)
  let M := max m 1000000000000
  obtain ⟨f, hf, hs⟩ := hm M (le_max_left ..)
  have hc : 4*(((U M).filter fun Y => win M Y (f (obs j Y))).card:ℝ) ≤ 3*((U M).card:ℝ) :=
    by exact_mod_cast Prices.ceiling (le_max_right m 1000000000000) hj f hf
  linarith

end Dbl
end

theorem Conjectures.Cuts.Refute19fc3baae879ccdf13a0a627 : ¬ (open scoped Classical in
let ok := fun j : ℕ => ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let G := Finset.range H
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun X : Finset ℕ => (X.biUnion fun x => D.image (fun d => x+d)) ∩ G
let k := H/M
let U := G.powersetCard k
let V := G.powerset.filter fun W => 3*W.card ≤ H
let win := fun (Y W : Finset ℕ) => 9*k ≤ 20*(Y.filter fun x => T {x} ⊆ W).card
let obs := fun (Y : Finset ℕ) (r : ℕ) => (Y.filter fun x => x/2^j = r).card
∃ f : (ℕ → ℕ) → Finset ℕ, (∀ a, f a ∈ V) ∧
 (1-ε)*U.card < ((U.filter fun Y => win Y (f (obs Y))).card:ℝ)
ok 1 ∧ ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ¬ok j) := by
  intro h
  exact Dbl.exclude (j := 1) le_rfl h.1
