import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockLattice
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.BlockFactors

open Finset

namespace BilateralAnchor

/-- Total cost of writing a function as a linear combination of bounded
atoms on quotient periods. A cost may be enlarged without changing the function. -/
inductive sieveCost (ι : Type*) (Q : ℕ) [NeZero Q] :
    ((ι → ZMod Q) → ℝ) → ℝ → Prop where
  | atom (q : ℕ) [NeZero q] (h : q ∣ Q) (f : (ι → ZMod q) → ℝ)
      (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
      sieveCost ι Q (fun x => f (fun i => ZMod.castHom h (ZMod q) (x i))) q
  | sum {f g : (ι → ZMod Q) → ℝ} {a b : ℝ}
      (hf : sieveCost ι Q f a) (hg : sieveCost ι Q g b) :
      sieveCost ι Q (fun x => f x + g x) (a + b)
  | scale {f : (ι → ZMod Q) → ℝ} {a : ℝ} (r : ℝ) (hf : sieveCost ι Q f a) :
      sieveCost ι Q (fun x => r * f x) (|r| * a)
  | mono {f : (ι → ZMod Q) → ℝ} {a b : ℝ} (hf : sieveCost ι Q f a) (hab : a ≤ b) :
      sieveCost ι Q f b

namespace sieveCost

variable {ι : Type*} {Q : ℕ} [NeZero Q] {f g : (ι → ZMod Q) → ℝ} {a b : ℝ}

theorem nonneg (hf : sieveCost ι Q f a) : 0 ≤ a := by
  induction hf with
  | atom => positivity
  | sum _ _ ih ig => exact add_nonneg ih ig
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ hab ih => exact ih.trans hab

theorem one (ι : Type*) (Q : ℕ) [NeZero Q] : sieveCost ι Q (fun _ => 1) 1 := by
  simpa only [Nat.cast_one] using
    atom (ι := ι) 1 (one_dvd Q) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)

theorem zero (ι : Type*) (Q : ℕ) [NeZero Q] : sieveCost ι Q (fun _ => 0) 0 := by
  simpa only [abs_zero, zero_mul] using (one ι Q).scale 0

theorem finset_sum {α : Type*} (S : Finset α) (F : α → (ι → ZMod Q) → ℝ) (c : α → ℝ)
    (h : ∀ i ∈ S, sieveCost ι Q (F i) (c i)) :
    sieveCost ι Q (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero ι Q
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).sum (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem atom_mul_atom (q r : ℕ) [NeZero q] [NeZero r] (hq : q ∣ Q) (hr : r ∣ Q)
    (F : (ι → ZMod q) → ℝ) (G : (ι → ZMod r) → ℝ)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) (hG : ∀ n, 0 ≤ G n ∧ G n ≤ 1) :
    sieveCost ι Q (fun x => F (fun i => ZMod.castHom hq (ZMod q) (x i)) *
      G (fun i => ZMod.castHom hr (ZMod r) (x i))) ((q : ℝ) * r) := by
  let _ : NeZero (q.lcm r) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hL : q.lcm r ∣ Q := Nat.lcm_dvd hq hr
  have hu : q.lcm r ≤ q * r := Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q) (NeZero.pos r))
    (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  let H (x : ι → ZMod (q.lcm r)) :=
    F (fun i => ZMod.castHom (Nat.dvd_lcm_left q r) (ZMod q) (x i)) *
    G (fun i => ZMod.castHom (Nat.dvd_lcm_right q r) (ZMod r) (x i))
  have hH : ∀ n, 0 ≤ H n ∧ H n ≤ 1 := by
    intro n
    unfold H
    exact ⟨mul_nonneg (hF _).1 (hG _).1,
      (mul_le_of_le_one_left (hG _).1 (hF _).2).trans (hG _).2⟩
  have hcost := atom _ hL H hH
  simp only [H, ← RingHom.comp_apply, ZMod.castHom_comp] at hcost
  exact hcost.mono (by exact_mod_cast hu)

private theorem mul_atom (hf : sieveCost ι Q f a) (r : ℕ) [NeZero r] (hr : r ∣ Q)
    (G : (ι → ZMod r) → ℝ) (hG : ∀ n, 0 ≤ G n ∧ G n ≤ 1) :
    sieveCost ι Q (fun x => f x * G (fun i => ZMod.castHom hr (ZMod r) (x i))) (a * r) := by
  induction hf with
  | atom q hq F hF => exact atom_mul_atom q r hq hr F G hF hG
  | sum _ _ ih ig => simpa only [add_mul] using ih.sum ig
  | scale t _ ih => simpa only [mul_assoc] using ih.scale t
  | mono _ hab ih => exact ih.mono (mul_le_mul_of_nonneg_right hab (by positivity))

/-- Two atoms lift to their least common multiple, a divisor of the ambient
modulus even when the product of the two periods does not divide it. -/
theorem mul (hf : sieveCost ι Q f a) (hg : sieveCost ι Q g b) :
    sieveCost ι Q (fun x => f x * g x) (a * b) := by
  induction hg with
  | atom r hr G hG => exact mul_atom hf r hr G hG
  | sum _ _ ih ig => simpa only [mul_add] using ih.sum ig
  | scale t _ ih => simpa only [mul_left_comm] using ih.scale t
  | mono _ hab ih => exact ih.mono (mul_le_mul_of_nonneg_left hab hf.nonneg)

theorem finset_prod {α : Type*} (S : Finset α) (F : α → (ι → ZMod Q) → ℝ) (c : α → ℝ)
    (h : ∀ i ∈ S, sieveCost ι Q (F i) (c i)) :
    sieveCost ι Q (fun x => ∏ i ∈ S, F i x) (∏ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one ι Q
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end sieveCost
end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- Uniform vector averages descend along a reduction of the modulus.
For each small translation, lift its coordinates and translate the large box. -/
theorem block_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q q : ℕ) [NeZero Q] [NeZero q] (h : q ∣ Q) (f : (ι → ZMod q) → ℝ) :
    (∑ x : ι → ZMod Q, f (fun i => ZMod.castHom h (ZMod q) (x i))) /
        (Fintype.card (ι → ZMod Q) : ℝ) =
      (∑ x, f x) / (Fintype.card (ι → ZMod q) : ℝ) := by
  let π (x : ι → ZMod Q) := fun i => ZMod.castHom h (ZMod q) (x i)
  let r (y : ι → ZMod q) := fun i => ((y i).val : ZMod Q)
  have hadd (x : ι → ZMod Q) (y : ι → ZMod q) : π (x + r y) = π x + y := by
    funext i
    simp only [π, r, Pi.add_apply, map_add, map_natCast, ZMod.natCast_zmod_val]
  have hlarge (y : ι → ZMod q) :
      ∑ x : ι → ZMod Q, f (π x + y) = ∑ x : ι → ZMod Q, f (π x) := by
    refine Fintype.sum_equiv (Equiv.addRight (r y)) _ _ fun x => ?_
    exact congrArg f (hadd x y).symm
  have hsmall (x : ι → ZMod Q) :
      ∑ y : ι → ZMod q, f (π x + y) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.addLeft (π x)) _ _ fun _ => rfl
  have he : (∑ y : ι → ZMod q, ∑ x : ι → ZMod Q, f (π x + y)) =
      ∑ x : ι → ZMod Q, ∑ y : ι → ZMod q, f (π x + y) := sum_comm
  simp only [hlarge, hsmall, sum_const, card_univ, nsmul_eq_mul] at he
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simpa only [π, mul_comm] using he

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

noncomputable def sieveMean {Q : ℕ} [NeZero Q] (f : (ι → ZMod Q) → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card (ι → ZMod Q) : ℝ)

noncomputable def sieveSum {Q : ℕ} [NeZero Q] (K : Finset (ι → ℤ))
    (f : (ι → ZMod Q) → ℝ) : ℝ :=
  ∑ n ∈ K, f (fun i => (n i : ZMod Q))

/-- The error depends only on the costs of the individual periods.
The full modulus in the main term may exceed the size of the box. -/
theorem sieve_lattice (b l u : κ → ℤ) (c : κ → ι → ℤ) (L : ℕ)
    (hne : ∀ j, ∃ i, c j i ≠ 0) (hc : ∀ j, ∑ i, |c j i| ≤ (L : ℤ))
    (K : Finset (ι → ℤ)) (I : Finset ℤ)
    (hk : ∀ n, n ∈ K ↔ ∀ j, b j + ∑ i, c j i * n i ∈ Icc (l j) (u j))
    (hK : ∀ n ∈ K, ∀ i, n i ∈ I)
    {Q : ℕ} [NeZero Q] {f : (ι → ZMod Q) → ℝ} {A : ℝ} (hf : sieveCost ι Q f A) :
    |sieveSum K f - K.card * sieveMean f| ≤
      A * (Fintype.card κ * (2 * (L:ℝ) * (I.card:ℝ)^(Fintype.card ι - 1))) := by
  induction hf with
  | atom q h f hf =>
    have hbound := block_discrepancy b l u c L q hne hc K I hk hK f hf
    unfold sieveSum sieveMean
    rw [block_projection Q q h f]
    simp only [map_intCast]
    refine hbound.trans_eq ?_
    push_cast
    ring
  | @sum f g a a' _ _ h₁ h₂ =>
    have he : sieveSum K (fun x => f x + g x) - K.card * sieveMean (fun x => f x + g x) =
        (sieveSum K f - K.card * sieveMean f) + (sieveSum K g - K.card * sieveMean g) := by
      simp only [sieveSum,sieveMean,sum_add_distrib,add_div]
      ring
    rw [he,add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  | @scale f a r _ ih =>
    have he : sieveSum K (fun x => r*f x) - K.card * sieveMean (fun x => r*f x) =
        r * (sieveSum K f - K.card * sieveMean f) := by
      simp only [sieveSum,sieveMean,← mul_sum]
      ring
    rw [he,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono _ h ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right h (by positivity))

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]

theorem sieveMean_abs {f g h : (ι → ZMod Q) → ℝ}
    (hh : ∀ x, |f x - g x| ≤ h x) :
    |sieveMean f - sieveMean g| ≤ sieveMean h := by
  rw [sieveMean,sieveMean,sieveMean,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card (ι → ZMod Q)) : (0:ℝ) ≤ _),
    ← sum_sub_distrib]
  exact div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hh i)) (Nat.cast_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem sieveSum_abs (K : Finset (ι → ℤ)) {f g h : (ι → ZMod Q) → ℝ}
    (hh : ∀ x, |f x - g x| ≤ h x) :
    |sieveSum K f - sieveSum K g| ≤ sieveSum K h := by
  rw [sieveSum,sieveSum,sieveSum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hh _)

/-- Transfer the truncation and a positive pointwise error separately.
The error in the full local model is paid twice. -/
theorem sieve_transfer (K : Finset (ι → ℤ))
    {f g h : (ι → ZMod Q) → ℝ} {A B D : ℝ}
    (hh : ∀ x, |f x - g x| ≤ h x)
    (hg : sieveCost ι Q g A) (hr : sieveCost ι Q h B)
    (hd : ∀ {w : (ι → ZMod Q) → ℝ} {c : ℝ}, sieveCost ι Q w c →
      |sieveSum K w - K.card * sieveMean w| ≤ c * D) :
    |sieveSum K f - K.card * sieveMean f| ≤
      (A + B) * D + 2 * K.card * sieveMean h := by
  have hx := abs_le.mp (sieveSum_abs K hh)
  have hy := abs_le.mp (sieveMean_abs hh)
  have hu := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg K.card : (0:ℝ) ≤ _)
  have hv := mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg K.card : (0:ℝ) ≤ _)
  have h₁ := abs_le.mp (hd hg)
  have h₂ := abs_le.mp (hd hr)
  rw [abs_le]
  constructor <;> linarith

end BilateralAnchor

open Finset

namespace BilateralAnchor

noncomputable def blockLayer (k : ℕ) (D : Finset ℕ) : ℝ := (D.card.choose k : ℝ)

theorem blockLayer_error (k : ℕ) (hk : Even k) (D : Finset ℕ) :
    |(if D = ∅ then (1 : ℝ) else 0) - E k D| ≤ blockLayer k D := by
  split
  · next h =>
      rw [h, E_empty, sub_self, abs_zero]
      unfold blockLayer
      positivity
  · next h =>
      rw [E_choose k hk D h, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      exact Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.sub_le D.card 1))

/-- Keep just the terms indexed by k-element subsets of D in the Euler product. -/
theorem blockLayer_bound (k : ℕ) (B D : Finset ℕ) (hD : D ⊆ B) :
    blockLayer k D ≤ (2 : ℝ)⁻¹ ^ k * ∏ p ∈ B,
      (1 + 2 * (if p ∈ D then (1 : ℝ) else 0)) := by
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), prod_one_add]
  calc
    _ = ∑ _d ∈ D.powersetCard k, (2 : ℝ)^k := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, blockLayer]
    _ = ∑ d ∈ D.powersetCard k, ∏ p ∈ d,
          2 * (if p ∈ D then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hs, he⟩ := mem_powersetCard.mp hd
      rw [← he, ← prod_const]
      exact prod_congr rfl fun p hp => by simp [hs hp]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro d hd
        exact mem_powerset.mpr ((mem_powersetCard.mp hd).1.trans hD)
      · intro d _ _
        refine prod_nonneg fun p _ => ?_
        split <;> norm_num

private theorem filter_indicator_sum (B : Finset ℕ) (A : ℕ → Prop) [DecidablePred A]
    (C : Finset ℕ → Prop) [DecidablePred C] (W : Finset ℕ → ℝ) :
    (∑ d ∈ (B.filter A).powerset.filter C, W d) =
      ∑ d ∈ B.powerset.filter C, W d * ∏ p ∈ d, if A p then (1 : ℝ) else 0 := by
  simp only [prod_boole, mul_ite, mul_one, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hd, hc⟩
    exact ⟨⟨hd.trans (filter_subset _ _), hc⟩, fun p hp => (mem_filter.mp (hd hp)).2⟩
  · rintro ⟨⟨hd, hc⟩, ha⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hd hp, ha p hp⟩, hc⟩

theorem E_indicator (k : ℕ) (B : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] :
    E k (B.filter A) = ∑ d ∈ B.powerset.filter (fun d => d.card ≤ k),
      (-1 : ℝ)^d.card * ∏ p ∈ d, if A p then (1 : ℝ) else 0 := by
  rw [E_subsets]
  exact filter_indicator_sum B A _ _

theorem blockLayer_indicator (k : ℕ) (B : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] :
    blockLayer k (B.filter A) = ∑ d ∈ B.powerset.filter (fun d => d.card = k),
      ∏ p ∈ d, if A p then (1 : ℝ) else 0 := by
  have he : (B.filter A).powerset.filter (fun d => d.card = k) =
      (B.filter A).powersetCard k := by
    ext d
    simp only [mem_filter, mem_powerset, mem_powersetCard]
  simpa only [he, sum_const, nsmul_eq_mul, card_powersetCard, mul_one, one_mul, blockLayer]
    using filter_indicator_sum B A (fun d => d.card = k) (fun _ => 1)

end BilateralAnchor

open Finset
open scoped Classical
namespace BilateralAnchor

variable {ι : Type*} {Q : ℕ} [NeZero Q]

private theorem subblock_cost (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (k : ℕ)
    (X : ℝ) (hX : 1 ≤ X) (hb : ∀ p ∈ B, (p:ℝ) ≤ X)
    (A : ℕ → (ι → ZMod Q) → Prop)
    (ha : ∀ p ∈ B, sieveCost ι Q (fun n => if A p n then 1 else 0) p)
    (S : Finset (Finset ℕ)) (hs : S ⊆ B.powerset.filter fun d => d.card ≤ k)
    (f : Finset ℕ → ℝ) (hf : ∀ d ∈ S, |f d| ≤ 1) :
    sieveCost ι Q (fun n => ∑ d ∈ S, f d * ∏ p ∈ d, if A p n then 1 else 0)
      ((X^k)^2) := by
  let F := fun (p : ℕ) (n : ι → ZMod Q) => if A p n then (1:ℝ) else 0
  have hd (d : Finset ℕ) (h : d ∈ S) :
      sieveCost ι Q (fun n => f d * ∏ p ∈ d, F p n) (X^k) := by
    have ht := sieveCost.finset_prod d F (fun p => (p:ℝ))
      (fun p h' => ha p (mem_powerset.mp (mem_filter.mp (hs h)).1 h'))
    apply (ht.scale (f d)).mono
    calc
      _ ≤ 1 * ∏ p ∈ d, (p:ℝ) :=
        mul_le_mul_of_nonneg_right (hf _ h) (by positivity)
      _ ≤ X^k := by
        rw [one_mul, ← Nat.cast_prod]
        exact block_prod_bound B k X hX hb d (hs h)
  apply (sieveCost.finset_sum S _ (fun _ => X^k) hd).mono
  rw [sum_const, nsmul_eq_mul, sq (X^k)]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hs)).trans (block_count B hp k X hX hb))
    (pow_nonneg (zero_le_one.trans hX) _)

/-- A block expansion pays once for the number of terms and once
for the maximum period. The error layer has the same cost. -/
theorem block_cut_cost (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (k : ℕ)
    (X : ℝ) (hX : 1 ≤ X) (hb : ∀ p ∈ B, (p:ℝ) ≤ X)
    (A : ℕ → (ι → ZMod Q) → Prop)
    (ha : ∀ p ∈ B, sieveCost ι Q (fun n => if A p n then 1 else 0) p) :
    sieveCost ι Q (fun n => E k (B.filter fun p => A p n)) ((X^k)^2) ∧
    sieveCost ι Q (fun n => blockLayer k (B.filter fun p => A p n)) ((X^k)^2) := by
  constructor
  · simp_rw [E_indicator]
    exact subblock_cost B hp k X hX hb A ha _ (Subset.refl _) (fun d => (-1:ℝ)^d.card)
      (fun _ _ => by simp)
  · simp_rw [blockLayer_indicator]
    have hh : (B.powerset.filter fun d => d.card = k) ⊆ B.powerset.filter fun d => d.card ≤ k :=
      fun _ hd => mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.le⟩
    simpa only [one_mul] using subblock_cost B hp k X hX hb A ha _ hh
      (fun _ => 1) (fun _ _ => by simp)

end BilateralAnchor

open Finset

namespace BilateralAnchor

variable {ι : Type*} {Q : ℕ} [NeZero Q]

/-- Squared costs of all blocks for one form fit into a single budget. -/
theorem atom_grow (n : ℕ) (R : ℝ) (hR : 1 ≤ R) (F : ℕ → (ι → ZMod Q) → ℝ)
    (hF : ∀ i < n, sieveCost ι Q (F i) (((Real.rpow R ((1/2 : ℝ)^i))^(2*(i+1)))^2)) :
    sieveCost ι Q (fun x => ∏ i ∈ range n, F i x) (R^16) := by
  let c (i : ℕ) := (Real.rpow R ((1/2 : ℝ)^i))^(2*(i+1))
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hc : (∏ i ∈ range n, c i) ≤ R^8 := by
    calc
      _ = ∏ i ∈ range n, R ^ ((2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i) := by
        refine prod_congr rfl fun i _ => ?_
        have he : (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i =
            (1/2 : ℝ)^i * ((2*(i+1) : ℕ) : ℝ) := by push_cast; ring
        rw [he, Real.rpow_mul_natCast hpos.le]
        rfl
      _ = R ^ (∑ i ∈ range n, (2 * ((i : ℝ) + 1)) * (1/2 : ℝ)^i) :=
        (Real.rpow_sum_of_pos hpos _ _).symm
      _ ≤ R ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR (block_exponent_sum n)
      _ = R^8 := by norm_num
  refine (sieveCost.finset_prod (range n) F (fun i => c i ^ 2)
    (fun i hi => hF i (mem_range.mp hi))).mono ?_
  rw [prod_pow, show 16 = 8 * 2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (prod_nonneg fun i _ =>
    pow_nonneg (Real.rpow_nonneg hpos.le _) _) hc 2

theorem atom_grow_finset {α : Type*} (S : Finset α) (n : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (F : α → ℕ → (ι → ZMod Q) → ℝ)
    (hF : ∀ j ∈ S, ∀ i < n,
      sieveCost ι Q (F j i) (((Real.rpow R ((1/2 : ℝ)^i))^(2*(i+1)))^2)) :
    sieveCost ι Q (fun x => ∏ j ∈ S, ∏ i ∈ range n, F j i x) (R^(16*S.card)) := by
  rw [pow_mul, ← prod_const]
  exact sieveCost.finset_prod S (fun j x => ∏ i ∈ range n, F j i x)
    (fun _ => R^16) (fun j hj => atom_grow n R hR (F j) (hF j hj))

theorem atom_grow_many (m n : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (F : ℕ → ℕ → (ι → ZMod Q) → ℝ)
    (hF : ∀ j < m, ∀ i < n,
      sieveCost ι Q (F j i) (((Real.rpow R ((1/2 : ℝ)^i))^(2*(i+1)))^2)) :
    sieveCost ι Q (fun x => ∏ j ∈ range m, ∏ i ∈ range n, F j i x) (R^(16*m)) := by
  simpa only [card_range] using
    atom_grow_finset (range m) n R hR F (fun j hj => hF j (mem_range.mp hj))

end BilateralAnchor

open Finset MeasureTheory
open scoped Classical

namespace BilateralAnchor

/-- Under uniform counting measure the vectors at any selection of prime
coordinates are independent and individually uniform. -/
theorem blockProb_CRT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) [NeZero (∏ p ∈ B, p)]
    [MeasurableSpace (ι → ZMod (∏ p ∈ B, p))]
    [MeasurableSingletonClass (ι → ZMod (∏ p ∈ B, p))]
    (A : ∀ p : B, Finset (ι → ZMod p.val)) (S : Finset ↥B) :
    (blockProb (ι → ZMod (∏ p ∈ B, p))).real
      (⋂ p ∈ S, {x | blockCRT ι B hB x p ∈ A p}) =
      ∏ p ∈ S, ((A p).card : ℝ) / (p.val : ℝ)^Fintype.card ι := by
  let : ∀ p : B, NeZero p.val := fun p => ⟨(hB p.val p.property).ne_zero⟩
  let T : ∀ p : B, Finset (ι → ZMod p.val) := fun p => if p ∈ S then A p else univ
  have hset : (univ.filter fun x : ι → ZMod (∏ p ∈ B, p) =>
      x ∈ ⋂ p ∈ S, {x | blockCRT ι B hB x p ∈ A p}) =
      (univ.filter fun x : ι → ZMod (∏ p ∈ B, p) =>
        ∀ p : B, blockCRT ι B hB x p ∈ T p) := by
    refine filter_congr fun x _ => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hx p
      by_cases hp : p ∈ S
      · simpa only [T, ite_eq_left hp] using hx p hp
      · simp [T, hp]
    · intro hx p hp
      simpa only [T, ite_eq_left hp] using hx p
  have hden : (Fintype.card (ι → ZMod (∏ p ∈ B, p)) : ℝ) =
      ∏ p : B, (p.val : ℝ)^Fintype.card ι := by
    have he : ∏ p : B, p.val = ∏ p ∈ B, p := prod_attach B id
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, prod_pow, ← Nat.cast_prod, he]
  rw [blockProb_real, hset, blockCRT_card B hB T, Nat.cast_prod, hden, ← prod_div_distrib]
  calc
    _ = ∏ p ∈ S, ((T p).card : ℝ) / (p.val : ℝ)^Fintype.card ι := by
      symm
      refine prod_subset (subset_univ S) fun p _ hp => ?_
      have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast (hB p.val p.property).pos
      rw [show T p = univ by simp [T, hp], card_univ, Fintype.card_fun, ZMod.card,
        Nat.cast_pow, div_self (by positivity)]
    _ = _ := prod_congr rfl fun p hp => by simp [T, hp]

end BilateralAnchor

open Finset MeasureTheory

namespace BilateralAnchor

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

/-- A product of functions of separate coordinates has factored uniform average. -/
theorem atom_split (e : U ≃ V × W) (f : V → ℝ) (g : W → ℝ) :
    (∑ x : U, f (e x).1 * g (e x).2) / (Fintype.card U : ℝ) =
      ((∑ v, f v) / Fintype.card V) * ((∑ w, g w) / Fintype.card W) := by
  rw [e.sum_comp (fun y => f y.1 * g y.2), Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, div_mul_div_comm, Fintype.sum_prod_type]
  simp_rw [← mul_sum, ← sum_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- The same factorization over a finite family of possibly different fibers. -/
theorem atom_split_pi (e : U ≃ (∀ i, X i)) (f : ∀ i, X i → ℝ) :
    (∑ x : U, ∏ i, f i (e x i)) / (Fintype.card U : ℝ) =
      ∏ i, (∑ v, f i v) / (Fintype.card (X i) : ℝ) := by
  rw [e.sum_comp (fun y => ∏ i, f i (y i)), Fintype.card_congr e, Fintype.card_pi,
    Nat.cast_prod, prod_div_distrib, Fintype.prod_sum]

variable [MeasurableSpace U] [MeasurableSingletonClass U]

theorem atom_split_integral (e : U ≃ V × W) (f : V → ℝ) (g : W → ℝ) :
    (∫ x, f (e x).1 * g (e x).2 ∂blockProb U) =
      ((∑ v, f v) / Fintype.card V) * ((∑ w, g w) / Fintype.card W) := by
  rw [blockProb_integral, atom_split e f g]

theorem atom_split_pi_integral (e : U ≃ (∀ i, X i)) (f : ∀ i, X i → ℝ) :
    (∫ x, ∏ i, f i (e x i) ∂blockProb U) =
      ∏ i, (∑ v, f i v) / (Fintype.card (X i) : ℝ) := by
  rw [blockProb_integral, atom_split_pi e f]

end BilateralAnchor

namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reductions of a uniform vector along two coprime divisors are independent,
even when their product is a proper divisor of the ambient modulus. -/
theorem sieveMean_coprime_pull (Q q r : ℕ) [NeZero Q] [NeZero q] [NeZero r]
    (hq : q ∣ Q) (hr : r ∣ Q) (h : q.Coprime r)
    (f : (ι → ZMod q) → ℝ) (g : (ι → ZMod r) → ℝ) :
    sieveMean (fun x : ι → ZMod Q => f (fun i => ZMod.castHom hq (ZMod q) (x i)) *
      g (fun i => ZMod.castHom hr (ZMod r) (x i))) = sieveMean f * sieveMean g := by
  have hqr := h.mul_dvd_of_dvd_of_dvd hq hr
  let e : (ι → ZMod (q*r)) ≃ (ι → ZMod q) × (ι → ZMod r) :=
    (Equiv.piCongrRight (fun _ : ι => (ZMod.chineseRemainder h).toEquiv)).trans
      (Equiv.arrowProdEquivProdArrow ι (fun _ => ZMod q) (fun _ => ZMod r))
  have hcast (z : ZMod Q) :
      ZMod.chineseRemainder h (ZMod.castHom hqr (ZMod (q*r)) z) =
        (ZMod.castHom hq (ZMod q) z, ZMod.castHom hr (ZMod r) z) := by
    rw [← ZMod.natCast_zmod_val z]
    simp only [map_natCast]
    rfl
  have he (x : ι → ZMod Q) : e (fun i => ZMod.castHom hqr (ZMod (q*r)) (x i)) =
      ((fun i => ZMod.castHom hq (ZMod q) (x i)), fun i => ZMod.castHom hr (ZMod r) (x i)) := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (hcast (x i))
    · funext i
      exact congrArg Prod.snd (hcast (x i))
  have hp := block_projection Q (q*r) hqr (fun y => f (e y).1 * g (e y).2)
  simp_rw [he] at hp
  exact hp.trans (atom_split e f g)

omit [Fintype ι] [DecidableEq ι] in
private theorem sieveMean_factor {Q q : ℕ} [NeZero Q] [NeZero q] (hq : q ∣ Q)
    (f : (ι → ZMod Q) → ℝ)
    (hf : ∀ x y, (∀ i, ZMod.castHom hq (ZMod q) (x i) =
        ZMod.castHom hq (ZMod q) (y i)) → f x = f y) :
    ∃ f' : (ι → ZMod q) → ℝ, f = fun x => f' (fun i => ZMod.castHom hq (ZMod q) (x i)) := by
  refine ⟨fun y => f (fun i => ((y i).val : ZMod Q)), ?_⟩
  funext x
  apply hf
  intro i
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- A criterion for exact mean factorization stated solely on the large modulus. -/
theorem sieveMean_coprime (Q q r : ℕ) [NeZero Q] [NeZero q] [NeZero r]
    (hq : q ∣ Q) (hr : r ∣ Q) (h : q.Coprime r)
    (f g : (ι → ZMod Q) → ℝ)
    (hf : ∀ x y, (∀ i, ZMod.castHom hq (ZMod q) (x i) =
        ZMod.castHom hq (ZMod q) (y i)) → f x = f y)
    (hg : ∀ x y, (∀ i, ZMod.castHom hr (ZMod r) (x i) =
        ZMod.castHom hr (ZMod r) (y i)) → g x = g y) :
    sieveMean (fun x => f x * g x) = sieveMean f * sieveMean g := by
  obtain ⟨f', rfl⟩ := sieveMean_factor hq f hf
  obtain ⟨g', rfl⟩ := sieveMean_factor hr g hg
  rw [sieveMean_coprime_pull Q q r hq hr h f' g']
  unfold sieveMean
  rw [block_projection Q q hq f', block_projection Q r hr g']

end BilateralAnchor

open Finset
open scoped Classical

namespace BilateralAnchor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ} [NeZero Q]

theorem sieveMean_mono {f g : (ι → ZMod Q) → ℝ} (h : ∀ x, f x ≤ g x) :
    sieveMean f ≤ sieveMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem sieveMean_scale (a : ℝ) (f : (ι → ZMod Q) → ℝ) :
    sieveMean (fun x => a * f x) = a * sieveMean f := by
  rw [sieveMean, sieveMean, ← mul_sum, mul_div_assoc]

theorem sieveMean_nonneg {f : (ι → ZMod Q) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ sieveMean f :=
  div_nonneg (sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

/-- Carry the nonnegative large-prime factor through both truncations. -/
theorem sieve_block_transfer
    (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) (k : ℕ) (hk : Even k)
    (z : ℝ) (hz : 1 ≤ z) (hb : ∀ p ∈ B, (p:ℝ) ≤ z)
    (A : ℕ → (ι → ZMod Q) → Prop)
    (ha : ∀ p ∈ B, sieveCost ι Q (fun x => if A p x then 1 else 0) p)
    (U : (ι → ZMod Q) → ℝ) (hU : ∀ x, 0 ≤ U x)
    (K : Finset (ι → ℤ)) (C D : ℝ) (hu : sieveCost ι Q U C)
    (hd : ∀ {w : (ι → ZMod Q) → ℝ} {c : ℝ}, sieveCost ι Q w c →
      |sieveSum K w - K.card * sieveMean w| ≤ c * D) :
    let F := fun x => U x * (if (B.filter fun p => A p x) = ∅ then (1:ℝ) else 0)
    let V := fun x => U x * ∏ p ∈ B, (1 + 2 * (if A p x then (1:ℝ) else 0))
    |sieveSum K F - K.card * sieveMean F| ≤
      2 * C * (z^k)^2 * D + 2 * K.card * ((2:ℝ)⁻¹^k * sieveMean V) := by
  intro F V
  let T := fun x => B.filter fun p => A p x
  have ht := block_cut_cost B hp k z hz hb A ha
  have hh (x : ι → ZMod Q) :
      |F x - U x * E k (T x)| ≤ U x * blockLayer k (T x) := by
    dsimp only [F,T]
    rw [← mul_sub,abs_mul,abs_of_nonneg (hU x)]
    exact mul_le_mul_of_nonneg_left (blockLayer_error _ hk _) (hU x)
  refine (sieve_transfer K hh (hu.mul ht.1) (hu.mul ht.2) hd).trans ?_
  apply add_le_add (le_of_eq (by ring))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← sieveMean_scale]
  apply sieveMean_mono
  intro x
  dsimp only [V]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hU x)
  refine (blockLayer_bound k B (T x) (filter_subset _ _)).trans_eq ?_
  congr 1
  exact prod_congr rfl fun p h => by simp [T,h]

end BilateralAnchor

open Finset
open scoped Classical
namespace BilateralAnchor

variable {ι : Type*} {Q : ℕ} [NeZero Q] {α : Type*}

/-- A function may inspect only the indicated prime coordinates. -/
def sieveDepends (S : Finset ℕ) (f : (ι → ZMod Q) → α) : Prop :=
  ∀ x y, (∀ p ∈ S, ∀ h : p ∣ Q, ∀ i, ZMod.castHom h (ZMod p) (x i) =
    ZMod.castHom h (ZMod p) (y i)) → f x = f y

def sievePrimes (Q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p ∣ Q

omit [NeZero Q] in
theorem sievePrimes.dvd {S : Finset ℕ} (hS : sievePrimes Q S) : (∏ p ∈ S, p) ∣ Q :=
  prod_primes_dvd Q (fun p hp => (hS p hp).1.prime) (fun p hp => (hS p hp).2)

omit [NeZero Q] in
theorem sieveDepends.reduce {S : Finset ℕ} {f : (ι → ZMod Q) → α}
    (hf : sieveDepends S f) (hs : (∏ p ∈ S, p) ∣ Q)
    (x y : ι → ZMod Q) (he : ∀ i, ZMod.castHom hs (ZMod (∏ p ∈ S, p)) (x i) =
      ZMod.castHom hs (ZMod (∏ p ∈ S, p)) (y i)) : f x = f y := by
  apply hf x y
  intro p hp h i
  have hd : p ∣ ∏ p ∈ S, p := dvd_prod_of_mem id hp
  have hh := congrArg (ZMod.castHom hd (ZMod p)) (he i)
  simpa only [← RingHom.comp_apply, ZMod.castHom_comp] using hh

theorem sieveDepends.cost {p : ℕ} (hp : p ∣ Q) [NeZero p]
    {A : (ι → ZMod Q) → Prop} (ha : sieveDepends {p} A) :
    sieveCost ι Q (fun x => if A x then 1 else 0) p := by
  let f := fun x : ι → ZMod p => if A (fun i => ((x i).val : ZMod Q)) then (1:ℝ) else 0
  have hh : (fun x : ι → ZMod Q => if A x then (1:ℝ) else 0) =
      fun x => f (fun i => ZMod.castHom hp (ZMod p) (x i)) := by
    funext x
    unfold f
    congr 1
    apply ha
    intro q hq h i
    obtain rfl := mem_singleton.mp hq
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hh]
  exact sieveCost.atom p hp f (fun x => by unfold f; split <;> norm_num)

variable [Fintype ι] [DecidableEq ι]

theorem sieveMean_disjoint {S T : Finset ℕ} (hs : sievePrimes Q S) (ht : sievePrimes Q T)
    (hd : Disjoint S T) {f g : (ι → ZMod Q) → ℝ}
    (hf : sieveDepends S f) (hg : sieveDepends T g) :
    sieveMean (fun x => f x * g x) = sieveMean f * sieveMean g := by
  let : NeZero (∏ p ∈ S, p) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) hs.dvd⟩
  let : NeZero (∏ p ∈ T, p) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne Q) ht.dvd⟩
  apply sieveMean_coprime Q _ _ hs.dvd ht.dvd _ f g (hf.reduce hs.dvd) (hg.reduce ht.dvd)
  exact Nat.coprime_prod_left_iff.mpr fun p hp =>
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (hs p hp).1 (ht q hq).1).mpr
        (fun he => disjoint_left.mp hd hp (he.symm ▸ hq))

@[simp] theorem sieveMean_one (ι : Type*) [Fintype ι] [DecidableEq ι] (Q : ℕ) [NeZero Q] :
    sieveMean (fun _ : ι → ZMod Q => 1) = 1 := by
  simp only [sieveMean,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self (by positivity : (Fintype.card (ι → ZMod Q):ℝ) ≠ 0)]

theorem sieveMean_indep (S : Finset α) (B : α → Finset ℕ)
    (hs : ∀ a ∈ S, sievePrimes Q (B a))
    (hd : Set.PairwiseDisjoint (↑S : Set α) B)
    (F : α → (ι → ZMod Q) → ℝ) (hf : ∀ a ∈ S, sieveDepends (B a) (F a)) :
    sieveMean (fun x => ∏ a ∈ S, F a x) = ∏ a ∈ S, sieveMean (F a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hb : sievePrimes Q (S.biUnion B) := by
      intro p hp
      obtain ⟨b, h, hp'⟩ := mem_biUnion.mp hp
      exact hs b (mem_insert_of_mem h) _ hp'
    have hdis : Disjoint (B a) (S.biUnion B) := by
      apply disjoint_left.mpr
      intro p h h'
      obtain ⟨b,hb',hp'⟩ := mem_biUnion.mp h'
      exact disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hb')
        (fun e => ha (e.symm ▸ hb'))) h hp'
    have hprod : sieveDepends (S.biUnion B) (fun x => ∏ b ∈ S, F b x) := by
      intro x y hxy
      exact prod_congr rfl fun b hb' => hf b (mem_insert_of_mem hb') x y
        (fun p hp => hxy p (mem_biUnion.mpr ⟨b,hb',hp⟩))
    simp only [prod_insert ha]
    rw [sieveMean_disjoint (hs a (mem_insert_self _ _)) hb hdis (hf a (mem_insert_self _ _)) hprod,
      ih (fun b h => hs _ (mem_insert_of_mem h))
        (fun _ hi _ hj he => hd (mem_insert_of_mem hi) (mem_insert_of_mem hj) he)
        (fun b h => hf _ (mem_insert_of_mem h))]

end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

/-- The block between two successive square-root cutoffs, truncated at z. -/
noncomputable def atomBlock (S : Finset ℕ) (R z : ℝ) (i : ℕ) : Finset ℕ :=
  S.filter fun p => max z (R ^ ((1/2 : ℝ)^(i+1))) < (p : ℝ) ∧ (p : ℝ) ≤ R ^ ((1/2 : ℝ)^i)

theorem atomBlock_antitone (R : ℝ) (hR : 1 ≤ R) :
    Antitone (fun i : ℕ => R ^ ((1/2 : ℝ)^i)) := by
  intro i j hij
  apply Real.rpow_le_rpow_of_exponent_le hR
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

theorem atomBlock_disjoint (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R) (n : ℕ) :
    (↑(range n) : Set ℕ).PairwiseDisjoint (atomBlock S R z) := by
  have hd (i j : ℕ) (hij : i < j) : Disjoint (atomBlock S R z i) (atomBlock S R z j) := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hl := (max_lt_iff.mp (mem_filter.mp hi).2.1).2
    exact hl.not_ge ((mem_filter.mp hj).2.2.trans (atomBlock_antitone R hR hij))
  intro i _ j _ hij
  exact (lt_or_gt_of_ne hij).elim (hd i j) (fun h => (hd j i h).symm)

theorem atomBlock_partial (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R) (n : ℕ) :
    (range n).biUnion (atomBlock S R z) =
      S.filter (fun p : ℕ => max z (R ^ ((1/2 : ℝ)^n)) < (p : ℝ) ∧ (p : ℝ) ≤ R) := by
  induction n with
  | zero =>
    ext p
    simp only [range_zero, biUnion_empty, notMem_empty, pow_zero, Real.rpow_one,
      mem_filter, max_lt_iff]
    grind
  | succ n ih =>
    have hle : R ^ ((1/2 : ℝ)^(n+1)) ≤ R ^ ((1/2 : ℝ)^n) :=
      atomBlock_antitone R hR (Nat.le_succ n)
    have hu : R ^ ((1/2 : ℝ)^n) ≤ R := by
      simpa using atomBlock_antitone R hR (Nat.zero_le n)
    rw [range_add_one, biUnion_insert, ih]
    ext p
    simp only [mem_union, atomBlock, mem_filter, max_lt_iff]
    constructor
    · rintro (⟨hp, ⟨hz, hl⟩, ht⟩ | ⟨hp, ⟨hz, hl⟩, ht⟩)
      · exact ⟨hp, ⟨hz, hl⟩, ht.trans hu⟩
      · exact ⟨hp, ⟨hz, hle.trans_lt hl⟩, ht⟩
    · rintro ⟨hp, ⟨hz, hl⟩, ht⟩
      rcases le_or_gt (p : ℝ) (R ^ ((1/2 : ℝ)^n)) with h | h
      · exact Or.inl ⟨hp, ⟨hz, hl⟩, h⟩
      · exact Or.inr ⟨hp, ⟨hz, h⟩, ht⟩

theorem atomBlock_union (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R) (n : ℕ)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) :
    (range n).biUnion (atomBlock S R z) =
      S.filter (fun p : ℕ => z < (p : ℝ) ∧ (p : ℝ) ≤ R) := by
  rw [atomBlock_partial S R z hR n, max_eq_left hn]

theorem atomBlock_exists (R z : ℝ) (hR : 1 ≤ R) (hz : 1 < z) :
    ∃ n : ℕ, R ^ ((1/2 : ℝ)^n) ≤ z := by
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hu : Tendsto (fun n : ℕ => R ^ ((1/2 : ℝ)^n)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := R)).rpow ht (Or.inl (zero_lt_one.trans_le hR).ne')
  exact (hu.eventually (gt_mem_nhds hz)).exists.imp fun _ h => le_of_lt h

theorem atomBlock_min (R z : ℝ) (hR : 1 ≤ R) (hz : 1 < z) :
    ∃ n : ℕ, R ^ ((1/2 : ℝ)^n) ≤ z ∧ ∀ i < n, z < R ^ ((1/2 : ℝ)^i) := by
  have h := atomBlock_exists R z hR hz
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => lt_of_not_ge (Nat.find_min h hi)⟩

theorem atomBlock_square (R z : ℝ) (hR : 1 ≤ R) (i : ℕ) :
    R ^ ((1/2 : ℝ)^i) ≤ (max z (R ^ ((1/2 : ℝ)^(i+1))))^2 := by
  have h₀ : 0 ≤ R := zero_le_one.trans hR
  calc
    _ = (R ^ ((1/2 : ℝ)^(i+1)))^2 := by
      rw [← Real.rpow_mul_natCast h₀, pow_succ]
      congr 1
      push_cast
      ring
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg h₀ _) (le_max_right _ _) _

theorem atomBlock_bounds (S : Finset ℕ) (R z : ℝ) (hR : 1 ≤ R) (i p : ℕ)
    (hp : p ∈ atomBlock S R z i) :
    p ∈ S ∧ max z (R ^ ((1/2 : ℝ)^(i+1))) < (p : ℝ) ∧
      (p : ℝ) ≤ (max z (R ^ ((1/2 : ℝ)^(i+1))))^2 := by
  obtain ⟨hs, hl, hu⟩ := mem_filter.mp hp
  exact ⟨hs, hl, hu.trans (atomBlock_square R z hR i)⟩

end BilateralAnchor
