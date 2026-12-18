import Mathlib
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Basics
import Conjectures.Cuts.Refuteabd7a02be1d77ea776751db7.Estimates

/-! ## PrimePool -/
section
/-! Two disjoint ordered prime samples, with a uniform size bound at every positive scale. -/

open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

lemma pool_split (S : Finset ℕ) :
    ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ A.card = S.card / 2 ∧ B.card = S.card / 2 ∧
      (∀ p ∈ A, ∀ q ∈ B, p < q) := by
  let k := S.card / 2
  have hk : 2*k ≤ S.card := by unfold k; omega
  let e := S.orderEmbOfFin rfl
  let L : Fin k → Fin S.card := fun i => ⟨i.val, by omega⟩
  let R : Fin k → Fin S.card := fun i => ⟨i.val+k, by omega⟩
  have hL : Function.Injective L := by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin S.card => x.val) hij)
  have hR : Function.Injective R := by
    intro i j hij
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hij))
  let A := univ.image (e ∘ L)
  let B := univ.image (e ∘ R)
  refine ⟨A,B,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact S.orderEmbOfFin_mem rfl (L i)
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact S.orderEmbOfFin_mem rfl (R i)
  · rw [show A = _ from rfl, card_image_of_injective _ (e.injective.comp hL),
      card_univ, Fintype.card_fin]
  · rw [show B = _ from rfl, card_image_of_injective _ (e.injective.comp hR),
      card_univ, Fintype.card_fin]
  · intro p hp q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact e.strictMono (show L i < R j from
      Fin.lt_def.mpr (show i.val < j.val+k by omega))

lemma pool_count_all {n : ℕ} (hn : 1 ≤ n) :
    topX n ≤ 64*n*((topX n).primesLE.card) := by
  have ht : 4 ≤ topX n := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
  have hlog : 0 < Real.log (topX n) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < topX n))
  have hcount := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge_of_four_le ht)
  have htop : Real.log (topX n) = ((64*n:ℕ):ℝ) * Real.log 2 := by
    unfold topX
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  rw [htop, ← mul_assoc] at hcount
  have hc := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp hcount
  rw [Nat.primesLE_card_eq_primeCounting, mul_comm]
  exact_mod_cast hc

lemma pool_low {n : ℕ} (hn : 1 ≤ n) : 256*n ≤ lowX n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc
      _ ≤ 2*(256*n) := by omega
      _ ≤ 2*lowX n := Nat.mul_le_mul_left _ ih
      _ = 2^(32*n+1) := by rw [mul_comm]; exact (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma pool_top_low (n : ℕ) : topX n = lowX n * lowX n := by
  unfold topX lowX
  rw [← pow_add]
  congr 1
  omega

lemma pool_count_trim {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset ℕ, (∀ p ∈ S, lowX n < p ∧ p < topX n ∧ Nat.Prime p) ∧
      topX n ≤ 256*n*(S.card / 2) := by
  let T := insert (topX n) (range (lowX n + 1))
  let S := (topX n).primesLE \ T
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hhi,hprime⟩ := Nat.mem_primesLE.mp hs
    simp only [T, mem_insert, mem_range, not_or] at ht
    exact ⟨by omega, by omega, hprime⟩
  · have hT : T.card ≤ lowX n + 2 := by
      simpa [T] using card_insert_le (topX n) (range (lowX n + 1))
    have hC : (topX n).primesLE.card ≤ 2*(S.card/2)+(lowX n+3) := by
      have hs : (topX n).primesLE.card ≤ S.card + T.card := card_le_card_sdiff_add_card
      omega
    have hL := pool_low hn
    have he : 128*n*(lowX n+3) ≤ topX n := by
      calc
        _ ≤ 128*n*(2*lowX n) := Nat.mul_le_mul_left _ (by omega)
        _ = 256*n*lowX n := by ring
        _ ≤ lowX n * lowX n := Nat.mul_le_mul_right _ hL
        _ = topX n := (pool_top_low n).symm
    have hm := (pool_count_all hn).trans (Nat.mul_le_mul_left _ hC)
    linarith

theorem prime_pools_explicit {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B : Finset ℕ, Pool n 256 A ∧ Pool n 256 B ∧
      (∀ p ∈ A, ∀ q ∈ B, p < q) := by
  obtain ⟨S,hs,hm⟩ := pool_count_trim hn
  obtain ⟨A,B,ha,hb,hac,hbc,hab⟩ := pool_split S
  have pool : ∀ C : Finset ℕ, C ⊆ S → C.card = S.card / 2 → Pool n 256 C := by
    intro C hc hcard
    exact ⟨fun p hp => (hs p (hc hp)).1,
      fun p hp => (hs p (hc hp)).2.1, fun p hp => (hs p (hc hp)).2.2, hcard.symm ▸ hm⟩
  exact ⟨A,B,pool A ha hac,pool B hb hbc,hab⟩

theorem prime_pools : ∃ d : ℕ, 1 ≤ d ∧ ∀ᶠ n : ℕ in atTop,
    ∃ A B : Finset ℕ, Pool n d A ∧ Pool n d B ∧ (∀ p ∈ A, ∀ q ∈ B, p < q) :=
  ⟨256, by decide, (eventually_ge_atTop 1).mono fun _ hn => prime_pools_explicit hn⟩


end GN01BoundedBend
end
end

/-! ## PrimeTrim -/
section
/-! Removing the upper tail of the mass while retaining at least half a pool. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem growth_mono_c {C D : ℕ} (hc : 1 ≤ C) (h : C ≤ D) (j : ℕ) :
    growth C j ≤ growth D j := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hc.trans h
  calc
    growth C j ≤ ((D:ℝ) * (j+1))^(C*j) :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr h) (by positivity)) _
    _ ≤ growth D j := pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le hd (by simp)) (Nat.mul_le_mul_right j h)

def boundCast (C : ℕ) : ℕ := 2 * (C*2)^C

lemma boundCast_eq (C : ℕ) : (boundCast C : ℝ) = 2 * growth C 1 := by
  norm_num [boundCast, growth]

lemma boundCast_pos {C : ℕ} (hC : 1 ≤ C) : 1 ≤ boundCast C := by
  unfold boundCast
  have hc : 0 < C := hC
  exact Nat.succ_le_of_lt (by positivity)

namespace Trim

lemma one_kernel {n : ℕ} {A : Finset ℕ} {right : Bool}
    (x : Vec (Universe n) 1) :
    sepK (sepMask n) (weights n right A) (fun _ => True) 1 x =
      𝔼 p : ↥A, values n right p.val (x 0) := by
  by_cases hs : Sep x
  · simp [sepK, sepMask, hs, ind, fullK, weights]
  · have hn : ¬ Regular (x 0) := by
      intro hr
      apply hs
      refine ⟨?_, fun a b hab => (hab (Subsingleton.elim a b)).elim⟩
      intro i
      simpa only [Subsingleton.elim i (0 : Fin 1)] using hr
    simp [sepK, sepMask, hs, ind, values, ok, hn]

lemma mass_eq {n : ℕ} {A : Finset ℕ} {right : Bool} :
    (𝔼 p : ↥A, mass (values n right p.val)) =
      mass (sepK (sepMask n) (weights n right A) (fun _ => True) 1) := by
  let e : Vec (Universe n) 1 ≃ Universe n :=
    ⟨fun x => x 0, fun u _ => u,
      fun x => funext fun i => congrArg x (Subsingleton.elim (0 : Fin 1) i), fun _ => rfl⟩
  unfold mass
  rw [expect_comm]
  exact (Fintype.expect_equiv e _ _ (fun x => one_kernel x)).symm

lemma mean_le {n C : ℕ} {A : Finset ℕ} {right : Bool} (hn : 1 ≤ n)
    (hm : sq (sepK (sepMask n) (weights n right A) (fun _ => True) 1) ≤ growth C 1)
    (hC : 1 ≤ C) :
    (𝔼 p : ↥A, mass (values n right p.val)) ≤ growth C 1 := by
  let _ : NeZero (width n) := ⟨(width_pos hn).ne'⟩
  let f := sepK (sepMask n) (weights n right A) (fun _ => True) 1
  have hh : (mass f)^2 ≤ sq f := by
    simpa only [mass, sq, one_pow, mul_one, Fintype.expect_const] using
      expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1:ℝ))
  rw [mass_eq]
  change mass f ≤ growth C 1
  have h1 := growth_one hC 1
  nlinarith [hh.trans hm, sq_nonneg (mass f - 1)]

lemma keep_half {A : Finset ℕ} (hne : A.Nonempty) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) {g : ℝ} (hg : 0 < g)
    (hm : (𝔼 p : ↥A, f p.val) ≤ g) :
    A.card ≤ 2 * (A.filter fun p => f p ≤ 2*g).card := by
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, div_le_iff₀ hpos] at hm
  have hs : (∑ p ∈ A, f p) ≤ g * A.card := (sum_attach A f).symm.le.trans hm
  have hk (p : ℕ) (_ : p ∈ A) : 2*g ≤ f p + (if f p ≤ 2*g then 1 else 0) * (2*g) := by
    split
    · rw [one_mul]
      exact le_add_of_nonneg_left (hf p)
    · rename_i h
      rw [zero_mul, add_zero]
      exact (not_le.mp h).le
  have hsum := sum_le_sum hk
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_mul, sum_boole] at hsum
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ hg
  linarith

end Trim

theorem prime_trim {n d C : ℕ} {A : Finset ℕ} {right : Bool} (hA : Pool n d A)
    (hn : 1 ≤ n)
    (hm : sq (sepK (sepMask n) (weights n right A) (fun _ => True) 1) ≤ growth C 1)
    (hC : 1 ≤ C) :
    ∃ B : Finset ℕ, B ⊆ A ∧ Pool n (2*d) B ∧
      ∀ p : ↥B, mass (weights n right B p) ≤ (boundCast C:ℝ) := by
  let f : ℕ → ℝ := fun p => mass (values n right p)
  let B := A.filter (fun p => f p ≤ 2 * growth C 1)
  have hsub : B ⊆ A := filter_subset _ _
  have hf (p : ℕ) : 0 ≤ f p :=
    expect_nonneg fun _ _ => mul_nonneg (sizeK_pos hn).le (ind_nonneg _)
  have hhalf : A.card ≤ 2 * B.card := Trim.keep_half hA.nonempty f hf
    (lt_of_lt_of_le zero_lt_one (growth_one hC 1)) (Trim.mean_le hn hm hC)
  refine ⟨B, hsub, ⟨fun p hp => hA.lo p (hsub hp), fun p hp => hA.hi p (hsub hp),
    fun p hp => hA.prime p (hsub hp), ?_⟩, ?_⟩
  · calc
      topX n ≤ d*n*A.card := hA.many
      _ ≤ d*n*(2*B.card) := Nat.mul_le_mul_left _ hhalf
      _ = 2*d*n*B.card := by ring
  · intro p
    rw [boundCast_eq]
    exact (mem_filter.mp p.property).2


end GN01BoundedBend
end
end

/-! ## CollisionBase -/
section
/-! A geometric encoding of labels with prescribed close coordinates. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend.Collision

variable {j H : ℕ} {x y : Lab H}

lemma coords_inj {i k : Fin 3} (hne : i ≠ k) (ha : dx x i = dx y i)
    (hb : dx x k = dx y k) (hc : x.2.2 = y.2.2) : x = y := by
  have hcv := congrArg Fin.val hc
  refine Prod.ext ?_ (Prod.ext ?_ hc) <;> apply Fin.ext <;>
    fin_cases i <;> fin_cases k <;> simp [dx] at ha hb hne <;> omega

lemma dx_inj (h : ∀ i, dx x i = dx y i) : x = y := by
  apply coords_inj (i := 0) (k := 1) (by decide) (h 0) (h 1)
  have ha := h 0
  have hb := h 1
  have hc := h 2
  simp [dx] at ha hb hc
  apply Fin.ext
  omega

/-- Two different rows together with the signed bend determine the label. -/
lemma pair_bound (S : Finset (Lab H)) (P : Finset (ℤ × ℤ))
    (h : ∀ x ∈ S, ∃ i k, i ≠ k ∧ (dx x i, dx x k) ∈ P) :
    S.card ≤ 81 * P.card := by
  let cells := fun q : Fin 3 × Fin 3 =>
    S.filter (fun x => q.1 ≠ q.2 ∧ (dx x q.1, dx x q.2) ∈ P)
  have sub : S ⊆ univ.biUnion cells := by
    intro x hx
    obtain ⟨i,k,hik,hm⟩ := h x hx
    exact mem_biUnion.mpr ⟨(i,k), mem_univ _, mem_filter.mpr ⟨hx, hik, hm⟩⟩
  have b : ∀ q ∈ univ, (cells q).card ≤ P.card * 9 := by
    rintro ⟨i,k⟩ _
    let f := fun x : Lab H => ((dx x i, dx x k), x.2.2)
    have hmap : Set.MapsTo f ↑(cells (i,k)) ↑(P ×ˢ (univ : Finset (Fin 9))) := by
      intro x hx
      exact mem_product.mpr ⟨(mem_filter.mp hx).2.2, mem_univ _⟩
    have hinj : Set.InjOn f ↑(cells (i,k)) := by
      intro x hx y _ he
      simp only [f, Prod.mk.injEq] at he
      exact coords_inj (mem_filter.mp hx).2.1 he.1.1 he.1.2 he.2
    simpa using card_le_card_of_injOn f hmap hinj
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul univ cells _ b).trans ?_)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

def box (H : ℕ) : Finset ℤ := Icc 1 H

lemma box_card : (box H).card = H := by
  rw [box, Int.card_Icc]
  omega

lemma box_mem (h : Legal x) (i : Fin 3) : dx x i ∈ box H := by
  have := h i
  exact mem_Icc.mpr ⟨by omega, this.2⟩

def close (x y : Lab H) : Prop :=
  ∃ i k, |dx x i - dx y k| ≤ 20

/-- All integer coordinates within 20 of some exposed position. -/
def nearby (u : Fin j → Lab H) : Finset ℤ :=
  (univ : Finset (Fin j × Fin 3)).biUnion fun p =>
    Icc (dx (u p.1) p.2 - 20) (dx (u p.1) p.2 + 20)

lemma nearby_card (u : Fin j → Lab H) : (nearby u).card ≤ j * 123 := by
  unfold nearby
  refine (card_biUnion_le_card_mul _ _ 41 ?_).trans ?_
  · intro p _
    rw [Int.card_Icc]
    omega
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    omega

lemma mem_nearby {u : Fin j → Lab H} {z : ℤ} {a : Fin j} {k : Fin 3}
    (h : |z - dx (u a) k| ≤ 20) : z ∈ nearby u := by
  rw [abs_le] at h
  apply mem_biUnion.mpr
  exact ⟨(a,k), mem_univ _, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩

def hits (u : Fin j → Lab H) (x : Lab H) : Finset (Fin 3) :=
  univ.filter fun i => dx x i ∈ nearby u

def cost (u : Fin j → Lab H) (x : Lab H) : ℕ := 2 - (hits u x).card

lemma cost_le (u : Fin j → Lab H) (x : Lab H) : cost u x ≤ 2 :=
  Nat.sub_le _ _

lemma cost_close {u : Fin j → Lab H} {a : Fin j} (h : close x (u a)) :
    cost u x ≤ 1 := by
  obtain ⟨i,k,hik⟩ := h
  have hp : 0 < (hits u x).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, mem_nearby hik⟩⟩
  unfold cost
  omega

def choices (u : Fin j → Lab H) (c : ℕ) : Finset (Lab H) :=
  univ.filter fun x => Regular x ∧ cost u x = c

lemma choices_zero (u : Fin j → Lab H) : (choices u 0).card ≤ 81 * (j*123)^2 := by
  have h : ∀ x ∈ choices u 0, ∃ i k, i ≠ k ∧ (dx x i, dx x k) ∈ nearby u ×ˢ nearby u := by
    intro x hx
    have hc := (mem_filter.mp hx).2.2
    unfold cost at hc
    obtain ⟨i, hi, k, hk, hik⟩ := one_lt_card.mp (show 1 < (hits u x).card by omega)
    exact ⟨i, k, hik, mem_product.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp hk).2⟩⟩
  refine (pair_bound _ _ h).trans ?_
  rw [card_product, ← pow_two]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (nearby_card u) _)

lemma choices_one (u : Fin j → Lab H) : (choices u 1).card ≤ 81 * (j*123) * H := by
  have h : ∀ x ∈ choices u 1, ∃ i k, i ≠ k ∧ (dx x i, dx x k) ∈ nearby u ×ˢ box H := by
    intro x hx
    obtain ⟨hreg,hc⟩ := (mem_filter.mp hx).2
    unfold cost at hc
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (hits u x).card by omega)
    obtain ⟨k, _, hk⟩ := exists_mem_ne (s := univ) (by simp : 1 < #(univ : Finset (Fin 3))) i
    exact ⟨i, k, hk.symm, mem_product.mpr ⟨(mem_filter.mp hi).2, box_mem hreg.1 k⟩⟩
  refine (pair_bound _ _ h).trans ?_
  rw [card_product, box_card, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (nearby_card u))

lemma choices_two (u : Fin j → Lab H) : (choices u 2).card ≤ 9 * H^2 := by
  refine (card_le_card (subset_univ _)).trans ?_
  simp only [card_univ, Lab, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

def stepBound (j : ℕ) : ℕ := 81 * (j*123)^2 + 81 * (j*123) + 9

lemma choices_card (u : Fin j → Lab H) (c : ℕ) (hc : c ≤ 2) :
    (choices u c).card ≤ stepBound j * H^c := by
  unfold stepBound
  interval_cases c
  · simpa only [pow_zero, mul_one] using
      (choices_zero u).trans (show 81 * (j*123)^2 ≤ 81 * (j*123)^2 + 81 * (j*123) + 9 by omega)
  · rw [pow_one]
    exact (choices_one u).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (choices_two u).trans (Nat.mul_le_mul_right _ (by omega))

/-- Count free coordinates, exposing the labels from right to left. -/
def degrees : {n : ℕ} → (Fin n → Lab H) → ℕ
  | 0, _ => 0
  | _+1, u => degrees (Fin.tail u) + cost (Fin.tail u) (u 0)

def batch (j H d : ℕ) : Finset (Fin j → Lab H) :=
  univ.filter fun u => (∀ i, Regular (u i)) ∧ degrees u ≤ d

def countBound : ℕ → ℕ
  | 0 => 1
  | n+1 => 3 * (countBound n * stepBound n)

theorem batch_card (j H : ℕ) (hH : 1 ≤ H) (d : ℕ) :
    (batch j H d).card ≤ countBound j * H^d := by
  induction j generalizing d with
  | zero =>
    refine (card_le_card (subset_univ _)).trans ?_
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, countBound, one_mul]
    exact Nat.one_le_pow d H hH
  | succ j ih =>
    let costs := (range 3).filter (· ≤ d)
    let extn := fun (c : ℕ) (u : Fin j → Lab H) =>
      (choices u c).image (fun x => Fin.cons (α := fun _ => Lab H) x u)
    let family := fun c => (batch j H (d-c)).biUnion (extn c)
    have sub : batch (j+1) H d ⊆ costs.biUnion family := by
      intro u hu
      obtain ⟨hr,hd⟩ := (mem_filter.mp hu).2
      rw [degrees] at hd
      let c := cost (Fin.tail u) (u 0)
      have lc : c ≤ 2 := cost_le _ _
      refine mem_biUnion.mpr ⟨c, mem_filter.mpr ⟨mem_range.mpr (by omega), by
        unfold c; omega⟩, ?_⟩
      refine mem_biUnion.mpr ⟨Fin.tail u, mem_filter.mpr ⟨mem_univ _, fun i => hr i.succ, ?_⟩, ?_⟩
      · unfold c
        omega
      · exact mem_image.mpr ⟨u 0, mem_filter.mpr ⟨mem_univ _, hr 0, rfl⟩, Fin.cons_self_tail u⟩
    have hb : ∀ c ∈ costs, (family c).card ≤ countBound j * stepBound j * H^d := by
      intro c hc
      obtain ⟨hcr, hcd⟩ := mem_filter.mp hc
      have lc : c ≤ 2 := by have := mem_range.mp hcr; omega
      have he : ∀ u ∈ batch j H (d-c), (extn c u).card ≤ stepBound j * H^c :=
        fun u _ => card_image_le.trans (choices_card _ _ lc)
      calc
        (family c).card ≤ (batch j H (d-c)).card * (stepBound j * H^c) :=
          card_biUnion_le_card_mul _ _ _ he
        _ ≤ (countBound j * H^(d-c)) * (stepBound j * H^c) :=
          Nat.mul_le_mul_right _ (ih _)
        _ = countBound j * stepBound j * H^d := by
          rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hcd]
    have hsize : costs.card ≤ 3 := (card_filter_le _ _).trans_eq (card_range 3)
    calc
      (batch (j+1) H d).card ≤ costs.card * (countBound j * stepBound j * H^d) :=
        (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hb)
      _ ≤ 3 * (countBound j * stepBound j * H^d) := Nat.mul_le_mul_right _ hsize
      _ = countBound (j+1) * H^d := by rw [countBound, mul_assoc 3]

end GN01BoundedBend.Collision
end
end

/-! ## CollisionOrder -/
section
/-! Counting new shifts and extracting one strict saving from a colliding pair. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend.Collision

variable {j H : ℕ} {x y : Lab H} {u : Fin j → Lab H}

lemma mem_shifts {right : Bool} {z : ℤ} :
    z ∈ shifts right u ↔ z = 0 ∨ ∃ a i, shift right (u a) i = z := by
  simp [shifts]

lemma shift_mem (right : Bool) (u : Fin j → Lab H) (a : Fin j) (i : Fin 3) :
    shift right (u a) i ∈ shifts right u :=
  mem_shifts.mpr (.inr ⟨a,i,rfl⟩)

lemma shift_close {right : Bool} {i k : Fin 3}
    (h : shift right x i = shift right y k) : |dx x i - dx y k| ≤ 20 := by
  rw [abs_le]
  cases right <;> simp only [shift, t, Bool.false_eq_true, ↓reduceIte] at h <;> omega

lemma nonzero (hx : Regular x) (right : Bool) (i : Fin 3) :
    shift right x i ≠ 0 := by
  have := hx.2.1 i
  cases right <;> simp only [shift, t, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma inj (hx : Regular x) (right : Bool) : Function.Injective (shift right x) := by
  intro i k h
  by_contra hne
  exact (not_le.mpr (hx.2.2 i k hne)) (shift_close h)

lemma old_subset (right : Bool) (u : Fin (j+1) → Lab H) :
    shifts right (Fin.tail u) ⊆ shifts right u := by
  intro z hz
  rw [mem_shifts] at hz ⊢
  rcases hz with h | ⟨a,i,h⟩
  · exact .inl h
  · exact .inr ⟨a.succ, i, h⟩

lemma growth {u : Fin (j+1) → Lab H} (right : Bool) (hr : Regular (u 0)) :
    (shifts right (Fin.tail u)).card + (3 - (hits (Fin.tail u) (u 0)).card) ≤
      (shifts right u).card := by
  let D := univ \ hits (Fin.tail u) (u 0)
  let New := D.image (shift right (u 0))
  have hcard : New.card = 3 - (hits (Fin.tail u) (u 0)).card := by
    unfold New
    rw [card_image_of_injective _ (inj hr right)]
    have ht : D.card + (hits (Fin.tail u) (u 0)).card = 3 :=
      (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    omega
  have hdis : Disjoint (shifts right (Fin.tail u)) New := by
    rw [disjoint_left]
    intro z hz hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    rcases mem_shifts.mp hz with h | ⟨a,k,h⟩
    · exact nonzero hr _ _ h
    · exact (mem_sdiff.mp hi).2 (mem_filter.mpr
        ⟨mem_univ _, mem_nearby (shift_close h.symm)⟩)
  have hsub : New ⊆ shifts right u := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact shift_mem right u 0 i
  rw [← hcard, ← card_union_of_disjoint hdis]
  exact card_le_card (union_subset (old_subset _ _) hsub)

/-- A row of a label cannot repeat on both sides of an older regular label
without repeating in exactly the same position. -/
lemma same_row {i k l : Fin 3} (hy : Regular y)
    (hl : shift false x i = shift false y k)
    (hr : shift true x i = shift true y l) : dx x i = dx y i := by
  simp only [shift, t, Bool.false_eq_true, ↓reduceIte] at hl hr
  have hkl : k = l := by
    by_contra hne
    have hfar := hy.2.2 k l hne
    exact (not_le.mpr hfar) (abs_le.mpr (by omega))
  subst l
  have hik : i = k := Fin.ext (by omega)
  subst k
  exact hl

lemma repeats {u : Fin 2 → Lab H} (hr : Regular (u 0)) {right : Bool}
    (hc : (shifts right u).card ≤ (shifts right (Fin.tail u)).card) (i : Fin 3) :
    ∃ k, shift right (u 0) i = shift right (u 1) k := by
  have h := shift_mem right u 0 i
  rw [← eq_of_subset_of_card_le (old_subset _ _) hc] at h
  rcases mem_shifts.mp h with hzero | ⟨a,k,he⟩
  · exact (nonzero hr _ _ hzero).elim
  · rw [Subsingleton.elim a 0] at he
    exact ⟨k, he.symm⟩

lemma strict_tot {u : Fin 2 → Lab H} (hr : ∀ a, Regular (u a))
    (hh : Function.Injective u) :
    (shifts false (Fin.tail u)).card + (shifts true (Fin.tail u)).card + 1 ≤
      (shifts false u).card + (shifts true u).card := by
  have hl := card_le_card (old_subset false u)
  have hk := card_le_card (old_subset true u)
  by_contra h
  have he : u 0 = u 1 := by
    apply dx_inj
    intro i
    obtain ⟨k,hk'⟩ := repeats (hr 0) (right := false) (by omega) i
    obtain ⟨l,hl'⟩ := repeats (hr 0) (right := true) (by omega) i
    exact same_row (hr 1) hk' hl'
  exact (by decide : (0 : Fin 2) ≠ 1) (hh he)

/-- For a one-sided estimate, the normalizing factor supplies three units
of the exponent per label. For the joint estimate count both lists. -/
def score (right both : Bool) (u : Fin j → Lab H) : ℕ :=
  (shifts right u).card + if both then (shifts (!right) u).card else 3*j + 1

lemma score_step {u : Fin (j+1) → Lab H} (right both : Bool) (hr : Regular (u 0)) :
    score right both (Fin.tail u) + 3 * cost (Fin.tail u) (u 0) ≤ score right both u := by
  have h1 := growth right hr
  have h2 := growth (!right) hr
  cases both <;> simp only [score, cost, Bool.false_eq_true, ↓reduceIte] <;> omega

lemma score_base (right both : Bool) (hr : ∀ a, Regular (u a)) :
    3 * degrees u + 2 ≤ score right both u := by
  induction j with
  | zero =>
    have hh : ∀ r, 1 ≤ (shifts r u).card := fun r =>
      card_pos.mpr ⟨0, mem_shifts.mpr (.inl rfl)⟩
    have h1 := hh right
    have h2 := hh (!right)
    cases both <;> simp only [degrees, score, Bool.false_eq_true, ↓reduceIte] <;> omega
  | succ j ih =>
    have h0 := ih (u := Fin.tail u) (fun a => hr a.succ)
    have h1 := score_step right both (hr 0)
    rw [degrees]
    omega

lemma score_pair {u : Fin 2 → Lab H} (right both : Bool)
    (hr : ∀ a, Regular (u a)) (hi : both = true → Function.Injective u)
    (hc : close (u 0) (u 1)) :
    3 * degrees u + 3 ≤ score right both u := by
  have h0 := score_base right both (u := Fin.tail u) (fun a => hr a.succ)
  have h1 := growth false (hr 0)
  have h2 := growth true (hr 0)
  have hs : cost (Fin.tail u) (u 0) ≤ 1 := cost_close (u := Fin.tail u) (a := 0) hc
  rw [degrees]
  cases both with
  | false =>
    cases right <;> simp only [score, cost, Bool.false_eq_true, ↓reduceIte] at h0 hs ⊢ <;> omega
  | true =>
    have ht := strict_tot hr (hi rfl)
    cases right <;> simp only [score, cost, Bool.not_false, Bool.not_true, ↓reduceIte] at h0 hs ⊢ <;>
      omega

lemma score_ordered {u : Fin (j+2) → Lab H} (right both : Bool)
    (hr : ∀ a, Regular (u a)) (hi : both = true → Function.Injective u)
    (hc : close (u ⟨j,by omega⟩) (u ⟨j+1,by omega⟩)) :
    3 * degrees u + 3 ≤ score right both u := by
  induction j with
  | zero => exact score_pair right both hr hi hc
  | succ j ih =>
    have hti : both = true → Function.Injective (Fin.tail u) :=
      fun he _ _ h => Fin.succ_injective _ (hi he h)
    have h0 := ih (u := Fin.tail u) (fun a => hr a.succ) hti hc
    have h1 := score_step right both (hr 0)
    rw [degrees]
    omega

lemma perm_two {α : Type} [DecidableEq α] {a b i k : α} (hab : a ≠ b) (hik : i ≠ k) :
    ∃ σ : Equiv.Perm α, σ i = a ∧ σ k = b := by
  let τ := Equiv.swap i a
  have h1 : τ i = a := Equiv.swap_apply_left _ _
  have h2 : a ≠ τ k := h1 ▸ (τ.injective.ne hik)
  refine ⟨Equiv.swap (τ k) b * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne h2 hab]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma perm_shifts (right : Bool) (u : Fin j → Lab H) (σ : Equiv.Perm (Fin j)) :
    shifts right (u ∘ σ) = shifts right u := by
  ext z
  simp only [mem_shifts, Function.comp_apply]
  constructor
  · rintro (h | ⟨i,k,h⟩)
    · exact .inl h
    · exact .inr ⟨σ i,k,h⟩
  · rintro (h | ⟨i,k,h⟩)
    · exact .inl h
    · exact .inr ⟨σ.symm i, k, by simpa using h⟩

/-- Place a conflicting pair in the last two slots. Those two labels
are processed before any others. -/
theorem reorder (right both : Bool)
    (hr : ∀ a, Regular (u a)) (hi : both = true → Function.Injective u)
    (hn : ¬Sep u) :
    ∃ σ : Equiv.Perm (Fin j), 3 * degrees (u ∘ σ) + 3 ≤ score right both u := by
  have hbad : ¬∀ a b, a ≠ b → ∀ i k, 20 < |dx (u a) i - dx (u b) k| :=
    fun h => hn ⟨hr,h⟩
  push Not at hbad
  obtain ⟨a,b,hab,i,k,hik⟩ := hbad
  cases j with
  | zero => exact Fin.elim0 a
  | succ j =>
    cases j with
    | zero => exact (hab (Fin.ext (by omega))).elim
    | succ j =>
      obtain ⟨σ,ha,hb⟩ := perm_two (i := (⟨j,by omega⟩ : Fin (j+2)))
        (k := ⟨j+1,by omega⟩) hab (by intro h; have he := congrArg Fin.val h; dsimp at he; omega)
      refine ⟨σ, ?_⟩
      have ht : both = true → Function.Injective (u ∘ σ) :=
        fun he => (hi he).comp σ.injective
      have hc : close ((u ∘ σ) ⟨j,by omega⟩) ((u ∘ σ) ⟨j+1,by omega⟩) := by
        simp only [Function.comp_apply, ha, hb]
        exact ⟨i,k,hik⟩
      have ho := score_ordered (u := u ∘ σ) right both (fun a => hr (σ a)) ht hc
      simpa only [score, perm_shifts] using ho

end GN01BoundedBend.Collision
end
end

/-! ## CollisionBounds -/
section
/-! The two cardinality estimates for exceptional tuples. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend
namespace Collision

theorem power_bound {H K d N m : ℕ} (hH : 1 ≤ H) (hm : m ≤ K * H^d)
    (hd : 3*d+1 ≤ N) : m^3 * H ≤ K^3 * H^N := by
  calc
    m^3 * H ≤ (K * H^d)^3 * H := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
    _ = K^3 * H^(3*d+1) := by
      rw [mul_pow, ← pow_mul, mul_comm d 3, pow_succ H, mul_assoc]
    _ ≤ K^3 * H^N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hH hd)

theorem bound {H j N : ℕ} (hH : 1 ≤ H) (right both : Bool) (T : Finset (Fin j → Lab H))
    (h : ∀ u ∈ T, (∀ a, Regular (u a)) ∧ (both = true → Function.Injective u) ∧
      ¬Sep u ∧ score right both u ≤ N+2) :
    T.card^3 * H ≤ (j.factorial * countBound j)^3 * H^N := by
  rcases T.eq_empty_or_nonempty with he | ⟨u₀,hu₀⟩
  · simp [he]
  let d := (N-1)/3
  have hd : 3*d+1 ≤ N := by
    obtain ⟨hr,hi,hn,hs⟩ := h _ hu₀
    obtain ⟨_,he⟩ := reorder right both hr hi hn
    unfold d
    omega
  let family := fun σ : Equiv.Perm (Fin j) =>
    (batch j H d).image (fun v => v ∘ σ.symm)
  have sub : T ⊆ univ.biUnion family := by
    intro u hu
    obtain ⟨hr,hi,hn,hs⟩ := h _ hu
    obtain ⟨σ,he⟩ := reorder right both hr hi hn
    refine mem_biUnion.mpr ⟨σ, mem_univ _, mem_image.mpr ⟨u ∘ σ, ?_, ?_⟩⟩
    · refine mem_filter.mpr ⟨mem_univ _, (fun a => hr (σ a)), ?_⟩
      unfold d
      omega
    · funext a
      simp
  have hb : ∀ σ ∈ univ, (family σ).card ≤ countBound j * H^d :=
    fun _ _ => card_image_le.trans (batch_card j H hH d)
  have hsize := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ hb)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, ← mul_assoc] at hsize
  exact power_bound hH hsize hd

end Collision

theorem bad_card (j : ℕ) : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ r s : ℕ,
    (((univ : Finset (Fin j → Lab H)).filter fun u =>
      (∀ i, Regular (u i)) ∧ Function.Injective u ∧ ¬Sep u ∧
      (shifts false u).card = r+1 ∧ (shifts true u).card = s+1).card)^3 * H ≤ C * H^(r+s) := by
  refine ⟨(j.factorial * Collision.countBound j)^3, ?_⟩
  intro H hH r s
  apply Collision.bound hH false true
  intro u hu
  obtain ⟨hr,hi,hn,hl,hk⟩ := (mem_filter.mp hu).2
  refine ⟨hr, fun _ => hi, hn, ?_⟩
  simp only [Collision.score, Bool.not_false, ↓reduceIte, hl, hk]
  omega

theorem one_bad_card (j : ℕ) : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ (r : ℕ) (right : Bool),
    (((univ : Finset (Fin j → Lab H)).filter fun u =>
      (∀ i, Regular (u i)) ∧ ¬Sep u ∧
      (shifts right u).card = r+1).card)^3 * H ≤ C * H^(r+3*j) := by
  refine ⟨(j.factorial * Collision.countBound j)^3, ?_⟩
  intro H hH r right
  apply Collision.bound hH right false
  intro u hu
  obtain ⟨hr,hn,hl⟩ := (mem_filter.mp hu).2
  refine ⟨hr, by simp, hn, ?_⟩
  simp only [Collision.score, Bool.false_eq_true, ↓reduceIte, hl]
  omega

end GN01BoundedBend
end
end

/-! ## Collision -/
section
/-! Legal labels excluded by the internal spacing conditions. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend
namespace Collision

variable {H : ℕ} {x : Lab H} {u : Fin 1 → Lab H}

lemma left_nonzero (h : Legal x) (i : Fin 3) : shift false x i ≠ 0 := by
  have := h i
  simp only [shift, Bool.false_eq_true, ↓reduceIte]
  omega

lemma right_nonzero {i : Fin 3} (h : 6 < dx x i) : shift true x i ≠ 0 := by
  simp only [shift, t, ↓reduceIte]
  omega

lemma at_least_one {right : Bool} {i : Fin 3} (h : shift right (u 0) i ≠ 0) :
    2 ≤ (shifts right u).card := by
  have h0 : 0 ∈ shifts right u := mem_shifts.mpr (.inl rfl)
  exact one_lt_card.mpr ⟨_, shift_mem right u 0 i, _, h0, h⟩

lemma at_least_three {right : Bool} (hn : ∀ i, shift right (u 0) i ≠ 0)
    (hi : Function.Injective (shift right (u 0))) : 4 ≤ (shifts right u).card := by
  have h0 : 0 ∈ shifts right u := mem_shifts.mpr (.inl rfl)
  have hs : univ.image (shift right (u 0)) ⊆ (shifts right u).erase 0 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_erase.mpr ⟨hn i, shift_mem right u 0 i⟩
  have hcard := card_le_card hs
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at hcard
  have := card_erase_add_one h0
  omega

lemma at_most_one {right : Bool} (hn : ∀ i, shift right (u 0) i ≠ 0)
    (hc : (shifts right u).card ≤ 2) (i k : Fin 3) :
    shift right (u 0) i = shift right (u 0) k := by
  have h0 : 0 ∈ shifts right u := mem_shifts.mpr (.inl rfl)
  have he : ((shifts right u).erase 0).card ≤ 1 := by
    have := card_erase_add_one h0
    omega
  have hm : ∀ i, shift right (u 0) i ∈ (shifts right u).erase 0 :=
    fun i => mem_erase.mpr ⟨hn i, shift_mem right u 0 i⟩
  exact card_le_one.mp he _ (hm i) _ (hm k)

lemma distinct_of_opposite {right : Bool} (h : ∀ i k, shift right x i = shift right x k) :
    Function.Injective (shift (!right) x) := by
  intro i k he
  have h' := h i k
  apply Fin.ext
  cases right <;>
    simp only [shift, t, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at he h' <;>
    omega

lemma distinct_of_small_of_large (hs : ∃ i, dx x i ≤ 6) (hb : ∃ i, 64 < dx x i) :
    Function.Injective (shift false x) := by
  have h1 : dx x 0 ≤ 6 ∨ dx x 1 ≤ 6 ∨ dx x 2 ≤ 6 := by
    obtain ⟨i,hi⟩ := hs
    fin_cases i <;> tauto
  have h2 : 64 < dx x 0 ∨ 64 < dx x 1 ∨ 64 < dx x 2 := by
    obtain ⟨i,hi⟩ := hb
    fin_cases i <;> tauto
  have h3 : -4 ≤ dx x 0 + dx x 2 - 2 * dx x 1 ∧ dx x 0 + dx x 2 - 2 * dx x 1 ≤ 4 := by
    simp [dx]
    omega
  have h4 : dx x 0 ≠ dx x 1 ∧ dx x 0 ≠ dx x 2 ∧ dx x 1 ≠ dx x 2 := by omega
  intro i k hik
  simp only [shift, Bool.false_eq_true, ↓reduceIte] at hik
  fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> omega

/-- Beyond the fixed initial box, the two lists contain at least four
nonzero shifts in total, even when some rows repeat. -/
lemma large_total (hl : Legal (u 0)) (hb : ∃ i, 64 < dx (u 0) i) :
    6 ≤ (shifts false u).card + (shifts true u).card := by
  have hnl := left_nonzero hl
  have h1 := at_least_one (u := u) (hnl 0)
  have h2 : 2 ≤ (shifts true u).card := by
    obtain ⟨i,hi⟩ := hb
    exact at_least_one (u := u) (i := i) (right_nonzero (by omega))
  by_cases hnr : ∀ i, 6 < dx (u 0) i
  · have hn : ∀ i, shift true (u 0) i ≠ 0 := fun i => right_nonzero (hnr i)
    by_cases ha : (shifts false u).card ≤ 2
    · have hx := distinct_of_opposite (at_most_one (u := u) hnl ha)
      have := at_least_three (u := u) hn hx
      omega
    by_cases hc : (shifts true u).card ≤ 2
    · have hx := distinct_of_opposite (at_most_one (u := u) hn hc)
      have := at_least_three (u := u) hnl hx
      omega
    omega
  · push Not at hnr
    have := at_least_three (u := u) hnl (distinct_of_small_of_large hnr hb)
    omega

lemma const_card (S : Finset (Lab H))
    (h : ∀ x ∈ S, Legal x ∧ ∀ i, dx x i ≤ 64) :
    S.card ≤ 81 * (64 * 64) := by
  have hp : ∀ x ∈ S, ∃ i k, i ≠ k ∧ (dx x i, dx x k) ∈ box 64 ×ˢ box 64 := by
    intro x hx
    obtain ⟨hl,hb⟩ := h _ hx
    have hm : ∀ i, dx x i ∈ box 64 := fun i =>
      mem_Icc.mpr ⟨by have := hl i; omega, hb i⟩
    refine ⟨0,1,by decide,?_⟩
    rw [mem_product]
    exact ⟨hm 0,hm 1⟩
  simpa only [card_product, box_card] using pair_bound _ _ hp

lemma linear_card (S : Finset (Lab H)) (h : ∀ x ∈ S, Legal x ∧ ¬Regular x) :
    S.card ≤ (81 * 61) * H := by
  let diffs : Finset (ℤ × ℤ) :=
    (box H ×ˢ Icc (-20 : ℤ) 20).image (fun p => (p.1, p.1+p.2))
  let P := (box 20 ×ˢ box H) ∪ diffs
  have hp : ∀ x ∈ S, ∃ i k, i ≠ k ∧ (dx x i, dx x k) ∈ P := by
    intro x hx
    obtain ⟨hl,hr⟩ := h _ hx
    by_cases hs : ∀ i, 20 < dx x i
    · have hn : ¬∀ i k, i ≠ k → 20 < |dx x i - dx x k| := fun hf => hr ⟨hl,hs,hf⟩
      push Not at hn
      obtain ⟨i,k,hik,hd⟩ := hn
      rw [abs_le] at hd
      refine ⟨i,k,hik,mem_union.mpr (.inr ?_)⟩
      exact mem_image.mpr ⟨(dx x i, dx x k - dx x i),
        mem_product.mpr ⟨box_mem hl i, mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩,
        by simp⟩
    · push Not at hs
      obtain ⟨i,hi⟩ := hs
      obtain ⟨k,_,hk⟩ := exists_mem_ne (s := univ) (by simp : 1 < #(univ : Finset (Fin 3))) i
      have hi' : dx x i ∈ box 20 := mem_Icc.mpr ⟨by have := hl i; omega, hi⟩
      exact ⟨i,k,hk.symm,mem_union.mpr (.inl (mem_product.mpr ⟨hi', box_mem hl k⟩))⟩
  have hd : diffs.card ≤ H * 41 := by
    unfold diffs
    refine card_image_le.trans ?_
    rw [card_product, box_card, Int.card_Icc]
    norm_num
  have hP : P.card ≤ 61 * H := by
    have hc := card_union_le (box 20 ×ˢ box H) diffs
    rw [card_product, box_card, box_card] at hc
    unfold P
    omega
  rw [mul_assoc]
  exact (pair_bound _ _ hp).trans (Nat.mul_le_mul_left _ hP)

lemma singleton_bound {r s : ℕ} (hH : 1 ≤ H) (T : Finset (Fin 1 → Lab H))
    (h : ∀ u ∈ T, Legal (u 0) ∧ ¬Regular (u 0) ∧
      (shifts false u).card = r+1 ∧ (shifts true u).card = s+1) :
    T.card^3 * H ≤ (81 * (64 * 64))^3 * H^(r+s) := by
  rcases T.eq_empty_or_nonempty with he | ⟨u₀,hu₀⟩
  · simp [he]
  let S := T.image (fun u => u 0)
  have heq : S.card = T.card := by
    apply card_image_of_injective
    intro u v huv
    funext i
    rw [Subsingleton.elim i 0]
    exact huv
  rw [← heq]
  by_cases hv : 4 ≤ r+s
  · apply power_bound (d := 1) hH _ (by omega)
    rw [pow_one]
    refine (linear_card _ ?_).trans (Nat.mul_le_mul_right H (by decide))
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact ⟨(h _ hu).1, (h _ hu).2.1⟩
  · have hpos : 1 ≤ r+s := by
      obtain ⟨hl,_,hr,_⟩ := h _ hu₀
      have := at_least_one (u := u₀) (left_nonzero hl 0)
      omega
    apply power_bound (d := 0) hH _ (by omega)
    rw [pow_zero, mul_one]
    apply const_card
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,_,hr,hs⟩ := h _ hu
    refine ⟨hl, fun i => ?_⟩
    by_contra! hi
    have := large_total (u := u) hl ⟨i,hi⟩
    omega

end Collision

theorem irregular_card : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ r s : ℕ,
    (((univ : Finset (Fin 1 → Lab H)).filter fun u =>
      Legal (u 0) ∧ ¬Regular (u 0) ∧
      (shifts false u).card = r+1 ∧ (shifts true u).card = s+1).card)^3 * H ≤ C * H^(r+s) := by
  refine ⟨(81 * (64 * 64))^3, ?_⟩
  intro H hH r s
  apply Collision.singleton_bound hH
  exact fun _ hu => (mem_filter.mp hu).2

end GN01BoundedBend
end
end

/-! ## PrimeBadSmall -/
section
/-! A power saving from a strict count of degrees of freedom. -/
open Finset Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace GN01BoundedBend.PrimeBad

def logN (n : ℕ) : ℝ := (Nat.log 4 (width n) : ℝ) + 1

lemma logN_pos (n : ℕ) : 0 < logN n := by unfold logN; positivity

lemma logN_bound {n : ℕ} (hn : 1 ≤ n) :
    logN n ≤ 4 / Real.log 4 * Real.log (64 * (n:ℝ)) := by
  have hp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h0 : (4 : ℝ) ≤ 64 * (n:ℝ) := by exact_mod_cast (by omega : 4 ≤ 64*n)
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 4) h0
  have hw : (4:ℝ) ^ Nat.log 4 (width n) ≤ (64 * (n:ℝ))^3 := by
    exact_mod_cast Nat.pow_log_le_self 4 (width_pos hn).ne'
  have h2 := Real.log_le_log (by positivity) hw
  rw [Real.log_pow, Real.log_pow] at h2
  norm_num at h2
  unfold logN
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith

lemma logN_small (M : ℝ) (hM : 0 ≤ M) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M * logN n ^ k ≤ ε * n := by
  let c : ℝ := 4 / Real.log 4
  have h0 : Tendsto (fun n : ℕ => (64:ℝ) * n) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (64 * (n:ℝ))^k / (64 * (n:ℝ))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) (s := 1)
      (by norm_num)).tendsto_div_nhds_zero.comp h0
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_natCast] using h
  have h2 := h1.const_mul (M * c^k * 64)
  rw [mul_zero] at h2
  filter_upwards [eventually_ge_atTop 1, h2.eventually (ge_mem_nhds he)] with n hn hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  change M * c^k * 64 * (Real.log (64 * (n:ℝ))^k / (64 * (n:ℝ))) ≤ ε at hh
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hh
  calc
    _ ≤ M * (c * Real.log (64 * (n:ℝ)))^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (logN_pos n).le (logN_bound hn) k) hM
    _ ≤ ε * n := by rw [mul_pow]; linarith

lemma width_lower (n : ℕ) : n^3 ≤ width n :=
  Nat.pow_le_pow_left (by omega : n ≤ 64*n) 3

lemma width_tends : Tendsto width atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (width_lower n))
    tendsto_id

lemma extract {m C n N : ℕ} (h : m^3 * width n ≤ C * width n ^ N) :
    m*n ≤ (C+1) * 64^N * n^N := by
  have hc : C ≤ (C+1)^3 :=
    (Nat.le_succ C).trans (Nat.le_self_pow (by decide) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (m*n)^3 = m^3 * n^3 := mul_pow _ _ _
    _ ≤ m^3 * width n := Nat.mul_le_mul_left _ (width_lower n)
    _ ≤ C * width n ^ N := h
    _ ≤ (C+1)^3 * width n ^ N := Nat.mul_le_mul_right _ hc
    _ = ((C+1) * 64^N * n^N)^3 := by
      unfold width
      rw [mul_assoc, ← mul_pow, mul_pow (C+1), ← pow_mul, ← pow_mul, mul_comm 3 N]

lemma sum_small {U : Type} {C n r d k : ℕ} {M ε : ℝ} (hn : 1 ≤ n)
    (hM : 0 ≤ M)
    (he : (((C:ℝ)+1) * 64^(r+d) * M) * logN n ^ k ≤ ε * n)
    (S : Finset U) (f : U → ℝ)
    (hc : S.card^3 * width n ≤ C * width n ^ (r+d))
    (hf : ∀ u ∈ S, f u * (n:ℝ)^r ≤ M * logN n ^ k) :
    ∑ u ∈ S, f u ≤ ε * (n:ℝ)^d := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcast : (S.card:ℝ) * n ≤ ((C:ℝ)+1) * 64^(r+d) * (n:ℝ)^(r+d) := by
    exact_mod_cast extract hc
  have h0 : 0 ≤ M * logN n ^ k := mul_nonneg hM (pow_nonneg (logN_pos n).le _)
  apply (mul_le_mul_iff_left₀ (show 0 < (n:ℝ)^r * n by positivity)).mp
  calc
    (∑ u ∈ S, f u) * ((n:ℝ)^r * n) =
        (∑ u ∈ S, f u * (n:ℝ)^r) * n := by rw [← sum_mul, mul_assoc]
    _ ≤ ((S.card:ℝ) * n) * (M * logN n ^ k) := by
      have hsum := sum_le_card_nsmul _ _ _ hf
      rw [nsmul_eq_mul] at hsum
      exact (mul_le_mul_of_nonneg_right hsum hp.le).trans_eq (by ring)
    _ ≤ (((C:ℝ)+1) * 64^(r+d) * (n:ℝ)^(r+d)) * (M * logN n ^ k) :=
      mul_le_mul_of_nonneg_right hcast h0
    _ = (((C:ℝ)+1) * 64^(r+d) * M) * logN n ^ k * (n:ℝ)^(r+d) := by ring
    _ ≤ ε * n * (n:ℝ)^(r+d) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = ε * (n:ℝ)^d * ((n:ℝ)^r * n) := by rw [pow_add]; ring

def rank {H j : ℕ} (right : Bool) (u : Fin j → Lab H) :=
  (shifts right u).card - 1

lemma rank_eq {H j : ℕ} (right : Bool) (u : Fin j → Lab H) :
    (shifts right u).card = rank right u + 1 := by
  have h0 : 0 ∈ shifts right u := Collision.mem_shifts.mpr (.inl rfl)
  have : 0 < (shifts right u).card := card_pos.mpr ⟨0,h0⟩
  unfold rank
  omega

lemma rank_mem {H j : ℕ} (right : Bool) (u : Fin j → Lab H) :
    rank right u ∈ range (3*j+1) := by
  have h1 : (shifts right u).card ≤ j*3+1 := by
    unfold shifts
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simpa using (card_image_le (s := (univ : Finset (Fin j × Fin 3)))
      (f := fun p => shift right (u p.1) p.2))
  rw [mem_range]
  unfold rank
  omega

lemma shift_local {H j : ℕ} (right : Bool) (u : Fin j → Lab H)
    (hl : ∀ i, Legal (u i)) : ∀ a ∈ shifts right u, |a| ≤ (H:ℤ) + 6 := by
  intro a ha
  rcases Collision.mem_shifts.mp ha with rfl | ⟨i,k,rfl⟩
  · rw [abs_zero]
    omega
  · have := hl i k
    rw [abs_le]
    cases right <;> simp only [shift, t, Bool.false_eq_true, ↓reduceIte] <;> omega

end GN01BoundedBend.PrimeBad
end
end

/-! ## PrimeBadStrata -/
section
/-! Bounds for each fixed pair of shift cardinalities. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend.PrimeBad

def Input (d : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ h : ℕ, 1 ≤ h → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    Pool n d A → ∀ b : Finset ℤ, b.card = h → (∀ a ∈ b, |a| ≤ (width n : ℤ)+6) →
      freq A b * (n : ℝ)^(h-1) ≤ ((C : ℝ)*h)^h * (sing b (2^(n/h)) + 1)

lemma freq_nn (A : Finset ℕ) (b : Finset ℤ) : 0 ≤ freq A b :=
  expect_nonneg fun _ _ => ind_nonneg _

lemma freq_cost {d : ℕ} (hf : Input d) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Pool n d A →
      ∀ b : Finset ℤ, b.card = r+1 → (∀ a ∈ b, |a| ≤ (width n : ℤ)+6) →
        freq A b * (n:ℝ)^r ≤ M * logN n ^ (r+1) := by
  obtain ⟨C,_,hC⟩ := hf
  let K := ((C:ℝ) * ((r+1:ℕ):ℝ))^(r+1)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K*3, by positivity, ?_⟩
  filter_upwards [hC (r+1) (by omega), width_tends.eventually (sing_point (r+1))]
    with n hn hsing
  intro A hA b hb ha
  have h0 : 1 ≤ logN n ^ (r+1) := one_le_pow₀ (by unfold logN; simp)
  have h1 : sing b (2^(n/(r+1))) ≤ 2 * logN n ^ (r+1) := hsing b hb.le ha _
  calc
    _ ≤ K * (sing b (2^(n/(r+1))) + 1) := hn A hA b hb ha
    _ ≤ K * (3 * logN n ^ (r+1)) := mul_le_mul_of_nonneg_left (by linarith) hk
    _ = K * 3 * logN n ^ (r+1) := (mul_assoc _ _ _).symm

lemma two_stratum {d : ℕ} (hf : Input d) (j C r s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℕ, Pool n d A → Pool n d B →
      ∀ S : Finset (Vec (Universe n) j), S.card^3 * width n ≤ C * width n ^ (r+s) →
      (∀ u ∈ S, (∀ i, Legal (u i)) ∧ (shifts false u).card = r+1 ∧
        (shifts true u).card = s+1) →
      (∑ u ∈ S, freq A (shifts false u) * freq B (shifts true u)) ≤ ε := by
  obtain ⟨L,hL,hfL⟩ := freq_cost hf r
  obtain ⟨R,hR,hfR⟩ := freq_cost hf s
  have hsmall := logN_small (((C:ℝ)+1) * 64^(r+s+0) * (L*R))
    (by positivity) (r+1+(s+1)) he
  filter_upwards [eventually_ge_atTop 1, hfL, hfR, hsmall] with n hn hl hr hh
  intro A B hA hB S hc hu
  rw [← mul_one ε, ← pow_zero (n:ℝ)]
  refine sum_small (r := r+s) (d := 0) (C := C) hn (mul_nonneg hL hR) hh S _ hc ?_
  intro u h
  obtain ⟨hu',h1,h2⟩ := hu u h
  have hl' := hl A hA _ h1 (shift_local _ u hu')
  have hr' := hr B hB _ h2 (shift_local _ u hu')
  rw [pow_add (n:ℝ), pow_add (logN n), mul_mul_mul_comm, mul_mul_mul_comm L]
  exact mul_le_mul hl' hr' (mul_nonneg (freq_nn _ _) (by positivity))
    (mul_nonneg hL (pow_nonneg (logN_pos n).le _))

lemma one_stratum {d : ℕ} (hf : Input d) (j C r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Pool n d A → ∀ right : Bool,
      ∀ S : Finset (Vec (Universe n) j), S.card^3 * width n ≤ C * width n ^ (r+3*j) →
      (∀ u ∈ S, (∀ i, Legal (u i)) ∧ (shifts right u).card = r+1) →
      (∑ u ∈ S, freq A (shifts right u)) ≤ ε * sizeK n ^ j := by
  obtain ⟨M,hM,hfM⟩ := freq_cost hf r
  have hsmall := logN_small (((C:ℝ)+1) * 64^(r+3*j) * M) (by positivity) (r+1) he
  filter_upwards [eventually_ge_atTop 1, hfM, hsmall] with n hn hm hh
  intro A hA right S hc hu
  have hl : (n:ℝ)^3 ≤ sizeK n := by
    unfold sizeK
    exact (show (n:ℝ)^3 ≤ (width n:ℝ) by exact_mod_cast width_lower n).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  calc
    _ ≤ ε * (n:ℝ)^(3*j) := by
      refine sum_small (r := r) (d := 3*j) (C := C) hn hM hh S _ hc ?_
      intro u h
      obtain ⟨hu',h1⟩ := hu u h
      exact hm A hA _ h1 (shift_local _ u hu')
    _ ≤ ε * sizeK n ^ j := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl j) he.le

end GN01BoundedBend.PrimeBad
end
end

/-! ## PrimeBad -/
section
/-! Uniform negligibility of the exceptional configurations from §4. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend
namespace PrimeBad

lemma two_sum (d j : ℕ) (P : ∀ H, (Fin j → Lab H) → Prop)
    (hl : ∀ H u, P H u → ∀ i, Legal (u i))
    (hc : ∃ C : ℕ, ∀ H : ℕ, 1 ≤ H → ∀ r s : ℕ,
      (((univ : Finset (Fin j → Lab H)).filter fun u =>
        P H u ∧ (shifts false u).card = r+1 ∧ (shifts true u).card = s+1).card)^3 * H ≤
        C * H^(r+s))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℕ,
      Pool n d A → Pool n d B →
      (∑ u : Vec (Universe n) j, ind (P (width n) u) *
        freq A (shifts false u) * freq B (shifts true u)) ≤ ε := by
  obtain ⟨C,hC⟩ := hc
  let I := range (3*j+1) ×ˢ range (3*j+1)
  have hI : 0 < (I.card:ℝ) := by
    unfold I
    rw [card_product, card_range]
    positivity
  let δ := ε / (I.card:ℝ)
  have hδ : 0 < δ := div_pos he hI
  have hall := (eventually_all_finset I).mpr
    (fun a _ => two_stratum (d := d) (freq_bound d) j C a.1 a.2 hδ)
  filter_upwards [eventually_ge_atTop 1, hall] with n hn hh
  intro A B hA hB
  let S := (univ : Finset (Vec (Universe n) j)).filter (P (width n))
  let f := fun u : Vec (Universe n) j => freq A (shifts false u) * freq B (shifts true u)
  let g := fun u : Vec (Universe n) j => (rank false u, rank true u)
  have hg : ∀ u ∈ S, g u ∈ I :=
    fun u _ => mem_product.mpr ⟨rank_mem _ u, rank_mem _ u⟩
  have hsum : (∑ u : Vec (Universe n) j, ind (P (width n) u) *
      freq A (shifts false u) * freq B (shifts true u)) = ∑ u ∈ S, f u := by
    simp [S, f, ind, sum_filter, ite_mul]
  rw [hsum, ← sum_fiberwise_of_maps_to hg f]
  have hb : ∀ a ∈ I, (∑ u ∈ S with g u = a, f u) ≤ δ := by
    rintro ⟨r,s⟩ ha
    let T := S.filter (fun u => g u = (r,s))
    have het : ∀ u ∈ T, P (width n) u ∧
        (shifts false u).card = r+1 ∧ (shifts true u).card = s+1 := by
      intro u hu
      obtain ⟨hs,heq⟩ := mem_filter.mp hu
      simp only [g, Prod.mk.injEq] at heq
      exact ⟨(mem_filter.mp hs).2, (rank_eq _ _).trans (congrArg Nat.succ heq.1),
        (rank_eq _ _).trans (congrArg Nat.succ heq.2)⟩
    apply hh (r,s) ha A B hA hB T
    · refine le_trans ?_ (hC (width n) (width_pos hn) r s)
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      exact card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, het u hu⟩
    · exact fun u hu => ⟨hl _ _ (het u hu).1, (het u hu).2⟩
  refine (sum_le_card_nsmul _ _ _ hb).trans_eq ?_
  rw [nsmul_eq_mul]
  unfold δ
  field_simp

end PrimeBad

theorem bad_freq (d j : ℕ) (_hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℕ, Pool n d A → Pool n d B →
    (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ Function.Injective u ∧ ¬Sep u) *
      freq A (shifts false u) * freq B (shifts true u)) ≤ ε := by
  refine PrimeBad.two_sum d j (fun _ u =>
    (∀ i, Regular (u i)) ∧ Function.Injective u ∧ ¬Sep u) ?_ ?_ he
  · exact fun _ _ h i => (h.1 i).1
  · simpa only [and_assoc] using bad_card j

theorem irregular_freq (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Finset ℕ, Pool n d A → Pool n d B →
    (∑ u : Vec (Universe n) 1, ind (Legal (u 0) ∧ ¬Regular (u 0)) *
      freq A (shifts false u) * freq B (shifts true u)) ≤ ε := by
  refine PrimeBad.two_sum d 1 (fun _ u => Legal (u 0) ∧ ¬Regular (u 0)) ?_ ?_ he
  · intro _ _ h i
    rw [Subsingleton.elim i 0]
    exact h.1
  · simpa only [and_assoc] using irregular_card

open PrimeBad in
theorem one_bad_freq (d j : ℕ) (_hj : 1 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, Pool n d A → ∀ right : Bool,
    (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ ¬Sep u) *
      freq A (shifts right u)) ≤ ε * sizeK n ^ j := by
  obtain ⟨C,hC⟩ := one_bad_card j
  let I := range (3*j+1)
  have hI : 0 < (I.card:ℝ) := by unfold I; rw [card_range]; positivity
  let δ := ε / (I.card:ℝ)
  have hδ : 0 < δ := div_pos he hI
  have hall := (eventually_all_finset I).mpr
    (fun r _ => one_stratum (d := d) (freq_bound d) j C r hδ)
  filter_upwards [eventually_ge_atTop 1, hall] with n hn hh
  intro A hA right
  let S := (univ : Finset (Vec (Universe n) j)).filter (fun u => (∀ i, Regular (u i)) ∧ ¬Sep u)
  let f := fun u : Vec (Universe n) j => freq A (shifts right u)
  have hg : ∀ u ∈ S, rank right u ∈ I := fun u _ => rank_mem _ u
  have hsum : (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ ¬Sep u) *
      freq A (shifts right u)) = ∑ u ∈ S, f u := by
    simp [S, f, ind, sum_filter, ite_mul]
  rw [hsum, ← sum_fiberwise_of_maps_to hg f]
  have hb : ∀ r ∈ I, (∑ u ∈ S with rank right u = r, f u) ≤ δ * sizeK n ^ j := by
    intro r hr
    let T := S.filter (fun u => rank right u = r)
    have het : ∀ u ∈ T, (∀ i, Regular (u i)) ∧ ¬Sep u ∧ (shifts right u).card = r+1 := by
      intro u hu
      obtain ⟨hs,heq⟩ := mem_filter.mp hu
      obtain ⟨hl,hn'⟩ := (mem_filter.mp hs).2
      exact ⟨hl,hn',(rank_eq _ _).trans (congrArg Nat.succ heq)⟩
    apply hh r hr A hA right T
    · refine le_trans ?_ (hC (width n) (width_pos hn) r right)
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      exact card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _, het u hu⟩
    · exact fun u hu => ⟨fun i => ((het u hu).1 i).1, (het u hu).2.2⟩
  refine (sum_le_card_nsmul _ _ _ hb).trans_eq ?_
  rw [nsmul_eq_mul]
  unfold δ
  field_simp

end GN01BoundedBend
end
end

/-! ## PrimeCountBase -/
section
/-! Descending factorials count ordered tuples of different common labels. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend.PrimeCount

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  by_cases hp : p <;> simp [ind, hp]

lemma desc_sum {U : Type} [Fintype U] (s : Finset U) (j : ℕ) :
    (s.card.descFactorial j : ℝ) =
      ∑ u : Vec U j, ind (Function.Injective u ∧ ∀ i, u i ∈ s) := by
  let T := (univ : Finset (Vec U j)).filter
    (fun u => Function.Injective u ∧ ∀ i, u i ∈ s)
  have ht (u : ↥T) : Function.Injective u.val ∧ ∀ i, u.val i ∈ s :=
    (mem_filter.mp u.property).2
  let e : (Fin j ↪ ↥s) ≃ ↥T :=
    { toFun := fun f => ⟨(fun i => (f i).val), mem_filter.mpr ⟨mem_univ _,
        fun _ _ h => f.injective (Subtype.ext h), fun i => (f i).property⟩⟩
      invFun := fun u => ⟨(fun i => ⟨u.val i, (ht u).2 i⟩),
        fun _ _ h => (ht u).1 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at he
  rw [he]
  calc
    _ = ∑ _u ∈ T, (1:ℝ) := by simp
    _ = _ := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases h : Function.Injective u ∧ ∀ i, u i ∈ s <;> simp only [ind,h,ite_false]

lemma separate_product {P Q V : Type} [Fintype P] [Fintype Q] [Fintype V]
    (a : V → ℝ) (l : P → V → ℝ) (r : Q → V → ℝ) :
    (𝔼 p, 𝔼 q, ∑ u, a u * l p u * r q u) =
      ∑ u, a u * (𝔼 p, l p u) * (𝔼 q, r q u) := by
  simp_rw [expect_sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc (a u) (𝔼 p, l p u) (𝔼 q, r q u), expect_mul_expect, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  rw [mul_expect]
  simp only [mul_assoc]

variable {n j d : ℕ} {A B : Finset ℕ} {right : Bool}

lemma card_vec (n j : ℕ) :
    (Fintype.card (Vec (Universe n) j) : ℝ) = (sizeK n ^ j)^2 := by
  simp only [Vec, Fintype.card_pi_const, Nat.cast_pow, card_universe]
  ring

lemma sep_inj {u : Vec (Universe n) j} (h : Sep u) : Function.Injective u := by
  intro i k hik
  by_contra hne
  have hbig := h.2 i k hne 0 0
  rw [hik, sub_self, abs_zero] at hbig
  norm_num at hbig

lemma overlap_sum (n j : ℕ) (A B : Finset ℕ) (p : ↥A) (q : ↥B) :
    ((overlap n A B p q).descFactorial j : ℝ) = ∑ u : Vec (Universe n) j,
      ind (Function.Injective u) * ind (∀ i, ok n false p.val (u i)) *
        ind (∀ i, ok n true q.val (u i)) := by
  rw [overlap, desc_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [mem_inter, labels, mem_filter, mem_univ, true_and, forall_and, ind_and, mul_assoc]

def prob (n : ℕ) (right : Bool) (A : Finset ℕ) (E : ↥A → Prop)
    (u : Vec (Universe n) j) : ℝ := 𝔼 p : ↥A, ind (E p) * ind (∀ i, ok n right p.val (u i))

lemma prob_nonneg (E : ↥A → Prop) (u : Vec (Universe n) j) :
    0 ≤ prob n right A E u :=
  expect_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)

lemma prob_le (hA : Pool n d A) (right : Bool) (E : ↥A → Prop)
    (u : Vec (Universe n) j) :
    prob n right A E u ≤ freq A (shifts right u) := by
  refine expect_le_expect fun p _ => ?_
  by_cases hp : ∀ i, ok n right p.val (u i)
  · have ht : primeAll p.val (shifts right u) :=
      (primeAll_shifts right p.val u).mpr ⟨hA.prime _ p.property, fun i => (hp i).2⟩
    simpa [hp, ht] using (ind_le (E p))
  · rw [show ind (∀ i, ok n right p.val (u i)) = 0 by simp [ind,hp], mul_zero]
    exact ind_nonneg _

lemma prob_zero (A : Finset ℕ) (right : Bool) (E : ↥A → Prop)
    (u : Vec (Universe n) j) (h : ¬∀ i, Regular (u i)) :
    prob n right A E u = 0 := by
  refine expect_eq_zero fun p _ => ?_
  have hh : ¬∀ i, ok n right p.val (u i) := fun hp => h fun i => (hp i).1
  simp [ind,hh]

lemma full_prob (A : Finset ℕ) (right : Bool) (E : ↥A → Prop)
    (u : Vec (Universe n) j) :
    fullK (weights n right A) E j u = sizeK n ^ j * prob n right A E u := by
  rw [fullK, prob, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  rw [kernel_prod]
  ring

lemma rect_sum (n j : ℕ) (A B : Finset ℕ) (E : ↥A → Prop) (F : ↥B → Prop) :
    rectAvg E F (fun p q => ((overlap n A B p q).descFactorial j : ℝ)) =
      ∑ u : Vec (Universe n) j, ind (Function.Injective u) *
        prob n false A E u * prob n true B F u := by
  unfold prob rectAvg pairAvg
  rw [← separate_product (fun u : Vec (Universe n) j => ind (Function.Injective u))
    (fun p : ↥A => fun u => ind (E p) * ind (∀ i, ok n false p.val (u i)))
    (fun q : ↥B => fun u => ind (F q) * ind (∀ i, ok n true q.val (u i)))]
  refine expect_congr rfl fun p _ => expect_congr rfl fun q _ => ?_
  dsimp only
  rw [overlap_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  ring

lemma ip_sum (hn : 1 ≤ n) (j : ℕ) (A B : Finset ℕ) (E : ↥A → Prop) (F : ↥B → Prop) :
    ip (sepK (sepMask n) (weights n false A) E j)
      (sepK (sepMask n) (weights n true B) F j) =
      ∑ u : Vec (Universe n) j, ind (Sep u) *
        prob n false A E u * prob n true B F u := by
  have hK := sizeK_pos hn
  rw [ip, Fintype.expect_eq_sum_div_card, card_vec, div_eq_iff (by positivity), sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp only [sepK, sepMask, full_prob]
  by_cases h : Sep u <;> simp only [ind, h, ite_true, ite_false] <;> ring

end GN01BoundedBend.PrimeCount
end
end

/-! ## PrimeCount -/
section
/-! The three collision bounds give the required single and joint estimates. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

variable {n j d e : ℕ} {A B : Finset ℕ} {right : Bool} {ε : ℝ}

theorem count_one (hn : 1 ≤ n) (hA : Pool n d A)
    (h : (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ ¬Sep u) *
      freq A (shifts right u)) ≤ ε * sizeK n ^ j) :
    loss (sepMask n) (weights n right A) j ≤ ε := by
  have hK := sizeK_pos hn
  rw [loss, mass, Fintype.expect_eq_sum_div_card, PrimeCount.card_vec,
    div_le_iff₀ (by positivity)]
  calc
    _ = (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ ¬Sep u) *
        freq A (shifts right u)) * sizeK n ^ j := by
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      simp only [Pi.sub_apply, sepK, sepMask]
      by_cases hr : ∀ i, Regular (u i)
      · rw [fullK_freq hA right u hr]
        by_cases hs : Sep u <;> simp [ind, hr, hs]
        ring
      · rw [fullK_zero n A right u hr]
        simp [ind,hr]
    _ ≤ ε * sizeK n ^ j * sizeK n ^ j :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hK.le j)
    _ = _ := by ring

namespace PrimeCount

lemma pair_bad_point (hA : Pool n d A) (hB : Pool n e B) (E : ↥A → Prop) (F : ↥B → Prop)
    (u : Vec (Universe n) j) :
    |ind (Function.Injective u) * prob n false A E u * prob n true B F u -
      ind (Sep u) * prob n false A E u * prob n true B F u| ≤
      ind ((∀ i, Regular (u i)) ∧ Function.Injective u ∧ ¬Sep u) *
        freq A (shifts false u) * freq B (shifts true u) := by
  by_cases hs : Sep u
  · simp [ind,hs,sep_inj hs]
  by_cases hi : Function.Injective u
  · by_cases hr : ∀ i, Regular (u i)
    · have ha := prob_nonneg (right := false) E u
      have hb := prob_nonneg (right := true) F u
      have hl := prob_le hA false E u
      have hr' := prob_le hB true F u
      simpa [ind,hs,hi,hr, abs_of_nonneg (mul_nonneg ha hb)] using
        (mul_le_mul hl hr' hb (ha.trans hl))
    · rw [prob_zero A false E u hr]
      simp [ind,hr]
  · simp [ind,hs,hi]

lemma fringe_point (hA : Pool n d A) (hB : Pool n e B) (p : ↥A) (q : ↥B) :
    ind (fringe n p.val q.val) ≤
      ∑ u : Vec (Universe n) 1, ind (Legal (u 0) ∧ ¬Regular (u 0)) *
        ind (primeAll p.val (shifts false u)) * ind (primeAll q.val (shifts true u)) := by
  let v (u : Vec (Universe n) 1) :=
    ind (Legal (u 0) ∧ ¬Regular (u 0)) *
      ind (primeAll p.val (shifts false u)) * ind (primeAll q.val (shifts true u))
  have hv : ∀ u ∈ univ, 0 ≤ v u := fun _ _ =>
    mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)
  by_cases hf : fringe n p.val q.val
  · obtain ⟨x, hx, hn, hp, hq⟩ := hf
    let u : Vec (Universe n) 1 := fun _ => x
    have ha := (primeAll_shifts false p.val u).mpr ⟨hA.prime _ p.property, fun _ => hp⟩
    have hb := (primeAll_shifts true q.val u).mpr ⟨hB.prime _ q.property, fun _ => hq⟩
    have hgood : Legal (u 0) ∧ ¬Regular (u 0) := ⟨hx, hn⟩
    have hvu : v u = 1 := by simp [v, ind, hgood, ha, hb]
    exact (ind_le _).trans (hvu.ge.trans (single_le_sum hv (mem_univ u)))
  · rw [show ind (fringe n p.val q.val) = 0 by simp [ind,hf]]
    exact sum_nonneg hv

end PrimeCount

theorem count_two (hn : 1 ≤ n) (hA : Pool n d A) (hB : Pool n e B)
    (h : (∑ u : Vec (Universe n) j, ind ((∀ i, Regular (u i)) ∧ Function.Injective u ∧ ¬Sep u) *
      freq A (shifts false u) * freq B (shifts true u)) ≤ ε)
    (E : ↥A → Prop) (F : ↥B → Prop) :
    |rectAvg E F (fun p q => ((overlap n A B p q).descFactorial j : ℝ)) -
      ip (sepK (sepMask n) (weights n false A) E j)
        (sepK (sepMask n) (weights n true B) F j)| ≤ ε := by
  rw [PrimeCount.rect_sum, PrimeCount.ip_sum hn, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun u _ => PrimeCount.pair_bad_point hA hB E F u).trans h)

theorem count_fringe (hA : Pool n d A) (hB : Pool n e B)
    (h : (∑ u : Vec (Universe n) 1, ind (Legal (u 0) ∧ ¬Regular (u 0)) *
      freq A (shifts false u) * freq B (shifts true u)) ≤ ε) :
    pairAvg (fun (p : ↥A) (q : ↥B) => ind (fringe n p.val q.val)) ≤ ε := by
  unfold freq at h
  rw [← PrimeCount.separate_product
    (fun u : Vec (Universe n) 1 => ind (Legal (u 0) ∧ ¬Regular (u 0)))
    (fun p : ↥A => fun u => ind (primeAll p.val (shifts false u)))
    (fun q : ↥B => fun u => ind (primeAll q.val (shifts true u)))] at h
  exact le_trans (expect_le_expect fun p _ =>
    expect_le_expect fun q _ => PrimeCount.fringe_point hA hB p q) h

end GN01BoundedBend
end
end

/-! ## PrimeJoint -/
section
/-! Apply all fixed-order estimates simultaneously to the two prime pools.
No order grows with the prime cutoff. -/
open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace GN01BoundedBend

theorem prime_joint :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ A B : Finset ℕ, Pool n 512 A ∧ Pool n 512 B ∧ (∀ p ∈ A, ∀ q ∈ B, p < q) ∧
      Joint (sepMask n) (weights n false A) (weights n true B) (overlap n A B) C N := by
  obtain ⟨c,hc,havg⟩ := prime_moment 512
  let C := max c (boundCast c)
  have hcC : c ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hc.trans hcC
  have hbc : (boundCast c : ℝ) ≤ C := Nat.cast_le.mpr (le_max_right _ _)
  refine ⟨C,hC, fun N => ?_⟩
  let S := Icc 1 N
  have ha := (eventually_all_finset S).mpr
    (fun j hj => havg j (mem_Icc.mp hj).1)
  have hb := (eventually_all_finset S).mpr
    (fun j hj => one_bad_freq 512 j (mem_Icc.mp hj).1 (tiny_pos N))
  have hp := (eventually_all_finset S).mpr
    (fun j hj => bad_freq 512 j (mem_Icc.mp hj).1 (tiny_pos N))
  filter_upwards [eventually_ge_atTop 1, havg 1 le_rfl, ha, hb, hp] with n hn h1 h2 h3 h4
  obtain ⟨A,B,hA,hB,hlt⟩ := prime_pools_explicit hn
  obtain ⟨A',ha',hA',hmA⟩ := prime_trim (right:=false) hA hn
    (h1 A (hA.mono (by decide)) false).1 hc
  obtain ⟨B',hb',hB',hmB⟩ := prime_trim (right:=true) hB hn
    (h1 B (hB.mono (by decide)) true).1 hc
  have side (D : Finset ℕ) (hD : Pool n 512 D) (r : Bool)
      (h : ∀ p : ↥D, mass (weights n r D p) ≤ (boundCast c:ℝ)) :
      Side (sepMask n) (weights n r D) C N := by
    refine ⟨hC, fun p x => mul_nonneg (sizeK_pos hn).le (ind_nonneg _),
      fun p => (h p).trans hbc, ?_, ?_, ?_⟩
    · intro j hj hj'
      exact (h2 j (mem_Icc.mpr ⟨hj,hj'⟩) D hD r).1.trans (growth_mono_c hc hcC j)
    · intro j hj hj'
      exact (h2 j (mem_Icc.mpr ⟨hj,hj'⟩) D hD r).2.trans (growth_mono_c hc hcC j)
    · intro j hj hj'
      exact count_one hn hD (h3 j (mem_Icc.mpr ⟨hj,hj'⟩) D hD r)
  refine ⟨A',B',hA',hB',fun p hp' q hq' => hlt p (ha' hp') q (hb' hq'),
    side A' hA' false hmA, side B' hB' true hmB, ?_⟩
  intro j hj hj' E F
  exact count_two hn hA' hB' (h4 j (mem_Icc.mpr ⟨hj,hj'⟩) A' B' hA' hB') E F

end GN01BoundedBend
end
end
