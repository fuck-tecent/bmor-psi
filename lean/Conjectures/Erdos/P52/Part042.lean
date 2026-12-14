import Mathlib
import Conjectures.Erdos.P52.Part039
import Conjectures.Erdos.P52.Part041

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

noncomputable def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    A.card ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm
end
end ErdosSzemeredi

namespace MixedIterations

noncomputable section
open Finset Module ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise Classical

variable {F : Type} [Field F]

set_option maxHeartbeats 4000000 in
lemma sums_zero (A : Finset F) : sums 0 A = {0} := by
  ext x
  simp only [sums, mem_image, Fintype.mem_piFinset, mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

set_option maxHeartbeats 4000000 in
lemma sums_succ (j : ℕ) (A : Finset F) : sums (j+1) A = A + sums j A := by
  ext x
  simp only [sums, mem_image, Fintype.mem_piFinset, mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, ∑ i : Fin j, f i.succ, ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩,
      (Fin.sum_univ_succ f).symm⟩
  · rintro ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons y g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hg i
    · simp [Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma sums_mono {A B : Finset F} (h : A ⊆ B) (j : ℕ) :
    sums j A ⊆ sums j B := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ, sums_succ]
    exact add_subset_add h ih

set_option maxHeartbeats 4000000 in
lemma sums_nonempty {A : Finset F} (h : A.Nonempty) (j : ℕ) :
    (sums j A).Nonempty := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ]
    exact h.add ih

set_option maxHeartbeats 4000000 in
lemma card_sums_le (A : Finset F) (j : ℕ) : #(sums j A) ≤ #A ^ j := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ, pow_succ']
    exact card_add_le.trans (Nat.mul_le_mul_left _ ih)

set_option maxHeartbeats 4000000 in
lemma prods_zero (A : Finset F) : prods 0 A = {1} := by
  ext x
  simp only [prods, mem_image, Fintype.mem_piFinset, mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

set_option maxHeartbeats 4000000 in
lemma prods_succ (j : ℕ) (A : Finset F) : prods (j+1) A = A * prods j A := by
  ext x
  simp only [prods, mem_image, Fintype.mem_piFinset, mem_mul]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, ∏ i : Fin j, f i.succ, ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩,
      (Fin.prod_univ_succ f).symm⟩
  · rintro ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons y g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hg i
    · simp [Fin.prod_univ_succ]

set_option maxHeartbeats 4000000 in
lemma prods_mono {A B : Finset F} (h : A ⊆ B) (j : ℕ) :
    prods j A ⊆ prods j B := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ, prods_succ]
    exact mul_subset_mul h ih

set_option maxHeartbeats 4000000 in
lemma prods_nonempty {A : Finset F} (h : A.Nonempty) (j : ℕ) :
    (prods j A).Nonempty := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ]
    exact h.mul ih

set_option maxHeartbeats 4000000 in
lemma card_prods_le (A : Finset F) (j : ℕ) : #(prods j A) ≤ #A ^ j := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ, pow_succ']
    exact card_mul_le.trans (Nat.mul_le_mul_left _ ih)

set_option maxHeartbeats 4000000 in
lemma prods_zero_free {A : Finset F} (h : (0 : F) ∉ A) (j : ℕ) : (0 : F) ∉ prods j A := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ]
    intro he
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_mul.mp he
    rcases mul_eq_zero.mp hxy with rfl | rfl
    · exact h hx
    · exact ih hy

set_option maxHeartbeats 4000000 in
lemma chain (u : ℕ → ℝ) (hu : u 0 = 1) {r : ℝ} (hr : 0 ≤ r)
    {h : ℕ} (hs : ∀ i, i < h → r * u i < u (i+1)) :
    r ^ h ≤ u h := by
  induction h with
  | zero => simp [hu]
  | succ h ih =>
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left (ih fun i h' => hs i (by omega)) hr)
      (hs h (by omega)).le

set_option maxHeartbeats 4000000 in
lemma mixed_steps {N₀ : ℕ → ℕ → ℕ} (mixed : SumProductWith N₀)
    {d m h N : ℕ} [NumberField F] (deg : finrank ℚ F ≤ d)
    (A : Finset F) (ha : A.Nonempty) (hz : (0 : F) ∉ A)
    (hh : 1 ≤ h) (hb : #A ^ h ≤ N) (ht : N₀ d m ≤ N) :
    ((#A : ℝ) * (N : ℝ) ^ (-(1 / (m + 1) : ℝ))) ^ h ≤
      max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  let y := (N : ℝ) ^ (-(1 / (m + 1) : ℝ))
  have hr : 0 ≤ (#A : ℝ) * y := by unfold y; positivity
  have hm : 1 ≤ #A := card_pos.mpr ha
  have hb' : ∀ i ≤ h, #A ^ i ≤ N :=
    fun _ hi => (pow_le_pow_right₀ hm hi).trans hb
  have haa : #A ≤ N := by simpa using hb' 1 hh
  by_cases hp : ∀ i, i < h → (#A : ℝ) * y * #(sums i A) < #(sums (i+1) A)
  · exact le_max_of_le_left (chain (fun i => #(sums i A)) (by simp [sums_zero]) hr hp)
  push Not at hp
  obtain ⟨i,hi,hbad⟩ := hp
  apply le_max_of_le_right
  apply chain (fun j => #(prods j A)) (by simp [prods_zero]) hr
  intro j hj
  rw [prods_succ, mul_right_comm]
  rw [sums_succ, mul_right_comm] at hbad
  exact (mixed d m F deg A (sums i A) (prods j A) N ha
    (sums_nonempty ha i) (prods_nonempty ha j) hz (prods_zero_free hz j) haa
    ((card_sums_le A i).trans (hb' i hi.le)) ((card_prods_le A j).trans (hb' j hj.le))
    ht).resolve_left (not_lt.mpr hbad)

def loss (h n : ℕ) := h ^ 2 * (n + 1) - 1

set_option maxHeartbeats 4000000 in
lemma loss_succ {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    loss h n + 1 = h ^ 2 * (n + 1) := by
  unfold loss
  exact Nat.sub_add_cancel (by have : 0 < h := hh; exact Nat.succ_le_of_lt (by positivity))

set_option maxHeartbeats 4000000 in
lemma rpow_identity {x : ℝ} (hx : 0 < x) {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    x ^ ((h : ℝ) - 1 / (n + 1)) =
    (x * (x ^ h) ^ (-(1 / (loss h n + 1) : ℝ))) ^ h := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have he : (loss h n : ℝ) + 1 = (h : ℝ) ^ 2 * (n + 1) := by
    exact_mod_cast loss_succ hh n
  rw [mul_pow, ← Real.rpow_natCast_mul hx.le, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_natCast x h, ← Real.rpow_add hx, he]
  congr 1
  field_simp
  ring

def transfer (N₀ : ℕ → ℕ → ℕ) (h d n : ℕ) : ℕ :=
  max (2 ^ h) (N₀ d (loss h n))

set_option maxHeartbeats 4000000 in
lemma erase_two {A : Finset F} (ha : 2 ≤ #A) :
    A.card ≤ 2 * #(A.erase 0) := by
  by_cases h : (0 : F) ∈ A
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

set_option maxHeartbeats 4000000 in
lemma threshold_small {A : Finset F} (ha : A.Nonempty) (h n c : ℕ) (hc : #A ^ h ≤ c) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
      c * max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  have h1 : (1 : ℝ) ≤ #A := by exact_mod_cast (card_pos.mpr ha : 1 ≤ #A)
  have h2 : (1 : ℝ) ≤ #(sums h A) := by
    exact_mod_cast (card_pos.mpr (sums_nonempty ha h) : 1 ≤ #(sums h A))
  calc
    _ ≤ (#A : ℝ) ^ (h : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self _ (by positivity))
    _ ≤ (c : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hc
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_max_of_le_left h2)

 
set_option maxHeartbeats 4000000 in
theorem many_of_mixed {N₀ : ℕ → ℕ → ℕ} (mixed : SumProductWith N₀) :
    ManyFoldWith (transfer N₀) := by
  intro h d n hh F _ _ deg A ha
  have hot : 1 ≤ h := by omega
  have hc : 2 ^ h ≤ transfer N₀ h d n := le_max_left _ _
  by_cases ht : N₀ d (loss h n) ≤ #A ^ h
  · by_cases h2 : 2 ≤ #A
    · let S := A.erase 0
      have her : #A ≤ 2 * #S := erase_two h2
      have he : S.Nonempty := card_pos.mp (by omega)
      have hs : S ⊆ A := erase_subset _ _
      have hz : (0 : F) ∉ S := notMem_erase _ _
      let y : ℝ := ((#A ^ h : ℕ) : ℝ) ^ (-(1 / (loss h n + 1) : ℝ))
      have hy : 0 ≤ y := by unfold y; positivity
      have hpos : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
      have hx : (#A : ℝ) * y ≤ 2 * ((#S : ℝ) * y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast her) hy
      have hstep : ((#S : ℝ) * y) ^ h ≤
          max (#(sums h S) : ℝ) (#(prods h S) : ℝ) :=
        mixed_steps mixed deg S he hz hot (Nat.pow_le_pow_left (card_le_card hs) _) ht
      have hmax : max (#(sums h S) : ℝ) (#(prods h S) : ℝ) ≤
          max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sums_mono hs h))
          (by exact_mod_cast card_le_card (prods_mono hs h))
      calc
        _ = ((#A : ℝ) * y) ^ h := by
          rw [rpow_identity hpos hot n]
          simp only [y, Nat.cast_pow]
        _ ≤ (2 * ((#S : ℝ) * y)) ^ h := pow_le_pow_left₀ (by positivity) hx h
        _ = 2 ^ h * ((#S : ℝ) * y) ^ h := mul_pow _ _ _
        _ ≤ _ := mul_le_mul (by exact_mod_cast hc) (hstep.trans hmax)
          (by positivity) (by positivity)
    · exact threshold_small ha h n _ ((Nat.pow_le_pow_left (by omega : #A ≤ 2) h).trans hc)
  · exact threshold_small ha h n _ ((le_of_not_ge ht).trans (le_max_right _ _))

open ErdosSzemeredi.AbcStatement

set_option maxHeartbeats 4000000 in
lemma tower_mono (k : ℕ) {u v : ℕ} (h : u ≤ v) : tower k u ≤ tower k v := by
  induction k with
  | zero => exact h
  | succ n ih =>
    rw [tower, tower]
    exact Nat.pow_le_pow_right (by decide) ih

set_option maxHeartbeats 4000000 in
lemma le_tower (k x : ℕ) : x ≤ tower k x := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [tower]
    exact ih.trans Nat.lt_two_pow_self.le

set_option maxHeartbeats 4000000 in
lemma tower_transfer {h : ℕ} (hh : 2 ≤ h) (d n : ℕ) :
    transfer (fun d m => tower 9 (10 ^ 9 * (m + 1) ^ 2 + d)) h d n ≤
    tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  unfold transfer
  apply max_le
  · have ha : h ≤ h ^ 4 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 4))
    have h1 : h ^ 4 ≤ 10 ^ 9 * h ^ 4 := le_mul_of_one_le_left (by omega) (by decide)
    have h2 : 10 ^ 9 * h ^ 4 ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 :=
      le_mul_of_one_le_right (by omega) (Nat.succ_le_of_lt (by positivity))
    have h3 : h ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1 := by omega
    exact Nat.pow_le_pow_right (by decide) (h3.trans (le_tower 8 _))
  · apply tower_mono
    rw [loss_succ (by omega)]
    apply le_trans _ (Nat.le_add_right _ 1)
    exact le_of_eq (by ring)

 
set_option maxHeartbeats 4000000 in
theorem manyTerms_of_threeSets (hs : ThreeSets) : ManyTerms := by
  intro h d n hh F _ _ deg A ha
  have hy := many_of_mixed (N₀ := fun d m => tower 9 (10 ^ 9 * (m + 1) ^ 2 + d))
    hs h d n hh F deg A ha
  exact hy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast tower_transfer hh d n)
    (by positivity))

end
end MixedIterations
end

section
namespace ProductPosterior
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine RetainedEntropy LocalSumProduct
open FiniteScales (Val)
open LocalRefinement SeparateHistories TailPosterior
open scoped Pointwise

variable {I J K Λ F : Type} [Field F]
variable {a : I → F} {c : J → F} {b : K → F}
variable {d n M : ℕ} {δ L D τ ρ : ℝ}

structure Data (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (σ : Λ → F →+* ℂ)
    (n M : ℕ) (D τ ρ cutoff : ℝ) : Prop where
  nz : ∀ i ∈ s, Z i ≠ 0
  inj : det s (pair p Z) id
  arch : det s p (profile σ Z)
  positive : 0 < vol s p
  size : ∀ i ∈ s, co s p i = 1 ∨ cutoff ≤ Real.log (co s p i)
  localInfo : ∀ v : Val F, Addresses s p Z v n M ρ ∧
    ∃ R : ℕ, Variation s p (fun i => ord v (Z i)) D τ R

def fstVal (J : Type) (a : I → F) (x : I × J) := a x.1
def sndVal (I : Type) (c : J → F) (x : I × J) := c x.2

set_option maxHeartbeats 4000000 in
lemma add_inj (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (s : Finset ((I × J) × K)) :
    det s (pair (addObs (fstVal J a) (sndVal I c) b) (side (fstVal J a))) id := by
  intro i _ j _ he
  have hx : a i.1.1 = a j.1.1 := (Prod.mk.inj he).2
  have hz : c i.1.2 = c j.1.2 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hy : a i.1.1 + b i.2 = a j.1.1 + b j.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  rw [hx] at hy
  exact Prod.ext (Prod.ext (ha hx) (hc hz)) (hb (add_left_cancel hy))

set_option maxHeartbeats 4000000 in
lemma mul_inj {s : Finset ((I × J) × K)} {q : ((I × J) × K) → A}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hz : ∀ j, c j ≠ 0)
    (hd : det s q (mulObs (fstVal J a) (sndVal I c) b)) :
    det s (pair q (fun i => c i.1.2)) id := by
  intro i hi j hj he
  have h := hd i hi j hj (Prod.mk.inj he).1
  have hx : a i.1.1 * c i.1.2 = a j.1.1 * c j.1.2 := (Prod.mk.inj h).1
  have hz' : c i.1.2 = c j.1.2 := (Prod.mk.inj he).2
  rw [hz'] at hx
  exact Prod.ext (Prod.ext (ha (mul_right_cancel₀ (hz _) hx)) (hc hz')) (hb (Prod.mk.inj h).2)

set_option maxHeartbeats 4000000 in
lemma positive_vol {u w : Ω → C} {q : Ω → B}
    (he : 0 < allowance δ) (hL : 0 < L) (hs : s.Nonempty)
    (hu : Real.log s.card ≤ 3*L)
    (hp : 50 * allowance δ * s.card * L ≤ vol s p)
    (hm : vol s p - s.card * (allowance δ * L) -
      allowance δ * (ent s u + ent s w) ≤ vol s q) : 0 < vol s q := by
  have ha : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have h : ent s u + ent s w ≤ 6*s.card*L := by
    linarith [marginal_le s u,marginal_le s w,mul_le_mul_of_nonneg_left hu ha.le]
  have h' : 0 < allowance δ * s.card * L := by positivity
  linarith [mul_le_mul_of_nonneg_left h he.le]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype Λ]
variable {c₀ : ℝ} {K₀ : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
theorem posterior (h : Setup δ L c₀ ρ K₀ (2*n+4) d) (param : Parameters (allowance δ))
    (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Function.Injective c) (hx : ∀ i, a i ≠ 0) (hz : ∀ j, c j ≠ 0)
    (hu : (univ : Finset ((I × J) × K)).Nonempty)
    (hs : Scarcity univ (side (fstVal J a)) (addObs (fstVal J a) (sndVal I c) b)
      (mulObs (fstVal J a) (sndVal I c) b) δ L) :
    ∃ (A : Type) (p : ((I × J) × K) → A), Data univ p (fun i => c i.1.2) σ n
      (finiteCap K₀ n) (bound param) (tolerance param) ρ (allowance δ * L) := by
  obtain ⟨q,hw,harch,hv,hl⟩ := initial (z := sndVal I c) h (fun i => hz i.2) σ hd hs
  have hi := mul_inj ha hb hc hz hw
  obtain ⟨p,href,hsize,hcost,hvar⟩ := product_scale param a c q hi (fun i hi j hj eq => (Prod.mk.inj (hw i hi j hj eq)).1)
    (mul_nonneg h.ep.le hs.height.le)
  have hi' : det univ (pair p (fun i => c i.1.2)) id :=
    (pair_det (first_det.trans href) second_det).trans hi
  refine ⟨_,p,fun i _ => hz _,hi',href.trans harch,?_,fun i _ => hsize i,?_⟩
  · rw [injective_info _ _ _ hi,injective_info _ _ _ hi',← card_univ] at hcost
    exact positive_vol h.ep hs.height hu hs.size hv hcost
  intro v
  exact ⟨(hl v).refine href, hvar (ord v) (fun i j => ord_mul v _ _ (hx i) (hz j))⟩

set_option maxHeartbeats 4000000 in
lemma gap {N : ℕ} (hN : 1 < N) (hs : s.Nonempty)
    (g : Ω → A) (V : Finset A) (hg : ∀ i ∈ s, g i ∈ V)
    (hv : (V.card:ℝ) ≤ s.card * (N:ℝ)^(-δ)) :
    δ*Real.log N ≤ Real.log s.card - Real.log (s.image g).card := by
  have hp : (0:ℝ) < (s.image g).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image g))
  have hq : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have h1 := (Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr hg)) :
    ((s.image g).card:ℝ) ≤ V.card)
  have h2 := Real.log_le_log hp (h1.trans hv)
  rw [Real.log_mul hq.ne' (Real.rpow_pos_of_pos hn _).ne',Real.log_rpow hn] at h2
  linarith

set_option maxHeartbeats 4000000 in
lemma log_bound {N : ℕ} (_hN : 1 < N) (hs : s.Nonempty)
    (h : s.card ≤ N^3) : Real.log s.card ≤ 3 * Real.log N := by
  have h1 := Real.log_le_log (show (0:ℝ) < s.card from
    Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_le.mpr h)
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h1

variable {S T U : Finset F} {N : ℕ}

abbrev Space (S T U : Finset F) := ((↥S × ↥U) × ↥T)
abbrev left (S : Finset F) := (Subtype.val : ↥S → F)

omit [Field F] in
set_option maxHeartbeats 4000000 in
lemma population (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) :
    (univ : Finset (Space S T U)).Nonempty := by
  obtain ⟨i,hi⟩ := hS
  obtain ⟨j,hj⟩ := hT
  obtain ⟨k,hk⟩ := hU
  exact ⟨((⟨i,hi⟩,⟨k,hk⟩),⟨j,hj⟩),mem_univ _⟩

set_option maxHeartbeats 4000000 in
lemma scarcity_of_failure (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 1 < N)
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (sS : S.card ≤ N) (sT : T.card ≤ N) (sU : U.card ≤ N)
    (ha : ((S+T).card:ℝ) ≤ (S.card*T.card:ℝ) * (N:ℝ)^(-δ))
    (hm : ((S*U).card:ℝ) ≤ (S.card*U.card:ℝ) * (N:ℝ)^(-δ)) :
    Scarcity univ (side (fstVal ↥U (left S)))
      (addObs (fstVal ↥U (left S)) (sndVal ↥S (left U)) (left T))
      (mulObs (fstVal ↥U (left S)) (sndVal ↥S (left U)) (left T)) δ (Real.log N) := by
  have hn := population hS hT hU
  have hinj := add_inj (show Function.Injective (left S) from Subtype.val_injective)
    (show Function.Injective (left T) from Subtype.val_injective)
    (show Function.Injective (left U) from Subtype.val_injective) univ
  refine ⟨hδ,hδ',Real.log_pos (by exact_mod_cast hN),log_bound hN hn ?_,?_,?_⟩
  · simp only [card_univ,Fintype.card_prod,Fintype.card_coe]
    rw [show N^3 = N*N*N by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul sS sU) sT
  · rw [injective_info _ _ _ hinj]
    apply le_trans _ (vol_lower _ _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply gap hN hn _ ((S+T) ×ˢ U)
    · exact fun i _ => mem_product.mpr
        ⟨mem_add.mpr ⟨_,i.1.1.property,_,i.2.property,rfl⟩,i.1.2.property⟩
    · simp only [card_product,Space,card_univ,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
  · apply gap hN hn _ ((S*U) ×ˢ T)
    · exact fun i _ => mem_product.mpr
        ⟨mem_mul.mpr ⟨_,i.1.1.property,_,i.1.2.property,rfl⟩,i.2.property⟩
    · simp only [card_product,Space,card_univ,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
      apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)

 
set_option maxHeartbeats 4000000 in
theorem from_failure (h : Setup δ (Real.log N) c₀ ρ K₀ (2*n+4) d)
    (param : Parameters (allowance δ)) (σ : Λ → F →+* ℂ) (hd : Fintype.card Λ ≤ d)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hN : 1 < N)
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty)
    (nS : (0:F) ∉ S) (nU : (0:F) ∉ U)
    (sS : S.card ≤ N) (sT : T.card ≤ N) (sU : U.card ≤ N)
    (ha : ((S+T).card:ℝ) ≤ (S.card*T.card:ℝ) * (N:ℝ)^(-δ))
    (hm : ((S*U).card:ℝ) ≤ (S.card*U.card:ℝ) * (N:ℝ)^(-δ)) :
    ∃ (A : Type) (p : Space S T U → A),
      Data univ p (fun i => left U i.1.2) σ n (finiteCap K₀ n)
        (bound param) (tolerance param) ρ (allowance δ * Real.log N) := by
  have hx : ∀ i, left S i ≠ (0:F) := fun i he => nS (by rw [← he]; exact i.property)
  have hz : ∀ i, left U i ≠ (0:F) := fun i he => nU (by rw [← he]; exact i.property)
  exact posterior h param σ hd (a := left S) (b := left T) (c := left U)
    Subtype.val_injective Subtype.val_injective Subtype.val_injective hx hz
    (population hS hT hU) (scarcity_of_failure hδ hδ' hN hS hT hU sS sT sU ha hm)

end
end ProductPosterior
end

section
namespace WeightedPlaces
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailPosterior

variable {V : Type} {D τ ρ θ α β W : ℝ} {R : ℕ}
variable {z : Ω → ℤ} {bad : Ω → Prop}

def Live (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (bad : Ω → Prop)
    (R : ℕ) (τ : ℝ) (i : Ω) : Prop :=
  0 < R ∧ ¬ bad i ∧ ∃ j ∈ blocks s p i, ¬bad j ∧ τ * R ≤ distance z i j

def total (S : Finset V) (w : V → ℝ) : ℝ := ∑ v ∈ S, w v

def weight (l : V → ℝ) (r : V → ℕ) (v : V) : ℝ := l v * r v

def energy (S : Finset V) (l : V → ℝ) (f : V → Ω → ℤ) (i j : Ω) :=
  ∑ v ∈ S, l v * distance (f v) i j

def missed (S : Finset V) (w : V → ℝ) (b : V → Ω → Prop) (i : Ω) :=
  ∑ v ∈ S, w v * bit (b v) i

def active (s : Finset Ω) (p : Ω → A) (S : Finset V) (f : V → Ω → ℤ)
    (b : V → Ω → Prop) (r : V → ℕ) (τ : ℝ) (i : Ω) :=
  S.filter fun v => Live s p (f v) (b v) (r v) τ i

variable {f : V → Ω → ℤ} {b : V → Ω → Prop} {r : V → ℕ}
variable {l w : V → ℝ} {S : Finset V}

set_option maxHeartbeats 4000000 in
lemma weight_nonneg (hl : ∀ v ∈ S, 0 ≤ l v) (r : V → ℕ) :
    ∀ v ∈ S, 0 ≤ weight l r v :=
  fun v hv => mul_nonneg (hl v hv) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma energy_nonneg (hl : ∀ v ∈ S, 0 ≤ l v) (f : V → Ω → ℤ) (i j : Ω) :
    0 ≤ energy S l f i j :=
  sum_nonneg fun v hv => mul_nonneg (hl v hv) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma missed_nonneg (hw : ∀ v ∈ S, 0 ≤ w v) (b : V → Ω → Prop) (i : Ω) :
    0 ≤ missed S w b i :=
  sum_nonneg fun v hv => mul_nonneg (hw v hv) (bit_nonneg ..)

set_option maxHeartbeats 4000000 in
lemma live_mass (hv : Variation s p z D τ R) (hr : 0 < R)
    (hb : mass s bad ≤ ρ * s.card) :
    (τ-2*ρ) * s.card ≤ mass s (Live s p z bad R τ) := by
  let P := Live s p z bad R τ
  have h : joined s p (apart R τ z) ≤ joined s p (fun i j =>
      bit P i + bit bad i + bit bad j) := by
    apply joined_mono
    intro i _ j hj he
    unfold apart
    split
    next ht =>
      by_cases hi : bad i
      · have h1 : bit bad i = 1 := by simp [bit,TailWeights.weight,hi]
        linarith [bit_nonneg P i,bit_nonneg bad j]
      by_cases hk : bad j
      · have h1 : bit bad j = 1 := by simp [bit,TailWeights.weight,hk]
        linarith [bit_nonneg P i,bit_nonneg bad i]
      have hp : P i := ⟨hr,hi,j,cell_iff.mpr ⟨hj,he.symm⟩,hk,ht⟩
      have h1 : bit P i = 1 := by simp [bit,TailWeights.weight,hp]
      linarith [bit_nonneg bad i,bit_nonneg bad j]
    next => exact add_nonneg (add_nonneg (bit_nonneg ..) (bit_nonneg ..)) (bit_nonneg ..)
  rw [joined_add,joined_add,joined_left,joined_left,joined_right] at h
  change joined s p _ ≤ mass s P + mass s bad + mass s bad at h
  change _ ≤ mass s P
  linarith [hv.spread hr]

set_option maxHeartbeats 4000000 in
lemma active_sum (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card) :
    (τ-2*ρ) * s.card * total S (weight l r) ≤
      ∑ i ∈ s, total (active s p S f b r τ i) (weight l r) := by
  let P := fun v => Live s p (f v) (b v) (r v) τ
  have he : ∀ i, total (active s p S f b r τ i) (weight l r) =
      ∑ v ∈ S, weight l r v * bit (P v) i := by
    intro i
    simp [total,active,P,bit,TailWeights.weight,sum_filter]
  simp_rw [he]
  rw [sum_comm]
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro v hS
  rw [← mul_sum,mul_comm _ (weight l r v)]
  by_cases hr : 0 < r v
  · exact mul_le_mul_of_nonneg_left (live_mass (hv v hS) hr (hb v hS))
      (weight_nonneg hl r v hS)
  · simp [weight,Nat.eq_zero_of_not_pos hr]

set_option maxHeartbeats 4000000 in
lemma energy_sum (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) :
    joined s p (energy S l f) ≤ D * s.card * total S (weight l r) := by
  unfold energy total
  rw [← joined_sum s p S (fun v i j => l v * distance (f v) i j),mul_sum]
  apply sum_le_sum
  intro v hv'
  rw [joined_mul]
  apply (mul_le_mul_of_nonneg_left (hv v hv').avg (hl v hv')).trans
  exact le_of_eq (by unfold weight; ring)

set_option maxHeartbeats 4000000 in
lemma missed_sum (hw : ∀ v ∈ S, 0 ≤ w v)
    (hb : ∀ v ∈ S, mass s (b v) ≤ ρ*s.card) :
    ∑ i ∈ s, missed S w b i ≤ ρ * s.card * total S w := by
  unfold missed total
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [← mul_sum,mul_comm _ (w v)]
  exact mul_le_mul_of_nonneg_left (hb v hv) (hw v hv)

set_option maxHeartbeats 4000000 in
lemma joined_rows {g h : Ω → Ω → ℝ}
    (he : ∀ i ∈ s, ∑ j ∈ blocks s p i, g i j ≤ ∑ j ∈ blocks s p i, h i j) :
    joined s p g ≤ joined s p h := by
  apply sum_le_sum
  intro a _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',rfl⟩ := cell_iff.mp hi
  exact he i hi'

set_option maxHeartbeats 4000000 in
lemma choose_row {a : Ω → ℝ} {g : Ω → Ω → ℝ} {T : ℝ}
    (h : s.card * T + joined s p g < ∑ i ∈ s, a i) :
    ∃ i ∈ s, co s p i * T + ∑ j ∈ blocks s p i, g i j < co s p i * a i := by
  by_contra! hn
  apply h.not_ge
  rw [← joined_left s p,← joined_const s p,← joined_add]
  apply joined_rows
  intro i hi
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact hn i hi

set_option maxHeartbeats 4000000 in
lemma keep_half (t : Finset Ω) (g : Ω → ℝ) (hg : ∀ i ∈ t, 0 ≤ g i)
    (h : ∑ i ∈ t, g i ≤ t.card * W) (hW : 0 < W) :
    ∃ u ⊆ t, t.card ≤ 2*u.card ∧ ∀ j ∈ u, g j ≤ 2*W := by
  let P := fun i => g i ≤ 2*W
  let a := t.filter P
  let b := t.filter (fun i => ¬ P i)
  have hb : (b.card:ℝ) * (2*W) ≤ t.card * W := by
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show b ⊆ t from filter_subset _ _)
      (fun i hi _ => hg i hi))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
  have hk : 2*b.card ≤ t.card := by
    have h' : 2*(b.card:ℝ) ≤ t.card := le_of_mul_le_mul_right (by linarith) hW
    exact_mod_cast h'
  have hc : a.card + b.card = t.card := card_filter_add_card_filter_not P
  exact ⟨a,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩

set_option maxHeartbeats 4000000 in
lemma live_nontrivial (h : Live s p z bad R τ i) (hi : i ∈ s) (ht : 0 < τ) :
    co s p i ≠ 1 := by
  obtain ⟨hr,_,j,hj,_,hd⟩ := h
  intro hone
  have hc : (blocks s p i).card = 1 := by
    change ((blocks s p i).card:ℝ) = 1 at hone
    exact_mod_cast hone
  have he := card_le_one.mp hc.le i (cell_iff.mpr ⟨hi,rfl⟩) j hj
  have hp : 0 < τ * R := by positivity
  simp [distance,he] at hd
  exact hp.not_ge hd

set_option maxHeartbeats 4000000 in
lemma nontrivial_of_vol (h : 0 < vol s p) : ∃ i ∈ s, co s p i ≠ 1 := by
  by_contra! he
  apply h.ne'
  exact sum_eq_zero fun i hi => by rw [he i hi,Real.log_one]

set_option maxHeartbeats 4000000 in
lemma zero_weight (h : total S (weight l r) = 0)
    (hl : ∀ v ∈ S, 0 < l v) : ∀ v ∈ S, r v = 0 := by
  have hw := weight_nonneg (fun v hv => (hl v hv).le) r
  intro v hv
  have ht := (sum_eq_zero_iff_of_nonneg hw).mp h v hv
  by_contra hn
  have hp : 0 < weight l r v := mul_pos (hl v hv) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  exact hp.ne' ht

set_option maxHeartbeats 4000000 in
lemma available (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card)
    (ha : 0 ≤ α) (hc : 0 ≤ β)
    (h : θ + α*D + β*ρ < τ-2*ρ) (hs : (0:ℝ) < s.card)
    (hW : 0 < total S (weight l r)) :
    ∃ i ∈ s, co s p i * (θ * total S (weight l r)) + ∑ j ∈ blocks s p i,
        (α * energy S l f i j + β * missed S (weight l r) b j) <
      co s p i * total (active s p S f b r τ i) (weight l r) := by
  apply choose_row
  apply lt_of_lt_of_le _ (active_sum hv hl hb)
  rw [joined_add,joined_mul,joined_mul,joined_right]
  have h1 := mul_le_mul_of_nonneg_left (energy_sum hv hl) ha
  have h2 := mul_le_mul_of_nonneg_left (missed_sum (weight_nonneg hl r) hb) hc
  have h3 := mul_lt_mul_of_pos_right h (mul_pos hs hW)
  linarith

set_option maxHeartbeats 4000000 in
lemma total_sub {U : Finset V} (h : U ⊆ S) (hw : ∀ v ∈ S, 0 ≤ w v) :
    total U w ≤ total S w :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hw i hi)

set_option maxHeartbeats 4000000 in
lemma active_subset (s : Finset Ω) (p : Ω → A) (S : Finset V) (f : V → Ω → ℤ)
    (b : V → Ω → Prop) (r : V → ℕ) (τ : ℝ) (i : Ω) :
    active s p S f b r τ i ⊆ S := filter_subset _ _

 
set_option maxHeartbeats 4000000 in
theorem extract (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 < l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card)
    (ha : 0 ≤ α) (hc : 0 ≤ β) (ht : 0 < τ) (hθ : 0 < θ)
    (h : θ + α*D + β*ρ < τ-2*ρ) (hp : 0 < vol s p) :
    ∃ i ∈ s, co s p i ≠ 1 ∧
      θ * total S (weight l r) ≤ total (active s p S f b r τ i) (weight l r) ∧
      ∃ t ⊆ blocks s p i, (blocks s p i).card ≤ 2*t.card ∧
        ∀ j ∈ t, α*energy S l f i j + β*missed S (weight l r) b j ≤
          2 * total S (weight l r) := by
  have h0 := fun v hv => (hl v hv).le
  have hw := weight_nonneg h0 r
  let w := weight l r
  let U := active s p S f b r τ
  obtain ⟨k,hk,hk'⟩ := nontrivial_of_vol hp
  have hs : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨k,hk⟩)
  have ht0 : 0 ≤ total S w := sum_nonneg hw
  rcases ht0.eq_or_lt with he|hW
  · have hr := zero_weight he.symm hl
    refine ⟨k,hk,hk',?_,blocks s p k,Subset.rfl,by omega,?_⟩
    · rw [← he,mul_zero]
      exact sum_nonneg fun v hv => hw v (active_subset _ _ _ _ _ _ _ _ hv)
    intro j hj
    obtain ⟨hj,hjk⟩ := cell_iff.mp hj
    have h1 : energy S l f k j = 0 := by
      apply sum_eq_zero
      intro v hS
      rw [distance,(hv v hS).exactZero (hr v hS) k hk j hj hjk.symm]
      simp
    have h2 : missed S (weight l r) b j = 0 := by
      apply sum_eq_zero
      intro v hS
      simp [weight,hr v hS]
    rw [← he,h1,h2]
    simp
  obtain ⟨i,hi,hh⟩ := available hv h0 hb ha hc h hs hW
  let g : Ω → ℝ := fun j => α*energy S l f i j + β*missed S w b j
  have hg : ∀ j, 0 ≤ g j := fun j => add_nonneg
    (mul_nonneg ha (energy_nonneg h0 f i j)) (mul_nonneg hc (missed_nonneg hw b j))
  have hx : θ*total S w < total (U i) w := by
    apply lt_of_mul_lt_mul_left _ (co_pos hi p).le
    exact lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg
      (s := blocks s p i) (fun j _ => hg j))) hh
  have hn : (U i).Nonempty := by
    have hp := (mul_pos hθ hW).trans hx
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [he,total] at hp
  obtain ⟨v,hv'⟩ := hn
  have hne := live_nontrivial (mem_filter.mp hv').2 hi ht
  refine ⟨i,hi,hne,hx.le,keep_half _ g (fun j _ => hg j) ?_ hW⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (total_sub (active_subset s p S f b r τ i) hw) (co_pos hi p).le)
  exact (le_add_of_nonneg_left (mul_nonneg (co_pos hi p).le
    (mul_pos hθ hW).le)).trans hh.le

end
end WeightedPlaces
end

section
namespace ResidueSupport
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ProductPosterior LocalSumProduct LocalRefinement
open FiniteScales (Val)
open WeightedPlaces
open NumberField IsDedekindDomain
open scoped NumberField

variable {F : Type} [Field F] [NumberField F]
variable {Z : Ω → F} {n M d : ℕ} {D τ ρ L θ α β C₀ : ℝ}

abbrev Place (F : Type) [Field F] [NumberField F] := HeightOneSpectrum (𝓞 F)
abbrev Emb (F : Type) [Field F] [NumberField F] := F →+* ℂ

def valAt (v : Place F) : Val F := v.valuation F
def logSize (v : Place F) := Real.log (Ideal.absNorm v.asIdeal)
def placeOrd (v : Place F) (x : F) : ℤ := ord (valAt v) x
def cost (S : Finset (Place F)) (x : F) :=
  ∑ v ∈ S, logSize v * ((placeOrd v x).natAbs : ℝ)
def wt (U : Finset (Place F)) (r : Place F → ℕ) :=
  total U (WeightedPlaces.weight logSize r)
def Close (v : Place F) (h : ℝ) (x : F) (R : Finset F) : Prop :=
  ∃ t ∈ R, ∃ g : ℤ, h ≤ (g:ℝ) ∧ Rel (valAt v) g x t

def exceptions (U : Finset (Place F)) (r : Place F → ℕ) (n : ℕ) (θ : ℝ)
    (x : F) (R : Place F → Finset F) :=
  U.filter (fun v => ¬ Close v (n*θ*r v) x (R v))

structure Lists (E : Finset F) (d n M : ℕ) (C₀ θ : ℝ)
    (S U : Finset (Place F)) (r : Place F → ℕ) (R : Place F → Finset F) : Prop where
  sub : U ⊆ S
  pos : ∀ v ∈ U, 0 < r v
  large : θ * wt S r ≤ wt U r
  nz : (0:F) ∉ E
  arch : ∀ x ∈ E, ∀ σ : F →+* ℂ, ‖σ x‖ ≤ 2
  units : ∀ x ∈ E, ∀ v ∉ S, placeOrd v x = 0
  height : ∀ x ∈ E, cost S x ≤ C₀ * wt S r
  centres : ∀ v ∈ U, (0:F) ∉ R v ∧ (R v).card ≤ M
  errors : ∀ x ∈ E, 16 * d * wt (exceptions U r n θ x R) r ≤ wt U r

set_option maxHeartbeats 4000000 in
lemma logSize_pos (v : Place F) : 0 < logSize v := by
  apply Real.log_pos
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

set_option maxHeartbeats 4000000 in
lemma logSize_lower (v : Place F) : Real.log 2 ≤ logSize v := by
  apply Real.log_le_log (by norm_num)
  exact_mod_cast (show 2 ≤ Ideal.absNorm v.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm v)

set_option maxHeartbeats 4000000 in
lemma placeOrd_div (v : Place F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrd v (x/y) = placeOrd v x - placeOrd v y := by
  have he := ord_mul (valAt v) (x/y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at he
  unfold placeOrd
  omega

set_option maxHeartbeats 4000000 in
lemma cost_ratio (S : Finset (Place F)) (hi : Z i ≠ 0) (hj : Z j ≠ 0) :
    cost S (Z j/Z i) = energy S logSize (fun v k => placeOrd v (Z k)) i j := by
  apply sum_congr rfl
  intro v _
  rw [placeOrd_div v hj hi,← neg_sub (placeOrd v (Z i)) (placeOrd v (Z j)),Int.natAbs_neg]
  rfl

set_option maxHeartbeats 4000000 in
lemma finite_integral {x : 𝓞 F} (hx : x ≠ 0) :
    {v : Place F | valAt v (algebraMap (𝓞 F) F x) ≠ 1}.Finite := by
  have h : Ideal.span ({x} : Set (𝓞 F)) ≠ 0 := by
    simpa only [Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot] using hx
  apply (Ideal.finite_factors h).subset
  intro v hv
  apply Ideal.dvd_span_singleton.mpr
  by_contra hn
  exact hv ((IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem v).mpr hn)

set_option maxHeartbeats 4000000 in
lemma support_finite {x : F} (hx : x ≠ 0) :
    {v : Place F | placeOrd v x ≠ 0}.Finite := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have ha : a ≠ 0 := fun he => hx (by rw [he]; simp)
  have hb : b ≠ 0 := fun he => hx (by rw [he]; simp)
  apply ((finite_integral ha).union (finite_integral hb)).subset
  intro v hv
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hn
  apply hv
  simp [placeOrd,ord,map_div₀,hn.1,hn.2]

set_option maxHeartbeats 4000000 in
lemma support (s : Finset Ω) (Z : Ω → F) (hn : ∀ i ∈ s, Z i ≠ 0) :
    ∃ S : Finset (Place F), ∀ i ∈ s, ∀ v ∉ S, placeOrd v (Z i) = 0 := by
  have h := s.finite_toSet.biUnion (t := fun i => {v : Place F | placeOrd v (Z i) ≠ 0})
    (fun i hi => support_finite (hn i hi))
  refine ⟨h.toFinset,?_⟩
  intro i hi v hv
  by_contra he
  exact hv (h.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨i,hi,he⟩))

variable {v : Place F} {r : Place F → ℕ} {S U : Finset (Place F)}
variable {b : Place F → Ω → Prop} {R : Place F → Finset F}

def digits (Z : Ω → F) (v : Place F) (j : Ω) := placeOrd v (Z j)

def Local (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (n : ℕ)
    (i : Ω) (v : Place F) (bad : Ω → Prop) (V : Finset F) : Prop :=
  ∀ j ∈ blocks s p i, ¬bad j → ∀ u ∈ blocks s p i, ¬bad u →
    ∀ w ∈ blocks s p i, ¬bad w → ∀ g : ℤ, 0 < g →
      g ≤ (n:ℤ) * (digits Z v w - digits Z v u) → ∃ t ∈ V, Rel (valAt v) g (Z j) t

set_option maxHeartbeats 4000000 in
lemma depth_bound {a b : ℤ} {k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (ht : 0 < θ) (hp : θ ≤ τ) (he : τ*k ≤ ((a-b).natAbs:ℝ)) :
    0 < (n:ℤ) * ((a-b).natAbs:ℤ) ∧
    (n:ℝ)*θ*k ≤ (↑((n:ℤ) * ((a-b).natAbs:ℤ)):ℝ) := by
  have h0 := (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg k)).trans he
  have h1 : (0:ℝ) < (a-b).natAbs := (mul_pos ht (Nat.cast_pos.mpr hk)).trans_le h0
  have hn' : 0 < (a-b).natAbs := Nat.cast_pos.mp h1
  constructor
  · positivity
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
lemma live_close (hn : 0 < n) (ht : 0 < θ) (hp : θ ≤ τ) (hz : Z i ≠ 0)
    (hh : Local s p Z n i v (b v) (R v))
    (hl : Live s p (digits Z v) (b v) (r v) τ i) (hi : i ∈ s)
    (hj : j ∈ blocks s p i) (hb : ¬b v j) :
    Close v (n*θ*r v) (Z j/Z i) ((R v).image (fun t => t/Z i)) := by
  obtain ⟨hr,bi,k,hk,bk,hh'⟩ := hl
  let g : ℤ := (n:ℤ) * ((digits Z v i-digits Z v k).natAbs:ℤ)
  have hg := depth_bound (a := digits Z v i) (b := digits Z v k) hn hr ht hp hh'
  have hi' : i ∈ blocks s p i := cell_iff.mpr ⟨hi,rfl⟩
  have h : ∃ t ∈ R v, Rel (valAt v) g (Z j) t := by
    rcases le_total (digits Z v i) (digits Z v k) with h|h
    · apply hh j hj hb i hi' bi k hk bk g hg.1
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      omega
    · apply hh j hj hb k hk bk i hi' bi g hg.1
      apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg n)
      omega
  obtain ⟨t,hR,he⟩ := h
  refine ⟨t/Z i, mem_image_of_mem _ hR,g,hg.2,?_⟩
  unfold LocalSumProduct.Rel
  rw [div_div_div_cancel_right₀ hz]
  exact he

structure Budget (D τ θ α β ρ : ℝ) (d : ℕ) : Prop where
  theta : 0 < θ
  theta_le : θ ≤ τ
  a : 0 < α
  b : 0 < β
  expensive : 32*d ≤ θ*β
  small : θ + α*D + β*ρ < τ-2*ρ

set_option maxHeartbeats 4000000 in
lemma Budget.control {E X Y W : ℝ} (h : Budget D τ θ α β ρ d)
    (hE : 0 ≤ E) (hX : 0 ≤ X)
    (hy : θ*W ≤ Y) (hc : α*E+β*X ≤ 2*W) :
    E ≤ (2/α)*W ∧ 16*d*X ≤ Y := by
  constructor
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h.a).mpr
    linarith [mul_nonneg h.b.le hX]
  · have hx : β*X ≤ 2*W := by linarith [mul_nonneg h.a.le hE]
    linarith [mul_le_mul_of_nonneg_left hx h.theta.le,
      mul_le_mul_of_nonneg_right h.expensive hX]

set_option maxHeartbeats 4000000 in
lemma exception_cost {x : F}
    (hu : U ⊆ S) (hm : ∀ v ∈ U, ¬ b v j → Close v (n*θ*r v) x (R v)) :
    wt (exceptions U r n θ x R) r ≤
      missed S (WeightedPlaces.weight logSize r) b j := by
  let w := WeightedPlaces.weight logSize r
  have hw : ∀ v, 0 ≤ w v := fun v =>
    mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)
  let T := exceptions U r n θ x R
  have ht : T ⊆ S := (filter_subset _ _).trans hu
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht
    (f := fun v => w v * bit (b v) j) (fun v _ _ => mul_nonneg (hw v) (bit_nonneg ..)))
  apply sum_le_sum
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have h : b v j := by by_contra hn; exact he (hm v hv hn)
  simp [w,bit,TailWeights.weight,h]

abbrev All (s : Finset Ω) (p : Ω → A) (Z : Ω → F) (n M : ℕ) (D τ ρ L : ℝ) :=
  Data s p Z (fun σ : F →+* ℂ => σ) n M D τ ρ L

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma exact_card {t : Finset Ω} (h : All s p Z n M D τ ρ L)
    (hi : i ∈ s) (ht : t ⊆ blocks s p i) :
    (t.image (fun j => Z j/Z i)).card = t.card := by
  apply card_image_of_injOn
  intro u hu w hw he
  obtain ⟨hu',eu⟩ := cell_iff.mp (ht hu)
  obtain ⟨hw',ew⟩ := cell_iff.mp (ht hw)
  exact h.inj u hu' w hw' (Prod.ext (eu.trans ew.symm) ((div_left_inj' (h.nz i hi)).mp he))

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma arch_cover (h : All s p Z n M D τ ρ L)
    (hi : i ∈ s) (hj : j ∈ blocks s p i) (σ : F →+* ℂ) :
    ‖σ (Z j/Z i)‖ ≤ 2 := by
  obtain ⟨hj,he⟩ := cell_iff.mp hj
  rw [map_div₀]
  exact (InfiniteScales.index_ratio ((map_ne_zero σ).mpr (h.nz _ hj))
    ((map_ne_zero σ).mpr (h.nz _ hi)) (congrFun (h.arch j hj i hi he) σ)).2

set_option maxHeartbeats 4000000 in
lemma local_data (h : All s p Z n M D τ ρ L) :
    ∃ (b : Place F → Ω → Prop) (r : Place F → ℕ),
    (∀ v, mass s (b v) ≤ ρ*s.card) ∧
    (∀ v, TailPosterior.Variation s p (digits Z v) D τ (r v)) ∧
    ∀ i ∈ s, ∃ R : Place F → Finset F, ∀ v, (0:F) ∉ R v ∧ (R v).card ≤ M ∧
      Local s p Z n i v (b v) (R v) := by
  choose b hb using fun v => (h.localInfo (valAt v)).1
  choose r hr using fun v => (h.localInfo (valAt v)).2
  refine ⟨b,r,fun v => (hb v).1,hr,?_⟩
  intro i hi
  choose R hR using fun v => (hb v).2 i hi
  exact ⟨R,hR⟩

def HasLists (E : Finset F) (d n M : ℕ) (C₀ θ : ℝ) :=
  ∃ S U r R, Lists E d n M C₀ θ S U r R

 
set_option maxHeartbeats 4000000 in
theorem extract_lists (h : All s p Z n M D τ ρ L) (hn : 0 < n)
    (a : Budget D τ θ α β ρ d) :
    ∃ E : Finset F, L ≤ Real.log (2 * (E.card:ℝ)) ∧ HasLists E d n M (2/α) θ := by
  obtain ⟨S,hs⟩ := support s Z h.nz
  obtain ⟨b,r,hb,hv,hlist⟩ := local_data h
  obtain ⟨i,hi,hne,hw,t,ht,hcard,hfee⟩ := extract (s := s) (p := p) (S := S)
    (fun v _ => hv v) (fun v _ => logSize_pos v) (fun v _ => hb v)
    a.a.le a.b.le (a.theta.trans_le a.theta_le) a.theta a.small h.positive
  obtain ⟨R,hR⟩ := hlist _ hi
  let U := active s p S (digits Z) b r τ i
  let R' := fun v => (R v).image (fun t => t/Z i)
  let E := t.image (fun j => Z j/Z i)
  have hu : U ⊆ S := filter_subset _ _
  have hnz := h.nz _ hi
  have hwt : θ * wt S r ≤ wt U r := hw
  have hc : ∀ j ∈ t, cost S (Z j/Z i) ≤ (2/α)*wt S r ∧
      16*d*wt (exceptions U r n θ (Z j/Z i) R') r ≤ wt U r := by
    intro j hj
    have hzj := h.nz _ (cell_iff.mp (ht hj)).1
    have hl := fun (v : Place F) (_ : v ∈ S) => (logSize_pos v).le
    obtain ⟨h1,h2⟩ := a.control (energy_nonneg hl (digits Z) i j)
      (missed_nonneg (weight_nonneg hl r) b j) hwt (hfee j hj)
    rw [cost_ratio S hnz hzj]
    refine ⟨h1,le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2⟩
    apply exception_cost hu
    intro v hv bj
    exact live_close hn a.theta a.theta_le hnz (hR v).2.2
      (mem_filter.mp hv).2 hi (ht hj) bj
  refine ⟨E,?_,S,U,r,R',hu,fun v hv => (mem_filter.mp hv).2.1,hwt,?_,?_,?_,?_,?_,?_⟩
  · apply ((h.size i hi).resolve_left hne).trans
    apply Real.log_le_log (co_pos hi p)
    unfold E
    rw [exact_card h hi ht]
    change ((blocks s p i).card:ℝ) ≤ _
    exact_mod_cast hcard
  · intro he
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    exact div_ne_zero (h.nz _ (cell_iff.mp (ht hj)).1) hnz he
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact arch_cover h hi (ht hj)
  · intro x hx v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hj' := (cell_iff.mp (ht hj)).1
    rw [placeOrd_div v (h.nz _ hj') hnz,hs j hj' v hv,hs i hi v hv,sub_zero]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (hc _ hj).1
  · intro v _
    refine ⟨?_,card_image_le.trans (hR v).2.1⟩
    intro he
    obtain ⟨t,ht,he⟩ := mem_image.mp he
    exact div_ne_zero (fun ht' => (hR v).1 (ht' ▸ ht)) hnz he
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact (hc _ hj).2

end
end ResidueSupport
end

section
namespace IntegerDivisors
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}

def bundle (S : Finset (Place F)) (r : Place F → ℕ) : Ideal (𝓞 F) :=
  ∏ v ∈ S, v.asIdeal ^ r v

def divisor (S : Finset (Place F)) (r : Place F → ℕ) := Ideal.absNorm (bundle S r)

set_option maxHeartbeats 4000000 in
lemma divisor_prod (S : Finset (Place F)) (r : Place F → ℕ) :
    divisor S r = ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ r v := by
  simp only [divisor,bundle,map_prod,map_pow]

set_option maxHeartbeats 4000000 in
lemma size_pos (v : Place F) : 0 < Ideal.absNorm v.asIdeal :=
  lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)

set_option maxHeartbeats 4000000 in
lemma divisor_pos (S : Finset (Place F)) (r : Place F → ℕ) : 0 < divisor S r := by
  rw [divisor_prod]
  exact prod_pos fun v _ => pow_pos (size_pos v) _

set_option maxHeartbeats 4000000 in
lemma log_divisor (S : Finset (Place F)) (r : Place F → ℕ) :
    Real.log (divisor S r) = wt S r := by
  rw [divisor_prod,Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro v _
    rw [Nat.cast_pow,Real.log_pow,mul_comm]
    rfl
  intro v _
  exact Nat.cast_ne_zero.mpr (pow_pos (size_pos v) _).ne'

set_option maxHeartbeats 4000000 in
lemma wt_nonneg (S : Finset (Place F)) (r : Place F → ℕ) : 0 ≤ wt S r :=
  sum_nonneg (WeightedPlaces.weight_nonneg (fun v _ => (logSize_pos v).le) r)

set_option maxHeartbeats 4000000 in
lemma wt_scale (S : Finset (Place F)) (r : Place F → ℕ) (m : ℕ) :
    wt S (fun v => m*r v) = m * wt S r := by
  unfold wt WeightedPlaces.total WeightedPlaces.weight
  rw [mul_sum]
  exact sum_congr rfl (fun v _ => by push_cast;ring)

set_option maxHeartbeats 4000000 in
lemma divisor_mem (v : Place F) (hv : v ∈ S) (r : Place F → ℕ) :
    (divisor S r : 𝓞 F) ∈ v.asIdeal ^ r v := by
  have h : v.asIdeal ^ r v ∣ bundle S r := dvd_prod_of_mem _ hv
  exact Ideal.le_of_dvd h (Ideal.absNorm_mem _)

set_option maxHeartbeats 4000000 in
lemma divisor_bound (v : Place F) (hv : v ∈ S) (r : Place F → ℕ) :
    valAt v (divisor S r : F) ≤ WithZero.exp (-(r v:ℤ)) := by
  have h := (v.intValuation_le_pow_iff_mem (divisor S r : 𝓞 F) (r v)).mpr
    (divisor_mem v hv r)
  rw [← v.valuation_of_algebraMap (K := F)] at h
  simpa [valAt] using h

set_option maxHeartbeats 4000000 in
lemma nat_le_one (v : Place F) (m : ℕ) : valAt v (m:F) ≤ 1 := by
  simpa [valAt] using v.valuation_le_one (K := F) (m : 𝓞 F)

set_option maxHeartbeats 4000000 in
lemma int_le_one (v : Place F) (m : ℤ) : valAt v (m:F) ≤ 1 := by
  simpa [valAt] using v.valuation_le_one (K := F) (m : 𝓞 F)

set_option maxHeartbeats 4000000 in
lemma integral_of_local (x : F) (h : ∀ v : Place F, valAt v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨a,rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x h
  exact a.property

set_option maxHeartbeats 4000000 in
lemma common_bound {m : ℕ} (hm : 0 < m) (hd : Module.finrank ℚ F ≤ d)
    (h : ∀ v ∈ S, valAt v (m:F) ≤ WithZero.exp (-(r v:ℤ))) :
    wt S r ≤ d * Real.log m := by
  have hmem : (m : 𝓞 F) ∈ bundle S r := by
    unfold bundle
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · apply Ideal.mem_iInf.mpr
      intro v
      apply Ideal.mem_iInf.mpr
      intro hv
      apply (v.intValuation_le_pow_iff_mem _ _).mp
      rw [← v.valuation_of_algebraMap (K := F)]
      simpa [valAt] using h v hv
    · exact fun v _ w _ hn => (v.isCoprime_of_ne w hn).pow
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hdiv
  have hle : divisor S r ≤ m^d :=
    (Nat.le_of_dvd (pow_pos hm _) hdiv).trans (Nat.pow_le_pow_right hm hd)
  have hp := Real.log_le_log (Nat.cast_pos.mpr (divisor_pos S r) :
    (0:ℝ) < divisor S r) (Nat.cast_le.mpr hle)
  rwa [log_divisor,Nat.cast_pow,Real.log_pow] at hp

set_option maxHeartbeats 4000000 in
lemma times_small {a : F} {k : ℤ}
    (ha : valAt v a ≤ WithZero.exp (-k)) (hx : x ≠ 0)
    (hk : -placeOrd v x ≤ k) : valAt v (a*x) ≤ 1 := by
  rw [map_mul]
  apply (mul_le_mul_of_nonneg_right ha zero_le).trans
  rw [← exp_ord _ _ hx,← WithZero.exp_add,← WithZero.exp_zero,
    WithZero.exp_le_exp]
  change -k + -placeOrd v x ≤ 0
  omega

set_option maxHeartbeats 4000000 in
lemma remove_denominator (hx : x ≠ 0) (hs : ∀ v ∉ S, placeOrd v x = 0) :
    ∃ m : ℕ, 0 < m ∧ Real.log m = cost S x ∧ IsIntegral ℤ ((m:F)*x) := by
  let r := fun v => (placeOrd v x).natAbs
  refine ⟨divisor S r,divisor_pos _ _,log_divisor _ _,integral_of_local _ ?_⟩
  intro v
  by_cases hv : v ∈ S
  · apply times_small (divisor_bound v hv r) hx
    unfold r
    omega
  · apply times_small (k := 0) _ hx (by rw [hs v hv,neg_zero])
    rw [neg_zero,WithZero.exp_zero]
    exact nat_le_one v _

set_option maxHeartbeats 4000000 in
lemma one_le_weight (h : 0 < wt S r) : Real.log 2 ≤ wt S r := by
  rw [← log_divisor] at h ⊢
  have hp := (Real.log_pos_iff (Nat.cast_nonneg _)).mp h
  have hn : 2 ≤ divisor S r := by
    have : 1 < divisor S r := by exact_mod_cast hp
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

set_option maxHeartbeats 4000000 in
lemma denominator (h : Lists E d n M C θ S U r R) (hx : x ∈ E) :
    ∃ m : ℕ, 0 < m ∧ Real.log m ≤ C*wt S r ∧ IsIntegral ℤ ((m:F)*x) := by
  obtain ⟨m,hm,he,hi⟩ := remove_denominator (fun hx' => h.nz (hx' ▸ hx)) (h.units x hx)
  exact ⟨m,hm,he.le.trans (h.height x hx),hi⟩

end
end IntegerDivisors
end

section
namespace SmallBasis
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors
variable {ι : Type} {V : Submodule ℚ F} {b : ι → F} {H : ℝ}

def spanOf (b : ι → F) := Submodule.span ℚ (Set.range b)
def Preserves (V : Submodule ℚ F) (x : F) := ∀ z ∈ V, x*z ∈ V
def Generated (E : Finset F) (x : F) :=
  ∀ V : Submodule ℚ F, (∀ z ∈ E, Preserves V z) → Preserves V x

structure Frame (b : ι → F) (E : Finset F) (H : ℝ) : Prop where
  independent : LinearIndependent ℚ b
  integral : ∀ i, IsIntegral ℤ (b i)
  arch : ∀ i, ∀ σ : F →+* ℂ, ‖σ (b i)‖ ≤ Real.exp H
  one : (1:F) ∈ spanOf b
  covers : ∀ x ∈ E, x ∈ spanOf b
  closed : ∀ i, Preserves (spanOf b) (b i)

set_option maxHeartbeats 4000000 in
lemma in_span (b : ι → F) (i : ι) : b i ∈ spanOf b :=
  Submodule.subset_span ⟨i,rfl⟩

set_option maxHeartbeats 4000000 in
lemma preserve_iff (b : ι → F) (x : F) :
    Preserves (spanOf b) x ↔ ∀ i, x*b i ∈ spanOf b := by
  refine ⟨fun h i => h _ (in_span b i),?_⟩
  intro h z hz
  refine Submodule.span_induction (p := fun a _ => x*a ∈ spanOf b) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    exact h i
  · simp
  · intro a c _ _ ha hc
    rw [mul_add]
    exact (spanOf b).add_mem ha hc
  · intro t a _ ha
    rw [mul_smul_comm]
    exact (spanOf b).smul_mem t ha

set_option maxHeartbeats 4000000 in
lemma Frame.products (h : Frame b E H) {z x : F} (hz : z ∈ spanOf b)
    (hx : x ∈ spanOf b) : z*x ∈ spanOf b := by
  rw [mul_comm]
  exact (preserve_iff b x).mpr (fun i => by rw [mul_comm]; exact h.closed i x hx) z hz

set_option maxHeartbeats 4000000 in
lemma scaled_generated (n : ℕ) (hx : x ∈ E) (g : Generated E y) :
    Generated E ((n:F)*x*y) := by
  intro V h z hz
  rw [mul_assoc,mul_assoc]
  have he := h x hx _ (g V h z hz)
  simpa [nsmul_eq_mul] using V.toAddSubmonoid.nsmul_mem he n

set_option maxHeartbeats 4000000 in
lemma scaled_out (hm : 0 < n) (h : x*y ∉ V) : (n:F)*x*y ∉ V := by
  intro he
  have hk := V.smul_mem ((n:ℚ)⁻¹) he
  have hp : (n:F) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Algebra.smul_def,map_inv₀,map_natCast,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hp,
    one_mul] at hk
  exact h hk

def Small (x : F) (H : ℝ) := IsIntegral ℤ x ∧ ∀ σ : F →+* ℂ, ‖σ x‖ ≤ Real.exp H

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma Small.mul {a b : ℝ} (hx : Small x a) (hy : Small y b) : Small (x*y) (a+b) := by
  refine ⟨hx.1.mul hy.1,fun σ => ?_⟩
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (hx.2 _) (hy.2 _) (norm_nonneg _) (Real.exp_pos _).le

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma Small.mono {a b : ℝ} (hx : Small x a) (hab : a ≤ b) : Small x b :=
  ⟨hx.1,fun _ => (hx.2 _).trans (Real.exp_le_exp.mpr hab)⟩

omit [NumberField F] in
set_option maxHeartbeats 4000000 in
lemma small_nat {m : ℕ} (hm : 0 < m) (he : Real.log m ≤ H) :
    Small (m:F) H := by
  refine ⟨isIntegral_natCast _,fun σ => ?_⟩
  simpa [Real.exp_log (Nat.cast_pos.mpr hm : (0:ℝ) < m)] using Real.exp_le_exp.mpr he

set_option maxHeartbeats 4000000 in
lemma source (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hx : x ∈ E) (hW : wt S r ≤ W) :
    ∃ m : ℕ, 0 < m ∧ Real.log m ≤ C*W ∧ Small ((m:F)*x) (C*W+1) := by
  obtain ⟨m,hm,he,hi⟩ := denominator h hx
  have hq := he.trans (mul_le_mul_of_nonneg_left hW hC)
  refine ⟨m,hm,hq,hi,fun σ => ?_⟩
  rw [map_mul,norm_mul,Real.exp_add]
  apply mul_le_mul ((small_nat (F := F) hm hq).2 σ) _ (norm_nonneg _) (Real.exp_pos _).le
  exact (h.arch x hx σ).trans (by linarith [Real.exp_one_gt_d9])

structure Partial (b : ι → F) (E : Finset F) (H : ℝ) : Prop where
  lin : LinearIndependent ℚ b
  small : ∀ i, Small (b i) H
  gen : ∀ i, Generated E (b i)

set_option maxHeartbeats 4000000 in
lemma extend {m : ℕ} {b : Fin (m+1) → F} (h : Partial b E ((m:ℝ)*H))
    (hb : b 0 = 1) (hH : 0 ≤ H)
    (hs : ∀ x ∈ E, ∃ n : ℕ, 0 < n ∧ Small ((n:F)*x) H)
    (hx : ¬ ∀ x ∈ E, Preserves (spanOf b) x) :
    ∃ B : Fin (m+2) → F, Partial B E (((m+1:ℕ):ℝ)*H) ∧ B 0 = 1 := by
  simp only [preserve_iff,not_forall] at hx
  obtain ⟨x,hx,i,hi⟩ := hx
  obtain ⟨t,ht,he⟩ := hs x hx
  let y := (t:F)*x*b i
  let a : Fin (m+2) → F := Fin.snoc b y
  have h1 : a (Fin.last (m+1)) = y := Fin.snoc_last _ _
  have h2 : ∀ j : Fin (m+1), a j.castSucc = b j := Fin.snoc_castSucc _ _
  refine ⟨a,⟨h.lin.finSnoc (scaled_out ht hi),?_,?_⟩, (h2 0).trans hb⟩
  · intro j
    cases j using Fin.lastCases with
    | last =>
      rw [h1]
      exact (he.mul (h.small i)).mono (by push_cast;linarith)
    | cast j =>
      rw [h2]
      exact (h.small j).mono (by push_cast;linarith)
  intro j
  cases j using Fin.lastCases with
  | last =>
    rw [h1]
    exact scaled_generated t hx (h.gen i)
  | cast j =>
    rw [h2]
    exact h.gen j

set_option maxHeartbeats 4000000 in
lemma saturated (hH : 0 ≤ H) (hd : Module.finrank ℚ F ≤ d)
    (hs : ∀ x ∈ E, ∃ n : ℕ, 0 < n ∧ Small ((n:F)*x) H) :
    ∃ m : ℕ, m+1 ≤ d ∧ ∃ b : Fin (m+1) → F,
      Partial b E ((m:ℝ)*H) ∧ b 0 = 1 ∧ ∀ x ∈ E, Preserves (spanOf b) x := by
  by_contra hn
  have h : ∀ m : ℕ, ∃ b : Fin (m+1) → F, Partial b E ((m:ℝ)*H) ∧ b 0 = 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 1,⟨(show LinearIndependent ℚ (fun _ : Fin 1 => (1:F)) from
        linearIndependent_unique_iff.mpr one_ne_zero),?_,?_⟩,rfl⟩
      · intro _
        exact ⟨isIntegral_one,fun σ => by simp⟩
      intro _ V _ x hx
      simpa only [one_mul] using hx
    | succ m ih =>
      obtain ⟨b,hb,he⟩ := ih
      have hm : m+1 ≤ d := by simpa using hb.lin.fintype_card_le_finrank.trans hd
      exact extend hb he hH hs (fun h => hn ⟨m,hm,b,hb,he,h⟩)
  obtain ⟨b,hb,_⟩ := h d
  have hm := hb.lin.fintype_card_le_finrank.trans hd
  simp at hm

set_option maxHeartbeats 4000000 in
theorem make_frame (hH : 0 ≤ H) (hd : Module.finrank ℚ F ≤ d)
    (hs : ∀ x ∈ E, ∃ n : ℕ, 0 < n ∧ Small ((n:F)*x) H) :
    ∃ m : ℕ, m+1 ≤ d ∧ ∃ b : Option (Fin m) → F,
      Frame b E (d*H) ∧ b none = 1 := by
  obtain ⟨m,hm,b,hb,hb0,hx⟩ := saturated hH hd hs
  let e := (finSuccEquiv m).symm
  let f := b ∘ e
  have he : f none = 1 := by simpa [f,e] using hb0
  have heq : spanOf f = spanOf b := by
    unfold spanOf f
    rw [e.surjective.range_comp]
  have h1 : (1:F) ∈ spanOf f := he ▸ in_span f none
  have hx' : ∀ x ∈ E, Preserves (spanOf f) x := by rw [heq]; exact hx
  refine ⟨m,hm,f,⟨hb.lin.comp e e.injective,fun i => (hb.small (e i)).1,?_,h1,?_,?_⟩,he⟩
  · intro i
    exact ((hb.small (e i)).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : m ≤ d)) hH)).2
  · intro x hmem
    simpa only [mul_one] using hx' x hmem 1 h1
  exact fun i => hb.gen _ _ hx'

set_option maxHeartbeats 4000000 in
lemma Frame.reciprocal (h : Frame b E H) (hx : x ∈ spanOf b) (hn : x ≠ 0) :
    ∃ y ∈ spanOf b, x*y = 1 := by
  let T : spanOf b →ₗ[ℚ] spanOf b :=
    (LinearMap.mulLeft ℚ x).restrict (fun _ hy => h.products hx hy)
  have ht : Function.Injective T := by
    intro a c e
    exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val e))
  obtain ⟨y,he⟩ := LinearMap.surjective_of_injective ht ⟨1,h.one⟩
  exact ⟨y,y.property,congrArg Subtype.val he⟩

set_option maxHeartbeats 4000000 in
lemma Frame.separate (h : Frame b E H) (hx : x ∈ spanOf b)
    (ht : ∀ i, Algebra.trace ℚ F (b i*x) = 0) : x = 0 := by
  by_contra hn
  obtain ⟨y,hy,he⟩ := h.reciprocal hx hn
  have hz : Algebra.trace ℚ F (y*x) = 0 := by
    refine Submodule.span_induction (p := fun z _ => Algebra.trace ℚ F (z*x) = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      exact ht i
    · simp
    · intro a c _ _ h1 h2
      rw [add_mul,map_add,h1,h2,zero_add]
    · intro t a _ h1
      rw [smul_mul_assoc,map_smul,h1,smul_zero]
  rw [mul_comm,he,← map_one (algebraMap ℚ F),Algebra.trace_algebraMap,nsmul_eq_mul,
    mul_one] at hz
  exact (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F)) : (0:ℚ) <
    Module.finrank ℚ F).ne' hz

end
end SmallBasis
end
