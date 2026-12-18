import Conjectures.Cuts.Refute9334eef71a968587e1d545ba.Coloring

/-
Coloring construction adapted from Cinna Davis and repository contributors,
https://github.com/1337isnot1337/solved-conjectures
commit dadaaae8c4a91f953740c790566281c5850c27d4, lean/Conjectures/Ruzsa*.
Combined and renamed the density modules for the four-term density proof.
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/


namespace GreenAbsolute

open Finset

variable {F T I : Type*} [Fintype F] [Fintype T] [Fintype I]


theorem avoidForms (w : T → F → ℤ) {J : ℕ} (hJ : Fintype.card T < J) :
    ∃ h : F → Fin J, ∀ t, (∑ f, w t f * (h f : ℤ)) = 0 → ∀ f, w t f = 0 := by
  classical
  have : NeZero J := ⟨by omega⟩
  by_contra! bad
  choose t ht using bad
  let p (a : T) := if h : ∃ f, w a f ≠ 0 then some h.choose else none
  have pick (h : F → Fin J) : ∃ f, p (t h) = some f ∧ w (t h) f ≠ 0 := by
    have e := (ht h).2
    exact ⟨e.choose, by simp [p, e], e.choose_spec⟩
  choose x hp hx using pick
  let enc (a : (F → Fin J) × Fin J) : T × (F → Fin J) :=
    (t a.1, Function.update a.1 (x a.1) a.2)
  have hinj : Function.Injective enc := by
    rintro ⟨h, i⟩ ⟨g, j⟩ he
    obtain ⟨et, eu⟩ : t h = t g ∧ Function.update h (x h) i =
        Function.update g (x g) j := Prod.mk.inj he
    have ex : x h = x g := Option.some.inj (by rw [← hp, ← hp, et])
    rw [← ex] at eu
    have off (f : F) (hf : f ≠ x h) : h f = g f := by
      simpa [Function.update_of_ne hf] using congrFun eu f
    have eq : (∑ f, w (t h) f * (h f : ℤ)) = ∑ f, w (t h) f * (g f : ℤ) := by
      rw [(ht h).1, et, (ht g).1]
    rw [← add_sum_erase _ _ (mem_univ (x h)), ← add_sum_erase univ
      (fun f => w (t h) f * (g f : ℤ)) (mem_univ (x h))] at eq
    have rest : (∑ f ∈ univ.erase (x h), w (t h) f * (h f : ℤ)) =
        ∑ f ∈ univ.erase (x h), w (t h) f * (g f : ℤ) := by
      exact sum_congr rfl fun f hf => by rw [off f (mem_erase.mp hf).1]
    rw [rest] at eq
    have atx : h (x h) = g (x h) := by
      have ec := mul_left_cancel₀ (hx h) (add_right_cancel eq)
      exact Fin.ext (by exact_mod_cast ec)
    exact Prod.ext (funext fun f => if hf : f = x h then hf ▸ atx else off f hf)
      (by simpa using congrFun eu (x h))
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at hcard
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hJ Fintype.card_pos)) hcard


theorem chooseHeights [DecidableEq F] (w : T → I → ℤ) {J : ℕ}
    (hJ : Fintype.card T * Fintype.card F ^ Fintype.card I < J) :
    ∃ h : F → Fin J, ∀ (a : T) (c : I → F),
      (∑ i, w a i * (h (c i) : ℤ)) = 0 → ∀ f, (∑ i with c i = f, w a i) = 0 := by
  classical
  let W (t : T × (I → F)) (f : F) := ∑ i with t.2 i = f, w t.1 i
  obtain ⟨h, hh⟩ := avoidForms W (J := J) (by simpa [Fintype.card_fun] using hJ)
  refine ⟨h, fun a c he => hh (a, c) ?_⟩
  rw [← sum_fiberwise univ c] at he
  refine Eq.trans (sum_congr rfl fun f _ => ?_) he
  simp only [W, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end GreenAbsolute

namespace GreenAbsolute
open Finset Polynomial
variable {I F T : Type*} [Fintype I] [Fintype F] [Fintype T]


theorem interpolationWeights {s : ℕ} (hs : s + 2 ≤ Fintype.card I)
    {a : I → ℤ} (ha : Function.Injective a) :
    ∃ w : I → ℤ, (∀ i, w i ≠ 0) ∧
      ∀ n d : ℤ, (∑ i, w i * (n + a i * d) ^ s) = 0 := by
  classical
  let c (i : I) := ∏ j ∈ univ.erase i, (a i - a j)
  have hc (i : I) : c i ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ha.ne (mem_erase.mp hj).1.symm)
  let D := ∏ i, c i
  let w (i : I) := ∏ j ∈ univ.erase i, c j
  have hw (i : I) : w i * c i = D := prod_erase_mul univ c (mem_univ i)
  refine ⟨w, fun i => prod_ne_zero_iff.mpr fun j _ => hc j, ?_⟩
  intro n d
  let P : ℚ[X] := (C (n : ℚ) + X * C (d : ℚ)) ^ s
  have hdeg : P.natDegree ≤ s := by
    unfold P
    rw [natDegree_pow]
    refine (Nat.mul_le_mul_left s (show (C (n : ℚ) + X * C (d : ℚ)).natDegree ≤ 1 from
      (natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_mul_le.trans (by simp))))).trans_eq (Nat.mul_one _)
  have hv : Function.Injective (fun i => (a i : ℚ)) := Int.cast_injective.comp ha
  have hlt : P.degree < ↑(univ : Finset I).card :=
    degree_le_natDegree.trans_lt (by rw [card_univ]; exact_mod_cast (by omega : P.natDegree < Fintype.card I))
  have e := Lagrange.coeff_eq_sum hv.injOn hlt
  rw [coeff_eq_zero_of_natDegree_lt (by rw [card_univ]; omega)] at e
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_zero, Int.cast_sum, ← mul_zero (D : ℚ), e, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hci : (c i : ℚ) ≠ 0 := by exact_mod_cast hc i
  have he : (D : ℚ) = (w i : ℚ) * c i := by exact_mod_cast (hw i).symm
  rw [he, mul_assoc, show (∏ j ∈ univ.erase i, ((a i : ℚ) - a j)) = (c i : ℚ) by
    simp [c], mul_div_cancel₀ _ hci]
  simp [P, mul_comm]


theorem verticalRelation (w : I → ℤ) (z : I → ℤ) (hz : (∑ i, w i * z i) = 0)
    (N : ℕ) :
    ∃ b : ℤ, (∑ i, (w i : ℝ) * Int.fract ((z i : ℝ) / N)) = b := by
  refine ⟨-∑ i, w i * ⌊(z i : ℝ) / N⌋, ?_⟩
  simp only [Int.fract, mul_sub, sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← sum_mul,
    Int.cast_neg, Int.cast_sum, Int.cast_mul]
  have h : (∑ i, (w i : ℝ) * z i) = 0 := by exact_mod_cast hz
  rw [h, zero_mul, zero_sub]


theorem heightSum_zero {J : ℕ} {D : ℤ} {α : ℝ} (w : I → ℤ) (h : I → Fin J)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (y : I → ℝ) (hy : ∀ i, y i ∈ Set.Ico ((h i : ℝ) / D) ((h i : ℝ) / D + α))
    (hr : ∃ b : ℤ, (∑ i, (w i : ℝ) * y i) = b) :
    (∑ i, w i * (h i : ℤ)) = 0 := by
  obtain ⟨b, hb⟩ := hr
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let S := ∑ i, w i * (h i : ℤ)
  have hS : |S| < D := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hsize)
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((h i).val : ℤ))]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h i).isLt.le) (abs_nonneg _)
  have e : D * b - S = 0 := by
    apply Int.abs_lt_one_iff.mp
    suffices |(D : ℝ) * b - (S : ℝ)| < 1 by exact_mod_cast this
    have eq : (D : ℝ) * b - (S : ℝ) = ∑ i, (w i : ℝ) * (D * y i - (h i : ℝ)) := by
      rw [← hb, mul_sum]
      simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [eq]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ hsmall)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have h₀ := (div_le_iff₀ hd).mp (hy i).1
    have h₁ := (lt_div_iff₀ hd).mp (show y i - α < (h i : ℝ) / D by linarith [(hy i).2])
    rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ (D : ℝ) * y i - (h i : ℝ))]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  rw [← sub_eq_zero.mp e] at hS
  rw [abs_mul, abs_of_pos hD] at hS
  have hzero := Int.abs_lt_one_iff.mp (lt_of_mul_lt_mul_left (hS.trans_eq (mul_one D).symm) hD.le)
  exact (sub_eq_zero.mp e).symm.trans (by rw [hzero, mul_zero])

end GreenAbsolute

noncomputable section
namespace GreenAbsolute

def bin (B : ℕ) (x : ℝ) : Fin (B+1) :=
  ⟨⌊B * Int.fract x⌋₊, by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg B) (Int.fract_nonneg _))).mpr
    push_cast
    exact (mul_le_of_le_one_right (Nat.cast_nonneg B) (Int.fract_lt_one x).le).trans_lt
      (lt_add_one _)⟩

theorem bin_close {B : ℕ} {x y : ℝ} (h : bin B x = bin B y) :
    (B : ℝ) * |Int.fract x - Int.fract y| < 1 := by
  have e : ⌊B * Int.fract x⌋₊ = ⌊B * Int.fract y⌋₊ := congrArg Fin.val h
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B), ← abs_mul, mul_sub, abs_sub_lt_iff]
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract x)
  have hy' := Nat.lt_floor_add_one ((B : ℝ) * Int.fract y)
  rw [e] at hx hx'
  constructor <;> linarith


theorem bin_step {H L : ℕ} {q : ℤ} {x y t : ℝ} (hq : 0 < q) (hd : q ∣ (L : ℤ))
    (he : x - y = q * t) (hb : bin (4*H*L) x = bin (4*H*L) y) :
    ∃ k : ℤ, (H : ℝ) * |L * t - k| < 1 / 4 := by
  obtain ⟨p, hp⟩ := hd
  have hp' : (L : ℝ) = q * (p : ℝ) := by exact_mod_cast hp
  have hp0 : 0 ≤ (p : ℝ) := nonneg_of_mul_nonneg_right
    (hp' ▸ Nat.cast_nonneg L : (0 : ℝ) ≤ q * (p : ℝ)) (by exact_mod_cast hq)
  have hpl : (p : ℝ) ≤ L := by
    rw [hp']
    exact le_mul_of_one_le_left hp0 (by exact_mod_cast (show 1 ≤ q by omega))
  refine ⟨p * (⌊x⌋ - ⌊y⌋), ?_⟩
  have e : L * t - ((p * (⌊x⌋ - ⌊y⌋) : ℤ) : ℝ) = p * (Int.fract x - Int.fract y) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_sub, hp']
    linarith only [congrArg (fun r : ℝ => (p : ℝ) * r) he]
  rw [e, abs_mul, abs_of_nonneg hp0]
  have h := bin_close hb
  push_cast at h
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpl
    (abs_nonneg (Int.fract x - Int.fract y))) (Nat.cast_nonneg (α := ℝ) H)
  linarith

def shift (b : Bool) : ℝ := if b then 1 / 2 else 0

private theorem middle (z : ℝ) :
    ∃ b, 1 / 4 ≤ Int.fract (z + shift b) ∧ Int.fract (z + shift b) ≤ 3 / 4 := by
  have h0 := Int.fract_nonneg z
  have h1 := Int.fract_lt_one z
  by_cases hlo : Int.fract z < 1 / 4
  · refine ⟨true, ?_⟩
    have e : Int.fract (z + shift true) = Int.fract z + 1 / 2 := by
      simp only [shift, ite_true]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, ⌊z⌋, ?_⟩
      linarith [Int.fract_add_floor z]
    rw [e]; constructor <;> linarith
  by_cases hhi : 3 / 4 < Int.fract z
  · refine ⟨true, ?_⟩
    have e : Int.fract (z + shift true) = Int.fract z - 1 / 2 := by
      simp only [shift, ite_true]
      apply Int.fract_eq_iff.mpr
      refine ⟨by linarith, by linarith, ⌊z⌋ + 1, ?_⟩
      push_cast
      linarith [Int.fract_add_floor z]
    rw [e]; constructor <;> linarith
  exact ⟨false, by simpa [shift] using And.intro (le_of_not_gt hlo) (le_of_not_gt hhi)⟩

theorem chart {H : ℕ} {v : ℝ} (hv : (H : ℝ) * |v| < 1 / 4) (z : ℝ) :
    ∃ b, ∀ a : ℤ, 0 ≤ a → a ≤ H →
      Int.fract (z + shift b + a * v) = Int.fract (z + shift b) + a * v := by
  obtain ⟨b, h₀, h₁⟩ := middle z
  refine ⟨b, fun a ha ha' => ?_⟩
  have h : |(a : ℝ) * v| < 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (by exact_mod_cast ha : (0 : ℝ) ≤ a)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ha') (abs_nonneg v)).trans_lt hv
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊z + shift b⌋, ?_⟩
  linarith [Int.fract_add_floor (z + shift b)]


def digit (L M : ℕ) (b c : Bool) (x : ℝ) : ℤ :=
  ⌊M * Int.fract (L * x + shift b) + shift c⌋

theorem digit_bounds (L M : ℕ) (b c : Bool) (x : ℝ) :
    0 ≤ digit L M b c x ∧ digit L M b c x ≤ M := by
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Int.fract_nonneg (L * x + shift b))
  have h₁ := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) M)
    (Int.fract_lt_one (L * x + shift b)).le
  have hc : 0 ≤ shift c ∧ shift c < 1 := by cases c <;> norm_num [shift]
  unfold digit
  refine ⟨Int.floor_nonneg.mpr (add_nonneg h₀ hc.1), ?_⟩
  apply Int.floor_le_iff.mpr
  push_cast
  linarith [hc.2]

theorem affine_digits {H L M : ℕ} {x t : ℝ} {k l : ℤ}
    (hk : (H : ℝ) * |L*t - k| < 1 / 4)
    (hl : (H : ℝ) * |L*(M*t) - l| < 1 / 4) :
    ∃ b c, ∀ a : ℤ, 0 ≤ a → a ≤ H →
      digit L M b c (x+a*t) = digit L M b c x + a*(l-M*k) := by
  obtain ⟨b, hb⟩ := chart hk (L*x)
  let z := M * Int.fract (L*x + shift b)
  obtain ⟨c, hc⟩ := chart hl z
  refine ⟨b, c, fun a ha ha' => ?_⟩
  have e : Int.fract (L * (x+a*t) + shift b) =
      Int.fract (L*x + shift b) + a*(L*t-k) := by
    rw [← hb a ha ha']
    exact Int.fract_eq_fract.mpr ⟨a*k, by push_cast; ring⟩
  unfold digit
  rw [e]
  have he : M * (Int.fract (L*x + shift b) + a*(L*t-k)) + shift c =
      (z + shift c + a*(L*(M*t)-l)) + ((a*(l-M*k) : ℤ) : ℝ) := by
    unfold z; push_cast; ring
  rw [he, Int.floor_add_intCast]
  have hh := hc a ha ha'
  simp only [Int.fract] at hh
  have hh' : ⌊z + shift c + a * (L * (M * t) - l)⌋ = ⌊z + shift c⌋ :=
    Int.cast_injective (α := ℝ) (by linarith)
  rw [hh']

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute

open Finset

variable {I F : Type*} [Fintype I]


theorem noSingleton [DecidableEq F] (w : I → ℤ) (hw : ∀ i, w i ≠ 0) (c : I → F)
    (hc : ∀ f, (∑ i with c i = f, w i) = 0) (i : I) :
    ∃ j, j ≠ i ∧ c j = c i := by
  by_contra! h
  have e := hc (c i)
  rw [sum_eq_single_of_mem i (by simp) (fun j hj hji =>
    False.elim (h j hji (mem_filter.mp hj).2))] at e
  exact hw i e


def Separates (a : I → ℤ) (M : ℕ) (χ : ℤ → F) : Prop :=
  ∀ u d : ℤ, d ≠ 0 → (∀ i, 0 ≤ u + a i*d ∧ u + a i*d ≤ M) →
    ∃ i, ∀ j, j ≠ i → χ (u+a j*d) ≠ χ (u+a i*d)

abbrev Label (H : ℕ) (F : Type*) :=
  Fin (4*H*H.factorial+1) × Fin (4*H*H.factorial+1) × (Bool → Bool → F)

def label (H M : ℕ) (χ : ℤ → F) (x : ℝ) : Label H F :=
  (bin (4*H*H.factorial) x, bin (4*H*H.factorial) (M*x),
    fun b c => χ (digit H.factorial M b c x))

theorem label_periodic (H M : ℕ) (χ : ℤ → F) (x : ℝ) (z : ℤ) :
    label H M χ (x+z) = label H M χ x := by
  have e (A : ℕ) (u : ℝ) :
      Int.fract (A*(x+z)+u) = Int.fract (A*x+u) :=
    Int.fract_eq_fract.mpr ⟨A*z, by push_cast; ring⟩
  have e' : Int.fract (M*(x+z)) = Int.fract (M*x) := by simpa using e M 0
  simp only [label, bin, digit, Int.fract_add_intCast, e', e]

theorem label_fract (H M : ℕ) (χ : ℤ → F) (x : ℝ) :
    label H M χ (Int.fract x) = label H M χ x := by
  simpa [Int.fract_add_floor] using (label_periodic H M χ (Int.fract x) ⌊x⌋).symm

omit [Fintype I] in

theorem smallStep {H M : ℕ} (hH : 1 ≤ H) {a : I → ℤ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ H) (hinj : Function.Injective a)
    [Nonempty I] {χ : ℤ → F} (hχ : Separates a M χ) (x t : ℝ)
    (hc : ∀ i, ∃ j, j ≠ i ∧ label H M χ (x + a j*t) = label H M χ (x + a i*t)) :
    ∃ k : ℤ, (M : ℝ) * |H.factorial * t - k| < 1 := by
  obtain ⟨i,j,hij,e⟩ : ∃ i j, a i < a j ∧
      label H M χ (x + a j*t) = label H M χ (x + a i*t) := by
    let i := Classical.arbitrary I
    obtain ⟨j,hj,he⟩ := hc i
    rcases lt_or_gt_of_ne (hinj.ne hj) with h | h
    · exact ⟨j,i,h,he.symm⟩
    · exact ⟨i,j,h,he⟩
  have hq : 0 < a j - a i := sub_pos.mpr hij
  have hd : a j - a i ∣ (H.factorial : ℤ) := by
    have h := Nat.dvd_factorial (m := (a j - a i).toNat) (n := H) (by omega)
      (by have := ha i; have := ha j; omega)
    simpa [Int.toNat_of_nonneg hq.le] using (Int.natCast_dvd_natCast.mpr h)
  obtain ⟨k, hk⟩ := bin_step hq hd
    (show (x + a j*t) - (x + a i*t) = ((a j - a i : ℤ) : ℝ)*t by push_cast; ring)
    (congrArg Prod.fst e)
  obtain ⟨l, hl⟩ := bin_step hq hd
    (show M*(x + a j*t) - M*(x + a i*t) = ((a j - a i : ℤ) : ℝ)*(M*t) by push_cast; ring)
    (congrArg (fun z => z.2.1) e)
  obtain ⟨b,c,he⟩ := affine_digits (x := x) hk hl
  have hz : l - M*k = 0 := by
    by_contra hn
    have eq (r : I) := he (a r) (ha r).1 (ha r).2
    obtain ⟨r,hr⟩ := hχ (digit H.factorial M b c x) (l-M*k) hn (fun i => by
      rw [← eq]; exact digit_bounds _ _ _ _ _)
    obtain ⟨s,hs,hes⟩ := hc r
    apply hr s hs
    rw [← eq, ← eq]
    exact congrArg (fun z => z.2.2 b c) hes
  rw [sub_eq_zero.mp hz, Int.cast_mul, Int.cast_natCast,
    show (H.factorial : ℝ)*(M*t) - M*k = M*(H.factorial*t-k) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg M)] at hl
  refine ⟨k, ?_⟩
  apply lt_of_le_of_lt _ (hl.trans (by norm_num : (1 : ℝ)/4 < 1))
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hH)

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset

variable {I F : Type*} [Fintype I] {N : ℕ} [NeZero N]


def sample (s : ℕ) (α : ℝ) (center : ZMod N → UnitAddCircle) (b : ZMod N) :
    Finset (ZMod N) :=
  univ.filter fun n => ‖ZMod.toAddCircle (b * n ^ s) - center n‖ < α / 2

def centers {J : ℕ} (H M : ℕ) (χ : ℤ → F) (h : Label H F → Fin J)
    (D : ℤ) (α : ℝ) (n : ZMod N) : UnitAddCircle :=
  ↑((h (label H M χ ((n.val : ℝ) / N)) : ℝ) / D + α / 2)

theorem label_cast (H M : ℕ) (χ : ℤ → F) (z : ℤ) :
    label H M χ (((z : ZMod N).val : ℝ) / N) = label H M χ ((z : ℝ) / N) := by
  have he := (ZMod.toAddCircle_apply (z : ZMod N)).symm.trans (ZMod.toAddCircle_intCast z)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨m, hm⟩ := he
  rw [zsmul_eq_mul, mul_one] at hm
  rw [show ((z : ZMod N).val : ℝ) / N = (z : ℝ) / N + m by linarith, label_periodic]

theorem verticalLift {J : ℕ} {D : ℤ} {α : ℝ} (w z : I → ℤ)
    (hz : (∑ i, w i * z i) = 0) (g : I → Fin J)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (h : ∀ i, ‖ZMod.toAddCircle (z i : ZMod N) -
      (↑((g i : ℝ) / D + α / 2) : UnitAddCircle)‖ < α / 2) :
    (∑ i, w i * (g i : ℤ)) = 0 := by
  let v (i : I) := Int.fract ((z i : ℝ) / N)
  let m (i : I) := round (v i - ((g i : ℝ) / D + α / 2))
  refine heightSum_zero w g hD hsize hsmall (fun i => v i - m i) ?_ ?_
  · intro i
    have hi := h i
    have hv : ZMod.toAddCircle (z i : ZMod N) = (v i : UnitAddCircle) := by
      rw [ZMod.toAddCircle_intCast, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨⌊(z i : ℝ) / N⌋, by rw [zsmul_eq_mul, mul_one]; unfold v; linarith [Int.fract_add_floor ((z i : ℝ)/N)]⟩
    rw [hv, ← AddCircle.coe_sub, AddCircle.norm_eq, inv_one, one_mul, mul_one] at hi
    obtain ⟨hl,hu⟩ := abs_lt.mp hi
    unfold m
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨b, hb⟩ := verticalRelation w z hz N
    refine ⟨b - ∑ i, w i * m i, ?_⟩
    simp only [mul_sub, sum_sub_distrib, Int.cast_sub, Int.cast_sum, Int.cast_mul]
    rw [← hb]


theorem patternStep [Nonempty I] [DecidableEq F] {H M J s : ℕ} {D : ℤ} {α : ℝ}
    {a : I → ℤ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ H) (hinj : Function.Injective a)
    (hH : 1 ≤ H) {χ : ℤ → F} (hχ : Separates a M χ)
    (w : I → ℤ) (hw : ∀ i, w i ≠ 0)
    (hw' : ∀ n d : ℤ, (∑ i, w i * (n + a i * d) ^ s) = 0)
    (h : Label H F → Fin J) (hh : ∀ c : I → Label H F,
      (∑ i, w i * (h (c i) : ℤ)) = 0 → ∀ f, (∑ i with c i = f, w i) = 0)
    (hD : 0 < D) (hsize : (∑ i, |w i|) * (J : ℤ) < D)
    (hsmall : (∑ i, |(w i : ℝ)|) * (D * α) < 1)
    (b n d : ZMod N)
    (hp : ∀ i, n + a i * d ∈ sample s α (centers H M χ h D α) b) :
    ∃ k : ℤ, (M : ℝ) * |H.factorial * (d.val / (N : ℝ)) - k| < 1 := by
  let x := n.val / (N : ℝ)
  let t := d.val / (N : ℝ)
  let u (i : I) : ℤ := n.val + a i * d.val
  let c (i : I) := label H M χ (x + a i*t)
  let z (i : I) : ℤ := b.val * u i ^ s
  have hz : (∑ i, w i * z i) = 0 := by
    simp only [z, u, mul_left_comm (w _) (b.val : ℤ), ← mul_sum, hw', mul_zero]
  apply smallStep hH ha hinj hχ x t
  apply noSingleton w hw c
  apply hh
  refine verticalLift (N := N) w z hz (fun i => h (c i)) hD hsize hsmall ?_
  intro i
  have eu : (u i : ZMod N) = n + a i*d := by simp [u]
  have ez : (z i : ZMod N) = b * (n + a i*d)^s := by simp [z, eu]
  have ec : c i = label H M χ (((n + a i * d : ZMod N).val : ℝ) / N) := by
    rw [← eu, label_cast]
    simp [c, u, x, t, add_div, mul_div_assoc]
  rw [ez, ec]
  exact (mem_filter.mp (hp i)).2

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] {N : ℕ} [NeZero N]


theorem stepCount {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (S : Finset (ZMod N))
    (hs : ∀ d ∈ S, ∃ k : ℤ, (M : ℝ) * |L * (d.val / (N : ℝ)) - k| < 1) :
    (S.card : ℝ) ≤ (L + 1 : ℝ) * (2 * N / M + 3) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by positivity
  let R : ℕ := ⌈(N : ℝ) / M⌉₊
  choose! k hk using hs
  let r (d : ZMod N) : ℤ := L * (d.val : ℤ) - k d * N
  let box := Icc (0 : ℤ) (L : ℤ) ×ˢ Icc (-(R : ℤ)) R
  have hc : S.card ≤ box.card := by
    apply card_le_card_of_injOn (fun d => (k d, r d))
    · intro d hd
      have e := hk d hd
      have h := (le_mul_of_one_le_left (abs_nonneg _) hm).trans_lt e
      have hlo : 0 ≤ (L : ℝ) * (d.val / (N : ℝ)) := by positivity
      have hhi := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) L)
        ((div_lt_one hn).mpr (by exact_mod_cast d.val_lt : (d.val : ℝ) < N)).le
      obtain ⟨h₁,h₂⟩ := abs_lt.mp h
      have hk₁ : (-1 : ℤ) < k d := by exact_mod_cast (show (-1 : ℝ) < k d by linarith)
      have hk₂ : k d < (L : ℤ) + 1 := by exact_mod_cast (show (k d : ℝ) < L + 1 by linarith)
      have hr : |(r d : ℝ)| < (N : ℝ) / M := by
        have eq : (r d : ℝ) = (N : ℝ) * (L * (d.val / (N : ℝ)) - k d) := by
          simp only [r, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          field_simp
        rw [eq, abs_mul, abs_of_pos hn, lt_div_iff₀ hm0]
        nlinarith only [mul_lt_mul_of_pos_left e hn]
      have hr' : |r d| < (R : ℤ) := by
        exact_mod_cast (hr.trans_le (Nat.le_ceil _))
      rw [abs_lt] at hr'
      simp only [box, mem_coe, mem_product, mem_Icc]
      omega
    · intro d _ d' _ he
      obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
      dsimp [r] at he₂
      rw [he₁] at he₂
      have hd := mul_left_cancel₀ (by omega : (L : ℤ) ≠ 0) (sub_left_inj.mp he₂)
      exact ZMod.val_injective N (by exact_mod_cast hd)
  have eq : box.card = (L+1) * (2*R+1) := by
    unfold box
    rw [card_product, Int.card_Icc, Int.card_Icc]
    congr 1; omega
  rw [eq] at hc
  refine le_trans (Nat.cast_le.mpr hc) ?_
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : (R : ℝ) < (N : ℝ) / M + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc]
  linarith

def ind (A : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ A then 1 else 0


def patternDensity (a : I → ℤ) (A : Finset (ZMod N)) : ℝ :=
  𝔼 d : ZMod N, 𝔼 n : ZMod N, ∏ i, ind A (n + a i * d)

theorem patternBound {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (a : I → ℤ) (A : Finset (ZMod N))
    (hp : ∀ n d : ZMod N, (∀ i, n + a i * d ∈ A) →
      ∃ k : ℤ, (M : ℝ) * |L * (d.val / (N : ℝ)) - k| < 1) :
    patternDensity a A ≤ (L+1 : ℝ) * (2 / M + 3 / N) := by
  classical
  let S := univ.filter fun d : ZMod N => ∃ n : ZMod N, ∀ i, n + a i * d ∈ A
  have hs := stepCount hM hL S (by
    intro d hd
    obtain ⟨n,hn⟩ := (mem_filter.mp hd).2
    exact hp n d hn)
  have h : patternDensity a A ≤ 𝔼 d, ind S d := by
    apply expect_le_expect
    intro d _
    apply expect_le univ_nonempty
    intro n _
    by_cases he : ∀ i, n + a i * d ∈ A
    · have hd : d ∈ S := mem_filter.mpr ⟨mem_univ _, n, he⟩
      simp [ind, he, hd]
    · push Not at he
      obtain ⟨i,hi⟩ := he
      rw [prod_eq_zero (mem_univ i) (by simp [ind, hi])]
      unfold ind; split <;> norm_num
  refine h.trans ?_
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  simp only [ind, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  refine hs.trans_eq ?_
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter Polynomial
open scoped BigOperators Topology

theorem degreeDifference {P : ℤ[X]} {s : ℕ} (hp : P.natDegree = s+1)
    {a b : ℤ} (hab : a ≠ b) :
    (taylor a P - taylor b P).natDegree = s ∧ taylor a P - taylor b P ≠ 0 := by
  have hl : (hasseDeriv s P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P s).trans (by omega)
  have hlc : P.coeff (s+1) ≠ 0 := by
    rw [← hp, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr fun h => by simp [h] at hp
  have he : (hasseDeriv s P).coeff 1 ≠ 0 := by
    rw [hasseDeriv_coeff, add_comm, Nat.choose_succ_self_right]
    exact mul_ne_zero (by positivity) hlc
  have hc : (taylor a P - taylor b P).coeff s ≠ 0 := by
    rw [coeff_sub, taylor_coeff, taylor_coeff]
    have hh (x : ℤ) : eval x (hasseDeriv s P) =
        (hasseDeriv s P).coeff 1 * x + (hasseDeriv s P).coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl]
      simp
    rw [hh, hh, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_ne_zero he (sub_ne_zero.mpr hab)
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hc), fun h => hc (by rw [h, coeff_zero])⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  rcases eq_or_lt_of_le (show s+1 ≤ j by omega) with rfl|h
  · rw [← hp, coeff_taylor_natDegree, coeff_taylor_natDegree, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), sub_self]

abbrev Cyclic (n : ℕ) := ZMod (n+1)

def hit {n : ℕ} (x : Cyclic n) : ℝ := if x = 0 then 1 else 0

theorem hit_nonneg {n : ℕ} (x : Cyclic n) : 0 ≤ hit x := by unfold hit; split <;> norm_num

private theorem hit_bound {n Q : ℕ} (f : Fin Q → Cyclic n) :
    (∑ i, hit (f i)) ≤ 1 + ∑ i, ∑ j ∈ univ.erase i, hit (f j - f i) := by
  by_cases h : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := h
    rw [← add_sum_erase _ _ (mem_univ i), hi, show hit (0 : Cyclic n) = 1 by simp [hit]]
    apply add_le_add_right
    have hu := single_le_sum (f := fun r => ∑ j ∈ univ.erase r, hit (f j - f r))
      (fun _ _ => sum_nonneg (fun _ _ => hit_nonneg _)) (mem_univ i)
    simpa only [hi, sub_zero] using hu
  · push Not at h
    rw [sum_eq_zero (fun i _ => by simp [hit, h i])]
    exact add_nonneg zero_le_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _)


theorem rare_of_differences {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (f : ∀ n, A n → Cyclic n) (τ : ∀ n, ℕ → Equiv.Perm (A n))
    (hd : ∀ i j : ℕ, i ≠ j → Tendsto (fun n =>
      𝔼 x, hit (f n (τ n i x) - f n (τ n j x))) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 x, hit (f n x)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (expect_nonneg fun _ _ => hit_nonneg _), fun ε hε => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ' := (div_lt_iff₀ hε).mp hQ
  have hQ0 : (0 : ℝ) < Q := (by positivity : (0 : ℝ) < 1/ε).trans hQ
  let err (n : ℕ) (i j : Fin Q) := 𝔼 x, hit (f n (τ n j x) - f n (τ n i x))
  have e : Tendsto (fun n => ∑ i : Fin Q, ∑ j ∈ univ.erase i, err n i j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (f := fun i n => ∑ j ∈ univ.erase i, err n i j)
      (a := fun _ => (0 : ℝ)) univ (fun i _ => by
        simpa using (tendsto_finsetSum (f := fun j n => err n i j) (a := fun _ => (0 : ℝ))
          (univ.erase i) (fun j hj => hd j i fun he => (mem_erase.mp hj).1 (Fin.ext he)))))
  filter_upwards [e.eventually (gt_mem_nhds (sub_pos.mpr hQ'))] with n hn
  have h := expect_le_expect (s := univ) (fun x _ =>
    hit_bound (fun i : Fin Q => f n (τ n i x)))
  simp only [expect_sum_comm, expect_add_distrib, expect_const univ_nonempty] at h
  have he (i : Fin Q) : (𝔼 x, hit (f n (τ n i x))) = 𝔼 x, hit (f n x) :=
    Fintype.expect_equiv (τ n i) _ _ (fun _ => rfl)
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change (∑ i : Fin Q, ∑ j ∈ univ.erase i, err n i j) < _ at hn
  apply lt_of_mul_lt_mul_left _ hQ0.le
  exact h.trans_lt (by unfold err at hn; linarith)

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter Polynomial
open scoped BigOperators Topology


theorem isolate {ι Ω : Type*} {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (V : ∀ n, A n → Ω → Cyclic n) (w : Ω → ℤ) (v : Ω) (hw : w v ≠ 0)
    (sel : ι → Ω → Bool) (hv : ∀ i, sel i v = true)
    (τ : ι → ∀ n, ℕ → Equiv.Perm (A n))
    (hτ : ∀ i n q x u, V n (τ i n q x) u = V n x u + if sel i u then q else 0)
    (S : Finset ι) (T : Finset Ω) (hT : v ∈ T)
    (hsep : ∀ u ∈ T, (∀ i ∈ S, sel i u = true) → u = v)
    (P : ℤ[X]) (hp : P.natDegree = S.card) (hp₀ : P ≠ 0) :
    Tendsto (fun n => 𝔼 x : A n, hit (∑ u ∈ T, (w u : Cyclic n) *
      (P.map (Int.castRingHom (Cyclic n))).eval (V n x u))) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on generalizing T P with
  | empty =>
    have ht : T = {v} := eq_singleton_iff_unique_mem.mpr ⟨hT, fun u hu => hsep u hu (by simp)⟩
    have he := eq_C_of_natDegree_eq_zero (by simpa using hp : P.natDegree = 0)
    have hne : w v * P.coeff 0 ≠ 0 := mul_ne_zero hw fun h => hp₀ (he.trans (by simp [h]))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (w v * P.coeff 0).natAbs] with n hn
    have hcast : ((w v * P.coeff 0 : ℤ) : Cyclic n) ≠ 0 := by
      intro hc
      have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc)
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
      simp only [Int.natAbs_natCast] at hle
      omega
    rw [Int.cast_mul] at hcast
    conv_rhs => rw [ht, he]
    simp [hit, hcast]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hp
    apply rare_of_differences _ (τ i)
    intro a b hab
    let T' := T.filter (fun u => sel i u)
    have hv' : v ∈ T' := mem_filter.mpr ⟨hT, hv i⟩
    have hs' : ∀ u ∈ T', (∀ j ∈ S, sel j u = true) → u = v := by
      intro u hu h
      obtain ⟨ht,hi'⟩ := mem_filter.mp hu
      exact hsep u ht (by simpa [hi'] using h)
    obtain ⟨hd,hne⟩ := degreeDifference hp (by exact_mod_cast hab : (a : ℤ) ≠ b)
    apply (ih T' hv' hs' _ hd hne).congr
    intro n
    apply expect_congr rfl
    intro x _
    congr 1
    unfold T'
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro u _
    rw [hτ, hτ, Polynomial.map_sub, eval_sub, map_taylor, map_taylor, taylor_eval, taylor_eval]
    cases h : sel i u <;> simp [mul_sub]

abbrev Vertex (s : ℕ) := Fin s → Bool
abbrev Cube (s : ℕ) (G : Type*) := G × (Fin s → G)
abbrev PairVertex (s : ℕ) := Bool × Vertex s
abbrev CubePair (s : ℕ) (G : Type*) := Cube s G × Cube s G

variable {s : ℕ} {G : Type*} [AddCommGroup G]

def vertex (x : Cube s G) (ω : Vertex s) : G :=
  x.1 + ∑ i, if ω i then x.2 i else 0

def pairVertex (x : CubePair s G) (u : PairVertex s) : G :=
  vertex (if u.1 then x.1 else x.2) u.2

private def move (i : Fin s) (b : Bool) (q : G) : Cube s G :=
  (if b then 0 else q, fun j => if j = i then (if b then q else -q) else 0)

private theorem vertex_move (i : Fin s) (b : Bool) (q : G) (x : Cube s G) (ω : Vertex s) :
    vertex (x + move i b q) ω = vertex x ω + if ω i = b then q else 0 := by
  have h (j : Fin s) :
      (if ω j then (x + move i b q).2 j else 0) =
      (if ω j then x.2 j else 0) +
        (if j = i then (if ω i then (if b then q else -q) else 0) else 0) := by
    by_cases hj : j = i <;> simp [move, hj, ite_add_zero]
  simp only [vertex, h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  cases b <;> cases he : ω i <;> simp [move] <;> abel

private def select (v : PairVertex s) (i : Fin s) (u : PairVertex s) : Bool :=
  decide (u.1 = v.1 ∧ u.2 i = v.2 i)

private def translate (v : PairVertex s) (i : Fin s) (n q : ℕ) :
    Equiv.Perm (CubePair s (Cyclic n)) :=
  Equiv.addRight (if v.1 then (move i (v.2 i) q, 0) else (0, move i (v.2 i) q))

private theorem translate_apply (v : PairVertex s) (i : Fin s) (n q : ℕ)
    (x : CubePair s (Cyclic n)) (u : PairVertex s) :
    pairVertex (translate v i n q x) u = pairVertex x u + if select v i u then q else 0 := by
  cases hv : v.1 <;> cases hu : u.1 <;>
    simp [translate, pairVertex, select, hu, hv, vertex_move]


theorem rareCube (hs : 0 < s) (w : PairVertex s → ℤ) (hw : w ≠ 0) :
    Tendsto (fun n => 𝔼 x : CubePair s (Cyclic n),
      hit (∑ u, (w u : Cyclic n) * pairVertex x u ^ s)) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hw
  have hsep : ∀ u ∈ (univ : Finset (PairVertex s)),
      (∀ i ∈ univ, select v i u = true) → u = v := by
    intro u _ hu
    simp only [select, decide_eq_true_eq, mem_univ, forall_const] at hu
    exact Prod.ext (hu ⟨0,hs⟩).1 (funext fun i => (hu i).2)
  have e := isolate (fun n => @pairVertex s (Cyclic n) _) w v hv (select v)
    (by simp [select]) (translate v) (translate_apply v) univ univ (mem_univ v) hsep
    (X ^ s) (by simp) (by simp)
  simpa using e

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

variable {Ω : Type*} [Fintype Ω] {n s : ℕ}

scoped instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp⟩

theorem haar_monomial (w : Ω → ℤ) (hw : w ≠ 0) :
    (∫ x, mFourier w x) = 0 := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  change (∫ x, mFourier w x ∂Measure.pi (fun _ : Ω => (volume : Measure UnitAddCircle))) = 0
  simp_rw [hvol]
  simpa only [eq_false_intro (Ne.symm hw), ite_false, ContinuousMap.inner_toLp,
    ← mFourier_neg, ← mFourier_add, neg_zero, add_zero] using!
      (orthonormal_iff_ite.mp orthonormal_mFourier) 0 w

omit [Fintype Ω] in
private theorem char_sum (z : Ω → Cyclic n) (S : Finset Ω) :
    ZMod.stdAddChar (∑ i ∈ S, z i) = ∏ i ∈ S, ZMod.stdAddChar (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

private theorem monomial_eval (w : Ω → ℤ) (z : Ω → Cyclic n)
    (c : Ω → UnitAddCircle) (b : Cyclic n) :
    mFourier w (fun u => ZMod.toAddCircle (b * z u) - c u) =
      ZMod.stdAddChar (b * ∑ u, (w u : Cyclic n) * z u) * mFourier w (-c) := by
  rw [mul_sum, char_sum]
  simp only [mFourier, ContinuousMap.coe_mk, ← prod_mul_distrib, Pi.neg_apply]
  apply prod_congr rfl
  intro i _
  have e : b * (w i * z i) = w i • (b * z i) := by rw [zsmul_eq_mul]; ring
  rw [e, fourier_apply, fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, ← map_zsmul]
  rfl

theorem average_monomial (w : Ω → ℤ) (z : Ω → Cyclic n) (c : Ω → UnitAddCircle) :
    ‖𝔼 b : Cyclic n, mFourier w (fun u => ZMod.toAddCircle (b * z u) - c u)‖ ≤
    hit (∑ u, (w u : Cyclic n) * z u) := by
  simp only [monomial_eval, ← expect_mul]
  rw [Fintype.expect_eq_sum_div_card, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  unfold hit
  split
  · rw [div_self (by exact_mod_cast Fintype.card_pos.ne'), one_mul]
    exact (mFourier w).norm_coe_le_norm (-c) |>.trans_eq mFourier_norm
  · simp

abbrev Trials (s n : ℕ) := CubePair s (Cyclic n) × Cyclic n

def verticals (center : Cyclic n → UnitAddCircle) (p : Trials s n) : UnitAddTorus (PairVertex s) :=
  fun u => ZMod.toAddCircle (p.2 * pairVertex p.1 u ^ s) - center (pairVertex p.1 u)

theorem cubeWeyl (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    (w : PairVertex s → ℤ) :
    Tendsto (fun n => 𝔼 p : Trials s n, mFourier w (verticals (center n) p)) atTop
      (𝓝 (∫ x, mFourier w x)) := by
  by_cases hw : w = 0
  · subst w
    simp [mFourier_zero]
  rw [haar_monomial w hw, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (rareCube hs w hw)
  rw [← univ_product_univ, expect_product]
  refine le_trans (RCLike.norm_expect_le (K := ℂ)) (expect_le_expect fun x _ => ?_)
  exact average_monomial w (fun u => pairVertex x u ^ s) (fun u => center n (pairVertex x u))

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology ENNReal

variable {Ω : Type*} [Fintype Ω]

def empirical {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X] (x : A → X) :
    ProbabilityMeasure X :=
  ⟨(Fintype.card A : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac (x a), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp [ENNReal.inv_mul_cancel, Fintype.card_ne_zero]⟩⟩

theorem empirical_integral {A X : Type*} [Fintype A] [Nonempty A] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : A → X) (f : X → ℂ) :
    (∫ z, f z ∂(empirical x : Measure X)) = 𝔼 a, f (x a) := by
  unfold empirical
  simp only [ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul]
  rw [integral_finsetSum_measure (μ := fun a => Measure.dirac (x a)) (f := f) (fun _ _ => integrable_dirac (by simp)), Fintype.expect_eq_sum_div_card]
  simp [integral_dirac, div_eq_inv_mul]

private theorem test_bound (μ : ProbabilityMeasure (UnitAddTorus Ω))
    (f g : C(UnitAddTorus Ω, ℂ)) :
    dist (∫ z, f z ∂(μ : Measure _)) (∫ z, g z ∂(μ : Measure _)) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure _)) (f := fun z => f z - g z)
      (Eventually.of_forall (fun z => (f-g).norm_coe_le_norm z)))


theorem torusWeyl (μ : ℕ → ProbabilityMeasure (UnitAddTorus Ω))
    (h : ∀ w : Ω → ℤ, Tendsto (fun n => ∫ z, mFourier w z ∂(μ n : Measure _))
      atTop (𝓝 (∫ z, mFourier w z))) :
    Tendsto μ atTop (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus Ω))) := by
  let F (ν : ProbabilityMeasure (UnitAddTorus Ω)) (f : C(UnitAddTorus Ω, ℂ)) :=
    ∫ z, f z ∂(ν : Measure _)
  let ν : ProbabilityMeasure (UnitAddTorus Ω) := ⟨volume, inferInstance⟩
  have hadd (ρ : ProbabilityMeasure (UnitAddTorus Ω)) (f g : C(UnitAddTorus Ω, ℂ)) :
      F ρ (f+g) = F ρ f + F ρ g := by
    exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hsmul (ρ : ProbabilityMeasure (UnitAddTorus Ω)) (a : ℂ) (f : C(UnitAddTorus Ω, ℂ)) :
      F ρ (a • f) = a * F ρ f := integral_const_mul _ _
  have hd (g : C(UnitAddTorus Ω, ℂ)) (hg : g ∈ Submodule.span ℂ (Set.range mFourier)) :
      Tendsto (fun n => F (μ n) g) atTop (𝓝 (F ν g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨w,rfl⟩ := hg; exact h w
    | zero => simp [F]
    | add f g _ _ hf hg => simp only [hadd]; exact hf.add hg
    | smul a g _ hg => simp only [hsmul]; exact hg.const_mul a
  have all (f : C(UnitAddTorus Ω, ℂ)) :
      Tendsto (fun n => F (μ n) f) atTop (𝓝 (F ν f)) := by
    have hc : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := Ω)))) : Set C(UnitAddTorus Ω, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; exact Submodule.mem_top
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hc (ε/3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hd g hg) (ε/3) (by positivity)] with n hn
    have h₁ : dist (F (μ n) f) (F (μ n) g) ≤ dist f g := test_bound _ _ _
    have h₂ : dist (F ν g) (F ν f) ≤ dist f g := by rw [dist_comm f g]; exact test_bound _ _ _
    exact (dist_triangle4 _ (F (μ n) g) (F ν g) _).trans_lt (by linarith)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : C(UnitAddTorus Ω, ℂ) := ⟨fun z => f z, by fun_prop⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (all g)
  simpa [Function.comp_def, F, g, ν, integral_complex_ofReal] using ht

theorem cubeLaw {s : ℕ} (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle) :
    Tendsto (fun n => empirical (verticals (s := s) (center n))) atTop
      (𝓝 (⟨volume, inferInstance⟩ : ProbabilityMeasure (UnitAddTorus (PairVertex s)))) := by
  apply torusWeyl
  intro w
  simp only [empirical_integral]
  exact cubeWeyl hs center w

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter MeasureTheory UnitAddTorus Metric
open scoped BigOperators Topology ENNReal

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def event (S : Finset Ω) (B : Set UnitAddCircle) : Set (UnitAddTorus Ω) :=
  Set.univ.pi fun i => if i ∈ S then B else Set.univ

omit [Fintype Ω] in
theorem event_mem (S : Finset Ω) (B : Set UnitAddCircle) (z : UnitAddTorus Ω) :
    z ∈ event S B ↔ ∀ i ∈ S, z i ∈ B := by
  simp [event]

theorem event_volume (S : Finset Ω) (B : Set UnitAddCircle) :
    volume (event S B) = volume B ^ S.card := by
  unfold event
  rw [volume_pi_pi]
  simp only [apply_ite (volume : Measure UnitAddCircle), measure_univ, ← prod_filter,
    filter_mem_eq_inter, univ_inter, prod_const]

private theorem null_frontier_event (S : Finset Ω) (r : ℝ) :
    volume (frontier (event S (ball 0 r))) = 0 := by
  have ho : IsOpen (event S (ball 0 r)) := by
    exact isOpen_set_pi (Set.finite_univ) fun i _ => by
      split <;> [exact isOpen_ball; exact isOpen_univ]
  have hc : IsClosed (event S (closedBall 0 r)) := by
    exact isClosed_set_pi fun i _ => by split <;> [exact isClosed_closedBall; exact isClosed_univ]
  have hs : event S (ball 0 r) ⊆ event S (closedBall 0 r) :=
    Set.pi_mono fun i _ => by split <;> [exact ball_subset_closedBall; exact Set.Subset.rfl]
  rw [frontier, ho.interior_eq]
  refine measure_mono_null (Set.sdiff_subset_sdiff_left (closure_minimal hs hc)) ?_
  rw [measure_sdiff hs ho.measurableSet.nullMeasurableSet (measure_ne_top _ _),
    event_volume, event_volume, measure_congr AddCircle.closedBall_ae_eq_ball, tsub_self]

def inside (α : ℝ) (x : UnitAddCircle) : ℝ := if ‖x‖ < α/2 then 1 else 0

private theorem empirical_event {A : Type*} [Fintype A] [Nonempty A] (x : A → UnitAddTorus Ω)
    (S : Finset Ω) (α : ℝ) :
    ((empirical x : Measure _) (event S (ball 0 (α/2)))).toReal =
      𝔼 a, ∏ i ∈ S, inside α (x a i) := by
  classical
  simp only [empirical, ProbabilityMeasure.coe_mk, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.dirac_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card]
  rw [ENNReal.toReal_sum (fun i _ => by
    simp only [Set.indicator]; split <;> simp)]
  conv_rhs => rw [div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [inside, prod_boole, Set.indicator, event_mem, mem_ball, dist_zero_right]
  split <;> simp

variable {s : ℕ}

theorem intervalMoments (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (PairVertex s)) :
    Tendsto (fun n => 𝔼 p : Trials s n, ∏ i ∈ S, inside α (verticals (center n) p i))
      atTop (𝓝 (α ^ S.card)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (cubeLaw hs center) (E := event S (ball 0 (α/2))) (null_frontier_event _ _)
  simp only [ProbabilityMeasure.coe_mk] at h
  have e := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have he : volume (ball (0 : UnitAddCircle) (α/2)) = ENNReal.ofReal α := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), min_eq_right ha']
  simpa only [Function.comp_def, empirical_event,
    event_volume, he, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha] using e

theorem centeredMoments (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (PairVertex s)) (hS : S.Nonempty) :
    Tendsto (fun n => 𝔼 p : Trials s n, ∏ i ∈ S, (inside α (verticals (center n) p i) - α))
      atTop (𝓝 0) := by
  have e : (∑ t ∈ S.powerset, (α ^ t.card) * (-α) ^ (S \ t).card) = 0 := by
    simpa [prod_const, zero_pow hS.card_ne_zero] using
      (prod_add (fun _ => α) (fun _ => -α) S).symm
  simp only [sub_eq_add_neg, prod_add, expect_sum_comm, prod_const, ← expect_mul]
  rw [← e]
  exact tendsto_finsetSum _ fun t _ => (intervalMoments hs center ha ha' t).mul_const _

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter
open scoped BigOperators Topology

variable {s n : ℕ}

def cubeMoment (S : Finset (Vertex s)) (α : ℝ) (A : Finset (Cyclic n)) : ℝ :=
  𝔼 x : Cube s (Cyclic n), ∏ ω ∈ S, (ind A (vertex x ω) - α)


def cubeAverage (s : ℕ) (α : ℝ) (A : Finset (Cyclic n)) : ℝ :=
  cubeMoment (s := s) univ α A

theorem meanSquare (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (S : Finset (Vertex s)) (hS : S.Nonempty) :
    Tendsto (fun n => 𝔼 b : Cyclic n, (cubeMoment S α (sample s α (center n) b))^2)
      atTop (𝓝 0) := by
  apply (centeredMoments hs center ha ha' (univ ×ˢ S) (univ_nonempty.product hS)).congr
  intro n
  rw [← univ_product_univ, expect_product, expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [← univ_product_univ, expect_product, pow_two, cubeMoment, expect_mul]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_expect]
  refine expect_congr rfl fun y _ => ?_
  have eq (z : Cyclic n) : inside α (ZMod.toAddCircle (b*z^s) - center n z) =
      ind (sample s α (center n) b) z := by simp [sample, inside, ind]
  simp only [prod_product, Fintype.prod_bool, verticals, pairVertex, ite_true,
    Bool.false_eq_true, ite_false, eq]

def density (A : Finset (Cyclic n)) : ℝ := (A.card : ℝ) / (n+1 : ℕ)

theorem ind_mean (A : Finset (Cyclic n)) : (𝔼 x, ind A x) = density A := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [ind, density]

theorem singletonMoment (α : ℝ) (A : Finset (Cyclic n)) :
    cubeMoment (s := s) {fun _ => false} α A = density A - α := by
  unfold cubeMoment
  rw [← univ_product_univ, expect_product]
  simp only [prod_singleton, vertex, Bool.false_eq_true, ite_false, sum_const_zero, add_zero, expect_const univ_nonempty, expect_sub_distrib, ind_mean]

private theorem tendsto_zero_sq {f : ℕ → ℝ} (h : Tendsto (fun n => f n ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa [Real.sqrt_sq_eq_abs, Function.comp_def] using h.sqrt


theorem sampleUniform (hs : 0 < s) (center : ∀ n, Cyclic n → UnitAddCircle)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∃ b : ∀ n, Cyclic n,
      Tendsto (fun n => density (sample s α (center n) (b n))) atTop (𝓝 α) ∧
      Tendsto (fun n => cubeAverage s α (sample s α (center n) (b n))) atTop (𝓝 0) := by
  let A (n : ℕ) := sample s α (center n)
  let loss (n : ℕ) (b : Cyclic n) := (density (A n b) - α)^2 + (cubeAverage s α (A n b))^2
  have hl : Tendsto (fun n => 𝔼 b, loss n b) atTop (𝓝 0) := by
    have he := (meanSquare hs center ha ha' {fun _ => false} (singleton_nonempty _)).add
      (meanSquare hs center ha ha' univ univ_nonempty)
    simpa only [singletonMoment, add_zero, loss, A, cubeAverage, expect_add_distrib] using he
  choose b _ hb using fun n => exists_le_of_expect_le (s := univ) univ_nonempty
    (le_refl (𝔼 b : Cyclic n, loss n b))
  refine ⟨b, ?_, ?_⟩
  · rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_sq
    exact squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans (hb n)) hl
  · apply tendsto_zero_sq
    exact squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (le_add_of_nonneg_left (sq_nonneg _)).trans (hb n)) hl

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter
open scoped BigOperators Topology

variable {n : ℕ} {I : Type*}

theorem productChange (S : Finset I) (f g : I → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let a := ∏ j ∈ S, f j
    let b := ∏ j ∈ S, g j
    have ha : |a| ≤ 1 := by
      unfold a
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    rw [show f i * a - g i * b = (f i - g i)*a + g i*(a-b) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) ha)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

private theorem ind_change {A B : Finset (Cyclic n)} (h : A ⊆ B) :
    (𝔼 x, |ind B x - ind A x|) = density B - density A := by
  rw [← ind_mean, ← ind_mean, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ => abs_of_nonneg (sub_nonneg.mpr ?_)
  unfold ind
  split_ifs <;> norm_num
  grind

theorem shapeChange [Fintype I] {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) (z : I → Cyclic n) :
    |(𝔼 x, ∏ i, (ind B (x + z i) - α)) - 𝔼 x, ∏ i, (ind A (x + z i) - α)| ≤
      Fintype.card I * |density B - density A| := by
  have hi (C : Finset (Cyclic n)) (x : Cyclic n) : |ind C x - α| ≤ 1 := by
    unfold ind; split <;> rw [abs_le] <;> constructor <;> linarith
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply le_trans (expect_le_expect fun x _ =>
    productChange univ _ _ (fun i => hi B (x+z i)) (fun i => hi A (x+z i)))
  simp only [sub_sub_sub_cancel_right, expect_sum_comm]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro i _
  rw [Fintype.expect_equiv (Equiv.addRight (z i)) (fun x => |ind B (x + z i) - ind A (x + z i)|) (fun x => |ind B x - ind A x|) (fun _ => rfl)]
  rcases h with h|h
  · rw [ind_change h]; exact le_abs_self _
  · simp_rw [abs_sub_comm (ind B _) (ind A _)]
    rw [ind_change h, abs_sub_comm]; exact le_abs_self _

theorem cubeChange (s : ℕ) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) :
    |cubeAverage s α B - cubeAverage s α A| ≤
      Fintype.card (Vertex s) * |density B - density A| := by
  unfold cubeAverage cubeMoment
  rw [← univ_product_univ, expect_product, expect_product, expect_comm,
    expect_comm (f := fun x h => ∏ ω : Vertex s, (ind A (vertex (x,h) ω) - α)),
    ← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le univ_nonempty
  intro d _
  exact shapeChange hα hα' h (fun ω : Vertex s => ∑ i, if ω i then d i else 0)

theorem patternChange [Fintype I] (a : I → ℤ)
    {A B : Finset (Cyclic n)} (h : A ⊆ B ∨ B ⊆ A) :
    |patternDensity a B - patternDensity a A| ≤
      Fintype.card I * |density B - density A| := by
  unfold patternDensity
  rw [← expect_sub_distrib]
  apply le_trans (abs_expect_le _ _)
  apply expect_le univ_nonempty
  intro d _
  simpa only [sub_zero] using
    shapeChange le_rfl zero_le_one h (fun i => a i * d)

theorem roundSets {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (A : ∀ n, Finset (Cyclic n)) :
    ∃ B : ∀ n, Finset (Cyclic n),
      (∀ n, (B n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧ (∀ n, A n ⊆ B n ∨ B n ⊆ A n) ∧
      Tendsto (fun n => density (B n)) atTop (𝓝 α) := by
  have h (n : ℕ) : ∃ B : Finset (Cyclic n),
      B.card = ⌈α * (n+1 : ℕ)⌉₊ ∧ (A n ⊆ B ∨ B ⊆ A n) := by
    rcases le_total (A n).card ⌈α * (n+1 : ℕ)⌉₊ with hl|hl
    · have hu : ⌈α * (n+1 : ℕ)⌉₊ ≤ (univ : Finset (Cyclic n)).card := by
        rw [card_univ, ZMod.card, Nat.ceil_le]
        exact mul_le_of_le_one_left (by positivity) ha'
      obtain ⟨B,hb,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hl hu
      exact ⟨B,hc,Or.inl hb⟩
    · obtain ⟨B,hb,hc⟩ := exists_subset_card_eq hl
      exact ⟨B,hc,Or.inr hb⟩
  choose B hc hs using h
  refine ⟨B,hc,hs,?_⟩
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero _ _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    rw [sub_nonneg, density, hc, le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · intro n
    rw [density, hc, sub_le_iff_le_add]
    push_cast
    have h := Nat.ceil_lt_add_one (show 0 ≤ α * (n+1 : ℕ) by positivity)
    push_cast at h
    field_simp
    linarith

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter
open scoped BigOperators Topology

variable {T I F : Type*} [Fintype T] [Fintype I] [Nonempty T]

def maximumDensity (a : T → I → ℤ) {n : ℕ} (A : Finset (Cyclic n)) :=
  univ.sup' univ_nonempty fun t => patternDensity (a t) A

def Realizes (s : ℕ) (α β : ℝ) (a : T → I → ℤ) : Prop :=
  ∃ A : ∀ n, Finset (Cyclic n),
    (∀ n, (A n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧
    Tendsto (fun n => cubeAverage s α (A n)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, ∀ t, patternDensity (a t) (A n) ≤ β) ∧
    limsup (fun n => maximumDensity a (A n)) atTop ≤ β

theorem realizes_of_samples {s M L : ℕ} {α β : ℝ} (hs : 0 < s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hβ : (L+1 : ℝ) * (2 / M) < β)
    (a : T → I → ℤ) (c : ∀ n, Cyclic n → UnitAddCircle)
    (hp : ∀ n (b : Cyclic n) t, patternDensity (a t) (sample s α (c n) b) ≤
      (L+1 : ℝ) * (2 / M + 3 / (n+1 : ℕ))) :
    Realizes s α β a := by
  obtain ⟨b,hd,hu⟩ := sampleUniform hs c ha ha'
  let A (n : ℕ) := sample s α (c n) (b n)
  obtain ⟨B,hB,he,hd'⟩ := roundSets ha ha' A
  let err (n : ℕ) := |density (B n) - density (A n)|
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hd'.sub hd).abs
  have hdiff : Tendsto (fun n => cubeAverage s α (B n) - cubeAverage s α (A n)) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n => cubeChange s ha ha' (he n))
    simpa using herr.const_mul (Fintype.card (Vertex s) : ℝ)
  have hlimit : Tendsto (fun n : ℕ =>
      (L+1 : ℝ) * (2 / M + 3 / (n+1 : ℕ)) + Fintype.card I * err n)
      atTop (𝓝 ((L+1 : ℝ) * (2 / M))) := by
    have h3 : Tendsto (fun n : ℕ => (3 : ℝ) / (n+1 : ℕ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
    simpa using ((h3.const_add (2 / (M : ℝ))).const_mul (L+1 : ℝ)).add
      (herr.const_mul (Fintype.card I : ℝ))
  have hall : ∀ᶠ n in atTop, ∀ t, patternDensity (a t) (B n) ≤ β := by
    filter_upwards [hlimit.eventually (gt_mem_nhds hβ)] with n hn t
    have change := (le_abs_self _).trans (patternChange (a t) (he n))
    exact (sub_le_iff_le_add'.mp change).trans ((add_le_add_left (hp n (b n) t) _).trans hn.le)
  refine ⟨B,hB,?_,hall,?_⟩
  · simpa only [A, sub_add_cancel, add_zero] using hdiff.add hu
  · apply limsup_le_of_le
    · apply isCoboundedUnder_le_of_le _ (x := 0)
      intro n
      let t := Classical.arbitrary T
      apply le_trans _ (le_sup' (fun i => patternDensity (a i) (B n)) (mem_univ t))
      exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        prod_nonneg fun _ _ => by unfold ind; split <;> norm_num
    · exact hall.mono fun n hn => (sup'_le_iff _ _).mpr fun i _ => hn i

theorem pattern_translate {n : ℕ} (A : Finset (Cyclic n)) (a : I → ℤ) (z : ℤ) :
    patternDensity a A = patternDensity (fun i => a i - z) A := by
  refine expect_congr rfl fun d _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (z * d)) _ _ fun x => ?_
  apply prod_congr rfl
  intro i _
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_sub]
  ring


theorem transfer [Nonempty I] [Fintype F] {s H M J W : ℕ} {α β : ℝ} (hs : 0 < s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hH : 1 ≤ H) (hM : 1 ≤ M) (hW : 0 < W)
    (a : T → I → ℤ) (z : T → ℤ) (u : T → I → ℤ) (hu : ∀ t i, u t i = a t i - z t)
    (hb : ∀ t i, 0 ≤ u t i ∧ u t i ≤ H) (hi : ∀ t, Function.Injective (u t))
    (w : T → I → ℤ) (hw : ∀ t i, w t i ≠ 0)
    (he : ∀ t (x d : ℤ), (∑ i, w t i * (x + u t i * d) ^ s) = 0)
    (hw' : ∀ t, (∑ i, |w t i|) ≤ (W : ℤ))
    (χ : ℤ → F) (hχ : ∀ t, Separates (u t) M χ)
    (hJ : Fintype.card T * Fintype.card (Label H F) ^ Fintype.card I < J)
    (hsize : 2 * (W : ℝ)^2 * J * α < 1)
    (hβ : (H.factorial+1 : ℝ) * (2 / M) < β) :
    Realizes s α β a := by
  classical
  obtain ⟨h,hh⟩ := chooseHeights (F := Label H F) w hJ
  let D : ℤ := 2 * W * J
  have hj : 0 < J := Nat.zero_lt_of_lt hJ
  have hd : 0 < D := by unfold D; positivity
  refine realizes_of_samples hs ha ha' hβ a (fun n => centers H M χ h D α) ?_
  intro n b t
  rw [pattern_translate _ _ (z t), show (fun i => a t i - z t) = u t from
    funext (fun i => (hu t i).symm)]
  apply patternBound hM (Nat.factorial_pos H)
  intro x d hp
  refine patternStep (hb t) (hi t) hH (hχ t) (w t) (hw t) (he t) h (hh t)
    hd ?_ ?_ b x d hp
  · have hle := mul_le_mul_of_nonneg_right (hw' t) (Int.natCast_nonneg J)
    unfold D
    nlinarith [show 0 < (W : ℤ)*J by positivity]
  · have hle : (∑ i, |(w t i : ℝ)|) ≤ (W : ℝ) := by exact_mod_cast hw' t
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle
      (mul_nonneg (by exact_mod_cast hd.le) ha))
    unfold D
    push_cast
    nlinarith

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Real Filter
open scoped Topology

private theorem scale {C η T : ℝ} (hC : 0 < C) (hη : 0 < η)
    (ht : 3 ≤ T) (hl : 1 ≤ η * log T) :
    let x := η * T * log T
    let M := ⌈exp x⌉₊
    T ≤ x ∧ exp x ≤ M ∧
      C * log (M+1 : ℕ) / log (log (M+1 : ℕ)) ≤ 2*C*η*T := by
  intro x M
  have ht0 : 0 < T := by linarith
  have hx : T ≤ x := by unfold x; nlinarith [mul_le_mul_of_nonneg_right hl ht0.le]
  have hm : exp x ≤ M := Nat.le_ceil _
  refine ⟨hx,hm,?_⟩
  have hM : (M : ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos x).le
  have he : 3 ≤ exp x := by linarith [add_one_le_exp x]
  have hu : log (M+1 : ℕ) ≤ 2*x := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [two_mul, exp_add]
    push_cast
    nlinarith
  have hb : x ≤ log (M+1 : ℕ) := by
    apply (le_log_iff_exp_le (by positivity)).mpr
    push_cast; linarith
  have hlog := log_le_log ht0 (hx.trans hb)
  have hlog0 := log_pos (show 1 < T by linarith)
  apply (div_le_iff₀ (hlog0.trans_le hlog)).mpr
  calc
    _ ≤ C * (2*x) := mul_le_mul_of_nonneg_left hu hC.le
    _ = 2*C*η*T * log T := by unfold x; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)


theorem densityBudget {C P : ℝ} (hC : 0 < C) (hP : 0 < P)
    (r L N₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ α : ℝ in 𝓝[>] 0, 0 < α ∧ α ≤ 1 ∧
      ∃ M : ℕ, 1 ≤ M ∧ N₀ ≤ M+1 ∧
        (L+1 : ℝ) * (2 / M) < α ^ (c * log (log (1/α))) ∧
        ∀ K : ℕ, (K : ℝ) ≤ exp (C * log (M+1 : ℕ) / log (log (M+1 : ℕ))) →
          P * (K : ℝ)^r * α < 1 := by
  let η := 1 / (4*C*(r+1 : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 4*C*((r:ℝ)+1)*η = 1 := by unfold η; field_simp
  refine ⟨η/2, by positivity, ?_⟩
  have ht : Tendsto (fun α : ℝ => log (1/α)) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using
      tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [self_mem_nhdsWithin, (show Set.Iic (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)), ht.eventually (eventually_ge_atTop 3),
    ht.eventually (eventually_ge_atTop (N₀ : ℝ)),
    ht.eventually (eventually_gt_atTop (2*log P)),
    ht.eventually (eventually_gt_atTop (2*log (2*(L+1 : ℝ)))),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1/η))]
    with α ha ha' ht₁ ht₂ ht₃ ht₄ ht₅
  change 0 < α at ha
  let T := log (1/α)
  let x := η*T*log T
  let M := ⌈exp x⌉₊
  change 3 ≤ T at ht₁
  change (N₀ : ℝ) ≤ T at ht₂
  change 2*log P < T at ht₃
  change 2*log (2*(L+1 : ℝ)) < T at ht₄
  change 1/η ≤ log T at ht₅
  obtain ⟨hx,hm,hcost⟩ := scale hC hη ht₁ (by rwa [← div_le_iff₀' hη] : 1 ≤ η * log T)
  change T ≤ x at hx
  change exp x ≤ (M : ℝ) at hm
  have hm' : 0 < (M : ℝ) := (exp_pos _).trans_le hm
  have hN : (N₀ : ℝ) ≤ M := by linarith [add_one_le_exp x]
  have eα : log α = -T := by simp [T, one_div]
  refine ⟨ha,ha',M, Nat.cast_pos.mp hm', Nat.le_succ_of_le (by exact_mod_cast hN), ?_, ?_⟩
  · rw [rpow_def_of_pos ha, eα, ← mul_div_assoc, div_lt_iff₀ hm']
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    rw [← exp_add]
    apply (log_lt_iff_lt_exp (by positivity)).mp
    change log ((L+1 : ℝ)*2) < -T * (η/2*log T) + x
    rw [mul_comm _ (2 : ℝ)]
    unfold x at *
    linarith
  · intro K hK
    have hkt : (K : ℝ)^r ≤ exp (T/2) := by
      have he := hK.trans (exp_le_exp.mpr hcost)
      refine (pow_le_pow_left₀ (by positivity) he r).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      have h : 0 < C*η*T := mul_pos (mul_pos hC hη) (by linarith)
      linarith only [h, congrArg (fun y => y*T) hη']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hkt hP.le) ha.le) ?_
    rw [← exp_log hP, ← exp_add, ← exp_log ha, eα, ← exp_add, exp_lt_one_iff]
    linarith

end GreenAbsolute
end

namespace GreenAbsolute
open Finset DavisAbsolute
variable {I : Type*} [Fintype I] {H M K : ℕ}

private theorem singleton_of_unique_pair {F : Type*} (hI : 3 ≤ Fintype.card I)
    (a : I → ℤ) (hi : Function.Injective a) (f : I → F)
    (h : ∀ i j p q, a i < a j → a p < a q → f i = f j → f p = f q → i = p ∧ j = q) :
    ∃ i, ∀ j, j ≠ i → f j ≠ f i := by
  classical
  by_contra! bad
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have pair (p : I) : ∃ i j, a i < a j ∧ f i = f j ∧ (p = i ∨ p = j) := by
    obtain ⟨q,hq,he⟩ := bad p
    rcases (hi.ne hq).lt_or_gt with hl|hl
    · exact ⟨q,p,hl,he,Or.inr rfl⟩
    · exact ⟨p,q,hl,he.symm,Or.inl rfl⟩
  obtain ⟨i,j,hl,he,_⟩ := pair (Classical.arbitrary I)
  have hsub : (univ : Finset I) ⊆ {i,j} := by
    intro p _
    obtain ⟨r,t,hr,ht,hp⟩ := pair p
    obtain ⟨rfl,rfl⟩ := h i j r t hl hr he ht
    simpa using hp
  have hle := card_le_card hsub
  rw [card_univ] at hle
  have hb := card_insert_le i ({j} : Finset I)
  rw [card_singleton] at hb
  omega

theorem separates_of_coloring (hI : 3 ≤ Fintype.card I) (χ : ℤ → ℕ)
    (hb : ∀ x : ℤ, 1 ≤ x → x ≤ (M+1 : ℕ) → χ x < K)
    (hc : AtMostOneRepeatedPair H (M+1) χ) :
    ∃ f : ℤ → Fin K, ∀ a : I → ℤ, (∀ i, 0 ≤ a i ∧ a i ≤ H) →
      Function.Injective a → Separates a M f := by
  have hk : 0 < K := Nat.zero_lt_of_lt (hb 1 le_rfl (by omega))
  let f (x : ℤ) : Fin K := ⟨χ (x+1) % K, Nat.mod_lt _ hk⟩
  refine ⟨f, fun a ha hi u d hd hbound => ?_⟩
  let pos (i : I) := (a i).toNat
  let term (i : I) := u+1+(pos i : ℤ)*d
  have et (i : I) : term i = u+a i*d+1 := by
    unfold term pos
    rw [Int.toNat_of_nonneg (ha i).1]; ring
  have ht (i : I) : 1 ≤ term i ∧ term i ≤ (M+1 : ℕ) := by
    rw [et]; have := hbound i; omega
  have ec (i : I) : χ (term i) = (f (u+a i*d)).val := by
    have h := hb _ (ht i).1 (ht i).2
    rw [et] at h ⊢
    exact (Nat.mod_eq_of_lt h).symm
  apply singleton_of_unique_pair hI a hi (fun i => f (u+a i*d))
  intro i j p q hij hpq e e'
  have hpos (i : I) : (pos i : ℤ) = a i := Int.toNat_of_nonneg (ha i).1
  obtain ⟨h₁,h₂⟩ := hc (u+1) d hd (pos i) (pos j) (pos p) (pos q)
    (by have := hpos i; have := hpos j; omega) (by have := hpos j; have := ha j; omega)
    (by have := hpos p; have := hpos q; omega) (by have := hpos q; have := ha q; omega)
    (ht i) (ht j) (ht p) (ht q)
    (by rw [ec i, ec j, e]) (by rw [ec p, ec q, e'])
  exact ⟨hi (by rw [← hpos, ← hpos, h₁]), hi (by rw [← hpos, ← hpos, h₂])⟩

end GreenAbsolute

noncomputable section
namespace GreenAbsolute
open Finset Filter DavisAbsolute
open scoped Topology

private theorem labelCard (H K : ℕ) :
    Fintype.card (Label H (Fin K)) = (4*H*H.factorial+1)^2 * K^4 := by
  simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  ring


theorem density_of_coloring (coloring : ColoringTheorem) {k : ℕ} (hk : 4 ≤ k)
    {T : Type*} [Fintype T] [Nonempty T] (a : T → Fin k → ℤ)
    (ha : ∀ t, StrictMono (a t)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ α : ℝ in 𝓝[>] 0,
      Realizes (k-2) α (α ^ (c * Real.log (Real.log (1/α)))) a := by
  classical
  have : NeZero k := ⟨by omega⟩
  let z (t : T) := a t 0
  let u (t : T) (i : Fin k) := a t i - z t
  let H := 3 + univ.sup (fun p : T × Fin k => (u p.1 p.2).toNat)
  have hH : 3 ≤ H := Nat.le_add_right _ _
  have hu (t : T) (i : Fin k) : 0 ≤ u t i ∧ u t i ≤ H := by
    have h := le_sup (f := fun p : T × Fin k => (u p.1 p.2).toNat) (mem_univ (t,i))
    have h₀ : 0 ≤ u t i := sub_nonneg.mpr ((ha t).monotone (Fin.zero_le i))
    exact ⟨h₀, by unfold H; dsimp only at h; omega⟩
  have hi (t : T) : Function.Injective (u t) :=
    fun _ _ he => (ha t).injective (sub_left_inj.mp he)
  choose w hw he using fun t => interpolationWeights (s := k-2)
    (by rw [Fintype.card_fin]; omega) (hi t)
  let W := 1 + univ.sup (fun t => (∑ i, |w t i|).toNat)
  have hW : 0 < W := Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have hw' (t : T) : (∑ i, |w t i|) ≤ (W : ℤ) := by
    have h := le_sup (f := fun t => (∑ i, |w t i|).toNat) (mem_univ t)
    unfold W
    omega
  obtain ⟨C,hC,N₀,hN⟩ := coloring H hH
  let B := (4*H*H.factorial+1)^2
  let U := Fintype.card T * B^k + 1
  let P : ℝ := 2 * (W : ℝ)^2 * U
  have hP : 0 < P := by unfold P U; positivity
  obtain ⟨c,hc,hsmall⟩ := densityBudget hC hP (4*k) H.factorial N₀
  refine ⟨c,hc,?_⟩
  filter_upwards [hsmall] with α hα
  obtain ⟨ha₀,ha₁,M,hM,hNM,hβ,hcost⟩ := hα
  obtain ⟨K,χ,hb,hK,hχ⟩ := hN _ hNM
  have hK₀ : 0 < K := Nat.zero_lt_of_lt (hb 1 le_rfl (by omega))
  obtain ⟨f,hf⟩ := separates_of_coloring (I := Fin k)
    (by rw [Fintype.card_fin]; omega) χ hb hχ
  let J := U * K^(4*k)
  refine transfer (s := k-2) (by omega) ha₀.le ha₁ (by omega : 1 ≤ H) hM hW
    a z u (fun _ _ => rfl) hu hi w hw he hw' f (fun t => hf _ (hu t) (hi t)) (J := J) ?_ ?_ hβ
  · rw [labelCard, Fintype.card_fin, mul_pow, ← pow_mul K 4 k, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hK₀ _)
  · unfold J
    push_cast
    rw [← mul_assoc]
    exact hcost K hK

end GreenAbsolute
end

noncomputable section
namespace GreenAbsolute
open Finset Filter
open scoped BigOperators ComplexConjugate Topology

variable {n : ℕ}

private theorem correlate {K : Type*} [Field K] [CharZero K]
    (f g : Cyclic n → K) :
    (𝔼 x, f x) * (𝔼 y, g y) = 𝔼 d, 𝔼 x, f (x+d) * g x := by
  rw [mul_expect, expect_comm]
  apply expect_congr rfl
  intro x _
  rw [← expect_mul]
  exact congrArg (· * g x) (Fintype.expect_equiv (Equiv.addLeft x) (fun d => f (x+d)) f
    (fun _ => rfl)).symm

private theorem four_vertices (f : Cyclic n → ℝ) (x : Cyclic n) (d : Fin 2 → Cyclic n) :
    (∏ ω : Vertex 2, f (vertex (x,d) ω)) =
      (f (x + d 1 + d 0) * f (x + d 1)) * (f (x + d 0) * f x) := by
  let g (p : Bool × Bool) := f (x + ((if p.1 then d 0 else 0) + (if p.2 then d 1 else 0)))
  rw [Fintype.prod_equiv (finTwoArrowEquiv Bool) _ g
    (fun ω => by simp only [vertex, Fin.sum_univ_two]; rfl),
    Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [g, ite_true, Bool.false_eq_true, ite_false, add_zero, zero_add]
  rw [add_comm (d 0) (d 1), ← add_assoc]
  ring

private def ft (f : Cyclic n → ℝ) (r : Cyclic n) : ℂ :=
  𝔼 x, (f x : ℂ) * ZMod.stdAddChar (x*r)

private def corr (f : Cyclic n → ℝ) (d : Cyclic n) : ℝ := 𝔼 x, f (x+d)*f x

private theorem ft_corr (f : Cyclic n → ℝ) (r : Cyclic n) :
    ((‖ft f r‖^2 : ℝ) : ℂ) = ft (corr f) r := by
  let g (x : Cyclic n) : ℂ := f x * ZMod.stdAddChar (x*r)
  have hc' : conj (𝔼 x, g x) = 𝔼 x, conj (g x) := by
    simp [Fintype.expect_eq_sum_div_card]
  have hn (x : Cyclic n) : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  have hcorr : (𝔼 x, g x) * conj (𝔼 x, g x) =
      𝔼 d, (corr f d : ℂ) * ZMod.stdAddChar (d*r) := by
    rw [hc', correlate]
    apply expect_congr rfl
    intro d _
    unfold corr
    rw [Complex.ofReal_expect, expect_mul]
    apply expect_congr rfl
    intro x _
    have h1 := Complex.mul_conj (ZMod.stdAddChar (x*r))
    rw [Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one] at h1
    simp only [g, add_mul, AddChar.map_add_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((f (x+d) : ℂ) * f x * ZMod.stdAddChar (d*r)) * h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hcorr
  exact hcorr

private theorem parseval (f : Cyclic n → ℝ) : (∑ r, ‖ft f r‖^2) = 𝔼 x, (f x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [ft_corr]
  unfold ft
  rw [← expect_sum_comm]
  have hsum (d : Cyclic n) : (∑ r, ZMod.stdAddChar (d*r)) =
      ((if d = 0 then Fintype.card (Cyclic n) else 0 : ℕ) : ℂ) := by
    rw [← AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar _)]
    exact sum_congr rfl fun r _ => by rw [mul_comm]
  simp_rw [← mul_sum, hsum]
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single_of_mem (0 : Cyclic n) (mem_univ _)
    (by intro d _ hd; simp [hd])]
  have hn : (Fintype.card (Cyclic n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [ite_eq_left (rfl : (0 : Cyclic n) = 0), mul_div_cancel_right₀ _ hn]
  simp [corr, pow_two]


def coefficient (A : Finset (Cyclic n)) := ft (ind A)

theorem fourth_moment (A : Finset (Cyclic n)) (α : ℝ) :
    (∑ r : Cyclic n with r ≠ 0, ‖coefficient A r‖^4) ≤ cubeAverage 2 α A := by
  let f (x : Cyclic n) := ind A x - α
  let R := corr f
  have hc (r : Cyclic n) (hr : r ≠ 0) : ft f r = coefficient A r := by
    simp only [ft, f, Complex.ofReal_sub, sub_mul, expect_sub_distrib, ← mul_expect, coefficient]
    rw [Fintype.expect_eq_sum_div_card (f := fun x : Cyclic n => ZMod.stdAddChar (x*r)),
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
    simp [hr]
  have hle : (∑ r : Cyclic n with r ≠ 0, ‖coefficient A r‖^4) ≤ ∑ r, ‖ft R r‖^2 := by
    refine le_trans (le_of_eq (sum_congr rfl (g := fun r => ‖ft R r‖^2) ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    intro r hr
    rw [← hc r (mem_filter.mp hr).2, show R = corr f from rfl, ← ft_corr,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
  rw [parseval] at hle
  apply hle.trans
  apply le_of_eq
  unfold cubeAverage cubeMoment
  rw [← univ_product_univ, expect_product, expect_comm]
  let G (p : Cyclic n × Cyclic n) := 𝔼 x, (f (x+p.2+p.1) * f (x+p.2)) * (f (x+p.1) * f x)
  have he : (𝔼 d, R d ^ 2) = 𝔼 p, G p := by
    rw [← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro d _
    rw [pow_two]
    exact correlate (fun x => f (x+d)*f x) (fun x => f (x+d)*f x)
  rw [he]
  symm
  apply Fintype.expect_equiv (finTwoArrowEquiv (Cyclic n))
  intro d
  exact expect_congr rfl fun x _ => four_vertices f x d


def RuzsaProblem : Prop :=
  ∀ b : ℝ, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ A : ∀ n, Finset (Cyclic n),
    (∀ n, (A n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧
    Tendsto (fun n => ∑ r : Cyclic n with r ≠ 0, ‖coefficient (A n) r‖^4) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, patternDensity (fun i : Fin 4 => (i.val : ℤ)) (A n) < α ^ b)

theorem ruzsa_of_coloring (h : DavisAbsolute.ColoringTheorem) : RuzsaProblem := by
  let a (_ : Unit) (i : Fin 4) := (i.val : ℤ)
  have hmono : ∀ t, StrictMono (a t) := by
    intro t i j hij
    exact Int.ofNat_lt.mpr hij
  obtain ⟨c,hc,hd⟩ := density_of_coloring h (k := 4) le_rfl a hmono
  intro b
  have ht : Tendsto (fun α : ℝ => Real.log (Real.log (1/α))) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  filter_upwards [hd, self_mem_nhdsWithin, (show Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)), ht.eventually (eventually_gt_atTop (b/c))]
    with α he ha ha' ht'
  obtain ⟨A,hA,hu,hp,_⟩ := he
  refine ⟨A,hA,?_,?_⟩
  · exact squeeze_zero (fun _ => sum_nonneg fun _ _ => by positivity)
      (fun n => fourth_moment (A n) α) hu
  · have he := Real.rpow_lt_rpow_of_exponent_gt (show 0 < α from ha) (show α < 1 from ha')
      ((div_lt_iff₀' hc).mp ht')
    exact hp.mono fun n hn => (hn ()).trans_lt he

end GreenAbsolute
end

namespace GreenAbsolute
theorem ruzsa : RuzsaProblem := ruzsa_of_coloring coloring
end GreenAbsolute
