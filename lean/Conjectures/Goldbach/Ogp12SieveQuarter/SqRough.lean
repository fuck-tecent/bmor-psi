import Conjectures.Goldbach.Ogp12SieveQuarter.SqSequence
import Conjectures.Goldbach.Ogp12SieveShift.SsRough

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def sqBase (X : ℕ) := ssBase X / 2

def sqScale (X : ℕ) := ssScale 1 X / 2

lemma sqScale_eq (X : ℕ) : sqScale X = sqBase X * ssV 1 (ssZ X) := by
  rw [sqScale,ssScale,sqBase]
  ring

lemma sqScale_pos (h : SsVolume) : ∀ᶠ X : ℕ in atTop, 0 < sqScale X :=
  (ssScale_pos h 1).mono fun _ hx => half_pos hx

lemma sqBase_pos (h : SsVolume) : ∀ᶠ X : ℕ in atTop, 0 < sqBase X :=
  (ssBase_pos h).mono fun _ hx => half_pos hx

lemma sqPowSmall (h : SsVolume) {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, C * (X:ℝ)^b ≤ ε * sqScale X := by
  filter_upwards [ssPowSmall h (by decide : (1:ℤ) ≠ 0) hb C (half_pos he)] with X hX
  rw [sqScale]
  linarith

def sqRough (X : ℕ) :=
  (sqA X).filter fun p => ∀ q ∈ ssPr (ssZ X), ¬q ∣ sqN p

lemma sqRough_mem {X p : ℕ} : p ∈ sqRough X ↔ p ∈ sqA X ∧
    ∀ q ∈ (sqN p).primeFactors, ssZ X ≤ (q:ℝ) := by
  rw [sqRough,mem_filter]
  refine and_congr_right fun hp => ?_
  constructor
  · intro h q hq
    exact le_of_not_gt fun hl => h q (mem_ssPr.mpr ⟨Nat.prime_of_mem_primeFactors hq,hl⟩)
      (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq hd
    obtain ⟨h1,h2⟩ := mem_ssPr.mp hq
    exact h2.not_ge (h q (Nat.mem_primeFactors.mpr ⟨h1,hd,(sqN_pos hp).ne'⟩))

def sqFiber (I : Finset ℕ) (q : ℕ) := I.filter (fun p => q ∣ sqN p)

def sqPenalty (X : ℕ) (I : Finset ℕ) (a b : ℝ) :=
  ∑ q ∈ ssBlock X a b, ssWeight X q * (sqFiber I q).card

lemma sqWeight_split (X : ℕ) (I : Finset ℕ) :
    sqPenalty X I (1/56) 0.289 =
      sqPenalty X I (1/56) 0.102 + sqPenalty X I 0.102 0.289 := by
  have h : ssBlock X (1/56) 0.289 =
      ssBlock X (1/56) 0.102 ∪ ssBlock X 0.102 0.289 := by
    by_cases hx : X = 0
    · ext q
      simp [ssBlock_mem, hx, Real.zero_rpow (by norm_num : (0.289:ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (0.102:ℝ) ≠ 0)]
    have h1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
    have h2 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/56:ℝ) ≤ 0.102)
    have h3 := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.102:ℝ) ≤ 0.289)
    ext q
    rw [mem_union,ssBlock_mem,ssBlock_mem,ssBlock_mem]
    constructor
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (q:ℝ) ((X:ℝ)^(0.102:ℝ)) with hh | hh
      · exact Or.inl ⟨hp,hl,hh⟩
      · exact Or.inr ⟨hp,hh,hu⟩
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,hl,hu.trans_le h3⟩
      · exact ⟨hp,h2.trans hl,hu⟩
  have h' : Disjoint (ssBlock X (1/56) 0.102) (ssBlock X 0.102 0.289) :=
    disjoint_left.mpr fun q hq hq' => (ssBlock_mem.mp hq').2.1.not_gt (ssBlock_mem.mp hq).2.2
  unfold sqPenalty
  rw [h, sum_union h']

lemma sqSwap (X : ℕ) (I : Finset ℕ) (a b : ℝ) :
    sqPenalty X I a b =
      ∑ p ∈ I, ∑ q ∈ ssBlock X a b with q ∣ sqN p, ssWeight X q := by
  unfold sqPenalty sqFiber
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma sqBlock_rough {X p : ℕ} (hp : p ∈ sqRough X) :
    (ssBlock X (1/56) 0.289).filter (fun q => q ∣ sqN p) =
      (sqN p).primeFactors.filter (fun q : ℕ => (q:ℝ) < ssY X) := by
  ext q
  rw [mem_filter,mem_filter,ssBlock_mem]
  constructor
  · rintro ⟨⟨hq,_,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(sqN_pos (sqRough_mem.mp hp).1).ne'⟩,hu⟩
  · rintro ⟨hh,hu⟩
    exact ⟨⟨Nat.prime_of_mem_primeFactors hh,(sqRough_mem.mp hp).2 q hh,hu⟩,
      Nat.dvd_of_mem_primeFactors hh⟩


end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
