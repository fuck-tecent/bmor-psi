import Conjectures.Goldbach.Ogp12SieveShift.SsBasis

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open scoped Classical

def ssRough (c : ℤ) (X : ℕ) :=
  (ssA c X).filter fun p => ∀ q ∈ ssPr (ssZ X), ¬q ∣ ssN c p

lemma ssRough_mem {c : ℤ} {X p : ℕ} : p ∈ ssRough c X ↔ p ∈ ssA c X ∧
    ∀ q ∈ (ssN c p).primeFactors, ssZ X ≤ (q:ℝ) := by
  rw [ssRough,mem_filter]
  refine and_congr_right fun hp => ?_
  constructor
  · intro h q hq
    exact le_of_not_gt fun hl => h q (mem_ssPr.mpr ⟨Nat.prime_of_mem_primeFactors hq,hl⟩)
      (Nat.dvd_of_mem_primeFactors hq)
  · intro h q hq hd
    obtain ⟨h1,h2⟩ := mem_ssPr.mp hq
    exact h2.not_ge (h q (Nat.mem_primeFactors.mpr ⟨h1,hd,(ssN_pos hp).ne'⟩))

def ssBlock (X : ℕ) (a b : ℝ) := ssPr ((X:ℝ)^b) \ ssPr ((X:ℝ)^a)

lemma ssBlock_mem {X q : ℕ} {a b : ℝ} :
    q ∈ ssBlock X a b ↔ q.Prime ∧ (X:ℝ)^a ≤ (q:ℝ) ∧ (q:ℝ) < (X:ℝ)^b := by
  rw [ssBlock, Finset.mem_sdiff, mem_ssPr, mem_ssPr]
  constructor
  · rintro ⟨⟨hp,hu⟩,hn⟩
    exact ⟨hp,le_of_not_gt (fun hl => hn ⟨hp,hl⟩),hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hp,hu⟩,fun h => hl.not_gt h.2⟩

def ssT (X q : ℕ) := Real.log q / Real.log X
def ssWeight (X q : ℕ) := 1 - ssT X q / 0.289

lemma ssT_range {X q : ℕ} {a b : ℝ} (hx : 1 < X) (hq : q ∈ ssBlock X a b) :
    ssT X q ∈ Set.Ico a b := by
  obtain ⟨hp,hl,hu⟩ := ssBlock_mem.mp hq
  have hx' : (1:ℝ) < X := Nat.one_lt_cast.mpr hx
  have hx0 : (0:ℝ) < X := by linarith
  have h1 := Real.log_le_log (by positivity) hl
  have h2 := Real.log_lt_log (Nat.cast_pos.mpr hp.pos) hu
  rw [Real.log_rpow hx0] at h1 h2
  exact ⟨(le_div_iff₀ (Real.log_pos hx')).mpr h1,(div_lt_iff₀ (Real.log_pos hx')).mpr h2⟩

lemma ssWeight_mem {X q : ℕ} {a b : ℝ} (hx : 1 < X) (hq : q ∈ ssBlock X a b)
    (ha : 0 ≤ a) (hb : b ≤ 0.289) : ssWeight X q ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := ssT_range hx hq
  unfold ssWeight
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ)<0.289)).mpr (h2.le.trans hb)),
    sub_le_self _ (div_nonneg (ha.trans h1) (by norm_num))⟩

def ssFiber (c : ℤ) (I : Finset ℕ) (q : ℕ) := I.filter (fun p => q ∣ ssN c p)

def ssPenalty (c : ℤ) (X : ℕ) (I : Finset ℕ) (a b : ℝ) :=
  ∑ q ∈ ssBlock X a b, ssWeight X q * (ssFiber c I q).card

lemma ssWeight_split (c : ℤ) (X : ℕ) (I : Finset ℕ) :
    ssPenalty c X I (1/56) 0.289 =
      ssPenalty c X I (1/56) 0.102 + ssPenalty c X I 0.102 0.289 := by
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
  unfold ssPenalty
  rw [h, sum_union h']

lemma ssSwap (c : ℤ) (X : ℕ) (I : Finset ℕ) (a b : ℝ) :
    ssPenalty c X I a b =
      ∑ p ∈ I, ∑ q ∈ ssBlock X a b with q ∣ ssN c p, ssWeight X q := by
  unfold ssPenalty ssFiber
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma ssBlock_rough {c : ℤ} {X p : ℕ} (hp : p ∈ ssRough c X) :
    (ssBlock X (1/56) 0.289).filter (fun q => q ∣ ssN c p) =
      (ssN c p).primeFactors.filter (fun q : ℕ => (q:ℝ) < ssY X) := by
  ext q
  rw [mem_filter,mem_filter,ssBlock_mem]
  constructor
  · rintro ⟨⟨hq,_,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(ssN_pos (ssRough_mem.mp hp).1).ne'⟩,hu⟩
  · rintro ⟨hh,hu⟩
    exact ⟨⟨Nat.prime_of_mem_primeFactors hh,(ssRough_mem.mp hp).2 q hh,hu⟩,
      Nat.dvd_of_mem_primeFactors hh⟩

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
