import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.QuarticTest

/-! The tight quartic case, with both endpoints three. Give the
complement endpoints two and one. Parity excludes quadratic factors,
and a linear factor would require vanishing at minus two. -/

namespace CapelliSplit.Four
open Polynomial PosSplit

private theorem noPair21 {B C D : ℤ} (hb : B % 2 = 1) (hc : (C+D) % 2 = 1) :
    NoPair 2 B C D 1 := by
  rintro t ht ⟨x,hx⟩ _ _ he
  have hl : t = 3 ∨ t = -3 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    by_contra! h
    have ha : -2 ≤ t := by omega
    have hu' : t ≤ 2 := by omega
    nlinarith [sq_nonneg x]
  have hbd : B*D % 2 = D % 2 := by rw [Int.mul_emod,hb,one_mul,Int.emod_emod]
  have hbb : B*B % 2 = 1 := by rw [Int.mul_emod,hb]; decide
  rw [mul_assoc t B D,mul_assoc 2 D D,one_mul] at he
  rcases hl with rfl|rfl <;> norm_num at he <;> omega

private theorem noLinear21 {B C D : ℤ} (hb : B % 2 = 1) (hc : (C+D) % 2 = 1)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (ht : 18 - 2*B + 4*C - 8*D ≠ 0) : NoLinear 2 B C D 1 := by
  intro c a hc' ha hz
  obtain ⟨hl,hu⟩ := abs_le.mp hc'
  obtain ⟨hl',hu'⟩ := abs_le.mp ha
  rcases (show a = 1 ∨ a = -1 by omega) with rfl|rfl <;>
    interval_cases c <;> norm_num <;> omega

private theorem strong21 {g : ℤ[X]} (hd : g.natDegree = 4)
    (ha : g.coeff 0 = 2) (he : g.coeff 4 = 1)
    (hp : ∀ i ≤ 4, 1 ≤ g.coeff i)
    (hb : g.coeff 1 % 2 = 1) (hc : (g.coeff 2+g.coeff 3) % 2 = 1)
    (ht : 18 - 2*g.coeff 1 + 4*g.coeff 2 - 8*g.coeff 3 ≠ 0) : Strong g := by
  have prim : g.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    exact isUnit_of_dvd_one (he ▸ (C_dvd_iff_dvd_coeff _ _).mp hr 4)
  refine smallEdge (irreducibleFour hd prim (by omega) (by omega) ?_ ?_) hd (by omega)
  · rw [ha,he]
    exact noLinear21 hb hc (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide)) ht
  · rw [ha,he]
    exact noPair21 hb hc

private def digits (x y z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | 2 => y
  | 3 => z
  | _ => 2

private noncomputable def piece (x y z : ℤ) := ofCoeffs 4 (digits x y z)

variable {f : ℤ[X]}

private theorem trial (hf : Good f 4) (ha : f.coeff 0 = 3) (he : f.coeff 4 = 3)
    (x y z : ℤ) (hw : test 1 x y z 2 = true)
    (hx : 1 ≤ x ∧ x < f.coeff 1) (hy : 1 ≤ y ∧ y < f.coeff 2) (hz : 1 ≤ z ∧ z < f.coeff 3)
    (hb : (f.coeff 1-x) % 2 = 1) (hc : (f.coeff 2-y+(f.coeff 3-z)) % 2 = 1)
    (ht : 18 - 2*(f.coeff 1-x) + 4*(f.coeff 2-y) - 8*(f.coeff 3-z) ≠ 0) :
    Solved f 4 := by
  let h := piece x y z
  have hh : h.natDegree = 4 := natDegree_ofCoeffs (by simp [digits])
  have hv (i : ℕ) (hi : i ≤ 4) : h.coeff i = digits x y z i := coeff_ofCoeffs _ _ hi
  have h₀ : h.coeff 0 = 1 := hv _ (by decide)
  have h₁ : h.coeff 1 = x := hv _ (by decide)
  have h₂ : h.coeff 2 = y := hv _ (by decide)
  have h₃ : h.coeff 3 = z := hv _ (by decide)
  have h₄ : h.coeff 4 = 2 := hv _ (by decide)
  have hp : ∀ i ≤ 4, 1 ≤ (f-h).coeff i ∧ 1 ≤ h.coeff i := by
    intro i hi
    rw [coeff_sub]
    interval_cases i <;> omega
  have hd : (f-h).natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le _ _).trans (max_le hf.1.le hh.le))
    have := (hp 4 le_rfl).1
    omega
  refine ⟨f-h,h,hd,hh,hp,?_,?_,sub_add_cancel _ _⟩
  · apply strong21 hd _ _ (fun i hi => (hp i hi).1) <;>
      simp only [coeff_sub,h₀,h₁,h₂,h₃,h₄] <;> omega
  · refine smallEdge (testSound hh ?_) hh (by omega)
    rwa [h₀,h₁,h₂,h₃,h₄]


private theorem firstEven (hf : Good f 4) (ha : f.coeff 0 = 3) (he : f.coeff 4 = 3)
    (hb : f.coeff 1 % 2 = 0) : Solved f 4 := by
  have h₁ := hf.2 1 (by decide)
  have h₂ := hf.2 2 (by decide)
  have h₃ := hf.2 3 (by decide)
  by_cases h : (f.coeff 2+f.coeff 3) % 2 = 0
  · by_cases ht : 18 - 2*(f.coeff 1-1) + 4*(f.coeff 2-1) - 8*(f.coeff 3-2) = 0
    · apply trial hf ha he 1 2 1 (by decide +kernel) <;> omega
    · apply trial hf ha he 1 1 2 (by decide +kernel) <;> omega
  · by_cases ht : 18 - 2*(f.coeff 1-1) + 4*(f.coeff 2-1) - 8*(f.coeff 3-1) = 0
    · apply trial hf ha he 1 2 2 (by decide +kernel) <;> omega
    · apply trial hf ha he 1 1 1 (by decide +kernel) <;> omega

theorem tight (hf : Good f 4) (ha : f.coeff 0 = 3) (he : f.coeff 4 = 3) : Solved f 4 := by
  by_cases h : f.coeff 1 % 2 = 0
  · exact firstEven hf ha he h
  by_cases h' : f.coeff 3 % 2 = 0
  · apply back hf
    refine firstEven (goodReverse hf) ?_ ?_ ?_
    · rw [coeff_reverse,hf.1,revAt_le (by decide),Nat.sub_zero,he]
    · rw [coeff_reverse,hf.1,revAt_le (by decide),Nat.sub_self,ha]
    · rw [coeff_reverse,hf.1,revAt_le (by decide)]
      exact h'
  have h₁ := hf.2 1 (by decide)
  have h₂ := hf.2 2 (by decide)
  have h₃ := hf.2 3 (by decide)
  by_cases hb : (f.coeff 2+f.coeff 3) % 2 = 1
  · by_cases ht : 18 - 2*(f.coeff 1-2) + 4*(f.coeff 2-1) - 8*(f.coeff 3-1) = 0
    · apply trial hf ha he 2 2 2 (by decide +kernel) <;> omega
    · apply trial hf ha he 2 1 1 (by decide +kernel) <;> omega
  · by_cases ht : 18 - 2*(f.coeff 1-2) + 4*(f.coeff 2-2) - 8*(f.coeff 3-1) = 0
    · by_cases hbig : 5 ≤ f.coeff 1
      · apply trial hf ha he 4 1 2 (by decide +kernel) <;> omega
      · apply trial hf ha he 2 1 4 (by decide +kernel) <;> omega
    · apply trial hf ha he 2 2 1 (by decide +kernel) <;> omega

end CapelliSplit.Four
