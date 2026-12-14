import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Basic
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Direct

/-! Reflection commutes with expansion by two. The final assembly
uses the coefficient argument of split_of_reverse from the Direct
module of AlgfPolyPoscoeffEqualDegreeConjecture. -/

namespace CapelliSplit
open Polynomial PosSplit

variable {n : ℕ} {f g h : ℤ[X]}

private theorem reverseIrred (hg : g.coeff 0 ≠ 0) (hi : Irreducible g) :
    Irreducible g.reverse := by
  have hc : g.reverse.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse,leadingCoeff_ne_zero]
    exact fun he => hg (by rw [he,coeff_zero])
  apply irr_of_reverse hc
  rwa [reverse_twice hg]

private theorem expandReverse (hg : g.coeff 0 ≠ 0) :
    expand ℤ 2 g.reverse = (expand ℤ 2 g).reverse := by
  have hx : (expand ℤ 2 g).coeff 0 ≠ 0 := by simp [coeff_expand (by decide : 0 < 2),hg]
  ext i
  by_cases hi : i ≤ g.natDegree * 2
  · rw [coeff_reverse,natDegree_expand,revAt_le hi,coeff_expand (by decide : 0 < 2),
      coeff_expand (by decide : 0 < 2)]
    split_ifs <;> try omega
    · rw [coeff_reverse,revAt_le (by omega)]
      congr 1
      omega
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_expand,reverse_deg hg]; omega),
      coeff_eq_zero_of_natDegree_lt (by rw [reverse_deg hx,natDegree_expand]; omega)]

theorem reverseStrong (hg : g.coeff 0 ≠ 0) (hi : Strong g) :
    Strong g.reverse := by
  refine ⟨reverseIrred hg hi.1,?_⟩
  rw [expandReverse hg]
  exact reverseIrred (by simp [coeff_expand (by decide : 0 < 2),hg]) hi.2

theorem goodReverse (hf : Good f n) : Good f.reverse n := by
  have h0 := hf.2 0 (by omega)
  refine ⟨(reverse_deg (by omega : f.coeff 0 ≠ 0)).trans hf.1,?_⟩
  intro i hi
  rw [coeff_reverse,hf.1,revAt_le hi]
  exact hf.2 _ (by omega)

theorem reverseSolution (hs : Solved f n) : Solved f.reverse n := by
  obtain ⟨g,h,hg,hh,hp,h₁,h₂,rfl⟩ := hs
  have hz := hp 0 (by omega)
  have hg' : g.coeff 0 ≠ 0 := by omega
  have hh' : h.coeff 0 ≠ 0 := by omega
  refine ⟨g.reverse,h.reverse,(reverse_deg hg').trans hg,(reverse_deg hh').trans hh,?_,
    reverseStrong hg' h₁,reverseStrong hh' h₂,?_⟩
  · intro i hi
    rw [coeff_reverse,coeff_reverse,hg,hh,revAt_le hi]
    exact hp _ (by omega)
  · have H : (g+h).natDegree = n := by
      apply le_antisymm
      · exact (natDegree_add_le _ _).trans (max_le hg.le hh.le)
      · apply le_natDegree_of_ne_zero
        rw [coeff_add]
        have := hp n le_rfl
        omega
    unfold reverse
    rw [hg,hh,H,reflect_add]

theorem back (hf : Good f n) (hs : Solved f.reverse n) : Solved f n := by
  have h0 := hf.2 0 (by omega)
  have h := reverseSolution hs
  rwa [reverse_twice (by omega : f.coeff 0 ≠ 0)] at h

theorem withReverse (hf : Good f n) (hg : g.natDegree = n) (hh : h.natDegree = n)
    (ig : Strong g) (ih : Strong h)
    (hcoeff : ∀ i ≤ n, 1 ≤ g.coeff (n-i) ∧ 1 ≤ h.coeff i ∧
      g.coeff (n-i) + h.coeff i = f.coeff i) : Solved f n := by
  have hg₀ : g.coeff 0 ≠ 0 := by
    have ht := (hcoeff n le_rfl).1
    rw [Nat.sub_self] at ht
    omega
  have hgr : g.reverse.natDegree = n := (reverse_deg hg₀).trans hg
  have hval (i : ℕ) (hi : i ≤ n) : g.reverse.coeff i = g.coeff (n-i) := by
    rw [coeff_reverse,hg,revAt_le hi]
  refine ⟨g.reverse,h,hgr,hh,?_,reverseStrong hg₀ ig,ih,?_⟩
  · intro i hi
    rw [hval i hi]
    exact ⟨(hcoeff i hi).1,(hcoeff i hi).2.1⟩
  · ext i
    rw [coeff_add]
    by_cases hi : i ≤ n
    · rw [hval i hi]
      exact (hcoeff i hi).2.2
    · rw [coeff_eq_zero_of_natDegree_lt (show g.reverse.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show h.natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (hf.1.trans_lt (lt_of_not_ge hi)), zero_add]

end CapelliSplit
