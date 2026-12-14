import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Basic

/-! A coefficient test for simultaneous failure after substitution.
When two norms agree at index i their binary lifts have squares
agreeing at index 2i modulo four. -/

namespace CapelliSplit
open Polynomial PosSplit

theorem redSquare (p : ℤ[X]) (i : ℕ) :
    ((p^2).coeff (2*i) : F) = (p.coeff i : F) := by
  rw [← coeff_red, ← coeff_red]
  have he : red (p^2) = (red p)^2 := Polynomial.map_pow _ _
  rw [he, ← map_frobenius_expand, coeff_map, coeff_expand_mul' (by decide)]
  exact (show ∀ x : F, frobenius F 2 x = x by decide) _

theorem normRed {g p : ℤ[X]} (h : expand ℤ 2 g = p * p.comp (-X)) :
    red p = red g := by
  have hm : red (p.comp (-X)) = red p := by
    unfold red
    rw [Polynomial.map_comp,Polynomial.map_neg,map_X]
    have hh : -(X : R) = X := by
      ext i
      rw [coeff_neg]
      exact (show ∀ x : F, -x = x by decide) _
    rw [hh,comp_X]
  ext i
  rw [← coeff_expand_mul' (by decide : 0 < 2) (red g)]
  have he : red (expand ℤ 2 g) = expand F 2 (red g) := by
    unfold red
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow,Polynomial.map_comp,Polynomial.map_pow,map_X]
  rw [← he,h,show red (p * p.comp (-X)) = red p * red (p.comp (-X)) by
    exact Polynomial.map_mul _,hm,← sq,← map_frobenius_expand,coeff_map,coeff_expand_mul' (by decide)]
  exact (show ∀ x : F, x = frobenius F 2 x by decide) _

theorem evenDiff {p q : ℤ[X]} (he : red p = red q) :
    C (2:ℤ) ∣ p - q := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have ha := congrArg (fun t : R => t.coeff i) he
  simp only [coeff_red] at ha
  rw [coeff_sub]
  have ht : ((2:ℕ):ℤ) ∣ p.coeff i - q.coeff i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,ha,sub_self]
  exact ht

theorem squareCongr {p q : ℤ[X]} (he : red p = red q) (i : ℕ) :
    (p^2).coeff i ≡ (q^2).coeff i [ZMOD 4] := by
  obtain ⟨w,hw⟩ := evenDiff he.symm
  rw [Int.modEq_iff_dvd, ← coeff_sub]
  have hq : q = C (2:ℤ)*w+p := sub_eq_iff_eq_add.mp hw
  have hf : q^2 - p^2 = C (4:ℤ) * (w^2+w*p) := by rw [hq]; norm_num; ring
  rw [hf,coeff_C_mul]
  exact dvd_mul_right _ _

private theorem normHalf {g p : ℤ[X]} (h : expand ℤ 2 g = p * p.comp (-X)) (i : ℕ) :
    ∃ w : ℤ[X], (p^2).coeff (2*i) - g.coeff i = 2*(w^2).coeff (2*i) ∧
      2*w.coeff i = (1-(-1)^i) * p.coeff i := by
  have hm : red p = red (p.comp (-X)) := by
    ext j
    rw [coeff_red, coeff_red, twistCoeff, Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [show (-1:F) = 1 by decide,one_pow,one_mul]
  obtain ⟨w,hw⟩ := evenDiff hm
  refine ⟨w, ?_, ?_⟩
  · have he : p^2 + (p^2).comp (-X) - (expand ℤ 2 g + expand ℤ 2 g) = C (4:ℤ) * w^2 := by
      rw [pow_comp,h]
      calc
        _ = (p - p.comp (-X))^2 := by ring
        _ = _ := by rw [hw,mul_pow,← map_pow]; norm_num
    have hh := congrArg (fun t : ℤ[X] => t.coeff (2*i)) he
    simp only [coeff_sub,coeff_add,coeff_C_mul,twistCoeff,pow_mul (-1:ℤ),neg_one_sq,
      one_pow,one_mul,coeff_expand_mul' (by decide : 0 < 2)] at hh
    omega
  · have hh := congrArg (fun t : ℤ[X] => t.coeff i) hw
    simp only [coeff_sub,twistCoeff,coeff_C_mul] at hh
    rw [← hh]
    ring

theorem squareCompatible {g h p q u v : ℤ[X]}
    (eg : expand ℤ 2 g = p * p.comp (-X)) (eh : expand ℤ 2 h = q * q.comp (-X))
    (hu : red u = red g) (hv : red v = red h) {i : ℕ} (hi : g.coeff i = h.coeff i) :
    (u^2).coeff (2*i) ≡ (v^2).coeff (2*i) [ZMOD 4] := by
  refine (squareCongr (hu.trans (normRed eg).symm) _).trans (Int.ModEq.trans ?_
    (squareCongr ((normRed eh).trans hv.symm) _))
  obtain ⟨a,ha,hpa⟩ := normHalf eg i
  obtain ⟨b,hb,hqb⟩ := normHalf eh i
  have ha' : ((a.coeff i : ℤ) : F) = (b.coeff i : F) := by
    rcases neg_one_pow_eq_or ℤ i with e|e
    · rw [e, sub_self, zero_mul] at hpa hqb
      rw [show a.coeff i = b.coeff i by omega]
    · rw [e, show 1 - (-1:ℤ) = 2 by decide] at hpa hqb
      rw [show a.coeff i = p.coeff i by omega,show b.coeff i = q.coeff i by omega,
        ← coeff_red,← coeff_red, normRed eg,normRed eh,coeff_red,coeff_red,hi]
  have hmod : ((2:ℕ):ℤ) ∣ (a^2).coeff (2*i) - (b^2).coeff (2*i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,redSquare, redSquare, ha', sub_self]
  rw [Int.modEq_iff_dvd]
  norm_num at hmod
  omega

end CapelliSplit
