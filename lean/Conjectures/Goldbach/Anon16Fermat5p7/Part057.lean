import Conjectures.Goldbach.Anon16Fermat5p7.Part056
import Mathlib.NumberTheory.Padics.RingHoms

section
namespace F57Half
open Polynomial

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable abbrev incl : ℤ_[5] →+* ℚ_[5] := algebraMap _ _
noncomputable abbrev red : ℤ_[5] →+* F := PadicInt.toZMod

theorem inclInj : Function.Injective incl := by
  intro x y h
  exact PadicInt.coe_inj.mp h

private theorem bounded (p : ℚ_[5][X]) (hb : ∀ n, ‖p.coeff n‖ ≤ 1) :
    ∃ P : ℤ_[5][X], P.map incl = p := by
  let cc : ℕ → ℤ_[5] := fun i => ⟨p.coeff i, hb i⟩
  refine ⟨∑ i ∈ p.support, C (cc i) * X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  exact p.as_sum_support_C_mul_X_pow.symm

private theorem nonzero_image {p : ℚ_[5][X]} {P : ℤ_[5][X]} {x : ℚ_[5]} (hx : x ≠ 0)
    (hp : P.map incl = C x⁻¹ * p) (i : ℕ) (hi : p.coeff i = x) : P.map red ≠ 0 := by
  have h : incl (P.coeff i) = incl 1 := by
    rw [← coeff_map, hp, coeff_C_mul, hi, inv_mul_cancel₀ hx, map_one]
  intro hz
  have ht := congrArg (fun p : F[X] => p.coeff i) hz
  change (P.map red).coeff i = (0 : F[X]).coeff i at ht
  rw [coeff_map, inclInj h, map_one, coeff_zero] at ht
  exact one_ne_zero ht



theorem primitivePair (p q : ℚ_[5][X]) (hn : p ≠ 0 ∨ q ≠ 0) :
    ∃ (t : ℚ_[5]) (P Q : ℤ_[5][X]), t ≠ 0 ∧ P.map incl = C t * p ∧
    Q.map incl = C t * q ∧ (P.map red ≠ 0 ∨ Q.map red ≠ 0) := by
  classical
  let S := p.support.image p.coeff ∪ q.support.image q.coeff
  have hs : S.Nonempty := by
    rcases hn with h|h
    · exact Finset.Nonempty.mono Finset.subset_union_left
        ((support_nonempty.mpr h).image _)
    · exact Finset.Nonempty.mono Finset.subset_union_right
        ((support_nonempty.mpr h).image _)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S (fun t => ‖t‖) hs
  have hx0 : x ≠ 0 := by
    rcases Finset.mem_union.mp hx with h|h <;>
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h <;> exact mem_support_iff.mp hn
  have hbound (f : ℚ_[5][X]) (hf : f.support.image f.coeff ⊆ S) :
      ∀ n, ‖(C x⁻¹ * f).coeff n‖ ≤ 1 := by
    intro n
    rw [coeff_C_mul]
    by_cases he : f.coeff n = 0
    · simp [he]
    have hh := hmax (f.coeff n) (hf (Finset.mem_image_of_mem _ (mem_support_iff.mpr he)))
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_one]
    exact hh
  obtain ⟨P,hP⟩ := bounded _ (hbound p Finset.subset_union_left)
  obtain ⟨Q,hQ⟩ := bounded _ (hbound q Finset.subset_union_right)
  refine ⟨x⁻¹,P,Q,inv_ne_zero hx0,hP,hQ,?_⟩
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact Or.inl (nonzero_image hx0 hP i hi)
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact Or.inr (nonzero_image hx0 hQ i hi)

end F57Half
end

section
namespace F57Half
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩



theorem noLocalNorm11 (p q : ℚ_[5][X]) (c : ℚ_[5]) (k : ℤ_[5]) (hk : red k = 0)
    (ha : p.natDegree ≤ 5) (hn : p ≠ 0 ∨ q ≠ 0)
    (he : p^2 - (C (1-incl k) * X^7 + C (incl k))*q^2 = C c * (X-1)^11) : False := by
  obtain ⟨t,P,Q,_,hP,hQ,hN⟩ := primitivePair p q hn
  let H : ℤ_[5][X] := P^2 - (C (1-k) * X^7 + C k)*Q^2
  have hH : H.map incl = C (t^2*c) * (X-1)^11 := by
    dsimp only [H]
    rw [Polynomial.map_sub, Polynomial.map_pow, hP, Polynomial.map_mul, Polynomial.map_pow,
      hQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_sub, map_one, map_mul, map_pow]
    linear_combination C t^2 * he
  let d := -(H.coeff 0)
  have hd : incl d = t^2*c := by
    dsimp only [d]
    rw [map_neg, ← coeff_map, hH, coeff_zero_eq_eval_zero]
    norm_num
  have hi : H = C d * (X-1)^11 := by
    apply Polynomial.map_injective incl inclInj
    rw [hH, Polynomial.map_mul, Polynomial.map_C, hd, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  have hr := congrArg (Polynomial.map red) hi
  dsimp only [H] at hr
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, map_sub, map_one, hk,
    sub_zero, map_zero, one_mul, add_zero] at hr
  have hdeg : (P.map red).natDegree ≤ 5 := by
    apply Polynomial.natDegree_map_le.trans
    rw [← natDegree_map_eq_of_injective inclInj P, hP]
    exact (natDegree_C_mul_le _ _).trans ha
  exact noNorm11 _ _ _ hdeg hN hr

end F57Half
end

section
namespace F57Half
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem incompatible (x : ℚ_[5]) (n : ℕ) (hn : 0 < n)
    (hnd : ¬ (n : ℤ) ∣ 9) : ‖x^n‖ ≠ ‖(5 : ℚ_[5])^9‖ := by
  intro h
  have hv : (5 : ℚ_[5])^9 ≠ 0 := by norm_num
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne', norm_zero] at h
    exact hv (norm_eq_zero.mp h.symm)
  rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero n hx),
    Padic.norm_eq_zpow_neg_valuation hv, zpow_right_inj₀ (by norm_num) (by norm_num),
    neg_inj, Padic.valuation_pow, Padic.valuation_pow] at h
  have h5 : Padic.valuation (5 : ℚ_[5]) = 1 := by simp
  rw [h5, mul_one] at h
  exact hnd ⟨x.valuation, by exact_mod_cast h.symm⟩

theorem d7Ratio {x y : ℚ_[5]} (h : y^2 = 4*x^7 + 5^9) :
    x ≠ 0 ∧ y ≠ 0 ∧ ∃ k : ℤ_[5], red k = 0 ∧ incl k * y^2 = 5^9 ∧
      (1-incl k) * y^2 = 4*x^7 := by
  have h2 := incompatible y 2 (by decide) (by decide)
  have h7 := incompatible x 7 (by decide) (by decide)
  have hn : ‖(5 : ℚ_[5])^9‖ < ‖y^2‖ := by
    by_contra! ht
    have hh := lt_of_le_of_ne ht h2
    rw [h] at hh
    have he := Padic.norm_eq_of_norm_add_lt_right hh
    have h4 : ‖(4 : ℚ_[5])‖ = 1 := by
      simpa using (Padic.norm_natCast_eq_one_iff (p := 5) (n := 4)).2 (by decide)
    rw [norm_mul, h4, one_mul] at he
    exact h7 he
  have hx : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 7 ≠ 0), mul_zero, zero_add] at h
    exact h2 (congrArg norm h)
  have hy2 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hn)
  have hy : y ≠ 0 := fun hh => hy2 (by simp [hh])
  have hlt : ‖(5 : ℚ_[5])^9 / y^2‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hy2)]
    exact hn
  let k : ℤ_[5] := ⟨(5 : ℚ_[5])^9 / y^2, hlt.le⟩
  have he : incl k * y^2 = 5^9 := div_mul_cancel₀ ((5 : ℚ_[5])^9) hy2
  refine ⟨hx,hy,k,?_,he,?_⟩
  · change k ∈ RingHom.ker (PadicInt.toZMod (p := 5))
    rw [PadicInt.ker_toZMod]
    exact PadicInt.not_isUnit_iff.mpr hlt
  · linear_combination h - he

end F57Half
end

section
namespace F57Half
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem noPadicNorm11 {x y : ℚ_[5]} (h : y^2 = 4*x^7 + 5^9)
    (A B : ℚ_[5][X]) (c : ℚ_[5]) (hc : c ≠ 0) (ha : A.natDegree ≤ 5)
    (he : A^2 - (4*X^7 + 5^9)*B^2 = C c*(X-C x)^11) : False := by
  obtain ⟨hx, _, k, hk, hk0,hk1⟩ := d7Ratio h
  let t : ℚ_[5][X] := C x * X
  let p := A.comp t
  let q := C y * B.comp t
  have hcoeff : (C (1-incl k) * X^7 + C (incl k)) * (C y)^2 =
      4 * t^7 + 5^9 := by
    rw [add_mul, mul_right_comm, ← map_pow, ← map_mul, ← map_mul, hk0, hk1]
    dsimp only [t]
    simp only [map_mul, map_pow, map_ofNat, mul_pow]
    ring
  have heq : p^2 - (C (1-incl k) * X^7 + C (incl k))*q^2 =
      C (c*x^11) * (X-1)^11 := by
    have hh := congrArg (fun R : ℚ_[5][X] => R.comp t) he
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, ofNat_comp, Nat.cast_ofNat] at hh
    dsimp only [p, q]
    rw [mul_pow, ← mul_assoc, hcoeff, hh, map_mul, map_pow]
    rw [show t - C x = C x * (X - 1) by dsimp only [t]; ring, mul_pow, mul_assoc]
  have hdeg : p.natDegree ≤ 5 := by
    dsimp only [p,t]
    rwa [natDegree_comp, natDegree_C_mul hx, natDegree_X, mul_one]
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! hz
    rw [hz.1,hz.2,zero_pow (by decide : 2 ≠ 0), mul_zero,sub_zero] at heq
    have hnc := mul_ne_zero hc (pow_ne_zero 11 hx)
    have hnX : (X-1 : ℚ_[5][X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℚ_[5])
    exact mul_ne_zero (C_ne_zero.mpr hnc) (pow_ne_zero 11 hnX) heq.symm
  exact noLocalNorm11 p q _ k hk hdeg hne heq

theorem noRationalNorm11 {x y : ℚ} (h : y^2 = 4*x^7 + 5^9)
    (A B : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (ha : A.natDegree ≤ 5)
    (he : A^2 - (4*X^7 + 5^9)*B^2 = C c*(X-C x)^11) : False := by
  let i : ℚ →+* ℚ_[5] := Rat.castHom _
  have hh := congrArg (Polynomial.map i) he
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat] at hh
  apply noPadicNorm11 (x := i x) (y := i y) _ _ _ _ _ _ hh
  · rw [← map_pow, h, map_add, map_mul, map_pow, map_pow, map_ofNat, map_ofNat]
  · exact fun he' => hc (i.injective (he'.trans (map_zero i).symm))
  · exact natDegree_map_le.trans ha

end F57Half
end
