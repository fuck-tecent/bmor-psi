import Mathlib
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Foundations

/-! Factoring after the substitution X² gives a norm under the involution X ↦ -X.
Both endpoint restrictions and the congruence on the interior come from this norm. -/

namespace CapelliSplit
open Polynomial PosSplit

def Strong (g : ℤ[X]) : Prop := Irreducible g ∧ Irreducible (expand ℤ 2 g)

def Solved (f : ℤ[X]) (n : ℕ) : Prop :=
  ∃ g h : ℤ[X], g.natDegree = n ∧ h.natDegree = n ∧
    (∀ i ≤ n, 1 ≤ g.coeff i ∧ 1 ≤ h.coeff i) ∧ Strong g ∧ Strong h ∧ g + h = f

theorem twistCoeff (p : ℤ[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = (-1)^i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [add_comp, coeff_add, coeff_add, ha, hb, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp, neg_eq_neg_one_mul (X:ℤ[X]),
      mul_pow, ← mul_assoc, ← map_one (C:ℤ →+* ℤ[X]), ← map_neg, ← map_pow, ← map_mul,
      C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, coeff_monomial_apply,
      coeff_monomial_apply]
    split <;> simp_all [mul_comm]

theorem normContract (p : ℤ[X]) :
    ∃ q : ℤ[X], expand ℤ 2 q = p * p.comp (-X) := by
  let t := p * p.comp (-X)
  have ht : t.comp (-X) = t := by
    unfold t
    rw [mul_comp,comp_neg_X_comp_neg_X, mul_comm]
  refine ⟨contract 2 t, ?_⟩
  change expand ℤ 2 (contract 2 t) = t
  ext i
  rw [coeff_expand (by decide)]
  split
  · rename_i hi
    rw [coeff_contract (by decide),Nat.div_mul_cancel hi]
  · rename_i hi
    have ho : Odd i := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    have hh := twistCoeff t i
    rw [ht, ho.neg_one_pow] at hh
    omega

theorem badNorm {g : ℤ[X]} (hi : Irreducible g) (h0 : 0 < g.coeff 0)
    (hbad : ¬ Irreducible (expand ℤ 2 g)) :
    ∃ p : ℤ[X], expand ℤ 2 g = p * p.comp (-X) := by
  have hn : ¬ IsUnit (expand ℤ 2 g) := by
    intro hu
    obtain ⟨a,ha,he⟩ := Polynomial.isUnit_iff.mp hu
    rw [← expand_C (p := 2),expand_inj (by decide)] at he
    exact hi.not_isUnit (Polynomial.isUnit_iff.mpr ⟨_,ha,he⟩)
  obtain ⟨p,q,he,hp,hq⟩ : ∃ p q, expand ℤ 2 g = p*q ∧ ¬IsUnit p ∧ ¬IsUnit q := by
    by_contra! h
    exact hbad ⟨hn,fun _ _ e => or_iff_not_imp_left.mpr (h _ _ e)⟩
  obtain ⟨u,hu⟩ := normContract p
  obtain ⟨v,hv⟩ := normContract q
  have hnu : ¬IsUnit u := fun h => hp (isUnit_of_mul_isUnit_left (hu ▸ h.map (expand ℤ 2)))
  have hnv : ¬IsUnit v := fun h => hq (isUnit_of_mul_isUnit_left (hv ▸ h.map (expand ℤ 2)))
  have hgg : g*g = u*v := by
    apply expand_injective (by decide : 0 < 2)
    have hfix : (expand ℤ 2 g).comp (-X) = expand ℤ 2 g := by
      rw [expand_eq_comp_X_pow, comp_assoc, pow_comp,X_comp, neg_sq]
    rw [map_mul, map_mul, hu, hv]
    nth_rw 2 [← hfix]
    rw [he, mul_comp]
    ring
  have hvu : g ∣ u := by
    rcases (irreducible_iff_prime.mp hi).dvd_or_dvd (show g ∣ u*v by rw [← hgg]; exact dvd_mul_right _ _) with h|h
    · exact h
    obtain ⟨c,hc⟩ := h
    rw [hc, mul_left_comm u] at hgg
    have ht := (hi.isUnit_or_isUnit (mul_left_cancel₀ hi.ne_zero hgg)).resolve_left hnu
    exact ⟨↑ht.unit⁻¹, by rw [mul_left_cancel₀ hi.ne_zero hgg, mul_assoc]; simp⟩
  obtain ⟨c,hc⟩ := hvu
  rw [hc, mul_assoc] at hgg
  have huc := (hi.isUnit_or_isUnit (mul_left_cancel₀ hi.ne_zero hgg)).resolve_right hnv
  obtain ⟨a,ha,hac⟩ := Polynomial.isUnit_iff.mp huc
  rw [hc,← hac,map_mul,expand_C] at hu
  refine ⟨p,?_⟩
  rcases Int.isUnit_iff.mp ha with rfl|rfl
  · simpa using hu
  have H := congrArg (fun f : ℤ[X] => f.coeff 0) hu
  simp only [mul_coeff_zero, twistCoeff,pow_zero,one_mul,coeff_C_zero,coeff_expand
    (by decide : 0 < 2),dvd_zero,ite_true,Nat.zero_div] at H
  nlinarith [sq_nonneg (p.coeff 0)]

theorem normEnds {g p : ℤ[X]} (h : expand ℤ 2 g = p * p.comp (-X))
    (hl : 0 < g.leadingCoeff) : g.coeff 0 = (p.coeff 0)^2 ∧
    g.natDegree = p.natDegree ∧ Even g.natDegree ∧ g.leadingCoeff = p.leadingCoeff^2 := by
  have hn : g ≠ 0 := fun e => hl.ne' (by rw [e,leadingCoeff_zero])
  have he : expand ℤ 2 g ≠ 0 := mt (expand_eq_zero (by decide : 0 < 2)).mp hn
  rw [h] at he
  have hp := mul_ne_zero_iff.mp he
  have hd := congrArg natDegree h
  rw [natDegree_expand,natDegree_mul hp.1 hp.2,natDegree_comp,natDegree_neg,natDegree_X] at hd
  have hd' : g.natDegree = p.natDegree := by omega
  have ha := congrArg leadingCoeff h
  rw [leadingCoeff_expand (by decide),leadingCoeff_mul,comp_neg_X_leadingCoeff_eq] at ha
  have heven : Even p.natDegree := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at ha
    nlinarith [sq_nonneg p.leadingCoeff]
  rw [heven.neg_one_pow,one_mul,← sq] at ha
  refine ⟨?_,hd',hd'.symm ▸ heven,ha⟩
  have hc := congrArg (fun u : ℤ[X] => u.coeff 0) h
  simpa only [mul_coeff_zero, twistCoeff, pow_zero, one_mul, sq,
    coeff_expand (by decide : 0 < 2),dvd_zero,ite_true,Nat.zero_div] using hc

theorem strongOfEnds {g : ℤ[X]} (hi : Irreducible g) (h0 : 0 < g.coeff 0)
    (hl : 0 < g.leadingCoeff)
    (avoid : ∀ a b : ℤ, g.coeff 0 = a^2 → g.leadingCoeff = b^2 → Even g.natDegree → False) :
    Strong g := by
  refine ⟨hi, ?_⟩
  by_contra hb
  obtain ⟨p,hp⟩ := badNorm hi h0 hb
  obtain ⟨e,-,he,el⟩ := normEnds hp hl
  exact avoid _ _ e el he

theorem strongOfOdd {g : ℤ[X]} {n : ℕ} (hi : Irreducible g)
    (hd : g.natDegree = n) (hc : ∀ i ≤ n, 1 ≤ g.coeff i) (ho : Odd n) : Strong g := by
  apply strongOfEnds hi (hc _ (Nat.zero_le n))
  · rw [leadingCoeff,hd]
    exact hc _ le_rfl
  · exact fun _ _ _ _ he => Nat.not_even_iff_odd.mpr ho (hd ▸ he)

theorem solvedOdd {f : ℤ[X]} {n : ℕ} (hn : Odd n) (s : Split f n) : Solved f n := by
  obtain ⟨g,h,hg,hh,hc,ig,ih,e⟩ := s
  exact ⟨g,h,hg,hh,hc,strongOfOdd ig hg (fun i hi => (hc i hi).1) hn,
    strongOfOdd ih hh (fun i hi => (hc i hi).2) hn,e⟩

theorem smallEdge {g : ℤ[X]} {n : ℕ} (hi : Irreducible g)
    (hd : g.natDegree = n) (he : (g.coeff 0 = 1 ∧ g.coeff n = 2) ∨
      (g.coeff 0 = 2 ∧ 0 < g.coeff n) ∨ (0 < g.coeff 0 ∧ g.coeff n = 3) ∨
      (0 < g.coeff 0 ∧ g.coeff n = 2) ∨ (g.coeff 0 = 3 ∧ 0 < g.coeff n)) : Strong g := by
  apply strongOfEnds hi (by omega)
  · rw [leadingCoeff,hd]
    omega
  · intro a b ha hb _
    rw [leadingCoeff,hd] at hb
    have aux (x : ℤ) : x^2 ≤ 1 ∨ 4 ≤ x^2 := by
      by_cases hx : x ≤ -2 ∨ 2 ≤ x
      · right; rcases hx with h|h <;> nlinarith
      left; have h1 : -1 ≤ x := by omega
      have h2 : x ≤ 1 := by omega
      nlinarith
    have := aux a
    have := aux b
    omega

end CapelliSplit
