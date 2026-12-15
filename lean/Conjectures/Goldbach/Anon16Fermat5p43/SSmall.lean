import Conjectures.Goldbach.Anon16Fermat5p43.SRoot
import Conjectures.Goldbach.Anon16Fermat5p43.SSound
import Conjectures.Goldbach.Anon16Fermat5p43.SData

noncomputable section
namespace F543Real.Cert
open Finset NumberField

def tr : ℕ → R
  | 0 => 2
  | 1 => 2-lam
  | n+2 => (2-lam)*tr (n+1)-tr n

def elem (a : ℤ) : Terms → R
  | [] => a
  | (i,c)::xs => c * tr i + elem a xs

variable {E : Type*} [Field E] {u : E} {j : R →+* E}

theorem tr_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (i : ℕ) :
    j (tr i) = u^i + (u^i)⁻¹ := by
  induction i using Nat.twoStepInduction with
  | zero => rw [tr,map_ofNat,pow_zero,inv_one]; norm_num
  | one => rw [tr,map_sub,map_ofNat,hu,pow_one]; ring
  | more n h h' =>
    rw [tr,map_sub,map_mul,map_sub,map_ofNat,h,h',hu,pow_succ u (n+1),pow_succ]
    have hn := pow_ne_zero n h0
    field_simp
    ring

theorem elem_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (a : ℤ) (xs : Terms) :
    j (elem a xs) = coord u a xs := by
  induction xs with
  | nil => rw [elem,coord,map_intCast]
  | cons x xs ih =>
    rw [elem,coord,map_add,map_mul,map_intCast,tr_map h0 hu,ih]

theorem iter_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) {σ : R ≃ₐ[ℤ] R}
    (hs : σ lam = lam^3-6*lam^2+9*lam) (n : ℕ) :
    j ((σ^n) lam) = 2-u^(3^n)-(u^(3^n))⁻¹ := by
  induction n with
  | zero => rw [pow_zero,AlgEquiv.one_apply,hu,pow_zero,pow_one]
  | succ n ih =>
    rw [pow_succ,AlgEquiv.mul_apply,hs]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,ih]
    rw [pow_succ (3:ℕ) n, pow_mul]
    have hn := pow_ne_zero (3^n) h0
    field_simp
    ring

theorem certified_product {q : ℕ} (h : Covered q) :
    ∃ (σ : R ≃ₐ[ℤ] R) (g : R) (d : ℤ), d.natAbs = q ∧ (∏ i ∈ range 21, (σ^i) g) = (d:R) := by
  let E := AlgebraicClosure K
  let j := (algebraMap K E).comp (algebraMap R K)
  have hj : Function.Injective j := (algebraMap K E).injective.comp RingOfIntegers.coe_injective
  obtain ⟨u,h0,hu,ho⟩ := liftRoot (j lam)
    (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j lam_eq)
    (fun e => lam_prime.ne_zero (hj (e.trans (map_zero j).symm)))
  obtain ⟨σ,hs⟩ := sigma_exists
  obtain ⟨a,xs,d,c,hc⟩ := h
  obtain ⟨hd,he⟩ := cert_eval hc ho
  refine ⟨σ,elem a xs,d,hd,hj ?_⟩
  rw [map_prod,map_intCast,←he]
  apply prod_congr rfl
  intro i _
  exact elem_map (j:=j.comp (σ^i).toRingHom) (pow_ne_zero _ h0) (iter_map h0 hu hs i) _ _

theorem certified_principal {P : Ideal R} (hp : P.IsPrime)
    (hn : Ideal.absNorm P ≠ 0) (h : Covered (Ideal.absNorm P)) : P.IsPrincipal := by
  obtain ⟨σ,g,d,hd,he⟩ := certified_product h
  have hm : ∏ i ∈ range 21, (σ^i) g ∈ P := by
    rw [he]
    have ht := Ideal.absNorm_mem P
    rw [←hd,Nat.cast_natAbs] at ht
    rcases le_total 0 d with h|h
    · rwa [abs_of_nonneg h] at ht
    · rw [abs_of_nonpos h,Int.cast_neg] at ht
      exact P.neg_mem_iff.mp ht
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  have hnorm : (Algebra.norm ℤ g)^21 = d^21 := by
    have h := congrArg (Algebra.norm ℤ) he
    have hm : Algebra.norm ℤ (d:R) = d^21 := by
      change Algebra.norm ℤ (algebraMap ℤ R d) = d^21
      rw [Algebra.norm_algebraMap,RingOfIntegers.rank,degree]
    simpa only [map_prod,Algebra.norm_eq_of_algEquiv,prod_const,card_range,hm] using h
  have hg : Ideal.absNorm (Ideal.span {(σ^i) g}) = Ideal.absNorm P := by
    rw [Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv,←hd]
    apply Nat.pow_left_injective (by decide : (21:ℕ) ≠ 0)
    simpa only [Int.natAbs_pow] using congrArg Int.natAbs hnorm
  refine ⟨(σ^i) g,?_⟩
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  rw [hA,map_mul] at hg
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hn (hg.trans (mul_one _).symm)
  change P = Ideal.span {(σ^i) g}
  rw [hA,he,Ideal.mul_top]

end F543Real.Cert

namespace F543Real
open NumberField Cert
open scoped nonZeroDivisors

theorem small_ideal {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime)
    (hb : Ideal.absNorm (I:Ideal R) ≤ 12100) : (I:Ideal R).IsPrincipal := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  have hn : Ideal.absNorm P ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact hn)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  let j := Ideal.Quotient.mk P
  by_cases h0 : j lam = 0
  · have hmem : lam ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hm := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le hm
    rw [lam_norm] at hd
    have he : Ideal.absNorm P = 43 := (Nat.dvd_prime (by decide : Nat.Prime 43)).mp hd
      |>.resolve_left (by rw [hcard];exact (FiniteField.isPrimePow_card _).ne_one)
    change P.IsPrincipal
    refine ⟨lam,?_⟩
    obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hm
    have hl := lam_norm
    rw [hA,map_mul,←he] at hl
    have he' : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
      mul_left_cancel₀ hn (hl.trans (mul_one _).symm)
    change P = Ideal.span {lam}
    rw [hA,he',Ideal.mul_top]
  apply certified_principal (P:=P) h hn
  apply coverage _ hb
  · rw [hcard]; exact FiniteField.isPrimePow_card _
  · rw [hcard]
    exact tiny (j lam)
      (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j lam_eq) h0

end F543Real
end
