import Conjectures.Goldbach.Anon16Fermat7p11.Part9HRelation

noncomputable section
namespace F711.D4
open Polynomial
open Descent (base cls coord_dedekind conjIdeal)
open D0 (pairIdeal sectionY)
open scoped nonZeroDivisors

private theorem small_norm (a : Coord d4) (h : a.norm.natDegree ≤ 10) : a.im = 0 := by
  by_contra hn
  have he : (d4*a.im^2).natDegree = 11+2*a.im.natDegree := by
    rw [natDegree_mul Descent.d4_irreducible.ne_zero (pow_ne_zero _ hn),degree,natDegree_pow]
  rw [Descent.norm_formula] at h
  have hd := natDegree_pow a.re 2
  rcases lt_or_gt_of_ne (show (a.re^2).natDegree ≠ (d4*a.im^2).natDegree by omega) with hl|hl
  · rw [natDegree_sub_eq_right_of_natDegree_lt hl] at h
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt hl] at h
    omega

private theorem principal_square {p : K[X]} [IsDedekindDomain (Coord p)] (I : Ideal (Coord p))
    (hi : I ≠ 0) (h : (2:ℕ) • cls I = 0) : ∃ a, I^2 = Ideal.span {a} := by
  let J : (Ideal (Coord p))⁰ := ⟨I^2,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 hi)⟩
  have h2 : cls J.val = 0 := by
    change cls (I^2) = 0
    rw [sq,Descent.cls_mul hi hi,← two_smul ℕ]
    exact h
  have hcl := congrArg Descent.toClass h2
  rw [Descent.toClass_cls,map_zero,ofMul_eq_zero] at hcl
  obtain ⟨a,ha⟩ := (ClassGroup.mk0_eq_one_iff J.prop).mp hcl |>.principal
  change I^2 = Ideal.span {a} at ha
  exact ⟨a,ha⟩

private theorem small_degree {u v : K[X]} (hu : u.Monic) (hd : u.natDegree ≤ 5)
    (hc : IsCoprime d4 u) (hv : u ∣ d4-v^2) (a : Coord d4)
    (ha : pairIdeal d4 u v ^ 2 = Ideal.span {a}) :
    a.im = 0 ∧ a.norm ∣ u^2 := by
  let I := pairIdeal d4 u v
  change I^2 = _ at ha
  have hs : I * conjIdeal I = Ideal.span {base d4 u} := Descent.pair_product hc hv
  have hn : a.norm ∣ u^2 := by
    have he : Ideal.span {base d4 a.norm} = Ideal.span {base d4 (u^2)} := by
      rw [← Descent.principal_product,← ha,sq I,Descent.conj_mul,mul_mul_mul_comm,hs,
        Ideal.span_singleton_mul_span_singleton,← map_mul,sq]
    apply Descent.base_dvd (p := d4)
    rw [← Ideal.mem_span_singleton,he]
    exact Ideal.mem_span_singleton_self _
  have hm := natDegree_le_of_dvd hn (pow_ne_zero _ hu.ne_zero)
  rw [natDegree_pow] at hm
  exact ⟨small_norm a (by omega),hn⟩

private theorem unit_of_square {u v : K[X]} (hc : IsCoprime d4 u) (a : Coord d4)
    (ha : pairIdeal d4 u v ^ 2 = Ideal.span {a}) (him : a.im = 0) (hn : a.norm ∣ u^2) :
    IsUnit a := by
  let I := pairIdeal d4 u v
  change I^2 = _ at ha
  have ha' : a = base d4 a.re := QuadraticAlgebra.ext rfl him
  have hdv : base d4 a.re ∣ (sectionY d4 v)^2 := by
    rw [← Ideal.mem_span_singleton,← ha',← ha]
    exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _
  obtain ⟨w,hw⟩ := hdv
  have hr : v^2+d4 = a.re*w.re := by
    have he := congrArg QuadraticAlgebra.re hw
    rw [sq] at he
    change (-v)*(-v) + d4*1*1 = a.re*w.re+d4*0*w.im at he
    simpa [sq] using he
  have hi' : (-2:K[X])*v = a.re*w.im := by
    have he := congrArg QuadraticAlgebra.im hw
    rw [sq] at he
    change (-v)*1+1*(-v)+0*1*1 = a.re*w.im+0*w.re+0*0*w.im at he
    linear_combination he
  have hunit : IsUnit (-2:K[X]) := by
    simpa only [map_neg,map_ofNat] using
      (isUnit_iff_ne_zero.mpr (show (-2:K) ≠ 0 by norm_num)).map C
  have hva : a.re ∣ v := hunit.dvd_mul_left.mp ⟨_,hi'⟩
  have hpa : a.re ∣ d4 := by
    simpa using dvd_sub (show a.re ∣ v^2+d4 from ⟨_,hr⟩) (dvd_pow hva (by decide : 2 ≠ 0))
  have hua : a.re ∣ u^2 := by
    rw [Descent.norm_formula,him,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hn
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hn
  have hunit' : IsUnit a.re := hc.pow_right.isUnit_of_dvd' hpa hua
  rw [ha']
  exact hunit'.map _

/-- A reduced ideal whose square is principal has a generator for the
square of norm degree at most ten. Thus it comes from the base ring. -/
theorem pair_no_two {u v : K[X]} (hu : u.Monic) (hd : u.natDegree ≤ 5)
    (hc : IsCoprime d4 u) (hv : u ∣ d4-v^2)
    (h : (2:ℕ) • cls (pairIdeal d4 u v) = 0) :
    cls (pairIdeal d4 u v) = 0 := by
  let : IsDedekindDomain (Coord d4) := coord_dedekind odd Descent.d4_irreducible.separable.squarefree
  let I := pairIdeal d4 u v
  have hi : I ≠ 0 := D0.pair_ne d4 u v
  obtain ⟨a,ha⟩ := principal_square I hi h
  obtain ⟨him,hn⟩ := small_degree hu hd hc hv a ha
  have hua := unit_of_square hc a ha him hn
  have ht : I^2 = ⊤ := ha.trans (Ideal.span_singleton_eq_top.mpr hua)
  have htop : I = ⊤ := top_unique (ht ▸ (Ideal.pow_le_self (by decide : 2 ≠ 0) : I^2 ≤ I))
  change cls I = 0
  rw [htop,← Ideal.span_singleton_one]
  exact Descent.cls_principal _

theorem no_two (P : Jac d4) (h : (2:ℕ) • P = 0) : P = 0 := by
  obtain ⟨u,v,hu,hd,_,hc,hv,he⟩ := D0.reduced_pair Descent.d4_irreducible degree P
  rcases he with rfl|rfl
  · exact pair_no_two hu hd hc hv h
  · rw [smul_neg,neg_eq_zero] at h
    exact neg_eq_zero.mpr (pair_no_two hu hd hc hv h)

theorem point_infinite : ¬ Torsion point := by
  rintro ⟨n,hn,he⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
    · subst n
      rw [← two_mul,mul_smul] at he
      exact ih k (by omega) (by omega) (no_two _ he)
    · subst n
      apply point_nonzero
      apply (kernel point).mpr
      refine ⟨-(k • point),?_⟩
      rw [add_smul,one_smul,mul_smul] at he
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_right he

end F711.D4
end
