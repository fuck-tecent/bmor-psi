import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot

/-! An elementary genus-two half-step. Scalar interpolation makes
the second Mumford polynomial automatically rational. -/
namespace F511Half
open Polynomial

variable {K : Type*} [Field K]

private theorem solve {F A : K[X]} (hF : F.Monic) (h5 : F.natDegree = 5)
    (hA : A.Monic) (S B : K[X]) :
    ∃ (p q : K[X]) (c : K), p.natDegree ≤ A.natDegree + 1 ∧ q.natDegree ≤ 2 ∧
      F ∣ p-S*q ∧ A ∣ p-C c*B ∧ ¬(p=0 ∧ q=0 ∧ c=0) := by
  let := hF.finite_adjoinRoot
  let := hA.finite_adjoinRoot
  let finiteLow (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
    FiniteDimensional.of_injective (degreeLTEquiv K n).toLinearMap (degreeLTEquiv K n).injective
  let L : (degreeLT K (A.natDegree + 2) × degreeLT K 3 × K) →ₗ[K]
      (AdjoinRoot F × AdjoinRoot A) :=
    { toFun := fun z =>
        (AdjoinRoot.mkₐ F (z.1.val - S*z.2.1.val),
         AdjoinRoot.mkₐ A (z.1.val - z.2.2 • B))
      map_add' := by
        intro x y
        ext <;> simp [mul_add, add_smul] <;> ring
      map_smul' := by
        intro t z
        apply Prod.ext
        · change AdjoinRoot.mkₐ F (t • z.1.val - S*(t • z.2.1.val)) =
            t • AdjoinRoot.mkₐ F (z.1.val-S*z.2.1.val)
          rw [mul_smul_comm, ←smul_sub, map_smul]
        · change AdjoinRoot.mkₐ A (t • z.1.val - (t*z.2.2) • B) =
            t • AdjoinRoot.mkₐ A (z.1.val-z.2.2 • B)
          rw [←smul_smul, ←smul_sub, map_smul] }
  have hlow (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
    rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have haq (g : K[X]) : Module.finrank K (AdjoinRoot g) = g.natDegree :=
    finrank_quotient_span_eq_natDegree (f:=g)
  have hker : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, hlow, haq, Module.finrank_self, h5]
    omega
  obtain ⟨⟨p,q,c⟩,h,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have h0 := LinearMap.mem_ker.mp h
  have hsmall (n : ℕ) (r : degreeLT K (n+1)) : r.val.natDegree ≤ n := by
    by_cases h : r.val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp r.property))
  refine ⟨p.val,q.val,c,hsmall _ p,hsmall _ q,
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst h0),?_,?_⟩
  · rw [C_mul']
    exact AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd h0)
  · rintro ⟨hp,hq,hc⟩
    exact hne (Prod.ext (Subtype.ext hp) (Prod.ext (Subtype.ext hq) hc))

private theorem norm_identity {F A w p q S B : K[X]} {c : K}
    (hF : F.Monic) (h5 : F.natDegree = 5) (hA : A.Monic)
    (hl : 1 ≤ A.natDegree) (hh : A.natDegree ≤ 2)
    (hw : A ∣ w) (hdw : w.natDegree = A.natDegree)
    (hcop : IsCoprime F A) (hb : A ∣ F-B^2) (hs : F ∣ w-S^2)
    (hp : p.natDegree ≤ A.natDegree + 1) (hq : q.natDegree ≤ 2)
    (h1 : F ∣ p-S*q) (h2 : A ∣ p-C c*B) :
    p^2-w*q^2 = F*(C c)^2 := by
  have hd : F*A ∣ p^2-w*q^2 - F*(C c)^2 := by
    apply hcop.mul_dvd
    · rw [←AdjoinRoot.mk_eq_zero]
      simp only [map_sub,map_mul,map_pow,AdjoinRoot.mk_eq_mk.mpr h1,
        AdjoinRoot.mk_eq_mk.mpr hs,AdjoinRoot.mk_self]
      ring
    · rw [←AdjoinRoot.mk_eq_zero]
      simp only [map_sub,map_mul,map_pow,AdjoinRoot.mk_eq_mk.mpr h2,
        AdjoinRoot.mk_eq_mk.mpr hb,AdjoinRoot.mk_eq_zero.mpr hw]
      ring
  by_contra he
  have hlo := natDegree_le_of_dvd hd (sub_ne_zero.mpr he)
  rw [natDegree_mul hF.ne_zero hA.ne_zero,h5] at hlo
  have h3 := natDegree_sub_le (p^2-w*q^2) (F*(C c)^2)
  have h4 := natDegree_sub_le (p^2) (w*q^2)
  have h5' := natDegree_mul_le (p:=w) (q:=q^2)
  have h6 := natDegree_mul_le (p:=F) (q:=(C c)^2)
  rw [natDegree_pow] at h4
  rw [natDegree_pow,hdw] at h5'
  rw [natDegree_pow,natDegree_C,h5] at h6
  omega

theorem halve {F A B w : K[X]} (hF : F.Monic) (h5 : F.natDegree = 5)
    (hir : Irreducible F) (hA : A.Monic)
    (hl : 1 ≤ A.natDegree) (hh : A.natDegree ≤ 2)
    (hw : A ∣ w) (hdw : w.natDegree = A.natDegree)
    (hb : A ∣ F-B^2) (hs : IsSquare (AdjoinRoot.mk F w)) (hn : ¬ IsSquare w) :
    ∃ P Q S : K[X], Q ≠ 0 ∧ P.natDegree ≤ A.natDegree+1 ∧ Q.natDegree ≤ 2 ∧
      P^2-w*Q^2=F ∧ Q ∣ F-P^2 ∧ F ∣ w-S^2 ∧ F ∣ P-S*Q := by
  have hc : IsCoprime F A := hir.coprime_iff_not_dvd.mpr (by
    intro h
    have := natDegree_le_of_dvd h hA.ne_zero
    omega)
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨S,rfl⟩ := AdjoinRoot.mk_surjective s
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hs
  obtain ⟨p,q,c,hp,hq,h1,h2,hne⟩ := solve hF h5 hA S B
  have he := norm_identity hF h5 hA hl hh hw hdw hc hb hs hp hq h1 h2
  have hq0 : q ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide:2≠0),mul_zero,sub_zero] at he
    by_cases hc0 : c = 0
    · rw [hc0,map_zero,zero_pow (by decide:2≠0),mul_zero] at he
      exact hne ⟨sq_eq_zero_iff.mp he,eq,hc0⟩
    have hdeg := congrArg natDegree he
    rw [natDegree_pow, natDegree_mul hF.ne_zero (pow_ne_zero _ (C_ne_zero.mpr hc0)),
      natDegree_pow,natDegree_C,h5] at hdeg
    omega
  have hc0 : c ≠ 0 := by
    intro eq
    rw [eq,map_zero,zero_pow (by decide:2≠0),mul_zero,sub_eq_zero] at he
    have hdiv : q ∣ p := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show q^2 ∣ p^2 by rw [he]; exact dvd_mul_left _ _)
    obtain ⟨r,hr⟩ := hdiv
    rw [hr,mul_pow,mul_comm w] at he
    exact hn ((isSquare_iff_exists_sq _).mpr ⟨r,(mul_left_cancel₀ (pow_ne_zero _ hq0) he).symm⟩)
  have hci : C c⁻¹ ≠ 0 := C_ne_zero.mpr (inv_ne_zero hc0)
  have he' : (C c⁻¹ * p)^2 - w*(C c⁻¹ * q)^2 = F := by
    calc
      _ = (C c⁻¹)^2 * (p^2 - w*q^2) := by ring
      _ = F * (C c⁻¹ * C c)^2 := by rw [he]; ring
      _ = _ := by rw [←map_mul,inv_mul_cancel₀ hc0,map_one,one_pow,mul_one]
  refine ⟨C c⁻¹ * p,C c⁻¹ * q,S,mul_ne_zero hci hq0,
    (natDegree_C_mul_le _ _).trans hp,(natDegree_C_mul_le _ _).trans hq,he',
      ⟨-(w*(C c⁻¹*q)),by rw [←he']; ring⟩,hs,?_⟩
  rw [show C c⁻¹ * p - S*(C c⁻¹*q) = C c⁻¹ * (p-S*q) by ring]
  exact dvd_mul_of_dvd_right h1 _

end F511Half
