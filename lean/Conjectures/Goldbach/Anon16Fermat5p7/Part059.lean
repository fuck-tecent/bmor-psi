import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot

section
namespace F57Half
open Polynomial
variable {K : Type*} [Field K]

private theorem small {n : ℕ} (hn : 0 < n) (g : degreeLT K n) :
    (g.val).natDegree < n := by
  by_cases h : g.val = 0
  · simpa [h] using hn
  exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.mp g.property)

private theorem ltFin (n : ℕ) :
    Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private theorem aqFin (f : K[X]) : Module.finrank K (AdjoinRoot f) = f.natDegree :=
  finrank_quotient_span_eq_natDegree (f := f)

theorem interpolate {f u : K[X]} (hf : f.Monic) (hu : u.Monic) (s v : K[X])
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlt : f.natDegree + u.natDegree < a + (b + c)) :
    ∃ r q m : K[X], r.natDegree < a ∧ q.natDegree < b ∧ m.natDegree < c ∧
      f ∣ r - s * q ∧ u ∣ r - v * m ∧ ¬(r = 0 ∧ q = 0 ∧ m = 0) := by
  letI := hf.finite_adjoinRoot
  letI := hu.finite_adjoinRoot
  letI := FiniteDimensional.of_injective (degreeLTEquiv K a).toLinearMap
    (degreeLTEquiv K a).injective
  letI := FiniteDimensional.of_injective (degreeLTEquiv K b).toLinearMap
    (degreeLTEquiv K b).injective
  letI := FiniteDimensional.of_injective (degreeLTEquiv K c).toLinearMap
    (degreeLTEquiv K c).injective
  let L : (degreeLT K a × degreeLT K b × degreeLT K c) →ₗ[K]
      (AdjoinRoot f × AdjoinRoot u) :=
    { toFun := fun z => (AdjoinRoot.mkₐ f (z.1.val - s * z.2.1.val),
                         AdjoinRoot.mkₐ u (z.1.val - v * z.2.2.val))
      map_add' := by
        intro x y
        ext <;> simp [mul_add] <;> ring
      map_smul' := by
        intro t x
        ext <;> simp [mul_smul_comm, ← smul_sub] }
  have hn : LinearMap.ker L ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, aqFin, ltFin]
    exact hlt
  obtain ⟨⟨r,q,m⟩,hk,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz := LinearMap.mem_ker.mp hk
  refine ⟨r.val,q.val,m.val,small ha r,small hb q,small hc m,
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.fst hz),
    AdjoinRoot.mk_eq_zero.mp (congrArg Prod.snd hz), ?_⟩
  rintro ⟨hr,hq,hm⟩
  exact hne (Prod.ext (Subtype.ext hr) (Prod.ext (Subtype.ext hq) (Subtype.ext hm)))

end F57Half
end

section
namespace F57Half
open Polynomial
variable {K : Type*} [Field K]


structure HalfData (f u v w : K[X]) where
  r : K[X]
  q : K[X]
  m : K[X]
  hq : q ≠ 0
  hrdeg : r.natDegree < (6 + u.natDegree)/2 + 1
  hqdeg : q.natDegree < 4
  hmdeg : m.natDegree < (u.natDegree-1)/2 + 1
  hpoint : u ∣ r - v*m
  hnorm : r^2 - w*q^2 = f*m^2

theorem halfFromSquare {f u v w : K[X]}
    (hf : f.Monic) (hd : f.natDegree = 7) (hu : u.Monic)
    (lo : 1 ≤ u.natDegree) (hi : u.natDegree ≤ 3)
    (hw : u ∣ w) (hwdeg : w.natDegree = u.natDegree)
    (hcop : IsCoprime f u) (hp : u ∣ f-v^2)
    (hsq : IsSquare (AdjoinRoot.mk f w)) :
    Nonempty (HalfData f u v w) := by
  obtain ⟨z,hz⟩ := hsq
  obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r,q,m,hr,hq,hm,hs,hv,hne⟩ :=
    interpolate hf hu s v ((6+u.natDegree)/2 + 1) 4 ((u.natDegree-1)/2 + 1)
      (by omega) (by decide) (by omega) (by omega)
  have hdv : f*u ∣ r^2 - w*q^2 - f*m^2 := by
    apply hcop.mul_dvd
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hs
      simp only [map_sub, map_pow, hh, map_mul, hz, AdjoinRoot.mk_self]
      ring
    · rw [← AdjoinRoot.mk_eq_zero]
      have hh := AdjoinRoot.mk_eq_mk.mpr hv
      have hh' := AdjoinRoot.mk_eq_mk.mpr hp
      simp only [map_sub, map_pow, hh, map_mul, AdjoinRoot.mk_eq_zero.mpr hw, hh']
      ring
  have hn : r^2 - w*q^2 = f*m^2 := by
    by_contra hz'
    have hbig := natDegree_le_of_dvd hdv (sub_ne_zero.mpr hz')
    rw [natDegree_mul hf.ne_zero hu.ne_zero, hd] at hbig
    have hh1 := natDegree_sub_le (r^2 - w*q^2) (f*m^2)
    have hh2 := natDegree_sub_le (r^2) (w*q^2)
    have hh3 := natDegree_mul_le (p := w) (q := q^2)
    have hh4 := natDegree_mul_le (p := f) (q := m^2)
    rw [natDegree_pow] at hh2
    rw [natDegree_pow, hwdeg] at hh3
    rw [natDegree_pow, hd] at hh4
    omega
  have hq0 : q ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hn
    by_cases hm0 : m = 0
    · rw [hm0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
      exact hne ⟨by by_contra hh; exact pow_ne_zero 2 hh hn, he, hm0⟩
    have ht := congrArg natDegree hn
    rw [natDegree_pow, natDegree_mul hf.ne_zero (pow_ne_zero _ hm0), hd, natDegree_pow] at ht
    omega
  exact ⟨⟨r,q,m,hq0,hr,hq,hm,hv,hn⟩⟩

theorem mNeZero {f u v w : K[X]} (H : HalfData f u v w)
    (hw : w.natDegree = u.natDegree) (ho : Odd u.natDegree) :
    H.m ≠ 0 := by
  intro hm
  have hn := H.hnorm
  rw [hm, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_eq_zero] at hn
  obtain ⟨k,hk⟩ := ho
  have hw0 : w ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hw
    omega
  have ht := congrArg natDegree hn
  rw [natDegree_pow, natDegree_mul hw0 (pow_ne_zero _ H.hq), natDegree_pow] at ht
  omega

end F57Half
end

section
namespace F57Half
open Polynomial
variable {K : Type*} [Field K]

theorem pointHalf {f : K[X]} (hf : f.Monic) (hd : f.natDegree = 7)
    {x y : K} (hp : f.eval x = y^2) (hy : y ≠ 0)
    (hsq : IsSquare (AdjoinRoot.mk f (C x - X))) :
    ∃ r q : K[X], r.natDegree ≤ 3 ∧ q.natDegree = 3 ∧ r.eval x = y ∧
      r^2 + (X - C x)*q^2 = f := by
  have hcop : IsCoprime f (X-C x) := by
    apply IsCoprime.symm
    apply (prime_X_sub_C x).coprime_iff_not_dvd.mpr
    intro he
    have hx : f.eval x = 0 := dvd_iff_isRoot.mp he
    exact pow_ne_zero _ hy (hp.symm.trans hx)
  have hdv : X - C x ∣ f - C y ^2 := by
    rw [dvd_iff_isRoot]
    change (f - C y ^ 2).eval x = 0
    simp [hp]
  have hs : IsSquare (AdjoinRoot.mk f (-(X-C x))) := by rwa [neg_sub]
  have hd' := natDegree_X_sub_C x
  have hw : (-(X-C x)).natDegree = (X-C x).natDegree := natDegree_neg _
  obtain ⟨H⟩ := halfFromSquare hf hd (monic_X_sub_C x) (by omega) (by omega)
    (dvd_neg.mpr (dvd_refl _)) hw hcop hdv hs
  have hm0 := mNeZero H hw (by rw [hd']; exact odd_one)
  have hm : H.m = C (H.m.coeff 0) := by
    apply eq_C_of_natDegree_eq_zero
    have := H.hmdeg
    omega
  let a := H.m.coeff 0
  have ha : a ≠ 0 := fun h => hm0 (hm.trans (by rw [show H.m.coeff 0 = 0 from h, map_zero]))
  let r := C a⁻¹ * H.r
  let q := C a⁻¹ * H.q
  have hr : r.natDegree ≤ 3 := by
    apply (natDegree_C_mul_le _ _).trans
    have := H.hrdeg
    omega
  have hq : q.natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (Nat.le_of_lt_succ H.hqdeg)
  have hev : r.eval x = y := by
    have hh : (H.r - C y * H.m).eval x = 0 := dvd_iff_isRoot.mp H.hpoint
    rw [eval_sub, eval_mul, eval_C, hm, eval_C, sub_eq_zero] at hh
    dsimp only [r]
    rw [eval_mul, eval_C, hh]
    change a⁻¹ * (y * a) = y
    field_simp
  have heq : r^2 + (X-C x)*q^2 = f := by
    have hn := H.hnorm
    rw [hm] at hn
    have hca : C a⁻¹ * C a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    calc
      _ = C a⁻¹ ^ 2 * (H.r ^ 2 - -(X-C x) * H.q ^ 2) := by dsimp [r,q]; ring
      _ = C a⁻¹ ^ 2 * (f * C a ^ 2) := by rw [hn]
      _ = f * (C a⁻¹ * C a)^2 := by ring
      _ = f := by rw [hca, one_pow, mul_one]
  refine ⟨r,q,hr,?_,hev,heq⟩
  have hh := natDegree_add_le (r^2) ((X-C x)*q^2)
  have hh' := natDegree_mul_le (p := X-C x) (q := q^2)
  rw [heq, hd, natDegree_pow] at hh
  rw [hd', natDegree_pow] at hh'
  omega

noncomputable def D7 : ℚ[X] := X^7 + C (2^12 * 5^9)

theorem d7PointHalf {x y : ℚ} (hp : y^2 = 4*x^7 + 5^9) (hy : y ≠ 0)
    (hsq : IsSquare (AdjoinRoot.mk D7 (C (4*x) - X))) :
    ∃ r q : ℚ[X], r.natDegree ≤ 3 ∧ q.natDegree = 3 ∧ r.eval (4*x) = 64*y ∧
      r^2 + (X - C (4*x))*q^2 = D7 := by
  apply pointHalf (monic_X_pow_add_C _ (by decide : 7 ≠ 0)) natDegree_X_pow_add_C
    _ (mul_ne_zero (by norm_num) hy) hsq
  simp only [eval_add, eval_pow, eval_X, eval_C]
  linear_combination -4096 * hp

end F57Half
end
