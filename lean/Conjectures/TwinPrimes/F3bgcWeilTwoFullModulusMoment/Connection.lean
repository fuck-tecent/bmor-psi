import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Rational
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Mixed
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Ranks

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Germ
open scoped Classical
noncomputable section

abbrev RingT := Polynomial K
variable {ι : Type}

def diff (D : RingT) (A : Module.End RingT (ι → RingT)) : Module.End K (ι → RingT) where
  toFun f i := D * derivative (f i) + A f i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply,map_add,mul_add]
    ring
  map_smul' c f := by
    funext i
    have he : A (c • f) = c • A f := (A.restrictScalars K).map_smul _ _
    rw [RingHom.id_apply,Pi.smul_apply,Pi.smul_apply, map_smul,he, Pi.smul_apply,
      smul_add,mul_smul_comm]

lemma diff_apply (D : RingT) (A : Module.End RingT (ι → RingT)) (f : ι → RingT) (i : ι) :
    diff D A f i = D * derivative (f i) + A f i := rfl

lemma divisible_step (D : RingT) (A : Module.End RingT (ι → RingT)) (a : K) (ha : D.eval a ≠ 0)
    (g : ι → RingT) (m : ℕ) (h : diff D A ((X - C a)^(m+1) • g) = 0) :
    ∀ i, (X - C a) ∣ g i := by
  intro i
  let t := (X - C a : RingT)
  have hi := congrFun h i
  rw [diff_apply,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    derivative_mul,derivative_pow_succ,derivative_sub,derivative_X,derivative_C,sub_zero,
    mul_one,Pi.zero_apply] at hi
  have he : t^m * (D * (C ((m:K)+1) * g i + t * derivative (g i)) + t * A g i) = 0 := by
    simp only [pow_succ] at hi
    unfold t
    convert hi using 1
    ring
  have ht := (mul_eq_zero.mp he).resolve_left (pow_ne_zero m (X_sub_C_ne_zero a))
  have ev := congrArg (Polynomial.eval a) ht
  have h1 : ((m:K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  simp only [t,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,
    zero_mul,add_zero,eval_zero] at ev
  exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp ((mul_eq_zero.mp ev).resolve_left ha)).resolve_left h1)

lemma uniqueness (D : RingT) (A : Module.End RingT (ι → RingT)) (a : K) (ha : D.eval a ≠ 0)
    (f : ι → RingT) (h : diff D A f = 0) (hz : ∀ i, (f i).eval a = 0) : f = 0 := by
  have hm (m : ℕ) : ∀ i, (X - C a)^(m+1) ∣ f i := by
    induction m with
    | zero =>
      intro i
      rw [pow_one]
      exact dvd_iff_isRoot.mpr (hz i)
    | succ m ih =>
      choose g hg using ih
      have hh : f = (X - C a)^(m+1) • g := funext hg
      have hd := divisible_step D A a ha g m (hh ▸ h)
      intro i
      rw [hg i,pow_succ]
      exact mul_dvd_mul_left _ (hd i)
  funext i
  by_contra hn
  have ht := natDegree_le_of_dvd (hm (f i).natDegree i) hn
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ht
  omega

variable [Fintype ι]

lemma kernel_bound (D : RingT) (hD : D ≠ 0) (A : Module.End RingT (ι → RingT))
    (V : Submodule K (ι → RingT)) [FiniteDimensional K V] :
    Module.finrank K (LinearMap.ker ((diff D A).domRestrict V)) ≤ Fintype.card ι := by
  have hh : ∃ a : K, D.eval a ≠ 0 := by
    by_contra! hn
    exact hD (Polynomial.funext fun a => (hn a).trans eval_zero.symm)
  obtain ⟨a,ha⟩ := hh
  let ev : (ι → RingT) →ₗ[K] (ι → K) := LinearMap.pi fun i =>
    (leval a).comp (LinearMap.proj i)
  let E := (ev.comp V.subtype).domRestrict (LinearMap.ker ((diff D A).domRestrict V))
  have hi : Function.Injective E := by
    intro x y hx
    apply Subtype.ext
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply uniqueness D A a ha
    · have fx : diff D A x.val.val = 0 := x.property
      have fy : diff D A y.val.val = 0 := y.property
      rw [map_sub, fx, fy, sub_zero]
    · intro i
      rw [Pi.sub_apply,eval_sub,sub_eq_zero]
      exact congrFun hx i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Germ Module
open scoped Classical
noncomputable section

variable {ι : Type} {V : Type} [AddCommGroup V] [Module K V]

def band (ι : Type) (n : ℕ) : Submodule K (ι → RingT) where
  carrier := {f | ∀ i, f i ∈ degreeLT K (n+1)}; add_mem' := fun h k i =>
    Submodule.add_mem _ (h i) (k i)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := fun c _ h i => Submodule.smul_mem _ c (h i)

lemma band_iff {f : ι → RingT} {n : ℕ} :
    f ∈ band ι n ↔ ∀ i, (f i).natDegree ≤ n := by
  change (∀ i, f i ∈ degreeLT K (n+1)) ↔ _
  simp only [degreeLT_succ_eq_degreeLE, mem_degreeLE, natDegree_le_iff_degree_le]

def bandEquiv (ι : Type) (n : ℕ) :
    band ι n ≃ₗ[K] (ι → degreeLT K (n+1)) where
  toFun f i := ⟨f.val i,f.property i⟩
  invFun f := ⟨fun i => (f i).val,fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

lemma band_finite (ι : Type) [Fintype ι] (n : ℕ) : FiniteDimensional K (band ι n) := by
  have : FiniteDimensional K (degreeLT K (n+1)) :=
    FiniteDimensional.of_injective (degreeLTEquiv K (n+1)).toLinearMap
      (degreeLTEquiv K (n+1)).injective
  exact FiniteDimensional.of_injective (bandEquiv ι n).toLinearMap (bandEquiv ι n).injective

lemma band_rank (ι : Type) [Fintype ι] (n : ℕ) :
    finrank K (band ι n) = Fintype.card ι * (n+1) := by
  have : FiniteDimensional K (degreeLT K (n+1)) :=
    FiniteDimensional.of_injective (degreeLTEquiv K (n+1)).toLinearMap
      (degreeLTEquiv K (n+1)).injective
  rw [(bandEquiv ι n).finrank_eq,finrank_pi_fintype]
  simp [(degreeLTEquiv K (n+1)).finrank_eq]

def bounded (A : Module.End RingT (ι → RingT)) (s : ℕ) : Prop :=
  ∀ n, ∀ f ∈ band ι n, A f ∈ band ι (n+s)

omit [Fintype ι] in
lemma diff_bounded (D : RingT) {s : ℕ} (hd : D.natDegree ≤ s)
    (A : Module.End RingT (ι → RingT)) (ha : bounded A s) (n : ℕ)
    (f : ι → RingT) (hf : f ∈ band ι n) :
    diff D A f ∈ band ι (n+s) := by
  refine band_iff.mpr fun i => ?_
  rw [diff_apply]
  apply natDegree_add_le_of_degree_le
  · refine natDegree_mul_le.trans ?_
    have h₁ := band_iff.mp hf i
    have h₂ := natDegree_derivative_le (f i)
    omega
  · exact band_iff.mp (ha n f hf) i

lemma ode_range (D : RingT) (hD : D ≠ 0) {s : ℕ} (hd : D.natDegree ≤ s)
    (A : Module.End RingT (ι → RingT)) (ha : bounded A s) (n : ℕ)
    (p : (ι → RingT) →ₗ[K] V) (h : ∀ f, p (diff D A f) = 0) :
    finrank K (LinearMap.range (p.domRestrict (band ι (n+s)))) ≤ Fintype.card ι * (s+1) := by
  have hn := band_finite ι n
  have hm := band_finite ι (n+s)
  let g := ((diff D A).domRestrict (band ι n)).codRestrict (band ι (n+s))
    (fun f => diff_bounded D hd A ha n _ f.property)
  let q := p.domRestrict (band ι (n+s))
  have hs : LinearMap.range g ≤ LinearMap.ker q := by
    rintro _ ⟨f,rfl⟩
    exact h _
  have he : LinearMap.ker g = LinearMap.ker ((diff D A).domRestrict (band ι n)) := by
    ext f
    exact ⟨fun hx => congrArg Subtype.val (show g f = 0 from hx),fun hx => Subtype.ext hx⟩
  have h₁ := Submodule.finrank_mono hs
  have h₂ := LinearMap.finrank_range_add_finrank_ker g
  have h₃ := LinearMap.finrank_range_add_finrank_ker q
  rw [he,band_rank] at h₂
  rw [band_rank] at h₃
  have h₄ := kernel_bound D hD A (band ι n)
  have h₅ : Fintype.card ι * (n+s+1) + Fintype.card ι =
      Fintype.card ι * (n+1) + Fintype.card ι * (s+1) := by ring
  change finrank K (LinearMap.range q) ≤ _
  omega

end
end FullMoment.Connection

namespace FullMoment.Forms
open Finset Dwork FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

def dtBi (q : Affine.BiPoly) : Affine.BiPoly :=
  AddMonoidAlgebra.ofCoeff (q.coeff.mapRange Polynomial.derivative (map_zero _))

lemma dtBi_coeff (q : Affine.BiPoly) (x : ℕ) :
    (dtBi q).coeff x = Polynomial.derivative (q.coeff x) := rfl

variable {V : Type} [AddCommGroup V] [Module K V]

structure PhiRelations (Φ : ℕ → ℕ → Affine.BiPoly →ₗ[K] V) (G : Affine.BiPoly)
    (D : Polynomial K) : Prop where
  w (j m : ℕ) (q : Affine.BiPoly) :
    Φ (j+1) m (Polynomial.C D * q) = Φ j m q
  y (j m : ℕ) (q : Affine.BiPoly) :
    Φ j (m+1) (G*q) = (-((m:K)+1/2) / dworkGamma 3) • Φ j m q
  x (j m : ℕ) (q : Affine.BiPoly) :
    Φ j m (Polynomial.derivative q) +
      dworkGamma 3 • Φ j (m+1) (Polynomial.derivative G*q) = 0
  t (j m : ℕ) (q : Affine.BiPoly) :
    Φ j m (dtBi q) + dworkGamma 3 • Φ j (m+1) (dtBi G*q) =
      ((j:K)+1) • Φ (j+1) m (Polynomial.C (Polynomial.derivative D) * q)


end
end FullMoment.Forms
