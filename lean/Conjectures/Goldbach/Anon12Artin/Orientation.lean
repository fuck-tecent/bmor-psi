import Conjectures.Goldbach.Anon12Artin.Axes

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open QuadraticAlgebra

noncomputable section

lemma dichotomy (u : (Res 2)ˣ) : u = 1 ∨ u = rotate 2 := by
  have h := isUnit_iff_norm_isUnit.mp u.isUnit
  rw [res_norm,isUnit_iff_ne_zero] at h
  have ht (x y : ZMod 2) : x^2+y^2 ≠ 0 → (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) := by
    revert x y
    decide
  rcases ht _ _ h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact .inl (Units.ext (QuadraticAlgebra.ext hx hy))
  · exact .inr (Units.ext (QuadraticAlgebra.ext hx hy))

variable {q d : ℕ}

lemma line_left {either : Bool} (v : Line either d) : 1 * v = v := one_mul v

lemma line_right {either : Bool} (v : Line either d) : v * 1 = v := mul_one v

lemma line_exchange {either : Bool} (a b c f : Line either d) :
    a * b * (c * f) = a * c * (b * f) := mul_mul_mul_comm a b c f

lemma rotate_square (either : Bool) (d : ℕ) :
    line either d (rotate d) * line either d (rotate d) = 1 := by
  rw [← map_mul,line_eq_one]
  exact .inl (by simp [rotate])

def orient (either : Bool) (d : ℕ) : (Res 2)ˣ →* Line either d where
  toFun u := if u.val.re = 1 then 1 else line either d (rotate d)
  map_one' := by simp
  map_mul' u v := by
    have he : rotate 2 * rotate 2 = 1 := by
      apply Units.ext
      change (⟨0,1⟩ : Res 2) * ⟨0,1⟩ = 1
      decide
    rcases dichotomy u with rfl | rfl <;> rcases dichotomy v with rfl | rfl <;>
      simp only [he,mul_one,one_mul,Units.val_one,re_one,ite_true,show (rotate 2).val.re = 0 from rfl,
        zero_ne_one,ite_false,rotate_square,line_left,line_right]

lemma orient_eq (either : Bool) (d : ℕ) (u : (Res 2)ˣ) : orient either d u =
    if u.val.re = 1 then 1 else line either d (rotate d) := rfl

lemma orient_square (either : Bool) (d : ℕ) (u : (Res 2)ˣ) :
    orient either d u * orient either d u = 1 := by
  rw [orient_eq]
  split
  · exact line_left _
  · exact rotate_square ..

abbrev Source (q d : ℕ) := (Res 2)ˣ × (Res q)ˣ × (Res d)ˣ
abbrev Target (either : Bool) (q d : ℕ) := (ZMod q)ˣ × Line either d

def project (either : Bool) (q d : ℕ) : Source q d →* Target either q d where
  toFun u := (Units.map QuadraticAlgebra.norm u.2.1, orient either d u.1 * line either d u.2.2)
  map_one' := by simp [line_left]
  map_mul' u v := by simp; exact line_exchange ..

lemma project_onto (either : Bool) (hq : q.Prime) (d : ℕ) : Function.Surjective (project either q d) := by
  have : Fact q.Prime := ⟨hq⟩
  rintro ⟨a,b⟩
  obtain ⟨x,y,he⟩ := ZMod.sq_add_sq q a.val
  have hu : IsUnit (⟨x,y⟩ : Res q) := by
    rw [isUnit_iff_norm_isUnit,res_norm]
    exact he.symm ▸ a.isUnit
  obtain ⟨v,hv⟩ := QuotientGroup.mk'_surjective (axis either d) b
  refine ⟨(1,hu.unit,v),Prod.ext (Units.ext ?_) ?_⟩
  · exact (res_norm (⟨x,y⟩ : Res q)).trans he
  · change orient either d 1 * line either d v = b
    rw [map_one,line_left]
    exact hv

def combine (hc : q.Coprime d) (ho : Nat.Coprime 2 (q*d)) :
    (Res (2*(q*d)))ˣ ≃* Source q d :=
  ((Units.mapEquiv (crt ho).toMulEquiv).trans MulEquiv.prodUnits).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) ((Units.mapEquiv (crt hc).toMulEquiv).trans MulEquiv.prodUnits))

def ComesFrom (u : Source q d) (z : GaussianInt) :=
  u.1.val = reduce 2 z ∧ u.2.1.val = reduce q z ∧ u.2.2.val = reduce d z

lemma combine_from (hc : q.Coprime d) (ho : Nat.Coprime 2 (q*d))
    (u : (Res (2*(q*d)))ˣ) (z : GaussianInt) (hu : u.val = reduce (2*(q*d)) z) :
    ComesFrom (combine hc ho u) z := by
  change (crt ho u.val).1 = _ ∧ (crt hc (crt ho u.val).2).1 = _ ∧ (crt hc (crt ho u.val).2).2 = _
  rw [hu,crt_reduce,crt_reduce]
  exact ⟨rfl,rfl,rfl⟩

lemma ComesFrom.norm {u : Source q d} {z : GaussianInt} (hu : ComesFrom u z) (either : Bool) :
    (project either q d u).1.val = (z.norm : ZMod q) := by
  change u.2.1.val.norm = _
  rw [hu.2.1,reduce_norm]

lemma ComesFrom.orient {u : Source q d} {z : GaussianInt} (hu : ComesFrom u z) (either : Bool) :
    (project either q d u).2 = (if (z.re : ZMod 2) = 1 then 1 else line either d (rotate d)) *
      line either d u.2.2 := by
  change Ray.orient either d u.1 * _ = _
  rw [orient_eq,hu.1]
  rfl

lemma ComesFrom.line_test {u : Source q d} {z : GaussianInt} (hu : ComesFrom u z) (either : Bool) :
    (project either q d u).2 = 1 ↔
    if (z.re : ZMod 2) = 1 then (d : ℤ) ∣ z.im ∨ either = true ∧ (d : ℤ) ∣ z.re
    else (d : ℤ) ∣ z.re ∨ either = true ∧ (d : ℤ) ∣ z.im := by
  rw [hu.orient]
  split
  · rw [line_left,line_eq_one,hu.2.2]
    simp [reduce,ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [← map_mul,line_eq_one,Units.val_mul,hu.2.2]
    simp [rotate,reduce,ZMod.intCast_zmod_eq_zero_iff_dvd]

def reverse (either : Bool) (q d : ℕ) : Target either q d →* Target either q d where
  toFun x := (x.1,x.2⁻¹)
  map_one' := by simp
  map_mul' x y := by simp; exact mul_inv x.2 y.2

lemma ComesFrom.conjugate {u v : Source q d} {z : GaussianInt} (hu : ComesFrom u z)
    (hv : ComesFrom v (star z)) (either : Bool) :
    project either q d v = reverse either q d (project either q d u) := by
  apply Prod.ext
  · apply Units.ext
    change (project either q d v).1.val = (project either q d u).1.val
    rw [hu.norm,hv.norm,Zsqrtd.norm_conj]
  · change (project either q d v).2 = (project either q d u).2⁻¹
    have he : v.1 = u.1 := by
      apply Units.ext
      rw [hv.1,hu.1]
      ext <;> simp [reduce,show ∀ x : ZMod 2, -x = x by decide]
    rw [← mul_eq_one_iff_eq_inv]
    change (Ray.orient either d v.1 * line either d v.2.2) * (Ray.orient either d u.1 * line either d u.2.2) = 1
    rw [he,line_exchange,orient_square,line_left,← map_mul,line_eq_one]
    left
    rw [Units.val_mul,hv.2.2,hu.2.2,← map_mul,mul_comm,← Zsqrtd.norm_eq_mul_conj,map_intCast]
    rfl

end

end Conjectures.Goldbach.Anon12Artin_aux.Ray
