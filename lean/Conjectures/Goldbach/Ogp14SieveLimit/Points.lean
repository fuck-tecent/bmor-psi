import Conjectures.Goldbach.Ogp14SieveLimit.Base
import Conjectures.Goldbach.Ogp14SieveLimit.Regular
import Conjectures.Goldbach.Ogp14SieveLimit.Algebra

open Filter WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace FiniteLevel

namespace Generic
section Uniform
variable {A : Type*} {R : Type} [CommRing R] [IsDomain R] {K : A → Type}
  [∀ i, Field (K i)] {v : ∀ i, R →+* K i} {W : WeierstrassCurve ℤ}

structure Clean (v : ∀ i, R →+* K i) (P : ∀ i, (model W (K i)).Point) : Prop where
  z : Stable v (fun i => P i = 0)
  x : Reg v (fun i => px (P i))
  y : Reg v (fun i => py (P i))

lemma Clean.zero : Clean (W := W) v (fun _ => 0) :=
  ⟨(Stable.const True).congr (fun _ => by simp), .zero, .zero⟩

lemma Clean.cond {P Q : ∀ i, (model W (K i)).Point} {b : A → Prop} [∀ i, Decidable (b i)]
    (hb : Stable v b) (h : Clean v P) (k : Clean v Q) :
    Clean v (fun i => if b i then P i else Q i) := by
  constructor
  · apply ((hb.and h.z).or (hb.neg.and k.z)).congr
    intro i; split <;> simp_all
  · simpa only [apply_ite px] using hb.cond h.x k.x
  · simpa only [apply_ite py] using hb.cond h.y k.y

lemma nonsingStable {x y : ∀ i, K i} (hx : Reg v x) (hy : Reg v y) :
    Stable v (fun i => (model W (K i)).Nonsingular (x i) (y i)) := by
  simp only [nonsingular_iff, equation_iff]
  have h1 : Reg v (fun i => (model W (K i)).a₁) := .int W.a₁
  have h2 : Reg v (fun i => (model W (K i)).a₂) := .int W.a₂
  have h3 : Reg v (fun i => (model W (K i)).a₃) := .int W.a₃
  have h4 : Reg v (fun i => (model W (K i)).a₄) := .int W.a₄
  have h6 : Reg v (fun i => (model W (K i)).a₆) := .int W.a₆
  exact .and (.eq (((hy.pow 2).add ((h1.mul hx).mul hy)).add (h3.mul hy))
    ((((hx.pow 3).add (h2.mul (hx.pow 2))).add (h4.mul hx)).add h6))
    (.or (.neg (.eq (h1.mul hy) (((Reg.three.mul (hx.pow 2)).add
      ((Reg.two.mul h2).mul hx)).add h4))) (.neg (.eq hy ((hy.neg.sub (h1.mul hx)).sub h3))))

lemma cleanMk {x y : ∀ i, K i} (hx : Reg v x) (hy : Reg v y) :
    Clean (W := W) v (fun i => mkPt (model W (K i)) (x i) (y i)) := by
  have h := nonsingStable (W := W) hx hy
  constructor
  · apply h.neg.congr
    intro i
    unfold mkPt; split <;> simp_all [Point.some_ne_zero]
  · convert h.cond hx .zero using 1
    funext i; unfold mkPt; split <;> simp_all [px]
  · convert h.cond hy .zero using 1
    funext i; unfold mkPt; split <;> simp_all [py]

section Addition
variable [∀ i, DecidableEq (K i)]

lemma Clean.add {P Q : ∀ i, (model W (K i)).Point} (h : Clean v P) (k : Clean v Q) :
    Clean v (fun i => P i + Q i) := by
  have h1 : Reg v (fun i => (model W (K i)).a₁) := .int W.a₁
  have h2 : Reg v (fun i => (model W (K i)).a₂) := .int W.a₂
  have h3 : Reg v (fun i => (model W (K i)).a₃) := .int W.a₃
  have h4 : Reg v (fun i => (model W (K i)).a₄) := .int W.a₄
  have hn {U : ∀ i, (model W (K i)).Point} (u : Clean v U) :
      Reg v (fun i => (model W (K i)).negY (px (U i)) (py (U i))) :=
    (u.y.neg.sub (h1.mul u.x)).sub h3
  have hs : Reg v (fun i => (model W (K i)).slope (px (P i)) (px (Q i)) (py (P i)) (py (Q i))) := by
    unfold Affine.slope
    exact .branch h.x k.x (.branch h.y (hn k) .zero
      (((((Reg.three.mul (h.x.pow 2)).add ((Reg.two.mul h2).mul h.x)).add h4).sub
        (h1.mul h.y)).div (h.y.sub (hn h)))) ((h.y.sub k.y).div (h.x.sub k.x))
  have ax := ((((hs.pow 2).add (h1.mul hs)).sub h2).sub h.x).sub k.x
  have ay := ((((hs.mul (ax.sub h.x)).add h.y).neg).sub (h1.mul ax)).sub h3
  simp_rw [add_formula]
  exact Clean.cond h.z k (Clean.cond k.z h (Clean.cond
    ((Stable.eq h.x k.x).and (.eq h.y (hn k))) Clean.zero (cleanMk ax ay)))

lemma Clean.smul {P : ∀ i, (model W (K i)).Point} (h : Clean v P) (n : ℕ) :
    Clean v (fun i => n • P i) := by
  induction n with
  | zero => simpa using (Clean.zero (v := v) (W := W))
  | succ n ih => simpa only [succ_nsmul] using ih.add h

lemma cleanSum {J : Type} [Fintype J] {P : J → ∀ i, (model W (K i)).Point} (h : ∀ j, Clean v (P j)) :
    Clean v (fun i => ∑ j, P j i) := by
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Clean.zero (v := v) (W := W))
  | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih
end Addition

def specialize (F : Type) [Field F] : (Curve W).Point → (model W F).Point
  | .zero => 0
  | .some x y _ => if (x.den : F) = 0 then 0 else mkPt (model W F) x y

lemma specialize_rat (P : (Curve W).Point) : specialize (W := W) ℚ P = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
    simp only [specialize, hd, ite_false, Rat.cast_id]
    change mkPt (Curve W) x y = _
    simp [mkPt,h]

lemma specialize_mod (p : ℕ) [Fact p.Prime] (P : (Curve W).Point) :
    specialize (W := W) (ZMod p) P = canonical p P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [specialize, canonical, ZMod.natCast_eq_zero_iff]

lemma regRat (x : ℚ) : Reg v (fun i => (x : K i)) := by
  simp only [Rat.cast_def]
  exact .div (.int _) (.nat _)

lemma cleanSpecialize (P : (Curve W).Point) :
    Clean (W := W) v (fun i => specialize (K i) P) := by
  cases P with
  | zero => exact Clean.zero
  | some x y _ =>
    exact Clean.cond (Stable.eq (.nat x.den) .zero) Clean.zero
      (cleanMk (regRat x) (regRat y))

end Uniform
end Generic
end FiniteLevel
end
