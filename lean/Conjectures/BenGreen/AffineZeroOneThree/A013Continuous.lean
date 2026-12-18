import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Affine013

private theorem threeSum (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ k, f k) = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

private theorem step11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
private theorem step12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl
private theorem step21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl
private theorem step22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
private theorem neStep10 (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
private theorem neStep20 (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
private theorem neStep21 (i : Fin 3) : i + 2 ≠ i + 1 := by fin_cases i <;> decide

private theorem threeCases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

private def threeAssign (i : Fin 3) (x y z : ℝ) (j : Fin 3) : ℝ :=
  if j = i then x else if j = i + 1 then y else z

private theorem threeAssign_apply (i : Fin 3) (x y z : ℝ) :
    threeAssign i x y z i = x ∧
    threeAssign i x y z (i+1) = y ∧ threeAssign i x y z (i+2) = z := by
  simp [threeAssign]

private theorem repairPack (A D : Fin 3 → ℝ) (d B : ℝ) (i : Fin 3) (x y z : ℝ)
    (hlo : -d ≤ x ∧ -d ≤ y ∧ -d ≤ z)
    (hhi : x ≤ D i ∧ y ≤ D (i+1) ∧ z ≤ D (i+2))
    (h0 : x + y + z = 0)
    (hc : x^2 + y^2 + z^2 + 3 * (A i*x + A (i+1)*y + A (i+2)*z) ≤ B) :
    ∃ r : Fin 3 → ℝ, (∀ k, -d ≤ r k ∧ r k ≤ D k) ∧
      (∑ k, r k) = 0 ∧ (∑ k, ((r k)^2 + 3*A k*r k)) ≤ B := by
  let r := threeAssign i x y z
  obtain ⟨r0,r1,r2⟩ := threeAssign_apply i x y z
  refine ⟨r, ?_, ?_, ?_⟩
  · intro k
    rcases threeCases i k with hk | hk | hk
    · subst k
      exact ⟨by simpa [r,r0] using hlo.1, by simpa [r,r0] using hhi.1⟩
    · subst k
      exact ⟨by simpa [r,r1] using hlo.2.1, by simpa [r,r1] using hhi.2.1⟩
    · subst k
      exact ⟨by simpa [r,r2] using hlo.2.2, by simpa [r,r2] using hhi.2.2⟩
  · rw [threeSum r i]
    simpa [r,r0,r1,r2] using h0
  · rw [threeSum (fun k => (r k)^2 + 3*A k*r k) i]
    dsimp only [r]
    rw [r0,r1,r2]
    linarith

private theorem onlyDeficit (e D1 D2 A0 A1 A2 B : ℝ)
    (he : 0 ≤ e) (h1 : 0 ≤ D1) (h2 : 0 ≤ D2) (hsum : e ≤ D1+D2)
    (hA1 : A1-A0 ≤ B-e) (hA2 : A2-A0 ≤ B+D1-e) :
    ∃ s u : ℝ, 0 ≤ s ∧ 0 ≤ u ∧ s+u=e ∧ s≤D1 ∧ u≤D2 ∧
      (-e)^2+s^2+u^2+3*(A0*(-e)+A1*s+A2*u) ≤ 3*e*B := by
  let s := min e D1
  let u := e - s
  have hs : 0 ≤ s := le_min he h1
  have hse : s ≤ e := min_le_left _ _
  have hs1 : s ≤ D1 := min_le_right _ _
  have hu : 0 ≤ u := sub_nonneg.mpr hse
  have hsu : s+u=e := by dsimp [u]; ring
  have hu2 : u ≤ D2 := by
    by_cases hh : e ≤ D1
    · simpa [u,s,min_eq_left hh] using h2
    · dsimp [u,s]
      rw [min_eq_right (le_of_not_ge hh)]
      linarith
  have hmul1 := mul_le_mul_of_nonneg_left hA1 hs
  have hmul2 : u*(A2-A0) ≤ u*(B-u) := by
    by_cases hh : e ≤ D1
    · simp [u,s,min_eq_left hh]
    · have hss : s=D1 := min_eq_right (le_of_not_ge hh)
      have hbu : A2-A0 ≤ B-u := by dsimp [u]; linarith
      exact mul_le_mul_of_nonneg_left hbu hu
  have hcancel : A0 * e = A0*s + A0*u := by rw [← hsu]; ring
  have hcancelB : B * e = B*s + B*u := by rw [← hsu]; ring
  have hsq : e^2=(s+u)^2 := by rw [hsu]
  refine ⟨s,u,hs,hu,hsu,hs1,hu2,?_⟩
  nlinarith [sq_nonneg s, sq_nonneg u, mul_nonneg hs hu]

private theorem twoDeficitLeft (e f A0 A1 A2 B : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h0 : A2-A0 ≤ B-e-f) (h1 : A2-A1 ≤ -f) :
    (-e)^2+(-f)^2+(e+f)^2+3*(A0*(-e)+A1*(-f)+A2*(e+f)) ≤ 3*e*B := by
  have h0' := mul_le_mul_of_nonneg_left h0 he
  have h1' := mul_le_mul_of_nonneg_left h1 hf
  nlinarith [sq_nonneg e, sq_nonneg f, mul_nonneg he hf]

private theorem twoDeficitRight (e f A0 A1 A2 B : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h0 : A2-A0 ≤ -(e+f)) (h1 : A2-A1 ≤ B-f) :
    (-e)^2+(-f)^2+(e+f)^2+3*(A0*(-e)+A1*(-f)+A2*(e+f)) ≤ 3*f*B := by
  have h0' := mul_le_mul_of_nonneg_left h0 he
  have h1' := mul_le_mul_of_nonneg_left h1 hf
  nlinarith [sq_nonneg e, sq_nonneg f, mul_nonneg he hf]

private theorem massProduct (a b : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (i j : Fin 3) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ a i) :
    3*e*b j ≤ 3*(∑ k, a k)*(∑ k, b k) := by
  have hu : a i ≤ ∑ k, a k := by rw [threeSum a i]; linarith [ha (i+1),ha (i+2)]
  have hv : b j ≤ ∑ k, b k := by rw [threeSum b j]; linarith [hb (j+1),hb (j+2)]
  have hp := mul_le_mul (he'.trans hu) hv (hb j) (he.trans (he'.trans hu))
  nlinarith only [hp]

theorem cyclicRepair (a b D : Fin 3 → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i*b i=0)
    (hD : ∀ i, -d ≤ D i) (hDsum : 0 ≤ ∑ i, D i)
    (hfirst : ∀ i, a (i+1)+b (i+2)-(a i+b i) ≤ D i)
    (hsecond : ∀ i, a (i+2)+b (i+2)-a i-b (i+1) ≤ D i + D (i+1)) :
    ∃ r : Fin 3 → ℝ, (∀ i, -d ≤ r i ∧ r i ≤ D i) ∧
      (∑ i, r i) = 0 ∧ (∑ i, ((r i)^2 + 3*(a i+b i)*r i))
        ≤ 3*(∑ i, a i)*(∑ i, b i) := by
  classical
  let A := fun k => a k + b k
  let B := 3*(∑ i, a i)*(∑ i, b i)
  change ∃ r : Fin 3 → ℝ, (∀ i, -d ≤ r i ∧ r i ≤ D i) ∧
      (∑ i, r i) = 0 ∧ (∑ i, ((r i)^2 + 3*A i*r i)) ≤ B
  by_cases hTwo : ∃ i, D i < 0 ∧ D (i+1) < 0
  · obtain ⟨i,hi,hj⟩ := hTwo
    let j := i+1
    let k := i+2
    have hj' : D j < 0 := hj
    have hsum : 0 ≤ D i + D j + D k := by
      rw [threeSum D i] at hDsum
      exact hDsum
    let e := -D i
    let f := -D j
    have he : 0 ≤ e := by dsimp [e]; linarith
    have hf : 0 ≤ f := by dsimp [f]; linarith
    have h0 := hfirst i
    have h1 := hfirst j
    have h2 := hsecond i
    have H0 : a j + b k - A i ≤ -e := by simpa [j,k,A,e] using h0
    have H1 : a k + b i - A j ≤ -f := by simpa [j,k,A,f,step11,step12] using h1
    have H2 : A k - a i - b j ≤ -e-f := by simpa [j,k,A,e,f,neg_neg] using h2
    refine repairPack A D d B i (-e) (-f) (e+f) ?_ ?_ (by ring) ?_
    · exact ⟨by simpa [e] using hD i, by simpa [f,j] using hD j, by linarith⟩
    · exact ⟨by simp [e], by simp [f,j], by dsimp [e,f]; linarith⟩
    · change (-e)^2+(-f)^2+(e+f)^2+3*(A i*(-e)+A j*(-f)+A k*(e+f)) ≤ B
      rcases mul_eq_zero.mp (hab k) with hkA | hkB
      · by_cases hjb : 0 < b j
        · have hja := (mul_eq_zero.mp (hab j)).resolve_right hjb.ne'
          have H00 : A k-A j ≤ a i-f-e := by dsimp [A] at H2 ⊢; linarith
          have H11 : A k-A i ≤ -e := by dsimp [A] at H0 ⊢; linarith
          have fB : f ≤ b j := by dsimp [A] at H1; linarith [hb i]
          have Hmirror := twoDeficitLeft f e (A j) (A i) (A k) (a i) hf he H00 H11
          have hjTot : b j ≤ ∑ t, b t := by rw [threeSum b j]; linarith [hb (j+1),hb (j+2)]
          have hiTot : a i ≤ ∑ t, a t := by rw [threeSum a i]; linarith [ha (i+1),ha (i+2)]
          have hp := mul_le_mul hiTot (fB.trans hjTot) hf ((ha i).trans hiTot)
          dsimp [B]
          nlinarith [hp]
        · have hjB : b j = 0 := le_antisymm (le_of_not_gt hjb) (hb j)
          have hiAp : 0 < a i := by dsimp [A] at H2; linarith [hb k,hi,hj',show e = -D i from rfl,show f = -D j from rfl]
          have hiB := (mul_eq_zero.mp (hab i)).resolve_left hiAp.ne'
          have fA : f ≤ a j := by dsimp [A] at H1; linarith
          have H00 : A k-A i ≤ -(e+f) := by dsimp [A] at H2 ⊢; linarith
          have H11 : A k-A j ≤ b k-f := by dsimp [A] at H1 ⊢; linarith
          exact (twoDeficitRight e f (A i) (A j) (A k) (b k) he hf H00 H11).trans
            (massProduct a b ha hb j k f hf fA)
      · by_cases hia : 0 < a i
        · have hiB := (mul_eq_zero.mp (hab i)).resolve_left hia.ne'
          have eA : e ≤ a i := by dsimp [A] at H0; linarith [ha j,hb k]
          have H00 : A k-A i ≤ b j-e-f := by dsimp [A] at H2 ⊢; linarith
          have H11 : A k-A j ≤ -f := by dsimp [A] at H1 ⊢; linarith
          exact (twoDeficitLeft e f (A i) (A j) (A k) (b j) he hf H00 H11).trans
            (massProduct a b ha hb i j e he eA)
        · have hiA : a i = 0 := le_antisymm (le_of_not_gt hia) (ha i)
          have hjBp : 0 < b j := by dsimp [A] at H2; linarith [ha k,hi,hj',show e = -D i from rfl,show f = -D j from rfl]
          have hjA := (mul_eq_zero.mp (hab j)).resolve_right hjBp.ne'
          have eB : e ≤ b i := by dsimp [A] at H0; linarith
          have H00 : A k-A j ≤ -(f+e) := by dsimp [A] at H2 ⊢; linarith
          have H11 : A k-A i ≤ a k-e := by dsimp [A] at H0 ⊢; linarith
          have Hmirror := twoDeficitRight f e (A j) (A i) (A k) (a k) hf he H00 H11
          have hjTot : b i ≤ ∑ t, b t := by rw [threeSum b i]; linarith [hb (i+1),hb (i+2)]
          have hiTot : a k ≤ ∑ t, a t := by rw [threeSum a k]; linarith [ha (k+1),ha (k+2)]
          have hp := mul_le_mul hiTot (eB.trans hjTot) he ((ha k).trans hiTot)
          dsimp [B]
          nlinarith [hp]
  · by_cases hOne : ∃ i, D i < 0
    · obtain ⟨i,hi⟩ := hOne
      let j := i+1
      let k := i+2
      let e := -D i
      have he : 0 ≤ e := by dsimp [e]; linarith
      have hj : 0 ≤ D j := le_of_not_gt fun h => hTwo ⟨i,hi,h⟩
      have hk : 0 ≤ D k := le_of_not_gt fun h =>
        hTwo ⟨k,h,by simpa [k,step21] using hi⟩
      have hsum : e ≤ D j + D k := by
        rw [threeSum D i] at hDsum
        dsimp [e,j,k]
        linarith
      have H0 : a j + b k - A i ≤ -e := by simpa [j,k,A,e] using hfirst i
      have H2 : A k - a i - b j ≤ -e + D j := by simpa [j,k,A,e] using hsecond i
      have H3 : A j - a k - b i ≤ D k - e := by
        simpa [j,k,A,e,step21,step22,sub_eq_add_neg] using hsecond k
      by_cases hia : 0 < a i
      · have hiB := (mul_eq_zero.mp (hab i)).resolve_left hia.ne'
        have eA : e ≤ a i := by dsimp [A] at H0; linarith [ha j,hb k]
        have HJ : A j-A i ≤ b j-e := by dsimp [A] at H0 ⊢; linarith [hb k]
        have HK : A k-A i ≤ b j + D j - e := by dsimp [A] at H2 ⊢; linarith
        obtain ⟨s,u,hs,hu,hsu,hsJ,huK,hsuB⟩ :=
          onlyDeficit e (D j) (D k) (A i) (A j) (A k) (b j) he hj hk hsum HJ HK
        refine repairPack A D d B i (-e) s u ?_ ?_ (by linarith) ?_
        · exact ⟨by simpa [e] using hD i, by linarith, by linarith⟩
        · exact ⟨by simp [e],hsJ,huK⟩
        · exact hsuB.trans (massProduct a b ha hb i j e he eA)
      · have hiA : a i=0 := le_antisymm (le_of_not_gt hia) (ha i)
        have eB : e ≤ b i := by dsimp [A] at H0; linarith [ha j,hb k]
        have HK : A k-A i ≤ a k-e := by dsimp [A] at H0 ⊢; linarith [ha j]
        have HJ : A j-A i ≤ a k + D k - e := by dsimp [A] at H3 ⊢; linarith
        obtain ⟨s,u,hs,hu,hsu,hsK,huJ,hsuB⟩ :=
          onlyDeficit e (D k) (D j) (A i) (A k) (A j) (a k) he hk hj (by linarith) HK HJ
        refine repairPack A D d B i (-e) u s ?_ ?_ (by linarith) ?_
        · exact ⟨by simpa [e] using hD i, by linarith, by linarith⟩
        · exact ⟨by simp [e],huJ,hsK⟩
        · have hbTot : b i ≤ ∑ t, b t := by rw [threeSum b i]; linarith [hb (i+1),hb (i+2)]
          have haTot : a k ≤ ∑ t, a t := by rw [threeSum a k]; linarith [ha (k+1),ha (k+2)]
          have hp := mul_le_mul haTot (eB.trans hbTot) he ((ha k).trans haTot)
          dsimp [B]
          nlinarith [hp]
    · refine ⟨fun _ => 0, ?_, by simp, ?_⟩
      · intro i
        exact ⟨by linarith, le_of_not_gt fun h => hOne ⟨i,h⟩⟩
      · dsimp [B]
        simp only [zero_pow (by decide : (2:ℕ)≠0), mul_zero, add_zero, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ha i))
          (Finset.sum_nonneg fun i _ => hb i)

end Affine013


namespace Affine013
noncomputable def phi (m t : ℝ) : ℝ := (m^2 - (max (m-t) 0)^2)/3
end Affine013

namespace Affine013

noncomputable def triangleBound (x y t : ℝ) : ℝ :=
  x*y - ((max (x+y-t) 0)^2 - (max (x-y-t) 0)^2 - (max (y-x-t) 0)^2)/4

def TriSupport : Prop :=
  ∀ x y t u : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ t → 0 ≤ u →
    triangleBound x y t ≤ u*t + max (x-u) 0 * max (y-u) 0

def CyclicCap : Prop :=
  ∀ (X Y : Fin 3 → ℝ) (p q s v : ℝ),
    (∀ i, 0 ≤ X i) → (∀ i, 0 ≤ Y i) → (∑ i, X i) = p → (∑ i, Y i) = q →
    q ≤ p → 0 ≤ s → 0 ≤ v →
    (2 * (p+q-s-v) ≤ 3*q ∨ 10*p ≤ 16*q) →
    (∑ i, (triangleBound (X i+Y i) (X (i+1)) s +
            triangleBound (X i+Y i) (Y (i+1)) v)) ≤ phi (p+q) (s+v)

def HighCap : Prop :=
  ∀ (X Y : Fin 3 → ℝ) (q t : ℝ),
    (∀ i, 0 ≤ X i) → (∀ i, 0 ≤ Y i) → (∑ i, X i) = 1 → (∑ i, Y i) = q →
    11/25 ≤ q → q ≤ 5/8 → 0 ≤ t → 2*t+q ≤ 2 →
    (∑ i, triangleBound (X i+Y i) (X (i+1)) t) +
      min 0 ((∑ i, X i * Y i)/2 + q^2/4 - q/3) ≤ phi (1+q) t

end Affine013


namespace Affine013

private def overlap (Q Z : Fin 3 → ℝ) (i : Fin 3) : ℝ := min (Q i) (Z (i+1))

private def totalOverlap (Q Z : Fin 3 → ℝ) : ℝ := ∑ i, overlap Q Z i

private def thresholdCost (Q Z h : Fin 3 → ℝ) : ℝ :=
  ∑ i, (Q i-h i)*(Z (i+1)-h i)

private theorem rotateSum (f : Fin 3 → ℝ) : (∑ i, f (i+1)) = ∑ i, f i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change f 1 + f 2 + f 0 = f 0 + f 1 + f 2
  ring

private theorem overlap_nonneg (Q Z : Fin 3 → ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hZ : ∀ i, 0 ≤ Z i) (i : Fin 3) :
    0 ≤ overlap Q Z i := le_min (hQ i) (hZ (i+1))

private theorem overlap_le_r (Q Z : Fin 3 → ℝ) :
    totalOverlap Q Z ≤ ∑ i, Z i := by
  rw [← rotateSum Z]
  exact Finset.sum_le_sum fun i _ => min_le_right _ _

private theorem thresholdCost_overlap (Q Z : Fin 3 → ℝ) :
    thresholdCost Q Z (overlap Q Z) = 0 := by
  unfold thresholdCost
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : Q i ≤ Z (i+1)
  · simp [overlap,min_eq_left h]
  · simp [overlap,min_eq_right (le_of_not_ge h)]

private theorem threshold_le (support : TriSupport)
    (Q Z h : Fin 3 → ℝ) (l t : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hZ : ∀ i, 0 ≤ Z i) (ht : 0 ≤ t)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ overlap Q Z i)
    (hs : (∑ i, h i) ≤ l) :
    (∑ i, triangleBound (Q i) (Z (i+1)) t) ≤ l*t+thresholdCost Q Z h := by
  calc
    _ ≤ ∑ i, (h i*t + (Q i-h i)*(Z (i+1)-h i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hLeft : h i ≤ Q i := (hh i).2.trans (min_le_left _ _)
      have hRight : h i ≤ Z (i+1) := (hh i).2.trans (min_le_right _ _)
      simpa [max_eq_left (sub_nonneg.mpr hLeft), max_eq_left (sub_nonneg.mpr hRight)] using
        support (Q i) (Z (i+1)) t (h i) (hQ i) (hZ (i+1)) ht (hh i).1
    _ = (∑ i, h i)*t + thresholdCost Q Z h := by
      rw [Finset.sum_add_distrib, Finset.sum_mul, thresholdCost]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right hs ht) _

theorem cyclicThreshold (Q Z : Fin 3 → ℝ) (M P l : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hZ : ∀ i, 0 ≤ Z i)
    (hZQ : ∀ i, Z i ≤ Q i)
    (hM : (∑ i, Q i) = M) (hP : (∑ i, Z i) = P)
    (hl : M-P ≤ l) :
    ∃ h : Fin 3 → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ overlap Q Z i) ∧
      (∑ i, h i) = min l (totalOverlap Q Z) ∧
      thresholdCost Q Z h ≤ max (M-l) 0 * max (P-l) 0 / 3 := by
  classical
  let L := totalOverlap Q Z
  have hPM : P ≤ M := by rw [← hP, ← hM]; exact Finset.sum_le_sum fun i _ => hZQ i
  have hl0 : 0 ≤ l := by linarith
  by_cases hL : L ≤ l
  · refine ⟨overlap Q Z, fun i => ⟨overlap_nonneg Q Z hQ hZ i, le_rfl⟩, ?_, ?_⟩
    · change L = min l L
      rw [min_eq_right hL]
    · rw [thresholdCost_overlap]
      positivity
  have hlL : l < L := lt_of_not_ge hL
  let a : Fin 3 → ℝ := fun i => Q i - overlap Q Z i
  let b : Fin 3 → ℝ := fun i => Z (i+1) - overlap Q Z i
  let d := L-l
  let D : Fin 3 → ℝ := fun i => 3*overlap Q Z i-d
  let w : Fin 3 → ℝ := fun i => Q i-Z i
  have ha : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (min_le_left _ _)
  have hb : ∀ i, 0 ≤ b i := fun i => sub_nonneg.mpr (min_le_right _ _)
  have hab (i : Fin 3) : a i*b i=0 := by
    by_cases hi : Q i ≤ Z (i+1)
    · simp [a,b,overlap,min_eq_left hi]
    · simp [a,b,overlap,min_eq_right (le_of_not_ge hi)]
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hD (i : Fin 3) : -d ≤ D i := by dsimp [D]; linarith [overlap_nonneg Q Z hQ hZ i]
  have hDs : 0 ≤ ∑ i, D i := by
    dsimp [D,d,L,totalOverlap]
    simp only [Fin.sum_univ_three]
    linarith
  have hw0 (i : Fin 3) : 0 ≤ w i := sub_nonneg.mpr (hZQ i)
  have hwSum : (∑ i, w i)=M-P := by
    simp only [w,Finset.sum_sub_distrib,hM,hP]
  have hwle (i : Fin 3) : w i ≤ l := by
    have hh := hwSum
    rw [threeSum w i] at hh
    linarith [hw0 (i+1),hw0 (i+2)]
  have hLeft (i : Fin 3) : overlap Q Z i + a i = Q i := by dsimp [a]; ring
  have hRight (i : Fin 3) : overlap Q Z i + b i = Z (i+1) := by dsimp [b]; ring
  have hLsum (i : Fin 3) : L = overlap Q Z i + overlap Q Z (i+1) + overlap Q Z (i+2) :=
    threeSum (overlap Q Z) i
  have hfirst (i : Fin 3) : a (i+1)+b (i+2)-(a i+b i) ≤ D i := by
    have hJ : overlap Q Z (i+1)+a (i+1)=Q (i+1) := hLeft (i+1)
    have hK : overlap Q Z (i+2)+b (i+2)=Z i := by simpa [step21] using hRight (i+2)
    have H0 := hLeft i
    have H1 := hRight i
    have H2 := hLsum i
    have H3 := hw0 i
    have H4 := hwle (i+1)
    dsimp [D,d]
    dsimp [w] at H3 H4
    linarith
  have hsecond (i : Fin 3) :
      a (i+2)+b (i+2)-a i-b (i+1) ≤ D i + D (i+1) := by
    have hJ : overlap Q Z (i+1)+b (i+1)=Z (i+2) := by simpa [step11] using hRight (i+1)
    have hK : overlap Q Z (i+2)+b (i+2)=Z i := by simpa [step21] using hRight (i+2)
    have H0 := hLeft i
    have H1 := hLeft (i+2)
    have H2 := hLsum i
    have H3 := hw0 i
    have H4 := hwle (i+2)
    dsimp [D,d]
    dsimp [w] at H3 H4
    linarith
  obtain ⟨r, hr, hrSum, hrCost⟩ := cyclicRepair a b D d hd ha hb hab hD hDs hfirst hsecond
  let h : Fin 3 → ℝ := fun i => overlap Q Z i - (d+r i)/3
  have hh (i : Fin 3) : 0 ≤ h i ∧ h i ≤ overlap Q Z i := by
    obtain ⟨hrl,hrr⟩ := hr i
    dsimp [h,D] at hrr ⊢
    exact ⟨by linarith,by linarith⟩
  have hhSum : (∑ i, h i) = l := by
    simp only [Fin.sum_univ_three] at hrSum ⊢
    have H := hLsum 0
    change L = overlap Q Z 0 + overlap Q Z 1 + overlap Q Z 2 at H
    dsimp [h,d]
    linarith
  have haSum : (∑ i,a i) = M-L := by
    change (∑ i, (Q i-overlap Q Z i)) = M-(∑ i, overlap Q Z i)
    rw [Finset.sum_sub_distrib,hM]
  have hbSum : (∑ i,b i) = P-L := by
    change (∑ i, (Z (i+1)-overlap Q Z i)) = P-(∑ i, overlap Q Z i)
    rw [Finset.sum_sub_distrib,rotateSum,hP]
  have hYL : L ≤ P := (overlap_le_r Q Z).trans_eq hP
  have hpoint (i : Fin 3) : (Q i-h i)*(Z (i+1)-h i) =
      (d+r i)^2/9 + (a i+b i)*(d+r i)/3 := by
    have H0 := hLeft i
    have H1 := hRight i
    dsimp [h]
    rw [← H0, ← H1]
    nlinarith only [hab i]
  have hCost :
    thresholdCost Q Z h =
    (3*d^2+3*d*((∑ i,a i)+(∑ i,b i))+
      (∑ i,((r i)^2+3*(a i+b i)*r i)))/9 := by
    unfold thresholdCost
    simp_rw [hpoint]
    simp only [Fin.sum_univ_three] at hrSum ⊢
    linear_combination (2*d/9) * hrSum
  refine ⟨h,hh,?_,?_⟩
  · change (∑ i, h i)=min l L
    rw [min_eq_left hlL.le,hhSum]
  · rw [hCost,haSum,hbSum,max_eq_left (by linarith : 0 ≤ M-l),
      max_eq_left (by linarith : 0 ≤ P-l)]
    rw [haSum,hbSum] at hrCost
    dsimp [d]
    nlinarith only [hrCost]

end Affine013


namespace Affine013

private theorem increaseMass (A B : Fin 3 → ℝ) (target : ℝ)
    (hab : ∀ i, A i ≤ B i) (hl : (∑ i, A i) ≤ target) (hu : target ≤ ∑ i, B i) :
    ∃ C : Fin 3 → ℝ, (∀ i, A i ≤ C i ∧ C i ≤ B i) ∧ (∑ i, C i)=target := by
  by_cases hs : (∑ i, A i) = target
  · exact ⟨A,fun i => ⟨le_rfl,hab i⟩,hs⟩
  let a := ∑ i, A i
  let b := ∑ i, B i
  have hd : 0 < b-a := by
    change 0 < (∑ i, B i)-(∑ i,A i)
    exact sub_pos.mpr ((lt_of_le_of_ne hl hs).trans_le hu)
  let θ := (target-a)/(b-a)
  have hw0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hw1 : θ ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu a)
  refine ⟨fun i => A i + θ*(B i-A i), ?_, ?_⟩
  · intro i
    have hi := sub_nonneg.mpr (hab i)
    have H0 := mul_nonneg hw0 hi
    have H1 := mul_le_mul_of_nonneg_right hw1 hi
    constructor <;> linarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    change a + θ*(b-a) = target
    dsimp [θ]
    field_simp [hd.ne']
    <;> ring

private theorem thresholdCost_mono (Q Z h g : Fin 3 → ℝ)
    (hh : ∀ i, h i ≤ g i) (hg : ∀ i, g i ≤ overlap Q Z i) :
    thresholdCost Q Z g ≤ thresholdCost Q Z h := by
  apply Finset.sum_le_sum
  intro i hi
  have hx : g i ≤ Q i := (hg i).trans (min_le_left _ _)
  have hy : h i ≤ Z (i+1) := (hh i).trans ((hg i).trans (min_le_right _ _))
  exact mul_le_mul (sub_le_sub_left (hh i) _) (sub_le_sub_left (hh i) _)
    (sub_nonneg.mpr ((hg i).trans (min_le_right _ _)))
    (sub_nonneg.mpr ((hh i).trans hx))

private theorem grownThreshold (Q Z : Fin 3 → ℝ) (M P l : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hZ : ∀ i, 0 ≤ Z i)
    (hZQ : ∀ i, Z i ≤ Q i)
    (hM : (∑ i,Q i)=M) (hP : (∑ i,Z i)=P)
    (hl : 0 ≤ l) (hcap : l ≤ M-P) (htwo : 2*l ≤ M) :
    ∃ h : Fin 3 → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ overlap Q Z i) ∧
      (∑ i,h i)=min l (totalOverlap Q Z) ∧
      thresholdCost Q Z h ≤ (M-l)*(M-2*l)/3 := by
  have hb0 : 0 ≤ M-l := by linarith
  have hb1 : 0 ≤ M-2*l := by linarith
  by_cases hL : totalOverlap Q Z ≤ l
  · refine ⟨overlap Q Z,fun i => ⟨overlap_nonneg Q Z hQ hZ i,le_rfl⟩,?_ ,?_⟩
    · exact (min_eq_right hL).symm
    · rw [thresholdCost_overlap]
      positivity
  have hlL : l ≤ totalOverlap Q Z := (lt_of_not_ge hL).le
  obtain ⟨Z',hZR,hR⟩ := increaseMass Z Q (M-l) hZQ (by rw [hP]; linarith) (by rw [hM]; linarith)
  have hO : totalOverlap Q Z ≤ totalOverlap Q Z' := by
    apply Finset.sum_le_sum
    intro i hi
    exact min_le_min_left _ (hZR (i+1)).1
  obtain ⟨g,hg,hs,hgc⟩ :=
    cyclicThreshold Q Z' M (M-l) l hQ (fun i => (hZ i).trans (hZR i).1)
      (fun i => (hZR i).2) hM hR (by linarith)
  rw [min_eq_left (hlL.trans hO)] at hs
  have hg' : thresholdCost Q Z' g ≤ (M-l)*(M-2*l)/3 := by
    have HF : M-l-l=M-2*l := by ring
    rw [HF,max_eq_left hb0,max_eq_left hb1] at hgc
    exact hgc
  let g₀ : Fin 3 → ℝ := fun i => min (g i) (overlap Q Z i)
  have hg₀ (i : Fin 3) : 0 ≤ g₀ i ∧ g₀ i ≤ overlap Q Z i :=
    ⟨le_min (hg i).1 (overlap_nonneg Q Z hQ hZ i),min_le_right _ _⟩
  have hg₀sum : (∑ i,g₀ i) ≤ l := by
    rw [← hs]
    exact Finset.sum_le_sum fun i _ => min_le_left _ _
  have hg₀cost : thresholdCost Q Z g₀ ≤ thresholdCost Q Z' g := by
    apply Finset.sum_le_sum
    intro i hi
    have HX : g i ≤ Q i := (hg i).2.trans (min_le_left _ _)
    have HY : g i ≤ Z' (i+1) := (hg i).2.trans (min_le_right _ _)
    by_cases hc : g i ≤ overlap Q Z i
    · dsimp [g₀]
      rw [min_eq_left hc]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hZR (i+1)).1 _) (sub_nonneg.mpr HX)
    · dsimp [g₀]
      rw [min_eq_right (le_of_not_ge hc)]
      have H : (Q i-overlap Q Z i)*(Z (i+1)-overlap Q Z i)=0 := by
        by_cases h : Q i ≤ Z (i+1)
        · simp [overlap,min_eq_left h]
        · simp [overlap,min_eq_right (le_of_not_ge h)]
      rw [H]
      exact mul_nonneg (sub_nonneg.mpr HX) (sub_nonneg.mpr HY)
  obtain ⟨h,hh,hhSum⟩ := increaseMass g₀ (overlap Q Z) l (fun i => (hg₀ i).2) hg₀sum hlL
  refine ⟨h,fun i => ⟨(hg₀ i).1.trans (hh i).1,(hh i).2⟩,?_,?_⟩
  · rwa [min_eq_left hlL]
  · exact (thresholdCost_mono Q Z g₀ h (fun i => (hh i).1) (fun i => (hh i).2)).trans
      (hg₀cost.trans hg')

private theorem pairEndpoint (Q X Y : Fin 3 → ℝ) (M p q l : ℝ)
    (hQ : ∀ i, 0 ≤ Q i) (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hXQ : ∀ i, X i ≤ Q i) (hYQ : ∀ i, Y i ≤ Q i)
    (hM : (∑ i,Q i)=M) (hXsum : (∑ i,X i)=p) (hYsum : (∑ i,Y i)=q)
    (h1 : l ≤ M-p) (h2 : l ≤ M-q) (hl : 0 ≤ l) (htwo : 2*l ≤ M)
    (hsmall : min (totalOverlap Q X) (totalOverlap Q Y) ≤ l) :
    ∃ u v : Fin 3 → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ overlap Q X i) ∧
      (∀ i, 0 ≤ v i ∧ v i ≤ overlap Q Y i) ∧
      (∑ i,u i)=min l (totalOverlap Q X) ∧
      (∑ i,v i)=min l (totalOverlap Q Y) ∧
      thresholdCost Q X u+thresholdCost Q Y v ≤ (M-l)*(M-2*l)/3 := by
  by_cases h : totalOverlap Q X ≤ l
  · obtain ⟨v,hv,hvS,hvC⟩ := grownThreshold Q Y M q l hQ hY hYQ hM hYsum hl h2 htwo
    refine ⟨overlap Q X,v,fun i => ⟨overlap_nonneg Q X hQ hX i,le_rfl⟩,hv,
      (min_eq_right h).symm,hvS,?_⟩
    simpa only [thresholdCost_overlap,zero_add] using hvC
  · have h' : totalOverlap Q Y ≤ l := by
      rcases min_le_iff.mp hsmall with hX | hY
      · exact (h hX).elim
      · exact hY
    obtain ⟨u,hu,huS,huC⟩ := grownThreshold Q X M p l hQ hX hXQ hM hXsum hl h1 htwo
    refine ⟨u,overlap Q Y,hu,fun i => ⟨overlap_nonneg Q Y hQ hY i,le_rfl⟩,
      huS,(min_eq_right h').symm,?_⟩
    simpa only [thresholdCost_overlap,add_zero] using huC

private theorem costScale (Q Z h : Fin 3 → ℝ) (a : ℝ) :
    thresholdCost Q Z (fun i => a*h i) =
      (1-a)*thresholdCost Q Z (fun _ => 0) + a*thresholdCost Q Z h -
        a*(1-a)*(∑ i,(h i)^2) := by
  unfold thresholdCost
  simp only [Fin.sum_univ_three]
  ring

private theorem sumSqLower (h : Fin 3 → ℝ) :
    (∑ i,h i)^2/3 ≤ ∑ i,(h i)^2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (h 0-h 1),sq_nonneg (h 1-h 2),sq_nonneg (h 2-h 0)]

private theorem basePairBound (Q X Y : Fin 3 → ℝ) (M : ℝ)
    (hQ : ∀ i,Q i=X i+Y i) (hM : (∑ i,Q i)=M) :
    thresholdCost Q X (fun _ => 0) + thresholdCost Q Y (fun _ => 0) ≤ M^2/3 := by
  have hh : thresholdCost Q X (fun _ => 0) + thresholdCost Q Y (fun _ => 0) =
      ∑ i,Q i*Q (i+1) := by
    unfold thresholdCost
    simp only [sub_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_add,← hQ]
  rw [hh,← hM]
  simp only [Fin.sum_univ_three]
  change Q 0*Q 1+Q 1*Q 2+Q 2*Q 0 ≤ (Q 0+Q 1+Q 2)^2/3
  nlinarith [sq_nonneg (Q 0-Q 1),sq_nonneg (Q 1-Q 2),sq_nonneg (Q 2-Q 0)]

private theorem cyclicPairBound (support : TriSupport)
    (Q X Y : Fin 3 → ℝ) (p q l s v : ℝ)
    (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, 0 ≤ Y i)
    (hQ : ∀ i,Q i=X i+Y i)
    (hXsum : (∑ i,X i)=p) (hYsum : (∑ i,Y i)=q)
    (hpq : q ≤ p) (hl : 0 ≤ l) (hs : 0 ≤ s) (hv : 0 ≤ v) :
    ((∑ i,triangleBound (Q i) (X (i+1)) s)+
     (∑ i,triangleBound (Q i) (Y (i+1)) v)) ≤
    l*(s+v)+max (p+q-l) 0*(max (p-l) 0+max (q-l) 0)/3 := by
  let M := p+q
  have hM : (∑ i,Q i)=M := by simp only [hQ,Finset.sum_add_distrib,hXsum,hYsum,M]
  have hQ0 (i : Fin 3) : 0 ≤ Q i := by rw [hQ]; exact add_nonneg (hX i) (hY i)
  have hXQ (i : Fin 3) : X i ≤ Q i := by rw [hQ]; linarith [hY i]
  have hYQ (i : Fin 3) : Y i ≤ Q i := by rw [hQ]; linarith [hX i]
  by_cases hq : q ≤ l
  · obtain ⟨a,ha,haS,haC⟩ :=
      cyclicThreshold Q X M p l hQ0 hX hXQ hM hXsum (by dsimp [M]; linarith)
    have hBsum : (∑ i,overlap Q Y i) ≤ l := (overlap_le_r Q Y).trans (hYsum.le.trans hq)
    have Ha := threshold_le support Q X a l s hQ0 hX hs ha (haS.le.trans (min_le_left _ _))
    have Hb := threshold_le support Q Y (overlap Q Y) l v hQ0 hY hv
      (fun i => ⟨overlap_nonneg Q Y hQ0 hY i,le_rfl⟩) hBsum
    rw [thresholdCost_overlap,add_zero] at Hb
    rw [max_eq_right (by linarith : q-l ≤ 0),add_zero]
    change ((∑ i,triangleBound (Q i) (X (i+1)) s)+
      (∑ i,triangleBound (Q i) (Y (i+1)) v)) ≤
      l*(s+v)+max (M-l) 0*max (p-l) 0/3
    linarith [mul_add l s v]
  have hlq : l ≤ q := (lt_of_not_ge hq).le
  have hqp : l ≤ p := hlq.trans hpq
  have htwo : 2*l ≤ M := by dsimp [M]; linarith
  have hMsub : 0 ≤ M-l := by linarith
  rw [max_eq_left (by exact hMsub : 0 ≤ p+q-l),max_eq_left (sub_nonneg.mpr hqp),
    max_eq_left (sub_nonneg.mpr hlq)]
  have hprod : (p+q-l)*((p-l)+(q-l))/3 = (M-l)*(M-2*l)/3 := by dsimp [M]; ring
  rw [hprod]
  let L := min (totalOverlap Q X) (totalOverlap Q Y)
  have hLq : L ≤ q := (min_le_right _ _).trans ((overlap_le_r Q Y).trans_eq hYsum)
  have hL : 0 ≤ L := le_min
    (Finset.sum_nonneg fun i _ => overlap_nonneg Q X hQ0 hX i)
    (Finset.sum_nonneg fun i _ => overlap_nonneg Q Y hQ0 hY i)
  by_cases hc : L ≤ l
  · obtain ⟨a,b,ha,hb,haS,hbS,hcC⟩ :=
      pairEndpoint Q X Y M p q l hQ0 hX hY hXQ hYQ hM hXsum hYsum
        (by dsimp [M]; linarith) (by dsimp [M]; linarith) hl htwo hc
    have HA := threshold_le support Q X a l s hQ0 hX hs ha (haS.le.trans (min_le_left _ _))
    have HB := threshold_le support Q Y b l v hQ0 hY hv hb (hbS.le.trans (min_le_left _ _))
    linarith [mul_add l s v]
  have hsmall : l < L := lt_of_not_ge hc
  have hLpos : 0 < L := hl.trans_lt hsmall
  obtain ⟨a,b,ha,hb,haS,hbS,hcC⟩ :=
    pairEndpoint Q X Y M p q L hQ0 hX hY hXQ hYQ hM hXsum hYsum
      (by dsimp [M]; linarith) (by dsimp [M]; linarith) hL (by dsimp [M]; linarith) (by exact le_rfl)
  rw [min_eq_left (show L ≤ totalOverlap Q X from min_le_left _ _)] at haS
  rw [min_eq_left (show L ≤ totalOverlap Q Y from min_le_right _ _)] at hbS
  let α := l/L
  have hα0 : 0 ≤ α := div_nonneg hl hLpos.le
  have hα1 : α ≤ 1 := (div_le_one hLpos).mpr hsmall.le
  have hαL : α*L=l := div_mul_cancel₀ _ hLpos.ne'
  let u : Fin 3 → ℝ := fun i => α*a i
  let w : Fin 3 → ℝ := fun i => α*b i
  have hu (i : Fin 3) : 0 ≤ u i ∧ u i≤overlap Q X i := by
    refine ⟨mul_nonneg hα0 (ha i).1,?_⟩
    have HH := mul_le_mul_of_nonneg_right hα1 (ha i).1
    dsimp [u]
    linarith [(ha i).2]
  have hw (i : Fin 3) : 0 ≤ w i ∧ w i≤overlap Q Y i := by
    refine ⟨mul_nonneg hα0 (hb i).1,?_⟩
    have HH := mul_le_mul_of_nonneg_right hα1 (hb i).1
    dsimp [w]
    linarith [(hb i).2]
  have huSum : (∑ i,u i)=l := by simp only [u,← Finset.mul_sum,haS,hαL]
  have hwSum : (∑ i,w i)=l := by simp only [w,← Finset.mul_sum,hbS,hαL]
  have H0 := basePairBound Q X Y M hQ hM
  have HsqA := sumSqLower a
  have HsqB := sumSqLower b
  rw [haS] at HsqA
  rw [hbS] at HsqB
  have HC0 := mul_le_mul_of_nonneg_left H0 (sub_nonneg.mpr hα1)
  have HC1 := mul_le_mul_of_nonneg_left hcC hα0
  have HC2 := mul_le_mul_of_nonneg_left (add_le_add HsqA HsqB)
    (mul_nonneg hα0 (sub_nonneg.mpr hα1))
  have HC : thresholdCost Q X u+thresholdCost Q Y w ≤ (M-l)*(M-2*l)/3 := by
    dsimp [u,w]
    rw [costScale,costScale]
    rw [← hαL]
    nlinarith only [HC0,HC1,HC2]
  have HA := threshold_le support Q X u l s hQ0 hX hs hu huSum.le
  have HB := threshold_le support Q Y w l v hQ0 hY hv hw hwSum.le
  linarith [mul_add l s v]

theorem cyclic_cap (support : TriSupport) : CyclicCap := by
  intro X Y p q s v hX hY hXs hYs hpq hs hv hgu
  let M := p+q
  let t := s+v
  let Q : Fin 3 → ℝ := fun i => X i+Y i
  have hp : 0 ≤ p := hXs ▸ Finset.sum_nonneg (fun i _ => hX i)
  have hq : 0 ≤ q := hYs ▸ Finset.sum_nonneg (fun i _ => hY i)
  have ht : 0 ≤ t := add_nonneg hs hv
  rw [Finset.sum_add_distrib]
  change ((∑ i,triangleBound (Q i) (X (i+1)) s)+
     (∑ i,triangleBound (Q i) (Y (i+1)) v)) ≤ phi M t
  by_cases htM : M ≤ t
  · have HB := cyclicPairBound support Q X Y p q 0 s v hX hY (fun _ => rfl)
      hXs hYs hpq le_rfl hs hv
    have hM0 : 0 ≤ p+q := add_nonneg hp hq
    simp only [sub_zero,max_eq_left hM0,max_eq_left hp,max_eq_left hq,zero_mul,zero_add] at HB
    simpa [phi,max_eq_right (sub_nonpos.mpr htM),M,pow_two] using HB
  have htM' : t ≤ M := (lt_of_not_ge htM).le
  let l := 2*(M-t)/3
  have hl0 : 0 ≤ l := by dsimp [l]; linarith
  have hlt : t=M-3*l/2 := by dsimp [l]; ring
  have hlM : l ≤ M := by dsimp [M,l,t] at *; linarith
  have HB := cyclicPairBound support Q X Y p q l s v hX hY (fun _ => rfl)
    hXs hYs hpq hl0 hs hv
  change _ ≤ l*t+max (M-l) 0*(max (p-l) 0+max (q-l) 0)/3 at HB
  rw [max_eq_left (sub_nonneg.mpr hlM)] at HB
  unfold phi
  rw [max_eq_left (sub_nonneg.mpr htM')]
  by_cases hlq : l ≤ q
  · rw [max_eq_left (sub_nonneg.mpr (hlq.trans hpq)),max_eq_left (sub_nonneg.mpr hlq)] at HB
    rw [hlt] at HB ⊢
    dsimp [M] at HB ⊢
    nlinarith only [HB,sq_nonneg l]
  have hql : q ≤ l := (lt_of_not_ge hlq).le
  rw [max_eq_right (sub_nonpos.mpr hql),add_zero] at HB
  by_cases hlp : p ≤ l
  · rw [max_eq_right (sub_nonpos.mpr hlp),mul_zero,zero_div,add_zero] at HB
    rw [hlt] at HB ⊢
    nlinarith only [HB,sq_nonneg (l-2*M/3)]
  have hlp' : l ≤ p := (lt_of_not_ge hlp).le
  rw [max_eq_left (sub_nonneg.mpr hlp')] at HB
  have hratio : 10*p ≤ 16*q := by
    rcases hgu with hsmall | hlarge
    · exfalso
      apply hlq
      dsimp [l,M,t]
      linarith
    · exact hlarge
  have hratio' : 5*M ≤ 13*q := by dsimp [M]; linarith
  have hQpoly : -M*q+(M+q)*l-5*l^2/4 ≤ 0 := by
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    have hqM : q ≤ M := by dsimp [M]; linarith
    have H1 := mul_nonneg (show 0 ≤ 13*q-5*M by linarith) (show 0 ≤ M-q by linarith)
    have H2 := mul_nonneg hq (show 0 ≤ M-q by linarith)
    have H3 := sq_nonneg (l-2*(M+q)/5)
    -- The discriminant equals M²−3Mq+q², decreasing in q on q≤M.
    have HD : M^2-3*M*q+q^2 ≤ 0 := by
      have H := mul_nonneg (show 0 ≤ q-5*M/13 by linarith)
        (show 0 ≤ 34*M/13-q by linarith)
      nlinarith only [H,sq_nonneg M]
    nlinarith only [HD,H3]
  rw [hlt] at HB ⊢
  dsimp [M] at HB hQpoly ⊢
  nlinarith only [HB,hQpoly]

end Affine013

noncomputable section

namespace Affine013

private def pp (x : ℝ) : ℝ := max x 0
private def deficitGain (s h : ℝ) : ℝ := h^2-(pp (h-s))^2

private theorem pp0 (x : ℝ) : 0 ≤ pp x := le_max_right _ _
private theorem pp_of_nonneg {x : ℝ} (h : 0 ≤ x) : pp x=x := max_eq_left h
private theorem pp_of_nonpos {x : ℝ} (h : x ≤ 0) : pp x=0 := max_eq_right h
private theorem pp_mono {x y : ℝ} (h : x ≤ y) : pp x ≤ pp y := max_le_max_right _ h
private theorem posneg_sq (x : ℝ) : (pp x)^2+(pp (-x))^2=x^2 := by
  by_cases h : 0 ≤ x
  · rw [pp_of_nonneg h,pp_of_nonpos (by linarith : -x ≤ 0)]
    ring
  · rw [pp_of_nonpos (le_of_not_ge h),pp_of_nonneg (by linarith : 0 ≤ -x)]
    ring

private theorem ppSquare {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]

private theorem gainNonneg {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ deficitGain s h := by
  have H := ppSquare (pp0 (h-s)) (show pp (h-s) ≤ h from max_le (by linarith) hh)
  unfold deficitGain
  linarith

private theorem gainMassMono {s h k : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (H : h ≤ k) :
    deficitGain s h ≤ deficitGain s k := by
  by_cases h₁ : h ≤ s
  · rw [deficitGain,pp_of_nonpos (sub_nonpos.mpr h₁)]
    by_cases h₂ : k ≤ s
    · rw [deficitGain,pp_of_nonpos (sub_nonpos.mpr h₂)]
      nlinarith only [ppSquare hh H]
    · have hsK : s ≤ k := le_of_not_ge h₂
      rw [deficitGain,pp_of_nonneg (sub_nonneg.mpr hsK)]
      nlinarith only [ppSquare hh h₁,mul_nonneg hs (sub_nonneg.mpr hsK)]
  · have h₁' := le_of_not_ge h₁
    rw [deficitGain,deficitGain,pp_of_nonneg (sub_nonneg.mpr h₁'),
      pp_of_nonneg (sub_nonneg.mpr (h₁'.trans H))]
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr H)]

private theorem gainSlopeMono {s S h : ℝ} (H : s ≤ S) :
    deficitGain s h ≤ deficitGain S h := by
  have H' := ppSquare (pp0 (h-S)) (pp_mono (show h-S ≤ h-s by linarith))
  unfold deficitGain
  linarith

private theorem triangle_expand (x y t : ℝ) :
    4*triangleBound x y t =
      2*(x+y)*t-t^2-(x-y)^2+(pp (x-y-t))^2+(pp (y-x-t))^2+(pp (t-x-y))^2 := by
  have H := posneg_sq (x+y-t)
  rw [show -(x+y-t)=t-x-y by ring] at H
  unfold triangleBound
  change 4*(x*y-((pp (x+y-t))^2-(pp (x-y-t))^2-(pp (y-x-t))^2)/4) = _
  nlinarith only [H]

private theorem highBiasIdentity (d a t : ℝ) (ha : 0 ≤ a) (hta : a ≤ t) :
    -d^2+(pp (d-t))^2+(pp (-d-t))^2 =
      -a^2-2*a*(d-a)-deficitGain (t+a) (pp (a-d))-deficitGain (t-a) (pp (d-a)) := by
  by_cases h : a ≤ d
  · rw [pp_of_nonpos (show -d-t ≤ 0 by linarith),
      pp_of_nonpos (sub_nonpos.mpr h),pp_of_nonneg (sub_nonneg.mpr h)]
    unfold deficitGain
    rw [pp_of_nonpos (show 0-(t+a)≤0 by linarith),show d-a-(t-a)=d-t by ring]
    ring
  · have h' : d ≤ a := le_of_not_ge h
    rw [pp_of_nonpos (show d-t≤0 by linarith),
      pp_of_nonneg (sub_nonneg.mpr h'),pp_of_nonpos (sub_nonpos.mpr h')]
    unfold deficitGain
    rw [pp_of_nonpos (show 0-(t-a)≤0 by linarith),show a-d-(t+a)= -d-t by ring]
    ring

private theorem quadPeak (a b c x lo hi : ℝ) (ha : 0 ≤ a)
    (hl : lo ≤ x) (hh : x ≤ hi)
    (hlo : a*lo^2+b*lo ≤ c) (hhi : a*hi^2+b*hi ≤ c) :
    a*x^2+b*x ≤ c := by
  by_cases hz : a*(x+lo)+b ≤ 0
  · nlinarith only [hlo,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hz]
  · have hf : 0 ≤ a*(x+hi)+b := by
      have h := mul_nonneg ha (show 0 ≤ hi-lo by linarith)
      linarith
    nlinarith only [hhi,mul_nonneg (sub_nonneg.mpr hh) hf]

private theorem clipUnderflow (a t L u : ℝ)
    (ha : 1/7 ≤ a) (ha' : a ≤ 5/24) (ht : a ≤ t) (ht' : t ≤ 1-3*a/2)
    (hL0 : 0 ≤ L) (hLsmall : (4-6*a-2*t)/9 ≤ L)
    (hu0 : 0 ≤ u) (hu : pp (1-2*L-a) ≤ u) :
    (pp (t-L))^2-deficitGain (t-a) u ≤ (pp (2*t+a-1))^2/3 := by
  let s := t-a
  let b := 2*t+a-1
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  by_cases hLT : t ≤ L
  · rw [pp_of_nonpos (sub_nonpos.mpr hLT)]
    nlinarith only [gainNonneg hs hu0,sq_nonneg (pp b)]
  let h := t-L
  have hh : 0 ≤ h := by dsimp [h]; linarith
  have hht : h ≤ t := by dsimp [h]; linarith
  rw [pp_of_nonneg hh]
  have HU : pp (2*h-b) ≤ u := by simpa [h,b,show 2*(t-L)-(2*t+a-1)=1-2*L-a by ring] using hu
  change h^2-deficitGain s u ≤ (pp b)^2/3
  have HU' := gainMassMono hs (pp0 (2*h-b)) HU
  by_cases hb : b ≤ 0
  · rw [pp_of_nonpos hb]
    have hUH : 2*h ≤ pp (2*h-b) := by
      exact (show 2*h ≤ 2*h-b by linarith).trans (le_max_left _ _)
    have hSG := gainMassMono hs (show 0 ≤ 2*h by linarith) hUH
    have hS : h/3 ≤ s := by
      by_cases hT : 3*a/2 ≤ t
      · dsimp [s]; linarith
      · have hLa : a ≤ L := by linarith
        dsimp [s,h]; linarith
    have hP : pp (2*h-s) ≤ 5*h/3 := max_le (by linarith) (by linarith)
    have hS' := ppSquare (pp0 (2*h-s)) hP
    unfold deficitGain at hSG HU' ⊢
    nlinarith only [hSG,HU',hS',sq_nonneg h]
  have hb0 : 0 ≤ b := le_of_not_ge hb
  rw [pp_of_nonneg hb0]
  by_cases hB : 2*h ≤ b
  · rw [pp_of_nonpos (sub_nonpos.mpr hB)] at HU'
    have hH := ppSquare (show 0 ≤ 2*h by linarith) hB
    have hG := gainNonneg hs hu0
    nlinarith only [hH,hG,sq_nonneg b]
  have hB' : 0 ≤ 2*h-b := sub_nonneg.mpr (le_of_not_ge hB)
  rw [pp_of_nonneg hB'] at HU'
  by_cases hC : 2*h-b ≤ s
  · unfold deficitGain at HU' ⊢
    rw [pp_of_nonpos (sub_nonpos.mpr hC)] at HU'
    nlinarith only [HU',sq_nonneg (h-2*b/3)]
  have hC' : 0 ≤ 2*h-b-s := sub_nonneg.mpr (le_of_not_ge hC)
  unfold deficitGain at HU' ⊢
  rw [pp_of_nonneg hC'] at HU'
  let x₀ := (b+s)/2
  have hx₀ : x₀ ≤ h := by dsimp [x₀]; linarith
  have E₀ : x₀^2-4*s*x₀ ≤ b^2/3-2*s*b-s^2 := by
    dsimp [x₀]
    nlinarith only [sq_nonneg ((b+s)/2-2*b/3)]
  have Eend : 2*t^2-2*t+2*a-a^2 ≤ 0 := by
    have ht₀ : (1-a)/2 ≤ t := by dsimp [b] at hb0; linarith
    have h₀ : 2*((1-a)/2)^2-2*((1-a)/2) ≤ -(2*a-a^2) := by
      nlinarith only [ha',sq_nonneg a]
    have h₁ : 2*(1-3*a/2)^2-2*(1-3*a/2) ≤ -(2*a-a^2) := by
      nlinarith only [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 2-7*a by linarith)]
    nlinarith only [quadPeak 2 (-2) (-(2*a-a^2)) t ((1-a)/2) (1-3*a/2)
      (by norm_num) ht₀ ht' (by linarith only [h₀]) (by linarith only [h₁])]
  have E₁ : t^2-4*s*t ≤ b^2/3-2*s*b-s^2 := by
    dsimp [s,b]
    nlinarith only [Eend,sq_nonneg (2*t+a-1)]
  have E := quadPeak 1 (-4*s) (b^2/3-2*s*b-s^2) h x₀ t
    (by norm_num) hx₀ hht (by nlinarith only [E₀]) (by nlinarith only [E₁])
  nlinarith only [E,HU']

end Affine013


namespace Affine013

private theorem sumNonneg (f : Fin 3 → ℝ) (hf : ∀ i,0≤f i) : 0 ≤ ∑ i,f i :=
  Finset.sum_nonneg fun i _ => hf i

private theorem eachLeSum (f : Fin 3 → ℝ) (hf : ∀ i,0≤f i) (i : Fin 3) : f i≤∑ j,f j := by
  rw [threeSum f i]
  linarith [hf (i+1),hf (i+2)]

private theorem sumSqUpper (f : Fin 3 → ℝ) (hf : ∀ i,0≤f i) :
    (∑ i,(f i)^2)≤(∑ i,f i)^2 := by
  simp only [Fin.sum_univ_three]
  nlinarith only [mul_nonneg (hf 0) (hf 1),mul_nonneg (hf 1) (hf 2),mul_nonneg (hf 2) (hf 0)]

private theorem pospartSplit (x : ℝ) :
    x=pp x-pp (-x) ∧ pp x*pp (-x)=0 := by
  by_cases h : 0 ≤ x
  · rw [pp_of_nonneg h,pp_of_nonpos (by linarith : -x≤0)]
    simp
  · rw [pp_of_nonpos (le_of_not_ge h),pp_of_nonneg (by linarith : 0≤-x)]
    simp

private theorem existsZeroDisjoint (u w : Fin 3 → ℝ) (hw : ∀ i,0≤w i)
    (hUW : ∀ i,u i*w i=0) (hSum : (∑ i,u i)=(∑ i,w i)) : ∃ i,w i=0 := by
  by_contra! hh
  have h0 (i : Fin 3) : u i=0 := (mul_eq_zero.mp (hUW i)).resolve_right (hh i)
  have hw0 : 0 < w 0 := lt_of_le_of_ne (hw 0) (Ne.symm (hh 0))
  simp only [h0,Finset.sum_const_zero] at hSum
  linarith [eachLeSum w hw 0]

private theorem gainDebit (u w : Fin 3 → ℝ) (a r ρ t : ℝ)
    (ha : 0 ≤ a) (hata : a ≤ t) (hρr : 2*ρ ≤ 2*r) (hr : 2*r ≤ 5*a^2)
    (hu : ∀ i,0≤u i) (hw : ∀ i,0≤w i) (hUZ : ∀ i,u i*w i = 0)
    (hSum : (∑ i,u i)=(∑ i,w i))
    (hρ : 6*ρ ≤ (∑ i,(u i)^2)+(∑ i,(w i)^2)) :
    2*ρ ≤ ∑ i,deficitGain (t+a) (w i) := by
  have Hmono : (∑ i,deficitGain (2*a) (w i))≤∑ i,deficitGain (t+a) (w i) :=
    Finset.sum_le_sum fun i _ => gainSlopeMono (by linarith)
  suffices hGoal : 2*ρ ≤ ∑ i,deficitGain (2*a) (w i) from hGoal.trans Hmono
  have hGU := sumSqUpper u hu
  rw [hSum] at hGU
  obtain ⟨j,hj⟩ := existsZeroDisjoint u w hw hUZ hSum
  have hGW : (∑ i,w i)^2≤2*(∑ i,(w i)^2) := by
    rw [threeSum w j,threeSum (fun i => (w i)^2) j]
    simp only [hj]
    nlinarith only [sq_nonneg (w (j+1)-w (j+2))]
  by_cases hbounded : ∀ i,w i≤2*a
  · have H (i : Fin 3) : deficitGain (2*a) (w i)=(w i)^2 := by
      unfold deficitGain
      rw [pp_of_nonpos (sub_nonpos.mpr (hbounded i))]
      ring
    simp_rw [H]
    linarith
  push_neg at hbounded
  obtain ⟨i,hi⟩ := hbounded
  by_cases hh : 5*a^2≤∑ k,deficitGain (2*a) (w k)
  · exact hρr.trans (hr.trans hh)
  let g : Fin 3 → ℝ := fun k => deficitGain (2*a) (w k)
  have hG0 (k : Fin 3) : 0 ≤ g k := gainNonneg (by linarith) (hw k)
  have hiG : g i=4*a*w i-4*a^2 := by
    unfold g deficitGain
    rw [pp_of_nonneg (sub_nonneg.mpr hi.le)]
    ring
  have ha' : 0 < a := by
    by_contra hn
    have h0 : a=0 := le_antisymm (le_of_not_gt hn) ha
    have H : 0≤∑ k,deficitGain (2*a) (w k) := sumNonneg g hG0
    exact hh (by simpa [h0] using H)
  have hiBound : w i ≤ 9*a/4 := by
    by_contra! hx
    have H := mul_pos (show 0 < 4*a by positivity) (show 0 < w i-9*a/4 by linarith)
    have HI := eachLeSum g hG0 i
    change ¬ 5*a^2≤∑ k,g k at hh
    nlinarith only [hiG,H,HI,lt_of_not_ge hh]
  have hOther (k : Fin 3) (hk : k≠i) : w k≤a := by
    by_contra! hka
    have Hl : 4*a^2 ≤ g i := by
      have H := gainMassMono (show 0 ≤ 2*a by linarith) (show 0 ≤ 2*a by linarith) hi.le
      have HH : deficitGain (2*a) (2*a)=4*a^2 := by
        simp [deficitGain,pp]
        ring
      simpa only [HH] using H
    have Hr : a^2 ≤ g k := by
      have H := gainMassMono (show 0 ≤ 2*a by linarith) ha hka.le
      have HH : deficitGain (2*a) a=a^2 := by
        unfold deficitGain
        rw [pp_of_nonpos (show a-2*a≤0 by linarith)]
        ring
      simpa only [HH] using H
    have HH : g i+g k ≤ ∑ k,g k := by
      rcases threeCases i k with h0|h1|h2
      · exact (hk h0).elim
      · subst k
        rw [threeSum g i]
        linarith [hG0 (i+2)]
      · subst k
        rw [threeSum g i]
        linarith [hG0 (i+1)]
    change ¬ 5*a^2≤∑ k,g k at hh
    linarith
  have hjNe : j≠i := by
    intro e
    subst j
    linarith
  have hdebit :
      (∑ k,(w k)^2)-(w i-2*a)^2 ≥
      ((∑ k,(u k)^2)+(∑ k,(w k)^2))/3 := by
    suffices haux : ∀ j' : Fin 3, j'≠i → w j'=0 →
        (∑ k,(w k)^2)-(w i-2*a)^2 ≥
        ((∑ k,(u k)^2)+(∑ k,(w k)^2))/3 by
      exact haux j hjNe hj
    intro j' hj' hZero
    rcases threeCases i j' with h0|h1|h2
    · exact (hj' h0).elim
    · subst j'
      have Hcond : i+2≠i := neStep20 i
      have H1 : a ≤ w i-w (i+2) := by linarith [hOther (i+2) Hcond]
      have H2 := ppSquare ha H1
      have H3 := ppSquare (show 0 ≤ w i-2*a by linarith)
        (show w i-2*a≤a/4 by linarith)
      have H4 := sq_nonneg a
      rw [threeSum w i] at hGU
      rw [threeSum (fun k => (w k)^2) i]
      simp only [hZero] at hGU ⊢
      nlinarith only [H2,H3,H4,hGU]
    · subst j'
      have Hcond : i+1≠i := neStep10 i
      have H1 : a ≤ w i-w (i+1) := by linarith [hOther (i+1) Hcond]
      have H2 := ppSquare ha H1
      have H3 := ppSquare (show 0 ≤ w i-2*a by linarith)
        (show w i-2*a≤a/4 by linarith)
      have H4 := sq_nonneg a
      rw [threeSum w i] at hGU
      rw [threeSum (fun k => (w k)^2) i]
      simp only [hZero] at hGU ⊢
      nlinarith only [H2,H3,H4,hGU]
  have hEq : (∑ k,deficitGain (2*a) (w k))=(∑ k,(w k)^2)-(w i-2*a)^2 := by
    rw [threeSum (fun k=>deficitGain (2*a) (w k)) i,threeSum (fun k=>(w k)^2) i]
    unfold deficitGain
    have HH1 : w (i+1)-2*a≤0 := by linarith [hOther (i+1) (neStep10 i)]
    have HH2 : w (i+2)-2*a≤0 := by linarith [hOther (i+2) (neStep20 i)]
    rw [pp_of_nonneg (sub_nonneg.mpr hi.le),pp_of_nonpos HH1,pp_of_nonpos HH2]
    ring
  rw [hEq]
  linarith

private theorem rhoNorm (X Y : Fin 3 → ℝ) (q : ℝ)
    (hX : (∑ i,X i)=1) (hY : (∑ i,Y i)=q) :
    6*((∑ i,X i*Y i)-q/3) ≤
      ∑ i,(X i+Y i-X (i+1)-q/3)^2 := by
  simp only [Fin.sum_univ_three] at hX hY ⊢
  change 6*(X 0*Y 0+X 1*Y 1+X 2*Y 2-q/3) ≤
    (X 0+Y 0-X 1-q/3)^2+(X 1+Y 1-X 2-q/3)^2+(X 2+Y 2-X 0-q/3)^2
  have Hx : X 2=1-X 0-X 1 := by linarith
  have Hy : Y 2=q-Y 0-Y 1 := by linarith
  rw [Hx,Hy]
  have H0 := sq_nonneg (X 0+Y 0-X 1-q/3-3*(X 0-1/3))
  have H1 := sq_nonneg (X 1+Y 1-(1-X 0-X 1)-q/3-3*(X 1-1/3))
  have H2 := sq_nonneg ((1-X 0-X 1)+(q-Y 0-Y 1)-X 0-q/3-3*((1-X 0-X 1)-1/3))
  nlinarith only [H0,H1,H2]

end Affine013


namespace Affine013

private def bQ (X Y : Fin 3 → ℝ) (i : Fin 3) : ℝ := X i+Y i
private def bD (X Y : Fin 3 → ℝ) (i : Fin 3) : ℝ := bQ X Y i-X (i+1)
private def bL (X Y : Fin 3 → ℝ) (i : Fin 3) : ℝ := bQ X Y i+X (i+1)
private def bC (X Y : Fin 3 → ℝ) (t : ℝ) : ℝ := ∑ i,triangleBound (bQ X Y i) (X (i+1)) t
private def bN (X Y : Fin 3 → ℝ) : ℝ := totalOverlap (bQ X Y) X
private def bRho (X Y : Fin 3 → ℝ) (q : ℝ) : ℝ := (∑ i,X i*Y i)-q/3
private def bR (q : ℝ) : ℝ := q/3-q^2/2
private def bClamp (X Y : Fin 3 → ℝ) (q : ℝ) : ℝ := min (bR q) (pp (bRho X Y q))

private theorem sumBD (X Y : Fin 3 → ℝ) (q : ℝ) (hY : (∑ i,Y i)=q) :
    (∑ i,bD X Y i)=q := by
  simp only [bD,bQ,Finset.sum_sub_distrib,Finset.sum_add_distrib,rotateSum,hY]
  ring

private theorem sumBL (X Y : Fin 3 → ℝ) (q : ℝ) (hX : (∑ i,X i)=1) (hY : (∑ i,Y i)=q) :
    (∑ i,bL X Y i)=2+q := by
  simp only [bL,bQ,Finset.sum_add_distrib,rotateSum,hX,hY]
  ring

private theorem pc_factors (X Y : Fin 3 → ℝ) (q : ℝ) :
    (∀ i, 0 ≤ X i) → (∀ i,0≤Y i) →
    (∑ i,X i)=1 → (∑ i,Y i)=q →
    ∀ i, bN X Y ≤ 3*(bL X Y i)/2+q := by
  intro hX hY hXs hYs i
  unfold bN totalOverlap
  rw [threeSum (overlap (bQ X Y) X) i]
  have h0 : overlap (bQ X Y) X i ≤ bL X Y i/2 := by
    have A : overlap (bQ X Y) X i ≤ bQ X Y i := min_le_left _ _
    have B : overlap (bQ X Y) X i ≤ X (i+1) := min_le_right _ _
    dsimp [bL]
    linarith
  have h1 : overlap (bQ X Y) X (i+1) ≤ bQ X Y (i+1) := min_le_left _ _
  have h2 : overlap (bQ X Y) X (i+2) ≤ X i := by
    simpa only [overlap,step21] using (min_le_right (bQ X Y (i+2)) (X (i+2+1)))
  have H := eachLeSum Y hY (i+1)
  rw [hYs] at H
  dsimp [bL,bQ] at *
  linarith [hY i]

private theorem easyBias (support : TriSupport) (X Y : Fin 3 → ℝ) (q t : ℝ)
    (hX : ∀ i,0≤X i) (hY : ∀ i,0≤Y i) (ht : 0≤t) (htM : t≤1+q)
    (hN : bN X Y≤(2*(1+q)-t)/3) :
    bC X Y t ≤ phi (1+q) t := by
  have HQ (i : Fin 3) : 0 ≤ bQ X Y i := add_nonneg (hX i) (hY i)
  have hC := threshold_le support (bQ X Y) X (overlap (bQ X Y) X) (bN X Y) t HQ hX ht
    (fun i => ⟨overlap_nonneg (bQ X Y) X HQ hX i,le_rfl⟩) le_rfl
  rw [thresholdCost_overlap,add_zero] at hC
  have H := mul_le_mul_of_nonneg_right hN ht
  unfold bC phi
  rw [max_eq_left (sub_nonneg.mpr htM)]
  nlinarith only [hC,H]

private theorem bias_debits (X Y : Fin 3 → ℝ) (q : ℝ)
    (hX : (∑ i,X i)=1) (hY : (∑ i,Y i)=q) (hr : 0≤bR q):
    let a := q/3
    let d := bD X Y
    let u := fun i => pp (d i-a)
    let w := fun i => pp (a-d i)
    (∀ i,u i*w i=0) ∧ (∑ i,u i)=(∑ i,w i) ∧
      6*bClamp X Y q ≤ (∑ i,(u i)^2)+(∑ i,(w i)^2) := by
  let a := q/3
  let d := bD X Y
  let u := fun i => pp (d i-a)
  let w := fun i => pp (a-d i)
  change (∀ i,u i*w i=0) ∧ (∑ i,u i)=(∑ i,w i) ∧
      6*bClamp X Y q ≤ (∑ i,(u i)^2)+(∑ i,(w i)^2)
  have HD (i : Fin 3) : d i-a=u i-w i := by
    simpa [u,w,show -(d i-a)=a-d i by ring] using (pospartSplit (d i-a)).1
  have hZ (i : Fin 3) : u i*w i=0 := by
    simpa [u,w,show -(d i-a)=a-d i by ring] using (pospartSplit (d i-a)).2
  have hs := sumBD X Y q hY
  have hs' : (∑ i,d i)=q := hs
  have hSum : (∑ i,u i)=(∑ i,w i) := by
    simp only [Fin.sum_univ_three] at hs' ⊢
    dsimp [a] at *
    linarith [HD 0,HD 1,HD 2]
  refine ⟨hZ,hSum,?_⟩
  have HR := rhoNorm X Y q hX hY
  change 6*bRho X Y q≤∑ i,(d i-a)^2 at HR
  have HF (i : Fin 3) : (d i-a)^2=(u i)^2+(w i)^2 := by
    rw [HD i]
    nlinarith only [hZ i]
  simp_rw [HF,Finset.sum_add_distrib] at HR
  by_cases hp : 0≤bRho X Y q
  · have H : bClamp X Y q≤bRho X Y q := by
      dsimp [bClamp]
      rw [pp_of_nonneg hp]
      exact min_le_right _ _
    linarith
  · have hC : bClamp X Y q=0 := by unfold bClamp; rw [pp_of_nonpos (le_of_not_ge hp),min_eq_right hr]
    rw [hC,mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
      (Finset.sum_nonneg fun i _ => sq_nonneg (w i))

private theorem highLargeT (support : TriSupport) (X Y : Fin 3 → ℝ) (q t : ℝ)
    (hX : ∀ i,0≤X i) (hY : ∀ i,0≤Y i) (hXs : (∑ i,X i)=1)
    (hYs : (∑ i,Y i)=q) (hq : 11/25≤q) (hq' : q≤5/8)
    (hta : q/3≤t) (ht' : 2*t+q≤2) :
    bC X Y t ≤ phi (1+q) t+(bR q-bClamp X Y q)/2 := by
  let a := q/3
  let u := fun i => pp (bD X Y i-a)
  let w := fun i => pp (a-bD X Y i)
  let b := 2*t+a-1
  let B := (1+q/2)*t-3*t^2/4-q^2/12
  have ha : 1/7≤a := by dsimp [a]; linarith
  have ha' : a≤5/24 := by dsimp [a]; linarith
  have ha0 : 0≤a := by linarith
  have ht : 0≤t := by linarith
  have hta' : t≤1-3*a/2 := by dsimp [a]; linarith
  have htM : t≤1+q := by linarith
  have hr : 0≤bR q := by
    unfold bR
    nlinarith only [mul_nonneg (show 0≤q by linarith) (show 0≤2-3*q by linarith)]
  have hclip : bClamp X Y q≤bR q := min_le_left _ _
  by_cases hE : bN X Y≤(2*(1+q)-t)/3
  · linarith [easyBias support X Y q t hX hY ht htM hE]
  have hL (i : Fin 3) : (4-6*a-2*t)/9≤bL X Y i := by
    have H := pc_factors X Y q hX hY hXs hYs i
    have H' := lt_of_not_ge hE
    dsimp [a]
    linarith
  have hsD := sumBD X Y q hYs
  have hsL := sumBL X Y q hXs hYs
  have hUD (i : Fin 3) : 1-2*bL X Y i ≤ bD X Y (i+2) := by
    have HX := hXs
    rw [threeSum X i] at HX
    unfold bD bL bQ
    rw [step21]
    linarith [hX (i+1),hY i,hY (i+2)]
  have hComp (i : Fin 3) : (pp (t-bL X Y i))^2-deficitGain (t-a) (u (i+2))≤(pp b)^2/3 :=
    clipUnderflow a t (bL X Y i) (u (i+2)) ha ha' hta hta'
      (by unfold bL bQ; exact add_nonneg (add_nonneg (hX i) (hY i)) (hX (i+1)))
      (hL i) (pp0 _) (pp_mono (by linarith [hUD i]))
  obtain ⟨i,hi⟩ : ∃ i,t≤bL X Y i := by
    by_contra! hn
    rw [Fin.sum_univ_three] at hsL
    linarith [hn 0,hn 1,hn 2]
  have hComp0 : (pp (t-bL X Y i))^2-deficitGain (t-a) (u (i+2))≤0 := by
    rw [pp_of_nonpos (sub_nonpos.mpr hi)]
    have H : 0≤deficitGain (t-a) (u (i+2)) := gainNonneg (sub_nonneg.mpr hta) (pp0 _)
    nlinarith only [H]
  have hPen : (∑ i,(pp (t-bL X Y i))^2) - (∑ i,deficitGain (t-a) (u i)) ≤
      2*(pp b)^2/3 := by
    rw [threeSum (fun i=>(pp (t-bL X Y i))^2) i,
      threeSum (fun i=>deficitGain (t-a) (u i)) i]
    have H1 := hComp (i+1)
    have H2 := hComp (i+2)
    rw [step12] at H1
    rw [step22] at H2
    linarith
  obtain ⟨hzero,hTotal,hDebit⟩ := bias_debits X Y q hXs hYs hr
  have hG : 2*bClamp X Y q ≤ ∑ i,deficitGain (t+a) (w i) :=
    gainDebit u w a (bR q) (bClamp X Y q) t ha0 hta (by linarith)
      (by unfold bR; dsimp [a]; nlinarith only
          [mul_nonneg (show 0≤q by linarith) (show 0≤14*q-6 by linarith)])
      (fun i => pp0 _) (fun i => pp0 _) hzero hTotal hDebit
  have hExpand (i : Fin 3) :
    4*triangleBound (bQ X Y i) (X (i+1)) t =
    2*(bL X Y i)*t-t^2-a^2-2*a*(bD X Y i-a)-deficitGain (t+a) (w i)
      -deficitGain (t-a) (u i)+(pp (t-bL X Y i))^2 := by
    rw [triangle_expand]
    have HH := highBiasIdentity (bD X Y i) a t ha0 hta
    dsimp [bD,bL,w,u] at HH ⊢
    rw [show X (i+1)-bQ X Y i-t= -(bQ X Y i-X (i+1))-t by ring,
      show t-bQ X Y i-X (i+1)=t-(bQ X Y i+X (i+1)) by ring]
    linarith
  have hC : 4*bC X Y t =
      4*B-(∑ i,deficitGain (t+a) (w i))-(∑ i,deficitGain (t-a) (u i))+
        (∑ i,(pp (t-bL X Y i))^2) := by
    unfold bC
    rw [Finset.mul_sum]
    simp_rw [hExpand]
    simp only [Fin.sum_univ_three] at hsD hsL ⊢
    dsimp [B,a] at *
    linear_combination (2*t)*hsL - (2*(q/3))*hsD
  let δ := t-(2-q)/5
  have hAbs : 2*(pp b)^2/3≤(5/3)*δ^2 := by
    by_cases hb : b≤0
    · rw [pp_of_nonpos hb]
      nlinarith only [sq_nonneg δ]
    · have hb1 := le_of_not_ge hb
      rw [pp_of_nonneg hb1]
      have HB : 33*b≤50*δ := by
        dsimp [b,δ,a] at *
        linarith
      nlinarith only [ppSquare (show 0≤33*b by linarith) HB,sq_nonneg δ]
  have hExtra : 0≤14*q-11*q^2-4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq'),hq,hq']
  have hGap : 4*(phi (1+q) t+bR q/2-B)=(5/3)*δ^2+(14*q-11*q^2-4)/15 := by
    unfold phi bR
    rw [max_eq_left (sub_nonneg.mpr htM)]
    dsimp [B,δ]
    ring
  linarith

end Affine013


namespace Affine013

private theorem leFromSq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2≤y^2) : x≤y := by
  by_contra! hh
  have H := mul_pos (sub_pos.mpr hh) (show 0<x+y by linarith)
  nlinarith only [h,H]

private theorem triangleSmallFormula (x y t : ℝ) (ht : 0≤t) (hL : t≤x+y) :
    triangleBound x y t = min x y*t-(pp (t-|x-y|))^2/4 := by
  have H := triangle_expand x y t
  rw [pp_of_nonpos (show t-x-y≤0 by linarith)] at H
  by_cases hxy : y≤x
  · rw [min_eq_right hxy,abs_of_nonneg (sub_nonneg.mpr hxy)]
    rw [pp_of_nonpos (show y-x-t≤0 by linarith)] at H
    have Hsq := posneg_sq (x-y-t)
    rw [show -(x-y-t)=t-(x-y) by ring] at Hsq
    nlinarith only [H,Hsq]
  · have hxy' := le_of_not_ge hxy
    rw [min_eq_left hxy',abs_of_nonpos (sub_nonpos.mpr hxy')]
    rw [pp_of_nonpos (show x-y-t≤0 by linarith)] at H
    have Hsq := posneg_sq (y-x-t)
    rw [show -(y-x-t)=t- -(x-y) by ring] at Hsq
    nlinarith only [H,Hsq]

private theorem triangleCellDeficit (x y t : ℝ) (ht : 0≤t) (hL : t≤x+y)
    (hd : |x-y|≤t) :
    y*t-triangleBound x y t=(t-(x-y))^2/4 := by
  have H := triangle_expand x y t
  have hP : x-y≤t := (abs_le.mp hd).2
  have hN : -t≤x-y := (abs_le.mp hd).1
  rw [pp_of_nonpos (show x-y-t≤0 by linarith),pp_of_nonpos (show y-x-t≤0 by linarith),
    pp_of_nonpos (show t-x-y≤0 by linarith)] at H
  nlinarith only [H]

private theorem sqrtLoss (x y h ρ : ℝ) (hh : 0≤h) (hx : h≤x) (hy : h≤y)
    (hρ : 0≤ρ) (hS : 2*ρ≤x^2+y^2) :
    (pp (Real.sqrt ρ-h))^2/2≤((x-h)^2+(y-h)^2)/4 := by
  let k := Real.sqrt (((x-h)^2+(y-h)^2)/2)
  have hk : 0≤k := Real.sqrt_nonneg _
  have hk2 : k^2=((x-h)^2+(y-h)^2)/2 := by dsimp [k]; exact Real.sq_sqrt (by positivity)
  have HS : (x-h)+(y-h)≤2*k := by
    apply leFromSq (by linarith) (by linarith)
    nlinarith only [hk2,sq_nonneg (x-y)]
  have Hm := mul_le_mul_of_nonneg_left HS hh
  have hRoot : Real.sqrt ρ≤k+h := by
    apply leFromSq (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [Real.sq_sqrt hρ,hk2,hS,Hm]
  have Hpp : pp (Real.sqrt ρ-h)≤k := max_le (by linarith) hk
  nlinarith only [hk2,ppSquare (pp0 _) Hpp]

private theorem sqrtPay (h r ρ : ℝ) (hh : 0≤h) (hρ : 0≤ρ) (hR : ρ≤r) :
    (pp (Real.sqrt r-h))^2/2 ≤ (pp (Real.sqrt ρ-h))^2/2+(r-ρ)/2 := by
  have Hr : 0≤r := hρ.trans hR
  have H := gainMassMono hh (Real.sqrt_nonneg ρ) (Real.sqrt_le_sqrt hR)
  unfold deficitGain at H
  rw [Real.sq_sqrt hρ,Real.sq_sqrt Hr] at H
  linarith

private theorem cutoffSquare (b t a : ℝ) (hb : 0≤b) (ht : 0≤t) (ha : 0≤a) (ha' : a≤1) :
    a*(pp (t-b))^2-(pp (a*t-b))^2≤a*(1-a)*t^2 := by
  have ha0 : a*t≤t := by nlinarith only [mul_nonneg ht (show 0≤1-a by linarith)]
  by_cases htt : t≤b
  · rw [pp_of_nonpos (sub_nonpos.mpr htt),pp_of_nonpos (sub_nonpos.mpr (ha0.trans htt))]
    simpa using mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg t)
  have hbt : b≤t := le_of_not_ge htt
  rw [pp_of_nonneg (sub_nonneg.mpr hbt)]
  by_cases hcut : a*t≤b
  · rw [pp_of_nonpos (sub_nonpos.mpr hcut)]
    have H : (t-b)^2≤(t-a*t)^2 :=
      ppSquare (sub_nonneg.mpr hbt) (sub_le_sub_left hcut t)
    have H' := mul_le_mul_of_nonneg_left H ha
    have HH := mul_nonneg (mul_nonneg ha (show 0≤1-a by linarith))
      (mul_nonneg (mul_nonneg ha ht) ht)
    nlinarith only [H',HH]
  · rw [pp_of_nonneg (sub_nonneg.mpr (le_of_not_ge hcut))]
    nlinarith only [mul_nonneg (show 0≤1-a by linarith) (sq_nonneg b)]

private theorem rotateClose {f : Fin 3→ℝ} {t : ℝ} (h : ∃ i j : Fin 3,i≠j ∧ f i≤t ∧ f j≤t) :
    ∃ i : Fin 3,f i≤t ∧ f (i+1)≤t := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  rcases threeCases i j with h0|h1|h2
  · exact (hij h0.symm).elim
  · exact ⟨i,hi,h1 ▸ hj⟩
  · refine ⟨j,hj,?_⟩
    simpa [h2,step21] using hi

private theorem closeSmallT (support : TriSupport) (X Y : Fin 3→ℝ) (q t : ℝ)
    (hX : ∀ i,0≤X i) (hY : ∀ i,0≤Y i)
    (hXs : (∑ i,X i)=1) (hYs : (∑ i,Y i)=q)
    (hq : 11/25≤q) (hq' : q≤5/8) (ht : 0≤t) (ht' : t≤q/3)
    (hLi : ∀ i,t≤bL X Y i) (hiClose : ∃ i, |bD X Y i|≤t ∧ |bD X Y (i+1)|≤t) :
    bC X Y t≤phi (1+q) t+(bR q-bClamp X Y q)/2 := by
  obtain ⟨i,hi,hj⟩ := hiClose
  let a := q/3
  let d := bD X Y
  let u := fun i => pp (d i-a)
  let w := fun i => pp (a-d i)
  let h := a-t
  let r := bR q
  let ρ := bClamp X Y q
  have hr : 0≤r := by
    dsimp [r,bR]
    nlinarith only [mul_nonneg (show 0≤q by linarith) (show 0≤2-3*q by linarith)]
  have hρ : 0≤ρ := le_min hr (pp0 _)
  have hρr : ρ≤r := min_le_left _ _
  have hh : 0≤h := sub_nonneg.mpr ht'
  have htM : t≤1+q := by linarith
  have hs := sumBD X Y q hYs
  rw [threeSum (bD X Y) i] at hs
  have hi₀ : d i≤t := (abs_le.mp hi).2
  have hj₀ : d (i+1)≤t := (abs_le.mp hj).2
  have hwI : h≤w i := (show h≤a-d i by dsimp [h]; linarith).trans (le_max_left _ _)
  have hwJ : h≤w (i+1) := (show h≤a-d (i+1) by dsimp [h]; linarith).trans (le_max_left _ _)
  have hwK : w (i+2)=0 := by
    unfold w
    apply pp_of_nonpos
    change q/3-bD X Y (i+2)≤0
    change bD X Y i≤t at hi₀
    change bD X Y (i+1)≤t at hj₀
    linarith
  obtain ⟨huv,hSum,hdebit⟩ := bias_debits X Y q hXs hYs hr
  have huS : (∑ i,(u i)^2)≤(∑ i,w i)^2 := by
    have H := sumSqUpper u fun _ => pp0 _
    rwa [hSum] at H
  have hWS : 2*ρ≤(w i)^2+(w (i+1))^2 := by
    rw [threeSum w i] at huS
    rw [threeSum (fun i=>(w i)^2) i] at hdebit
    simp only [hwK] at huS hdebit
    nlinarith only [huS,hdebit,sq_nonneg (w i-w (i+1))]
  have hCpoint (j : Fin 3) : triangleBound (bQ X Y j) (X (j+1)) t≤X (j+1)*t := by
    have H := support (bQ X Y j) (X (j+1)) t (X (j+1))
      (add_nonneg (hX j) (hY j)) (hX (j+1)) ht (hX (j+1))
    simpa only [sub_self,max_self,mul_zero,add_zero] using H
  have hC0 : bC X Y t≤t := by
    have H := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hCpoint j)
    rwa [← Finset.sum_mul,rotateSum,hXs,one_mul] at H
  have Hdi : X (i+1)*t-triangleBound (bQ X Y i) (X (i+1)) t=(w i-h)^2/4 := by
    have H := triangleCellDeficit (bQ X Y i) (X (i+1)) t ht (hLi i) hi
    have HR : w i-h = t-d i := by
      dsimp [w,h]
      rw [pp_of_nonneg (by linarith : 0≤a-d i)]
      ring
    rw [HR]
    exact H
  have Hdj : X (i+1+1)*t-triangleBound (bQ X Y (i+1)) (X (i+1+1)) t=(w (i+1)-h)^2/4 := by
    have H := triangleCellDeficit (bQ X Y (i+1)) (X (i+1+1)) t ht (hLi (i+1)) hj
    have HR : w (i+1)-h = t-d (i+1) := by
      dsimp [w,h]
      rw [pp_of_nonneg (by linarith : 0≤a-d (i+1))]
      ring
    rw [HR]
    exact H
  have hLoss : ((w i-h)^2+(w (i+1)-h)^2)/4≤t-bC X Y t := by
    have H := hCpoint (i+2)
    have Hx := hXs
    rw [threeSum X i] at Hx
    unfold bC
    rw [threeSum (fun j=>triangleBound (bQ X Y j) (X (j+1)) t) i]
    rw [step11] at Hdj ⊢
    rw [step21] at H ⊢
    nlinarith only [Hdi,Hdj,H,show (X i+X (i+1)+X (i+2))*t=t by rw [Hx,one_mul]]
  have hLpay := sqrtLoss (w i) (w (i+1)) h ρ hh hwI hwJ hρ hWS
  have hRpay := sqrtPay h r ρ hh hρ hρr
  by_cases hGood : t≤phi (1+q) t
  · linarith
  have hphi : phi (1+q) t=(2*(1+q)*t-t^2)/3 := by
    unfold phi
    rw [max_eq_left (sub_nonneg.mpr htM)]
    ring
  have htpos : 0<t := by
    by_contra! hn
    have H : t=0 := le_antisymm hn ht
    rw [hphi,H] at hGood
    norm_num at hGood
  let e := 1/2-2*a
  let z := t+(1-6*a)/2
  have he : 0≤e := by dsimp [e,a]; linarith
  have heSq : e^2≤r := by
    dsimp [e,r,bR,a]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq'),hq,hq']
  have hRoot : e≤Real.sqrt r := leFromSq he (Real.sqrt_nonneg _) (by simpa only [Real.sq_sqrt hr] using heSq)
  have hz : 0≤z := by
    by_contra! hz'
    have H := mul_neg_of_pos_of_neg htpos (show t+1-6*a<0 by dsimp [z] at hz'; linarith)
    have HH : t-phi (1+q) t = t*(t+1-6*a)/3 := by rw [hphi]; dsimp [a]; ring
    linarith [lt_of_not_ge hGood]
  have hzLe : z≤pp (Real.sqrt r-h) := by
    have H : z=e-h := by dsimp [z,h,e]; ring
    rw [H]
    exact (sub_le_sub_right hRoot _).trans (le_max_left _ _)
  have hzSq := ppSquare hz hzLe
  have hdelta : t-phi (1+q) t≤z^2/3 := by
    rw [hphi]
    dsimp [z,a]
    nlinarith only [sq_nonneg ((1-2*q)/2)]
  nlinarith only [hzSq,hdelta,hLpay,hRpay,hLoss,sq_nonneg z]

end Affine013


namespace Affine013

private def pairMedian (g : Fin 3→ℝ) : ℝ :=
  min (max (g 0) (g 1)) (min (max (g 1) (g 2)) (max (g 2) (g 0)))

private theorem median_le_pair (g : Fin 3→ℝ) (i j : Fin 3) (h : i≠j) :
    pairMedian g ≤ max (g i) (g j) := by
  have H01 : pairMedian g≤max (g 0) (g 1) := min_le_left _ _
  have H12 : pairMedian g≤max (g 1) (g 2) := (min_le_right _ _).trans (min_le_left _ _)
  have H20 : pairMedian g≤max (g 2) (g 0) := (min_le_right _ _).trans (min_le_right _ _)
  have H10 := (max_comm (g 0) (g 1)) ▸ H01
  have H21 := (max_comm (g 1) (g 2)) ▸ H12
  have H02 := (max_comm (g 2) (g 0)) ▸ H20
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact H01 | exact H12 | exact H20 |
      exact H10 | exact H21 | exact H02

private theorem some_pair_le_median (g : Fin 3→ℝ) :
    ∃ i j : Fin 3,i≠j ∧ g i≤pairMedian g ∧ g j≤pairMedian g := by
  unfold pairMedian
  by_cases H : max (g 0) (g 1)≤min (max (g 1) (g 2)) (max (g 2) (g 0))
  · rw [min_eq_left H]
    exact ⟨0,1,by decide,le_max_left _ _,le_max_right _ _⟩
  · rw [min_eq_right (le_of_not_ge H)]
    by_cases h : max (g 1) (g 2)≤max (g 2) (g 0)
    · rw [min_eq_left h]
      exact ⟨1,2,by decide,le_max_left _ _,le_max_right _ _⟩
    · rw [min_eq_right (le_of_not_ge h)]
      exact ⟨2,0,by decide,le_max_left _ _,le_max_right _ _⟩

private theorem oneActiveSquare (g : Fin 3→ℝ) (τ α : ℝ)
    (hg : ∀ i,0≤g i) (hτ : 0≤τ) (hmed : τ≤pairMedian g) (hα : 0≤α) (hα' : α≤1) :
    α*(∑ i,(pp (τ-g i))^2)-(∑ i,(pp (α*τ-g i))^2)≤α*(1-α)*τ^2 := by
  have hT : α*τ≤τ := by nlinarith only [mul_nonneg hτ (show 0≤1-α by linarith)]
  by_cases H : ∃ i,g i<τ
  · obtain ⟨i,hi⟩ := H
    have hO (j : Fin 3) (hij : i≠j) : τ≤g j := by
      by_contra! hJ
      have Hmax : max (g i) (g j)<τ := max_lt hi hJ
      linarith [hmed.trans (median_le_pair g i j hij)]
    have Hτ1 := hO (i+1) (Ne.symm (neStep10 i))
    have Hτ2 := hO (i+2) (Ne.symm (neStep20 i))
    rw [threeSum (fun k=>(pp (τ-g k))^2) i,threeSum (fun k=>(pp (α*τ-g k))^2) i]
    rw [pp_of_nonpos (sub_nonpos.mpr Hτ1),pp_of_nonpos (sub_nonpos.mpr Hτ2),
      pp_of_nonpos (sub_nonpos.mpr (hT.trans Hτ1)),pp_of_nonpos (sub_nonpos.mpr (hT.trans Hτ2))]
    nlinarith only [cutoffSquare (g i) τ α (hg i) hτ hα hα']
  · have h0 (i : Fin 3) : τ≤g i := le_of_not_gt fun h => H ⟨i,h⟩
    have ht1 (i : Fin 3) : pp (τ-g i)=0 := pp_of_nonpos (sub_nonpos.mpr (h0 i))
    have ht2 (i : Fin 3) : pp (α*τ-g i)=0 := pp_of_nonpos (sub_nonpos.mpr (hT.trans (h0 i)))
    simp only [ht1,ht2,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,mul_zero,sub_zero]
    exact mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hα')) (sq_nonneg τ)

private theorem bias_formula_small (X Y : Fin 3→ℝ) (t : ℝ) (ht : 0≤t)
    (hL : ∀ i,t≤bL X Y i) :
    bC X Y t = bN X Y*t - (∑ i,(pp (t-|bD X Y i|))^2)/4 := by
  have H (i : Fin 3) :
      triangleBound (bQ X Y i) (X (i+1)) t =
        overlap (bQ X Y) X i*t-(pp (t-|bD X Y i|))^2/4 :=
    triangleSmallFormula (bQ X Y i) (X (i+1)) t ht (hL i)
  unfold bC bN totalOverlap
  simp_rw [H,Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]

private theorem highSmallT (support : TriSupport) (X Y : Fin 3→ℝ) (q t : ℝ)
    (hX : ∀ i,0≤X i) (hY : ∀ i,0≤Y i)
    (hXs : (∑ i,X i)=1) (hYs : (∑ i,Y i)=q)
    (hq : 11/25≤q) (hq' : q≤5/8) (ht : 0≤t) (ht' : t≤q/3) :
    bC X Y t≤phi (1+q) t+(bR q-bClamp X Y q)/2 := by
  let a := q/3
  let g : Fin 3→ℝ := fun i => |bD X Y i|
  let τ := min a (pairMedian g)
  let E := (bR q-bClamp X Y q)/2
  change bC X Y t≤phi (1+q) t+E
  have hE : 0≤E := by dsimp [E]; linarith [show bClamp X Y q≤bR q from min_le_left _ _]
  have ha : 0≤a := by dsimp [a]; linarith
  have hτ : 0≤τ := by
    apply le_min ha
    unfold pairMedian
    positivity
  have hτa : τ≤a := min_le_left _ _
  have hτm : τ≤pairMedian g := min_le_right _ _
  by_cases hlSmall : ∃ i,bL X Y i≤(4-8*a)/9
  · obtain ⟨i,hi⟩ := hlSmall
    have hN : bN X Y≤(2*(1+q)-t)/3 := by
      have H := pc_factors X Y q hX hY hXs hYs i
      dsimp [a] at *
      linarith
    linarith [easyBias support X Y q t hX hY ht (by linarith) hN]
  have hLi (i : Fin 3) : a≤bL X Y i := by
    have H := lt_of_not_ge (show ¬ bL X Y i≤(4-8*a)/9 from fun h=> hlSmall ⟨i,h⟩)
    dsimp [a] at *
    linarith
  have afterCut (v : ℝ) (hv0 : 0≤v) (hva : v≤a) (hτv : τ≤v) :
      bC X Y v≤phi (1+q) v+E := by
    by_cases haM : a≤pairMedian g
    · have H : τ=a := min_eq_left haM
      have hv : v=a := le_antisymm hva (H ▸ hτv)
      exact highLargeT support X Y q v hX hY hXs hYs hq hq' hv.symm.le
        (by dsimp [a] at *; linarith)
    · have H : τ=pairMedian g := min_eq_right (le_of_not_ge haM)
      obtain ⟨i,j,hij,hi,hj⟩ := some_pair_le_median g
      have hPair := rotateClose (f:=g) (t:=v) ⟨i,j,hij,
        hi.trans (H ▸ hτv),hj.trans (H ▸ hτv)⟩
      exact closeSmallT support X Y q v hX hY hXs hYs hq hq' hv0 hva
        (fun i => hva.trans (hLi i)) hPair
  by_cases h₁ : τ≤t
  · exact afterCut t ht ht' h₁
  have hsmall : t<τ := lt_of_not_ge h₁
  have hτpos : 0<τ := ht.trans_lt hsmall
  let α := t/τ
  have hα : 0≤α := div_nonneg ht hτpos.le
  have hα' : α≤1 := (div_le_one hτpos).mpr hsmall.le
  have hατ : α*τ=t := div_mul_cancel₀ _ hτpos.ne'
  have hSquare := oneActiveSquare g τ α (fun _ => abs_nonneg _) hτ hτm hα hα'
  have hφ (v : ℝ) (hv : v≤a) : phi (1+q) v=(2*(1+q)*v-v^2)/3 := by
    unfold phi
    rw [max_eq_left (show 0≤1+q-v by dsimp [a] at hv; linarith)]
    ring
  have hI : bC X Y t-phi (1+q) t ≤ α*(bC X Y τ-phi (1+q) τ) := by
    rw [bias_formula_small X Y t ht (fun i => ht'.trans (hLi i)),
      bias_formula_small X Y τ hτ (fun i => hτa.trans (hLi i)),hφ t ht',hφ τ hτa]
    rw [← hατ]
    change (bN X Y*(α*τ)-(∑ i,(pp (α*τ-g i))^2)/4)-
        (2*(1+q)*(α*τ)-(α*τ)^2)/3 ≤
      α*(bN X Y*τ-(∑ i,(pp (τ-g i))^2)/4-(2*(1+q)*τ-τ^2)/3)
    nlinarith only [hSquare,mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hα')) (sq_nonneg τ)]
  have HT := afterCut τ hτ hτa le_rfl
  have HP := mul_le_mul_of_nonneg_left (show bC X Y τ-phi (1+q) τ≤E by linarith) hα
  have HE := mul_le_mul_of_nonneg_right hα' hE
  linarith

private theorem clamp_discount (r ρ : ℝ) (hr : 0≤r) :
  (r-min r (pp ρ))/2+min 0 ((ρ-r)/2)≤0 := by
  by_cases h : r≤ρ
  · rw [pp_of_nonneg (hr.trans h),min_eq_left h,min_eq_left (by linarith : 0≤(ρ-r)/2)]
    norm_num
  have H : ρ≤r := le_of_not_ge h
  rw [min_eq_right (by linarith : (ρ-r)/2≤0)]
  have HG : ρ≤min r (pp ρ) := le_min H (le_max_left _ _)
  linarith

theorem high_cap (support : TriSupport) : HighCap := by
  intro X Y q t hX hY hXs hYs hq hq' ht ht'
  have hr : 0≤bR q := by
    unfold bR
    nlinarith only [mul_nonneg (show 0≤q by linarith) (show 0≤2-3*q by linarith)]
  have hB : bC X Y t≤phi (1+q) t+(bR q-bClamp X Y q)/2 := by
    by_cases H : q/3≤t
    · exact highLargeT support X Y q t hX hY hXs hYs hq hq' H ht'
    · exact highSmallT support X Y q t hX hY hXs hYs hq hq' ht (le_of_not_ge H)
  have HC := clamp_discount (bR q) (bRho X Y q) hr
  have hForm : ((bRho X Y q-bR q)/2)=(∑ i,X i*Y i)/2+q^2/4-q/3 := by
    unfold bRho bR
    ring
  rw [hForm] at HC
  change (bR q-bClamp X Y q)/2+
    min 0 ((∑ i,X i*Y i)/2+q^2/4-q/3)≤0 at HC
  change bC X Y t+ min 0 ((∑ i,X i*Y i)/2+q^2/4-q/3)≤phi (1+q) t
  linarith

end Affine013

end
