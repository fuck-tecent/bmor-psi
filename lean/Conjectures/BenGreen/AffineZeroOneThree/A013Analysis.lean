import Conjectures.BenGreen.AffineZeroOneThree.A013Core
import Conjectures.BenGreen.AffineZeroOneThree.A013Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Set
import Mathlib.Tactic.ByContra

namespace Affine013.Cert
open Finset

structure Mix (ι : Type) where
  v : ι → Quote
  w : ι → ℝ
  nonneg : ∀ i, 0 ≤ w i

namespace Mix
variable {ι : Type} [Fintype ι] (C : Mix ι)

noncomputable def a (f : L) : ℝ := ∑ i, C.w i * (f (C.v i) : ℝ)
noncomputable def b (f : Q) : ℝ :=
  ∑ i, ∑ j, C.w i * C.w j * (f (C.v i) (C.v j) : ℝ) / 2

lemma nn (f : L) : 0 ≤ C.a f :=
  sum_nonneg fun i _ => mul_nonneg (C.nonneg i) (Nat.cast_nonneg _)

lemma ord {f g : L} (h : ∀ i, f (C.v i) ≤ g (C.v i)) : C.a f ≤ C.a g := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h i) (C.nonneg i)

lemma ordQ {f g : Q} (h : ∀ i j, f (C.v i) (C.v j) ≤ g (C.v i) (C.v j)) :
    C.b f ≤ C.b g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h i j) (mul_nonneg (C.nonneg i) (C.nonneg j)))
    (by norm_num)

lemma nonpos {f : Q} (h : ∀ i j, f (C.v i) (C.v j) ≤ 0) : C.b f ≤ 0 := by
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (C.nonneg i) (C.nonneg j))
      (by exact_mod_cast h i j)) (by norm_num)

lemma a_add (f g : L) : C.a (fun v => f v + g v) = C.a f + C.a g := by
  simp only [a, Nat.cast_add, mul_add, sum_add_distrib]

lemma a_mul (n : ℕ) (f : L) : C.a (fun v => n * f v) = (n : ℝ)*C.a f := by
  unfold a
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  ring

lemma a_sub {f g : L} (h : ∀ i, g (C.v i) ≤ f (C.v i)) :
    C.a (fun v => f v - g v) = C.a f - C.a g := by
  unfold a
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_sub (h i), mul_sub]

lemma pos_le (f g : L) :
    max (C.a f - C.a g) 0 ≤ C.a (fun v => f v - g v) := by
  apply max_le _ (C.nn _)
  rw [sub_le_iff_le_add, ← C.a_add]
  apply C.ord
  intro i
  omega

lemma a_T : C.a T = C.a S + C.a D := C.a_add S D

lemma a_P : C.a P = ∑ i : Fin 3, C.a (X i) := by
  rw [Fin.sum_univ_three]
  change C.a (fun v => X 0 v + X 1 v + X 2 v) = _
  rw [C.a_add, C.a_add]

lemma b_add (f g : Q) : C.b (f+g) = C.b f + C.b g := by
  simp only [b, Pi.add_apply, Int.cast_add, mul_add, add_div, sum_add_distrib]

lemma b_add3 (f : Fin 3 → Q) : C.b (add3 f) = ∑ i : Fin 3, C.b (f i) := by
  rw [add3, C.b_add, C.b_add, Fin.sum_univ_three]

lemma b_bill (n : ℤ) (f g : L) :
    C.b (bill n f g) = (n : ℝ)*C.a f*C.a g := by
  calc
    _ = (n : ℝ)/2 * (C.a f * C.a g + C.a g * C.a f) := by
      simp only [a, b, bill, sum_mul_sum]
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      ring
    _ = _ := by ring

lemma b_join3 (f : Fin 3 → Q) (i : Fin 3) : C.b (f i) ≤ C.b (join3 f) := by
  apply C.ordQ
  intro u v
  fin_cases i <;> simp [join3, joinQ]

lemma b_join4 (f : Bool → Bool → Q) (i j : Bool) :
    C.b (f i j) ≤ C.b (join4 f) := by
  apply C.ordQ
  intro u v
  cases i <;> cases j <;> simp [join4, joinQ]

lemma prod_le (f g u v : L) :
    max (C.a f-C.a u) 0 * max (C.a g-C.a v) 0 ≤
      C.a (fun z => f z-u z) * C.a (fun z => g z-v z) :=
  mul_le_mul (C.pos_le f u) (C.pos_le g v) (le_max_right _ _) (C.nn _)

end Mix

lemma tri_price {x z t u : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    triangleBound x z t ≤ u*z + max (x-u) 0 * max (t-u) 0 := by
  rw [tri_rotate]
  exact tri_support x t z u hx ht hz hu

lemma tri_price8 {x z t u : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    64 * triangleBound x z t ≤ 8*u*z + max (8*x-u) 0 * max (8*t-u) 0 := by
  have h := tri_price (x:=8*x) (z:=8*z) (t:=8*t)
    (by positivity) (by positivity) (by positivity) hu
  rw [tri_scale (by norm_num : (0 : ℝ) ≤ 8)] at h
  linarith

lemma tri_branch {x z t k h l c : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hk : 0 < k) (hl : h ≤ l) (hc : 0 ≤ c) (hck : c*k=24) :
    24*k*triangleBound x z t + 24*h*z ≤
      24*l*z + c*max (k*x+h-l) 0 * max (k*t+h-l) 0 := by
  have hw := tri_price (x:=k*x) (z:=k*z) (t:=k*t)
    (by positivity) (by positivity) (by positivity) (sub_nonneg.mpr hl)
  rw [tri_scale hk.le, show k*x-(l-h)=k*x+h-l by ring,
    show k*t-(l-h)=k*t+h-l by ring] at hw
  have he := mul_le_mul_of_nonneg_left hw hc
  rw [← mul_assoc, pow_two, ← mul_assoc, hck, mul_add,
      show c*((l-h)*(k*z))=24*(l-h)*z by rw [← hck]; ring] at he
  linarith

lemma tri_lin {x z t d c u r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hr : u ≤ r) (hc : r ≤ c+u) :
    192*triangleBound x z t + 24*c*min z d ≤
       24*r*z + 3*max (8*x-u) 0 * max (8*t-u) 0 + 24*(c+u-r)*d := by
  have v := tri_price8 hx hz ht hu
  have a := mul_le_mul_of_nonneg_left (min_le_left z d) (sub_nonneg.mpr hr)
  have b := mul_le_mul_of_nonneg_left (min_le_right z d) (sub_nonneg.mpr hc)
  nlinarith

lemma tri_attain {x z t : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    ∃ u : ℝ, 0 ≤ u ∧ triangleBound x z t = u*z + max (x-u) 0 * max (t-u) 0 := by
  by_cases h : x+z ≤ t
  · refine ⟨x,hx,?_⟩
    rw [tri_big_t hx hz h]; simp
  by_cases h' : z+t ≤ x
  · refine ⟨t,ht,?_⟩
    rw [tri_big_x ht hz h']; simp [mul_comm]
  by_cases h'' : x+t ≤ z
  · refine ⟨0, le_rfl,?_⟩
    rw [tri_big_y ht hx h'']; simp [max_eq_left hx, max_eq_left ht]
  refine ⟨(x+t-z)/2, by linarith, ?_⟩
  rw [tri_inner (x:=x) (y:=z) (t:=t) (by linarith) (by linarith) (by linarith),
      max_eq_left (by linarith : 0 ≤ x-(x+t-z)/2),
      max_eq_left (by linarith : 0 ≤ t-(x+t-z)/2)]
  ring

lemma tri_split {x u v s d : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 ≤ s) (hd : 0 ≤ d) :
    triangleBound x u s + triangleBound x v d ≤ triangleBound x (u+v) (s+d) := by
  obtain ⟨r,hr,h⟩ := tri_attain hx (add_nonneg hu hv) (add_nonneg hs hd)
  have he : max (s-r) 0 + max (d-r) 0 ≤ max (s+d-r) 0 := by
    simp only [max_def]; split_ifs <;> linarith
  rw [h]
  nlinarith [tri_price hx hu hs hr, tri_price hx hv hd hr,
    mul_le_mul_of_nonneg_left he (le_max_right (x-r) 0)]

lemma tri_min {x u s : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hs : 0 ≤ s) :
    triangleBound x u s ≤ x * min u s := by
  rcases le_total u s with h|h
  · rw [min_eq_left h]
    simpa [max_eq_left hx, max_eq_left hu] using tri_support x u s 0 hx hu hs le_rfl
  · rw [min_eq_right h]
    simpa [max_eq_left hx, max_eq_left hs] using tri_price hx hu hs (le_refl (0:ℝ))

noncomputable def selfTerm (x u v s d : ℝ) :=
  triangleBound x u s + triangleBound x v d

noncomputable def mixTerm (y u v s d : ℝ) :=
  triangleBound y u d + triangleBound y v s

noncomputable def cheap (u v s d : ℝ) := min u d + min v s

noncomputable def selfSum (X U V : Fin 3 → ℝ) (s d : ℝ) :=
  ∑ i, selfTerm (X i) (U i) (V i) s d

noncomputable def mixSum (Y U V : Fin 3 → ℝ) (s d : ℝ) :=
  ∑ i, mixTerm (Y i) (U i) (V i) s d

def ValidUV (X U V : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ U i) ∧ (∀ i, 0 ≤ V i) ∧ (∀ i, U i + V i = X (i+1))

def LinGoal (X : Fin 3 → ℝ) (p q s d : ℝ) (i : Fin 3) : Prop :=
  ∀ U V : Fin 3 → ℝ, ValidUV X U V →
  selfSum X U V s d + (3/8)*p*(cheap (U i) (V i) s d + X i/2 + q/4 - (p+2*(s+d))/3)
     ≤ (2*p-(s+d))*(s+d)/3

def Bound (X : Fin 3 → ℝ) (p q s d : ℝ) : Prop :=
  ∀ Y U V : Fin 3 → ℝ, (∀ i, 0 ≤ Y i) → (∑ i, Y i) = q → ValidUV X U V →
  ∀ E : ℝ,
  E ≤ selfSum X U V s d + mixSum Y U V s d - (2*(p+q)-(s+d))*(s+d)/3 →
  E ≤ selfSum X U V s d + mixSum Y U V s d - (2*(p+q)-(s+d))*(s+d)/3 +
        (∑ i, X i * Y i)/2 + q^2/4 - p*q/3 →
  E ≤ mixSum Y U V s d - 2*q*(s+d)/3 + (∑ i, X i * Y i)/2 + q^2/4 - p*q/3 →
  E ≤ 0

lemma bound_of_lin {X : Fin 3 → ℝ} {p q s d : ℝ} (hp : 0 < p) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hq : 8*q ≤ 3*p) (hl : ∀ i, LinGoal X p q s d i) :
    Bound X p q s d := by
  intro Y U V hy hsum huv E _ h₁ h₂
  have h₃ : (3/8)*p*mixSum Y U V s d +
      q*selfSum X U V s d +
      (3/8)*p*((∑ i, X i * Y i)/2 + q*q/4 - (p+2*(s+d))*q/3) ≤
      q*((2*p-(s+d))*(s+d)/3) := by
    have hlo (i : Fin 3) :
        (3/8)*p*mixTerm (Y i) (U i) (V i) s d +
        Y i * selfSum X U V s d +
        (3/8)*p*(X i * Y i/2 + q*Y i/4 - (p+2*(s+d))*Y i/3) ≤
        Y i*((2*p-(s+d))*(s+d)/3) := by
      have a := tri_min (hy i) (huv.1 i) hd
      have b := tri_min (hy i) (huv.2.1 i) hs
      have h := mul_le_mul_of_nonneg_left (hl i U V huv) (hy i)
      unfold cheap at h
      unfold mixTerm
      nlinarith [mul_le_mul_of_nonneg_left a hp.le, mul_le_mul_of_nonneg_left b hp.le]
    have h := sum_le_sum (s:=univ) (fun i _ => hlo i)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← sum_div, hsum] at h
    simpa only [mixSum, hsum] using h
  have hq0 : 0 ≤ q := by
    rw [← hsum]
    exact sum_nonneg fun i _ => hy i
  by_contra! hE
  have hpE := mul_pos hp hE
  nlinarith only [hpE, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 8*q by positivity),
                  mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 3*p-8*q by linarith),
                  h₃]

namespace Mix
variable {ι : Type} [Fintype ι] (C : Mix ι)

lemma a8 (f : L) : C.a (fun v => 8 * f v) = 8 * C.a f := by
  simpa using C.a_mul 8 f

lemma raw_sound (h : C.b rawScore ≤ 0) :
    Bound (fun i => C.a (X i)) (C.a P) (C.a Y) (C.a S) (C.a D) := by
  intro y u v hy hyq huv E he _ _
  have hrow (i : Fin 3) :
      3 * selfTerm (C.a (X i)) (u i) (v i) (C.a S) (C.a D) ≤ C.b (rawRow i) := by
    have h₁ := tri_split (C.nn (X i)) (huv.1 i) (huv.2.1 i) (C.nn S) (C.nn D)
    rw [huv.2.2 i, ← C.a_T] at h₁
    have hu : C.a (rawCost i) ≤ C.a (X i) := by
      apply C.ord
      intro j
      exact (min_le_right _ _).trans (min_le_left _ _)
    have a := C.a_sub (f:=X i) (g:=rawCost i) (fun _ =>
      (min_le_right _ _).trans (min_le_left _ _))
    have b := C.a_sub (f:=T) (g:=rawCost i) (fun _ =>
      (min_le_right _ _).trans (min_le_right _ _))
    have h' := tri_price (C.nn (X i)) (C.nn (X (i+1))) (C.nn T) (C.nn (rawCost i))
    rw [max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr
      (C.ord (f:=rawCost i) (g:=T) (fun _ =>
        (min_le_right _ _).trans (min_le_right _ _))))] at h'
    unfold selfTerm
    rw [rawRow, C.b_add, C.b_bill, C.b_bill, a, b]
    norm_num
    nlinarith only [h₁,h']
  have hm (i : Fin 3) :
      mixTerm (y i) (u i) (v i) (C.a S) (C.a D) ≤ y i * (C.a S + C.a D) := by
    unfold mixTerm
    nlinarith [tri_min (hy i) (huv.1 i) (C.nn D),
      tri_min (hy i) (huv.2.1 i) (C.nn S),
      mul_le_mul_of_nonneg_left (min_le_right (u i) (C.a D)) (hy i),
      mul_le_mul_of_nonneg_left (min_le_right (v i) (C.a S)) (hy i)]
  have hs := sum_le_sum (s:=univ) (fun i _ => hrow i)
  have hmix := sum_le_sum (s:=univ) (fun i _ => hm i)
  rw [← mul_sum] at hs
  rw [← sum_mul, hyq] at hmix
  simp only [rawScore, C.b_add, C.b_bill, C.b_add3, C.a_T] at h
  norm_num at h
  unfold selfSum mixSum at he
  nlinarith only [h, hs, hmix, he]

lemma lin_row (j i : Fin 3) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : u+v = C.a (X (i+1))) :
    192*selfTerm (C.a (X i)) u v (C.a S) (C.a D) +
      24*C.a (cash j i)*cheap u v (C.a S) (C.a D) ≤ C.b (linRow j i) := by
  let a := quoteLo 2 j i
  let b := quoteLo 3 j i
  let r := linPrice j i
  let c := cash j i
  have h₁ (k : ℕ) : C.a (quoteLo k j i) ≤ C.a r :=
    C.ord (fun _ => min_le_left _ _)
  have h₂ (k : ℕ) (t : ι) : r (C.v t) ≤ c (C.v t) + quoteLo k j i (C.v t) := by
    dsimp [r,c,quoteLo]; omega
  have h₃ (k : ℕ) : C.a r ≤ C.a c + C.a (quoteLo k j i) := by
    rw [← C.a_add]; exact C.ord (h₂ k)
  have h₄ (k : ℕ) : C.a (fun p => c p + quoteLo k j i p - r p) =
      C.a c + C.a (quoteLo k j i) - C.a r := by
    rw [C.a_sub (f:=fun p => c p + quoteLo k j i p) (g:=r) (h₂ k), C.a_add]
  have ha := tri_lin (C.nn (X i)) hu (C.nn S) (d:=C.a D) (C.nn a) (h₁ 2) (h₃ 2)
  have hb := tri_lin (C.nn (X i)) hv (C.nn D) (d:=C.a S) (C.nn b) (h₁ 3) (h₃ 3)
  have t₁ := C.prod_le (fun p => 8*X i p) (fun p => 8*S p) a a
  have t₂ := C.prod_le (fun p => 8*X i p) (fun p => 8*D p) b b
  rw [C.a8, C.a8] at t₁ t₂
  unfold selfTerm cheap
  simp only [linRow, C.b_add, C.b_bill]
  rw [h₄ 2,h₄ 3, ← hz]
  norm_num
  dsimp [a,b,r,c] at *
  nlinarith only [ha,hb,t₁,t₂]

lemma lin_sound (j : Fin 3) (h : C.b (linScore j) ≤ 0) :
    LinGoal (fun i => C.a (X i)) (C.a P) (C.a Y) (C.a S) (C.a D) j := by
  intro u v huv
  have h' := sum_le_sum (s:=univ) fun i _ => C.lin_row j i (huv.1 i) (huv.2.1 i) (huv.2.2 i)
  have hcash (i : Fin 3) : C.a (cash j i) = if i=j then 3*C.a P else 0 := by
    by_cases e : i=j
    · have ea : cash j i = fun v => 3*P v := by
        funext v
        simp [cash,e]
      rw [ea, ite_eq_left e]
      simpa using C.a_mul 3 P
    · simp [cash, e, a]
  have htotal : (∑ i : Fin 3, 24*C.a (cash j i)*cheap (u i) (v i) (C.a S) (C.a D)) =
      72*C.a P*cheap (u j) (v j) (C.a S) (C.a D) := by
    rw [sum_eq_single j]
    · rw [hcash, ite_eq_left rfl]; ring
    · intro i _ hij; rw [hcash, ite_eq_right hij]; ring
    · simp
  rw [sum_add_distrib, ← mul_sum, htotal] at h'
  simp only [linScore, C.b_add, C.b_bill, C.b_add3, C.a_T] at h
  norm_num at h
  unfold selfSum
  nlinarith only [h,h']

lemma gamma_eq (B : ℕ) (i : Fin 3) :
    C.a (gamma B i) = C.a (eta B) - 2*B*C.a (X i) := by
  have h (t : ι) : (2*B)*X i (C.v t) ≤ eta B (C.v t) := by
    unfold eta
    apply le_trans _ (le_max_right _ _)
    apply Nat.mul_le_mul_left
    fin_cases i <;> simp <;> omega
  change C.a (fun p => eta B p - 2*B*X i p) = _
  rw [C.a_sub (f:=eta B) (g:=fun p => 2*B*X i p) h, C.a_mul]
  push_cast
  ring

lemma gamma_parts (B : ℕ) (i : Fin 3) :
    C.a (gammaU B i) + C.a (gammaV B i) = C.a (gamma B i) := by
  change C.a (gammaU B i) + C.a (fun p => gamma B i p - gammaU B i p) = _
  rw [C.a_sub (f:=gamma B i) (g:=gammaU B i) (fun _ => min_le_right _ _)]
  ring

lemma mask_choice (f g : L) (u : ℝ) :
    ∃ b : Bool, max (8*u-C.a g) 0 * max (8*C.a f-C.a g) 0 ≤
      (8*u-C.a g) * C.a (mask b f g) := by
  rcases le_total (8*u-C.a g) 0 with hu|hu
  · refine ⟨false, ?_⟩
    rw [max_eq_right hu]
    simp [mask, a]
  · refine ⟨true,?_⟩
    rw [max_eq_left hu]
    apply mul_le_mul_of_nonneg_left _ hu
    have h := C.pos_le (fun p => 8*f p) g
    rw [C.a8] at h
    exact h

lemma residual_prod (K : ℕ) (f g h r : L) :
    max ((K : ℝ)*C.a f+C.a h-C.a r) 0 * max ((K : ℝ)*C.a g+C.a h-C.a r) 0 ≤
      C.a (leftOver K f h r) * C.a (leftOver K g h r) := by
  have h' := C.prod_le (fun p => K*f p+h p) (fun p => K*g p+h p) r r
  rw [C.a_add, C.a_add, C.a_mul, C.a_mul] at h'
  exact h'

lemma branch_row (K B : ℕ) (hk : 0 < K) (hkk : (24/K)*K = 24) (i : Fin 3)
    {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) (hz : u+v=C.a (X (i+1))) :
    24*(K:ℝ)*selfTerm (C.a (X i)) u v (C.a S) (C.a D) +
      192 * mixTerm y u v (C.a S) (C.a D) - 24*C.a (gamma B i)*y ≤
      C.b (dualRow K B i) := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have hkk' : ((24/K : ℕ):ℝ) * K = 24 := by exact_mod_cast hkk
  let f := gammaU B i
  let g := gammaV B i
  obtain ⟨a,ha⟩ := C.mask_choice D f u
  obtain ⟨b,hb⟩ := C.mask_choice S g v
  let h := mask a D f
  let j := mask b S g
  let r := branchPrice B i a b
  have hhr : C.a h ≤ C.a r :=
    C.ord (fun t => (le_max_left (h (C.v t)) (j (C.v t))).trans (le_max_right _ _))
  have hjr : C.a j ≤ C.a r :=
    C.ord (fun t => (le_max_right (h (C.v t)) (j (C.v t))).trans (le_max_right _ _))
  have p₁ := tri_branch (C.nn (X i)) hu (C.nn S) hk' hhr (Nat.cast_nonneg _) hkk'
  have p₂ := tri_branch (C.nn (X i)) hv (C.nn D) hk' hjr (Nat.cast_nonneg _) hkk'
  have p₃ := tri_price8 hu hy (C.nn D) (C.nn f)
  have p₄ := tri_price8 hv hy (C.nn S) (C.nn g)
  rw [tri_comm u y] at p₃
  rw [tri_comm v y] at p₄
  have r₁ := mul_le_mul_of_nonneg_left (C.residual_prod K (X i) S h r)
    (Nat.cast_nonneg (α:=ℝ) (24/K))
  have r₂ := mul_le_mul_of_nonneg_left (C.residual_prod K (X i) D j r)
    (Nat.cast_nonneg (α:=ℝ) (24/K))
  rw [dualRow, ite_eq_right (ne_of_gt hk)]
  apply le_trans _ (C.b_join4 (branch K B i) a b)
  simp only [branch, C.b_add, C.b_bill, Int.cast_natCast]
  rw [← hz, ← C.gamma_parts]
  unfold selfTerm mixTerm
  norm_num
  dsimp [f,g,h,j,r] at *
  nlinarith only [ha,hb,p₁,p₂,p₃,p₄,r₁,r₂]

lemma rec_row (B : ℕ) (i : Fin 3)
    {u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) (hz : u+v=C.a (X (i+1))) :
    192 * mixTerm y u v (C.a S) (C.a D) - 24*C.a (gamma B i)*y ≤
      C.b (dualRow 0 B i) := by
  have h₁ := tri_split hy hu hv (C.nn D) (C.nn S)
  rw [hz, add_comm (C.a D) (C.a S), ← C.a_T, tri_comm y (C.a (X (i+1)))] at h₁
  have h₂ := tri_price8 (C.nn (X (i+1))) hy (C.nn T) (C.nn (gamma B i))
  have h₃ := C.prod_le (fun p => 8*X (i+1) p) (fun p => 8*T p) (gamma B i) (gamma B i)
  rw [C.a8,C.a8] at h₃
  unfold mixTerm
  rw [dualRow, ite_eq_left rfl, recRow, C.b_bill]
  norm_num
  nlinarith only [h₁,h₂,h₃]

lemma dual_sound (K B : ℕ) (hk : K=0 ∨ (0<K ∧ (24/K)*K=24))
    (hk8 : K ≤ 8) (hb : B ≤ 2) (hl : 8 ≤ K+4*B)
    (h : C.b (dualScore K B) ≤ 0) :
    Bound (fun i => C.a (X i)) (C.a P) (C.a Y) (C.a S) (C.a D) := by
  intro y u v hy hyq huv E e₀ e₁ e₂
  have hrow (i : Fin 3) :
      24*(K:ℝ)*selfTerm (C.a (X i)) (u i) (v i) (C.a S) (C.a D) +
      192*mixTerm (y i) (u i) (v i) (C.a S) (C.a D) -
      24*(C.a (eta B) - 2*B*C.a (X i))*y i ≤ C.b (dualRow K B i) := by
    rw [← C.gamma_eq]
    rcases hk with h0|⟨hp,he⟩
    · subst K
      simpa using C.rec_row B i (huv.1 i) (huv.2.1 i) (hy i) (huv.2.2 i)
    · exact C.branch_row K B hp he i (huv.1 i) (huv.2.1 i) (hy i) (huv.2.2 i)
  have r := sum_le_sum (s:=univ) fun i _ => hrow i
  have aux : (∑ i : Fin 3, 24*(C.a (eta B) - 2*B*C.a (X i))*y i) =
      24*C.a (eta B)*C.a Y - 48*B*∑ i : Fin 3, C.a (X i)*y i := by
    rw [← hyq, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, aux] at r
  simp only [dualScore, C.b_add, C.b_bill, C.b_add3, C.a_T,
    Int.cast_mul, Int.cast_natCast, Int.cast_neg] at h
  norm_num at h
  have l₀ : 0 ≤ 192 - 96*(B:ℝ) := by
    have : (B : ℝ) ≤ 2 := by exact_mod_cast hb
    linarith
  have l₁ : 0 ≤ 24*(K : ℝ)+96*B-192 := by
    have : (8 : ℝ) ≤ K + 4*(B:ℝ) := by exact_mod_cast hl
    linarith
  have l₂ : 0 ≤ 192 - 24*(K:ℝ) := by
    have : (K : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  unfold selfSum mixSum at e₀ e₁
  unfold mixSum at e₂
  nlinarith only [h,r,mul_le_mul_of_nonneg_left e₀ l₀,
    mul_le_mul_of_nonneg_left e₁ l₁,mul_le_mul_of_nonneg_left e₂ l₂]

end Mix

end Affine013.Cert

namespace Affine013.Cert
open Finset

def KernelSym (f : Q) : Prop := ∀ a b, f a b = f b a

lemma sym_bill (c : ℤ) (f g : L) : KernelSym (bill c f g) := by
  intro a b
  unfold bill
  rw [add_comm]

lemma sym_add {f g : Q} (hf : KernelSym f) (hg : KernelSym g) : KernelSym (f+g) := by
  intro a b
  simp only [Pi.add_apply, hf a b, hg a b]

lemma sym_join {f g : Q} (hf : KernelSym f) (hg : KernelSym g) :
    KernelSym (joinQ f g) := by
  intro a b
  simp only [joinQ, hf a b, hg a b]

lemma sym_add3 {f : Fin 3 → Q} (h : ∀ i, KernelSym (f i)) : KernelSym (add3 f) :=
  sym_add (sym_add (h 0) (h 1)) (h 2)

lemma sym_lin (i : Fin 3) : KernelSym (linScore i) := by
  unfold linScore
  apply sym_add
  · repeat' first | apply sym_add | apply sym_bill
  apply sym_add3
  intro j
  unfold linRow
  repeat' first | apply sym_add | apply sym_bill

lemma sym_branch (k b : ℕ) (i : Fin 3) (j l : Bool) : KernelSym (branch k b i j l) := by
  unfold branch
  repeat' first | apply sym_add | apply sym_bill

lemma sym_dual (k b : ℕ) : KernelSym (dualScore k b) := by
  unfold dualScore
  apply sym_add
  · repeat' first | apply sym_add | apply sym_bill
  apply sym_add3
  intro i
  unfold dualRow
  split
  · apply sym_bill
  · unfold join4
    repeat' first | apply sym_join | apply sym_branch

lemma sym_cost (m : Mode) : KernelSym m.cost := by
  cases m
  · exact sym_lin _
  · exact sym_join (sym_join (sym_lin 0) (sym_lin 1)) (sym_lin 2)
  · unfold Mode.cost rawScore
    apply sym_add
    · repeat' first | apply sym_add | apply sym_bill
    apply sym_add3
    intro i
    unfold rawRow
    exact sym_add (sym_bill _ _ _) (sym_bill _ _ _)
  all_goals exact sym_dual _ _

lemma table_members (m : Mode) (L : List Quote) (h : tableTest m L = true) :
    (∀ x ∈ L, colTest m x = true) ∧ (∀ x ∈ L, ∀ y ∈ L, m.cost x y ≤ 0) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [tableTest, Bool.and_eq_true, rowTest, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc,hr⟩,ht⟩ := h
    obtain ⟨ihc,ihr⟩ := ih ht
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hc
      · exact ihc _ hx
    · intro x hx y hy
      rcases List.mem_cons.mp hx with he|hxt
      · subst x
        exact hr _ hy
      rcases List.mem_cons.mp hy with he|hyt
      · subst y
        rw [sym_cost m]
        exact hr _ (List.mem_cons.mpr (Or.inr hxt))
      · exact ihr x hxt y hyt

lemma quotes_mem (A : Slice) (l h : Rate) (i : Bool × Five) :
    A.quotes l h i ∈ quoteList A l h := by
  rcases i with ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [Slice.quotes, quoteList, qlist]

def Goal (small : Bool) (X : Fin 3 → ℝ) (q s d : ℝ) : Prop :=
  0 < ∑ i, X i →
  if small then LinGoal X (∑ i, X i) q s d 0 else Bound X (∑ i, X i) q s d

lemma mode_sound {ι : Type} [Fintype ι] (C : Mix ι) (small : Bool) (m : Mode)
    (hm : m = .one ↔ small = true)
    (hc : ∀ i, colTest m (C.v i) = true)
    (he : ∀ i j, m.cost (C.v i) (C.v j) ≤ 0) :
    Goal small (fun i => C.a (X i)) (C.a Y) (C.a S) (C.a D) := by
  have ht := C.nonpos (f:=m.cost) he
  unfold Goal
  rw [← C.a_P]
  intro hp
  cases m with
  | one =>
    rw [ite_eq_left (hm.mp rfl)]
    exact C.lin_sound 0 ht
  | lin =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.lin ≠ Mode.one))]
    have hy : C.a (fun v => 8 * Y v) ≤ C.a (fun v => 3 * P v) := by
      apply C.ord
      intro i
      simpa [colTest] using hc i
    rw [C.a_mul, C.a_mul] at hy
    norm_num at hy
    apply bound_of_lin hp (C.nn S) (C.nn D) hy
    intro j
    exact C.lin_sound j ((C.b_join3 linScore j).trans ht)
  | raw =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.raw ≠ Mode.one))]
    exact C.raw_sound ht
  | rawAll =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.rawAll ≠ Mode.one))]
    exact C.dual_sound 8 0 (by decide) (by decide) (by decide) (by decide) ht
  | parAll =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.parAll ≠ Mode.one))]
    exact C.dual_sound 8 2 (by decide) (by decide) (by decide) (by decide) ht
  | recOnly =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.recOnly ≠ Mode.one))]
    exact C.dual_sound 0 2 (by decide) (by decide) (by decide) (by decide) ht
  | half =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.half ≠ Mode.one))]
    exact C.dual_sound 4 2 (by decide) (by decide) (by decide) (by decide) ht
  | split =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.split ≠ Mode.one))]
    exact C.dual_sound 8 1 (by decide) (by decide) (by decide) (by decide) ht
  | quarter =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.quarter ≠ Mode.one))]
    exact C.dual_sound 2 2 (by decide) (by decide) (by decide) (by decide) ht
  | eighth =>
    rw [ite_eq_right (mt hm.mpr (by decide : Mode.eighth ≠ Mode.one))]
    exact C.dual_sound 1 2 (by decide) (by decide) (by decide) (by decide) ht

def xray (i : Fin 3) (v : Ray) : ℕ :=
  if i.val = 0 then v.x else if i.val = 1 then v.z else v.w

noncomputable def segment (A : Slice) (r : ℝ) (i : Five) (f : Ray → ℕ) : ℝ :=
  (1-r) * f (A.lo i) + r * f (A.hi i)

noncomputable def coord (A : Slice) (w : Five → ℝ) (r : ℝ) (f : Ray → ℕ) : ℝ :=
  ∑ i, w i * segment A r i f

def Covers (small : Bool) (A : Slice) : Prop :=
  ∀ w : Five → ℝ, (∀ i, 0 ≤ w i) → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
     Goal small (fun i => coord A w r (xray i))
       (coord A w r Ray.q) (coord A w r Ray.s) (coord A w r Ray.d)

lemma leaf_sound (A : Slice) (small : Bool) (m : Mode) (l h : Rate)
    (hm : m = .one ↔ small = true) (ht : tableTest m (quoteList A l h) = true) :
    Covers small A := by
  intro w hw r hr hr'
  let C : Mix (Bool × Five) :=
    ⟨A.quotes l h, fun z => (if z.1 then r else 1-r) * w z.2,
      fun z => mul_nonneg (by split <;> linarith) (hw z.2)⟩
  obtain ⟨ha,hb⟩ := table_members m _ ht
  have hg := mode_sound C small m hm
    (fun i => ha _ (quotes_mem A l h i))
    (fun i j => hb _ (quotes_mem A l h i) _ (quotes_mem A l h j))
  have eq (f : Ray → ℕ) : coord A w r f = C.a (fun v => f v.r) := by
    unfold coord Mix.a
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp [C, Slice.quotes, segment]; ring
  have ex : (fun i => coord A w r (xray i)) = fun i => C.a (X i) := by
    funext i
    exact eq (xray i)
  rw [ex, eq Ray.q, eq Ray.s, eq Ray.d]
  exact hg

def Exact (f : Ray → ℕ) : Prop :=
  ∀ a b : Ray, exactAvg a b = true →
     (f (avg a b) : ℝ) = ((f a : ℝ) + f b)/2

lemma exact_nat {x y : ℕ} (h : (x+y) % 2=0) :
    (((x+y)/2 : ℕ) : ℝ) = ((x : ℝ)+y)/2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  exact_mod_cast (show (x+y)/2 * 2 = x+y by omega)

lemma exact_x (i : Fin 3) : Exact (xray i) := by
  intro a b h
  simp only [exactAvg, decide_eq_true_eq] at h
  fin_cases i <;> simp [xray, avg] <;> exact exact_nat (by omega)

lemma exact_q : Exact Ray.q := by
  intro a b h
  simp only [exactAvg, decide_eq_true_eq] at h
  exact exact_nat h.2.2.2.1

lemma exact_s : Exact Ray.s := by
  intro a b h
  simp only [exactAvg, decide_eq_true_eq] at h
  exact exact_nat h.2.2.2.2.1

lemma exact_d : Exact Ray.d := by
  intro a b h
  simp only [exactAvg, decide_eq_true_eq] at h
  exact exact_nat h.2.2.2.2.2

lemma coord_transfer (A B : Slice) (small : Bool) (hB : Covers small B)
    (w v : Five → ℝ) (r s : ℝ) (hv : ∀ i, 0 ≤ v i) (hs : 0 ≤ s) (hu : s ≤ 1)
    (h : ∀ f : Ray → ℕ, Exact f → coord A w r f = coord B v s f) :
    Goal small (fun i => coord A w r (xray i))
      (coord A w r Ray.q) (coord A w r Ray.s) (coord A w r Ray.d) := by
  have he : (fun i => coord A w r (xray i)) = (fun i => coord B v s (xray i)) :=
    funext fun i => h _ (exact_x i)
  rw [he, h _ exact_q, h _ exact_s, h _ exact_d]
  exact hB v hv s hs hu

lemma cover_half (small : Bool) (A : Slice) (ok : layerTest A = true)
    (l : Covers small A.lower) (h : Covers small A.upper) : Covers small A := by
  intro w hw r hr hu
  unfold layerTest at ok
  have good (i : Five) : exactAvg (A.lo i) (A.hi i) = true :=
    List.all_eq_true.mp ok i (by fin_cases i <;> simp)
  by_cases low : r ≤ 1/2
  · apply coord_transfer A A.lower small l w w r (2*r) hw (by linarith) (by linarith)
    intro f hf
    unfold coord
    apply sum_congr rfl
    intro i _
    simp only [segment, Slice.lower, Slice.mid, hf _ _ (good i)]
    ring
  · apply coord_transfer A A.upper small h w w r (2*r-1) hw (by linarith) (by linarith)
    intro f hf
    unfold coord
    apply sum_congr rfl
    intro i _
    simp only [segment, Slice.upper, Slice.mid, hf _ _ (good i)]
    ring

lemma cover_rebalance (small : Bool) (A : Slice) (i j : Five) (hij : i ≠ j)
    (hlo : exactAvg (A.lo i) (A.lo j) = true)
    (hhi : exactAvg (A.hi i) (A.hi j) = true) (hs : Covers small (A.sub i j))
    (w : Five → ℝ) (hw : ∀ k, 0 ≤ w k) (hijw : w i ≤ w j)
    (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Goal small (fun t => coord A w r (xray t))
      (coord A w r Ray.q) (coord A w r Ray.s) (coord A w r Ray.d) := by
  let v : Five → ℝ := fun k => if k=i then 2*w i else if k=j then w j-w i else w k
  have hv : ∀ k, 0 ≤ v k := by
    intro k
    dsimp [v]
    split_ifs
    · exact mul_nonneg (by norm_num) (hw i)
    · exact sub_nonneg.mpr hijw
    · exact hw k
  apply coord_transfer A (A.sub i j) small hs w v r r hv hr hu
  intro f hf
  let δ := w i * segment A r j f
  have he (k : Five) : v k * segment (A.sub i j) r k f =
      w k * segment A r k f + (if k=i then δ else 0) - (if k=j then δ else 0) := by
    by_cases h : k=i
    · subst k
      simp [v, segment, Slice.sub, rebalance, hij, hf _ _ hlo, hf _ _ hhi, δ]
      ring
    by_cases hj : k=j
    · subst k
      simp [v, segment, Slice.sub, rebalance, h, δ]
      ring
    · simp [v, segment, Slice.sub, rebalance, h, hj]
  unfold coord
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib]
  simp

lemma reverse_exact {a b : Ray} (h : exactAvg a b = true) : exactAvg b a = true := by
  simp only [exactAvg, decide_eq_true_eq] at *
  omega

lemma checked_covers (small : Bool) (A : Slice) (tree : Tree)
    (ok : cellTest small A tree = true) : Covers small A := by
  induction tree generalizing A with
  | leaf m l h =>
    simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact leaf_sound A small m l h ok.1 ok.2
  | half l h ihl ihh =>
    simp only [cellTest, Bool.and_eq_true] at ok
    exact cover_half small A ok.1.1 (ihl _ ok.1.2) (ihh _ ok.2)
  | bis i j l h ihl ihh =>
    simp only [cellTest, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hij,lo⟩,hi⟩,ol⟩,oh⟩ := ok
    intro w hw r hr hu
    rcases le_total (w i) (w j) with h|h
    · exact cover_rebalance small A i j hij lo hi (ihh _ oh) w hw h r hr hu
    · exact cover_rebalance small A j i hij.symm (reverse_exact lo) (reverse_exact hi)
        (ihl _ ol) w hw h r hr hu

def AllRoots : Prop :=
  ∀ (small side diag : Bool), (small = true → diag = false) →
    ∀ p : Path, Covers small (rootSlice small side diag p)

def Stairs (a b : Fin 3 → ℝ) : Prop :=
  ∃ (p : Path) (w : Five → ℝ), (∀ i, 0 ≤ w i) ∧
    (∀ f : Fin 3 → ℝ, (∑ i, w i * f (p.left i)) = ∑ j, a j * f j) ∧
    (∀ f : Fin 3 → ℝ, (∑ i, w i * f (p.right i)) = ∑ j, b j * f j)

lemma staircase {a b : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : (∑ i, a i) = 1) (hB : (∑ i, b i) = 1) : Stairs a b := by
  rw [Fin.sum_univ_three] at hA hB
  have ea : a 2 = 1 - (a 0 + a 1) := by linarith
  have eb : b 2 = 1 - (b 0 + b 1) := by linarith
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have b0 := hb 0
  have b1 := hb 1
  have b2 := hb 2
  rcases le_total (a 0) (b 0) with lt|lt
  · rcases le_total (a 0 + a 1) (b 0) with l1|l1
    · refine ⟨.xxyy, ![(a 0), (a 0 + a 1)-(a 0), (b 0)-(a 0 + a 1), (b 0 + b 1)-(b 0), 1-(b 0 + b 1)], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · intro f
        simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
      · intro f
        simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring
    · rcases le_total (a 0 + a 1) (b 0 + b 1) with l2|l2
      · refine ⟨.xyxy, ![(a 0), (b 0)-(a 0), (a 0 + a 1)-(b 0), (b 0 + b 1)-(a 0 + a 1), 1-(b 0 + b 1)], ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring
      · refine ⟨.xyyx, ![(a 0), (b 0)-(a 0), (b 0 + b 1)-(b 0), (a 0 + a 1)-(b 0 + b 1), 1-(a 0 + a 1)], ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring
  · rcases le_total (b 0 + b 1) (a 0) with l1|l1
    · refine ⟨.yyxx, ![(b 0), (b 0 + b 1)-(b 0), (a 0)-(b 0 + b 1), (a 0 + a 1)-(a 0), 1-(a 0 + a 1)], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · intro f
        simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
      · intro f
        simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring
    · rcases le_total (b 0 + b 1) (a 0 + a 1) with l2|l2
      · refine ⟨.yxyx, ![(b 0), (a 0)-(b 0), (b 0 + b 1)-(a 0), (a 0 + a 1)-(b 0 + b 1), 1-(a 0 + a 1)], ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring
      · refine ⟨.yxxy, ![(b 0), (a 0)-(b 0), (a 0 + a 1)-(a 0), (b 0 + b 1)-(a 0 + a 1), 1-(b 0 + b 1)], ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.left, ea]; ring
        · intro f
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Path.right, eb]; ring

noncomputable def xsReal (small side : Bool) (a : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, a j * ((xray i (mergeRay (xs small side j) (0,0,0)) : ℝ) / units)

noncomputable def tsReal (small diag : Bool) (b : Fin 3 → ℝ) (r : ℝ) (f : Ray → ℕ) : ℝ :=
  ∑ j, b j * (((1-r) * (f (mergeRay (0,0,0) (ts small diag false j)) : ℝ) +
    r * (f (mergeRay (0,0,0) (ts small diag true j)) : ℝ)) / units)

lemma from_roots (H : AllRoots) (small side diag : Bool) (he : small = true → diag = false)
    (a b : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : (∑ i, a i) = 1) (hB : (∑ i, b i) = 1)
    (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Goal small (xsReal small side a) (tsReal small diag b r Ray.q)
      (tsReal small diag b r Ray.s) (tsReal small diag b r Ray.d) := by
  obtain ⟨p,w,hw,hx,ht⟩ := staircase ha hb hA hB
  let ω : Five → ℝ := fun k => w k / units
  have hω : ∀ k, 0 ≤ ω k := fun k => div_nonneg (hw k) (Nat.cast_nonneg _)
  let A := rootSlice small side diag p
  have hg := H small side diag he p ω hω r hr hu
  have hx' : (fun i => coord A ω r (xray i)) = xsReal small side a := by
    funext i
    unfold coord xsReal
    rw [← hx]
    apply sum_congr rfl
    intro k _
    fin_cases i <;>
      simp [ω, segment, A, rootSlice, rootLayer, mergeRay, xray] <;> ring
  have ht' (f : Ray → ℕ) (hf : ∀ u v, f (mergeRay u v) = f (mergeRay (0,0,0) v)) :
      coord A ω r f = tsReal small diag b r f := by
    unfold coord tsReal
    rw [← ht]
    apply sum_congr rfl
    intro k _
    simp only [ω, segment, A, rootSlice, rootLayer]
    rw [hf (xs small side (p.left k)) (ts small diag false (p.right k)),
        hf (xs small side (p.left k)) (ts small diag true (p.right k))]
    ring
  rw [← hx', ← ht' Ray.q (fun _ _ => rfl), ← ht' Ray.s (fun _ _ => rfl),
    ← ht' Ray.d (fun _ _ => rfl)]
  exact hg

lemma x_weights (small : Bool) (x : Fin 3 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i)=1)
    (hc : small = true → x 0 ≤ 39/64)
    (hl : small = false → ∀ j, x j ≤ x 0) :
    ∃ (side : Bool) (a : Fin 3 → ℝ), (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
       xsReal small side a = x := by
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hx₂ := hx 2
  rw [Fin.sum_univ_three] at hs
  cases small
  · have h₁ := hl rfl 1
    have h₂ := hl rfl 2
    rcases le_total (x 2) (x 1) with h|h
    · refine ⟨false, ![x 0-x 1, 2*(x 1-x 2), 3*x 2], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three] <;> linarith
      · funext i; fin_cases i <;>
          norm_num [xsReal, xs, xray, mergeRay, units, Fin.sum_univ_three] <;> linarith
    · refine ⟨true, ![x 0-x 2, 2*(x 2-x 1), 3*x 1], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three] <;> linarith
      · funext i; fin_cases i <;>
          norm_num [xsReal, xs, xray, mergeRay, units, Fin.sum_univ_three] <;> linarith
  · have hc' := hc rfl
    rcases le_total (39*x 1) (25*x 0) with h|h
    · refine ⟨false, ![1-64*x 0/39, 64*x 0/39 - 64*x 1/25, 64*x 1/25], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three] <;> linarith
      · funext i; fin_cases i <;>
          norm_num [xsReal, xs, xray, mergeRay, units, Fin.sum_univ_three] <;> linarith
    · refine ⟨true, ![1-x 0-x 1,64*x 0/39,x 1-25*x 0/39], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_three] <;> linarith
      · funext i; fin_cases i <;>
          norm_num [xsReal, xs, xray, mergeRay, units, Fin.sum_univ_three] <;> linarith

lemma t_weights {q s d : ℝ} (hq : 1/10 ≤ q) (hq' : q ≤ 11/25)
    (hd : 0 ≤ d) (hs : d ≤ s) (h₁ : q/3 ≤ s+d) (h₂ : 2*(s+d)+q ≤ 2) :
    ∃ (diag : Bool) (b : Fin 3 → ℝ) (r : ℝ), (∀ i, 0 ≤ b i) ∧
      (∑ i, b i) = 1 ∧ 0 ≤ r ∧ r ≤ 1 ∧ tsReal false diag b r Ray.q = q ∧
        tsReal false diag b r Ray.s = s ∧ tsReal false diag b r Ray.d = d := by
  let r := (50*q-5)/17
  let a := (s+d-q/3)/(1-q/2-q/3)
  have den : 0 < 1-q/2-q/3 := by linarith
  have lo : 0 < q/3 := by linarith
  have hi : 0 < 1-q/2 := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) den.le
  have hau : a ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have haeq : a*(1-q/2-q/3) = s+d-q/3 :=
    div_mul_cancel₀ _ (ne_of_gt den)
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hu : r ≤ 1 := by dsimp [r]; linarith
  by_cases h : 2*d ≤ a*(1-q/2)
  · let c := 2*d/(1-q/2)
    have ceq : c*(1-q/2) = 2*d := div_mul_cancel₀ _ (ne_of_gt hi)
    have hc : 0 ≤ c := div_nonneg (by linarith) hi.le
    have hca : c ≤ a := (div_le_iff₀ hi).mpr h
    refine ⟨false, ![1-a,a-c,c], r, ?_, ?_, hr, hu, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three] <;> linarith
    all_goals norm_num [tsReal, ts, mergeRay, units, Fin.sum_univ_three, r] <;>
      nlinarith only [haeq,ceq]
  · let c := (2*d-a*(1-q/2))/(q/3)
    have ceq : c*(q/3) = 2*d-a*(1-q/2) := div_mul_cancel₀ _ (ne_of_gt lo)
    have hc : 0 ≤ c := div_nonneg (by linarith) lo.le
    have hca : c ≤ 1-a := (div_le_iff₀ lo).mpr (by nlinarith only [haeq,hs])
    refine ⟨true, ![1-a-c,a,c], r, ?_, ?_, hr, hu, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three] <;> linarith
    all_goals norm_num [tsReal, ts, mergeRay, units, Fin.sum_univ_three, r] <;>
      nlinarith only [haeq,ceq]

lemma middle_bound (H : AllRoots) {x : Fin 3 → ℝ} {q s d : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1) (hmax : ∀ i, x i ≤ x 0)
    (hq : 1/10 ≤ q) (hq' : q ≤ 11/25) (hd : 0 ≤ d) (hs : d ≤ s)
    (h₁ : q/3 ≤ s+d) (h₂ : 2*(s+d)+q ≤ 2) :
    Bound x 1 q s d := by
  obtain ⟨side,a,ha,hA,xa⟩ := x_weights false x hx hsum (by simp) (fun _ => hmax)
  obtain ⟨diag,b,r,hb,hB,hr,hu,qe,se,de⟩ := t_weights hq hq' hd hs h₁ h₂
  have h := from_roots H false side diag (by simp) a b ha hb hA hB r hr hu
  rw [xa,qe,se,de] at h
  simpa [Goal, hsum] using h

lemma small_bound (H : AllRoots) {x : Fin 3 → ℝ} {s d : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1) (hmax : x 0 ≤ 39/64)
    (hd : 0 ≤ d) (hs : d ≤ s) (h₁ : s+d ≤ 1) :
    LinGoal x 1 (1/10) s d 0 := by
  obtain ⟨side,a,ha,hA,xa⟩ := x_weights true x hx hsum (fun _ => hmax) (by simp)
  let b : Fin 3 → ℝ := ![1-s-d,s-d,2*d]
  have hb : ∀ i, 0 ≤ b i := by intro i; fin_cases i <;> simp [b] <;> linarith
  have hB : (∑ i, b i) = 1 := by simp [b, Fin.sum_univ_three] <;> ring
  have h := from_roots H true side false (fun _ => rfl) a b ha hb hA hB 0 le_rfl (by norm_num)
  have qe : tsReal true false b 0 Ray.q = 1/10 := by
    norm_num [b, tsReal, ts, mergeRay, units, Fin.sum_univ_three] <;> ring
  have se : tsReal true false b 0 Ray.s = s := by
    norm_num [b, tsReal, ts, mergeRay, units, Fin.sum_univ_three] <;> ring
  have de : tsReal true false b 0 Ray.d = d := by
    norm_num [b, tsReal, ts, mergeRay, units, Fin.sum_univ_three] <;> ring
  rw [xa,qe,se,de] at h
  simpa [Goal,hsum] using h

end Affine013.Cert

namespace Affine013.Cert
open Finset

lemma tri_pair_bound {a b t r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (h : a+b ≤ 2*(25/128:ℝ)) (h' : r ≤ 25/128) :
    triangleBound a b t ≤ r*t + (25/128-r)^2 := by
  apply le_trans (tri_support a b t r ha hb ht hr)
  apply add_le_add le_rfl
  by_cases u : r ≤ a
  · rw [max_eq_left (sub_nonneg.mpr u)]
    by_cases v : r ≤ b
    · rw [max_eq_left (sub_nonneg.mpr v)]
      have hu : 0 ≤ a+b-2*r := by linarith
      have hv : a+b-2*r ≤ 2*(25/128-r) := by linarith
      nlinarith only [sq_nonneg (a-b), pow_le_pow_left₀ hu hv 2]
    · rw [max_eq_right (by linarith : b-r ≤ 0), mul_zero]
      exact sq_nonneg _
  · rw [max_eq_right (by linarith : a-r ≤ 0), zero_mul]
    exact sq_nonneg _

lemma tri_adjacent {x a b t r : ℝ} (hx : 39/64 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hs : x+a+b=1) (hr : 0 ≤ r) (h' : r ≤ 25/128) :
    triangleBound x a t + triangleBound b x t ≤
      2*(r*t + (39/64-r)*(25/128-r)) := by
  let u := (a+b)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hu' : u ≤ 25/128 := by dsimp [u]; linarith
  have hxu : x = 1-2*u := by dsimp [u]; linarith
  have hx' : 0 ≤ x := by linarith
  have h₀ : triangleBound x u t ≤ r*t + (39/64-r)*(25/128-r) := by
    apply le_trans (tri_support x u t r hx' hu ht hr)
    apply add_le_add le_rfl
    rw [max_eq_left (show 0 ≤ x-r by linarith)]
    by_cases hl : r ≤ u
    · rw [max_eq_left (sub_nonneg.mpr hl), hxu]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu')
        (show 0 ≤ 1-2*(u+25/128)+r by linarith)]
    · rw [max_eq_right (show u-r ≤ 0 by linarith), mul_zero]
      exact mul_nonneg (by linarith) (by linarith)
  obtain ⟨l,hl,he⟩ := tri_attain hx' hu ht
  have h₁ := tri_price hx' ha ht hl
  have h₂ := tri_price hx' hb ht hl
  rw [tri_comm b x]
  dsimp [u] at he h₀
  nlinarith only [h₀,h₁,h₂,he]

lemma large_x {x a b t : ℝ} (hx : 39/64 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : x+a+b=1) :
    triangleBound x a t + triangleBound a b t + triangleBound b x t ≤
      (19/10-t)*t/3 := by
  have h (r l : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 25/128) (hl : 0 ≤ l) (hl' : l ≤ 25/128) :
      triangleBound x a t + triangleBound a b t + triangleBound b x t ≤
        2*(r*t+(39/64-r)*(25/128-r)) + l*t+(25/128-l)^2 := by
    linarith [tri_pair_bound ha hb ht hl (by linarith) hl',
      tri_adjacent hx ha hb ht hs hr hr']
  by_cases e : t ≤ 50/128
  · refine le_trans (h (25/128) (25/128-t/2) (by norm_num) le_rfl (by linarith) (by linarith)) ?_
    nlinarith only [ht,mul_nonneg ht (sub_nonneg.mpr e)]
  by_cases f : t ≤ 53/128
  · refine le_trans (h (25/128) 0 (by norm_num) le_rfl le_rfl (by norm_num)) ?_
    nlinarith only [e,f,mul_nonneg (show 0 ≤ t-50/128 by linarith) (sub_nonneg.mpr f)]
  by_cases g : t ≤ 103/128
  · refine le_trans (h ((103/128-t)/2) 0 (by linarith) (by linarith) le_rfl (by norm_num)) ?_
    nlinarith only [sq_nonneg (t - 3*(103/128-19/30))]
  · refine le_trans (h 0 0 le_rfl (by norm_num) le_rfl (by norm_num)) ?_
    nlinarith only [g,ht',mul_nonneg (show 0 ≤ t-103/128 by linarith)
      (sub_nonneg.mpr ht')]

noncomputable def rot (a : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => x (a+i)

lemma sum_rot (a : Fin 3) (f : Fin 3 → ℝ) :
    (∑ i : Fin 3, f (a+i)) = ∑ i : Fin 3, f i := by
  exact Equiv.sum_comp (Equiv.addLeft a) f

lemma valid_rot {x u v : Fin 3 → ℝ} (h : ValidUV x u v) (a : Fin 3) :
    ValidUV (rot a x) (rot a u) (rot a v) :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _, fun i => by
    simp only [rot, h.2.2 (a+i), add_assoc]⟩

lemma self_rot (a : Fin 3) (x u v : Fin 3 → ℝ) (s d : ℝ) :
    selfSum (rot a x) (rot a u) (rot a v) s d = selfSum x u v s d :=
  sum_rot a (fun i => selfTerm (x i) (u i) (v i) s d)

lemma mix_rot (a : Fin 3) (y u v : Fin 3 → ℝ) (s d : ℝ) :
    mixSum (rot a y) (rot a u) (rot a v) s d = mixSum y u v s d :=
  sum_rot a (fun i => mixTerm (y i) (u i) (v i) s d)

lemma bound_rotate {x : Fin 3 → ℝ} {p q s d : ℝ} (a : Fin 3)
    (h : Bound (rot a x) p q s d) : Bound x p q s d := by
  intro y u v hy hyq huv E e₀ e₁ e₂
  have hr := h (rot a y) (rot a u) (rot a v) (fun i => hy (a+i))
    ((sum_rot a y).trans hyq) (valid_rot huv a) E
  have hm : (∑ i, rot a x i * rot a y i) = ∑ i, x i*y i :=
    sum_rot a (fun i => x i*y i)
  rw [self_rot, mix_rot, hm] at hr
  exact hr e₀ e₁ e₂

lemma raw_small_x {x : Fin 3 → ℝ} {q s d : ℝ} (a : Fin 3)
    (hx : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1) (hmax : 39/64 ≤ x a)
    (hq : q ≤ 1/10) (hd : 0 ≤ d) (hs : d ≤ s) (ht : s+d ≤ 1) :
    Bound x 1 q s d := by
  apply bound_rotate a
  intro y u v hy hyq huv E he _ _
  have hx' (i : Fin 3) : 0 ≤ rot a x i := hx _
  have hsum' : (∑ i, rot a x i) = 1 := (sum_rot a x).trans hsum
  have hmax' : 39/64 ≤ rot a x 0 := by simpa [rot] using hmax
  have hst : 0 ≤ s := by linarith
  have htd : 0 ≤ s+d := by linarith
  have r₁ (i : Fin 3) : selfTerm (rot a x i) (u i) (v i) s d ≤
      triangleBound (rot a x i) (rot a x (i+1)) (s+d) := by
    have h := tri_split (hx' i) (huv.1 i) (huv.2.1 i) hst hd
    rw [huv.2.2 i] at h
    exact h
  have r₂ (i : Fin 3) : mixTerm (y i) (u i) (v i) s d ≤ y i * (s+d) := by
    unfold mixTerm
    nlinarith [tri_min (hy i) (huv.1 i) hd, tri_min (hy i) (huv.2.1 i) hst,
      mul_le_mul_of_nonneg_left (min_le_right (u i) d) (hy i),
      mul_le_mul_of_nonneg_left (min_le_right (v i) s) (hy i)]
  have h₁ := sum_le_sum (s:=univ) (fun i _ => r₁ i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => r₂ i)
  rw [← sum_mul,hyq] at h₂
  rw [Fin.sum_univ_three] at hsum'
  have h₃ := large_x hmax' (hx' 1) (hx' 2) htd ht hsum'
  have h₄ : selfSum (rot a x) u v s d ≤ (19/10-(s+d))*(s+d)/3 := by
    refine h₁.trans ?_
    rw [Fin.sum_univ_three]
    exact h₃
  unfold mixSum at he
  nlinarith only [h₄,h₂,he,mul_le_mul_of_nonneg_right hq htd]

lemma small_all (H : AllRoots) {x : Fin 3 → ℝ} {q s d : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : (∑ i, x i) = 1)
    (hq : q ≤ 1/10) (hd : 0 ≤ d) (hs : d ≤ s) (ht : s+d ≤ 1) :
    Bound x 1 q s d := by
  by_cases h : ∃ a, 39/64 ≤ x a
  · obtain ⟨a,ha⟩ := h
    exact raw_small_x a hx hsum ha hq hd hs ht
  refine bound_of_lin (by norm_num) (by linarith) hd (by linarith) ?_
  intro a u v huv
  have h₁ : rot a x 0 ≤ 39/64 := by
    simpa [rot] using (le_of_not_ge (fun hh => h ⟨a,hh⟩) : x a ≤ 39/64)
  have hv := small_bound H (x:=rot a x) (fun i => hx (a+i)) ((sum_rot a x).trans hsum)
    h₁ hd hs ht (rot a u) (rot a v) (valid_rot huv a)
  rw [self_rot] at hv
  simp only [rot, add_zero] at hv
  linarith only [hv,hq]

private lemma width_square (x y z : ℝ) :
    x^2+y^2+z^2 ≤ (x+y+z+(max (-x) 0+max (-y) 0+max (-z) 0))^2 +
      (max (-x) 0+max (-y) 0+max (-z) 0)^2 := by
  have hx : 0 ≤ x+max (-x) 0 := by linarith [le_max_left (-x) (0:ℝ)]
  have hy : 0 ≤ y+max (-y) 0 := by linarith [le_max_left (-y) (0:ℝ)]
  have hz : 0 ≤ z+max (-z) 0 := by linarith [le_max_left (-z) (0:ℝ)]
  have ux := le_max_right (-x) (0:ℝ)
  have uy := le_max_right (-y) (0:ℝ)
  have uz := le_max_right (-z) (0:ℝ)
  nlinarith only [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz,
    mul_nonneg ux uy, mul_nonneg ux uz, mul_nonneg uy uz,
    mul_nonneg hx ux, mul_nonneg hy uy, mul_nonneg hz uz]

private lemma width_estimates (x y z a b c q : ℝ)
    (hs : x+y+z=1) (ht : a+b+c=q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let D := max (-(x+a-y)) 0 + max (-(y+b-z)) 0 + max (-(z+c-x)) 0
    let A := x*a+y*b+z*c
    A ≤ q*(1+2*q+2*D)/3 ∧ A ≤ q/3+q^2/9+q*D/3+D^2/3 := by
  dsimp only
  set u := x+a-y with hu
  set v := y+b-z with hv
  set w := z+c-x with hw
  let D := max (-u) 0 + max (-v) 0 + max (-w) 0
  have eu := le_max_left (-u) (0:ℝ)
  have ev := le_max_left (-v) (0:ℝ)
  have ew := le_max_left (-w) (0:ℝ)
  have fu := le_max_right (-u) (0:ℝ)
  have fv := le_max_right (-v) (0:ℝ)
  have fw := le_max_right (-w) (0:ℝ)
  have ex : 3*x ≤ 1+2*q+2*D := by dsimp [D]; linarith
  have ey : 3*y ≤ 1+2*q+2*D := by dsimp [D]; linarith
  have ez : 3*z ≤ 1+2*q+2*D := by dsimp [D]; linarith
  constructor
  · change x*a+y*b+z*c ≤ q*(1+2*q+2*D)/3
    nlinarith only [mul_le_mul_of_nonneg_right ex ha, mul_le_mul_of_nonneg_right ey hb,
      mul_le_mul_of_nonneg_right ez hc, congrArg (fun r => r*(1+2*q+2*D)) ht]
  have e : u+v+w=q := by linarith
  have l := width_square u v w
  rw [e] at l
  have hident :
      (u-q/3-3*(x-1/3))^2 + (v-q/3-3*(y-1/3))^2 + (w-q/3-3*(z-1/3))^2 =
        u^2+v^2+w^2-q^2/3-6*(x*a+y*b+z*c)+2*q := by
    have he : z=1-x-y := by linarith
    have hf : q=a+b+c := ht.symm
    rw [hu,hv,hw,he,hf]
    ring
  nlinarith only [l,hident,sq_nonneg (u-q/3-3*(x-1/3)),
    sq_nonneg (v-q/3-3*(y-1/3)),sq_nonneg (w-q/3-3*(z-1/3))]

private lemma width_pay {q t D A : ℝ}
    (q₀ : 1/10 ≤ q) (q₁ : q ≤ 11/25) (ht : 0 ≤ t) (ht' : t ≤ q/3)
    (hd : 0 ≤ D) (hu : D ≤ (1-2*q+t)/3)
    (h₁ : A ≤ q*(1+2*q+2*D)/3) (h₂ : A ≤ q/3+q^2/9+q*D/3+D^2/3) :
    A + 2*t*((1-2*q+t)/3-D) ≤ 2*q/3-q^2/2 := by
  have hq : 0 ≤ q := by linarith
  let d := (1-2*q+t)/3
  have he : 0 ≤ d-D := sub_nonneg.mpr hu
  by_cases h : q ≤ 5/36
  · have h₃ := mul_nonneg (show 0 ≤ q-3*t by linarith) he
    have h₄ := mul_nonneg hq (show 0 ≤ 2-13*q-4*t by linarith)
    dsimp [d] at h₃
    nlinarith only [h₁,h₃,h₄]
  have hd' : 0 ≤ d := hd.trans hu
  have hdu : d ≤ (1-5*q/3)/3 := by dsimp [d]; linarith
  have hd2 := mul_nonneg hd he
  change A + 2*t*(d-D) ≤ _
  by_cases hk : (q+d)/3 ≤ 2*t
  · have h₃ := mul_le_mul_of_nonneg_right hk hd
    have h₄ := mul_le_mul ht' hdu hd' (by linarith)
    have h₅ := mul_nonneg hq (show 0 ≤ 6-13*q by linarith)
    nlinarith only [h₂,hd2,h₃,h₄,h₅]
  · have h₃ := mul_nonneg (show 0 ≤ (q+d)/3-2*t by linarith) he
    have h₄ := mul_le_mul_of_nonneg_left hdu hq
    have h₅ := pow_le_pow_left₀ hd' hdu 2
    have h₆ := mul_nonneg (show 0 ≤ q-5/36 by linarith) (sub_nonneg.mpr q₁)
    nlinarith only [h₂,hd2,h₃,h₄,h₅,h₆,h,q₁]

noncomputable def coarse (x y : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, triangleBound (x i + y i) (x (i+1)) t

lemma small_t {x y : Fin 3 → ℝ} {q t e : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hs : (∑ i, x i)=1)
    (hq : (∑ i, y i)=q) (q₀ : 1/10 ≤ q) (q₁ : q ≤ 11/25)
    (ht : 0 ≤ t) (ht' : t ≤ q/3)
    (h₀ : e ≤ coarse x y t - (2*(1+q)-t)*t/3)
    (h₁ : e ≤ coarse x y t - (2*(1+q)-t)*t/3 +
      (∑ i, x i*y i)/2 + q^2/4-q/3) : e ≤ 0 := by
  let δ := fun i : Fin 3 => max (-(x i+y i-x (i+1))) 0
  let D := ∑ i, δ i
  have hd : 0 ≤ D := sum_nonneg fun i _ => le_max_right _ _
  have hrow (i : Fin 3) :
      triangleBound (x i+y i) (x (i+1)) t ≤ (x (i+1)-δ i)*t := by
    rcases le_total (x i+y i) (x (i+1)) with he|he
    · have hw := tri_support _ _ _ _ (add_nonneg (hx i) (hy i)) (hx (i+1)) ht
        (add_nonneg (hx i) (hy i))
      rw [sub_self, max_self, zero_mul, add_zero] at hw
      rw [show δ i = -(x i+y i-x (i+1)) by exact max_eq_left (show 0 ≤ -(x i+y i-x (i+1)) by linarith)]
      linarith
    · have hw := tri_support _ _ _ _ (add_nonneg (hx i) (hy i)) (hx (i+1)) ht (hx (i+1))
      rw [sub_self, max_self, mul_zero, add_zero] at hw
      rw [show δ i = 0 by exact max_eq_right (show -(x i+y i-x (i+1)) ≤ 0 by linarith), sub_zero]
      exact hw
  have H := sum_le_sum (s:=univ) fun i _ => hrow i
  have hsum : (∑ i : Fin 3, x (i+1)) = 1 := by
    rw [Fin.sum_univ_three] at hs ⊢
    change x 1 + x 2 + x 0 = 1
    linarith
  rw [← sum_mul, sum_sub_distrib, hsum] at H
  change coarse x y t ≤ (1-D)*t at H
  by_cases hh : D ≤ (1-2*q+t)/3
  · have hw : (∑ i, x i*y i) ≤ q*(1+2*q+2*D)/3 ∧
        (∑ i, x i*y i) ≤ q/3+q^2/9+q*D/3+D^2/3 := by
      rw [Fin.sum_univ_three] at hs hq
      simp only [D,δ,Fin.sum_univ_three]
      exact width_estimates _ _ _ _ _ _ _ hs hq (hy 0) (hy 1) (hy 2)
    have hp := width_pay q₀ q₁ ht ht' hd hh hw.1 hw.2
    nlinarith only [hp,H,h₁]
  · nlinarith only [h₀,H,mul_le_mul_of_nonneg_left (le_of_not_ge hh) ht]

noncomputable def link (x y : Fin 3 → ℝ) : ℝ := ∑ i, x i*y i

lemma phi_expanded {p t : ℝ} (ht : t ≤ p) : phi p t = (2*p-t)*t/3 := by
  rw [phi, max_eq_left (sub_nonneg.mpr ht)]
  ring

lemma unit_step (root : AllRoots) (large : HighCap) (x y u v : Fin 3 → ℝ)
    (p q s d e : ℝ) (hp : p=1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (huv : ValidUV x u v)
    (hpx : (∑ i, x i) = p) (hqy : (∑ i, y i) = q)
    (hq : 0 < q) (hqhi : 8*q ≤ 5*p)
    (hd : 0 ≤ d) (hs : d ≤ s) (ht : 2*(s+d)+q ≤ 2*p)
    (c₀ : e ≤ coarse x y (s+d) - (2*(p+q)-(s+d))*(s+d)/3)
    (c₁ : e ≤ coarse x y (s+d) - (2*(p+q)-(s+d))*(s+d)/3 +
        link x y/2 + q^2/4 - p*q/3)
    (h₀ : e ≤ selfSum x u v s d + mixSum y u v s d - (2*(p+q)-(s+d))*(s+d)/3)
    (h₁ : e ≤ selfSum x u v s d + mixSum y u v s d - (2*(p+q)-(s+d))*(s+d)/3 +
        link x y/2 + q^2/4 - p*q/3)
    (h₂ : e ≤ mixSum y u v s d - 2*q*(s+d)/3 + link x y/2 + q^2/4 - p*q/3) :
    e ≤ 0 := by
  subst p
  have htd : 0 ≤ s+d := by linarith
  by_cases hA : 11/25 ≤ q
  · have h := large x y q (s+d) hx hy hpx hqy hA (by linarith) htd (by linarith)
    rw [phi_expanded (by linarith : s+d ≤ 1+q)] at h
    change coarse x y (s+d) + min 0 (link x y/2 + q^2/4 - q/3) ≤ _ at h
    rcases le_total 0 (link x y/2 + q^2/4 - q/3) with nonneg|nonpos
    · rw [min_eq_left nonneg] at h
      linarith only [h,c₀]
    · rw [min_eq_right nonpos] at h
      linarith only [h,c₁]
  by_cases hB : q ≤ 1/10
  · have h := small_all root hx hpx hB hd hs (by linarith)
    exact h y u v hy hqy huv e h₀ h₁ h₂
  by_cases hC : s+d ≤ q/3
  · exact small_t hx hy hpx hqy (by linarith) (by linarith) htd hC c₀
      (by unfold link at c₁; linarith only [c₁])
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) x
    Finset.univ_nonempty
  have hrot : ∀ i, rot a x i ≤ rot a x 0 := by
    intro i
    simpa [rot] using ha (a+i) (mem_univ _)
  have h := middle_bound root (x:=rot a x) (q:=q) (fun i => hx (a+i))
    ((sum_rot a x).trans hpx) hrot (by linarith) (by linarith) hd hs
    (by linarith) (by linarith)
  exact bound_rotate a h y u v hy hqy huv e h₀ h₁ h₂

noncomputable def scale (k : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => k*x i

lemma scale_total (k : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, scale k x i) = k * (∑ i, x i) := by
  unfold scale
  rw [mul_sum]

lemma scale_link (k : ℝ) (x y : Fin 3 → ℝ) :
    link (scale k x) (scale k y) = k^2 * link x y := by
  unfold link
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp [scale]
  ring

lemma scale_coarse {k : ℝ} (hk : 0 ≤ k) (x y : Fin 3 → ℝ) (t : ℝ) :
    coarse (scale k x) (scale k y) (k*t) = k^2 * coarse x y t := by
  unfold coarse
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [scale, ← mul_add, tri_scale hk]

lemma scale_self {k : ℝ} (hk : 0 ≤ k) (x u v : Fin 3 → ℝ) (s d : ℝ) :
    selfSum (scale k x) (scale k u) (scale k v) (k*s) (k*d) =
      k^2 * selfSum x u v s d := by
  unfold selfSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [selfTerm, scale, tri_scale hk, mul_add]

lemma scale_mix {k : ℝ} (hk : 0 ≤ k) (y u v : Fin 3 → ℝ) (s d : ℝ) :
    mixSum (scale k y) (scale k u) (scale k v) (k*s) (k*d) =
      k^2 * mixSum y u v s d := by
  unfold mixSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mixTerm, scale, tri_scale hk, mul_add]

lemma general_step (root : AllRoots) (large : HighCap) (x y u v : Fin 3 → ℝ)
    (p q s d e : ℝ) (hp : 0 < p)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (huv : ValidUV x u v)
    (hpx : (∑ i, x i) = p) (hqy : (∑ i, y i) = q)
    (hq : 0 < q) (hqhi : 8*q ≤ 5*p)
    (hd : 0 ≤ d) (hs : d ≤ s) (ht : 2*(s+d)+q ≤ 2*p)
    (c₀ : e ≤ coarse x y (s+d) - (2*(p+q)-(s+d))*(s+d)/3)
    (c₁ : e ≤ coarse x y (s+d) - (2*(p+q)-(s+d))*(s+d)/3 +
        link x y/2 + q^2/4 - p*q/3)
    (h₀ : e ≤ selfSum x u v s d + mixSum y u v s d - (2*(p+q)-(s+d))*(s+d)/3)
    (h₁ : e ≤ selfSum x u v s d + mixSum y u v s d - (2*(p+q)-(s+d))*(s+d)/3 +
        link x y/2 + q^2/4 - p*q/3)
    (h₂ : e ≤ mixSum y u v s d - 2*q*(s+d)/3 + link x y/2 + q^2/4 - p*q/3) :
    e ≤ 0 := by
  let k := p⁻¹
  have hk : 0 < k := inv_pos.mpr hp
  have hk₂ : 0 < k^2 := by positivity
  have hvalid : ValidUV (scale k x) (scale k u) (scale k v) := by
    refine ⟨fun i => mul_nonneg hk.le (huv.1 i), fun i => mul_nonneg hk.le (huv.2.1 i), ?_⟩
    intro i
    dsimp [scale]
    rw [← mul_add, huv.2.2]
  suffices hh : k^2 * e ≤ 0 by
    by_contra! he
    exact (not_lt_of_ge hh) (mul_pos hk₂ he)
  have hterm : k*s+k*d = k*(s+d) := by ring
  refine unit_step root large (scale k x) (scale k y) (scale k u) (scale k v)
    (k*p) (k*q) (k*s) (k*d) (k^2*e) (inv_mul_cancel₀ hp.ne')
    (fun i => mul_nonneg hk.le (hx i)) (fun i => mul_nonneg hk.le (hy i)) hvalid
    (by rw [scale_total,hpx]) (by rw [scale_total,hqy]) (mul_pos hk hq) ?_
    (mul_nonneg hk.le hd) (mul_le_mul_of_nonneg_left hs hk.le) ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [mul_le_mul_of_nonneg_left hqhi hk.le]
  · nlinarith only [mul_le_mul_of_nonneg_left ht hk.le]
  · rw [hterm, scale_coarse hk.le]
    nlinarith only [mul_le_mul_of_nonneg_left c₀ hk₂.le]
  · rw [hterm, scale_coarse hk.le, scale_link]
    nlinarith only [mul_le_mul_of_nonneg_left c₁ hk₂.le]
  · rw [scale_self hk.le, scale_mix hk.le]
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hk₂.le]
  · rw [scale_self hk.le, scale_mix hk.le, scale_link]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hk₂.le]
  · rw [scale_mix hk.le, scale_link]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hk₂.le]

theorem parity_numbers_of_roots (root : AllRoots) (cyc : CyclicCap) (high : HighCap) :
    ParityNumbers := by
  intro x y u w p q s d v r c₀ c₁ c₂ hx hy hu hw hpx hqy hvu hq hqp hd hs hv
    hr hr' hr₀ hc₂ hall hc h₀ h₁
  have hp : 0 < p := hq.trans_le hqp
  have ht : 0 ≤ s+d := by linarith
  by_cases h : 2*(p+q-(s+d)-v) ≤ 3*q ∨ 10*p ≤ 16*q
  · have hcy := cyc x y p q (s+d) v hx hy hpx hqy hqp ht hv h
    linarith only [hcy,hall,hr]
  obtain ⟨hL,hQ⟩ := not_or.mp h
  have hL' := not_le.mp hL
  have hQ' := not_le.mp hQ
  have htd : s+d ≤ p := by linarith
  have htv : s+d+v ≤ p+q := by linarith
  rw [phi_expanded htd] at hr₀
  have e : r+c₀+c₁-(2*(p+q)-(s+d))*(s+d)/3-3 ≤ 0 := by
    refine general_step root high x y u w p q s d _ hp hx hy ⟨hu,hw,hvu⟩
      hpx hqy hq (by linarith) hd hs (by linarith) ?_ ?_ ?_ ?_ ?_
    · unfold coarse
      linarith only [hc,hr]
    · unfold coarse link
      linarith only [hc,hr']
    · unfold selfSum mixSum selfTerm mixTerm
      linarith only [h₀,h₁,hr]
    · unfold selfSum mixSum selfTerm mixTerm link
      linarith only [h₀,h₁,hr']
    · unfold mixSum mixTerm link
      nlinarith only [hr₀,h₁]
  rw [phi_expanded htv]
  nlinarith only [e,hc₂,mul_nonneg hv (show 0 ≤ 2*p-q-2*(s+d)-v by linarith)]

end Affine013.Cert

namespace Affine013.Cert

theorem all_roots_of_seen (h : AllSeen) : AllRoots := by
  intro small side diag hd p
  obtain ⟨tree, ht⟩ := h small side diag hd p
  exact checked_covers small _ tree ht

end Affine013.Cert
