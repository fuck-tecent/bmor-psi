import Mathlib

namespace U4TransferDilationPFR

open Finset
open scoped Classical
noncomputable section

variable {A B C D₁ : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D₁]

-- F01. Finite mass functions. Only the sample type needs a finite enumeration.
structure Dist (A : Type) [Fintype A] where
  mass : A → ℝ
  nn : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

instance : CoeFun (Dist A) (fun _ => A → ℝ) := ⟨Dist.mass⟩

namespace Dist

theorem ext {q r : Dist A} (h : ∀ x, q x = r x) : q = r := by
  cases q
  cases r
  congr
  exact funext h

variable (q : Dist A) (r : Dist B)

def avg (f : A → ℝ) := ∑ x, q x * f x

@[simp] lemma avg_const (c : ℝ) : q.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, q.total, one_mul]

lemma avg_add (f g : A → ℝ) :
    q.avg (fun a => f a + g a) = q.avg f + q.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub (f g : A → ℝ) :
    q.avg (fun a => f a - g a) = q.avg f - q.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_scale (c : ℝ) (f : A → ℝ) :
    q.avg (fun a => c * f a) = c * q.avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma avg_comm (f : A → B → ℝ) :
    q.avg (fun a => r.avg (f a)) = r.avg (fun b => q.avg (fun a => f a b)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : q.avg f ≤ q.avg g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (q.nn a)

lemma avg_congr {f g : A → ℝ} (h : ∀ a, 0 < q a → f a = g a) :
    q.avg f = q.avg g := by
  refine sum_congr rfl fun a _ => ?_
  rcases (q.nn a).eq_or_lt with ha|ha
  · simp [← ha]
  · rw [h a ha]

lemma support : ∃ x, 0 < q x := by
  by_contra! hn
  have := sum_nonpos (s := (univ : Finset A)) (fun x _ => hn x)
  rw [q.total] at this
  norm_num at this

def point (a : A) : Dist A where
  mass x := if a = x then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

def uniform (A : Type) [Fintype A] [Nonempty A] : Dist A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
    simp [hc]

def prod : Dist (A × B) where
  mass x := q x.1 * r x.2
  nn _ := mul_nonneg (q.nn _) (r.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, r.total, mul_one, q.total]

@[simp] lemma prod_val (a : A) (b : B) : q.prod r (a,b) = q a * r b := rfl

lemma avg_prod (f : A × B → ℝ) :
    (q.prod r).avg f = q.avg (fun a => r.avg (fun b => f (a,b))) := by
  simp only [avg, Fintype.sum_prod_type, prod_val, mul_sum, mul_assoc]

def push (f : A → B) : Dist B where
  mass b := ∑ a, if f a = b then q a else 0
  nn b := sum_nonneg fun a _ => by split <;> simp [q.nn]
  total := by
    rw [sum_comm]
    simpa using q.total

lemma push_val (f : A → B) (b : B) :
    q.push f b = ∑ a, if f a = b then q a else 0 := rfl

lemma avg_push (f : A → B) (g : B → ℝ) :
    (q.push f).avg g = q.avg (fun a => g (f a)) := by
  simp only [avg, push_val, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

lemma test {q r : Dist A} (h : ∀ f, q.avg f = r.avg f) : q = r := by
  apply Dist.ext
  rintro a
  simpa [avg] using h (fun x => if a = x then 1 else 0)

@[simp] lemma push_id : q.push id = q := test fun f => q.avg_push _ f

lemma push_push (f : A → B) (g : B → C) :
    (q.push f).push g = q.push (fun a => g (f a)) := by
  apply test
  intro w
  simp only [avg_push]

lemma push_congr {f g : A → B} (h : ∀ a, 0 < q a → f a = g a) :
    q.push f = q.push g := by
  apply test
  intro w
  rw [avg_push, avg_push]
  exact q.avg_congr fun a ha => congrArg w (h a ha)

lemma push_equiv (f : A ≃ B) (x : A) : q.push f (f x) = q x := by
  simp [push_val, f.injective.eq_iff]

lemma push_prod (f : A → C) (g : B → D₁) :
    (q.prod r).push (fun x => (f x.1,g x.2)) = (q.push f).prod (r.push g) := by
  apply test
  intro w
  simp only [avg_push, avg_prod]

@[simp] lemma fst_prod : (q.prod r).push Prod.fst = q := by
  apply test
  intro w
  simp only [avg_push, avg_prod, avg_const]

@[simp] lemma snd_prod : (q.prod r).push Prod.snd = r := by
  apply test
  intro w
  simp only [avg_push, avg_prod, avg_const]

lemma sum_fst (m : Dist (A × B)) (a : A) :
    m.push Prod.fst a = ∑ b, m (a,b) := by
  rw [push_val, Fintype.sum_prod_type]
  rw [sum_comm]
  simp

lemma sum_snd (m : Dist (A × B)) (b : B) :
    m.push Prod.snd b = ∑ a, m (a,b) := by
  rw [push_val, Fintype.sum_prod_type]
  simp

lemma mass_le_fst (m : Dist (A × B)) (a : A) (b : B) :
    m (a,b) ≤ m.push Prod.fst a := by
  rw [sum_fst]
  exact single_le_sum (f := fun x => m (a,x)) (fun _ _ => m.nn _) (mem_univ b)

lemma mass_le_snd (m : Dist (A × B)) (a : A) (b : B) :
    m (a,b) ≤ m.push Prod.snd b := by
  rw [sum_snd]
  exact single_le_sum (f := fun x => m (x,b)) (fun _ _ => m.nn _) (mem_univ a)

-- F02. The default point is relevant only on rows of mass zero.
def fiber (m : Dist (A × B)) (a : A) (b₀ : B) : Dist B :=
  if h : 0 < m.push Prod.fst a then
    { mass := fun b => m (a,b) / m.push Prod.fst a
      nn := fun _ => div_nonneg (m.nn _) h.le
      total := by
        rw [← sum_div, ← sum_fst, div_self h.ne'] }
  else point b₀

lemma fiber_mul (m : Dist (A × B)) (a : A) (b₀ b : B) :
    m.push Prod.fst a * m.fiber a b₀ b = m (a,b) := by
  unfold fiber
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have hz := le_antisymm (not_lt.mp h) ((m.push Prod.fst).nn a)
    have hz' := le_antisymm ((m.mass_le_fst a b).trans (not_lt.mp h)) (m.nn _)
    rw [hz, zero_mul, hz']

def join (k : A → Dist B) : Dist (A × B) where
  mass x := q x.1 * k x.1 x.2
  nn _ := mul_nonneg (q.nn _) ((k _).nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, total, mul_one]

@[simp] lemma join_val (k : A → Dist B) (a : A) (b : B) :
    q.join k (a,b) = q a * k a b := rfl

lemma avg_join (k : A → Dist B) (w : A × B → ℝ) :
    (q.join k).avg w = q.avg (fun a => (k a).avg (fun b => w (a,b))) := by
  simp only [avg, Fintype.sum_prod_type, join_val, mul_assoc, mul_sum]

lemma restore (m : Dist (A × B)) (b₀ : B) :
    (m.push Prod.fst).join (fun a => m.fiber a b₀) = m := by
  apply Dist.ext
  rintro ⟨a,b⟩
  exact m.fiber_mul a b₀ b

-- F03. All internal entropies use natural logarithms.
def H := ∑ a, Real.negMulLog (q a)

lemma H_join (k : A → Dist B) :
    (q.join k).H = q.H + q.avg (fun a => (k a).H) := by
  unfold H avg
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  simp only [join_val, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    total, one_mul]

lemma H_prod : (q.prod r).H = q.H + r.H := by
  change (q.join (fun _ => r)).H = _
  rw [H_join, avg_const]

lemma H_chain (m : Dist (A × B)) (b₀ : B) :
    m.H = (m.push Prod.fst).H + (m.push Prod.fst).avg (fun a => (m.fiber a b₀).H) := by
  simpa only [restore] using (m.push Prod.fst).H_join (fun a => m.fiber a b₀)

lemma H_equiv (f : A ≃ B) : (q.push f).H = q.H := by
  unfold H
  rw [← Equiv.sum_comp f]
  simp only [push_equiv]

lemma H_nonneg : 0 ≤ q.H := by
  refine sum_nonneg fun a _ => Real.negMulLog_nonneg (q.nn _) ?_
  calc
    _ ≤ ∑ x, q x := single_le_sum (fun x _ => q.nn x) (mem_univ a)
    _ = _ := q.total

lemma H_uniform [Nonempty A] : (uniform A).H = Real.log (Fintype.card A) := by
  have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [H, uniform, Real.negMulLog_def, Real.log_inv, hn]

end Dist

namespace Dist

-- F04. Pointwise relative entropy remainder with a strict equality test.
def gap (x y : ℝ) := y - x - Real.negMulLog x - x * Real.log y

lemma gap_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) (hne : x ≠ y) : 0 < gap x y := by
  rcases hx.eq_or_lt with h0|hx
  · subst x
    simpa [gap] using (lt_of_le_of_ne hy hne)
  have ht := Real.log_lt_sub_one_of_pos (div_pos (h hx) hx)
    (fun he => hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
  rw [Real.log_div (h hx).ne' hx.ne'] at ht
  have h' := (lt_sub_iff_add_lt.mp ht)
  rw [lt_div_iff₀ hx] at h'
  unfold gap Real.negMulLog
  nlinarith

lemma gap_nn {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) : 0 ≤ gap x y := by
  by_cases he : x = y
  · subst y
    simp [gap, Real.negMulLog_def]
  · exact (gap_strict hx hy h he).le

lemma avg_log (q : Dist A) :
    q.avg (fun a => Real.log (q a)) = -q.H := by
  simp [avg, H, Real.negMulLog_def, sum_neg_distrib]

variable (m : Dist (A × B))

def independent := (m.push Prod.fst).prod (m.push Prod.snd)

lemma abscont (x : A × B) (hx : 0 < m x) : 0 < m.independent x :=
  mul_pos (hx.trans_le (m.mass_le_fst _ _)) (hx.trans_le (m.mass_le_snd _ _))

lemma cross :
    m.avg (fun x => Real.log (m.independent x)) =
    -(m.push Prod.fst).H + -(m.push Prod.snd).H := by
  rw [← avg_log, ← avg_log, avg_push, avg_push, ← avg_add]
  apply avg_congr
  intro x hx
  exact Real.log_mul (hx.trans_le (m.mass_le_fst _ _)).ne'
    (hx.trans_le (m.mass_le_snd _ _)).ne'

lemma gap_sum :
    ∑ x, gap (m x) (m.independent x) =
    (m.push Prod.fst).H + (m.push Prod.snd).H - m.H := by
  calc
    _ = (∑ x, m.independent x) - (∑ x, m x) - m.H -
        m.avg (fun x => Real.log (m.independent x)) := by
      simp only [gap, H, avg, sum_sub_distrib]
    _ = _ := by rw [total, total, cross]; ring

lemma H_subadd : m.H ≤ (m.push Prod.fst).H + (m.push Prod.snd).H := by
  rw [← sub_nonneg, ← gap_sum]
  exact sum_nonneg fun x _ => gap_nn (m.nn x) (m.independent.nn x) (m.abscont x)

lemma entropy_eq_independent
    (he : m.H = (m.push Prod.fst).H + (m.push Prod.snd).H) : m = m.independent := by
  apply Dist.ext
  rintro x
  by_contra h
  have h1 := gap_strict (m.nn x) (m.independent.nn x) (m.abscont x) h
  have h2 := single_le_sum (s := univ) (f := fun y => gap (m y) (m.independent y))
    (fun y _ => gap_nn (m.nn y) (m.independent.nn y) (m.abscont y)) (mem_univ x)
  rw [gap_sum, he] at h2
  linarith

lemma H_mix (q : Dist A) (k : A → Dist B) :
    q.avg (fun a => (k a).H) ≤ ((q.join k).push Prod.snd).H := by
  have h := (q.join k).H_subadd
  have hf : (q.join k).push Prod.fst = q := by
    apply Dist.ext
    rintro a
    rw [sum_fst]
    simp only [join_val, ← mul_sum, total, mul_one]
  rw [hf, H_join] at h
  exact le_of_add_le_add_left h

lemma H_bound [Nonempty A] (q : Dist A) : q.H ≤ Real.log (Fintype.card A) := by
  let r := uniform A
  have h : 0 ≤ ∑ x, gap (q x) (r x) := by
    refine sum_nonneg fun x _ => gap_nn (q.nn _) (r.nn _) fun _ => ?_
    change 0 < (Fintype.card A : ℝ)⁻¹
    positivity
  have he : (∑ x, q x * Real.log (r x)) = -Real.log (Fintype.card A) := by
    change (∑ x, q x * Real.log ((Fintype.card A : ℝ)⁻¹)) = _
    rw [← sum_mul, total, one_mul, Real.log_inv]
  simp only [gap, sum_sub_distrib, total, he] at h
  unfold H
  linarith

lemma H_injection (q : Dist A) (f : A → B) (hf : Function.Injective f) :
    (q.push f).H = q.H := by
  unfold H
  rw [← sum_subset (subset_univ (univ.image f)) (by
    intro b _ hb
    have hn : ∀ a, f a ≠ b := by simpa using hb
    simp [push_val, hn])]
  rw [sum_image hf.injOn]
  simp [push_val, hf.eq_iff]

end Dist

variable {G : Type} [Fintype G] [AddCommGroup G]

namespace Dist

variable (X Y : Dist G)

-- F07. Differences use independent copies, including when the inputs coincide.
def diff := (X.prod Y).push (fun z => z.1 - z.2)

def d := (X.diff Y).H - (X.H + Y.H) / 2

def leftPair (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun z := (z.1 - z.2, z.2)
  invFun z := (z.1 + z.2, z.2)
  left_inv z := by simp
  right_inv z := by simp

def rightPair (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun z := (z.1 - z.2, z.1)
  invFun z := (z.2, z.2 - z.1)
  left_inv z := by simp
  right_inv z := by simp

lemma left_info :
    ((X.prod Y).push (leftPair G)).independent = (X.diff Y).prod Y := by
  unfold independent
  rw [push_push, push_push]
  exact congrArg (prod (X.diff Y)) (snd_prod X Y)

lemma right_info :
    ((X.prod Y).push (rightPair G)).independent = (X.diff Y).prod X := by
  unfold independent
  rw [push_push, push_push]
  exact congrArg (prod (X.diff Y)) (fst_prod X Y)

lemma H_ind (m : Dist (A × B)) : m.independent.H =
    (m.push Prod.fst).H + (m.push Prod.snd).H := H_prod _ _

lemma diff_left : X.H ≤ (X.diff Y).H := by
  have h := ((X.prod Y).push (leftPair G)).H_subadd
  rw [← H_ind, left_info, H_prod, H_equiv, H_prod] at h
  exact le_of_add_le_add_right h

lemma diff_right : Y.H ≤ (X.diff Y).H := by
  have h := ((X.prod Y).push (rightPair G)).H_subadd
  rw [← H_ind, right_info, H_prod, H_equiv, H_prod] at h
  linarith

lemma d_nn : 0 ≤ X.d Y := by
  unfold d
  linarith [X.diff_left Y, X.diff_right Y]

lemma d_symm : X.d Y = Y.d X := by
  have hd : (X.diff Y).push (Equiv.neg G) = Y.diff X := by
    apply test
    intro w
    simp only [diff, avg_push, avg_prod, Equiv.neg_apply, neg_sub]
    exact avg_comm X Y _
  unfold d
  rw [← hd, H_equiv, add_comm X.H]

lemma zero_ind (h : X.d Y = 0) :
    (∀ y, 0 < Y y → ∀ x, X x = X.diff Y (x-y)) ∧
    (∀ x, 0 < X x → ∀ y, Y y = X.diff Y (x-y)) := by
  have h₁ := X.diff_left Y
  have h₂ := X.diff_right Y
  unfold d at h
  constructor
  · intro y hy x
    have he := ((X.prod Y).push (leftPair G)).entropy_eq_independent (by
      rw [← H_ind, left_info, H_equiv, H_prod, H_prod]
      linarith)
    rw [left_info] at he
    apply mul_right_cancel₀ hy.ne'
    exact ((X.prod Y).push_equiv (leftPair G) (x,y)).symm.trans
      (congrArg (fun m : Dist (G × G) => m (leftPair G (x,y))) he)
  · intro x hx y
    have he := ((X.prod Y).push (rightPair G)).entropy_eq_independent (by
      rw [← H_ind, right_info, H_equiv, H_prod, H_prod]
      linarith)
    rw [right_info] at he
    apply mul_right_cancel₀ hx.ne'
    rw [mul_comm (Y y)]
    exact ((X.prod Y).push_equiv (rightPair G) (x,y)).symm.trans
      (congrArg (fun m : Dist (G × G) => m (rightPair G (x,y))) he)

def periods : AddSubgroup G where
  carrier := {u | ∀ t, X (t+u) = X t}; add_mem' := by
    intro u v hu hv t
    rw [← add_assoc, hv, hu]
  zero_mem' := by simp
  neg_mem' := by
    intro u hu t
    simpa using (hu (t + -u)).symm

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

def box (W : Submodule (ZMod p) G) : Dist G :=
  (uniform W).push Subtype.val

omit [Fintype G] in
lemma addLeft_val (a b : G) : Equiv.addLeft a b = a+b := rfl

def shift (a : G) := X.push (Equiv.addLeft a)

-- The periods of the first mass function form a subspace over the prime field.
lemma zero_coset (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (h : X.d Y = 0) :
    ∃ (W : Submodule (ZMod p) G) (a : G), X = (box W).shift a := by
  obtain ⟨a,ha⟩ := X.support
  obtain ⟨b,hb⟩ := Y.support
  obtain ⟨u,v⟩ := X.zero_ind Y h
  let W := X.periods.toZModSubmodule p
  have hm (x : G) (hx : 0 < X x) : x - a ∈ W := by
    have hz : 0 < Y (a - (x-b)) := by
      rw [v a ha, sub_sub_cancel, ← u b hb]
      exact hx
    change ∀ t, X (t + (x-a)) = X t
    intro t
    rw [u b hb, u _ hz t]
    congr 1
    abel
  have he (x : G) : X x = if x-a ∈ W then X a else 0 := by
    split
    next hx =>
      change ∀ t, X (t+(x-a)) = X t at hx
      simpa [add_sub_cancel] using hx a
    next hx => exact le_antisymm (not_lt.mp (mt (hm x) hx)) (X.nn x)
  have hf (x : G) :
      X x = (X a * Fintype.card W) * (box W).shift a x := by
    rw [he, shift, box, push_push, push_val]
    simp only [addLeft_val, uniform]
    have hc : (Fintype.card W : ℝ) ≠ 0 := by positivity
    split
    next hx =>
      rw [sum_eq_single (⟨x-a,hx⟩ : W)]
      · simp [hc]
      · intro y _ hy
        exact ite_eq_right (fun h' => hy (Subtype.ext (by
          have : (y : G) = x - a := by rw [← h']; abel
          exact this)))
      · simp
    next hx =>
      rw [sum_eq_zero, mul_zero]
      intro y _
      exact ite_eq_right (fun h' => hx (by rw [← h', add_sub_cancel_left]; exact y.property))
  have hc := congrArg (fun f : G → ℝ => ∑ x, f x) (funext hf)
  change (∑ x, X x) = ∑ x, (X a * Fintype.card W) * (box W).shift a x at hc
  rw [← mul_sum, total, total, mul_one] at hc
  exact ⟨W,a,Dist.ext (fun x => by rw [hf x, ← hc, one_mul])⟩

lemma diff_shift (a : G) :
    X.diff (Y.shift a) = (X.diff Y).push (Equiv.subRight a) := by
  apply test
  intro w
  simp only [diff, shift, avg_push, avg_prod, addLeft_val, Equiv.subRight_apply]
  simp [sub_add_eq_sub_sub, sub_right_comm]

lemma d_shift (a : G) : X.d (Y.shift a) = X.d Y := by
  rw [d, diff_shift, H_equiv, shift, H_equiv]
  rfl

end Dist

def rawH (μ : A → ℝ) := ∑ x, Real.negMulLog (μ x)

def rawPush (μ : A → ℝ) (f : A → B) (b : B) :=
  ∑ a, if f a = b then μ a else 0

def rawDist (μ ν : G → ℝ) : ℝ :=
  rawH (rawPush (fun z : G × G => μ z.1 * ν z.2) (fun z => z.1 - z.2)) -
    (rawH μ + rawH ν) / 2

section
variable {T : Type} [TopologicalSpace T]

lemma cont_H {f : T → A → ℝ} (hf : ∀ a, Continuous fun t => f t a) :
    Continuous fun t => rawH (f t) :=
  continuous_finsetSum _ fun a _ => Real.continuous_negMulLog.comp (hf a)

omit [Fintype B] in
lemma cont_push {f : T → A → ℝ} (hf : ∀ a, Continuous fun t => f t a)
    (g : A → B) (b : B) : Continuous fun t => rawPush (f t) g b := by
  apply continuous_finsetSum
  intro a _
  by_cases he : g a = b
  · simp only [he, ite_true]; exact hf a
  · simp only [he, ite_false]; exact continuous_const

lemma cont_d {f g : T → G → ℝ} (hf : ∀ a, Continuous fun t => f t a)
    (hg : ∀ a, Continuous fun t => g t a) :
    Continuous fun t => rawDist (f t) (g t) :=
  (cont_H (cont_push (fun a : G × G => (hf a.1).mul (hg a.2))
    (fun z => z.1 - z.2))).sub (((cont_H hf).add (cont_H hg)).div_const _)

end

-- E02. Compactness is used only to optimize over pairs of finite mass functions.
def simplex (A : Type) [Fintype A] : Set (A → ℝ) :=
  {f | (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1}

lemma compact_simplex (A : Type) [Fintype A] : IsCompact (simplex A) := by
  refine (isCompact_Icc (a := (0 : A → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have hc : Continuous (fun f : A → ℝ => ∑ a, f a) :=
      continuous_finsetSum _ fun a _ => continuous_apply a
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq hc continuous_const)
  · intro f hf
    refine ⟨hf.1, fun a => ?_⟩
    calc
      f a ≤ ∑ x, f x := single_le_sum (fun x _ => hf.1 x) (mem_univ a)
      _ = 1 := hf.2

namespace Dist

variable (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
variable (X Y Z : Dist G)

-- Average over nonzero scalars, represented by the units of the prime field.
def D : ℝ :=
  (uniform (ZMod p)ˣ).avg fun a => X.d (Y.push fun x => (a : ZMod p) • x)

lemma D_nn : 0 ≤ D p X Y :=
  sum_nonneg fun a _ => mul_nonneg ((uniform (ZMod p)ˣ).nn a) (d_nn _ _)

lemma D_zero (hz : D p X Y = 0) : X.d Y = 0 := by
  have hu : 0 < uniform (ZMod p)ˣ 1 := by
    change 0 < (Fintype.card (ZMod p)ˣ : ℝ)⁻¹
    positivity
  have h := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun a : (ZMod p)ˣ => uniform (ZMod p)ˣ a *
      X.d (Y.push fun x => (a : ZMod p) • x))
    (fun a _ => mul_nonneg ((uniform _).nn a) (d_nn _ _))).mp hz 1 (mem_univ _)
  have h1 : Y.push (fun x => ((1 : (ZMod p)ˣ) : ZMod p) • x) = Y := by
    simp only [Units.val_one, one_smul]; exact Y.push_id
  rw [h1] at h
  exact (mul_eq_zero.mp h).resolve_left hu.ne'

def Invar : Prop := ∀ a : ZMod p, a ≠ 0 → ∀ x, X (a • x) = X x

lemma D_invar (h : Invar p Y) : D p X Y = X.d Y := by
  unfold D
  conv => rhs; rw [← (uniform (ZMod p)ˣ).avg_const (X.d Y)]
  apply avg_congr
  intro a _
  have he : Y.push (fun x => (a : ZMod p) • x) = Y := by
    apply Dist.ext
    rintro y
    let e : G ≃ G := Equiv.smulRight a.ne_zero
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (Y.push_equiv e x).trans (h a a.ne_zero x).symm
  rw [he]

def loss (b : ℝ) (R X Y : Dist G) : ℝ := (R.d X + R.d Y) / 2 + b * D p X Y

lemma min_loss (R : Dist G) (b : ℝ) :
    ∃ X Y : Dist G, ∀ U V : Dist G, loss p b R X Y ≤ loss p b R U V := by
  let F := fun z : (G → ℝ) × (G → ℝ) =>
    (rawDist R z.1 + rawDist R z.2) / 2 + b *
      (uniform (ZMod p)ˣ).avg fun a =>
        rawDist z.1 (rawPush z.2 (fun x => (a : ZMod p) • x))
  have c₁ (x : G) : Continuous fun z : (G → ℝ) × (G → ℝ) => z.1 x :=
    (continuous_apply x).comp continuous_fst
  have c₂ (x : G) : Continuous fun z : (G → ℝ) × (G → ℝ) => z.2 x :=
    (continuous_apply x).comp continuous_snd
  have c₀ (x : G) : Continuous fun _ : (G → ℝ) × (G → ℝ) => R x := continuous_const
  have hc : Continuous F := by
    refine (((cont_d c₀ c₁).add (cont_d c₀ c₂)).div_const _).add
      (continuous_const.mul (continuous_finsetSum _ fun a _ => ?_))
    exact continuous_const.mul (cont_d c₁ (cont_push c₂ (fun x => (a : ZMod p) • x)))
  have hm : R.mass ∈ simplex G := ⟨R.nn,R.total⟩
  obtain ⟨⟨f,g⟩,⟨hf,hg⟩,he⟩ :=
    ((compact_simplex G).prod (compact_simplex G)).exists_isMinOn
      ⟨(R.mass,R.mass),hm,hm⟩ hc.continuousOn
  exact ⟨⟨f,hf.1,hf.2⟩,⟨g,hg.1,hg.2⟩,fun U V =>
    he (a := (U.mass,V.mass)) ⟨⟨U.nn,U.total⟩,⟨V.nn,V.total⟩⟩⟩

end Dist

open U4TransferDilationPFR.Dist

abbrev Space (p n : ℕ) := Fin n → ZMod p

def unifSubspace {p n : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Space p n)) : Space p n → ℝ := (box W).mass

-- The public distance is in base p.
def ruzsaDist_p {p n : ℕ} [Fact p.Prime] (X Y : Space p n → ℝ) :=
  rawDist X Y / Real.log p

def PFRBound (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (R : Dist G) :=
  ∃ W : Submodule (ZMod p) G, R.d (box W) ≤ (2 : ℝ)^200 * R.d R

lemma export_bound {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (R : Dist (Space p n))
    (h : PFRBound p R) :
    ∃ W : Submodule (ZMod p) (Space p n),
      ruzsaDist_p R (unifSubspace W) ≤ (2 : ℝ)^200 * ruzsaDist_p R R := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  unfold ruzsaDist_p
  rw [← mul_div_assoc]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_le_div_of_nonneg_right hW (Real.log_pos hp1).le

lemma loss_zero_case (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (R X Y : Dist G) (h : D p X Y = 0)
    (h' : loss p (2^199) R X Y ≤ (2 : ℝ)^200 * R.d R) :
    PFRBound p R := by
  have hz := D_zero p X Y h
  unfold loss at h'
  rw [h, mul_zero, add_zero] at h'
  rcases le_total (R.d X) (R.d Y) with hl|hl
  · obtain ⟨W,a,he⟩ := X.zero_coset Y p hz
    refine ⟨W,?_⟩
    rw [he, d_shift] at h' hl
    linarith
  · obtain ⟨W,a,he⟩ := Y.zero_coset X p ((Y.d_symm X).trans hz)
    refine ⟨W,?_⟩
    rw [he, d_shift] at h' hl
    linarith

lemma positive_extremizer (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (R : Dist G) (hi : Invar p R) (hn : ¬ PFRBound p R) :
    ∃ X Y : Dist G, 0 < D p X Y ∧
      ∀ U V : Dist G, loss p (2^199) R X Y ≤ loss p (2^199) R U V := by
  obtain ⟨X,Y,hm⟩ := min_loss p R (2^199)
  refine ⟨X,Y,?_,hm⟩
  rcases (D_nn p X Y).eq_or_lt with he|he
  · exfalso
    apply hn
    apply loss_zero_case p R X Y he.symm
    refine (hm R R).trans ?_
    rw [loss, D_invar p R R hi]
    linarith [R.d_nn R]
  · exact he

lemma dilation_invariant_pfr_zero {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (X0 : Space p n → ℝ) (hn : ∀ x, 0 ≤ X0 x) (ht : ∑ x, X0 x = 1)
    (hz : ruzsaDist_p X0 X0 = 0) :
    ∃ W : Submodule (ZMod p) (Space p n),
      ruzsaDist_p X0 (unifSubspace W) ≤ (2 : ℝ)^200 * ruzsaDist_p X0 X0 := by
  let R : Dist (Space p n) := ⟨X0,hn,ht⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h : R.d R = 0 := (div_eq_zero_iff.mp hz).resolve_right (Real.log_pos hp1).ne'
  obtain ⟨W,a,he⟩ := R.zero_coset R p h
  have hh : R.d (box W) = 0 := by rw [← R.d_shift (box W) a, ← he, h]
  apply export_bound hp R
  exact ⟨W,by rw [h, hh, mul_zero]⟩

namespace Polar

-- P01. Each matrix acts on two coordinates and permutes the finite labels.
abbrev GLtwo (p : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod p)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

def act (M : GLtwo p) (v : G × G) : G × G :=
  (M.val 0 0 • v.1 + M.val 0 1 • v.2, M.val 1 0 • v.1 + M.val 1 1 • v.2)

omit [Fintype G] in
@[simp] lemma act_one (v : G × G) : act (1 : GLtwo p) v = v := by
  simp [act]

omit [Fintype G] in
lemma act_mul (M L : GLtwo p) (v : G × G) : act (M*L) v = act M (act L v) := by
  ext <;> simp only [act, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    mul_smul, add_smul, smul_add] <;> abel

omit [Fintype G] in
lemma act_add (M : GLtwo p) (u v : G × G) : act M (u+v) = act M u + act M v := by
  ext <;> simp [act, smul_add] <;> abel

def lin (M : GLtwo p) : Equiv.Perm (G × G) where
  toFun := act M
  invFun := act M⁻¹
  left_inv v := by rw [← act_mul, inv_mul_cancel, act_one]
  right_inv v := by rw [← act_mul, mul_inv_cancel, act_one]

abbrev State (T G : Type) [Fintype T] [Fintype G] := Dist (T × G × G)

def Symmetric (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (q : State A G) : Prop :=
  ∀ M : GLtwo p, ∃ σ : Equiv.Perm A, ∀ t v, q (σ t, act M v) = q (t,v)

def start (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (X Y : Dist G) :
    State (GLtwo p) G := (uniform (GLtwo p)).join fun M => (X.prod Y).push (lin M)

lemma start_mass (X Y : Dist G) (R : GLtwo p) (v : G × G) :
    start p X Y (R,v) = (Fintype.card (GLtwo p) : ℝ)⁻¹ * X (act R⁻¹ v).1 * Y (act R⁻¹ v).2 := by
  rw [start, join_val, mul_assoc]
  have hh := (X.prod Y).push_equiv (lin R) ((lin R).symm v)
  rw [Equiv.apply_symm_apply] at hh
  rw [hh]
  rfl

lemma start_symm (X Y : Dist G) : Symmetric p (start p X Y) := by
  intro M
  refine ⟨Equiv.mulLeft M, fun R v => ?_⟩
  change start p X Y (M * R, act M v) = _
  rw [start_mass, start_mass, mul_inv_rev, ← act_mul, inv_mul_cancel_right]

lemma tag_mass {q : State A G} {M : GLtwo p} {σ : Equiv.Perm A}
    (h : ∀ t v, q (σ t, act M v) = q (t,v)) (t : A) :
    q.push Prod.fst (σ t) = q.push Prod.fst t := by
  rw [sum_fst, sum_fst, ← Equiv.sum_comp (lin M : Equiv.Perm (G × G))]
  exact sum_congr rfl fun v _ => h t v

lemma tag_fiber {q : State A G} {M : GLtwo p} {σ : Equiv.Perm A}
    (h : ∀ t v, q (σ t, act M v) = q (t,v)) (t : A) (ht : 0 < q.push Prod.fst t) :
    q.fiber (σ t) 0 = (q.fiber t 0).push (act M) := by
  apply Dist.ext
  rintro v
  obtain ⟨u,rfl⟩ := (lin M : Equiv.Perm (G × G)).surjective v
  refine Eq.trans ?_ ((q.fiber t 0).push_equiv (lin M) u).symm
  apply mul_left_cancel₀ ht.ne'
  conv => lhs; lhs; rw [← tag_mass h t]
  rw [fiber_mul, fiber_mul]
  exact h t u

abbrev Next (T G : Type) := (T × T) × G × G

-- P02. The positive branch stores the sum. The negative branch reveals it.
def plus (q : State A G) : State (Next A G) G :=
  (q.prod q).push fun z => (((z.1.1,z.2.1),0),z.1.2 + z.2.2)

def minus (q : State A G) : State (Next A G) G :=
  (q.prod q).push fun z => (((z.1.1,z.2.1),z.1.2 + z.2.2),z.1.2)

def nextPerm (M : GLtwo p) (σ : Equiv.Perm A) : Equiv.Perm (Next A G) :=
  (σ.prodCongr σ).prodCongr (lin M)

lemma covariant {q : Dist A} (f : A → B) (σ : Equiv.Perm A) (τ : Equiv.Perm B)
    (h : ∀ x, q (σ x) = q x) (hf : ∀ x, f (σ x) = τ (f x)) (y : B) :
    q.push f (τ y) = q.push f y := by
  rw [push_val, push_val, ← Equiv.sum_comp σ]
  simp only [h, hf, τ.injective.eq_iff]

lemma children_symm {q : State A G} (hq : Symmetric p q) :
    Symmetric p (plus q) ∧ Symmetric p (minus q) := by
  have aux (M : GLtwo p) (σ : Equiv.Perm A) (h : ∀ t v, q (σ t, act M v) = q (t,v)) :
      let e := σ.prodCongr (lin M : Equiv.Perm (G × G))
      ∀ x, q.prod q (e.prodCongr e x) = q.prod q x := by
    intro e x
    change q (_, act M _) * q (_, act M _) = q _ * q _
    rw [h,h]
  constructor
  · intro M
    obtain ⟨σ,h⟩ := hq M
    refine ⟨nextPerm M σ, fun t v => ?_⟩
    exact covariant (q := q.prod q) (fun z => (((z.1.1,z.2.1),(0 : G × G)),z.1.2 + z.2.2))
      _ ((nextPerm M σ).prodCongr (lin M)) (aux M σ h) (fun z => by
        simp [nextPerm, lin, act_add]; simp [act]; rfl) (t,v)
  · intro M
    obtain ⟨σ,h⟩ := hq M
    refine ⟨nextPerm M σ, fun t v => ?_⟩
    exact covariant (q := q.prod q) (fun z => (((z.1.1,z.2.1),z.1.2 + z.2.2),z.1.2))
      _ ((nextPerm M σ).prodCongr (lin M)) (aux M σ h) (fun z => by
        simp [nextPerm, lin, act_add]) (t,v)

end Polar

namespace Polar

-- Node and Label are finite at every depth. The laws themselves need no enumeration.
structure Layer (p : ℕ) [Fact p.Prime] (G : Type) [Fintype G]
    [AddCommGroup G] [Module (ZMod p) G] where
  Node : Type
  Label : Type
  [nodes : Fintype Node]
  [labels : Fintype Label]
  [exists_node : Nonempty Node]
  law : Node → State Label G
  symm : ∀ i, Symmetric p (law i)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

instance (L : Layer p G) : Fintype L.Node := L.nodes
instance (L : Layer p G) : Fintype L.Label := L.labels
instance (L : Layer p G) : Nonempty L.Node := L.exists_node

def next (L : Layer p G) : Layer p G where
  Node := L.Node × Bool
  Label := Next L.Label G
  law i := if i.2 then plus (L.law i.1) else minus (L.law i.1)
  symm i := by
    split
    · exact (children_symm (L.symm i.1)).1
    · exact (children_symm (L.symm i.1)).2

def tree (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (X Y : Dist G) : ℕ → Layer p G
  | 0 => {Node := Unit, Label := GLtwo p, law := fun _ => start p X Y,
          symm := fun _ => start_symm X Y}
  | i+1 => next (tree p X Y i)

lemma node_card (X Y : Dist G) (i : ℕ) :
    Fintype.card (tree p X Y i).Node = 2^i := by
  induction i with
  | zero => change Fintype.card Unit = 2^0; decide
  | succ i ih =>
    change Fintype.card ((tree p X Y i).Node × Bool) = _
    rw [Fintype.card_prod, ih, Fintype.card_bool, pow_succ]

end Polar

namespace Walk

variable (q : Dist (A × G × G))

def m (s : A) (y : G) := (q.push (fun v => (v.1,v.2.1))) (s,y)

omit [AddCommGroup G] in
lemma m_sum (s : A) (y : G) : m q s y = ∑ c, q (s,y,c) := by
  have he : q.push (fun v => (v.1,v.2.1)) =
      (q.push (Equiv.prodAssoc A G G).symm).push Prod.fst := by
    rw [push_push]
    rfl
  rw [m,he,sum_fst]
  exact sum_congr rfl fun c _ => q.push_equiv (Equiv.prodAssoc A G G).symm (s,y,c)

omit [AddCommGroup G] in
lemma m_nn (s : A) (y : G) : 0 ≤ m q s y := Dist.nn _ _

omit [AddCommGroup G] in
lemma m_weight (s : A) : ∑ y, m q s y = q.push Prod.fst s := by
  simp only [m_sum, sum_fst, Fintype.sum_prod_type]

def J (s : A) (y z : G) := q (s,y,z-y)

lemma J_sum (s : A) (y : G) : ∑ z, J q s y z = m q s y := by
  rw [m_sum]
  exact Equiv.sum_comp (Equiv.subRight y) (fun c => q (s,y,c))

def edge (s : A) : Dist (G × G) :=
  (q.push (fun v => (v.1,(v.2.1,v.2.1+v.2.2)))).fiber s 0

-- M01. Zero rows of the transition matrix are absorbing.
def K (s : A) (y : G) : Dist G :=
  if h : 0 < m q s y then
    { mass := fun z => J q s y z / m q s y
      nn := fun _ => div_nonneg (q.nn _) h.le
      total := by rw [← sum_div, J_sum, div_self h.ne'] }
  else point y

lemma balance (s : A) (y z : G) : m q s y * K q s y z = J q s y z := by
  rw [K]
  split
  next h => exact mul_div_cancel₀ _ h.ne'
  next h =>
    have h0 := le_antisymm (not_lt.mp h) (m_nn q s y)
    have hz := single_le_sum (f := J q s y) (fun _ _ => q.nn _) (mem_univ z)
    rw [J_sum, h0] at hz
    rw [h0, zero_mul, le_antisymm hz (q.nn _)]

def Reversible : Prop := ∀ s y z, J q s y z = J q s z y

lemma from_shear (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (h : ∀ (s : A) (y c : G) (t a : ZMod p), a ≠ 0 →
      q (s,y,c) = q (s,y+t • c,a • c)) : Reversible q := by
  intro s y z
  simpa [J] using h s y (z-y) 1 (-1) (by simp)

variable {q} (hr : Reversible q)

include hr in
lemma detailed (s : A) (y z : G) : m q s y * K q s y z = m q s z * K q s z y := by
  rw [balance, balance, hr s y z]

include hr in
lemma stationary (s : A) (z : G) :
    ∑ y, m q s y * K q s y z = m q s z := by
  simp only [detailed hr s _ z, ← mul_sum, total, mul_one]

include hr in
lemma no_entry (s : A) (y z : G) (hy : 0 < m q s y) (hz : m q s z = 0) :
    K q s y z = 0 := by
  have h := detailed hr s y z
  rw [hz, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hy.ne'

end Walk

namespace Walk

variable (q : Dist (A × G × G)) (s : A) {n : ℕ}

-- M02. A path with n edges has n + 1 vertices.
def weight (v : Fin (n+1) → G) : ℝ :=
  ∏ i : Fin n, K q s (v i.castSucc) (v i.succ)

lemma weight_nn (v : Fin (n+1) → G) : 0 ≤ weight q s v :=
  prod_nonneg fun _ _ => Dist.nn _ _

lemma weight_step (v : Fin (n+2) → G) :
    weight q s v = K q s (v 0) (v (Fin.succ 0)) *
      weight q s (fun i : Fin (n+1) => v i.succ) := by
  unfold weight
  rw [Fin.prod_univ_succ]
  rfl

def put (y : G) (v : Fin n → G) : Fin (n+1) → G :=
  Fin.cons (α := fun _ => G) y v

omit [Fintype G] [AddCommGroup G] in
@[simp] lemma put_zero (y : G) (v : Fin n → G) : put y v 0 = y := Fin.cons_zero _ _

omit [Fintype G] [AddCommGroup G] in
@[simp] lemma put_succ (y : G) (v : Fin n → G) (i : Fin n) : put y v i.succ = v i :=
  Fin.cons_succ _ _ _

lemma weight_total (n : ℕ) (y : G) :
    ∑ v : Fin n → G, weight q s (put y v) = 1 := by
  induction n generalizing y with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G)), Fintype.sum_prod_type]
    change (∑ x : G, ∑ v : Fin n → G, weight q s (put y (put x v))) = 1
    simp only [weight_step (n := n), put_zero, put_succ, ← mul_sum, ih, mul_one, total]

def ray (n : ℕ) (y : G) : Dist (Fin n → G) where
  mass v := weight q s (put y v)
  nn _ := weight_nn _ _ _
  total := weight_total q s n y

def path (n : ℕ) : Dist (A × (Fin (n+1) → G)) where
  mass z := m q z.1 (z.2 0) * weight q z.1 z.2
  nn _ := mul_nonneg (m_nn _ _ _) (weight_nn _ _ _)
  total := by
    rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ (q.push Prod.fst).total
    apply sum_congr rfl
    intro t _
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G)), Fintype.sum_prod_type]
    change (∑ y : G, ∑ v : Fin n → G, m q t (put y v 0) * weight q t (put y v)) = _
    simp only [put_zero, ← mul_sum, weight_total, mul_one, m_weight]

lemma path_val (v : Fin (n+1) → G) :
    path q n (s,v) = m q s (v 0) * ∏ i : Fin n, K q s (v i.castSucc) (v i.succ) := rfl

lemma path_tags (n : ℕ) : (path q n).push Prod.fst = q.push Prod.fst := by
  apply Dist.ext
  rintro t
  rw [sum_fst, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => G)),
    Fintype.sum_prod_type]
  change (∑ y : G, ∑ v : Fin n → G, m q t (put y v 0) * weight q t (put y v)) = _
  simp only [put_zero, ← mul_sum, weight_total, mul_one, m_weight]

lemma path_fiber (v : Fin (n+1) → G) :
    (path q n).fiber s 0 v =
      if 0 < q.push Prod.fst s then path q n (s,v) / q.push Prod.fst s
      else if (0 : Fin (n+1) → G) = v then 1 else 0 := by
  unfold fiber
  split <;> rename_i h <;> rw [path_tags] at h <;> simp [h,path_tags,point]

variable {q} (hr : Reversible q)
include hr

lemma path_back (v : Fin (n+1) → G) :
    path q n (s,v) =
      m q s (v (Fin.last n)) * ∏ i : Fin n, K q s (v i.succ) (v i.castSucc) := by
  induction n with
  | zero => simp [path_val]
  | succ n ih =>
    change m q s (v 0) * weight q s v = _
    rw [weight_step, ← mul_assoc, detailed hr, mul_right_comm,
      Fin.prod_univ_succ, ← mul_assoc, mul_right_comm (m q s (v (Fin.last (n+1))))]
    have hi := ih (fun i : Fin (n+1) => v i.succ)
    change m q s (v (Fin.succ 0)) * weight q s (fun i : Fin (n+1) => v i.succ) = _ at hi
    rw [hi]
    rfl

lemma path_reverse (v : Fin (n+1) → G) :
    path q n (s,fun i => v i.rev) = path q n (s,v) := by
  rw [path_back s hr v, path_val, Fin.rev_zero]
  simp only [Fin.rev_castSucc, Fin.rev_succ]
  exact congrArg (fun z => m q s (v (Fin.last n)) * z)
    (Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => K q s (v i.succ) (v i.castSucc)))

end Walk

namespace Walk

variable {q : Dist (A × G × G)} (hr : Reversible q)
variable {l r : ℕ}

def firstPart (v : Fin (l+r+1) → G) (i : Fin (l+1)) : G := v ⟨i.val,by omega⟩

def lastPart (v : Fin (l+r+1) → G) (i : Fin (r+1)) : G := v ⟨l+i.val,by omega⟩

def center (v : Fin (l+r+1) → G) := v ⟨l,by omega⟩

def sides (v : Fin (l+r+1) → G) : G × (Fin l → G) × (Fin r → G) :=
  (center (l := l) (r := r) v, (fun i => firstPart (l := l) (r := r) v i.succ.rev),
    fun i => lastPart (l := l) (r := r) v i.succ)

omit [Fintype G] [AddCommGroup G] in
lemma sides_left (v : Fin (l+r+1) → G) :
    put (sides (l := l) (r := r) v).1 (sides (l := l) (r := r) v).2.1 =
    fun i => firstPart (l := l) (r := r) v (Fin.rev i) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [put_zero, Fin.rev_zero]; rfl
  | succ i => rw [put_succ]; rfl

omit [Fintype G] [AddCommGroup G] in
lemma sides_right (v : Fin (l+r+1) → G) :
    put (sides (l := l) (r := r) v).1 (sides (l := l) (r := r) v).2.2 =
      lastPart (l := l) (r := r) v := by
  funext i
  cases i using Fin.cases with
  | zero => rw [put_zero]; rfl
  | succ i => rw [put_succ]; rfl

omit [Fintype G] [AddCommGroup G] in
lemma sides_inj : Function.Injective (sides (l := l) (r := r) (G := G)) := by
  intro v w e
  have h₁ := sides_left (l := l) (r := r) v
  have h₂ := sides_right (l := l) (r := r) v
  rw [e, sides_left] at h₁
  rw [e, sides_right] at h₂
  funext i
  by_cases h : i.val ≤ l
  · have ht := congrFun h₁ (Fin.rev (⟨i.val,by omega⟩ : Fin (l+1)))
    simp only [Fin.rev_rev, firstPart] at ht
    exact ht.symm
  · have ht := congrFun h₂ (⟨i.val-l,by omega⟩ : Fin (r+1))
    have hi : (⟨l+(i.val-l),by omega⟩ : Fin (l+r+1)) = i := by ext; simp; omega
    change w ⟨l+(i.val-l),_⟩ = v ⟨l+(i.val-l),_⟩ at ht
    rw [hi] at ht
    exact ht.symm

-- M03. The two parts point away from the chosen vertex.
def splitLaw (q : Dist (A × G × G)) (l r : ℕ) :=
  (q.push fun x => (x.1,x.2.1)).join (fun z =>
    (ray q z.1 l z.2).prod (ray q z.1 r z.2))

def cut (l r : ℕ) (z : A × (Fin (l+r+1) → G)) :=
  let a := sides (l := l) (r := r) z.2
  ((z.1,a.1),a.2)

include hr in
lemma path_split_val (s : A) (v : Fin (l+r+1) → G) :
    path q (l+r) (s,v) = splitLaw q l r (cut l r (s,v)) := by
  have he : path q (l+r) (s,v) = path q l (s, firstPart (l := l) (r := r) v) *
      weight q s (lastPart (l := l) (r := r) v) := by
    rw [path_val, Fin.prod_univ_add, ← mul_assoc]
    rfl
  rw [he, ← path_reverse s hr]
  change m q s _ * weight q s _ * _ =
    m q s (sides (l := l) (r := r) v).1 *
      (weight q s (put (sides (l := l) (r := r) v).1 (sides (l := l) (r := r) v).2.1) *
        weight q s (put (sides (l := l) (r := r) v).1 (sides (l := l) (r := r) v).2.2))
  simp only [sides_left, sides_right, Fin.rev_zero, mul_assoc]
  rfl

end Walk

namespace Dist

lemma push_embedding (u : Dist A) (v : Dist B) (f : A → B)
    (hi : Function.Injective f) (he : ∀ a, u a = v (f a)) : u.push f = v := by
  have hle (b : B) : u.push f b ≤ v b := by
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := hb
      simp [push_val,hi.eq_iff,he]
    · push Not at hb
      simpa [push_val,hb] using v.nn b
  have h0 : ∑ b, (v b - u.push f b) = 0 := by rw [sum_sub_distrib,total,total,sub_self]
  apply Dist.ext
  rintro b
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun x _ => sub_nonneg.mpr (hle x))).mp h0 b (mem_univ _))).symm

@[simp] lemma join_fst (u : Dist A) (k : A → Dist B) : (u.join k).push Prod.fst = u := by
  apply test
  intro f
  simp only [avg_push, avg_join, avg_const]

lemma fiber_join (u : Dist A) (k : A → Dist B) (a : A) (ha : 0 < u a) (b : B) :
    (u.join k).fiber a b = k a := by
  apply Dist.ext
  rintro t
  apply mul_left_cancel₀ ha.ne'
  simpa only [join_fst, join_val] using (u.join k).fiber_mul a b t

lemma cross_bound (u v : Dist A) (h : ∀ x, 0 < u x → 0 < v x) :
    u.H ≤ -u.avg (fun a => Real.log (v a)) := by
  have he : 0 ≤ ∑ a, gap (u a) (v a) :=
    sum_nonneg fun a _ => gap_nn (u.nn _) (v.nn _) (h a)
  simp only [gap, sum_sub_distrib, total] at he
  unfold H avg
  linarith

lemma pos_push (u : Dist A) (f : A → B) (a : A) (ha : 0 < u a) :
    0 < u.push f (f a) := by
  apply ha.trans_le
  rw [push_val]
  exact le_trans (by simp) (single_le_sum
    (f := fun x => if f x = f a then u x else 0)
    (fun x _ => by split <;> simp [u.nn]) (mem_univ a))

lemma avg_neg (u : Dist A) (f : A → ℝ) :
    u.avg (fun a => - f a) = -u.avg f := by simp [avg,sum_neg_distrib]

lemma avg_le_on (u : Dist A) {f g : A → ℝ} (hf : ∀ a, 0 < u a → f a ≤ g a) :
    u.avg f ≤ u.avg g := by
  apply sum_le_sum
  intro a _
  rcases (u.nn a).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (hf a h) h.le

-- Conditioning on a function of the label increases the averaged conditional entropy.
lemma coarse (u : Dist A) (k : A → Dist B) (f : A → C) (b : B) :
    (u.push f).H + u.avg (fun a => (k a).H) ≤
      ((u.join k).push fun x => (f x.1,x.2)).H := by
  let v := (u.join k).push fun x => (f x.1,x.2)
  have hv : v.push Prod.fst = u.push f := by
    apply test
    intro w
    simp only [v,avg_push,avg_join,avg_const]
  have he : v.avg (fun t => Real.log (v.fiber t.1 b t.2)) =
      (v.push Prod.fst).avg (fun c => -(v.fiber c b).H) := by
    conv => lhs; lhs; rw [← v.restore b]
    rw [avg_join]
    exact avg_congr _ fun a _ => avg_log _
  rw [avg_neg] at he
  change _ ≤ v.H
  rw [H_chain v b, ← hv]
  apply add_le_add_right
  rw [← neg_neg ((v.push Prod.fst).avg _), ← he]
  unfold v
  rw [avg_push, avg_join, ← avg_neg]
  apply avg_le_on
  intro a ha
  apply cross_bound (k a) (v.fiber (f a) b)
  intro x hx
  have h : 0 < v (f a,x) := (u.join k).pos_push (fun z => (f z.1,z.2)) (a,x) (mul_pos ha hx)
  rw [← fiber_mul v (f a) b x] at h
  exact pos_of_mul_pos_right h (Dist.nn _ _)

end Dist

namespace Walk

variable {q : Dist (A × G × G)} (hr : Reversible q)

include hr in
lemma path_split (l r : ℕ) : (path q (l+r)).push (cut l r) = splitLaw q l r := by
  apply push_embedding
  · rintro ⟨s,v⟩ ⟨t,w⟩ e
    simp only [cut,Prod.mk.injEq] at e
    exact Prod.ext e.1.1 (sides_inj (l := l) (r := r)
      (Prod.ext e.1.2 e.2))
  · exact fun ⟨s,v⟩ => path_split_val hr s v

include hr in
lemma path_center (l r : ℕ) :
    (path q (l+r)).push (fun z => (z.1,center (l := l) (r := r) z.2)) =
      q.push (fun x => (x.1,x.2.1)) := by
  simpa only [push_push,splitLaw,join_fst] using!
    congrArg (fun a => Dist.push a Prod.fst) (path_split hr l r)

include hr in
lemma path_independent (l r : ℕ) (s : A) (y : G) (h : 0 < m q s y) :
    ((path q (l+r)).push (cut l r)).fiber (s,y) 0 =
      (ray q s l y).prod (ray q s r y) := by
  rw [path_split hr]
  exact fiber_join _ _ (s,y) h 0

include hr in
lemma null_path (l r : ℕ) (s : A) (v : Fin (l+r+1) → G)
    (h : m q s (center (l := l) (r := r) v) = 0) : path q (l+r) (s,v) = 0 := by
  rw [path_split_val hr (l := l) (r := r)]
  exact mul_eq_zero_of_left h _

end Walk

namespace Dist

lemma avg_div (q : Dist A) (f : A → ℝ) (b : ℝ) :
    q.avg (fun a => f a / b) = q.avg f / b := by simp [avg,sum_div,mul_div_assoc]

lemma avg_swap23 (u : Dist A) (v : Dist B) (k : A → Dist C) (w : B → Dist D₁)
    (f : A → B → C → D₁ → ℝ) :
    (u.join k).avg (fun x => (v.join w).avg (fun y => f x.1 y.1 x.2 y.2)) =
      u.avg (fun a => v.avg (fun b => (k a).avg (fun c => (w b).avg (f a b c)))) := by
  simp only [avg_join]
  exact avg_congr _ fun a _ => avg_comm (k a) v _

def combine (X : Dist A) (Y : Dist B) (f : A → B → C) :=
  (X.prod Y).push fun z => f z.1 z.2

lemma avg_combine (X : Dist A) (Y : Dist B) (f : A → B → C) (w : C → ℝ) :
    (combine X Y f).avg w = X.avg fun a => Y.avg (fun b => w (f a b)) := by
  rw [combine,avg_push,avg_prod]

lemma combine_join (u : Dist A) (v : Dist B) (k : A → Dist C) (w : B → Dist D₁)
    {E F : Type} [Fintype E] [Fintype F] (f : A → B → E) (g : C → D₁ → F) :
    combine (u.join k) (v.join w) (fun x y => (f x.1 y.1, g x.2 y.2)) =
      ((u.prod v).join fun z => combine (k z.1) (w z.2) g).push
        (fun x => (f x.1.1 x.1.2,x.2)) := by
  apply test
  intro t
  simp only [avg_combine,avg_push,avg_join,avg_prod]
  exact avg_congr _ fun a _ => avg_comm (k a) v _

lemma combine_prod (u : Dist A) (v : Dist B) (k : Dist C) (w : Dist D₁)
    {E F : Type} [Fintype E] [Fintype F] (f : A → B → E) (g : C → D₁ → F) :
    combine (u.prod k) (v.prod w) (fun x y => (f x.1 y.1, g x.2 y.2)) =
      (combine u v f).prod (combine k w g) := by
  apply test
  intro t
  simp only [avg_combine,avg_prod]
  exact avg_congr _ fun a _ => avg_comm k v _

variable {G' : Type} [Fintype G'] [AddCommGroup G']
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] [Module (ZMod p) G']
variable (X Y : Dist G) (k w : G → Dist G') (a : (ZMod p)ˣ)

def sd (X Y : Dist G) (a : (ZMod p)ˣ) := X.d (Y.push fun y => (a : ZMod p) • y)

lemma sd_eq : sd X Y a =
    (combine X Y (fun x y => x - (a : ZMod p) • y)).H - (X.H + Y.H) / 2 := by
  have h : X.diff (Y.push (fun y => (a : ZMod p) • y)) =
      combine X Y (fun x y => x - (a : ZMod p) • y) := by
    apply test
    intro t
    simp only [diff,avg_push,avg_prod,avg_combine]
  have he : (Y.push fun y => (a : ZMod p) • y).H = Y.H :=
    Y.H_equiv (Equiv.smulRight a.ne_zero)
  rw [sd,d,h,he]

lemma sd_one : sd X Y (1 : (ZMod p)ˣ) = X.d Y := by
  rw [sd_eq]
  simp only [Units.val_one,one_smul]
  rfl

-- E03. First reveal both leading coordinates, then work in the two independent fibers.
lemma sd_join :
    sd X Y a + (X.prod Y).avg (fun z => sd (k z.1) (w z.2) a) ≤
      sd (X.join k) (Y.join w) a := by
  let f := fun x y : G => x - (a : ZMod p) • y
  let g := fun x y : G' => x - (a : ZMod p) • y
  have hc := coarse (X.prod Y) (fun z => combine (k z.1) (w z.2) g)
    (fun z => f z.1 z.2) 0
  rw [← combine_join X Y k w f g] at hc
  change (combine X Y f).H + _ ≤
    (combine (X.join k) (Y.join w) (fun x y => x - (a : ZMod p) • y)).H at hc
  simp only [sd_eq,H_join,avg_sub,avg_div,avg_add]
  have he (t : G → ℝ) : (X.prod Y).avg (fun z => t z.1) = X.avg t := by
    simp only [avg_prod,avg_const]
  have he' (t : G → ℝ) : (X.prod Y).avg (fun z => t z.2) = Y.avg t := by
    simp only [avg_prod,avg_const]
  rw [he (fun x => (k x).H),he' (fun y => (w y).H)]
  unfold f g at hc
  linarith

lemma sd_prod (U V : Dist G') :
    sd (X.prod U) (Y.prod V) a = sd X Y a + sd U V a := by
  have he := combine_prod X Y U V (fun x y => x - (a : ZMod p) • y)
    (fun x y => x - (a : ZMod p) • y)
  change combine (X.prod U) (Y.prod V) (fun x y => x - (a : ZMod p) • y) = _ at he
  simp only [sd_eq,he,H_prod]
  ring

lemma D_join :
    D p X Y + (X.prod Y).avg (fun z => D p (k z.1) (w z.2)) ≤ D p (X.join k) (Y.join w) := by
  have h := (uniform (ZMod p)ˣ).mono (fun a => sd_join X Y k w a)
  rw [avg_add,avg_comm (uniform (ZMod p)ˣ) (X.prod Y)] at h
  exact h

include p in
lemma d_join :
    X.d Y + (X.prod Y).avg (fun z => (k z.1).d (w z.2)) ≤ (X.join k).d (Y.join w) := by
  simpa only [sd_one] using sd_join X Y k w (1 : (ZMod p)ˣ)

lemma D_prod (U V : Dist G') :
    D p (X.prod U) (Y.prod V) = D p X Y + D p U V := by
  change (uniform (ZMod p)ˣ).avg (fun a => sd (X.prod U) (Y.prod V) a) = _
  simp only [sd_prod,avg_add]
  rfl

lemma d_prod (U V : Dist G') :
    (X.prod U).d (Y.prod V) = X.d Y + U.d V := by
  change (combine (X.prod U) (Y.prod V) (fun x y => (x.1-y.1,x.2-y.2))).H -
    _ = _
  rw [combine_prod X Y U V (· - ·) (· - ·), H_prod,H_prod,H_prod]
  unfold d diff combine
  ring

end Dist

namespace Dist

variable {G' : Type} [Fintype G'] [AddCommGroup G']
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] [Module (ZMod p) G']
variable (R X Y : Dist G) (T U V : Dist G') (k w : G → Dist G')

lemma loss_prod (b : ℝ) :
    loss p b (R.prod T) (X.prod U) (Y.prod V) = loss p b R X Y + loss p b T U V := by
  simp only [loss, d_prod, D_prod]
  ring

include p in
lemma d_prod_join :
    R.d X + X.avg (fun x => T.d (k x)) ≤ (R.prod T).d (X.join k) := by
  simpa only [avg_prod,avg_const] using!
    d_join (p := p) R X (fun _ => T) k

lemma loss_join (b : ℝ) (hb : 0 ≤ b) :
    loss p b R X Y + (X.prod Y).avg (fun z => loss p b T (k z.1) (w z.2)) ≤
      loss p b (R.prod T) (X.join k) (Y.join w) := by
  have h := mul_le_mul_of_nonneg_left (D_join (p := p) X Y k w) hb
  rw [avg_prod] at h
  have hx := d_prod_join (p := p) R X T k
  have hy := d_prod_join (p := p) R Y T w
  simp only [loss,avg_prod,avg_add,avg_div,avg_scale,avg_const]
  linarith

def Minimizes (p : ℕ) [Fact p.Prime] [Module (ZMod p) G] (R X Y : Dist G) : Prop :=
  ∀ L M : Dist G, loss p (2^199) R X Y ≤ loss p (2^199) R L M

lemma min_prod (h : Minimizes p R X Y) (h' : Minimizes p T U V) :
    Minimizes p (R.prod T) (X.prod U) (Y.prod V) := by
  intro L M
  let u := L.push Prod.fst
  let v := M.push Prod.fst
  let k₁ := fun x => L.fiber x 0
  let k₂ := fun x => M.fiber x 0
  rw [loss_prod]
  have hc : loss p (2^199) T U V ≤
      (u.prod v).avg (fun z => loss p (2^199) T (k₁ z.1) (k₂ z.2)) := by
    simpa only [avg_const] using (u.prod v).mono (fun z => h' (k₁ z.1) (k₂ z.2))
  refine (add_le_add (h u v) hc).trans ?_
  have hh := loss_join (p := p) R u v T k₁ k₂ (2^199) (by positivity)
  have e₁ : u.join k₁ = L := L.restore 0
  have e₂ : v.join k₂ = M := M.restore 0
  rw [e₁,e₂] at hh
  exact hh

lemma invar_prod (h : Invar p R) (h' : Invar p T) : Invar p (R.prod T) := by
  rintro a ha ⟨x,y⟩
  change R (a • x) * T (a • y) = R x * T y
  rw [h a ha,h' a ha]

end Dist

-- The witness includes its ambient space so that tensor powers can change dimension.
structure Extremum (p : ℕ) [Fact p.Prime] where
  E : Type
  [finiteE : Fintype E]
  [addE : AddCommGroup E]
  [modE : Module (ZMod p) E]
  R : Dist E
  X : Dist E
  Y : Dist E
  invR : Invar p R
  optimal : Minimizes p R X Y
  positive : 0 < D p X Y

namespace Extremum
variable {p : ℕ} [Fact p.Prime]

instance (u : Extremum p) : Fintype u.E := u.finiteE
instance (u : Extremum p) : AddCommGroup u.E := u.addE
instance (u : Extremum p) : Module (ZMod p) u.E := u.modE

def k (e : Extremum p) := D p e.X e.Y

def tensor (u v : Extremum p) : Extremum p where
  E := u.E × v.E
  R := u.R.prod v.R
  X := u.X.prod v.X
  Y := u.Y.prod v.Y
  invR := invar_prod _ _ u.invR v.invR
  optimal := min_prod _ _ _ _ _ _ u.optimal v.optimal
  positive := by rw [D_prod]; exact add_pos u.positive v.positive

lemma k_tensor (u v : Extremum p) : (tensor u v).k = u.k + v.k :=
  D_prod _ _ _ _

def copies (u : Extremum p) : ℕ → Extremum p
  | 0 => u
  | i+1 => tensor (copies u i) u

lemma k_copies (u : Extremum p) (i : ℕ) :
    (copies u i).k = (i+1 : ℝ) * u.k := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [copies,k_tensor,ih,Nat.cast_succ]; ring

lemma amplify (u : Extremum p) (b : ℝ) : ∃ v : Extremum p, b ≤ v.k := by
  obtain ⟨i,hi⟩ := exists_nat_gt (b/u.k)
  refine ⟨copies u i,?_⟩
  rw [k_copies]
  have hp : 0 < u.k := u.positive
  have hc := (div_lt_iff₀ hp).mp hi
  linarith

end Extremum

namespace Dist
variable (q : Dist A)

def ent (f : A → B) := (q.push f).H

def cond (t : A → B) (f : A → C) :=
  q.ent (fun x => (t x, f x)) - q.ent t

lemma ent_inj (f : A → B) (g : B → C) (hg : Function.Injective g) :
    q.ent (fun x => g (f x)) = q.ent f := by
  rw [ent, ← push_push, H_injection _ _ hg]; rfl

lemma ent_pair (f : A → B) (g : A → C) :
    q.ent (fun x => (f x,g x)) ≤ q.ent f + q.ent g := by
  have h := (q.push (fun x => (f x,g x))).H_subadd
  rw [push_push,push_push] at h
  exact h

lemma ent_forget (f : A → B) (g : B → C) :
    q.ent (fun x => g (f x)) ≤ q.ent f := by
  obtain ⟨x,_⟩ := q.support
  have h := (q.push (fun a => (g (f a),f a))).H_chain (f x)
  rw [push_push] at h
  have hi := q.ent_inj f (fun b => (g b,b)) (fun _ _ e => congrArg Prod.snd e)
  unfold ent at *
  rw [hi] at h
  exact h.symm ▸ le_add_of_nonneg_right
    (sum_nonneg fun _ _ => mul_nonneg (Dist.nn _ _) (H_nonneg _))

lemma ent_eq (f : A → B) (g : A → C) (u : B → C) (v : C → B)
    (hu : ∀ x, u (f x) = g x) (hv : ∀ x, v (g x) = f x) : q.ent f = q.ent g := by
  exact le_antisymm (by simpa only [hv] using q.ent_forget g v)
    (by simpa only [hu] using q.ent_forget f u)

lemma cond_le (t : A → B) (f : A → C) : q.cond t f ≤ q.ent f :=
  sub_le_iff_le_add'.mpr (q.ent_pair t f)

lemma cond_fiber (t : A → B) (f : A → C) (c : C) :
    q.cond t f = (q.push t).avg (fun a =>
      ((q.push (fun x => (t x,f x))).fiber a c).H) := by
  have h := (q.push (fun x => (t x,f x))).H_chain c
  rw [push_push] at h
  exact sub_eq_iff_eq_add'.mpr h

lemma cond_mono (t : A → B) (f : A → C) (g : B → D₁) :
    q.cond t f ≤ q.cond (fun x => g (t x)) f := by
  obtain ⟨x,_⟩ := q.support
  rw [cond_fiber q t f (f x)]
  let v := q.push (fun a => (t a,f a))
  have h := coarse (v.push Prod.fst) (fun a => v.fiber a (f x)) g (f x)
  rw [restore,show v.push Prod.fst = q.push t by unfold v; rw [push_push],push_push] at h
  unfold v at h
  rw [push_push] at h
  exact le_sub_iff_add_le'.mpr h

lemma cond_map (u : Dist A) (k : A → Dist B) (f : A → C) (g : A → B → D₁) (b : D₁) :
    u.avg (fun a => (k a).ent (g a)) ≤
      (u.join k).cond (fun z => f z.1) (fun z => g z.1 z.2) := by
  have h := coarse u (fun a => (k a).push (g a)) f b
  have e : ((u.join (fun a => (k a).push (g a))).push fun z => (f z.1,z.2)) =
      (u.join k).push (fun z => (f z.1,g z.1 z.2)) := by
    apply test
    intro t
    simp only [avg_push,avg_join]
  have e' : (u.join k).push (fun z => f z.1) = u.push f := by
    apply test
    intro t
    simp only [avg_push,avg_join,avg_const]
  rw [e,← e'] at h
  exact le_sub_iff_add_le'.mpr h

lemma d_triangle (X Y Z : Dist G) : X.d Z ≤ X.d Y + Y.d Z := by
  let u := (X.prod Z).prod Y
  let f := fun z : (G × G) × G => z.1.1 - z.1.2
  let g := fun z : (G × G) × G => z.1.1 - z.2
  let t := fun z : (G × G) × G => z.2 - z.1.2
  have h : Y.H ≤ u.cond f g := by
    have hh := cond_map (X.prod Z) (fun _ => Y) (fun z => z.1-z.2)
      (fun z y => z.1-y) 0
    have he (z : G × G) : Y.ent (fun y => z.1-y) = Y.H := Y.H_equiv (Equiv.subLeft z.1)
    simp only [he, avg_const] at hh
    exact hh
  have hp := u.ent_pair g t
  have he := u.ent_eq (fun x => (f x,g x)) (fun x => (g x,t x))
    (fun z => (z.2,z.1-z.2)) (fun z => (z.1+z.2,z.1))
    (by intro x; simp [f,g,t]) (by intro x; simp [f,g,t])
  have hf : u.push f = X.diff Z := by
    apply test
    intro w
    simp only [u,f,diff,avg_push,avg_prod,avg_const]
  have hg : u.push g = X.diff Y := by
    apply test
    intro w
    simp only [u,g,diff,avg_push,avg_prod,avg_const]
  have ht : u.push t = Y.diff Z := by
    apply test
    intro w
    simp only [u,t,diff,avg_push,avg_prod,avg_const]
    exact avg_comm Z Y _
  rw [cond,he] at h
  simp only [ent,hf,hg,ht] at h hp
  unfold d
  linarith

end Dist

namespace Dist

-- F06. The last two variables can be dependent.
lemma entropy_add (X : Dist G) (m : Dist (G × G)) :
    (combine X m (fun x z => x + z.1 + z.2)).H + X.H + m.H ≤
      (combine X (m.push Prod.fst) (· + ·)).H +
      (combine X (m.push Prod.snd) (· + ·)).H +
      (m.push Prod.fst).H + (m.push Prod.snd).H := by
  let u := X.prod m
  let a := fun z : G × G × G => z.1 + z.2.1 + z.2.2
  let b := fun z : G × G × G => z.1 + z.2.1
  let c := fun z : G × G × G => z.1 + z.2.2
  let v := fun z : G × G × G => z.2.1
  let w := fun z : G × G × G => z.2.2
  have h := u.cond_mono (fun z => (c z,v z)) w (fun t => t.1+t.2)
  have ha : (fun z => c z + v z) = a := by funext z; exact add_right_comm _ _ _
  change u.cond _ w ≤ u.cond (fun z => c z + v z) w at h
  rw [ha,cond,cond] at h
  have hp := u.ent_pair c v
  have hq := u.ent_pair b w
  have hi : u.ent (fun z => ((c z,v z),w z)) = X.H + m.H := by
    unfold ent
    unfold u; rw [H_injection,H_prod]
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h'
    simp only [c,v,w,Prod.mk.injEq] at h'
    obtain ⟨⟨e,rfl⟩,rfl⟩ := h'
    rw [add_right_cancel e]
  have hj := u.ent_eq (fun z => (a z,w z)) (fun z => (b z,w z))
    (fun t => (t.1-t.2,t.2)) (fun t => (t.1+t.2,t.2))
    (by simp [a,b,w]) (by simp [a,b,w])
  have hb : u.ent b = (combine X (m.push Prod.fst) (· + ·)).H := by
    unfold ent
    congr 1
    apply test
    intro t
    simp only [u,b,avg_push,avg_prod,avg_combine]
  have hc : u.ent c = (combine X (m.push Prod.snd) (· + ·)).H := by
    unfold ent
    congr 1
    apply test
    intro t
    simp only [u,c,avg_push,avg_prod,avg_combine]
  have hv : u.ent v = (m.push Prod.fst).H := by
    rw [ent, ← snd_prod X m, push_push]
  have hw : u.ent w = (m.push Prod.snd).H := by
    rw [ent, ← snd_prod X m, push_push]
  change u.ent a + _ + _ ≤ _
  linarith

def addLaw (X Y : Dist G) := combine X Y (· + ·)

lemma add_indep (X Y Z : Dist G) :
    (addLaw (addLaw X Y) Z).H + X.H ≤ (addLaw X Y).H + (addLaw X Z).H := by
  have h := entropy_add X (Y.prod Z)
  have he : combine X (Y.prod Z) (fun x z => x + z.1 + z.2) = addLaw (addLaw X Y) Z := by
    apply test
    intro t
    simp only [addLaw,avg_combine,avg_prod]
  rw [he,H_prod,fst_prod,snd_prod] at h
  unfold addLaw at *
  linarith

lemma add_comm_law (X Y : Dist G) : addLaw X Y = addLaw Y X := by
  apply test
  intro t
  simp only [addLaw,avg_combine]
  rw [avg_comm]
  simp [add_comm]

lemma diff_add (X Y Z : Dist G) :
    (X.diff (addLaw Y Z)).H + Y.H ≤ (X.diff Y).H + (addLaw Y Z).H := by
  have he (U : Dist G) : U.diff X = addLaw U (X.push (Equiv.neg G)) := by
    apply test
    intro t
    simp only [diff,addLaw,avg_push,avg_combine,avg_prod,Equiv.neg_apply,sub_eq_add_neg]
  have hf (U : Dist G) : (X.diff U).H = (U.diff X).H := by
    have hh := d_symm X U
    unfold d at hh
    linarith
  rw [hf,hf Y,he,he,add_comm (addLaw Y (X.push (Equiv.neg G))).H]
  exact add_indep _ _ _

lemma d_add (X Y Z : Dist G) :
    X.d (addLaw Y Z) ≤ X.d Y + ((addLaw Y Z).H - Y.H) / 2 := by
  unfold d
  linarith [diff_add X Y Z]

lemma ent_determ (u : Dist A) (f : A → B) (g : A → C)
    (h : ∀ x y, f x = f y → g x = g y) :
    u.ent (fun x => (f x,g x)) = u.ent f := by
  obtain ⟨a,_⟩ := u.support
  let w : B → C := fun b => if he : ∃ x, f x = b then g he.choose else g a
  have hw (x : A) : w (f x) = g x := by
    have hx : ∃ y, f y = f x := ⟨x,rfl⟩
    simp only [w,dite_eq_left hx]
    exact h _ _ hx.choose_spec
  exact u.ent_eq _ _ Prod.fst (fun b => (b,w b)) (fun _ => rfl) (by simp [hw])

lemma ent_transport (u : Dist A) (v : Dist B) (f : A → B) (g : B → C)
    (h : u.push f = v) :
    u.ent (fun x => g (f x)) = v.ent g := by
  rw [ent,← push_push,h]; rfl

end Dist

namespace Dist

variable (q : Dist A)

lemma cond_refine (t : A → B) (f : A → C) (g : A → D₁) :
    q.cond t f + q.cond (fun z => (t z,f z)) g = q.cond t (fun z => (f z,g z)) := by
  have he := q.ent_inj (fun z => ((t z,f z),g z)) (Equiv.prodAssoc B C D₁)
    (Equiv.prodAssoc B C D₁).injective
  change q.ent (fun z => (t z,f z,g z)) = _ at he
  unfold cond
  rw [he]
  ring

lemma cond_recode (t : A → B) (f : A → C) (g : A → D₁)
    (u : B → C → D₁) (v : B → D₁ → C)
    (hu : ∀ x, u (t x) (f x) = g x) (hv : ∀ x, v (t x) (g x) = f x) :
    q.cond t f = q.cond t g := by
  unfold cond
  congr 1
  exact q.ent_eq _ _ (fun z => (z.1,u z.1 z.2)) (fun z => (z.1,v z.1 z.2))
    (fun x => Prod.ext rfl (hu x)) (fun x => Prod.ext rfl (hv x))

lemma cond_relabel (t : A → B) (s : A → C) (f : A → D₁)
    (u : B → C) (v : C → B) (hu : ∀ x, u (t x) = s x) (hv : ∀ x, v (s x) = t x) :
    q.cond t f = q.cond s f := by
  apply le_antisymm
  · simpa only [hu] using q.cond_mono t f u
  · simpa only [hv] using q.cond_mono s f v

lemma cond_push (s : A → B) (t : B → C) (f : B → D₁) :
    (q.push s).cond t f = q.cond (fun a => t (s a)) (fun a => f (s a)) := by
  simp only [cond,ent,push_push]

lemma ent_prod (r : Dist B) (f : A → C) (g : B → D₁) :
    (q.prod r).ent (fun z => (f z.1,g z.2)) = q.ent f + r.ent g := by
  rw [ent,push_prod,H_prod]; rfl

lemma cond_prod (r : Dist B) (t : A → C) (s : B → D₁)
    {E F : Type} [Fintype E] [Fintype F] (f : A → E) (g : B → F) :
    (q.prod r).cond (fun z => (t z.1,s z.2)) (fun z => (f z.1,g z.2)) =
      q.cond t f + r.cond s g := by
  have he := (q.prod r).ent_eq (fun z => ((t z.1,s z.2),f z.1,g z.2))
    (fun z => ((t z.1,f z.1),(s z.2,g z.2)))
    (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    (fun _ => rfl) (fun _ => rfl)
  rw [cond,he,ent_prod q r (fun x => (t x,f x)) (fun y => (s y,g y)),ent_prod]
  unfold cond
  ring

lemma cond_fst (r : Dist B) (t : A → C) (f : A → D₁) :
    (q.prod r).cond (fun z => t z.1) (fun z => f z.1) = q.cond t f := by
  simpa only [fst_prod] using (q.prod r).cond_push Prod.fst t f |>.symm

lemma cond_subadd (t : A → B) (f : A → C) (g : A → D₁) :
    q.cond t (fun z => (f z,g z)) ≤ q.cond t f + q.cond t g := by
  rw [← cond_refine]
  exact add_le_add le_rfl (q.cond_mono _ _ Prod.fst)

lemma cond_join (k : A → Dist B) (f : A → B → C) :
    (q.join k).cond Prod.fst (fun z => f z.1 z.2) = q.avg (fun a => (k a).ent (f a)) := by
  have he : (q.join k).push (fun z => (z.1, f z.1 z.2)) =
      q.join (fun a => (k a).push (f a)) := by
    apply test
    intro v
    simp only [avg_push,avg_join]
  rw [cond,ent,ent,he,H_join,join_fst,add_sub_cancel_left]
  rfl

lemma cond_sum (t : A → B) (f g : A → G) :
    q.cond t (fun z => f z + g z) + q.cond (fun z => (t z,f z + g z)) f =
    q.cond t (fun z => (f z,g z)) := by
  rw [cond_refine]
  exact q.cond_recode t _ _ (fun _ z => (z.2,z.1-z.2)) (fun _ z => (z.1+z.2,z.1))
    (by simp) (by simp)

lemma polar_split (t : A → B) (f : A → G) :
    (q.prod q).cond (fun z => (t z.1,t z.2)) (fun z => f z.1 + f z.2) +
    (q.prod q).cond (fun z => ((t z.1,t z.2),f z.1+f z.2)) (fun z => f z.1) =
    2 * q.cond t f := by
  rw [cond_sum (q.prod q) _ (fun z => f z.1) (fun z => f z.2),cond_prod,two_mul]

lemma shuffle (f : A × A → B) :
    ((q.prod q).prod (q.prod q)).push (fun z => (f (z.1.1,z.2.1),f (z.1.2,z.2.2))) =
      ((q.prod q).push f).prod ((q.prod q).push f) := by
  apply test
  intro w
  simp only [avg_prod,avg_push]
  exact avg_congr q fun a _ => avg_comm q q _

omit [AddCommGroup G] in
lemma cond_shuffle (t : A × A → B) (f : A × A → G) :
    ((q.prod q).prod (q.prod q)).cond (fun z => (t (z.1.1,z.2.1),t (z.1.2,z.2.2)))
      (fun z => (f (z.1.1,z.2.1),f (z.1.2,z.2.2))) =
    2 * (q.prod q).cond t f := by
  have h := q.shuffle id
  rw [push_id] at h
  have he := congrArg (fun v => Dist.cond v (fun z => (t z.1,t z.2)) (fun z => (f z.1,f z.2))) h
  rw [cond_push,cond_prod,← two_mul] at he
  exact he

end Dist

namespace Polar

variable (q : State A G)

def h := q.cond Prod.fst (fun z => z.2.1)
def joint := q.cond Prod.fst Prod.snd
def j := 2 * h q - joint q
def stepD := h (plus q) - h q
-- P05. This deficit is identified with a conditional mutual information after shearing.
def leakage := 2 * h q - h (plus q) - h (minus q)

abbrev Sample (A G : Type) := A × G × G
abbrev Pair (A G : Type) := Sample A G × Sample A G

def tags (z : Pair A G) := (z.1.1,z.2.1)
def sumVec (z : Pair A G) := z.1.2 + z.2.2
def val₁ (z : Sample A G) := z.2.1
def val₂ (z : Sample A G) := z.2.2
def sum₁ (z : Pair A G) := val₁ z.1 + val₁ z.2
def sum₂ (z : Pair A G) := val₂ z.1 + val₂ z.2

lemma plus_cond (f : G × G → B) :
    (plus q).cond Prod.fst (fun z => f z.2) =
      (q.prod q).cond tags (fun z => f (sumVec z)) := by
  rw [plus,cond_push]
  exact cond_relabel _ _ _ _ Prod.fst (fun t => (t,0)) (fun _ => rfl) (fun _ => rfl)

lemma h_plus : h (plus q) = (q.prod q).cond tags sum₁ :=
  plus_cond q Prod.fst

lemma h_minus : h (minus q) =
    (q.prod q).cond (fun z => (tags z,sumVec z)) (fun z => val₁ z.1) := by
  rw [h,minus,cond_push]; rfl

lemma joint_split : joint (plus q) + joint (minus q) = 2 * joint q := by
  have hh : joint (plus q) = (q.prod q).cond tags sumVec := plus_cond q id
  rw [hh,joint,minus,cond_push]
  exact q.polar_split Prod.fst Prod.snd

lemma leakage_nn : 0 ≤ leakage q := by
  have he : h (plus q) + (q.prod q).cond (fun z => (tags z,sum₁ z))
      (fun z => val₁ z.1) = 2 * h q := by
    rw [h_plus]
    exact q.polar_split Prod.fst val₁
  have hl : h (minus q) ≤ (q.prod q).cond (fun z => (tags z,sum₁ z))
      (fun z => val₁ z.1) := by
    rw [h_minus]
    exact (q.prod q).cond_mono (fun z => (tags z,sumVec z)) (fun z => val₁ z.1) (fun z => (z.1,z.2.1))
  unfold leakage
  linarith

lemma j_split : j (plus q) + j (minus q) = 2 * j q - 2 * leakage q := by
  unfold j leakage
  linarith [joint_split q]

omit [AddCommGroup G] in
lemma cond_swapped {σ : Equiv.Perm A}
    (hσ : ∀ t x y, q (σ t,y,x) = q (t,x,y)) :
    q.cond Prod.fst val₂ = h q := by
  let e := σ.prodCongr (Equiv.prodComm G G)
  have he : q.push e = q := by
    apply Dist.ext
    rintro z
    obtain ⟨⟨t,x,y⟩,rfl⟩ := e.surjective z
    rw [push_equiv]; exact (hσ t x y).symm
  have hc := q.cond_push e Prod.fst val₁
  rw [he] at hc
  refine Eq.trans ?_ hc.symm
  exact q.cond_relabel _ _ _ σ σ.symm (fun _ => rfl)
    (fun z => σ.symm_apply_apply z.1)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

def swapMat (p : ℕ) : GLtwo p where
  val := !![0,1;1,0]
  inv := !![0,1;1,0]
  val_inv := by ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]

lemma swapped (hq : Symmetric p q) : q.cond Prod.fst val₂ = h q := by
  obtain ⟨σ,hσ⟩ := hq (swapMat p)
  apply cond_swapped q (σ := σ)
  intro t x y
  simpa [act,swapMat] using hσ t (x,y)

lemma j_nn (hq : Symmetric p q) : 0 ≤ j q := by
  have hs := q.cond_subadd Prod.fst val₁ val₂
  rw [swapped q hq] at hs
  change joint q ≤ h q + h q at hs
  unfold j
  linarith

-- P06. Regroup four independent copies by swapping the two middle samples.
lemma stepD_split :
    stepD (plus q) + stepD (minus q) ≤ 2 * stepD q + leakage q := by
  let u := (q.prod q).prod (q.prod q)
  let t := fun z : Pair A G × Pair A G => (tags (z.1.1,z.2.1),tags (z.1.2,z.2.2))
  let f := fun z : Pair A G × Pair A G => sum₁ (z.1.1,z.2.1)
  let g := fun z : Pair A G × Pair A G => sum₁ (z.1.2,z.2.2)
  have he : h (plus (plus q)) = u.cond t (fun z => f z + g z) := by
    rw [h_plus,plus,← push_prod,cond_push]
    let r := fun z : Pair A G × Pair A G => ((tags z.1,(0 : G × G)),(tags z.2,(0 : G × G)))
    have hh : (fun z : Pair A G × Pair A G => sum₁ z.1 + sum₁ z.2) =
        fun z => f z + g z := by
      funext z
      dsimp [f,g,sum₁]
      abel
    change u.cond r (fun z => sum₁ z.1 + sum₁ z.2) = _
    rw [hh]
    exact u.cond_relabel _ _ _
      (fun z => ((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)))
      (fun z => (((z.1.1,z.2.1),0),((z.1.2,z.2.2),0))) (fun _ => rfl) (fun _ => rfl)
  have hl : h (plus (minus q)) ≤ u.cond (fun z => (t z,f z + g z)) f := by
    rw [h_plus,minus,← push_prod,cond_push]
    let r := fun z : Pair A G × Pair A G => ((tags z.1,sumVec z.1),(tags z.2,sumVec z.2))
    change u.cond r f ≤ _
    have hh := u.cond_mono r f (fun z =>
      (((z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2)),z.1.2.1+z.2.2.1))
    have e : (fun z => ((t z),f z+g z)) = (fun z => (t z,sum₁ z.1 + sum₁ z.2)) := by
      funext z
      dsimp [f,g,sum₁]
      congr 1
      abel
    rw [e]
    exact hh
  have hh : u.cond t (fun z => f z+g z) + u.cond (fun z => (t z,f z+g z)) f =
      2 * h (plus q) := by
    rw [cond_sum,h_plus]
    exact q.cond_shuffle tags sum₁
  unfold stepD leakage
  linarith

end Polar

namespace Dist

variable (R : Dist G)

def noise (u : Dist (A × G)) :=
  (u.prod R).cond (fun z => z.1.1) (fun z => z.1.2 + z.2)

lemma noise_map (u : Dist A) (t : A → B) (f : A → G) :
    noise R (u.push fun x => (t x,f x)) =
      (u.prod R).cond (fun z => t z.1) (fun z => f z.1 + z.2) := by
  have h := push_prod u R (fun x => (t x,f x)) id
  rw [push_id] at h
  rw [noise,← h,cond_push]; rfl

lemma noise_join (u : Dist A) (k : A → Dist G) :
    noise R (u.join k) = u.avg (fun a => (addLaw (k a) R).H) := by
  have he : ((u.join k).prod R).push (fun z => (z.1.1,z.1.2+z.2)) =
      u.join (fun a => addLaw (k a) R) := by
    apply test
    intro w
    simp only [avg_push,avg_join,avg_prod,addLaw,avg_combine]
  have hf : ((u.join k).prod R).push (fun z => z.1.1) = u := by
    apply test
    intro w
    simp only [avg_push,avg_join,avg_prod,avg_const]
  rw [noise,cond,ent,ent,he,hf,H_join,add_sub_cancel_left]

def tagAdd (u : Dist (A × G)) (v : Dist (B × G)) :=
  (u.prod v).push (fun z => ((z.1.1,z.2.1),z.1.2+z.2.2))

lemma tagAdd_join (u : Dist A) (v : Dist B) (k : A → Dist G) (w : B → Dist G) :
    tagAdd (u.join k) (v.join w) =
      (u.prod v).join (fun z => addLaw (k z.1) (w z.2)) := by
  apply test
  intro t
  simp only [tagAdd,avg_push,avg_join,avg_prod,addLaw,avg_combine]
  exact avg_congr _ fun a _ => avg_comm (k a) v _

def ch (u : Dist (A × G)) := u.cond Prod.fst Prod.snd

omit [AddCommGroup G] in
lemma ch_join (u : Dist A) (k : A → Dist G) :
    ch (u.join k) = u.avg (fun a => (k a).H) := by
  have e : (fun z : A × G => (z.1,z.2)) = id := rfl
  simp only [ch,cond,ent,e,push_id,join_fst,H_join,add_sub_cancel_left]

lemma noise_add (u : Dist (A × G)) (v : Dist (B × G)) :
    noise R (tagAdd u v) + ch u ≤ noise R u + ch (tagAdd u v) := by
  suffices ∀ (q : Dist A) (r : Dist B) (k : A → Dist G) (w : B → Dist G),
      noise R (tagAdd (q.join k) (r.join w)) + ch (q.join k) ≤
        noise R (q.join k) + ch (tagAdd (q.join k) (r.join w)) by
    simpa only [restore] using this (u.push Prod.fst) (v.push Prod.fst)
      (fun a => u.fiber a 0) (fun b => v.fiber b 0)
  intro q r k w
  rw [tagAdd_join,noise_join,noise_join,ch_join,ch_join]
  have h := (q.prod r).mono (fun z => add_indep (k z.1) (w z.2) R)
  simp only [avg_add,avg_prod,avg_const] at h ⊢
  linarith

lemma ch_le_add (u : Dist (A × G)) (v : Dist (B × G)) :
    ch u ≤ ch (tagAdd u v) := by
  suffices ∀ (q : Dist A) (r : Dist B) (k : A → Dist G) (w : B → Dist G),
      ch (q.join k) ≤ ch (tagAdd (q.join k) (r.join w)) by
    simpa only [restore] using this (u.push Prod.fst) (v.push Prod.fst)
      (fun a => u.fiber a 0) (fun b => v.fiber b 0)
  intro q r k w
  rw [tagAdd_join,ch_join,ch_join,avg_prod]
  apply mono
  intro a
  conv => lhs; rw [← r.avg_const (k a).H]
  apply mono
  intro b
  have e : addLaw (k a) (w b) = (k a).diff ((w b).push (Equiv.neg G)) := by
    apply test
    intro t
    simp only [addLaw,diff,avg_combine,avg_prod,avg_push,Equiv.neg_apply,sub_neg_eq_add]
  rw [e]
  exact diff_left _ _

end Dist

namespace Polar

variable (R : Dist G) (q : State A G)

def row := q.push (fun z => (z.1,val₁ z))
def cost := noise R (row q) - (R.H + h q) / 2

omit [AddCommGroup G] in
lemma row_h : ch (row q) = h q := by rw [ch,row,cond_push]; rfl

lemma row_plus : tagAdd (row q) (row q) =
    (q.prod q).push (fun z => (tags z,sum₁ z)) := by
  rw [tagAdd,row,← push_prod,push_push]; rfl

lemma row_h_plus : ch (tagAdd (row q) (row q)) = h (plus q) := by
  rw [row_plus,ch,cond_push,h_plus]

lemma stepD_nn : 0 ≤ stepD q := by
  rw [stepD,← row_h_plus,← row_h,sub_nonneg]
  exact ch_le_add _ _

lemma noise_plus :
    noise R (row (plus q)) = noise R (tagAdd (row q) (row q)) := by
  rw [row_plus,row,noise_map,noise_map,plus]
  have he := push_prod (q.prod q) R (fun z => ((tags z,(0 : G × G)),sumVec z)) id
  rw [push_id] at he
  change (((q.prod q).push (fun z => ((tags z,(0 : G × G)),sumVec z))).prod R).cond _ _ = _
  rw [← he,cond_push]
  exact cond_relabel _ _ _ _ Prod.fst (fun t => (t,0)) (fun _ => rfl) (fun _ => rfl)

lemma noise_minus : noise R (row (minus q)) ≤ noise R (row q) := by
  rw [row,row,noise_map,noise_map,minus]
  have he := push_prod (q.prod q) R (fun z => ((tags z,sumVec z),z.1.2)) id
  rw [push_id] at he
  change (((q.prod q).push (fun z => ((tags z,sumVec z),z.1.2))).prod R).cond _ _ ≤ _
  rw [← he,cond_push]
  let u := (q.prod q).prod R
  let t := fun z : Pair A G × G => (tags z.1,sumVec z.1)
  let f := fun z : Pair A G × G => val₁ z.1.1 + z.2
  refine (u.cond_mono t f (fun x => x.1.1)).trans ?_
  have h : u.push (fun z => (z.1.1,z.2)) = q.prod R := by
    apply test
    intro w
    simp only [u,avg_push,avg_prod,avg_const]
  exact le_of_eq (by
    conv => rhs; rw [← h]
    rw [cond_push]; rfl)

lemma cost_split :
    cost R (plus q) + cost R (minus q) ≤ 2 * cost R q + stepD q + leakage q / 2 := by
  have hc := noise_add R (row q) (row q)
  rw [row_h,row_h_plus,← noise_plus] at hc
  unfold cost stepD leakage
  linarith [noise_minus R q]

end Polar

namespace Polar

lemma halves (A : Type) [Fintype A] [Nonempty A] (f : A × Bool → ℝ) :
    (uniform (A × Bool)).avg f =
    (uniform A).avg (fun a => (f (a,true) + f (a,false))/2) := by
  rw [avg,Fintype.sum_prod_type,avg]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  simp only [uniform,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    mul_inv_rev]
  ring

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (R : Dist G) (L : Layer p G)

def levJ := (uniform L.Node).avg fun i => j (L.law i)
def levD := (uniform L.Node).avg fun i => stepD (L.law i)
def levE := (uniform L.Node).avg fun i => leakage (L.law i)
def levC := (uniform L.Node).avg fun i => cost R (L.law i)

lemma levJ_nn : 0 ≤ levJ L :=
  sum_nonneg fun i _ => mul_nonneg (Dist.nn _ i) (j_nn _ (L.symm i))

lemma levE_nn : 0 ≤ levE L :=
  sum_nonneg fun i _ => mul_nonneg (Dist.nn _ i) (leakage_nn _)

lemma levJ_next : levJ (next L) = levJ L - levE L := by
  change (uniform (L.Node × Bool)).avg (fun z =>
    j (if z.2 then plus (L.law z.1) else minus (L.law z.1))) = _
  rw [halves,levJ,levE,← avg_sub]
  apply avg_congr
  intro a _
  simp only [ite_true,Bool.false_eq_true,ite_false,j_split]
  ring

lemma levD_next : levD (next L) ≤ levD L + levE L / 2 := by
  change (uniform (L.Node × Bool)).avg (fun z =>
    stepD (if z.2 then plus (L.law z.1) else minus (L.law z.1))) ≤ _
  rw [halves,levD,levE,← avg_div,← avg_add]
  apply mono
  intro a
  simp only [ite_true,Bool.false_eq_true,ite_false]
  linarith [stepD_split (L.law a)]

lemma levC_next : levC R (next L) ≤ levC R L + levD L / 2 + levE L / 4 := by
  change (uniform (L.Node × Bool)).avg (fun z =>
    cost R (if z.2 then plus (L.law z.1) else minus (L.law z.1))) ≤ _
  rw [halves,levC,levD,levE,← avg_div,← avg_div,← avg_add,← avg_add]
  apply mono
  intro a
  simp only [ite_true,Bool.false_eq_true,ite_false]
  linarith [cost_split R (L.law a)]

def level (L : Layer p G) : ℕ → Layer p G
  | 0 => L
  | i+1 => next (level L i)

lemma lev_bound (k : ℝ) (hk : 0 ≤ k)
    (hj : levJ L ≤ 2*k) (hd : levD L ≤ 6*k)
    (i : ℕ) :
    levD (level L i) + levJ (level L i)/2 ≤ 7*k ∧
    levC R (level L i) ≤ levC R L + 4*i*k := by
  induction i with
  | zero => simp only [level, Nat.cast_zero]; constructor <;> linarith
  | succ i ih =>
    rw [level,levJ_next,Nat.cast_succ]
    constructor
    · linarith [ih.1,levD_next (level L i)]
    · have h := levJ_nn (next (level L i))
      rw [levJ_next] at h
      linarith [ih.1,ih.2,levC_next R (level L i)]

set_option maxRecDepth 4096 in
lemma small_leak (k : ℝ) (_hk : 0 < k) (hj : levJ L ≤ 2*k) :
    ∃ i : ℕ, i < 2^160 ∧ 2^159*levE (level L i) ≤ k := by
  by_contra! hn
  have he (i : ℕ) (hi : i ≤ 2^160) (hi' : 0 < i) :
      2^159*levJ (level L i) < (2^160-(i : ℝ))*k := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [level,levJ_next,Nat.cast_succ]
      have hl := hn i (by omega)
      by_cases hz : i = 0
      · subst i
        rw [level,Nat.cast_zero] at *
        linarith
      · linarith [ih (by omega) (by omega)]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2^160 := ⟨_, rfl⟩
  have h := he n hn.le (by rw [hn]; positivity)
  have hnR : (n : ℝ) = 2^160 := by exact_mod_cast hn
  rw [hnR,sub_self,zero_mul] at h
  exact h.not_ge (mul_nonneg (by positivity) (levJ_nn _))

-- P07. All averages are uniform over the finite nodes at one common depth.
set_option maxRecDepth 4096 in
lemma select_level (k : ℝ) (hk : 0 < k)
    (hj : levJ L ≤ 2*k) (hd : levD L ≤ 6*k) :
    ∃ P : Layer p G, levD P ≤ 7*k ∧ levC R P ≤ levC R L + 2^162*k ∧
      2^159*levE P ≤ k := by
  obtain ⟨i,hi,h⟩ := small_leak L k hk hj
  obtain ⟨h₁,h₂⟩ := lev_bound R L k hk.le hj hd i
  refine ⟨level L i,by linarith [levJ_nn (level L i)],?_,h⟩
  have he : (i : ℝ) < 2^160 := by exact_mod_cast hi
  linarith [mul_lt_mul_of_pos_right he hk]

end Polar

namespace Dist

lemma uniform_reindex [Nonempty A] (e : Equiv.Perm A) (f : A → ℝ) :
    (uniform A).avg (fun x => f (e x)) = (uniform A).avg f :=
  Equiv.sum_comp e (fun a => uniform A a * f a)

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (X Y Z : Dist G) (a b : (ZMod p)ˣ)

def dil (X : Dist G) (a : (ZMod p)ˣ) := X.push (fun x => (a : ZMod p) • x)

lemma dil_H : (dil X a).H = X.H := X.H_equiv (Equiv.smulRight a.ne_zero)

lemma dil_one : dil X (1 : (ZMod p)ˣ) = X := by
  simp only [dil,Units.val_one,one_smul]; exact X.push_id

lemma dil_mul : dil (dil X b) a = dil X (a*b) := by
  simp only [dil,push_push,Units.val_mul,mul_smul]

lemma dil_d : (dil X a).d (dil Y a) = X.d Y := by
  have h : (dil X a).diff (dil Y a) = dil (X.diff Y) a := by
    apply test
    intro w
    simp only [diff,dil,avg_push,avg_prod,smul_sub]
  rw [d,h,dil_H,dil_H,dil_H]; rfl

lemma dil_inv : (dil X a).d Y = X.d (dil Y a⁻¹) := by
  rw [← dil_d (dil X a) Y a⁻¹,dil_mul,inv_mul_cancel,dil_one]

lemma D_symm : D p X Y = D p Y X := by
  change (uniform (ZMod p)ˣ).avg (fun a => X.d (dil Y a)) =
    (uniform (ZMod p)ˣ).avg (fun a => Y.d (dil X a))
  rw [← uniform_reindex (Equiv.inv (ZMod p)ˣ) (fun a => Y.d (dil X a))]
  apply avg_congr
  intro a _
  rw [d_symm,dil_inv]
  rfl

lemma D_dil : D p X (dil Y a) = D p X Y := by
  change (uniform (ZMod p)ˣ).avg (fun b => X.d (dil (dil Y a) b)) = _
  simp only [dil_mul]
  exact uniform_reindex (Equiv.mulRight a) (fun b => X.d (dil Y b))

lemma triangle_avg : X.d Y ≤ D p X Z + D p Y Z := by
  have h := (uniform (ZMod p)ˣ).mono (fun a => X.d_triangle (dil Z a) Y)
  rw [avg_const,avg_add] at h
  simpa only [d_symm (dil Z _) Y] using! h

lemma D_triangle : D p X Y ≤ D p X Z + D p Y Z := by
  have h := (uniform (ZMod p)ˣ).mono (fun a => triangle_avg (p := p) X (dil Y a) Z)
  have he (a : (ZMod p)ˣ) : D p (dil Y a) Z = D p Y Z := by
    rw [D_symm,D_dil,D_symm]
  simp only [he,avg_const] at h
  exact h

lemma D_entropy : X.H ≤ (X.H + Y.H)/2 + D p X Y := by
  have h := (uniform (ZMod p)ˣ).mono (fun a => diff_left X (dil Y a))
  rw [avg_const] at h
  change X.H ≤ _ + (uniform (ZMod p)ˣ).avg (fun a => X.d (dil Y a))
  simp only [d,dil_H,avg_sub,avg_const]
  linarith

lemma D_add : D p Z (addLaw X Y) ≤ D p Z X + ((addLaw X Y).H-X.H)/2 := by
  rw [D_symm,D_symm (X := Z)]
  have h := (uniform (ZMod p)ˣ).mono (fun a => d_add (dil Z a) X Y)
  rw [avg_add,avg_const] at h
  simpa only [d_symm (dil Z _) (addLaw X Y),d_symm (dil Z _) X] using! h

lemma neg_add (X Y : Dist G) :
    X.diff (dil Y (-1 : (ZMod p)ˣ)) = addLaw X Y := by
  apply test
  intro f
  simp [diff,dil,addLaw,avg_combine,avg_prod,avg_push]

lemma entropy_bridge : (addLaw X Y).H ≤ (X.H + Y.H)/2 + D p X Z + D p Y Z := by
  have h := triangle_avg (p := p) X (dil Y (-1 : (ZMod p)ˣ)) Z
  rw [D_symm (dil Y _) Z,D_dil,D_symm Z Y,d,neg_add,dil_H] at h
  linarith

end Dist

namespace Polar

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (X Y Z : Dist G)

-- P04. Right multiplication by a random diagonal matrix averages the slope.
def proj (M : GLtwo p) := (X.prod Y).push (fun z => (act M z).1)

lemma proj_add (M : GLtwo p) :
    proj X Y M = addLaw (X.push (fun x => M.val 0 0 • x)) (Y.push (fun y => M.val 0 1 • y)) := by
  apply test
  intro t
  simp only [proj,act,avg_prod,avg_push,addLaw,avg_combine]

lemma nz_row (M : GLtwo p) : M.val 0 0 ≠ 0 ∨ M.val 0 1 ≠ 0 := by
  by_contra! h
  have he := congrArg (fun T : GLtwo p => T.val 0 0) (mul_inv_cancel M)
  simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,h.1,h.2,zero_mul,zero_add,Units.val_one,Matrix.one_apply_eq] at he
  exact zero_ne_one he

def diag (a : (ZMod p)ˣ) : GLtwo p where
  val := !![1,0;0,(a : ZMod p)]
  inv := !![1,0;0,((a : ZMod p)⁻¹)]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,-ZMod.inv_coe_unit,a.ne_zero]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,-ZMod.inv_coe_unit,a.ne_zero]

lemma proj_diag (M : GLtwo p) (a : (ZMod p)ˣ) :
    proj X Y (M * diag a) = addLaw (X.push (fun x => M.val 0 0 • x))
      (dil (Y.push (fun y => M.val 0 1 • y)) a) := by
  rw [proj_add]
  simp [-ZMod.inv_coe_unit,diag,Matrix.mul_apply,Fin.sum_univ_two,dil,push_push,mul_smul,smul_comm (M.val 0 1)]

lemma proj_avg_diag (M : GLtwo p) :
    (uniform (ZMod p)ˣ).avg (fun a => (proj X Y (M * diag a)).H) ≤
      (X.H + Y.H)/2 + D p X Y := by
  by_cases h : M.val 0 0 = 0
  · let b := Units.mk0 _ ((nz_row M).resolve_left (not_not.mpr h))
    have he (a : (ZMod p)ˣ) : proj X Y (M * diag a) = dil (dil Y b) a := by
      rw [proj_diag]
      apply test
      intro w
      simp only [addLaw,avg_combine,avg_push,h,zero_smul,zero_add,avg_const]
      rfl
    simp only [he,dil_H,avg_const]
    rw [add_comm X.H,D_symm]
    exact D_entropy _ _
  let b := Units.mk0 _ h
  by_cases hy : M.val 0 1 = 0
  · have he (a : (ZMod p)ˣ) : proj X Y (M * diag a) = dil X b := by
      rw [proj_diag]
      apply test
      intro w
      simp only [addLaw,dil,avg_combine,avg_push,hy,zero_smul,smul_zero,add_zero,avg_const]
      rfl
    simp only [he,dil_H,avg_const]
    exact D_entropy _ _
  let c := Units.mk0 _ hy
  let U := dil X b
  let V := dil Y c
  have he (a : (ZMod p)ˣ) : (proj X Y (M * diag a)).H =
      U.d (dil (dil V (-1 : (ZMod p)ˣ)) a) + (X.H + Y.H)/2 := by
    rw [proj_diag]
    change (addLaw U (dil V a)).H = _
    have et : dil (dil V (-1 : (ZMod p)ˣ)) a = dil (dil V a) (-1 : (ZMod p)ˣ) := by
      rw [dil_mul V,dil_mul V,mul_comm]
    rw [et,d,Dist.neg_add,dil_H,dil_H]
    unfold U V
    rw [dil_H,dil_H,sub_add_cancel]
  simp only [he,avg_add,avg_const]
  change D p U (dil V (-1 : (ZMod p)ˣ)) + _ ≤ _
  unfold U V
  rw [D_dil,D_dil,D_symm,D_dil,D_symm,add_comm]

lemma proj_avg :
    (uniform (GLtwo p)).avg (fun M => (proj X Y M).H) ≤ (X.H + Y.H)/2 + D p X Y := by
  have h := (uniform (GLtwo p)).mono (fun M => proj_avg_diag X Y M)
  rw [avg_comm,avg_const] at h
  have he (a : (ZMod p)ˣ) :
      (uniform (GLtwo p)).avg (fun M => (proj X Y (M * diag a)).H) =
        (uniform (GLtwo p)).avg (fun M => (proj X Y M).H) :=
    uniform_reindex (Equiv.mulRight (diag a)) (fun M => (proj X Y M).H)
  simpa only [he,avg_const] using h

lemma proj_cost (b : ℝ) (hx : D p Z X ≤ b) (hy : D p Z Y ≤ b) :
    (uniform (GLtwo p)).avg (fun M => D p Z (proj X Y M)) ≤ b + D p X Y := by
  have h (M : GLtwo p) :
      D p Z (proj X Y M) ≤ b + ((proj X Y M).H - (X.H+Y.H)/2 + D p X Y)/2 := by
    rw [proj_add]
    rcases nz_row M with hu|hu
    · let a := Units.mk0 _ hu
      let V := Y.push (fun y => M.val 0 1 • y)
      have he := D_add (p := p) (dil X a) V Z
      rw [D_dil,dil_H] at he
      have hd := D_entropy (p := p) Y X
      rw [D_symm] at hd
      change D p Z (addLaw (dil X a) V) ≤ b +
        ((addLaw (dil X a) V).H - (X.H+Y.H)/2 + D p X Y)/2
      linarith
    · let a := Units.mk0 _ hu
      let U := X.push (fun x => M.val 0 0 • x)
      have he := D_add (p := p) (dil Y a) U Z
      rw [D_dil,dil_H,add_comm_law] at he
      change D p Z (addLaw U (dil Y a)) ≤ b +
        ((addLaw U (dil Y a)).H - (X.H+Y.H)/2 + D p X Y)/2
      linarith [D_entropy (p := p) X Y]
  have he := (uniform _).mono h
  simp only [avg_add,avg_div,avg_sub,avg_const] at he
  linarith [proj_avg (p := p) X Y]

end Polar

namespace Polar

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]
variable (R X Y : Dist G)

lemma row_start :
    row (start p X Y) = (uniform (GLtwo p)).join (proj X Y) := by
  apply test
  intro w
  simp only [start,row,proj,avg_push,avg_join]
  rfl

lemma start_joint :
    joint (start p X Y) = X.H + Y.H := by
  change ((uniform (GLtwo p)).join _).cond Prod.fst Prod.snd = _
  have h := ch_join (uniform (GLtwo p)) (fun M => (X.prod Y).push (lin M))
  simp only [H_equiv,H_prod,avg_const] at h
  exact h

lemma start_h :
    h (start p X Y) = (uniform (GLtwo p)).avg (fun M => (proj X Y M).H) := by
  rw [← row_h,row_start,ch_join]

lemma start_j : j (start p X Y) ≤ 2*D p X Y := by
  rw [j,start_joint,start_h]
  linarith [proj_avg (p := p) X Y]

lemma start_D : stepD (start p X Y) ≤ 6*D p X Y := by
  let u := uniform (GLtwo p)
  let k := D p X Y
  let t := proj (p := p) X Y
  have hx : D p X X ≤ 2*k := by
    have hh := D_triangle (p := p) X X Y
    unfold k
    linarith
  have hy : D p X Y ≤ 2*k := by unfold k; linarith [D_nn p X Y]
  have he : u.avg (fun a => D p X (t a)) ≤ 2*k + k :=
    proj_cost X Y X (2*k) hx hy
  have hh := (u.prod u).mono (fun z => entropy_bridge (p := p) (t z.1) (t z.2) X)
  have hd (z : GLtwo p) : D p (t z) X = D p X (t z) := D_symm _ _
  simp only [avg_prod,avg_add,avg_div,avg_const,hd] at hh
  rw [stepD,← row_h_plus,row_start,tagAdd_join,ch_join,start_h,avg_prod]
  change u.avg (fun a => u.avg (fun b => (addLaw (t a) (t b)).H)) -
    u.avg (fun a => (t a).H) ≤ 6*k
  linarith

lemma cost_ref (hr : Invar p R) (U : Dist G) :
    (addLaw U R).H = D p R U + (R.H+U.H)/2 := by
  have he : dil R (-1 : (ZMod p)ˣ) = R := by
    apply Dist.ext
    rintro y
    let a : (ZMod p)ˣ := -1
    let e : G ≃ G := Equiv.smulRight a.ne_zero
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (R.push_equiv e x).trans (hr _ a.ne_zero x).symm
  rw [D_symm,D_invar p U R hr,d,← Dist.neg_add (p := p),he,add_comm R.H]
  ring

lemma start_C (hr : Invar p R) :
    cost R (start p X Y) ≤ (R.d X+R.d Y)/2 + 2*D p X Y := by
  have he (U : Dist G) : D p R U = R.d U := by
    rw [D_symm,D_invar p U R hr,d_symm]
  let b := (R.d X+R.d Y)/2 + D p X Y/2
  have hx : D p R X ≤ b := by
    have ht := D_triangle (p := p) R X Y
    simp only [he] at ht ⊢
    unfold b
    linarith
  have hy : D p R Y ≤ b := by
    have ht := D_triangle (p := p) R Y X
    rw [D_symm Y X] at ht
    simp only [he] at ht ⊢
    unfold b
    linarith
  have h := proj_cost X Y R b hx hy
  rw [cost,row_start,noise_join,start_h]
  simp only [cost_ref R hr,avg_add,avg_div,avg_const]
  unfold b at h
  linarith [D_nn p X Y]

-- Initial bounds and selection of a layer with small mean leakage.
set_option maxHeartbeats 1000000 in
lemma init_stat (hr : Invar p R) (hk : 0 < D p X Y) :
    ∃ L : Layer p G, levD L ≤ 7 * D p X Y ∧
      levC R L ≤ (R.d X + R.d Y)/2 + (2 + 2^162)*D p X Y ∧
      2^159 * levE L ≤ D p X Y := by
  let L := tree p X Y 0
  have hj : levJ L = j (start p X Y) := avg_const (uniform Unit) _
  have hd : levD L = stepD (start p X Y) := avg_const (uniform Unit) _
  have hc : levC R L = cost R (start p X Y) := avg_const (uniform Unit) _
  obtain ⟨P,h₁,h₂,h₃⟩ := select_level R L _ hk
    (hj.trans_le (start_j X Y)) (hd.trans_le (start_D X Y))
  rw [hc] at h₂
  exact ⟨P,h₁,by linarith [start_C R X Y hr],h₃⟩

end Polar

end
end U4TransferDilationPFR
