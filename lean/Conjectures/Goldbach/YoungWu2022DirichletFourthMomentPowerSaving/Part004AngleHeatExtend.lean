import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib

-- AngleHeatExtend
section
open scoped InnerProductSpace ComplexConjugate

namespace YoungWu.Angle.Heat.Hecke

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {v u : ℕ → E}

theorem span_cases (sp : Submodule.span ℂ (Set.range v) = ⊤)
    {P : E → Prop} (on : ∀ n, P (v n)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℂ) x, P x → P (a • x)) (x : E) : P x := by
  have hx : x ∈ Submodule.span ℂ (Set.range v) := by rw [sp]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx
  rintro _ ⟨n, rfl⟩
  exact on n

theorem span_ext (sp : Submodule.span ℂ (Set.range v) = ⊤) {x y : E}
    (h : ∀ n, ⟪v n, x⟫_ℂ = ⟪v n, y⟫_ℂ) : x = y := by
  apply ext_inner_left ℂ
  refine span_cases sp (P := fun z => ⟪z, x⟫_ℂ = ⟪z, y⟫_ℂ) h ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [inner_add_left, inner_add_left, ha, hb]
  · intro c a ha
    rw [inner_smul_left, inner_smul_left, ha]

theorem span_prescription (sp : Submodule.span ℂ (Set.range v) = ⊤)
    (sym : ∀ a b, ⟪u a, v b⟫_ℂ = ⟪v a, u b⟫_ℂ) (x : E) :
    ∃ y, ∀ n, ⟪v n, y⟫_ℂ = ⟪u n, x⟫_ℂ := by
  refine span_cases sp (P := fun x => ∃ y, ∀ n, ⟪v n, y⟫_ℂ = ⟪u n, x⟫_ℂ) ?_ ?_ ?_ ?_ x
  · exact fun m => ⟨u m, fun n => (sym n m).symm⟩
  · exact ⟨0, fun _ => by simp⟩
  · rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun n => by rw [inner_add_right, inner_add_right, hx, hy]⟩
  · rintro c a ⟨x, hx⟩
    exact ⟨c • x, fun n => by rw [inner_smul_right, inner_smul_right, hx]⟩

theorem symmetric_extension (sp : Submodule.span ℂ (Set.range v) = ⊤)
    (sym : ∀ a b, ⟪u a, v b⟫_ℂ = ⟪v a, u b⟫_ℂ) :
    ∃ T : Module.End ℂ E, (∀ n, T (v n) = u n) ∧ T.IsSymmetric := by
  choose f hf using span_prescription sp sym
  let T : Module.End ℂ E :=
    { toFun := f
      map_add' := fun x y => span_ext sp fun n => by
        rw [hf, inner_add_right, inner_add_right, hf, hf]
      map_smul' := fun c x => span_ext sp fun n => by
        change ⟪v n, f (c • x)⟫_ℂ = ⟪v n, c • f x⟫_ℂ
        rw [hf, inner_smul_right, inner_smul_right, hf] }
  have h n : T (v n) = u n := span_ext sp fun i => (hf (v n) i).trans (sym i n)
  refine ⟨T, h, ?_⟩
  intro x y
  refine span_cases sp (P := fun a => ⟪T a, y⟫_ℂ = ⟪a, T y⟫_ℂ) ?_ ?_ ?_ ?_ x
  · intro n
    rw [h]
    exact (hf y n).symm
  · simp
  · intro a b ha hb
    rw [map_add, inner_add_left, inner_add_left, ha, hb]
  · intro c a ha
    rw [map_smul, inner_smul_left, inner_smul_left, ha]

end YoungWu.Angle.Heat.Hecke
end

-- AngleHeatPrefix
section
open Finset Real

namespace YoungWu.Angle.Heat.Hecke

variable {w m n d p K N : ℕ}

abbrev Vector := ℕ → ℝ
abbrev Cost := ℕ → Vector → ℝ

structure Quadratic (Q : Cost) : Prop where
  zero : ∀ w, Q w 0 = 0
  nonneg : ∀ w f, 0 ≤ Q w f
  split : ∀ w x y (t : ℝ), 0 ≤ t →
    t * Q w (x+y) ≤ (t+1) * Q w x + t*(t+1) * Q w y

noncomputable def piece (f : ℕ → Vector) (a L w : ℕ) : Vector :=
  f (min (a + L) (max a w)) - f a

noncomputable def norm2 (I : Finset ℕ) (x : Vector) : ℝ :=
  ∑ n ∈ I, x n ^ 2

theorem norm2_nonneg (I : Finset ℕ) (x : Vector) : 0 ≤ norm2 I x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem norm2_split {f : ℕ → Vector} (h : Monotone f) (I : Finset ℕ)
    (a L : ℕ) :
    norm2 I (f (a+L) - f a) + norm2 I (f (a+L+L) - f (a+L)) ≤
      norm2 I (f (a+L+L) - f a) := by
  rw [norm2, norm2, norm2, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  simp only [Pi.sub_apply]
  have h1 : f a n ≤ f (a+L) n := h (by omega : a ≤ a+L) n
  have h2 : f (a+L) n ≤ f (a+L+L) n := h (by omega : a+L ≤ a+L+L) n
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

variable {Q : Cost} {I S : Finset ℕ} {B : ℝ}

theorem piece_one (hq : Quadratic Q) (f : ℕ → Vector) (a w : ℕ) :
    Q w (piece f a 1 w) ≤ Q w (f (a+1) - f a) := by
  by_cases h : w ≤ a
  · rw [piece, max_eq_left h, min_eq_right (by omega), sub_self, hq.zero]
    exact hq.nonneg _ _
  · rw [piece, min_eq_left (by omega)]

theorem piece_double (hq : Quadratic Q) (f : ℕ → Vector) (a L w : ℕ)
    {t : ℝ} (tp : 0 ≤ t) :
    t * Q w (piece f a (L+L) w) ≤
      (t+1) * (Q w (piece f a L w) + Q w (piece f (a+L) L w)) +
      t*(t+1) * Q w (f (a+L) - f a) := by
  by_cases h : w ≤ a+L
  · have e : piece f a (L+L) w = piece f a L w := by
      unfold piece
      rw [min_eq_right (by omega), min_eq_right (by omega)]
    rw [e]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (hq.nonneg _ _))
    exact mul_le_mul (by linarith) (le_add_of_nonneg_right (hq.nonneg ..))
      (hq.nonneg ..) (by positivity)
  · have e : piece f a (L+L) w = piece f (a+L) L w + (f (a+L) - f a) := by
      unfold piece
      rw [max_eq_right (by omega), max_eq_right (by omega), ← add_assoc, sub_add_sub_cancel]
    rw [e]
    apply (hq.split w _ _ t tp).trans
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (hq.nonneg ..)) (by positivity)) _

theorem budget_step {t B A C X Y : ℝ} (tp : 0 < t) (bp : 0 ≤ B) (cp : 0 ≤ C)
    (h : t * X ≤ (t+1) * Y + t*(t+1) * (B*A))
    (k : Y ≤ t^2 * B * (A+C)) :
    X ≤ (t+1)^2 * B * (A+C) := by
  apply (mul_le_mul_iff_right₀ tp).mp
  apply h.trans
  refine (add_le_add (mul_le_mul_of_nonneg_left k (by positivity)) (le_refl _)).trans ?_
  linarith only [show 0 ≤ t*(t+1)*B*C by positivity]

theorem piece_bound (hq : Quadratic Q) (bp : 0 ≤ B)
    (fixed : ∀ x, (∑ w ∈ S, Q w x) ≤ B * norm2 I x)
    {f : ℕ → Vector} (h : Monotone f) (s a : ℕ) :
    (∑ w ∈ S, Q w (piece f a (2^s) w)) ≤
      ((s:ℝ)+1)^2 * B * norm2 I (f (a+2^s) - f a) := by
  induction s generalizing a with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, one_mul]
    exact (sum_le_sum (fun w _ => piece_one hq f a w)).trans (fixed _)
  | succ s ih =>
    let L := 2^s
    let t := (s : ℝ)+1
    have tp : 0 < t := by unfold t; positivity
    have c : 0 ≤ norm2 I (f (a+L+L) - f (a+L)) := norm2_nonneg _ _
    have u := norm2_split h I a L
    rw [pow_succ, mul_two, Nat.cast_succ, ← add_assoc a]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (t+1)^2 * B))
    have y := add_le_add (ih a) (ih (a+L))
    rw [← mul_add] at y
    apply budget_step tp bp c _ y
    have z := sum_le_sum (s := S) fun w _ => piece_double hq f a L w tp.le
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at z
    exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left (fixed _) (by positivity)) _)

theorem monotone_bound (hq : Quadratic Q) (bp : 0 ≤ B)
    (fixed : ∀ x, (∑ w ∈ S, Q w x) ≤ B * norm2 I x)
    {f : ℕ → Vector} (h : Monotone f) (hz : f 0 = 0)
    (s : ℕ) (hs : ∀ w ∈ S, w ≤ 2^s) :
    (∑ w ∈ S, Q w (f w)) ≤ ((s:ℝ)+1)^2 * B * norm2 I (f (2^s)) := by
  have u := piece_bound hq bp fixed h s 0
  rw [zero_add, hz, sub_zero] at u
  apply le_trans _ u
  refine sum_le_sum fun w hw => le_of_eq ?_
  rw [piece, zero_add, max_eq_right (Nat.zero_le _), min_eq_right (hs w hw), hz, sub_zero]

end YoungWu.Angle.Heat.Hecke
end

-- RSSweep
section
open Real Set MeasureTheory
namespace YoungWu.Band.Split
noncomputable section

def gross (ε P x y : ℝ) :=
  exp ((1/2+ε)*(P+y)-P) + exp (3*P/64+x+y/8) +
    exp (P/8+x-7*y/8) + exp (-P/2+x+2*y)

def goalSize (ε P : ℝ) := exp ((-(1/14)+2*ε)*P)
def fromLeft (a y : ℝ) := exp ((a-y)/8)
def fromRight (b y : ℝ) := exp ((y-b)/8)

variable {P a b ε y : ℝ}

theorem gross_front (hp : 0 ≤ P) (he : 0 ≤ ε)
    (ha : 5*P/14 ≤ a) (hb : b ≤ 3*P/7) (ay : a ≤ y) (yb : y ≤ b) :
    gross ε P (-y) y ≤ 2*goalSize ε P*(fromLeft a y+fromRight b y) := by
  let L := goalSize ε P * fromLeft a y
  let R := goalSize ε P * fromRight b y
  have j := mul_le_mul_of_nonneg_left (show y ≤ P by linarith) he
  have i := mul_nonneg he hp
  have v : exp ((1/2+ε)*(P+y)-P) ≤ R := by
    rw [show R=exp ((-(1/14)+2*ε)*P)*exp ((y-b)/8) from rfl,← Real.exp_add,exp_le_exp]
    linarith only [j,hp,hb,yb]
  have w : exp (3*P/64+ -y+y/8) ≤ L := by
    unfold L goalSize fromLeft
    rw [← Real.exp_add,exp_le_exp]
    linarith
  have u : exp (P/8+ -y-7*y/8) ≤ L := by
    unfold L goalSize fromLeft
    rw [← Real.exp_add,exp_le_exp]
    linarith
  have t : exp (-P/2+ -y+2*y) ≤ R := by
    unfold R goalSize fromRight
    rw [← Real.exp_add,exp_le_exp]
    linarith
  exact (add_le_add (add_le_add (add_le_add v w) u) t).trans_eq
    (by unfold L R;ring)

theorem gross_last (hp : 0 ≤ P) (he : 0 ≤ ε)
    (ha : 5*P/14 ≤ b) (hb : b ≤ 3*P/7) (yb : y ≤ b) :
    gross ε P (y-2*b) y ≤ 4*goalSize ε P*fromRight b y := by
  have j := mul_le_mul_of_nonneg_left (show y ≤ P by linarith) he
  have i := mul_nonneg he hp
  rw [mul_assoc,show (4:ℝ)=1+1+1+1 by norm_num,add_mul,add_mul,add_mul,one_mul,gross]
  unfold goalSize fromRight
  simp only [← Real.exp_add]
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · rw [exp_le_exp];linarith only [j,hp,hb,yb]
      · rw [exp_le_exp];linarith
    · rw [exp_le_exp];linarith
  · rw [exp_le_exp];linarith

theorem left_integral (a : ℝ) :
    IntegrableOn (fromLeft a) (Ioi a) ∧ (∫ y in Ioi a, fromLeft a y) = 8 := by
  have e : fromLeft a = fun y => exp (a/8) * exp (-(1/8)*y) := by
    funext y;rw [fromLeft,← Real.exp_add];congr 1;ring
  have h : -(1/8:ℝ) < 0 := by norm_num
  rw [e]
  refine ⟨(integrableOn_exp_mul_Ioi h a).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Ioi h,
    show -(1/8:ℝ)*a = -(a/8) by ring,exp_neg]
  have g := exp_pos (a/8)
  field_simp

theorem right_integral (b : ℝ) :
    IntegrableOn (fromRight b) (Iic b) ∧ (∫ y in Iic b, fromRight b y) = 8 := by
  have e : fromRight b = fun y => exp (-(b/8)) * exp (1/8*y) := by
    funext y;rw [fromRight,← Real.exp_add];congr 1;ring
  have h : 0 < (1/8:ℝ) := by norm_num
  rw [e]
  refine ⟨(integrableOn_exp_mul_Iic h b).const_mul _,?_⟩
  rw [integral_const_mul,integral_exp_mul_Iic h,show (1/8:ℝ)*b = b/8 by ring,exp_neg]
  have g := exp_pos (b/8)
  field_simp

variable {F : ℝ → ℝ → ℂ} {C : ℝ}
theorem first_sweep (hc : 0 ≤ C) (hp : 0 ≤ P) (he : 0 ≤ ε)
    (ha : 5*P/14 ≤ a) (hb : b ≤ 3*P/7)
    (h : ∀ x y, x ≤ 0 → ‖F x y‖ ≤ C * gross ε P x y) :
    ‖∫ y in Ioc a b, F (-y) y‖ ≤ 32*C*goalSize ε P := by
  obtain ⟨hl,el⟩ := left_integral a
  obtain ⟨hr,er⟩ := right_integral b
  have il : Ioc a b ⊆ Ioi a := fun _ h => h.1
  have ir : Ioc a b ⊆ Iic b := fun _ h => h.2
  have gl := hl.mono_set il
  have gr := hr.mono_set ir
  have u : 0 < goalSize ε P := exp_pos _
  have z := ((gl.add gr).const_mul (2*goalSize ε P)).const_mul C
  apply (norm_integral_le_of_norm_le z ?_).trans
  · rw [integral_const_mul,integral_const_mul,integral_add' gl gr]
    have l := setIntegral_mono_set (s:=Ioc a b) hl (.of_forall (fun y => (exp_pos ((a-y)/8)).le))
      (.of_forall (fun _ hy => il hy))
    have r := setIntegral_mono_set (s:=Ioc a b) hr (.of_forall (fun y => (exp_pos ((y-b)/8)).le))
      (.of_forall (fun _ hy => ir hy))
    rw [el] at l
    rw [er] at r
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add l r) (by positivity)) hc).trans_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (h (-y) y (by linarith [hy.1])).trans
      (mul_le_mul_of_nonneg_left (gross_front hp he ha hb hy.1.le hy.2) hc)

theorem last_sweep (hc : 0 ≤ C) (hp : 0 ≤ P) (he : 0 ≤ ε)
    (ha : 5*P/14 ≤ b) (hb : b ≤ 3*P/7)
    (h : ∀ x y, x ≤ 0 → ‖F x y‖ ≤ C * gross ε P x y) :
    ‖∫ y in Iic b, F (y-2*b) y‖ ≤ 32*C*goalSize ε P := by
  obtain ⟨hr,er⟩ := right_integral b
  have z := (hr.const_mul (4*goalSize ε P)).const_mul C
  apply (norm_integral_le_of_norm_le z ?_).trans
  · rw [integral_const_mul,integral_const_mul,er];exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    exact (h (y-2*b) y (by linarith [mem_Iic.mp hy])).trans
      (mul_le_mul_of_nonneg_left (gross_last hp he ha hb hy) hc)

end
end YoungWu.Band.Split
end
