import Mathlib

/-! Integer polynomial envelopes for a short arithmetic progression. -/

namespace QuadAP.Cubic

structure P where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def P.eval (p : P) (i : ℕ) : ℤ := p.a + i * (p.b + i * (p.c + i * p.d))

def P.scale (x : ℤ) (p : P) : P :=
  ⟨x*p.a,x*p.b,x*p.c,x*p.d⟩

def const (x : ℤ) : P := ⟨x,0,0,0⟩
def linear (a b : ℤ) : P := ⟨a,b,0,0⟩

instance : Add P := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩⟩
instance : Sub P := ⟨fun p q => ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩⟩

/-- Multiply by an affine function, bounding the last factor of the fourth power. -/
def P.proj (p : P) (u : Bool) (n : ℕ) (x y : ℤ) : P :=
  ⟨p.a*x, p.b*x+p.a*y, p.c*x+p.b*y, p.d*x+p.c*y+
    (if u then max 0 (n*p.d*y) else min 0 (n*p.d*y))⟩

def rounded (u : Bool) (x z : ℤ) : ℤ :=
  if u then -((-z) / x) else z / x

def P.round (p : P) (u : Bool) (x : ℤ) : P :=
  ⟨rounded u x p.a, rounded u x p.b, rounded u x p.c, rounded u x p.d⟩

theorem eval_add (p q : P) (i : ℕ) : (p+q).eval i = p.eval i + q.eval i := by
  change (⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩ : P).eval i = _
  simp only [P.eval]
  ring

theorem eval_sub (p q : P) (i : ℕ) : (p-q).eval i = p.eval i - q.eval i := by
  change (⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩ : P).eval i = _
  simp only [P.eval]
  ring

theorem eval_scale (x : ℤ) (p : P) (i : ℕ) : (p.scale x).eval i = x * p.eval i := by
  simp only [P.eval,P.scale]
  ring

theorem eval_const (x : ℤ) (i : ℕ) : (const x).eval i = x := by
  simp [P.eval,const]

theorem eval_linear (a b : ℤ) (i : ℕ) : (linear a b).eval i = a + i*b := by
  simp [P.eval,linear]

theorem proj_upper (p : P) (x y : ℤ) {n i : ℕ} (hi : i < n) :
    p.eval i * (x+i*y) ≤ (p.proj true n x y).eval i := by
  have h : i*p.d*y ≤ max 0 (n*p.d*y) := by
    rw [mul_assoc,mul_assoc (n:ℤ)]
    rcases le_total 0 (p.d*y) with h|h
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le : (i:ℤ) ≤ n) h).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h).trans (le_max_left _ _)
  simp only [P.eval,P.proj,ite_true]
  linear_combination (i:ℤ)^3 * h

theorem proj_lower (p : P) (x y : ℤ) {n i : ℕ} (hi : i < n) :
    (p.proj false n x y).eval i ≤ p.eval i * (x+i*y) := by
  have h : min 0 (n*p.d*y) ≤ i*p.d*y := by
    rw [mul_assoc,mul_assoc (i:ℤ)]
    rcases le_total 0 (p.d*y) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg (Int.natCast_nonneg _) h)
    · exact (min_le_right _ _).trans
        (mul_le_mul_of_nonpos_right (by exact_mod_cast hi.le : (i:ℤ) ≤ n) h)
  simp only [P.eval,P.proj,Bool.false_eq_true,ite_false]
  linear_combination (i:ℤ)^3 * h

private theorem eval_mono {p q : P} (i : ℕ)
    (a : p.a ≤ q.a) (b : p.b ≤ q.b) (c : p.c ≤ q.c) (d : p.d ≤ q.d) :
    p.eval i ≤ q.eval i := by
  unfold P.eval
  gcongr

theorem round_upper (p : P) (i : ℕ) {x : ℤ} (hx : 0 < x) :
    p.eval i ≤ x * (p.round true x).eval i := by
  have h (z : ℤ) : z ≤ x * rounded true x z := by
    change z ≤ x * -((-z)/x)
    rw [mul_neg,mul_comm]
    exact le_neg.mpr (Int.ediv_mul_le _ hx.ne')
  rw [← eval_scale]
  exact eval_mono i (h _) (h _) (h _) (h _)

theorem round_lower (p : P) (i : ℕ) {x : ℤ} (hx : 0 < x) :
    x * (p.round false x).eval i ≤ p.eval i := by
  have h (z : ℤ) : x * rounded false x z ≤ z := by
    rw [mul_comm]
    exact Int.ediv_mul_le _ hx.ne'
  rw [← eval_scale]
  exact eval_mono i (h _) (h _) (h _) (h _)

end QuadAP.Cubic
