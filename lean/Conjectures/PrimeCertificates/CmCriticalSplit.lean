import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/- Critical split in the Eisenstein integers.
   Based on the descent and zero-orbit argument of E0a-low, section 5,
   https://github.com/fchvvjchvccj-cmyk/prime-certificates-bit-complexity/blob/main/docs/E0a-low.md
   The addition and divisibility identities use the argument in tools/e0a/LoLift.lean.

   The cubic obstruction uses descent modulo two. For the zero orbit we
   certify periods modulo two and three and the small factors modulo 24.
   For a nonzero minimum we work with integral norms throughout. The last
   check computes the unique possible quotient for each pair in a box.
-/
namespace CMSplit

def F (u v : ℤ) := u^3 + 3*u^2*v - 6*u*v^2 + v^3

theorem parity (u v : ℤ) (he : F u v = 0) : ∃ r s : ℤ, u = 2*r ∧ v = 2*s := by
  have h : (u % 2)^3 + 3*(u % 2)^2*(v % 2) - 6*(u % 2)*(v % 2)^2 + (v % 2)^3 ≡ 0 [ZMOD 2] := by
    have hu : u % 2 ≡ u [ZMOD 2] := by unfold Int.ModEq; omega
    have hv : v % 2 ≡ v [ZMOD 2] := by unfold Int.ModEq; omega
    rw [← he]
    exact (((hu.pow 3).add (((Int.ModEq.refl 3).mul (hu.pow 2)).mul hv)).sub
      (((Int.ModEq.refl 6).mul hu).mul (hv.pow 2))).add (hv.pow 3)
  refine ⟨u/2,v/2,?_⟩
  rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with h₁|h₁ <;>
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h₂|h₂ <;>
    rw [h₁,h₂] at h
  · omega
  all_goals exact False.elim ((by decide : ¬ _) h)

theorem cubic_zero (u v : ℤ) (he : F u v = 0) : u = 0 ∧ v = 0 := by
  by_cases hz : u = 0 ∧ v = 0
  · exact hz
  obtain ⟨r,s,hr,hs⟩ := parity u v he
  rw [hr,hs] at he
  have eq : F (2*r) (2*s) = 8 * F r s := by unfold F; ring
  rw [eq] at he
  obtain ⟨h₁,h₂⟩ := cubic_zero r s (by omega)
  omega
termination_by u.natAbs + v.natAbs
decreasing_by omega

end CMSplit

namespace CMSplit
abbrev E := QuadraticAlgebra ℤ (-1) (-1)
def A (t : ℤ) : E := ⟨t,-t⟩
def N (x : E) := x.re^2 - x.re*x.im + x.im^2

theorem N_mul (x y : E) : N (x*y) = N x * N y := by
  simp [N]; ring

theorem N_nonneg (x : E) : 0 ≤ N x := by
  unfold N
  nlinarith [sq_nonneg x.re,sq_nonneg x.im,sq_nonneg (x.re-x.im)]

theorem N_zero {x : E} (h : N x = 0) : x = 0 := by
  unfold N at h
  have : x.re^2 + x.im^2 ≤ 0 := by nlinarith [sq_nonneg (x.re-x.im)]
  ext <;> simp <;> nlinarith [sq_nonneg x.re,sq_nonneg x.im]

theorem A_not_cube {t : ℤ} (ht : t ≠ 0) (l : E) : l^3 ≠ A t := by
  intro h
  have e : F l.re l.im = (l^3).re + (l^3).im := by simp [F,pow_succ]; ring
  rw [h] at e
  have he : F l.re l.im = 0 := by simpa [A] using e
  obtain ⟨h₁,h₂⟩ := cubic_zero _ _ he
  have hl : l = 0 := by ext <;> simp [h₁,h₂]
  have hc := congrArg QuadraticAlgebra.re h
  simp [hl,A] at hc
  omega

def Sol (k u v : E) := u^2 + v^2 = k*(1+u*v)

theorem split_to_sol {t : ℤ} (ht : t ≠ 0) {x y : E}
    (he : (1+A t*x)*(1+A t*y) = 1+(A t)^4) :
    ∃ k : E, x+y = A t*k ∧ Sol k (A t) x ∧ Sol k (A t) y := by
  let k := (A t)^2-x*y
  have hh : A t * (x+y-A t*k) = 0 := by
    unfold k
    linear_combination he
  have hm := congrArg N hh
  rw [N_mul,show N (0:E) = 0 by simp [N]] at hm
  have hp : N (A t) ≠ 0 := by
    intro e
    have hh := congrArg QuadraticAlgebra.re (N_zero e)
    exact ht hh
  have hs := sub_eq_zero.mp (N_zero ((mul_eq_zero.mp hm).resolve_left hp))
  refine ⟨k,hs,?_,?_⟩
  · unfold Sol; unfold k at *
    linear_combination x*hs
  · unfold Sol; unfold k at *
    linear_combination y*hs

theorem swap {k u v : E} (h : Sol k u v) : Sol k v u := by
  unfold Sol at *
  rw [add_comm,mul_comm v u]
  exact h

theorem jump {k u v : E} (h : Sol k u v) : Sol k u (k*u-v) := by
  unfold Sol at *
  linear_combination h

theorem jump_identity {k u v : E} (h : Sol k u v) : v*(k*u-v) = u^2-k := by
  unfold Sol at *
  linear_combination -h

inductive Reach (k : E) (u v : E) : E → E → Prop where
| start : Reach k u v u v
| flip {x y} : Reach k u v x y → Reach k u v y x
| move {x y} : Reach k u v x y → Reach k u v x (k*x-y)

theorem descent {k u v : E} (h : Sol k u v) :
    ∃ x y, Reach k u v x y ∧ Sol k x y ∧ N x ≤ N y ∧
      N y ≤ N (k*x-y) ∧ N x ≤ N (k*y-x) := by
  classical
  let P (n : ℕ) := ∃ x y, Reach k u v x y ∧ Sol k x y ∧ (N x + N y).toNat = n
  have ex : ∃ n, P n := ⟨_,u,v,.start,h,rfl⟩
  obtain ⟨x,y,hr,hs,he⟩ := Nat.find_spec ex
  have bound : ∀ r s, Reach k u v r s → Sol k r s → N x + N y ≤ N r + N s := by
    intro r s h₁ h₂
    have hh := Nat.find_min' ex (show P (N r + N s).toNat from ⟨r,s,h₁,h₂,rfl⟩)
    have := N_nonneg r
    have := N_nonneg s
    omega
  have h₁ := bound _ _ hr.move (jump hs)
  have h₂ := bound _ _ hr.flip.move (jump (swap hs))
  rcases le_total (N x) (N y) with hle|hle
  · exact ⟨x,y,hr,hs,hle,by omega,by omega⟩
  · exact ⟨y,x,hr.flip,swap hs,hle,by omega,by omega⟩

end CMSplit

namespace CMSplit

def term (l : E) : ℕ → E
| 0 => 0
| 1 => l
| j+2 => l^2 * term l (j+1) - term l j

def Adj (l u v : E) := ∃ j, (u = term l j ∧ v = term l (j+1)) ∨
    (v = term l j ∧ u = term l (j+1)) ∨
    (u = -term l j ∧ v = -term l (j+1)) ∨ (v = -term l j ∧ u = -term l (j+1))

theorem adj_flip {l u v : E} (h : Adj l u v) : Adj l v u := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by tauto⟩

theorem adj_move {l u v : E} (h : Adj l u v) : Adj l u (l^2*u-v) := by
  obtain ⟨j,hj⟩ := h
  rcases hj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · cases j with
    | zero => exact ⟨0,Or.inr (Or.inr (Or.inl (by simp [term])))⟩
    | succ j =>
      refine ⟨j,Or.inr (Or.inl ⟨?_,rfl⟩)⟩
      rw [show term l (j+1+1) = l^2 * term l (j+1) - term l j from rfl]; ring
  · exact ⟨j+1,Or.inl ⟨rfl,rfl⟩⟩
  · cases j with
    | zero => exact ⟨0,Or.inl (by simp [term])⟩
    | succ j =>
      refine ⟨j,Or.inr (Or.inr (Or.inr ⟨?_,rfl⟩))⟩
      rw [show term l (j+1+1) = l^2 * term l (j+1) - term l j from rfl]; ring
  · refine ⟨j+1,Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))⟩
    rw [show term l (j+1+1) = l^2 * term l (j+1) - term l j from rfl]
    ring

theorem adj_back {l u v x y : E} (hr : Reach (l^2) u v x y) (h : Adj l x y) :
    Adj l u v := by
  induction hr with
  | start => exact h
  | flip _ ih => exact ih (adj_flip h)
  | move _ ih =>
    apply ih
    simpa only [sub_sub_cancel] using adj_move h

theorem zero_orbit {k u v l : E} (hr : Reach k u v 0 l) (hs : Sol k 0 l) :
    Adj l u v := by
  have hk : l^2 = k := by simpa [Sol] using hs
  subst k
  exact adj_back hr ⟨0,Or.inl ⟨rfl,rfl⟩⟩

theorem orbit_index {t : ℤ} (ht : t ≠ 0) {l x : E} (h : Adj l (A t) x)
    (hx : x ≠ 0) (hy : x ≠ (A t)^3) :
    ∃ j : ℕ, 3 ≤ j ∧ (A t = term l j ∨ A t = -term l j) := by
  have ha : A t ≠ 0 := fun eq => ht (congrArg QuadraticAlgebra.re eq)
  have h₁ : term l 2 = l^3 := by simp [term]; ring
  have h₂ : A t ≠ term l 2 := h₁.symm ▸ (A_not_cube ht l).symm
  have h₃ : A t ≠ -term l 2 := by
    rw [h₁,show -l^3 = (-l)^3 by ring]
    exact (A_not_cube ht (-l)).symm
  obtain ⟨j,hj⟩ := h
  match j with
  | 0 =>
    simp only [term, neg_zero] at hj
    tauto
  | 1 =>
    rcases hj with ⟨e,r⟩|⟨_,e⟩|⟨e,r⟩|⟨_,e⟩
    · exact False.elim (hy (by rw [e,r,h₁]; rfl))
    · exact False.elim (h₂ e)
    · exact False.elim (hy (by rw [e,r,h₁,show term l 1 = l from rfl];ring))
    · exact False.elim (h₃ e)
  | 2 => exact ⟨3,by decide,by tauto⟩
  | j+3 =>
    rcases hj with ⟨e,_⟩|⟨_,e⟩|⟨e,_⟩|⟨_,e⟩
    · exact ⟨j+3,by omega,.inl e⟩
    · exact ⟨j+4,by omega,.inl e⟩
    · exact ⟨j+3,by omega,.inr e⟩
    · exact ⟨j+4,by omega,.inr e⟩

end CMSplit

namespace CMSplit

@[simp] theorem E_re_one : (1 : E).re = 1 := rfl
@[simp] theorem E_im_one : (1 : E).im = 0 := rfl

def SmallCase (t : ℤ) : Prop :=
  ∃ k x u v : E, Sol k (A t) x ∧ Sol k u v ∧
    0 < N u ∧ N u ≤ N v ∧ N v ≤ N (k*u-v) ∧ N u ≤ N (k*v-u)

def SequenceCase (t : ℤ) : Prop :=
  ∃ l : E, ∃ j : ℕ, 3 ≤ j ∧ (A t = term l j ∨ A t = -term l j)

theorem reduction {t : ℤ} (ht : 4 ≤ t) (x y : E)
    (he : (1+A t*x)*(1+A t*y) = 1+(A t)^4)
    (hx : N (1+A t*x) ≠ 1) (hy : N (1+A t*y) ≠ 1) :
    SmallCase t ∨ SequenceCase t := by
  obtain ⟨k,_,hs,_⟩ := split_to_sol (by omega) he
  obtain ⟨u,v,hr,h,huv,hv,hu⟩ := descent hs
  by_cases hz : N u = 0
  · have hzero := N_zero hz
    subst u
    have hadj := zero_orbit hr h
    have hn : x ≠ 0 := by intro eq; simp [eq,N] at hx
    have hn' : x ≠ (A t)^3 := by
      intro eq
      rw [eq,show 1+A t*(A t)^3 = 1+(A t)^4 by ring] at he
      have hmul : (1+(A t)^4)*(A t*y) = 0 := by linear_combination he
      have hN := congrArg N hmul
      rw [N_mul,N_mul,show N (0:E) = 0 by simp [N]] at hN
      have hp : N (1+(A t)^4) ≠ 0 := by
        intro hn0
        have h₀ := congrArg QuadraticAlgebra.im (N_zero hn0)
        have e : (1+(A t)^4).im = -9*t^4 := by simp [A,pow_succ];ring
        rw [e,QuadraticAlgebra.im_zero] at h₀
        have : 0 < t^4 := by positivity
        omega
      have ha : N (A t) ≠ 0 := by
        intro hn0
        have h₀ := congrArg QuadraticAlgebra.re (N_zero hn0)
        simp [A] at h₀
        omega
      have ey := N_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hN).resolve_left hp)).resolve_left ha)
      simp [ey,N] at hy
    exact .inr ⟨v,orbit_index (by omega) hadj hn hn'⟩
  · have := N_nonneg u
    exact .inl ⟨k,x,u,v,hs,h,by omega,huv,hv,hu⟩

def pair (x : ℤ × ℤ) : E := ⟨x.1,x.2⟩
def mulP (x y : ℤ × ℤ) := (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)
def plusP (x : ℤ × ℤ) := (1+x.1,x.2)
theorem pair_mul (x y : ℤ × ℤ) : pair (mulP x y) = pair x * pair y := by
  ext <;> simp [pair,mulP] <;> ring
theorem pair_add (x : ℤ × ℤ) : pair (plusP x) = 1 + pair x := by
  ext <;> simp [pair,plusP]

def Frozen : Prop := (by
  classical
  exact
    ∀ (a c : ℕ), 2 ≤ a →
      let t : ℤ := 2 ^ a * 3 ^ c
      let A : ℤ × ℤ := (t, -t)
      let mul := fun x y : ℤ × ℤ =>
        (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
      let oneAdd := fun x : ℤ × ℤ => (1 + x.1, x.2)
      let norm := fun x : ℤ × ℤ => x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
      ∀ x y : ℤ × ℤ,
        let u := oneAdd (mul A x)
        let v := oneAdd (mul A y)
        mul u v = oneAdd (mul (mul A A) (mul A A)) → norm u = 1 ∨ norm v = 1)

theorem failure_cases (hf : ¬ Frozen) :
    ∃ a c : ℕ, 2 ≤ a ∧
      (SmallCase (2^a*3^c) ∨ SequenceCase (2^a*3^c)) := by
  by_contra none
  apply hf
  intro a c ha t B m o n x y u v he
  have ht : 4 ≤ t := by
    have h₁ : (2:ℤ)^2 ≤ 2^a := pow_le_pow_right₀ (by decide) ha
    have h₂ : (1:ℤ) ≤ 3^c := one_le_pow₀ (by decide)
    unfold t
    nlinarith
  have h := congrArg pair he
  change pair (mulP (plusP (mulP B x)) (plusP (mulP B y))) =
    pair (plusP (mulP (mulP B B) (mulP B B))) at h
  simp only [pair_mul,pair_add,show pair B = A t from rfl] at h
  rw [show A t * A t * (A t * A t) = A t ^ 4 by ring] at h
  change N (pair (plusP (mulP B x))) = 1 ∨ N (pair (plusP (mulP B y))) = 1
  simp only [pair_add,pair_mul,show pair B = A t from rfl]
  by_contra hbad
  exact none ⟨a,c,ha,reduction ht _ _ h (fun e => hbad (.inl e)) (fun e => hbad (.inr e))⟩

end CMSplit

namespace CMSplit
@[simp] theorem N_one : N 1 = 1 := by simp [N]
@[simp] theorem N_neg (z : E) : N (-z) = N z := by simp [N]
@[simp] theorem N_z : N 0 = 0 := by simp [N]
theorem N_pow (z : E) (n : ℕ) : N (z^n) = N z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,N_mul,ih,pow_succ]
theorem N_le (x y : E) : N (x+y) ≤ 2*N x + 2*N y := by
  have h := N_nonneg (x-y)
  simp [N] at *
  linarith
theorem N_low (x y : E) : 2*N x ≤ 4*N (x-y) + 4*N y := by
  have h := N_le (x-y) y
  rw [sub_add_cancel] at h
  omega
theorem N_bound (x : E) : 3*x.re^2 ≤ 4*N x ∧ 3*x.im^2 ≤ 4*N x := by
  unfold N
  constructor <;> nlinarith [sq_nonneg (x.re-2*x.im),sq_nonneg (2*x.re-x.im)]
theorem N_div {x y : E} (h : x ∣ y) : N x ∣ N y := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨N v,N_mul _ _⟩
def U (k : E) : ℕ → E
| 0 => 0
| 1 => 1
| n+2 => k*U k (n+1)-U k n
theorem tU (l : E) (j : ℕ) : term l j = l * U (l^2) j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [term,U]
  | one => simp [term,U]
  | more n a b => rw [term,U,a,b]; ring
theorem Uadd (k : E) (m n : ℕ) :
    U k (m+n+1) = U k (m+1)*U k (n+1)-U k m*U k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => rw [show m+1+1 = m+2 by rfl,U]; simp [U]; ring
  | more j a b =>
    change k*U k (m+j+1+1)-U k (m+j+1)=_
    rw [← Nat.add_assoc m j 1] at b
    rw [a,b,show U k (j+2+1)=k*U k (j+2)-U k (j+1) from rfl,
      show U k (j+2)=k*U k (j+1)-U k j from rfl]
    ring
theorem Udiv (k : E) {m n : ℕ} (h : m ∣ n) : U k m ∣ U k n := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => simp [U]
  | succ i ih =>
    cases m with
    | zero => simp [U]
    | succ m =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Uadd]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
theorem Ugrow (l : E) (hl : 3 ≤ N l) (m : ℕ) :
    N (U (l^2) m) < N (U (l^2) (m+1)) := by
  induction m with
  | zero => simp [U]
  | succ m ih =>
    rw [show m.succ+1 = m+2 by rfl,U]
    have h := N_low (l^2*U (l^2) (m+1)) (U (l^2) m)
    rw [N_mul,N_pow] at h
    have a := mul_le_mul_of_nonneg_right (show (9:ℤ) ≤ N l^2 by nlinarith)
      (N_nonneg (U (l^2) (m+1)))
    have := N_nonneg (U (l^2) m)
    linarith
end CMSplit

namespace CMSplit
def red (d : ℤ) (x : E) : E := ⟨x.re % d,x.im % d⟩
theorem red_congr {d : ℤ} {x y : E} (h : red d x = red d y) :
    x.re ≡ y.re [ZMOD d] ∧ x.im ≡ y.im [ZMOD d] :=
  ⟨congrArg QuadraticAlgebra.re h,congrArg QuadraticAlgebra.im h⟩
theorem red_eq {d : ℤ} {x y : E} (a : x.re ≡ y.re [ZMOD d]) (b : x.im ≡ y.im [ZMOD d]) :
    red d x = red d y := by ext; exact a; exact b
theorem red_self (d : ℤ) (x : E) : red d (red d x) = red d x := by
  simp [red]
theorem red_norm {d : ℤ} {x y : E} (h : red d x = red d y) : N x ≡ N y [ZMOD d] := by
  obtain ⟨a,b⟩ := red_congr h
  exact ((a.pow 2).sub (a.mul b)).add (b.pow 2)
theorem red_mul {d : ℤ} {x y z w : E} (h : red d x = red d y) (g : red d z = red d w) :
    red d (x*z) = red d (y*w) := by
  obtain ⟨a,b⟩ := red_congr h
  obtain ⟨c,e⟩ := red_congr g
  exact red_eq ((a.mul c).add ((b.mul_left (-1)).mul e))
    (((a.mul e).add (b.mul c)).add ((b.mul_left (-1)).mul e))
theorem red_sub {d : ℤ} {x y z w : E} (h : red d x = red d y) (g : red d z = red d w) :
    red d (x-z) = red d (y-w) := by
  obtain ⟨a,b⟩ := red_congr h
  obtain ⟨c,e⟩ := red_congr g
  exact red_eq (a.sub c) (b.sub e)
theorem red_add {d : ℤ} {x y z w : E} (h : red d x = red d y) (g : red d z = red d w) :
    red d (x+z) = red d (y+w) := by
  obtain ⟨a,b⟩ := red_congr h
  obtain ⟨c,e⟩ := red_congr g
  exact red_eq (a.add c) (b.add e)
theorem red_sq {d : ℤ} {x y : E} (h : red d x = red d y) :
    red d (x^2) = red d (y^2) := by simpa only [sq] using red_mul h h

def run (d : ℤ) (z : E) : ℕ → E × E
| 0 => (red d 0,red d 1)
| i+1 => let s := run d z i; (s.2,red d (z^2*s.2-s.1))

theorem run_ok (d : ℤ) (l : E) (i : ℕ) :
    run d (red d l) i = (red d (U (l^2) i),red d (U (l^2) (i+1))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih]
    exact Prod.ext rfl (red_sub (red_mul (red_sq (red_self _ _)) (red_self _ _)) (red_self _ _))

theorem run_mod (d : ℤ) (z : E) (p : ℕ) (hp : 0 < p)
    (h : run d z p = run d z 0) (i : ℕ) : run d z i = run d z (i % p) := by
  by_cases hi : i < p
  · rw [Nat.mod_eq_of_lt hi]
  have hh (j : ℕ) : run d z (p+j) = run d z j := by
    induction j with
    | zero => exact h
    | succ j ih => rw [← Nat.add_assoc,run,ih]; rfl
  rw [Nat.mod_eq_sub_mod (by omega : p ≤ i),← run_mod d z p hp h (i-p)]
  exact (show run d z i = run d z (p+(i-p)) by rw [Nat.add_sub_of_le (by omega : p ≤ i)]).trans (hh _)
termination_by i
decreasing_by omega

def box (n : ℕ) (P : E → Bool) :=
  (List.range n).all fun a => (List.range n).all fun b => P ⟨a,b⟩
theorem box_ok {n : ℕ} {P : E → Bool} (hn : 0 < n) (h : box n P = true) (l : E) :
    P (red n l) = true := by
  have ha := Int.emod_nonneg l.re (show (n:ℤ) ≠ 0 by omega)
  have hb := Int.emod_nonneg l.im (show (n:ℤ) ≠ 0 by omega)
  have hc := Int.emod_lt_of_pos l.re (show (0:ℤ) < n by omega)
  have hd := Int.emod_lt_of_pos l.im (show (0:ℤ) < n by omega)
  have a := List.all_eq_true.mp h (l.re % n).toNat (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (l.im % n).toNat (List.mem_range.mpr (by omega))
  simpa only [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb,red] using b

def periodTest (d p : ℕ) (z : E) : Bool :=
  let s := run d z p
  decide (s.1.re = 0 ∧ s.1.im = 0 ∧ s.2.re = 1 ∧ s.2.im = 0) &&
  (List.range p).all fun i =>
    decide (N (run d z i).1 % d = 0 →
      (if d = 2 then
        if z.re = 0 ∧ z.im = 0 then 2 ∣ i else if z.im = 0 then 3 ∣ i else 5 ∣ i
       else if 3 ∣ N z then 2 ∣ i else 3 ∣ i))
set_option maxRecDepth 10000 in
theorem test2 : box 2 (periodTest 2 30) = true := by decide +kernel
set_option maxRecDepth 10000 in
theorem test3 : box 3 (periodTest 3 36) = true := by decide +kernel
theorem index_test {d p : ℕ} (hd : 1 < d) (hp : 0 < p) (test : box d (periodTest d p) = true)
    {l : E} {j : ℕ} (hh : (d:ℤ) ∣ N (U (l^2) j)) :
    let z := red d l
    let i := j % p
    if d = 2 then
      if z.re = 0 ∧ z.im = 0 then 2 ∣ i else if z.im = 0 then 3 ∣ i else 5 ∣ i
    else if 3 ∣ N z then 2 ∣ i else 3 ∣ i := by
  have hh' := box_ok (by omega) test l
  simp only [periodTest,Bool.and_eq_true,decide_eq_true_eq] at hh'
  have hper : run d (red d l) p = run d (red d l) 0 := by
    obtain ⟨⟨a,b,c,e⟩,_⟩ := hh'
    apply Prod.ext
    · apply QuadraticAlgebra.ext
      · exact a.trans (by simp [run,red])
      · exact b.trans (by simp [run,red])
    · apply QuadraticAlgebra.ext
      · exact c.trans (by simp [run,red,Int.emod_eq_of_lt (show (0:ℤ) ≤ 1 by omega) (show 1 < (d:ℤ) by omega)])
      · exact e.trans (by simp [run,red])
  have hmod := run_mod d (red d l) p hp hper j
  have hi := of_decide_eq_true (List.all_eq_true.mp hh'.2 (j % p) (List.mem_range.mpr (Nat.mod_lt _ hp)))
  apply hi
  rw [← hmod,run_ok,← Int.dvd_iff_emod_eq_zero]
  exact (red_norm (red_self _ _)).dvd_iff.mpr hh

theorem index2 {l : E} {j : ℕ} (h : 2 ∣ N (U (l^2) j)) :
    (2 ∣ j ∨ 3 ∣ j ∨ 5 ∣ j) ∧ (l.im % 2 ≠ 0 → 5 ∣ j) := by
  have hi := index_test (by decide) (by decide) test2 (l:=l) (j:=j) h
  simp only [red,Nat.cast_ofNat,ite_true] at hi
  by_cases e : l.im % 2 = 0
  · by_cases f : l.re % 2 = 0 <;> simp [e,f] at hi <;> omega
  · simp [e] at hi; omega

theorem index3 {l : E} {j : ℕ} (h : 3 ∣ N (U (l^2) j)) :
    (2 ∣ j ∨ 3 ∣ j) ∧ (¬ 3 ∣ N l → 3 ∣ j) := by
  have hi := index_test (by decide) (by decide) test3 (l:=l) (j:=j) h
  have he : (3:ℤ) ∣ N (red 3 l) ↔ 3 ∣ N l := (red_norm (red_self 3 l)).dvd_iff
  simp only [show (3:ℕ) ≠ 2 by decide,ite_false,Nat.cast_ofNat,he] at hi
  split_ifs at hi <;> omega
end CMSplit

namespace CMSplit

def Smooth (x : ℤ) := ∃ a b : ℕ, x.natAbs ∣ 2^a * 3^b
theorem Sm_dvd {x y : ℤ} (h : Smooth x) (hd : y ∣ x) : Smooth y := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,dvd_trans (Int.natAbs_dvd_natAbs.mpr hd) h⟩

theorem Sm_pos {x : ℤ} (h : Smooth x) : x ≠ 0 := by
  obtain ⟨a,b,h⟩ := h
  intro e
  rw [e,Int.natAbs_zero,zero_dvd_iff] at h
  exact (by positivity : 0 < (2:ℕ)^a*3^b).ne' h

theorem Sm_pow {x : ℤ} (h : Smooth x) (ht : ¬ 3 ∣ x) : ∃ a : ℕ, x.natAbs = 2^a := by
  obtain ⟨a,b,h⟩ := h
  have h3 : ¬ 3 ∣ x.natAbs := by
    intro he
    exact ht (Int.natAbs_dvd_natAbs.mp he)
  have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right b)
  have he := hc.dvd_of_dvd_mul_right h
  obtain ⟨k,_,h'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  exact ⟨k,h'⟩

def Big (x : ℤ) := 3 ∣ x ∨ 8 ∣ x
instance (x : ℤ) : Decidable (Big x) := by unfold Big; infer_instance

theorem Sm_big {x : ℤ} (h : Smooth x) (hx : 4 < x) : Big x := by
  by_cases ht : 3 ∣ x
  · exact .inl ht
  obtain ⟨a,ha⟩ := Sm_pow h ht
  have h₁ : 3 ≤ a := by
    by_contra! hlt
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 2 by omega)
    omega
  right
  apply Int.natAbs_dvd_natAbs.mp
  rw [ha]
  exact pow_dvd_pow 2 h₁

theorem Sm_factor {x : ℤ} (h : Smooth x) (hx : 1 < x) : 2 ∣ x ∨ 3 ∣ x := by
  by_cases ht : 3 ∣ x
  · exact .inr ht
  obtain ⟨a,ha⟩ := Sm_pow h ht
  left
  apply Int.natAbs_dvd_natAbs.mp
  rw [ha]
  have h₁ : 1 ≤ a := by
    by_contra! hh
    rw [show a=0 by omega,pow_zero] at ha
    omega
  exact pow_dvd_pow 2 h₁

theorem Sm_target (a c : ℕ) : Smooth (N (A (2^a*3^c))) := by
  have e : N (A (2^a*3^c)) = (2:ℤ)^(a*2)*3^(c*2+1) := by
    simp only [N,A,pow_add,pow_mul]; ring
  rw [e]
  refine ⟨a*2,c*2+1,?_⟩
  simp [Int.natAbs_mul,Int.natAbs_pow]
end CMSplit

namespace CMSplit

def Gate (k : E) : Prop :=
  ¬ (Big (N (k+1)) ∧ Big (N (k-1))) ∧
  ¬ Big (N (k^2-(1+1))) ∧
  ¬ (Big (N (k^2-1+k)) ∧ Big (N (k^2-1-k)))
instance (k : E) : Decidable (Gate k) := by unfold Gate; infer_instance

set_option maxRecDepth 10000 in
theorem gate_test : box 24 (fun z => decide (Gate (z^2))) = true := by decide +kernel

theorem big_iff {x y : E} (h : red 24 x = red 24 y) : Big (N x) ↔ Big (N y) :=
  or_congr ((red_norm h).of_dvd (by decide : (3:ℤ) ∣ 24)).dvd_iff
    ((red_norm h).of_dvd (by decide : (8:ℤ) ∣ 24)).dvd_iff

theorem gate (l : E) : Gate (l^2) := by
  have h := of_decide_eq_true (box_ok (by decide) gate_test l)
  change Gate ((red 24 l)^2) at h
  have e := red_sq (red_self 24 l)
  have e₁ : red 24 1 = red 24 1 := rfl
  have e₂ := red_sub (red_sq e) e₁
  unfold Gate at *
  rw [big_iff (red_add e e₁),big_iff (red_sub e e₁),
      big_iff (red_sub (red_sq e) (red_add e₁ e₁)),
      big_iff (red_add e₂ e),big_iff (red_sub e₂ e)] at h
  exact h

theorem U3 (k : E) : U k 3 = (k+1)*(k-1) := by norm_num [U]; ring
theorem U4 (k : E) : U k 4 = k*(k^2-(1+1)) := by norm_num [U]; ring
theorem U5 (k : E) : U k 5 = (k^2-1+k)*(k^2-1-k) := by norm_num [U]; ring

theorem cmpN (x y : E) : N x ≤ 2*N (x-y)+2*N y := by
  simpa using N_le (x-y) y

theorem small3 (l : E) (hl : 3 ≤ N l) (hs : Smooth (N (U (l^2) 3))) :
    2*l.re = l.im ∧ (l^2).im = 0 := by
  rw [U3,N_mul] at hs
  have h₁ := Sm_dvd hs (dvd_mul_right _ _)
  have h₂ := Sm_dvd hs (dvd_mul_left _ _)
  have he : N (l^2+1) ≤ 4 ∨ N (l^2-1) ≤ 4 := by
    by_contra! he
    exact (gate l).1 ⟨Sm_big h₁ he.1,Sm_big h₂ he.2⟩
  have hn : N l^2 ≤ 10 := by
    rcases he with h|h
    · have hi := cmpN (l^2) (-1)
      rw [sub_neg_eq_add,N_neg,N_one,N_pow] at hi
      omega
    · have hi := cmpN (l^2) 1
      rw [N_one,N_pow] at hi
      omega
  have ⟨a,b⟩ := N_bound l
  have hr : -2 ≤ l.re ∧ l.re ≤ 2 := by constructor <;> nlinarith
  have hi : -2 ≤ l.im ∧ l.im ≤ 2 := by constructor <;> nlinarith
  clear h₁ h₂ hs hn a b
  obtain ⟨r,i⟩ := l
  simp only [N,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub,E_re_one,E_im_one] at *
  obtain ⟨_,_⟩ := hr
  obtain ⟨_,_⟩ := hi
  interval_cases r <;> interval_cases i <;> norm_num at *

theorem block4 (l : E) (hl : 3 ≤ N l) (hs : Smooth (N (U (l^2) 4))) : False := by
  rw [U4,N_mul] at hs
  apply (gate l).2.1
  apply Sm_big (Sm_dvd hs (dvd_mul_left _ _))
  have h := cmpN ((l^2)^2) (1+1)
  rw [N_pow,N_pow,show N (1+1) = 4 by simp [N]] at h
  have hn : 9 ≤ N l^2 := by nlinarith
  nlinarith

theorem block5 (l : E) (hl : 3 ≤ N l) (hs : Smooth (N (U (l^2) 5))) : False := by
  rw [U5,N_mul] at hs
  have h := cmpN ((l^2)^2) 1
  rw [N_pow,N_pow,N_one] at h
  have hn : 9 ≤ N l^2 := by nlinarith
  apply (gate l).2.2
  constructor
  · apply Sm_big (Sm_dvd hs (dvd_mul_right _ _))
    have he := cmpN ((l^2)^2-1) (-(l^2))
    rw [sub_neg_eq_add,N_neg,N_pow] at he
    nlinarith
  · apply Sm_big (Sm_dvd hs (dvd_mul_left _ _))
    have he := cmpN ((l^2)^2-1) (l^2)
    rw [N_pow] at he
    nlinarith
end CMSplit

namespace CMSplit
theorem tiny_l (l : E) (hl : N l < 3) (hn : N l ≠ 0) :
    N l = 1 ∧ (N (U (l^2) 3) = 0 ∨ (l.im % 2 ≠ 0 ∧ 31 ∣ N (U (l^2) 15))) := by
  obtain ⟨a,b⟩ := N_bound l
  have hr : -1 ≤ l.re ∧ l.re ≤ 1 := by constructor <;> nlinarith
  have hi : -1 ≤ l.im ∧ l.im ≤ 1 := by constructor <;> nlinarith
  obtain ⟨r,i⟩ := l
  simp only [N] at hr hi hn hl
  obtain ⟨_,_⟩ := hr
  obtain ⟨_,_⟩ := hi
  revert hl hn
  interval_cases r <;> interval_cases i <;> decide +kernel

theorem no31 {x : ℤ} (h : Smooth x) (h₁ : 31 ∣ x) : False := by
  obtain ⟨a,b,h⟩ := h
  have hd : 31 ∣ (2:ℕ)^a * 3^b := dvd_trans (Int.natAbs_dvd_natAbs.mpr h₁) h
  have p : Nat.Prime 31 := by decide
  rcases p.dvd_mul.mp hd with e|e
  · exact (by decide : ¬ (31:ℕ) ∣ 2) (p.dvd_of_dvd_pow e)
  · exact (by decide : ¬ (31:ℕ) ∣ 3) (p.dvd_of_dvd_pow e)

theorem imaginary {l : E} (hr : 2*l.re = l.im) (hi : (l^2).im = 0) (j : ℕ) :
    2*(term l j).re = (term l j).im := by
  induction j using Nat.twoStepInduction with
  | zero => simp [term]
  | one => exact hr
  | more j a b =>
    rw [term]
    simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_sub,QuadraticAlgebra.im_mul,hi,← a,← b]
    ring

theorem no_sequence (a c : ℕ) (ha : 2 ≤ a) : ¬ SequenceCase (2^a*3^c) := by
  rintro ⟨l,j,hj,e⟩
  let t : ℤ := 2^a * 3^c
  have ht : 0 < t := by unfold t; positivity
  have he : N l * N (U (l^2) j) = N (A t) := by
    rw [← N_mul,← tU]
    rcases e with e|e
    · exact congrArg N e.symm
    · exact (N_neg _).symm.trans (congrArg N e.symm)
  have hs := Sm_target a c
  have sm (d : ℕ) (hd : d ∣ j) : Smooth (N (U (l^2) d)) := by
    apply Sm_dvd hs
    change _ ∣ N (A t)
    rw [← he]
    exact dvd_mul_of_dvd_right (N_div (Udiv _ hd)) _
  by_cases hl : 3 ≤ N l
  · have h₃ : ¬ 3 ∣ j := by
      intro h
      obtain ⟨h₁,h₂⟩ := small3 l hl (sm 3 h)
      have hi := imaginary h₁ h₂ j
      have hh : 2*(A t).re = (A t).im := by
        change A t = _ ∨ A t = _ at e
        rcases e with e|e <;> rw [e] <;> simp [hi]
      simp [A] at hh
      omega
    have h₄ : ¬ 4 ∣ j := fun h => block4 l hl (sm 4 h)
    have h₅ : ¬ 5 ∣ j := fun h => block5 l hl (sm 5 h)
    have aux (m : ℕ) (hm : m ∣ j) (hlo : 2 ≤ m) : 2 ∣ m := by
      have hgt : 1 < N (U (l^2) m) := by
        have hmono : StrictMono fun i => N (U (l^2) i) := strictMono_nat_of_lt_succ (Ugrow l hl)
        simpa only [U,N_one] using hmono (show 1 < m by omega)
      have hd : 2 ∣ m ∨ 3 ∣ m ∨ 5 ∣ m := by
        rcases Sm_factor (sm m hm) hgt with h|h
        · exact (index2 h).1
        · rcases (index3 h).1 with h'|h'
          · exact .inl h'
          · exact .inr (.inl h')
      exact hd.resolve_right (fun e => e.elim (fun h => h₃ (dvd_trans h hm)) (fun h => h₅ (dvd_trans h hm)))
    obtain ⟨m,rfl⟩ := aux j (dvd_refl _) (by omega)
    have := aux m (dvd_mul_left _ _) (by omega)
    omega
  · have hl0 : N l ≠ 0 := Sm_pos (Sm_dvd hs (he ▸ dvd_mul_right _ _ : N l ∣ N (A t)))
    obtain ⟨hl1,hcase⟩ := tiny_l l (by omega) hl0
    rw [hl1,one_mul] at he
    have hq : N (A t) = 3*t^2 := by simp [N,A]; ring
    have h3 := (index3 (l:=l) (j:=j) (by rw [he,hq]; exact dvd_mul_right _ _)).2 (by omega)
    rcases hcase with hx|⟨hi,h31⟩
    · exact Sm_pos (sm 3 h3) hx
    · have hd : (2:ℤ) ∣ t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
      have h2 : 2 ∣ N (U (l^2) j) := by rw [he,hq,pow_two]; exact dvd_mul_of_dvd_right (hd.mul_right _) _
      have h5 := (index2 h2).2 hi
      exact no31 (sm 15 (by omega)) h31
end CMSplit

namespace CMSplit

def bar (z : E) : E := ⟨z.re-z.im,-z.im⟩
theorem N_bar (z : E) : N (bar z) = N z := by simp [bar,N];ring
theorem N_cross (u v : E) :
    N (u^2+v^2) = (N u + N v)^2 - 3*(u.im*v.re-u.re*v.im)^2 := by
  simp [N,sq];ring

theorem no_sqrt (a b : ℤ) (ha : 0 < a) (h : a^2 = 3*b^2) : False := by
  have div3 (x : ℤ) (hx : 3 ∣ x^2) : 3 ∣ x := by
    have h' := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ x.natAbs^2 by simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs.mpr hx))
    exact Int.natAbs_dvd_natAbs.mp h'
  obtain ⟨r,hr⟩ := div3 a (by rw [h]; exact dvd_mul_right _ _)
  have h₂ : b^2 = 3*r^2 := by rw [hr] at h; linarith
  obtain ⟨s,hs⟩ := div3 b (by rw [h₂]; exact dvd_mul_right _ _)
  rw [hs] at h₂
  exact no_sqrt r s (by omega) (by linarith)
termination_by a.toNat
decreasing_by omega

theorem nonzero_P {u v : E} (hu : 0 < N u) : u^2+v^2 ≠ 0 := by
  intro h
  have e := N_cross u v
  rw [h,N_z] at e
  exact no_sqrt _ _ (add_pos_of_pos_of_nonneg hu (N_nonneg v)) (sub_eq_zero.mp e.symm)

theorem norm_eqn {k u v : E} (hs : Sol k u v) :
    N k * N (1+u*v) ≤ (N u+N v)^2 := by
  rw [← N_mul,← show u^2+v^2 = _ from hs,N_cross]
  nlinarith [sq_nonneg (u.im*v.re-u.re*v.im)]

theorem diff_le {k u v : E} (hs : Sol k u v) (hu : 0 < N u)
    (ho : N u ≤ N v) (hm : N v ≤ N (k*u-v)) : (N v - N u)^2 ≤ N k := by
  have h : N v^2 ≤ N (u^2-k) := by
    rw [← jump_identity hs,N_mul,sq]
    exact mul_le_mul_of_nonneg_left hm (by omega)
  have tr : (N (u^2-k)-N u^2-N k)^2 ≤ 4*N u^2*N k := by
    have he (x y : E) : (N (x-y)-N x-N y)^2 ≤ 4*N x*N y := by
      simp [N]; nlinarith [sq_nonneg (x.im*y.re-x.re*y.im)]
    have e := he (u^2) k
    rw [N_pow] at e
    exact e
  by_contra! hgt
  have e : 2*N u*(N v-N u) < N (u^2-k)-N u^2-N k := by nlinarith
  have hp : 0 ≤ 2*N u*(N v-N u) := mul_nonneg (by omega) (by omega)
  have eq := mul_lt_mul_of_pos_left hgt (show 0 < 4*N u^2 by positivity)
  nlinarith only [tr,eq,mul_self_lt_mul_self hp e]

theorem imag_le {k u v : E} (hs : Sol k u v) (hu : 0 < N u)
    (ho : N u ≤ N v) (hm : N v ≤ N (k*u-v)) (hi : k.im ≠ 0) :
    3*(N u*N v) ≤ 16*N k := by
  let w := u.im*v.re-u.re*v.im
  let z := k*bar (u*v)
  have he : k.im * (N u*N v) + z.im = (N u-N v)*w := by
    have h := congrArg QuadraticAlgebra.im
      (congrArg (fun x : E => x*bar (u*v)) (show u^2+v^2 = k*(1+u*v) from hs))
    simp [z,bar,N,w,sq] at h ⊢
    linear_combination -h
  have hw : 3*w^2 ≤ 4*(N u*N v) := by
    have e := (N_bound (u*bar v)).2
    rw [N_mul,N_bar] at e
    have eq : (u*bar v).im = w := by simp [bar,w];ring
    rwa [eq] at e
  have hz := (N_bound z).2
  rw [show N z = N k * (N u*N v) by unfold z;rw [N_mul,N_bar,N_mul]] at hz
  have ha := diff_le hs hu ho hm
  have hp : 0 < N u*N v := mul_pos hu (by omega)
  have hb : 3*((N u-N v)*w)^2 ≤ 4*N k*(N u*N v) := by
    have hh := mul_le_mul (show (N u-N v)^2 ≤ N k by nlinarith) hw
      (by positivity) (N_nonneg k)
    linarith
  have h₁ : 3*(k.im*(N u*N v))^2 ≤ 16*N k*(N u*N v) := by
    rw [show k.im*(N u*N v) = (N u-N v)*w-z.im by linarith only [he]]
    nlinarith only [hz,hb,sq_nonneg ((N u-N v)*w+z.im)]
  have hi' : 1 ≤ k.im^2 := by rcases lt_or_gt_of_ne hi with h|h <;> nlinarith
  have hh := mul_le_mul_of_nonneg_right hi' (sq_nonneg (N u*N v))
  exact le_of_mul_le_mul_right (by nlinarith only [hh,h₁]) hp

theorem D_low (u v : E) (hp : 19 ≤ N u * N v) :
    N u * N v ≤ 2 * N (1+u*v) := by
  have h : (N (1+u*v)-1-N u*N v)^2 ≤ 4*(N u*N v) := by
    rw [← N_mul]
    generalize u*v = z
    simp [N]; nlinarith [sq_nonneg z.im]
  by_contra! hh
  have h₁ : N u*N v < 2*(1+N u*N v-N (1+u*v)) := by omega
  have ht := mul_self_lt_mul_self (by omega : 0 ≤ N u*N v) h₁
  nlinarith only [h,ht,mul_nonneg (show 0 ≤ N u*N v-19 by omega) (show 0 ≤ N u*N v by omega), hp]

theorem algebra_bound (X Y K : ℤ) (hx : 0 < X) (ho : X ≤ Y) (hy : 19 ≤ Y)
    (hd : (Y-X)^2 ≤ K) (hk : K*(X*Y) ≤ 2*(X+Y)^2) :
    K < 9 ∧ 16*K < 3*(X*Y) := by
  have hp : 19 ≤ X*Y := by nlinarith
  have hl : Y < 2*X := by
    by_contra! he
    have h₁ : Y^2 ≤ 4*K := by nlinarith [mul_nonneg (show 0 ≤ Y-2*X by omega) (show 0 ≤ 3*Y-2*X by omega)]
    have h₂ : 4*(X+Y)^2 ≤ 9*Y^2 := by nlinarith [mul_nonneg (show 0 ≤ Y-2*X by omega) (show 0 ≤ 5*Y+2*X by omega)]
    nlinarith only [h₁,h₂,hk,mul_le_mul_of_nonneg_left hp (show 0 ≤ K by nlinarith),show 0 < Y^2 by positivity]
  have hk' : K < 9 := by
    by_contra! he
    have e := mul_le_mul_of_nonneg_right he (show 0 ≤ X*Y by omega)
    nlinarith only [hk,e,mul_pos (show 0 < 2*X-Y by omega) (show 0 < 2*Y-X by omega)]
  exact ⟨hk',by nlinarith [show 10 ≤ X by omega]⟩
end CMSplit

namespace CMSplit

def square4 (k : E) : Prop :=
  (k.re % 4 = 0 ∧ k.im % 4 = 0) ∨ (k.re % 4 = 1 ∧ k.im % 4 = 0) ∨
  (k.re % 4 = 0 ∧ k.im % 4 = 1) ∨ (k.re % 4 = 3 ∧ k.im % 4 = 3)
instance (k : E) : Decidable (square4 k) := by unfold square4; infer_instance
theorem sqtest : box 4 (fun z => decide (square4 (z^2))) = true := by decide +kernel
theorem sq_res {t : ℤ} (ht : 4 ∣ t) {k x : E} (h : Sol k (A t) x) : square4 k := by
  have ha : red 4 (A t) = red 4 0 := by
    apply red_eq
    · exact Int.modEq_zero_iff_dvd.mpr ht
    · exact Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr ht)
  have hb := red_add (red_sq ha) (show red 4 (x^2) = red 4 ((red 4 x)^2) from (red_sq (red_self _ _)).symm)
  have hc := red_mul (show red 4 k = red 4 k from rfl)
    (red_add (show red 4 1 = red 4 1 from rfl) (red_mul ha (show red 4 x = red 4 x from rfl)))
  unfold Sol at h
  rw [h,hc] at hb
  simp only [zero_mul,add_zero,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add] at hb
  have ht' := of_decide_eq_true (box_ok (by decide) sqtest x)
  change square4 ((red 4 x)^2) at ht'
  obtain ⟨a,b⟩ := red_congr hb
  unfold Int.ModEq at a b
  unfold square4 at *
  rwa [a,b]
end CMSplit

namespace CMSplit

def quotient (u v : E) : E :=
  let d := 1+u*v
  let p := (u^2+v^2)*bar d
  ⟨p.re / N d,p.im / N d⟩

theorem quotient_eq {k u v : E} (hs : Sol k u v) (hu : 0 < N u) :
    quotient u v = k := by
  let d := 1+u*v
  have hn : N d ≠ 0 := by
    intro he
    apply nonzero_P hu (v:=v)
    rw [show u^2+v^2 = k*d from hs,N_zero he,mul_zero]
  have he : (u^2+v^2)*bar d = (⟨k.re*N d,k.im*N d⟩ : E) := by
    rw [show u^2+v^2 = k*d from hs]
    ext <;> simp [bar,N] <;> ring
  change (⟨((u^2+v^2)*bar d).re/N d,((u^2+v^2)*bar d).im/N d⟩ : E) = k
  rw [he]
  ext <;> simp [Int.mul_ediv_cancel _ hn]

def pass (u v : E) : Bool :=
  let k := quotient u v
  let p := u^2+v^2
  let q := k*(1+u*v)
  decide (0 < N u ∧ N u ≤ N v ∧ N v ≤ 18 ∧ p.re = q.re ∧ p.im = q.im ∧
    square4 k ∧ N v ≤ N (k*u-v) ∧ N u ≤ N (k*v-u))
def center (z : E) : E := ⟨z.re-4,z.im-4⟩
def certify (u : E) : Bool := box 9 fun w => !(pass (center u) (center w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cert : box 9 certify = true := by decide +kernel

theorem box_center {P : E → Bool} (h : box 9 P = true) (u : E) (hu : N u ≤ 18) :
    ∃ z : E, center z = u ∧ P z = true := by
  obtain ⟨a,b⟩ := N_bound u
  have hr : -4 ≤ u.re ∧ u.re ≤ 4 := by constructor <;> nlinarith
  have hi : -4 ≤ u.im ∧ u.im ≤ 4 := by constructor <;> nlinarith
  let w : E := ⟨u.re+4,u.im+4⟩
  refine ⟨red 9 w,?_,box_ok (by decide) h w⟩
  ext <;> simp [center,red,w] <;> omega

theorem no_box {k u v : E} (hs : Sol k u v) (hu : 0 < N u)
    (ho : N u ≤ N v) (hm : N v ≤ N (k*u-v)) (hn : N u ≤ N (k*v-u))
    (hr : square4 k) (hy : N v ≤ 18) : False := by
  obtain ⟨r,he,h⟩ := box_center cert u (by omega)
  obtain ⟨s,hf,h'⟩ := box_center (P:=fun w => !(pass (center r) (center w))) h v hy
  rw [he,hf] at h'
  have hit : pass u v = true := by
    unfold pass
    rw [quotient_eq hs hu]
    apply decide_eq_true
    exact ⟨hu,ho,hy,congrArg QuadraticAlgebra.re hs,congrArg QuadraticAlgebra.im hs,hr,hm,hn⟩
  simp [hit] at h'

end CMSplit

namespace CMSplit

theorem one_small {u v : E} (h : Sol 1 u v) : 3*N v ≤ 4 := by
  let w : E := ⟨0,1⟩
  let r : E := ⟨-1,-1⟩
  have ex : w+r=-1 := by ext <;> simp [w,r]
  have ey : w*r=1 := by ext <;> simp [w,r]
  have e : (u+w*v)*(u+r*v) = 1 := by
    unfold Sol at h
    linear_combination h + u*v*ex + v^2*ey
  have hn := congrArg N e
  rw [N_mul,N_one] at hn
  have a := N_nonneg (u+w*v)
  have b := N_nonneg (u+r*v)
  have hp : 1 ≤ N (u+w*v) := by
    by_contra! hh
    rw [show N (u+w*v) = 0 by omega,zero_mul] at hn
    contradiction
  have hq : 1 ≤ N (u+r*v) := by
    by_contra! hh
    rw [show N (u+r*v) = 0 by omega,mul_zero] at hn
    contradiction
  have hl := N_le (u+w*v) (-(u+r*v))
  rw [N_neg,show u+w*v+ -(u+r*v) = (w-r)*v by ring,N_mul,
    show N (w-r) = 3 by decide] at hl
  nlinarith

theorem no_small (t : ℤ) (ht : 4 ∣ t) : ¬ SmallCase t := by
  rintro ⟨k,x,u,v,hx,hs,hu,ho,hm,hn⟩
  have hr := sq_res ht hx
  by_cases hy : N v ≤ 18
  · exact no_box hs hu ho hm hn hr hy
  have hd := D_low u v (by nlinarith)
  have hk := mul_le_mul_of_nonneg_left hd (N_nonneg k)
  have he := norm_eqn hs
  obtain ⟨hK,hi⟩ := algebra_bound (N u) (N v) (N k) hu ho (by omega)
    (diff_le hs hu ho hm) (by linarith)
  have hz : k.im = 0 := by
    by_contra h
    exact (not_le.mpr hi) (imag_le hs hu ho hm h)
  unfold square4 at hr
  unfold N at hK
  rw [hz] at hK
  have hkr : -2 ≤ k.re ∧ k.re ≤ 2 := by constructor <;> nlinarith
  rcases (show k.re = 0 ∨ k.re = 1 by omega) with h0|h1
  · have e : k = 0 := by ext <;> simp [hz,h0]
    exact nonzero_P hu (v:=v) (by simpa [Sol,e] using hs)
  · have e : k = 1 := by ext <;> simp [hz,h1]
    subst k
    have := one_small hs
    omega

theorem solved : Frozen := by
  by_contra hf
  obtain ⟨a,c,ha,h⟩ := failure_cases hf
  have hd : (4:ℤ) ∣ 2^a * 3^c := dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) ha) _
  exact h.elim (no_small _ hd) (no_sequence a c ha)

end CMSplit


theorem Conjectures.PrimeCertificates.CmCriticalSplit : (by
  classical
  exact
    ∀ (a c : ℕ), 2 ≤ a →
      let t : ℤ := 2 ^ a * 3 ^ c
      let A : ℤ × ℤ := (t, -t)
      let mul := fun x y : ℤ × ℤ =>
        (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
      let oneAdd := fun x : ℤ × ℤ => (1 + x.1, x.2)
      let norm := fun x : ℤ × ℤ => x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
      ∀ x y : ℤ × ℤ,
        let u := oneAdd (mul A x)
        let v := oneAdd (mul A y)
        mul u v = oneAdd (mul (mul A A) (mul A A)) → norm u = 1 ∨ norm v = 1) := by
  exact CMSplit.solved
