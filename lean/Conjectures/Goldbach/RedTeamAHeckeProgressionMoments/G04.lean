import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Defs.Filter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Int
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G03

-- Jacobian
section
noncomputable section
namespace R40
structure Fibre (R : Type) [CommRing R] where
  s : R
  h : R
  t : R
  d : R
  σ : R
  two : 2*h = 1
  three : 3*t = 1
  disc : (4*s+27)*d = 1
namespace Fibre
variable {R : Type} [CommRing R] (P : Fibre R)
abbrev Row (R : Type) := Nat → R
abbrev Table (R : Type) := Nat → Row R
def mainA (x : Row R) (j : Nat) := 3*x (j+2) + P.s*x j
def mainB (x : Row R) (j : Nat) := 2*x (j+1) + 3*x j
def compat (a b : Row R) (j : Nat) :=
  2*a (j+1) + 3*a j - (3*b (j+2) + P.s*b j)
theorem main_closed (x : Row R) (j : Nat) :
    P.compat (P.mainA x) (mainB x) j = 0 := by
  unfold compat mainA mainB
  grind
def start (a b : Row R) : R := P.d*(4*a 0 - 6*b 1 + 9*b 0)
theorem start_eq (x : Row R) : P.start (P.mainA x) (mainB x) = x 0 := by
  unfold start mainA mainB
  have eq := P.disc
  grind
def front (c : R) (b : Row R) : Row R
  | 0 => c
  | j+1 => P.h*(b j - 3*front c b j)
theorem front_step (c : R) (b : Row R) (j : Nat) :
    mainB (P.front c b) j = b j := by
  rw [mainB,front]
  have h := P.two
  grind
def atZero (N : Nat) (c : R) (a b : Row R) := if N < 4 then c else P.start a b
def fit (N : Nat) (c : R) (a b : Row R) (j : Nat) : R :=
  let u := P.front (P.atZero N c a b) b
  if j+2 ≤ N ∨ j=0 then u j else P.t*(a (j-2) - P.s*u (j-2))
theorem fit_front (N : Nat) (c : R) (a b : Row R) (j : Nat) (hj : j+2 ≤ N) :
    P.fit N c a b j = P.front (P.atZero N c a b) b j := by
  simp only [fit,ite_eq_left (Or.inl hj : j+2 ≤ N ∨ j=0)]
theorem fit_zero (N : Nat) (c : R) (a b : Row R) :
    P.fit N c a b 0 = P.atZero N c a b := by
  simp [fit,front]
theorem fit_b (N : Nat) (c : R) (a b : Row R) (j : Nat) (hj : j+3 ≤ N) :
    mainB (P.fit N c a b) j = b j := by
  rw [mainB,P.fit_front _ _ _ _ _ hj,P.fit_front _ _ _ _ _ (by omega)]
  exact P.front_step _ _ _
theorem fit_last (N : Nat) (c : R) (a b : Row R) (j : Nat)
    (hj : j+2 ≤ N) (he : N < j+4) :
    P.mainA (P.fit N c a b) j = a j := by
  rw [mainA,P.fit_front _ _ _ _ _ hj]
  have hf : ¬ ((j+2)+2 ≤ N ∨ j+2=0) := by omega
  simp only [fit,ite_eq_right hf,Nat.add_sub_cancel]
  have h := P.three
  grind
theorem fit_first (N : Nat) (c : R) (a b : Row R) (hn : 4 ≤ N) :
    P.mainA (P.fit N c a b) 0 = a 0 := by
  have eq := P.start_eq (P.fit N c a b)
  rw [P.fit_zero,atZero,ite_eq_right (by omega)] at eq
  unfold start at eq
  rw [P.fit_b _ _ _ _ 1 (by omega),P.fit_b _ _ _ _ 0 (by omega)] at eq
  have h := P.two
  have g := P.disc
  have ei := congrArg (fun x => (4*P.s+27)*x) eq
  have ee : 4*P.mainA (P.fit N c a b) 0 = 4*a 0 := by
    rw [← mul_assoc,← mul_assoc,g] at ei
    grind
  have inv (z : R) : P.h*P.h*(4*z) = z := by
    rw [show P.h*P.h*(4*z) = (2*P.h)*((2*P.h)*z) by grind,h]
    grind
  have tt := congrArg (fun x => P.h*P.h*x) ee
  exact (inv _).symm.trans (tt.trans (inv _))
include P in
theorem eq_two {x y : R} (e : 2*x = 2*y) : x = y := by
  have h (a : R) : P.h*(2*a)=a := by have eq := P.two;grind
  exact (h x).symm.trans ((congrArg (fun z => P.h*z) e).trans (h y))
include P in
theorem eq_three {x y : R} (e : 3*x = 3*y) : x = y := by
  have h (a : R) : P.t*(3*a)=a := by have eq := P.three;grind
  exact (h x).symm.trans ((congrArg (fun z => P.t*z) e).trans (h y))
theorem fit_a (N : Nat) (c : R) (a b : Row R)
    (co : ∀ i, i+5 ≤ N → P.compat a b i = 0) (j : Nat) (hj : j+2 ≤ N) :
    P.mainA (P.fit N c a b) j = a j := by
  induction j with
  | zero =>
    by_cases h : 4 ≤ N
    · exact P.fit_first N c a b h
    exact P.fit_last N c a b 0 hj (by omega)
  | succ j ih =>
    by_cases h : j+5 ≤ N
    · have eq := P.main_closed (P.fit N c a b) j
      have cp := co j h
      rw [compat,P.fit_b _ _ _ _ _ h,P.fit_b _ _ _ _ _ (by omega),ih (by omega)] at eq
      unfold compat at cp
      apply P.eq_two
      grind
    exact P.fit_last _ _ _ _ _ hj (by omega)
theorem row_unique (N : Nat) (good : N=0 ∨ 3 ≤ N) (x y : Row R)
    (a : ∀ j, j+2 ≤ N → P.mainA x j = P.mainA y j)
    (b : ∀ j, j+3 ≤ N → mainB x j = mainB y j)
    (free : N < 4 → x 0 = y 0) (j : Nat) (hj : j ≤ N) : x j = y j := by
  have h0 : x 0 = y 0 := by
    by_cases h : N < 4
    · exact free h
    calc
      x 0 = P.start (P.mainA x) (mainB x) := (P.start_eq x).symm
      _ = P.start (P.mainA y) (mainB y) := by
        unfold start
        rw [a 0 (by omega),b 0 (by omega),b 1 (by omega)]
      _ = y 0 := P.start_eq y
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact h0
    | 1 =>
      have hb := b 0 (by omega)
      rw [mainB,mainB,h0] at hb
      apply P.eq_two
      grind
    | j+2 =>
      have ha := a j hj
      rw [mainA,mainA,ih j (by omega) (by omega)] at ha
      apply P.eq_three
      grind
theorem solve_row (N : Nat) (good : N=0 ∨ 3 ≤ N) (a b : Row R) (c : R)
    (co : ∀ i, i+5 ≤ N → P.compat a b i = 0) :
    ∃ x : Row R, (∀ j, j+2 ≤ N → P.mainA x j = a j) ∧
      (∀ j, j+3 ≤ N → mainB x j = b j) ∧ (N < 4 → x 0 = c) ∧
      ∀ y : Row R, (∀ j, j+2 ≤ N → P.mainA y j = a j) →
        (∀ j, j+3 ≤ N → mainB y j = b j) → (N < 4 → y 0 = c) →
        ∀ j, j ≤ N → x j = y j := by
  have h : N < 4 → P.fit N c a b 0 = c := by
    intro e
    rw [P.fit_zero,atZero,ite_eq_left e]
  refine ⟨P.fit N c a b,P.fit_a N c a b co,P.fit_b N c a b,h,?_⟩
  intro y ha hb hy
  exact P.row_unique N good _ _ (fun j t => (P.fit_a _ _ _ _ co j t).trans (ha j t).symm)
    (fun j t => (P.fit_b _ _ _ _ j t).trans (hb j t).symm) (fun t => (h t).trans (hy t).symm)
end Fibre
end R40
end
end

-- Twisted
section
noncomputable section
namespace R40.Fibre
variable {R : Type} [CommRing R] (P : Fibre R)
def copies : Nat → R
  | 0 => 0
  | n+1 => copies n + 1
def rho := 2*P.s*P.σ
def downX (x : Row R) (j : Nat) := P.rho * copies j * x (j-1)
def downU (n : Nat) (x : Row R) (j : Nat) :=
  P.σ * (6*copies n - 5 - 2*copies j) * x j
def downC (n : Nat) (x : Row R) (j : Nat) :=
  P.σ * (6*copies n - 9 - 2*copies j) * x j
def derivX (x : Table R) (n : Nat) (j : Nat) :=
  P.mainA (x n) j + P.downX (x (n-1)) j
def derivU (x : Table R) (n : Nat) (j : Nat) :=
  mainB (x n) j + P.downU n (x (n-1)) j
def dOne (a b : Table R) (n : Nat) (j : Nat) :=
  P.compat (a n) (b n) j + (P.downC n (a (n-1)) j - P.downX (b (n-1)) j)
theorem down_closed (n : Nat) (z : Row R) (j : Nat) :
    P.downC (n+1) (P.downX z) j = P.downX (P.downU n z) j := by
  unfold downC downX downU
  cases j with
  | zero => simp only [copies];grind
  | succ j => simp only [copies,Nat.add_sub_cancel];grind
theorem mix_closed (n : Nat) (y : Row R) (j : Nat) :
    P.compat (P.downX y) (P.downU n y) j +
      (P.downC n (P.mainA y) j - P.downX (mainB y) j) = 0 := by
  unfold compat downX downU downC mainA mainB rho
  cases j with
  | zero =>
    simp only [copies,Nat.zero_add,Nat.zero_sub]
    grind
  | succ j =>
    simp only [copies,Nat.add_sub_cancel]
    grind
theorem chain (x : Table R) (n j : Nat) (hn : 1 ≤ n) :
    P.dOne (P.derivX x) (P.derivU x) n j = 0 := by
  obtain _ | n := n
  · omega
  let y := x n
  let z := x (n-1)
  have e := P.main_closed (x (n+1)) j
  have h := P.mix_closed (n+1) y j
  have k := P.down_closed n z j
  unfold dOne derivX derivU
  rw [Nat.add_sub_cancel]
  unfold compat downX downC
  unfold compat at e h
  unfold downX downC at h k
  dsimp only [y,z] at h k
  grind
def Fits (x a b : Table R) (n : Nat) : Prop :=
  (∀ j, j+2 ≤ 3*n → P.derivX x n j = a n j) ∧
  (∀ j, j+3 ≤ 3*n → P.derivU x n j = b n j)
def Closed (a b : Table R) : Prop :=
  ∀ n j : Nat, j+5 ≤ 3*n → P.dOne a b n j = 0
theorem image_closed (x : Table R) : P.Closed (P.derivX x) (P.derivU x) := by
  intro n j hj
  exact P.chain x n j (by omega)
end R40.Fibre
end
end

-- Family
section
noncomputable section
namespace R40.Cut
open TrivSqZeroExt
variable (K : Type) [Field K]
def scalars : K →+* Operators K :=
  (algebraMap K (Module.End K (V K))).codRestrict (centre K) (by
    intro x f _
    exact (Algebra.commutes x f).symm)
def embed : Operators K →+* Combined K := inlHom _ _
variable {K}
theorem scalar_eval (z : K) (x : V K) (j i : ℕ) :
    (scalars K z • x : V K).val j i = z * x.val j i := rfl
theorem op_ext {x y : Operators K} (h : ∀ a : V K, ∀ j i : ℕ,
    (x • a : V K).val j i = (y • a : V K).val j i) : x = y :=
  Subtype.ext (LinearMap.ext fun a => Subtype.ext (funext fun j => funext fun i => h a j i))
theorem relation (K : Type) [Field K] :
    (4*S K^3+27*S K^2)*J K = 1 := by
  apply op_ext
  intro a j i
  have eq := congrFun ((show localRow a.val from a.property) j) i
  rw [← map_ofNat (scalars K) 4,← map_ofNat (scalars K) 27,
    pow_succ,pow_succ,pow_one]
  simp only [mul_smul,add_smul,one_smul]
  change (scalars K 4 • _ : V K).val j i + (scalars K 27 • _ : V K).val j i = _
  rw [scalar_eval,scalar_eval]
  exact eq
def invD (K : Type) [Field K] := S K^2*J K
def invS (K : Type) [Field K] := (4*S K^2+27*S K)*J K
theorem identityD (K : Type) [Field K] : (4*S K + 27)*invD K = 1 := by
  unfold invD
  exact (show _ = (4*S K^3+27*S K^2)*J K by ring).trans (relation K)
theorem identityS (K : Type) [Field K] : S K*invS K = 1 := by
  unfold invS
  exact (show _ = (4*S K^3+27*S K^2)*J K by ring).trans (relation K)
theorem emul (a b : Operators K) : embed K (a*b) = embed K a * embed K b :=
  inl_mul (V K) a b
theorem eadd (a b : Operators K) : embed K (a+b) = embed K a + embed K b := inl_add (V K) a b
theorem eone : embed K 1 = 1 := rfl
variable [CharZero K]
def family (c : K) : Fibre (Combined K) where
  s := embed K (S K)
  h := embed K (scalars K 2⁻¹)
  t := embed K (scalars K 3⁻¹)
  d := embed K (invD K)
  σ := embed K (scalars K (2⁻¹*c)*invS K)
  two := by
    rw [← map_ofNat (embed K) 2,← emul,← map_ofNat (scalars K) 2,← map_mul,
      mul_inv_cancel₀ two_ne_zero,map_one,eone]
  three := by
    rw [← map_ofNat (embed K) 3,← emul,← map_ofNat (scalars K) 3,← map_mul,
      mul_inv_cancel₀ (by norm_num : (3:K)≠0),map_one,eone]
  disc := by
    simpa only [emul,eadd,map_ofNat,eone] using congrArg (embed K) (identityD K)
theorem family_rho (c : K) : (family c).rho = embed K (scalars K c) := by
  dsimp only [Fibre.rho,family]
  rw [← map_ofNat (embed K) 2,← emul,← emul]
  apply congrArg (embed K)
  rw [show 2*S K*(scalars K (2⁻¹*c)*invS K) =
      2*scalars K (2⁻¹*c)*(S K*invS K) by ring,identityS,mul_one,
      ← map_ofNat (scalars K) 2,← map_mul,← mul_assoc,mul_inv_cancel₀ two_ne_zero,one_mul]
end R40.Cut
end
end

-- Solve
section
noncomputable section
namespace R40.Fibre
variable {R : Type} [CommRing R] (P : Fibre R)
def rhsX (a : Table R) (n : Nat) (y : Row R) : Row R := fun j => a n j - P.downX y j
def rhsU (b : Table R) (n : Nat) (y : Row R) : Row R := fun j => b n j - P.downU n y j
theorem residual {a b x : Table R} (n : Nat)
    (co : P.Closed a b) (ih : P.Fits x a b (n-1)) (j : Nat) (hj : j+5 ≤ 3*n) :
    P.compat (P.rhsX a n (x (n-1))) (P.rhsU b n (x (n-1))) j = 0 := by
  have e := co n j hj
  have d := P.chain x n j (by omega)
  have m := P.main_closed (x n) j
  unfold dOne downC downX at e d
  rw [ih.1 j (by omega),ih.2 (j-1) (by omega)] at d
  unfold compat at e d m
  unfold derivX derivU downX at d
  unfold compat rhsX rhsU downX
  grind
def build (a b : Table R) (u v : R) : Table R
  | 0 => fun _ => u
  | n+1 =>
    let y := build a b u v n
    P.fit (3*(n+1)) v (P.rhsX a (n+1) y) (P.rhsU b (n+1) y)
theorem build_free (a b : Table R) (u v : R) :
    P.build a b u v 0 0 = u ∧ P.build a b u v 1 0 = v := by
  refine ⟨rfl,?_⟩
  rw [build,P.fit_zero,atZero,ite_eq_left (by decide)]
theorem build_fits {a b : Table R} (co : P.Closed a b) (u v : R) (n : Nat) :
    P.Fits (P.build a b u v) a b n := by
  induction n with
  | zero => constructor <;> intro j hj <;> omega
  | succ n ih =>
    have c := P.residual (n+1) co ih
    rw [Nat.add_sub_cancel] at c
    constructor
    · intro j hj
      rw [derivX,Nat.add_sub_cancel,build,P.fit_a _ _ _ _ c j hj,rhsX]
      grind
    · intro j hj
      rw [derivU,Nat.add_sub_cancel,build,P.fit_b _ _ _ _ j hj,rhsU]
      grind
def Same (x y : Table R) : Prop := ∀ n j, j ≤ 3*n → x n j = y n j
theorem solution_unique {a b x y : Table R}
    (hx : ∀ n, P.Fits x a b n) (hy : ∀ n, P.Fits y a b n)
    (h0 : x 0 0 = y 0 0) (h1 : x 1 0 = y 1 0) : Same x y := by
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [show j=0 by omega,h0]
  | succ n ih =>
    apply P.row_unique (3*(n+1)) (by omega)
    · intro j hj
      have e := ((hx (n+1)).1 j hj).trans ((hy (n+1)).1 j hj).symm
      rw [derivX,derivX,Nat.add_sub_cancel,downX,downX,ih (j-1) (by omega)] at e
      grind
    · intro j hj
      have e := ((hx (n+1)).2 j hj).trans ((hy (n+1)).2 j hj).symm
      rw [derivU,derivU,Nat.add_sub_cancel,downU,downU,ih j (by omega)] at e
      grind
    · intro hn
      rw [show n=0 by omega]
      exact h1
theorem exact_dual (a b : Table R) (u v : R) :
    P.Closed a b ↔ ∃ x : Table R, x 0 0 = u ∧ x 1 0 = v ∧ (∀ n, P.Fits x a b n) ∧
      ∀ y, y 0 0 = u → y 1 0 = v → (∀ n, P.Fits y a b n) → Same x y := by
  constructor
  · intro co
    obtain ⟨e,f⟩ := P.build_free a b u v
    exact ⟨P.build a b u v,e,f,P.build_fits co u v,fun _ h t eq =>
      P.solution_unique (P.build_fits co u v) eq (e.trans h.symm) (f.trans t.symm)⟩
  rintro ⟨x,_,_,h,_⟩ n j hj
  have e := P.chain x n j (by omega)
  unfold dOne downC downX compat at e
  rw [(h (n-1)).1 j (by omega),(h (n-1)).2 (j-1) (by omega),(h n).1 j (by omega),
    (h n).1 (j+1) (by omega),(h n).2 j (by omega),(h n).2 (j+2) (by omega)] at e
  exact e
def blank : Table R := fun _ _ => 0
theorem blank_closed : P.Closed blank blank := by
  intro n j _
  unfold dOne compat downX downC blank
  grind
def periods (u v : R) := P.build blank blank u v
theorem periods_free (u v : R) : P.periods u v 0 0 = u ∧ P.periods u v 1 0 = v :=
  P.build_free _ _ _ _
theorem periods_closed (u v : R) (n : Nat) : P.Fits (P.periods u v) blank blank n :=
  P.build_fits P.blank_closed u v n
theorem rank_two (x : Table R) (hx : ∀ n, P.Fits x blank blank n) :
    Same x (P.periods (x 0 0) (x 1 0)) := by
  obtain ⟨e,f⟩ := P.periods_free (x 0 0) (x 1 0)
  exact P.solution_unique hx (P.periods_closed _ _) e.symm f.symm
end R40.Fibre
end
end

-- Split
section
noncomputable section
namespace R40.Fibre
variable {R : Type} [CommRing R] (P : Fibre R)
def back (z : Table R) : Table R
  | 0 => fun _ => 0
  | n+1 => fun i => if i+4 ≤ 3*(n+1) then
      P.front 0 (fun j => z (n+1) j - P.downC (n+1) (back z n) j) i else 0
theorem back_right (z : Table R) (n j : Nat) (hn : j+5 ≤ 3*n) :
    P.dOne (P.back z) blank n j = z n j := by
  cases n with
  | zero => omega
  | succ n =>
    have e := P.front_step 0 (fun j => z (n+1) j - P.downC (n+1) (P.back z n) j) j
    rw [dOne,compat,Nat.add_sub_cancel,back]
    dsimp only
    rw [ite_eq_left (show j+1+4 ≤ 3*(n+1) from hn),ite_eq_left (by omega)]
    unfold blank downX
    unfold mainB at e
    grind
def subtract (x y : Table R) : Table R := fun n j => x n j - y n j
def adjust (a b : Table R) := subtract a (P.back (P.dOne a b))
theorem adjusted (a b : Table R) : P.Closed (P.adjust a b) b := by
  intro n j hj
  have e := P.back_right (P.dOne a b) n j hj
  unfold dOne compat downX downC blank at e
  unfold adjust subtract dOne compat downX downC
  grind
def sectionOne (a b : Table R) := P.build (P.adjust a b) b 0 0
theorem splitOne (a b : Table R) (n : Nat) :
    (∀ j, j+2 ≤ 3*n → P.derivX (P.sectionOne a b) n j + P.back (P.dOne a b) n j = a n j) ∧
    (∀ j, j+3 ≤ 3*n → P.derivU (P.sectionOne a b) n j = b n j) := by
  have h := P.build_fits (P.adjusted a b) 0 0 n
  refine ⟨?_,h.2⟩
  intro j hj
  rw [sectionOne,h.1 _ hj,adjust,subtract]
  grind
def combine (c : R) (x y : Table R) : Table R := fun n j => x n j + c*y n j
theorem fits_sum {x y a b c d : Table R} (r : R) (n : Nat)
    (h : P.Fits x a b n) (g : P.Fits y c d n) :
    P.Fits (combine r x y) (combine r a c) (combine r b d) n := by
  constructor
  · intro j hj
    have u := h.1 j hj
    have v := g.1 j hj
    unfold derivX mainA downX at u v
    unfold derivX mainA downX combine
    grind
  intro j hj
  have u := h.2 j hj
  have v := g.2 j hj
  unfold derivU mainB downU at u v
  unfold derivU mainB downU combine
  grind
theorem splitTop (x : Table R) (n j : Nat) (hj : j ≤ 3*n) :
    P.sectionOne (P.derivX x) (P.derivU x) n j + P.periods (x 0 0) (x 1 0) n j = x n j := by
  let a := P.derivX x
  let b := P.derivU x
  let y := P.sectionOne a b
  let z := P.periods (x 0 0) (x 1 0)
  have hy : ∀ i, P.Fits y a b i := by
    intro i
    have h := P.splitOne a b i
    refine ⟨?_,h.2⟩
    intro k hk
    have hv (n : Nat) : P.back (P.dOne a b) n = fun _ => 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [back,ih]
        funext j
        induction j with
        | zero => simp [front]
        | succ j u =>
          by_cases h : j+5 ≤ 3*(n+1)
          · rw [ite_eq_left h,front]
            have hh : j+4 ≤ 3*(n+1) := by omega
            rw [ite_eq_left hh] at u
            have eq := P.image_closed x (n+1) j h
            change P.dOne a b (n+1) j = 0 at eq
            rw [eq,downC,u]
            grind
          exact ite_eq_right h
    have e := h.1 k hk
    rw [hv i,add_zero] at e
    exact e
  have hyz : ∀ i, P.Fits (combine 1 y z) a b i := by
    intro i
    have e := P.fits_sum 1 i (hy i) (P.periods_closed (x 0 0) (x 1 0) i)
    have r (t : Table R) : combine 1 t blank = t := by
      funext n j
      unfold combine blank
      grind
    rw [r,r] at e
    exact e
  have f : y 0 0 = 0 ∧ y 1 0 = 0 := P.build_free _ _ _ _
  have g : z 0 0 = x 0 0 ∧ z 1 0 = x 1 0 := P.periods_free _ _
  have hx (i : Nat) : P.Fits x a b i := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have e := P.solution_unique hyz hx (by unfold combine;grind) (by unfold combine;grind) n j hj
  rw [combine,one_mul] at e
  exact e
end R40.Fibre
end
end

-- Gauge
section
noncomputable section
namespace R40.Fibre
structure Gauge {R : Type} [CommRing R] (P : Fibre R) where
  ball : Nat → R → Prop
  mono : ∀ {m n x}, m ≤ n → ball m x → ball n x
  zero : ∀ n, ball n 0
  one : ball 0 1
  add : ∀ {n x y}, ball n x → ball n y → ball n (x+y)
  sub : ∀ {n x y}, ball n x → ball n y → ball n (x-y)
  mul : ∀ {m n x y}, ball m x → ball n y → ball (m+n) (x*y)
  half : ball 0 P.h
  third : ball 0 P.t
  parameter : ball 1 P.s
  inverse : ball 1 P.d
  xdiff : ball 24 P.rho
  udiff : ball 25 P.σ
namespace Gauge
variable {R : Type} [CommRing R] {P : Fibre R} (G : Gauge P)
  {m n l : Nat} {x y : R}
theorem factor (h : G.ball 0 x) (k : G.ball n y) : G.ball n (x*y) := by
  exact G.mono (by omega) (G.mul h k)
theorem product (h : G.ball m x) (k : G.ball n y) (e : m+n ≤ l) :
    G.ball l (x*y) := G.mono e (G.mul h k)
theorem nat (j : Nat) : G.ball 0 (copies j) := by
  induction j with
  | zero => exact G.zero _
  | succ j ih => exact G.add ih G.one
theorem b2 : G.ball 0 2 := by rw [show (2:R)=1+1 by grind];exact G.add G.one G.one
theorem b3 : G.ball 0 3 := by rw [show (3:R)=2+1 by grind];exact G.add G.b2 G.one
theorem b4 : G.ball 0 4 := by rw [show (4:R)=2+2 by grind];exact G.add G.b2 G.b2
theorem b5 : G.ball 0 5 := by rw [show (5:R)=3+2 by grind];exact G.add G.b3 G.b2
theorem b6 : G.ball 0 6 := by rw [show (6:R)=3+3 by grind];exact G.add G.b3 G.b3
theorem b9 : G.ball 0 9 := by rw [show (9:R)=6+3 by grind];exact G.add G.b6 G.b3
theorem front_bound {c : R} {b : Row R} {i : Nat}
    (h : G.ball n c) (k : ∀ j, j < i → G.ball n (b j)) :
    G.ball n (P.front c b i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    exact G.factor G.half (G.sub (k _ (by omega))
      (G.factor G.b3 (ih (fun j hj => k j (by omega)))))
theorem fit_bound {N : Nat} {c : R} {a b : Row R}
    (hn : 3 ≤ N) (hc : G.ball n c)
    (ha : ∀ j, j+2 ≤ N → G.ball n (a j)) (hb : ∀ j, j+3 ≤ N → G.ball n (b j))
    (i : Nat) (hi : i ≤ N) : G.ball (n+2) (P.fit N c a b i) := by
  have h0 : G.ball (n+1) (P.atZero N c a b) := by
    unfold atZero
    split
    · exact G.mono (by omega) hc
    · exact G.product G.inverse (G.add
        (G.sub (G.factor G.b4 (ha 0 (by omega))) (G.factor G.b6 (hb 1 (by omega))))
        (G.factor G.b9 (hb 0 (by omega)))) (by omega)
  have h (j : Nat) (hj : j+2 ≤ N) :
      G.ball (n+1) (P.front (P.atZero N c a b) b j) :=
    G.front_bound h0 (fun k hk => G.mono (by omega) (hb k (by omega)))
  unfold fit
  dsimp only
  split
  · exact G.mono (by omega) (h i (by omega))
  exact G.factor G.third (G.sub (G.mono (by omega) (ha (i-2) (by omega)))
    (G.product G.parameter (h (i-2) (by omega)) (by omega)))
theorem down_x {r : Row R} {j : Nat} (h : G.ball n (r (j-1))) :
    G.ball (n+24) (P.downX r j) :=
  G.product (G.mul G.xdiff (G.nat j)) h (by omega)
theorem down_u (i : Nat) {r : Row R} {j : Nat} (h : G.ball n (r j)) :
    G.ball (n+25) (P.downU i r j) := by
  exact G.product (G.mul G.udiff (G.sub (G.sub (G.factor G.b6 (G.nat i)) G.b5)
    (G.factor G.b2 (G.nat j)))) h (by omega)
theorem down_c (i : Nat) {r : Row R} {j : Nat} (h : G.ball n (r j)) :
    G.ball (n+25) (P.downC i r j) := by
  exact G.product (G.mul G.udiff (G.sub (G.sub (G.factor G.b6 (G.nat i)) G.b9)
    (G.factor G.b2 (G.nat j)))) h (by omega)
end Gauge
end R40.Fibre
end
end

-- LocalBounds
section
noncomputable section
namespace R40.Cut
variable {R : Type} [CommRing R] {P : Fibre R} (G : Fibre.Gauge P)
def mild (C r v : Nat) (x : Slab R) : Prop :=
  ∀ j k i, G.ball (C+v*(j+k)+r*i) (x j k i)
def single (C r v : Nat) (x : Strip R) : Prop :=
  ∀ j i, G.ball (C+v*j+r*i) (x j i)
variable {C r v : Nat} {x y : Slab R}
theorem lift_bound {z : Strip R} (h : single G C r v z) :
    mild G C r v (lifted z) := fun j k i => h (j+k) i
theorem sub_bound {B : Nat} (hx : mild G C r v x) (hy : mild G B r v y)
    {A : Nat} (c : C ≤ A) (b : B ≤ A) : mild G A r v (sub x y) :=
  fun j k i => G.sub (G.mono (by omega) (hx j k i)) (G.mono (by omega) (hy j k i))
theorem b27 : G.ball 0 27 := by
  rw [show (27:R)=3*9 by grind]
  exact G.factor G.b3 G.b9
theorem pivot_bound {h : R} (hu : G.ball 0 h) {z : Seq R}
    (hz : ∀ i, G.ball (C+r*i) (z i)) (i : Nat) :
    G.ball (C+r*i) (pivot h z i) := by
  induction i with
  | zero => exact G.zero _
  | succ i ih =>
    rw [Nat.mul_succ]
    exact G.factor hu (G.sub (G.mono (by omega) (hz i))
      (G.factor (b27 G) (G.mono (by omega) ih)))
theorem right_bound {h : R} (hu : G.ball 0 h) {z : Seq R}
    (hz : ∀ i, G.ball (C+r*i) (z i)) (i : Nat) :
    G.ball (C+r*i) (right h z i) := by
  match i with
  | 0 => exact G.zero _
  | 1 => exact G.zero _
  | i+2 =>
    rw [Nat.mul_add]
    exact G.mono (by omega) (pivot_bound G hu hz i)
theorem first_bound {h : R} (hu : G.ball 0 h) (hx : mild G C r v x) :
    mild G C r v (solveFirst h x) := by
  intro j
  induction j with
  | zero => intro _ _;exact G.zero _
  | succ j ih =>
    intro k i
    rw [solveFirst,Nat.succ_add,Nat.mul_succ]
    apply right_bound G hu
    intro l
    exact G.sub (G.mono (by omega) (ih k l)) (G.mono (by omega) (hx j k l))
theorem second_bound (hx : mild G C r v x) : mild G C r v (solveSecond x) := by
  intro j k i
  unfold solveSecond
  induction k generalizing j with
  | zero => exact G.zero _
  | succ k ih =>
    rw [show j+(k+1)=j+1+k by omega]
    exact G.sub (ih (j+1)) (hx (j+1) k i)
theorem shift_bound (hx : mild G C r v x) : mild G (C+v+3*r) r v (second x) := by
  intro j k i
  have h (l : Nat) (hl : l ≤ 3) : G.ball (C+v+3*r+v*(j+k)+r*i) (x j (k+1) (i+l)) := by
    have e := hx j (k+1) (i+l)
    rw [Nat.add_succ,Nat.mul_succ,Nat.mul_add r, Nat.mul_comm r l] at e
    have s : l*r ≤ 3*r := Nat.mul_le_mul_right r hl
    exact G.mono (by omega) e
  exact G.sub (G.mono (by omega) (hx j k i)) (G.add
    (G.factor G.b4 (h 3 (by decide))) (G.factor (b27 G) (h 2 (by decide))))
theorem combine_bound {h : R} (hu : G.ball 0 h)
    (hx : mild G C r v x) (hy : mild G C r v y) :
    mild G (C+v+3*r) r v (combine h x y) := by
  have hx' := first_bound G hu hx
  exact sub_bound G hx' (second_bound G (sub_bound G (shift_bound G hx') hy
    (A:=C+v+3*r) (by omega) (by omega))) (by omega) (by omega)
end R40.Cut
end
end

-- Tower
section
noncomputable section
namespace R40.Cut
open TrivSqZeroExt
variable {K : Type} [Field K] {P : Fibre K} (G : Fibre.Gauge P)
  {C D k l : ℕ} {x y : V K} {a b : Operators K}
def space (C : ℕ) (x : V K) : Prop := single G C 1 3 x.val
def moves (k : ℕ) (a : Operators K) : Prop :=
  ∀ C (x : V K), space G C x → space G (C+k) (a • x)
theorem space_zero (i : ℕ) : space G i 0 := fun _ _ => G.zero _
theorem space_le (c : C ≤ D) (hx : space G C x) : space G D x :=
  fun j i => G.mono (by omega) (hx j i)
theorem space_add (hx : space G C x) (hy : space G C y) : space G C (x+y) :=
  fun j i => G.add (hx j i) (hy j i)
theorem space_sub (hx : space G C x) (hy : space G C y) : space G C (x-y) :=
  fun j i => G.sub (hx j i) (hy j i)
theorem moves_le (h : k ≤ l) (f : moves G k a) : moves G l a :=
  fun C x hx => space_le G (by omega) (f C x hx)
theorem moves_zero (k : ℕ) : moves G k 0 := by
  intro C x _
  exact space_zero G (C+k)
theorem moves_one : moves G 0 1 := by
  intro C x hx
  rwa [one_smul]
theorem moves_add (f : moves G k a) (g : moves G k b) : moves G k (a+b) := by
  intro C x hx
  rw [add_smul]
  exact space_add G (f _ _ hx) (g _ _ hx)
theorem moves_sub (f : moves G k a) (g : moves G k b) : moves G k (a-b) := by
  intro C x hx
  rw [sub_smul]
  exact space_sub G (f _ _ hx) (g _ _ hx)
theorem moves_mul (f : moves G k a) (g : moves G l b) : moves G (k+l) (a*b) := by
  intro C x hx
  rw [mul_smul,show C+(k+l)=C+l+k by omega]
  exact f _ _ (g _ _ hx)
theorem moves_scalar {s : K} (e : G.ball k s) : moves G k (scalars K s) := by
  intro C x hx j i
  rw [scalar_eval]
  exact G.product e (hx j i) (by omega)
theorem moves_s : moves G 1 (S K) := by
  intro C x hx j i
  rw [S_apply]
  exact G.mono (by omega) (hx j (i+1))
theorem moves_j : moves G 3 (J K) := by
  intro C x hx j i
  rw [J_apply]
  exact G.mono (by omega) (hx (j+1) i)
theorem moves_d : moves G 5 (invD K) := by
  rw [invD,pow_two]
  exact moves_mul _ (moves_mul _ (moves_s _) (moves_s _)) (moves_j _)
theorem moves_inverse : moves G 5 (invS K) := by
  rw [invS,pow_two,← map_ofNat (scalars K) 4,← map_ofNat (scalars K) 27]
  have e : moves G 2 (S K * S K) := moves_mul G (moves_s G) (moves_s G)
  apply moves_mul G (k:=2) (l:=3) _ (moves_j G)
  exact moves_add G (moves_mul G (moves_scalar G G.b4) e)
    (moves_le G (by decide : 0+1 ≤ 2) (moves_mul G (moves_scalar G (b27 G)) (moves_s G)))
def limit (k : ℕ) (f : Combined K) := moves G (8*k) f.fst ∧ space G (8*k) f.snd
theorem limit_embed (h : moves G (8*k) a) : limit G k (embed K a) :=
  ⟨h,space_zero G _⟩
theorem limit_mul {f g : Combined K} (hf : limit G k f) (hg : limit G l g) :
    limit G (k+l) (f*g) := by
  unfold limit
  rw [Nat.mul_add,fst_mul,snd_mul,op_smul_eq_smul]
  refine ⟨moves_mul G hf.1 hg.1,space_add G ?_ (hg.1 _ _ hf.2)⟩
  rw [Nat.add_comm]
  exact hf.1 _ _ hg.2
structure Coeff (c : K) : Prop where
  h : G.ball 0 (2:K)⁻¹
  m : G.ball 0 (3:K)⁻¹
  slope : G.ball (8*24) c
variable [CharZero K] {c : K}
def extend (u : Coeff G c) : Fibre.Gauge (family c) where
  ball := limit G
  mono {m n f} h e := ⟨moves_le G (by omega) e.1,space_le G (by omega) e.2⟩
  zero n := ⟨moves_zero G _,space_zero G _⟩
  one := ⟨moves_one G,space_zero G _⟩
  add e f := ⟨moves_add G e.1 f.1,space_add G e.2 f.2⟩
  sub e f := ⟨moves_sub G e.1 f.1,space_sub G e.2 f.2⟩
  mul e f := limit_mul G e f
  half := limit_embed G (moves_scalar G u.h)
  third := limit_embed G (moves_scalar G u.m)
  parameter := limit_embed G (moves_le G (by decide : 1 ≤ 8*1) (moves_s G))
  inverse := limit_embed G (moves_le G (by decide : 5 ≤ 8*1) (moves_d G))
  xdiff := by rw [family_rho];exact limit_embed G (moves_scalar G u.slope)
  udiff := limit_embed G (moves_le G (by decide : 0+8*24+5 ≤ 8*25)
    (moves_mul G (moves_scalar G (G.mul u.h u.slope)) (moves_inverse G)))
end R40.Cut
end
end

-- Rate
section
noncomputable section
namespace R40.Fibre.Gauge
variable {R : Type} [CommRing R] {P : Fibre R} (G : Gauge P)
variable {C L : Nat} {a b z : Table R} {u v : R}
def control (C L r : Nat) (a : Table R) : Prop :=
  ∀ n j : Nat, j+r ≤ 3*n → G.ball (C+L*n) (a n j)
theorem build_estimate (rate : 27 ≤ L)
    (ha : G.control C L 2 a) (hb : G.control C L 3 b) (hu : G.ball C u) (hv : G.ball C v) :
    G.control (C+2) L 0 (P.build a b u v) := by
  intro n
  induction n with
  | zero =>
    intro i _
    rw [build]
    exact G.mono (by omega) hu
  | succ n ih =>
    intro i hi
    rw [build,Nat.mul_succ,show C+2+(L*n+L)=C+L*(n+1)+2 by rw [Nat.mul_succ];omega]
    refine G.fit_bound (by omega) (G.mono (by omega) hv) ?_ ?_ i hi
    · intro j hj
      have h := ih (j-1) (by omega)
      apply G.sub (ha _ j hj)
      rw [Nat.mul_succ L]
      exact G.mono (by omega) (G.down_x (j:=j) h)
    intro j hj
    have h := ih j (by omega)
    apply G.sub (hb _ j hj)
    rw [Nat.mul_succ L]
    exact G.mono (by omega) (G.down_u (n+1) h)
theorem periods_estimate (hu : G.ball C u) (hv : G.ball C v) :
    G.control (C+2) 27 0 (P.periods u v) :=
  G.build_estimate (by decide) (fun _ _ _ => G.zero _) (fun _ _ _ => G.zero _) hu hv
theorem back_estimate (rate : 25 ≤ L) (hz : G.control C L 5 z) :
    G.control C L 2 (P.back z) := by
  intro n
  induction n with
  | zero => intro _ _;exact G.zero _
  | succ n ih =>
    intro i _
    rw [back]
    dsimp only
    split
    · apply G.front_bound (G.zero _)
      intro j hj
      apply G.sub (hz _ j (by omega))
      rw [Nat.mul_succ L]
      exact G.mono (by omega) (G.down_c (n+1) (ih j (by omega)))
    exact G.zero _
theorem dOne_estimate (rate : 25 ≤ L) (ha : G.control C L 2 a) (hb : G.control C L 3 b) :
    G.control (C+1) L 5 (P.dOne a b) := by
  rintro (_|n) j hj
  · omega
  rw [dOne,Nat.add_sub_cancel,compat]
  refine G.add (G.sub (G.add (G.factor G.b2 (G.mono (by omega) (ha _ (j+1) (by omega))))
    (G.factor G.b3 (G.mono (by omega) (ha _ j (by omega))))) (G.add
      (G.factor G.b3 (G.mono (by omega) (hb _ (j+2) (by omega))))
      (G.product G.parameter (hb _ j (by omega)) (by omega)))) ?_
  rw [Nat.mul_succ L]
  exact G.sub (G.mono (by omega) (G.down_c _ (ha n j (by omega))))
    (G.mono (by omega) (G.down_x (j:=j) (hb n (j-1) (by omega))))
theorem section_estimate (rate : 27 ≤ L) (ha : G.control C L 2 a) (hb : G.control C L 3 b) :
    G.control (C+3) L 0 (P.sectionOne a b) := by
  have h := G.back_estimate (by omega : 25 ≤ L) (G.dOne_estimate (by omega) ha hb)
  refine G.build_estimate (C:=C+1) rate ?_ ?_ (G.zero _) (G.zero _)
  · exact fun n j hj => G.sub (G.mono (by omega) (ha n j hj)) (h n j hj)
  exact fun n j hj => G.mono (by omega) (hb n j hj)
end R40.Fibre.Gauge
end
end

-- DualSpace
section
noncomputable section
namespace R40.Fibre.Gauge
variable {R : Type} [CommRing R] {P : Fibre R} (G : Gauge P)
variable {C L : Nat} {x : Table R}
def bounded (L r : Nat) (a : Table R) : Prop :=
  ∃ C, G.control C L r a
theorem deriv_estimate (rate : 25 ≤ L) (h : G.control C L 0 x) :
    G.control (C+1) L 2 (P.derivX x) ∧ G.control C L 3 (P.derivU x) := by
  constructor
  · rintro (_|n) j hj
    · omega
    rw [derivX,mainA,Nat.add_sub_cancel]
    refine G.add (G.add (G.factor G.b3 (G.mono (by omega) (h _ (j+2) (by omega))))
      (G.product G.parameter (h _ j (by omega)) (by omega))) ?_
    rw [Nat.mul_succ L]
    exact G.mono (by omega) (G.down_x (j:=j) (h n (j-1) (by omega)))
  rintro (_|n) j hj
  · omega
  rw [derivU,mainB,Nat.add_sub_cancel]
  refine G.add (G.add (G.factor G.b2 (h _ (j+1) (by omega)))
    (G.factor G.b3 (h _ j (by omega)))) ?_
  rw [Nat.mul_succ L]
  exact G.mono (by omega) (G.down_u _ (h n j (by omega)))
theorem enlarge {i D : Nat} (h : G.control C L i x) (le : C ≤ D) : G.control D L i x :=
  fun n j hj => G.mono (by omega) (h n j hj)
theorem all_degrees (rate : 27 ≤ L) :
    (∀ z, G.bounded L 5 z →
      ∃ a, G.bounded L 2 a ∧ ∀ n j, j+5 ≤ 3*n → P.dOne a blank n j = z n j) ∧
    (∀ a b, G.bounded L 2 a → G.bounded L 3 b →
      (P.Closed a b ↔ ∃ x, G.bounded L 0 x ∧ ∀ n, P.Fits x a b n)) ∧
    (∀ u v, (∃ C, G.ball C u ∧ G.ball C v) →
      G.bounded L 0 (P.periods u v) ∧ P.periods u v 0 0 = u ∧ P.periods u v 1 0 = v ∧
      (∀ n, P.Fits (P.periods u v) blank blank n) ∧
      ∀ x, x 0 0 = u → x 1 0 = v → (∀ n, P.Fits x blank blank n) →
        Same x (P.periods u v)) := by
  refine ⟨?_,?_,?_⟩
  · rintro z ⟨C,h⟩
    exact ⟨P.back z,⟨C,G.back_estimate (by omega) h⟩,P.back_right z⟩
  · rintro a b ⟨C,h⟩ ⟨D,k⟩
    constructor
    · intro co
      exact ⟨P.build a b 0 0,⟨C+D+2,G.build_estimate (C:=C+D) rate
        (G.enlarge h (by omega)) (G.enlarge k (by omega)) (G.zero _) (G.zero _)⟩,
        P.build_fits co 0 0⟩
    rintro ⟨x,_,e⟩
    exact (P.exact_dual a b (x 0 0) (x 1 0)).mpr ⟨x,rfl,rfl,e,
      fun _ h0 h1 he => P.solution_unique e he h0.symm h1.symm⟩
  rintro u v ⟨C,hu,hv⟩
  obtain ⟨e,f⟩ := P.periods_free u v
  exact ⟨⟨C+2,G.build_estimate rate (fun _ _ _ => G.zero _) (fun _ _ _ => G.zero _) hu hv⟩,
    e,f,P.periods_closed u v,fun _ i j k => P.solution_unique k (P.periods_closed _ _)
      (i.trans e.symm) (j.trans f.symm)⟩
end R40.Fibre.Gauge
end
end

-- Project
section
noncomputable section
namespace R40.Cut
open TrivSqZeroExt Fibre
variable {K : Type} [Field K]
def select (x : Combined K) : Combined K := inr x.snd
theorem sel_val (v : V K) : select (inr v) = inr v := rfl
theorem sel_zero : select (0 : Combined K) = 0 := rfl
theorem sel_add (x y : Combined K) : select (x+y) = select x + select y :=
  inr_add _ _ _
theorem sel_sub (x y : Combined K) : select (x-y) = select x - select y :=
  inr_sub _ _ _
theorem sel_mul {a : Combined K} (h : a.snd = 0) (x : Combined K) :
    select (a*x) = a*select x := by
  have e : a = inl a.fst := by
    refine TrivSqZeroExt.ext rfl ?_
    exact h
  conv => rhs;rw [e]
  rw [select,select,snd_mul,h,smul_zero,add_zero,inl_mul_inr]
theorem plain (x : Operators K) : (embed K x).snd = 0 := rfl
theorem plain_add {x y : Combined K} (h : x.snd = 0) (g : y.snd = 0) :
    (x+y).snd = 0 := by rw [snd_add,h,g,zero_add]
theorem plain_sub {x y : Combined K} (h : x.snd = 0) (g : y.snd = 0) :
    (x-y).snd = 0 := by rw [snd_sub,h,g,sub_zero]
theorem plain_mul {x y : Combined K} (h : x.snd = 0) (g : y.snd = 0) :
    (x*y).snd = 0 := by rw [snd_mul,h,g,smul_zero,smul_zero,zero_add]
theorem plain_nat (j : ℕ) : (copies j : Combined K).snd = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [copies,snd_add,ih,snd_one,zero_add]
theorem plain_n (j : ℕ) [Nat.AtLeastTwo j] : (ofNat(j) : Combined K).snd = 0 := snd_natCast j
def cleaned (x : Table (Combined K)) : Table (Combined K) := fun n j => select (x n j)
def translated (x : Table (V K)) : Table (Combined K) := fun n j => inr (x n j)
def outputs (x : Table (Combined K)) : Table (V K) := fun n j => (x n j).snd
variable [CharZero K]
theorem selX (c : K) (x : Table (Combined K)) (n j : ℕ) :
    (family c).derivX (cleaned x) n j = select ((family c).derivX x n j) := by
  unfold derivX mainA downX cleaned
  rw [sel_add,sel_add,sel_mul (plain_n 3),sel_mul (show (family c).s.snd=0 from rfl),family_rho,
    sel_mul (plain_mul (plain (scalars K c)) (plain_nat j))]
theorem selU (c : K) (x : Table (Combined K)) (n j : ℕ) :
    (family c).derivU (cleaned x) n j = select ((family c).derivU x n j) := by
  unfold derivU mainB downU cleaned
  have h : (family c).σ.snd = 0 := rfl
  rw [sel_add,sel_add,sel_mul (plain_n 2),sel_mul (plain_n 3),
    sel_mul (plain_mul h (plain_sub (plain_sub (plain_mul (plain_n 6) (plain_nat n))
      (plain_n 5)) (plain_mul (plain_n 2) (plain_nat j))))]
theorem selOne (c : K) (a b : Table (Combined K)) (n j : ℕ) :
    (family c).dOne (cleaned a) (cleaned b) n j =
      select ((family c).dOne a b n j) := by
  unfold dOne compat downC downX cleaned
  have h : (family c).σ.snd = 0 := rfl
  rw [sel_add,sel_sub,sel_add,sel_add,sel_sub,sel_mul (plain_n 2),sel_mul (plain_n 3),
    sel_mul (plain_n 3),sel_mul (show (family c).s.snd=0 from rfl),family_rho,
    sel_mul (plain_mul (plain (scalars K c)) (plain_nat j)),
    sel_mul (plain_mul h (plain_sub (plain_sub (plain_mul (plain_n 6) (plain_nat n))
      (plain_n 9)) (plain_mul (plain_n 2) (plain_nat j))))]
end R40.Cut
end
end

-- Variable
section
noncomputable section
namespace R40.Cut
open TrivSqZeroExt Fibre
variable {K : Type} [Field K] [CharZero K] (c : K)
variable {P : Fibre K} (G : Fibre.Gauge P) {C L r : ℕ}
def vx (x : Table (V K)) := outputs ((family c).derivX (translated x))
def vu (x : Table (V K)) := outputs ((family c).derivU (translated x))
def vo (a b : Table (V K)) := outputs ((family c).dOne (translated a) (translated b))
def solution (a b : Table (V K)) (u v : V K) :=
  outputs ((family c).build (translated a) (translated b) (inr u) (inr v))
omit [CharZero K] in
theorem already (x : Table (V K)) : cleaned (translated x) = translated x := rfl
def vzero : Table (V K) := fun _ _ => 0
omit [CharZero K] in
theorem cast_blank : translated (vzero : Table (V K)) = blank := rfl
theorem vx_eq (x : Table (V K)) :
    translated (vx c x) = (family c).derivX (translated x) := by
  funext n j
  exact (selX c (translated x) n j).symm
theorem vu_eq (x : Table (V K)) :
    translated (vu c x) = (family c).derivU (translated x) := by
  funext n j
  exact (selU c (translated x) n j).symm
theorem vo_eq (a b : Table (V K)) :
    translated (vo c a b) = (family c).dOne (translated a) (translated b) := by
  funext n j
  exact (selOne c (translated a) (translated b) n j).symm
def familyBound (C L r : ℕ) (x : Table (V K)) : Prop :=
  ∀ n j, j+r ≤ 3*n → space G (8*(C+L*n)) (x n j)
def satisfies (x a b : Table (V K)) : Prop :=
  (∀ n j, j+2 ≤ 3*n → vx c x n j = a n j) ∧
  (∀ n j, j+3 ≤ 3*n → vu c x n j = b n j)
def oneClosed (a b : Table (V K)) : Prop :=
  ∀ n j, j+5 ≤ 3*n → vo c a b n j = 0
theorem one_eq {a b : Table (V K)} :
    oneClosed c a b ↔ (family c).Closed (translated a) (translated b) := by
  constructor
  · intro h n j hj
    rw [← vo_eq,translated,h n j hj]
    rfl
  intro h n j hj
  change ((family c).dOne (translated a) (translated b) n j).snd = 0
  rw [h n j hj]
  rfl
theorem sat_eq {x a b : Table (V K)} :
    satisfies c x a b ↔ ∀ n, (family c).Fits (translated x) (translated a) (translated b) n := by
  constructor
  · intro h n
    constructor
    · intro j hj
      rw [← vx_eq,translated,h.1 n j hj]
      rfl
    intro j hj
    rw [← vu_eq,translated,h.2 n j hj]
    rfl
  intro h
  constructor
  · intro n j hj
    change ((family c).derivX (translated x) n j).snd = _
    rw [(h n).1 j hj]
    rfl
  intro n j hj
  change ((family c).derivU (translated x) n j).snd = _
  rw [(h n).2 j hj]
  rfl
theorem family_control (e : Coeff G c) {x : Table (V K)}
    (h : familyBound G C L r x) : (extend G e).control C L r (translated x) :=
  fun n j hj => ⟨moves_zero G _,h n j hj⟩
theorem out_control (e : Coeff G c) {x : Table (Combined K)}
    (h : (extend G e).control C L r x) : familyBound G C L r (outputs x) :=
  fun n j hj => (h n j hj).2
variable {a b : Table (V K)}
theorem solution_free (a b : Table (V K)) (u v : V K) :
    solution c a b u v 0 0 = u ∧ solution c a b u v 1 0 = v := by
  obtain ⟨h,g⟩ := (family c).build_free (translated a) (translated b) (inr u) (inr v)
  exact ⟨congrArg snd h,congrArg snd g⟩
theorem solution_sat (h : oneClosed c a b) (u v : V K) :
    satisfies c (solution c a b u v) a b := by
  let z := (family c).build (translated a) (translated b) (inr u) (inr v)
  have r : ∀ n, (family c).Fits z (translated a) (translated b) n :=
    (family c).build_fits ((one_eq c).mp h) _ _
  apply (sat_eq c).mpr
  intro n
  change (family c).Fits (cleaned z) _ _ _
  constructor
  · intro j hj
    rw [selX,(r n).1 j hj]
    rfl
  intro j hj
  rw [selU,(r n).2 j hj]
  rfl
theorem solution_bound (e : Coeff G c) (rate : 27 ≤ L)
    (ha : familyBound G C L 2 a) (hb : familyBound G C L 3 b) {u v : V K}
    (hu : space G (8*C) u) (hv : space G (8*C) v) :
    familyBound G (C+2) L 0 (solution c a b u v) :=
  out_control c G e ((extend G e).build_estimate rate
    (family_control c G e ha) (family_control c G e hb)
    ⟨moves_zero G _,hu⟩ ⟨moves_zero G _,hv⟩)
theorem family_unique {x y : Table (V K)} (hx : satisfies c x a b) (hy : satisfies c y a b)
    (hu : x 0 0 = y 0 0) (hv : x 1 0 = y 1 0) (n j : ℕ) (hj : j ≤ 3*n) : x n j = y n j := by
  have q := (family c).solution_unique ((sat_eq c).mp hx) ((sat_eq c).mp hy)
    (congrArg inr hu) (congrArg inr hv) n j hj
  exact congrArg snd q
theorem onto (e : Coeff G c) (rate : 25 ≤ L) {z : Table (V K)} (hz : familyBound G C L 5 z) :
    ∃ a : Table (V K), familyBound G C L 2 a ∧
      ∀ n j, j+5 ≤ 3*n → vo c a vzero n j = z n j := by
  let x := (family c).back (translated z)
  refine ⟨outputs x,out_control c G e
    ((extend G e).back_estimate rate (family_control c G e hz)),?_⟩
  intro n j hj
  change ((family c).dOne (cleaned x) (cleaned blank) n j).snd = z n j
  rw [selOne]
  exact congrArg (fun w => (select w).snd) ((family c).back_right (translated z) n j hj)
end R40.Cut
end
end

-- Axes
section
noncomputable section
namespace R40.Cut
open TrivSqZeroExt Fibre
variable {K : Type} [Field K]
def read (x : Combined K) (j i : ℕ) := x.snd.val j i
theorem read_mul (a : Operators K) (x : Combined K) :
    (embed K a*x).snd = a • x.snd := by
  rw [snd_mul,plain,smul_zero,add_zero]
  rfl
theorem read_add (x y : Combined K) (j i : ℕ) :
    read (x+y) j i = read x j i + read y j i := rfl
theorem read_sub (x y : Combined K) (j i : ℕ) :
    read (x-y) j i = read x j i - read y j i := rfl
theorem read_scalars (b : K) (x : Combined K) (j i : ℕ) :
    read (embed K (scalars K b)*x) j i = b*read x j i := by
  rw [read,read_mul,scalar_eval]
  rfl
theorem read_nat (r : ℕ) (x : Combined K) (j i : ℕ) :
    read ((r:Combined K)*x) j i = (r:K)*read x j i := by
  rw [← read_scalars,map_natCast,map_natCast]
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem read_num (r : ℕ) [Nat.AtLeastTwo r] (x : Combined K) (j i : ℕ) :
    read ((ofNat(r):Combined K)*x) j i = ofNat(r)*read x j i := by
  rw [← read_scalars,map_ofNat,map_ofNat]
theorem read_copies (r : ℕ) (x : Combined K) (j i : ℕ) :
    read (copies r*x) j i = (r:K)*read x j i := by
  have h : (copies r : Combined K) = r := by
    induction r with
    | zero => rw [copies,Nat.cast_zero]
    | succ r ih => rw [copies,ih,Nat.cast_succ]
  rw [h,read_nat]
variable [CharZero K]
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem read_s (c : K) (x : Combined K) (j i : ℕ) :
    read ((family c).s*x) j i = read x j (i+1) := by
  change read (embed K (S K)*x) _ _ = _
  rw [read,read_mul,S_apply]
  rfl
theorem read_rho (c : K) (x : Combined K) (j i : ℕ) :
    read ((family c).rho*x) j i = c*read x j i := by
  rw [family_rho,read_scalars]
theorem read_sigma (c : K) (x : Combined K) (j i : ℕ) :
    2 * read ((family c).σ*x) j (i+1) = c*read x j i := by
  rw [← read_rho c,Fibre.rho,mul_assoc,mul_assoc,read_num,read_s]
omit [CharZero K] in
theorem read_inr (x : Table (V K)) (n r j i : ℕ) :
    read (translated x n r) j i = (x n r).val j i := rfl
theorem vx_raw (c : K) (x : Table (V K)) (n r j i : ℕ) :
    (vx c x n r).val j i =
      3*(x n (r+2)).val j i + (x n r).val j (i+1) +
        c*((r:K)*(x (n-1) (r-1)).val j i) := by
  change read ((family c).derivX (translated x) n r) j i = _
  rw [derivX,mainA,downX,read_add,read_add,read_num,read_s,mul_assoc,read_rho,read_copies]
  rfl
theorem read_lower (c : K) (n d r : ℕ) [Nat.AtLeastTwo d] (w : Combined K) (j i : ℕ) :
    2 * read ((family c).σ * (6*copies n - ofNat(d) - 2*copies r) * w) j (i+1) =
    c*((6*(n:K)-ofNat(d)-2*(r:K))*read w j i) := by
  rw [mul_assoc,read_sigma,sub_mul,sub_mul,read_sub,read_sub,mul_assoc,mul_assoc,
    read_num,read_num,read_num,read_copies,read_copies]
  ring
theorem vu_raw (c : K) (x : Table (V K)) (n r j i : ℕ) :
    2*(vu c x n r).val j (i+1) =
      2*(2*(x n (r+1)).val j (i+1) + 3*(x n r).val j (i+1)) +
        c*((6*(n:K)-5-2*(r:K))*(x (n-1) r).val j i) := by
  change 2*read ((family c).derivU (translated x) n r) j (i+1) = _
  rw [derivU,mainB,downU,read_add,read_add,read_num,read_num,mul_add,read_lower]
  rfl
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
theorem vo_raw (c : K) (a b : Table (V K)) (n r j i : ℕ) :
    2*(vo c a b n r).val j (i+1) =
      2*(2*(a n (r+1)).val j (i+1) + 3*(a n r).val j (i+1)) +
        c*((6*(n:K)-9-2*(r:K))*(a (n-1) r).val j i) -
        2*(3*(b n (r+2)).val j (i+1) + (b n r).val j (i+2) +
          c*((r:K)*(b (n-1) (r-1)).val j (i+1))) := by
  change 2*read ((family c).dOne (translated a) (translated b) n r) j (i+1) = _
  simp only [dOne,compat,downC,downX,read_add,read_sub,read_num,read_s]
  rw [mul_add,mul_sub (2:K) (read _ _ _),read_lower c n 9 r]
  rw [mul_assoc (family c).rho,read_rho,read_copies]
  simp only [read_inr]
  ring
end R40.Cut
end
end

-- Metric
section
noncomputable section
namespace R40.Fibre
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
variable {P : Fibre R} {t : ℝ}
structure GoodScale (P : Fibre R) (t : ℝ) : Prop where
  gt : 1 < t
  h : ‖P.h‖ ≤ 1
  i : ‖P.t‖ ≤ 1
  base : ‖P.s‖ ≤ t
  disc : ‖P.d‖ ≤ t
  x : ‖P.rho‖ ≤ t^24
  u : ‖P.σ‖ ≤ t^25
def GoodScale.gauge (e : GoodScale P t) : Gauge P where
  ball n x := ‖x‖ ≤ t ^ n
  mono h hx := hx.trans (pow_le_pow_right₀ e.gt.le h)
  zero n := by rw [norm_zero]; exact pow_nonneg ((zero_lt_one.trans e.gt).le) n
  one := by rw [norm_one,pow_zero]
  add {n x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  sub {n x y} hx hy := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  mul {m n x y} hx hy := by
    rw [pow_add]
    exact (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  half := by rw [pow_zero];exact e.h
  third := by rw [pow_zero];exact e.i
  parameter := by rw [pow_one];exact e.base
  inverse := by rw [pow_one];exact e.disc
  xdiff := e.x
  udiff := e.u
variable {K : Type} [NormedField K] [IsUltrametricDist K]
structure Smooth (s c : K) (t : ℝ) : Prop where
  gt : 1 < t
  two : ‖(2:K)‖ = 1
  three : ‖(3:K)‖ = 1
  unit : ‖s‖ = 1
  sep : ‖4*s+27‖ = 1
  slope : ‖c‖ ≤ t^24
omit [IsUltrametricDist K] in
theorem unit_nonzero {x : K} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
variable {s c : K}
def Smooth.data (e : Smooth s c t) : Fibre K where
  s := s
  h := 2⁻¹
  t := 3⁻¹
  d := (4*s+27)⁻¹
  σ := (2*s)⁻¹*c
  two := mul_inv_cancel₀ (unit_nonzero e.two)
  three := mul_inv_cancel₀ (unit_nonzero e.three)
  disc := mul_inv_cancel₀ (unit_nonzero e.sep)
omit [IsUltrametricDist K] in
theorem Smooth.good (e : Smooth s c t) : GoodScale e.data t := by
  refine ⟨e.gt,?_,?_,?_,?_,?_,?_⟩
  · simp only [data,norm_inv,e.two,inv_one,le_refl]
  · simp only [data,norm_inv,e.three,inv_one,le_refl]
  · exact e.unit.le.trans e.gt.le
  · simp only [data,norm_inv,e.sep,inv_one];exact e.gt.le
  · simp only [rho,data,norm_mul,norm_inv,e.two,e.unit,one_mul,inv_one]
    exact e.slope
  · simp only [data,norm_mul,norm_inv,e.two,e.unit,one_mul,inv_one]
    exact e.slope.trans (pow_le_pow_right₀ e.gt.le (by decide))
end R40.Fibre
end
end

-- Fine
section
noncomputable section
namespace R40.PAdic.Scale
open R40.Cut
variable {p : ℕ} [Fact p.Prime] (D : Scale p)
theorem unit_smooth (big : 384 ≤ p) : Fibre.Smooth 1 (0:ℂ_[p]) D.t := by
  refine ⟨D.gt,?_,?_,norm_one,?_,by rw [norm_zero];exact pow_nonneg D.pos.le _⟩
  · simpa using cp_unit p (n:=2) (by decide) (by omega)
  · simpa using cp_unit p (n:=3) (by decide) (by omega)
  have h := cp_unit p (n:=31) (by decide) (by omega)
  norm_num at h ⊢
  exact h
def fine (big : 384 ≤ p) : Fibre.Gauge (D.unit_smooth big).data where
  ball n x := ‖x‖^8 ≤ D.t^n
  mono h e := e.trans (pow_le_pow_right₀ D.gt.le h)
  zero n := by simpa using pow_nonneg D.pos.le n
  one := by simp
  add {n x y} hx hy := by
    have e := pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x y) 8
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h] at e;exact e.trans hy
    rw [max_eq_left h] at e;exact e.trans hx
  sub {n x y} hx hy := by
    rw [sub_eq_add_neg]
    have e := pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max x (-y)) 8
    rw [norm_neg] at e
    rcases le_total ‖x‖ ‖y‖ with h|h
    · rw [max_eq_right h] at e;exact e.trans hy
    rw [max_eq_left h] at e;exact e.trans hx
  mul {m n x y} hx hy := by
    rw [norm_mul,mul_pow,pow_add]
    exact mul_le_mul hx hy (by positivity) (pow_nonneg D.pos.le _)
  half := by simp [Fibre.Smooth.data,(D.unit_smooth big).two]
  third := by simp [Fibre.Smooth.data,(D.unit_smooth big).three]
  parameter := by simpa [Fibre.Smooth.data] using D.gt.le
  inverse := by
    change ‖(4*(1:ℂ_[p])+27)⁻¹‖^8 ≤ D.t^1
    rw [norm_inv,(D.unit_smooth big).sep,inv_one,one_pow,pow_one]
    exact D.gt.le
  xdiff := by
    simp only [Fibre.rho,Fibre.Smooth.data,mul_zero,norm_zero,zero_pow (by decide : 8 ≠ 0)]
    exact pow_nonneg D.pos.le _
  udiff := by
    simp only [Fibre.Smooth.data,mul_zero,norm_zero,zero_pow (by decide : 8 ≠ 0)]
    exact pow_nonneg D.pos.le _
theorem coeff (big : 384 ≤ p) : Coeff (D.fine big) D.c := by
  refine ⟨(D.fine big).half,(D.fine big).third,?_⟩
  change ‖D.c‖^8 ≤ D.t^(8*24)
  rw [D.c_norm,← pow_mul]
theorem fine_gauss (large : 384 ≤ p) (n : ℕ) :
    ‖D.gauss n‖^8 ≤ D.t^(n+192*(p-1)) ∧ ‖(D.gauss n)⁻¹‖^8 ≤ D.t^(n+192*(p-1)) := by
  have e : ‖(4:ℂ_[p])‖ = 1 := by
    simpa using cp_unit p (n:=4) (by decide) (by omega)
  rw [gauss,norm_inv,norm_div,norm_mul,norm_inv,norm_pow,norm_neg,e,one_pow,inv_one,one_mul,
    D.basis_norm,D.basis_norm,inv_div,div_pow,div_pow,← pow_mul,← pow_mul]
  have a := cost_rate p (2*n) 384 large
  have b := cost_rate p n 192 (by omega)
  constructor
  · exact (div_le_self (pow_nonneg D.pos.le _) (one_le_pow₀ D.gt.le)).trans
      (pow_le_pow_right₀ D.gt.le (by omega))
  exact (div_le_self (pow_nonneg D.pos.le _) (one_le_pow₀ D.gt.le)).trans
    (pow_le_pow_right₀ D.gt.le (by omega))
theorem fine_odd (large : 384 ≤ p) (n : ℕ) :
    ‖D.odd n‖^8 ≤ D.t^(n+192*p+1) ∧ ‖(D.odd n)⁻¹‖^8 ≤ D.t^(n+192*p+1) := by
  have e : ‖(2:ℂ_[p])‖ = 1 := by
    simpa using cp_unit p (n:=2) (by decide) (by omega)
  have f : ‖D.pi‖⁻¹ = D.t^24 := by rw [← norm_inv];exact D.c_norm
  obtain ⟨u,v⟩ := D.fine_gauss large (n+1)
  constructor
  · rw [odd,norm_mul,norm_mul,norm_neg,e,one_mul,mul_pow]
    have h : ‖D.pi‖ ≤ 1 := by
      have q : 1 ≤ ‖D.pi‖⁻¹ := by rw [f];exact one_le_pow₀ D.gt.le
      exact (inv_le_inv₀ zero_lt_one (norm_pos_iff.mpr D.pi_ne)).mp (by simpa using q)
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) h)).trans (u.trans (pow_le_pow_right₀ D.gt.le (by omega)))
  rw [odd,norm_inv,norm_mul,norm_mul,norm_neg,e,one_mul,mul_inv,f,← norm_inv,mul_pow,← pow_mul]
  exact (mul_le_mul_of_nonneg_left v (pow_nonneg D.pos.le _)).trans
    (by rw [← pow_add];exact pow_le_pow_right₀ D.gt.le (by omega))
end R40.PAdic.Scale
end
end

-- FineBounds
section
noncomputable section
namespace R40.PAdic.Scale
open R40.Cut
variable {p : ℕ} [Fact p.Prime] (D : Scale p)
variable {C r v : ℕ} {x y : Slab ℂ_[p]}
theorem quarter_fine (big : 384 ≤ p) : (D.fine big).ball 0 (quarter p) := by
  change ‖(4:ℂ_[p])⁻¹‖^8 ≤ D.t^0
  have h : ‖(4:ℂ_[p])‖ = 1 := by simpa using cp_unit p (n:=4) (by decide) (by omega)
  rw [pow_zero,norm_inv,h,inv_one,one_pow]
def margin (p : ℕ) := 192*p+1
theorem factor_fine (big : 384 ≤ p) (a : Bool) (j : ℕ) :
    (D.fine big).ball (j+margin p) (D.factor a j) ∧
    (D.fine big).ball (j+margin p) (D.factor a j)⁻¹ := by
  cases a with
  | true =>
    change ‖D.odd j‖^8 ≤ D.t^(j+margin p) ∧ ‖(D.odd j)⁻¹‖^8 ≤ D.t^(j+margin p)
    rw [margin,← Nat.add_assoc]
    exact D.fine_odd big j
  | false =>
    obtain ⟨e,f⟩ := D.fine_gauss big j
    have h := pow_le_pow_right₀ D.gt.le (show j+192*(p-1) ≤ j+margin p by unfold margin;omega)
    exact ⟨e.trans h,f.trans h⟩
theorem pack_fine (big : 384 ≤ p) (a b : Bool) (h : mild (D.fine big) C r v x) :
    mild (D.fine big) (C+2*margin p) r (v+1) (D.pack a b x) ∧
    mild (D.fine big) (C+2*margin p) r (v+1) (D.unpack a b x) := by
  let G := D.fine big
  have e (j k i : ℕ) : (j+margin p+(k+margin p))+(C+v*(j+k)+r*i) ≤
      C+2*margin p+(v+1)*(j+k)+r*i := by
    rw [Nat.succ_mul v (j+k)]
    omega
  exact ⟨fun j k i => G.product (G.mul (D.factor_fine big a j).1
    (D.factor_fine big b k).1) (h j k i) (e j k i),
    fun j k i => G.product (G.mul (D.factor_fine big a j).2
      (D.factor_fine big b k).2) (h j k i) (e j k i)⟩
theorem hOne_fine (big : 384 ≤ p) (hx : mild (D.fine big) C r v x)
    (hy : mild (D.fine big) C r v y) :
    mild (D.fine big) (C+2*margin p+(v+1)+3*r+2*margin p) r (v+2) (D.hOne x y) := by
  have h := combine_bound _ (D.quarter_fine big)
    (D.pack_fine big true false hx).2 (D.pack_fine big false true hy).2
  exact (D.pack_fine big false false h).1
theorem hTwo_fine (big : 384 ≤ p) (hx : mild (D.fine big) C r v x) :
    mild (D.fine big) (C+2*margin p+2*margin p) r (v+2) (D.hTwo x) := by
  have h := first_bound _ (D.quarter_fine big) (D.pack_fine big true true hx).2
  exact (D.pack_fine big false true h).1
theorem fine_top (big : 384 ≤ p) (hx : mild (D.fine big) C r v x)
    (h : D.rawX x = allZero ∧ D.rawY x = allZero) :
    ∃ f : Strip ℂ_[p], localRow f ∧ x = D.pack false false (lifted f) ∧
      single (D.fine big) (C+2*margin p) r (v+1) f := by
  obtain ⟨f,g,e⟩ := (D.raw_top _).mp h
  have he : lifted f = D.unpack false false x := by
    apply D.inject false false
    rw [D.recover,e]
  have m := (D.pack_fine big false false hx).2
  rw [← he] at m
  exact ⟨f,g,e,fun j i => m j 0 i⟩
end R40.PAdic.Scale
end
end

-- Bundle
section
noncomputable section
namespace R40.Cut
open Fibre
variable {K : Type} [Field K] [CharZero K] {P : Fibre K} (G : Fibre.Gauge P)
    (c : K) {C L : ℕ}
def horizontal (x : Table (V K)) : Prop := satisfies c x vzero vzero
theorem one_iff {a b : Table (V K)} (h : satisfies c a vzero vzero)
    (g : satisfies c b vzero vzero) (u : a 0 0 = b 0 0) (v : a 1 0 = b 1 0) :
    ∀ n j, j ≤ 3*n → a n j = b n j := family_unique c h g u v
theorem resolve (e : Coeff G c) (rate : 27 ≤ L)
    {a b : Table (V K)} (ha : familyBound G C L 2 a) (hb : familyBound G C L 3 b) :
    oneClosed c a b ↔ ∃ x, familyBound G (C+2) L 0 x ∧ satisfies c x a b := by
  constructor
  · intro h
    exact ⟨solution c a b 0 0,solution_bound c G e rate ha hb (space_zero G _) (space_zero G _),
      solution_sat _ h _ _⟩
  rintro ⟨x,_,h⟩
  apply (one_eq c).mpr
  exact ((family c).exact_dual (translated a) (translated b)
    (translated x 0 0) (translated x 1 0)).mpr
      ⟨translated x,rfl,rfl,(sat_eq c).mp h,fun _ u v g =>
        (family c).solution_unique ((sat_eq c).mp h) g u.symm v.symm⟩
def curveLift (u v : V K) := solution c vzero vzero u v
theorem smooth_family (e : Coeff G c) (rate : 27 ≤ L)
    {u v : V K} (hu : space G (8*C) u) (hv : space G (8*C) v) :
    let x := curveLift c u v
    x 0 0 = u ∧ x 1 0 = v ∧ horizontal c x ∧ familyBound G (C+2) L 0 x ∧
      ∀ y, horizontal c y → y 0 0 = u → y 1 0 = v → ∀ n j, j ≤ 3*n → y n j = x n j := by
  obtain ⟨a,b⟩ := solution_free c vzero vzero u v
  have q : oneClosed c vzero vzero := (one_eq c).mpr (family c).blank_closed
  have h := solution_sat c q u v
  exact ⟨a,b,h,solution_bound c G e rate (fun _ _ _ => space_zero G _)
    (fun _ _ _ => space_zero G _) hu hv,
    fun _ hy hz hw => family_unique _ hy h (hz.trans a.symm) (hw.trans b.symm)⟩
end R40.Cut
namespace R40.PAdic.Scale
open R40.Cut R40.Fibre
variable {p : ℕ} [Fact p.Prime] (D : Scale p)
variable {C : ℕ}
theorem all_relative (h : 384 ≤ p) :
    let G := D.fine h
    (∀ z : Table (V ℂ_[p]), familyBound G C 27 5 z →
      ∃ a : Table (V ℂ_[p]), familyBound G C 27 2 a ∧
        ∀ n j, j+5 ≤ 3*n → vo D.c a vzero n j = z n j) ∧
    (∀ a b : Table (V ℂ_[p]), familyBound G C 27 2 a → familyBound G C 27 3 b →
      (oneClosed D.c a b ↔ ∃ x, familyBound G (C+2) 27 0 x ∧ satisfies D.c x a b)) ∧
    (∀ u v : V ℂ_[p], space G (8*C) u → space G (8*C) v →
      let x := curveLift D.c u v
      x 0 0 = u ∧ x 1 0 = v ∧ horizontal D.c x ∧ familyBound G (C+2) 27 0 x ∧
        ∀ y, horizontal D.c y → y 0 0 = u → y 1 0 = v → ∀ n j, j ≤ 3*n → y n j = x n j) := by
  exact ⟨fun _ g => onto _ _ (D.coeff h) (by decide) g,
    fun _ _ g k => resolve _ _ (D.coeff h) (by decide) g k,
    fun _ _ g k => smooth_family _ _ (D.coeff h) (by decide) g k⟩
end R40.PAdic.Scale
end
end

-- Hankel
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
def hankel {A : Type} (f : ℕ → A) (d n : ℕ) : Matrix (Fin d) (Fin d) A :=
  Matrix.of fun i j => f (n+i.val+j.val)
variable {A : Type} [CommRing A] {r d : ℕ}
def comb (r : ℕ) (c : ℕ → A) (d : ℕ) : Matrix (Fin d) (Fin d) A :=
  Matrix.of fun i j =>
    if j.val < r then (if i=j then 1 else 0)
    else ∑ t ∈ range (r+1), if i.val+r=j.val+t then c t else 0
theorem comb_det {c : ℕ → A} (hc : c r=1) (d : ℕ) : (comb r c d).det=1 := by
  have u : (comb r c d).IsUpperTriangular := by
    intro i j h
    change j < i at h
    rw [comb,of_apply]
    split
    · exact ite_eq_right h.ne'
    apply Finset.sum_eq_zero
    intro t ht
    rw [mem_range] at ht
    rw [ite_eq_right (by omega)]
  rw [det_of_isUpperTriangular u]
  apply Finset.prod_eq_one
  intro i _
  rw [comb,of_apply]
  split
  · exact ite_eq_left rfl
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega)),ite_eq_left rfl,hc]
  intro t _ nt
  rw [ite_eq_right (by omega)]
theorem comb_low (M : Matrix (Fin d) (Fin d) A) (c : ℕ → A)
    (i j : Fin d) (hj : j.val < r) : (M*comb r c d) i j=M i j := by
  simp only [Matrix.mul_apply,comb,of_apply,hj,ite_true]
  simp
theorem comb_high (f : ℕ → A) (c : ℕ → A) (n : ℕ) (i j : Fin d) (hj : r ≤ j.val) :
    (hankel f d n * comb r c d) i j =
      ∑ t ∈ range (r+1), c t * f (n+i.val+(j.val-r)+t) := by
  simp only [Matrix.mul_apply,comb,of_apply,ite_eq_right hj.not_gt,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  let k : Fin d := ⟨j.val-r+t,by omega⟩
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · have hk : k.val=j.val-r+t := rfl
    rw [ite_eq_left (by omega),hankel,of_apply,hk,mul_comm,add_assoc (n+i.val)]
  intro b _ hb
  rw [ite_eq_right (by intro h;apply hb;apply Fin.ext;unfold k;dsimp;omega),mul_zero]
open Polynomial in
theorem kill_poly {K : Type} [Field K] (s : Finset K) :
    ∃ (r : ℕ) (c : ℕ → K), 0 < r ∧ c r = 1 ∧
      ∀ z ∈ s, ∑ i ∈ range (r+1), c i*z^i=0 := by
  classical
  let Q := ∏ z ∈ s, (X-C z)
  have q : Q.Monic := monic_prod_X_sub_C id s
  let P := Q*X
  refine ⟨P.natDegree,P.coeff,?_,(q.mul monic_X).coeff_natDegree,?_⟩
  · unfold P
    rw [natDegree_mul_X q.ne_zero]
    omega
  intro z hz
  rw [← eval_eq_sum_range]
  have e : Q.eval z=0 := by
    unfold Q
    rw [eval_prod]
    exact Finset.prod_eq_zero hz (by simp)
  unfold P
  rw [eval_mul,e,zero_mul]
end R43
end
end

-- Columns
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B : ℝ} {f : ℕ → K}
theorem shift_decay (h : Decays B f) (hb : 1 ≤ B) (j : ℕ) :
    Decays B (fun n => f (n+j)) := by
  obtain ⟨C,t,d⟩ := h
  exact ⟨C,t,fun n hn => (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_add_right n j))
    (norm_nonneg _)).trans (d _ (by omega))⟩
theorem sum_decay {I : Type} (s : Finset I) (e : I → ℕ → K) (hb : 0 < B)
    (h : ∀ i ∈ s, Decays B (e i)) : Decays B (fun n => ∑ i ∈ s, e i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact Decays.zero B
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj)) hb
theorem suppress {a : K → K} (h : Expansion f a) (hb : 1 ≤ B) :
    ∃ (r : ℕ) (c : ℕ → K), 0 < r ∧ c r=1 ∧
      Decays B (fun n => ∑ i ∈ range (r+1), c i * f (n+i)) := by
  have p := zero_lt_one.trans_le hb
  obtain ⟨s,hs⟩ := h B p
  obtain ⟨r,c,hr,hc,k⟩ := kill_poly s
  refine ⟨r,c,hr,hc,?_⟩
  have y : (fun n => ∑ i ∈ range (r+1), c i * f (n+i)) =
      (fun n => ∑ i ∈ range (r+1), c i * ((f-powers s a) (n+i))) := by
    funext n
    simp only [powers,Pi.sub_apply,mul_sub,sum_sub_distrib,Finset.mul_sum]
    rw [eq_sub_iff_add_eq,add_eq_left]
    rw [sum_comm (s:=range (r+1)) (t:=s)]
    apply sum_eq_zero
    intro z hz
    calc
      _ = (a z * z^n) * ∑ i ∈ range (r+1), c i*z^i := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [pow_add]
        ac_rfl
      _ = 0 := by rw [k z hz,mul_zero]
  rw [y]
  exact sum_decay _ (fun i n => c i * (f-powers s a) (n+i)) p fun i _ =>
    (shift_decay (hs _ (Subset.refl _)) hb i).mul (c i)
theorem improved {r : ℕ} {c : ℕ → K} {C : ℝ}
    (h : ∀ n : ℕ, 0 < n → ‖∑ i ∈ range (r+1), c i*f (n+i)‖ * B^n ≤ C)
    (hb : 1 ≤ B) (n : ℕ) (hn : 0 < n) (i : Fin (r+r)) (j : Fin r) :
    ‖(hankel f (r+r) n * comb r c (r+r)) i (Fin.natAdd r j)‖ * B^n ≤ C := by
  have l : r ≤ (Fin.natAdd r j).val := by simp
  rw [comb_high _ _ _ _ _ l]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb
    (show n ≤ n+i.val+((Fin.natAdd r j).val-r) by omega)) (norm_nonneg _)).trans
  exact h _ (by omega)
end R43
end
end

-- Isolate
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B : ℝ} {z c : K} {a : K → K} {s : Finset K}
theorem stay {f : ℕ → K} (h : Decays B f) (hb : 0 < B) (j : ℕ) :
    Decays B (fun n => f (n+j)) := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨C/B^j,by positivity,fun n hn => ?_⟩
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  exact e _ (by omega)
theorem isolate (hb : 0 < B) (hz : 1 < ‖z‖*B) (hs : z ∉ s)
    (h : Decays B (fun n => c*z^n + powers s a n)) : c=0 := by
  classical
  induction s using Finset.induction_on generalizing c a with
  | empty =>
    obtain ⟨C,_,e⟩ := h
    by_contra y
    have u := norm_pos_iff.mpr y
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/‖c‖) hz
    have w := e (n+1) (Nat.succ_pos _)
    dsimp only at w
    rw [powers,sum_empty,add_zero,norm_mul,norm_pow,mul_assoc,← mul_pow] at w
    exact hn.not_ge ((le_div_iff₀' u).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hz.le (Nat.le_succ _)) u.le).trans w))
  | @insert w s hw ih =>
    rw [mem_insert,not_or] at hs
    have v := (stay h hb 1).sub (h.mul w) hb
    have e : Decays B (fun n => c*(z-w)*z^n + powers s (fun x => a x*(x-w)) n) := by
      convert v using 1
      funext n
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,powers,sum_insert hw,pow_succ]
      rw [show ∑ x ∈ s, a x*(x-w)*x^n =
          (∑ x ∈ s, a x*(x^n*x)) - w*(∑ x ∈ s, a x*x^n) by
        rw [Finset.mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intros
        ring]
      ring
    exact (mul_eq_zero.mp (ih hs.2 e)).resolve_right (sub_ne_zero.mpr hs.1)
theorem unique_large (hb : 0 < B) (hz : 1 < ‖z‖*B) (hs : z ∈ s)
    (h : Decays B (powers s a)) : a z=0 := by
  classical
  refine isolate (s:=s.erase z) (a:=a) hb hz (notMem_erase _ _) ?_
  convert h using 1
  funext n
  exact add_sum_erase s (fun x => a x*x^n) hs
end R43
end
end

-- Relations
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
variable {r d n : ℕ} {A : Type} [CommRing A]
variable {f : ℕ → A}
def run (f : ℕ → A) (q : Fin d → A) (n : ℕ) := ∑ i, f (n+i.val)*q i
theorem kernels (f : ℕ → A) (q : Fin d → A) (n : ℕ) :
    hankel f d n *ᵥ q = 0 ↔ ∀ i < d, run f q (n+i)=0 := by
  constructor
  · intro e i h
    exact congrFun e ⟨i,h⟩
  intro e
  funext i
  exact e i i.isLt
theorem cross (f : ℕ → A) (q u : Fin d → A) (n : ℕ) :
    run (run f q) u n = run (run f u) q n := by
  simp only [run,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_right_comm,mul_right_comm]
theorem run_sub (f : ℕ → A) (q u : Fin d → A) (x y : A) (n : ℕ) :
    run f (fun i => x*q i-y*u i) n = x*run f q n-y*run f u n := by
  simp only [run,Finset.mul_sum,mul_sub,sum_sub_distrib]
  congr 1 <;> apply sum_congr rfl <;> intros <;> rw [mul_left_comm]
def Rigidity (f : ℕ → A) (r n : ℕ) :=
  ∀ c : Fin (r+1) → A, c (Fin.last r)=0 → (∀ i < r, run f c (n+i)=0) → c=0
variable [IsDomain A]
theorem trivial_kernel {q : Fin r → A} (e : (hankel f r n).det ≠ 0)
    (h : hankel f r n *ᵥ q = 0) : q = 0 := by
  by_contra v
  exact e (Matrix.exists_mulVec_eq_zero_iff.mp ⟨q,v,h⟩)
theorem rigid (e : (hankel f r n).det ≠ 0) : Rigidity f r n := by
  intro c last h
  have y : hankel f r n *ᵥ (fun i : Fin r => c i.castSucc) = 0 := by
    rw [kernels]
    intro i hi
    have j := h i hi
    rw [run,Fin.sum_univ_castSucc,last,mul_zero,add_zero] at j
    exact j
  have z := trivial_kernel e y
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact last
  exact congrFun z j
theorem lead (e : (hankel f r (n+1)).det ≠ 0) {c : Fin (r+1) → A}
    (z : c ≠ 0) (w : ∀ i < r+1, run f c (n+i)=0) : c 0 ≠ 0 := by
  intro nz
  have y : hankel f r (n+1) *ᵥ (fun i : Fin r => c i.succ) = 0 := by
    rw [kernels]
    intro i hi
    have j := w i (by omega)
    rw [run,Fin.sum_univ_succ,nz,mul_zero,zero_add] at j
    simp only [run,Fin.val_succ,show ∀ b : ℕ, n+i+(b+1)=n+1+i+b by intro;omega] at j ⊢
    exact j
  have a := trivial_kernel e y
  apply z
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact nz
  exact congrFun a j
end R43
end
end

-- Capture
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B : ℝ} {z c : K} {a : K → K} {s : Finset K}
variable {f g : ℕ → K} {d N : ℕ} {q : Fin d → K}
def value (q : Fin d → K) (z : K) := ∑ i, q i*z^i.val
theorem value_apply (s : Finset K) (a : K → K) (q : Fin d → K) (m : ℕ) :
    run (powers s a) q m = ∑ z ∈ s, a z*value q z*z^m := by
  simp only [run,powers,value,Finset.sum_mul,Finset.mul_sum,pow_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro i _
  ac_rfl
theorem run_diff (f g : ℕ → K) (q : Fin d → K) :
    run (f-g) q = run f q - run g q := by
  funext m
  simp only [run,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem run_decay (h : Decays B f) (hb : 0 < B) (q : Fin d → K) :
    Decays B (run f q) := by
  refine sum_decay _ (fun i n => f (n+i.val)*q i) hb ?_
  intro i _
  simpa only [Pi.smul_def,smul_eq_mul,mul_comm (q i)] using (stay h hb i.val).mul (q i)
theorem capture (h : Expansion f a) (e : ∀ n ≥ N, run f q n = 0)
    (hz : z ≠ 0) (ha : a z ≠ 0) : value q z = 0 := by
  classical
  have t := norm_pos_iff.mpr hz
  let B := 2/‖z‖
  have b : 0 < B := by unfold B;positivity
  have l : 1 < ‖z‖*B := by rw [show ‖z‖*B=2 by unfold B;field_simp];norm_num
  obtain ⟨s,hs⟩ := h B b
  let r := insert z s
  have d := (stay (run_decay (hs r (subset_insert _ _)) b q) b N).neg
  have u : Decays B (powers r (fun x => a x*value q x*x^N)) := by
    refine Eq.mpr (congrArg (Decays B) ?_) d
    funext n
    simp only [Pi.neg_apply,run_diff,Pi.sub_apply,e (n+N) (by omega),zero_sub,neg_neg,value_apply]
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [pow_add,mul_assoc (a x*value q x),mul_comm (x^N)]
  have y : a z*value q z*z^N=0 := unique_large (z:=z) (a:=fun x => a x*value q x*x^N) b l (show z ∈ r from mem_insert_self _ _) u
  exact (mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_right (pow_ne_zero N hz))).resolve_left ha
end R43
end
end

-- Backwards
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B : ℝ} {z c : K} {a : K → K} {s : Finset K}
variable [IsUltrametricDist K] {f : ℕ → K} {r N : ℕ} {q : Fin (r+1) → K}
theorem backwards (h : ∀ n ≥ N, run f q n=0) (b : ∀ i, ‖q i‖ ≤ 1)
    (u : 1 ≤ B) (v : ‖q 0‖*B = 2) {C : ℝ} (hC : 0 ≤ C)
    (e : ∀ n ≥ N, ‖f n‖*B^n ≤ C) (n : ℕ) (hn : N ≤ n) :
    ‖f n‖*B^n*2 ≤ C := by
  have y := h n hn
  rw [run,Fin.sum_univ_succ,Fin.val_zero,add_zero,add_eq_zero_iff_eq_neg] at y
  have t := zero_lt_one.trans_le u
  rw [← v,show ‖f n‖*B^n*(‖q 0‖*B)=‖f n*q 0‖*B^(n+1) by rw [norm_mul,pow_succ];ring,
    y,norm_neg,← le_div_iff₀ (by positivity)]
  apply ultra_sum _ _ (by positivity)
  intro i _
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (b _)).trans
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u
    (show n+1 ≤ n+i.succ.val by simp)) (norm_nonneg _)).trans (e _ (by omega))
theorem vanishes (h : ∀ n ≥ N, run f q n=0) (b : ∀ i, ‖q i‖ ≤ 1)
    (z : q 0 ≠ 0) (a : ∀ D : ℝ, 0 < D → Decays D f)
    (n : ℕ) (hn : N ≤ n) (hn' : 0 < n) : f n=0 := by
  let D := 2/‖q 0‖
  have hz := norm_pos_iff.mpr z
  have u : 1 ≤ D := (one_le_div hz).2 ((b _).trans one_le_two)
  have v : ‖q 0‖*D = 2 := by unfold D;field_simp
  have hd := zero_lt_one.trans_le u
  obtain ⟨C,hC,e⟩ := a D hd
  have d : ∀ k : ℕ, ∀ m ≥ n, ‖f m‖*D^m ≤ C/2^k := by
    intro k
    induction k with
    | zero => intro m hm;rw [pow_zero,div_one];exact e m (by omega)
    | succ k ih =>
      intro m hm
      rw [pow_succ,div_mul_eq_div_div,le_div_iff₀ (by norm_num)]
      exact backwards (N:=n) (fun j hj => h j (hn.trans hj)) b u v (by positivity) ih m hm
  by_contra w
  have t := norm_pos_iff.mpr w
  have g : 0 < ‖f n‖*D^n := by positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/(‖f n‖*D^n)) (one_lt_two : (1:ℝ)<2)
  exact (((le_div_iff₀ (by positivity)).mp (d k n le_rfl)).not_gt)
    ((div_lt_iff₀' g).mp hk)
end R43
end
end

-- LiveRoots
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open Polynomial R42
variable {K : Type} [NormedField K] [CharZero K]
variable {r N : ℕ} {q : Fin (r+1) → ℤ} {f : ℕ → ℤ} {a : K → K}
def char (q : Fin (r+1) → ℤ) : ℚ[X] := ∑ i, C (q i:ℚ) * X^i.val
theorem char_ne (h : q 0 ≠ 0) : char q ≠ 0 := by
  intro e
  have y := congrArg (eval (0 : ℚ)) e
  simp only [char,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero] at y
  rw [Fin.sum_univ_succ] at y
  simp [h] at y
theorem char_eval (q : Fin (r+1) → ℤ) (z : K) :
    aeval z (char q) = value (fun i => (q i:K)) z := by
  simp only [char,map_sum,map_mul,aeval_X_pow,map_intCast,value]
theorem mapped (K : Type) [NormedField K] (h : ∀ m ≥ N, run f q m = 0)
    (m : ℕ) (hm : N ≤ m) : run (fun i => (f i:K)) (fun i => (q i:K)) m=0 := by
  simpa only [run,Int.cast_sum,Int.cast_mul,Int.cast_zero] using congrArg (Int.cast (R:=K)) (h m hm)
def Live (a : K → K) (z : K) := z ≠ 0 ∧ a z ≠ 0
theorem support_finite (h : Expansion (fun n => (f n:K)) a)
    (u : q 0 ≠ 0) (e : ∀ n ≥ N, run f q n=0) :
    ∃ s : Finset K, (∀ z, z ∈ s ↔ Live a z) ∧ ∀ z ∈ s, IsAlgebraic ℚ z := by
  classical
  have y : ∀ z, Live a z → aeval z (char q)=0 := by
    intro z hz
    rw [char_eval]
    exact capture h (mapped K e) hz.1 hz.2
  let s := ((char q).aroots K).toFinset.filter (Live a)
  have t : ∀ z, z ∈ s ↔ Live a z := by
    intro z
    simp only [s,mem_filter,Multiset.mem_toFinset,mem_aroots]
    exact ⟨And.right,fun l => ⟨⟨char_ne u,y _ l⟩,l⟩⟩
  exact ⟨s,t,fun z hz => ⟨_,char_ne u,y z ((t _).mp hz)⟩⟩
end R43
end
end

-- Slide
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
variable {r d n : ℕ} {A : Type} [CommRing A]
variable {f : ℕ → A}
variable [IsDomain A] {q : Fin (r+1) → A}
theorem move (e : Rigidity f r n) (h : q 0 ≠ 0)
    (w : ∀ i < r+1, run f q (n+i)=0) : Rigidity f r (n+1) := by
  intro c last z
  have p : run (run f c) q n = 0 := by
    rw [cross]
    exact sum_eq_zero fun i _ => by rw [w i i.isLt,zero_mul]
  rw [run,Fin.sum_univ_succ,Fin.val_zero,add_zero] at p
  have t : ∑ i : Fin r, run f c (n+i.succ.val)*q i.succ = 0 := by
    apply sum_eq_zero
    intro i _
    rw [Fin.val_succ,show n+(i.val+1)=n+1+i.val by omega,z _ i.isLt,zero_mul]
  rw [t,add_zero] at p
  apply e c last
  intro i hi
  cases i with
  | zero => exact (mul_eq_zero.mp p).resolve_right h
  | succ i =>
    rw [show n+(i+1)=n+1+i by omega]
    exact z _ (by omega)
theorem extend (e : Rigidity f r n) (s : (hankel f (r+1) n).det=0)
    (w : ∀ i < r, run f q (n+i)=0) (m : ℕ) (hm : m < r+1) : run f q (n+m)=0 := by
  obtain ⟨c,hc,z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr s
  rw [kernels] at z
  have l : c (Fin.last r) ≠ 0 := fun y => hc (e c y (fun i hi => z i (by omega)))
  have u : (fun i => c (Fin.last r)*q i-q (Fin.last r)*c i) = 0 := by
    apply e
    · rw [mul_comm,sub_self]
    intro i hi
    rw [run_sub,w i hi,z i (by omega),mul_zero,mul_zero,sub_self]
  have v := run_sub f q c (c (Fin.last r)) (q (Fin.last r)) (n+m)
  rw [u,z m hm,mul_zero,sub_zero] at v
  exact (mul_eq_zero.mp (v.symm.trans (by simp [run]))).resolve_left l
theorem propagate (e : Rigidity f r n) (s : ∀ m ≥ n, (hankel f (r+1) m).det=0)
    (h : q 0 ≠ 0) (w : ∀ i < r, run f q (n+i)=0) :
    ∀ m ≥ n, run f q m=0 := by
  suffices t : ∀ m ≥ n, Rigidity f r m ∧ ∀ i < r+1, run f q (m+i)=0 from
    fun m hm => (t m hm).2 0 (Nat.succ_pos _)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨e,extend e (s n le_rfl) w⟩
  | succ j hj ih =>
    have k := move ih.1 h ih.2
    refine ⟨k,extend k (s _ (by omega)) ?_⟩
    intro i hi
    rw [show j+1+i=j+(i+1) by omega]
    exact ih.2 _ (by omega)
end R43
end
end

-- SizeDet
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R42
variable {K : Type} [NormedField K] {B C A : ℝ} {r d : ℕ}
theorem term_le (M : Matrix (Fin d) (Fin d) K) (b : Fin d → ℝ)
    (e : ∀ i j, ‖M i j‖ ≤ b j) (σ : Equiv.Perm (Fin d)) :
    ‖σ.sign • ∏ i, M (σ i) i‖ ≤ ∏ i, b i := by
  rw [norm_units_zsmul,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => e _ i)
theorem ultra_det [IsUltrametricDist K] (M : Matrix (Fin (r+r)) (Fin (r+r)) K)
    (e : ∀ i j, ‖M i (Fin.castAdd r j)‖ ≤ 1)
    (c : 0 ≤ C) (h : ∀ i j, ‖M i (Fin.natAdd r j)‖ ≤ C) :
    ‖M.det‖ ≤ C^r := by
  let b : Fin (r+r) → ℝ := Fin.append (fun _ : Fin r => 1) (fun _ : Fin r => C)
  have a (i j : Fin (r+r)) : ‖M i j‖ ≤ b j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [show b (Fin.castAdd r j) = 1 by simp [b]]
      exact e i j
    rw [show b (Fin.natAdd r j) = C by unfold b;rw [Fin.append_right]]
    exact h i j
  have x : ∏ i, b i = C^r := by rw [Fin.prod_univ_add];simp only [b,Fin.append_left,Fin.append_right];simp
  rw [Matrix.det_apply]
  exact ultra_sum _ _ (by positivity) (fun σ _ => (term_le M b a σ).trans_eq x)
theorem small_det [IsUltrametricDist K] {f : ℕ → K} {a : K → K} (h : Expansion f a)
    (z : ∀ n, 0 < n → ‖f n‖ ≤ 1) (hb : 1 ≤ B) :
    ∃ (r : ℕ) (C : ℝ), 0 < r ∧ 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ‖(hankel f (r+r) n).det‖ ≤ (C/B^n)^r := by
  obtain ⟨r,c,hr,hc,⟨C,pos,hf⟩⟩ := suppress h hb
  refine ⟨r,C,hr,pos,?_⟩
  intro n hn
  have b := zero_lt_one.trans_le hb
  have w := ultra_det (hankel f (r+r) n * comb r c _) (C:=C/B^n)
    (fun i j => by
      rw [comb_low _ _ _ _ (show (Fin.castAdd r j).val < r from j.isLt)]
      exact z _ (by omega)) (by positivity)
    (fun i j => (le_div_iff₀ (by positivity)).mpr (improved hf hb n hn i j))
  rwa [det_mul,comb_det hc,mul_one] at w
theorem real_det (f : ℕ → ℝ) (e : 1 ≤ A) (h : ∀ m, 0 < m → ‖f m‖ ≤ A^m)
    (n d : ℕ) (_hn : 0 < n) (hnd : d+d ≤ n) :
    ‖(hankel f d n).det‖ ≤ d.factorial * (A^(n+n))^d := by
  rw [Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  have u (i j : Fin d) : ‖hankel f d n i j‖ ≤ (fun _ => A^(n+n)) j := by
    rw [hankel,of_apply]
    exact (h _ (by omega)).trans (pow_le_pow_right₀ e (by omega))
  apply (sum_le_sum (fun σ _ => term_le _ _ u σ)).trans
  simp [Fintype.card_perm,nsmul_eq_mul]
end R43
end
end
