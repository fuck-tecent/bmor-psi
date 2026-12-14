import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic

/-! Iterates and derivatives in the two inputs. -/

namespace Portrait

variable {K : Type} [CommRing K]

def it (c z : K) (i : ℕ) : K := (fun w => w^2+c)^[i] z

@[simp] theorem it_zero (c z : K) : it c z 0 = z := rfl

theorem it_succ (c z : K) (i : ℕ) :
    it c z (i+1) = it c z i ^ 2 + c :=
  Function.iterate_succ_apply' _ _ _

theorem it_add (c z : K) (i j : ℕ) :
    it c z (i+j) = it c (it c z j) i :=
  Function.iterate_add_apply _ _ _ _

theorem periodic {c z : K} {n : ℕ} (cl : it c z n = z) :
    Function.Periodic (it c z) n := fun i => by rw [it_add,cl]

theorem it_map {L : Type} [CommRing L] (f : K →+* L) (c z : K) (i : ℕ) :
    f (it c z i) = it (f c) (f z) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [it_succ,it_succ,map_add,map_pow,ih]

def mult (x : ℕ → K) (n : ℕ) : K := ∏ i ∈ Finset.range n, 2*x i

def drive (x : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => 2*x n * drive x n + 1

def vel (x : ℕ → K) (v : K) (n : ℕ) := mult x n * v + drive x n

@[simp] lemma mult_zero (x : ℕ → K) : mult x 0 = 1 := by simp [mult]

lemma mult_succ (x : ℕ → K) (n : ℕ) : mult x (n+1) = 2*x n * mult x n := by
  rw [mult,Finset.prod_range_succ,mul_comm]; rfl

lemma mult_add (x : ℕ → K) (n k : ℕ) :
    mult x (n+k) = mult x n * mult (fun i => x (n+i)) k := by
  simp [mult,Finset.prod_range_add]

lemma vel_zero (x : ℕ → K) (v : K) : vel x v 0 = v := by simp [vel,drive]

lemma vel_succ (x : ℕ → K) (v : K) (i : ℕ) :
    vel x v (i+1) = 2*x i * vel x v i + 1 := by
  rw [vel,vel,drive,mult_succ]; ring

lemma map_mult {L : Type} [CommRing L] (f : K →+* L) (x : ℕ → K) (i : ℕ) :
    f (mult x i) = mult (f ∘ x) i := by simp [mult,map_prod,map_ofNat]

lemma map_drive {L : Type} [CommRing L] (f : K →+* L) (x : ℕ → K) (i : ℕ) :
    f (drive x i) = drive (f ∘ x) i := by
  induction i with
  | zero => simp [drive]
  | succ i ih => simp [drive,ih,map_ofNat]

lemma cycle_mult {x : ℕ → K} {n : ℕ} (hx : Function.Periodic x n) (k : ℕ) :
    mult x (k*n) = mult x n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,mult_add,ih,pow_succ]
    have h : (fun i => x (k*n+i)) = x := by
      ext i
      rw [Nat.add_comm]
      exact hx.nat_mul k i
    rw [h]

lemma cycle_vel {x : ℕ → K} {v : K} {n : ℕ} (hx : Function.Periodic x n)
    (hv : vel x v n = v) : Function.Periodic (vel x v) n := by
  intro i
  induction i with
  | zero => simp [hv,vel_zero]
  | succ i ih =>
    rw [show i+1+n = i+n+1 by omega,vel_succ,vel_succ,hx i,ih]

theorem diff_prod (c z w : K) (d : ℕ) :
    it c z d - it c w d = (z-w) *
      ∏ i ∈ Finset.range d, (it c z i + it c w i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [it_succ,it_succ,add_sub_add_right_eq_sub,sq_sub_sq,ih,Finset.prod_range_succ]
    ring

end Portrait
