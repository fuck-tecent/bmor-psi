import Conjectures.Erdos.Ms19PortraitGap.Jump
import Mathlib.Algebra.Ring.GeomSum

/-!
Along two translates the difference of the velocities is the difference
of the positions times the accumulated logarithmic variation. We use
this identity in the original ring, before taking residues.
-/

namespace Portrait
open Finset

section
variable {R : Type} [CommRing R] {x v w : ℕ → R} {c : R} {d n : ℕ}

def variation (d : ℕ) (v w : ℕ → R) (i : ℕ) :=
  ∑ j ∈ range i, (v (j+d) + v j)*w j

lemma diff_vel (h : ∀ i, x (i+1) = x i^2+c)
    (t : ∀ i, v (i+1) = 2*x i*v i+1)
    (hv : v d = v 0)
    (hw : ∀ i < n, (x (i+d)+x i)*w i = 1)
    {i : ℕ} (hi : i ≤ n) :
    v (i+d)-v i = (x (i+d)-x i)*variation d v w i := by
  induction i with
  | zero => simp [variation,hv]
  | succ i ih =>
    have e := ih (by omega)
    have eq : variation d v w (i+1) = variation d v w i + (v (i+d)+v i)*w i :=
      sum_range_succ _ _
    rw [show i+1+d = i+d+1 by omega,t,t,h,h,eq]
    linear_combination (x (i+d)+x i)*e -
      (x (i+d)-x i)*(v (i+d)+v i)*(hw i (by omega))

def transverse (d q : ℕ) (x v w : ℕ → R) :=
  ∑ k ∈ range q, jump x d (k*d) * variation d v w (k*d)

lemma transverse_formula {z u : R} {q : ℕ} (xdef : x = it c z)
    (vdef : v = vel x u)
    (hv : v d = v 0)
    (hw : ∀ i < q*d, (x (i+d)+x i)*w i = 1) :
    (mult x (q*d)-1)*u + drive x (q*d) =
      (x d-x 0)*transverse d q x v w := by
  have h : ∀ i, x (i+1) = x i^2+c := by rw [xdef];exact it_succ _ _
  have t : ∀ i, v (i+1) = 2*x i*v i+1 := by rw [vdef]; exact vel_succ _ _
  have aux (i : ℕ) : x (i+d)-x i = (x d-x 0)*jump x d i := by
    rw [xdef,it_zero]; exact jump_diff c z d i
  have veq : (mult x (q*d)-1)*u + drive x (q*d) = v (q*d)-v 0 := by
    rw [vdef,vel_zero,vel]; ring
  rw [veq,← sum_stride v d q,transverse,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e := Nat.mul_le_mul_right d (Finset.mem_range.mp hk).le
  rw [diff_vel h t hv hw e,aux,mul_assoc]

lemma map_transverse {L : Type} [CommRing L] (f : R →+* L)
    (d q : ℕ) (x v w : ℕ → R) : f (transverse d q x v w) =
      transverse d q (f ∘ x) (f ∘ v) (f ∘ w) := by
  simp [transverse,variation,map_sum,map_jump]

lemma drive_block (x : ℕ → R) (n d : ℕ) :
    drive x (n+d) = vel (fun i => x (n+i)) (drive x n) d := by
  induction d with
  | zero => simp [vel_zero]
  | succ i ih => rw [← Nat.add_assoc,drive,ih,vel_succ]

lemma drive_repeat (per : Function.Periodic x d) (h : mult x d = 1) (q : ℕ) :
    drive x (q*d) = (q:R)*drive x d := by
  induction q with
  | zero => simp [drive]
  | succ i ih =>
    have e : (fun j => x (i*d+j)) = x := by
      ext j
      rw [Nat.add_comm]
      exact per.nat_mul i j
    rw [Nat.succ_mul,drive_block,e,vel,h,ih,Nat.cast_add,Nat.cast_one]
    ring

end

section
variable {K : Type} [Field K] [CharZero K] {μ : K} {q : ℕ}

lemma weighted_geometric (hq : 0 < q) (he : μ^q = 1) (h : μ ≠ 1) :
    (∑ j ∈ range q, μ^j * (j:K)) ≠ 0 := by
  have g : (∑ j ∈ range q, μ^j) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul,he,sub_self,zero_mul]
  intro ht
  let F (j : ℕ) : K := μ^j * (j:K)
  have e (j : ℕ) : F (j+1)-F j = (μ-1)*F j + μ*μ^j := by
    simp only [F,Nat.cast_add,Nat.cast_one,pow_succ]; ring
  have aux := sum_range_sub F q
  simp_rw [e] at aux
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,g] at aux
  unfold F at aux
  simp [ht,he] at aux
  exact hq.ne' (Nat.cast_eq_zero.mp aux.symm)

lemma residue_transverse {d : ℕ} {x v w : ℕ → K}
    (hx : Function.Periodic x d) (hv : Function.Periodic v d)
    (hw : ∀ i < q*d, (x (i+d)+x i)*w i = 1)
    (hq : 0 < q) (hp : mult x d ^ q = 1) (he : mult x d ≠ 1)
    (hl : (∑ i ∈ range d, v i / x i) ≠ 0) :
    transverse d q x v w ≠ 0 := by
  have h (j : ℕ) (hj : j < q) :
      variation d v w (j*d) = (j:K) * ∑ i ∈ range d, v i / x i := by
    have per : Function.Periodic (fun i => v i / x i) d := fun i => by simp [hx i,hv i]
    rw [← nsmul_eq_mul,← sum_periodic per]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := hw i ((mem_range.mp hi).trans_le (Nat.mul_le_mul_right d hj.le))
    rw [hx i] at e
    have ni := left_ne_zero_of_mul (show (x i + x i)*w i ≠ 0 by rw [e]; exact one_ne_zero)
    have hi' : x i ≠ 0 := by intro h; simp [h] at ni
    rw [hv i]
    apply (eq_div_iff hi').mpr
    linear_combination (v i)*e
  have eq : transverse d q x v w =
      (∑ j ∈ range q, (mult x d)^j * (j:K)) * ∑ i ∈ range d, v i / x i := by
    rw [transverse,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [jump_eq_mult hx,cycle_mult hx,h _ (mem_range.mp hj),mul_assoc]
  rw [eq]
  exact mul_ne_zero (weighted_geometric hq hp he) hl

end
end Portrait
