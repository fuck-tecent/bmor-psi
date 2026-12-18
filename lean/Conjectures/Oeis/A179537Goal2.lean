import Mathlib
import Conjectures.Oeis.A179537Goal4

-- Statement adapted by the project from Formal Conjectures, OEIS A179537.
-- The column transformation uses the verified SignedColumn API in Goal4.
-- Finite Legendre square identity and a quadratic transformation at discriminant seven.

namespace SevenInert

open Finset SignedColumn

private def A (n j : ℕ) : ℤ := n.choose j * ((n+j).choose j : ℤ)
private def K (i j k : ℕ) : ℤ :=
  ((i+j).choose k : ℤ) * k.choose i * k.choose j

private lemma astep (n j : ℕ) :
    ((j:ℤ)+1)^2 * A n (j+1) =
      ((n:ℤ)*(n+1)-j*(j+1)) * A n j := by
  have hh := congrArg (fun x : ℕ => (x:ℤ)) (Nat.add_one_mul_choose_eq (n+j) j)
  push_cast at hh
  unfold A
  rw [← Nat.add_assoc]
  linear_combination
    ((n:ℤ)+j+1) * ((n+j).choose j : ℤ) * hsCol (R := ℤ) n j -
    ((j:ℤ)+1) * (n.choose (j+1) : ℤ) * hh

private lemma kstep (i j k : ℕ) :
    ((j:ℤ)+1)^2 * K i (j+1) k =
      ((k:ℤ)*(k+1)-j*(j+1)) * K i j k + (k:ℤ)^2 * K i j (k-1) := by
  cases k with
  | zero => cases j <;> simp [K]
  | succ k =>
    have hi := hsRow (R := ℤ) k i
    have hj := hsRow (R := ℤ) k j
    have hc := hsCol (R := ℤ) (k+1) j
    have hu := hsCol (R := ℤ) (i+j) k
    push_cast at hc hu
    unfold K
    rw [← Nat.add_assoc i j 1, Nat.choose_succ_succ, Nat.succ_sub_one]
    push_cast
    linear_combination
      ((j:ℤ)+1) * (((i+j).choose k : ℤ) + (i+j).choose (k+1)) *
        ((k+1).choose i : ℤ) * hc -
      ((k:ℤ)+1-j) * ((k+1).choose i : ℤ) * ((k+1).choose j : ℤ) * hu -
      ((i+j).choose k : ℤ) * ((k:ℤ)+1) * (k.choose j : ℤ) * hi -
      ((i+j).choose k : ℤ) * ((k:ℤ)+1-i) * ((k+1).choose i : ℤ) * hj

private lemma ak (n i j : ℕ) :
    A n i * A n j = ∑ k ∈ range (n+1), K i j k * A n k := by
  induction j with
  | zero =>
    rw [sum_eq_single i]
    · simp [K,A]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with h|h <;> simp [K,Nat.choose_eq_zero_of_lt h]
    · intro hi
      simp [A,Nat.choose_eq_zero_of_lt (show n < i by simp at hi; omega)]
  | succ j ih =>
    let F := fun k : ℕ => (k:ℤ)^2 * K i j (k-1) * A n k
    have hz : (∑ k ∈ range (n+1), (F (k+1) - F k)) = 0 := by
      rw [sum_range_sub]
      simp [F,A]
    apply mul_left_cancel₀ (show ((j:ℤ)+1)^2 ≠ 0 by positivity)
    rw [mul_left_comm, astep, mul_left_comm (A n i), ih, ← sub_eq_zero, mul_sum,
      mul_sum, ← sum_sub_distrib, ← hz, sum_congr rfl]
    intro k _
    dsimp [F]
    linear_combination - A n k * kstep i j k - K i j k * astep n k

section
variable {R : Type} [CommRing R]

private def L (n : ℕ) (x : R) := ∑ j ∈ range (n+1), (A n j:R)*x^j
private def D (n : ℕ) (x : R) := ∑ j ∈ range (n+1), (n.choose j:R)^2*x^j

private lemma shift {r k n : ℕ} (hk : k ≤ n) (hr : r ≤ k) (x : R) :
    (∑ i ∈ range (n+1), (k.choose i:R)*i.choose r*x^i) =
      (k.choose r:R)*x^r*(1+x)^(k-r) := by
  rw [← sum_subset (s₁ := range (k+1)) (range_mono (Nat.succ_le_succ hk)) (by
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (show k < i by simp at hi; omega)])]
  rw [show k+1 = r + (k-r+1) by omega, sum_range_add, sum_eq_zero (by
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]), zero_add,
    show (1:R)+x=x+1 by ring, add_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  have h := congrArg (fun t : ℕ => (t:R)) (Nat.choose_mul (n:=k) (Nat.le_add_right r i))
  rw [Nat.add_sub_cancel_left] at h
  push_cast at h
  rw [h, pow_add, one_pow]
  ring

private lemma ksum {n k : ℕ} (hk : k ≤ n) (x : R) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (K i j k:R)*x^i*x^j) =
      (k.centralBinom:R)*(x*(1+x))^k := by
  calc
    _ = ∑ rs ∈ antidiagonal k,
        (∑ i ∈ range (n+1), (k.choose i:R)*i.choose rs.1*x^i) *
        (∑ j ∈ range (n+1), (k.choose j:R)*j.choose rs.2*x^j) := by
      simp_rw [sum_mul_sum]
      rw [sum_comm (s:=antidiagonal k)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm (s:=antidiagonal k)]
      apply sum_congr rfl
      intro j _
      unfold K
      rw [Nat.add_choose_eq]
      push_cast
      simp_rw [sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      rw [Nat.centralBinom, two_mul, Nat.add_choose_eq]
      push_cast
      rw [sum_mul]
      apply sum_congr rfl
      rintro ⟨r,s⟩ hrs
      have he : r+s=k := mem_antidiagonal.mp hrs
      dsimp
      rw [shift hk (show r ≤ k by omega), shift hk (show s ≤ k by omega),
        show k-r = s by omega, show k-s = r by omega, ← he, pow_add, mul_pow, mul_pow]
      ring

private lemma lsq (n : ℕ) (x : R) :
    L n x ^ 2 = ∑ k ∈ range (n+1), (A n k:R)*k.centralBinom*(x*(1+x))^k := by
  unfold L
  rw [sq, sum_mul_sum]
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
          ∑ k ∈ range (n+1), (A n k:R)*((K i j k:R)*x^i*x^j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have h := congrArg (fun a : ℤ => (a:R)) (ak n i j)
      push_cast at h
      rw [mul_mul_mul_comm, h, sum_mul]
      apply sum_congr rfl
      intros
      ring
    _ = _ := by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      simp_rw [← mul_sum]
      rw [ksum (Nat.le_of_lt_succ (mem_range.mp hk)), mul_assoc]
end
open scoped QuadraticAlgebra
private abbrev Q (R : Type) [CommRing R] := QuadraticAlgebra R (-2) 1
private def w (R : Type) [CommRing R] : Q R := QuadraticAlgebra.omega
private def t (R : Type) [CommRing R] : Q R := 3*w R-1

private lemma ww (R : Type) [CommRing R] : w R ^ 2 = w R - 2 := by
  apply QuadraticAlgebra.ext <;> simp [w, sq]

private noncomputable def down (p : ℕ) : R2 p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (ZMod p)

private noncomputable def red (p : ℕ) : Q (R2 p) →+* Q (ZMod p) where
  toFun z := ⟨down p z.re, down p z.im⟩
  map_one' := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;> simp [map_ofNat]
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp

private lemma red_w (p : ℕ) : red p (w (R2 p)) = w (ZMod p) := by
  change (⟨down p 0, down p 1⟩ : Q (ZMod p)) = ⟨0, 1⟩
  rw [map_zero, map_one]

private lemma red_sq {p : ℕ} (hp : p.Prime) (v : Q (R2 p)) (hv : red p v = 0) :
    v^2 = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hd : ∀ x : R2 p, down p x = 0 → (p : R2 p) ∣ x := by
    intro x hx
    have hz : (x.val : ZMod p) = 0 := by
      rw [ZMod.natCast_val]
      exact hx
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    refine ⟨(m : R2 p), ?_⟩
    calc
      x = (x.val : R2 p) := (ZMod.natCast_zmod_val x).symm
      _ = _ := by rw [hm, Nat.cast_mul]
  obtain ⟨x,hx⟩ := hd v.re (congrArg QuadraticAlgebra.re hv)
  obtain ⟨y,hy⟩ := hd v.im (congrArg QuadraticAlgebra.im hv)
  have he : v = (p : Q (R2 p)) * ⟨x,y⟩ := by
    apply QuadraticAlgebra.ext <;> simp [hx,hy]
  have hz : (p : Q (R2 p))^2 = 0 := by
    simpa only [map_pow,map_natCast,map_zero] using
      congrArg (algebraMap (R2 p) (Q (R2 p))) (SignedColumn.pp p)
  rw [he, mul_pow, hz, zero_mul]
section Reflection
variable {R : Type} [CommRing R]

private lemma vand {n j : ℕ} (hj : j ≤ n) :
    (∑ i ∈ range (n+1), (n.choose i:R)^2*i.choose j) =
      (n.choose j:R)*(2*n-j).choose n := by
  rw [show 2*n-j=n+(n-j) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin := mem_range.mp hi
  rcases le_or_gt j i with h | h
  · have hc := congrArg (fun z : ℕ => (z:R)) (Nat.choose_mul (n:=n) h)
    push_cast at hc
    rw [show n-i=n-j-(i-j) by omega, Nat.choose_symm (show i-j≤n-j by omega)]
    linear_combination (n.choose i:R)*hc
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n-j<n-i by omega)]

private lemma reflectD {n : ℕ}
    (hc : ∀ j ≤ n, ((2*n-j).choose n:R) = (-1:R)^(n-j) * n.choose j) (x : R) :
    D n (1-x) = (-1:R)^n * D n x := by
  have expn : ∀ i ∈ range (n+1), (1-x)^i =
      ∑ j ∈ range (n+1), (i.choose j:R)*(-x)^j := by
    intro i hi
    rw [sub_eq_neg_add, add_pow]
    simp only [one_pow, mul_one]
    refine Eq.trans ?_ (sum_subset (range_mono (show i+1 ≤ n+1 from mem_range.mp hi)) ?_)
    · exact sum_congr rfl (fun _ _ => mul_comm _ _)
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (show i<j by simp at hj; omega)]
  unfold D
  calc
    _ = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        (n.choose i:R)^2*i.choose j*(-x)^j := by
      refine sum_congr rfl fun i hi => ?_
      rw [expn i hi, mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [← sum_mul, vand hjn, hc _ hjn, ← neg_one_mul x, mul_pow]
      have e : (-1:R)^(n-j)*(-1:R)^j = (-1:R)^n := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [← e]
      ring
end Reflection
private lemma binPlus {p n : ℕ} (hp : p.Prime) (he : p=2*n+1)
    (j : ℕ) (hj : j ≤ n) :
    ((n+j).choose j:Q (ZMod p)) = (-1:Q (ZMod p))^j * n.choose j := by
  let _ : Fact p.Prime := ⟨hp⟩
  suffices ((n+j).choose j:ZMod p) = (-1:ZMod p)^j * n.choose j by
    simpa only [map_natCast, map_mul, map_pow, map_neg, map_one] using
      congrArg (algebraMap (ZMod p) (Q (ZMod p))) this
  have hz : 2*(n:ZMod p)+1=0 := by
    have hz := ZMod.natCast_self p
    conv_lhs at hz => arg 1; rw [he]
    push_cast at hz
    exact hz
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : ((j+1:ℕ):ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => (show j+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
    apply mul_right_cancel₀ hn
    have hh := congrArg (fun x : ℕ => (x:ZMod p)) (Nat.add_one_mul_choose_eq (n+j) j)
    push_cast at hh
    rw [← Nat.add_assoc n j 1, pow_succ]
    push_cast
    rw [← hh, ih (by omega)]
    linear_combination (-1:ZMod p)^j * (n.choose j:ZMod p) * hz +
      (-1:ZMod p)^j * hsCol (R:=ZMod p) n j

private lemma Lmod {p n : ℕ} (hp : p.Prime) (he : p=2*n+1) (x : Q (ZMod p)) :
    L n (-x) = D n x := by
  unfold L D
  refine sum_congr rfl fun j hj => ?_
  unfold A
  push_cast
  rw [binPlus hp he j (Nat.le_of_lt_succ (mem_range.mp hj)), ← neg_one_mul x, mul_pow]
  have hs : ((-1:Q (ZMod p))^j)^2=1 := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    simp
  linear_combination (n.choose j:Q (ZMod p))^2 * x^j * hs
private lemma aSquare {p n : ℕ} (hp : p.Prime) (he : p=2*n+1)
    (k : ℕ) (hk : k ≤ n) :
    (-16:R2 p)^k * (A n k:R2 p) = (k.centralBinom:R2 p)^2 := by
  have hz : (2*(n:R2 p)+1)^2 = 0 := by
    have hh : (p:R2 p) = 2*(n:R2 p)+1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
        congrArg (fun i : ℕ => (i:R2 p)) he
    rw [← hh, pp]
  induction k with
  | zero => simp [A, Nat.centralBinom]
  | succ k ih =>
    have hu := (SignedColumn.unit hp (n:=k+1) (by omega) (by omega)).pow 2
    push_cast at hu
    apply hu.mul_right_inj.mp
    have hs := congrArg (fun z : ℤ => (z:R2 p)) (astep n k)
    push_cast at hs
    have h : (-16:R2 p) * ((n:R2 p)*(n+1)-k*(k+1)) = (2*(2*(k:R2 p)+1))^2 := by
      linear_combination -4 * hz
    rw [pow_succ (-16:R2 p), mul_left_comm, hs, ← mul_pow, hsCentral]
    rw [mul_assoc ((-16:R2 p)^k), ← mul_assoc (-16:R2 p), h, mul_pow (2*(2*(k:R2 p)+1)) (k.centralBinom:R2 p), ← ih (by omega)]
    ring
section Hasse
open Polynomial
variable {R : Type} [CommRing R]

private noncomputable def H (n : ℕ) (a b : R) : R :=
  ((C b + X * (X + C a)) ^ n).coeff n

private lemma hfactor (n : ℕ) (u v : R) :
    H n (u+v) (u*v) = ∑ j ∈ range (n+1), (n.choose j : R)^2 * u^j * v^(n-j) := by
  have hf : C (u*v) + X * (X + C (u+v)) = (X + C v) * (X + C u) := by
    rw [map_mul, map_add]
    ring
  rw [H, hf, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl ?_
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [coeff_X_add_C_pow, Nat.sub_sub_self hjn, Nat.choose_symm hjn]
  ring

private lemma hexpand (n : ℕ) (b : R) (Y : R[X]) :
    ((C b + Y)^n).coeff n =
      ∑ k ∈ range (n+1), b^k * (Y^(n-k)).coeff n * n.choose k := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_natCast, ← C_pow, coeff_C_mul]

private lemma htransform (n : ℕ)
    (hcomp : ∀ j ≤ n, ((2*n-j).choose n : R) = (-1:R)^(n-j) * n.choose j)
    (hhalf : ∀ k ≤ n, (n.choose k : R)*(-4)^k = k.centralBinom) (a b : R) :
    H n a b = H n (-2*a) (a^2-4*b) := by
  have ht : C (a^2-4*b) + X * (X + C (-2*a)) = C (-4*b) + (X + C (-a))^2 := by
    simp only [map_pow, map_sub, map_neg, map_mul, map_ofNat]
    ring
  rw [H, H, ht, hexpand, hexpand]
  refine sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [mul_pow X, coeff_X_pow_mul', ite_eq_left (Nat.sub_le n k), Nat.sub_sub_self hkn,
      coeff_X_add_C_pow, ← pow_mul (X + C (-a)), coeff_X_add_C_pow]
  by_cases he : 2*k ≤ n
  · rw [show n-k-k=n-2*k by omega, show 2*(n-k)-n=n-2*k by omega,
        show 2*(n-k)=2*n-2*k by omega, hcomp _ he, mul_pow (-4:R) b,
        show -a = (-1:R)*a by ring, mul_pow (-1:R) a]
    have hc := congrArg (fun x : ℕ => (x:R))
      (Nat.choose_mul (n:=n) (s:=k) (k:=2*k) (by omega))
    rw [show 2*k-k=k by omega, ← Nat.centralBinom_eq_two_mul_choose] at hc
    push_cast at hc
    have hs : ((-1:R)^(n-2*k))^2 = 1 := by
      rw [← pow_mul, mul_comm (n-2*k) 2, pow_mul]
      simp
    calc
      _ = b^k * a^(n-2*k) * ((n.choose (2*k):R)*k.centralBinom) := by rw [hc]; ring
      _ = b^k * a^(n-2*k) * ((n.choose (2*k):R)*((n.choose k:R)*(-4)^k)) *
          ((-1:R)^(n-2*k))^2 := by rw [hhalf k hkn, hs, mul_one]
      _ = _ := by ring
  · rw [Nat.choose_eq_zero_of_lt (show n-k<k by omega),
        Nat.choose_eq_zero_of_lt (show 2*(n-k)<n by omega)]
    simp

end Hasse
private lemma hscale {R : Type} [CommRing R] (n : ℕ) (r x : R) :
    H n (r*(1+x)) (r^2*x) = r^n * D n x := by
  rw [show r*(1+x)=r*x+r by ring, show r^2*x=r*x*r by ring, hfactor, D, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hr : r^j*r^(n-j)=r^n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [mul_pow, ← hr]
  ring

private lemma relation {p n : ℕ} (hp : p.Prime) (he : p=2*n+1) :
    D n (t (ZMod p)) = (w (ZMod p)^2)^n * D n (t (ZMod p)) := by
  let x := t (ZMod p)
  let r := 2 - w (ZMod p)
  have hc : ∀ j ≤ n, ((2*n-j).choose n:Q (ZMod p)) =
      (-1:Q (ZMod p))^(n-j) * n.choose j := by
    intro j hj
    rw [show 2*n-j=n+(n-j) by omega, Nat.choose_symm_add, binPlus hp he _ (Nat.sub_le _ _),
      Nat.choose_symm hj]
  have hh : ∀ k ≤ n, (n.choose k:Q (ZMod p)) * (-4)^k = k.centralBinom := by
    intro k hk
    have e := halfBinom hp (by omega) k (by omega)
    rw [show p/2=n by omega, mul_comm] at e
    simpa only [map_natCast, map_pow, map_mul, map_neg, map_ofNat] using
      congrArg (algebraMap (ZMod p) (Q (ZMod p))) e.symm
  have eq1 : -2*(1+x) = r*(1+(1-x)) := by
    dsimp [x, r, t]
    linear_combination -3 * ww (ZMod p)
  have eq2 : (1+x)^2-4*x = r^2*(1-x) := by
    dsimp [x, r, t]
    linear_combination (3*w (ZMod p)-2) * ww (ZMod p)
  have hr : r * (-1) = w (ZMod p)^2 := by rw [ww]; unfold r; ring
  have h := hscale n (1:Q (ZMod p)) x
  simp only [one_mul, one_pow] at h
  rw [htransform n hc hh, eq1, eq2, hscale, reflectD hc, ← mul_assoc, ← mul_pow, hr] at h
  exact h.symm
private lemma vanish {p n : ℕ} (hp : p.Prime) (he : p=2*n+1) (h3 : p ≠ 3)
    (hnr : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    D n (t (ZMod p)) = 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  change legendreSym 7 p = -1 at hnr
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (Q (ZMod p)) p :=
    charP_of_injective_algebraMap (R := ZMod p) QuadraticAlgebra.algebraMap_injective p
  let z := D n (t (ZMod p))
  let u := w (ZMod p)
  let q := 6*u-3
  have hh := seven hp (by omega) h3
  rw [hnr, show p/2=n by omega] at hh
  push_cast at hh
  have hn : (q^2)^n = -1 := by
    have hq : q^2 = -63 := by
      dsimp [q,u]
      linear_combination 36 * ww (ZMod p)
    rw [hq]
    simpa only [map_pow, map_neg, map_ofNat, map_one] using
      congrArg (algebraMap (ZMod p) (Q (ZMod p))) hh
  have hz : u^p * z = u * z := by
    have hu : z = (u^2)^n*z := relation hp he
    rw [congrArg (fun i : ℕ => u^i) he, pow_succ', pow_mul, mul_assoc, ← hu]
  have hqz : q^p * z = q * z := by
    dsimp [q]
    rw [← frobenius_def, map_sub, map_mul, map_ofNat, map_ofNat, frobenius_def,
      sub_mul, mul_assoc, hz, ← mul_assoc, ← sub_mul]
  have hqp : q^p = -q := by rw [congrArg (fun i : ℕ => q^i) he, pow_succ, pow_mul, hn, neg_one_mul]
  rw [hqp, neg_mul] at hqz
  have hu : (2:ZMod p) ≠ 0 := by
    have h : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have := hp.two_le
      exact fun h => (show 2 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
    simpa using h
  have hv : IsUnit (2:Q (ZMod p)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hu).map (algebraMap (ZMod p) (Q (ZMod p)))
  have hq : q*z=0 := by
    apply hv.mul_right_inj.mp
    linear_combination -hqz
  have hnz : (q^2)^n * z = 0 := by
    have := hp.two_le
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [hm,pow_succ,mul_assoc, sq q, mul_assoc, hq, mul_zero, mul_zero]
  rw [hn, neg_one_mul, neg_eq_zero] at hnz
  exact hnz
private lemma sumLift {p n : ℕ} (hp : p.Prime) (he : p=2*n+1) (h3 : p ≠ 3)
    (hnr : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    (∑ k ∈ range (n+1), (k.centralBinom : R2 p)^3) = 0 := by
  let f := algebraMap (R2 p) (Q (R2 p))
  have ht : -t (R2 p)*(1 + -t (R2 p)) = -16 := by
    unfold t
    linear_combination 9 * ww (R2 p)
  have hv : red p (L n (-t (R2 p))) = 0 := by
    rw [show red p (L n (-t (R2 p))) = L n (-t (ZMod p)) by
        simp only [L, t, map_sum, map_mul, map_intCast, map_pow, map_neg, map_sub,
          map_ofNat, map_one, red_w], Lmod hp he, vanish hp he h3 hnr]
  have hz := red_sq hp _ hv
  rw [lsq, ht] at hz
  apply (show Function.Injective f from QuadraticAlgebra.algebraMap_injective)
  rw [map_zero, map_sum, ← hz]
  refine sum_congr rfl fun k hk => ?_
  have ha := congrArg f (aSquare hp he k (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [map_pow, map_mul, map_neg, map_ofNat, map_intCast, map_natCast] at ha ⊢
  linear_combination -(k.centralBinom:Q (R2 p)) * ha
private lemma reduceC {p n : ℕ} (hp : p.Prime) (ho : p = 2*n+1) :
    ((∑ k ∈ range p, (-1:ℤ)^k * SignedColumn.a k : ℤ) : R2 p) =
      ∑ k ∈ range (n+1), (k.centralBinom : R2 p)^3 := by
  rw [Int.cast_sum]
  calc
    _ = ∑ i ∈ range p, ∑ k ∈ range (n+1),
        ((k.centralBinom : R2 p)^2 * (-16 : R2 p)^k) * B p (2*k) i := by
      apply sum_congr rfl
      intro i hi
      have hip := mem_range.mp hi
      rw [split_a hip]
      push_cast
      rw [mul_sum]
      symm
      refine Eq.trans ?_ (sum_subset (range_mono (show n+1 ≤ p by omega)) ?_)
      · apply sum_congr rfl
        intro k _
        unfold B
        ring
      · intro k _ hk
        have := mt mem_range.mpr hk
        rw [Nat.choose_eq_zero_of_lt (by omega : i < 2*k)]
        simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      have := mem_range.mp hk
      rw [← mul_sum, mul_assoc]
      change (k.centralBinom : R2 p)^2 * ((-16 : R2 p)^k * S p (2*k)) = _
      rw [(evenST hp (by omega) k (by omega)).1]
      ring
private lemma finish {p : ℕ} (hp : p.Prime) (_h7 : p ≠ 7)
    (hnr : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    (∑ k ∈ range p, (-1:ℤ)^k * SignedColumn.a k) ≡ 0 [ZMOD (p:ℤ)^2] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  change legendreSym 7 p = -1 at hnr
  by_cases h2 : p = 2
  · subst p
    have he : legendreSym 7 (↑(2:ℕ)) = 1 :=
      (legendreSym.eq_one_iff' 7 (by decide : ((2:ℕ) : ZMod 7) ≠ 0)).mpr
        ⟨3,by decide⟩
    rw [he] at hnr
    contradiction
  have hh := Nat.two_mul_odd_div_two (hp.eq_two_or_odd.resolve_left h2)
  have := hp.pos
  have he : p = 2*(p/2)+1 := by omega
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff, reduceC hp he, Int.cast_zero]
  by_cases h3 : p = 3
  · subst p
    decide
  exact sumLift hp he h3 hnr
end SevenInert

theorem Conjectures.Oeis.A179537Goal2 : (by
  classical
  exact
    let a (n : ℕ) : ℤ :=
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 * (-16 : ℤ) ^ k
    ∀ p : ℕ, p.Prime → p ≠ 7 →
      letI : Fact (Nat.Prime 7) := ⟨by decide⟩
      legendreSym 7 p = -1 → (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (p : ℤ) ^ 2]) := by
  intro a p hp h7 hnr
  exact SevenInert.finish hp h7 hnr
