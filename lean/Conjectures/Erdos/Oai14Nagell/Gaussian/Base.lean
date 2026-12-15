import Conjectures.Erdos.Oai14Nagell.FifthEnds
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

namespace NagellBinom

private def Dominates (r b : ℤ) : Prop :=
  ∃ t u : ℤ, Odd t ∧ t * b = 2 * u * r

private lemma nat_odd {t : ℕ} (h : Odd t) : Odd (t : ℤ) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, by push_cast; ring⟩

private lemma dom_sum {r : ℤ} (S : Finset ℕ) (f : ℕ → ℤ)
    (h : ∀ i ∈ S, Dominates r (f i)) : Dominates r (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨1, 0, odd_one, by ring⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨t,u,to',e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨v,w,vo',d⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨t*v,v*u+t*w,to'.mul vo',by linear_combination v * e + t * d⟩

private lemma nonzero {r c : ℤ} {j q : ℕ} (le : j ≤ q) (hr : r ≠ 0) (ho : Odd c)
    (f : ℕ → ℤ) (he : f j = r * c)
    (ht : ∀ i, j < i → Dominates r (f i)) : (∑ i ∈ Finset.Icc j q, f i) ≠ 0 := by
  rw [← Finset.insert_left_Ioc le, Finset.sum_insert (by simp), he]
  obtain ⟨t,u,to',e⟩ := dom_sum (r := r) (Finset.Ioc j q) f
    (fun i hi => ht i (Finset.mem_Ioc.mp hi).1)
  intro eq
  have h : t * c + 2 * u = 0 := by
    apply mul_right_cancel₀ hr
    linear_combination t * eq - e
  obtain ⟨k,hk⟩ := to'.mul ho
  omega

private lemma choose_lt {i : ℕ} (hi : 6 ≤ i) : i.choose 2 < 2 ^ (i-2) := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    have hle : i ≤ i.choose 2 := by
      rw [Nat.choose_two_right]
      have hl := Nat.mul_le_mul_left i (show 2 ≤ i-1 by omega)
      omega
    change (i+1).choose (1+1) < _
    rw [Nat.choose_succ_succ', Nat.choose_one_right, show (i+1)-2 = (i-2)+1 by omega, pow_succ]
    norm_num <;> omega

private lemma odd_factor {i : ℕ} (hi : 2 < i) :
    ∃ w : ℕ, Odd w ∧ 2 * i.choose 2 ∣ w * 2 ^ (i-2) := by
  by_cases h : 6 ≤ i
  · obtain ⟨k,m,hm,eq⟩ :=
      Nat.exists_eq_two_pow_mul_odd (Nat.choose_pos (show 2 ≤ i by omega)).ne'
    have ml : 1 ≤ m := by obtain ⟨n,hn⟩ := hm; omega
    have kl : k < i - 2 := by
      by_contra! bad
      have lo := Nat.pow_le_pow_right (by decide : 0 < 2) bad
      have hi' := choose_lt h
      have more := Nat.mul_le_mul_left (2^k) ml
      omega
    refine ⟨m,hm,?_⟩
    obtain ⟨d,hd⟩ := pow_dvd_pow (2:ℕ) (show k+1 ≤ i-2 by omega)
    exact ⟨d,by rw [eq,hd,pow_succ]; ring⟩
  · have : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨5, by decide⟩

theorem first {q : ℕ} {a : ℤ} (hq : Odd q) (ha : Even a) (ne : a ≠ 0)
    (c : ℕ → ℤ) (lead : Odd (c 1)) :
    (∑ j ∈ Finset.Icc 1 q, (q.choose j : ℤ) * a^j * c j) ≠ 0 := by
  have pos : 1 ≤ q := by obtain ⟨u,hu⟩ := hq; omega
  have nq : (q:ℤ) ≠ 0 := by omega
  refine nonzero pos (mul_ne_zero nq ne) lead _ (by simp) ?_
  intro i hi
  obtain ⟨b,hb⟩ := even_iff_two_dvd.mp ha
  refine ⟨q, (q.choose i:ℤ) * b * a^(i-2) * c i, nat_odd hq, ?_⟩
  rw [show a^i = a^2*a^(i-2) by rw [← pow_add, Nat.add_sub_of_le hi], hb]
  ring

theorem second {q : ℕ} {a : ℤ} (hq : 2 ≤ q) (ha : Even a) (ne : a ≠ 0)
    (c : ℕ → ℤ) (lead : Odd (c 2)) :
    (∑ j ∈ Finset.Icc 2 q, (q.choose j : ℤ) * a^j * c j) ≠ 0 := by
  have nc : (q.choose 2:ℤ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  refine nonzero hq (mul_ne_zero nc (pow_ne_zero 2 ne)) lead _ rfl ?_
  intro i hi
  obtain ⟨b,hb⟩ := even_iff_two_dvd.mp ha
  obtain ⟨w,hw,d,hd⟩ := odd_factor hi
  have hd' : (w:ℤ) * 2 ^ (i-2) = 2 * (i.choose 2:ℤ) * d := by exact_mod_cast hd
  have he : (q.choose i:ℤ) * i.choose 2 = (q.choose 2:ℤ) * (q-2).choose (i-2) := by
    exact_mod_cast Nat.choose_mul (n := q) (show 2 ≤ i by omega)
  refine ⟨w, (d:ℤ) * (q-2).choose (i-2) * b^(i-2) * c i,nat_odd hw,?_⟩
  have hs : (w:ℤ) * a^(i-2) = 2 * (i.choose 2:ℤ) * d * b^(i-2) := by
    rw [hb, mul_pow, ← mul_assoc, hd']
  rw [show a^i = a^2*a^(i-2) by rw [← pow_add, Nat.add_sub_of_le (show 2 ≤ i by omega)]]
  linear_combination (q.choose i:ℤ) * a^2 * c i * hs + 2 * d * b^(i-2) * a^2 * c i * he

end NagellBinom

namespace NagellGaussian

def i : GaussianInt := ⟨0,1⟩

@[simp] lemma i_re : i.re = 0 := rfl
@[simp] lemma i_im : i.im = 1 := rfl
@[simp] lemma i_star : star i = -i := by decide
@[simp] lemma i_sq : i^2 = -1 := by decide
@[simp] lemma i_four : i^4 = 1 := by decide

lemma unit_four (u : GaussianInt) (h : IsUnit u) : u^4 = 1 := by
  have eq := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) u).mpr h
  obtain ⟨a,b⟩ := u
  change a*a - -1*b*b = 1 at eq
  have la : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha : a ≤ 1 := by nlinarith [sq_nonneg b]
  have lb : -1 ≤ b := by nlinarith [sq_nonneg a]
  have hb : b ≤ 1 := by nlinarith [sq_nonneg a]
  interval_cases a <;> interval_cases b <;> first | decide | omega

lemma absorb {a b c : GaussianInt} {p : ℕ} (hp : Odd p) (cop : IsCoprime a b)
    (eq : a*b = c^p) : ∃ z : GaussianInt, z^p = a := by
  obtain ⟨z,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' cop eq
  refine ⟨z*(u:GaussianInt)^p,?_⟩
  rw [mul_pow, ← pow_mul]
  obtain ⟨k, rfl⟩ := hp
  rwa [show (2*k+1)*(2*k+1) = 4*(k^2+k)+1 by ring,
    pow_succ (u:GaussianInt) (4*(k^2+k)), pow_mul (u:GaussianInt) 4 (k^2+k),
    unit_four _ u.isUnit, one_pow, one_mul]

lemma component {p : ℕ} (hp : Odd p) {x y t : ℤ} {u z w : GaussianInt}
    (hu : u=1 ∨ u=1+i) (hm : u*z = (x:GaussianInt)+i) (odd : z*star z = 2*(t:GaussianInt)+1)
    (hw : w=1 ∨ w=(x:GaussianInt)^4+1)
    (eq : ((x:GaussianInt)^2+1)*((x:GaussianInt)+1)*w = (y:GaussianInt)^p) : ∃ a : GaussianInt, u*a^p = (x:GaussianInt)+i := by
  have hc (q : GaussianInt) (a b : GaussianInt) (e : a*z + b*q = 2) : IsCoprime z q := by
    refine ⟨star z - (t:GaussianInt)*a, -(t:GaussianInt)*b,?_⟩
    linear_combination odd - (t:GaussianInt)*e
  have hmc : star u * star z = (x:GaussianInt)-i := by
    have hs := congrArg star hm
    simpa [mul_comm, sub_eq_add_neg] using hs
  have hz : IsCoprime z (star z) := by
    apply hc _ (-i*u) (i*star u)
    linear_combination -i*hm + i*hmc - 2*i_sq
  have hn : u * star u * star z * z = (x:GaussianInt)^2 + 1 := by
    calc
      _ = u*z * (star u * star z) := by ring
      _ = _ := by rw [hm, hmc]; linear_combination -i_sq
  have h0 : IsCoprime z (u*star u) := by
    rcases hu with rfl|rfl
    · apply hc _ 0 2
      simp
    · apply hc _ 0 1
      rw [zero_mul, zero_add, one_mul]
      decide
  have h1 : IsCoprime z ((x:GaussianInt)+1) := by
    apply hc _ (u * star u * star z) (1-(x:GaussianInt))
    linear_combination hn
  have h2 : IsCoprime z w := by
    rcases hw with rfl|rfl
    · apply hc _ 0 2
      ring
    · apply hc _ ((u * star u * star z)*(1-(x:GaussianInt)^2)) 1
      linear_combination (1-(x:GaussianInt)^2)*hn
  have cop := ((hz.mul_right h0).mul_right h1).mul_right h2
  obtain ⟨a,ha⟩ := absorb (c:=(y:GaussianInt)) hp cop (by
    rw [← eq]
    linear_combination ((x:GaussianInt)+1)*w*hn)
  exact ⟨a,by rw [ha,hm]⟩

theorem extract {x y : ℤ} {p : ℕ} (hp : Odd p) {w : GaussianInt} (hw : w=1 ∨ w=(x:GaussianInt)^4+1)
    (eq : ((x:GaussianInt)^2+1)*((x:GaussianInt)+1)*w = (y:GaussianInt)^p) :
    (∃ a : GaussianInt, a^p = (x:GaussianInt)+i ∧ Even x) ∨ ∃ a : GaussianInt, (1+i)*a^p = (x:GaussianInt)+i := by
  rcases Int.even_or_odd x with he|ho
  · left
    obtain ⟨t, ht⟩ := he
    obtain ⟨a, ha⟩ := component hp (u:=1) (z:=(x:GaussianInt)+i) (t:=2*t^2)
      (.inl rfl) (one_mul _) (by
        rw [ht]
        simp only [star_add, star_intCast, i_star, Int.cast_mul, Int.cast_ofNat,
          Int.cast_pow, Int.cast_add]
        linear_combination -i_sq) hw eq
    rw [one_mul] at ha
    exact ⟨a, ha, t, ht⟩
  · right
    obtain ⟨t, ht⟩ := ho
    refine component hp (u:=1+i) (z:=(t:GaussianInt)+1-(t:GaussianInt)*i) (t:=t^2+t) (.inr rfl) ?_ ?_ hw eq
    · rw [ht]
      push_cast
      linear_combination -(t:GaussianInt)*i_sq
    · simp only [star_add, star_sub, star_mul, star_intCast, star_one, i_star,
        Int.cast_add, Int.cast_pow]
      linear_combination -(t:GaussianInt)^2*i_sq

end NagellGaussian
