import Mathlib

namespace MixedCubes
theorem turn₁ (x y d : ℕ) (h : x^3 = y^3+d) :
    (x*(x^3+2*y^3))^3 = (y*(2*x^3+y^3))^3+(x^3+y^3)*d^3 := by
  rw [mul_pow,mul_pow y,h]
  ring

theorem turn₂ (u v e : ℕ) (h : u^3 = 2*v^3 + e) :
    (u*e)^3+(v*(3*v^3+2*e))^3=(v^3+e)*(u^3+v^3)^3 := by
  rw [mul_pow,mul_pow v,h]
  ring

theorem step (x y r : ℕ) (hy : 0 < y) (hr : 0 < r) (h : 8*r*y ≤ x) :
    ∃ a b f : ℕ, 0 < f ∧ y*f < b ∧ r*b ≤ a ∧ a^3+b^3=(x^3+y^3)*f^3 := by
  have ry : y ≤ r*y := Nat.le_mul_of_pos_left y hr
  have hxy : y < x := by rw [mul_assoc] at h; omega
  have hx : 0 < x := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left hxy.le 3)
  have dp : 0 < d := by have := Nat.pow_lt_pow_left hxy (show 3 ≠ 0 by decide); omega
  let u := x*(x^3+2*y^3)
  let v := y*(2*x^3+y^3)
  have vp : 0 < v := by unfold v; positivity
  have u4 : 4*r*v ≤ u := by
    calc
      _ = 4*r*y*(2*x^3+y^3) := by unfold v; ring
      _ ≤ 4*r*y*(2*(x^3+2*y^3)) := Nat.mul_le_mul_left _ (by omega)
      _ = 8*r*y*(x^3+2*y^3) := by ring
      _ ≤ u := Nat.mul_le_mul_right _ h
  have vu : 4*v ≤ u := (Nat.mul_le_mul_right v (show 4 ≤ 4*r by omega)).trans u4
  have pow := Nat.pow_le_pow_left vu 3
  rw [mul_pow] at pow
  have v3 : 0 < v^3 := by positivity
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show 2*v^3 ≤ u^3 by omega)
  have eq : u^3 = v^3 + (x^3+y^3)*d^3 := turn₁ x y d hd
  have ep : 0 < e := by omega
  refine ⟨u*e,v*(3*v^3+2*e),d*(u^3+v^3),by positivity,?_,?_,?_⟩
  · have vd : y*d < v := Nat.mul_lt_mul_of_pos_left (by omega : d < 2*x^3+y^3) hy
    rw [← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right vd (show 0 < u^3+v^3 by positivity)).trans_le
      (Nat.mul_le_mul_left v (by omega))
  · calc
      _ ≤ r*(v*(4*e)) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left v (by omega))
      _ = (4*r*v)*e := by ring
      _ ≤ _ := Nat.mul_le_mul_right e u4
  · rw [turn₂ u v e he, show v^3+e=(x^3+y^3)*d^3 by omega,mul_pow d,mul_assoc]
end MixedCubes

namespace MixedCubes

theorem families (n x y : ℕ) (hy : 1 < y) (h : 8^(n+1)*y ≤ x) :
    ∃ (L : ℕ) (u v : Fin (n+1) → ℕ), 0 < L ∧ Function.Injective v ∧
      ∀ i, 2*v i ≤ u i ∧ y*L ≤ v i ∧ u i^3 + v i^3 = (x^3+y^3)*L^3 := by
  induction n generalizing x y with
  | zero =>
    change 8*y ≤ x at h
    exact ⟨1,fun _ => x,fun _ => y,by decide,by intro i j _; omega,
      fun _ => ⟨show 2*y ≤ x by omega,by simp,by simp⟩⟩
  | succ n ih =>
    rw [pow_succ' 8 (n+1),mul_assoc] at h
    obtain ⟨a,b,f,hf,lt,ab,eq⟩ := step x y (8^(n+1)) (by omega) (by positivity)
      (by rw [mul_assoc]; exact h)
    have yb : y < b := (Nat.le_mul_of_pos_right y hf).trans_lt lt
    obtain ⟨L,u,v,hL,inj,mem⟩ := ih a b (by omega) ab
    have low (i : Fin (n+1)) : y*(f*L) < v i := by
      rw [← mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_right lt hL).trans_le (mem i).2.1
    refine ⟨f*L,Fin.cons (x*(f*L)) u,Fin.cons (y*(f*L)) v,by positivity,
      Fin.cons_injective_of_injective ?_ inj,?_⟩
    · rintro ⟨i,hi⟩
      exact (low i).ne hi.symm
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        have hxy : 2*y ≤ x := by
          have hr : 0 < 8^(n+1) := by positivity
          have le : y ≤ 8^(n+1)*y := Nat.le_mul_of_pos_left y hr
          omega
        refine ⟨?_,le_rfl,by ring⟩
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hxy
      | succ i =>
        simp only [Fin.cons_succ]
        refine ⟨(mem i).1,(low i).le,?_⟩
        rw [(mem i).2.2,eq,mul_pow, mul_assoc]
end MixedCubes

namespace MixedCubes

theorem large_prime {n : ℕ} (u : Fin n → ℕ) (hu : ∀ i, 1 < u i) :
    ∃ z : ℕ, 1 < z ∧ ∀ i, Nat.Coprime (u i) z := by
  obtain ⟨z,hz,hp⟩ := Nat.exists_infinite_primes ((∑ i, u i)+1)
  refine ⟨z,hp.one_lt,fun i => (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
  intro h
  have h1 := Nat.le_of_dvd ((show 0 < 1 by decide).trans (hu i)) h
  have h2 : u i ≤ ∑ j, u j := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)
  omega
end MixedCubes

namespace MixedCubes

theorem transform (u v C : ℕ) (hv : 1 < v) (hu : 2*v ≤ u) (h : u^3+v^3 = C) :
    ∃ x : ℕ, 1 < x ∧ 1 < u*v ∧ x+2*v^3=C ∧ x^2 + 4*(u*v)^3 = C^2 := by
  have H := Nat.pow_le_pow_left hu 3
  rw [mul_pow] at H
  have hv3 : 0 < v^3 := by positivity
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show v^3 ≤ u^3 by omega)
  refine ⟨x,by omega,hv.trans_le (Nat.le_mul_of_pos_left v (by omega)),by omega,?_⟩
  rw [← h,mul_pow,hx]
  ring

theorem rows (N : ℕ) :
    ∃ (C : ℕ) (x y : Fin (N+1) → ℕ), 0 < C ∧ Function.Injective x ∧
      ∀ i, 1 < x i ∧ 1 < y i ∧ (x i)^2+4*(y i)^3=C^2 := by
  obtain ⟨L,u,v,hL,inj,mem⟩ := families N (8^(N+1)*2) 2 (by decide) le_rfl
  let C := ((8^(N+1)*2)^3+2^3)*L^3
  have aux (i : Fin (N+1)) := transform (u i) (v i) C (by have := (mem i).2.1; omega)
    (mem i).1 (mem i).2.2
  choose x hx using aux
  refine ⟨C,x,fun i => u i*v i,by unfold C; positivity,?_,
    fun i => ⟨(hx i).1,(hx i).2.1,(hx i).2.2.2⟩⟩
  intro i j h
  have hi := (hx i).2.2.1
  have hj := (hx j).2.2.1
  exact inj (Nat.pow_left_injective (show 3 ≠ 0 by decide) (by omega : v i^3 = v j^3))
end MixedCubes

theorem Conjectures.Goldbach.Ogp16Exception2by3 : (by
  classical
  exact
    ∀ k N : ℕ, 7 ≤ k → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (N : ENat) < Set.encard {u : ℕ × ℕ × ℕ | u.1+u.2.1=u.2.2 ∧ ∃ x y z : ℕ, 1 < x ∧ 1 < y ∧ 1 < z ∧ u = (a*x^2,b*y^3,c*z^k) ∧ Nat.gcd (Nat.gcd x y) z = 1}) := by
  intro k N _
  obtain ⟨C,x,y,hC,inj,mem⟩ := MixedCubes.rows N
  obtain ⟨z,hz,cp⟩ := MixedCubes.large_prime x (fun i => (mem i).1)
  have hz0 : 0 < z := by omega
  refine ⟨z^k,z^k*4,C^2,by positivity,by positivity,by positivity,?_⟩
  have hN : (N : ENat) < ((N+1:ℕ) : ENat) := by exact_mod_cast Nat.lt_succ_self N
  refine hN.trans_le ((Set.le_encard_iff_exists_fin_injective _ _).mpr ?_)
  refine ⟨fun i => (z^k*x i^2,z^k*4*y i^3,C^2*z^k),?_,?_⟩
  · intro i
    obtain ⟨hx,hy,eq⟩ := mem i
    refine ⟨?_,x i,y i,z,hx,hy,hz,rfl,?_⟩
    · change z^k*x i^2 + z^k*4*y i^3 = C^2*z^k
      rw [← eq]; ring
    · exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _) (cp i)).gcd_eq_one
  · intro i j e
    have H : z^k*x i^2 = z^k*x j^2 := congrArg (fun t : ℕ × ℕ × ℕ => t.1) e
    exact inj (Nat.pow_left_injective (show 2 ≠ 0 by decide)
      (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < z^k) H))
