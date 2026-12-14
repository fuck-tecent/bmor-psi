import Mathlib

namespace QuarticPoints

theorem dup (x y d : ℕ) (e : x^2 + 80*y^4 = d^4) :
    ∃ t : ℕ, t^2 + 80*(2*x*y*d)^4 = (d^4 + 80*y^4)^4 := by
  let a : ℤ := (d:ℤ)^8 - 480*(d:ℤ)^4*y^4 + 6400*(y:ℤ)^8
  refine ⟨a.natAbs, ?_⟩
  have E : (x:ℤ)^2 = (d:ℤ)^4 - 80*(y:ℤ)^4 := by
    apply eq_sub_of_add_eq
    exact_mod_cast e
  have h : ((a.natAbs:ℤ))^2 + 80*(2*(x:ℤ)*y*d)^4 = ((d:ℤ)^4+80*(y:ℤ)^4)^4 := by
    rw [Int.natCast_natAbs, sq_abs]
    have h4 : (x:ℤ)^4 = ((d:ℤ)^4 - 80*(y:ℤ)^4)^2 := by rw [← E]; ring
    simp only [mul_pow, h4]
    unfold a
    ring
  exact_mod_cast h

theorem points (i : ℕ) :
    ∃ x u d : ℕ, Odd x ∧ Odd u ∧ Odd d ∧ x^2 + 80*(2^i*u)^4 = d^4 := by
  induction i with
  | zero => exact ⟨1,1,3,by decide,by decide,by decide,by decide⟩
  | succ i ih =>
    obtain ⟨x,u,d,hx,hu,hd,e⟩ := ih
    obtain ⟨t,ht⟩ := dup _ _ _ e
    have H : Odd (d^4+80*(2^i*u)^4) :=
      (show Odd (d^4) from hd.pow).add_even ((show Even (80:ℕ) by decide).mul_right _)
    have T : Odd t := by
      have E : Even (80*(2*x*(2^i*u)*d)^4) := (show Even (80:ℕ) by decide).mul_right _
      have J : Odd ((d^4+80*(2^i*u)^4)^4) := H.pow
      rw [← ht] at J
      by_contra hn
      have hh := ((Nat.not_odd_iff_even.mp hn).pow_of_ne_zero (show 2 ≠ 0 by decide)).add E
      exact Nat.not_odd_iff_even.mpr hh J
    refine ⟨t,x*u*d,_,T,(hx.mul hu).mul hd,H,?_⟩
    rw [show 2^(i+1)*(x*u*d)=2*x*(2^i*u)*d by ring]
    exact ht
end QuarticPoints

namespace QuarticPoints

theorem positive {n : ℕ} (h : Odd n) : 0 < n := by
  obtain ⟨k,hk⟩ := h
  omega

theorem grow {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : 1 < a*b := by
  exact hb.trans_le (Nat.le_mul_of_pos_left b ha)

theorem clearDen (N : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ i : Fin (N+1), ∃ x u : ℕ, 1 < x ∧ 1 < u ∧ Odd x ∧ Odd u ∧
      x^2 + 80*(2^i.val*u)^4 = H^4 := by
  choose x u d hd using (fun i : Fin (N+1) => points i.val)
  let L := ∏ i, d i
  have hL : Odd L := Nat.coprime_two_right.mp
    (Nat.coprime_prod_left_iff.mpr (fun i _ => (hd i).2.2.1.coprime_two_right))
  refine ⟨3*L, Nat.mul_pos (by decide) (positive hL), fun i => ?_⟩
  obtain ⟨hx,hu,_,e⟩ := hd i
  have dvd : d i ∣ L := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  obtain ⟨q,hq⟩ := dvd
  have oddq : Odd q := (Nat.odd_mul.mp (hq ▸ hL : Odd (d i * q))).2
  have big : 1 < 3*q := by have := positive oddq; omega
  have odd : Odd (3*q) := (show Odd (3:ℕ) by decide).mul oddq
  refine ⟨x i*(3*q)^2,u i*(3*q),grow (positive hx) (one_lt_pow₀ big (by decide)),
    grow (positive hu) big,hx.mul odd.pow,hu.mul odd,?_⟩
  rw [hq]
  calc
    _ = ((x i)^2+80*(2^i.val*u i)^4)*(3*q)^4 := by ring
    _ = _ := by rw [e]; ring
end QuarticPoints

namespace QuarticPoints

theorem order_le {i j u v : ℕ} (hu : Odd u) (e : 2^i*u = 2^j*v) : j ≤ i := by
  by_contra! h
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from h)
  rw [hl, pow_add, pow_succ, mul_assoc, mul_assoc] at e
  have E := Nat.eq_of_mul_eq_mul_left (show 0 < 2^i by positivity) e
  rw [E] at hu
  exact Nat.not_odd_iff_even.mpr (even_two_mul _) hu

theorem separate {i j u v b : ℕ} (hb : 0 < b) (hu : Odd u) (hv : Odd v)
    (e : b*(2^i*u)^4 = b*(2^j*v)^4) : i = j := by
  have h := Nat.pow_left_injective (show 4 ≠ 0 by decide) (Nat.eq_of_mul_eq_mul_left hb e)
  exact le_antisymm (order_le hv h.symm) (order_le hu h)
end QuarticPoints

theorem Conjectures.Goldbach.Ogp16Exception2by4 : (by
  classical
  exact
    ∀ k N : ℕ, 5 ≤ k → ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ (N : ENat) < Set.encard {u : ℕ × ℕ × ℕ | u.1+u.2.1=u.2.2 ∧ ∃ x y z : ℕ, 1 < x ∧ 1 < y ∧ 1 < z ∧ u = (a*x^2,b*y^4,c*z^k) ∧ Nat.gcd (Nat.gcd x y) z = 1}) := by
  intro k N _
  obtain ⟨H,hH,h⟩ := QuarticPoints.clearDen N
  choose x u hu using h
  let y (i : Fin (N+1)) := 2^i.val * u i
  refine ⟨2^k, 2^k*80, H^4, by positivity, by positivity, by positivity, ?_⟩
  have hN : (N : ENat) < ((N+1:ℕ) : ENat) := by exact_mod_cast Nat.lt_succ_self N
  refine hN.trans_le ((Set.le_encard_iff_exists_fin_injective _ _).mpr ?_)
  refine ⟨fun i => (2^k*x i^2, 2^k*80*y i^4, H^4*2^k), ?_, ?_⟩
  · intro i
    obtain ⟨hx,hy,hodd,_,eq⟩ := hu i
    refine ⟨?_,x i,y i,2,hx,QuarticPoints.grow (by positivity) hy,by decide,rfl,?_⟩
    · change 2^k*x i^2 + 2^k*80*(2^i.val*u i)^4 = H^4*2^k
      rw [← eq]
      ring
    · exact (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left (x i) (y i)) hodd.coprime_two_right).gcd_eq_one
  · intro i j e
    apply Fin.ext
    apply QuarticPoints.separate (b := 2^k*80) (by positivity)
      (hu i).2.2.2.1 (hu j).2.2.2.1
    exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) e
