import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


namespace NilDet

def Q (a b c d x y : ℤ) := (a*x+b*y)*y - (c*x+d*y)*x

def primitive (a b c d : ℤ) := ∀ p : ℕ, p.Prime →
    ¬ ((p:ℤ) ∣ a*d-b*c ∧ (p:ℤ) ∣ a-d ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c)

theorem progression (m n : ℤ) (hn : n ≠ 0) (hc : IsCoprime m n) :
    ∃ t : ℤ, 0 < m+n*t ∧ (m+n*t).natAbs.Prime := by
  have h : IsCoprime m (n.natAbs:ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using hc
  obtain ⟨p,hp,pp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (Int.natAbs_ne_zero.mpr hn) h
  obtain ⟨t,ht⟩ := Int.natAbs_dvd.mp he.symm.dvd
  exact ⟨t,by rw [← ht,add_sub_cancel];omega,by simpa [← ht] using pp⟩

theorem localPoint (a b c d : ℤ) (h : primitive a b c d)
    (p : ℕ) (hp : p.Prime) (hd : (p:ℤ) ∣ a*d-b*c) :
    ∃ x y : ℕ, ¬ (p:ℤ) ∣ Q a b c d x y := by
  by_cases hb : (p:ℤ) ∣ b
  · by_cases hc : (p:ℤ) ∣ c
    · refine ⟨1,1,fun hq => h p hp ⟨hd,?_,hb,hc⟩⟩
      have e : a-d = Q a b c d 1 1 - b + c := by unfold Q;ring
      rw [e]
      push_cast at hq
      exact dvd_add (dvd_sub hq hb) hc
    exact ⟨1,0,by simpa [Q] using hc⟩
  exact ⟨0,1,by simpa [Q] using hb⟩

theorem regular (a b c d : ℤ) (h : primitive a b c d) (hd : a*d-b*c ≠ 0)
    (hn : a-d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x y : ℤ, Q a b c d x y ≠ 0 ∧ IsCoprime (a*d-b*c) (Q a b c d x y) := by
  let m := (a*d-b*c).natAbs
  have h0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have h1 (p) (hp : p ∈ m.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have h2 (p) (hp : p ∈ m.primeFactors) := localPoint a b c d h p (h1 p hp)
    (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hall (p) : ∃ x y : ℕ, p ∈ m.primeFactors → ¬(p:ℤ) ∣ Q a b c d x y := by
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨x,y,hxy⟩ := h2 p hp
      exact ⟨x,y,fun _ => hxy⟩
    exact ⟨0,0,fun h => False.elim (hp h)⟩
  choose x y hxy using hall
  have crt (f : ℕ → ℕ) : ∃ z : ℤ, ∀ p ∈ m.primeFactors, z ≡ (f p:ℤ) [ZMOD (p:ℤ)] := by
    obtain ⟨z,hz⟩ := Nat.chineseRemainderOfFinset f id m.primeFactors (fun i hi => (h1 i hi).ne_zero)
      (fun i hi j hj hne => (Nat.coprime_primes (h1 i hi) (h1 j hj)).mpr hne)
    exact ⟨z,fun i hi => Int.natCast_modEq_iff.mpr (hz i hi)⟩
  obtain ⟨u,hu⟩ := crt x
  obtain ⟨v,hv⟩ := crt y
  have hc : IsCoprime (a*d-b*c) (Q a b c d u v) := by
    rw [Int.isCoprime_iff_nat_coprime]
    refine Nat.coprime_of_dvd ?_
    intro p hp hp1 hp2
    have hi := Nat.mem_primeFactors.mpr ⟨hp,hp1,h0⟩
    have he : Q a b c d u v ≡ Q a b c d (x p) (y p) [ZMOD (p:ℤ)] := by
      have h3 := hu p hi
      have h4 := hv p hi
      exact (((h3.mul_left a).add (h4.mul_left b)).mul h4).sub
        (((h3.mul_left c).add (h4.mul_left d)).mul h3)
    exact hxy p hi (Int.modEq_zero_iff_dvd.mp (he.symm.trans
      (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hp2))))
  by_cases he : Q a b c d u v = 0
  · rw [he] at hc
    have hcop (z : ℤ) : IsCoprime (a*d-b*c) z := by
      obtain ⟨w,_,hw⟩ := hc
      exact ⟨w,0,by simpa using hw⟩
    by_cases hb : b=0
    · by_cases hc' : c=0
      · exact ⟨1,1,by simp [Q,hb,hc'];omega,hcop _⟩
      exact ⟨1,0,by simpa [Q] using hc',hcop _⟩
    exact ⟨0,1,by simpa [Q] using hb,hcop _⟩
  exact ⟨u,v,he,hc⟩

theorem direction (a b c d : ℤ) (hd : a*d-b*c = 0) :
    ∃ r s u v : ℤ, Q a b c d r s = 0 ∧ u*s-v*r = 1 := by
  by_cases hb : b=0
  · exact ⟨0,1,1,0,by simp [Q,hb]⟩
  let g : ℤ := b.gcd (-a)
  have hg : g ≠ 0 := by unfold g;exact_mod_cast (Int.gcd_pos_of_ne_zero_left (-a) hb).ne'
  obtain ⟨r,hr⟩ := Int.gcd_dvd_left b (-a)
  obtain ⟨s,hs⟩ := Int.gcd_dvd_right b (-a)
  change b = g*r at hr
  change -a = g*s at hs
  refine ⟨r,s,b.gcdB (-a),-(b.gcdA (-a)),?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [mul_zero]
    have he : g^2 * Q a b c d r s = Q a b c d (g*r) (g*s) := by unfold Q;ring
    rw [he,← hr,← hs]
    unfold Q
    linear_combination b * hd
  · have he := Int.gcd_eq_gcd_ab b (-a)
    change g = b * _ + -a * _ at he
    apply mul_left_cancel₀ hg
    calc
      _ = (g*r)*b.gcdA (-a) + (g*s)*b.gcdB (-a) := by ring
      _ = _ := by rw [← hr,← hs,← he,mul_one]

theorem singular (a b c d : ℤ) (h : primitive a b c d) (hd : a*d-b*c = 0) :
    ∃ x y t : ℤ, 0 < t * Q a b c d x y ∧ (t * Q a b c d x y).natAbs.Prime := by
  obtain ⟨r,s,u,v,hr,he⟩ := direction a b c d hd
  let A := Q a b c d u v
  let B := (a*u+b*v)*s + (a*r+b*s)*v - (c*u+d*v)*r - (c*r+d*s)*u
  have poly (j k : ℤ) : Q a b c d (j*u+k*r) (j*v+k*s) = A*j^2 + B*j*k := by
    unfold A B
    unfold Q at hr ⊢
    linear_combination k^2 * hr
  have cop : IsCoprime A B := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    obtain ⟨x,y,hn⟩ := localPoint a b c d h p hp (hd.symm ▸ dvd_zero _)
    apply hn
    let j : ℤ := x*s-y*r
    let k : ℤ := u*y-v*x
    have ex : j*u+k*r=x := by unfold j k;linear_combination (x:ℤ) * he
    have ey : j*v+k*s=y := by unfold j k;linear_combination (y:ℤ) * he
    have e := poly j k
    rw [ex,ey] at e
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hp1) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hp2) _) _)
  by_cases hB : B=0
  · obtain ⟨w,z,hw⟩ := cop
    rw [hB,mul_zero,add_zero] at hw
    refine ⟨u,v,2*w,?_⟩
    change 0 < 2*w*A ∧ (2*w*A).natAbs.Prime
    rw [mul_assoc,hw,mul_one]
    exact ⟨by decide,by decide⟩
  obtain ⟨t,ht,htp⟩ := progression _ _ hB cop
  refine ⟨1*u+t*r,1*v+t*s,1,?_⟩
  rw [one_mul,poly];simpa using And.intro ht htp

theorem realize (a b c d : ℤ) (h : primitive a b c d) (hn : a-d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ x y t : ℤ, 0 < a*d-b*c+t*Q a b c d x y ∧ (a*d-b*c+t*Q a b c d x y).natAbs.Prime := by
  by_cases hd : a*d-b*c=0
  · rw [hd];simp only [zero_add];exact singular a b c d h hd
  obtain ⟨x,y,hq,hc⟩ := regular a b c d h hd hn
  obtain ⟨t,ht,hp⟩ := progression _ _ hq hc
  exact ⟨x,y,t,by rw [mul_comm t];exact ⟨ht,hp⟩⟩

end NilDet

theorem Conjectures.Goldbach.AgfMatNilpotentPlusPrimePrimitiveNonscalarTheorem : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
    (A 0 0 - A 1 1 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0) →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ A.det ∧ (p : ℤ) ∣ (A 0 0 - A 1 1) ∧ (p : ℤ) ∣ A 0 1 ∧ (p : ℤ) ∣ A 1 0)) →
    ∃ N X : Matrix (Fin 2) (Fin 2) ℤ,
      N ^ 2 = 0 ∧ 0 < X.det ∧ X.det.natAbs.Prime ∧ N + X = A) := by
  intro A hn hp
  rw [Matrix.det_fin_two] at hp
  obtain ⟨x,y,t,h⟩ := NilDet.realize (A 0 0) (A 0 1) (A 1 0) (A 1 1) hp hn
  let N : Matrix (Fin 2) (Fin 2) ℤ := !![t*x*y,-t*x*x; t*y*y,-t*y*x]
  have he : (A-N).det = A 0 0 * A 1 1 - A 0 1 * A 1 0 +
      t * NilDet.Q (A 0 0) (A 0 1) (A 1 0) (A 1 1) x y := by
    simp [N,Matrix.det_fin_two,NilDet.Q]
    <;> ring
  refine ⟨N,A-N,?_,he.symm ▸ h.1,he.symm ▸ h.2,add_sub_cancel _ _⟩
  rw [sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [N,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
