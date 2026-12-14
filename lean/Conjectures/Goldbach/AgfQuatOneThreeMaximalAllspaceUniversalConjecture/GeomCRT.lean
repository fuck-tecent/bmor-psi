import Mathlib

/- The norm is the sum of two Eisenstein norms. On a fixed affine
hyperplane, find an integral point whose norm avoids any finite set of primes. -/
namespace MaxGeom

def nrm (x y u v : ℤ) : ℤ := x^2 + x*u + u^2 + y^2 + y*v + v^2

def dot (a b c d x y u v : ℤ) : ℤ := a*x + b*y + c*u + d*v

def Good (p : ℕ) (a b c d : ℤ) : Prop :=
  ∀ m x y u v : ℤ, (m : ZMod p) ≠ 0 →
    ∃ r s t w : ℤ, dot a b c d r s t w = 0 ∧
      ((nrm (x + m*r) (y + m*s) (u + m*t) (v + m*w) : ℤ) : ZMod p) ≠ 0

private lemma mod_three : ∀ x y : ZMod 3, x^2+y^2 = 0 → x = 0 := by decide

private lemma directions (p : ℕ) (hp : p.Prime) (a b c d : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ∃ r s t w : ℤ, dot a b c d r s t w = 0 ∧ ((nrm r s t w : ℤ) : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have h₁ := h (-b) a 0 0 (by unfold dot; ring)
  have h₂ := h (-d) 0 0 a (by unfold dot; ring)
  have h₃ := h (-b-d) a 0 a (by unfold dot; ring)
  unfold nrm at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  have hab : (a : ZMod p)^2 + (b : ZMod p)^2 = 0 := by linear_combination h₁
  have hbd : ((b : ZMod p) - d) * (b + (d : ZMod p)) = 0 := by
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hbd with he|he
  · have hf : (a : ZMod p)^2 = 0 := by
      rw [sub_eq_zero.mp he] at h₁ h₃
      linear_combination 4*h₁ - h₃
    exact ha (sq_eq_zero_iff.mp hf)
  · have hf : (3 : ZMod p) * (a : ZMod p)^2 = 0 := by
      linear_combination h₃ - ((b : ZMod p) + d)*he
    have h3 := (mul_eq_zero.mp hf).resolve_right (pow_ne_zero _ ha)
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3))
    subst p
    exact ha (mod_three _ _ hab)

private lemma first_good (p : ℕ) (hp : p.Prime) (a b c d : ℤ)
    (ha : (a : ZMod p) ≠ 0) : Good p a b c d := by
  intro m x y u v hm
  by_cases htwo : p = 2
  · subst p
    have h1 := (show ∀ i : ZMod 2, i ≠ 0 → i = 1 by decide)
    have ha1 := h1 _ ha
    have hm1 := h1 _ hm
    refine ⟨b*y - c*(1-u) + d*v, -a*y, a*(1-u), -a*v, by unfold dot; ring, ?_⟩
    unfold nrm
    push_cast
    rw [ha1, hm1]
    simp only [one_mul, neg_mul, add_neg_cancel, add_sub_cancel, mul_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0), add_zero]
    exact (show ∀ i : ZMod 2, i^2 + i*1 + 1^2 ≠ 0 by decide) _
  · let : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
    obtain ⟨r,s,t,w,hd,hn⟩ := directions p hp a b c d ha
    by_contra! h
    have hp₁ := h r s t w hd
    have hp₂ := h (-r) (-s) (-t) (-w) (by unfold dot at *; linear_combination -hd)
    have hp₀ := h 0 0 0 0 (by simp [dot])
    apply (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hm)) hn)
    unfold nrm at hp₁ hp₂ hp₀ ⊢
    push_cast at hp₁ hp₂ hp₀ ⊢
    linear_combination hp₁ + hp₂ - 2*hp₀

private lemma swap_good {p : ℕ} {a b c d : ℤ} (h : Good p b a d c) : Good p a b c d := by
  intro m x y u v hm
  obtain ⟨r,s,t,w,hd,hn⟩ := h m y x v u hm
  refine ⟨s,r,w,t,by unfold dot at hd ⊢; linear_combination hd,?_⟩
  rwa [show nrm (x + m*s) (y + m*r) (u + m*w) (v + m*t) =
      nrm (y + m*r) (x + m*s) (v + m*t) (u + m*w) by unfold nrm; ring]

private lemma flip_good {p : ℕ} {a b c d : ℤ} (h : Good p c d a b) : Good p a b c d := by
  intro m x y u v hm
  obtain ⟨r,s,t,w,hd,hn⟩ := h m u v x y hm
  refine ⟨t,w,r,s,by unfold dot at hd ⊢; linear_combination hd,?_⟩
  rwa [show nrm (x + m*t) (y + m*w) (u + m*r) (v + m*s) =
      nrm (u + m*r) (v + m*s) (x + m*t) (y + m*w) by unfold nrm; ring]

private lemma all_good (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∀ a b c d : ℤ, a.natAbs + b.natAbs + c.natAbs + d.natAbs ≤ N → Good p a b c d := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c d hs
    by_cases ha : (a : ZMod p) ≠ 0
    · exact first_good p hp a b c d ha
    by_cases hb : (b : ZMod p) ≠ 0
    · exact swap_good (first_good p hp b a d c hb)
    by_cases hc : (c : ZMod p) ≠ 0
    · exact flip_good (first_good p hp c d a b hc)
    by_cases hd : (d : ZMod p) ≠ 0
    · exact flip_good (swap_good (first_good p hp d c b a hd))
    push Not at ha hb hc hd
    obtain ⟨a,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    obtain ⟨b,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
    obtain ⟨c,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc
    obtain ⟨d,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
    simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add] at hs
    by_cases ht : a.natAbs + b.natAbs + c.natAbs + d.natAbs = 0
    · let : Fact p.Prime := ⟨hp⟩
      intro m x y u v hm
      obtain ⟨r,s,t,w,_,hn⟩ := first_good p hp 1 0 0 0 (by simp) m x y u v hm
      refine ⟨r,s,t,w,?_,hn⟩
      simp [dot, show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, show d = 0 by omega]
    · have hlt : a.natAbs + b.natAbs + c.natAbs + d.natAbs < N :=
        lt_of_lt_of_le (by omega : a.natAbs+b.natAbs+c.natAbs+d.natAbs <
          2*(a.natAbs+b.natAbs+c.natAbs+d.natAbs))
          ((Nat.mul_le_mul_right _ hp.two_le).trans hs)
      intro m x y u v hm
      obtain ⟨r,s,t,w,he,hn⟩ := ih _ hlt a b c d le_rfl m x y u v hm
      refine ⟨r,s,t,w,?_,hn⟩
      unfold dot at he ⊢
      linear_combination (p:ℤ)*he

private theorem avoid (a b c d X Y U V : ℤ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q) :
    ∃ x y u v : ℤ, dot a b c d x y u v = dot a b c d X Y U V ∧
      ∀ q ∈ S, (nrm x y u v : ZMod q) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨X,Y,U,V,rfl,by simp⟩
  | @insert p S hnot ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    let : Fact p.Prime := ⟨hp⟩
    have hs (q : ℕ) (hq : q ∈ S) := hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨x,y,u,v,he,hn⟩ := ih hs
    let m : ℕ := ∏ q ∈ S, q
    have hm : ((m : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_natCast]
      unfold m
      rw [Nat.cast_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro q hq h
      have hpq := (Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp
        ((ZMod.natCast_eq_zero_iff q p).mp h)
      exact hnot (hpq.symm ▸ hq)
    obtain ⟨r,s,t,w,hD,hN⟩ := all_good p hp _ a b c d le_rfl m x y u v hm
    refine ⟨x+m*r,y+m*s,u+m*t,v+m*w,?_,?_⟩
    · unfold dot at he hD ⊢
      linear_combination he + (m:ℤ)*hD
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact hN
      have hmq : (m : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem (fun j => j) hq)
      simpa only [nrm, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast,
        hmq, zero_mul, add_zero] using hn q hq

theorem initial (a b c d : ℤ) (D : ℕ) (hD : 0 < D) (hac : Even (a-c)) (hbd : Even (b-d)) :
    ∃ x y u v C : ℤ, Even (x-u) ∧ Even (y-v) ∧
      x^2+y^2+3*u^2+3*v^2=4*C ∧ (a-x)^2+(b-y)^2+3*(c-u)^2+3*(d-v)^2=4*C ∧
      0<C ∧ ∀ p : ℕ, p.Prime → p ∣ 4*D → ¬ (p:ℤ) ∣ C := by
  obtain ⟨A,hA⟩ := hac
  obtain ⟨B,hB⟩ := hbd
  have hA' : a = 2*A+c := by omega
  have hB' : b = 2*B+d := by omega
  subst a b
  obtain ⟨x,y,u,v,he,hn⟩ :=
    avoid (2*A+c) (2*B+d) (A+2*c) (B+2*d) (-c) (-d) (A+c) (B+d)
      (4*D).primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1)
  have hcop (p : ℕ) (hp : p.Prime) (hd : p ∣ 4*D) : ¬ (p:ℤ) ∣ nrm x y u v := by
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (hn p (Nat.mem_primeFactors.mpr ⟨hp,hd,by positivity⟩))
  refine ⟨2*x+u,2*y+v,u,v,nrm x y u v,⟨x,by ring⟩,⟨y,by ring⟩,?_,?_,?_,hcop⟩
  · unfold nrm
    ring
  · unfold dot at he
    unfold nrm
    linear_combination -4*he
  · have hne : nrm x y u v ≠ 0 := by
      intro h
      exact hcop 2 Nat.prime_two (dvd_mul_of_dvd_left (by decide) _) (h ▸ dvd_zero _)
    apply lt_of_le_of_ne _ (Ne.symm hne)
    unfold nrm
    nlinarith [sq_nonneg (x+u),sq_nonneg (y+v),sq_nonneg x,sq_nonneg y,sq_nonneg u,sq_nonneg v]

end MaxGeom
