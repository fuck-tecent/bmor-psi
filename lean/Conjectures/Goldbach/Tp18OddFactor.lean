import Mathlib
open Finset
namespace OddAux
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable def q (x : ZMod p) : ℚ := quadraticChar (ZMod p) x
lemma qm (x y : ZMod p) : q (x*y) = q x*q y := by simp [q,map_mul]
lemma qs {x : ZMod p} (h : x ≠ 0) : q x ^ 2 = 1 := by
  unfold q
  exact_mod_cast quadraticChar_sq_one h
lemma qz : q (0 : ZMod p) = 0 := by simp [q]
lemma tot (h : 2 < p) : ∑ x : ZMod p, q x = 0 := by
  unfold q
  rw [← Int.cast_sum, quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega), Int.cast_zero]
lemma rng (f : ZMod p → ℚ) : ∑ i ∈ range p, f i = ∑ x, f x := by
  apply sum_bij' (fun (i : ℕ) _ => (i : ZMod p)) (fun x _ => x.val)
  · simp
  · exact fun x _ => mem_range.mpr x.val_lt
  · exact fun i hi => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
  · simp
  · intros; rfl
lemma jac (h : 2 < p) (a : ZMod p) (ha : a ≠ 0) :
    ∑ x, q x * q (a-x) = -q (-1 : ZMod p) := by
  have e := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega))
  rw [(quadraticChar_isQuadratic _).inv, jacobiSum] at e
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
  trans ∑ x : ZMod p, q x * q (1-x)
  · apply sum_congr rfl
    intro x _
    change q (a*x) * q (a-a*x) = _
    rw [show a-a*x = a*(1-x) by ring, qm, qm, mul_mul_mul_comm, ← sq, qs ha, one_mul]
  · unfold q
    exact_mod_cast e
noncomputable def D (t : ℚ) (x : ZMod p) := 1+t*q x - if x = 0 then 1 else 0
lemma dt (h : 2 < p) (t : ℚ) : ∑ x : ZMod p, D t x = p - (1 : ℚ) := by
  simp [D,sum_sub_distrib,sum_add_distrib,← mul_sum,tot h,ZMod.card]
lemma conv (h : 2 < p) (t s : ℚ) (a : ZMod p) :
    ∑ x, D t x * D s (a-x) = if a = 0 then ((p:ℚ)-1)*(1+t*s*q (-1 : ZMod p))
    else (p:ℚ)-2-(t+s)*q a-t*s*q (-1 : ZMod p) := by
  have z : ∑ x, q (a-x) = 0 := (Equiv.sum_comp (Equiv.subLeft a) q).trans (tot h)
  have E : ∀ x, D t x * D s (a-x) =
      1 + t*q x + s*q (a-x) + t*s*(q x*q (a-x)) -
      (if x = 0 then 1+s*q a else 0) - (if x = a then 1+t*q a else 0) +
      (if x = 0 then if a = 0 then 1 else 0 else 0) := by
    intro x
    by_cases hx : x = 0
    · subst x; by_cases b : a = 0 <;> simp [D,b,qz,eq_comm]
    by_cases b : x = a
    · subst x; simp [D,hx,qz]
    simp [D,hx,b,sub_ne_zero.mpr (Ne.symm b)]; ring
  simp only [E,sum_add_distrib,sum_sub_distrib,← mul_sum,tot h,z,sum_ite_eq',mem_univ,
    ite_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  split
  · rename_i b; subst a
    have u : ∀ x : ZMod p, q x*q (0-x) = q (-1 : ZMod p) - if x = 0 then 1*q (-1 : ZMod p) else 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx,qz]
      rw [ite_eq_right hx,sub_zero,zero_sub,← neg_one_mul x,qm,mul_left_comm,← sq,qs hx,mul_one]
    simp only [u]; simp [sum_sub_distrib,ZMod.card,qz]; ring
  · rename_i b; rw [jac h a b]; ring
lemma roots (h : 2 < p) (d a : ZMod p) (hd : d ≠ 0) :
    (∑ y : ZMod p, if d*y^2 = a then (1:ℚ) else 0) = 1+q d*q a := by
  have e := quadraticChar_card_sqrts (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (a/d)
  have k : q (a/d) = q d*q a := by
    have b : q a = q d*q (a/d) := by rw [← qm,mul_div_cancel₀ _ hd]
    conv => rhs; rw [b,← mul_assoc,← sq,qs hd,one_mul]
  simp_rw [mul_comm d, ← eq_div_iff hd]
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one,← k,add_comm]
  unfold q
  have ee : ({y : ZMod p | y^2 = a/d} : Set _).toFinset = univ.filter (fun y => y^2 = a/d) := by ext; simp
  rw [ee] at e
  exact_mod_cast e
lemma weight (h : 2 < p) (c : ZMod p) (hc : c ≠ 0) (f : ZMod p → ℚ) :
    ∑ x : ZMod p, f (c*x^2) = ∑ u, (1+q c*q u)*f u := by
  rw [← sum_fiberwise univ (fun x => c*x^2)]
  apply sum_congr rfl
  intro u _
  rw [← roots h c u hc,← sum_filter,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2,one_mul]
noncomputable def C (c d a : ZMod p) : ℚ :=
  ∑ x : ZMod p, ∑ y : ZMod p, if x ≠ 0 ∧ c*x^2+d*y^2 = a then (1:ℚ) else 0
lemma cnt (h : 2 < p) (c d a : ZMod p) (ha : a ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0) :
    C c d a = (p:ℚ)-1-q d*q a-q (-c*d) := by
  have e : ∀ x : ZMod p, (∑ y : ZMod p, if x ≠ 0 ∧ c*x^2+d*y^2 = a then (1:ℚ) else 0) =
      (1+q d*q (a-c*x^2)) - if x = 0 then 1+q d*q a else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    simp only [hx,ne_eq,not_false_eq_true,true_and,ite_false,sub_zero,← eq_sub_iff_add_eq']
    exact roots h d _ hd
  unfold C
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [weight h c hc (fun u => 1+q d*q (a-u))]
  have z : ∑ x, q (a-x) = 0 := (Equiv.sum_comp (Equiv.subLeft a) q).trans (tot h)
  have E : ∀ u, (1+q c*q u)*(1+q d*q (a-u)) =
      1+q c*q u+q d*q (a-u)+q c*q d*(q u*q (a-u)) := by intro; ring
  simp only [E,sum_add_distrib,← mul_sum,tot h,z,jac h a ha,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← neg_one_mul c,qm,qm]
  ring
lemma gcd (a : ℤ) : Int.gcd a p = 1 ↔ (a : ZMod p) ≠ 0 := by
  rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natCast_dvd,← hp.out.coprime_iff_not_dvd,Nat.coprime_comm]
lemma nr (x : ℕ) : Nat.Coprime x p ↔ (x : ZMod p) ≠ 0 := by
  rw [Nat.coprime_comm,hp.out.coprime_iff_not_dvd,Ne,ZMod.natCast_eq_zero_iff]
lemma bridge (c d a : ℤ) :
    ((((range p) ×ˢ (range p)).filter (fun x =>
      Nat.Coprime x.1 p ∧ Int.ModEq (p : ℤ) (c*x.1^2 + d*x.2^2) a)).card : ℚ) =
      C (c : ZMod p) d a := by
  unfold C
  simp_rw [← rng]
  rw [← sum_boole, sum_product]
  simp only [nr,← ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
lemma law (h : 2 < p) (c d : ZMod p) (hn : d = 0 → c ≠ 0) :
    let t := if d = 0 then q c else if c = 0 then q d else -q d / ((p:ℚ)-1-q (-c*d))
    ∃ k : ℚ, k ≠ 0 ∧ ∀ a : ZMod p, a ≠ 0 → C c d a = k * (1+t*q a) := by
  have P : (2:ℚ) < p := by exact_mod_cast h
  dsimp only
  by_cases hd : d = 0
  · have hc := hn hd
    subst d
    refine ⟨p,by linarith,fun a ha => ?_⟩
    have E : ∀ x : ZMod p, (x ≠ 0 ∧ c*x^2 = a) ↔ c*x^2 = a := by
      intro x
      exact ⟨And.right,fun b => ⟨by rintro rfl; simp [Ne.symm ha] at b,b⟩⟩
    simp only [C,zero_mul,add_zero,E,sum_const,card_univ,ZMod.card,nsmul_eq_mul,ite_true,
      ← mul_sum, roots h c a hc]
  by_cases hc : c = 0
  · subst c
    refine ⟨p-1,by linarith,fun a ha => ?_⟩
    have E : ∀ x : ZMod p, (∑ y : ZMod p, if x ≠ 0 ∧ d*y^2 = a then (1:ℚ) else 0) =
        (1+q d*q a) - if x = 0 then 1+q d*q a else 0 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      simp [hx, roots h d a hd]
    simp only [C,zero_mul,zero_add,E,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true,hd,ite_false]
    ring
  have k : (p:ℚ)-1-q (-c*d) ≠ 0 := by
    unfold q
    rcases quadraticChar_dichotomy (mul_ne_zero (neg_ne_zero.mpr hc) hd) with b|b <;>
      rw [b] <;> push_cast <;> linarith
  refine ⟨_,k,fun a ha => ?_⟩
  rw [cnt h c d a ha hd hc,ite_eq_right hd,ite_eq_right hc]
  rw [mul_add,← mul_assoc, mul_div_cancel₀ _ k]
  ring
end OddAux
open OddAux
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.Tp18OddFactor : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    let t : ℚ := if (p : ℤ) ∣ d then legendreSym p c else if (p : ℤ) ∣ c then legendreSym p d
      else -(legendreSym p d : ℚ) / ((p : ℚ)-1-legendreSym p (-c*d))
    ∀ (j : Bool) (N : ℤ),
      let s : ℚ := if j then t else 0
      G p j N = if (p : ℤ) ∣ N then (p : ℚ)*(1+t*s*legendreSym p (-1))/((p : ℚ)-1)
        else (p : ℚ)*((p : ℚ)-2-(t+s)*legendreSym p N-t*s*legendreSym p (-1))/((p : ℚ)-1)^2) := by
  classical
  intro c d _ _ hcd S w R G p hp h t j N s
  have hn : (d : ZMod p) = 0 → (c : ZMod p) ≠ 0 := by
    intro hd hc
    have b := Int.dvd_gcd ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd)
    rw [hcd] at b
    exact hp.out.not_dvd_one b
  obtain ⟨k,hk,b⟩ := law h c d hn
  have et : t = (if (d : ZMod p) = 0 then q (c : ZMod p) else
      if (c : ZMod p) = 0 then q (d : ZMod p) else -q (d : ZMod p) / ((p:ℚ)-1-q (-(c : ZMod p)*(d : ZMod p)))) := by
    simp only [t,ZMod.intCast_zmod_eq_zero_iff_dvd,q,legendreSym,Int.cast_mul,Int.cast_neg]
  rw [← et] at b
  have W (a : ℤ) : w p a = k*D t (a : ZMod p) := by
    simp only [w,S,OddAux.gcd,bridge,D]
    by_cases ha : (a : ZMod p) = 0
    · simp [ha,qz]
    simp [ha,b _ ha]
  have den : (∑ x ∈ range p, w p x) = k*((p:ℚ)-1) := by
    simp only [W,Int.cast_natCast,← mul_sum,rng (D t : ZMod p → ℚ),dt h]
  have r (a : ℤ) : R p a = D t (a : ZMod p) / ((p:ℚ)-1) := by
    unfold R
    rw [den,W,mul_div_mul_left _ _ hk]
  have v (a : ℤ) : (if j then R p a else if Int.gcd a p = 1 then 1/(Nat.totient p : ℚ) else 0) =
      D s (a : ZMod p) / ((p:ℚ)-1) := by
    have e : (Nat.totient p : ℚ) = (p:ℚ)-1 := by
      rw [Nat.totient_prime hp.out,Nat.cast_sub hp.out.one_le,Nat.cast_one]
    cases j
    · by_cases ha : (a : ZMod p) = 0 <;> simp [s,D,e,OddAux.gcd,ha]
    · exact r a
  have u := rng (fun x : ZMod p => D t x * D s ((N : ZMod p)-x))
  rw [OddAux.conv h] at u
  have ne : (p:ℚ)-1 ≠ 0 := by
    have : (2:ℚ) < p := by exact_mod_cast h
    linarith
  simp only [G,v]
  simp only [r,Int.cast_natCast,Int.cast_sub,div_mul_div_comm,← sum_div,u,
    ZMod.intCast_zmod_eq_zero_iff_dvd,q,legendreSym,Int.cast_neg,Int.cast_one]
  split <;> field_simp <;> ring
