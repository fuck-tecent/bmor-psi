import Conjectures.Goldbach.FctQuartic.Height

noncomputable section
namespace Quartic
open OAI.NumberTheory.Beal Real

variable {A J C k n t : ℕ} {r u : ℝ}
lemma get_bound (h : Conditions n r u A J C) (ht : 1/4 < r)
    (hs : 9 ≤ (t:ℝ)*log 2 / 4)
    (hg : logHt A J C ≤ log A) 
    (hn : (1+u)*log 2 + 2.020 ≤ (r-1/4)*t*log 2) :
    A ≤ 2^t := by
  by_contra! hh
  have ho : (2:ℝ)^t < A := by exact_mod_cast hh
  have hl := Real.log_lt_log (by positivity) ho
  rw [log_pow] at hl
  have hi := log_bound h
  rcases le_total 9 (logHt A J C/4) with hh|hh
  · rw [max_eq_left hh] at hi
    linarith only [hi,hg,hn,mul_lt_mul_of_pos_left hl (sub_pos.mpr ht)]
  · rw [max_eq_right hh] at hi
    linarith only [hi,hs,hn,mul_lt_mul_of_pos_left hl (by linarith : 0 < r)]

lemma double_bound (h : Conditions n r u A J C) (ht : 1/4 < r)
    (hs : 9 ≤ (t:ℝ)*log 2 / 4) (hc : C ≤ A)
    (hn : (1.25+u)*log 2 + 2.020 ≤ (r-1/4)*t*log 2) :
    A ≤ 2^t := by
  by_contra! hh
  have ho : (2:ℝ)^t < A := by exact_mod_cast hh
  have hl := Real.log_lt_log (by positivity) ho
  rw [log_pow] at hl
  have hi := log_bound h
  have hg : logHt A J C ≤ log A + log 2 := by
    rw [←log_mul (by have := h.sum.a_pos; positivity) (by norm_num)]
    apply log_le_log
    · exact_mod_cast lt_of_lt_of_le h.sum.a_pos (le_max_left A (max J C))
    exact_mod_cast (show max A (max J C) ≤ A*2 by have := h.sum.b_le; omega)
  rcases le_total 9 (logHt A J C/4) with hh|hh
  · rw [max_eq_left hh] at hi
    linarith only [hi,hg,hn,mul_lt_mul_of_pos_left hl (sub_pos.mpr ht)]
  · rw [max_eq_right hh] at hi
    linarith only [hi,hs,hn,log_two_gt_d9,mul_lt_mul_of_pos_left hl (by linarith : 0 < r)]

lemma sum_bound {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) (he : x^2+y^4=z^k)
    (hk : 7 ≤ k) :
    z^k ≤ 2^280 ∧ (11 ≤ k → z^k ≤ 2^106) := by
  have H : PrimitiveSum (z^k) (x^2) (y^4) :=
    ⟨by positivity,by positivity,by positivity,hxz.symm.pow _ _,hxy.pow _ _,hyz.symm.pow _ _,.inl he.symm⟩
  have cond {n : ℕ} {r : ℝ} (rat : Rate n r) (le : n ≤ k) :
      Conditions n r 0 (z^k) (x^2) (y^4) := by
    have f := Full.pow (show 0 < z by omega) k
    refine ⟨H,rat,Full.pow (by omega) _,f.mono (by omega),le_rfl,
      fun p hp => .inl ((f.mono le) _ p.property hp),
      fun p hp => .inl ((Full.pow (show 0 < x by omega) 2) _ p.property hp)⟩
  have lg : logHt (z^k) (x^2) (y^4) = log (z^k : ℕ) := by
    rw [logHt,max_eq_left (by omega : max (x^2) (y^4) ≤ z^k)]
  constructor
  · apply get_bound (cond seven hk) (by norm_num) _ lg.le <;> push_cast <;> linarith [log_two_gt_d9]
  · intro hk'
    apply get_bound (cond eleven hk') (by norm_num) _ lg.le <;> push_cast <;> linarith [log_two_gt_d9]

lemma twice {a b y : ℕ} (ha : Odd a) (hb : Odd b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : a^k+b^k=2*y^2 ∨ a^k = b^k+2*y^2) (hlt : b^k < a^k)
    (hk : 7 ≤ k) :
    a^k ≤ 2^334 ∧ (11 ≤ k → a^k ≤ 2^127) := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have hb0 : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have ac := hc.pow k k
  have H : PrimitiveSum (a^k) (2*y^2) (b^k) := by
    refine ⟨by positivity,by positivity,by positivity,?_,?_,ac,by omega⟩
    · rcases he with he|he
      · rw [←he,Nat.coprime_self_add_right]; exact ac
      · rw [he,Nat.coprime_self_add_left] at ac; rw [he,Nat.coprime_add_self_left]; exact ac.symm
    · rcases he with he|he
      · rw [←he,Nat.coprime_add_self_left]; exact ac
      · rw [he,Nat.coprime_self_add_left] at ac; exact ac
  have cond {n : ℕ} {r : ℝ} (rat : Rate n r) (le : n ≤ k) :
      Conditions n r (1/2) (a^k) (2*y^2) (b^k) := by
    have f := Full.pow ha0 k
    refine ⟨H,rat,(Full.pow hb0 k).mono (by omega),f.mono (by omega),by norm_num,
      fun p hp => .inl ((f.mono le) _ p.property hp),?_⟩
    intro p hp
    rcases p.property.dvd_or_dvd hp with d|d
    · exact .inr ⟨(Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp d,le_rfl⟩
    · left
      rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply]
      exact le_trans (Full.pow (by omega : 0 < y) 2 _ p.property d) (Nat.le_add_left ..)
  constructor
  · apply double_bound (cond seven hk) (by norm_num) _ hlt.le <;> push_cast <;> linarith [log_two_gt_d9]
  · intro hk'
    apply double_bound (cond eleven hk') (by norm_num) _ hlt.le <;> push_cast <;> linarith [log_two_gt_d9]
end Quartic
