import Conjectures.Goldbach.FctCube9.MordellComplete

namespace FctCube15

open FctCube9.Mordell

/- Siksek and Stoll, sections 3 and 4. The factors of each binary form
are coprime after the power of two is attached to the even factor. -/
namespace CD

def norm (s t : ℤ) := s^2 + s*t + t^2

private theorem odd5 : Odd (5 : ℕ) := by decide

theorem copTwo {s : ℤ} (ho : s % 2 = 1) : IsCoprime s 2 :=
  Int.isCoprime_two_right.mpr ⟨s/2, by omega⟩

theorem copNorm {s t : ℤ} (hc : IsCoprime s t) (hn : ¬ (3 : ℤ) ∣ s-t) :
    IsCoprime (s-t) (norm s t) := by
  have ht : IsCoprime (s-t) t := by
    simpa [sub_eq_add_neg] using hc.add_mul_left_left (-1)
  have h3 := (Int.prime_three.coprime_iff_not_dvd.mpr hn).symm
  rw [show norm s t = 3*t^2 + (s-t)*(s+2*t) by unfold norm; ring]
  exact (h3.mul_right ht.pow_right).add_mul_left_right _

theorem extractC {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : C s t = z^5) :
    ∃ a b r : ℤ, s = a^5 ∧ norm s (-(2*t)) = b^5 ∧ s+2*t = r^5 := by
  have hc' : IsCoprime s (-(2*t)) := ((copTwo ho).mul_right hc).neg_right
  have hs : IsCoprime s (s- -(2*t)) := by
    simpa [sub_eq_add_neg, add_comm] using hc'.neg_right.add_mul_left_right 1
  have hq : IsCoprime s (norm s (-(2*t))) := by
    rw [show norm s (-(2*t)) = (-(2*t))^2 + s*(s-2*t) by unfold norm; ring]
    exact hc'.pow_right.add_mul_left_right _
  have hq' := copNorm hc' (by omega)
  have h : s*((s- -(2*t))*norm s (-(2*t))) = z^5 := by
    rw [← he]; unfold C norm; ring
  obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hs.mul_right hq) odd5 h
  rw [← mul_assoc] at h
  obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right (hq.mul_left hq') odd5 h
  have hr : (s- -(2*t))*(s*norm s (-(2*t))) = z^5 := by rw [← h]; ring
  obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left (hs.symm.mul_right hq') odd5 hr
  exact ⟨a,b,r,ha,hb,by omega⟩

private theorem even_of_four {m a : ℤ} (he : 4*m = a^5) : ∃ k : ℤ, m = 8*k^5 := by
  have hd : (2 : ℤ) ∣ a^5 := by rw [← he]; omega
  obtain ⟨k,rfl⟩ := Int.prime_two.dvd_of_dvd_pow hd
  exact ⟨k, by linarith only [he]⟩

theorem extractD {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : D s t = z^5) :
    ∃ a b r : ℤ, norm s t = b^5 ∧
      ((t % 2 = 1 ∧ t = a^5 ∧ t-s = 8*r^5) ∨ (t = 8*a^5 ∧ t-s = r^5)) := by
  have hd : IsCoprime t (t-s) := by
    simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
  have hdq : IsCoprime (t-s) (norm s t) := by
    simpa only [neg_sub] using (copNorm hc hn).neg_left
  have htq : IsCoprime t (norm s t) := by
    rw [show norm s t = s^2 + t*(s+t) by unfold norm; ring]
    exact hc.symm.pow_right.add_mul_left_right _
  have h4q : IsCoprime 4 (norm s t) := by
    have hodd : norm s t % 2 = 1 := by
      unfold norm
      rw [Int.add_emod, Int.add_emod (s^2) (s*t), Int.mul_emod s t, sq s, sq t, Int.mul_emod s s, Int.mul_emod t t, ho]
      rcases show t % 2 = 0 ∨ t % 2 = 1 by omega with he'|he' <;> rw [he'] <;> decide
    convert (copTwo hodd).symm.pow_left (m := 2) using 1; norm_num
  have h : 4*t*(t-s)*norm s t = z^5 := by rw [← he]; unfold D norm; ring
  obtain ⟨b,hb⟩ := Int.eq_pow_of_mul_eq_pow_odd_right
    ((h4q.mul_left htq).mul_left hdq) odd5 h
  by_cases htp : t % 2 = 1
  · have h4 : IsCoprime t 4 := by convert (copTwo htp).pow_right (n := 2) using 1; norm_num
    have he' : t*(4*(t-s)*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_right hd).mul_right htq) odd5 he'
    have hr : 4*(t-s)*(t*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.symm.mul_left hd.symm).mul_right (h4q.mul_left hdq)) odd5 hr
    obtain ⟨k,hk⟩ := even_of_four hr'
    exact ⟨a,b,k,hb,.inl ⟨htp,ha,hk⟩⟩
  · have h4 : IsCoprime 4 (t-s) := by
      have hs : (t-s) % 2 = 1 := by omega
      convert (copTwo hs).symm.pow_left (m := 2) using 1; norm_num
    rw [mul_assoc] at h
    obtain ⟨a,ha⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_left hd).mul_right (h4q.mul_left htq)) odd5 h
    have hr : (t-s)*(4*t*norm s t) = z^5 := by rw [← h]; ring
    obtain ⟨r,hr'⟩ := Int.eq_pow_of_mul_eq_pow_odd_left
      ((h4.mul_left hd).symm.mul_right hdq) odd5 hr
    obtain ⟨k,hk⟩ := even_of_four ha
    exact ⟨k,b,r,hb,.inr ⟨hk,hr'⟩⟩

end CD

end FctCube15
