import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

-- Signed variant of Euler descent. See K. Conrad, An Example of Descent by Euler,
-- and H. Cohen, Number Theory I, Proposition 6.5.7.

namespace Conjectures.Goldbach.FctCube12_aux

def form (c u v : ℤ) := u ^ 2 - c * u * v + 3 * v ^ 2

theorem form_pos {c u v : ℤ} (hc : c ^ 2 = 9) (hv : 0 < v) :
    0 < form c u v := by
  unfold form
  nlinarith [sq_nonneg (2*u-c*v), congrArg (fun k => k*v^2) hc]

theorem cp3 {a : ℤ} : IsCoprime 3 a ↔ ¬ 3 ∣ a := by
  rw [Int.isCoprime_iff_nat_coprime]
  exact Nat.prime_three.coprime_iff_not_dvd.trans (not_congr (Int.natCast_dvd (m := 3)).symm)

theorem signChoice {a : ℤ} (ha : IsCoprime 3 a) (b : ℤ) :
    ∃ w : ℤ, w^2 = b^2 ∧ IsCoprime 3 (a+w) := by
  rw [cp3] at ha
  by_cases h : 3 ∣ a+b
  · exact ⟨-b, by ring, cp3.mpr (by omega)⟩
  exact ⟨b, rfl, cp3.mpr h⟩

theorem ratio {a b : ℤ} (hb : 0 < b) (ha : IsCoprime 3 a) :
    ∃ m n : ℤ, 0 < n ∧ IsCoprime m n ∧ IsCoprime 3 m ∧ a*n = b*m ∧ n ∣ b := by
  let r : ℚ := (a : ℚ) / b
  have hn : 0 < (r.den : ℤ) := by exact_mod_cast r.den_pos
  have hmn : IsCoprime r.num (r.den : ℤ) := by
    simpa [Int.isCoprime_iff_nat_coprime] using r.reduced
  have he : a * (r.den : ℤ) = b * r.num := by
    have h := (div_eq_div_iff (show (r.den : ℚ) ≠ 0 by positivity)
      (show (b : ℚ) ≠ 0 by positivity)).mp r.num_div_den
    rw [mul_comm] at h
    exact_mod_cast h.symm
  have hd : (r.den : ℤ) ∣ b := hmn.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)
  have hm : r.num ∣ a := hmn.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left _ _)
  exact ⟨_, _, hn, hmn, ha.of_isCoprime_of_dvd_right hm, he, hd⟩

theorem cp_form {c u v : ℤ} (huv : IsCoprime u v) (hu : IsCoprime 3 u) :
    IsCoprime u (form c u v) ∧ IsCoprime v (form c u v) := by
  constructor
  · rw [show form c u v = 3*v^2 + u*(u-c*v) by unfold form; ring]
    exact (hu.symm.mul_right huv.pow_right).add_mul_left_right _
  · rw [show form c u v = u^2 + v*(3*v-c*u) by unfold form; ring]
    exact huv.symm.pow_right.add_mul_left_right _

theorem split_sq {a b : ℤ} (ha : 0 < a) (h : IsCoprime a b) (hs : IsSquare (a*b)) :
    ∃ x : ℤ, a = x^2 := by
  obtain ⟨c, hc⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨x, hx | hx⟩ := Int.sq_of_isCoprime h hc
  · exact ⟨x,hx⟩
  · nlinarith [sq_nonneg x]

theorem parametrization_cp {m n c : ℤ} (hc : c^2 = 9)
    (hmn : IsCoprime m n) (hm : IsCoprime 3 m) :
    IsCoprime (m^2-3*n^2) (n*(2*m-c*n)) := by
  have h : IsCoprime (m^2-3*n^2) (3*n^2) := by
    rw [show m^2-3*n^2 = m^2 + (3*n^2)*(-1) by ring]
    exact (hm.symm.mul_right hmn.pow_right).pow_left.add_mul_left_left _
  refine (h.of_isCoprime_of_dvd_right (by exact ⟨3*n, by ring⟩ : n ∣ 3*n^2)).mul_right ?_
  apply (h.add_mul_left_right 4).of_isCoprime_of_dvd_right
  refine ⟨2*m+c*n, ?_⟩
  linear_combination n^2 * hc

theorem sq_res {x : ℤ} (hx : ¬ 3 ∣ x) : x^2 % 3 = 1 := by
  rw [sq, Int.mul_emod]
  rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h <;> rw [h] <;> decide


theorem param {u v c x w : ℤ} (hc : c^2 = 9) (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hu3 : IsCoprime 3 u) (hx : u = x^2)
    (hw : form c u v = w^2) :
    ∃ m n : ℤ, 0 < n ∧ IsCoprime 3 m ∧ u = m^2 - 3*n^2 ∧ v = n*(2*m-c*n) := by
  obtain ⟨w', he, h3⟩ := signChoice hu3 w
  obtain ⟨m, n, hn, hmn, hm, hr, _⟩ := ratio hv h3
  have hw' := hw.trans he.symm
  unfold form at hw'
  have hp : v*(m^2-3*n^2) = u*(n*(2*m-c*n)) := by
    apply mul_left_cancel₀ hv.ne'
    linear_combination -n^2 * hw' - (v*m-u*n+w'*n)*hr
  have hcp := parametrization_cp hc hmn hm
  have hd : m^2-3*n^2 ∣ u := hcp.dvd_of_dvd_mul_right (hp ▸ dvd_mul_left _ _)
  have hd' : u ∣ m^2-3*n^2 := huv.dvd_of_dvd_mul_left (hp.symm ▸ dvd_mul_right _ _)
  have h := Int.natAbs_eq_natAbs_iff.mp
    (Int.associated_iff_natAbs.mp (associated_of_dvd_dvd hd' hd))
  rcases h with h | h
  · refine ⟨m, n, hn, hm, h, mul_left_cancel₀ hu.ne' ?_⟩
    rw [mul_comm u v, h, hp, ← h]
  · have hmx := sq_res (cp3.mp hm)
    have hx3 : ¬ 3 ∣ x := fun d => cp3.mp hu3 (hx ▸ dvd_pow d (by decide : 2 ≠ 0))
    have := sq_res hx3
    omega

theorem narrower {m n u v c : ℤ} (hc : c^2 = 9) (hu : 0 < u) (hn : 0 < n)
    (hu' : u = m^2 - 3*n^2) (hv' : v = n*(2*m-c*n)) (hv : 0 < v)
    (hne : u ≠ 1 ∨ v ≠ 1) : n < v := by
  have hb : 0 < 2*m-c*n := pos_of_mul_pos_right (hv' ▸ hv) hn.le
  by_contra! h
  have h1 : 2*m-c*n = 1 := by nlinarith
  have h2 : 2*m = c*n + 1 := by omega
  have h3 : c = 3 ∨ c = -3 := by
    have : (c-3)*(c+3) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h' <;> omega
  rw [h1, mul_one] at hv'
  rcases h3 with rfl | rfl
  · have hn1 : n = 1 := by nlinarith [congrArg (fun a : ℤ => a^2) h2, sq_nonneg (n-1)]
    have hm2 : m = 2 := by omega
    rw [hn1, hm2] at hu'
    norm_num at hu'
    omega
  · nlinarith [congrArg (fun a : ℤ => a^2) h2]

theorem descend {m n u v c x : ℤ} (hc : c^2 = 9) (hn : 0 < n)
    (hm : IsCoprime 3 m) (hu' : u = m^2 - 3*n^2) (hv' : v = n*(2*m-c*n))
    (hv : 0 < v) (hx : u = x^2) (hsq : IsSquare v) :
    ∃ s t : ℤ, 0 < s ∧ 0 < t ∧ IsCoprime s t ∧ IsCoprime 3 s ∧
      IsSquare (s*t*form c s t) ∧ t ≤ n ∧ 2*m*s*t = n*(s^2+3*t^2) := by
  obtain ⟨a, ha, hma⟩ := signChoice hm x
  obtain ⟨s,t,ht,hst,hs,he,hd⟩ := ratio hn hma
  have hrel : 2*m*s*t = n*(s^2+3*t^2) := by
    apply mul_left_cancel₀ hn.ne'
    linear_combination (n*s-m*t+a*t)*he + t^2*(-hu' + hx - ha)
  have hform : v*(s*t) = n^2*form c s t := by
    unfold form
    linear_combination s*t*hv' + n*hrel
  have hspos : 0 < s := by
    have hpos : 0 < v*(s*t) := by
      rw [hform]
      exact mul_pos (by positivity) (form_pos hc ht)
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hpos hv.le) ht.le
  refine ⟨s,t,hspos,ht,hst,hs,?_,Int.le_of_dvd hn hd,hrel⟩
  apply IsSquare.of_mul_right (show n^2 ≠ 0 by positivity) _ (IsSquare.sq n)
  rw [show s*t*form c s t*n^2 = v*(s*t)^2 by linear_combination -(s*t)*hform]
  exact hsq.mul (IsSquare.sq _)


theorem lift_one {m n u v c : ℤ} (hc : c^2 = 9) (hu : 0 < u)
    (huv : IsCoprime u v) (hu' : u = m^2 - 3*n^2) (hv' : v = n*(2*m-c*n))
    (hm : 2*m*1*1 = n*(1^2+3*1^2)) (hsq : IsSquare v) : u = 1 ∧ v = 1 := by
  have h : m = 2*n := by linarith
  have he : v = u*(4-c) := by rw [hv', hu', h]; ring
  have hunit := Int.isUnit_iff.mp (huv.isUnit_of_dvd ⟨_,he⟩)
  have hu1 : u = 1 := by omega
  rw [hu1, one_mul] at he
  refine ⟨hu1, ?_⟩
  have hcc : (c-3)*(c+3) = 0 := by nlinarith
  rcases mul_eq_zero.mp hcc with h' | h'
  · omega
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hz' : z^2 = 7 := by omega
  have hz1 : -2 ≤ z ∧ z ≤ 2 := by constructor <;> nlinarith
  nlinarith

theorem minimal (c : ℤ) (hc : c^2 = 9) (u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hu3 : IsCoprime 3 u)
    (hsq : IsSquare (u*v*form c u v)) : u = 1 ∧ v = 1 := by
  by_cases h : u = 1 ∧ v = 1
  · exact h
  have ⟨huf,hvf⟩ := cp_form (c := c) huv hu3
  obtain ⟨x,hx⟩ := split_sq hu (huv.mul_right huf) (by rwa [← mul_assoc])
  obtain ⟨y,hy⟩ := split_sq hv (huv.symm.mul_right hvf) (by rwa [← mul_assoc, mul_comm v u])
  obtain ⟨w,hw⟩ := split_sq (form_pos (u := u) hc hv) (huf.mul_left hvf).symm
    (by rwa [mul_comm])
  have hs : IsSquare v := (isSquare_iff_exists_sq _).mpr ⟨y,hy⟩
  obtain ⟨m,n,hn,hm,ha,hb⟩ := param hc hu hv huv hu3 hx hw
  have hnlt := narrower hc hu hn ha hb hv (by omega)
  obtain ⟨s,t,hsp,htp,hst,hs3,hstq,htn,hr⟩ := descend hc hn hm ha hb hv hx hs
  have hst1 := minimal c hc s t hsp htp hst hs3 hstq
  rw [hst1.1,hst1.2] at hr
  exact lift_one hc hu huv ha hb hr hs
termination_by v.natAbs
decreasing_by exact Int.natAbs_lt_natAbs_of_nonneg_of_lt htp.le (lt_of_le_of_lt htn hnlt)

theorem denom (c : ℤ) (hc : c^2 = 9) (u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (huv : IsCoprime u v) (hsq : IsSquare (u*v*form c u v)) : v = 1 := by
  by_cases h : 3 ∣ u
  · obtain ⟨d, rfl⟩ := h
    have hd : 0 < d := by omega
    have hs : IsSquare (v*d*form c v d) := by
      apply IsSquare.of_mul_right (show (3 : ℤ)^2 ≠ 0 by decide) _ (IsSquare.sq 3)
      rwa [show v*d*form c v d*3^2 = 3*d*v*form c (3*d) v by unfold form; ring]
    exact (minimal c hc v d hv hd huv.of_mul_left_right.symm huv.of_mul_left_left hs).1
  exact (minimal c hc u v hu hv huv (cp3.mpr h) hsq).2

end Conjectures.Goldbach.FctCube12_aux

open Conjectures.Goldbach.FctCube12_aux

theorem Conjectures.Goldbach.FctCube12 : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    cut 3 12) := by
  intro cut x y z hx _ hz _ _ hyz he
  exfalso
  have hv : 1 < (z : ℤ)^4 := one_lt_pow₀ (by exact_mod_cast hz) (by decide)
  have hcp : IsCoprime (y : ℤ) ((z : ℤ)^4) := by
    apply IsCoprime.pow_right
    simpa [Int.isCoprime_iff_nat_coprime] using hyz
  have main : ∀ c u : ℤ, c^2 = 9 → IsCoprime u ((z : ℤ)^4) →
      u * form c u ((z : ℤ)^4) = (x : ℤ)^2 → False := by
    intro c u hc hu h
    have hv0 : 0 < (z : ℤ)^4 := by omega
    have hx0 : 0 < (x : ℤ) := by omega
    have hpos : 0 < u * form c u ((z : ℤ)^4) := h.symm ▸ (show 0 < (x : ℤ)^2 by positivity)
    have hu0 := pos_of_mul_pos_left hpos (form_pos hc hv0).le
    apply hv.ne'
    apply denom c hc u _ hu0 hv0 hu
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨(x : ℤ)*z^2, ?_⟩
    linear_combination (z : ℤ)^4 * h
  rcases he with he | he | he
  · have he' : (x : ℤ)^2 + (y : ℤ)^3 = (z : ℤ)^12 := by exact_mod_cast he
    apply main 3 (-(y : ℤ)+z^4) (by decide)
    · simpa using hcp.neg_left.add_mul_left_left 1
    unfold form
    linear_combination -he'
  · have he' : (x : ℤ)^2 + (z : ℤ)^12 = (y : ℤ)^3 := by exact_mod_cast he
    apply main (-3) ((y : ℤ)-z^4) (by decide)
    · simpa [sub_eq_add_neg] using hcp.add_mul_left_left (-1)
    unfold form
    linear_combination -he'
  · have he' : (y : ℤ)^3 + (z : ℤ)^12 = (x : ℤ)^2 := by exact_mod_cast he
    apply main 3 ((y : ℤ)+z^4) (by decide)
    · simpa using hcp.add_mul_left_left 1
    unfold form
    linear_combination he'
