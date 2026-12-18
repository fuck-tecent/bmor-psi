import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Euler
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.TierBig

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem remove_square {g b : ℕ} (hg : 0 < g) (h : IsSquare (g^2 * b)) : IsSquare b := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨s,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g^2 ∣ r^2 by rw [← hr]; exact dvd_mul_right _ _)
  rw [mul_pow] at hr
  exact (isSquare_iff_exists_sq _).mpr ⟨s,Nat.mul_left_cancel (by positivity) hr⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem euler {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ¬ IsSquare (a * (a+d) * (a+2*d) * (a+3*d)) := by
  intro h
  let g := a.gcd d
  let m := a / g
  let n := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d ha
  have hm : 0 < m := Nat.div_gcd_pos_of_pos_left d ha
  have hn : 0 < n := Nat.div_gcd_pos_of_pos_right a hd
  have hc : m.Coprime n := Nat.coprime_div_gcd_div_gcd hg
  have e1 : g * m = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a d)
  have e2 : g * n = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right a d)
  have h' : IsSquare ((g^2)^2 * (m * (m+n) * (m+2*n) * (m+3*n))) := by
    rw [show (g^2)^2 * (m * (m+n) * (m+2*n) * (m+3*n)) =
       (g*m) * (g*m+g*n) * (g*m+2*(g*n)) * (g*m+3*(g*n)) by ring,e1,e2]
    exact h
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (remove_square (by positivity) h')
  exact Erdos672.ap4_prod_ne_sq m n x hm hn hc hx

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem four_square {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    ∀ y : ℕ, (∏ i ∈ Finset.range 4, (a+i*d)) ≠ y^2 := by
  intro y h
  apply euler ha hd
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨y,?_⟩
  simpa [Finset.prod_range_succ] using h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem zero_pattern {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : ∀ i : ℕ, i < 4 → IsSquare (a+i*d)) : False := by
  apply euler ha hd
  simpa using (((h 0 (by decide)).mul (h 1 (by decide))).mul
    (h 2 (by decide))).mul (h 3 (by decide))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem endpoint_pattern {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : b+a = 2*c) (hd : b+2*a = 3*d) (he : b+3*a = 4*e)
    (h12 : IsSquare (12*b)) (h6 : IsSquare (6*c))
    (h4 : IsSquare (4*d)) (h3 : IsSquare (3*e)) : False := by
  apply euler hb ha
  apply remove_square (by decide : 0 < 6)
  rw [hc, hd, he]
  rw [show 6^2 * (b * (2*c) * (3*d) * (4*e)) =
    12*b * (6*c) * (4*d) * (3*e) by ring]
  exact ((h12.mul h6).mul h4).mul h3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem left_pattern {a d : ℕ} (ha : 0 < a)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 12 → IsSquare (i*(a+i*d))) : False :=
  endpoint_pattern (a:=a) (b:=a+12*d) (c:=a+6*d) (d:=a+4*d) (e:=a+3*d)
    ha (by omega) (by omega) (by omega) (by omega)
    (h 12 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 3 (by decide) (by decide))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem right_pattern {a d n : ℕ} (ha : 0 < a) (hn : 12 ≤ n)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 12 → IsSquare (i*(a+(n-i)*d))) : False := by
  apply endpoint_pattern (a:=a+n*d) (b:=a+(n-12)*d) (c:=a+(n-6)*d)
    (d:=a+(n-4)*d) (e:=a+(n-3)*d) (by positivity) (by positivity) ?_ ?_ ?_
    (h 12 (by decide) (by decide)) (h 6 (by decide) (by decide))
    (h 4 (by decide) (by decide)) (h 3 (by decide) (by decide))
  all_goals
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [show 12+m-12=m by omega, show 12+m-6=6+m by omega,
      show 12+m-4=8+m by omega, show 12+m-3=9+m by omega]
    ring

end Next672

end

section

noncomputable section
namespace Next672
open Finset

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem power_by_valuations {a q : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → (a.factorization p : ZMod q) = 0) :
    ∃ y : ℕ, a = y^q := by
  refine ⟨∏ p ∈ a.primeFactors, p^(a.factorization p/q), ?_⟩
  rw [←prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization ha.ne').trans ?_
  apply prod_congr rfl
  intro p hp
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp (h p (Nat.mem_primeFactors.mp hp).1)
  rw [←pow_mul,Nat.div_mul_cancel dv]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma scaled_power {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (small : b < 2^q)
    (h : ∀ p : ℕ, p.Prime → (a.factorization p : ZMod q) = (b.factorization p : ZMod q)) :
    ∃ y : ℕ, a = b * y^q := by
  have le (p : ℕ) : b.factorization p ≤ a.factorization p := by
    by_cases pr : p.Prime
    · have e : b.factorization p < q := by
        have k : p ^ b.factorization p ≤ b := Nat.le_of_dvd hb (Nat.ordProj_dvd _ _)
        exact (Nat.pow_lt_pow_iff_right pr.one_lt).mp
          (k.trans_lt (small.trans_le (Nat.pow_le_pow_left pr.two_le _)))
      have m := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (h p pr)
      rw [Nat.mod_eq_of_lt e] at m
      exact m ▸ Nat.mod_le _ _
    · rw [(Nat.factorization_eq_zero_iff b p).mpr (.inl pr)];omega
  have dv := (Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp le
  have hp := Nat.div_pos (Nat.le_of_dvd ha dv) hb
  have z (p : ℕ) (pr : p.Prime) : ((a/b).factorization p : ZMod q) = 0 := by
    rw [Nat.factorization_div dv,Finsupp.tsub_apply,Nat.cast_sub (le p),h p pr,sub_self]
  obtain ⟨y,hy⟩ := power_by_valuations hp z
  exact ⟨y,by rw [←hy,Nat.mul_div_cancel' dv]⟩

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma fac_small {n t p : ℕ} (ht : t ≤ n) (pr : p.Prime) (hn : n < p) :
    (indexFac n t).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  exact hn.not_ge (pr.dvd_factorial.mp (h.trans (Nat.factorial_mul_factorial_dvd_factorial ht)))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma column_large {n t q p i : ℕ} (hi : i ≤ n) (pr : p.Prime) (hn : n < p) :
    column n q p t i = 0 := by
  rw [column]
  split
  · rfl
  · split
    · simp [fac_small (n:=n) (t:=t) (by omega) pr hn]
    · have v : gap i t < p := by unfold gap;omega
      simp [Nat.factorization_eq_zero_of_lt v]

namespace AP
variable (P : AP)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
def Pattern (q t : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≤ P.n → ∀ i ≤ P.n,
    column P.n q p (P.peak p) i = column P.n q p t i

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
lemma pattern_all {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) {i : ℕ}
    (hi : i ≤ P.n) (p : ℕ) (pr : p.Prime) :
    ((P.term i).factorization p : ZMod q) = column P.n q p t i := by
  rcases le_or_gt p P.n with le|lt
  · exact (P.column_peak hw p hi).trans (hp p pr le i hi)
  · rw [P.large_zero hw hi lt, column_large hi pr lt]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem all_pure {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) (ht : P.n < t)
    {i : ℕ} (hi : i ≤ P.n) : ∃ y : ℕ, P.term i = y^q := by
  apply power_by_valuations (P.term_pos i)
  intro p pr
  rw [P.pattern_all hw hp hi p pr,column,ite_eq_left ht]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem central {q t : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t) (ht : t ≤ P.n) :
    ∃ y : ℕ, indexFac P.n t * P.term t = y^q := by
  have hf : 0 < indexFac P.n t := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply power_by_valuations (Nat.mul_pos hf (P.term_pos _))
  intro p pr
  rw [Nat.factorization_mul hf.ne' (P.term_pos _).ne',Finsupp.add_apply,Nat.cast_add,
      P.pattern_all hw hp ht p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_left rfl,add_neg_cancel]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem off_centre {q t i : ℕ} (hw : P.IsPower q) (hp : P.Pattern q t)
    (ht : t ≤ P.n) (hi : i ≤ P.n) (ne : i ≠ t) (v : gap i t < 2^q) :
    ∃ y : ℕ, P.term i = gap i t * y^q := by
  apply scaled_power (P.term_pos _) (by unfold gap;omega) v
  intro p pr
  rw [P.pattern_all hw hp hi p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_right ne]

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem off_square {t i : ℕ} (hw : P.IsPower 2) (hp : P.Pattern 2 t)
    (ht : t ≤ P.n) (hi : i ≤ P.n) (ne : i ≠ t) :
    IsSquare (gap i t * P.term i) := by
  have pos : 0 < gap i t := by unfold gap;omega
  apply (isSquare_iff_exists_sq _).mpr
  apply power_by_valuations (Nat.mul_pos pos (P.term_pos _))
  intro p pr
  rw [Nat.factorization_mul pos.ne' (P.term_pos _).ne',Finsupp.add_apply,Nat.cast_add,
    P.pattern_all hw hp hi p pr,column,ite_eq_right (not_lt.mpr ht),ite_eq_right ne]
  exact add_eq_zero_iff_neg_eq.mpr (ZMod.neg_eq_self_mod_two _)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem square_zero (hw : P.IsPower 2) {t : ℕ} (hp : P.Pattern 2 t) (ht : P.n < t) : False := by
  apply zero_pattern P.ha P.hd
  intro i hi
  exact (isSquare_iff_exists_sq _).mpr (P.all_pure hw hp ht (by have := P.hn;omega))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 100000 in
theorem square_endpoints (hw : P.IsPower 2) (hn : 12 ≤ P.n)
    (hp : P.Pattern 2 0 ∨ P.Pattern 2 P.n ∨ P.Pattern 2 (P.n+1)) : False := by
  rcases hp with h|h|h
  · apply left_pattern (d:=P.d) P.ha
    intro i a b
    have e := P.off_square hw h (Nat.zero_le _) (show i ≤ P.n by omega) (by omega)
    rwa [show gap i 0=i by unfold gap;omega] at e
  · apply right_pattern (d:=P.d) P.ha hn
    intro i a b
    have e := P.off_square hw h le_rfl (show P.n-i ≤ P.n by omega) (by omega)
    rwa [show gap (P.n-i) P.n=i by unfold gap;omega] at e
  · exact P.square_zero hw h (by omega)
end AP
end Next672
end

end
