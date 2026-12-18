import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part0
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part1
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part2
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part3
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part4
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part5
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part6
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part7
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part8
import Conjectures.Cuts.Refuteb720995f8df84f329b5a776c.Part9
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace GSSplit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sieveEq : sieve = Nat.factorial 1024 := by rfl

theorem covers (k i j : ℕ) (h : block k i = true) (lo : i ≤ j) (hi : j < i+2^k) :
    test j = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    have : j = i := by omega
    subst j
    exact h
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hj : j < i+2^k
    · exact ih i h.1 lo hj
    · exact ih (i+2^k) h.2 (by omega) (by omega)
def ds (m : ℕ) := (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
def ps (m : ℕ) := (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
def complete (A : Finset ℕ) := ∀ t : ℕ, t ≤ (∑ a ∈ A, a) →
  ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
def robust (m : ℕ) := complete (ds m) ∧ ∀ r ∈ ps m, 5 ≤ r →
  complete ((ds m).filter (fun d => ¬ r ∣ d))
def small (a : ℕ) := (Finset.Icc 1 a).filter (fun d => d ∣ a)

theorem obstruction {m a r t : ℕ} (hm : robust m)
    (ha : 0 < a) (hr : Nat.Prime r) (hr5 : 5 ≤ r) (hrt : r ≤ t)
    (hs : (∑ d ∈ small a, d) < t) (hg : gap m a r t = true) : False := by
  let g := Nat.gcd m ((a*r)^40)
  let b := m / g
  have hb : 1 < b ∧ Nat.Coprime b t.factorial := by
    simpa only [gap, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Nat.coprime_iff_gcd_eq_one] using hg
  have gd : g ∣ m := Nat.gcd_dvd_left _ _
  have bm : b ∣ m := Nat.div_dvd_of_dvd gd
  have mp : 0 < m := by
    by_contra! he
    have hz : m = 0 := by omega
    have h := hb.1
    simp [b, hz] at h
  let A := (ds m).filter (fun d => ¬ r ∣ d)
  have hc : complete A := by
    by_cases h : r ∣ m
    · exact hm.2 r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hr.pos, Nat.le_of_dvd mp h⟩, hr, h⟩) hr5
    · have he : A = ds m := Finset.filter_true_of_mem fun d hd =>
        fun rd => h (rd.trans (Finset.mem_filter.mp hd).2.1)
      rw [he]
      exact hm.1
  obtain ⟨s, sp, sb⟩ := Nat.exists_prime_and_dvd (ne_of_gt hb.1)
  have st : t < s := by
    by_contra! h
    exact sp.ne_one (Nat.eq_one_of_dvd_coprimes hb.2 sb
      (Nat.dvd_factorial sp.pos h))
  have sm := sb.trans bm
  have sa : s ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨sp.pos, Nat.le_of_dvd mp sm⟩, sm, sp.prime.squarefree⟩, ?_⟩
    intro h
    rcases sp.eq_one_or_self_of_dvd r h with e | e <;> omega
  obtain ⟨S, sub, eq⟩ := hc t (st.le.trans (Finset.single_le_sum
    (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) sa))
  have ss : S ⊆ small a := by
    intro d hd
    obtain ⟨dm, rd⟩ := Finset.mem_filter.mp (sub hd)
    obtain ⟨di, dvd, sq⟩ := Finset.mem_filter.mp dm
    have dp := (Finset.mem_Icc.mp di).1
    have dt : d ≤ t := eq ▸ Finset.single_le_sum (f := fun x : ℕ => x)
      (fun _ _ => Nat.zero_le _) hd
    have db := (hb.2.of_dvd_right (Nat.dvd_factorial dp dt)).symm
    have dg : d ∣ g := db.dvd_of_dvd_mul_left (show d ∣ b*g by
      rw [show b*g = m from Nat.div_mul_cancel gd]
      exact dvd)
    have dar := (sq.dvd_pow_iff_dvd (by decide : 40 ≠ 0)).mp
      (show d ∣ (a*r)^40 from dg.trans (Nat.gcd_dvd_right _ _))
    have da := (hr.coprime_iff_not_dvd.mpr rd).symm.dvd_of_dvd_mul_right dar
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨dp, Nat.le_of_dvd ha da⟩, da⟩
  exact hs.not_ge (eq ▸ Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) ss)

theorem noFail {p : ℕ} (h : robust (p^2-1)) (f : fails p = true) : False := by
  rw [pow_two] at h
  simp only [fails, Bool.or_eq_true] at f
  rcases f with (((((((((f | f) | f) | f) | f) | f) | f) | f) | f) | f)
  · exact obstruction (a := 6) (r := 5) (t := 13) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 6) (r := 7) (t := 13) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 6) (r := 11) (t := 13) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 6) (r := 13) (t := 13) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 30) (r := 7) (t := 73) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 30) (r := 11) (t := 73) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 30) (r := 13) (t := 73) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 42) (r := 11) (t := 97) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 42) (r := 13) (t := 97) h (by decide) (by decide) (by decide) (by decide) (by decide) f
  · exact obstruction (a := 66) (r := 13) (t := 145) h (by decide) (by decide) (by decide) (by decide) (by decide) f


theorem checked (i : ℕ) (lo : 17476 ≤ i) (hi : i < 96228) : test i = true := by
  by_cases h0 : i < 21572
  · exact covers _ _ i row0 (by omega) (by norm_num; omega)
  by_cases h1 : i < 25668
  · exact covers _ _ i row1 (by omega) (by norm_num; omega)
  by_cases h2 : i < 29764
  · exact covers _ _ i row2 (by omega) (by norm_num; omega)
  by_cases h3 : i < 33860
  · exact covers _ _ i row3 (by omega) (by norm_num; omega)
  by_cases h4 : i < 37956
  · exact covers _ _ i row4 (by omega) (by norm_num; omega)
  by_cases h5 : i < 42052
  · exact covers _ _ i row5 (by omega) (by norm_num; omega)
  by_cases h6 : i < 46148
  · exact covers _ _ i row6 (by omega) (by norm_num; omega)
  by_cases h7 : i < 50244
  · exact covers _ _ i row7 (by omega) (by norm_num; omega)
  by_cases h8 : i < 54340
  · exact covers _ _ i row8 (by omega) (by norm_num; omega)
  by_cases h9 : i < 58436
  · exact covers _ _ i row9 (by omega) (by norm_num; omega)
  by_cases h10 : i < 62532
  · exact covers _ _ i row10 (by omega) (by norm_num; omega)
  by_cases h11 : i < 66628
  · exact covers _ _ i row11 (by omega) (by norm_num; omega)
  by_cases h12 : i < 70724
  · exact covers _ _ i row12 (by omega) (by norm_num; omega)
  by_cases h13 : i < 74820
  · exact covers _ _ i row13 (by omega) (by norm_num; omega)
  by_cases h14 : i < 78916
  · exact covers _ _ i row14 (by omega) (by norm_num; omega)
  by_cases h15 : i < 83012
  · exact covers _ _ i row15 (by omega) (by norm_num; omega)
  by_cases h16 : i < 87108
  · exact covers _ _ i row16 (by omega) (by norm_num; omega)
  by_cases h17 : i < 91204
  · exact covers _ _ i row17 (by omega) (by norm_num; omega)
  by_cases h18 : i < 95300
  · exact covers _ _ i row18 (by omega) (by norm_num; omega)
  exact covers _ _ i row19 (by omega) (by norm_num; omega)

theorem impossible (p q : ℕ) (lo : 104857 < p) (lt : p < q) (eq : p+q = 1154726)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (rp : robust (p^2-1)) (rq : robust (q^2-1)) : False := by
  have sieveP : Nat.Coprime p sieve := hp.coprime_iff_not_dvd.mpr (by
    rw [sieveEq, hp.dvd_factorial]
    omega)
  have sieveQ : Nat.Coprime q sieve := hq.coprime_iff_not_dvd.mpr (by
    rw [sieveEq, hq.dvd_factorial]
    omega)
  have op := hp.eq_two_or_odd
  have np : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with e | e <;> omega
  have nq : ¬ 3 ∣ q := fun h => by
    rcases hq.eq_one_or_self_of_dvd 3 h with e | e <;> omega
  have n3 : p % 6 ≠ 3 := fun h => np ⟨2*(p/6)+1, by omega⟩
  have n5 : p % 6 ≠ 5 := fun h => nq ⟨384907-2*(p/6), by omega⟩
  have pe : 6*(p/6)+1 = p := by omega
  have h := checked (p/6) (by omega) (by omega)
  simp only [test, pe, show 1154726-p = q by omega,
    Nat.coprime_iff_gcd_eq_one.mp (sieveP.mul_left sieveQ), beq_self_eq_true,
    Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  exact h.elim (noFail rp) (noFail rq)
end GSSplit

theorem Conjectures.Cuts.Refuteb720995f8df84f329b5a776c : ¬ (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
    ∀ k : ℕ, 20 ≤ k →
      let N := 2^k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ p q : ℕ, N/10<p ∧ p<q ∧ p+q=n ∧ Nat.Prime p ∧ Nat.Prime q ∧
          5≤(P (p^2-1)).card ∧ 5≤(P (q^2-1)).card ∧ R (p^2-1) ∧ R (q^2-1)) := by
  intro H
  obtain ⟨p,q,lo,lt,eq,hp,hq,_,_,rp,rq⟩ := H 20 le_rfl 1154726
    (by norm_num) (by norm_num) ⟨577363, by norm_num⟩
  exact GSSplit.impossible p q lo lt eq hp hq rp rq
