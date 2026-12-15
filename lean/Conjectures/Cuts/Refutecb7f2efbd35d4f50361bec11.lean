import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace HalvingObstruction

open scoped NumberTheorySymbols
open ZMod jacobiSym

private theorem smallFactor {r : ℕ} (hr : r.Prime) (hb : r ≤ 28) :
    r ∣ 892371480 := by
  have tab : ∀ i : Fin 29, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨
      i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨ i.val = 23 := by decide
  have h := tab ⟨r, by omega⟩ hr
  change r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨
      r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem factorEq {p q r : ℕ} (hp : Odd p) (hq : Odd q)
    (hs : p + q = 892371480) (hr : r.Prime) (hb : r ≤ 28) :
    J(r | p) = J(r | q) := by
  have op := Nat.odd_iff.mp hp
  have oq := Nat.odd_iff.mp hq
  by_cases he : r = 2
  · subst r
    rw [Nat.cast_ofNat, jacobiSym.at_two hp, jacobiSym.at_two hq,
      χ₈_nat_eq_if_mod_eight, χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hor := hr.odd_of_ne_two he
  have hro := Nat.odd_iff.mp hor
  have hc : -(p : ℤ) ≡ (q : ℤ) [ZMOD (r : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add, add_comm, ← Nat.cast_add, hs]
    exact_mod_cast smallFactor hr hb
  have hj : J(q | r) = J(-(p : ℤ) | r) := jacobiSym.mod_left' hc.symm
  rw [← quadratic_reciprocity_if hro op, ← quadratic_reciprocity_if hro oq,
    hj, jacobiSym.neg _ hor, χ₄_nat_eq_if_mod_four]
  split_ifs <;> omega

private theorem same {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hs : p + q = 892371480) (a : ℕ) :
    0 < a → a ≤ 28 → J(a | p) = J(a | q) := by
  induction a using induction_on_primes with
  | zero => intro h; omega
  | one => simp
  | prime_mul r a hr ih =>
    intro hpos hle
    have ha : 0 < a := Nat.pos_of_mul_pos_left hpos
    have hrb := (Nat.le_of_dvd hpos (dvd_mul_right r a)).trans hle
    have hab := (Nat.le_of_dvd hpos (dvd_mul_left a r)).trans hle
    rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left,
      factorEq hp hq hs hr hrb, ih ha hab]

private theorem rootValue {p t u : ℕ} (hp : p.Prime) (ht : 2 ≤ t)
    (hlt : t ≤ p) (hu : (u^2+t) % p = 1) : J(-((t-1 : ℕ) : ℤ) | p) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : ((t-1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < t-1) hd
    omega
  rw [← legendreSym.to_jacobiSym]
  apply (legendreSym.eq_one_iff p (by simpa using hz)).mpr
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hu
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hcast
  refine ⟨(u : ZMod p), ?_⟩
  rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by omega : 1 ≤ t),
    Nat.cast_one, neg_sub, ← sq, sub_eq_iff_eq_add]
  exact hcast.symm

private theorem impossible {p q t u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : p + q = 892371480) (hpl : 29 < p) (hql : 29 < q)
    (ht : 2 ≤ t) (htb : t ≤ 29) (hu : (u^2+t) % p = 1) (hv : (v^2+t) % q = 1) :
    False := by
  have op := hp.odd_of_ne_two (by omega)
  have oq := hq.odd_of_ne_two (by omega)
  have h1 := rootValue hp ht (by omega) hu
  have h2 := rootValue hq ht (by omega) hv
  rw [jacobiSym.neg _ op, same op oq hs (t-1) (by omega) (by omega),
    χ₄_nat_eq_if_mod_four] at h1
  rw [jacobiSym.neg _ oq, χ₄_nat_eq_if_mod_four] at h2
  have := Nat.odd_iff.mp op
  have ho := Nat.odd_iff.mp oq
  rcases Nat.odd_mod_four_iff.mp this with hp4 | hp4 <;>
    rcases Nat.odd_mod_four_iff.mp ho with hq4 | hq4 <;>
    simp [hp4, hq4, this, ho] at h1 h2 <;> omega

end HalvingObstruction

theorem Conjectures.Cuts.Refutecb7f2efbd35d4f50361bec11 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let H := fun t r : ℕ => ∃ u a b : ℕ, u < r ∧ a < r ∧ b < r ∧
        (u^2+t) % r = 1 ∧ a^2 % r=u ∧ b^2 % r=(u+1) % r
      ∃ t ∈ Finset.Icc 2 k, 3*k ≤ (P.filter (fun p =>
        k < p ∧ 2*p<n ∧ n-p ∈ P ∧ H t p ∧ H t (n-p))).card) := by
  intro hall
  classical
  have hlog : Nat.log 2 892371480 = 29 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num
  have h := hall 892371480 (by omega) ⟨446185740, by omega⟩
  dsimp only at h
  rw [hlog] at h
  obtain ⟨t, ht, hc⟩ := h
  obtain ⟨htl, htu⟩ := Finset.mem_Icc.mp ht
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 3*29) hc)
  obtain ⟨hp', hpl, hlt, hq', hu, hv⟩ := Finset.mem_filter.mp hp
  obtain ⟨u, a, b, _, _, _, hu, _⟩ := hu
  obtain ⟨v, c, d, _, _, _, hv, _⟩ := hv
  exact HalvingObstruction.impossible (Finset.mem_filter.mp hp').2.2
    (Finset.mem_filter.mp hq').2.2 (by omega) hpl (by omega) htl htu hu hv
