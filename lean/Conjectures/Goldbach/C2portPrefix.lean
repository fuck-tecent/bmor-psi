import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.FieldDivision

/-
Source mapping for Changlong Du, OurGoldbachProofs/char2-twin-primes-goldbach,
revision 2e6d1e78af486f51b2bc631ca56333f2388afceb, lean/SuperPolyChar2/Part63MovingSingular.lean.
SuperPolyChar2.Part63.movingPrefixProduct_ge_ninth maps to Conjectures.Goldbach.C2portPrefix.
The frozen finprod uses the membership condition of mem_movingPrimePrefix.
This independent proof handles the linear obstruction in PortPrefix.linear,
bounds each degree by counting monic coefficient vectors in PortPrefix.count,
and replaces prod_sigma_ge_ninth with PortPrefix.estimate and PortPrefix.geom.
Only Mathlib is imported. No upstream dependency code is incorporated.

MIT License

Copyright (c) 2026 Changlong Du

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

---

Upstream Attribution:

The upstream formalization in `lean/` builds on the `Char2Chowla` library from
`CappuChira/fq-char2-full-chowla-collapse` (MIT License, Copyright (c) 2026 CappuChira)
and Mathlib4 (Apache-2.0 License).

-/

namespace PortPrefix

theorem count (K : Type) [Field K] [Fintype K] (s : Finset (Polynomial K)) (j : ℕ)
    (hs : ∀ P ∈ s, P.Monic ∧ P.natDegree = j) : s.card ≤ Fintype.card K ^ j := by
  have hc : (Finset.univ : Finset (Fin j → K)).card = Fintype.card K ^ j := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  refine le_trans ?_ hc.le
  apply Finset.card_le_card_of_injOn (fun P (i : Fin j) => P.coeff i.val)
  · exact fun _ _ => Finset.mem_univ _
  · intro P hP Q hQ he
    obtain ⟨hp,dp⟩ := hs P hP
    obtain ⟨hq,dq⟩ := hs Q hQ
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rcases lt_trichotomy i j with h | rfl | h
    · exact congrFun he ⟨i,h⟩
    · exact (dp ▸ hp.coeff_natDegree : P.coeff i = 1).trans
        (dq ▸ hq.coeff_natDegree : Q.coeff i = 1).symm
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (dp.trans_lt h)).trans
        (Polynomial.coeff_eq_zero_of_natDegree_lt (dq.trans_lt h)).symm

end PortPrefix

namespace PortPrefix

open Polynomial

theorem linear (K : Type) [Field K] [Fintype K] [CharP K 2] (P h : Polynomial K)
    (hm : P.Monic) (hd : P.natDegree = 1)
    (ha : Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    (hn : ¬ P ∣ h) : 4 ≤ Fintype.card K := by
  have he : 2 ∣ Fintype.card K := (CharP.cast_eq_zero_iff K 2 _).mp (Nat.cast_card_eq_zero K)
  have hp : 0 < Fintype.card K := Fintype.card_pos
  by_contra hlt
  have hc : Fintype.card K = 2 := by omega
  have hu := (Nat.card_eq_two_iff' (0 : K)).mp (by rw [Nat.card_eq_fintype_card, hc])
  apply hn
  refine dvd_trans ?_ (ha hc)
  rw [hm.eq_X_add_C hd]
  by_cases h0 : P.coeff 0 = 0
  · rw [h0, C_0, add_zero]
    exact dvd_mul_right _ _
  · have h1 : P.coeff 0 = 1 := hu.unique h0 one_ne_zero
    rw [h1, C_1]
    exact dvd_mul_left _ _

end PortPrefix

open Finset
namespace PortPrefix

theorem geom (q : ℝ) (hq : 2 ≤ q) (d : ℕ) :
    (∑ j ∈ range (d+1), if 4 ≤ q^j then (q^j)/(q^j-1)^2 else 0) ≤ 8/9 := by
  have bound (n : ℕ) :
      (∑ j ∈ range n, if 4 ≤ q^j then (q^j)/(q^j-1)^2 else 0) +
        32 / (9 * max 4 (q^n)) ≤ 8/9 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, add_assoc]
      refine le_trans (add_le_add_right ?_ _) ih
      rw [pow_succ q n]
      by_cases h : 4 ≤ q^n
      · have hx : 0 < q^n := by linarith
        have hm : 2 * q^n ≤ q^n * q := by nlinarith
        rw [ite_eq_left h, max_eq_right h, max_eq_right (by linarith : 4 ≤ q^n*q)]
        have h1 : q^n/(q^n-1)^2 ≤ 16/(9*q^n) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by positivity)]
          nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 7*q^n-4 by linarith)]
        have h2 : 32/(9*(q^n*q)) ≤ 16/(9*q^n) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          linarith
        exact (add_le_add h1 h2).trans (by rw [← add_div]; norm_num)
      · rw [ite_eq_right h, zero_add, max_eq_left (le_of_not_ge h)]
        have hm := le_max_left (4 : ℝ) (q^n*q)
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hm := le_max_left (4 : ℝ) (q^(d+1))
  exact le_trans (le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))) (bound (d+1))

end PortPrefix

open Finset
namespace PortPrefix
noncomputable section
def loss (q : ℝ) (j : ℕ) := if 4 ≤ q^j then 1/(q^j-1)^2 else 0

theorem product_aux {α : Type} (s : Finset α) (f g : α → ℝ)
    (h : ∀ x ∈ s, 0 ≤ f x ∧ 0 ≤ g x ∧ 1 - g x ≤ f x) :
    1 - ∑ x ∈ s, g x ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hf,hg,hfg⟩ := h a (mem_insert_self _ _)
    have hs := fun x (hx : x ∈ s) => h x (mem_insert_of_mem hx)
    have hn : 0 ≤ ∑ x ∈ s, g x := sum_nonneg fun x hx => (hs x hx).2.1
    rw [sum_insert ha,prod_insert ha]
    by_cases hh : 0 ≤ 1 - ∑ x ∈ s, g x
    · have hm := mul_le_mul hfg (ih hs) hh hf
      nlinarith only [hm,mul_nonneg hg hn]
    · exact le_trans (by linarith) (mul_nonneg hf (prod_nonneg fun x hx => (hs x hx).1))

theorem estimate {α : Type} (d : ℕ) (q : ℝ) (deg : α → ℕ) (f : α → ℝ)
    (hgeom : (∑ j ∈ range (d+1), if 4 ≤ q^j then (q^j)/(q^j-1)^2 else 0) ≤ 8/9)
    (hdeg : ∀ x, f x ≠ 1 → deg x ≤ d)
    (hc : ∀ s : Finset α, ∀ j, (∀ x ∈ s, f x ≠ 1 ∧ deg x = j) → (s.card : ℝ) ≤ q^j)
    (h : ∀ x, f x ≠ 1 → 1 - loss q (deg x) ≤ f x) :
    1/9 ≤ ∏ᶠ x, f x := by
  classical
  by_cases hfin : (Function.mulSupport f).Finite
  case neg => rw [finprod_of_infinite_mulSupport hfin]; norm_num
  let s := hfin.toFinset
  have hs (x) (hx : x ∈ s) : f x ≠ 1 := hfin.mem_toFinset.mp hx
  rw [finprod_eq_prod_of_mulSupport_subset f (s := s) (fun _ hx => hfin.mem_toFinset.mpr hx)]
  have hl (j : ℕ) : 0 ≤ loss q j ∧ loss q j ≤ 1 := by
    unfold loss
    split
    · rename_i he
      have hp : 0 < q^j-1 := by linarith
      exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩
    · norm_num
  refine le_trans ?_ (product_aux s f (fun x => loss q (deg x)) (fun x hx => ?_))
  · have hm : ∀ x ∈ s, deg x ∈ range (d+1) :=
      fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hdeg x (hs x hx)))
    have ht : (∑ x ∈ s, loss q (deg x)) ≤ 8/9 := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine le_trans (sum_le_sum fun j _ => ?_) hgeom
      let t := s.filter fun x => deg x = j
      have hc' := hc t j fun x hx => ⟨hs x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      calc
        _ = ∑ _x ∈ t, loss q j := sum_congr rfl fun x hx => congrArg (loss q) (mem_filter.mp hx).2
        _ = (t.card:ℝ) * loss q j := by rw [sum_const,nsmul_eq_mul]
        _ ≤ q^j * loss q j := mul_le_mul_of_nonneg_right hc' (hl j).1
        _ = _ := by unfold loss; split <;> simp [div_eq_mul_inv]
    linarith
  · have ha := h x (hs x hx)
    obtain ⟨h1,h2⟩ := hl (deg x)
    exact ⟨by linarith,h1,ha⟩
end
end PortPrefix

open PortPrefix

theorem Conjectures.Goldbach.C2portPrefix : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    ∀ (d : ℕ) (h : Polynomial K), A h → 1/9 ≤ pref d h) := by
  classical
  intro K _ _ _ q A sigma pref d h ha
  let f := fun P : Polynomial K => if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then
    sigma (q^P.natDegree) (P ∣ h) else 1
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast Fintype.one_lt_card (α := K)
  have info (P : Polynomial K) (he : f P ≠ 1) :
      P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d := by
    by_contra hp
    exact he (ite_eq_right hp)
  apply PortPrefix.estimate d q Polynomial.natDegree f (geom q hq d)
  · exact fun P he => (info P he).2.2
  · intro s j hs
    have hc := PortPrefix.count K s j fun P hp => ⟨(info P (hs P hp).1).1, (hs P hp).2⟩
    unfold q
    exact_mod_cast hc
  · intro P he
    obtain ⟨hm,hi,hd⟩ := info P he
    have hpos := Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hi)
    have hx : 2 ≤ q^P.natDegree :=
      hq.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ q) (show 1 ≤ P.natDegree from hpos))
    unfold f
    rw [ite_eq_left ⟨hm,hi,hd⟩]
    unfold sigma loss
    by_cases hv : P ∣ h
    · rw [ite_eq_left hv]
      have hu : 1 ≤ q^P.natDegree / (q^P.natDegree-1) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      split
      · exact le_trans (sub_le_self _ (by positivity)) hu
      · simpa using hu
    · have hx4 : 4 ≤ q^P.natDegree := by
        by_cases h1 : P.natDegree = 1
        · rw [h1,pow_one]
          unfold q
          exact_mod_cast PortPrefix.linear K P h hm h1 ha hv
        · have hh : 2 ≤ P.natDegree := by omega
          exact le_trans (by nlinarith : 4 ≤ q^2) (pow_le_pow_right₀ (by linarith) hh)
      rw [ite_eq_right hv, ite_eq_left hx4]
