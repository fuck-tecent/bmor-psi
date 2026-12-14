import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Polynomial
namespace Weier25

set_option maxHeartbeats 1200000 in
lemma leading (a : ℤ) (ha : 300000 ≤ a) :
    ∃ x : ℤ, 0 < x ∧ x < a ∧ ¬ 3 ∣ x ∧ x ∣ 1232 ∧ IsCoprime (a-x) 30 := by
  have small (r : ℤ) (hr : 0 ≤ r) (hs : r < 30) :
      ∃ x : ℤ, 0 < x ∧ x ≤ 77 ∧ ¬ 3 ∣ x ∧ x ∣ 1232 ∧ (r-x).gcd 30 = 1 := by
    interval_cases r
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨8, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨77, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨16, by decide⟩
  obtain ⟨x,hx,hb,h3,hd,hg⟩ := small ((a - 30 * (a / 30))) (by omega) (by omega)
  refine ⟨x,hx,by omega,h3,hd,?_⟩
  have he : a-x = (a - 30 * (a / 30)) - x + a / 30 * 30 := by omega
  rw [he]
  exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).add_mul_right_left _

lemma constSplit (a : ℤ) (ha : 300000 ≤ a) :
    ∃ x : ℤ, 0 < x ∧ x < a ∧ 3 ∣ x ∧ 5 ∣ a-x ∧ ¬ 9 ∣ x ∧ ¬ 25 ∣ a-x ∧ IsCoprime x 1232 := by
  let t := (2 * (a-5-8625)) - 25 * ((2 * (a-5-8625)) / 25)
  refine ⟨1 + (7 + 9*t) * 1232, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t; omega
  · unfold t; omega
  · omega
  · unfold t; omega
  · omega
  · unfold t; omega
  · exact (isCoprime_one_left).add_mul_right_left _

lemma innerSplit (a : ℤ) (ha : 300000 ≤ a) :
    ∃ x : ℤ, 0 < x ∧ x < a ∧ 3 ∣ x ∧ 5 ∣ a-x ∧ a-x ∣ 30 := by
  by_cases h : 3 ∣ a
  · refine ⟨a-15, by omega, by omega, by omega, by omega, ?_⟩
    rw [sub_sub_cancel]; decide
  by_cases j : 3 ∣ a-5
  · refine ⟨a-5, by omega, by omega, j, by omega, ?_⟩
    rw [sub_sub_cancel]; decide
  refine ⟨a-10, by omega, by omega, by omega, by omega, ?_⟩
  rw [sub_sub_cancel]; decide

lemma crit {p : ℤ} (hp : Prime p) {n : ℕ} (hn : 0 < n) {g : Polynomial ℤ}
    (hd : g.natDegree = n) (hl : ¬ p ∣ g.coeff n)
    (hi : ∀ i, i < n → p ∣ g.coeff i) (hz : ¬ p^2 ∣ g.coeff 0)
    (hu : ∀ d : ℤ, (∀ i, d ∣ g.coeff i) → IsUnit d) : Irreducible g := by
  subst n
  refine irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    ?_ ?_ (natDegree_pos_iff_degree_pos.mp hn) ?_ ?_
  · rwa [Ideal.mem_span_singleton, ← coeff_natDegree]
  · intro i h
    rw [Ideal.mem_span_singleton]
    exact hi i (coe_lt_degree.mp h)
  · rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  · rw [isPrimitive_iff_isUnit_of_C_dvd]
    exact fun d h => hu d ((C_dvd_iff_dvd_coeff _ _).mp h)

lemma unitZ {p : Polynomial ℤ} (h : IsUnit p) : p = 1 ∨ p = -1 := by
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp h
  rcases Int.isUnit_iff.mp ha with rfl|rfl <;> simp

lemma atom {p : Polynomial ℤ} (hp : Irreducible p) :
    ¬ (p = 1 ∨ p = -1) ∧
    ∀ a b : Polynomial ℤ, (a.coeff 1 = 0 ∧ a.coeff 3 = 0) →
      (b.coeff 1 = 0 ∧ b.coeff 3 = 0) → p = a*b →
      (a = 1 ∨ a = -1) ∨ (b = 1 ∨ b = -1) := by
  constructor
  · rintro (rfl|rfl) <;> apply hp.not_isUnit <;> simp
  · intro a b _ _ e
    exact (hp.2 e).imp unitZ unitZ

end Weier25
open Weier25

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.AntoPolyWeierstrassTwoFiveSemidomainConjecture : (by
  classical
  exact
    let inR25 : Polynomial ℤ → Prop := fun f => f.coeff 1 = 0 ∧ f.coeff 3 = 0
    let isUnit25 : Polynomial ℤ → Prop := fun u => u = 1 ∨ u = -1
    let isIrred25 : Polynomial ℤ → Prop := fun g =>
      inR25 g ∧ ¬ isUnit25 g ∧
      ∀ a b : Polynomial ℤ, inR25 a → inR25 b → g = a * b → (isUnit25 a ∨ isUnit25 b)
    ∀ n : ℕ, 4 ≤ n → ∃ H₀ : ℕ, ∀ f : Polynomial ℤ,
      inR25 f → f.natDegree = n →
      (∀ k : ℕ, k ≤ n → k ≠ 1 → k ≠ 3 → (H₀ : ℤ) ≤ f.coeff k) →
      ∃ g h : Polynomial ℤ,
        isIrred25 g ∧ isIrred25 h ∧ g.natDegree = n ∧ h.natDegree = n ∧
        (∀ k : ℕ, k ≤ n → k ≠ 1 → k ≠ 3 → 0 < g.coeff k ∧ 0 < h.coeff k) ∧ g + h = f) := by
  classical
  intro inR25 isUnit25 isIrred25 n hn
  refine ⟨300000, ?_⟩
  intro f hf hd hb
  change f.coeff 1 = 0 ∧ f.coeff 3 = 0 at hf
  change ∀ k : ℕ, k ≤ n → k ≠ 1 → k ≠ 3 → (300000 : ℤ) ≤ f.coeff k at hb
  obtain ⟨u,hu,hu',hu3,huD,huC⟩ := leading _ (hb n le_rfl (by omega) (by omega))
  obtain ⟨v,hv,hv',hv3,hv5,hv9,hv25,hvC⟩ := constSplit _ (hb 0 (by omega) (by decide) (by decide))
  have mid (i : ℕ) : ∃ x : ℤ, 3 ∣ x ∧ 5 ∣ f.coeff i-x ∧
      (i ≠ 1 → i ≠ 3 → i ≤ n → 0 < x ∧ x < f.coeff i ∧ f.coeff i-x ∣ 30) ∧
      (i = 1 ∨ i = 3 → x = 0) := by
    by_cases wh : i = 1 ∨ i = 3
    · have hz : f.coeff i = 0 := by rcases wh with rfl|rfl; exact hf.1; exact hf.2
      exact ⟨0,dvd_zero _,by rw [hz,sub_zero]; exact dvd_zero _,by omega,fun _ => rfl⟩
    by_cases hi : i ≤ n
    · obtain ⟨x,hx,hx',h3,h5,he⟩ := innerSplit _ (hb i hi (by omega) (by omega))
      exact ⟨x,h3,h5,fun _ _ _ => ⟨hx,hx',he⟩,fun h => (wh h).elim⟩
    have hz := coeff_eq_zero_of_natDegree_lt (p := f) (show f.natDegree < i by omega)
    exact ⟨0,dvd_zero _,by rw [hz,sub_zero]; exact dvd_zero _,by omega,fun _ => rfl⟩
  choose m hm using mid
  let b := fun i : ℕ => if i = n then u else if i = 0 then v else m i
  let g : Polynomial ℤ := ∑ i ∈ Finset.range (n+1), C (b i) * X^i
  let h := f - g
  have gc (i : ℕ) : g.coeff i = if i ≤ n then b i else 0 := by
    simp [g,Finset.sum_ite_eq]
  have hc (i : ℕ) : h.coeff i = f.coeff i - g.coeff i := coeff_sub _ _ _
  have gn : g.coeff n = u := by simp [gc,b]
  have gz : g.coeff 0 = v := by simp [gc,b,show 0 ≠ n by omega]
  have gi (i : ℕ) (hi : 0 < i) (hj : i < n) : g.coeff i = m i := by
    simp [gc,b,hj.le,hj.ne,hi.ne']
  have gd : g.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by omega)
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [gc, ite_eq_right (by omega)]
  have hh : h.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hc]; omega)
    exact (natDegree_sub_le _ _).trans (by simp [gd,hd])
  have gr : inR25 g := by
    constructor
    · rw [gi 1 (by decide) (by omega)]; exact (hm 1).2.2.2 (Or.inl rfl)
    · rw [gi 3 (by decide) (by omega)]; exact (hm 3).2.2.2 (Or.inr rfl)
  have hr : inR25 h := by
    constructor
    · rw [hc,hf.1,gr.1,sub_zero]
    · rw [hc,hf.2,gr.2,sub_zero]
  have ig : Irreducible g := by
    refine crit (p := 3) (by decide) (by omega) gd (by rw [gn]; exact hu3) ?_ ?_ ?_
    · intro i hi
      by_cases he : i = 0
      · rw [he,gz]; exact hv3
      rw [gi i (by omega) hi]; exact (hm i).1
    · rw [gz]; exact hv9
    · intro d hs
      exact hvC.isUnit_of_dvd' (gz ▸ hs 0) ((show d ∣ u by rw [← gn]; exact hs n).trans huD)
  have ih : Irreducible h := by
    refine crit (p := 5) (by decide) (by omega) hh ?_ ?_ ?_ ?_
    · rw [hc,gn]
      exact fun e => (show Prime (5 : ℤ) by decide).not_unit
        (huC.isUnit_of_dvd' e (by decide))
    · intro i hi
      rw [hc]
      by_cases he : i = 0
      · rw [he,gz]; exact hv5
      rw [gi i (by omega) hi]; exact (hm i).2.1
    · rw [hc,gz]; exact hv25
    · intro d hs
      have h1 := hs n
      have h2 := hs 2
      rw [hc,gn] at h1
      rw [hc,gi 2 (by decide) (by omega)] at h2
      exact huC.isUnit_of_dvd' h1 (h2.trans ((hm 2).2.2.1 (by decide) (by decide) (by omega)).2.2)
  refine ⟨g,h,⟨gr,atom ig⟩,⟨hr,atom ih⟩,gd,hh,?_,add_sub_cancel _ _⟩
  intro k hk hk1 hk3
  rw [hc]
  by_cases he : k = 0
  · rw [he,gz]; omega
  by_cases ht : k = n
  · rw [ht,gn]; omega
  rw [gi k (by omega) (by omega)]
  obtain ⟨hp,hq,_⟩ := (hm k).2.2.1 hk1 hk3 hk
  omega
