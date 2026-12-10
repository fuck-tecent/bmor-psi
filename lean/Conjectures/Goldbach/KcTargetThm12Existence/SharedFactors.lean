import Mathlib

open scoped BigOperators

namespace KCSevenMinor

/-- The four factors of the common column label in (C.15). -/
theorem shared_divisor_split {c d d' a a' : ℕ} (hc : Squarefree c) (hd : d * a = c)
    (hd' : d' * a' = c) :
    let g := d.gcd d'
    let e := d / g
    let e' := d' / g
    let s := a.gcd a'
    d = g * e ∧ d' = g * e' ∧ a = e' * s ∧ a' = e * s ∧ c = g * e * e' * s ∧
    g.Coprime e ∧ g.Coprime e' ∧ g.Coprime s ∧ e.Coprime e' ∧ e.Coprime s ∧ e'.Coprime s := by
  let g := d.gcd d'
  let e := d / g
  let e' := d' / g
  let s := a.gcd a'
  change d = g * e ∧ d' = g * e' ∧ a = e' * s ∧ a' = e * s ∧ c = g * e * e' * s ∧
    g.Coprime e ∧ g.Coprime e' ∧ g.Coprime s ∧ e.Coprime e' ∧ e.Coprime s ∧ e'.Coprime s
  have hdn : d ≠ 0 := by
    rintro rfl
    exact hc.ne_zero (by simpa using hd.symm)
  have hdn' : d' ≠ 0 := by
    rintro rfl
    exact hc.ne_zero (by simpa using hd'.symm)
  have hg : 0 < g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hdn)
  have hge : d = g * e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')).symm
  have hge' : d' = g * e' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')).symm
  have he' : 0 < e' := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hdn' (by simpa [h] using hge')
  have hcop : e.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
  have ha : e * a = e' * a' := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa only [← mul_assoc, ← hge, ← hge'] using hd.trans hd'.symm
  have hdiv : e' ∣ a := (hcop.symm.dvd_mul_left).mp ⟨a', ha⟩
  let s' := a / e'
  have has : a = e' * s' := (Nat.mul_div_cancel' hdiv).symm
  have has' : a' = e * s' := by
    apply Nat.eq_of_mul_eq_mul_left he'
    calc
      e' * a' = e * a := ha.symm
      _ = e' * (e * s') := by rw [has]; ac_rfl
  have hs : s = s' := by
    dsimp only [s]
    rw [has, has', Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
  rw [← hs] at has has'
  have hc' : c = g * e * e' * s := by
    rw [← hd, hge, has, mul_assoc (g * e)]
  have hsq : Squarefree (g * e * e' * s) := hc' ▸ hc
  obtain ⟨hss, hgee', _⟩ := Nat.squarefree_mul_iff.mp hsq
  obtain ⟨hgee, hgepair, _⟩ := Nat.squarefree_mul_iff.mp hgee'
  obtain ⟨hges, he'''⟩ := Nat.coprime_mul_iff_left.mp hss
  have hge'pair := Nat.coprime_mul_iff_left.mp hgee
  have hspair := Nat.coprime_mul_iff_left.mp hges
  exact ⟨hge, hge', has, has', hc', Nat.coprime_of_squarefree_mul hgepair,
    hge'pair.1, hspair.1, hcop, hspair.2, he'''⟩

/-- The quotients by the common active product use exactly the changed intervals. -/
theorem interval_product_quotients {ι : Type*} (I : Finset ι) (f f' : ι → ℕ)
    (hf : ∀ i ∈ I, (f i).Prime) (hf' : ∀ i ∈ I, (f' i).Prime)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, f i = f' j → i = j) :
    let a := ∏ i ∈ I, f i
    let a' := ∏ i ∈ I, f' i
    a.gcd a' = (∏ i ∈ I with f i = f' i, f i) ∧
    a / a.gcd a' = (∏ i ∈ I with f i ≠ f' i, f i) ∧
    a' / a.gcd a' = (∏ i ∈ I with f i ≠ f' i, f' i) := by
  let same := I.filter fun i => f i = f' i
  let changed := I.filter fun i => f i ≠ f' i
  let s := ∏ i ∈ same, f i
  let e := ∏ i ∈ changed, f i
  let e' := ∏ i ∈ changed, f' i
  let a := ∏ i ∈ I, f i
  let a' := ∏ i ∈ I, f' i
  change a.gcd a' = s ∧ a / a.gcd a' = e ∧ a' / a.gcd a' = e'
  have ha : a = s * e := (Finset.prod_filter_mul_prod_filter_not I (fun i => f i = f' i) f).symm
  have hs : (∏ i ∈ same, f' i) = s := Finset.prod_congr rfl fun i hi =>
    (Finset.mem_filter.mp hi).2.symm
  have ha' : a' = s * e' := by
    calc
      a' = (∏ i ∈ same, f' i) * e' :=
        (Finset.prod_filter_mul_prod_filter_not I (fun i => f i = f' i) f').symm
      _ = s * e' := congrArg (· * e') hs
  have hcop : e.Coprime e' := by
    refine Nat.Coprime.prod_left fun i hi => Nat.Coprime.prod_right fun j hj => ?_
    obtain ⟨hiI, hine⟩ := Finset.mem_filter.mp hi
    have hjI := (Finset.mem_filter.mp hj).1
    refine (Nat.coprime_primes (hf i hiI) (hf' j hjI)).mpr (fun h => ?_)
    have hij := hcross i hiI j hjI h
    subst j
    exact hine h
  have hpos : 0 < s := Finset.prod_pos fun i hi => (hf i (Finset.mem_filter.mp hi).1).pos
  have hgcd : a.gcd a' = s := by
    rw [ha, ha', Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  refine ⟨hgcd, ?_, ?_⟩
  · rw [hgcd, ha, Nat.mul_div_cancel_left _ hpos]
  · rw [hgcd, ha', Nat.mul_div_cancel_left _ hpos]

end KCSevenMinor
