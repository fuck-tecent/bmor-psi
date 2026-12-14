import Conjectures.Goldbach.Ogp13AlgebraicDecomposition.SzArithmetic

namespace Od13

open Polynomial

noncomputable def val (α : ℂ) (u : List ℤ) :=
  ∑ i ∈ Finset.range u.length, ((List.getD u i 0 : ℤ) : ℂ) * α^i

noncomputable def poly (u : List ℤ) :=
  ∑ i ∈ Finset.range u.length, Polynomial.C ((List.getD u i 0 : ℤ) : ℚ) * Polynomial.X^i

private def scan (P : List ℤ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => if P.getD i 0 = 0 then a else i) n

def k (P : List ℤ) : ℕ := scan P P.length

def h (P : List ℤ) : ℤ := P.getD (k P) 0

theorem pr_k : Primrec k := by
  have hs : Primrec₂ (fun (P : List ℤ) (w : ℕ × ℕ) =>
      if P.getD w.1 0 = 0 then w.2 else w.1) := by
    apply Primrec.ite
    · exact Primrec.eq.comp ((Primrec.list_getD (0 : ℤ)).comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (.const 0)
    · exact Primrec.snd.comp Primrec.snd
    · exact Primrec.fst.comp Primrec.snd
  exact Primrec.nat_rec' Primrec.list_length (Primrec.const 0) hs

theorem pr_h : Primrec h :=
  (Primrec.list_getD (0 : ℤ)).comp Primrec.id pr_k

private noncomputable def comb (n : ℕ) (f : ℕ → ℤ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range n, C (f i : ℚ) * X^i

private theorem coeff_comb (n : ℕ) (f : ℕ → ℤ) (j : ℕ) :
    (comb n f).coeff j = if j < n then (f j : ℚ) else 0 := by
  simp [comb]

private theorem eval_comb (n : ℕ) (f : ℕ → ℤ) (α : ℂ) :
    aeval α (comb n f) = ∑ i ∈ Finset.range n, (f i : ℂ) * α^i := by
  simp [comb, map_sum]

private theorem coeff_poly (P : List ℤ) (i : ℕ) :
    (poly P).coeff i = (P.getD i 0 : ℚ) := by
  change (comb P.length (fun j => P.getD j 0)).coeff i = _
  rw [coeff_comb]
  split
  · rfl
  · rename_i hi
    rw [List.getD_eq_default P 0 (le_of_not_gt hi), Int.cast_zero]

private theorem eval_poly (P : List ℤ) (α : ℂ) :
    aeval α (poly P) = val α P :=
  eval_comb P.length (fun j => P.getD j 0) α

private theorem scan_spec (P : List ℤ) (n : ℕ) :
    scan P n ≤ (poly P).natDegree ∧ ∀ i < n, P.getD i 0 ≠ 0 → i ≤ scan P n := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    change (if P.getD n 0 = 0 then scan P n else n) ≤ (poly P).natDegree ∧
      ∀ i < n+1, P.getD i 0 ≠ 0 → i ≤ (if P.getD n 0 = 0 then scan P n else n)
    by_cases hn : P.getD n 0 = 0
    · rw [ite_eq_left hn]
      refine ⟨ih.1, ?_⟩
      intro i hi hne
      exact ih.2 i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by rintro rfl; contradiction)) hne
    · rw [ite_eq_right hn]
      refine ⟨?_, fun i hi _ => Nat.le_of_lt_succ hi⟩
      by_contra! hlt
      have hzero := coeff_eq_zero_of_natDegree_lt hlt
      rw [coeff_poly, Int.cast_eq_zero] at hzero
      exact hn hzero

theorem k_eq (P : List ℤ) : k P = (poly P).natDegree := by
  obtain ⟨hlo, hhi⟩ := scan_spec P P.length
  refine le_antisymm hlo (natDegree_le_iff_coeff_eq_zero.mpr ?_)
  intro i hi
  rw [coeff_poly, Int.cast_eq_zero]
  by_cases hi' : i < P.length
  · by_contra hne
    exact (not_le_of_gt hi) (hhi i hi' hne)
  · exact List.getD_eq_default P 0 (le_of_not_gt hi')

variable {P : List ℤ} {α : ℂ}

theorem k_pos (hi : Irreducible (poly P)) : 0 < k P := by
  rw [k_eq]
  exact hi.natDegree_pos

theorem h_ne (hi : Irreducible (poly P)) : h P ≠ 0 := by
  intro hz
  apply (leadingCoeff_ne_zero.mpr hi.ne_zero)
  rw [← coeff_natDegree, ← k_eq, coeff_poly]
  exact Int.cast_eq_zero.mpr hz

theorem basis_iff (hi : Irreducible (poly P)) (hz : val α P = 0) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range (k P), (f i : ℂ) * α^i) = 0 ↔ ∀ i < k P, f i = 0 := by
  constructor
  · intro hsum
    let Q := comb (k P) f
    have hd : poly P ∣ Q :=
      (hi.dvd_iff_aeval_eq_zero ((eval_poly P α).trans hz)).mp
        ((eval_comb (k P) f α).trans hsum)
    have hQ : Q = 0 := by
      by_contra hne
      have hle : k P ≤ Q.natDegree := by
        rw [k_eq]
        exact natDegree_le_of_dvd hd hne
      apply (leadingCoeff_ne_zero.mpr hne)
      rw [← coeff_natDegree]
      exact (coeff_comb _ f _).trans (ite_eq_right (not_lt_of_ge hle))
    intro i hi
    have hh := coeff_comb (k P) f i
    change Q.coeff i = _ at hh
    rw [hQ, coeff_zero, ite_eq_left hi] at hh
    exact Int.cast_eq_zero.mp hh.symm
  · intro hf
    exact Finset.sum_eq_zero fun i hi => by rw [hf i (Finset.mem_range.mp hi), Int.cast_zero, zero_mul]

theorem shift (hz : val α P = 0) :
    (h P : ℂ) * α^(k P) = -∑ i ∈ Finset.range (k P), (P.getD i 0 : ℂ) * α^i := by
  have H : poly P = comb (k P + 1) (fun i => P.getD i 0) := by
    simpa only [comb, k_eq, coeff_poly] using (poly P).as_sum_range_C_mul_X_pow
  rw [← eval_poly, H, eval_comb, Finset.sum_range_succ] at hz
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)

end Od13
