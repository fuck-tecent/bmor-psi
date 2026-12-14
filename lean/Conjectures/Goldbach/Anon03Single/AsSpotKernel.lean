import Conjectures.Goldbach.Anon03Single.AsSpotTuple

/- SPDX-License-Identifier: Apache-2.0
Adapted from ChowlaMajor.sum_prodSet_mult in Goldbach-Proofs. We keep tuples
as indices, since replacing one pool can destroy disjointness. -/
namespace ASingle.MA.Spot
open Finset Complex GoldbachQuasiRh
open scoped Classical ComplexConjugate
noncomputable section
variable {k : ℕ}

def enlarge (P : PrimePoolData k) (i : Fin k) (S : Finset ℕ) (j : Fin k) :=
  if j = i then S else P.pool j

theorem sub {P : PrimePoolData k} {i : Fin k} {S : Finset ℕ}
    (h : P.pool i ⊆ S) :
    Fintype.piFinset P.pool ⊆ Fintype.piFinset (enlarge P i S) := by
  intro x hx
  refine Fintype.mem_piFinset.mpr fun j => ?_
  have hj := Fintype.mem_piFinset.mp hx j
  unfold enlarge
  split
  · subst j
    exact h hj
  · exact hj

private theorem freq_sub (t u : ℝ) (x : Fin k → ℕ) (hx : 0 < ∏ i, x i) :
    freq t x * conj (freq u x) = freq (t-u) x := by
  have hpos : ((∏ i, x i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hconj : conj (((∏ i, x i : ℕ) : ℂ)^((u:ℂ)*I)) =
      ((∏ i, x i : ℕ) : ℂ)^(-((u:ℂ)*I)) := by
    have he := Complex.cpow_conj ((∏ i, x i : ℕ) : ℂ) ((u:ℂ)*I)
      (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
    simpa using he.symm
  unfold freq
  rw [hconj, ← Complex.cpow_add _ _ hpos, Complex.ofReal_sub, sub_mul, sub_eq_add_neg]

private def F (v : ℝ) (n : ℕ) : ℂ := (n:ℂ)^((v:ℂ)*I) / (n:ℂ)

private theorem F_prod (v : ℝ) (x : Fin k → ℕ) (T : Finset (Fin k)) :
    F v (∏ i ∈ T, x i) = ∏ i ∈ T, F v (x i) := by
  induction T using Finset.induction_on with
  | empty => simp [F]
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, ← ih]
    unfold F
    rw [Nat.cast_mul, ← Complex.ofReal_natCast (x i), ← Complex.ofReal_natCast (∏ j ∈ T, x j),
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

private theorem F_bound (v : ℝ) (S : Finset ℕ) (hs : ∀ p ∈ S, 0 < p) :
    ‖∑ p ∈ S, F v p‖ ≤ ∑ p ∈ S, (1:ℝ)/p := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  unfold F
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (hs p hp)]
  simp

private theorem gram_eq (P : PrimePoolData k) (J : Fin k → Finset ℕ)
    (hJ : ∀ i, ∀ n ∈ J i, 0 < n) (t u : ℝ) :
    ∑ x ∈ Fintype.piFinset J, (mass P x : ℂ) * (freq t x * conj (freq u x)) =
      (∏ i, ∑ p ∈ J i, F (t-u) p) / ((∏ i, P.V i : ℝ) : ℂ) := by
  rw [prod_univ_sum J (fun _ p => F (t-u) p), sum_div]
  refine sum_congr rfl fun x hx => ?_
  have hx' : 0 < ∏ i, x i :=
    prod_pos fun i _ => hJ i (x i) (Fintype.mem_piFinset.mp hx i)
  rw [freq_sub t u x hx', ← F_prod]
  unfold mass F freq
  rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

theorem gram {P : PrimePoolData k} {i : Fin k} {S : Finset ℕ}
    (hV : ∀ j, P.V j = ∑ p ∈ P.pool j, (1:ℝ)/p) (hV₀ : (1/8:ℝ) ≤ P.V i)
    (hs : ∀ p ∈ S, 0 < p) {t u B : ℝ}
    (hB : ‖∑ p ∈ S, (p:ℂ)^(((t-u:ℝ):ℂ)*I) / (p:ℂ)‖ ≤ B) :
    ‖∑ x ∈ Fintype.piFinset (enlarge P i S), (mass P x : ℂ) *
      (freq t x * conj (freq u x))‖ ≤ 8 * B := by
  have hJ (j) : ∀ p ∈ enlarge P i S j, 0 < p := by
    unfold enlarge
    split
    · exact hs
    · exact fun p hp => (P.prime_mem j p hp).pos
  have hVp : 0 < ∏ j, P.V j := prod_pos fun j _ => P.V_pos j
  have hB' : 0 ≤ B := (norm_nonneg _).trans hB
  rw [gram_eq P _ hJ, norm_div, Complex.norm_real, Real.norm_of_nonneg hVp.le,
    div_le_iff₀ hVp, norm_prod, ← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ P.V (mem_univ i)]
  have herase : (∏ j ∈ univ.erase i, ‖∑ p ∈ enlarge P i S j, F (t-u) p‖) ≤
      ∏ j ∈ univ.erase i, P.V j := by
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
    rw [enlarge, ite_eq_right (mem_erase.mp hj).1, hV]
    exact F_bound _ _ (fun p hp => (P.prime_mem j p hp).pos)
  rw [show enlarge P i S i = S by simp [enlarge], mul_left_comm (8*B)]
  refine mul_le_mul herase ?_ (norm_nonneg _) (prod_nonneg fun j _ => (P.V_pos j).le)
  refine hB.trans ?_
  nlinarith

theorem gram_diag {P : PrimePoolData k} {i : Fin k} {S : Finset ℕ}
    (hV : ∀ j, P.V j = ∑ p ∈ P.pool j, (1:ℝ)/p) (hV₀ : (1/8:ℝ) ≤ P.V i)
    (hs : ∀ p ∈ S, 0 < p) {t u L : ℝ} (hL : ∑ p ∈ S, (1:ℝ)/p ≤ 2*L) :
    ‖∑ x ∈ Fintype.piFinset (enlarge P i S), (mass P x : ℂ) *
      (freq t x * conj (freq u x))‖ ≤ 16 * L := by
  have h := gram (t := t) (u := u) hV hV₀ hs ((F_bound (t-u) S hs).trans hL)
  exact h.trans_eq (by ring)

end
end ASingle.MA.Spot
