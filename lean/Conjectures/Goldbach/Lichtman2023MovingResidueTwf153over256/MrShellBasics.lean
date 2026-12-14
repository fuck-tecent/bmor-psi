import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformPrimesApBeyondRoot.EndCoarse

/-! From a signed residue class to a natural representative, and a short initial interval
estimate for the triply factorable weight. The signed progression sum is
ABL.original from AssingBlomerLi2021UniformPrimesApBeyondRoot. -/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter ArithmeticFunction
open scoped Classical

namespace MR.Completion

def allMods (Q : ℝ) (a : ℤ) :=
  (Ioc 0 ⌊Q⌋₊).filter fun q => q.Coprime a.natAbs

def amount (Q : ℝ) (a : ℤ) (lam : ℕ → ℝ) (l u : ℕ) : ℝ :=
  ∑ q ∈ allMods Q a, lam q * ABL.original a q l u

lemma original_add (a : ℤ) (q : ℕ) {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) :
    ABL.original a q l m + ABL.original a q m u = ABL.original a q l u := by
  have hd : Disjoint (Ioc l m) (Ioc m u) := by
    refine disjoint_left.mpr fun n hn hn' => ?_
    exact (not_lt.mpr (mem_Ioc.mp hn).2) (mem_Ioc.mp hn').1
  unfold ABL.original
  rw [← sum_union hd, Ioc_union_Ioc_eq_Ioc hl hu]

lemma amount_add (Q : ℝ) (a : ℤ) (lam : ℕ → ℝ) {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) :
    amount Q a lam l m + amount Q a lam m u = amount Q a lam l u := by
  unfold amount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by rw [← mul_add, original_add a q hl hu]

lemma amount_self (Q : ℝ) (a : ℤ) (lam : ℕ → ℝ) (u : ℕ) :
    amount Q a lam u u = 0 := by
  simp [amount, ABL.original, Ioc_eq_empty_of_le (le_refl u)]

lemma supported {Q : ℝ} {lam : ℕ → ℝ} (hQ : 1 ≤ Q)
    (hz : ∀ q : ℕ, q = 0 ∨ Q < (q : ℝ) → lam q = 0)
    (ht : TWF Q lam) : Supported Q lam := by
  obtain ⟨α, β, γ, hα, hβ, hγ, he⟩ := ht 1 1 Q le_rfl le_rfl hQ (by simp)
  have vanish {f : ℕ → ℝ} (hf : Supported 1 f) {r : ℕ} (hr : r ≠ 1) : f r = 0 := by
    apply (hf r).2
    by_cases h : r = 0
    · exact Or.inl h
    exact Or.inr (by exact_mod_cast (show 1 < r by omega))
  intro q
  refine ⟨?_, hz q⟩
  by_cases hqp : q = 0
  · rw [hz _ (Or.inl hqp)]
    simp
  have hq : 1 ≤ q := by omega
  have hm : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr hqp
  have h : lam q = α 1 * β 1 * γ q := by
    rw [he q hq, sum_eq_single_of_mem 1 hm]
    · rw [Nat.div_one, sum_eq_single_of_mem 1 hm]
      · simp
      · intro s _ hs
        simp [vanish hβ hs]
    · intro r _ hr
      simp [vanish hα hr]
  rw [h, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hγ q).1).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (hβ 1).1).trans (hα 1).1)

lemma representative (H : ℕ) (a : ℤ) :
    ∃ J : ℕ, 0 < J ∧
      (∀ q : ℕ, 0 < q → q ≤ H^10 → (J : ℤ) ≡ a [ZMOD (q : ℤ)]) ∧
      (∀ q : ℕ, 0 < q → q ≤ H^10 → (J.Coprime q ↔ a.natAbs.Coprime q)) := by
  let M := (H^10).factorial * (a.natAbs + 1)
  have hm : a.natAbs + 1 ≤ M := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  let J := ((M : ℤ) + a).toNat
  have hpos : 0 < (M : ℤ) + a := by omega
  have hj : (J : ℤ) = (M : ℤ) + a := Int.toNat_of_nonneg hpos.le
  have hr (q : ℕ) (hq : 0 < q) (hqh : q ≤ H^10) : (J : ℤ) ≡ a [ZMOD (q : ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, hj, add_sub_cancel_right]
    exact_mod_cast (dvd_mul_of_dvd_left (Nat.dvd_factorial hq hqh) (a.natAbs + 1))
  refine ⟨J, by omega, hr, ?_⟩
  intro q hq hqh
  have he := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hr q hq hqh)
  rw [Int.cast_natCast] at he
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, he]
  rcases Int.natAbs_eq a with h | h
  · nth_rw 1 [h]
    rw [Int.cast_natCast]
  · nth_rw 1 [h]
    rw [Int.cast_neg, Int.cast_natCast]
    exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩

lemma signed_iff {a : ℤ} {q J : ℕ} (hj : (J : ℤ) ≡ a [ZMOD (q : ℤ)]) (n : ℕ) :
    (q : ℤ) ∣ (n : ℤ) - a ↔ n % q = J % q := by
  have he := (ZMod.intCast_eq_intCast_iff _ _ q).mpr hj
  rw [Int.cast_natCast] at he
  change _ ↔ n ≡ J [MOD q]
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast,
    ← ZMod.natCast_eq_natCast_iff, he, eq_comm]

lemma kernel_eq {a : ℤ} {q J : ℕ} (hj : (J : ℤ) ≡ a [ZMOD (q : ℤ)]) (n : ℕ) :
    ABL.err a q n = hbKernel J q n := by
  simp [ABL.err, ABL.atom, ABL.hit, hbKernel, signed_iff hj, one_div]

private lemma initial_one {x y : ℝ} {u q : ℕ} (a : ℤ) (hx : 1 ≤ x)
    (hu : (u : ℝ) ≤ y) (hy : y ≤ x) (hq : 0 < q) :
    |ABL.original a q 0 u| ≤ (y * (q.totient : ℝ)⁻¹ + 1) * Real.log x := by
  have hl := Real.log_nonneg hx
  have hynn := (Nat.cast_nonneg u).trans hu
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have bound (p : ℕ → Prop) [DecidablePred p] :
      (∑ n ∈ (Ioc 0 u).filter p, vonMangoldt n) ≤
        (((Ioc 0 u).filter p).card : ℝ) * Real.log x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hnp, hnu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity)
      ((Nat.cast_le.mpr hnu).trans (hu.trans hy)))
  let S := (Ioc 0 u).filter fun n : ℕ => (q : ℤ) ∣ (n : ℤ) - a
  have hS : S.card ≤ u / q + 1 := by
    apply abl_card_modEq_fiber_interval_le (A := 0)
    · intro n hn
      exact mem_Icc.mpr ⟨Nat.zero_le _, by simpa using (mem_Ioc.mp (mem_filter.mp hn).1).2⟩
    intro m hm n hn
    have hem := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr (mem_filter.mp hm).2
    have hen := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mpr (mem_filter.mp hn).2
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Int.cast_natCast] using hem.symm.trans hen
  rw [ABL.original_eq]
  apply abs_sub_le_iff.mpr
  constructor
  · apply (sub_le_self _ (by positivity)).trans
    apply (bound _).trans
    refine mul_le_mul_of_nonneg_right ?_ hl
    apply (Nat.cast_le.mpr hS).trans
    rw [Nat.cast_add, Nat.cast_one]
    apply add_le_add_left
    apply Nat.cast_div_le.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul hu (inv_anti₀ hp (Nat.cast_le.mpr (Nat.totient_le q)))
      (by positivity) hynn
  · apply (sub_le_self _ (by positivity)).trans
    refine (mul_le_mul_of_nonneg_left (bound _) (by positivity)).trans ?_
    rw [← mul_assoc, one_div, mul_comm ((q.totient : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_add_of_nonneg_right zero_le_one)) hl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Nat.cast_le.mpr ((card_filter_le _ _).trans (by simp : (Ioc 0 u).card ≤ u))).trans hu

lemma initial {x y Q : ℝ} {lam : ℕ → ℝ} {u : ℕ} (a : ℤ) (hx : 1 ≤ x)
    (hu : (u : ℝ) ≤ y) (hy : y ≤ x) (hQ : 1 ≤ Q) (hQy : Q ≤ y)
    (h : Supported Q lam) :
    |amount Q a lam 0 u| ≤ 2 * y * (1 + Real.log x)^3 := by
  have hl := Real.log_nonneg hx
  have hynn := (Nat.cast_nonneg u).trans hu
  have hQnn := zero_le_one.trans hQ
  have hd : 0 < (⌊Q⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (n := 1) (by simpa using hQ)
  have hdy := (Nat.floor_le hQnn).trans hQy
  have hsub : allMods Q a ⊆ Ioc 0 ⌊Q⌋₊ := filter_subset _ _
  have hs : (∑ q ∈ allMods Q a, (q.totient : ℝ)⁻¹) ≤ (1 + Real.log x)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    apply (reciprocal_totient_sum_le _).trans
    have := Real.log_natCast_nonneg ⌊Q⌋₊
    gcongr
    exact hdy.trans hy
  have hc : ((allMods Q a).card : ℝ) ≤ y := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    simpa using hdy
  unfold amount
  calc
    _ ≤ ∑ q ∈ allMods Q a, |lam q * ABL.original a q 0 u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ allMods Q a, (y * (q.totient : ℝ)⁻¹ + 1) * Real.log x := by
      refine sum_le_sum fun q hq => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h q).1).trans
        (initial_one a hx hu hy (mem_Ioc.mp (hsub hq)).1)
    _ = (y * (∑ q ∈ allMods Q a, (q.totient : ℝ)⁻¹) + (allMods Q a).card) *
        Real.log x := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (y * (1 + Real.log x)^2 + y * (1 + Real.log x)^2) * (1 + Real.log x) := by
      have hc' : ((allMods Q a).card : ℝ) ≤ y * (1 + Real.log x)^2 :=
        hc.trans (le_mul_of_one_le_right hynn (one_le_pow₀ (by linarith)))
      gcongr
      linarith
    _ = _ := by ring

end MR.Completion
end
