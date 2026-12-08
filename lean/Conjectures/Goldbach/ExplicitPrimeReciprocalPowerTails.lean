import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset


namespace Conjectures.Goldbach

private def residues : Finset ℕ := (Finset.range 30).filter (fun r => r.Coprime 30)

private lemma residues_card : residues.card = 8 := by decide

private lemma prime_mod_mem {P p : ℕ} (hP : 31 ≤ P) (hp : p.Prime) (hPp : P < p) :
    p % 30 ∈ residues := by
  have hcp : p.Coprime 30 := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 30) h
    omega)
  have hmod : (p % 30).Coprime 30 := by
    change (p % 30).gcd 30 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hcp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), hmod⟩

private lemma wheel_bound (P : ℕ) (hP : 31 ≤ P) (k : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, if p.Prime ∧ P < p then 1 / (((p : ℝ) - 1) ^ k) else 0) ≤
    ∑ j ∈ Finset.range (S.sup id + 1), 8 * (1 / (((P : ℝ) + 30 * (j : ℝ)) ^ k)) := by
  let T := S.filter (fun p => p.Prime ∧ P < p)
  let e : ℕ → ℕ × ℕ := fun p => ((p - (P + 1)) / 30, p % 30)
  let W : ℕ × ℕ → ℝ := fun a => 1 / (((P : ℝ) + 30 * (a.1 : ℝ)) ^ k)
  change (∑ p ∈ S, if p.Prime ∧ P < p then _ else 0) ≤ _
  rw [← Finset.sum_filter]
  change ∑ p ∈ T, (1 / (((p : ℝ) - 1) ^ k)) ≤ _
  calc
    _ ≤ ∑ a ∈ (Finset.range (S.sup id + 1)).product residues, W a := by
      apply Finset.sum_le_sum_of_injOn e
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2.2
        have hy' := (Finset.mem_filter.mp hy).2.2
        have h1 := congrArg Prod.fst hxy
        have h2 := congrArg Prod.snd hxy
        change (x - (P + 1)) / 30 = (y - (P + 1)) / 30 at h1
        change x % 30 = y % 30 at h2
        omega
      · intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hpS, hprime, hPp⟩ := Finset.mem_filter.mp hp
        have hsup : p ≤ S.sup id := Finset.le_sup (f := id) hpS
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by
          change (p - (P + 1)) / 30 < S.sup id + 1
          omega), prime_mod_mem hP hprime hPp⟩
      · intro p hp
        have hPp := (Finset.mem_filter.mp hp).2.2
        have hle : P + 30 * ((p - (P + 1)) / 30) + 1 ≤ p := by omega
        have hreal : (P : ℝ) + 30 * (((p - (P + 1)) / 30 : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
          have hc : ((P + 30 * ((p - (P + 1)) / 30) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast hle
          push_cast at hc
          linarith
        have hpos : (0 : ℝ) < (P : ℝ) + 30 * (((p - (P + 1)) / 30 : ℕ) : ℝ) := by
          have hPr : (31 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          positivity
        change 1 / (((p : ℝ) - 1) ^ k) ≤ 1 / (((P : ℝ) + 30 * (((p - (P + 1)) / 30 : ℕ) : ℝ)) ^ k)
        exact one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hreal _)
      · intro a _ _
        have hPr : (31 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        dsimp [W]
        positivity
    _ = _ := by
      change (∑ a ∈ Finset.range (S.sup id + 1) ×ˢ residues, W a) = _
      rw [Finset.sum_product]
      simp [W, residues_card]

private lemma inverse_step (a : ℝ) (ha : 30 < a) :
    8 * (1 / a ^ 2) ≤ (8 / 30) * (1 / (a - 30) - 1 / a) ∧
    8 * (1 / a ^ 3) ≤ (8 / 60) * (1 / (a - 30) ^ 2 - 1 / a ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < a - 30 := by linarith
  let u : ℝ := 1 / (a - 30)
  let v : ℝ := 1 / a
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : v ≤ u := one_div_le_one_div_of_le hb0 (by linarith)
  have e : u - v = 30 * u * v := by
    dsimp [u, v]
    field_simp
    ring
  have eu : 1 / (a - 30) ^ 2 = u ^ 2 := by simp [u]
  have ev2 : 1 / a ^ 2 = v ^ 2 := by simp [v]
  have ev3 : 1 / a ^ 3 = v ^ 3 := by simp [v]
  rw [eu, ev2, ev3]
  change 8 * v ^ 2 ≤ (8 / 30) * (u - v) ∧ 8 * v ^ 3 ≤ (8 / 60) * (u ^ 2 - v ^ 2)
  constructor
  · rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) hv.le]
  · have ee : u ^ 2 - v ^ 2 = 30 * u * v * (u + v) := by
      calc
        _ = (u - v) * (u + v) := by ring
        _ = _ := by rw [e]
    rw [ee]
    have hprod : v * v * (v + v) ≤ u * v * (u + v) := by gcongr
    nlinarith

private lemma telescoping (U : ℕ → ℝ) (C : ℝ) (S : ℕ)
    (hC : 0 ≤ C) (hU : 0 ≤ U S) :
    (∑ i ∈ Finset.range S, C * (U i - U (i + 1))) ≤ C * U 0 := by
  rw [← Finset.mul_sum]
  have hh : (∑ i ∈ Finset.range S, (U i - U (i + 1))) =
      U 0 - U S := by
    simp_rw [← neg_sub (U ( _ + 1)) _, Finset.sum_neg_distrib, Finset.sum_range_sub]
    ring
  rw [hh]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hU) hC

private lemma prefix_bounds (P : ℕ) (hP : 31 ≤ P) (k : ℕ) (hk : k = 2 ∨ k = 3)
    (S : Finset ℕ) :
    (∑ p ∈ S, if p.Prime ∧ P < p then 1 / (((p : ℝ) - 1) ^ k) else 0) ≤
      8 / (30 * (k - 1 : ℕ) * (((P : ℝ) - 30) ^ (k - 1))) := by
  let U : ℕ → ℝ := fun j => 1 / (((P : ℝ) - 30 + 30 * (j : ℝ)) ^ (k - 1))
  let C : ℝ := 8 / (30 * (k - 1 : ℕ))
  have hPr : (31 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  calc
    _ ≤ ∑ j ∈ Finset.range (S.sup id + 1), 8 * (1 / (((P : ℝ) + 30 * (j : ℝ)) ^ k)) :=
      wheel_bound P hP k S
    _ ≤ ∑ j ∈ Finset.range (S.sup id + 1), C * (U j - U (j + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      have ha : 30 < (P : ℝ) + 30 * (j : ℝ) := by
        have hj : 0 ≤ (j : ℝ) := by positivity
        linarith
      have hbase : (P : ℝ) - 30 + 30 * (j : ℝ) = (P : ℝ) + 30 * (j : ℝ) - 30 := by ring
      have hnext : (P : ℝ) - 30 + 30 * ((j + 1 : ℕ) : ℝ) = (P : ℝ) + 30 * (j : ℝ) := by
        push_cast
        ring
      dsimp [C, U]
      rw [hbase, hnext]
      rcases hk with (rfl | rfl)
      · norm_num only [Nat.reduceSub, Nat.cast_one, mul_one, pow_one]
        convert (inverse_step _ ha).1 using 1; norm_num
      · norm_num only [Nat.reduceSub, Nat.cast_ofNat]
        convert (inverse_step _ ha).2 using 1; norm_num
    _ ≤ C * U 0 := by
      apply telescoping
      · dsimp [C]; positivity
      · dsimp [U]
        have hp : 0 < (P : ℝ) - 30 := by linarith
        positivity
    _ = _ := by
      simp [C, U, div_eq_mul_inv]
      ring

private lemma prod_bound (P k : ℕ) (C c : ℝ) (hc : 0 ≤ c) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ P < p)
    (hbound : (∑ p ∈ S, if p.Prime ∧ P < p then 1 / (((p : ℝ) - 1) ^ k) else 0) ≤ C) :
    ∏ p ∈ S, (1 + c / (((p : ℝ) - 1) ^ k)) ≤ Real.exp (c * C) := by
  let a : ℕ → ℝ := fun p => c / (((p : ℝ)-1) ^ k)
  change (∏ p ∈ S, (1 + a p)) ≤ _
  calc
    _ ≤ ∏ p ∈ S, Real.exp (a p) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro p hp
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).1.one_lt
        dsimp [a]
        positivity
      · intro p _
        simpa [add_comm] using Real.add_one_le_exp (a p)
    _ = Real.exp (∑ p ∈ S, a p) := (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have he : (∑ p ∈ S, a p) = c *
          ∑ p ∈ S, (if p.Prime ∧ P < p then 1 / (((p : ℝ) - 1) ^ k) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        simp [a, hS p hp, div_eq_mul_inv]
      rw [he]
      exact mul_le_mul_of_nonneg_left hbound hc


theorem ExplicitPrimeReciprocalPowerTails : ∀ (P : ℕ), 31 ≤ P → let f2 : ℕ → ℝ := fun p => if Nat.Prime p ∧ P < p then 1 / (((p : ℝ) - 1) ^ 2) else 0; let f3 : ℕ → ℝ := fun p => if Nat.Prime p ∧ P < p then 1 / (((p : ℝ) - 1) ^ 3) else 0; Summable f2 ∧ Summable f3 ∧ tsum f2 ≤ 4 / (15 * ((P : ℝ) - 30)) ∧ tsum f3 ≤ 2 / (15 * (((P : ℝ) - 30) ^ 2)) ∧ (∀ (c : ℝ), 0 ≤ c → ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ P < p) → Finset.prod S (fun p => 1 + c / (((p : ℝ) - 1) ^ 2)) ≤ Real.exp (4 * c / (15 * ((P : ℝ) - 30))) ∧ Finset.prod S (fun p => 1 + c / (((p : ℝ) - 1) ^ 3)) ≤ Real.exp (2 * c / (15 * (((P : ℝ) - 30) ^ 2)))) := by
  intro P hP
  dsimp only
  let w : ℕ → ℕ → ℝ := fun k p => if p.Prime ∧ P < p then 1 / (((p : ℝ) - 1) ^ k) else 0
  have hw (k : ℕ) : 0 ≤ w k := fun p => by
    dsimp [w]
    split
    · rename_i h
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast h.1.one_lt
      positivity
    · exact le_rfl
  have hD : (P : ℝ) - 30 ≠ 0 := by
    have h := (show (31 : ℝ) ≤ (P : ℝ) by exact_mod_cast hP)
    linarith
  have hb2 (S : Finset ℕ) : ∑ p ∈ S, w 2 p ≤ 4 / (15 * ((P : ℝ) - 30)) := by
    have h := prefix_bounds P hP 2 (Or.inl rfl) S
    change ∑ p ∈ S, w 2 p ≤ _ at h
    norm_num only [Nat.reduceSub, Nat.cast_one, mul_one, pow_one] at h
    convert h using 1
    field_simp [hD]; norm_num
  have hb3 (S : Finset ℕ) : ∑ p ∈ S, w 3 p ≤ 2 / (15 * (((P : ℝ) - 30) ^ 2)) := by
    have h := prefix_bounds P hP 3 (Or.inr rfl) S
    change ∑ p ∈ S, w 3 p ≤ _ at h
    norm_num only [Nat.reduceSub, Nat.cast_ofNat] at h
    convert h using 1
    field_simp [hD]; norm_num
  refine ⟨summable_of_sum_le (hw 2) hb2, summable_of_sum_le (hw 3) hb3,
    Real.tsum_le_of_sum_le (hw 2) hb2, Real.tsum_le_of_sum_le (hw 3) hb3, ?_⟩
  intro c hc S hS
  constructor
  · convert prod_bound P 2 _ c hc S hS (hb2 S) using 3; ring
  · convert prod_bound P 3 _ c hc S hS (hb3 S) using 3; ring

end Conjectures.Goldbach
