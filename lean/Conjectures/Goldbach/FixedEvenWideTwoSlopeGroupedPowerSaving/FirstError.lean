import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.DataDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong

/-! Compare the two-slope congruence with the common-cell expansion.
Only primes dividing the row index can contribute to the difference. -/

open Finset
noncomputable section
namespace Slope.Data

variable {p : Data}

private def entry (p : Data) (u n m s : ℕ) : ℂ :=
  p.g (p.q u) * p.L s * p.α n * p.β m * p.delta u s n m

private def progression (p : Data) (u n : ℕ) : Finset ℕ :=
  (dy p.M).filter fun m => (p.q u : ℤ) ∣ p.val n m

private theorem entry_zero {u n m : ℕ} (h : ¬(p.q u : ℤ) ∣ p.val n m) (s : ℕ) :
    entry p u n m s = 0 := by
  have hs : ¬((p.q u*s : ℕ) : ℤ) ∣ p.val n m := by
    rw [Nat.cast_mul]
    exact fun hd => h ((dvd_mul_right _ _).trans hd)
  simp only [entry, delta, ite_eq_right hs, ite_eq_right h, sub_zero, mul_zero]

private theorem expand_block (hp : p.OK) {u : ℕ} (hu : u ∈ p.U) (m : ℕ) :
    p.g (p.q u) * p.β m * p.block u (m % p.q u) (m / p.q u) =
      ∑ n ∈ p.Y, ∑ s ∈ p.ss n, entry p u n m s := by
  rw [block, mul_sum]
  let A := (p.ys u).filter fun n => p.m0 u n = m % p.q u
  have hA : A ⊆ p.Y := fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1
  refine Eq.trans ?_ (sum_subset hA ?_)
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hny,hres⟩ := mem_filter.mp hn
    have hq := (q_iff hp hu (hA hn) m).mpr ⟨hny,hres⟩
    rw [line, mul_sum, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hqs := qs_iff hp hu hny hs (m / p.q u)
    rw [hres, Nat.mod_add_div] at hqs
    simp only [entry, delta, center, hit, ite_eq_left hq, hqs]
    ring
  · intro n hn hnot
    have hq : ¬(p.q u : ℤ) ∣ p.val n m :=
      fun hd => hnot (mem_filter.mpr ((q_iff hp hu hn m).mp hd))
    exact sum_eq_zero fun s _ => entry_zero hq s

private theorem error_eq (hp : p.OK) :
    p.total - p.core = ∑ u ∈ p.U, ∑ n ∈ p.Y, ∑ m ∈ progression p u n,
      ∑ s ∈ p.S with s ∣ n, entry p u n m s := by
  rw [total, core, ← sum_sub_distrib]
  refine sum_congr rfl fun u hu => ?_
  simp_rw [expand_block hp hu]
  rw [sum_comm (s := p.S), sum_comm (s := dy p.M), ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := p.S), ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_subset (filter_subset _ (dy p.M)) ?_).symm
  · refine sum_congr rfl fun m _ => ?_
    exact sub_eq_iff_eq_add.mpr
      (sum_filter_add_sum_filter_not p.S (fun s => s ∣ n) (entry p u n m)).symm
  · intro m hm hnot
    have hq : ¬(p.q u : ℤ) ∣ p.val n m := fun hd => hnot (mem_filter.mpr ⟨hm,hd⟩)
    exact sum_eq_zero fun s _ => entry_zero hq s

private theorem progression_card (hp : p.OK) {u n : ℕ} (hu : u ∈ p.U) (hn : n ∈ p.Y) :
    ((progression p u n).card : ℝ) ≤ (p.D : ℝ) + 1 := by
  have hh : (progression p u n).card ≤ (range (p.D+1)).card := by
    refine card_le_card_of_injOn (fun m => m / p.q u) ?_ ?_
    · intro m hm
      have hmem := (mem_filter.mp (mem_filter.mp hm).1)
      have hX : 0 < p.X := by linarith [hp.big]
      have hM : 0 ≤ p.M := (pow_nonneg hX.le _).trans hp.M_lo
      have hpM : 0 ≤ 2*p.M := by positivity
      have hle : (m : ℝ) ≤ 2*p.M :=
        (Nat.cast_le.mpr (mem_Icc.mp hmem.1).2).trans (Nat.floor_le hpM)
      have hm' : m ≤ p.q u * p.D := by exact_mod_cast hle.trans (hp.q_win u hu).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul hm'))
    · intro m hm m' hm' he
      have hres (j : ℕ) (hj : j ∈ progression p u n) :
          p.m0 u n + p.q u * (j / p.q u) = j := by
        rw [((q_iff hp hu hn j).mp (mem_filter.mp hj).2).2, Nat.mod_add_div]
      exact (hres m hm).symm.trans
        ((congrArg (fun k => p.m0 u n + p.q u * k) he).trans (hres m' hm'))
  rw [card_range] at hh
  exact_mod_cast hh

private theorem inv_bound {a b c d e f g h i j w : ℝ}
    (hp : p.OKBase a b c d e f g h i j w) (hw : 0 < w) {s : ℕ} (hs : s ∈ p.S) :
    (s:ℝ)⁻¹ ≤ w⁻¹ := inv_anti₀ hw (hp.s_lo s hs).le

private theorem entry_small (hp : p.OK) {u n m s : ℕ} (hs : s ∈ p.S) (hd : s ∣ n)
    (hm : m ∈ progression p u n) :
    ‖entry p u n m s‖ ≤ (p.X^10080)⁻¹ := by
  have hqs : ¬((p.q u*s : ℕ) : ℤ) ∣ p.val n m := by
    rw [Nat.cast_mul]
    intro h
    have hs' : (s : ℤ) ∣ (p.b : ℤ)*n*m :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd) _) _
    have hsa : (s : ℤ) ∣ p.A :=
      (dvd_sub_right hs').mp ((dvd_mul_left _ _).trans h)
    exact (hp.prime s hs).ne_one ((hp.s_A s hs).eq_one_of_dvd (Int.natCast_dvd.mp hsa))
  have hq := (mem_filter.mp hm).2
  have hx : 0 < p.X := by linarith [hp.big]
  rw [entry, delta, ite_eq_right hqs, ite_eq_left hq, zero_sub, norm_mul, norm_neg, norm_inv,
    Complex.norm_natCast, norm_mul, norm_mul, norm_mul]
  have he : ‖p.g (p.q u)‖ * ‖p.L s‖ * ‖p.α n‖ * ‖p.β m‖ ≤ 1 := by
    refine (mul_le_of_le_one_right (by positivity) (hp.β_le m)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (hp.α_le n)).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (hp.L_le s)).trans (hp.g_le _)
  refine (mul_le_of_le_one_left (by positivity) he).trans ?_
  exact inv_bound hp (by positivity) hs

private theorem entry_sum_bound (hp : p.OK) {u n m : ℕ} (hn : n ∈ p.Y)
    (hm : m ∈ progression p u n) :
    ‖∑ s ∈ p.S with s ∣ n, entry p u n m s‖ ≤ p.X * (p.X^10080)⁻¹ := by
  have hx : 1 ≤ p.X := by linarith [hp.big]
  have hn' : (n : ℝ) ≤ p.X^200000 := by
    calc
      _ ≤ 2*p.X^20000 := hp.y_hi n hn
      _ ≤ p.X*p.X^20000 := mul_le_mul_of_nonneg_right (by linarith [hp.big]) (by positivity)
      _ = p.X^20001 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  have hsub : (p.S.filter (· ∣ n)) ⊆ n.divisors := fun _ hs =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hs).2, (hp.y_pos n hn).ne'⟩
  have hcard : ((p.S.filter (· ∣ n)).card : ℝ) ≤ p.X :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (hp.tau n (hp.y_pos n hn) hn')
  refine (norm_sum_le_of_le _ (fun s hs =>
    entry_small hp (mem_filter.mp hs).1 (mem_filter.mp hs).2 hm)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem total_core (hp : p.OK) : ‖p.total - p.core‖ ≤ p.X^41000 := by
  have hx : 1 ≤ p.X := by linarith [hp.big]
  have hd : (p.D:ℝ) + 1 ≤ 2*p.X^20080 := by
    linarith [hp.D_hi, one_le_pow₀ hx (n := 20080)]
  rw [error_eq hp]
  calc
    _ ≤ ∑ _u ∈ p.U, ∑ _n ∈ p.Y, ((p.D:ℝ) + 1) * (p.X * (p.X^10080)⁻¹) := by
      refine norm_sum_le_of_le _ fun u hu => norm_sum_le_of_le _ fun n hn => ?_
      refine (norm_sum_le_of_le _ (fun m hm => entry_sum_bound hp hn hm)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (progression_card hp hu hn) (by positivity)
    _ ≤ 2*p.X^10923 * (2*p.X^20000 * (2*p.X^20080 * (p.X * (p.X^10080)⁻¹))) := by
      simp only [sum_const, nsmul_eq_mul]
      have hu := hp.U_card
      have hy := hp.Y_card
      gcongr
    _ = 8*p.X^40924 := by
      calc
        _ = (8*p.X^40924)*(p.X^10080*(p.X^10080)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ p.X * p.X^40924 := mul_le_mul_of_nonneg_right (by linarith [hp.big]) (by positivity)
    _ = p.X^40925 := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)

end Slope.Data
end
