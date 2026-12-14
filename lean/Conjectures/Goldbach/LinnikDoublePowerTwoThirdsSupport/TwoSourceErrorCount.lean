import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand

/- TwoSourceErrorCount -/
section

/-! A common exceptional set consists of the small initial segment and
the multiples of squares with large base. -/

namespace Lin2.Source
open Filter Finset
open scoped Topology
noncomputable section

def exceptional (N : ℕ) (X : ℝ) : Finset ℕ :=
  Icc 1 ⌊X⌋₊ ∪ (Icc ⌈X⌉₊ N).biUnion (fun m => (Icc 1 N).filter fun n => m*m ∣ n)

private theorem multiple_count (N m : ℕ) :
    (((Icc 1 N).filter fun n => m*m ∣ n).card : ℝ) ≤ (N : ℝ) / ((m : ℝ)*m) := by
  have h : ((Icc 1 N).filter fun n => m*m ∣ n).card ≤ N / (m*m) := by
    rw [← Nat.card_multiples]
    refine card_le_card_of_injOn (fun n : ℕ => n - 1) ?_ ?_
    · intro n hn
      obtain ⟨hn, hd⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by dsimp; rwa [Nat.sub_add_cancel hl]⟩
    · intro x hx y hy he
      have h1 := (mem_Icc.mp (mem_filter.mp hx).1).1
      have h2 := (mem_Icc.mp (mem_filter.mp hy).1).1
      dsimp at he
      omega
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr h).trans Nat.cast_div_le

private theorem inv_sq_sum {N : ℕ} {X : ℝ} (hx : 0 < X) (hle : X ≤ N) :
    (∑ m ∈ Icc ⌈X⌉₊ N, (N : ℝ) / ((m : ℝ) * m)) ≤ 2 * N / X := by
  have h := Nat.ceil_le.mpr hle
  let F (q : ℕ) : ℝ := -(2 * (N : ℝ) / q)
  calc
    _ ≤ ∑ m ∈ Icc ⌈X⌉₊ N, (F (m+1) - F m) := by
      refine sum_le_sum fun m hm => ?_
      have hp : 0 < m := (Nat.ceil_pos.mpr hx).trans_le (mem_Icc.mp hm).1
      have ho : (1 : ℝ) ≤ m := by exact_mod_cast hp
      dsimp only [F]
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) N)]
    _ = F (N+1) - F ⌈X⌉₊ := sum_Icc_sub h F
    _ ≤ 2 * N / (⌈X⌉₊ : ℝ) := by
      unfold F
      rw [sub_neg_eq_add]
      exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx (Nat.le_ceil X)

theorem exceptional_count {N : ℕ} {X : ℝ} (hx : 2 ≤ X) (hle : X ^ 2 ≤ N) :
    ((exceptional N X).card : ℝ) ≤ 3 * N / X := by
  have hp : 0 < X := by linarith
  have hxn : X ≤ N := by nlinarith
  let A (m : ℕ) := (Icc 1 N).filter (fun n => m*m ∣ n)
  have hU := card_union_le (Icc 1 ⌊X⌋₊) ((Icc ⌈X⌉₊ N).biUnion A)
  have h : (exceptional N X).card ≤ ⌊X⌋₊ + ∑ m ∈ Icc ⌈X⌉₊ N, (A m).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hU
    exact hU.trans (Nat.add_le_add_left card_biUnion_le _)
  have ha : (⌊X⌋₊ : ℝ) ≤ N / X := by
    refine (Nat.floor_le hp.le).trans ?_
    rw [le_div_iff₀ hp, ← sq]
    exact hle
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_sum]
  refine (add_le_add ha ((sum_le_sum (fun m _ => multiple_count N m)).trans
    (inv_sq_sum hp hxn))).trans_eq ?_
  ring

theorem regular {N n : ℕ} {X : ℝ} (hn : n ∈ Icc 1 N) (ho : n ∉ exceptional N X) :
    X < n ∧ ((∀ p ∈ n.primeFactors, X ≤ p) → Squarefree n) := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  refine ⟨lt_of_not_ge fun hh =>
    ho (mem_union_left _ (mem_Icc.mpr ⟨hl, Nat.le_floor hh⟩)), ?_⟩
  intro hr
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hd
  have hd' := (dvd_mul_right p p).trans hd
  have hq := hr p (Nat.mem_primeFactors.mpr ⟨hp, hd', by omega⟩)
  apply ho
  exact mem_union_right _ (mem_biUnion.mpr ⟨p,
    mem_Icc.mpr ⟨Nat.ceil_le.mpr hq, (Nat.le_of_dvd hl hd').trans hu⟩,
    mem_filter.mpr ⟨hn, hd⟩⟩)

theorem mass_of_exceptional {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/2)
    (f : ℕ → ℕ → ℝ) (hb : ∀ N : ℕ, 2 ≤ N → ∀ n ∈ Icc 1 N, |f N n| ≤ 20000 * Real.log N)
    (ho : ∀ N : ℕ, 2 ≤ N → 2 ≤ (N : ℝ) ^ α → ∀ n ∈ Icc 1 N,
      n ∉ exceptional N ((N : ℝ)^α) → f N n = 0) :
    Tendsto (fun N : ℕ => mass N N (f N)) atTop (𝓝 0) := by
  have hin := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp hin
  have hl : Tendsto (fun N : ℕ => 6 * 20000 ^ 2 * (Real.log N ^ 2 / (N : ℝ)^α))
      atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x ^ α) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((2:ℕ) : ℝ) hα).tendsto_div_nhds_zero
    simpa only [Function.comp_def, mul_zero] using (h.comp hin).const_mul (6 * 20000 ^ 2)
  refine squeeze_zero' (Eventually.of_forall ?_) ?_ hl
  · intro N
    unfold mass mean
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually_ge_atTop 2] with N hN hX
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast show 1 ≤ N by omega
  have hN₀ : 0 < (N : ℝ) := by positivity
  have hX' : ((N : ℝ)^α)^2 ≤ N := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN'
      (show α * ((2:ℕ) : ℝ) ≤ 1 by norm_num; linarith)
  let U := exceptional N ((N : ℝ)^α)
  let A := (Icc 1 N).filter fun n => n ∈ U
  have hs : (∑ n ∈ Icc 1 N, f N n ^ 2) = ∑ n ∈ A, f N n ^ 2 := by
    symm
    refine sum_filter_of_ne fun n hn h => ?_
    by_contra hu
    exact h (by rw [ho N hN hX n hn hu]; norm_num)
  have hc : (A.card : ℝ) ≤ 3 * N / (N : ℝ)^α :=
    (Nat.cast_le.mpr (card_le_card (show A ⊆ U from
      fun _ h => (mem_filter.mp h).2))).trans (exceptional_count hX hX')
  unfold mass mean
  rw [hs]
  have hlog := Real.log_natCast_nonneg N
  have hv : (∑ n ∈ A, f N n ^ 2) ≤ 3 * N / (N : ℝ)^α * (20000 * Real.log N)^2 := by
    calc
      _ ≤ ∑ _n ∈ A, (20000 * Real.log N)^2 := by
        refine sum_le_sum fun n hn => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb N hN n (mem_filter.mp hn).1) _
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 / (N : ℝ))).trans_eq ?_
  field_simp
  ring

end
end Lin2.Source

end
