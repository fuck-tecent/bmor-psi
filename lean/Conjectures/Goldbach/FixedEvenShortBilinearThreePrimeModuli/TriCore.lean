import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFirstPair
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriFrontAll
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriExtra
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRowSum
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOff
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriDiag

/- TriFirstCauchy -/
section

/-! The first Cauchy inequality. Extend the interval of the long variable
by a nonnegative smooth weight, retaining the progression in the short
variable until the square has been expanded. -/
namespace Tri
open Finset
noncomputable section

private def combined (x q : ℕ) (S N : Finset ℕ) (a b : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ N, b n * block x q S a n m

private theorem combined_eq (x q : ℕ) (S N : Finset ℕ) (a b : ℕ → ℂ) (R : ℝ) :
    ((∑ m ∈ wide R, W ((m:ℝ)/R) * ‖combined x q S N a b m‖^2 : ℝ) : ℂ) =
    ∑ n ∈ N, ∑ y ∈ N, b n * star (b y) * pair x q S a n y R := by
  have he (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, he, combined, star_sum, star_mul,
    sum_mul_sum, pair_eq_block, mul_sum]
  rw [sum_comm (s := wide R)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := wide R)]
  exact sum_congr rfl fun y _ => sum_congr rfl fun m _ => by unfold Wc; ring

private theorem combined_le (x q : ℕ) (S N : Finset ℕ) (a b : ℕ → ℂ) (R : ℝ)
    (hb : ∀ n ∈ N, ‖b n‖ ≤ 1) :
    (∑ m ∈ wide R, W ((m:ℝ)/R) * ‖combined x q S N a b m‖^2) ≤
      ∑ n ∈ N, ∑ y ∈ N, ‖pair x q S a n y R‖ := by
  have hz : 0 ≤ ∑ m ∈ wide R, W ((m:ℝ)/R) * ‖combined x q S N a b m‖^2 :=
    sum_nonneg fun _ _ => mul_nonneg (W_nonneg _) (sq_nonneg _)
  rw [← Real.norm_of_nonneg hz, ← Complex.norm_real, combined_eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun y hy => ?_
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb n hn)).trans (hb y hy))

private theorem extend_weight {I : Finset ℕ} {R : ℝ} (hr : 0 < R) (hi : I ⊆ mset R)
    (f : ℕ → ℂ) :
    (∑ m ∈ I, ‖f m‖^2) ≤ ∑ m ∈ wide R, W ((m:ℝ)/R) * ‖f m‖^2 := by
  have hsub : I ⊆ wide R := by
    intro m hm
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp (hi hm)).1
    exact mem_Icc.mpr ⟨ha,hb.trans (Nat.floor_mono (by linarith : 2*R ≤ 4*R))⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (W_nonneg _) (sq_nonneg _)))
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hl,hu⟩ := mem_filter.mp (hi hm)
  have h : (m:ℝ) ≤ 2*R :=
    (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans (Nat.floor_le (by positivity))
  rw [W_one ⟨(one_le_div hr).mpr hu, (div_le_iff₀ hr).mpr h⟩, one_mul]

private theorem total_combined (x : ℕ) (T S N I : Finset ℕ) (w a b c : ℕ → ℂ) :
    xTotal x T S N I w a b c =
      ∑ q ∈ T, ∑ m ∈ I, w q * c m * combined x q S N a b m := by
  unfold xTotal combined block
  simp_rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm (s := S), sum_comm (s := I)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun m _ => sum_congr rfl fun s _ => by ring

theorem first_cauchy {x : ℕ} {R : ℝ} (hR : 0 < R) {T S N I : Finset ℕ}
    (hi : I ⊆ mset R) {w a b c : ℕ → ℂ} (hw : ∀ q ∈ T, ‖w q‖ ≤ 1)
    (hb : ∀ n ∈ N, ‖b n‖ ≤ 1) (hc : ∀ m ∈ I, ‖c m‖ ≤ 1) :
    ‖xTotal x T S N I w a b c‖^2 ≤ (T.card:ℝ) * I.card *
      ∑ q ∈ T, ∑ n ∈ N, ∑ y ∈ N, ‖pair x q S a n y R‖ := by
  have hu : ‖xTotal x T S N I w a b c‖ ≤
      ∑ q ∈ T, ∑ m ∈ I, ‖combined x q S N a b m‖ := by
    rw [total_combined]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun m hm => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hw q hq)).trans (hc m hm))
  have hcs := sum_mul_sq_le_sq_mul_sq (T ×ˢ I) (fun _ => (1:ℝ))
    (fun p => ‖combined x p.1 S N a b p.2‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,
    card_product, Nat.cast_mul, sum_product] at hcs
  refine ((pow_le_pow_left₀ (norm_nonneg _) hu 2).trans hcs).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (by positivity)
  exact (extend_weight hR hi _).trans (combined_le x q S N a b R hb)

end
end Tri

end

/- TriFirstSplit -/
section

/-! Each nonzero correlation is in a single progression modulo q.
The diagonal contributes once and each ordered off-diagonal twice. -/
namespace Tri
open Finset
noncomputable section

private theorem block_miss {x q n m : ℕ} (S : Finset ℕ) (a : ℕ → ℂ)
    (h : ¬ Nat.ModEq q (m*n) (2*x)) : block x q S a n m = 0 := by
  refine sum_eq_zero fun s _ => ?_
  have hz : ¬ Nat.ModEq (q*s) (m*n) (2*x) := fun h' =>
    h (Nat.ModEq.of_dvd (dvd_mul_right q s) h')
  simp [row, hit, hz, h]

theorem pair_miss {x q n y : ℕ} (hq : q.Coprime (2*x)) (S : Finset ℕ) (a : ℕ → ℂ)
    (R : ℝ) (h : ¬ Nat.ModEq q n y) : pair x q S a n y R = 0 := by
  rw [pair_eq_block]
  refine sum_eq_zero fun m _ => ?_
  by_cases hm : Nat.ModEq q (m*n) (2*x)
  · have hy : ¬ Nat.ModEq q (m*y) (2*x) := by
      intro he
      apply h
      apply Nat.ModEq.cancel_left_of_coprime hq
      refine (he.symm.mul_right n).trans ?_
      rw [mul_right_comm m y n]
      exact hm.mul_right y
    rw [block_miss S a hy, star_zero, mul_zero, mul_zero]
  rw [block_miss S a hm, zero_mul, mul_zero]

private theorem split_row {x q : ℕ} (hq : q.Coprime (2*x)) (S N : Finset ℕ)
    (a : ℕ → ℂ) (R : ℝ) :
    (∑ n ∈ N, ∑ y ∈ N, ‖pair x q S a n y R‖) =
    (∑ n ∈ N, ‖pair x q S a n n R‖) +
    2 * ∑ n ∈ N, ∑ y ∈ N.filter (fun y => y < n ∧ Nat.ModEq q n y),
      ‖pair x q S a n y R‖ := by
  let K (n y : ℕ) := ‖pair x q S a n y R‖
  let off (n y : ℕ) := if y < n ∧ Nat.ModEq q n y then K n y else 0
  have split (n y : ℕ) : K n y = (if n = y then K n y else 0) + off n y + off y n := by
    rcases lt_trichotomy n y with hn | rfl | hn
    · by_cases h : Nat.ModEq q n y
      · have he : K n y = K y n := by
          unfold K
          rw [pair_swap, norm_star]
        simp only [off, hn.ne, not_lt.mpr hn.le, hn, h.symm, true_and, false_and,
          ite_false, ite_true, add_zero, zero_add, he]
      · have he : ¬Nat.ModEq q y n := fun h' => h h'.symm
        simp [off, K, hn.ne, h, he, pair_miss hq S a R h]
    · simp [off]
    · by_cases h : Nat.ModEq q n y
      · simp [off, hn.ne', hn, h, not_lt.mpr hn.le]
      · simp [off, K, hn.ne', h, not_lt.mpr hn.le, pair_miss hq S a R h]
  have hdiag : (∑ n ∈ N, ∑ y ∈ N, if n = y then K n y else 0) =
      ∑ n ∈ N, K n n := by
    exact sum_congr rfl fun n hn => by rw [sum_ite_eq, ite_eq_left hn]
  have hswap : (∑ n ∈ N, ∑ y ∈ N, off y n) = ∑ n ∈ N, ∑ y ∈ N, off n y := sum_comm
  simp_rw [sum_filter]
  change (∑ n ∈ N, ∑ y ∈ N, K n y) = (∑ n ∈ N, K n n) + 2 * ∑ n ∈ N, ∑ y ∈ N, off n y
  conv_lhs =>
    arg 2
    ext n
    arg 2
    ext y
    rw [split]
  simp only [sum_add_distrib, hdiag, hswap]
  ring

theorem pair_sum_eq {x Q : ℕ} {T : Finset ℕ} (hT : T ⊆ qset x Q)
    (S N : Finset ℕ) (a : ℕ → ℂ) (R : ℝ) :
    (∑ q ∈ T, ∑ n ∈ N, ∑ y ∈ N, ‖pair x q S a n y R‖) =
    (∑ q ∈ T, ∑ n ∈ N, ‖pair x q S a n n R‖) +
    2 * ∑ q ∈ T, ∑ n ∈ N, ∑ y ∈ N.filter (fun y => y < n ∧ Nat.ModEq q n y),
      ‖pair x q S a n y R‖ := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ hq => split_row (mem_filter.mp (hT hq)).2 S N a R

end
end Tri

end

/- TriFirst -/
section

/-! From the diagonal and single-progression estimates to the original
bilinear form. The size of the Cauchy factor is at most 2 Q M. -/
namespace Tri
open Finset Filter
noncomputable section

private theorem first_sizes {x D Q U : ℕ} (h : Scale x D Q U) {R : ℝ}
    (hr : ValidR x U R) {T I : Finset ℕ} (ht : T ⊆ qset x Q) (hi : I ⊆ mset R) :
    (T.card:ℝ) * I.card ≤ Q * (2 * M x U) := by
  have ht' : T.card ≤ Q := by
    refine (card_le_card (ht.trans (filter_subset _ _))).trans ?_
    rw [Nat.card_Ico]
    omega
  have hi' : I.card ≤ ⌊2*R⌋₊ := by
    refine (card_le_card (hi.trans (filter_subset _ _))).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hr' : 0 < R := (half_pos h.m_pos).trans_le hr.1
  have hi'' : (I.card:ℝ) ≤ 2*M x U :=
    ((Nat.cast_le.mpr hi').trans (Nat.floor_le (by positivity))).trans
      (mul_le_mul_of_nonneg_left hr.2 (by norm_num))
  exact mul_le_mul (Nat.cast_le.mpr ht') hi'' (by positivity) (by positivity)

private theorem first_scale {x D Q U : ℕ} (h : Scale x D Q U) (hl : 6 ≤ L x) :
    (Q:ℝ) * (2 * M x U) * (budget x Q U / (L x)^1000 + 2 * (budget x Q U / (L x)^120)) ≤
      ((x:ℝ) / (L x)^50)^2 := by
  have hl' : 1 ≤ L x := by linarith
  have h0 : 0 < L x := by linarith
  have hm := h.m_pos
  have hq := h.q_pos
  have hu := h.u_pos
  have hb : 0 ≤ budget x Q U := by unfold budget; positivity
  have hl20 : 6 ≤ L x ^ 20 := hl.trans
    (le_self_pow₀ hl' (by decide : (20:ℕ) ≠ 0))
  have hle : budget x Q U / (L x)^1000 ≤ budget x Q U / (L x)^120 :=
    div_le_div_of_nonneg_left hb (by positivity)
      (pow_le_pow_right₀ hl' (by decide : (120:ℕ) ≤ 1000))
  calc
    _ ≤ (Q:ℝ) * (2 * M x U) * (budget x Q U / (L x)^120 + 2 * (budget x Q U / (L x)^120)) :=
      mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (by positivity)
    _ = (x:ℝ)^2 * 6 / (L x)^120 := by
      unfold budget M
      field_simp
      ring
    _ ≤ (x:ℝ)^2 * (L x)^20 / (L x)^120 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl20 (sq_nonneg _)) (by positivity)
    _ = _ := by
      rw [show (120:ℕ) = 20 + 50 * 2 by decide, pow_add, pow_mul, div_pow]
      field_simp

theorem first_bound :
    ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U →
      DiagAt x D Q U → OffAt x D Q U → CoreAt x D Q U := by
  filter_upwards [l_big 6] with x hl
  intro D Q U h hd ho R hr T S N I ht hs hn hrough hi w a b c hw ha hb hc
  have hr' := (half_pos h.m_pos).trans_le hr.1
  have hdn := hd hr ht hs hn a ha
  have hoff := ho hr ht hs hn hrough a ha
  have hcauchy := first_cauchy (x := x) (S := S) (a := a) hr' hi hw hb hc
  rw [pair_sum_eq ht] at hcauchy
  have h0 : 0 < L x := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  refine hcauchy.trans (le_trans ?_ (first_scale h hl))
  have hq := h.q_pos
  have hm := h.m_pos
  exact mul_le_mul (first_sizes h hr ht hi)
    (add_le_add hdn (mul_le_mul_of_nonneg_left hoff (by norm_num)))
    (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => norm_nonneg _)))
    (by positivity)

end
end Tri

end

/- TriCore -/
section

/-! The centered estimate on separated supports. -/
namespace Tri
open Filter

theorem core_at : ∀ᶠ x : ℕ in atTop, ∀ {D Q U : ℕ}, Scale x D Q U → CoreAt x D Q U := by
  filter_upwards [front_all, extra_at, row_all, off_at, diag_bound, first_bound]
    with x hfr he hr ho hd h
  intro D Q U hs
  exact h hs (hd hs) (ho hs he (hr hs hfr))

end Tri

end
