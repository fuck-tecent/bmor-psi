import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong

/-! Split the triangular second moment by equality and positive shifts
inside each residue class. -/

open Finset
noncomputable section
namespace Slope.Data

variable {p : Data}

private def triMap (D : ℕ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun := tri D
  map_add' f g := by simp only [tri, Pi.add_apply, sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [tri, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    rw [mul_left_comm]

private theorem corr_star (p : Data) (u n y : ℕ) :
    star (p.corr u y n) = p.corr u n y := by
  simp only [corr, tri, star_mul, star_sum, star_star, star_inv₀, star_natCast]
  ring

private theorem mass_corr (p : Data) (u m : ℕ) :
    (p.mass u m : ℂ) =
      ∑ y ∈ (p.ys u).filter (fun y => p.m0 u y = m),
      ∑ n ∈ (p.ys u).filter (fun n => p.m0 u n = m), p.corr u n y := by
  let A := (p.ys u).filter fun y => p.m0 u y = m
  let F := fun (n y k : ℕ) => p.line u n k * star (p.line u y k)
  calc
    _ = triMap p.D (∑ y ∈ A, ∑ n ∈ A, (p.α n * star (p.α y)) • F n y) := by
      rw [show ⇑(triMap p.D) = tri p.D from rfl]
      simp only [mass, tri, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [block, star_sum, star_mul, mul_sum, sum_mul]
      rw [Finset.sum_apply (M := fun _ : ℕ => ℂ) (i+j)]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.sum_apply (M := fun _ : ℕ => ℂ) (i+j)]
      refine sum_congr rfl fun n _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      unfold F
      ring
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl

private theorem mass_group (p : Data) (u : ℕ) (hlt : ∀ n, p.m0 u n < p.q u) :
    (∑ m ∈ range (p.q u), (p.mass u m : ℂ)) =
      ∑ y ∈ p.ys u, ∑ n ∈ p.ys u,
        if p.m0 u n = p.m0 u y then p.corr u n y else 0 := by
  simp only [mass_corr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq_of_mem _ _ _ (mem_range.mpr (hlt y))]

private def greaterTerm (p : Data) (u n y : ℕ) : ℂ :=
  if y < n ∧ p.m0 u n = p.m0 u y then p.corr u n y else 0

private theorem corr_split (p : Data) (u n y : ℕ) :
    (if p.m0 u n = p.m0 u y then p.corr u n y else 0) =
      (if n = y then p.corr u n y else 0) + greaterTerm p u n y + star (greaterTerm p u y n) := by
  rcases lt_trichotomy n y with h|h|h
  · simp [greaterTerm, h, h.not_gt, h.ne, eq_comm (a := p.m0 u y) (b := p.m0 u n)]
    split <;> simp only [← Complex.star_def, corr_star, star_zero]
  · subst n
    simp [greaterTerm]
  · simp [greaterTerm, h, h.not_gt, h.ne']

private theorem mass_split (p : Data) (u : ℕ) (hlt : ∀ n, p.m0 u n < p.q u) :
    (∑ m ∈ range (p.q u), (p.mass u m : ℂ)) =
      (∑ y ∈ p.ys u, p.corr u y y) +
      (∑ y ∈ p.ys u, ∑ n ∈ p.ys u, greaterTerm p u n y) +
      star (∑ y ∈ p.ys u, ∑ n ∈ p.ys u, greaterTerm p u n y) := by
  rw [mass_group p u hlt]
  simp only [corr_split, sum_add_distrib, star_sum]
  congr 1
  · congr 1
    exact sum_congr rfl fun y hy => sum_ite_eq_of_mem' _ _ _ hy
  · exact sum_comm

private theorem q_lower {a b c d e g h j v w z : ℝ}
    (hp : p.OKBase a b c d e g h j v w z) {u : ℕ} (hu : u ∈ p.U) :
    v ≤ (p.q u : ℝ) := (hp.q_lo u hu).le

private theorem shift_bound (hp : p.OK) {u y f : ℕ} (hu : u ∈ p.U)
    (hf : 0 < f) (hn : p.nth f u y ∈ p.ys u) : f ∈ p.shifts := by
  have hq : 0 < (p.q u : ℝ) := by exact_mod_cast hp.q_pos u hu
  have hX : 0 ≤ p.X := le_trans (by norm_num) hp.big
  refine mem_Icc.mpr ⟨hf, Nat.le_floor ?_⟩
  apply le_of_mul_le_mul_left _ hq
  calc
    _ ≤ (p.nth f u y : ℝ) := by
      rw [nth, Nat.cast_add, Nat.cast_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ ≤ 2 * p.X^20000 := hp.y_hi _ (mem_filter.mp hn).1
    _ = p.X^19923 * (2 * p.X^77) := by
      rw [show 20000 = 19923 + 77 by rfl, pow_add, mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · exact q_lower hp hu
      · exact mul_nonneg (by norm_num) (pow_nonneg hX _)

private theorem greater_shifts (hp : p.OK) {u y : ℕ} (hu : u ∈ p.U) (hy : y ∈ p.ys u) :
    (∑ n ∈ p.ys u, greaterTerm p u n y) =
      ∑ f ∈ p.shifts, if p.valid f u y then p.corr u (p.nth f u y) y else 0 := by
  unfold greaterTerm
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun f _ => p.nth f u y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro f hf
    obtain ⟨hf', hv⟩ := mem_filter.mp hf
    have hlt : y < p.nth f u y :=
      Nat.lt_add_of_pos_right (Nat.mul_pos (hp.q_pos u hu) (mem_Icc.mp hf').1)
    refine mem_filter.mpr ⟨hv.2, hlt, (m0_eq hp hu hv.2 hy).mpr ?_⟩
    exact (Nat.modEq_iff_dvd' hlt.le).mpr (by simp [nth]) |>.symm
  · intro f hf g hg he
    exact Nat.eq_of_mul_eq_mul_left (hp.q_pos u hu) (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨hn', hlt, he⟩ := mem_filter.mp hn
    obtain ⟨f, hf⟩ := (Nat.modEq_iff_dvd' hlt.le).mp ((m0_eq hp hu hn' hy).mp he).symm
    have hpos : 0 < f := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at hf
      omega
    have heq : p.nth f u y = n := by rw [nth, ← hf, Nat.add_sub_of_le hlt.le]
    have hmem : p.nth f u y ∈ p.ys u := heq.symm ▸ hn'
    exact ⟨f, mem_filter.mpr ⟨shift_bound hp hu hpos hmem, hy, hmem⟩, heq⟩

private theorem greater_off (hp : p.OK) :
    (∑ u ∈ p.U, ∑ y ∈ p.ys u, ∑ n ∈ p.ys u, greaterTerm p u n y) = p.off := by
  unfold off
  rw [sum_comm (s := p.shifts)]
  conv_rhs =>
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm (s := p.Y)]
  refine sum_congr rfl fun u hu => ?_
  calc
    _ = ∑ y ∈ p.ys u, ∑ f ∈ p.shifts,
        if p.valid f u y then p.corr u (p.nth f u y) y else 0 :=
      sum_congr rfl fun _ hy => greater_shifts hp hu hy
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun y _ hy => sum_eq_zero fun f _ => ?_
      simp [valid, hy]

theorem second_eq (hp : p.OK) : (p.second : ℂ) = p.diag + p.off + star p.off := by
  simp only [second, Complex.ofReal_sum]
  rw [diag, ← greater_off hp, star_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun u hu => mass_split p u (m0_lt hp hu)

end Slope.Data
end
