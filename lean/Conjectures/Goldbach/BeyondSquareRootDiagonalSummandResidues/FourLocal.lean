import Mathlib

/- Local densities for the progression average of a four-shift sieve. -/
namespace GBDiag.Four
noncomputable section
open Finset
open scoped BigOperators

def shift (u v : ℤ) : Fin 4 → ℤ := ![0, u, v, u + v]

def density {σ : Type*} (p : ℕ) (A : Finset σ) : ℝ :=
  if A.card = 0 then 1 else if A.card = 1 then 1 / p else 0

def form (W b a : ℕ) (u v z : ℤ) (i : Fin 4) (y : Unit → ℤ) : ℤ :=
  W * (z + y () * a + shift u v i) + b

def residue (W b a : ℕ) (u v z : ℤ) (p : ℕ) (i : Fin 4)
    (y : Unit → ZMod p) : ZMod p :=
  W * (z + y () * a + (shift u v i : ZMod p)) + b

theorem form_cast (W b a : ℕ) (u v z : ℤ) (p : ℕ) (i : Fin 4) (y : Unit → ℤ) :
    (form W b a u v z i y : ZMod p) =
      residue W b a u v z p i (fun j => (y j : ZMod p)) := by
  simp [form, residue]

private theorem shift_inj {u v : ℤ} {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ (u * v * (u - v) * (u + v)).natAbs) :
    Function.Injective (fun i => (shift u v i : ZMod p)) := by
  have h : ((u * v * (u - v) * (u + v) : ℤ) : ZMod p) ≠ 0 := by
    intro he
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    exact hp (by simpa using hd)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, ne_eq, mul_eq_zero,
    not_or, sub_eq_zero] at h
  obtain ⟨⟨⟨hu, hv⟩, huv⟩, hs⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [shift, hu, hv, huv, hs, Ne.symm hu, Ne.symm hv, Ne.symm huv, Ne.symm hs]

private theorem singleton_count {W a p : ℕ} [Fact p.Prime] (b : ℕ) (u v z : ℤ)
    (hW : (W : ZMod p) ≠ 0) (ha : (a : ZMod p) ≠ 0) (i : Fin 4) :
    (univ.filter (fun y => residue W b a u v z p i y = 0)).card = 1 := by
  let y₀ : Unit → ZMod p := fun _ =>
    ((-(b : ZMod p)) / W - z - (shift u v i : ZMod p)) / a
  have h₀ : residue W b a u v z p i y₀ = 0 := by
    unfold residue y₀
    rw [div_mul_cancel₀ _ ha, show (z : ZMod p) +
      (-(b : ZMod p) / W - z - (shift u v i : ZMod p)) + (shift u v i : ZMod p) =
        -(b : ZMod p) / W by ring, mul_div_cancel₀ _ hW, neg_add_cancel]
  refine card_eq_one.mpr ⟨y₀, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun hy => ?_, fun hy => hy.symm ▸ h₀⟩
  have h := hy.trans h₀.symm
  unfold residue at h
  have he := mul_right_cancel₀ ha (add_left_cancel
    (add_right_cancel (mul_left_cancel₀ hW (add_right_cancel h))))
  funext j
  cases j
  exact he

theorem density_eq {σ : Type*} {W a D p : ℕ} {u v : ℤ}
    (b : ℕ) (z : ℤ) (f : σ → Fin 4) (hf : Function.Injective f)
    (hw : W ∣ D) (ha : a ∣ D) (hdisc : (u * v * (u - v) * (u + v)).natAbs ∣ D)
    (hp : p.Prime) [NeZero p] (hD : ¬ p ∣ D) (A : Finset σ) :
    ((univ.filter (fun y => ∀ s ∈ A, residue W b a u v z p (f s) y = 0)).card : ℝ) /
      (p : ℝ)^Fintype.card Unit = density p A := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hw' : (W : ZMod p) ≠ 0 :=
    fun he => hD (((ZMod.natCast_eq_zero_iff _ _).mp he).trans hw)
  have ha' : (a : ZMod p) ≠ 0 :=
    fun he => hD (((ZMod.natCast_eq_zero_iff _ _).mp he).trans ha)
  by_cases h₀ : A.card = 0
  · have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [card_eq_zero.mp h₀]
    simp [density, ZMod.card, hpr]
  by_cases h₁ : A.card = 1
  · obtain ⟨s, rfl⟩ := card_eq_one.mp h₁
    simp [density, singleton_count b u v z hw' ha']
  have hinj := shift_inj (p := p) (u := u) (v := v) (fun he => hD (he.trans hdisc))
  have he : univ.filter (fun y => ∀ s ∈ A, residue W b a u v z p (f s) y = 0) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro y _ hy
    obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have h := (hy s hs).trans (hy t ht).symm
    unfold residue at h
    exact hst (hf (hinj (add_left_cancel (mul_left_cancel₀ hw' (add_right_cancel h)))))
  simp [he, density, h₀, h₁]

/-- A one-dimensional integer box has the same average as the natural range. -/
def axis (n : ℕ) (_ : Unit) : Finset ℤ := Icc 0 ((n : ℤ) - 1)

theorem axis_card (n : ℕ) (i : Unit) : (axis n i).card = n := by
  simp [axis]

theorem axis_expect (n : ℕ) (g : ℤ → ℝ) :
    (𝔼 y ∈ Fintype.piFinset (axis n), g (y ())) = 𝔼 r ∈ range n, g r := by
  symm
  refine expect_bij (fun r _ (_ : Unit) => (r : ℤ)) ?_ (by intros; rfl) ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (by omega)
  · intro r _ t _ he
    exact Nat.cast_injective (congrFun he ())
  · intro y hy
    have h := mem_Icc.mp (Fintype.mem_piFinset.mp hy ())
    refine ⟨(y ()).toNat, mem_range.mpr (by omega), ?_⟩
    funext i
    cases i
    exact Int.toNat_of_nonneg h.1

theorem axis_error {n : ℕ} (hn : 1 ≤ n) (g : ℤ → ℝ) (μ E : ℝ)
    (he : |(𝔼 y ∈ Fintype.piFinset (axis n), g (y ())) - μ| ≤ E / n) :
    |∑ r ∈ range n, (g r - μ)| ≤ E := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [axis_expect, expect_eq_sum_div_card, card_range, div_sub' hn'.ne',
    abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn'] at he
  simpa [sum_sub_distrib, nsmul_eq_mul] using he

theorem assemble (n : ℕ) (F : Fin 4 → ℕ → ℝ) (μ : Finset (Fin 4) → ℝ) (E : ℝ)
    (hs : ∀ S, |∑ r ∈ range n, ((∏ i ∈ S, F i r) - μ S)| ≤ 2 * E) :
    |∑ r ∈ range n, ((∏ i, (F i r + 1)) - ∑ S ∈ univ.powerset, μ S)| ≤ 32 * E := by
  simp_rw [prod_add_one, ← sum_sub_distrib]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun S _ => hs S)).trans ?_)
  norm_num [sum_const, nsmul_eq_mul, card_powerset]
  linarith

theorem total_density (μ : Finset (Fin 4) → ℝ) (h : ∀ S, |μ S - 1| ≤ 1) :
    0 ≤ ∑ S ∈ univ.powerset, μ S ∧ (∑ S ∈ univ.powerset, μ S) ≤ 32 := by
  refine ⟨sum_nonneg (fun S _ => by linarith [(abs_le.mp (h S)).1]), ?_⟩
  refine (sum_le_sum (g := fun _ => (2 : ℝ)) (fun S _ => ?_)).trans ?_
  · linarith [(abs_le.mp (h S)).2]
  · norm_num [sum_const, nsmul_eq_mul, card_powerset]

theorem lcm_dvd_modulus {ι : Type*} (W : ℕ) (D : ℤ) (I : Finset ι) (k : ι → ℤ)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    Nat.lcm (k i).natAbs (k j).natAbs ∣ W * (D * ∏ l ∈ I, k l).natAbs := by
  have h : ∀ l ∈ I, (k l).natAbs ∣ (D * ∏ t ∈ I, k t).natAbs := by
    intro l hl
    exact Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_right (dvd_prod_of_mem k hl) _)
  exact dvd_mul_of_dvd_right (Nat.lcm_dvd (h i hi) (h j hj)) W

end
end GBDiag.Four
