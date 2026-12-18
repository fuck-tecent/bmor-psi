import Conjectures.Cuts.Refute20a9f61063251284452456cd.Charges

noncomputable section
namespace Shift20.Dir
open Finset Real Filter

private lemma harm_ones (K : ℕ) : (∑ n ∈ Icc 1 K, 1 / (n:ℝ)) = harmonic K := by
  simp [harmonic_eq_sum_Icc, one_div]

private lemma multiples_cost (K p : ℕ) (hp : 0 < p) :
    (∑ n ∈ Icc 1 K, if p^2 ∣ n then 1 / (n:ℝ) else 0) ≤
    (1/(p:ℝ)^2) * harmonic K := by
  rw [← sum_filter, ← harm_ones, mul_sum]
  have hp' : 0 < p^2 := by positivity
  apply sum_le_sum_of_injOn (fun n => n / p^2)
  · intro m hm n hn hmn
    simp only [mem_coe,mem_filter] at hm hn
    exact (Nat.mul_div_cancel' hm.2).symm.trans
      ((congrArg (p^2 * ·) hmn).trans (Nat.mul_div_cancel' hn.2))
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,d⟩ := mem_filter.mp hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 d) hp',
      (Nat.div_le_self _ _).trans hn2⟩
  · intro n hn
    have he : (p:ℝ)^2 * ↑(n / p^2) = n := by exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hn).2
    rw [one_div,one_div,one_div,← mul_inv,he]
  · intros; positivity

private lemma square_cost_le (P K : ℕ) :
    squareCost P K ≤ (∑ p ∈ Icc (P+1) K, 1 / (p:ℝ)^2) * harmonic K := by
  calc
    _ ≤ ∑ n ∈ Icc 1 K, ∑ p ∈ Icc (P+1) K, (if p^2 ∣ n then 1/(n:ℝ) else 0) := by
      apply sum_le_sum
      intro n hn
      split
      next h =>
        obtain ⟨p,hp,hd⟩ := h
        refine le_trans ?_ 
          (single_le_sum (f := fun p => if p^2 ∣ n then 1/(n:ℝ) else 0)
            (fun _ _ => by split <;> positivity) hp)
        exact le_of_eq (ite_eq_left hd).symm
      next => exact sum_nonneg fun _ _ => by split <;> positivity
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun p hp => multiples_cost K p (Nat.zero_lt_succ P |>.trans_le (mem_Icc.mp hp).1)

private lemma square_tail (P K : ℕ) :
    (∑ p ∈ Icc (P+1) K, 1/(p:ℝ)^2) ≤ ∑' n : ℕ, 1 / ((n + P : ℕ):ℝ)^2 := by
  have h : Summable (fun n : ℕ => 1 / ((n + P : ℕ):ℝ)^2) :=
    (summable_nat_add_iff P).mpr (summable_one_div_nat_pow.mpr (by decide))
  refine le_trans ?_ (h.sum_le_tsum (Icc 1 K) (fun _ _ => by positivity))
  apply sum_le_sum_of_injOn (fun p => p-P)
  · intro p hp q hq he
    have := (mem_Icc.mp hp).1
    have := (mem_Icc.mp hq).1
    dsimp at he
    omega
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    apply mem_Icc.mpr
    omega
  · intro p hp
    rw [Nat.sub_add_cancel (le_trans (Nat.le_succ _) (mem_Icc.mp hp).1)]
  · intros; positivity

theorem square_loss (ρ : ℝ) (hr : 0 < ρ) :
    ∃ P : ℕ, 16 ≤ P ∧ ∀ᶠ K : ℕ in Filter.atTop, squareCost P K ≤ ρ * Real.log K := by
  obtain ⟨P,hp,h⟩ := ((eventually_ge_atTop (16:ℕ)).and
    ((tendsto_sum_nat_add (fun n : ℕ => 1/(n:ℝ)^2)).eventually
      (gt_mem_nhds (by positivity : 0 < ρ/2)))).exists
  refine ⟨P,hp,?_⟩
  have ht : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with K hk
  have hh : 0 ≤ (harmonic K : ℝ) := by rw [← harm_ones]; positivity
  calc
    _ ≤ ρ / 2 * harmonic K := (square_cost_le P K).trans
      (mul_le_mul_of_nonneg_right ((square_tail P K).trans h.le) hh)
    _ ≤ ρ / 2 * (2*log K) := mul_le_mul_of_nonneg_left
      ((harmonic_le_one_add_log K).trans (by linarith)) (by positivity)
    _ = _ := by ring

private lemma gap_eq (X R : ℕ) (hr : R ≤ X) :
    gapCost X R = (harmonic X:ℝ) - harmonic R := by
  have he : (Icc 1 X).filter (fun n => ¬ R < n) = Icc 1 R := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [gapCost, ← sum_filter, eq_sub_iff_add_eq, ← harm_ones, ← harm_ones, ← he]
  exact sum_filter_add_sum_filter_not (Icc 1 X) (fun n => R < n) (fun n => 1/(n:ℝ))

theorem gap_loss (α : ℝ) (ha : 0 < α) (ha' : α < 1/10) :
    ∀ᶠ K : ℕ in atTop, gapCost ⌊(K:ℝ)^(1/2-α)⌋₊ ⌊(K:ℝ)^(1/2-2*α)⌋₊ ≤ 2*α*Real.log K := by
  have ht : Tendsto (fun K : ℕ => Real.log K) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/α)),
    eventually_ge_atTop 1] with K hK hk
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hu := Real.rpow_le_rpow_of_exponent_le hk' (show 1/2-2*α ≤ 1/2-α by linarith)
  rw [gap_eq _ _ (Nat.floor_mono hu)]
  have hl := log_le_harmonic_floor ((K:ℝ)^(1/2-2*α)) (by positivity)
  have hb := harmonic_floor_le_one_add_log ((K:ℝ)^(1/2-α))
    (Real.one_le_rpow hk' (by linarith))
  rw [Real.log_rpow (by positivity)] at hb hl
  linarith [(div_le_iff₀ ha).mp hK]

end Shift20.Dir
