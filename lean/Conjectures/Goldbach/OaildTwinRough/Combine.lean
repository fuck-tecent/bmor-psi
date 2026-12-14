import Conjectures.Goldbach.OaildTwinRough.Convenient

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

def small (X : ℕ) := ⌊(X:ℝ) ^ (49/100:ℝ)⌋₊
def shortCost (X : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (small X), (endpointError X q:ℝ)
def longCost (X : ℕ) : ℝ :=
  ∑ q ∈ good X, |ap X q - (1 / (q.totient:ℝ)) * cop X q|
def cost (N X : ℕ) : ℝ :=
  ∑ q ∈ moduli N, |ap X q - (X:ℝ) / q.totient|

lemma cost_split {N X : ℕ} (hn : N ≤ X) (hX : 2 ≤ X) (hL : 1 ≤ Real.log X)
    (hy : (cut N:ℝ) ≤ (N:ℝ) ^ (26/100:ℝ)) :
    cost N X ≤ shortCost X + (longCost X +
      (shortCost X + 6 * Real.log X ^ 2) * (2 * Real.log X)^2) := by
  let S := (moduli N).filter fun q => q ≤ small X
  let T := (moduli N).filter fun q => ¬ q ≤ small X
  let G := fun q : ℕ => |ap X q - (X:ℝ) / q.totient|
  let R := fun q : ℕ => |ap X q - (1 / (q.totient:ℝ)) * cop X q|
  let B := shortCost X + 6 * Real.log X ^ 2
  have mem {q : ℕ} (hq : q ∈ moduli N) : q ∈ Icc 1 X ∧ q.Coprime 2 :=
    ⟨(modulus_data hn (by omega) hq).1,(modulus_data hn (by omega) hq).2.1⟩
  have h1 : (endpointError X 1:ℝ) ≤ shortCost X := by
    apply single_le_sum (f:=fun q => (endpointError X q:ℝ)) (fun _ _ => by positivity)
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact mem_Icc.mpr ⟨le_rfl,Nat.floor_pos.mpr (Real.one_le_rpow hx (by norm_num))⟩
  have hb : 0 ≤ B := by unfold B; exact add_nonneg (le_trans (by positivity) h1) (by positivity)
  have hsmall : (∑ q ∈ S, G q) ≤ shortCost X := by
    refine le_trans (b := ∑ q ∈ S, (endpointError X q:ℝ)) (sum_le_sum ?_) ?_
    · intro q hq
      have h := mem (mem_filter.mp hq).1
      exact ap_err X (mem_Icc.mp h.1).1 h.2
    · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro q hq
      obtain ⟨hm,hs⟩ := mem_filter.mp hq
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem hm).1).1,hs⟩
  have hlarge : (∑ q ∈ T, G q) ≤ longCost X + B * (2 * Real.log X)^2 := by
    calc
      _ ≤ ∑ q ∈ T, (R q + B * (1 / (q.totient:ℝ))) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hq0,hqx⟩ := mem_Icc.mp (mem (mem_filter.mp hq).1).1
        refine (abs_sub_le _ ((1 / (q.totient:ℝ)) * cop X q) _).trans
          (add_le_add le_rfl ?_)
        rw [show 1 / (q.totient:ℝ) * cop X q - (X:ℝ) / q.totient =
          (cop X q - X) * (1 / (q.totient:ℝ)) by ring, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 1 / (q.totient:ℝ))]
        exact mul_le_mul_of_nonneg_right ((cop_err hX hL hq0 hqx).trans
          (add_le_add h1 le_rfl)) (by positivity)
      _ = (∑ q ∈ T, R q) + B * ∑ q ∈ T, 1 / (q.totient:ℝ) := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
        apply add_le_add
        · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
          intro q hq
          obtain ⟨hm,hl⟩ := mem_filter.mp hq
          exact long_convenient hn hX hy hm (lt_of_not_ge hl)
        · apply mul_le_mul_of_nonneg_left _ hb
          refine le_trans (b := ∑ q ∈ Icc 1 X, 1 / (q.totient:ℝ))
            (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ?_
          · exact fun q hq => (mem (mem_filter.mp hq).1).1
          · refine (sum_totient_reciprocal_le X).trans ?_
            exact pow_le_pow_left₀ (harmonic_real_nonneg X) (harmonic_le_twice_log le_rfl hL) 2
  unfold cost
  rw [← sum_filter_add_sum_filter_not (moduli N) (fun q => q ≤ small X)]
  exact add_le_add hsmall hlarge

lemma cost_arith {s t M C x L : ℝ} (hm : 0 < M) (hx : 0 ≤ x) (hl : 1 ≤ L)
    (h6 : L^6 ≤ x) (hs : s ≤ M*x/L^4) (ht : t ≤ C*x/L^2) :
    s + (t + (s + 6*L^2) * (2*L)^2) ≤ (5*M + C + 24)*x/L^2 := by
  have hl0 : 0 < L := by linarith
  have h2 : 1 ≤ L^2 := one_le_pow₀ hl
  have hs' : M*x/L^4 ≤ M*x/L^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide : 2 ≤ 4))
  have he : (M*x/L^4 + 6*L^2) * (2*L)^2 ≤ (4*M + 24)*x/L^2 := by
    field_simp
    linarith
  refine le_trans (add_le_add (hs.trans hs') (add_le_add ht
    ((mul_le_mul_of_nonneg_right (add_le_add hs le_rfl) (sq_nonneg (2*L))).trans he))) ?_
  exact le_of_eq (by ring)

lemma log_tends : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma cost_bound (hMay : MayInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X →
      cost N X ≤ B * X / (Real.log X)^2 := by
  obtain ⟨C,hC,h⟩ := convenient_bound hMay
  obtain ⟨M,hM,hM'⟩ := roughFifthBVSubHalf (49/100) 4 (by norm_num) (by norm_num)
  have hs : ∀ᶠ X : ℕ in atTop, shortCost X ≤ M*X / (Real.log X)^4 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hM'] with X hX
    rw [Real.rpow_neg (Real.log_natCast_nonneg X), ← div_eq_mul_inv,
      show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast] at hX
    exact hX
  have hl : ∀ᶠ X : ℕ in atTop, (Real.log X)^6 ≤ (X:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_log_rpow_le_rpow 6 (by norm_num : (0:ℝ) < 1))] with X hX
    rw [show (6:ℝ) = ↑(6:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one] at hX
    exact hX
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp ((hs.and hl).and (log_tends.eventually_ge_atTop (1:ℝ)))
  refine ⟨5*M+C+24,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (3:ℕ), cut_estimates] with N hN h3 hy
  intro X hn
  obtain ⟨⟨hb,h6⟩,hL⟩ := h₀ X (hN.trans hn)
  exact (cost_split hn (by omega) hL hy.2.2.1).trans
    (cost_arith hM (Nat.cast_nonneg _) hL h6 hb (h X (h3.trans hn)))

end
end Conjectures.Goldbach.OaildTwinRough_aux
