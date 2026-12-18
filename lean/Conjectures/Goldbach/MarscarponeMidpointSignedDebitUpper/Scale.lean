import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Euler

namespace SignedDebit.Euler
open Finset Filter MidpointWindow MidpointRows MidpointSeed
open scoped Classical Topology
noncomputable section

def amp := Real.exp (-Real.eulerMascheroniConstant)

lemma log_approx {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l atTop) (h : ∀ᶠ i in l, y i ≤ x i ∧ x i ≤ 2 * y i) :
    Tendsto (fun i => Real.log (x i) / Real.log (y i)) l (𝓝 1) := by
  have ht := ((Real.tendsto_log_atTop.comp hy).const_div_atTop (Real.log 2)).add_const 1
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hy.eventually_gt_atTop 1,h] with i hi hx
    exact (one_le_div (Real.log_pos hi)).mpr (Real.log_le_log (by linarith) hx.1)
  · filter_upwards [hy.eventually_gt_atTop 1,h] with i hi hx
    have hh := Real.log_le_log (by linarith [hx.1] : 0 < x i) hx.2
    rw [Real.log_mul (by norm_num) (by linarith)] at hh
    change _ ≤ Real.log 2 / Real.log (y i) + 1
    rw [div_le_iff₀ (Real.log_pos hi),add_mul,div_mul_cancel₀ _ (Real.log_pos hi).ne',one_mul]
    exact hh

lemma odd_limit : Tendsto (fun X : ℝ => (∏ p ∈ odd X, (1-1/(p:ℝ))) * Real.log X)
    atTop (𝓝 (2*amp)) := by
  let m := fun X : ℝ => ⌈X⌉₊-1
  let y := fun X => (m X:ℝ)
  have hb : ∀ᶠ X : ℝ in atTop, 2 ≤ y X ∧ y X ≤ X ∧ X ≤ y X + 1 := by
    filter_upwards [eventually_ge_atTop (3:ℝ)] with X hX
    have h1 := Nat.le_ceil X
    have h2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
    have h3 : 1 ≤ ⌈X⌉₊ := by exact_mod_cast (by linarith : (1:ℝ) ≤ ⌈X⌉₊)
    unfold y m
    rw [Nat.cast_sub h3,Nat.cast_one]
    constructor
    · linarith
    · constructor <;> linarith
  have hy : Tendsto y atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hb,eventually_ge_atTop (a+1)] with X h h'
    linarith only [h.2.2,h']
  have hl := log_approx (x := id) hy (by
    filter_upwards [hb] with X h
    exact ⟨h.2.1,by change X ≤ _; linarith only [h.1,h.2.2]⟩)
  have he := MidpointWorkbench.ThirdMertens.exp_E₃_tendsto_one.comp hy
  have H := ((he.mul hl).const_mul (2*amp))
  rw [one_mul,mul_one] at H
  apply H.congr'
  filter_upwards [hb,eventually_gt_atTop (2:ℝ)] with X h hX
  have hx : 1 < y X := by linarith [h.1]
  have hP : (Ioc 0 ⌊y X⌋₊).filter Nat.Prime = insert 2 (odd X) := by
    rw [show ⌊y X⌋₊ = m X from Nat.floor_natCast _]
    ext p
    rw [mem_filter,mem_Ioc,mem_insert,mem_odd,← Nat.lt_ceil]
    have h2 : 2 ≤ m X := by exact_mod_cast (show (2:ℝ) ≤ (m X:ℝ) from h.1)
    have hp : p.Prime → 2 ≤ p := fun h => h.two_le
    have h2p := Nat.prime_two
    unfold m at *
    grind
  have hp := MidpointWorkbench.ThirdMertens.prod_primes_eq hx
  rw [hP,prod_insert (by simp [mem_odd])] at hp
  norm_num at hp
  dsimp only [Function.comp_def,id_eq]
  unfold amp
  simp only [one_div]
  linear_combination -2 * Real.log X * hp

lemma mass_limit : Tendsto (fun N : ℕ => primeMass N * Real.log N / windowLength N)
    atTop (𝓝 1) := by
  have ht : Tendsto windowLeft atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*a),eventually_ge_atTop (1:ℕ)]
      with N h hN
    linarith only [(window_bounds hN).1,show 2*a ≤ (N:ℝ) from h]
  have hl := log_approx (x := fun N : ℕ => (N:ℝ)) ht (by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have h := window_bounds hN
    constructor <;> linarith only [h.1,h.2.1,h.2.2.1])
  suffices ∀ᶠ N : ℕ in atTop, 1 ≤ primeMass N*Real.log N/windowLength N ∧
      primeMass N*Real.log N/windowLength N ≤ Real.log N / Real.log (windowLeft N) from
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (this.mono fun _ h => h.1) (this.mono fun _ h => h.2)
  filter_upwards [eventually_ge_atTop (4:ℕ)] with N hN
  obtain ⟨h1,h2⟩ := mass_bounds hN
  have hb := window_bounds (N := N) (by omega)
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hl' := Real.log_pos (by linarith : (1:ℝ) < N)
  have hh := lt_of_lt_of_le (by positivity : 0 < (N:ℝ)^theta/8) hb.2.2.2
  have hy : 1 < windowLeft N + windowLength N := by linarith [hb.1]
  have hz : windowLength N / Real.log N ≤ primeMass N :=
    (div_le_div_of_nonneg_left hh.le (Real.log_pos hy)
      (Real.log_le_log (by linarith) hb.2.1)).trans h1
  constructor
  · exact (one_le_div hh).mpr ((div_le_iff₀ hl').mp hz)
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hl'.le) hh.le).trans_eq
    field_simp

lemma lost_limit {ι : Type} {l : Filter ι} {N : ι → ℕ} {X : ι → ℝ}
    (hn : Tendsto N l atTop) (hx : Tendsto X l atTop)
    (hs : ∀ᶠ i in l, (N i:ℝ)^(1/20:ℝ) ≤ X i) :
    Tendsto (fun i => ∏ p ∈ lost (N i) (X i), localFactor p) l (𝓝 1) := by
  have ht : Tendsto (fun i => X i - 1) l atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hx.eventually_ge_atTop (a+1)] with i hi
    linarith
  have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.sub ht.inv_tendsto_atTop).pow 20
  rw [sub_zero, one_pow] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [hx.eventually_ge_atTop 3,hn.eventually_ge_atTop 2,hs] with i h hN hX
    have hb : 0 ≤ 1-(X i-1)⁻¹ := by
      have := inv_anti₀ (by norm_num : (0:ℝ)<1) (show 1 ≤ X i-1 by linarith)
      simp only [inv_one] at this
      linarith
    have h1 : 1-(X i-1)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by linarith))
    refine (pow_le_pow_of_le_one hb h1 (lost_card hX hN)).trans ?_
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => hb) fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    simpa only [localFactor,one_div] using sub_le_sub_left
      (inv_anti₀ (by linarith : 0 < X i-1) (by linarith : X i-1 ≤ (p:ℝ)-1)) 1
  · exact Eventually.of_forall fun i => prod_le_one₀ (fun p hp => by
      have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
      (fun p hp => by
        have h : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
        exact sub_le_self _ (div_nonneg zero_le_one (by linarith)))

end
end SignedDebit.Euler
