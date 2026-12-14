import Conjectures.Erdos.P468.Collision

/-! ## Admissible signed equations for the second exceptional set -/

section P468SieveInput

noncomputable section
namespace P468Cover
open P468Spec P468Check Finset Filter Real
open scoped Classical

/-- The q-fiber of an admissible nonzero-offset equation, with Y = N/b. -/
def fiber (y j b B : ℕ) :=
  qSet (N y) ((N y:ℝ)/b) B (coeff y j) (offset y b)

theorem two_X_le_N (y : ℕ) : 2 * X y ≤ N y := by
  have h : 2 ≤ 2 * A y := Nat.le_mul_of_pos_right _ (A_pos y)
  exact Nat.mul_le_mul_right _ h

theorem N_top : Tendsto (fun y => (N y:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ)] with y hy
  have ha : y ≤ A y := (by nlinarith : y ≤ y^2).trans (base_bounds hy).1
  have hn : 2 * A y ≤ N y := Nat.le_mul_of_pos_right _ (X_pos y)
  exact_mod_cast (by omega : y ≤ N y)

theorem root_four (n : ℕ) : ((n:ℝ)^(1/4:ℝ))^4 = n := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

theorem above_z {n q : ℕ} (hn : 0 < n) (hh : 0 < h n) (hq : n < q^4) : z n < q := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz₁ : 1 ≤ z n := one_le_rpow hn' (by positivity)
  have hz : z n ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [← P468Sieve.power_z hn' hh]
    simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by omega : 1 ≤ 2*h n)
  refine hz.trans_lt ?_
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [root_four]
  exact_mod_cast hq

theorem Y_bounds {n b : ℕ} (hn : 0 < n) (hb : 0 < b) (hbn : b^4 ≤ n) :
    (n:ℝ)^(3/4:ℝ) ≤ (n:ℝ) / b ∧ (n:ℝ) / b ≤ n := by
  have hn' : (0:ℝ) < n := by positivity
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hh : (b:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [root_four]
    exact_mod_cast hbn
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, div_le_self (by positivity) hb'⟩
  calc
    _ ≤ (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(1/4:ℝ) := by gcongr
    _ = _ := by rw [← rpow_add hn']; norm_num

theorem delta_bound {y b j B : ℕ} (hx : 648 * A y ^ 3 < X y)
    (hb : 0 < b) (hbn : b^4 ≤ N y) (hB : B ∈ sums b) :
    (delta B (coeff y j) (offset y b) : ℝ) ≤ (N y:ℝ)^4 := by
  have hxN := two_X_le_N y
  have ha := A_pos y
  have hX := X_pos y
  have haa : A y ^ 2 ≤ N y := by
    have h := (size_X hx).1
    rw [sq,N]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hσ := small_sig hx hb (b_square hbn)
  have hσ' := small_sig hx ha haa
  have hh := (sums_bounds hb hB).2
  have hc : coeff y j ≤ N y := (Nat.sub_le _ _).trans (by omega : sig (A y) ≤ N y)
  have hd : (offset y b).natAbs ≤ N y := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_natCast,Int.natAbs_natCast]
    omega
  have he : delta B (coeff y j) (offset y b) ≤ N y^4 := by
    rw [delta,show N y^4 = N y * N y * N y * N y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hc) hd
  exact_mod_cast he

theorem h_N_pos : ∀ᶠ y : ℕ in atTop, 0 < h (N y) := by
  filter_upwards [((tendsto_log_atTop.comp tendsto_log_atTop).comp N_top).eventually_ge_atTop 1]
    with y hy
  exact (P468Sieve.h_bounds hy).1

/-- Project the very same P,q witness into the existing qSet, retaining CP=Bq+D. -/
theorem bad₂_fiber :
    ∀ᶠ y : ℕ in atTop, ∀ P ∈ bad₂ y,
      ∃ j ∈ Icc 1 (K y), ∃ b, isBase b ∧ b^4 ≤ N y ∧
        ∃ B ∈ sums b, offset y b ≠ 0 ∧
          ∃ q ∈ fiber y j b B, (coeff y j : ℤ) * P = (B:ℤ) * q + offset y b := by
  filter_upwards [h_N_pos] with y hh
  intro P hP
  obtain ⟨hp,_,j,hj,b,q,B,hb,hbn,hq,_,hqn,hpn,hlt,_,hB,hne,he⟩ := mem_bad₂.mp hP
  have hb₀ := isBase_pos hb
  have hqn' : b*q ≤ N y := hlt.le.trans (candidate_bounds hp).2.2.2
  have hqy : (q:ℝ) ≤ (N y:ℝ)/b := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hqn'
  refine ⟨j,hj,b,hb,hbn,B,hB,hne,q,?_,he⟩
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,Nat.le_floor hqy⟩,hq,
    above_z (N_pos y) hh hqn,P,(candidate_bounds hp).1,above_z (N_pos y) hh hpn,he⟩

theorem fiber_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop, ∀ j ∈ Icc 1 (K y), ∀ b : ℕ,
      isBase b → b^4 ≤ N y → offset y b ≠ 0 → ∀ B ∈ sums b,
        ((fiber y j b B).card:ℝ) ≤ c * ((N y:ℝ)/b) * (log (log (N y)))^4 / (log (N y))^2 := by
  obtain ⟨c,hc,h⟩ := appendixB
  refine ⟨c,hc,?_⟩
  filter_upwards [N_top.eventually h,regular_eventually,X_growth] with y hN g hx
  intro j hj b hb hbn hne B hB
  have hb₀ := isBase_pos hb
  obtain ⟨hl,hu⟩ := Y_bounds (N_pos y) hb₀ hbn
  exact hN _ hl hu B (coeff y j) (offset y b)
    (lt_trans zero_lt_one (sums_bounds hb₀ hB).1) (coeff_pos g hj) hne
    (delta_bound hx hb₀ hbn hB)

end P468Cover
end

end P468SieveInput

