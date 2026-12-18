import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Tighten
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.HitPiece

/-!
A wider sampling box for the CRT transfer of two conductor pieces.
The shell estimates are from the conductor twenty adaptation of
@zhengjieji's seventh cyclotomic proof, Parts 024 and 031 (108bb05fa).
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven Filter Real Finset NumberField CMGold
open scoped Classical BigOperators

namespace Twenty.WedgeGrid
open Twenty.ConeSelection
noncomputable section

variable {u δ t : ℝ}

private def enlarged (t a : ℝ) : ℕ := ⌊exp ((1+a)*t^100)⌋₊

private lemma enlarged_upper (t a : ℝ) : (enlarged t a:ℝ) ≤ exp ((1+a)*t^100) :=
  Nat.floor_le (exp_pos _).le

private lemma enlarged_samples (hu : 0 < u) (hu' : u ≤ 1/1000)
    (h : 1000 ≤ u*t^100) (hK : geoConst K ≤ exp (u/10*t^100))
    (ht : 0 < scaleT t) (ht' : log (scaleT t:ℝ) ≤ t^100) :
    0 < enlarged t u ∧ geoConst K * enlarged t (u/2) ≤ enlarged t (3*u/4) ∧
    (32*(enlarged t (3*u/4):ℝ)/(enlarged t u:ℝ))^⌈1024/u⌉₊ *
      (enlarged t (u/2):ℝ)^8 ≤ (scaleT t:ℝ)^(-100:ℝ) := by
  have he : u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right hu' (by positivity)
  have hl : exp ((1+0.95*u)*t^100) ≤ (enlarged t u:ℝ) :=
    slide_floor (by linarith) (by linarith)
  have hl' := (exp_pos _).trans_le hl
  refine ⟨Nat.cast_pos.mp hl',?_,?_⟩
  · refine (mul_le_mul hK (enlarged_upper t (u/2)) (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact slide_floor (by linarith) (by linarith)
  have hb : 32*(enlarged t (3*u/4):ℝ)/(enlarged t u:ℝ) ≤ exp (-(u/8)*t^100) := by
    rw [div_le_iff₀ hl']
    have hc : 32 ≤ exp (u/20*t^100) := by linarith [add_one_le_exp (u/20*t^100)]
    refine (mul_le_mul hc (enlarged_upper _ _) (by positivity) (exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb _)
    (pow_le_pow_left₀ (by positivity) (enlarged_upper t (u/2)) 8)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul,← exp_add,Real.rpow_def_of_pos (Nat.cast_pos.mpr ht),
    exp_le_exp]
  push_cast
  have hd : 1024 ≤ (⌈1024/u⌉₊:ℝ)*u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ t^100),he,ht',h]

private lemma enlarged_price {m : ℕ} {z : O} {ε c C : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/1000) (hδ : 0 < δ)
    (h : 1000 ≤ u*t^100) (ht : 0 < scaleT t) (r : ℕ)
    (hr : 8*δ + 2*(1+(r:ℝ)) ≤ exp (u/2*t^100))
    (q : FiberShell m z ε δ c C t) :
    q.selPrice (inner t) (enlarged t u) r ≤ (scaleT t:ℝ)^(8+20*u) := by
  have he : u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right hu' (by positivity)
  have hT : (scaleT t:ℝ) ≤ exp ((1+u)*t^100) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))
  have hT' : t^100-1 ≤ log (scaleT t:ℝ) := by
    rw [le_log_iff_exp_le (Nat.cast_pos.mpr ht)]
    exact slide_floor (by linarith) (by linarith)
  have hi : (inner t:ℝ) ≤ exp ((1+u)*t^100) :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))
  have hg : (gridSide δ (scaleT t):ℝ) ≤ 8*δ*exp ((1+u)*t^100) := by
    refine (Nat.floor_le (by positivity : 0 ≤ δ * (8*(scaleT t:ℝ)))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hT hδ.le]
  have hv : (gridSide δ (scaleT t):ℝ) + 2*((inner t:ℝ)+r*(enlarged t u:ℝ)) ≤
      exp ((1+1.5*u)*t^100) := by
    have hb := mul_le_mul_of_nonneg_right hr (exp_pos ((1+u)*t^100)).le
    rw [← exp_add,show u/2*t^100+(1+u)*t^100=(1+1.5*u)*t^100 by ring] at hb
    linarith only [hb,hg,hi,mul_le_mul_of_nonneg_left (enlarged_upper t u) (Nat.cast_nonneg r)]
  rw [selPrice,slidePrice]
  refine (div_le_self (by positivity) (Nat.one_le_cast.mpr q.selIndex_pos)).trans ?_
  push_cast
  refine (pow_le_pow_left₀ (by positivity) hv 8).trans ?_
  rw [← exp_nat_mul,Real.rpow_def_of_pos (Nat.cast_pos.mpr ht),exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hT' (by positivity : (0:ℝ)≤8+20*u),h,hu']

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem hit_schedule (hu : 0 < u) (hu' : u ≤ 1/1000) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ {m z ε c C} (q : FiberShell m z ε δ c C t),
      ∃ l r N M : ℕ, 0 < l ∧ geoConst K * N ≤ M ∧
        (32*(M:ℝ)/(l:ℝ))^r * (N:ℝ)^8 ≤ (scaleT t:ℝ)^(-100:ℝ) ∧
        (∀ H : ℕ, (H:ℝ)^2 ≤ (scaleT t:ℝ)^(8+u) →
          H*H * splitB q.D * q.lattice.index < N^8) ∧
        q.selPrice (inner t) l r ≤ (scaleT t:ℝ)^(8+20*u) := by
  let w : Margin := ⟨u,hu,hu'⟩
  let r := ⌈1024/u⌉₊
  have ht : Tendsto (fun t : ℝ => t^100) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [scaleT_log,w.shell_bound,
    (ht.const_mul_atTop hu).eventually (eventually_ge_atTop 1000),
    (tendsto_exp_atTop.comp (ht.const_mul_atTop
      (by positivity : 0 < u/10))).eventually (eventually_ge_atTop (geoConst K)),
    (tendsto_exp_atTop.comp (ht.const_mul_atTop
      (by positivity : 0 < u/2))).eventually (eventually_ge_atTop (8*δ+2*(1+(r:ℝ))))]
    with t ht hb h hK hr m z ε c C q
  obtain ⟨hl,hgeo,hη⟩ := enlarged_samples hu hu' h hK ht.1 ht.2.2
  refine ⟨enlarged t u,r,enlarged t (u/2),enlarged t (3*u/4),hl,hgeo,hη,?_,
    enlarged_price hu hu' hδ h ht.1 r hr q⟩
  intro H hH
  change 1000 ≤ u*t^100 at h
  change shellBudget (scaleT t) ≤ exp (u*t^100) at hb
  have he : u*t^100 ≤ (1/1000)*t^100 :=
    mul_le_mul_of_nonneg_right hu' (by positivity)
  have hn : exp ((1+u/3)*t^100) ≤ (enlarged t (u/2):ℝ) :=
    slide_floor (by linarith) (by linarith)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  rw [mul_assoc _ (splitB q.D:ℝ),← sq]
  refine lt_of_le_of_lt (mul_le_mul hH ((fixed_level q).trans hb)
    (by positivity) (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hn 8)
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr ht.1),← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ht.2.2 (by positivity : (0:ℝ)≤8+u),h]

end
end Twenty.WedgeGrid
