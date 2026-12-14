import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Global

/-! The wheel uses the logarithmic parameter as its input.
The lower power bound on the auxiliary prime is more than sufficient
to make the repeated-point contribution negligible. -/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}

theorem L_tendsto : Tendsto L atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n)] with X hX
  exact Nat.le_log_of_pow_le (by decide) hX

theorem D_tendsto : Tendsto D atTop atTop := FixedCluster.cut_tendsto.comp L_tendsto

theorem W_pos (X : ℕ) : 0 < W X := primorial_pos _

theorem W_pow_le_L (hL : 1 ≤ L X) : W X ^ 80 ≤ L X := by
  let t := FixedCluster.scale (L X)
  have ht : (W X:ℝ) ≤ t := FixedCluster.wh_le_scale hL
  have ht1 : 1 ≤ t := (show (1:ℝ) ≤ W X by exact_mod_cast W_pos X).trans ht
  have hn : t^1000 = (L X:ℝ) := FixedCluster.scale_pow_full _
  have hh : (W X:ℝ)^80 ≤ (L X:ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 80).trans
      ((pow_le_pow_right₀ ht1 (by decide : 80 ≤ 1000)).trans_eq hn)
  exact_mod_cast hh

theorem W_le_L (hL : 1 ≤ L X) : W X ≤ L X :=
  (Nat.le_self_pow (by decide : 80 ≠ 0) (W X)).trans (W_pow_le_L hL)

theorem eventually_six_dvd_W : ∀ᶠ X : ℕ in atTop, 6 ∣ W X := by
  filter_upwards [D_tendsto.eventually (eventually_ge_atTop 3)] with X hX
  have hp (p : ℕ) (h : Nat.Prime p) (hl : p ≤ 3) : p ∣ W X := by
    apply Nat.dvd_of_mem_primeFactors
    rw [W, primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨hl.trans hX,h⟩
  exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (hp 2 (by decide) (by decide)) (hp 3 (by decide) (by decide))

theorem eventually_pow_le (c r : ℕ) : ∀ᶠ X : ℕ in atTop, c * (L X)^r ≤ X := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt r
    (by norm_num : (1:ℝ) < 2)).comp L_tendsto
  have hm : Tendsto (fun X => (c:ℝ) * ((L X:ℝ)^r / 2^L X)) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using ht.const_mul (c:ℝ)
  filter_upwards [eventually_ge_atTop 1, hm.eventually (gt_mem_nhds zero_lt_one)] with X hX h
  refine le_trans ?_ (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
  change (c:ℝ) * ((L X:ℝ)^r / 2^L X) < 1 at h
  rw [← mul_div_assoc, div_lt_one (by positivity)] at h
  exact_mod_cast h.le

theorem eventually_H_le : ∀ᶠ X : ℕ in atTop, 100 * H X ≤ X := eventually_pow_le 100 6

theorem q_lower_five (hL : 1 ≤ L X) (hl : L X ^ 59 ≤ q ^ 10) : L X ^ 5 ≤ q := by
  by_contra! h
  have hlt := Nat.pow_lt_pow_left h (by decide : 10 ≠ 0)
  rw [← pow_mul] at hlt
  exact hlt.not_ge ((Nat.pow_le_pow_right hL (by decide : 5*10 ≤ 59)).trans hl)

theorem eventually_q_ge (q₀ : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, L X ^ 59 ≤ q ^ 10 → q₀ ≤ q := by
  filter_upwards [L_tendsto.eventually (eventually_ge_atTop q₀),
    L_tendsto.eventually (eventually_ge_atTop 1)] with X hX hL q hq
  exact hX.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans (q_lower_five hL hq))

theorem eventually_count_small {v : ℝ} (hv : 0 < v) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, L X ^ 59 ≤ q ^ 10 →
      2 * (40 * (L X:ℝ))^4 / q < v := by
  have h := (tendsto_natCast_atTop_atTop.comp L_tendsto :
    Tendsto (fun X => (L X:ℝ)) atTop atTop)
  filter_upwards [L_tendsto.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_gt_atTop (2*40^4/v))] with X hL hx q hq
  have hL' : (0:ℝ) < L X := by exact_mod_cast (show 0 < L X from hL)
  have hq' : (L X:ℝ)^5 ≤ q := by exact_mod_cast q_lower_five hL hq
  have hq0 := (pow_pos hL' 5).trans_le hq'
  rw [div_lt_iff₀ hq0]
  calc
    _ = 2*40^4*(L X:ℝ)^4 := by ring
    _ < ((L X:ℝ)*v)*(L X:ℝ)^4 :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hv).mp hx) (by positivity)
    _ = v*(L X:ℝ)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq' hv.le

theorem f_nonneg (X : ℕ) (x : ℤ) : 0 ≤ f X x := by
  have hw : 0 ≤ PrimeMid.w x.toNat := by
    rw [PrimeMid.w]
    split
    next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    next => exact le_rfl
  unfold f c0 cW
  positivity

theorem Sample.W_le_H (hs : Sample X A q a b N₀ E) : W X ≤ H X :=
  (Nat.le_mul_of_pos_left (W X) (Nat.mul_pos (by decide) hs.prime.pos)).trans hs.upper

theorem Sample.I_lower (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    X ≤ 30 * W X * (I X b).card :=
  FixedCluster.starts_lower (W_pos X) (FixedCluster.wheelShifts_lt hs.wheel)
    ((Nat.mul_le_mul_left _ hs.W_le_H).trans hH)

theorem Sample.I_nonempty (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    (I X b).Nonempty := by
  have hw := (W_pos X).trans_le hs.W_le_H
  have hX : 0 < X := by omega
  have hpos := hX.trans_le (hs.I_lower hH)
  exact card_pos.mp (Nat.pos_of_mul_pos_left hpos)

theorem Sample.windows_nonempty (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X) :
    (windows X b E).Nonempty := hs.ne.product (hs.I_nonempty hH)

variable [NeZero q] {ω : ℕ × ℕ}

theorem Sample.coord_raw (hs : Sample X A q a b N₀ E)
    (hω : ω ∈ windows X b E) (z : ZMod q) :
    X ≤ ω.1 ∧ ω.1 ≤ 2*X ∧ X / 3 < ω.2 + W X * z.val ∧
    ω.2 + W X * z.val ≤ 2*X/5 + H X := by
  obtain ⟨hN,hn⟩ := mem_product.mp hω
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs.sub hN)
  obtain ⟨h₃,h₄,-⟩ := FixedCluster.mem_starts.mp hn
  have hz : W X * z.val ≤ H X := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (z.val_lt.le.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 20)))).trans hs.upper

  exact ⟨h₁,h₂,by omega,by omega⟩

theorem Sample.coord_bounds (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X)
    (hω : ω ∈ windows X b E) (z : ZMod q) :
    ((X:ℤ) ≤ 5 * coord X ω z ∧ coord X ω z ≤ 2*(X:ℤ)) ∧
    ((X:ℤ) ≤ 5 * ((ω.1:ℤ) - coord X ω z) ∧ (ω.1:ℤ) - coord X ω z ≤ 2*(X:ℤ)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.coord_raw hω z
  rw [coord, ← Int.natCast_mul, ← Int.natCast_add]
  omega

theorem Sample.f_le (hs : Sample X A q a b N₀ E) (hH : 100 * H X ≤ X)
    (hν : Sieve X ν) (hω : ω ∈ windows X b E) (z : ZMod q) :
    0 ≤ F X ω z ∧ F X ω z ≤ wt X ν ω z ∧ wt X ν ω z ≤ (40 * (L X:ℝ))^2 := by
  obtain ⟨hx,hy⟩ := hs.coord_bounds hH hω z
  obtain ⟨hx0,hxf,hx1⟩ := hν.2 _ hx.1 hx.2
  obtain ⟨hy0,hyf,hy1⟩ := hν.2 _ hy.1 hy.2
  refine ⟨?_, ?_, ?_⟩
  · rw [F]
    split
    · exact mul_nonneg hx0 hy0
    · exact le_rfl
  · rw [F, wt]
    split
    · exact mul_le_mul hxf hyf hy0 (hx0.trans hxf)
    · exact mul_nonneg (hx0.trans hxf) (hy0.trans hyf)
  · rw [wt, sq]
    exact mul_le_mul hx1 hy1 (hy0.trans hyf) (by positivity)

end ShortAP
