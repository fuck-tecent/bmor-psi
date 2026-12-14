import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MomentPayAxis.lean, Apache-2.0. -/

/-!
# Exponents for the two estimates of the completed square

The scale calculus is adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure,
Part 019 (Apache-2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).

We use a fourth moment below 0.38, a sixth moment up to the switch at 0.4399,
and a complete Kloosterman sum estimate above it. The diagonal in the last
range keeps the congruence saving from the auxiliary modulus.
-/

noncomputable section
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
namespace FIGold.Price

def sharp (x : R6Axis) : Prop := x.r ≤ 53/100 - hbSplit x.n

def commonExp (x : R6Axis) (m : ℕ) : ℝ :=
  x.f*m + (r6ι+x.n+x.r+x.n)*((m-1:ℕ):ℝ) + r6ι*((2*m:ℕ):ℝ) + (r6ι+(r6ι+x.n+x.r))

def exactExp (x : R6Axis) (m : ℕ) : ℝ :=
  r6ι+x.n+x.r + ((r6ι+13*r6ι)*((2*m:ℕ):ℝ) + (r6ι+x.r+x.b)*m + 4*r6ι)

def nonzeroExp (x : R6Axis) (m : ℕ) : ℝ :=
  (r6ι+x.r+x.b)*((2*m:ℕ):ℝ) + 13*r6ι

theorem short_exponents {x : R6Axis} (hx : sharp x) (hs : x.n < 4399/10000) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ∧
      commonExp x m + exactExp x m + r6ι ≤ (x.z-1591*r6ι)*m ∧
      commonExp x m + nonzeroExp x m + r6ι ≤ (x.z-1591*r6ι)*m := by
  have hq := x.q1
  have hd := x.d1
  have hn := x.nr.1
  unfold sharp at hx
  rw [hbSplit, ite_eq_left hs] at hq hx
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_right (fun h => (not_le.mpr hs) h.1)
  by_cases h : x.n < 38/100
  · refine ⟨2, by decide, by decide, ?_, ?_⟩ <;>
      norm_num [commonExp, exactExp, nonzeroExp, R6Axis.f, R6Axis.b, R6Axis.z] <;>
      unfold r6ι r6η at * <;> linarith
  · refine ⟨3, by decide, by decide, ?_, ?_⟩ <;>
      norm_num [commonExp, exactExp, nonzeroExp, R6Axis.f, R6Axis.b, R6Axis.z] <;>
      unfold r6ι r6η at * <;> linarith

theorem long_exponents {x : R6Axis} (hx : sharp x) (hs : 4399/10000 ≤ x.n) :
    x.f + x.b + 2*x.r + 2*x.n - x.a ≤ x.z-1900*r6ι ∧
    x.f + 2*x.b + 5*x.r + x.n + x.n/2 ≤ x.z-1900*r6ι := by
  have hq := x.q1
  have hd := x.d1
  have hn := x.nr.2
  unfold sharp at hx
  rw [hbSplit, ite_eq_right (not_lt.mpr hs)] at hq hx
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_left (fun h => (not_lt.mpr hs) h.1)
  unfold R6Axis.f R6Axis.b R6Axis.z
  unfold r6ι r6η at *
  constructor <;> linarith

theorem tau_slow :
    ∀ᶠ H : ℕ in atTop, R6Up H (r3Tau (H^128)) (13*r6ι) := by
  have ht : Tendsto (fun H : ℕ => H^13) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (r6_tau_slow 1),eventually_ge_atTop 1] with H h hH
  have hu : R6Up (H^13) (H^128:ℕ) 10 := by
    refine ⟨by positivity, ?_⟩
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact_mod_cast (show H^128 ≤ (H^13)^10 by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hH (by decide))
  have hτ := (h _ hu).le
  rw [pow_one,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ H)] at hτ
  exact ⟨by positivity,by simpa only [Nat.cast_ofNat] using hτ⟩

variable {H M N Q D R F B k J e m : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem n_eq_log (h : R6Fit H M N Q D R s x) : x.n = r6Log H N := by
  have hn : 0 < N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  apply le_antisymm
  · exact r6_exp_le (h.n.trans (r6_log_eq hn).symm).le
  · exact r6_exp_le ((r6_log_eq hn).trans h.n.symm).le

theorem sharp_fit (h : R6Fit H M N Q D R s x)
    (hr : (R:ℝ) ≤ (H:ℝ)^(53/100 - r4X H N)) : sharp x := by
  unfold sharp
  rw [n_eq_log h]
  exact r6_exp_le (h.r.le.trans hr)

theorem short_denom (h : R6Fit H M N Q D R s x) (hs : x.n < 4399/10000)
    (hb : R6Up H B x.b) : B ≤ R := by
  obtain ⟨_,_,ht,_,_⟩ := x.cut.resolve_right (fun h => (not_le.mpr hs) h.1)
  exact Nat.cast_le.mp ((hb.raise (by linarith [x.b2] : x.b ≤ x.r)).le.trans_eq h.r)

theorem aux_le (h : R6Fit H M N Q D R s x) (he : e ∈ r4Aux H N) : e ≤ N := by
  have hl : x.a+2*r6ι ≤ x.n := by
    have ha := x.a1
    unfold r6ι r6η at *
    linarith [x.nr.1]
  exact Nat.cast_le.mp (((r6_fit_e h he).2.raise hl).le.trans_eq h.n)

theorem log_slow (hl : R6Slow H k J) : R6Up H (1 + Real.log ((H^128:ℕ):ℝ)) (4*r6ι) := by
  have h₁ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
    (r6_cst (by norm_num : (0:ℝ) ≤ 64) (by norm_num))
  rw [Nat.cast_pow,Real.log_pow, Nat.cast_ofNat,show (128:ℝ) = 2*64 by norm_num]
  exact ((r6_unit H).plus (h₁.times hl.log) (by linarith [r6_ιpos]) le_rfl).raise (by linarith)
def shortCost (H N R F B k m : ℕ) : ℝ :=
  let τ := r3Tau (H^128)
  (F : ℝ)^m * (12 * (N:ℝ) * R * N)^(m-1) * ((k:ℝ)+1)^(2*m) * (3*(4*(N:ℝ)*R)) *
    ((4 * (N:ℝ)*R) * ((3 * (τ:ℝ))^(2*m) * (8 * (R:ℝ) * B)^m *
      (1 + Real.log ((H^128:ℕ):ℝ))) + (4 * (R:ℝ) * B)^(2*m) * (τ:ℝ))

theorem short_cost_bound (hx : sharp x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (hτ : R6Up H (r3Tau (H^128)) (13*r6ι))
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (hs : x.n < 4399/10000) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ∧
      shortCost H N R F B k m ≤ ((H:ℝ)^(x.z-1591*r6ι))^m := by
  obtain ⟨m,hm,hm',hz,hz'⟩ := short_exponents hx hs
  refine ⟨m,hm,hm',?_⟩
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have h₃ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₄ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h₈ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have h₁₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 12) (by norm_num)
  have hk := hl.index.of_le (by positivity : 0 ≤ (k:ℝ)+1) (by linarith)
  have h₀ : R6Up H _ (commonExp x m) :=
    (((hf.power m).times ((((h₁₂.times hN).times hR).times hN).power (m-1))).times
      (hk.power (2*m))).times (h₃.times ((h₄.times hN).times hR))
  have h₁ : R6Up H _ (exactExp x m) :=
    ((h₄.times hN).times hR).times ((((h₃.times hτ).power (2*m)).times
      (((h₈.times hR).times hb).power m)).times (log_slow hl))
  have h₂ : R6Up H _ (nonzeroExp x m) :=
    (((h₄.times hR).times hb).power (2*m)).times hτ
  have h' := h₀.times (h₁.plus h₂ (c := (x.z-1591*r6ι)*m-commonExp x m-r6ι)
    (by linarith only [hz]) (by linarith only [hz']))
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ))]
  exact (h'.raise (by linarith)).le

theorem long_cost_bound (hx : sharp x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (he : e ∈ r4Aux H N)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (hs : 4399/10000 ≤ x.n) :
    (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3 *
      ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  obtain ⟨hd,ho⟩ := long_exponents hx hs
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have h₁₀ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have hτ := hl.tau (H^10) ⟨by positivity,by norm_num⟩
  have hL := (r6_unit H).plus hl.log r6_ιpos.le le_rfl
  have h₀ := ((h₁₀.power 8).times (hτ.power 8)).times (hL.power 3)
  have h₁ := (((hf.times hb).times (hR.power 2)).times (hN.power 2)).over (r6_fit_e h he).1
  have h₂ := (((hf.times (hb.power 2)).times (hR.power 5)).times hN).times hN.root
  have h' := h₀.times (h₁.plus h₂ (c := x.z-1900*r6ι)
    (by norm_num; linarith only [hd]) (by norm_num; linarith only [ho]))
  exact (h'.raise (by norm_num; linarith only [r6_ιpos])).le

/-- Truncate the first Fourier sum, then pay for both auxiliary index sets. -/
theorem phys_sum_bound {P a j : ℕ} {A A₀ : ℕ → ℝ}
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hH : 64 ≤ H) (hg : R6DispRanges H M N Q D R (r6BoxU H))
    (h : R6Fit H M N Q D R (r5DispShort H N) x) (hl : R6Slow H k J)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι)
    (T : Finset ℕ) (hT : T ⊆ r4Ds H D)
    (Z : ℕ → ℝ) (hz : ∀ e ∈ r4Aux H N, R6Up H (Z e) (x.z-1591*r6ι)) :
    let F := r6DispF N Q D (r4ZeroE H N)
    (∑ d ∈ T, ∑ e ∈ r4Aux H N, 2 *
      r5PhysCost (r5DispShort H N) H M N Q D R d e F j
        (r5DispU H N) (r5DispV J D R) (r6BoxU H) (Z e)) ≤ r4V0 H M N Q D a := by
  intro F
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he' := r4_zero_e_pos (by omega : 0 < H) N
  have hqd : Q*D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans hg.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hs.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hs.qpos).trans hqd
  have hf := r6_fit_F h hg
  have hF : F ≤ H := Nat.cast_le.mp (by simpa only [Real.rpow_one] using (hf.raise x.f2).le)
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) T.card)
    (Nat.cast_le.mpr ((card_le_card hT).trans ((card_filter_le _ _).trans (r6_band_card D))))
  have hE := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hsum := r6_sum_up hD fun d hd' => r6_sum_up hE fun e he =>
    r6_cost_phys hl h hf (hT hd') (hz e he)
  refine le_trans ?_ ((hsum.raise (b := x.v-740*r6ι)
    (by linarith only [r6_ιpos])).le.trans (r6_cost_pay h ha))
  exact sum_le_sum fun d _ => sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (r6_phys_reduced ht hH hm hs.rpos hq hd hR hN hF
      d e _ _ le_rfl) (by norm_num)

end FIGold.Price
