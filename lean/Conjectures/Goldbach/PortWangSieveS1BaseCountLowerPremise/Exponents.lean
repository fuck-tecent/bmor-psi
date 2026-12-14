import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Geometry
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MeanSquare
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.LongFactors
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MixedMoment
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Progressions

section

/-! Exponent for a variable factorization of the right-hand modulus.
We keep the size of each dyadic factor in the inequalities, since the
upper bounds for their product may be far from saturated. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

def z (x : R6Axis) (w : ℝ) := 2*x.n+4*x.r-x.d-x.a-w

structure Box (x : R6Axis) (w t : ℝ) : Prop where
  w0 : 0 ≤ w
  t0 : 0 ≤ t
  lo : x.r ≤ r6ι+w+t
  hi : w+t ≤ r6ι+x.r

variable {x : R6Axis} {w t : ℝ}

def Long (x : R6Axis) := 4399/10000 ≤ x.n ∧ x.q+5*x.r ≤ 19998/10000-5*x.n/2

theorem long_last (hx : x.r ≤ span x.n) (hs : 492/1000 ≤ x.n) : Long x := by
  have hq := x.q1
  have h : 4399/10000 ≤ x.n := by linarith
  unfold span level at hx
  rw [hbSplit, ite_eq_right (not_lt.mpr h)] at hq hx
  exact ⟨h,by linarith⟩

theorem long_exponents (hx : Long x) :
    x.f + x.b + 2*x.r + 2*x.n - x.a ≤ x.z-1900*r6ι ∧
    x.f + 2*x.b + 5*x.r + x.n + x.n/2 ≤ x.z-1900*r6ι := by
  obtain ⟨h,hs⟩ := hx
  have hd := x.d1
  have hn := x.nr.2
  obtain ⟨_,hw,_,ha,hu⟩ := x.cut.resolve_left (fun h' => (not_lt.mpr h) h'.1)
  unfold R6Axis.f R6Axis.b R6Axis.z
  unfold r6ι r6η at *
  constructor <;> linarith

theorem upper_u (x : R6Axis) : x.u ≤ 11*r6η := by
  rcases x.cut with ⟨_,_,_,_,h⟩ | ⟨_,_,_,_,h⟩
  · exact h.le
  · rw [h]; unfold r6η; norm_num

theorem b_cost (hx : x.r ≤ span x.n) :
    x.b ≤ freq x.n + 14*r6η := by
  have hq := x.q1
  have hd := x.d1
  have hu := upper_u x
  unfold R6Axis.b freq
  unfold span at *
  unfold r6η r6ι at *
  linarith

theorem freq_min (ν : ℝ) : 9/100 ≤ freq ν := by
  unfold freq span level hbSplit
  split <;> linarith

theorem ratio_exp (x : R6Axis) :
    1+(x.a+2*r6ι)+x.f+x.b-(x.n+x.n+(x.r+x.r)) ≤ 14*r6η := by
  have hu := upper_u x
  unfold R6Axis.f R6Axis.b
  unfold r6ι r6η at *
  linarith

theorem diag_exp (p : Plan x.n) (h : p.u + p.w ≤ 1-2*x.n-slack)
    (hw : w ≤ p.w) :
    x.f+2*x.n+2*x.r+x.b+p.u ≤ z x w-2000*r6ι := by
  have hu := upper_u x
  have hd := x.d1
  unfold R6Axis.f R6Axis.b z
  unfold slack r6ι r6η at *
  linarith

theorem rest_exp (p : Plan x.n)
    (h : 2*freq x.n+span x.n-x.n/2+(x.n-hbSplit x.n)+slack ≤ p.u/2+p.w)
    (hb : Box x w t) (ht : t ≤ p.t) (hr : x.r ≤ span x.n) :
    (14*r6η+r6ι) + (r6ι+x.r+(span x.n-p.u)) / 2 + x.n/2+x.n+x.f+
      2*(x.r+t)+x.b+(freq x.n+14*r6η+r6ι) ≤ z x w-2000*r6ι := by
  have hu := upper_u x
  have hd := x.d1
  have hs := p.split
  have he := hb.hi
  unfold R6Axis.f R6Axis.b z
  unfold freq at *
  unfold span at *
  unfold slack r6ι r6η at *
  linarith

variable {H M N Q D R F B k J e L W T : ℕ} {s : Bool} [hh : R6Large H]

theorem make_box (h : R6Fit H M N Q D R s x) (hw : 0 < W) (ht : 0 < T)
    (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R) : Box x (r6Log H W) (r6Log H T) := by
  have h₀ : (0:ℝ) < Real.log H := Real.log_pos hh.large
  refine ⟨div_nonneg (Real.log_natCast_nonneg W) h₀.le,
    div_nonneg (Real.log_natCast_nonneg T) h₀.le,?_,?_⟩
  · apply r6_exp_le (H := H)
    refine h.r.le.trans ((Nat.cast_le.mpr hlo).trans ?_)
    push_cast
    exact (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times
      (r6_up hw)).times (r6_up ht)).le
  · apply r6_exp_le (H := H)
    rw [Real.rpow_add r6_pos,r6_log_eq hw,r6_log_eq ht,← Nat.cast_mul]
    refine (Nat.cast_le.mpr hhi).trans ?_
    push_cast
    exact ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
      (r6_from_eq h.r)).le

theorem span_fit (h : R6Fit H M N Q D R s x)
    (hr : (R:ℝ) ≤ (H:ℝ)^(level-r4X H N)) : x.r ≤ span x.n := by
  unfold span
  rw [Price.n_eq_log h]
  exact r6_exp_le (h.r.le.trans hr)

end WangS1.Pay

end
end

section

/-! The long range uses the moving residue moment of FIGold.
Adapted from FIGold.MomentPayAxis and FIGold.MomentPay at 1ae6af01
(Apache-2.0), using a combined exponent for Q and R. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L W T : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem long_cost_bound (hx : Long x) (h : R6Fit H M N Q D R s x)
    (hl : R6Slow H k J) (he : e ∈ r4Aux H N)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) :
    (10:ℝ)^8 * (r3Tau (H^10):ℝ)^8 * (1 + Real.log H)^3 *
      ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  obtain ⟨hd,ho⟩ := long_exponents hx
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

theorem long_square {H L M N Q D R F B k J e : ℕ} {x : R6Axis} [R6Large H]
    (hH : 64 ≤ H) (hL : 0 < L) (hLH : L ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (hF : F ≤ H) (hB : B ≤ H) (hx : Long x)
    (h : R6Fit H M N Q D R (r5DispShort H N) x)
    (hl : R6Slow H k J)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ n ∈ r3SignedFrequencies B, ∀ r ∈ momentP (r5DispShort H N) H L R e,
      ‖ξ n r‖ ≤ 1) :
    momentSquare (r5DispShort H N) H L N R e F B ξ ≤ (H:ℝ)^(x.z-1591*r6ι) := by
  have hS' : r5DispShort H N = false := by
    apply Bool.eq_false_iff.mpr
    intro heq
    have h' : x.n < 4399/10000 := by
      rw [Price.n_eq_log h]
      exact of_decide_eq_true heq
    linarith [hx.1]
  rw [hS'] at hξ ⊢
  refine (long_moment (by omega) hL hLH hN hNH hR hRH (r4_aux_pos he)
    (Price.aux_le h he) hF hB (momentP false H L R e) ?_ ξ hξ).trans
    (long_cost_bound hx h hl he hf hb)
  intro r hr
  obtain ⟨hr',hc⟩ := mem_filter.mp hr
  obtain ⟨hr'',hd⟩ := mem_filter.mp hr'
  obtain ⟨h₁,h₂⟩ := mem_product.mp hr''
  have h₂' : r.2 ∈ r4Rs H R := by simpa [r5W] using h₂
  exact ⟨mem_Icc.mpr (r4_zero_r_range h₁).2,mem_Icc.mpr (r4_zero_r_range h₂').2,
    hd.2.2,hc.2.symm,hd.2.1⟩


theorem ratio {s : Bool} (h : R6Fit H M N Q D R s x) (hL : L ≤ H)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N) :
    R6Up H (1 + (L:ℝ)*e*F*B/(N^2*R^2)) (14*r6η+r6ι) := by
  have hl : R6Up H L 1 := ⟨by positivity, by rw [Real.rpow_one]; exact_mod_cast hL⟩
  have hn : (H:ℝ)^(x.n+x.n) ≤ (N:ℝ)^2 := by rw [sq]; exact r6_lower_mul h.n.le h.n.le
  have hr : (H:ℝ)^(x.r+x.r) ≤ (R:ℝ)^2 := by rw [sq]; exact r6_lower_mul h.r.le h.r.le
  exact (r6_unit H).plus ((((hl.times (r6_fit_e h he).2).times hf).times hb).over
    (r6_lower_mul hn hr)) (by unfold r6η; norm_num) (ratio_exp x)

set_option maxHeartbeats 1000000 in
theorem mixed_square (p : Plan x.n) (hx : x.r ≤ span x.n) (hs : x.n < 492/1000)
    (h : R6Fit H M N Q D R s x) (hl : R6Slow H k J) (hL : L ≤ H)
    (hτ : R6Up H (r3Tau (H^128)) (13*r6ι))
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) (he : e ∈ r4Aux H N)
    (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hw' : (W:ℝ) ≤ (H:ℝ)^p.w) (ht' : (T:ℝ) ≤ (H:ℝ)^p.t) :
    R6Up H (Phase.squareCost H L N R T e F B ((H:ℝ)^p.u)
      (Real.sqrt (2*(R:ℝ)*(H:ℝ)^(span x.n-p.u)))) (z x (r6Log H W)-1591*r6ι) := by
  have hN := r6_from_eq h.n
  have hR := r6_from_eq h.r
  have hT := r6_up (H := H) ht
  have h₁₀ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 10) (by norm_num)
  have h₂ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hmain := (((h₁₀.power 8).times (hτ.power 8)).times ((Price.log_slow hl).power 4))
  have hu := r6_exact H p.u
  have hm := ((h₂.times hR).times (r6_exact H (span x.n-p.u))).root
  have hd := (((hf.times (hN.power 2)).times (hR.power 2)).times hb).times hu
  have hbu := hb.plus hu (b_cost hx) (p.cap.trans ((freq_min x.n).trans
    (le_add_of_nonneg_right (by unfold r6η; norm_num))))
  have ha := ratio h hL hf hb he
  have ho := (((((((ha.times hm).times hN.root).times hN).times hf).times
    ((hR.times hT).power 2)).times hb).times hbu)
  obtain ⟨hd',ho'⟩ := p.costs.resolve_right (fun e => (not_le.mpr hs) e.1)
  have hdx := diag_exp p hd' (r6_exp_le ((r6_log_eq hw).le.trans hw'))
  have hox := rest_exp p ho' (make_box h hw ht hlo hhi) (r6_exp_le ((r6_log_eq ht).le.trans ht')) hx
  have hsum := hd.plus ho (c := z x (r6Log H W)-2000*r6ι)
    (by norm_num; linarith only [hdx]) (by norm_num; linarith only [hox])
  exact (hmain.times hsum).raise (by norm_num; linarith only [r6_ιpos])

end WangS1.Pay

end
end

section

/-! Conversion of a mixed square bound to physical costs. Adapted from
logtrusoul's Dyadic2kLitHighModulusGhClosure Part019 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90) allowing arbitrary W and T. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L W T j d : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]
  {Z : ℝ}

theorem count_poly (hH : 64 ≤ H) (hq : Q ≤ H) (hR : R ≤ H) (hN : N ≤ H)
    (hF : F ≤ H) (hW : W ≤ H) (hT : T ≤ H) :
    (Icc 1 F).card * (r4Band Q).card * (Ioc N (2*N)).card * (Icc W (2*W)).card *
      (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^12 := by
  have hb : 2*H+1 ≤ H^2 := by nlinarith
  have hp : (Icc R (2*R) ×ˢ Icc T (2*T)).card ≤ H^2*H^2 := by
    rw [card_product]
    apply Nat.mul_le_mul <;> rw [Nat.card_Icc] <;> omega
  have hw : (Icc W (2*W)).card ≤ H^2 := by rw [Nat.card_Icc]; omega
  have hj := (r6_band_card Q).trans hq
  have hi : (Icc 1 F).card ≤ H := by rw [Nat.card_Icc]; omega
  have hn : (Ioc N (2*N)).card ≤ H := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ H*H*H*H^2*(H^2*H^2) := by gcongr
    _ = H^9 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by omega) (by decide)

theorem tail (h : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2)) (hH : 64 ≤ H) (hm : 0 < M)
    (hq : Q ≤ H) (hd : D ≤ H) (hR : R ≤ H) (hN : N ≤ H) (hF : F ≤ H)
    (hW : W ≤ H) (hT : T ≤ H) :
    r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2 := by
  have hw := count_poly hH hq hR hN hF hW hT
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  unfold r5TruncCost
  rw [← mul_assoc]
  exact h _ _ _ (by positivity) (by exact_mod_cast hw)
    zero_le_one (one_le_pow₀ hu) (by unfold r5LengthCap; positivity)
    (r6_first_length hH hm hq hd hR)

set_option maxHeartbeats 1000000 in
theorem cs (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι)) :
    R6Up H (r5CSCost (4*N*W) d M ((R:ℝ)*T) ((Q:ℝ)*W)
      ((H:ℝ)/((M:ℝ)*N)) Z (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W)))
      (x.v-x.d-x.a-785*r6ι) := by
  have hN := r6_from_eq h.n
  have hW := r6_up (H := H) hw
  have hb := make_box h hw ht hlo hhi
  have hτ := hl.tau (4*N*W)
    (by push_cast;exact ((((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num))).times hN).times hW).raise (by have hg := hb.hi; unfold r6ι at hg ⊢; linarith [x.nr.2,hb.t0,x.r2]))
  have h₁ := hf.of_le (Nat.cast_nonneg (Icc 1 F).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Icc];omega))
  have h₂ := (r6_from_eq h.q).of_le (Nat.cast_nonneg (r4Band Q).card)
    (Nat.cast_le.mpr (r6_band_card Q))
  have h₃ := hN.of_le (Nat.cast_nonneg (Ioc N (2*N)).card)
    (Nat.cast_le.mpr (by rw [Nat.card_Ioc];omega))
  have h₄ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hW).of_le (Nat.cast_nonneg (Icc W (2*W)).card)
    (by exact_mod_cast (show (Icc W (2*W)).card ≤ 2*W by rw [Nat.card_Icc];omega))
  have h₅ := ((((h₁.times h₂).times h₃).times h₄).times (hτ.times hz)).root
  have hD : (H:ℝ)^x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have h₆ := h.mu.over (r6_lower_mul hD (r6_lower_mul h.r.le (r6_log_eq ht).le))
  have hH : R6Up H H 1 := ⟨by positivity,by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)).plus
    (((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (h₇.over (r6_lower_mul h.q.le (r6_log_eq hw).le))
  exact ((h₆.times h₈).times h₅).raise (by
    unfold R6Axis.v R6Axis.f z
    linarith only [hb.lo,r6_ιpos])

set_option maxHeartbeats 1200000 in
theorem physical (hl : R6Slow H k J) (h : R6Fit H M N Q D R s x)
    (hw : 0 < W) (ht : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (hf : R6Up H F x.f) (hd : d ∈ r4Ds H D) (hz : R6Up H Z (z x (r6Log H W)-1591*r6ι))
    (htr : r5TruncCost r5DispersionSchwartzTest j (r5LengthCap M Q D R) (r6BoxU H)
      (Icc 1 F) (r4Band Q) (Ioc N (2*N)) (Icc W (2*W))
      (Icc R (2*R) ×ˢ Icc T (2*T)) ≤ 1/(H:ℝ)^2) :
    2*Phase.physCost H M N Q D R W T d F j (r5DispU H N) (r5DispV J D R)
      (r6BoxU H) Z ≤ (H:ℝ)^(x.v-x.d-x.a-750*r6ι) := by
  have h₁ := cs hw ht hlo hhi hl h hf hd hz
  have h₂ : R6Up H (1/(H:ℝ)^2) (0-2) :=
    (r6_unit H).over (by norm_num : (H:ℝ)^(2:ℝ) ≤ (H:ℝ)^2)
  have h₃ := h₁.plus h₂ le_rfl (by unfold r6ι;linarith [x.v0])
  have hd' := hl.tauJ (2*D) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.d)).raise (by have := x.d1;unfold r6η at this;unfold r6ι;linarith))
  have hr' := hl.tauJ (2*R) (by push_cast; exact (((r6_cst (H := H)
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num))).times (r6_from_eq h.r)).raise (by unfold r6ι;linarith [x.r2]))
  have hv := (r6_unit H).plus (hd'.times hr') (by linarith [r6_ιpos]) le_rfl
  have huv := (r6_disp_uv hl h).times hv
  change R6Up H ((r5DispU H N)^2*(r5DispV J D R)^2*r5DispV J D R) _ at huv
  rw [mul_assoc,← pow_succ] at huv
  have h₂' := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₀ := h₂'.times (r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 60) (by norm_num))
  rw [show (2:ℝ)*60 = 120 by norm_num] at h₀
  have h₄ := h₂'.times ((h₀.times hl.log).times (huv.times h₃))
  refine le_trans ?_ ((h₄.raise (b := x.v-x.d-x.a-750*r6ι) (by linarith only [r6_ιpos])).le)
  unfold Phase.physCost
  have hlog := Real.log_natCast_nonneg H
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  gcongr

end WangS1.Pay

end
end

section

/-! Aggregation over the two auxiliary divisors. Based on the corresponding
sum in FIGold.MomentPayAxis (1ae6af01, Apache-2.0). -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

variable {H M N Q D R F B k J e L : ℕ} {s : Bool} {x : R6Axis} [hh : R6Large H]

theorem mixed_sum {P a j W T : ℕ} {A A₀ : ℕ → ℝ}
    (hp : R4Physical H P M N A₀ A) (hs : R4Scale H (r4X H N) Q D R)
    (hH : 64 ≤ H) (hg : R6DispRanges H M N Q D R (r6BoxU H))
    (h : R6Fit H M N Q D R (r5DispShort H N) x) (hl : R6Slow H k J)
    (ht : R6Rapid H j (r6BoxU H) (1/(H:ℝ)^2))
    (ha : (Real.log H)^a ≤ (H:ℝ)^r6ι)
    (hw : 0 < W) (ht' : 0 < T) (hlo : R ≤ 4*W*T) (hhi : W*T ≤ 2*R)
    (S : Finset ℕ) (hS : S ⊆ r4Ds H D)
    (Z : ℕ → ℝ) (hz : ∀ e ∈ r4Aux H N, R6Up H (Z e) (z x (r6Log H W)-1591*r6ι)) :
    let F := r6DispF N Q D (r4ZeroE H N)
    (∑ d ∈ S, ∑ e ∈ r4Aux H N, 2 *
      Phase.physCost H M N Q D R W T d F j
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
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) S.card)
    (Nat.cast_le.mpr ((card_le_card hS).trans ((card_filter_le _ _).trans (r6_band_card D))))
  have hE := ((r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hW := ((Nat.le_mul_of_pos_right W ht').trans hhi).trans hg.rmax
  have hT := ((Nat.le_mul_of_pos_left T hw).trans hhi).trans hg.rmax
  have htr := tail ht hH hm hq hd hR hN hF hW hT
  have hv : 0 ≤ r5DispV J D R := by unfold r5DispV; positivity
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hsum := r6_sum_up hD fun d hd' => r6_sum_up hE fun e he =>
    (show R6Up H _ (x.v-x.d-x.a-750*r6ι) from
      ⟨mul_nonneg (by norm_num) (Phase.cost_nn hv hδ _),
        physical hl h hw ht' hlo hhi hf (hS hd') (hz e he) htr⟩)
  exact (hsum.raise (b := x.v-740*r6ι)
    (by linarith only [r6_ιpos])).le.trans (r6_cost_pay h ha)

end WangS1.Pay

end
end

section

/-! The two estimates meet at the exponent of the shorter variable.
The long case follows FIGold.MomentPay (Apache-2.0, 1ae6af01)
with a separate condition on the product of the two modulus factors. -/
noncomputable section
namespace WangS1.Pay
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

theorem long_of_bound {H M N Q D R : ℕ} {x : R6Axis} {s : Bool} [R6Large H]
    (h : R6Fit H M N Q D R s x) (hn : 4399/10000 ≤ x.n)
    (hl : (Q:ℝ)*(R:ℝ)^5 ≤ (H:ℝ)^(19998/10000 - 5*x.n/2)) : Long x := by
  refine ⟨hn,r6_exp_le (H := H) ?_⟩
  rw [Real.rpow_add r6_pos,h.q,show 5*x.r = x.r*((5:ℕ):ℝ) by norm_num; ring,
    Real.rpow_mul_natCast (by positivity),h.r]
  exact hl

theorem null_cost {H L M N Q D R a : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (h : ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = 0) :
    goodCost H L M N Q D R A ell ≤ r4V0 H M N Q D a := by
  have he : goodCost H L M N Q D R A ell = 0 := by
    unfold goodCost moveSum
    refine sum_eq_zero fun q _ => ?_
    refine sum_eq_zero fun d hd => ?_
    refine sum_eq_zero fun e _ => ?_
    dsimp only
    rw [Phase.zero_pairs (h d (mem_filter.mp hd).1),Complex.zero_re]
  have hl := Real.log_natCast_nonneg H
  rw [he,r4V0]
  positivity

set_option maxHeartbeats 1500000 in
theorem good : AdaptedBound goodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  obtain ⟨j,hj⟩ := r6_rapid 2 (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [ht.eventually r6_large,ht.eventually r6_disp_ranges,r6_slow J,
    ht.eventually Price.tau_slow,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    ht.eventually_ge_atTop 64,ht.eventually hj]
    with k hh hr hl hτ hP ha hH htail H L _ hL' hLH M N A₀ A hp _ Q D R hs hlim ell hv hc hbox
  have : R6Large H := hh
  obtain ⟨x,hx⟩ := r6_fit hp hs hP
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    hδ (r6_mono (by norm_num : (1/1000000:ℝ) ≤ 1/1000))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have he := r4_zero_e_pos (by positivity : 0 < (2^k:ℕ)) N
  obtain ⟨hf,hb⟩ := r6_cut_pos hn hm hs.qpos hs.dpos hs.rpos he hδ
  obtain ⟨hF,hB⟩ := r6_cuts_upper hs.rpos hf hb hg.height
  have hL : 0 < L := by
    have h₁ : 64 ≤ H := hH
    omega
  have hxspan := span_fit hx hlim
  change RightOptions H J Q D R (r6Log H N) ell at hbox
  rw [← Price.n_eq_log hx] at hbox
  by_cases hxlong : Long x
  · let Z : ℕ → ℝ := fun _ => (H:ℝ)^(x.z-1591*r6ι)
    refine (good_cost_of_square j Z hp hs hv hc hLH hg.f_lower hδ hg.first ?_).trans
      (Price.phys_sum_bound hp hs hH hg hx hl htail
        (by simpa only [Function.comp_apply,one_mul] using ha)
        (dBand H L D) (filter_subset _ _) Z (fun _ _ => r6_exact _ _))
    exact fun _ he' => long_square hH hL hLH hn hN hs.rpos hR hF hB
      hxlong hx hl (r6_fit_F hx hg) (r6_fit_B hx) he'
  have hs' : x.n < 492/1000 := lt_of_not_ge fun hs => hxlong (long_last hxspan hs)
  have hr' := hbox.resolve_right (fun h => hxlong (long_of_bound hx h.1 h.2))
  obtain ⟨β,⟨W,T,hw,ht',hhi,hlo,hsh⟩,hell⟩ := hr'
  by_cases hz : ∀ r, β r = 0
  · apply null_cost
    intro d hd r hr
    simp [hell d hd r hr,hz]
  push Not at hz
  obtain ⟨r,hβ⟩ := hz
  obtain ⟨p,w,t,hab,hwa,htb,hu,iw,it,rfl⟩ := hsh
  obtain ⟨u,_,hne⟩ := exists_ne_zero_of_sum_ne_zero hβ
  have hu₁ := left_ne_zero_of_mul hne
  have hu₂ := right_ne_zero_of_mul hne
  have hw' : (W:ℝ) ≤ (H:ℝ)^p.w :=
    (Nat.cast_le.mpr (iw u hu₁).1).trans (hwa u hu₁).2
  have ht'' : (T:ℝ) ≤ (H:ℝ)^p.t :=
    (Nat.cast_le.mpr (it _ hu₂).1).trans (htb _ hu₂).2
  refine (Phase.mixed_good j p hH hL hLH hp hs hv hc hg hδ hw ht' hhi hlo
    hab hwa htb hu iw it hell).trans ?_
  exact mixed_sum hp hs hH hg hx hl htail
    (by simpa only [Function.comp_apply,one_mul] using ha) hw ht' hlo hhi
    (dBand H L D) (filter_subset _ _) _
    (fun e he' => mixed_square p hxspan hs' hx hl hLH hτ (r6_fit_F hx hg) (r6_fit_B hx)
      he' hw ht' hlo hhi hw' ht'')

theorem high : WindowHigh := distribution_of_good good

end WangS1.Pay

end
end
