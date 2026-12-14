import Conjectures.Goldbach.Ogp14SixEnergy.Part4Positive
import Conjectures.Goldbach.Ogp14SixEnergy.Part9Negative

open Filter Topology FiniteLevel Artin Real Finset SixShift
open scoped Classical
noncomputable section
namespace SixEnergy

def threshold (a b : ℝ) := a ^ ((2:ℝ)/5) * b ^ ((3:ℝ)/5)

lemma slack {a b D : ℝ} (h : threshold a b < D) :
    ∃ ε : ℝ, 0 < ε ∧ threshold (a+ε) (b+ε) + 4*ε < D := by
  have hc : Continuous (fun x : ℝ => threshold (a+x) (b+x) + 4*x) := by
    unfold threshold
    fun_prop
  have h0 : threshold (a+0) (b+0) + 4*0 < D := by simpa using h
  have hh := (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  exact (eventually_mem_nhdsWithin.and (hh.eventually (gt_mem_nhds h0))).exists

variable {W : WeierstrassCurve ℤ} (P : Fin 6 → (Curve W).Point)

lemma choose_bad {m p : ℕ} (hp : pass P m p) (hg : ¬ generates P p) :
    ∃ l : ℕ, l.Prime ∧ m < l ∧ ¬ Cutoff.ok P l p := by
  obtain ⟨l,hl,hml,hn,ht⟩ := first_failure P hp hg
  have hpr := hp.choose
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨hd,hv,_⟩ := (pass_iff P m p).mp hp
  refine ⟨l,hl,hml,fun ho => hn ((pass_iff P l p).mpr ⟨hd,hv,?_⟩)⟩
  intro k hk hkl
  rcases hkl.eq_or_lt with rfl|hlt
  · exact ho.choose_spec
  exact ((pass_iff P k p).mp (ht k hlt)).2.2 k hk le_rfl

variable [(Rational W).IsElliptic] (hj : NonCM W) (hi : Free P)
include hj hi

set_option maxHeartbeats 900000 in
theorem losses {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ (band (x-H) x).filter (pass P m), w p) ≤
      (∑ p ∈ (band (x-H) x).filter (generates P), w p) +
      ε * H + threshold (sharp+ε) (boundB (W := W) P + ε) * H := by
  obtain ⟨m₀,A₀,hsmall⟩ := small P hj hi he
  obtain ⟨A,hA,hpos,hneg⟩ := ((eventually_ge_atTop A₀).and
    ((eventually_ge_atTop 0).and (negative P hi hj he))).exists
  filter_upwards [eventually_ge_atTop m₀] with m hm
  filter_upwards [hsmall m hm A hA, positive P hi hpos he, hneg, eventually_gt_atTop 0]
    with H hs hp hn hH
  filter_upwards [hs,hp,hn] with x hsx hpx hnx
  let U := (band (x-H) x).filter (pass P m)
  let R := U.filter (fun p => ¬ generates P p)
  have hr (p) (h : p ∈ R) : ∃ l : ℕ, l.Prime ∧ m < l ∧ ¬ Cutoff.ok P l p :=
    choose_bad P (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp h).2
  choose! f hf using hr
  have H₀ (p) (h : p ∈ R) : p.Prime ∧ x-H < log p ∧ log p ≤ x :=
    mem_band.mp (mem_filter.mp (mem_filter.mp h).1).1
  let T := R.filter fun p => exp (-A) ≤ scale f p
  let s := fun p => min (scale f p) (exp A)
  have hsub : T ⊆ R := filter_subset ..
  have hrest : (∑ p ∈ R \ T, w p) ≤ ε * H := by
    apply hsx _ f
    intro p h
    obtain ⟨hR,hT⟩ := mem_sdiff.mp h
    obtain ⟨h₁,h₂,h₃⟩ := H₀ p hR
    obtain ⟨h₄,h₅,h₆⟩ := hf p hR
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,lt_of_not_ge fun h => hT (mem_filter.mpr ⟨hR,h⟩)⟩
  have ht : UpperSelected P x H A T f s := by
    intro p h
    obtain ⟨hp',hlo,hhi⟩ := H₀ p (hsub h)
    obtain ⟨hf',_,hbad⟩ := hf p (hsub h)
    refine ⟨hp',hlo,hhi,hf',hbad,le_min (mem_filter.mp h).2 ?_,min_le_right ..,min_le_left ..⟩
    exact exp_le_exp.mpr (by linarith)
  have hplus := hpx T f s ht
  have hminus := hnx T f (by
    intro p h
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_,_,_⟩ := ht p h
    exact ⟨h₁,h₂,h₃,h₄,h₅,(mem_filter.mp h).2⟩)
  have hw (p) (h : p ∈ T) := w_nonneg (ht p h).1
  have hsp (p) (h : p ∈ T) : 0 < s p := (exp_pos _).trans_le (ht p h).2.2.2.2.2.1
  have hnn (a : ℝ) : 0 ≤ ∑ p ∈ T, w p * s p ^ a :=
    sum_nonneg fun p h => mul_nonneg (hw p h) (rpow_nonneg (hsp p h).le _)
  have hB : 0 ≤ boundB (W := W) P + ε := nonneg_of_mul_nonneg_left
    ((hnn _).trans hplus) hH
  have hA' : 0 ≤ sharp + ε := by unfold sharp; positivity
  have hweight : (∑ p ∈ T, w p) ≤ threshold (sharp+ε) (boundB (W := W) P + ε) * H := by
    refine (interpolate T w s hw hsp).trans ?_
    refine (mul_le_mul (rpow_le_rpow (hnn _) hminus (by norm_num : (0:ℝ) ≤ 2/5))
      (rpow_le_rpow (hnn _) hplus (by norm_num : (0:ℝ) ≤ 3/5))
      (rpow_nonneg (hnn _) _) (rpow_nonneg (mul_nonneg hA' hH.le) _)).trans_eq ?_
    rw [mul_rpow hA' hH.le, mul_rpow hB hH.le, mul_mul_mul_comm, ← rpow_add hH,
      show (2:ℝ)/5 + 3/5 = 1 by norm_num, rpow_one]
    rfl
  have hgen : (∑ p ∈ U.filter (generates P), w p) ≤
      ∑ p ∈ (band (x-H) x).filter (generates P), w p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
      fun p h _ => w_nonneg (mem_band.mp (mem_filter.mp h).1).1
  change (∑ p ∈ U, w p) ≤ _
  rw [← sum_filter_add_sum_filter_not U (generates P), ← sum_sdiff hsub]
  exact (add_le_add hgen (add_le_add hrest hweight)).trans_eq (add_assoc ..).symm

theorem conclude {d : ℕ → ℝ} {D : ℝ}
    (hd : ∀ m, Tendsto (ratio (pass P m)) atTop (𝓝 (d m)))
    (hD : Tendsto d atTop (𝓝 D))
    (hgap : threshold sharp (boundB (W := W) P) < D) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * ((primesTo X).card : ℝ) ≤ (((primesTo X).filter (generates P)).card : ℝ) := by
  obtain ⟨ε,he,hε⟩ := slack hgap
  obtain ⟨m,hm,hmd⟩ := ((losses P hj hi he).and
    (hD.eventually (lt_mem_nhds (sub_lt_self D he)))).exists
  obtain ⟨H,hH,hw,hH'⟩ := (hm.and ((weights _ (hd m) he).and (eventually_gt_atTop 0))).exists
  apply natural (generates P) (H := H) (mul_pos he hH')
  filter_upwards [hH,hw] with x hx hx'
  linarith only [hx,hx', mul_lt_mul_of_pos_right hε hH',mul_lt_mul_of_pos_right hmd hH']

end SixEnergy
