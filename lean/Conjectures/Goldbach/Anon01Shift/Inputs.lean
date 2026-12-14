import Conjectures.Goldbach.Anon01Shift.Synthesis
import Conjectures.Goldbach.Anon01Shift.Moving
import Conjectures.Goldbach.Ogp03IntervalOne.Factors

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
namespace DeltaShift

lemma short_length {X L H g : ℝ} (hx : 0 ≤ X) (hg : 0 < g) (hH : 0 ≤ H)
    (h₁ : X ≤ 2*H/g) (h₂ : X ≤ H * Real.exp (-L)) :
    X ≤ (2*H * Real.exp (-(L/2))) * (1 / Real.sqrt g) := by
  rw [← sq_le_sq₀ hx (by positivity)]
  have hb := mul_le_mul h₁ h₂ hx (by positivity)
  rw [mul_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt hg.le,
    ← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(-(L/2)) = -L by push_cast; ring, sq X]
  refine hb.trans ?_
  field_simp
  nlinarith

lemma short_cost (A : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      2 * Real.exp (-(L^(3/5:ℝ)/2)) * Real.exp (16 * Real.sqrt L) ≤ 1 / (2 * L^A) := by
  obtain ⟨L₀,_,he⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly (C := 4) (α := A)
    (c := 1/4) (β := 3/5) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).eventually_ge_atTop 64]
    with L hl hL hA
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hs : 16 * Real.sqrt L ≤ L^(3/5:ℝ)/4 := by
    rw [Real.sqrt_eq_rpow]
    have hr := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hL0.le (1/2:ℝ))
    rw [← Real.rpow_add hL0, show (1:ℝ)/2 + 1/10 = 3/5 by norm_num] at hr
    linarith
  rw [mul_assoc, ← Real.exp_add]
  calc
    _ ≤ 2 * Real.exp (-(1/4 * L^(3/5:ℝ))) := by gcongr; linarith
    _ ≤ _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [he L hl]

lemma divisor_average (A : ℝ) :
    ∀ᶠ H : ℕ in atTop, let L := Real.log (H:ℝ)
    ∀ h : ℕ, h ∣ H → ∀ (Y : ℕ → ℝ) (f : ℕ → ℂ),
      (∀ g ∈ h.divisors, ‖f g‖ ≤ Y g) →
      (∀ g ∈ h.divisors, Y g ≤ 2*H/(g:ℝ)) →
      (∀ g ∈ h.divisors, H * Real.exp (-(L^(3/5:ℝ))) ≤ Y g →
        ‖f g‖ ≤ Y g/L^(A+3)) →
      ‖∑ g ∈ h.divisors, f g‖ ≤ (H:ℝ)/L^A := by
  filter_upwards [eventually_ge_atTop 16, Ogp.log_up.eventually_ge_atTop 256,
    Ogp.log_up.eventually (short_cost A)] with H hH hL hE L h hd Y f h₁ h₂ h₃
  have hsub : h.divisors ⊆ H.divisors := fun g hg =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hg).1.trans hd,by omega⟩
  have hL' : 256 ≤ L := hL
  have hL0 : 0 < L := by linarith
  let U := 2*(H:ℝ)/L^(A+3)
  let V := 2*(H:ℝ)*Real.exp (-(L^(3/5:ℝ)/2))
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hp (g) (hg : g ∈ h.divisors) :
      ‖f g‖ ≤ U * (1 / g) + V * (1 / Real.sqrt g) := by
    by_cases hs : H * Real.exp (-(L^(3/5:ℝ))) ≤ Y g
    · refine le_add_of_le_of_nonneg ((h₃ g hg hs).trans ?_) (by positivity)
      exact (div_le_div_of_nonneg_right (h₂ g hg) (by positivity : 0 ≤ L^(A+3))).trans_eq
        (by unfold U; ring)
    · refine le_add_of_nonneg_of_le (by positivity) ((h₁ g hg).trans ?_)
      exact short_length ((norm_nonneg _).trans (h₁ g hg))
        (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hg)) (Nat.cast_nonneg _)
        (h₂ g hg) (le_of_not_ge hs)
  refine (norm_sum_le _ _).trans ((sum_le_sum hp).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (ChowlaLiouvilleTop.sum_all_divisors_inv_le H hH) hu)
    (mul_le_mul_of_nonneg_left (ChowlaLiouvilleTop.sum_all_divisors_inv_sqrt_le H hH) hv)).trans ?_
  refine (add_le_add (b := (H:ℝ)/L^A/2) (d := (H:ℝ)/L^A/2) ?_ ?_).trans_eq (add_halves _)
  · change 2 * (H:ℝ) / L^(A+3) * (64*L) ≤ _
    rw [Real.rpow_add hL0,show L^(3:ℝ) = L^(3:ℕ) by norm_cast]
    field_simp
    nlinarith
  · unfold V
    exact (show 2 * (H:ℝ) * _ * _ = H * (2 * Real.exp (-(L^(3/5:ℝ)/2)) *
      Real.exp (16 * Real.sqrt L)) by ring).le.trans
        ((mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg H)).trans_eq (by ring))

end DeltaShift
end

open private Ogp.typical_split from Conjectures.Goldbach.Ogp03IntervalOne.Gcd
open private Ogp.good_dilate_dvd from Conjectures.Goldbach.Ogp03IntervalOne.Gcd

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ASingle Ogp
namespace DeltaShift

theorem drop_gcd {ε A : ℝ} {k : ℕ}
    (he : ∀ᶠ H : ℕ in atTop, CoreEstimate ε (A+3) k H) :
    ∀ᶠ H : ℕ in atTop, ∀ T h : ℕ, 1 ≤ h → h ∣ H → h ≤ T → T < H →
    ∀ G, Ogp.Uniform (bigZ ε H) h G → ∀ F σ, Good ε H F σ →
    ‖∑ n ∈ (Ioo 0 (T+1)).filter (fun n => Typical ε H k (step false h n)),
      G n * F (step false h n)‖ ≤ (H:ℝ)/(Real.log H)^A := by
  filter_upwards [he, divisor_average A] with H hcore hav T h hh hd hhT hT G hG F σ hF
  rw [Ogp.typical_split false hh hd]
  refine hav h hd (fun g => ((T/g+1:ℕ):ℝ)) _ ?_ ?_ ?_
  · intro g hg
    let S := (Ioo 0 (T / g + 1)).filter
      (fun m => m.Coprime (h/g) ∧ Typical ε H k (step false (h/g) m))
    have hcard : S.card ≤ T / g + 1 := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Ioo]
      exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
    · intro n _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((hG g hg).bd n)).trans (hF.bd _)
    · rw [nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr hcard
  · intro g hg
    have hgp := Nat.pos_of_mem_divisors hg
    have hgle := (Nat.le_of_dvd hh (Nat.mem_divisors.mp hg).1).trans hhT
    rw [le_div_iff₀ (Nat.cast_pos.mpr hgp)]
    exact_mod_cast (show (T/g+1)*g ≤ 2*H by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self T g
      omega)
  · intro g hg hsmall
    have hgh := (Nat.mem_divisors.mp hg).1
    have hgp := Nat.pos_of_mem_divisors hg
    have hv : Moves H (T/g+1) (h/g) := ⟨(Nat.one_le_div_iff hgp).mpr
      (Nat.le_of_dvd hh hgh), (Nat.div_dvd_of_dvd hgh).trans hd,
      (Nat.div_le_div_right hhT).trans (Nat.le_succ _), hsmall,
      (Nat.succ_le_succ (Nat.div_le_self T g)).trans hT⟩
    exact hcore _ _ hv _ (hG g hg) (fun t => F (g*t)) σ
      (Ogp.good_dilate_dvd hF (hgh.trans hd))

end DeltaShift
end

noncomputable section
open Finset Filter
open scoped Classical ComplexConjugate
open ASingle Ogp ChowlaCore ChowlaPoolTypeI
namespace DeltaShift

lemma uniform_multiplier (ε : ℝ) (H h : ℕ) :
    Ogp.Uniform (bigZ ε H) h (multiplier (window (ε/8) H)) := by
  let Q := window (ε/8) H
  have hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ bigZ ε H :=
    fun _ hp => ⟨(window_mem.mp hp).1,(window_mem.mp hp).2.2⟩
  have hm : ∀ p ∈ Q, Nat.Prime p := fun p hp => (hQ p hp).1
  have hb : Ogp.Bdd (multiplier Q) :=
    ⟨multiplier_le _, by rw [multiplier,free_one hm,Complex.ofReal_one],
     fun m n _ => multiplier_mul hm m n⟩
  have hmatch : Ogp.Matches (bigZ ε H) (multiplier Q) :=
    fun _ hp h => multiplier_large hQ hp h
  intro g _
  refine ⟨fun _ => multiplier_le _ _, ?_⟩
  intro n hn hx
  let s := smoothPart (bigZ ε H) n
  let r := roughPart (bigZ ε H) n
  have hr : isRough (bigZ ε H) r := roughPart_isRough _ _
  have hsr : s*r = n := smoothPart_mul_roughPart _ _ hn
  change multiplier Q (g*n) = multiplier Q (g*s) * ((ArithmeticFunction.moebius r : ℤ) : ℂ)
  rw [← Ogp.on_rough hb hmatch hr hx, ← multiplier_mul hm,mul_assoc,hsr]

def atPositive (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else f n

lemma positive_good {f : ℕ → ℂ}
    (hb : ∀ n, ‖f n‖ ≤ 1)
    (hm : ∀ m n : ℕ, m.Coprime n → f (m*n) = f m * f n)
    (ε : ℝ) (H : ℕ) : Good ε H (atPositive f) f := by
  refine ⟨by simp [atPositive],?_, hb,?_⟩
  · intro n
    unfold atPositive
    split
    · simp
    · exact hb _
  · intro j _ p hp t hc
    have hpn := (mem_filter.mp hp).2.1.ne_zero
    by_cases ht : t = 0
    · simp [atPositive,ht]
    · rw [atPositive, atPositive, ite_eq_right (mul_ne_zero hpn ht), ite_eq_right ht, hm p t hc]

lemma reindex_shift (X h : ℕ) (P : ℕ → Prop) (G f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 X).filter P, f n * G (n+h)) =
    ∑ t ∈ (Ioo 0 (X+h+1)).filter (fun t => P (Ogp.step false h t)),
      G t * atPositive f (Ogp.step false h t) := by
  let T := (Icc 1 X).filter P
  let V := (Ioo 0 (X+h+1)).filter (fun t => P (Ogp.step false h t))
  have hs : T.image (fun n => n+h) ⊆ V := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,by simpa [Ogp.step] using hp⟩
  rw [← sum_subset hs]
  · rw [sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hn).1).1
    simp [Ogp.step,atPositive,hn0,mul_comm]
  · intro t ht ht'
    obtain ⟨hi,hp⟩ := mem_filter.mp ht
    have hhi := (mem_Ioo.mp hi).2
    have ht0 : t ≤ h := by
      by_contra! he
      exact ht' (mem_image.mpr ⟨t-h,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩,
        Nat.sub_add_cancel he.le⟩)
    simp [Ogp.step,atPositive,Nat.sub_eq_zero_of_le ht0]

theorem get_cancellation {ε : ℝ} {k : ℕ}
    (he : ∀ᶠ H : ℕ in atTop, CoreEstimate ε (40+3) k H) :
    ∀ᶠ H : ℕ in atTop, ∀ X h, 1 ≤ h → Anchor X h H →
      cancellable (window (ε/8) H) ((Icc 1 X).filter (Typical ε H k)) H h := by
  filter_upwards [drop_gcd he] with H hall X h hh ha
  intro f hb _ hm
  change ‖∑ n ∈ (Icc 1 X).filter (Typical ε H k),
    f n * multiplier (window (ε/8) H) (n+h)‖ ≤ _
  rw [reindex_shift]
  have h := hall (X+h) h hh ha.1 (by omega) ha.2.1 _ (uniform_multiplier ε H h)
    _ _ (positive_good hb hm ε H)
  rw [show Real.log H^(40:ℝ) = Real.log H^(40:ℕ) by norm_cast] at h
  exact h

end DeltaShift
end
