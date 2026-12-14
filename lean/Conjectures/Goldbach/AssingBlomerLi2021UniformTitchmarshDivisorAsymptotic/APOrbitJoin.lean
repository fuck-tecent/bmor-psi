import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitLabels

/-! Recover the unsplit sum on a fixed common divisor and two short factors. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


variable {b : ℕ} {S r : ℝ}

def mass (M Q c b n m g e f : ℕ) (a : ℤ) (S r : ℝ) : ℂ :=
  ∑ w ∈ pairs Q c b n m g e f, weighted M Q S r a n m w.1 w.2

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p


theorem active_row (hs : 0 < S) (hr : r ≤ 2) (l : ℕ × ℕ) :
    (∑ w ∈ (tile Q c d m g e f s l).filter (active Q g e s),
      weighted M Q S r a n m (unpack g e s w).1 (unpack g e s w).2) =
    row M Q c n m g e f d s a S r l.1 l.2 := by
  rw [sum_filter_of_ne, tile, sum_filter, sum_product]
  · rfl
  intro w _ hw
  have hmem {q : ℕ} (h : band Q S r q ≠ 0) : q ∈ Icc Q (2*Q) := by
    obtain ⟨h₁,h₂⟩ := supported_band p.qpos hs hr h
    exact mem_Icc.mpr ⟨h₁.le,h₂.le⟩
  have h := (mul_ne_zero_iff.mp (show band Q S r (unpack g e s w).1 *
    band Q S r (unpack g e s w).2 * cross M a n m (unpack g e s w).1 (unpack g e s w).2 ≠ 0
    from hw)).1
  exact mem_product.mpr ⟨hmem (mul_ne_zero_iff.mp h).1,hmem (mul_ne_zero_iff.mp h).2⟩

theorem mass_eq (hb : b.Coprime c) (hnc : n.Coprime c)
    (hdm : ∀ y, m.Coprime y → d.Coprime y) (hsf : s.Coprime f)
    (hn : n.Coprime g) (hm : m.Coprime g) (he : n.Coprime e)
    (hs : 0 < S) (hr : r ≤ 2) :
    mass M Q c b n m g e f a S r = ∑ l ∈ labels c d b g e f s,
      row M Q c n m g e f d s a S r l.1 l.2 := by
  have hmap : ∀ w ∈ pairs Q c b n m g e f, tag c d f (pack g e s w) ∈ labels c d b g e f s :=
    fun _ h => p.label_mem h
  rw [mass,← sum_fiberwise_of_maps_to (g:=fun w => tag c d f (pack g e s w)) hmap]
  refine sum_congr rfl fun l hl => ?_
  rw [← p.active_row hs hr]
  refine sum_nbij' (pack g e s) (unpack g e s) ?_ ?_
    (fun _ h => p.unpack_pack (mem_filter.mp h).1)
    (fun _ h => p.pack_unpack (mem_filter.mp h).1) ?_
  · intro w hw
    obtain ⟨h,heq⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨heq ▸ p.into_tile hb hnc hdm h,?_⟩
    rw [active,p.unpack_pack h]
    exact (mem_filter.mp h).1
  · intro w hw
    obtain ⟨h,ha⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨p.from_tile hn hm he hnc hsf hl h ha,
      by rw [p.pack_unpack h,tag_eq hl h]⟩
  · intro w h
    rw [p.unpack_pack (mem_filter.mp h).1]

theorem labels_bound : ((labels c d b g e f s).card:ℝ) ≤ W x ^ 1000 := by
  have hj : (J c d:ℝ) ≤ W x ^ 10 :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ p.flo)).trans p.hhi
  have hl := card_filter_le ((range (J c d)) ×ˢ (range (f*J c d)))
    (fun l => l.1.Coprime d ∧ g*(e*l.1) ≡ b [MOD c] ∧ f ∣ l.2 ∧ g*l.2 ≡ s*b [MOD c])
  refine (Nat.cast_le.mpr hl).trans ?_
  rw [card_product,card_range,card_range,Nat.cast_mul]
  refine (mul_le_mul hj p.hhi (by positivity) (by positivity)).trans ?_
  rw [←pow_add]
  exact pow_le_pow_right₀ p.wone (by decide)

omit p in
private theorem short_cost {M w l : ℝ} (hw : 1 ≤ w) (hm : 0 ≤ M) (hl : l ≤ w^1000) :
    l * (M/w^18000) ≤ M/w^17000 := by
  have hp : 0 < w := lt_of_lt_of_le zero_lt_one hw
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  field_simp

omit p in
theorem mass_bound : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c n m g e f d s b : ℕ} {a Δ : ℤ},
    Frame x M N Q c a n m g e f d s Δ → b.Coprime c → n.Coprime c →
    (∀ y, m.Coprime y → d.Coprime y) → s.Coprime f →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    ‖mass M Q c b n m g e f a S r‖ ≤ (M:ℝ)/W x^17000 := by
  filter_upwards [row_bound] with x hx
  intro M N Q c n m g e f d s b a Δ p hb hnc hdm hsf S r hs hS hr
  have hw := p.wone
  by_cases ht : (pairs Q c b n m g e f).Nonempty
  · obtain ⟨w,hw'⟩ := ht
    obtain ⟨hq,hw'',_,hn,hm,_⟩ := pair_data hw'
    have hni : n.Coprime (g*(e*(w.1/g/e))) := hq.symm ▸ hn
    have hmj : m.Coprime (g*(w.2/g)) := hw''.symm ▸ hm
    have hi := hni.of_dvd_right (dvd_mul_right _ _)
    have hj := hmj.of_dvd_right (dvd_mul_right _ _)
    have he := hni.coprime_mul_left_right.of_dvd_right (dvd_mul_right _ _)
    rw [p.mass_eq hb hnc hdm hsf hi hj he (lt_of_lt_of_le zero_lt_one hs) hr]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (M:ℝ)/W x^18000)
      (fun l hl => hx p hs hS hr hi hj he (mem_filter.mp hl).2.1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact short_cost hw (Nat.cast_nonneg _) p.labels_bound
  · rw [mass,not_nonempty_iff_eq_empty.mp ht,sum_empty,norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg p.wzero _)

end Frame

end TDAP.Complete
end
