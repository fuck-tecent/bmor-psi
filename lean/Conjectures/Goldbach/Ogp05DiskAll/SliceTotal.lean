import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Gather

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

open Waves

def strand (I : c.Choices) (t q : G) (j : ℤ) :=
  (univ.filter fun d : c.Label => c.rest I d = t).filter fun d => c.binOf (c.tuple d) q = j

def sectionZ (I : c.Choices) (t q : G) (j : ℤ) :=
  (c.strand I t q j).image (c.portion I)
def phWeight (f g : Fn) (z : G) : ℂ := phase f g z / (N z:ℂ)
def prefactor (r q : G) (f g : Fn) := actualPaddingCoefficient q * dmass (ratio f g) r
def fitted (i : ℕ) (Y : ℝ) (S : Finset G) (f g : Fn) (k m β r q : G) :=
  ((-1:ℂ)^i * (prefactor r q f g:ℂ)) *
    (mixed Y S (phWeight f g) f g k m β / (Y:ℂ))

lemma strand_mem {I : c.Choices} {t q : G} {j : ℤ} {d : c.Label} :
    d ∈ c.strand I t q j ↔ c.rest I d = t ∧ c.binOf (c.tuple d) q = j := by
  simp [strand]

lemma strand_inj (I : c.Choices) (t q : G) (j : ℤ) :
    Set.InjOn (c.portion I) (c.strand I t q j : Set c.Label) := by
  intro d hd e he h
  apply c.hinj
  rw [← c.portions I d,← c.portions I e,(c.strand_mem.mp hd).1,(c.strand_mem.mp he).1,h]

def workSum (X : ℝ) (f g : Fn) (k m β : G) (I : c.Choices) (j : ℤ) (q t : G) :=
  fitted I.card (rescale (c.scale X j) (q*t)) (c.sectionZ I t q j) f g k m β (q*t) q

lemma work_eq (X : ℝ) (f g : Fn) (k m β : G) (I : c.Choices) (j : ℤ) (q t : G) :
    c.workSum X f g k m β I j q t =
      ∑ d ∈ c.strand I t q j, c.fitAt X f g k m β I j d q := by
  rw [workSum,fitted,mixed,sectionZ,sum_image (c.strand_inj I t q j),sum_div,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [fitAt,fitTerm,(c.strand_mem.mp hd).1,prefactor,dmass,phWeight]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma work_total (X : ℝ) (f g : Fn) (k m β : G) (I : c.Choices) :
    c.gather (c.fitAt X f g k m β I) =
      ∑ j ∈ c.bins, ∑ q ∈ c.Q, ∑ t ∈ c.values Iᶜ, c.workSum X f g k m β I j q t := by
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  have he (d : c.Label) (hd : d ∈ univ) : c.rest I d ∈ c.values Iᶜ :=
    mem_image_of_mem _ hd
  rw [← sum_fiberwise_of_maps_to he]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,c.work_eq,strand]

lemma strand_shape (hc : c.Regular) {X : ℝ} (hx : 0 < X) (f g : Fn)
    {I : c.Choices} (hi : I ≠ ∅) {q : G} (hq : q ∈ c.Q) {t : G} {j : ℤ}
    (hs : (c.strand I t q j).Nonempty) :
    let Y := rescale (c.scale X j) (q*t)
    let H := height X L Y
    Shape X L Y H ∧ Rough L H (c.sectionZ I t q j) (phWeight f g) := by
  let Y := rescale (c.scale X j) (q*t)
  let H := height X L Y
  have h1 (d) (hd : d ∈ c.strand I t q j) :
      Shape X L Y H ∧ H ≤ N (c.portion I d) ∧ N (c.portion I d) ≤ 3*H := by
    obtain ⟨he,hb⟩ := c.strand_mem.mp hd
    have hu := c.slice_size hc hx hi d hq hb
    rw [he] at hu
    exact hu
  obtain ⟨d,hd⟩ := hs
  have hg := (h1 d hd).1
  refine ⟨hg,c.hL,hg.big,hg.top,?_,?_,?_⟩
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_disk.mpr (h1 e he).2.2
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact c.portion_rough I e
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    rw [phWeight,norm_div,Complex.norm_real,Real.norm_of_nonneg (N_nn _)]
    exact div_le_div₀ zero_le_one (phase_le _ _ _) hg.pos (h1 e he).2.1

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

open Waves

lemma prefactor_bound {f g : Fn} (hf : B f) (hg : B g) (q t : G) :
    ‖(prefactor (q*t) q f g : ℂ)‖ ≤ charge q t := by
  have hh : rprod (ratio f g) (q*t) ≤ 1 := by
    rw [← ext_ratio,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ext_one hg _)).trans (ext_one hf _)
  have hn := actualPaddingCoefficient_nonneg q
  have hm := dmass_nn (ratio_frac hf hg) (q*t)
  rw [Complex.norm_real, prefactor, Real.norm_of_nonneg (mul_nonneg hn hm), dmass,
    charge, ← N_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hn hh) (N_nn _)

lemma mass_bound (I : c.Choices) :
    (∑ q ∈ c.Q, ∑ t ∈ c.values I, charge q t) ≤ c.S*c.V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c.pad_charge (zero_le_one.trans c.V_one))
  rw [sum_mul]
  apply sum_le_sum
  intro q _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.values_mass I)
    (div_nonneg (actualPaddingCoefficient_nonneg q) (N_nn _)))
  simp only [mul_sum, ← div_eq_mul_inv, div_div, charge,le_refl]

lemma small_a : a ≤ 1/100 := by
  rw [a,div_le_iff₀ (by have := W_pos; positivity)]
  linarith [W_one]

lemma cols_gain : exp (c.J:ℝ) ≤ gain L (1/100) := by
  have hl : 1 ≤ L := by linarith [c.hL]
  rw [c.count]
  exact (exp_le_exp.mpr (col_le hl)).trans (gain_le hl small_a)

lemma tiny_eps : gain L (-1/100) ≤ c.eps := by
  have h := c.cols_gain
  rw [← c.eps_inv] at h
  have he := one_div_le_one_div_of_le (inv_pos.mpr c.eps_pos) h
  simpa only [one_div, inv_inv, gain, ← exp_neg, neg_div, neg_mul] using he

lemma bin_short :
    (c.bins.card:ℝ) * gain L (-26/25) ≤ 101 * gain L (-3/100) := by
  have hl := c.positive
  refine (mul_le_mul_of_nonneg_right
    (c.bins_card.trans (mul_le_mul_of_nonneg_left c.cols_gain (by positivity)))
    (gain_pos _ _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, gain_add]
  nth_rw 1 [← gain_one hl]
  rw [gain_add]
  norm_num

lemma fitted_le {f g : Fn} (hf : B f) (hg : B g)
    {Y C : ℝ} (hy : 0 < Y) {S : Finset G} (k m β q t : G) (i : ℕ)
    (h : ‖mixed Y S (phWeight f g) f g k m β‖ ≤ C*Y*gain L (-26/25)) :
    ‖fitted i Y S f g k m β (q*t) q‖ ≤ charge q t * (C*gain L (-26/25)) := by
  rw [fitted, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,one_mul,
    norm_div,Complex.norm_real Y, Real.norm_of_nonneg hy.le]
  refine mul_le_mul (prefactor_bound hf hg q t) ?_
    (div_nonneg (norm_nonneg _) hy.le) (charge_nn _ _)
  exact (div_le_iff₀ hy).mpr (h.trans_eq (by ring))

end Columns
end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

open Waves

lemma sv_pos : 0 < c.S*c.V :=
  mul_pos (zero_lt_one.trans_le c.S_one) (zero_lt_one.trans_le c.V_one)

theorem nonempty_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : ℝ,
      ∀ (f g : Fn) (u : ℕ) (k m β : G), GaussDisk.Data X L f g u k m →
      ∀ c : Columns L, c.Regular → ∀ I : c.Choices, I ≠ ∅ →
        ‖c.gather (c.fitAt X f g k m β I)‖ ≤ C * (c.S*c.V) * gain L (-3/100) := by
  obtain ⟨C,hC,hb⟩ := Waves.mixed_bound
  refine ⟨101*C,by positivity,?_⟩
  filter_upwards [hb] with L hu
  intro X f g u k m β D c hc I hi
  have hx : 0 < X := by linarith [D.hx]
  have hp := gain_pos L (-26/25)
  have aux (j : ℤ) (q : G) (hq : q ∈ c.Q) (t : G) :
      ‖c.workSum X f g k m β I j q t‖ ≤ charge q t * (C*gain L (-26/25)) := by
    rcases (c.strand I t q j).eq_empty_or_nonempty with he | he
    · rw [c.work_eq,he,sum_empty,norm_zero]
      exact mul_nonneg (charge_nn q t) (mul_nonneg hC.le hp.le)
    obtain ⟨s,hr⟩ := c.strand_shape hc hx f g hi hq he
    exact fitted_le D.hf D.hg (hx.trans_le s.xy) k m β q t I.card (hu X _ _ s f g u k m β D _ _ hr)
  rw [c.work_total]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ c.bins, (c.S*c.V)*(C*gain L (-26/25)) := by
      apply sum_le_sum
      intro j _
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun q hq =>
        (norm_sum_le _ _).trans (sum_le_sum (fun t _ => aux j q hq t)))).trans ?_)
      simp only [← sum_mul]
      exact mul_le_mul_of_nonneg_right (c.mass_bound Iᶜ) (mul_nonneg hC.le hp.le)
    _ = ((c.bins.card:ℝ) * gain L (-26/25)) * (C*(c.S*c.V)) := by
      rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ 101 * gain L (-3/100) * (C*(c.S*c.V)) :=
      mul_le_mul_of_nonneg_right c.bin_short (mul_nonneg hC.le c.sv_pos.le)
    _ = _ := by ring
