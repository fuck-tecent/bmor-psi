import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Kernel
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Spectrum

/-!
# Main rational frequencies

Both residue masks contribute the same density. Their phases cancel
exactly against the quadratic phase on the whole subgroup.
-/
open NumberField CMGold CMGold.MajorMethod Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

def factor (f : Profile) (X Y : ℕ) (h r : Fr K) : ℂ :=
  coeff f.m f.A r * star (coeff f.m f.B r) * star (quad f X Y (r+h))

def weight (m : ℕ) : ℝ := (m:ℝ)^2 * (density m)^2

lemma weight_pos (hm : 0 < m) : 0 < weight m := by
  have := density_pos m
  unfold weight
  positivity

lemma factor_main (hf : f.ready W) (hr : r ∈ tors K f.m) (h : Fr K) (X Y : ℕ) :
    factor f X Y h r = (density f.m : ℂ)^2 * star (quad f X Y h) := by
  rw [factor,coeff_tors hf.1 hf.2.2.1 hr,coeff_tors hf.1 hf.2.2.2 hr,
    quad_residue hf.1 hr,star_mul,star_mul,show star (density f.m : ℂ) = (density f.m:ℂ) from Complex.conj_ofReal _]
  have he : wave r f.A * star (wave r f.B) * star (wave r (f.A-f.B)) = 1 := by
    rw [← wave_sub,← wave_sub,sub_self,wave_zero]
  linear_combination ((density f.m:ℂ)^2 * star (quad f X Y h)) * he

lemma factor_other (hf : f.ready W) (hn : 0 < n) (hc : f.m.Coprime n)
    (hr : r ∈ tors K f.m) (hb : b ∈ tors K n) (h : Fr K) (X Y : ℕ) :
    ‖factor f X Y h (r+b)‖ =
    (density f.m)^2 * ‖ram b‖^2 * ‖quad f X Y (r+b+h)‖ := by
  rw [factor,coeff_decomp hf.1 hn hc hf.2.2.1 hr hb,coeff_decomp hf.1 hn hc hf.2.2.2 hr hb]
  simp only [norm_mul,norm_star,norm_wave,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (density_pos _)]
  ring

lemma factor_sum (hm : 0 < f.m) (h : Fr K) (X Y Q : ℕ) :
    (∑ r ∈ centers K Q, factor f X Y h r) =
    ∑ r ∈ tors K (f.m * modulus f.m Q),
      if r ∈ centers K Q then factor f X Y h r else 0 := by
  rw [← sum_filter]
  symm
  refine sum_subset (fun r hr => (mem_filter.mp hr).2) ?_
  intro r hr hn
  have he : coeff f.m f.A r = 0 := by
    by_contra he
    exact hn (mem_filter.mpr ⟨coeff_support hm hr he,hr⟩)
  rw [factor,he,zero_mul,zero_mul]

lemma main_center (hm : 0 < m) (hq : m ≤ Q) (hr : r ∈ tors K m) : r ∈ centers K Q := by
  have hd := (mem_tors_iff_dvd hm).mp hr
  exact mem_centers.mpr ⟨Nat.pos_of_dvd_of_pos hd hm,(Nat.le_of_dvd hm hd).trans hq⟩

end SLEis
end
