import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Basic
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.OrderedAverage

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.NormGrid (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardQuantitativeBrun

open NumberField CMGold Finset
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

noncomputable def screenedBall (z : ℕ) (x : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊x⌋₊).filter fun I => (primorial z).Coprime I.absNorm

noncomputable def screenedWindow (z : ℕ) (x w : ℝ) : Finset (Ideal (𝓞 K)) :=
  screenedBall K z (x*(1+w)) \ screenedBall K z x

noncomputable def primeWindow (x w : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealBall K ⌊x*(1+w)⌋₊).filter fun J => Prime J ∧ x < (J.absNorm:ℝ)

theorem mem_screenedWindow {z : ℕ} {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (J : Ideal (𝓞 K)) :
    J ∈ screenedWindow K z x w ↔ J ≠ 0 ∧ (primorial z).Coprime J.absNorm ∧
      x < (J.absNorm:ℝ) ∧ (J.absNorm:ℝ) ≤ x*(1+w) := by
  simp only [screenedWindow,screenedBall,Finset.mem_sdiff,mem_filter,mem_idealBall,
    Nat.le_floor_iff (by positivity : 0 ≤ x*(1+w)),Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨⟨hj,hu⟩,hc⟩,hnot⟩
    exact ⟨hj,hc,lt_of_not_ge (fun h => hnot ⟨⟨hj,h⟩,hc⟩),hu⟩
  · rintro ⟨hj,hc,hl,hu⟩
    exact ⟨⟨⟨hj,hu⟩,hc⟩,fun h => hl.not_ge h.1.2⟩

theorem mem_primeWindow {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (J : Ideal (𝓞 K)) :
    J ∈ primeWindow K x w ↔ Prime J ∧ x < (J.absNorm:ℝ) ∧ (J.absNorm:ℝ) ≤ x*(1+w) := by
  simp only [primeWindow,mem_filter,mem_idealBall,Nat.le_floor_iff (by positivity : 0 ≤ x*(1+w))]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero,h.2.2⟩,h.1,h.2.1⟩⟩

end MaynardQuantitativeBrun

namespace MaynardBilinear

open Finset NumberField CMGold MaynardCell MaynardComparison
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {w a c : ℝ} {H n z Y : ℕ}
  {J D F : Ideal (𝓞 K)}

def normCode (w : ℝ) (D : Ideal (𝓞 K)) : ℤ :=
  ⌈Real.logb (1+w) (D.absNorm:ℝ)⌉

def normLeft (w : ℝ) (D : Ideal (𝓞 K)) : ℝ :=
  (1+w)^((normCode w D:ℝ)-1)

theorem normLeft_pos (hw : 0 < w) (D : Ideal (𝓞 K)) : 0 < normLeft w D := by
  unfold normLeft
  positivity

theorem normCode_iff (hw : 0 < w) (hf : F ≠ 0) (D : Ideal (𝓞 K)) :
    normCode w F = normCode w D ↔ normLeft w D < F.absNorm ∧
      (F.absNorm:ℝ) ≤ normLeft w D * (1+w) := by
  have hbase : 1 < 1+w := by linarith
  have hn : 0 < (F.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf))
  have he : normLeft w D * (1+w) = (1+w)^(normCode w D:ℝ) := by
    rw [normLeft,← Real.rpow_add_one (by positivity : 1+w ≠ 0),sub_add_cancel]
  rw [he,normLeft,← Real.lt_logb_iff_rpow_lt hbase hn,← Real.logb_le_iff_le_rpow hbase hn]
  exact Int.ceil_eq_iff

theorem normLeft_bounds (hw : 0 < w) (hd : D ≠ 0) :
    normLeft w D < D.absNorm ∧ (D.absNorm:ℝ) ≤ normLeft w D * (1+w) :=
  (normCode_iff hw hd D).mp rfl

theorem normCode_near (hw : 0 < w) (hd : D ≠ 0) (hf : F ≠ 0)
    (he : normCode w F = normCode w D) :
    (F.absNorm:ℝ) < D.absNorm * (1+w) ∧ (D.absNorm:ℝ) < F.absNorm * (1+w) := by
  have h₁ := (normCode_iff hw hf D).mp he
  have h₂ := normLeft_bounds hw hd
  exact ⟨h₁.2.trans_lt (mul_lt_mul_of_pos_right h₂.1 (by positivity)),
    h₂.2.trans_lt (mul_lt_mul_of_pos_right h₁.1 (by positivity))⟩

theorem rowSupport_norm (ha : 0 < a) (hac : a < c) (hJ : J ≠ 0) :
    D ∈ rowSupport K n a c H z J ↔ D ≠ 0 ∧ (primorial z).Coprime D.absNorm ∧
      a*(H:ℝ)^n / J.absNorm < D.absNorm ∧ (D.absNorm:ℝ) ≤ c*(H:ℝ)^n / J.absNorm := by
  have hp : 0 < (J.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
  rw [rowSupport,mem_filter,div_lt_iff₀ hp,le_div_iff₀ hp,
    ← Nat.cast_mul,← map_mul,← mem_window K n ha.le (ha.trans hac).le]
  constructor
  · exact fun h => ⟨(mem_idealBall.mp h.1).1,h.2.2,h.2.1⟩
  · rintro ⟨_,hc,hw⟩
    exact ⟨cofactor_mem (D:=J) (by rw [mul_comm J D]; exact (mem_sdiff.mp hw).1),hw,hc⟩

theorem rowSupport_grid (ha : 0 < a) (hac : a < c) (hw : 0 < w) (hw' : w ≤ 1)
    (hj : 2 ≤ J.absNorm) (hd : D ∈ rowSupport K n a c H z J) :
    a*(H:ℝ)^n / J.absNorm / 2 ≤ normLeft w D ∧
    normLeft w D * (1+w) ≤ c*(H:ℝ)^n ∧
    normLeft w D ≤ c*(H:ℝ)^n / J.absNorm := by
  have hj' : (2:ℝ) ≤ J.absNorm := by exact_mod_cast hj
  have hp : 0 < (J.absNorm:ℝ) := by linarith
  have hJ : J ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨h₀,_,hl,hu⟩ := (rowSupport_norm ha hac hJ).mp hd
  obtain ⟨hx,hx'⟩ := normLeft_bounds hw h₀
  have hc := normLeft_pos hw D
  have ht := (le_div_iff₀ hp).mp (hx.le.trans hu)
  refine ⟨?_,(mul_le_mul_of_nonneg_left (by linarith : 1+w ≤ (J.absNorm:ℝ)) hc.le).trans ht,
    hx.le.trans hu⟩
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (hl.le.trans (hx'.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)))

theorem norm_fiber (hw : 0 < w) {Y : ℝ} (hy : normLeft w D * (1+w) ≤ Y) (z : ℕ) :
    ((idealBall K ⌊Y⌋₊).filter fun F => (primorial z).Coprime F.absNorm).filter
        (fun F => normCode w F = normCode w D) =
      MaynardQuantitativeBrun.screenedWindow K z (normLeft w D) w := by
  have hp := normLeft_pos hw D
  have hh : 0 ≤ normLeft w D * (1+w) := by positivity
  ext F
  rw [mem_filter,mem_filter,mem_idealBall,Nat.le_floor_iff (hh.trans hy),
    MaynardQuantitativeBrun.mem_screenedWindow K hp.le hw.le]
  constructor
  · rintro ⟨⟨⟨hf,_⟩,hc⟩,he⟩
    exact ⟨hf,hc,(normCode_iff hw hf D).mp he⟩
  · rintro ⟨hf,hc,hl,hu⟩
    exact ⟨⟨⟨hf,hu.trans hy⟩,hc⟩,(normCode_iff hw hf D).mpr ⟨hl,hu⟩⟩

end
end MaynardBilinear
