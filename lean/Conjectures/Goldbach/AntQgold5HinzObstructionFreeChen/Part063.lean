import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part043
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part062
import Mathlib.Data.Int.Interval

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set AddCircle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiShifted HinzMitsuiFiniteAngle
open scoped Classical
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem log_norm_prin {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    Real.log (normI (prin a)) = Real.log (σ r a)+Real.log (σ s a) := by
  rw [norm_prin ht hn ha.1.le ha.2.le,Real.log_mul ha.1.ne' ha.2.ne']

theorem log_box_coordinates {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    Real.log (σ r a) = Real.log (normI (prin a))/2 + Real.log (r^2)*rawAngle r s a ∧
    Real.log (σ s a) = Real.log (normI (prin a))/2 - Real.log (r^2)*rawAngle r s a := by
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  unfold rawAngle
  rw [log_norm_prin ht hn ha]
  constructor <;> field_simp [hP.ne'] <;> ring

noncomputable def lowerAngle (r H n : ℝ) := (Real.log n/2-Real.log H)/Real.log (r^2)
noncomputable def upperAngle (r W n : ℝ) := (Real.log W-Real.log n/2)/Real.log (r^2)

theorem mem_closed_box_iff_angle {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) {a : GI} (ha : 0<σ r a ∧ 0<σ s a) :
    (σ r a≤W ∧ σ s a≤H) ↔
      lowerAngle r H (normI (prin a))≤rawAngle r s a ∧
        rawAngle r s a≤upperAngle r W (normI (prin a)) := by
  have hp : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have h := log_box_coordinates ht hn hr ha
  rw [←Real.log_le_log_iff ha.1 hW,←Real.log_le_log_iff ha.2 hH,h.1,h.2]
  unfold lowerAngle upperAngle
  rw [div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem wave_freq_add (t u θ : ℝ) : wave (t+u) θ=wave t θ*wave u θ := by
  unfold wave
  rw [←Complex.exp_add]
  push_cast
  congr 1
  ring

theorem integer_wave_one (m : ℤ) : wave (m:ℝ) 1=1 :=
  wave_eq_one_iff.mpr ⟨m,by ring⟩

theorem bounded_shift_exists {Q : Ideal GI} [Finite (GI⧸Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) :
    ∃ t : ℝ, 0≤t ∧ t<1 ∧ ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 := by
  obtain ⟨u,hu⟩ := exists_compatible_frequency ψ
  let t := u-⌊u⌋
  have ht0 : 0≤t := sub_nonneg.mpr (Int.floor_le u)
  have ht1 : t<1 := by unfold t; linarith [Int.lt_floor_add_one u]
  refine ⟨t,ht0,ht1,?_⟩
  have he : t=u+(-(⌊u⌋:ℝ)) := by unfold t; ring
  have hw : wave (-(⌊u⌋:ℝ)) 1=1 :=
    wave_eq_one_iff.mpr ⟨-(⌊u⌋:ℤ),by push_cast; ring⟩
  rw [he,wave_freq_add,hw,mul_one]
  exact hu

theorem shifted_frequency_compatible {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    {t : ℝ} (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1) (m : ℤ) :
    ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave (t+(m:ℝ)) 1=1 := by
  rw [wave_freq_add,integer_wave_one,mul_one,hp]

theorem twist_times_integer_mode {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) (hJ : J≠⊥) (m : ℤ) :
    twistedIdeal ht hn hr ψ t J *
      fourier (T:=1) m ((rawAngle r s (canonicalGenerator ht hn hr J hJ):ℝ) : AddCircle (1:ℝ)) =
      twistedIdeal ht hn hr ψ (t+(m:ℝ)) J := by
  rw [twistedIdeal,dite_eq_left hJ,twistedIdeal,dite_eq_left hJ,twistedValue,twistedValue,wave_freq_add]
  have he (θ : ℝ) : fourier (T:=1) m (θ:AddCircle (1:ℝ)) = wave (m:ℝ) θ := by
    rw [fourier_coe_apply,wave]
    simp only [ofReal_one,div_one,ofReal_intCast]
  rw [he]
  ring

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set

noncomputable def shellAngle (r W H x : ℝ) : Set ℝ :=
  Icc (lowerAngle r H x) (upperAngle r W x)

theorem shell_lower_diff {r H u v : ℝ} (hu : 0<u) (hv : 0<v) :
    lowerAngle r H v-lowerAngle r H u = Real.log (v/u)/(2*Real.log (r^2)) := by
  unfold lowerAngle
  rw [Real.log_div hv.ne' hu.ne']
  ring

theorem shell_upper_diff {r W u v : ℝ} (hu : 0<u) (hv : 0<v) :
    upperAngle r W u-upperAngle r W v = Real.log (v/u)/(2*Real.log (r^2)) := by
  unfold upperAngle
  rw [Real.log_div hv.ne' hu.ne']
  ring

theorem radial_shell_nesting {r W H u v : ℝ} (hr : 1<r) (hu : 0<u) (huv : u≤v) :
    shellAngle r W H v⊆shellAngle r W H u := by
  have hv := hu.trans_le huv
  have hh : 0≤Real.log (v/u)/(2*Real.log (r^2)) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using huv)))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by nlinarith)))
  have hl := shell_lower_diff (r:=r) (H:=H) hu hv
  have hU := shell_upper_diff (r:=r) (W:=W) hu hv
  intro θ hθ
  exact ⟨le_trans (by linarith) hθ.1,le_trans hθ.2 (by linarith)⟩

theorem radial_shell_edge_bands {r W H u v : ℝ} (hr : 1<r) (hu : 0<u) (huv : u≤v) :
    (shellAngle r W H u \ shellAngle r W H v) ⊆
      Ico (lowerAngle r H u) (lowerAngle r H v) ∪
      Ioc (upperAngle r W v) (upperAngle r W u) := by
  intro θ hθ
  by_cases hl : θ<lowerAngle r H v
  · exact Or.inl ⟨hθ.1.1,hl⟩
  · exact Or.inr ⟨lt_of_not_ge (fun hh=>hθ.2 ⟨le_of_not_gt hl,hh⟩),hθ.1.2⟩

theorem radial_shell_band_width {r W H u v δ : ℝ}
    (hr : 1<r) (hu : 0<u) (huv : u≤v) (hδ : 0≤δ) (hv : v≤u*(1+δ)) :
    lowerAngle r H v-lowerAngle r H u ≤ δ/(2*Real.log (r^2)) ∧
      upperAngle r W u-upperAngle r W v ≤ δ/(2*Real.log (r^2)) := by
  have hv0 := hu.trans_le huv
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have h : v/u≤1+δ := (div_le_iff₀ hu).mpr (by simpa [mul_comm] using hv)
  have h' := Real.log_le_sub_one_of_pos (div_pos hv0 hu)
  have hc : Real.log (v/u)≤δ := by linarith
  rw [shell_lower_diff hu hv0,shell_upper_diff hu hv0]
  exact ⟨div_le_div_of_nonneg_right hc (by positivity),div_le_div_of_nonneg_right hc (by positivity)⟩

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiShifted HinzMitsuiFiniteAngle

noncomputable def liftGenerator {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (hJ : J≠⊥) (j : ℤ) : GI :=
  canonicalGenerator ht hn hr J hJ*(↑(periodUnit^j):GI)

theorem lift_spec {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (hJ : J≠⊥) (j : ℤ) :
    let a := liftGenerator ht hn hr J hJ j
    prin a=J ∧ (0<σ r a ∧ 0<σ s a) ∧
      rawAngle r s a=rawAngle r s (canonicalGenerator ht hn hr J hJ)+(j:ℝ) := by
  have hc := canonical_spec ht hn hr J hJ
  dsimp only at hc ⊢
  unfold liftGenerator prin
  rw [Ideal.span_singleton_mul_right_unit (periodUnit^j).isUnit,hc.1]
  exact ⟨rfl,mul_pos_both ht hn hc.2.1 (period_power_pos ht hn j),rawAngle_translate ht hn hr hc.2.1 j⟩

theorem lift_box_exact {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (J : Ideal GI) (hJ : J≠⊥) (j : ℤ) :
    let a := liftGenerator ht hn hr J hJ j
    (σ r a≤W ∧ σ s a≤H) ↔
      rawAngle r s (canonicalGenerator ht hn hr J hJ)+(j:ℝ) ∈ shellAngle r W H (normI J) := by
  have hc := lift_spec ht hn hr J hJ j
  dsimp only at hc ⊢
  rw [mem_closed_box_iff_angle ht hn hr hW hH hc.2.1,hc.1,hc.2.2]
  rfl

theorem positive_box_generator_lift {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (J : Ideal GI) (hJ : J≠⊥) {a : GI} (ha : prin a=J) (hapos : 0<σ r a ∧ 0<σ s a) :
    ∃! j : ℤ, liftGenerator ht hn hr J hJ j=a := by
  have hc := canonical_spec ht hn hr J hJ
  obtain ⟨j,hj,_⟩ := positive_generators_related ht hn hr hc.2.1 hapos (hc.1.trans ha.symm)
  refine ⟨j,hj.symm,?_⟩
  intro k hk
  have ha1 := (lift_spec ht hn hr J hJ j).2.2
  have ha2 := (lift_spec ht hn hr J hJ k).2.2
  have he : liftGenerator ht hn hr J hJ j=a := hj.symm
  rw [he] at ha1
  rw [hk] at ha2
  exact_mod_cast (show (k:ℝ)=j by linarith)

theorem lift_character {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1)
    (J : Ideal GI) (hJ : J≠⊥) (j : ℤ) :
    ψ (Ideal.Quotient.mk Q (liftGenerator ht hn hr J hJ j)) =
      twistedIdeal ht hn hr ψ t J *
        wave (-t) (rawAngle r s (canonicalGenerator ht hn hr J hJ)) * wave (-t) (j:ℝ) := by
  have hc := lift_spec ht hn hr J hJ j
  have he := twistedIdeal_generator ht hn hr ψ hp hc.2.1 hc.1
  rw [he,twistedValue,hc.2.2]
  let a := liftGenerator ht hn hr J hJ j
  let θ := rawAngle r s (canonicalGenerator ht hn hr J hJ)
  have hcan : wave t (θ+(j:ℝ))*wave (-t) (θ+(j:ℝ))=1 := by
    rw [←wave_freq_add,add_neg_cancel]
    simp [wave]
  change ψ (Ideal.Quotient.mk Q a) =
    ψ (Ideal.Quotient.mk Q a)*wave t (θ+(j:ℝ))*wave (-t) θ*wave (-t) (j:ℝ)
  calc
    _ = ψ (Ideal.Quotient.mk Q a)*(wave t (θ+(j:ℝ))*wave (-t) (θ+(j:ℝ))) := by rw [hcan,mul_one]
    _ = _ := by rw [wave_add (-t)]; ring

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set
open scoped Classical BigOperators

noncomputable def liftIndices (θ L U : ℝ) : Finset ℤ :=
  Finset.Icc ⌈L-θ⌉ ⌊U-θ⌋

theorem mem_liftIndices {θ L U : ℝ} {j : ℤ} :
    j∈liftIndices θ L U ↔ θ+(j:ℝ)∈Icc L U := by
  unfold liftIndices
  rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor,Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem liftIndices_card_bound {θ L U : ℝ} (hLU : L≤U) :
    ((liftIndices θ L U).card:ℝ) ≤ U-L+1 := by
  unfold liftIndices
  by_cases h : ⌈L-θ⌉ ≤ ⌊U-θ⌋ + 1
  · have he : (((Finset.Icc ⌈L-θ⌉ ⌊U-θ⌋).card:ℕ):ℝ) =
        (⌊U-θ⌋:ℝ)+1-(⌈L-θ⌉:ℝ) := by exact_mod_cast Int.card_Icc_of_le _ _ h
    rw [he]
    linarith [Int.floor_le (U-θ),Int.le_ceil (L-θ)]
  · have he : Finset.Icc ⌈L-θ⌉ ⌊U-θ⌋ = (∅ : Finset ℤ) :=
      Finset.Icc_eq_empty (by omega)
    rw [he,Finset.card_empty,Nat.cast_zero]
    linarith

theorem box_angle_width {r W H n : ℝ} (hW : 0<W) (hH : 0<H) (hn : 0<n) :
    upperAngle r W n-lowerAngle r H n = Real.log (W*H/n)/Real.log (r^2) := by
  unfold upperAngle lowerAngle
  rw [Real.log_div (mul_pos hW hH).ne' hn.ne',Real.log_mul hW.ne' hH.ne']
  ring

theorem box_lifts_card {r W H n θ : ℝ} (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (hn : 0<n) (hn' : n≤W*H) :
    ((liftIndices θ (lowerAngle r H n) (upperAngle r W n)).card:ℝ) ≤
      1+Real.log (W*H/n)/Real.log (r^2) := by
  have he := box_angle_width (r:=r) hW hH hn
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hL : 0≤Real.log (W*H/n)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hn).mpr (by simpa using hn'))) hP.le
  have hm : lowerAngle r H n≤upperAngle r W n := by linarith [he]
  exact (liftIndices_card_bound (θ:=θ) hm).trans_eq (by rw [he,add_comm])

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set
open scoped Classical BigOperators

 


noncomputable def commonLifts (r W H Y : ℝ) : Finset ℤ :=
  liftIndices 0 (lowerAngle r H Y-1) (upperAngle r W Y)

theorem lift_subset_common {r W H Y n θ : ℝ} (hr : 1<r) (hY : 0<Y) (hYn : Y≤n)
    (hθ : θ∈Ico 0 1) :
    liftIndices θ (lowerAngle r H n) (upperAngle r W n) ⊆ commonLifts r W H Y := by
  intro j hj
  have hn : θ+(j:ℝ)∈shellAngle r W H n := mem_liftIndices.mp hj
  have h := radial_shell_nesting (W:=W) (H:=H) hr hY hYn hn
  have hh : lowerAngle r H Y≤θ+(j:ℝ) ∧ θ+(j:ℝ)≤upperAngle r W Y := h
  exact mem_liftIndices.mpr ⟨by linarith [hθ.2,hh.1],by linarith [hθ.1,hh.2]⟩

theorem commonLifts_card_bound {r W H Y : ℝ}
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (hY : 0<Y) (hYX : Y≤W*H) :
    ((commonLifts r W H Y).card:ℝ)≤
      2+Real.log (W*H/Y)/Real.log (r^2) := by
  have h := box_angle_width (r:=r) hW hH hY
  have hL : 0≤Real.log (W*H/Y)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hY).mpr (by simpa using hYX)))
      (Real.log_nonneg (by nlinarith))
  have he : lowerAngle r H Y-1≤upperAngle r W Y := by linarith [h]
  unfold commonLifts
  exact (liftIndices_card_bound (θ:=0) he).trans_eq (by linarith [h])

end GoldbachDot.HinzPerronBoxCoordinates

end
