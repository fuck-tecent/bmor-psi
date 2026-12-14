import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSModel

/- DSBox -/
section SourceDSBox

namespace WangBoxBudget

noncomputable section

open WangDS WangDS.DS5Plan Finset
open scoped Classical

def active (X : ℕ) (b : TwoSmoothBox) : Finset Triple :=
  (dyad X b.short ×ˢ dyad X b.left ×ˢ dyad X b.right).filter (fun w =>
    (w.1 : ℝ) ∈ b.nCut ∧ (w.2.1 : ℝ) ∈ b.vCut ∧ (w.2.2 : ℝ) ∈ b.wCut ∧
      (out w : ℝ) ∈ b.productCut ∧ out w ≤ WangDS.Y X ∧ True)

theorem indices_iff_dyad_shift {X n : ℕ} {D l u : ℝ}
    (hn : n ≤ 2*X) (hd : 1 ≤ D) (hl : D ≤ l) (hu : u ≤ 2*D) :
    n ∈ indices l u ↔ n ∈ dyad X (shiftScale D) ∧ (n:ℝ) ∈ Set.Ioc l u := by
  constructor
  · intro h
    obtain ⟨hr,hlo⟩ := mem_filter.mp h
    obtain ⟨hn1,hnu⟩ := mem_Icc.mp hr
    have hu0 : 0 ≤ u := le_of_not_gt fun h => by
      have := Nat.floor_of_nonpos h.le
      omega
    exact ⟨mem_dyad_shift hn hd hl hu h, hlo, (Nat.cast_le.mpr hnu).trans (Nat.floor_le hu0)⟩
  · rintro ⟨h,hlo,hup⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1, Nat.le_floor hup⟩,hlo⟩

theorem asDroll_active {X : ℕ} {Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    (c : ℕ → ℂ) (b₁ b₂ : Bool)
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hl : Y ≤ L) (hu : U ≤ 2*Y)
    (hl₁ : D₁ ≤ L₁) (hu₁ : U₁ ≤ 2*D₁)
    (hl₂ : D₂ ≤ L₂) (hu₂ : U₂ ≤ 2*D₂) (huo : Uout ≤ 2*(X:ℝ)) :
    window L U L₁ U₁ L₂ U₂ Lout Uout =
      active X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) := by
  ext w
  constructor
  · intro hw
    obtain ⟨hpos,hle⟩ := mem_Icc.mp (window_range huo _ hw)
    have lb (m : ℕ) (hm : m ∣ out w) : m ≤ 2*X :=
      (Nat.le_of_dvd hpos hm).trans hle
    have h1 := lb w.1 (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
    have h2 := lb w.2.1 (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _)
    have h3 := lb w.2.2 (Nat.dvd_mul_left _ _)
    obtain ⟨hbox,hr⟩ := mem_filter.mp hw
    obtain ⟨hn,huv⟩ := mem_product.mp hbox
    obtain ⟨h₁,h₂⟩ := mem_product.mp huv
    obtain ⟨hn,hn'⟩ := (indices_iff_dyad_shift h1 hY hl hu).mp hn
    obtain ⟨h₁,h₁'⟩ := (indices_iff_dyad_shift h2 hd₁ hl₁ hu₁).mp h₁
    obtain ⟨h₂,h₂'⟩ := (indices_iff_dyad_shift h3 hd₂ hl₂ hu₂).mp h₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hn,mem_product.mpr ⟨h₁,h₂⟩⟩,
      hn',h₁',h₂',hr,hle,trivial⟩
  · intro hw
    obtain ⟨hbox,hn',h₁',h₂',hr,_⟩ := mem_filter.mp hw
    obtain ⟨hn,huv⟩ := mem_product.mp hbox
    obtain ⟨h₁,h₂⟩ := mem_product.mp huv
    have lb {D : ℝ} {m : ℕ} (hm : m ∈ dyad X D) : m ≤ 2*X :=
      (mem_Icc.mp (mem_filter.mp hm).1).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨
      (indices_iff_dyad_shift (lb hn) hY hl hu).mpr ⟨hn,hn'⟩,mem_product.mpr ⟨
      (indices_iff_dyad_shift (lb h₁) hd₁ hl₁ hu₁).mpr ⟨h₁,h₁'⟩,
      (indices_iff_dyad_shift (lb h₂) hd₂ hl₂ hu₂).mpr ⟨h₂,h₂'⟩⟩⟩,hr⟩

theorem fourier_real (z : ℝ) (n : ℤ) :
    fourier n (z : UnitAddCircle) = e (n * z) := by
  rw [fourier_coe_apply, e]
  push_cast
  congr 1
  ring

theorem droll_series (X : ℕ) (b : TwoSmoothBox) (z : ℝ) :
    series (active X b) (tripleWeight b.c b.leftLog b.rightLog) (z : UnitAddCircle) =
      boxSum X b z := by
  unfold series active
  rw [Finset.sum_filter]
  simp only [sum_product, fourier_real, Int.cast_natCast,
    out, tripleWeight, smoothWeight, boxSum, boxSumWith, smooth]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  split <;> simp_all

theorem asDroll_box_eq {X : ℕ} {Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    (c : ℕ → ℂ) (b₁ b₂ : Bool)
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hl : Y ≤ L) (hu : U ≤ 2*Y)
    (hl₁ : D₁ ≤ L₁) (hu₁ : U₁ ≤ 2*D₁)
    (hl₂ : D₂ ≤ L₂) (hu₂ : U₂ ≤ 2*D₂) (huo : Uout ≤ 2*(X:ℝ)) (z : ℝ) :
    box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ (z : UnitAddCircle) =
      boxSum X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) z := by
  rw [box_series, asDroll_active c b₁ b₂ hY hd₁ hd₂ hl hu hl₁ hu₁ hl₂ hu₂ huo]
  exact droll_series X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) z

end

end WangBoxBudget

end SourceDSBox

/- DSCoordinates -/
section SourceDSCoordinates

namespace WangBoxBudget

noncomputable section

open Finset MeasureTheory WangDS WangDS.DS5Plan

def natA (A : Finset ℤ) : Finset ℕ := A.image Int.toNat

def inRange (X : ℕ) (A : Finset ℤ) : Prop :=
  ∀ n ∈ A, (X:ℤ) ≤ n ∧ n ≤ 2*(X:ℤ)

theorem natA_inj {X : ℕ} {A : Finset ℤ} (hA : inRange X A) :
    Set.InjOn Int.toNat (A : Set ℤ) := by
  intro n hn m hm h
  have := (hA n hn).1
  have := (hA m hm).1
  omega

theorem natA_card {X : ℕ} {A : Finset ℤ} (hA : inRange X A) :
    (natA A).card = A.card := Finset.card_image_iff.mpr (natA_inj hA)

theorem natA_range {X : ℕ} {A : Finset ℤ} (hA : inRange X A) :
    natA A ⊆ Icc X (WangDS.Y X) := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨hlo,hhi⟩ := hA m hm
  unfold WangDS.Y
  exact mem_Icc.mpr (by omega)

theorem natA_span {X : ℕ} {A : Finset ℤ} {S : ℝ} (hA : inRange X A)
    (hs : ∃ start : ℝ, ∀ n ∈ A, start ≤ (n:ℝ) ∧ (n:ℝ) ≤ start+S) :
    ∃ start : ℝ, ∀ n ∈ natA A, start ≤ (n:ℝ) ∧ (n:ℝ) ≤ start+S := by
  obtain ⟨start,h⟩ := hs
  refine ⟨start,?_⟩
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  have hm0 : 0 ≤ m := (Int.natCast_nonneg _).trans (hA m hm).1
  simpa only [← Int.cast_natCast (R:=ℝ) m.toNat,Int.toNat_of_nonneg hm0] using h m hm

theorem natA_sum {X : ℕ} {A : Finset ℤ} (hA : inRange X A) (z : ℝ) :
    srAhat (natA A) z = ∑ n ∈ A, fourier n (z : UnitAddCircle) := by
  rw [srAhat, natA, Finset.sum_image (natA_inj hA)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 ≤ n := (Int.natCast_nonneg _).trans (hA n hn).1
  rw [fourier_real, ← Int.cast_natCast (R:=ℝ) n.toNat, Int.toNat_of_nonneg hn0]

def onWide (X : ℕ) (k : UnitAddCircle → ℤ) (q : UnitAddCircle → ℕ)
    (β : UnitAddCircle → ℝ) : Prop :=
  ∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
    ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : UnitAddCircle) = α) ∧
    |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))

def arcOf (k : UnitAddCircle → ℤ) (q : UnitAddCircle → ℕ) (β : UnitAddCircle → ℝ)
    (z : ℝ) : ArcData :=
  let α := (z : UnitAddCircle)
  let num := (k α % (q α : ℤ)).natAbs
  ⟨q α, num, β α, round (z - ((num:ℝ)/q α + β α))⟩

theorem reduced_fraction {k : ℤ} {q : ℕ} (hq : 0 < q) (β : ℝ) :
    (((((k % (q:ℤ)).natAbs:ℝ)/q + β : ℝ) : UnitAddCircle)) =
      (((k:ℝ)/q + β : ℝ) : UnitAddCircle) := by
  have hqr : (q:ℝ) ≠ 0 := by positivity
  have hqz : (q:ℤ) ≠ 0 := by positivity
  have he : (((k % (q:ℤ)).natAbs:ℝ)) + (q:ℝ)*((k / (q:ℤ) : ℤ):ℝ) = k := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Int.emod_nonneg _ hqz)]
    exact_mod_cast (Int.emod_add_mul_ediv k (q:ℤ))
  have h : (k:ℝ)/q + β =
      (((k % (q:ℤ)).natAbs:ℝ)/q + β) + ((k / (q:ℤ) : ℤ):ℝ) := by
    field_simp
    linarith
  have hzero : ((((k / (q:ℤ) : ℤ):ℝ)) : UnitAddCircle) = 0 := by
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨_,by rw [zsmul_eq_mul, mul_one]⟩
  rw [h, AddCircle.coe_add _ _ ((k / (q:ℤ) : ℤ):ℝ), hzero, add_zero]

theorem arcOf_wide {X : ℕ} {k : UnitAddCircle → ℤ} {q : UnitAddCircle → ℕ}
    {β : UnitAddCircle → ℝ} (hw : onWide X k q β) (z : ℝ) :
    ArcWide X z (arcOf k q β z) := by
  let α := (z : UnitAddCircle)
  obtain ⟨hq,hqX,hcop,he,hβ⟩ := hw α
  have hqz : 0 < (q α:ℤ) := by exact_mod_cast hq
  have hc : (k α % (q α:ℤ)).natAbs.Coprime (q α) := by
    have hh := Int.gcd_emod (k α) (q α:ℤ)
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.gcd_eq_natAbs_gcd_natAbs (k α),
      Int.natAbs_natCast] at hh
    exact hh.trans hcop
  have hl : (k α % (q α:ℤ)).natAbs < q α := by
    have := Int.emod_lt_of_pos (k α) hqz
    have := Int.emod_nonneg (k α) hqz.ne'
    omega
  have hQ : q α ≤ Q X := by
    rw [Q, x, Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact hqX
  refine ⟨hq,hQ,hl,hc,hβ,?_⟩
  let t := ((k α % (q α:ℤ)).natAbs:ℝ)/q α + β α
  have ht : (t : UnitAddCircle) = (z : UnitAddCircle) :=
    (reduced_fraction hq (β α)).trans he
  have hz : ((z-t:ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, ht, sub_self]
  obtain ⟨i,hi⟩ := (AddCircle.coe_eq_zero_iff 1).mp hz
  rw [zsmul_eq_mul, mul_one] at hi
  change z = t + (round (z - t) : ℝ)
  rw [← hi, round_intCast, hi]
  ring

end

end WangBoxBudget

end SourceDSCoordinates

/- DSSpectrum -/
section SourceDSSpectrum

namespace WangBoxBudget

noncomputable section

open Finset MeasureTheory WangDS WangDS.DS5Plan

def spectrumT (X : ℕ) (A : Finset ℤ) (η R : ℝ) (q : UnitAddCircle → ℕ)
    (β : UnitAddCircle → ℝ) : Set UnitAddCircle :=
  {α | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧ R ≤ (q α : ℝ)*(1+(X:ℝ)*|β α|)}

theorem spectrumT_measurable (X : ℕ) (A : Finset ℤ) (η R : ℝ)
    {q : UnitAddCircle → ℕ} {β : UnitAddCircle → ℝ} (hq : Measurable q) (hβ : Measurable β) :
    MeasurableSet (spectrumT X A η R q β) := by
  have hm : Measurable (fun α : UnitAddCircle => (q α:ℝ)*(1+(X:ℝ)*|β α|)) := by
    exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hq).mul (measurable_const.add (measurable_const.mul ((continuous_abs.measurable).comp hβ)))
  exact (level_measurable A η).inter (measurableSet_le measurable_const hm)

def spectrumLift (S : Set UnitAddCircle) : Set ℝ :=
  Set.Ico 0 1 ∩ (fun z : ℝ => (z : UnitAddCircle)) ⁻¹' S

theorem spectrumLift_measurable {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    MeasurableSet (spectrumLift S) :=
  measurableSet_Ico.inter (hS.preimage AddCircle.measurable_mk')

theorem spectrumLift_integral {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (f : UnitAddCircle → ℝ) :
    (∫ z in S, f z ∂AddCircle.haarAddCircle) =
      ∫ z : ℝ in spectrumLift S, f (z : UnitAddCircle) := by
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have hm : MeasurableSet ((fun z : ℝ => (z : UnitAddCircle)) ⁻¹' S) :=
    hS.preimage AddCircle.measurable_mk'
  rw [← hv, ← integral_indicator hS, ← UnitAddCircle.integral_preimage 0 (S.indicator f),
    zero_add, ← integral_Ico_eq_integral_Ioc]
  simp only [← Set.indicator_comp_right (fun z : ℝ => (z : UnitAddCircle))]
  rw [integral_indicator hm, Measure.restrict_restrict hm, Set.inter_comm]
  rfl

theorem srEta_pos {X : ℕ} (hX : 1 ≤ X) : 0 < srEta X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hlog : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith)
  unfold srEta L x
  positivity

theorem spectrumLift_eq {X : ℕ} {A : Finset ℤ} (hX : 1 ≤ X) (hA : inRange X A)
    (k : UnitAddCircle → ℤ) (q : UnitAddCircle → ℕ) (β : UnitAddCircle → ℝ) (η R : ℝ) :
    spectrumLift (spectrumT X A η R q β) =
      spectrum X (natA A) (η / srEta X) R (arcOf k q β) := by
  ext z
  simp only [spectrumLift, spectrumT, DS5Plan.spectrum, Set.mem_preimage, Set.mem_inter_iff,
    Set.mem_ofPred_eq, m, natA_card hA, natA_sum hA, div_mul_cancel₀ η (srEta_pos hX).ne']
  rfl

theorem spectrum_arc_measurable {X : ℕ} {A : Finset ℤ} (hX : 1 ≤ X) (hA : inRange X A)
    (k : UnitAddCircle → ℤ) {q : UnitAddCircle → ℕ} {β : UnitAddCircle → ℝ} (η R : ℝ)
    (hq : Measurable q) (hβ : Measurable β) :
    MeasurableSet (spectrum X (natA A) (η / srEta X) R (arcOf k q β)) := by
  rw [← spectrumLift_eq hX hA]
  exact spectrumLift_measurable (spectrumT_measurable X A η R hq hβ)

theorem asDroll_energy_eq {X : ℕ} {A : Finset ℤ} {Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout : ℝ}
    (k : UnitAddCircle → ℤ) {q : UnitAddCircle → ℕ} {β : UnitAddCircle → ℝ}
    (η R : ℝ) (c : ℕ → ℂ) (b₁ b₂ : Bool)
    (hX : 1 ≤ X) (hA : inRange X A) (hq : Measurable q) (hβ : Measurable β)
    (hY : 1 ≤ Y) (hd₁ : 1 ≤ D₁) (hd₂ : 1 ≤ D₂)
    (hl : Y ≤ L) (hu : U ≤ 2*Y)
    (hl₁ : D₁ ≤ L₁) (hu₁ : U₁ ≤ 2*D₁)
    (hl₂ : D₂ ≤ L₂) (hu₂ : U₂ ≤ 2*D₂) (huo : Uout ≤ 2*(X:ℝ)) :
    (∫ z in spectrumT X A η R q β, ‖box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ z‖^2
      ∂AddCircle.haarAddCircle) =
    (∫ z in spectrum X (natA A) (η / srEta X) R (arcOf k q β),
      ‖boxSum X (asDroll c Y D₁ D₂ L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) z‖^2) := by
  rw [spectrumLift_integral (spectrumT_measurable X A η R hq hβ), spectrumLift_eq hX hA k]
  simp only [asDroll_box_eq c b₁ b₂ hY hd₁ hd₂ hl hu hl₁ hu₁ hl₂ hu₂ huo]

end

end WangBoxBudget

end SourceDSSpectrum
