import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part065
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part063
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part064

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set AddCircle
open HinzVaughan HinzDivisorMoment HinzMitsuiFiniteAngle HinzMitsuiModes HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiUnweightedSector HinzFejerArcTaper
open scoped Classical BigOperators
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

theorem filtered_union_mass_le {ι : Type*} (S : Finset ι) (p q : ι→Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred (fun i => p i ∨ q i)] (w : ι→ℝ) (hw : ∀ i∈S,0≤w i) :
    (∑ i∈S with p i ∨ q i,w i)≤
      (∑ i∈S with p i,w i)+(∑ i∈S with q i,w i) := by
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq,hw i hi]

theorem actual_taper_boundary_mass {r s Y X l u η : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hYX : Y≤X) (hl : 0≤l) (hlu : l≤u) (hu : u≤1) (hη : 0≤η)
    {w : Ideal GI→ℂ} (hw : ∀ J,‖w J‖≤1) :
    (∑ J∈primeAnnulus Y X with canonicalAngle ht hn hr J∈
        Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u, ‖(Real.log (normI J):ℂ)*w J‖) ≤
      (2*idealDensity r s*(X-Y)*η+136*Real.sqrt X)*Real.log X := by
  let a := min u (l+η)
  let b := max l (u-η)
  have ha₁ : l≤a := le_min hlu (by linarith)
  have ha₂ : a≤1 := (min_le_left _ _).trans hu
  have hb₁ : 0≤b := hl.trans (le_max_left _ _)
  have hb₂ : b≤u := max_le hlu (by linarith)
  have h1 := prime_arc_log_mass ht hn hr hY hYX hl ha₁ ha₂ hw
  have h2 := prime_arc_log_mass ht hn hr hY hYX hb₁ hb₂ hu hw
  have hD : 0≤ idealDensity r s := by
    unfold idealDensity
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have hR : 0≤ idealDensity r s*(X-Y) := mul_nonneg hD (sub_nonneg.mpr hYX)
  have h1' : a-l≤η := by unfold a; linarith [min_le_right u (l+η)]
  have h2' : u-b≤η := by unfold b; linarith [le_max_right l (u-η)]
  have hnX := Real.log_nonneg (hY.trans hYX)
  have he := filtered_union_mass_le (primeAnnulus Y X)
    (fun J=>canonicalAngle ht hn hr J∈Ico l a) (fun J=>canonicalAngle ht hn hr J∈Ico b u)
    (fun J=>‖(Real.log (normI J):ℂ)*w J‖) (fun _ _=>norm_nonneg _)
  have htB := add_le_add h1 h2
  have htA := he.trans htB
  have heL : ((primeAnnulus Y X).filter (fun J =>
      canonicalAngle ht hn hr J∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u)) =
    ((primeAnnulus Y X).filter (fun J =>
      canonicalAngle ht hn hr J∈Ico l a ∨ canonicalAngle ht hn hr J∈Ico b u)) := by
    apply Finset.filter_congr
    intro J _
    rfl
  rw [heL]
  apply htA.trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hnX
  have hK := mul_le_mul_of_nonneg_left (add_le_add h1' h2') hR
  linarith only [hK]

theorem actual_annular_sharp_char_bound {r s D : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ Y X : ℝ, 1≤Y → 1≤Real.log Y → Y≤X →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ l u : ℝ, 0≤l → l≤u → u≤1 →
      ∀ η δ : ℝ, 0<η → 0<δ →
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        sharpTest l u t (canonicalAngle ht hn hr J)‖ ≤
      (N:ℝ)*(C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η t/4)*δ+8/((N:ℝ)*δ^2))+
        (2*idealDensity r s*(X-Y)*η+136*Real.sqrt X)*Real.log X := by
  obtain ⟨k,C,hk,hC,hmode⟩ := annular_actual_finite_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro Y X hY hLY hYX Q _ hQ hmod ψ hψ t ht0 ht1 hperiod N hN hND l u hl hlu hu η δ hη hδ
  let w := twistedIdeal ht hn hr ψ t
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  have hw := HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)
  have hx1 : 1≤X := hY.trans hYX
  have hE : 0≤E := by
    unfold E
    exact mul_nonneg hC.le (mul_nonneg (mul_nonneg (zero_le_one.trans hx1) (Real.log_nonneg hx1))
      (Real.exp_pos _).le)
  have hM := prime_arc_log_mass ht hn hr hY hYX (l:=0) (u:=1) le_rfl zero_le_one le_rfl hw
  have he : ((primeAnnulus Y X).filter (fun J=>canonicalAngle ht hn hr J∈Ico 0 1))=primeAnnulus Y X :=
    Finset.filter_eq_self.mpr (fun J hJ=>primeAnnulus_angle ht hn hr (zero_le_one.trans hY) hYX hJ)
  rw [he,sub_zero,mul_one] at hM
  have hB := actual_taper_boundary_mass (l:=l) (u:=u) (η:=η) ht hn hr hY hYX hl hlu hu hη.le hw
  apply angular_sharp_sum (N:=N) (δ:=δ) _ _ _ hN hl hu hη hδ hE
    (fun J hJ => primeAnnulus_angle ht hn hr (zero_le_one.trans hY) hYX hJ) hM ?_ hB
  intro m hm
  have hm' : (|m|:ℤ)≤(N:ℤ)-1 := by omega
  have hmR : |(m:ℝ)|≤(N:ℝ)-1 := by exact_mod_cast hm'
  have htn : |t+(m:ℝ)|≤(Real.log Y)^D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg ht0]
    linarith
  exact hmode Y X hY hLY hYX Q hQ hmod ψ hψ t hperiod m htn

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set

noncomputable def unitClip (s : ℝ) : ℝ := max 0 (min 1 s)

theorem unitClip_lower (s : ℝ) : 0≤unitClip s := le_max_left _ _
theorem unitClip_upper (s : ℝ) : unitClip s≤1 := max_le zero_le_one (min_le_left _ _)
theorem unitClip_mono : Monotone unitClip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem unitClip_le_iff {x a : ℝ} (hx : x∈Ico 0 1) :
    unitClip a≤x ↔ a≤x := by
  constructor
  · intro h
    by_contra! hn
    have he := lt_min hx.2 hn
    exact not_lt_of_ge ((le_max_right 0 (min 1 a)).trans h) he
  · intro h
    exact max_le hx.1 ((min_le_right _ _).trans h)

theorem lt_unitClip_iff {x a : ℝ} (hx : x∈Ico 0 1) :
    x<unitClip a ↔ x<a := by
  constructor
  · intro h
    exact lt_of_lt_of_le (lt_of_not_ge (fun h' => not_lt_of_ge (max_le hx.1 h') h))
      (min_le_right _ _)
  · intro h
    exact (lt_min hx.2 h).trans_le (le_max_right _ _)

theorem unitClip_width {a b : ℝ} (h : a≤b) : unitClip b-unitClip a≤b-a := by
  have hm := abs_min_sub_min_le_max (1:ℝ) b 1 a
  simp only [sub_self,abs_zero,max_eq_right (a:=(0:ℝ)) (abs_nonneg _)] at hm
  have hM := abs_max_sub_max_le_max (0:ℝ) (min 1 b) 0 (min 1 a)
  simp only [sub_self,abs_zero,max_eq_right (a:=(0:ℝ)) (abs_nonneg _)] at hM
  unfold unitClip
  exact (le_abs_self _).trans ((hM.trans hm).trans_eq (abs_of_nonneg (sub_nonneg.mpr h)))

 


theorem clipped_box_edge {θ L₁ L₂ U₂ U₁ L U η : ℝ}
    (hθ : θ∈Ico 0 1) (hL : L₁≤L) (hL' : L≤L₂) (hU : U₂≤U) (hU' : U≤U₁)
    (hη : 0<η) :
    (θ∈Ico (unitClip L₂) (unitClip U₂) → θ∈Icc L U) ∧
    (θ∈Icc L U → θ∉Ico (unitClip L₂) (unitClip U₂) →
      θ∈Ico (unitClip L₁) (unitClip L₂) ∪ Ico (unitClip U₂) (unitClip (U₁+η))) := by
  constructor
  · rintro ⟨hla,hua⟩
    exact ⟨hL'.trans ((unitClip_le_iff hθ).mp hla),((lt_unitClip_iff hθ).mp hua).le.trans hU⟩
  · rintro ⟨hxl,hxu⟩ hnot
    by_cases he : θ<L₂
    · exact Or.inl ⟨(unitClip_le_iff hθ).mpr (hL.trans hxl),(lt_unitClip_iff hθ).mpr he⟩
    · have hxu' : U₂≤θ := le_of_not_gt (fun h =>
        hnot ⟨(unitClip_le_iff hθ).mpr (le_of_not_gt he),(lt_unitClip_iff hθ).mpr h⟩)
      exact Or.inr ⟨(unitClip_le_iff hθ).mpr hxu',(lt_unitClip_iff hθ).mpr (by linarith)⟩

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzMitsuiFiniteAngle HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

noncomputable def shellTest (r W H n θ t : ℝ) (j : ℤ) : ℂ :=
  if θ+(j:ℝ)∈shellAngle r W H n then wave (-t) θ else 0

theorem actual_shell_point_bound {r W H Y X n θ t η : ℝ}
    (hr : 1<r) (hY : 0<Y) (hYn : Y≤n) (hnX : n≤X) (hθ : θ∈Ico 0 1) (hη : 0<η) (j : ℤ) :
    let l := unitClip (lowerAngle r H X-(j:ℝ))
    let u := unitClip (upperAngle r W X-(j:ℝ))
    let a := unitClip (lowerAngle r H Y-(j:ℝ))
    let b := unitClip (upperAngle r W Y-(j:ℝ)+η)
    ‖shellTest r W H n θ t j-sharpTest l u t θ‖≤
      if θ∈Ico a l ∪ Ico u b then (1:ℝ) else 0 := by
  let L₁ := lowerAngle r H Y-(j:ℝ)
  let L₂ := lowerAngle r H X-(j:ℝ)
  let U₂ := upperAngle r W X-(j:ℝ)
  let U₁ := upperAngle r W Y-(j:ℝ)
  let L := lowerAngle r H n-(j:ℝ)
  let U := upperAngle r W n-(j:ℝ)
  have hp : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hnon (a b : ℝ) (ha : 0<a) (hab : a≤b) :
      0≤Real.log (b/a)/(2*Real.log (r^2)) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hab))) (by positivity)
  have hn : 0<n := hY.trans_le hYn
  have hX : 0<X := hn.trans_le hnX
  have hL : L₁≤L := by
    have h := shell_lower_diff (r:=r) (H:=H) hY hn
    unfold L₁ L
    linarith [hnon _ _ hY hYn]
  have hL' : L≤L₂ := by
    have h := shell_lower_diff (r:=r) (H:=H) hn hX
    unfold L L₂
    linarith [hnon _ _ hn hnX]
  have hU : U₂≤U := by
    have h := shell_upper_diff (r:=r) (W:=W) hn hX
    unfold U₂ U
    linarith [hnon _ _ hn hnX]
  have hU' : U≤U₁ := by
    have h := shell_upper_diff (r:=r) (W:=W) hY hn
    unfold U U₁
    linarith [hnon _ _ hY hYn]
  have hh := clipped_box_edge hθ hL hL' hU hU' hη
  have he : θ+(j:ℝ)∈shellAngle r W H n ↔ θ∈Icc L U := by
    unfold shellAngle L U
    constructor <;> intro hg <;> constructor <;> linarith only [hg.1,hg.2]
  change ‖shellTest r W H n θ t j-sharpTest (unitClip L₂) (unitClip U₂) t θ‖≤
    if θ∈Ico (unitClip L₁) (unitClip L₂) ∪ Ico (unitClip U₂) (unitClip (U₁+η)) then 1 else 0
  rw [shellTest,sharpTest]
  simp_rw [he]
  by_cases h : θ∈Ico (unitClip L₂) (unitClip U₂)
  · simp only [if_pos h,if_pos (hh.1 h),sub_self,norm_zero]
    split_ifs <;> norm_num
  · by_cases h' : θ∈Icc L U
    · rw [if_pos h',if_neg h,if_pos (hh.2 h' h),sub_zero,wave_norm]
    · simp only [if_neg h,if_neg h',sub_self,norm_zero]
      split_ifs <;> norm_num

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted HinzMitsuiFiniteAngle
open scoped Classical BigOperators

theorem common_lifts_rearrange {A : Type*} [AddCommMonoid A]
    {r s W H Y X : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0<Y) (hYX : Y≤X) (f : Ideal GI→ℤ→A) :
    (∑ J∈primeAnnulus Y X, ∑ j∈liftIndices (canonicalAngle ht hn hr J)
      (lowerAngle r H (normI J)) (upperAngle r W (normI J)), f J j) =
    ∑ j∈commonLifts r W H Y, ∑ J∈primeAnnulus Y X,
      if canonicalAngle ht hn hr J+(j:ℝ)∈shellAngle r W H (normI J) then f J j else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J hJ
  let L := liftIndices (canonicalAngle ht hn hr J)
    (lowerAngle r H (normI J)) (upperAngle r W (normI J))
  have hj := (mem_primeAnnulus hY.le hYX).mp hJ
  have hsub : L⊆commonLifts r W H Y :=
    lift_subset_common hr hY hj.2.2.1.le (primeAnnulus_angle ht hn hr hY.le hYX hJ)
  have he : L=(commonLifts r W H Y).filter (fun j : ℤ=>
      canonicalAngle ht hn hr J+(j:ℝ)∈shellAngle r W H (normI J)) := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun h=>⟨hsub h,mem_liftIndices.mp h⟩,fun h=>mem_liftIndices.mpr h.2⟩
  change (∑ j∈L,f J j) = _
  rw [he,Finset.sum_filter]

theorem lifted_character_shell_rearrange {r s W H Y X t : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hY : 0<Y) (hYX : Y≤X)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1) :
    (∑ J∈primeAnnulus Y X, ∑ j∈liftIndices (canonicalAngle ht hn hr J)
      (lowerAngle r H (normI J)) (upperAngle r W (normI J)),
        (Real.log (normI J):ℂ)*ψ (Ideal.Quotient.mk Q (liftAt ht hn hr J j))) =
    ∑ j∈commonLifts r W H Y,wave (-t) (j:ℝ) *
      (∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j) := by
  rw [common_lifts_rearrange ht hn hr hY hYX]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  have hj := ((mem_primeAnnulus hY.le hYX).mp hJ).1
  unfold shellTest
  by_cases h : canonicalAngle ht hn hr J+(j:ℝ)∈shellAngle r W H (normI J)
  · rw [if_pos h,if_pos h,liftAt,dite_eq_left hj,lift_character ht hn hr ψ hp J hj j,
      canonicalAngle,dite_eq_left hj]
    ring
  · simp [h]

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiAngle HinzMitsuiModes
  HinzMitsuiUnweightedSector
open scoped Classical BigOperators

noncomputable def liftMultiplicity {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (W H : ℝ) (J : Ideal GI) : ℕ :=
  if hJ : J≠⊥ then
    (liftIndices (rawAngle r s (canonicalGenerator ht hn hr J hJ))
      (lowerAngle r H (normI J)) (upperAngle r W (normI J))).card
  else 0

theorem low_norm_lift_mass {r s W H Y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (hY : 1≤Y) (hYX : Y≤W*H) :
    (∑ J∈bounded Y,(liftMultiplicity ht hn hr W H J:ℝ)*Real.log (normI J)) ≤
      (idealDensity r s*Y+17*Real.sqrt Y)*
        ((1+Real.log (W*H)/Real.log (r^2))*Real.log Y) := by
  let M := (1+Real.log (W*H)/Real.log (r^2))*Real.log Y
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hXY : 1≤W*H := hY.trans hYX
  have hM : 0≤M := mul_nonneg (add_nonneg zero_le_one
    (div_nonneg (Real.log_nonneg hXY) hP.le)) (Real.log_nonneg hY)
  have hc := (abs_le.mp (sector_prefix_count ht hn hr hY (show (0:ℝ)≤1 by norm_num) le_rfl)).2
  rw [sector_one ht hn hr (zero_le_one.trans hY),mul_one] at hc
  have hC : ((bounded Y).card:ℝ) ≤ idealDensity r s*Y+17*Real.sqrt Y := by linarith only [hc]
  have hRow (J : Ideal GI) (hJ : J∈bounded Y) :
      (liftMultiplicity ht hn hr W H J:ℝ)*Real.log (normI J)≤M := by
    obtain ⟨hJ0,hJY⟩ := (mem_bounded (zero_le_one.trans hY)).mp hJ
    have hJn := normI_ge_one hJ0
    have hJn0 := zero_lt_one.trans_le hJn
    have hcard := box_lifts_card (θ:=rawAngle r s (canonicalGenerator ht hn hr J hJ0))
      hr hW hH hJn0 (hJY.trans hYX)
    have hL : Real.log (W*H/normI J)≤Real.log (W*H) :=
      Real.log_le_log (div_pos (mul_pos hW hH) hJn0)
        ((div_le_iff₀ hJn0).mpr (le_mul_of_one_le_right (mul_pos hW hH).le hJn))
    have hB : (liftMultiplicity ht hn hr W H J:ℝ)≤1+Real.log (W*H)/Real.log (r^2) := by
      rw [liftMultiplicity,dite_eq_left hJ0]
      exact hcard.trans (add_le_add_right (div_le_div_of_nonneg_right hL hP.le) _)
    exact mul_le_mul hB (Real.log_le_log hJn0 hJY) (Real.log_nonneg hJn) (by positivity [Real.log_nonneg hXY])
  calc
    _ ≤ ∑ _J∈bounded Y,M := Finset.sum_le_sum hRow
    _ = ((bounded Y).card:ℝ)*M := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hM

end GoldbachDot.HinzPerronBoxCoordinates

end
