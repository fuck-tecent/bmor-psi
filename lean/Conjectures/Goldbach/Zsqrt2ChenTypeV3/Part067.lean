import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part066

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy
  HinzMitsuiAngle HinzMitsuiModes HinzScalarPrimeInputs HinzMitsuiUnweightedSector
open scoped Classical BigOperators

noncomputable def idealLiftCharSum {r s : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (W H : ℝ)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) : ℂ :=
  ∑ j∈liftIndices (canonicalAngle ht hn hr J)
    (lowerAngle r H (normI J)) (upperAngle r W (normI J)),
    (Real.log (normI J):ℂ)*ψ (Ideal.Quotient.mk Q (liftAt ht hn hr J j))

theorem literal_primeSum_split {r s W H Y : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (z : ℝ×ℝ) (hW' : 0<clipWidth W z.1) (hH' : 0<clipWidth H z.2)
    (hY : 0≤Y) (hYX : Y≤clippedArea W H z) {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) :
    primeSum ht hn hW hH Q ψ z =
      (∑ J∈primesLE Y,idealLiftCharSum ht hn hr (clipWidth W z.1) (clipWidth H z.2) ψ J) +
      ∑ J∈primeAnnulus Y (clippedArea W H z),
        idealLiftCharSum ht hn hr (clipWidth W z.1) (clipWidth H z.2) ψ J := by
  rw [sharp_primeSum_reindex ht hn hr hW hH z hW' hH' Q ψ,clippedLiftPairs,Finset.sum_sigma]
  change (∑ J∈primesLE (clippedArea W H z),idealLiftCharSum ht hn hr _ _ ψ J)=_
  unfold primeAnnulus
  rw [Finset.sum_sdiff_eq_sub (primesLE_mono hY hYX)]
  abel

theorem low_primeLift_sum_bound {r s W H Y : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
    (hY : 1≤Y) (hYX : Y≤W*H) {Q : Ideal GI} [Finite (GI⧸Q)] (ψ : MulChar (GI ⧸ Q) ℂ) :
    ‖∑ J∈primesLE Y,idealLiftCharSum ht hn hr W H ψ J‖ ≤
      (idealDensity r s*Y+17*Real.sqrt Y)*
        ((1+Real.log (W*H)/Real.log (r^2))*Real.log Y) := by
  have hY0 := zero_le_one.trans hY
  have hB : primesLE Y⊆bounded Y := Finset.filter_subset _ _
  have h0 (J : Ideal GI) (hJ : J∈bounded Y) := ((mem_bounded hY0).mp hJ).1
  have hl (J : Ideal GI) (hJ : J∈bounded Y) : 0≤Real.log (normI J) :=
    Real.log_nonneg (normI_ge_one (h0 J hJ))
  calc
    _ ≤ ∑ J∈primesLE Y,‖idealLiftCharSum ht hn hr W H ψ J‖ := norm_sum_le _ _
    _ ≤ ∑ J∈primesLE Y,(liftMultiplicity ht hn hr W H J:ℝ)*Real.log (normI J) := by
      apply Finset.sum_le_sum
      intro J hJp
      have hJ := hB hJp
      rw [idealLiftCharSum,liftMultiplicity,dite_eq_left (h0 J hJ),canonicalAngle,dite_eq_left (h0 J hJ)]
      let T := liftIndices (rawAngle r s (canonicalGenerator ht hn hr J (h0 J hJ)))
        (lowerAngle r H (normI J)) (upperAngle r W (normI J))
      change ‖∑ j∈T,(Real.log (normI J):ℂ)*ψ (Ideal.Quotient.mk Q (liftAt ht hn hr J j))‖ ≤
        (T.card:ℝ)*Real.log (normI J)
      calc
        _ ≤ ∑ j∈T,‖(Real.log (normI J):ℂ)*ψ (Ideal.Quotient.mk Q (liftAt ht hn hr J j))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _j∈T,Real.log (normI J) := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul,Complex.norm_of_nonneg (hl J hJ)]
          exact mul_le_of_le_one_right (hl J hJ) (HinzMitsuiFiniteAngle.mulChar_norm_le ψ _)
        _ = _ := by simp [nsmul_eq_mul]
    _ ≤ ∑ J∈bounded Y,(liftMultiplicity ht hn hr W H J:ℝ)*Real.log (normI J) :=
      Finset.sum_le_sum_of_subset_of_nonneg hB (fun J hJ _=>mul_nonneg (Nat.cast_nonneg _) (hl J hJ))
    _ ≤ _ := low_norm_lift_mass ht hn hr hW hH hY hYX

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector HinzScalarPrimeInputs
open scoped Classical BigOperators

theorem primeSum_empty_small_area {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ) {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hX : clippedArea W H z<1) :
    primeSum ht hn hW hH Q ψ z=0 := by
  have he : cutoffPoints ht hn 0 0 hW hH z.1 z.2=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hp := ((mem_cutoff_clipped ht hn hW hH z a).mp ha).1.1
    have ha0 : a≠0 := by intro hh; rw [hh] at hp; simp [σ] at hp
    have h1 := normI_ge_one (prin_ne ha0)
    exact (not_le_of_gt hX) (h1.trans (cutoff_principal_norm_le ht hn hW hH z ha))
  simp [primeSum,he]

theorem primeSum_small_clipped_bound {r s W H L : ℝ} (ht : r+s=2) (hn : r*s= -1)
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ) {Q : Ideal GI} [Finite (GI⧸Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) (hL : 1≤L) (hlog : Real.log (clippedArea W H z)≤L) :
    ‖primeSum ht hn hW hH Q ψ z‖≤
      (idealDensity r s+17)*(1+(Real.log (r^2))⁻¹)*clippedArea W H z*L^2 := by
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let X := clippedArea W H z
  have h₀ : 0≤U := le_max_left _ _
  have h₁ : 0≤V := le_max_left _ _
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hD : 0≤ idealDensity r s := by unfold idealDensity; exact div_nonneg hP.le (by linarith)
  have hX0 : 0≤X := mul_nonneg h₀ h₁
  by_cases h : X<1
  · rw [primeSum_empty_small_area ht hn hW hH z ψ h,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hX0) (sq_nonneg _)
  · have hX : 1≤X := le_of_not_gt h
    have hU : 0<U := pos_of_mul_pos_left (show 0<U*V from zero_lt_one.trans_le hX) h₁
    have hV : 0<V := pos_of_mul_pos_right (show 0<U*V from zero_lt_one.trans_le hX) h₀
    have hh := literal_primeSum_split ht hn hr hW hH z hU hV hX0 le_rfl ψ
    change primeSum ht hn hW hH Q ψ z =
      (∑ J∈primesLE X,idealLiftCharSum ht hn hr U V ψ J)+
      ∑ J∈primeAnnulus X X,idealLiftCharSum ht hn hr U V ψ J at hh
    simp only [primeAnnulus,Finset.sdiff_self,Finset.sum_empty,add_zero] at hh
    rw [hh]
    have he : U*V=X := rfl
    have hl := low_primeLift_sum_bound ht hn hr hU hV hX he.symm.le ψ
    rw [he] at hl
    refine hl.trans ?_
    have hQ : 0≤Real.log X := Real.log_nonneg hX
    have hR : Real.sqrt X≤X := Real.sqrt_le_iff.mpr ⟨hX0,by nlinarith [mul_nonneg (sub_nonneg.mpr hX) hX0]⟩
    have hI : 0≤(Real.log (r^2))⁻¹ := inv_nonneg.mpr hP.le
    have hFirst : idealDensity r s*X+17*Real.sqrt X≤(idealDensity r s+17)*X := by linarith
    have hSecond : 1+Real.log X/Real.log (r^2)≤(1+(Real.log (r^2))⁻¹)*L := by
      have h := mul_le_mul_of_nonneg_right hlog hI
      rw [div_eq_mul_inv]
      linarith only [h,hL]
    calc
      _ ≤ ((idealDensity r s+17)*X)*(((1+(Real.log (r^2))⁻¹)*L)*L) := by gcongr
      _ = _ := by ring

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

theorem shell_reference_error {r s W H Y X t η : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hYX : Y≤X) (hη : 0<η)
    {w : Ideal GI→ℂ} (hw : ∀ J,‖w J‖≤1) (j : ℤ) :
    let l := unitClip (lowerAngle r H X-(j:ℝ))
    let u := unitClip (upperAngle r W X-(j:ℝ))
    let wt (J : Ideal GI) := (Real.log (normI J):ℂ)*w J
    ‖(∑ J∈primeAnnulus Y X,wt J*shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j) -
      (∑ J∈primeAnnulus Y X,wt J*sharpTest l u t (canonicalAngle ht hn hr J))‖ ≤
      (idealDensity r s*(X-Y)*(Real.log (X/Y)/Real.log (r^2)+η)+136*Real.sqrt X)*Real.log X := by
  dsimp only
  let l := unitClip (lowerAngle r H X-(j:ℝ))
  let u := unitClip (upperAngle r W X-(j:ℝ))
  let a := unitClip (lowerAngle r H Y-(j:ℝ))
  let b := unitClip (upperAngle r W Y-(j:ℝ)+η)
  let wt (J : Ideal GI) := (Real.log (normI J):ℂ)*w J
  let θ := canonicalAngle ht hn hr
  let E := Real.log (X/Y)/(2*Real.log (r^2))
  let S := primeAnnulus Y X
  have hy : 0<Y := zero_lt_one.trans_le hY
  have hx := hy.trans_le hYX
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hE : 0≤E := by
    unfold E
    exact div_nonneg (Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hYX))) (by positivity)
  have h₁ := shell_lower_diff (r:=r) (H:=H) hy hx
  have h₂ := shell_upper_diff (r:=r) (W:=W) hy hx
  have hal : a≤l := unitClip_mono (by linarith)
  have hub : u≤b := unitClip_mono (by linarith)
  have ha' : l-a≤E := by
    have h := unitClip_width (a:=lowerAngle r H Y-(j:ℝ)) (b:=lowerAngle r H X-(j:ℝ)) (by linarith)
    unfold l a E
    linarith only [h,h₁]
  have hb' : b-u≤E+η := by
    have h := unitClip_width (a:=upperAngle r W X-(j:ℝ)) (b:=upperAngle r W Y-(j:ℝ)+η) (by linarith)
    unfold b u E
    linarith only [h,h₂]
  have hDiff (J : Ideal GI) (hJ : J∈S) :
    ‖wt J*(shellTest r W H (normI J) (θ J) t j-sharpTest l u t (θ J))‖ ≤
      if θ J∈Ico a l ∪ Ico u b then ‖wt J‖ else 0 := by
    have hj := (mem_primeAnnulus hy.le hYX).mp hJ
    have hθ := primeAnnulus_angle ht hn hr hy.le hYX hJ
    have h := actual_shell_point_bound (W:=W) (H:=H) hr hy hj.2.2.1.le hj.2.2.2 hθ hη (t:=t) j
    change ‖shellTest r W H (normI J) (θ J) t j-sharpTest l u t (θ J)‖ ≤
      if θ J∈Ico a l ∪ Ico u b then 1 else 0 at h
    rw [norm_mul]
    split_ifs at h ⊢ with hj'
    · exact mul_le_of_le_one_right (norm_nonneg _) h
    · exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h
  have hU := filtered_union_mass_le S (fun J=>θ J∈Ico a l) (fun J=>θ J∈Ico u b)
    (fun J=>‖wt J‖) (fun _ _=>norm_nonneg _)
  have hB₁ := prime_arc_log_mass (l:=a) (u:=l) ht hn hr hY hYX (unitClip_lower _) hal (unitClip_upper _) hw
  have hB₂ := prime_arc_log_mass (l:=u) (u:=b) ht hn hr hY hYX (unitClip_lower _) hub (unitClip_upper _) hw
  have hB := add_le_add hB₁ hB₂
  have hDen : 0≤ idealDensity r s := by unfold idealDensity; exact div_nonneg hP.le (by linarith)
  have hXlog := Real.log_nonneg (hY.trans hYX)
  have hMass := mul_le_mul_of_nonneg_left (add_le_add ha' hb') (mul_nonneg hDen (sub_nonneg.mpr hYX))
  change ‖(∑ J∈S,wt J*shellTest r W H (normI J) (θ J) t j)-
    (∑ J∈S,wt J*sharpTest l u t (θ J))‖≤_
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hDiff).trans ?_)
  rw [←Finset.sum_filter]
  have hU' : (∑ J∈S with θ J∈Ico a l ∪ Ico u b,‖wt J‖) ≤
      (∑ J∈S with θ J∈Ico a l,‖wt J‖)+(∑ J∈S with θ J∈Ico u b,‖wt J‖) := by
    convert hU using 2
    exact Finset.filter_congr (fun _ _=>Iff.rfl)
  refine hU'.trans (hB.trans ?_)
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ hXlog
  have he : E+E=Real.log (X/Y)/Real.log (r^2) := by unfold E; ring
  linarith only [hMass,show idealDensity r s*(X-Y)*(E+(E+η))=
    idealDensity r s*(X-Y)*(Real.log (X/Y)/Real.log (r^2)+η) by rw [←add_assoc,he]]

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

noncomputable def normMesh (Y X : ℝ) (N j : ℕ) : ℝ := Y+(X-Y)*j/(N:ℝ)

theorem normMesh_zero (Y X : ℝ) (N : ℕ) : normMesh Y X N 0=Y := by simp [normMesh]

theorem normMesh_last (Y X : ℝ) {N : ℕ} (hN : 0<N) : normMesh Y X N N=X := by
  unfold normMesh
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']
  ring

theorem normMesh_mono {Y X : ℝ} (hYX : Y≤X) (N : ℕ) : Monotone (normMesh Y X N) := by
  intro j k hjk
  unfold normMesh
  exact add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) (sub_nonneg.mpr hYX)) (Nat.cast_nonneg N)) _

theorem size_normMesh_bin (Y X : ℝ) (N j : ℕ) :
    normMesh Y X N (j+1)-normMesh Y X N j=(X-Y)/(N:ℝ) := by
  unfold normMesh
  push_cast
  ring

theorem normMesh_bin_log {Y X Z : ℝ} (hY : 0<Y) (hYX : Y≤X) {N : ℕ} (hN : 0<N)
    (j : ℕ) (hz : (X-Y)/(N:ℝ) ≤ Y*Z) :
    Real.log (normMesh Y X N (j+1)/normMesh Y X N j)≤Z := by
  have hN0 : 0<(N:ℝ) := by positivity
  have hstep : 0≤(X-Y)/(N:ℝ) := div_nonneg (sub_nonneg.mpr hYX) hN0.le
  have hZ : 0≤Z := nonneg_of_mul_nonneg_right (hstep.trans hz) hY
  have hM := normMesh_mono hYX N
  have hYj : Y≤normMesh Y X N j := (normMesh_zero Y X N).symm.le.trans (hM (Nat.zero_le _))
  have hYj' : 0<normMesh Y X N j := hY.trans_le hYj
  have hj : 0<normMesh Y X N (j+1) := hYj'.trans_le (hM (Nat.le_succ _))
  have h := Real.log_le_sub_one_of_pos (div_pos hj hYj')
  have hd : normMesh Y X N (j+1)/normMesh Y X N j≤Z+1 := by
    apply (div_le_iff₀ hYj').mpr
    have h' := (size_normMesh_bin Y X N j).trans_le
      (hz.trans (mul_le_mul_of_nonneg_right hYj hZ))
    nlinarith only [h']
  linarith only [h,hd]

theorem radial_partition_sum {A : Type*} [AddCommGroup A] {Y X : ℝ} (hY : 0≤Y) (hYX : Y≤X)
    {N : ℕ} (hN : 0<N) (f : Ideal GI→A) :
    (∑ j∈Finset.range N, ∑ J∈primeAnnulus (normMesh Y X N j) (normMesh Y X N (j+1)),f J) =
      ∑ J∈primeAnnulus Y X,f J := by
  let F (j : ℕ) := ∑ J∈primesLE (normMesh Y X N j),f J
  have he (j : ℕ) : (∑ J∈primeAnnulus (normMesh Y X N j) (normMesh Y X N (j+1)),f J) =
      F (j+1)-F j := by
    have hM := normMesh_mono hYX N
    have hM' : 0≤normMesh Y X N j := hY.trans
      ((normMesh_zero Y X N).symm.le.trans (hM (Nat.zero_le _)))
    exact Finset.sum_sdiff_eq_sub (primesLE_mono hM' (hM (Nat.le_succ _)))
  have ht (n : ℕ) : (∑ j∈Finset.range n,(F (j+1)-F j))=F n-F 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; abel
  simp_rw [he]
  rw [ht]
  unfold F
  rw [normMesh_zero,normMesh_last Y X hN,primeAnnulus,
    Finset.sum_sdiff_eq_sub (primesLE_mono hY hYX)]

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem sum_normMesh_bins {Y X : ℝ} {N : ℕ} (hN : 0<N) :
    (∑ j∈Finset.range N,(normMesh Y X N (j+1)-normMesh Y X N j))=X-Y := by
  simp_rw [size_normMesh_bin]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast hN.ne']



theorem radial_partition_bound {Y X A B : ℝ} (hY : 0≤Y) (hYX : Y≤X) {N : ℕ}
    (hN : 0<N) (f : Ideal GI→ℂ)
    (hbin : ∀ j∈Finset.range N,
      ‖∑ J∈primeAnnulus (normMesh Y X N j) (normMesh Y X N (j+1)),f J‖ ≤
        A+B*(normMesh Y X N (j+1)-normMesh Y X N j)) :
    ‖∑ J∈primeAnnulus Y X,f J‖≤(N:ℝ)*A+B*(X-Y) := by
  rw [←radial_partition_sum hY hYX hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hbin).trans_eq ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_normMesh_bins hN,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open HinzFejerArcTaper

noncomputable def boxStepCount (P : ℝ) := ⌈P^2⌉₊
noncomputable def boxModeCount (P : ℝ) := ⌈P^8⌉₊

theorem ceil_power_bounds {P : ℝ} (hP : 1≤P) (n : ℕ) :
    P^n≤(⌈P^n⌉₊:ℝ) ∧ (⌈P^n⌉₊:ℝ)≤2*P^n := by
  have h := Nat.le_ceil (P^n)
  have hp : 1≤P^n := one_le_pow₀ hP
  have hl := Nat.ceil_lt_add_one (show 0≤P^n by linarith)
  exact ⟨h,by linarith⟩

theorem boxStepCount_pos {P : ℝ} (hP : 1≤P) : 0<boxStepCount P := by
  have hh := (ceil_power_bounds hP 2).1
  have hh' : (0:ℝ)<P^2 := by positivity
  exact Nat.cast_pos.mp (hh'.trans_le hh)

theorem boxModeCount_pos {P : ℝ} (hP : 1≤P) : 0<boxModeCount P := by
  have hh := (ceil_power_bounds hP 8).1
  have hh' : (0:ℝ)<P^8 := by positivity
  exact Nat.cast_pos.mp (hh'.trans_le hh)

theorem box_steps_control {P X : ℝ} (hP : 1≤P) (hX : 0≤X) :
    (X-X/P)/(boxStepCount P:ℝ)≤(X/P)*(1/P) := by
  have hP0 : 0<P := by linarith
  have hM : 0<(boxStepCount P:ℝ) := Nat.cast_pos.mpr (boxStepCount_pos hP)
  have h : P^2≤(boxStepCount P:ℝ) := (ceil_power_bounds hP 2).1
  calc
    _ ≤ X/(boxStepCount P:ℝ) := div_le_div_of_nonneg_right
      (sub_le_self _ (div_nonneg hX hP0.le)) hM.le
    _ ≤ X/P^2 := div_le_div_of_nonneg_left hX (by positivity) h
    _ = _ := by ring

theorem box_taper_control {P t : ℝ} (hP : 1≤P) (ht0 : 0≤t) (ht1 : t≤1) :
    (taperRate (1/P) t/4)*(1/P^3)+8/((boxModeCount P:ℝ)*(1/P^3)^2) ≤ 12/P^2 := by
  have hP0 : 0<P := by linarith
  have hP3 : 0<P^3 := by positivity
  have hδ : 0<(1/P^3)^2 := by positivity
  have hN : P^8≤(boxModeCount P:ℝ) := (ceil_power_bounds hP 8).1
  have hTail : 8/((boxModeCount P:ℝ)*(1/P^3)^2)≤8/P^2 := by
    have h := mul_le_mul_of_nonneg_right hN hδ.le
    have he : P^8*(1/P^3)^2=P^2 := by field_simp [hP0.ne']
    rw [he] at h
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h
  have hRate : taperRate (1/P) t≤16*P := by
    unfold taperRate
    rw [one_div_one_div,abs_of_nonneg ht0]
    have hπ := Real.pi_lt_four
    have h := mul_le_mul_of_nonneg_left ht1 (by positivity : 0≤2*Real.pi)
    nlinarith only [hπ,h,hP]
  have hT : (taperRate (1/P) t/4)*(1/P^3)≤4/P^2 := by
    calc
      _ ≤ (16*P/4)*(1/P^3) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hRate (by norm_num)) (by positivity)
      _ = _ := by field_simp [hP0.ne']; norm_num
  exact (add_le_add hT hTail).trans_eq (by ring)

end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Filter Asymptotics
open scoped Topology

theorem parent_logs_eventually (p : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2≤1+Real.log x ∧
      2*(p:ℝ)*Real.log (1+Real.log x)≤(1+Real.log x)/4 := by
  have hL : Tendsto (fun x:ℝ=>1+Real.log x) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
  have he : ∀ᶠ L : ℝ in atTop, 2≤L ∧ 2*(p:ℝ)*Real.log L≤L/4 := by
    filter_upwards [eventually_ge_atTop (max 2 (256*(p:ℝ)^2)), eventually_ge_atTop (0:ℝ)] with L hL2 hL0
    have hLog : Real.log L≤2*Real.sqrt L := by
      have h := Real.log_le_rpow_div hL0 (by norm_num : (0:ℝ)<1/2)
      rw [←Real.sqrt_eq_rpow] at h
      linarith
    have h2 := (le_max_left _ _).trans hL2
    have hSL : 16*(p:ℝ)≤Real.sqrt L := by
      apply (Real.le_sqrt (by positivity) hL0).2
      have h := (le_max_right _ _).trans hL2
      nlinarith
    have hp : (0:ℝ)≤p := Nat.cast_nonneg _
    have hs := Real.sq_sqrt hL0
    have h₁ := mul_le_mul_of_nonneg_left hLog (show 0≤2*(p:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hSL (Real.sqrt_nonneg L)
    exact ⟨h2,by nlinarith only [h₁,h₂,hs]⟩
  exact hL.eventually he

theorem parent_child_log_lower {p : ℕ} {x X : ℝ} (hx : 0<x)
    (hL : 2≤1+Real.log x)
    (hP : 2*(p:ℝ)*Real.log (1+Real.log x)≤(1+Real.log x)/4)
    (hX : x/(1+Real.log x)^p≤X) :
    (1+Real.log x)/4≤Real.log (X/(1+Real.log x)^p) := by
  let L := 1+Real.log x
  have hL0 : 0<L := by dsimp [L]; linarith
  have hLp : 0<L^p := pow_pos hL0 _
  have hX0 : 0<X := (div_pos hx hLp).trans_le hX
  have h := Real.log_le_log (div_pos hx hLp) hX
  rw [Real.log_div hx.ne' hLp.ne',Real.log_pow] at h
  rw [Real.log_div hX0.ne' hLp.ne',Real.log_pow]
  unfold L at h ⊢
  linarith only [hL,hP,h]

theorem parent_conductor_mode_bounds {L y : ℝ} (b p : ℕ)
    (hL : 2*(4:ℝ)^(b+8*p+1)≤L) (hy : L/4≤Real.log y) :
    let D := b+8*p+1
    L^b≤(Real.log y)^(D:ℝ) ∧
    (boxModeCount (L^p):ℝ)≤(Real.log y)^(D:ℝ) := by
  let D : ℕ := b+8*p+1
  have h₄ : 1≤(4:ℝ)^D := one_le_pow₀ (by norm_num)
  have h1 : 1≤L := by change 2*(4:ℝ)^D≤L at hL; linarith
  have hL0 := (zero_lt_one.trans_le h1)
  have hy0 : 0≤Real.log y := (by positivity : 0≤L/4).trans hy
  have hpow : (L/4)^D≤(Real.log y)^D := pow_le_pow_left₀ (by positivity) hy _
  have hLbound (i : ℕ) (hi : i+1≤D) : 2*L^i≤(L/4)^D := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0<(4:ℝ)^D)).mpr
    calc
      _ ≤ L^i*L := by
        have hh := mul_le_mul_of_nonneg_left hL (show 0≤L^i by positivity)
        exact (by
          calc
            _ = L^i*(2*(4:ℝ)^D) := by ring
            _ ≤ _ := hh)
      _ = L^(i+1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h1 hi
  have hA := hLbound b (by unfold D; omega)
  have hB := hLbound (8*p) (by unfold D; omega)
  have hC := (ceil_power_bounds (one_le_pow₀ h1 : 1≤L^p) 8).2
  rw [←pow_mul, Nat.mul_comm p 8] at hC
  change L^b≤(Real.log y)^(D:ℝ) ∧ (boxModeCount (L^p):ℝ)≤(Real.log y)^(D:ℝ)
  rw [Real.rpow_natCast]
  exact ⟨(le_mul_of_one_le_left (show 0≤L^b by positivity) (by norm_num)).trans (hA.trans hpow),
    by unfold boxModeCount; rw [←pow_mul,Nat.mul_comm p 8]; exact hC.trans (hB.trans hpow)⟩

end RootTwoDot.HinzPerronBoxCoordinates

end
