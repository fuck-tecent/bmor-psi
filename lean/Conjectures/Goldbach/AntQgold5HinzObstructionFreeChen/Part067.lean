import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part066

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Set
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy
  HinzMitsuiAngle HinzMitsuiModes HinzScalarPrimeInputs HinzMitsuiUnweightedSector
open scoped Classical BigOperators

noncomputable def idealLiftCharSum {r s : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (W H : ℝ)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (J : Ideal GI) : ℂ :=
  ∑ j∈liftIndices (canonicalAngle ht hn hr J)
    (lowerAngle r H (normI J)) (upperAngle r W (normI J)),
    (Real.log (normI J):ℂ)*ψ (Ideal.Quotient.mk Q (liftAt ht hn hr J j))

theorem literal_primeSum_split {r s W H Y : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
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
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hW : 0<W) (hH : 0<H)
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

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzMitsuiUnweightedSector HinzScalarPrimeInputs
open scoped Classical BigOperators

theorem primeSum_empty_small_area {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1)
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

theorem primeSum_small_clipped_bound {r s W H L : ℝ} (ht : r+s=1) (hn : r*s= -1)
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
      _ ≤ ((idealDensity r s+17)*X)*(((1+(Real.log (r^2))⁻¹)*L)*L) := by gcongr <;> positivity
      _ = _ := by ring

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

theorem shell_reference_error {r s W H Y X t η : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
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

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

 

theorem actual_nonprincipal_shell_bound {r s D : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ W H Y X : ℝ, 0<W → 0<H → 1≤Y →
      1≤Real.log Y → Y≤X → X≤W*H →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ : ℝ, 0<η → 0<δ → ∀ j : ℤ,
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j‖ ≤
      (N:ℝ)*(C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y))))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η t/4)*δ+8/((N:ℝ)*δ^2))+
        (idealDensity r s*(X-Y)*(Real.log (X/Y)/Real.log (r^2)+3*η)+272*Real.sqrt X)*Real.log X := by
  obtain ⟨k,C,hk,hC,harc⟩ := actual_annular_sharp_char_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H Y X hW hH hY hLY hYX hWH Q _ hQ hmod ψ hψ t ht0 ht1 hp N hN hND η δ hη hδ j
  let l := unitClip (lowerAngle r H X-(j:ℝ))
  let u := unitClip (upperAngle r W X-(j:ℝ))
  let w := twistedIdeal ht hn hr ψ t
  let θ := canonicalAngle ht hn hr
  let F := ∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*w J)*shellTest r W H (normI J) (θ J) t j
  let G := ∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*w J)*sharpTest l u t (θ J)
  have hX : 0<X := zero_lt_one.trans_le (hY.trans hYX)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hL : 0≤Real.log (W*H/X)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hWH))) hP.le
  have hwid := box_angle_width (r:=r) hW hH hX
  have hlu : l≤u := unitClip_mono (by linarith)
  have h1 := harc Y X hY hLY hYX Q hQ hmod ψ hψ t ht0 ht1 hp N hN hND
    l u (unitClip_lower _) hlu (unitClip_upper _) η δ hη hδ
  change ‖G‖≤_ at h1
  have h2 := shell_reference_error (W:=W) (H:=H) (t:=t)
    ht hn hr hY hYX hη (HinzMitsuiFiniteEuler.twistedIdeal_norm_le ht hn hr ψ (t:=t)) j
  change ‖F-G‖≤_ at h2
  change ‖F‖≤_
  calc
    _ = ‖(F-G)+G‖ := by rw [sub_add_cancel]
    _ ≤ ‖F-G‖+‖G‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add h2 h1).trans_eq (by ring)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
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

end GoldbachDot.HinzPerronBoxCoordinates

end
