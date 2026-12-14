import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part067
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace GoldbachDot.HinzPerronBoxCoordinates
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

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators

theorem actual_nonprincipal_mesh_bound {r s D : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ W H Y X : ℝ, 0<W → 0<H → 1≤Y →
      1≤Real.log Y → Y≤X → X≤W*H →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (X-Y)/(M:ℝ)≤Y*Z → ∀ j : ℤ,
      let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
      let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      ‖∑ J∈primeAnnulus Y X, ((Real.log (normI J):ℂ)*twistedIdeal ht hn hr ψ t J) *
        shellTest r W H (normI J) (canonicalAngle ht hn hr J) t j‖ ≤
      (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y) := by
  obtain ⟨k,C,hk,hC,hshell⟩ := actual_nonprincipal_shell_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H Y X hW hH hY hLY hYX hWH Q _ hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ j
  let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let A := (N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X)
  let B := idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)
  change _≤(M:ℝ)*A+B*(X-Y)
  apply radial_partition_bound (zero_le_one.trans hY) hYX hM
  intro i hi
  let a := normMesh Y X M i
  let b := normMesh Y X M (i+1)
  have hinc := normMesh_mono hYX M
  have hym : Y≤a := (normMesh_zero Y X M).symm.le.trans (hinc (Nat.zero_le _))
  have hab : a≤b := hinc (Nat.le_succ _)
  have hbx : b≤X := (hinc (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans (normMesh_last Y X hM).le
  have ha1 := hY.trans hym
  have hb1 := ha1.trans hab
  have hx1 := hb1.trans hbx
  have hylog : Real.log Y≤Real.log a := Real.log_le_log (zero_lt_one.trans_le hY) hym
  have hlog : Real.log b≤Real.log X := Real.log_le_log (zero_lt_one.trans_le hb1) hbx
  have hpow : (Real.log Y)^D≤(Real.log a)^D :=
    Real.rpow_le_rpow (by linarith) hylog hD
  have h := hshell W H a b hW hH ha1 (hLY.trans hylog) hab (hbx.trans hWH)
    Q hQ (hd.trans hpow) ψ hψ t ht0 ht1 hp N hN (hND.trans hpow) η δ hη hδ j
  refine h.trans ?_
  have hS : 0≤S := by unfold S taperRate; positivity [Real.pi_pos]
  have hba : 0≤b-a := sub_nonneg.mpr hab
  have hDen : 0≤ idealDensity r s := by
    unfold idealDensity
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hLz := normMesh_bin_log (zero_lt_one.trans_le hY) hYX hM i hZ
  have hLA : 0≤Real.log (b/a)/Real.log (r^2)+3*η := by
    apply add_nonneg _ (by positivity)
    exact div_nonneg
      (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le ha1)).mpr (by simpa using hab))) hP.le
  have hLZ : Real.log (b/a)/Real.log (r^2)+3*η≤Z/Real.log (r^2)+3*η :=
    ( add_le_add_left (div_le_div_of_nonneg_right hLz hP.le) _)
  have hLZ0 := hLA.trans hLZ
  have hExp : Real.exp (-k*Real.sqrt (Real.log a))≤Real.exp (-k*Real.sqrt (Real.log Y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hylog) (neg_nonpos.mpr hk.le))
  have hSqrt := Real.sqrt_le_sqrt hbx
  have hbLog := Real.log_nonneg hb1
  have hxLog := Real.log_nonneg hx1
  have hU : C*(b*Real.log b*Real.exp (-k*Real.sqrt (Real.log a))) ≤ E := by
    unfold E
    gcongr
  have hMain : ((idealDensity r s*(b-a)+68*Real.sqrt b)*Real.log b)*S≤
      ((idealDensity r s*(b-a)+68*Real.sqrt X)*Real.log X)*S := by gcongr <;> positivity
  have hEdge : (idealDensity r s*(b-a)*(Real.log (b/a)/Real.log (r^2)+3*η)+272*Real.sqrt b)*Real.log b≤
      (idealDensity r s*(b-a)*(Z/Real.log (r^2)+3*η)+272*Real.sqrt X)*Real.log X := by
    gcongr <;> positivity
  have hE' := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg N)
  change _≤A+B*(b-a)
  calc
    _ ≤ _ := add_le_add (add_le_add hE' hMain) hEdge
    _ = _ := by unfold A B; ring

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
  HinzMitsuiFiniteAngle HinzFejerArcTaper HinzMitsuiUnweightedSector HinzScalarPrimeInputs
open scoped Classical BigOperators

theorem literal_nonprincipal_box_bound {r s D : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H) (z : ℝ×ℝ),
      0<clipWidth W z.1 → 0<clipWidth H z.2 →
      ∀ Y : ℝ, 1≤Y → 1≤Real.log Y → Y≤clippedArea W H z →
      ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
      (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^D →
      ∀ (ψ : MulChar (GI ⧸ Q) ℂ), ψ≠1 →
      ∀ t : ℝ, 0≤t → t<1 →
        ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
      ∀ (M N : ℕ), 0<M → 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ Z : ℝ, 0<η → 0<δ → (clippedArea W H z-Y)/(M:ℝ)≤Y*Z →
      let X := clippedArea W H z
      let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
      let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
      let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
        idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
      ‖primeSum ht hn hW hH Q ψ z‖ ≤
        (idealDensity r s*Y+17*Real.sqrt Y)*((1+Real.log X/Real.log (r^2))*Real.log Y)+
        (2+Real.log (X/Y)/Real.log (r^2))*B := by
  obtain ⟨k,C,hk,hC,hmesh⟩ := actual_nonprincipal_mesh_bound ht hn hr hD
  refine ⟨k,C,hk,hC,?_⟩
  intro W H hW hH z hW' hH' Y hY hLY hYX Q _ hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let X := clippedArea W H z
  let S := (taperRate η t/4)*δ+8/((N:ℝ)*δ^2)
  let E := C*(X*Real.log X*Real.exp (-k*Real.sqrt (Real.log Y)))
  let B := (M:ℝ)*((N:ℝ)*E+(68*S+272)*(Real.sqrt X*Real.log X))+
    idealDensity r s*Real.log X*(S+Z/Real.log (r^2)+3*η)*(X-Y)
  have hy : 0<Y := zero_lt_one.trans_le hY
  have hUV : U*V=X := rfl
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hDh : 0≤ idealDensity r s := by unfold idealDensity; exact div_nonneg hP.le (by linarith)
  have hlogX := Real.log_nonneg (hY.trans hYX)
  have hXY : 0≤X-Y := sub_nonneg.mpr hYX
  have hz : 0≤Z := nonneg_of_mul_nonneg_right ((div_nonneg hXY (Nat.cast_nonneg M)).trans hZ) hy
  have hX₀ : 0≤X := hy.le.trans hYX
  have hN₀ : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hB : 0≤B := by unfold B E S taperRate; positivity [Real.pi_pos]
  have hS₁ := low_primeLift_sum_bound ht hn hr hW' hH' hY (hYX.trans_eq hUV.symm) ψ
  rw [hUV] at hS₁
  have hS₂ : ‖∑ J∈primeAnnulus Y X,idealLiftCharSum ht hn hr U V ψ J‖ ≤
      (2+Real.log (X/Y)/Real.log (r^2))*B := by
    unfold idealLiftCharSum
    rw [lifted_character_shell_rearrange ht hn hr hy hYX ψ hp]
    refine (norm_sum_le _ _).trans ?_
    have hmesh' (j : ℤ) := hmesh U V Y X hW' hH' hY hLY hYX hUV.symm.le
      Q hQ hd ψ hψ t ht0 ht1 hp M N hM hN hND η δ Z hη hδ hZ j
    calc
      _ ≤ ∑ _j∈commonLifts r U V Y,B := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,wave_norm,one_mul]
        exact hmesh' j
      _ = ((commonLifts r U V Y).card:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((commonLifts_card_bound hr hW' hH' hy (hYX.trans_eq hUV.symm)).trans_eq (by rw [hUV])) hB
  rw [literal_primeSum_split ht hn hr hW hH z hW' hH' hy.le hYX ψ]
  exact (norm_add_le _ _).trans (add_le_add hS₁ hS₂)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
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
    have he : P^8*(1/P^3)^2=P^2 := by field_simp [hP0.ne'] <;> ring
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
      _ = _ := by field_simp [hP0.ne'] <;> ring
  exact (add_le_add hT hTail).trans_eq (by ring)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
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

end GoldbachDot.HinzPerronBoxCoordinates

end
