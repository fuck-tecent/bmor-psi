import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part011
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part006
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007

section
namespace GoldbachDot.HinzMitsuiGridIdeals
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiSectorIdeals HinzMitsuiSectorDiscrepancy HinzMitsuiSectorFibers
open HinzMitsuiGridArea HinzMitsuiUnweightedSector
open scoped Classical BigOperators
open Set

 

noncomputable def gridIdeals (r s Y v : ℝ) (m : ℕ) (a₀ : ℤ) (b₀ : ℕ) :
    Finset (Ideal GI) :=
  (bounded Y).filter (fun J=>∃ a : GI, prin a=J ∧ (0<σ r a ∧ 0<σ s a) ∧
    rawAngle r s a∈Ico 0 1 ∧ rawAngle r s a<v ∧
    (∃ l : ℤ, a.re=a₀+(m:ℤ)*l) ∧ (∃ j : ℕ, a.im=((b₀+m*j:ℕ):ℤ)))

private def gridPoint (m : ℕ) (a₀ : ℤ) (b₀ : ℕ) (p : Σ _ : ℕ, ℤ) : GI :=
  ⟨a₀+(m:ℤ)*p.2,b₀+m*p.1⟩

private theorem gridPoint_injective {m : ℕ} (hm : 0<m) (a₀ : ℤ) (b₀ : ℕ) :
    Function.Injective (gridPoint m a₀ b₀) := by
  rintro ⟨j,l⟩ ⟨j',l'⟩ h
  have h₁ : a₀+m*l=a₀+m*l' := congrArg QuadraticAlgebra.re h
  have hm' : (m:ℤ)≠0 := by exact_mod_cast hm.ne'
  have h₂ : l=l' := mul_left_cancel₀ hm' (add_left_cancel h₁)
  have h₃' : ((b₀+m*j:ℕ):ℤ)=((b₀+m*j':ℕ):ℤ) := congrArg QuadraticAlgebra.im h
  have h₃ : (b₀+m*j:ℕ)=(b₀+m*j':ℕ) := by exact_mod_cast h₃'
  have h₄ : j=j' := Nat.eq_of_mul_eq_mul_left hm (add_left_cancel h₃)
  subst j'; subst l'; rfl

theorem grid_card_eq {r s Y v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) (hv : 0<v) (hv1 : v≤1) (m : ℕ) (hm : 0<m) (a₀ : ℤ) (b₀ N : ℕ)
    (hN : sectorSlope r v*Real.sqrt Y≤(r-s)*((m:ℝ)*N)) :
    (gridIdeals r s Y v m a₀ b₀).card =
      ∑ j∈Finset.range N,
        (gridRow Y (sectorSlope r v) (r-s) m s a₀ b₀ j).card := by
  let row := gridRow Y (sectorSlope r v) (r-s) m s a₀ b₀
  let F := (Finset.range N).sigma row
  let w := gridPoint m a₀ b₀
  let d := r-s
  let C := sectorSlope r v
  have hd : 0<d := by dsimp [d]; linarith
  have hC : 0<C := slope_pos hr hv
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hp (p : Σ _ : ℕ, ℤ) (hp : p∈F) :
      (0<σ r (w p) ∧ 0<σ s (w p)) ∧ rawAngle r s (w p)∈Ico 0 v ∧
      σ r (w p)*σ s (w p)≤Y := by
    have hx := (Finset.mem_sigma.mp hp).2
    have hmem := (gridRow_mem hmr).mp hx
    let b := (b₀:ℝ)+(m:ℝ)*(p.1:ℝ)
    have hB : 0≤d*b := by dsimp [b]; positivity
    have hy : σ s (w p)=(a₀:ℝ)+m*(p.2:ℝ)+s*b := by
      simp [σ,w,gridPoint,b]; ring
    have hsub : σ r (w p)=σ s (w p)+d*b := by simp [σ,w,gridPoint,d,b]; ring
    have hy₀ : 0<σ s (w p) := by
      rw [hy]
      exact (div_nonneg hB hC.le).trans_lt hmem.1
    have hx₀ : 0<σ r (w p) := by rw [hsub]; positivity
    refine ⟨⟨hx₀,hy₀⟩,(fiber_iff ht hn hr hv hY ⟨hx₀,hy₀⟩).mpr ?_⟩
    have hB' : (r-s)*((w p).im:ℝ)=d*b := by simp [d,b,w,gridPoint]
    rw [hB',←show C=Real.exp (2*Real.log (r^2)*v)-1 from rfl,hy]
    exact ⟨hB,hmem.1,hmem.2⟩
  have hmap (p : Σ _ : ℕ, ℤ) (hp₀ : p∈F) : prin (w p)∈gridIdeals r s Y v m a₀ b₀ := by
    obtain ⟨hx,hang,hNorm⟩ := hp p hp₀
    have hw : w p≠0 := by intro h; simp [h,σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at hx
    refine Finset.mem_filter.mpr ⟨(mem_bounded hY).mpr ⟨prin_ne hw,?_⟩,?_⟩
    · rw [norm_prin ht hn hx.1.le hx.2.le]; exact hNorm
    · exact ⟨w p,rfl,hx,⟨hang.1,hang.2.trans_le hv1⟩,hang.2,⟨p.2,rfl⟩,⟨p.1,rfl⟩⟩
  have hinj (p : Σ _ : ℕ, ℤ) (hp₀ : p∈F) (q : Σ _ : ℕ, ℤ) (hq₀ : q∈F)
      (he : prin (w p)=prin (w q)) : p=q := by
    obtain ⟨hx,hpx,_⟩ := hp p hp₀
    obtain ⟨hy,hqx,_⟩ := hp q hq₀
    have hne : prin (w p)≠⊥ := ((mem_bounded hY).mp (Finset.mem_filter.mp (hmap p hp₀)).1).1
    have h := (existsUnique_angular_generator ht hn hr (prin (w p)) hne).unique
      ⟨rfl,hx,⟨hpx.1,hpx.2.trans_le hv1⟩⟩ ⟨he.symm,hy,⟨hqx.1,hqx.2.trans_le hv1⟩⟩
    exact gridPoint_injective hm a₀ b₀ h
  have hsurj (J : Ideal GI) (hJ : J∈gridIdeals r s Y v m a₀ b₀) :
      ∃ p∈F, prin (w p)=J := by
    obtain ⟨hbound,a,ha,hpos,hcanon,hav,⟨l,hl⟩,⟨j,hj⟩⟩ := Finset.mem_filter.mp hJ
    have he : w ⟨j,l⟩=a := by
      apply QuadraticAlgebra.ext
      · exact hl.symm
      · exact hj.symm
    have hnorm := ((mem_bounded hY).mp hbound).2
    rw [←ha,norm_prin ht hn hpos.1.le hpos.2.le] at hnorm
    obtain ⟨_,hlo,hu⟩ := (fiber_iff ht hn hr hv hY hpos).mp ⟨⟨hcanon.1,hav⟩,hnorm⟩
    let b := (b₀:ℝ)+(m:ℝ)*(j:ℝ)
    have ha' : (a.re:ℝ)=a₀+m*(l:ℝ) := by exact_mod_cast hl
    have hb' : (a.im:ℝ)=b := by dsimp [b]; exact_mod_cast hj
    have hrow : l∈row j := by
      apply (gridRow_mem hmr).mpr
      simpa [σ,ha',hb',d,C,sectorSlope,mul_comm] using And.intro hlo hu
    have hjN : j<N := by
      by_contra! hh
      have hx : C*Real.sqrt Y≤d*b := by
        apply hN.trans
        apply mul_le_mul_of_nonneg_left _ hd.le
        dsimp [b]
        have hR : (N:ℝ)≤j := by exact_mod_cast hh
        exact (mul_le_mul_of_nonneg_left hR hmr.le).trans
          (by linarith [Nat.cast_nonneg (α:=ℝ) b₀])
      have htop := le_max_right 0 (sliceTop Y (d*b)-d*b/C)
      rw [(slice_cutoff hY hC hx 0).2] at htop
      have h₁ := (gridRow_mem hmr).mp hrow
      change d*b/C<(a₀:ℝ)+m*(l:ℝ)+s*b ∧ (a₀:ℝ)+m*(l:ℝ)+s*b≤sliceTop Y (d*b) at h₁
      linarith [h₁.1,h₁.2]
    exact ⟨⟨j,l⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hjN,hrow⟩,he.symm ▸ ha⟩
  have hc := Finset.card_nbij (fun p=>prin (w p)) hmap hinj hsurj
  simpa [F,row,Finset.card_sigma] using hc.symm

theorem grid_zero (r s Y : ℝ) (m : ℕ) (a₀ : ℤ) (b₀ : ℕ) :
    gridIdeals r s Y 0 m a₀ b₀=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro J hJ
  obtain ⟨_,a,ha,hp,hcanon,hv,hx⟩ := Finset.mem_filter.mp hJ
  exact (not_lt_of_ge hcanon.1) hv

 


theorem grid_prefix_count {r s Y v : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 1≤Y) (hv : 0≤v) (hv1 : v≤1) (m : ℕ) (hm : 0<m) (a₀ : ℤ) (b₀ : ℕ)
    (hb₀ : b₀≤m) :
    |((gridIdeals r s Y v m a₀ b₀).card:ℝ)-idealDensity r s*Y*v/(m:ℝ)^2|≤
      1+17*Real.sqrt Y/m := by
  rcases eq_or_lt_of_le hv with rfl | hp
  · simp only [grid_zero,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,sub_zero,abs_zero]
    positivity
  let P := Real.log (r^2)
  let d := r-s
  let C := sectorSlope r v
  let N := ⌈15*Real.sqrt Y/(m:ℝ)⌉₊
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  have hY0 : 0<Y := zero_lt_one.trans_le hY
  have hd1 : 1≤d := by dsimp [d]; linarith
  have hd : 0<d := zero_lt_one.trans_le hd1
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hC : 0<C := slope_pos hr hp
  have hN₁ : 15*Real.sqrt Y/(m:ℝ)≤(N:ℝ) := Nat.le_ceil _
  have hN₂ : (N:ℝ)<15*Real.sqrt Y/(m:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : C*Real.sqrt Y≤d*((m:ℝ)*N) := calc
    _ ≤ 15*Real.sqrt Y := mul_le_mul_of_nonneg_right (slope_le ht hn hr hv1) (Real.sqrt_nonneg _)
    _ ≤ (m:ℝ)*N := by simpa [mul_comm] using (div_le_iff₀ hmr).mp hN₁
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hd1
  have hcard := grid_card_eq ht hn hr hY0.le hp hv1 m hm a₀ b₀ N hN
  have hA := grid_area_discrepancy (Y:=Y) (d:=d) (T:=P*v) (m:=(m:ℝ)) (s:=s) (a₀:=(a₀:ℝ)) (b₀:=(b₀:ℝ))
    hY0 hd (mul_pos hP hp) hmr (mem_Icc.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hb₀⟩) N
    (show (Real.exp (2*(P*v))-1)*Real.sqrt Y≤d*((m:ℝ)*N) by
      simpa only [C,sectorSlope,P,mul_assoc] using hN)
  have hconst : Y*(P*v)/(d*(m:ℝ)^2)=idealDensity r s*Y*v/(m:ℝ)^2 := by unfold idealDensity P d; field_simp
  rw [hconst] at hA
  rw [hcard,Nat.cast_sum]
  have hR : (N:ℝ)+2*Real.sqrt Y/m≤1+17*Real.sqrt Y/m := by
    rw [mul_div_assoc,mul_div_assoc] at *; linarith
  refine le_trans ?_ hR
  simpa only [C,P,sectorSlope,mul_assoc] using hA

end GoldbachDot.HinzMitsuiGridIdeals

end

section
namespace GoldbachDot.HinzMitsuiRay
open GoldenTypeI HinzVaughan HinzMitsuiAngle HinzMitsuiModes
open scoped Classical

 

theorem exists_small_angle_ray {r s δ : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (m : ℕ) (hm : 0<m) (hδ : 0<δ) :
    ∃ n : ℕ, let a : GI := ⟨1 + (m : ℤ)*n,m⟩
      (0<σ r a ∧ 0<σ s a) ∧ 0<rawAngle r s a ∧ rawAngle r s a<δ := by
  have hrs : 0<r-s := by linarith
  have hlog : 0<2*Real.log (r^2) := by
    have : 1<r^2 := by nlinarith
    have := Real.log_pos this
    positivity
  let D := 2*Real.log (r^2)
  have hD : 0<D := hlog
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨n,hn'⟩ := exists_nat_gt ((r-s)/(D*δ)-s)
  let a : GI := ⟨1+(m:ℤ)*n,m⟩
  have he (t : ℝ) : σ t a=1+(m:ℝ)*((n:ℝ)+t) := by simp [σ,a]; ring
  have hlo : (r-s)/(D*δ)<(n:ℝ)+s := by linarith
  have hs : 0<(n:ℝ)+s := (div_pos hrs (mul_pos hD hδ)).trans hlo
  have hs' : 0<σ s a := by rw [he]; positivity
  have ht' : σ s a < σ r a := by rw [he,he]; nlinarith [mul_pos hm' hrs]
  have hx := hs'.trans ht'
  have hupper : Real.log (σ r a) - Real.log (σ s a) < D*δ := by
    rw [← Real.log_div hx.ne' hs'.ne']
    have hll := Real.log_le_sub_one_of_pos (div_pos hx hs')
    refine hll.trans_lt ?_
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hs',he r,he s]
    have h2 := (div_lt_iff₀ (mul_pos hD hδ)).mp hlo
    have h3 := mul_lt_mul_of_pos_left h2 hm'
    nlinarith [show 0 < D*δ by positivity]
  exact ⟨n,⟨hx,hs'⟩,div_pos (sub_pos.mpr (Real.log_lt_log hs' ht')) hD,
    (div_lt_iff₀ hD).mpr (by simpa only [mul_comm δ D] using hupper)⟩


 

theorem ray_twist_not_quadratic {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (Q : Ideal GI) [Finite (GI ⧸ Q)] (χ : (GI ⧸ Q) → ℂ) (hχ : χ 1=1)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ a : GI, (0<σ r a ∧ 0<σ s a) ∧ Ideal.Quotient.mk Q a = 1 ∧
      (χ (Ideal.Quotient.mk Q a) * idealMode ht hn hr k (Ideal.span ({a} : Set GI)))^2 ≠ 1 := by
  let m := Nat.card (GI ⧸ Q)
  have hm : 0 < m := Nat.card_pos
  let l := 2 * k
  have hl : l ≠ 0 := by dsimp [l]; omega
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨n,ha,hpos,hsm⟩ := exists_small_angle_ray ht hn hr m hm
    (inv_pos.mpr (abs_pos.mpr hl'))
  let a : GI := ⟨1+(m:ℤ)*n,m⟩
  have he : a = 1 + m • (⟨n,1⟩ : GI) := by
    ext <;> simp [a,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add, nsmul_eq_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul]
  have hQ : Ideal.Quotient.mk Q a = 1 := by
    rw [he,map_add,map_one,map_nsmul]
    rw [show m • Ideal.Quotient.mk Q (⟨n,1⟩ : GI) = 0 from card_nsmul_eq_zero']
    exact add_zero _
  refine ⟨a,ha,hQ,?_⟩
  rw [hQ,hχ,one_mul,idealMode_generator ht hn hr k ha rfl,phase_double]
  intro h
  obtain ⟨j,hj⟩ := phase_eq_one_iff.mp h
  have h₁ : |(j:ℝ)|<1 := by
    rw [←hj,abs_mul,abs_of_pos hpos]
    change rawAngle r s a < |(l:ℝ)|⁻¹ at hsm
    rw [←one_div] at hsm
    change |(l:ℝ)| * rawAngle r s a < 1
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ (abs_pos.mpr hl')).mp hsm)
  have h₂ : j≠0 := by
    rintro rfl
    exact mul_ne_zero hl' hpos.ne' (by simpa [l] using hj)
  have hge : (1:ℤ)≤|j| := by
    rcases lt_or_gt_of_ne h₂ with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hge' : (1:ℝ)≤|(j:ℝ)| := by exact_mod_cast hge
  linarith

end GoldbachDot.HinzMitsuiRay

end

section
namespace GoldbachDot.HinzMitsuiShifted
open GoldenTypeI HinzVaughan HinzMitsuiAngle HinzMitsuiModes
open scoped Classical

noncomputable def wave (t x : ℝ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t:ℂ) * (x:ℂ))

theorem wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  unfold wave
  rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

theorem wave_int (t : ℝ) (j : ℤ) : wave t (j:ℝ) = (wave t 1)^j := by
  unfold wave
  rw [Complex.ofReal_one,mul_one,← Complex.exp_int_mul,Complex.ofReal_intCast]
  congr 1
  ring

noncomputable def twistedValue {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (r s t : ℝ) (a : GI) : ℂ :=
  ψ (Ideal.Quotient.mk Q a) * wave t (rawAngle r s a)

 


theorem twistedValue_generator_independent {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI)) * wave t 1 = 1)
    {a b : GI} (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b)
    (hI : Ideal.span ({a} : Set GI) = Ideal.span ({b} : Set GI)) :
    twistedValue ψ r s t a = twistedValue ψ r s t b := by
  obtain ⟨j,hj,hangle⟩ := positive_generators_related ht hn hr ha hb hI
  let f : GI →* ℂ := ψ.toMonoidHom.comp (Ideal.Quotient.mk Q).toMonoidHom
  have hpow : ψ (Ideal.Quotient.mk Q (↑(periodUnit^j) : GI)) =
      (ψ (Ideal.Quotient.mk Q (periodUnit:GI)))^j := by
    change f (↑(periodUnit^j) : GI) = (f (periodUnit:GI))^j
    have h := congrArg (fun u : ℂˣ => (u:ℂ)) ((Units.map f).map_zpow periodUnit j)
    simpa only [Units.coe_map, Units.val_zpow_eq_zpow_val] using h
  unfold twistedValue
  rw [hangle,wave_add,wave_int,hj,map_mul,map_mul,hpow]
  calc
    _ = _ * 1 := by rw [mul_one]
    _ = _ * ((ψ (Ideal.Quotient.mk Q (periodUnit : GI)))^j * (wave t 1)^j) := by
      rw [← mul_zpow,hperiod,one_zpow]
    _ = _ := by ring


theorem exists_period_shift {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, z * wave t 1 = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  let t := -z.arg / (2*Real.pi)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hlog : Complex.log z = (z.arg : ℂ) * Complex.I := by simp [Complex.log,hz]
  have ht : wave t 1 = Complex.exp (-(Complex.log z)) := by
    unfold wave
    rw [hlog]
    congr 1
    push_cast [t]
    field_simp
  refine ⟨t,?_⟩
  rw [ht,Complex.exp_neg,Complex.exp_log hz0,mul_inv_cancel₀ hz0]

theorem wave_eq_one_iff {t x : ℝ} : wave t x = 1 ↔ ∃ j : ℤ, t*x = j := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp h
    refine ⟨j,?_⟩
    have h' := congrArg Complex.im hj
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
      Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,zero_add,add_zero,sub_zero,mul_one] at h'
    have hp := Real.pi_pos
    nlinarith
  · rintro ⟨j,hj⟩
    unfold wave
    rw [← Complex.exp_int_mul_two_pi_mul_I j]
    congr 1
    have h' : (t:ℂ)*(x:ℂ)=j := by exact_mod_cast hj
    linear_combination (2*(Real.pi:ℂ)*Complex.I)*h'

theorem wave_double (t x : ℝ) : (wave t x)^2 = wave (2*t) x := by
  rw [pow_two,wave,wave,←Complex.exp_add]
  congr 1
  push_cast
  ring

 

theorem shifted_ray_not_quadratic {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ) (ht0 : t≠0) :
    ∃ a : GI, (0<σ r a ∧ 0<σ s a) ∧ Ideal.Quotient.mk Q a=1 ∧
      (twistedValue ψ r s t a)^2≠1 := by
  let m := Nat.card (GI ⧸ Q)
  have hm : 0<m := Nat.card_pos
  have hh : 0 < |2*t| := abs_pos.mpr (mul_ne_zero (by norm_num) ht0)
  obtain ⟨n,ha,hpos,hsm⟩ :=
    HinzMitsuiRay.exists_small_angle_ray ht hn hr m hm (inv_pos.mpr hh)
  let a : GI := ⟨1+(m:ℤ)*n,m⟩
  have he : a = 1 + m • (⟨n,1⟩ : GI) := by
    ext <;> simp [a,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  have hQ : Ideal.Quotient.mk Q a = 1 := by
    rw [he,map_add,map_one,map_nsmul]
    rw [show m • Ideal.Quotient.mk Q (⟨n,1⟩ : GI) = 0 from card_nsmul_eq_zero']
    exact add_zero _
  refine ⟨a,ha,hQ,?_⟩
  rw [twistedValue,hQ,map_one,one_mul,wave_double]
  intro h
  obtain ⟨j,hj⟩ := wave_eq_one_iff.mp h
  have h₁ : |(j:ℝ)|<1 := by
    rw [←hj,abs_mul,abs_of_pos hpos]
    change rawAngle r s a < |2*t|⁻¹ at hsm
    rw [←one_div] at hsm
    change |2*t| * rawAngle r s a < 1
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hh).mp hsm)
  have h₂ : j≠0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ht0) hpos.ne' (by simpa using hj)
  have hge : (1:ℤ)≤|j| := by
    rcases lt_or_gt_of_ne h₂ with h | h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hge' : (1:ℝ)≤|(j:ℝ)| := by exact_mod_cast hge
  linarith


theorem exists_compatible_frequency {Q : Ideal GI} [Finite (GI ⧸ Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) : ∃ t : ℝ,
      ψ (Ideal.Quotient.mk Q (periodUnit : GI)) * wave t 1 = 1 := by
  let := Fintype.ofFinite (GI ⧸ Q)ˣ
  let u := Units.map (Ideal.Quotient.mk Q).toMonoidHom periodUnit
  have h := MulChar.apply_mem_rootsOfUnity (χ:=ψ) u
  have hz := Complex.norm_eq_one_of_mem_rootsOfUnity h
  exact exists_period_shift hz

noncomputable def twistedIdeal {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (t : ℝ) (J : Ideal GI) : ℂ :=
  if hJ : J≠⊥ then twistedValue ψ r s t (canonicalGenerator ht hn hr J hJ) else 0

theorem twistedIdeal_generator {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI)) * wave t 1 = 1)
    {a : GI} {J : Ideal GI} (ha : 0<σ r a ∧ 0<σ s a) (hJ : Ideal.span ({a}:Set GI)=J) :
    twistedIdeal ht hn hr ψ t J = twistedValue ψ r s t a := by
  have hj : J≠⊥ := by
    rw [←hJ]
    intro he
    obtain rfl := Ideal.span_singleton_eq_bot.mp he
    simp [σ,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at ha
  rw [twistedIdeal,dite_eq_left hj]
  have h := canonical_spec ht hn hr J hj
  exact twistedValue_generator_independent ht hn hr ψ hperiod h.2.1 ha (h.1.trans hJ.symm)

theorem twistedIdeal_mul {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI)) * wave t 1 = 1)
    (J K : Ideal GI) :
    twistedIdeal ht hn hr ψ t (J*K) =
      twistedIdeal ht hn hr ψ t J * twistedIdeal ht hn hr ψ t K := by
  by_cases hJ : J=⊥
  · subst J; simp [twistedIdeal]
  by_cases hK : K=⊥
  · subst K; simp [twistedIdeal]
  obtain ⟨a,ha,har,has,_,_⟩ := positive_balanced_ideal_generator ht hn hr J hJ
  obtain ⟨b,hb,hbr,hbs,_,_⟩ := positive_balanced_ideal_generator ht hn hr K hK
  have hJK : Ideal.span ({a*b} : Set GI)=J*K := by rw [←ha,←hb,Ideal.span_singleton_mul_span_singleton]
  rw [twistedIdeal_generator ht hn hr ψ hperiod (mul_pos_both ht hn ⟨har,has⟩ ⟨hbr,hbs⟩) hJK,
    twistedIdeal_generator ht hn hr ψ hperiod ⟨har,has⟩ ha,
    twistedIdeal_generator ht hn hr ψ hperiod ⟨hbr,hbs⟩ hb]
  unfold twistedValue
  rw [map_mul,map_mul,rawAngle_mul ht hn ⟨har,has⟩ ⟨hbr,hbs⟩,wave_add]
  ring


theorem twistedIdeal_not_quadratic {r s t : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} [Finite (GI ⧸ Q)] (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit : GI)) * wave t 1 = 1) (ht0 : t ≠ 0) :
    ∃ J : Ideal GI, J⊔Q=⊤ ∧ (twistedIdeal ht hn hr ψ t J)^2 ≠ 1 := by
  obtain ⟨a,ha,hQa,hne⟩ := shifted_ray_not_quadratic ht hn hr ψ ht0
  refine ⟨Ideal.span ({a}:Set GI),?_,?_⟩
  · rw [Ideal.eq_top_iff_one]
    have haq : a-1 ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simp [hQa]
    have hab : a ∈ Ideal.span ({a}:Set GI) ⊔ Q :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
    have hsub : a-1 ∈ Ideal.span ({a}:Set GI) ⊔ Q := Ideal.mem_sup_right haq
    simpa using (Ideal.span ({a}:Set GI) ⊔ Q).sub_mem hab hsub
  · rwa [twistedIdeal_generator ht hn hr ψ hperiod ha rfl]


 
theorem compatible_iff_integer_shift {z : ℂ} {t₀ : ℝ}
    (h₀ : z * wave t₀ 1 = 1) (t : ℝ) :
    z * wave t 1 = 1 ↔ ∃ j : ℤ, t = t₀ + j := by
  have hsym : wave t 1 = wave 1 t := by
    unfold wave
    simp
  have hsym₀ : wave t₀ 1 = wave 1 t₀ := by
    unfold wave
    simp
  rw [hsym] 
  rw [hsym₀] at h₀
  have hsplit : wave 1 t = wave 1 t₀ * wave 1 (t-t₀) := by
    rw [← wave_add]
    ring_nf
  rw [hsplit, ← mul_assoc,h₀,one_mul,wave_eq_one_iff]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,by linarith⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,by linarith⟩

end GoldbachDot.HinzMitsuiShifted

end

section
namespace GoldbachDot.HinzMitsuiGridResidue
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiGridIdeals HinzMitsuiSectorIdeals HinzMitsuiUnweightedSector
open scoped Classical BigOperators
open Filter Set

noncomputable abbrev modulusCard (Q : Ideal GI) := Nat.card (GI ⧸ Q)

noncomputable def coordinateLift (Q : Ideal GI) [Finite (GI ⧸ Q)] (u : GI ⧸ Q) :
    ZMod (modulusCard Q) →+ (GI ⧸ Q) :=
  ZMod.lift (modulusCard Q)
    ⟨{ toFun := fun a : ℤ=>a • u, map_zero' := zero_zsmul u,
       map_add' := fun a b=>add_zsmul u a b },by
       change ((modulusCard Q:ℕ):ℤ) • u=0
       rw [natCast_zsmul]
       exact card_nsmul_eq_zero'⟩

theorem coordinateLift_int (Q : Ideal GI) [Finite (GI ⧸ Q)] (u : GI ⧸ Q) (a : ℤ) :
    coordinateLift Q u (a : ZMod (modulusCard Q))=a • u := by simp [coordinateLift]

 
noncomputable def gridQuotient (Q : Ideal GI) [Finite (GI ⧸ Q)] :
    ZMod (modulusCard Q) × ZMod (modulusCard Q) →+ (GI ⧸ Q) where
  toFun p := coordinateLift Q 1 p.1 + coordinateLift Q (Ideal.Quotient.mk Q (⟨0,1⟩ : GI)) p.2
  map_zero' := by simp
  map_add' p q := by simp [add_add_add_comm]

theorem gridQuotient_int (Q : Ideal GI) [Finite (GI ⧸ Q)] (a b : ℤ) :
    gridQuotient Q ((a : ZMod (modulusCard Q)),(b : ZMod (modulusCard Q))) =
      Ideal.Quotient.mk Q (⟨a,b⟩ : GI) := by
  change coordinateLift Q 1 _ + coordinateLift Q (Ideal.Quotient.mk Q (⟨0,1⟩ : GI)) _ = _
  rw [coordinateLift_int,coordinateLift_int]
  have h : (⟨a,b⟩ : GI)=a • (1:GI)+b • (⟨0,1⟩ : GI) := by
    ext <;> simp [zsmul_eq_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [h,map_add,map_zsmul,map_zsmul,map_one]

theorem gridQuotient_surj (Q : Ideal GI) [Finite (GI ⧸ Q)] :
    Function.Surjective (gridQuotient Q) := by
  intro q
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨((a.re:ZMod (modulusCard Q)),(a.im:ZMod (modulusCard Q))),
    gridQuotient_int Q a.re a.im⟩

theorem gridQuotient_val (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)]
    (p : ZMod (modulusCard Q) × ZMod (modulusCard Q)) :
    gridQuotient Q p = Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI) := by
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
    gridQuotient_int Q p.1.val p.2.val

private theorem hom_fiber_card {G H : Type*} [AddGroup G] [AddCommGroup H] [Fintype G]
    (f : G→+ H) (hs : Function.Surjective f) (y : H) :
    (Finset.univ.filter (fun x=>f x=y)).card=(Finset.univ.filter (fun x=>f x=0)).card := by
  obtain ⟨z,hz⟩ := hs y
  refine Finset.card_nbij (fun x=>x-z) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [map_sub,(Finset.mem_filter.mp hx).2,hz,sub_self]⟩
  · intro x _ y' _ he
    exact sub_left_injective he
  · intro x hx
    refine ⟨x+z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
    rw [map_add,(Finset.mem_filter.mp hx).2,hz,zero_add]

 

theorem grid_residue_sum_zero (Q : Ideal GI) [Finite (GI ⧸ Q)] [NeZero (modulusCard Q)]
    (ψ : MulChar (GI ⧸ Q) ℂ) (hψ : ψ≠1) :
    ∑ p : ZMod (modulusCard Q) × ZMod (modulusCard Q),
      ψ (Ideal.Quotient.mk Q (⟨p.1.val,p.2.val⟩ : GI)) = 0 := by
  letI : Fintype (GI ⧸ Q) := Fintype.ofFinite _
  let f := gridQuotient Q
  let n := (Finset.univ.filter (fun x=>f x=0)).card
  simp_rw [←gridQuotient_val]
  change (∑ x,ψ (f x))=0
  calc
    _ = ∑ y : GI ⧸ Q, ∑ x∈Finset.univ.filter (fun x=>f x=y),ψ (f x) :=
      (Finset.sum_fiberwise_of_maps_to (g:=f) (s:=Finset.univ) (t:=Finset.univ)
        (fun _ _=>Finset.mem_univ _) (fun x=>ψ (f x))).symm
    _ = ∑ y : GI ⧸ Q, (n:ℂ)*ψ y := by
      apply Finset.sum_congr rfl
      intro y _
      calc
        _ = ∑ _x∈Finset.univ.filter (fun x=>f x=y),ψ y := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
        _ = _ := by simp [n,nsmul_eq_mul,hom_fiber_card f (gridQuotient_surj Q) y]
    _ = _ := by rw [←Finset.mul_sum,MulChar.sum_eq_zero_of_ne_one hψ,mul_zero]

end GoldbachDot.HinzMitsuiGridResidue

end

section
namespace GoldbachDot.HinzMitsuiGridBundle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes
open HinzMitsuiGridIdeals HinzMitsuiGridResidue HinzMitsuiSectorPartialSummation
open HinzMitsuiSectorIdeals HinzMitsuiUnweightedSector
open scoped Classical BigOperators
open Set

theorem int_grid_iff {m : ℕ} [NeZero m] (a : ℤ) (p : ZMod m) :
    (a : ZMod m)=p ↔ ∃ l : ℤ,a=(p.val:ℤ)+(m:ℤ)*l := by
  constructor
  · intro h
    rw [←ZMod.natCast_zmod_val p,←Int.cast_natCast (R:=ZMod m)] at h
    obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).mp h
    exact ⟨-j,by rw [mul_neg]; linarith⟩
  · rintro ⟨l,rfl⟩
    simp

theorem nat_grid_iff {m : ℕ} [NeZero m] {a : ℤ} (ha : 0≤a) (p : ZMod m) :
    (a : ZMod m)=p ↔ ∃ j : ℕ,a=((p.val+m*j:ℕ):ℤ) := by
  rw [int_grid_iff]
  constructor
  · rintro ⟨l,hl⟩
    have hm : (0:ℤ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hp : (p.val:ℤ)<m := by exact_mod_cast p.val_lt
    have hl₀ : 0≤l := by
      by_contra! hh
      have hl₁ : l≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hl₁ hm.le
      rw [mul_neg_one] at hh
      linarith
    refine ⟨l.toNat,?_⟩
    push_cast
    rw [Int.toNat_of_nonneg hl₀]
    exact hl
  · rintro ⟨j,hj⟩
    exact ⟨(j:ℤ),by exact_mod_cast hj⟩

theorem basis_nonnegative {r s : ℝ} (ht : r+s=1) (hr : 1<r)
    {a : GI} (ha : 0<σ r a ∧ 0<σ s a) (hθ : 0≤rawAngle r s a) : 0≤a.im := by
  have hP : 0<2*Real.log (r^2) := by
    have h := Real.log_pos (by nlinarith : 1<r^2)
    positivity
  have h := Real.exp_le_exp.mpr (mul_nonneg hP.le hθ)
  rw [Real.exp_zero, HinzMitsuiPolar.ratio_exp hr ha,le_div_iff₀ ha.2,one_mul] at h
  have hd : 0<r-s := by linarith
  have hprod : 0≤(r-s)*(a.im:ℝ) := by simp [σ] at h; nlinarith
  by_contra! hh
  have hh' : (a.im:ℝ)<0 := by exact_mod_cast hh
  exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hd hh')

noncomputable def representative {r s Y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hY : 0≤Y) (J : {J // J∈bounded Y}) : GI :=
  canonicalGenerator ht hn hr J.1 ((mem_bounded hY).mp J.2).1

noncomputable def residueIndex (m : ℕ) (a : GI) : ZMod m × ZMod m := (a.re,a.im)

theorem grid_membership_iff {m : ℕ} [NeZero m] {r s Y v : ℝ} (ht : r+s=1)
    (hn : r*s= -1) (hr : 1<r) (hY : 0≤Y) (p : ZMod m × ZMod m) (J : {J // J∈bounded Y}) :
    J.1∈gridIdeals r s Y v m p.1.val p.2.val ↔
      rawAngle r s (representative ht hn hr hY J)<v ∧
      residueIndex m (representative ht hn hr hY J)=p := by
  let a := representative ht hn hr hY J
  have ha := canonical_spec ht hn hr J.1 ((mem_bounded hY).mp J.2).1
  change prin a=J.1 ∧ (0<σ r a ∧ 0<σ s a) ∧ rawAngle r s a∈Ico 0 1 at ha
  have he : residueIndex m a=p ↔
      (∃ l : ℤ, a.re=(p.1.val:ℤ)+(m:ℤ)*l) ∧ (∃ j : ℕ, a.im=((p.2.val+m*j:ℕ):ℤ)) := by
    change ((a.re:ZMod m),(a.im:ZMod m))=p ↔ _
    rw [Prod.ext_iff,int_grid_iff,nat_grid_iff (basis_nonnegative ht hr ha.2.1 ha.2.2.1)]
  rw [he]
  constructor
  · intro h
    obtain ⟨_,b,hb,hb₀,hbθ,hbV,hbGrid⟩:=Finset.mem_filter.mp h
    have hab := (existsUnique_angular_generator ht hn hr J.1 ((mem_bounded hY).mp J.2).1).unique
      ⟨hb,hb₀,hbθ⟩ ha
    rw [hab] at hbV hbGrid
    exact ⟨hbV,hbGrid⟩
  · rintro ⟨hv,hGrid⟩
    exact Finset.mem_filter.mpr ⟨J.2,a,ha.1,ha.2.1,ha.2.2,hv,hGrid⟩

theorem bundle_prefix_count {m : ℕ} [NeZero m] {r s Y v : ℝ} (ht : r+s=1)
    (hn : r*s= -1) (hr : 1<r) (hY : 0≤Y) (p : ZMod m × ZMod m) :
    let G := ((bounded Y).attach).filter (fun J=>residueIndex m (representative ht hn hr hY J)=p)
    let a (J : {J // J∈bounded Y}) := rawAngle r s (representative ht hn hr hY J)
    prefixCount G a v=((gridIdeals r s Y v m p.1.val p.2.val).card:ℝ) := by
  dsimp only
  unfold prefixCount
  congr 1
  refine Finset.card_nbij (fun J : {J // J∈bounded Y}=>J.1) ?_ ?_ ?_
  · intro J hJ
    obtain ⟨hidx,hθ⟩:=Finset.mem_filter.mp hJ
    exact (grid_membership_iff ht hn hr hY p J).mpr ⟨hθ,(Finset.mem_filter.mp hidx).2⟩
  · intro x _ y _ he; exact Subtype.ext he
  · intro J hJ
    have hJ' := (Finset.mem_filter.mp hJ).1
    let j : {J // J∈bounded Y} := ⟨J,hJ'⟩
    obtain ⟨hv,hidx⟩ := (grid_membership_iff ht hn hr hY p j).mp hJ
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hidx⟩,hv⟩,rfl⟩

end GoldbachDot.HinzMitsuiGridBundle

end
