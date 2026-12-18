import Conjectures.TriangleLogSaving.Am39.LeftSide
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.TriangleLogSaving.Am39.Reciprocal
import Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum

noncomputable section
namespace GramEdges
open GramBase39
open Complex Set Finset MeasureTheory
open GoldbachR581
open scoped Topology Classical

def chi : DirichletCharacter ℂ 1 := 1

lemma chi_prim : chi.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one

lemma chi_zeta : chi.LFunction = riemannZeta := DirichletCharacter.LFunction_modOne_eq

lemma pt_ver (x t : ℝ) : verticalPoint x t = pt x t := rfl

def zeroMass (s : ℝ) := analyticOrderNatAt riemannZeta (pt (1/2) s)

def Full (Γ : Finset ℝ) (a b : ℝ) := ∀ t, t ∈ Γ ↔ t ∈ Set.Ioo a b ∧ 0 < zeroMass t

def good (C t : ℝ) :=
  ∀ x ∈ Set.Icc (-(1/4):ℝ) (2:ℝ),
    dirichletOrder chi (pt x t) = 0 ∧ ‖logDeriv riemannZeta (pt x t)‖ ≤ C*(2+|t|)^2

lemma good_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 4 ≤ |k| →
      ∃ t ∈ Set.Icc k (k+1), good C t := by
  simpa only [good,pt_ver,chi_zeta] using exists_good_horizontal_edges chi_prim (-(1/4))

lemma positive_no_pole {z : ℂ} (hz : 0 < z.im) : z ≠ 1 := by
  rintro rfl
  norm_num at hz

lemma zeta_regular {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ riemannZeta z := by
  simpa only [chi_zeta] using
    (analyticAt_dirichletL_of_regular_parameter (χ:=chi) (.inl (positive_no_pole hz)))

lemma zeta_ord_finite {z : ℂ} (hz : 0 < z.im) : analyticOrderAt riemannZeta z ≠ ⊤ := by
  have hm : meromorphicOrderAt riemannZeta z ≠ ⊤ := by
    simpa only [chi_zeta] using meromorphicOrderAt_dirichletL_ne_top chi z
  rw [(zeta_regular hz).meromorphicOrderAt_eq] at hm
  intro ht
  rw [ht,ENat.map_top] at hm
  exact hm rfl

lemma moNat {z : ℂ} (hz : 0 < z.im) :
    dirichletOrder chi z = (analyticOrderNatAt riemannZeta z:ℤ) := by
  have hf := zeta_ord_finite hz
  apply WithTop.coe_injective
  calc
    (dirichletOrder chi z : WithTop ℤ) = meromorphicOrderAt riemannZeta z := by
      simpa only [chi_zeta] using dirichletOrder_spec chi z
    _ = (analyticOrderAt riemannZeta z).map ((↑) : ℕ → ℤ) := (zeta_regular hz).meromorphicOrderAt_eq
    _ = ((analyticOrderNatAt riemannZeta z:ℤ):WithTop ℤ) := by
      rw [← Nat.cast_analyticOrderNatAt hf,ENat.map_natCast]

lemma zero_iff_order {z : ℂ} (hz : 0 < z.im) :
    0 < analyticOrderNatAt riemannZeta z ↔ riemannZeta z = 0 := by
  exact ⟨fun ht => apply_eq_zero_of_analyticOrderNatAt_ne_zero ht.ne',fun ht =>
      ENat.toNat_pos ((zeta_regular hz).analyticOrderAt_ne_zero.mpr ht) (zeta_ord_finite hz)⟩

lemma zero_on_line (rh : RiemannHypothesis) {z : ℂ} (hz : 0 < z.im)
    (hzero : riemannZeta z = 0) : z.re = 1/2 := by
  apply rh z hzero _ (positive_no_pole hz)
  rintro ⟨n,hn⟩
  rw [hn] at hz
  simp at hz

def rectZeros (l r : ℝ) := dirichletRectangleSingularities chi (-(1/4)) (5/4) l r

lemma mem_rectZeros (rh : RiemannHypothesis) {l r : ℝ} (hl : 0 < l) {z : ℂ} :
    z ∈ rectZeros l r ↔ z.re=1/2 ∧ z.im ∈ Set.Icc l r ∧ 0 < zeroMass z.im := by
  have hh := mem_dirichletRectangleSingularities chi (a:=-(1/4)) (b:=5/4) (c:=l) (d:=r) (z:=z)
  change z ∈ rectZeros l r ↔ _ at hh
  rw [hh,mem_reProdIm]
  constructor
  · rintro ⟨⟨hr,hi⟩,hn⟩
    have hp := hl.trans_le hi.1
    rw [moNat hp] at hn
    have hno : analyticOrderNatAt riemannZeta z ≠ 0 := by
      intro he
      simp [he] at hn
    have ho := Nat.pos_of_ne_zero hno
    have h := zero_on_line rh hp ((zero_iff_order hp).mp ho)
    have e : pt (1/2) z.im = z := by rw [← h]; exact Complex.re_add_im z
    exact ⟨h,hi,by simpa only [zeroMass,e] using ho⟩
  · rintro ⟨hr,hi,ho⟩
    have h : pt (1/2) z.im = z := by rw [← hr]; exact Complex.re_add_im z
    have hp := hl.trans_le hi.1
    refine ⟨⟨by rw [hr]; constructor <;> norm_num,hi⟩,?_⟩
    rw [moNat hp]
    have hne : analyticOrderNatAt riemannZeta z ≠ 0 := by simpa only [zeroMass,h] using ho.ne'
    exact Int.ofNat_ne_zero.mpr hne

lemma bin_full (rh : RiemannHypothesis) {l r : ℝ} (hl : 0 < l)
    {C : ℝ} (hlG : good C l) (hrG : good C r) :
    Full ((rectZeros l r).image Complex.im) l r := by
  intro s
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hre,hi,hh⟩ := (mem_rectZeros rh hl).mp hz
    have hhi : z.im ≠ l ∧ z.im ≠ r := by
      have hzero := ((mem_dirichletRectangleSingularities chi (a:=-(1/4)) (b:=5/4) (c:=l) (d:=r)).mp hz).2
      have he : z = pt (1/2) z.im := by rw [← hre]; exact (Complex.re_add_im z).symm
      exact ⟨fun h => hzero (by rw [he,h]; exact (hlG (1/2) (by constructor <;> norm_num)).1),
        fun h => hzero (by rw [he,h]; exact (hrG (1/2) (by constructor <;> norm_num)).1)⟩
    exact ⟨⟨lt_of_le_of_ne hi.1 hhi.1.symm,lt_of_le_of_ne hi.2 hhi.2⟩,hh⟩
  · rintro ⟨hs,hpos⟩
    refine ⟨pt (1/2) s, ?_,pt_im _ _⟩
    apply (mem_rectZeros rh hl).mpr
    refine ⟨pt_re _ _,?_,?_⟩
    · rw [pt_im]
      exact ⟨hs.1.le,hs.2.le⟩
    · simpa only [pt_im] using hpos

end GramEdges
end
noncomputable section
namespace GramEdges
open GramBase39
open Complex Finset MeasureTheory
open GoldbachR581
open scoped Topology Classical

variable {y T l r C : ℝ}

def Szero (y T : ℝ) (Γ : Finset ℝ) :=
  ∑ t ∈ Γ, (zeroMass t:ℂ)*CW y T (pt (1/2) t)

def Sfull (y T l r : ℝ) := Szero y T ((rectZeros l r).image Complex.im)

lemma contour_int (rh : RiemannHypothesis) (hl : 0 < l) (hlr : l < r)
    (hlG : good C l) (hrG : good C r) :
    rectangleIntegral (integrand y T) (-(1/4)) (5/4) l r =
      -(2*(Real.pi:ℂ)*I)*Sfull y T l r := by
  have hmem {z : ℂ} (hz : z ∈ rectZeros l r) := (mem_rectZeros rh hl).mp hz
  have ho {z : ℂ} (hz : 0 < z.im) :
      MeromorphicAt riemannZeta z ∧
        meromorphicOrderAt riemannZeta z = (dirichletOrder chi z : WithTop ℤ) := by
    rw [dirichletOrder_spec,chi_zeta]
    exact ⟨by rw [← chi_zeta]; exact meromorphic_dirichletL chi z,rfl⟩
  have he := rectangleIntegral_neg_logDeriv_mul
    (f:=riemannZeta) (H:=CW y T) (by norm_num : (-(1/4):ℝ) < 5/4) hlr
    (rectZeros l r) (dirichletOrder chi)
    (fun z hz => by
      rw [mem_reProdIm]
      have hf := (bin_full rh hl hlG hrG z.im).mp (mem_image_of_mem _ hz)
      exact ⟨by rw [(hmem hz).1]; constructor <;> norm_num,hf.1⟩)
    (fun z hz => CW_an y T (hl.trans_le (mem_reProdIm.mp hz).2.1))
    (fun z hz hne => by
      obtain ⟨hr',hi⟩ := mem_reProdIm.mp hz
      have hp := hl.trans_le hi.1
      have h0 : dirichletOrder chi z = 0 := by
        by_contra! hh
        exact hne ((mem_dirichletRectangleSingularities chi (a:=-(1/4)) (b:=5/4) (c:=l) (d:=r)).mpr ⟨hz,hh⟩)
      have e := (ho hp).2
      rw [h0,WithTop.coe_zero] at e
      simpa only [chi_zeta] using analytic_ne_zero_of_dirichlet_order_zero (χ:=chi) (by rw [chi_zeta,e]))
    (fun z hz => ho (hl.trans_le (hmem hz).2.1.1))
  change rectangleIntegral (fun z => (-logDeriv riemannZeta z)*CW y T z)
    (-(1/4)) (5/4) l r = _
  rw [he]
  have hinj : Set.InjOn Complex.im (↑(rectZeros l r) : Set ℂ) := by
    intro z hz w hw h
    apply Complex.ext
    · exact (hmem hz).1.trans (hmem hw).1.symm
    · exact h
  have hsum : (∑ z ∈ rectZeros l r, -(dirichletOrder chi z:ℂ)*CW y T z) =
      -Sfull y T l r := by
    rw [Sfull,Szero,sum_image hinj,← sum_neg_distrib]
    apply sum_congr rfl
    intro z hz
    obtain ⟨hre,hi,_⟩ := hmem hz
    have hpt : pt (1/2) z.im = z := by rw [← hre]; exact Complex.re_add_im z
    rw [moNat (hl.trans_le hi.1),Int.cast_natCast,zeroMass,hpt,neg_mul]
  rw [hsum,ofReal_mul,ofReal_ofNat]
  ring

lemma contour_assembly (rh : RiemannHypothesis) (hl : 0 < l) (hlr : l < r)
    (hlG : good C l) (hrG : good C r) :
    (2*(Real.pi:ℂ))*Sfull y T l r =
      -(verticalInt y T (5/4) l r)+verticalInt y T (-(1/4)) l r+I*(horizontalInt y T l-horizontalInt y T r) := by
  have he := contour_int (y:=y) (T:=T) rh hl hlr hlG hrG
  rw [rectangleIntegral] at he
  simp_rw [pt_ver] at he
  change horizontalInt y T l-horizontalInt y T r+I*verticalInt y T (5/4) l r-
    I*verticalInt y T (-(1/4)) l r = _ at he
  linear_combination -I*he + (2*(Real.pi:ℂ)*Sfull y T l r+verticalInt y T (5/4) l r-verticalInt y T (-(1/4)) l r)*I_sq

end GramEdges
end
noncomputable section
namespace GramEdges
open GramBase39
open Complex Finset
open scoped Classical
open GoldbachR581

def trim (l r T : ℝ) := ((rectZeros l r).image Complex.im).filter (· ∈ Set.Ioo T (2*T))

lemma trim_full (rh : RiemannHypothesis) {l r C T : ℝ} (hl : 0 < l)
    (hlG : good C l) (hrG : good C r) (hlT : l ≤ T) (hrT : 2*T ≤ r) :
    Full (trim l r T) T (2*T) := by
  intro t
  rw [trim,mem_filter,bin_full rh hl hlG hrG t]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · exact fun h => ⟨⟨⟨hlT.trans_lt h.1.1,h.1.2.trans_le hrT⟩,h.2⟩,h.1⟩

lemma pt_inj (σ : ℝ) : Function.Injective (pt σ) := by
  intro a b h
  have he := congrArg Complex.im h
  simpa only [pt_im] using he

lemma mass_unit {Γ : Finset ℝ} {x C : ℝ} (hx : 1 < x)
    (hΓ : ∀ t ∈ Γ, |t-x| ≤ 1 ∧ 0 < zeroMass t)
    (hC : ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤ C*Real.log (2+|x|)) :
    ∑ t ∈ Γ, (zeroMass t:ℝ) ≤ C*Real.log (2+|x|) := by
  let Z := Γ.image (pt (1/2))
  have hs : Z ⊆ dirichletUnitZeros chi x := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨hd,hm⟩ := hΓ t ht
    have hp : 0 < t := by linarith [(abs_le.mp hd).1]
    rw [mem_dirichletUnitZeros,pt_re,pt_im,moNat (by simpa only [pt_im] using hp)]
    exact ⟨by constructor <;> norm_num,hd,Int.ofNat_ne_zero.mpr hm.ne'⟩
  have he : ∑ z ∈ Z, ((dirichletOrder chi z:ℤ):ℝ) =
      ∑ t ∈ Γ, (zeroMass t:ℝ) := by
    unfold Z
    rw [sum_image (pt_inj _).injOn]
    apply sum_congr rfl
    intro t ht
    have hp : 0 < t := by linarith [(abs_le.mp (hΓ t ht).1).1]
    rw [moNat (by simpa only [pt_im] using hp),Int.cast_natCast,zeroMass]
  rw [← he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun z hz _ => ?_)).trans ?_
  · have h := (mem_dirichletUnitZeros chi).mp hz
    have hp : 0 < z.im := by linarith [(abs_le.mp h.2.1).1]
    rw [moNat hp,Int.cast_natCast]
    positivity
  · rw [← Int.cast_sum]
    exact hC

lemma CW_near_critical {y T t : ℝ} (hy : 0 < y) (hb : htBig y T) (ht : htime T t)
    (hn : |t-T| ≤ 1 ∨ |t-2*T| ≤ 1) :
    ‖CW y T (pt (1/2) t)‖ ≤ 3*wC/T^4 := by
  have hx : hsig (1/2) := by constructor <;> norm_num
  have hm := multiplier_bd hy hb ht hx
  rw [modelAmp,sub_self,Real.rpow_zero,mul_one] at hm
  rw [CW,norm_mul]
  exact (mul_le_mul hm (near_sin hb hx hn) (norm_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))

lemma zerr {y T l r C D : ℝ} (rh : RiemannHypothesis) (hy : 0 < y) (hb : htBig y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hlG : good C l) (hrG : good C r) (hD : 0 ≤ D)
    (hcount : ∀ x : ℝ, ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤
      D*Real.log (2+|x|)) :
    ‖Sfull y T l r - Szero y T (trim l r T)‖ ≤ 15*D*wC := by
  have hT := ht_pos hb
  have hlp : 0 < l := by linarith [hl.1,hb.ht]
  let Γ := (rectZeros l r).image Complex.im
  let lowSet := Γ.filter (· ≤ T)
  let highSet := Γ.filter (2*T ≤ ·)
  have hfull := bin_full rh hlp hlG hrG
  have hG {s : ℝ} (hs : s ∈ Γ) := (hfull s).mp hs
  have hL {s : ℝ} (hs : s ∈ lowSet) : |s-T| ≤ 1 ∧ 0 < zeroMass s := by
    obtain ⟨hs,hsT⟩ := mem_filter.mp hs
    obtain ⟨h,hm⟩ := hG hs
    exact ⟨abs_le.mpr ⟨by linarith [h.1,hl.1],by linarith⟩,hm⟩
  have hR {s : ℝ} (hs : s ∈ highSet) : |s-2*T| ≤ 1 ∧ 0 < zeroMass s := by
    obtain ⟨hs,hsT⟩ := mem_filter.mp hs
    obtain ⟨h,hm⟩ := hG hs
    exact ⟨abs_le.mpr ⟨by linarith,by linarith [h.2,hr.2]⟩,hm⟩
  have ht {s : ℝ} (hs : s ∈ Γ) : htime T s := by
    obtain ⟨h,_⟩ := hG hs
    exact ⟨hl.1.trans h.1.le,h.2.le.trans hr.2⟩
  have cL := mass_unit (Γ:=lowSet) (by linarith [hb.ht] : 1 < T) (fun _ => hL) (hcount T)
  have cR := mass_unit (Γ:=highSet) (by linarith [hb.ht] : 1 < 2*T) (fun _ => hR) (hcount (2*T))
  have hcL : ∑ s ∈ lowSet, (zeroMass s:ℝ) ≤ 2*D*T := by
    rw [abs_of_pos hT] at cL
    have hh := (Real.log_le_self (show 0 ≤ 2+T by positivity)).trans (show 2+T ≤ 2*T by linarith [hb.ht])
    exact (cL.trans (mul_le_mul_of_nonneg_left hh hD)).trans (le_of_eq (by ring))
  have hcR : ∑ s ∈ highSet, (zeroMass s:ℝ) ≤ 3*D*T := by
    rw [abs_of_pos (show 0<2*T by positivity)] at cR
    have hh := (Real.log_le_self (show 0 ≤ 2+2*T by positivity)).trans (show 2+2*T ≤ 3*T by linarith [hb.ht])
    exact (cR.trans (mul_le_mul_of_nonneg_left hh hD)).trans (le_of_eq (by ring))
  let f (s : ℝ) := (zeroMass s:ℂ)*CW y T (pt (1/2) s)
  have hdecomp : Sfull y T l r - Szero y T (trim l r T) =
      (∑ s ∈ lowSet, f s)+(∑ s ∈ highSet, f s) := by
    unfold Sfull Szero trim
    change (∑ s ∈ Γ, f s)-(∑ s ∈ Γ.filter (· ∈ Set.Ioo T (2*T)), f s) = _
    unfold lowSet highSet
    rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases h₁ : t ≤ T
    · have h₂ : ¬ 2*T ≤ t := by linarith
      have h₃ : t ∉ Set.Ioo T (2*T) := fun h => h₁.not_gt h.1
      simp [h₁,h₂,h₃]
    · by_cases h₂ : 2*T ≤ t
      · have h₃ : t ∉ Set.Ioo T (2*T) := fun h => h₂.not_gt h.2
        simp [h₁,h₂,h₃]
      · have h₃ : t ∈ Set.Ioo T (2*T) := ⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩
        simp [h₁,h₂,h₃]
  have hW : 0 ≤ 3*wC/T^4 := by unfold wC; positivity
  have hsmall {s : ℝ} (hs : s ∈ Γ) (hbnd : |s-T| ≤ 1 ∨ |s-2*T| ≤ 1) :
      ‖f s‖ ≤ (zeroMass s:ℝ)*(3*wC/T^4) := by
    unfold f
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (CW_near_critical hy hb (ht hs) hbnd) (by positivity)
  have hnL := norm_sum_le_of_le (f:=f) (n:=fun s => (zeroMass s:ℝ)*(3*wC/T^4)) lowSet
    (fun s hs => hsmall (mem_filter.mp hs).1 (.inl (hL hs).1))
  have hnR := norm_sum_le_of_le (f:=f) (n:=fun s => (zeroMass s:ℝ)*(3*wC/T^4)) highSet
    (fun s hs => hsmall (mem_filter.mp hs).1 (.inr (hR hs).1))
  rw [← sum_mul] at hnL hnR
  rw [hdecomp]
  have he := add_le_add (hnL.trans (mul_le_mul_of_nonneg_right hcL hW))
    (hnR.trans (mul_le_mul_of_nonneg_right hcR hW))
  apply (norm_add_le _ _).trans (he.trans ?_)
  rw [show 2*D*T*(3*wC/T^4)+3*D*T*(3*wC/T^4)=15*D*wC/T^3 by
    field_simp [hT.ne']; ring]
  exact div_le_self (by unfold wC; positivity) (one_le_pow₀ (by linarith [hb.ht]))

end GramEdges
end

noncomputable section
namespace GramEdges
open GramBase39 GramLeft Complex MeasureTheory Filter GoldbachR581
open scoped Topology Classical

variable {y T l r C D E : ℝ}

def cost₀ (C D : ℝ) := 288*C*rightC 1*wC + 15*D*wC + outsideC*Ccoeff
def cost₁ := (48+1944*Real.pi)*rightC 1 + 2*Ccoeff*(48+reC)*rightC 1 + Ltail
def cost₂ := 2*((48+reC)*rightC 1 + Fconst*outsideC)
def lossTotal (C D T : ℝ) := cost₀ C D + cost₁*R T + cost₂*Real.log T*R T

lemma raw_err (rh : RiemannHypothesis) (b : Win y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hlG : good C l) (hrG : good C r) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hcount : ∀ x : ℝ,
      ((∑ z ∈ dirichletUnitZeros chi x, dirichletOrder chi z : ℤ):ℝ) ≤ D*Real.log (2+|x|)) :
    ‖Szero y T (trim l r T)‖ ≤ cost₀ C D + Ccoeff*(48+reC)*rcPow y T + ‖verticalInt y T line l r‖ := by
  have hT := b.tp
  have hy := b.yp
  have hlp : 0 < l := by linarith [hl.1,b.ht]
  have hlr : l < r := by linarith [hl.2,hr.1]
  have ha := contour_assembly (y:=y) (T:=T) rh hlp hlr hlG hrG
  change 2*(Real.pi:ℂ)*Sfull y T l r =
    -verticalInt y T sig l r+verticalInt y T line l r+I*(horizontalInt y T l-horizontalInt y T r) at ha
  have hs : ‖Sfull y T l r‖ ≤ ‖2*(Real.pi:ℂ)*Sfull y T l r‖ := by
    rw [norm_mul,norm_mul,norm_ofNat,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  rw [ha] at hs
  have hv₁ := H_int_bd hy b (t:=l) ⟨hl.1,by linarith [hl.2]⟩ hC
    (.inl (abs_le.mpr ⟨by linarith [hl.1],by linarith [hl.2]⟩)) (fun x hx => (hlG x ⟨hx.1,by linarith [hx.2]⟩).2)
  have hv₂ := H_int_bd hy b (t:=r) ⟨by linarith [hr.1],hr.2⟩ hC
    (.inr (abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩)) (fun x hx => (hrG x ⟨hx.1,by linarith [hx.2]⟩).2)
  have hz := zerr rh hy b hl hr hlG hrG hD hcount
  rw [norm_sub_rev] at hz
  have h1 := (norm_le_norm_sub_add (Szero y T (trim l r T)) (Sfull y T l r)).trans
    (add_le_add hz (hs.trans (norm_add_le _ _)))
  rw [norm_mul,norm_I,one_mul] at h1
  have h2 := norm_add_le (-verticalInt y T sig l r) (verticalInt y T line l r)
  rw [norm_neg] at h2
  have h3 := (norm_le_norm_sub_add (verticalInt y T sig l r) (∫ t in T..2*T, rightTerm y T t)).trans
    (add_le_add (right_int_err hy b hl hr) (right_model_bd b))
  unfold cost₀
  rw [show rightC 1 = rightC y from rfl]
  linarith only [h1,h2,h3,hv₁,hv₂,norm_sub_le (horizontalInt y T l) (horizontalInt y T r)]

lemma left_err (b : Win y T)
    (hl : l ∈ Set.Icc (T-1) T) (hr : r ∈ Set.Icc (2*T) (2*T+1))
    (hleft : ‖∫ t in T..2*T, leftTerm y T t‖ ≤ Ltail*R T + Ec*E*T) :
    Ccoeff*(48+reC)*rcPow y T + ‖verticalInt y T line l r‖ ≤
      cost₁*R T + cost₂*Real.log T*R T + Ec*E*T := by
  have h1 := vert_split_bd b hl hr
  have h2 := (norm_le_norm_sub_add (kInt y T l r) (∫ t in T..2*T, kModel y T t)).trans
    (add_le_add (k_int_err b.yp b hl hr) (k_model_bd b))
  have h3 : Real.log y*(fac y T*outsideC) ≤ 2*Real.log T*(Fconst*R T*outsideC) :=
    mul_le_mul b.ly (mul_le_mul_of_nonneg_right b.fac_bd ocp.le)
      (mul_nonneg b.fp.le ocp.le) (by positivity [b.lt0])
  have h4 : aC y*(48+reC)*rcPow y T ≤ (Ccoeff+2*Real.log T)*(48+reC)*rcPow y T :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl b.ly)
      (by unfold reC; positivity)) (rcPow_nn b.yp b)
  rw [show rcPow y T = rightC 1*R T from rfl] at h1 h2 h4 ⊢
  unfold cost₁ cost₂
  linarith only [h1,h2,h3,h4,hleft]

lemma rp_div (hT : 0 < T) : R T/T = T^(-(1/4):ℝ) := by
  unfold R
  conv_lhs => rhs; rw [← Real.rpow_one T]
  rw [← Real.rpow_sub hT]
  norm_num

lemma loss_tends (C D : ℝ) :
    Tendsto (fun T : ℝ => lossTotal C D T/T) atTop (𝓝 0) := by
  have h₀ := tendsto_inv_atTop_zero (𝕜:=ℝ) |>.const_mul (cost₀ C D)
  have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul cost₁
  have h₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero.const_mul cost₂
  rw [mul_zero] at h₀ h₁ h₂
  have h := (h₀.add h₁).add h₂
  rw [zero_add,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  change cost₀ C D*T⁻¹+cost₁*T^(-(1/4):ℝ)+cost₂*(Real.log T/T^(1/4:ℝ)) = _
  rw [← rp_div ht,show Real.log T/T^(1/4:ℝ) = Real.log T*(R T/T) by
    rw [rp_div ht,Real.rpow_neg ht.le,div_eq_mul_inv],lossTotal]
  ring

lemma limit_zero (rh : RiemannHypothesis) (hh : Cancel) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 10 ≤ B ∧ ∀ T ≥ B, ∃ Γ : Finset ℝ, Full Γ T (2*T) ∧
      ∀ y : ℝ, T ≤ y → y ≤ T^2 → ‖Szero y T Γ‖ ≤ ε*T := by
  obtain ⟨C,hC,hgood⟩ := good_bounds
  obtain ⟨D,hD,hcount⟩ := dirichletUnitZero_count_log chi
  let E := ε/(2*Ec)
  have he : 0 < E := by unfold E;positivity [Ecp]
  have he' : Ec*E = ε/2 := by
    have := Ecp
    unfold E
    field_simp
  have hf := ((loss_tends C D).eventually (gt_mem_nhds (half_pos hε))).and (model_bound hh he)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hf
  refine ⟨max 200 B,by linarith [le_max_left (200:ℝ) B],fun T hT => ?_⟩
  obtain ⟨heε,hm⟩ := hB T ((le_max_right _ _).trans hT)
  have ht := (le_max_left _ _).trans hT
  change lossTotal C D T / T < ε/2 at heε
  rw [div_lt_iff₀ (by linarith : 0 < T)] at heε
  obtain ⟨l,hl,hlG⟩ := hgood (T-1) (by linarith [le_abs_self (T-1)])
  obtain ⟨r,hr,hrG⟩ := hgood (2*T) (by linarith [le_abs_self (2*T)])
  have hl' : l ∈ Set.Icc (T-1) T := ⟨hl.1,by linarith [hl.2]⟩
  refine ⟨trim l r T,trim_full rh (by linarith [hl.1]) hlG hrG hl'.2 hr.1,?_⟩
  intro y hy hY
  have b : Win y T := ⟨ht,hy,hY⟩
  have hu := raw_err rh b hl' hr hlG hrG hC hD hcount
  have hv := left_err b hl' hr (hm y b)
  rw [he'] at hv
  unfold lossTotal at heε
  linarith only [hu,hv,heε]

end GramEdges
end

noncomputable section
namespace GramRecip
open Filter

theorem scaled_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, T ≤ Y → Y ≤ T^2 →
      ∀ X : ℝ, X*T = 2*Real.pi*Y → ‖Fsum X Y‖ ≤ ε*Real.sqrt X*Real.sqrt T := by
  obtain ⟨C,hc,h⟩ := Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
  exact weight_scale hc h he

end GramRecip
end

noncomputable section
namespace GramEdges
open GramBase39 GramLeft Complex Finset
open scoped Classical

lemma frozenPt (t : ℝ) : pt (1/2) t = (1/2:ℂ)+I*t := by
  unfold pt
  push_cast
  ring

lemma CW_critical {y T : ℝ} (hT : 0 < T) (t : ℝ) :
    CW y T (pt (1/2) t) =
      (Gamma ((1/4:ℂ)+I*t/2)/Gamma ((1/4:ℂ)-I*t/2) *
        exp (I*(-t*Real.log (Real.pi*y):ℝ))) * (Real.sin (Real.pi*(t/T-1)):ℂ)^4 := by
  rw [CW,sinWin,swArg_eq hT,multiplier]
  have h₁ : (Real.pi*(1/2-(1/2))/T:ℝ)=0 := by simp
  rw [h₁,ofReal_zero,mul_zero,add_zero,← ofReal_sin,frozenPt]
  have h₂ : ((1/2:ℂ)+I*t)/2 = (1/4:ℂ)+I*t/2 := by ring
  have h₃ : (1-((1/2:ℂ)+I*t))/2 = (1/4:ℂ)-I*t/2 := by ring
  have h₄ : ((1/2:ℂ)-((1/2:ℂ)+I*t))*(Real.log (Real.pi*y):ℂ) =
      I*(-t*Real.log (Real.pi*y):ℝ) := by
    push_cast
    ring
  rw [h₂,h₃,h₄]

lemma registered_cancel : Cancel := fun {_} h => GramRecip.scaled_limit h

end GramEdges

theorem Conjectures.TriangleLogSaving.Am39 : (
open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let ρ := fun y : ℝ => (1/2:ℂ)+Complex.I*y
let m := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full := fun (Γ : Finset ℝ) (I : Set ℝ) => ∀ y, y ∈ Γ ↔ y ∈ I ∧ 0 < m y
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 10 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ Γ : Finset ℝ, full Γ (Set.Ioo T (2*T)) ∧
∀ y : ℝ, T ≤ y → y ≤ T^2 →
‖∑ g ∈ Γ, (m g:ℂ) *
  (Complex.Gamma ((1/4:ℂ)+Complex.I*g/2) /
   Complex.Gamma ((1/4:ℂ)-Complex.I*g/2)) *
  e (-g*Real.log (Real.pi*y)) *
  ((Real.sin (Real.pi*(g/T-1)):ℝ):ℂ)^4‖ ≤ ε*T
) := by
  intro rh
  dsimp only
  intro ε hε
  obtain ⟨B,hB,h⟩ := GramEdges.limit_zero rh GramEdges.registered_cancel ε hε
  refine ⟨B,hB,fun T hT => ?_⟩
  obtain ⟨Γ,hΓ,he⟩ := h T hT
  refine ⟨Γ,?_,?_⟩
  · exact (by simpa only [GramEdges.Full,GramEdges.zeroMass,GramEdges.frozenPt] using hΓ)
  · intro y hy hY
    have hp : 0 < T := by linarith
    have hs : GramEdges.Szero y T Γ =
        ∑ g ∈ Γ, (analyticOrderNatAt riemannZeta ((1/2:ℂ)+Complex.I*g):ℂ) *
          (Complex.Gamma ((1/4:ℂ)+Complex.I*g/2)/Complex.Gamma ((1/4:ℂ)-Complex.I*g/2)) *
          Complex.exp (Complex.I*(-g*Real.log (Real.pi*y):ℝ)) *
          (Real.sin (Real.pi*(g/T-1)):ℂ)^4 := by
      unfold GramEdges.Szero
      apply Finset.sum_congr rfl
      intro g hg
      rw [GramEdges.zeroMass,GramEdges.CW_critical hp,GramEdges.frozenPt]
      ring
    rw [← hs]
    exact he y hy hY
end
