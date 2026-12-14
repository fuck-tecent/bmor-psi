import Mathlib
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackSApprox
import Conjectures.Tfc.Tf055.Prior45PlateauMoment

-- Conjectures.Tfc.Tf055.Transverse
section UnitConjecturesTfcTf055Transverse
open MeasureTheory
namespace TF55

private lemma residual {a b m : ℝ} (hu : m < 2) (ha : 0 < a) (hb : a < b) :
    ∃ A B : ℝ, ∀ x : ℝ, 0 < x → ∃ c : ℝ, 0 < c ∧
      x*Real.log x-A*x-B*x^(m-1) = c*(x-a)*(x-b) := by
  let r := m-2
  have hr : r < 0 := sub_neg.mpr hu
  let S := fun x : ℝ => (Real.log (x^r)-Real.log (a^r))/(x^r-a^r)
  have har := Real.rpow_pos_of_pos ha r
  have hbr := Real.rpow_pos_of_pos (ha.trans hb) r
  have hba := Real.rpow_lt_rpow_of_neg ha hb hr
  refine ⟨Real.log a - (S b/r)*a^r,S b/r,?_⟩
  intro x hx
  have hxr := Real.rpow_pos_of_pos hx r
  have hpow : x^(m-1)=x^r*x := by
    rw [←Real.rpow_add_one hx.ne',show r+1=m-1 by unfold r; ring]
  rw [hpow]
  by_cases he : x=a
  · subst x
    exact ⟨1,zero_lt_one,by ring⟩
  have hd : x^r ≠ a^r := fun e => he ((Real.rpow_left_inj hx.le ha.le hr.ne).mp e)
  have hid : S x*(x^r-a^r) = r*(Real.log x-Real.log a) := by
    unfold S
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hd),Real.log_rpow hx,Real.log_rpow ha,mul_sub]
  have eq : x*Real.log x-(Real.log a-S b/r*a^r)*x-S b/r*(x^r*x) =
      x*((x^r-a^r)/r)*(S x-S b) := by
    have hh := (div_eq_iff hr.ne).mpr (hid.trans (mul_comm _ _))
    linear_combination -x*hh
  rw [eq]
  by_cases he' : x=b
  · subst x
    exact ⟨1,zero_lt_one,by ring⟩
  have h1 : 0 < ((x^r-a^r)/r)/(x-a) := by
    rcases lt_or_gt_of_ne he with h|h
    · exact div_pos_of_neg_of_neg
        (div_neg_of_pos_of_neg (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx h hr)) hr) (sub_neg.mpr h)
    · exact div_pos (div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.rpow_lt_rpow_of_neg ha h hr)) hr) (sub_pos.mpr h)
  have h2 : 0 < (S x-S b)/(x-b) := by
    rcases lt_or_gt_of_ne he' with h|h
    · have hlt : S x < S b := strictConcaveOn_log_Ioi.secant_strict_mono har hbr hxr
        hba.ne hd (Real.rpow_lt_rpow_of_neg hx h hr)
      exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr h)
    · have hlt : S b < S x := strictConcaveOn_log_Ioi.secant_strict_mono har hxr hbr
        hd hba.ne (Real.rpow_lt_rpow_of_neg (ha.trans hb) h hr)
      exact div_pos (sub_pos.mpr hlt) (sub_pos.mpr h)
  refine ⟨_,mul_pos (mul_pos hx h1) h2,?_⟩
  field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr he']

theorem transverse {X : Type*} [MeasurableSpace X] {μ : Measure X} {f h : X → ℝ} {a b m : ℝ}
    (hu : m < 2) (ha : 0 < a) (hb : a < b) (hp : ∀ᵐ x ∂μ,0 < f x)
    (sign : ∀ᵐ x ∂μ,0 ≤ (f x-a)*(f x-b)*h x)
    (nz : 0 < μ {x | f x ≠ a ∧ f x ≠ b ∧ h x ≠ 0})
    (i₁ : Integrable (fun x=>f x*h x) μ)
    (i₂ : Integrable (fun x=>f x^(m-1)*h x) μ)
    (i₃ : Integrable (fun x=>f x*Real.log (f x)*h x) μ)
    (z₁ : (∫ x, f x*h x ∂μ)=0) (z₂ : (∫ x,f x^(m-1)*h x ∂μ)=0) :
    0 < ∫ x,f x*Real.log (f x)*h x ∂μ := by
  obtain ⟨A,B,hg⟩ := residual hu ha hb
  let F := fun x => f x*Real.log (f x)*h x-A*(f x*h x)-B*(f x^(m-1)*h x)
  have hF (x : X) (hx : 0 < f x) : ∃ c : ℝ, 0 < c ∧ F x=c*((f x-a)*(f x-b)*h x) := by
    obtain ⟨c,hc,eq⟩ := hg (f x) hx
    refine ⟨c,hc,?_⟩
    unfold F
    linear_combination h x*eq
  have hi : Integrable F μ := (i₃.sub (i₁.const_mul A)).sub (i₂.const_mul B)
  have he : (∫ x,F x ∂μ) = ∫ x,f x*Real.log (f x)*h x ∂μ := by
    unfold F
    rw [integral_sub (show Integrable (fun x=> f x*Real.log (f x)*h x-A*(f x*h x)) μ from i₃.sub (i₁.const_mul A)) (i₂.const_mul B),
      integral_sub i₃ (i₁.const_mul A),integral_const_mul,integral_const_mul,z₁,z₂]
    ring
  have hn : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hp,sign] with x hx hs
    obtain ⟨c,hc,eq⟩ := hF x hx
    exact eq.symm ▸ mul_nonneg hc.le hs
  rw [← he]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  apply nz.ne'
  suffices hx : ∀ᵐ x ∂μ, ¬ (f x ≠ a ∧ f x ≠ b ∧ h x ≠ 0) by
    simpa only [not_not] using ae_iff.mp hx
  filter_upwards [hp,h0] with x hx hzero
  obtain ⟨c,hc,eq⟩ := hF x hx
  rintro ⟨h1,h2,h3⟩
  exact mul_ne_zero hc.ne' (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1)
    (sub_ne_zero.mpr h2)) h3) (eq.symm.trans hzero)

end TF55
end UnitConjecturesTfcTf055Transverse

-- Conjectures.Tfc.Tf055.MassSign
section UnitConjecturesTfcTf055MassSign
open MeasureTheory
namespace TF55

private lemma massResidual {a b m : ℝ} (hm : 1 < m) (hu : m < 2) (ha : 0 < a) (hb : a < b) :
    ∃ A B : ℝ, ∀ x : ℝ, 0 < x → ∃ c : ℝ, 0 < c ∧
      1-A*x-B*x^(m-1) = c*(x-a)*(x-b) := by
  let r := m-1
  have hr := sub_pos.mpr hm
  have hc := Real.strictConcaveOn_rpow hr (by linarith)
  let S := fun x : ℝ => (x^r-a^r)/(x-a)
  have hl : S b < S 0 := hc.secant_strict_mono ha.le (Set.mem_Ici.mpr (le_refl (0:ℝ))) (ha.trans hb).le
    ha.ne hb.ne' (ha.trans hb)
  have h0 : S 0 = a^r/a := by simp [S,r, Real.zero_rpow hr.ne']
  rw [h0] at hl
  let d := a^r-S b*a
  have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀ ha).mp hl)
  refine ⟨-S b/d,1/d,?_⟩
  intro x hx
  by_cases he : x=a
  · subst x
    refine ⟨1,zero_lt_one,?_⟩
    change 1- -S b/d*a-1/d*a^r=_
    field_simp
    unfold d
    ring
  have hid : S x*(x-a)=x^r-a^r := div_mul_cancel₀ _ (sub_ne_zero.mpr he)
  have heq : 1- -S b/d*x-1/d*x^r=(S b-S x)/d*(x-a) := by
    field_simp
    unfold d
    linear_combination hid
  change ∃ c : ℝ, 0 < c ∧ 1- -S b/d*x-1/d*x^r=_
  rw [heq]
  by_cases hxb : x=b
  · subst x; exact ⟨1,zero_lt_one,by ring⟩
  have ht : 0 < (S b-S x)/(x-b) := by
    rcases lt_or_gt_of_ne hxb with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (show S b < S x from
        hc.secant_strict_mono ha.le hx.le (ha.trans hb).le he hb.ne' h)) (sub_neg.mpr h)
    exact div_pos (sub_pos.mpr (show S x < S b from
      hc.secant_strict_mono ha.le (ha.trans hb).le hx.le hb.ne' he h)) (sub_pos.mpr h)
  refine ⟨_,div_pos ht hd,?_⟩
  field_simp [sub_ne_zero.mpr hxb]

theorem massSign {X : Type*} [MeasurableSpace X] {μ : Measure X} {f h : X → ℝ} {a b m : ℝ}
    (hm : 1 < m) (hu : m < 2) (ha : 0 < a) (hb : a < b) (hp : ∀ᵐ x ∂μ,0 < f x)
    (sign : ∀ᵐ x ∂μ,0 ≤ (f x-a)*(f x-b)*h x)
    (nz : 0 < μ {x | f x ≠ a ∧ f x ≠ b ∧ h x ≠ 0})
    (i₁ : Integrable (fun x=>f x*h x) μ)
    (i₂ : Integrable (fun x=>f x^(m-1)*h x) μ)
    (i₀ : Integrable h μ)
    (z₁ : (∫ x, f x*h x ∂μ)=0) (z₂ : (∫ x,f x^(m-1)*h x ∂μ)=0) :
    0 < ∫ x,h x ∂μ := by
  obtain ⟨A,B,hg⟩ := massResidual hm hu ha hb
  let F := fun x => h x-A*(f x*h x)-B*(f x^(m-1)*h x)
  have hF (x : X) (hx : 0 < f x) : ∃ c : ℝ, 0 < c ∧ F x=c*((f x-a)*(f x-b)*h x) := by
    obtain ⟨c,hc,eq⟩ := hg (f x) hx
    refine ⟨c,hc,?_⟩
    unfold F
    linear_combination h x*eq
  have hi : Integrable F μ := (i₀.sub (i₁.const_mul A)).sub (i₂.const_mul B)
  have he : (∫ x,F x ∂μ) = ∫ x,h x ∂μ := by
    unfold F
    rw [integral_sub (show Integrable (fun x=> h x-A*(f x*h x)) μ from i₀.sub (i₁.const_mul A)) (i₂.const_mul B),
      integral_sub i₀ (i₁.const_mul A),integral_const_mul,integral_const_mul,z₁,z₂]
    ring
  have hn : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [hp,sign] with x hx hs
    obtain ⟨c,hc,eq⟩ := hF x hx
    exact eq.symm ▸ mul_nonneg hc.le hs
  rw [← he]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro hz
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
  apply nz.ne'
  suffices hx : ∀ᵐ x ∂μ, ¬ (f x ≠ a ∧ f x ≠ b ∧ h x ≠ 0) by
    simpa only [not_not] using ae_iff.mp hx
  filter_upwards [hp,h0] with x hx hzero
  obtain ⟨c,hc,eq⟩ := hF x hx
  rintro ⟨h1,h2,h3⟩
  exact mul_ne_zero hc.ne' (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1)
    (sub_ne_zero.mpr h2)) h3) (eq.symm.trans hzero)

end TF55
end UnitConjecturesTfcTf055MassSign

-- Conjectures.Tfc.Tf055.GoodSigns
section UnitConjecturesTfcTf055GoodSigns
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Set
open Dot042 (dot testPair test_int Domain)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

def Triple (h : Profile N) (A : Set (Space N)) (R : ℝ) : Prop :=
  ∃ x∈A, ∃ y∈A, ∃ z∈A, ‖x‖ < ‖y‖ ∧ ‖y‖ < ‖z‖ ∧ ‖z‖ < R ∧ h x < 0 ∧ 0 < h y ∧ h z < 0

private theorem twoPts (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (A : Set (Space N))
    (ha : ∀ᵐ x ∂volume, x ∈ A) :
    ∃ x∈A, ∃ y∈A, ‖x‖ < ‖y‖ ∧ h x < 0 ∧ 0 < h y := by
  by_contra! he
  obtain ⟨F,_,hF⟩ := hf.center
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have hm := indices hp hu
  have hz := TF45.oneMoment (by omega : 1 ≤ N) hm.2 (h:=h)
    (noPlateau hn hp hu ht hf) ⟨F,hF⟩ (hf.l2.integrable_mul hh.dom.l2)
    (test_int hm.1 df hh.dom hf.nn) hh.ortho (nullEL hn hp hu ht hf hh).2
    ⟨A,ha,fun x hx y hy hxy hnx hpy => hpy.not_ge (he x hx y hy hxy hnx)⟩
  have hu' := hh.unit
  have e : massL2 h = 0 := by
    rw [← sq_mass]
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [hx]
  linarith

theorem modeTriples (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (ho : S.One h) :
    ∀ A : Set (Space N), (∀ᵐ x ∂volume, x ∈ A) → ∃ R : ℝ, Triple h A R := by
  intro A ha
  obtain ⟨T,hT,ho⟩ := ho
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := twoPts hn hp hu ht hf hh (A ∩ T) (ha.and hT)
  have hz : ∃ z∈A ∩ T, ‖y‖ < ‖z‖ ∧ h z < 0 := by
    by_contra! he
    obtain ⟨F,_,hF⟩ := hf.center
    have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
    have hm := indices hp hu
    have h₁ : Integrable (fun x => f x*h x) volume := hf.l2.integrable_mul hh.dom.l2
    have h₂ := test_int hm.1 df hh.dom hf.nn
    have hv : ∀ u : Profile N, (∫ x, u x*h x) = 0 → (∫ x, u x*(-h) x) = 0 := by
      intro u h'
      simp only [Pi.neg_apply,mul_neg,integral_neg,h',neg_zero]
    have hn' := TF45.oneMoment (by omega : 1 ≤ N) hm.2 (h:= -h)
      (noPlateau hn hp hu ht hf) ⟨F,hF⟩
      (by simp only [Pi.neg_apply,mul_neg]; exact h₁.neg)
      (by simp only [Pi.neg_apply,mul_neg]; exact h₂.neg)
      (hv f hh.ortho) (hv _ (nullEL hn hp hu ht hf hh).2) (by
        have : NeZero N := ⟨by omega⟩
        have hy0 : ∀ᵐ v : Space N ∂volume, ‖v‖ ≠ ‖y‖ := by
          apply ae_iff.mpr
          simpa [Metric.sphere] using Measure.addHaar_sphere (volume : Measure (Space N)) (0:Space N) ‖y‖
        refine ⟨(A ∩ T) ∩ {v | ‖v‖ ≠ ‖y‖}, (ha.and hT).and hy0,?_⟩
        intro u iu v iv huv pu nv
        simp only [Pi.neg_apply,neg_lt_zero,neg_pos] at pu nv
        rcases lt_trichotomy ‖v‖ ‖y‖ with hlt|heq|hgt
        · exact ho u iu.1.2 v iv.1.2 y hy.2 huv hlt pu nv hy'
        · exact iv.2 heq
        exact nv.not_ge (he v iv.1 hgt))
    have hz' : h =ᵐ[volume] 0 := by
      filter_upwards [hn'] with z hz
      simpa using hz
    have hu' := hh.unit
    have e : massL2 h = 0 := by
      rw [← sq_mass]
      apply integral_eq_zero_of_ae
      filter_upwards [hz'] with v hv'
      simp [hv']
    linarith
  obtain ⟨z,hz,hyz,hz'⟩ := hz
  exact ⟨‖z‖+1,x,hx.1,y,hy.1,z,hz.1,hxy,hyz,by linarith,hx',hy',hz'⟩
end TF55
end UnitConjecturesTfcTf055GoodSigns

-- Conjectures.Tfc.Tf055.GoodThreshold
section UnitConjecturesTfcTf055GoodThreshold
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Set
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

private theorem noAtom (hn : 2 ≤ N) {A : Set (Space N)}
    (ha : ∀ᵐ x ∂volume, x ∈ A)
    (hs : ∀ x ∈ A, ∀ y ∈ A, ‖x‖ < ‖y‖ → f y < f x) (a : ℝ) :
    ∀ᵐ x ∂volume, f x ≠ a := by
  by_cases h : ∃ y ∈ A, f y = a
  · obtain ⟨y,hy,rfl⟩ := h
    have : NeZero N := ⟨by omega⟩
    have hy0 : ∀ᵐ v : Space N ∂volume, ‖v‖ ≠ ‖y‖ := by
      apply ae_iff.mpr
      simpa [Metric.sphere] using Measure.addHaar_sphere (volume : Measure (Space N)) (0:Space N) ‖y‖
    filter_upwards [ha,hy0] with x hx he
    rcases lt_or_gt_of_ne he with hlt|hgt
    · exact (hs x hx y hy hlt).ne'
    exact (hs y hy x hx hgt).ne
  exact ha.mono fun x hx e => h ⟨x,hx,e⟩

theorem modeThresholds (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (ho : S.One h) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      (∀ᵐ x ∂volume, 0 ≤ (f x-a)*(f x-b)*(-h) x) ∧
      0 < volume {x | f x ≠ a ∧ f x ≠ b ∧ (-h) x ≠ 0} := by
  obtain ⟨S₀,h₀,hp',hs⟩ := noPlateau hn hp hu ht hf
  obtain ⟨T,hT,no⟩ := ho
  have ho : S.One h := ⟨T,hT,no⟩
  obtain ⟨F,hF,hf'⟩ := hf.center
  let A := S₀ ∩ T ∩ {x | f x = F ‖x‖}
  have ha : ∀ᵐ x ∂volume, x ∈ A := (h₀.and hT).and hf'
  have lt (x) (hx:x∈A) (y) (hy:y∈A) (hl:f x < f y) : ‖y‖ < ‖x‖ := by
    by_contra! he
    exact hl.not_ge ((show f y = F ‖y‖ from hy.2).trans_le
      ((hF (norm_nonneg x) (norm_nonneg y) he).trans_eq (show f x = F ‖x‖ from hx.2).symm))
  obtain ⟨_,x,hx,y,hy,z,hz,hxy,hyz,_,hx',hy',hz'⟩ := modeTriples hn hp hu ht hf hh ho A ha
  let P := {r : ℝ | ∃ v∈A, 0<h v ∧ r=f v}
  have ne : P.Nonempty := ⟨_,y,hy,hy',rfl⟩
  have lo : f z ∈ lowerBounds P := by
    rintro _ ⟨v,hv,hv',rfl⟩
    exact le_of_not_gt fun e => no y hy.1.2 z hz.1.2 v hv.1.2 hyz (lt v hv z hz e) hy' hz' hv'
  have hi : f x ∈ upperBounds P := by
    rintro _ ⟨v,hv,hv',rfl⟩
    exact le_of_not_gt fun e => no v hv.1.2 x hx.1.2 y hy.1.2 (lt x hx v hv e) hxy hv' hx' hy'
  let a := sInf P
  let b := sSup P
  have pa : 0 < a := (hp' z hz.1.1).trans_le (le_csInf ne lo)
  have na := noAtom hn h₀ hs a
  have nb := noAtom hn h₀ hs b
  obtain ⟨_,_,_,u,iu,_,_,_,_,_,_,pu,_⟩ :=
    modeTriples hn hp hu ht hf hh ho (A ∩ {x | f x ≠ a ∧ f x ≠ b}) (ha.and (na.and nb))
  have mem : f u ∈ P := ⟨u,iu.1,pu,rfl⟩
  have ab : a < b := lt_of_le_of_lt (csInf_le ⟨_,lo⟩ mem)
    (lt_of_le_of_ne (le_csSup ⟨_,hi⟩ mem) iu.2.2)
  refine ⟨a,b,pa,ab,?_,?_⟩
  · filter_upwards [ha] with v hv
    rw [Pi.neg_apply]
    rcases lt_trichotomy (h v) 0 with nv|ev|pv
    · apply mul_nonneg _ (neg_nonneg.mpr nv.le)
      by_cases hv₁ : f v ≤ a
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv₁)
          (sub_nonpos.mpr (hv₁.trans ab.le))
      by_cases hv₂ : b ≤ f v
      · exact mul_nonneg (sub_nonneg.mpr (ab.le.trans hv₂)) (sub_nonneg.mpr hv₂)
      obtain ⟨_,⟨j,hj,pj,rfl⟩,ej⟩ := exists_lt_of_csInf_lt ne (lt_of_not_ge hv₁)
      obtain ⟨_,⟨i,hi',pi,rfl⟩,ei⟩ := exists_lt_of_lt_csSup ne (lt_of_not_ge hv₂)
      exact False.elim (no i hi'.1.2 v hv.1.2 j hj.1.2 (lt v hv i hi' ei)
        (lt j hj v hv ej) pi nv pj)
    · simp [ev]
    have vm : f v ∈ P := ⟨v,hv,pv,rfl⟩
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (csInf_le ⟨_,lo⟩ vm))
        (sub_nonpos.mpr (le_csSup ⟨_,hi⟩ vm))) (neg_nonpos.mpr pv.le)
  · by_contra! he
    have ez : ∀ᵐ x ∂volume, ¬(f x ≠ a ∧ f x ≠ b ∧ (-h) x ≠ 0) := by
      apply ae_iff.mpr
      simpa using (nonpos_iff_eq_zero.mp he)
    obtain ⟨_,_,_,v,iv,_,_,_,_,_,_,pv,_⟩ := modeTriples hn hp hu ht hf hh ho
      {x | f x ≠ a ∧ f x ≠ b ∧ ¬(f x ≠ a ∧ f x ≠ b ∧ (-h) x ≠ 0)} (na.and (nb.and ez))
    exact iv.2.2 ⟨iv.1,iv.2.1,neg_ne_zero.mpr pv.ne'⟩
end TF55
end UnitConjecturesTfcTf055GoodThreshold
