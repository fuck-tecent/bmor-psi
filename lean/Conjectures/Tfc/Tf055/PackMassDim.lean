import Conjectures.Tfc.Tf055.PackMassSign
import Conjectures.Tfc.Tf055.PackNullDecay

-- Conjectures.Tfc.Tf055.GoodMass
section UnitConjecturesTfcTf055GoodMass
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof Set Filter Topology
open Dot042 (test_int Domain)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h : Profile N}

private theorem boundedWitness (hi : Integrable h volume) (he : (∫ x, h x) < 0)
    (hw : ∀ A : Set (Space N), (∀ᵐ x ∂volume, x ∈ A) → ∃ R : ℝ, Triple h A R) :
    ∃ R : ℝ, 0<R ∧ (∫ x in Metric.ball (0:Space N) R, h x)<0 ∧
      ∀ A : Set (Space N), (∀ᵐ x ∂volume, x∈A) → Triple h A R := by
  have hb := tendsto_setIntegral_of_monotone (s:=fun n : ℕ => Metric.ball (0:Space N) n)
    (fun _ => measurableSet_ball) (fun _ _ h => Metric.ball_subset_ball (Nat.cast_le.mpr h))
    hi.integrableOn
  rw [Metric.iUnion_ball_nat,setIntegral_univ] at hb
  by_contra! hbad
  have step (n : ℕ) : ∃ A : Set (Space N), (∀ᵐ x ∂volume, x∈A) ∧
      (0 < (n:ℝ) → (∫ x in Metric.ball (0:Space N) n,h x) < 0 → ¬Triple h A n) := by
    by_cases h : 0 < (n:ℝ) ∧ (∫ x in Metric.ball (0:Space N) n,h x) < 0
    · obtain ⟨A,ha,hA⟩ := hbad n h.1 h.2
      exact ⟨A,ha,fun _ _ => hA⟩
    exact ⟨univ,Eventually.of_forall fun _ => mem_univ _,fun a b => False.elim (h ⟨a,b⟩)⟩
  choose A ha bad using step
  obtain ⟨R,x,hx,y,hy,z,hz,xy,yz,zr,nx,py,nz⟩ := hw {x | ∀ n, x∈A n} (ae_all_iff.mpr ha)
  obtain ⟨n,hn,hn'⟩ := ((hb.eventually (gt_mem_nhds he)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max 0 R)))).exists
  exact bad n ((le_max_left _ _).trans_lt hn') hn
    ⟨x,hx n,y,hy n,z,hz n,xy,yz,zr.trans ((le_max_right _ _).trans_lt hn'),nx,py,nz⟩

theorem goodMass (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Mode p t f h) (ho : S.One h) :
    (∫ x, f x*Real.log (f x)*h x) ≠ 0 ∧
    ∃ R : ℝ, 0<R ∧ (∫ x in Metric.ball (0:Space N) R,h x)<0 ∧
      ∀ A : Set (Space N), (∀ᵐ x ∂volume,x ∈ A) → Triple h A R := by
  obtain ⟨a,b,ha,hb,sign,nz⟩ := modeThresholds hn hp hu ht hf hh ho
  obtain ⟨hk,hz⟩ := nullEL hn hp hu ht hf hh
  obtain ⟨_,_,hpos,B,hB⟩ := stableData hn hp hu ht hf hh.dom.l2 hh.dom.near hh.cost
  have hi := nullInt hn hp hu ht hf hh hk
  obtain ⟨hm,hmu⟩ := indices hp hu
  have df : Domain (2/p) f := ⟨hf.lm,hf.l2,hf.near⟩
  have i₁ : Integrable (fun x => f x*(-h) x) volume := hf.l2.integrable_mul hh.dom.l2.neg
  have i₂ : Integrable (fun x => f x^(2/p-1)*(-h) x) volume := by
    simp only [Pi.neg_apply,mul_neg]
    exact (test_int hm df hh.dom hf.nn).neg
  have i₃ : Integrable (fun x => f x*Real.log (f x)*(-h) x) volume := by
    simp only [Pi.neg_apply,mul_neg]
    exact (logProdInt hm hmu df hh.dom (hpos.and hB |>.mono fun x hx =>
      (abs_of_pos hx.1).trans_le hx.2)).neg
  have z₁ : (∫ x,f x*(-h) x) = 0 := by
    simp only [Pi.neg_apply,mul_neg,integral_neg,neg_eq_zero]
    exact hh.ortho
  have z₂ : (∫ x,f x^(2/p-1)*(-h) x) = 0 := by
    simp only [Pi.neg_apply,mul_neg,integral_neg,neg_eq_zero]
    exact hz
  have h₁ := transverse hmu ha hb hpos sign nz i₁ i₂ i₃ z₁ z₂
  have h₂ := massSign hm hmu ha hb hpos sign nz i₁ i₂ hi.neg z₁ z₂
  simp only [Pi.neg_apply,mul_neg,integral_neg,neg_pos] at h₁ h₂
  exact ⟨h₁.ne,boundedWitness hi h₂ (modeTriples hn hp hu ht hf hh ho)⟩

end TF55
end UnitConjecturesTfcTf055GoodMass

-- Conjectures.Tfc.Tf055.MassDim
section UnitConjecturesTfcTf055MassDim
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Tf051Proof
open Dot042 (Domain dot perturb mixed)
namespace TF55
variable {N : ℕ} {p t : ℝ} {f h g : Profile N}

/-- Normalizing a nontrivial combination preserves the zero mode equation. -/
private theorem unitCombination (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hh : Model p t f h) (hg : Model p t f g)
    (s : ℝ) (hm : 0 < massL2 (perturb h g s)) :
    ∃ c : ℝ, Model p t f (fun x => c*perturb h g s x) := by
  let v := perturb h g s
  have hn' : 1 ≤ N := by omega
  have h1 := zero_lt_one.trans (indices hp hu).1
  have h2 := (indices hp hu).2
  have dv : Domain (2/p) v := hh.1.dom.add (hg.1.dom.scale s)
  have od : dot f v = 0 := by
    unfold v
    rw [nullDot hf.l2 hh.1 hg.1.dom.l2,hg.1.ortho,mul_zero]
  have sym : mixed g h = mixed h g := by
    rw [mixed,mixed,add_comm g]
    ring
  obtain ⟨iv,eq⟩ := rankSquareExpand s hh.1.cost hg.1.cost
    (modeCross hg.1 hh.1.dom.l2 hh.1.cost)
  rw [hh.1.eq,hg.1.eq,modeKernel hn hp hu ht hf hg.1 h hh.1.dom hh.1.cost,sym,
    ← Dot042.energy_expand hn' h1 h2 hh.1.dom hg.1.dom] at eq
  let c := (Real.sqrt (massL2 v))⁻¹
  let w : Profile N := fun x => c*v x
  have ew : (fun x => pot p t f x*w x^2) = fun x => c^2*(pot p t f x*v x^2) := by
    ext x
    unfold w
    ring
  have hw : Mode p t f w := by
    refine ⟨dv.scale c,?_,?_,?_,?_⟩
    · change massL2 (P2Mass.amplitude c v) = 1
      rw [P2Mass.massL2_amplitude]
      unfold c
      rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
    · rw [show dot f w = c*dot f v by
        simp only [dot,w,mul_left_comm (f _) c, integral_const_mul],od,mul_zero]
    · rw [ew]
      exact iv.const_mul _
    · rw [ew,integral_const_mul,show w = (fun x => c * v x) from rfl,
        Dot042.energy_scale hn' h1 h2 dv]
      exact congrArg (c^2 * ·) eq
  refine ⟨c,hw,?_,nullDecay hn hp hu ht hf hw (modeKernel hn hp hu ht hf hw)⟩
  obtain ⟨H,hH⟩ := hh.2.1
  obtain ⟨G,hG⟩ := hg.2.1
  refine ⟨fun r => c*(H r+s*G r),?_⟩
  filter_upwards [hH,hG] with x hx gx
  simp only [perturb,Pi.add_apply,P2Mass.amplitude,hx,gx]

theorem massDim (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f)
    (massNonzero : ∀ v : Profile N, Model p t f v → (∫ x,v x) ≠ 0)
    (hh : Model p t f h) (hg : Model p t f g) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ᵐ x ∂volume, h x = a*g x := by
  let a := (∫ x,h x)/(∫ x,g x)
  let v := perturb h g (-a)
  have gn := massNonzero g hg
  have hi := nullInt hn hp hu ht hf hh.1 (modeKernel hn hp hu ht hf hh.1)
  have gi := nullInt hn hp hu ht hf hg.1 (modeKernel hn hp hu ht hf hg.1)
  have mv : massL2 v = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    by_contra! hpv
    obtain ⟨c,hc⟩ := unitCombination hn hp hu ht hf hh hg (-a) hpv
    apply massNonzero _ hc
    simp only [perturb,Pi.add_apply,P2Mass.amplitude]
    rw [integral_const_mul,integral_add hi (gi.const_mul (-a)),integral_const_mul]
    unfold a
    rw [neg_mul,div_mul_cancel₀ _ gn,add_neg_cancel,mul_zero]
  have dv : Domain (2/p) v := hh.1.dom.add (hg.1.dom.scale (-a))
  have iv : Integrable (fun x => |v x|^2) volume := dv.l2.abs.integrable_sq
  have hv : ∀ᵐ x ∂volume, |v x|^2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) iv).mp mv
  refine ⟨a,div_ne_zero (massNonzero h hh) gn,?_⟩
  filter_upwards [hv] with x hx
  have hev : v x = 0 := by simpa using hx
  simpa only [v,perturb,Pi.add_apply,P2Mass.amplitude,neg_mul,←sub_eq_add_neg,
    sub_eq_zero] using hev

theorem massMoment (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f)
    (massNonzero : ∀ v : Profile N, Model p t f v → (∫ x,v x) ≠ 0)
    (ho : ∃ g : Profile N, Model p t f g ∧ S.One g) (hh : Model p t f h) :
    (∫ x,f x*Real.log (f x)*h x) ≠ 0 := by
  obtain ⟨g,hg,hgo⟩ := ho
  obtain ⟨a,ha,he⟩ := massDim hn hp hu ht hf massNonzero hh hg
  have hi : (∫ x,f x*Real.log (f x)*h x) = a*(∫ x,f x*Real.log (f x)*g x) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,mul_left_comm]
  rw [hi]
  exact mul_ne_zero ha (goodMass hn hp hu ht hf hg.1 hgo).1

end TF55
end UnitConjecturesTfcTf055MassDim
