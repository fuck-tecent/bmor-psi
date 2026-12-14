import Conjectures.Tfc.Tf055.PackSGap
import Conjectures.Tfc.Tf055.PackNullEL
import Conjectures.Tfc.Tf055.PackNegative

-- Conjectures.Tfc.Tf055.ModeCompact
section UnitConjecturesTfcTf055ModeCompact
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology Tf051Proof
namespace TF55

variable {N : ℕ} {p t : ℝ} {f : Profile N}

private lemma shiftMode {g V : Profile N} (hm : MemLp g 2 volume) (hn : massL2 g = 1)
    (hi : Integrable (fun x => V x*g x^2) volume) (C : ℝ) :
    Integrable (fun x => (V x+C)*g x^2) volume ∧
      (∫ x,(V x+C)*g x^2) = (∫ x,V x*g x^2)+C := by
  simp only [massL2,lebesgue,sq_abs] at hn
  simp only [add_mul]
  refine ⟨hi.add (hm.integrable_sq.const_mul C),?_⟩
  rw [integral_add hi (hm.integrable_sq.const_mul C),integral_const_mul,hn,mul_one]

theorem modeCompact (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) {h : ℕ → Profile N} {e : ℕ → ℝ} (te : Tendsto e atTop (𝓝 0))
    (hh : ∀ i, MemLp (h i) 2 volume ∧ massL2 (h i)=1 ∧ S.One (h i) ∧
      FiniteNearForm (h i) ∧ Integrable (fun x=>pot p t f x*h i x^2) volume ∧
      (∫ x,pot p t f x*h i x^2) ≤ e i+criticalForm (h i))
    (ho : Tendsto (fun i=>Dot042.dot f (h i)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Profile N,
      TF45.Strong (h ∘ φ) v ∧ Mode p t f v ∧ S.One v := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  obtain ⟨c,C,hc,_,hg⟩ := potGrowth hn hp hu ht hf
  obtain ⟨hm,hmu⟩ := indices hp hu
  have hq : (N:ℝ) < (N:ℝ)/(2/p-1) :=
    (lt_div_iff₀ (sub_pos.mpr hm)).mpr (by nlinarith)
  let V := fun x => pot p t f x + C
  have hv : ∀ᵐ x ∂volume,c*(1+‖x‖)^((N:ℝ)/(2/p-1)-(N:ℝ)) ≤ V x :=
    hg.mono fun _ hx => sub_le_iff_le_add.mp hx.1
  have step (i : ℕ) : TF45.Test 0 (e i+C) V (h i) := by
    obtain ⟨hh',hh1,_,hnear,hi,hle⟩ := hh i
    obtain ⟨ii,ie⟩ := shiftMode hh' hh1 hi C
    refine ⟨le_rfl,hN,hh',hh1,ii,fun _ => ⟨hnear,?_⟩,fun h' => (lt_irrefl _ h').elim⟩
    unfold V
    rw [ie]
    linarith
  have te' : Tendsto (fun i => e i+C) atTop (𝓝 C) := by simpa using te.add_const C
  obtain ⟨φ,hφ,v,hs,hnf,hi,hb⟩ := TF45.recover (W:=fun _=>V) (V:=V)
    (show 1 ≤ N by omega) (sub_pos.mpr hq) hc tendsto_const_nhds te' (fun _=>hv)
    (.of_forall fun _ => tendsto_const_nhds) step
  refine ⟨φ,hφ,v,hs,?_,S.oneStrong (fun i => (hh (φ i)).2.2.1) hs⟩
  have hor : Dot042.dot f v=0 :=
    tendsto_nhds_unique (TF45.strongPair hf.l2 (fun i => (hh (φ i)).1) hs)
      (ho.comp hφ.tendsto_atTop)
  have iv : Integrable (fun x=>pot p t f x*v x^2) volume := by
    apply (hi.sub (hs.mem.integrable_sq.const_mul C)).congr
    filter_upwards with x
    simp only [V,Pi.sub_apply]
    ring
  obtain ⟨hd,_,hl⟩ := stable hn hp hu ht hf hs.mem hor hnf iv
  refine ⟨hd,hs.unit,hor,iv,le_antisymm ?_ ?_⟩
  · unfold V at hb
    rw [(shiftMode hs.mem hs.unit iv C).2] at hb
    linarith
  · have cp := coef_pos N hp hu ht
    exact sub_nonneg.mp ((show 0 ≤ 2/p*coef N p t*(Dot042.testPair (2/p) f v)^2
      by positivity).trans hl)
end TF55
end UnitConjecturesTfcTf055ModeCompact

-- Conjectures.Tfc.Tf055.SPenalty
section UnitConjecturesTfcTf055SPenalty
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55.S
open Dot042 (Domain mixed dot)
variable {N : ℕ} {p t δ e ℓ : ℝ} {f g h w n : Profile N}

variable {P : ℝ → ℝ}

theorem direct (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g) :
    ∃ (w : Profile N) (δ : ℝ), 0<δ ∧ Direction p t f g w δ ∧ 0<dot f w := by
  have hk := modeKernel hn hp hu ht hf hg.1
  obtain ⟨w,d,hd,hw,hw1,rw,wo,po,cw,neg⟩ := negative hn hp hu ht hf hg hk
  refine ⟨w,d,hd,⟨hw,hw1,rw,wo,cw,?_,neg⟩,po⟩
  convert hk w hw cw using 1
  · apply integral_congr_ae
    filter_upwards with x
    ring
  · unfold mixed
    rw [add_comm w g]
    ring

theorem penalty (hh : MemLp h 2 volume) (pm : Continuous P) (pb : ∀ r,0≤P r ∧ P r≤1) :
    Integrable (fun x=>P ‖x‖*h x^2) volume ∧ 0 ≤ (∫ x,P ‖x‖*h x^2) := by
  refine ⟨hh.integrable_sq.mono' (((pm.comp continuous_norm).aestronglyMeasurable).mul
    (hh.aestronglyMeasurable.pow 2)) ?_, integral_nonneg fun x => mul_nonneg (pb _).1 (sq_nonneg _)⟩
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (pb _).1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (pb _).2

theorem peel (hh : MemLp h 2 volume) (pm : Continuous P) (pb : ∀ r,0≤P r ∧ P r≤1)
    (hi : Integrable (fun x=>addPot p t f ℓ P x*h x^2) volume) :
    Integrable (fun x=>pot p t f x*h x^2) volume ∧
    (∫ x,addPot p t f ℓ P x*h x^2) = (∫ x,pot p t f x*h x^2)+ℓ*(∫ x,P ‖x‖*h x^2) := by
  have hj := (penalty hh pm pb).1.const_mul ℓ
  have hk : Integrable (fun x=>pot p t f x*h x^2) volume := by
    refine (hi.sub hj).congr ?_
    filter_upwards with x
    simp only [Pi.sub_apply,addPot]
    ring
  exact ⟨hk, by simp only [addPot,add_mul,mul_assoc ℓ,integral_add hk hj,integral_const_mul]⟩

theorem scaledDot (d : ℝ) (f h : Profile N) :
    dot (fun x=>d*f x) h = d * dot f h := by
  simp only [dot,mul_assoc,integral_const_mul]

theorem lowPenalty (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) {d:ℝ} (hd : 0<d) (lp : 0<ℓ)
    (pm : Continuous P) (pb : ∀ r,0≤P r ∧ P r≤1) :
    TF45.NonnegOn (fun x=>d*f x) (addPot p t f ℓ P) := by
  obtain ⟨D,_,hD⟩ := rank hn hp hu ht
  intro h hh _ h0 hn' hi
  change dot (fun x=>d*f x) h = 0 at h0
  rw [scaledDot] at h0
  obtain ⟨i,eq⟩ := peel hh pm pb hi
  have hx := hD hf hh hn' i
  rw [(mul_eq_zero.mp h0).resolve_left hd.ne',zero_pow (by decide : 2≠0),mul_zero,add_zero] at hx
  rw [eq]
  exact hx.trans (le_add_of_nonneg_right (mul_nonneg lp.le (penalty hh pm pb).2))

end TF55.S
end
end UnitConjecturesTfcTf055SPenalty

-- Conjectures.Tfc.Tf055.SSelect
section UnitConjecturesTfcTf055SSelect
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
open Tf051Proof
namespace TF55.S
open Dot042 (Domain mixed dot)
variable {N : ℕ} {p t δ e ℓ : ℝ} {f g h w n : Profile N}

variable {P : ℝ → ℝ} {b D : ℝ}

theorem passBound {u : ℕ→Profile N} (pm : Continuous P) (pb : ∀ r,0≤P r ∧ P r≤1)
    (hm : ∀i,MemLp (u i) 2 volume) (hs : TF45.Strong u h)
    (bd : ∀ i,(∫ x,P ‖x‖ * u i x^2) ≤ b) : (∫ x,P ‖x‖*h x^2) ≤ b := by
  let k := fun x => P ‖x‖*h x
  have hk : MemLp k 2 volume := by
    refine hs.mem.mono (((pm.comp continuous_norm).aestronglyMeasurable).mul
      hs.mem.aestronglyMeasurable) ?_
    filter_upwards with x
    unfold k
    rw [norm_mul,Real.norm_of_nonneg (pb _).1]
    exact mul_le_of_le_one_left (norm_nonneg (h x)) (pb ‖x‖).2
  have t := ((TF45.strongPair hk hm hs).const_mul 2).sub_const (∫ x,P ‖x‖*h x^2)
  have eq : (∫ x,k x*h x)=(∫ x,P ‖x‖*h x^2) := by simp only [k,sq,mul_assoc]
  rw [eq,show ∀ x:ℝ,2*x-x=x by intro; ring] at t
  apply le_of_tendsto t
  filter_upwards with i
  refine le_trans ?_ (bd i)
  have hi : Integrable (fun x => 2*(k x*u i x)) volume :=
    (hk.integrable_mul (hm i)).const_mul _
  rw [←integral_const_mul,←integral_sub hi (penalty hs.mem pm pb).1]
  apply integral_mono (hi.sub (penalty hs.mem pm pb).1) (penalty (hm i) pm pb).1
  intro x
  simp only [Pi.sub_apply,k]
  linarith only [mul_nonneg (pb ‖x‖).1 (sq_nonneg (h x-u i x))]

theorem pickStep (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hg : Model p t f g) (hw : Direction p t f g w δ)
    (hd : 0<δ) (hwf : 0<dot f w) (ep : 0<e) (de : e<δ/8)
    (lp : 0<ℓ) (ld : ℓ<δ/8) (lo : ℓ≤1)
    (pm : Continuous P) (pb : ∀ r,0≤P r ∧ P r≤1)
    (pg : ℓ*(∫ x,P ‖x‖*g x^2) ≤ e/16) :
    ∃ v:Profile N, radial v ∧ (dot f v)^2 ≤ (8*(dot f w)^2/δ)*e ∧
      MemLp v 2 volume ∧ massL2 v=1 ∧ One v ∧ FiniteNearForm v ∧
      Integrable (fun x=>pot p t f x*v x^2) volume ∧
      (∫ x,pot p t f x*v x^2) + ℓ*(∫ x,P ‖x‖*v x^2) ≤ e+criticalForm v := by
  let n := fun x => (dot f w)⁻¹*f x
  have nr : radial n := by
    obtain ⟨U,_,he⟩ := hf.center
    exact ⟨fun r => (dot f w)⁻¹*U r,he.mono fun x hx=>congrArg ((dot f w)⁻¹*·) hx⟩
  have nw : dot n w = 1 := (scaledDot _ f w).trans (inv_mul_cancel₀ hwf.ne')
  obtain ⟨v,hv,nv,ov,rv,bd,fn,hi,le⟩ := pick hn hp hu ht hf hg hw
    (hf.l2.const_mul _) nr nw hd ep de lp ld lo pm pb pg
    (lowPenalty hn hp hu ht hf (inv_pos.mpr hwf) lp pm pb)
  obtain ⟨iv,eq⟩ := peel hv pm pb hi
  refine ⟨v,rv,?_,hv,nv,ov,fn,iv,eq.symm.trans_le le⟩
  rw [scaledDot,mul_pow,inv_pow] at bd
  field_simp at bd ⊢
  linarith only [bd]

end TF55.S
end
end UnitConjecturesTfcTf055SSelect
