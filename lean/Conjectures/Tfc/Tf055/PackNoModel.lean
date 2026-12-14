import Conjectures.Tfc.Tf055.PackForceEq
import Conjectures.Tfc.Tf055.PackCapture
import Conjectures.Tfc.Tf055.PackSApprox

-- Conjectures.Tfc.Tf055.ForceSmall
section UnitConjecturesTfcTf055ForceSmall
open MeasureTheory TfcTf000 AlphaZero CriticalProfile Filter Topology Tf051Proof
open Dot042 (Domain mixed dot)
namespace TF55
variable {N : ℕ} {p t q B a b k η : ℝ} {f : Profile N}

private lemma forceWeak {τ j ε : ℝ} {d r : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hd : Domain (2/p) d) (hb : ∀ᵐ x ∂volume, |d x| ≤ 1*f x)
    (he : Forced p t τ j f d r) (hr : ∀ᵐ x ∂volume, |r x| ≤ ε)
    (hm : AEStronglyMeasurable r volume) (hq : (N:ℝ)<q)
    (hd' : ∀ᵐ x ∂volume, |k*d x| ≤ wt q x)
    (hw : ∀ᵐ x ∂volume, a*(wt N x/wt q x)-b ≤ pot p t f x)
    (hs : ∀ᵐ x ∂volume, |k*(j*f x+τ*source p f x+f x^(2/p-1)*r x)| ≤ η*wt N x) :
    WeakBound (2/p) q a b η (fun x=>k*d x) := by
  intro g hg gp
  let u := fun x => k*d x
  have du : Domain (2/p) u := hd.scale k
  obtain ⟨_,in',_,iw⟩ := testInt hq du.l2 hg.l2 hd' (gp.mono fun _ e=>⟨e.1,e.2.1⟩)
  have idg : Integrable (fun x=>u x*g x) volume := du.l2.integrable_mul hg.l2
  have eq : mixed u g = k*mixed d g := by
    obtain ⟨ml,mu⟩ := indices hp hu
    have hh := Dot042.mixed_diff (by omega) (zero_lt_one.trans ml) mu du hd hd hg
      (t:=k-1) (by intro x; unfold u; ring)
    linarith
  obtain ⟨is',ip',_⟩ := forceInt hn hp hu ht hf hg
  have ir : Integrable (fun x=>f x^(2/p-1)*r x*g x) volume := by
    refine (ip'.mul_bdd (c:=ε) hm (by simpa only [Real.norm_eq_abs] using hr)).congr ?_
    filter_upwards with x
    ring
  have ig : Integrable (fun x=>f x*g x) volume := hf.l2.integrable_mul hg.l2
  have i0 := (forcePot hn hp hu ht hf hg hd.l2 hb).1
  let F := fun x => pot p t f x*d x*g x+j*(f x*g x)+τ*(source p f x*g x)+f x^(2/p-1)*r x*g x
  have i1 : Integrable (fun x=>pot p t f x*d x*g x+j*(f x*g x)) volume :=
    i0.add (ig.const_mul _)
  have i2 : Integrable (fun x=>pot p t f x*d x*g x+j*(f x*g x)+τ*(source p f x*g x)) volume :=
    i1.add (is'.const_mul _)
  have i3 : Integrable F volume := i2.add ir
  have e3 : (∫ x,F x) = mixed d g := by
    unfold F
    rw [integral_add i2 ir,integral_add i1 (is'.const_mul _),integral_add i0 (ig.const_mul _),
      integral_const_mul,integral_const_mul,he g hg]
    rfl
  have i4 : Integrable (fun x => k*F x+b*(u x*g x)) volume :=
    (i3.const_mul _).add (idg.const_mul _)
  have le : (∫ x,a*(wt N x / wt q x*u x*g x)) ≤
      ∫ x,k*F x+b*(u x*g x)+η*(wt N x*g x) := by
    apply integral_mono_ae (iw.const_mul _) (i4.add (in'.const_mul _))
    filter_upwards [gp,hs,hw] with x hx sx wx
    unfold F u
    rcases hx.1.eq_or_lt with hz|hz
    · simp [←hz]
    have l := mul_le_mul_of_nonneg_right wx (mul_nonneg (hx.2.2 hz) hz.le)
    have s := mul_le_mul_of_nonneg_right (abs_le.mp sx).1 hz.le
    simp only [Pi.add_apply]
    linarith only [l,s]
  rw [integral_const_mul,integral_add i4 (in'.const_mul _),
    integral_add (i3.const_mul _) (idg.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,e3,←eq] at le
  exact le

private lemma forceError {A τ j ε : ℝ} (ha : 0<A)
    {s f z r w : ℝ} (hf : 0<f) (hw : 0<w)
    (fb : f ≤ B*w) (fp : f^s ≤ B^s*w) (sf : |z| ≤ A*f^s) (hr : |r| ≤ ε)
    (he : |k| * (|j| * B+|τ| * (A*B^s)+B^s*ε) ≤ η) :
    |k*(j*f+τ*z+f^s*r)| ≤ η*w := by
  rw [abs_mul]
  calc
    _ ≤ |k| * (|j*f|+|τ*z|+|f^s*r|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ |k| * (|j| * (B*w)+|τ| * (A*(B^s*w))+B^s*w*ε) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hf,abs_of_pos (Real.rpow_pos_of_pos hf _)]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left fb (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (sf.trans (mul_le_mul_of_nonneg_left fp ha.le)) (abs_nonneg _)))
        (mul_le_mul fp hr (abs_nonneg _) ((Real.rpow_pos_of_pos hf _).le.trans fp))) (abs_nonneg _)
    _ = |k| * (|j| * B+|τ| * (A*B^s)+B^s*ε)*w := by ring
    _ ≤ η*w := mul_le_mul_of_nonneg_right he hw.le

theorem forceSmall (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) {d r : ℕ → Profile N} {τ j ε : ℕ → ℝ}
    (hd : ∀ i, Domain (2/p) (d i)) (hb : ∀ i, ∀ᵐ x ∂volume, |d i x| ≤ 1*f x)
    (he : ∀ i, Forced p t (τ i) (j i) f (d i) (r i))
    (hr : ∀ i, ∀ᵐ x ∂volume, |r i x| ≤ ε i)
    (hm : ∀ i, AEStronglyMeasurable (r i) volume)
    (tτ : Tendsto τ atTop (𝓝 0)) (tj : Tendsto j atTop (𝓝 0))
    (tε : Tendsto ε atTop (𝓝 0)) (td : Tendsto (fun i=>massL2 (d i)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ i in atTop, ∀ᵐ x ∂volume, |d i x| ≤ δ*f x := by
  obtain ⟨ml,mu⟩ := indices hp hu
  let q := (N:ℝ)/(2/p-1)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hq : (N:ℝ)<q := (lt_div_iff₀ (sub_pos.mpr ml)).mpr (by nlinarith)
  obtain ⟨l,B,lpos,bpos,bb⟩ := twoSided hn hp hu ht |J t f|
  have bf := bb t f ⟨by linarith,by linarith,hf,le_rfl⟩
  obtain ⟨A,ap,hs⟩ := forceBound hn hp hu ht hf
  obtain ⟨a,b,ha,hb',hh⟩ := potGrowth hn hp hu ht hf
  have hw : ∀ᵐ x ∂volume, a*(wt N x/wt q x)-b ≤ pot p t f x := by
    filter_upwards [hh] with x hx
    unfold wt
    rw [← Real.rpow_sub (by positivity : 0<1+‖x‖),show -(N:ℝ)- -q=q-N by ring]
    exact hx.1
  have side (k : ℝ) (hk : |k|=B⁻¹) :
      ∀ᶠ i in atTop, ∀ᵐ x ∂volume, k*d i x ≤ (δ*l/B)*wt q x := by
    let u := fun i x => k*d i x
    have du (i) : Domain (2/p) (u i) := (hd i).scale k
    have bd (i) : ∀ᵐ x ∂volume, |u i x| ≤ wt q x := by
      filter_upwards [hb i,bf] with x hx hy
      unfold u
      rw [abs_mul,hk,inv_mul_le_iff₀ bpos]
      rw [one_mul] at hx
      exact hx.trans hy.2
    have tu : Tendsto (fun i => massL2 (u i)) atTop (𝓝 0) := by
      have t := td.const_mul (k^2)
      rw [mul_zero] at t
      exact t.congr (fun i => (P2Mass.massL2_amplitude k (d i)).symm)
    apply relative hn ml mu hq ha hb' du bd tu _ (by positivity)
    intro η hp'
    have tl : Tendsto (fun i => |k| * (|j i| * B+|τ i| * (A*B^(2/p-1))+B^(2/p-1)*ε i))
        atTop (𝓝 0) := by
      simpa only [abs_zero,zero_mul,mul_zero,add_zero] using
        (((tj.abs.mul_const B).add (tτ.abs.mul_const (A*B^(2/p-1)))).add
          (tε.const_mul (B^(2/p-1)))).const_mul |k|
    filter_upwards [tl.eventually (gt_mem_nhds hp')] with i hi
    refine forceWeak hn hp hu ht hf (hd i) (hb i) (he i) (hr i) (hm i) hq (bd i) hw ?_
    filter_upwards [bf,hs,hr i] with x hx hz hy
    have pos := (mul_pos lpos (wt_pos q x)).trans_le hx.1
    refine forceError ap pos (wt_pos N x) (hx.2.trans ?_) ?_ hz hy hi.le
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+‖x‖) (neg_le_neg hq.le)) bpos.le
    have hl := Real.rpow_le_rpow pos.le hx.2 (sub_pos.mpr ml).le
    rw [Real.mul_rpow bpos.le (wt_pos _ _).le] at hl
    have ewt : (wt q x)^(2/p-1)=wt N x := by
      unfold wt q
      rw [←Real.rpow_mul (by positivity : 0 ≤ 1+‖x‖),neg_mul,div_mul_cancel₀ _ (sub_pos.mpr ml).ne']
    rwa [ewt] at hl
  filter_upwards [side B⁻¹ (abs_of_pos (inv_pos.mpr bpos)),
    side (-B⁻¹) (by rw [abs_neg,abs_of_pos (inv_pos.mpr bpos)])] with i ih il
  filter_upwards [ih,il,bf] with x up lo hx
  rw [neg_mul,←mul_neg] at lo
  rw [inv_mul_le_iff₀ bpos,←mul_assoc,mul_div_cancel₀ _ bpos.ne',mul_assoc] at up lo
  exact abs_le.mpr ⟨neg_le.mp (lo.trans (mul_le_mul_of_nonneg_left hx.1 hδ.le)),
    up.trans (mul_le_mul_of_nonneg_left hx.1 hδ.le)⟩
end TF55
end UnitConjecturesTfcTf055ForceSmall

-- Conjectures.Tfc.Tf055.NoModel
section UnitConjecturesTfcTf055NoModel
open Filter Topology
namespace TF55

theorem noModel {ι : Type} [TopologicalSpace ι] {U : Submodule ℝ (Bundle ι)} {C : ℝ}
    {R : State ι → Rem ι}
    (hb : ∀ w ∈ U, ‖w.1‖ ≤ C*‖(w.1.1,w.1.2.1,w.2.2)‖)
    (hr : AnalyticAt ℝ R 0) (hd : HasFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0) :
    ∀ᶠ z in 𝓝 ((0,0) : State ι × State ι), ∀ s s' : ℝ,
      (z.1,s,R z.1) ∈ U → (z.2,s',R z.2) ∈ U →
      z.1.1 = z.2.1 → z.1.2.1 = z.2.2.1 → z.1 = z.2 := by
  have hs : HasStrictFDerivAt R (0 : State ι →L[ℝ] Rem ι) 0 := by
    rw [←hd.fderiv]
    exact hr.hasStrictFDerivAt
  filter_upwards [hs.isLittleO.bound (show 0 < 1 / (|C|+1) by positivity)] with z h
  intro s s' hx hy hp hq
  have he := hb _ (U.sub_mem hx hy)
  change ‖z.1-z.2‖ ≤ C*‖(z.1.1-z.2.1,z.1.2.1-z.2.2.1,R z.1-R z.2)‖ at he
  simp only [hp,hq,sub_self,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at he
  simp only [zero_apply,sub_zero,one_div,inv_mul_eq_div] at h
  have hh := (le_div_iff₀ (by positivity : 0 < |C|+1)).mp h
  have hz : ‖R z.1-R z.2‖ ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (R z.1-R z.2))]
  rw [le_antisymm hz (norm_nonneg _),mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

end TF55
end UnitConjecturesTfcTf055NoModel
