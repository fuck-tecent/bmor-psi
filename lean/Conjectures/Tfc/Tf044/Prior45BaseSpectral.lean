import Conjectures.Tfc.Tf044.Prior45Radial
import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45BaseIndex

-- Adapted from Goldbach Proofs Tf045.BaseTwo (Apache-2.0).
section Prior45BaseTwo
-- Adapted from Goldbach Proofs Tf011SmoothTests (Apache-2.0), two-moment argument.
noncomputable section
open MeasureTheory TfcTf000 Filter Set Topology Real
open MeasureTheory renaming volume → dv
namespace N11
lemma two {P:Parameters} {u v:R→R}
  (U:Slide015.Full P u v) (hw:Wt P.N P.alpha (wt P.p P.q u))
  (Q:2<P.q) {f:H P.N} (O:One f)
  (h:Moment P.p P.q u f (2-P.p)) (k:Moment P.p P.q u f (P.q-P.p)):f=0:=by
 have:NeZero P.N:=⟨Nat.ne_of_gt hw.dim⟩
 obtain ⟨S,hS,hord⟩:=O
 let m (x:X P.N):=u ‖x‖^(P.q-2)
 have pos (x:X P.N):=U.pos ‖x‖ (nN x)
 have mp (x):0< m x:=rP (pos x) _
 have mm {x y:X P.N} (xy:‖x‖<‖y‖):m y< m x:=
  Real.rpow_lt_rpow (pos y).le (U.anti (nN x) (nN y) xy) (sp Q)
 let s:=insert 0 (m '' {x | x∈S∧f.val x<0})
 let c:=sSup s
 have hi:BddAbove s:=by
  refine ⟨m 0,?_⟩
  rintro _ (rfl | ⟨x,_,rfl⟩)
  ·exact (mp _).le
  ·exact rle (pos x).le
    (U.profile_anti (nN _) (nN _) (by simp)) (snn0 Q.le)
 have M:∀ᵐ x∂dv,m x≠c:=by
  by_cases E:∃y,m y=c
  ·obtain ⟨y,Y⟩:=E
   have ha:∀ᵐ x∂dv,x∉Metric.sphere (0:X P.N) ‖y‖:=
    ae_iff.mpr (by simpa only[not_not,ofPred_mem_eq]using Measure.addHaar_sphere dv (0:X P.N) ‖y‖)
   filter_upwards[ha]with x hx h
   rw[←Y]at h
   simp only[Metric.mem_sphere,dZ]at hx
   exact hx (le_antisymm
    (lngt fun h'=>(mm h').ne h) (lngt fun h'=>(mm h').ne h.symm))
  ·exact Eventually.of_forall fun x hx=>E ⟨x,hx⟩
 let A (x:X P.N):=u ‖x‖^(2-P.p)*√(wt P.p P.q u ‖x‖)
 have ap (x):0<A x:=mP (rP (pos x) _)
  (Real.sqrt_pos.mpr (hw.pos _ (nN _)))
 have e:(fun x=> m x*(A x*f.val x))=
   fun x=>u ‖x‖^(P.q-P.p)*√(wt P.p P.q u ‖x‖)*f.val x:=by
  funext x
  simp only[m,A,←mA,←rA (pos x)]
  rw[show P.q-2+(2-P.p)=P.q-P.p by ring]
 have Z:=Conjectures.Tfc.SharedTwoMomentCrossing dv (fun x=>A x*f.val x) m c
  h.1 (by rw[e];exact k.1) (by
   filter_upwards[hS,M]with x hx E
   refine ⟨fun h'=> mD (ap x).le ?_,
    fun h'=> mN (ap x).le ?_,fun ha=>(E ha).elim⟩
   ·by_contra! hfx
    apply h'.not_ge
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro _ (rfl | ⟨y,⟨Y,hfy⟩,rfl⟩)
    ·exact (mp _).le
    ·exact rle (pos y).le (U.profile_anti (nN x) (nN y)
      (lngt fun hxy=>hord y Y x hx hxy hfy hfx)) (snn0 Q.le)
   ·by_contra! hfx
    exact h'.not_ge (le_csSup hi (Or.inr ⟨x,⟨hx,hfx⟩,rfl⟩))) h.2 (by rw[e];exact k.2)
 refine Subtype.ext (Lp.ext ?_)
 change f.val=ᵐ[dv] (0:Lp R 2 (dv:Measure (X P.N)))
 refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
 filter_upwards[Z]with x hx
 exact (mul_eq_zero.mp hx).resolve_left (ap x).ne'
end N11
end
end Prior45BaseTwo

-- Adapted from Goldbach Proofs Tf045.BaseSpectral (Apache-2.0).
section Prior45BaseSpectral
section PartKernelScalar
namespace TF45Base.Kern
open MeasureTheory Filter Topology Set TfcTf000 N11

lemma gap {a x : ℝ} (ha : 0<a) (ha' : a≤1) (hx : 0<x) (hx' : x≤1) :
    0 ≤ 1-x^a-a*(1-x) ∧ 1-x^a-a*(1-x) ≤ (1-x)^2 := by
  have h := rpow_one_add_le_one_add_mul_self (s:=x-1) (by linarith) ha.le ha'
  rw [add_sub_cancel] at h
  have h' := rpow_one_add_le_one_add_mul_self (s:=x-1) (p:=1-a) (by linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel] at h'
  have hp := Real.rpow_pos_of_pos hx a
  have he : x^a*x^(1-a) = x := by rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  have hl := Real.self_le_rpow_of_le_one hx.le hx' ha'
  constructor
  · linarith
  · have h1 := mul_le_mul_of_nonneg_left h' hp.le
    rw [he] at h1
    have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (1-a)*(1-x) by
      exact mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg ha.le (sq_nonneg (1-x))]

lemma upper {a b x A B : ℝ} (ha : 0<a) (hab : a≤b) (hb : b≤1)
    (hx : 0<x) (hx' : x≤1) (hA : 0<A) (hB : 0<B) :
    let D := (1-x)*(a*A+b*B)
    let R := (A+B)-(x^a*A+x^b*B)-D
    0 ≤ R ∧ R ≤ ((1-x)/a)*D := by
  dsimp
  have ga := gap ha (hab.trans hb) hx hx'
  have gb := gap (ha.trans_le hab) hb hx hx'
  constructor
  · nlinarith only [mul_nonneg ga.1 hA.le, mul_nonneg gb.1 hB.le]
  · have aux : (1-x)^2*(A+B) ≤ (1-x)/a*((1-x)*(a*A+b*B)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith only [mul_nonneg (sq_nonneg (1-x)) (mul_nonneg (sub_nonneg.mpr hab) hB.le)]
    refine le_trans ?_ aux
    nlinarith only [mul_le_mul_of_nonneg_right ga.2 hA.le, mul_le_mul_of_nonneg_right gb.2 hB.le]

lemma young {k d z h t m : ℝ} (hd : 0≤d) (hk : 0≤k) (hm : 0≤h*m)
    (hr : 0≤z-h*m) (hr' : z-h*m≤k*d) :
    2*t*(h*m-z) ≤ d*z + k*t^2 := by
  have ht := mul_nonneg (show 0≤k by assumption) (sq_nonneg t)
  by_cases e : k=0
  · rw [e, zero_mul] at hr' ht
    have he := le_antisymm hr' hr
    rw [sub_eq_zero.mp he,e]
    nlinarith [mul_nonneg hd hm]
  have hh : 0 < k := lt_of_le_of_ne hk (Ne.symm e)
  apply le_of_mul_le_mul_left _ hh
  nlinarith only [sq_nonneg (k*t+(z-h*m)), mul_le_mul_of_nonneg_right hr' hr,
    mul_nonneg (mul_nonneg hk hd) hm]

end TF45Base.Kern
end PartKernelScalar

section PartKernelWeak
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {N : ℕ}

lemma ip (a b : H N) : inner ℝ a b = ∫ x, a.val x*b.val x := by
  rw [real_inner_comm]
  exact L2.inner_def (𝕜:=ℝ) b.val a.val

lemma ips (a b : H N) (B : ℝ) : Integrable (fun x => B * (a.val x*b.val x)) volume :=
  ((Lp.memLp a.val).integrable_mul (Lp.memLp b.val)).const_mul _

lemma weakStep {T : Op N} (r d f : H N) (k : Space N → ℝ) (b h C : ℝ)
    (hp : 0<h) (hs : T.toLinearMap.IsSymmetric) (hf : T f=f)
    (hi : Integrable (fun x => k x * f.val x^2) volume)
    (hb : inner ℝ d (T d-d) ≤ C*h^2)
    (hw : ∀ᵐ x ∂volume, let z := (T d-d).val x
                        let m := (T r).val x - d.val x
                        0 ≤ d.val x ∧ 0 ≤ k x ∧ 0 ≤ m ∧
                          0 ≤ z-h*m ∧ z-h*m ≤ k x*d.val x) :
    2*b*(inner ℝ f (T r)-inner ℝ f d) ≤ C + b^2*(∫ x, k x*f.val x^2) := by
  let z := T d-d
  have hz : inner ℝ f z = 0 := by
    have eq : inner ℝ f (T d) = inner ℝ (T f) d := (hs f d).symm
    rw [hf] at eq
    exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr eq)
  have h0 : (∫ x, 2*b*h^2*(f.val x*(T r).val x)-2*b*h^2*(f.val x*d.val x)-
        2*b*h*(f.val x*z.val x)) ≤
      ∫ x, d.val x*z.val x+(b*h)^2*(k x*f.val x^2) := by
    apply integral_mono_ae (((ips f (T r) _).sub (ips f d _)).sub (ips f z _))
      (((Lp.memLp d.val).integrable_mul (Lp.memLp z.val)).add (hi.const_mul _))
    filter_upwards [hw] with x hx
    obtain ⟨hd,hk,hm,hr,hr'⟩ := hx
    have hy := young (t:=b*h*f.val x) hd hk (mul_nonneg hp.le hm) hr hr'
    simp only [z, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    linarith only [hy]
  have hi0 : Integrable (fun x => 2*b*h^2*(f.val x*(T r).val x)-2*b*h^2*(f.val x*d.val x)) volume := (ips f (T r) _).sub (ips f d _)
  have hi1 : Integrable (fun x => d.val x*z.val x) volume := (Lp.memLp d.val).integrable_mul (Lp.memLp z.val)
  rw [integral_sub hi0 (ips f z _),
    integral_sub (ips f (T r) _) (ips f d _),integral_add hi1 (hi.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    ← ip f (T r),← ip f d,← ip f z,← ip d z,hz] at h0
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  change inner ℝ d z ≤ _ at hb
  linarith only [h0,hb]

lemma bound {T : Op N} (r : H N) {B : ℝ} (hs : T.toLinearMap.IsSymmetric) (hn : Neg T)
    (hr : 0 < inner ℝ r (T r-r)) :
    ∃ C : ℝ, ∀ (d : H N) (h : ℝ), 0 ≤ inner ℝ d (T r-r) →
    inner ℝ d (T r-r) ≤ B*h → inner ℝ d (T d-d) ≤ C*h^2 := by
  let L := ContinuousLinearMap.id ℝ (H N)-T
  have sy : L.toLinearMap.IsSymmetric := LinearMap.IsSymmetric.id.sub hs
  refine ⟨B^2/inner ℝ r (T r-r),fun d h hd hu => ?_⟩
  have e (x : H N) : L x = -(T x-x) := (neg_sub _ _).symm
  have hn' : inner ℝ r (L r) < 0 := by rw [e,inner_neg_right]; linarith
  have obs := TF45Base.obstruction sy hn r d hn'
  have symm : inner ℝ (L r) d = inner ℝ r (L d) := sy r d
  rw [← symm, real_inner_comm d (L r), e,e,inner_neg_right,inner_neg_right,
    inner_neg_right,neg_mul_neg,neg_sq] at obs
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm (inner ℝ d _),←mul_pow]
  exact obs.trans (pow_le_pow_left₀ hd hu 2)
end
end TF45Base.Kern
end PartKernelWeak

section PartKernelLimit
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {N : ℕ}

lemma vanish {k : ℝ → Space N → ℝ} {a : ℝ} (_ha : 0<a)
    (hkm : ∀ t, Measurable (k t)) (hkb : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ x, k t x ∈ Icc 0 (1/a))
    (hkt : ∀ x, Tendsto (fun t => k t x) (𝓝[<] 1) (𝓝 0))
    {g : Space N → ℝ} (hg : Integrable g volume) :
    Tendsto (fun t => ∫ x, k t x*g x) (𝓝[<] 1) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[<] 1, Integrable (fun x => k t x*g x) volume := by
  have hm (t) : AEStronglyMeasurable (fun x => k t x*g x) volume :=
    (hkm t).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hb : ∀ᶠ t in 𝓝[<] 1, ∀ᵐ x ∂volume, ‖k t x*g x‖ ≤ (1/a)*‖g x‖ := by
    filter_upwards [hkb] with t ht
    refine .of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (ht x).1]
    gcongr
    exact (ht x).2
  have hi := hg.norm.const_mul (1/a)
  refine ⟨?_,hb.mono fun t h => hi.mono' (hm t) h⟩
  have hl : ∀ᵐ x ∂volume, Tendsto (fun t => k t x*g x) (𝓝[<] 1) (𝓝 0) :=
    .of_forall fun x => by simpa using (hkt x).mul_const (g x)
  simpa using tendsto_integral_filter_of_dominated_convergence _ (.of_forall hm) hb hi hl

lemma weak {T : Op N} (r f : H N) (k : ℝ → Space N → ℝ) (h : ℝ → ℝ) (a B : ℝ)
    (ha : 0<a) (hs : T.toLinearMap.IsSymmetric) (hn : Neg T) (hf : T f=f)
    (hr : 0 < inner ℝ r (T r-r)) (hkm : ∀ t, Measurable (k t))
    (hkb : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ x, k t x ∈ Icc 0 (1/a))
    (hkt : ∀ x, Tendsto (fun t => k t x) (𝓝[<] 1) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[<] (1:ℝ), 0<h t ∧ ∃ d : H N,
       (∀ᵐ x ∂volume, d.val x=k t x*(a*r.val x)) ∧
       0 ≤ inner ℝ d (T r-r) ∧ inner ℝ d (T r-r) ≤ B*h t ∧
       ∀ᵐ x ∂volume, let z := (T d-d).val x
                     let m := (T r).val x - d.val x
                     0 ≤ d.val x ∧ 0 ≤ k t x ∧ 0 ≤ m ∧
                        0 ≤ z-h t*m ∧ z-h t*m ≤ k t x*d.val x) :
    inner ℝ f (T r)=0 := by
  obtain ⟨C,hC⟩ := bound (B:=B) r hs hn hr
  obtain ⟨h₁,h₂⟩ := vanish ha hkm hkb hkt (Lp.memLp f.val).integrable_sq
  have h₃ := (vanish ha hkm hkb hkt (ips f r a)).1
  have allB (b : ℝ) : 2*b*inner ℝ f (T r) ≤ C := by
    have v := (tendsto_const_nhds (x:=inner ℝ f (T r)) |>.sub h₃).const_mul (2*b)
    have u := (h₁.const_mul (b^2)).const_add C
    rw [sub_zero] at v
    rw [mul_zero,add_zero] at u
    apply le_of_tendsto_of_tendsto v u
    filter_upwards [hd,h₂] with t ht hi
    obtain ⟨hp,d,he,hl,hu,hw⟩ := ht
    have e : (∫ x, k t x * (a*(f.val x*r.val x))) = inner ℝ f d := by
      rw [ip]
      apply integral_congr_ae
      filter_upwards [he] with x hx
      simp only [hx]
      ring
    rw [e]
    exact weakStep r d f (k t) b (h t) C hp hs hf hi (hC d _ hl hu) hw
  by_contra hx
  have e := allB ((C+1) / inner ℝ f (T r))
  rw [mul_assoc,div_mul_cancel₀ _ hx] at e
  linarith [allB 0]
end
end TF45Base.Kern
end PartKernelLimit

section PartKernelRows
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {P : Parameters} {u v : ℝ → ℝ} {T : Op P.N}

def dens (P : Parameters) (u : ℝ → ℝ) (x : Space P.N) := (u ‖x‖)^P.p
def root (P : Parameters) (u : ℝ → ℝ) (x : Space P.N) := Real.sqrt (wt P.p P.q u ‖x‖)
def num (P : Parameters) (u : ℝ → ℝ) (x : Space P.N) := dens P u x/root P u x
def pot (P : Parameters) (u v : ℝ → ℝ) (x : Space P.N) := root P u x*v ‖x‖

lemma scalar (h : P.IsAdmissible) (hp : P.p<2) (U : Slide015.Full P u v)
    (hw : Wt P.N P.alpha (wt P.p P.q u)) (x : Space P.N) :
    num P u x = (2/P.p-1)*Morse.co P u (2-P.p) x+(P.q/P.p-1)*Morse.co P u (P.q-P.p) x ∧
    pot P u v x = Morse.co P u (2-P.p) x+Morse.co P u (P.q-P.p) x := by
  have ps := hw.pos ‖x‖ (norm_nonneg x)
  refine ⟨(Morse.scalar h.p_pos hp h.q_gt_p (U.pos _ (norm_nonneg x))
      (Real.sqrt_pos.mpr ps) (Real.sq_sqrt ps.le)).1,?_⟩
  unfold pot root Morse.co
  rw [U.law _ (norm_nonneg _)]
  ring

lemma less (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p) (U : Slide015.Full P u v)
    (hw : Wt P.N P.alpha (wt P.p P.q u)) (x : Space P.N) :
    0<num P u x ∧ num P u x < pot P u v x := by
  have ps := Real.sqrt_pos.mpr (hw.pos ‖x‖ (norm_nonneg x))
  have pu := U.pos _ (norm_nonneg x)
  refine ⟨div_pos (Real.rpow_pos_of_pos pu _) ps,?_⟩
  rw [(scalar h hp U hw x).1,(scalar h hp U hw x).2]
  have p (k : ℝ) : 0<Morse.co P u k x := mul_pos (Real.rpow_pos_of_pos pu _) ps
  have ha : 2/P.p-1<1 := by
    rw [sub_lt_iff_lt_add,div_lt_iff₀ h.p_pos]
    linarith [h.p_gt_one]
  have hb : P.q/P.p-1≤1 := by
    rw [sub_le_iff_le_add,div_le_iff₀ h.p_pos]
    linarith
  nlinarith only [mul_pos (sub_pos.mpr ha) (p (2-P.p)),
    mul_nonneg (sub_nonneg.mpr hb) (p (P.q-P.p)).le]

lemma numMem (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u)) :
    MemLp (num P u) 2 volume := by
  have hm : Measurable (num P u) :=
    ((U.bounded.comp measurable_norm).pow_const _).div (C11.measurable hw).sqrt
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (U.L1.const_mul (v 0)).mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  have a := less h hp Q U hw x
  have ps : 0 < root P u x := Real.sqrt_pos.mpr (hw.pos ‖x‖ (norm_nonneg x))
  have vb := U.vanti.antitoneOn (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x)
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  refine (mul_le_mul_of_nonneg_left a.2.le a.1.le).trans ?_
  unfold num pot
  rw [← mul_assoc, div_mul_cancel₀ _ ps.ne',mul_comm]
  exact mul_le_mul_of_nonneg_right vb (Real.rpow_pos_of_pos (U.pos _ (norm_nonneg x)) _).le

end
end TF45Base.Kern
end PartKernelRows

section PartKernelBudget
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {P : Parameters} {u v : ℝ → ℝ} {T : Op P.N} {r : H P.N}

lemma posPair (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    (er : ∀ᵐ x ∂volume, r.val x=num P u x) (et : ∀ᵐ x ∂volume, (T r).val x=pot P u v x) :
    0 < inner ℝ r (T r-r) := by
  rw [ip]
  have hpos : ∀ᵐ x ∂volume, 0 < r.val x * (T r-r).val x := by
    filter_upwards [er,et,Lp.coeFn_sub (T r).val r.val] with x e f s
    change 0 < r.val x * ((T r).val-r.val) x
    rw [s,Pi.sub_apply,e,f]
    exact mul_pos (less h hp Q U hw x).1 (sub_pos.mpr (less h hp Q U hw x).2)
  have hi : Integrable (fun x => r.val x*(T r-r).val x) volume :=
    (Lp.memLp r.val).integrable_mul (Lp.memLp (T r-r).val)
  have hn := hpos.mono fun x hx => hx.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) (fun e => ?_)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp e.symm
  obtain ⟨x,hx,he⟩ := (hpos.and hz).exists
  exact hx.ne' he

lemma pairBudget (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    (er : ∀ᵐ x ∂volume, r.val x=num P u x) (et : ∀ᵐ x ∂volume, (T r).val x=pot P u v x)
    (d : H P.N) (hd : ∀ᵐ x ∂volume, 0≤d.val x)
    {t : ℝ} (ht : 0<t)
    (ed : ∀ᵐ x ∂volume, d.val x=num P u x-dens P u (t⁻¹ • x)/root P u x) :
    0 ≤ inner ℝ d (T r-r) ∧ inner ℝ d (T r-r) ≤
      (v 0*(∫ x,dens P u x)*(P.N/P.alpha))*(1-t^P.alpha) := by
  rw [ip]
  have hi : Integrable (dens P u) volume := U.L1
  have hi' := hi.comp_smul (inv_ne_zero ht.ne')
  have he : ∀ᵐ x ∂volume, (T r-r).val x = pot P u v x-num P u x := by
    filter_upwards [er,et,Lp.coeFn_sub (T r).val r.val] with x e f s
    change ((T r).val-r.val) x = _
    rw [s,Pi.sub_apply,e,f]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hd,he] with x hx e
    rw [e]
    exact mul_nonneg hx (sub_nonneg.mpr (less h hp Q U hw x).2.le)
  calc
    _ ≤ ∫ x, v 0*(dens P u x-dens P u (t⁻¹ • x)) := by
      apply integral_mono_ae ((Lp.memLp d.val).integrable_mul (Lp.memLp (T r-r).val))
        ((hi.sub hi').const_mul _)
      filter_upwards [hd,he,ed] with x hx e ex
      simp only [Pi.mul_apply,Pi.sub_apply,e]
      have vb := U.vanti.antitoneOn (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x)
      have ps : 0 < root P u x := Real.sqrt_pos.mpr (hw.pos ‖x‖ (norm_nonneg x))
      have es : d.val x * root P u x = dens P u x-dens P u (t⁻¹ • x) := by
        rw [ex,num,sub_mul,div_mul_cancel₀ _ ps.ne',div_mul_cancel₀ _ ps.ne']
      rw [← es, mul_comm (v 0),mul_assoc]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (less h hp Q U hw x).1.le).trans
        (mul_le_mul_of_nonneg_left vb ps.le)) hx
    _ = v 0*(∫ x,dens P u x)*(1-t^P.N) := by
      have es : (∫ x, dens P u (t⁻¹ • x)) = t^P.N*(∫ x,dens P u x) := by
        simpa [smul_eq_mul] using Measure.integral_comp_inv_smul_of_nonneg
          (volume : Measure (Space P.N)) (dens P u) ht.le
      rw [integral_const_mul,integral_sub hi hi',es]
      ring
    _ ≤ _ := by
      rw [mul_assoc (v 0*_) (↑P.N/P.alpha)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (U.vpos 0 (mem_Ici.mpr le_rfl)).le
        (integral_nonneg fun x => (Real.rpow_pos_of_pos (U.pos _ (norm_nonneg x)) _).le))
      have ha := h.alpha_pos
      have b := one_add_mul_self_le_rpow_one_add
        (show -1 ≤ t^P.alpha-1 by linarith [Real.rpow_pos_of_pos ht P.alpha])
        ((one_le_div ha).mpr h.alpha_lt_N.le)
      rw [add_sub_cancel,← Real.rpow_mul ht.le,mul_div_cancel₀ _ ha.ne',Real.rpow_natCast] at b
      linarith
end
end TF45Base.Kern
end PartKernelBudget

section PartKernelGap
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {P : Parameters} {u v : ℝ → ℝ}

lemma ratio (h : P.IsAdmissible) (U : Slide015.Full P u v)
    (x y : Space P.N) (b : ℝ) :
    (dens P u y / dens P u x)^(b/P.p-1) * Morse.co P u (b-P.p) x =
    root P u x * (u ‖y‖)^(b-P.p) := by
  have hx := U.pos _ (norm_nonneg x)
  have hy := U.pos _ (norm_nonneg y)
  have e : P.p*(b/P.p-1) = b-P.p := by field_simp [h.p_pos.ne']
  unfold dens Morse.co root
  rw [Real.div_rpow (Real.rpow_pos_of_pos hy _).le (Real.rpow_pos_of_pos hx _).le,
    ← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, e,
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne',mul_comm]

lemma ratioBounds (h : P.IsAdmissible) (U : Slide015.Full P u v)
    {t : ℝ} (ht : 0<t) (hu : t≤1) (x : Space P.N) :
    dens P u (t⁻¹ • x)/dens P u x ∈ Ioc (0:ℝ) 1 := by
  have p (y : Space P.N) : 0 < dens P u y := Real.rpow_pos_of_pos (U.pos _ (norm_nonneg y)) _
  refine ⟨div_pos (p _) (p _), (div_le_one (p _)).mpr ?_⟩
  unfold dens
  apply Real.rpow_le_rpow (U.pos _ (norm_nonneg (t⁻¹ • x))).le _ h.p_pos.le
  apply U.anti.antitoneOn (norm_nonneg x) (norm_nonneg (t⁻¹ • x))
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ ht).mpr hu)

lemma expRange (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p) :
    0 < 2/P.p-1 ∧ 2/P.p-1 < P.q/P.p-1 ∧ P.q/P.p-1 ≤ 1 := by
  refine ⟨sub_pos.mpr ((one_lt_div h.p_pos).mpr hp),
    sub_lt_sub_right ((div_lt_div_iff_of_pos_right h.p_pos).mpr h.q_gt_two) _,?_⟩
  rw [sub_le_iff_le_add,div_le_iff₀ h.p_pos]
  linarith

set_option maxHeartbeats 850000 in
lemma point (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    (x y : Space P.N) {l : ℝ} (hl : 0<l) (hl' : l≤1)
    (hx : dens P u y / dens P u x ∈ Ioc (0:ℝ) 1) :
    let k := (1-dens P u y/dens P u x)/(2/P.p-1)
    let d := num P u x - dens P u y/root P u x
    let z := pot P u v x-l*(root P u x*v ‖y‖)-d
    let m := pot P u v x-d
    d=k*((2/P.p-1)*num P u x) ∧
    0≤d ∧ 0≤k ∧ 0 ≤ m ∧ 0≤z-(1-l)*m ∧ z-(1-l)*m ≤ k*d := by
  intro k d z m
  let θ := dens P u y/dens P u x
  have hd : d = (1-θ)*num P u x := by
    have p : 0 < dens P u x := Real.rpow_pos_of_pos (U.pos _ (norm_nonneg x)) _
    unfold d θ num
    rw [sub_mul, one_mul,←mul_div_assoc,div_mul_cancel₀ _ p.ne']
  obtain ⟨ha,hab,hb⟩ := expRange h hp Q
  have p (i : ℝ) : 0 < Morse.co P u i x :=
    mul_pos (Real.rpow_pos_of_pos (U.pos _ (norm_nonneg x)) _) (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg x)))
  have hr := upper ha hab.le hb hx.1 hx.2 (p (2-P.p)) (p (P.q-P.p))
  dsimp only at hr
  rw [ratio h U x y 2,ratio h U x y P.q,
    ← (scalar h hp U hw x).2,← (scalar h hp U hw x).1,← hd,← mul_add,← U.law _ (norm_nonneg y)] at hr
  have hc := less h hp Q U hw x
  have hk : 0≤k := div_nonneg (sub_nonneg.mpr hx.2) ha.le
  have hm : 0 ≤ m := by
    have ps : 0 < root P u x := Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg x))
    have pp : 0 < dens P u y := Real.rpow_pos_of_pos (U.pos _ (norm_nonneg y)) _
    unfold m d
    linarith [div_pos pp ps,hc.2]
  refine ⟨?_,hd.symm ▸ mul_nonneg (sub_nonneg.mpr hx.2) hc.1.le,hk,hm,?_⟩
  · rw [hd]
    unfold k θ
    rw [← mul_assoc,div_mul_cancel₀ _ ha.ne']
  · have e : z-(1-l)*m = l*(pot P u v x-root P u x*v ‖y‖-d) := by unfold z m; ring
    rw [e]
    exact ⟨mul_nonneg hl.le hr.1,(mul_le_of_le_one_left hr.1 hl').trans hr.2⟩
end
end TF45Base.Kern
end PartKernelGap

section PartKernelCompress
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {P : Parameters} {u v : ℝ → ℝ} {T : Op P.N}

lemma smaller (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    {t : ℝ} (ht0 : 0<t) (ht1 : t≤1) :
    MemLp (fun x : Space P.N => dens P u (t⁻¹ • x)/root P u x) 2 volume := by
  have m' : Measurable (fun x : Space P.N => ‖t⁻¹ • x‖) := by fun_prop
  have m : Measurable (fun x : Space P.N => dens P u (t⁻¹ • x)/root P u x) :=
    ((U.bounded.comp m').pow_const P.p).div (C11.measurable hw).sqrt
  refine (numMem h hp Q U hw).mono m.aestronglyMeasurable (.of_forall fun x => ?_)
  have p : 0 < root P u x := Real.sqrt_pos.mpr (hw.pos ‖x‖ (norm_nonneg x))
  have q (y : Space P.N) : 0 < dens P u y := Real.rpow_pos_of_pos (U.pos _ (norm_nonneg y)) _
  rw [Real.norm_of_nonneg (div_pos (q (t⁻¹ • x)) p).le,Real.norm_of_nonneg (less h hp Q U hw x).1.le]
  exact div_le_div_of_nonneg_right ((div_le_one (q x)).mp (ratioBounds h U ht0 ht1 x).2) p.le

lemma form (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    {t : ℝ} (ht0 : 0<t) (ht1 : t≤1) :
    ∃ z : H P.N, (∀ᵐ x ∂volume, z.val x = dens P u (t⁻¹ • x)/root P u x) := by
  let Y (x : Space P.N) := dens P u (t⁻¹ • x)/root P u x
  have hm : MemLp Y 2 volume := smaller h hp Q U hw ht0 ht1
  let g (r : ℝ) := (u (‖t⁻¹‖*r))^P.p/Real.sqrt (wt P.p P.q u r)
  have he : ∀ᵐ x ∂volume, hm.toLp Y x=g ‖x‖ := by
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    simp only [Y,dens,root,norm_smul,g]
  let z : H P.N := ⟨hm.toLp Y,g,he⟩
  have ez : ∀ᵐ x ∂volume, z.val x = Y x := hm.coeFn_toLp
  exact ⟨z,ez⟩

set_option maxHeartbeats 420000 in
lemma compress (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    (ht : Acts P.alpha (wt P.p P.q u) T) {t : ℝ} (ht0 : 0<t) (ht1 : t≤1) :
    ∃ z : H P.N, (∀ᵐ x ∂volume, z.val x = dens P u (t⁻¹ • x)/root P u x) ∧
      (∀ᵐ x ∂volume, (T z).val x = t^P.alpha*(root P u x*v ‖t⁻¹ • x‖)) := by
  obtain ⟨z,ez⟩ := form h hp Q U hw ht0 ht1
  have p (x : Space P.N) : 0 < root P u x := Real.sqrt_pos.mpr (hw.pos ‖x‖ (norm_nonneg x))
  refine ⟨z,ez,?_⟩
  let F (x : Space P.N) := u ‖x‖
  have pv (x : Space P.N) : potential P F x = v ‖x‖ := by
    rw [U.potential]
    unfold potential
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    simp only [absPow,F,abs_of_pos (U.pos _ (norm_nonneg y))]
  filter_upwards [ht.act z] with x hx
  have e : (∫ y, rieszKernel P.N P.alpha (x-y)*root P u y*z.val y) = potential P (dilate t F) x := by
    unfold potential
    apply integral_congr_ae
    filter_upwards [ez] with y hy
    rw [hy,mul_assoc]
    simp only [mul_div_cancel₀ _ (p y).ne',dens,absPow,dilate,F,
      abs_of_pos (U.pos _ (norm_nonneg (t⁻¹ • y)))]
  rw [hx]
  change root P u x * (∫ y, rieszKernel P.N P.alpha (x-y)*root P u y*z.val y) = _
  rw [e,potential_dilate P F ht0,pv,mul_left_comm]
end
end TF45Base.Kern
end PartKernelCompress

section PartKernelMoments
namespace TF45Base.Kern
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11
variable {P : Parameters} {u v : ℝ → ℝ} {T : Op P.N} {r f : H P.N}

lemma moments (h : P.IsAdmissible) (hp : P.p<2) (U : Slide015.Full P u v)
    (hw : Wt P.N P.alpha (wt P.p P.q u)) (hs : T.toLinearMap.IsSymmetric)
    (er : ∀ᵐ x ∂volume, r.val x=num P u x) (et : ∀ᵐ x ∂volume, (T r).val x=pot P u v x)
    (hf : T f=f) (hz : inner ℝ f (T r)=0) :
    Moment P.p P.q u f (2-P.p) ∧ Moment P.p P.q u f (P.q-P.p) := by
  let a := 2/P.p-1
  let b := P.q/P.p-1
  have hab : a < b := sub_lt_sub_right ((div_lt_div_iff_of_pos_right h.p_pos).mpr h.q_gt_two) _
  have hr : inner ℝ f r = 0 := by
    have e : inner ℝ (T f) r = inner ℝ f (T r) := hs f r
    rwa [hf,hz] at e
  have aux (c d t : ℝ) (hn : c≠d)
      (e : ∀ x : Space P.N, (c-d)*(Morse.co P u t x) = num P u x-d*pot P u v x) :
      Moment P.p P.q u f t := by
    let g (x : Space P.N) := (r.val x*f.val x-d*((T r).val x*f.val x))/(c-d)
    have hg : Integrable g volume :=
      (((Lp.memLp r.val).integrable_mul (Lp.memLp f.val)).sub
        (ips (T r) f d)).div_const _
    have he : (fun x => Morse.co P u t x*f.val x) =ᵐ[volume] g := by
      filter_upwards [er,et] with x hx hy
      dsimp only [g]
      rw [hx,hy,eq_div_iff (sub_ne_zero.mpr hn),mul_comm _ (c-d),←mul_assoc,e]
      ring
    refine ⟨hg.congr he.symm,?_⟩
    change (∫ x, Morse.co P u t x*f.val x) = 0
    rw [integral_congr_ae he]
    unfold g
    have i : Integrable (fun x => r.val x*f.val x) volume :=
      (Lp.memLp r.val).integrable_mul (Lp.memLp f.val)
    rw [integral_div, integral_sub i (ips (T r) f d), integral_const_mul,←ip r f,←ip (T r) f,
      real_inner_comm f r, real_inner_comm f (T r),hr,hz]
    ring
  constructor
  · apply aux a b _ hab.ne
    intro x
    rw [(scalar h hp U hw x).1,(scalar h hp U hw x).2]
    unfold a b
    ring
  · apply aux b a _ hab.ne'
    intro x
    rw [(scalar h hp U hw x).1,(scalar h hp U hw x).2]
    unfold a b
    ring
end
end TF45Base.Kern
end PartKernelMoments

section PartKernel
/- The sign and two-moment criterion is from Tf011SmoothTests. The dilation
argument here only uses a radial solution and index one, without optimality. -/
namespace TF45Base
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N11 Kern
variable {P : Parameters} {u v : ℝ → ℝ}

set_option maxHeartbeats 850000 in
lemma nullPair (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (U : Slide015.Full P u v) (hw : Wt P.N P.alpha (wt P.p P.q u))
    {T : Op P.N} (ht : Acts P.alpha (wt P.p P.q u) T) (hn : N11.Neg T)
    {r f : H P.N} (er : ∀ᵐ x ∂volume, r.val x=num P u x)
    (et : ∀ᵐ x ∂volume, (T r).val x=pot P u v x) (hf : T f=f) :
    inner ℝ f (T r)=0 := by
  let a := 2/P.p-1
  let k (t : ℝ) (x : Space P.N) := (1-dens P u (t⁻¹ • x)/dens P u x)/a
  let B := v 0*(∫ x,dens P u x)*(P.N/P.alpha)
  have ha : 0<a := (expRange h hp Q).1
  have hfilt : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have hc : Continuous (dens P u) :=
    ((ucont h hp U).comp_continuous continuous_norm (fun x => norm_nonneg x)).rpow_const
      fun x => Or.inl (U.pos _ (norm_nonneg x)).ne'
  refine weak r f k (fun t => 1-t^P.alpha) a B ha ht.sym hn hf (posPair h hp Q U hw er et) ?_ ?_ ?_ ?_
  · intro t
    have hm : Measurable (fun x : Space P.N => t⁻¹ • x) := by fun_prop
    exact (measurable_const.sub ((hc.measurable.comp hm).div hc.measurable)).div_const _
  · filter_upwards [hfilt] with t ht' x
    have hθ := ratioBounds h U ht'.1 ht'.2.le x
    exact ⟨div_nonneg (sub_nonneg.mpr hθ.2) ha.le,
      div_le_div_of_nonneg_right (sub_le_self _ hθ.1.le) ha.le⟩
  · intro x
    have p : 0 < dens P u x := Real.rpow_pos_of_pos (U.pos _ (norm_nonneg x)) _
    have ht' : Tendsto (fun t : ℝ => t⁻¹ • x) (𝓝[<] 1) (𝓝 x) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.inv₀
        (show (1:ℝ) ≠ 0 from one_ne_zero)) (s:=Iio 1)).smul (tendsto_const_nhds (x:=x))
    have hv := hc.continuousAt.tendsto.comp ht'
    simpa only [Function.comp_def,div_self p.ne',sub_self,zero_div] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (hv.div_const (dens P u x))).div_const a
  filter_upwards [hfilt] with t htt
  have hl := Real.rpow_lt_one htt.1.le htt.2 h.alpha_pos
  obtain ⟨w,ew,ew'⟩ := compress h hp Q U hw ht htt.1 htt.2.le
  let d := r-w
  have ed : ∀ᵐ x ∂volume, d.val x=num P u x-dens P u (t⁻¹ • x)/root P u x := by
    filter_upwards [er,ew,Lp.coeFn_sub r.val w.val] with x e e' s
    change (r.val-w.val) x=_
    rw [s,Pi.sub_apply,e,e']
  have g (x : Space P.N) := point h hp Q U hw x (t⁻¹ • x) (Real.rpow_pos_of_pos htt.1 P.alpha)
    hl.le (ratioBounds h U htt.1 htt.2.le x)
  have hd : ∀ᵐ x ∂volume, 0≤d.val x := ed.mono fun x e => e.symm ▸ (g x).2.1
  have hb := pairBudget h hp Q U hw er et d hd htt.1 ed
  refine ⟨sub_pos.mpr hl,d,?_,hb.1,hb.2,?_⟩
  · filter_upwards [er,ed] with x e e'
    rw [e,e']
    exact (g x).1
  · have eTd : T d = T r-T w := map_sub T r w
    filter_upwards [et,ed,ew',Lp.coeFn_sub (T d).val d.val,Lp.coeFn_sub (T r).val (T w).val]
      with x e e' e'' s s'
    have ez : (T d-d).val x = (T r).val x-(T w).val x-d.val x := by
      change ((T d).val-d.val) x = _
      rw [s,Pi.sub_apply,eTd]
      change ((T r).val-(T w).val) x-d.val x = _
      rw [s',Pi.sub_apply]
    simp only [ez,e,e',e'']
    exact (g x).2

theorem kernel (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (A : P.alpha < min 2 (P.N:ℝ)) (U : Slide015.Full P u v)
    {T : Op P.N} (ht : Acts P.alpha (wt P.p P.q u) T) (hn : N11.Neg T) :
    ∀ f : H P.N, T f=f → f=0 := by
  have hw := N11.weight h hp Q A U
  obtain ⟨r,er,et⟩ := compress h hp Q U hw ht zero_lt_one le_rfl
  simp only [inv_one,one_smul, Real.one_rpow, one_mul] at er et
  intro g eg
  by_contra he
  obtain ⟨f,ef,nf,o⟩ := N11.sign hw ht hn (N11.shift h.1 h.alpha_pos A) ⟨g,eg,he⟩
  have hz := nullPair h hp Q U hw ht hn (r:=r) er et ef
  obtain ⟨m₁,m₂⟩ := moments h hp U hw ht.sym er et ef hz
  exact nf (N11.two U hw h.q_gt_two o m₁ m₂)

end
end TF45Base
end PartKernel

section PartKernelLift
noncomputable section
namespace TF45Base
open MeasureTheory TfcTf000 Sub45NearNewtonSpace N11 Kern
variable {N : ℕ} {α p q σ : ℝ} {u v : ℝ → ℝ} {T : Op N}

private lemma kernelNegAux {P : Parameters} (h : P.IsAdmissible) (hp : P.p<2) (Q : P.q≤2*P.p)
    (A : P.alpha < min 2 (P.N:ℝ)) (U : Slide015.Full P u v)
    {S : Op P.N} (ht : Acts P.alpha (wt P.p P.q u) S) :
    ∃ g, Spectral079.Gal.quad (ContinuousLinearMap.id ℝ (H P.N)-S) g < 0 := by
  have hw := N11.weight h hp Q A U
  obtain ⟨r,er,et⟩ := compress h hp Q U hw ht zero_lt_one le_rfl
  simp only [inv_one,one_smul, Real.one_rpow, one_mul] at er et
  have e := posPair h hp Q U hw (r:=r) (T:=S) er et
  refine ⟨r,?_⟩
  change inner ℝ r (r-S r)<0
  rw [←neg_sub (S r) r,inner_neg_right]
  exact neg_neg_of_pos e

theorem kernelNegative (hD : Domain N α p q) (U : Slide015.Full ⟨N,α,p,q⟩ u v)
    (ht : Acts α (wt p q u) T) :
    ∃ g, Spectral079.Gal.quad (ContinuousLinearMap.id ℝ (H N)-T) g < 0 := by
  exact kernelNegAux (P:=⟨N,α,p,q⟩) (S:=T) hD.adm hD.hp hD.hq hD.low U ht

private lemma kernelScalar {a t M z : ℝ} (hp : 1<p) (hp2 : p<2)
    (ha : 0<a) (ht : 0<t) (hM : 0≤M) (hz : |z|≤M*t^(2-p)) :
    a^(2*p-2)*z^2 ≤ M^2*(a^2+t^2) := by
  let y := max a t
  have h : 0<y := ha.trans_le (le_max_left _ _)
  have h2 : y^2 ≤ a^2+t^2 := by
    rcases le_total a t with e|e
    · rw [show y=t from max_eq_right e]
      nlinarith
    · rw [show y=a from max_eq_left e]
      nlinarith
  calc
    _ ≤ y^(2*p-2)*(M*y^(2-p))^2 := by
      rw [← sq_abs z]
      exact mul_le_mul (Real.rpow_le_rpow ha.le (le_max_left _ _) (by linarith))
        (pow_le_pow_left₀ (abs_nonneg z) (hz.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ht.le (le_max_right _ _) (by linarith)) hM)) 2)
        (sq_nonneg _) (Real.rpow_nonneg h.le _)
    _ = M^2*y^2 := by
      rw [mul_pow, mul_left_comm,←Real.rpow_mul_natCast h.le,←Real.rpow_add h]
      rw [Nat.cast_ofNat]
      rw [show 2*p-2+(2-p)*2=2 by ring,Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

lemma kernelMem (hD : Domain N α p q) (U : Slide015.Full ⟨N,α,p,q⟩ u v)
    (hs : 0<σ) (hs' : (N:ℝ)*(2-p)/p < σ) (Z : WeightedRadial N σ) :
    MemLp (fun x => Real.sqrt (wt p q u ‖x‖)*physical σ Z x) 2 volume := by
  have hw := N11.weight hD.adm hD.hp hD.hq hD.low U
  have hp : 1<p := hD.adm.p_gt_one
  have hp0 : 0<p := hD.adm.p_pos
  have hp2 := hD.hp
  have hr : 0<2-p := sub_pos.mpr hp2
  let β := σ/(2-p)
  have hβ : (N:ℝ)<β*2 := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr]
    exact ((div_lt_iff₀ hp0).mp hs').trans (mul_lt_mul_of_pos_left hp2 hs)
  have hi : Integrable (fun x : Space N => (1+‖x‖)^(-(β*2))) volume :=
    integrable_one_add_norm (by simpa only [Space,finrank_euclideanSpace_fin] using hβ)
  have hc := ((C11.measurable hw).sqrt.mul (physical_continuous σ Z).measurable)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have H := (U.L2.integrable_sq.add hi).const_mul (p/(2-p)*‖Z‖^2)
  refine H.mono' (hc.pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  have hx : 0<1+‖x‖ := by positivity
  have hu := U.pos _ (norm_nonneg x)
  have hw' : wt p q u ‖x‖ ≤ p/(2-p)*(u ‖x‖)^(2*p-2) := by
    rw [wt,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_pos hp0 (Real.rpow_pos_of_pos hu _)).le hr
      (le_add_of_nonneg_right (mul_pos (sub_pos.mpr hD.adm.q_gt_p) (Real.rpow_pos_of_pos hu _)).le)
  have hz : |physical σ Z x| ≤ ‖Z‖*((1+‖x‖)^(-β))^(2-p) := by
    rw [←Real.rpow_mul hx.le,show -β*(2-p) = -σ by unfold β; field_simp]
    exact physical_abs_le_rpow σ Z x
  simp only [Pi.mul_apply, Pi.add_apply,Real.norm_of_nonneg (mul_nonneg (hw.pos _ (norm_nonneg x)).le (sq_nonneg _)),mul_pow,Real.sq_sqrt (hw.pos _ (norm_nonneg x)).le]
  refine (mul_le_mul_of_nonneg_right hw' (sq_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hp0.le hr.le)
  have hh := kernelScalar hp hp2 hu (Real.rpow_pos_of_pos hx (-β)) (norm_nonneg Z) hz
  rw [←Real.rpow_mul_natCast hx.le, Nat.cast_ofNat,neg_mul] at hh
  exact hh
end TF45Base
end
end PartKernelLift

section PartKernelTransport
noncomputable section
namespace TF45Base
open MeasureTheory TfcTf000 Sub45NearNewtonSpace N11
variable {N : ℕ} {α p q σ : ℝ} {u v : ℝ → ℝ} {T : Op N}

theorem kernelTransport (hD : Domain N α p q) (hs : 0<σ)
    (hs' : (N:ℝ)*(2-p)/p < σ) (Z : WeightedRadial N σ)
    (U : Slide015.Full ⟨N,α,p,q⟩ u v) (ht : Acts α (wt p q u) T)
    (hn : N11.Neg T) (he : ∀ x, physical σ Z x =
        ∫ y, rieszKernel N α (x-y)*wt p q u ‖y‖*physical σ Z y) : Z=0 := by
  have hw := N11.weight hD.adm hD.hp hD.hq hD.low U
  let _ : NeZero N := ⟨Nat.ne_of_gt hw.dim⟩
  let F (x : Space N) := Real.sqrt (wt p q u ‖x‖)*physical σ Z x
  have hm : MemLp F 2 volume := kernelMem hD U hs hs' Z
  obtain ⟨e,h₁⟩ := exists_norm_eq (Space N) one_pos.le
  have hr : ∀ᵐ x ∂volume, hm.toLp F x = F (‖x‖ • e) := by
    filter_upwards [hm.coeFn_toLp] with x hx
    have eq : ‖‖x‖ • e‖ = ‖x‖ := by rw [norm_smul,h₁,norm_norm,mul_one]
    rw [hx]
    unfold F
    rw [physical_radial σ Z eq,eq]
  let f : H N := ⟨hm.toLp F,fun a => F (a • e),hr⟩
  have hF : f.val =ᵐ[volume] F := hm.coeFn_toLp
  have eT : T f=f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ht.act f,hF] with x hx hfx
    have E : (∫ y, rieszKernel N α (x-y)*Real.sqrt (wt p q u ‖y‖)*f.val y) = physical σ Z x := by
      rw [he x]
      apply integral_congr_ae
      filter_upwards [hF] with y hy
      rw [hy]
      unfold F
      rw [←mul_assoc, mul_assoc (rieszKernel _ _ _),←sq,Real.sq_sqrt (hw.pos _ (norm_nonneg y)).le]
    rw [hx,E,hfx]
  have ez := TF45Base.kernel (P:=⟨N,α,p,q⟩) hD.adm hD.hp hD.hq hD.low U (T:=T) ht hn f eT
  have h0 : physical σ Z =ᵐ[volume] physical σ 0 := by
    rw [ez] at hF
    filter_upwards [hF] with x hx
    have hp := (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg x))).ne'
    have gz : 0 = Real.sqrt (wt p q u ‖x‖)*physical σ Z x := by
      exact (show ((0 : H N).val x) = 0 by simp).symm.trans hx
    rw [(mul_eq_zero.mp gz.symm).resolve_left hp]
    simp [physical]
  exact physical_injective σ (Measure.eq_of_ae_eq h0 (physical_continuous _ _) (physical_continuous _ _))

end TF45Base
end
end PartKernelTransport

section PartKernelFixed
noncomputable section
namespace TF45Base
open MeasureTheory TfcTf000 Sub45NearNewtonSpace
variable {N : ℕ} {α p q σ : ℝ}

theorem kernelFixed (hD : Domain N α p q) (hs : 0<σ)
    (hs' : (N:ℝ)*(2-p)/p < σ) (V Z : WeightedRadial N σ)
    (hg : Good N α p q (physical σ V))
    (he : ∀ x, physical σ Z x =
      ∫ y, rieszKernel N α (x-y)*coeff N α p q (physical σ V) y*physical σ Z y) : Z=0 := by
  obtain ⟨u,v,T,U,hv,ht,hn⟩ := hg
  exact kernelTransport hD hs hs' Z U ht hn (by simpa only [coeff_eq hD U hv] using he)

end TF45Base
end
end PartKernelFixed
end Prior45BaseSpectral
