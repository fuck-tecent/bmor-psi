import Conjectures.ArxivProblems.MaxwellThree.Part002

section

noncomputable section
open Set Filter Topology

namespace MaxwellCausticExtremum.ForceSection

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev Q := Fin 3 → ℝ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
abbrev P := (Q × ℝ) × ℝ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def tangent (k : ℝ) : P := ((0,1),k)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def transverse : P := ((0,0),1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem between {I : Set ℝ} (hI : I.OrdConnected) (f d e j : ℝ → ℝ)
    (df : ∀ t ∈ I, HasDerivAt f (d t) t) (dd : ∀ t ∈ I, HasDerivAt d (e t) t)
    (de : ∀ t ∈ I, HasDerivAt e (j t) t)
    (sign : (∀ t ∈ I, 0<e t) ∨ (∀ t ∈ I, e t<0) ∨ (∀ t ∈ I, j t<0))
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (da : 0 ≤ d a) (db : 0 ≤ d b)
    (eq : f a=f b) : a=b := by
  have noReturn (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x<y) (px : 0≤d x) (py : 0≤d y)
      (same : f x=f y) : False := by
    have inc := hI.out hx hy
    obtain ⟨m,hm,dm⟩ := exists_hasDerivAt_eq_zero hxy (fun t ht => (df t (inc ht)).continuousAt.continuousWithinAt)
      same (fun t ht => df t (inc (Ioo_subset_Icc_self ht)))
    have mI := inc (Ioo_subset_Icc_self hm)
    have slope {a b : ℝ} (aI : a ∈ I) (bI : b ∈ I) (ab : a<b) (g h : ℝ → ℝ)
        (dh : ∀ t ∈ I, HasDerivAt g (h t) t) : ∃ t ∈ Ioo a b, h t=(g b-g a)/(b-a) :=
      exists_hasDerivAt_eq_slope g h ab (fun t ht => (dh t (hI.out aI bI ht)).continuousAt.continuousWithinAt)
        (fun t ht => dh t (hI.out aI bI (Ioo_subset_Icc_self ht)))
    obtain ⟨l,hl,el⟩ := slope hx mI hm.1 d e dd
    obtain ⟨r,hr,er⟩ := slope mI hy hm.2 d e dd
    have lI := hI.out hx mI (Ioo_subset_Icc_self hl)
    have rI := hI.out mI hy (Ioo_subset_Icc_self hr)
    have le : e l≤0 := el.trans_le (div_nonpos_of_nonpos_of_nonneg (by linarith only [px,dm]) (by linarith only [hm.1]))
    have re : 0≤e r := er ▸ div_nonneg (by linarith only [py,dm]) (by linarith only [hm.2])
    rcases sign with pos|neg|curv
    · exact (pos _ lI).not_ge le
    · exact (neg _ rI).not_ge re
    · have lr := hl.2.trans hr.1
      obtain ⟨w,hw,ew⟩ := slope lI rI lr e j de
      have nw := curv w (hI.out lI rI (Ioo_subset_Icc_self hw))
      exact nw.not_ge (ew ▸ div_nonneg (le.trans re |> sub_nonneg.mpr) (sub_nonneg.mpr lr.le))
  rcases lt_trichotomy a b with h|h|h
  · exact (noReturn a b ha hb h da db eq).elim
  · exact h
  · exact (noReturn b a hb ha h db da eq.symm).elim

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem local_unique (B A d e j k : P → ℝ) (b : P) (zero : B b=0)
    (smooth : ContDiffAt ℝ 1 B b)
    (unit : fderiv ℝ B b transverse=1)
    (jets : ∀ᶠ p in 𝓝 b,
      DifferentiableAt ℝ B p ∧ DifferentiableAt ℝ A p ∧ DifferentiableAt ℝ d p ∧ DifferentiableAt ℝ e p ∧
      fderiv ℝ B p transverse ≠ 0 ∧ fderiv ℝ B p (tangent (k p))=0 ∧
      fderiv ℝ A p (tangent (k p))=d p ∧ fderiv ℝ d p (tangent (k p))=e p ∧
      fderiv ℝ e p (tangent (k p))=j p)
    (turn : (∀ᶠ p in 𝓝 b, 0<e p) ∨ (∀ᶠ p in 𝓝 b, e p<0) ∨ (∀ᶠ p in 𝓝 b, j p<0)) :
    ∃ U ∈ 𝓝 b, ∀ p ∈ U, ∀ q ∈ U, p.1.1=q.1.1 → B p=0 → B q=0 →
      0≤d p → 0≤d q → A p=A q → p=q := by
  let L := (fderiv ℝ B b).comp (ContinuousLinearMap.inr ℝ (Q × ℝ) ℝ)
  have id : L=ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro t
    change fderiv ℝ B b ((0,0),t)=t
    rw [show (((0,0),t) : P)=t • transverse by simp [transverse],map_smul,unit]; simp
  have inv : L.IsInvertible := id ▸ ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)
  let f := smooth.implicitFunction (by simp) inv
  have cf : ContDiffAt ℝ 1 f b.1 := smooth.contDiffAt_implicitFunction (by simp) inv
  have fb : f b.1=b.2 := smooth.implicitFunction_apply_self (by simp) inv
  let graph (u : Q × ℝ) : P := (u,f u)
  have atb : graph b.1=b := Prod.ext rfl fb
  have tend : Tendsto graph (𝓝 b.1) (𝓝 b) := by
    rw [← atb]; exact continuousAt_id.prodMk cf.continuousAt
  have imp : ∀ᶠ u in 𝓝 b.1, B (graph u)=0 :=
    (smooth.eventually_apply_implicitFunction (by simp) inv).mono (fun _ h => h.trans zero)
  have localF : ∀ᶠ p in 𝓝 b, B p=0 → f p.1=p.2 :=
    (smooth.eventually_apply_eq_iff_implicitFunction (by simp) inv).mono
      (fun _ he hz => he.mp (hz.trans zero.symm))
  have jetG : ∀ᶠ u : Q × ℝ in 𝓝 b.1,
      HasDerivAt (fun t => A (graph (u.1,t))) (d (graph u)) u.2 ∧
      HasDerivAt (fun t => d (graph (u.1,t))) (e (graph u)) u.2 ∧
      HasDerivAt (fun t => e (graph (u.1,t))) (j (graph u)) u.2 := by
    filter_upwards [tend jets,imp.eventually_nhds,cf.eventually (by simp)] with u hp hi diff
    obtain ⟨dB,dA,dd,de,nv,zt,at',dt,et⟩ := hp
    let v := fderiv ℝ f u (0,1)
    have param : HasDerivAt (fun t : ℝ => (u.1,t)) (0,1) u.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have slope : HasDerivAt (fun t => f (u.1,t)) v u.2 :=
      (diff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u.2 param
    have curve : HasDerivAt (fun t => graph (u.1,t)) (tangent v) u.2 := param.prodMk slope
    have along : ∀ᶠ t in 𝓝 u.2, B (graph (u.1,t))=0 := param.continuousAt hi
    have z := (dB.hasFDerivAt.comp_hasDerivAt u.2 curve).unique
      ((hasDerivAt_const u.2 (0:ℝ)).congr_of_eventuallyEq along)
    have C : tangent v=tangent (k (graph u))+(v-k (graph u)) • transverse := by
      simp [tangent,transverse]
    rw [C,map_add,map_smul,zt,zero_add,smul_eq_mul] at z
    have ve := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nv)
    rw [ve] at curve
    exact ⟨(dA.hasFDerivAt.comp_hasDerivAt u.2 curve).congr_deriv at',
      (dd.hasFDerivAt.comp_hasDerivAt u.2 curve).congr_deriv dt,
      (de.hasFDerivAt.comp_hasDerivAt u.2 curve).congr_deriv et⟩
  let good (D : P → Prop) (ev : ∀ᶠ p in 𝓝 b, D p)
      (kind : (∀ p, D p → 0<e p) ∨ (∀ p, D p → e p<0) ∨ (∀ p, D p → j p<0)) :
      ∃ U ∈ 𝓝 b, ∀ p ∈ U, ∀ q ∈ U, p.1.1=q.1.1 → B p=0 → B q=0 →
        0≤d p → 0≤d q → A p=A q → p=q := by
    obtain ⟨U,hU,V,hV,all⟩ := mem_nhds_prod_iff.mp (jetG.and (tend ev))
    obtain ⟨lo,hi,hx,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
    let N := (Prod.fst ⁻¹' (U ×ˢ Ioo lo hi)) ∩ {p : P | B p=0 → f p.1=p.2}
    refine ⟨N,inter_mem (continuous_fst.continuousAt.preimage_mem_nhds
      (prod_mem_nhds hU (Ioo_mem_nhds hx.1 hx.2))) localF,?_⟩
    rintro ⟨⟨a,x⟩,y⟩ hp ⟨⟨a',x'⟩,y'⟩ hq same Bp Bq dp dq eq
    change a=a' at same
    subst a'
    have cu (t : ℝ) (ht : t ∈ Ioo lo hi) := all (show (a,t) ∈ U ×ˢ V from ⟨hp.1.1,inc ht⟩)
    have gy := hp.2 Bp
    have gy' := hq.2 Bq
    change f (a,x)=y at gy
    change f (a,x')=y' at gy'
    subst y; subst y'
    have ex : x=x' := between inferInstance (fun t => A (graph (a,t))) (fun t => d (graph (a,t)))
      (fun t => e (graph (a,t))) (fun t => j (graph (a,t)))
      (fun t ht => (cu t ht).1.1) (fun t ht => (cu t ht).1.2.1) (fun t ht => (cu t ht).1.2.2)
      (kind.imp (fun h t ht => h _ (cu t ht).2) (fun h => h.imp
        (fun h t ht => h _ (cu t ht).2) (fun h t ht => h _ (cu t ht).2))) hp.1.2 hq.1.2 dp dq eq
    rw [ex]
  rcases turn with h|h|h
  · exact good _ h (Or.inl (fun _ H => H))
  · exact good _ h (Or.inr (Or.inl (fun _ H => H)))
  · exact good _ h (Or.inr (Or.inr (fun _ H => H)))

end MaxwellCausticExtremum.ForceSection

end
end
