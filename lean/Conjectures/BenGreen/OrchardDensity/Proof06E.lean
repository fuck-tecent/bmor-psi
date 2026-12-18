import Conjectures.BenGreen.OrchardDensity.Proof06D

noncomputable section
section
section SourcePerturb
open Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.Correction
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
variable [FiniteDimensional ℝ G]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kernel_lift (D : E →ₗ[ℝ] G) (J : F →ₗ[ℝ] E) (h : D.ker ≤ J.range)
    (A : ι → E →ₗ[ℝ] G) (B : ι → F →ₗ[ℝ] E)
    (ha : ∀ x, Tendsto (fun n => A n x) l (𝓝 (D x)))
    (hb : ∀ x, Tendsto (fun n => B n x) l (𝓝 (J x)))
    (hc : ∀ᶠ n in l, ∀ z, A n (B n z) = 0)
    (x : ι → E) (hx : Tendsto x l (𝓝 0)) (hg : ∀ᶠ n in l, A n (x n) = 0) :
    ∃ z : ι → F, Tendsto z l (𝓝 0) ∧ ∀ᶠ n in l, B n (z n) = x n := by
  obtain ⟨R,Q,hR,hQ⟩ := split_kernel D J h
  let W (n) := R.comp D + (B n).comp Q
  have hw (e) : Tendsto (fun n => W n e) l (𝓝 e) := by
    have ht := (tendsto_const_nhds (x := R (D e))).add (hb (Q e))
    rw [hQ] at ht
    exact ht
  obtain ⟨y,hy,hy'⟩ := solve_near_id W hw x 0 hx
  let Z (n) := LinearMap.id + (A n - D).comp R
  have hz (v : G) : Tendsto (fun n => Z n v) l (𝓝 v) := by
    have ht := (tendsto_const_nhds (x := v)).add ((ha (R v)).sub (tendsto_const_nhds (x := D (R v))))
    rw [sub_self,add_zero] at ht
    exact ht
  have hq : Tendsto (fun n => Q (y n)) l (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using
      (Q.continuous_of_finiteDimensional.tendsto _).comp hy
  have hi : ∀ᶠ n in l, Function.Injective (Z n) := by
    let : CompleteSpace G := FiniteDimensional.complete ℝ G
    have ht : ∀ᶠ n in l, IsUnit (LinearMap.toContinuousLinearMap (Z n)) :=
      (op_limit Z hz).eventually (Units.isOpen.eventually_mem isUnit_one)
    filter_upwards [ht] with n hn
    intro a b he
    let C : G →L[ℝ] G := (Z n).toContinuousLinearMap
    have hi := congrArg (fun g : G => Ring.inverse C g) he
    change (Ring.inverse C * C) a =
      (Ring.inverse C * C) b at hi
    rwa [Ring.inverse_mul_cancel C hn,one_apply_eq_self,one_apply_eq_self] at hi
  refine ⟨fun n => Q (y n),hq,?_⟩
  filter_upwards [hi,hy',hc,hg] with n hin he hb' hx'
  have hz : D (y n) = 0 := by
    apply hin
    rw [map_zero,← hx',← he]
    simp only [W,Z,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
      LinearMap.sub_apply,hR,map_add,hb']
    abel
  simpa only [W,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,zero_add] using he
end OrchardTriple.Correction
end
end SourcePerturb
section SourceExact
open Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*}
namespace LineMotion
variable (a : Site → Fin 3 → Label) (m : Label → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Three := ↥(redrawings a m) × ↥(redrawings a m) × ↥(redrawings a m)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def test (Y : Site → ℝ × ℝ) : ((Label → ℝ) × (Label → ℝ)) →ₗ[ℝ] (Site → Fin 3 → ℝ) where
  toFun w e := detTest (m ∘ a e) (fun r => w.1 (a e r) + w.2 (a e r) * (Y e).1)
  map_add' u v := by
    funext e r
    simp only [detTest_eq,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring
  map_smul' c w := by
    funext e r
    simp only [detTest_eq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def vary (u v : Label → ℝ) : Three a m →ₗ[ℝ] ((Label → ℝ) × (Label → ℝ)) where
  toFun q := (q.1.val + v*q.2.2.val, q.2.1.val + u*q.2.2.val)
  map_add' q r := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add] <;> ring
  map_smul' c q := by
    apply Prod.ext <;> simp [smul_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem test_kernel {X : Site → ℝ × ℝ} {h : Label → ℝ} (hg : GeneratedOne a X m h) :
    (test a m X).ker ≤ (vary a m m h).range := by
  intro w hw
  have he : AffineSection a X m w.1 w.2 :=
    fun e => congrFun (LinearMap.mem_ker.mp hw) e
  obtain ⟨u,hu,v,hv,z,hz,h0,h1⟩ := hg _ _ he
  exact ⟨(⟨u,hu⟩,⟨v,hv⟩,⟨z,hz⟩),Prod.ext h0.symm h1.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem composed {Y : Site → ℝ × ℝ} {u v : Label → ℝ}
    (hy : Incident a Y u v) (q : Three a m) : test a m Y (vary a m u v q) = 0 := by
  funext e
  have hh : q.1.val + (Y e).1 • q.2.1.val + (Y e).2 • q.2.2.val ∈ redrawings a m :=
    Submodule.add_mem _ (Submodule.add_mem _ q.1.property
      (Submodule.smul_mem _ _ q.2.1.property)) (Submodule.smul_mem _ _ q.2.2.property)
  refine Eq.trans ?_ (redraw_iff.mp hh e)
  change detTest _ (fun r => (q.1.val + v*q.2.2.val) (a e r) +
    (q.2.1.val + u*q.2.2.val) (a e r) * (Y e).1) = _
  congr 1
  funext r
  simp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hy e r]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem difference {X Y : Site → ℝ × ℝ} {h u v : Label → ℝ} (hi : Incident a X m h)
    (hy : Incident a Y u v) : test a m Y (h-v,m-u) = 0 := by
  funext e
  have hh : h + (Y e).1 • m - (Y e).2 • (1 : Label → ℝ) ∈ redrawings a m :=
    Submodule.sub_mem _ (Submodule.add_mem _ (redraw_offset _ _ _ _ hi)
      (Submodule.smul_mem _ _ (redraw_slope _ _))) (Submodule.smul_mem _ _ (redraw_one _ _))
  refine Eq.trans ?_ (redraw_iff.mp hh e)
  change detTest _ (fun r => (h-v) (a e r) + (m-u) (a e r) * (Y e).1) = _
  congr 1
  funext r
  simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
    smul_eq_mul,hy e r]
  ring
end LineMotion
variable {ι : Type*} {l : Filter ι} [Fintype Site] [Fintype Label]
    {atRole : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {m h : Label → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Liftable (atRole : Site → Fin 3 → Label) (m u v : Label → ℝ) : Prop :=
  ∃ b ∈ redrawings atRole m, (∀ i, b i ≠ 0) ∧ u * b ∈ redrawings atRole m ∧
    v * b ∈ redrawings atRole m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open LineMotion in
set_option maxHeartbeats 800000 in
theorem exact_projection (hi : Incident atRole X m h) (hgen : GeneratedOne atRole X m h)
    (Y : ι → Site → ℝ × ℝ) (u v : ι → Label → ℝ)
    (hX : ∀ e, Tendsto (fun n => Y n e) l (𝓝 (X e)))
    (hm : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i)))
    (hh : ∀ i, Tendsto (fun n => v n i) l (𝓝 (h i)))
    (hy : ∀ᶠ n in l, Incident atRole (Y n) (u n) (v n)) :
    ∀ᶠ n in l, Liftable atRole m (u n) (v n) := by
  let A (n) := test atRole m (Y n)
  let B (n) := vary atRole m (u n) (v n)
  let x (n) := (h - v n, m - u n)
  let H (e) := detTest (m ∘ atRole e)
  have ha (w) : Tendsto (fun n => A n w) l (𝓝 (test atRole m X w)) := by
    apply tendsto_pi_nhds.mpr
    intro e
    let f (z : ℝ × ℝ) (r) := w.1 (atRole e r) + w.2 (atRole e r) * z.1
    have ht : Tendsto (fun n => f (Y n e)) l (𝓝 (f (X e))) :=
      tendsto_pi_nhds.mpr fun _ =>
        tendsto_const_nhds.add (tendsto_const_nhds.mul (hX e).fst_nhds)
    exact ((H e).continuous_of_finiteDimensional.tendsto _).comp ht
  have hb (q) : Tendsto (fun n => B n q) l (𝓝 (vary atRole m m h q)) := by
    exact (tendsto_const_nhds.add ((tendsto_pi_nhds.mpr hh).mul tendsto_const_nhds)).prodMk_nhds
      (tendsto_const_nhds.add ((tendsto_pi_nhds.mpr hm).mul tendsto_const_nhds))
  have hx : Tendsto x l (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := m)).sub (tendsto_pi_nhds.mpr hm)
    have hv := (tendsto_const_nhds (x := h)).sub (tendsto_pi_nhds.mpr hh)
    rw [sub_self] at hu hv
    exact hv.prodMk_nhds hu
  obtain ⟨q,hq,hq'⟩ := Correction.kernel_lift _ _ (test_kernel _ _ hgen)
    A B ha hb (hy.mono fun _ hn => composed _ _ hn) x hx
      (hy.mono fun _ hn => difference _ _ hi hn)
  have hn : ∀ᶠ n in l, ∀ i, (1 + (q n).2.2.val i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun w : Three atRole m => 1 + w.2.2.val i) :=
      continuous_const.add ((continuous_apply _).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    exact ((hc.tendsto 0).comp hq).eventually
      (isOpen_ne.mem_nhds (by simp))
  filter_upwards [hq',hn] with n he hn'
  let a := (q n).1.val
  let c := (q n).2.1.val
  let b := (q n).2.2.val
  change (a + v n * b,c + u n * b) = (h - v n,m - u n) at he
  have hu : u n * (1 + b) = m - c := by
    have ht := congrArg Prod.snd he
    change c + u n * b = m - u n at ht
    rw [mul_add,mul_one]
    have ht' := eq_sub_iff_add_eq.mp ht
    rw [← ht']
    abel
  have hv : v n * (1 + b) = h - a := by
    have ht := congrArg Prod.fst he
    change a + v n * b = h - v n at ht
    rw [mul_add,mul_one]
    have ht' := eq_sub_iff_add_eq.mp ht
    rw [← ht']
    abel
  refine ⟨1+b,Submodule.add_mem _ (redraw_one _ _) (q n).2.2.property,hn',?_,?_⟩
  · rw [hu]
    exact Submodule.sub_mem _ (redraw_slope _ _) (q n).2.1.property
  · rw [hv]
    exact Submodule.sub_mem _ (redraw_offset _ _ _ _ hi) (q n).1.property
end OrchardTriple.FiniteRank
end
end SourceExact
end
end
