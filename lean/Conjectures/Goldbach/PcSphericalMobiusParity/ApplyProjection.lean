import Conjectures.Goldbach.PcSphericalMobiusParity.Orient
import Conjectures.Goldbach.PcSphericalMobiusParity.Tensor

open Finset CarryGap
noncomputable section
namespace SpherePC.Cfg

variable {h : ℕ} (a : Cfg h)

theorem same_tag {U : Finset (Fin h)} {g} (hg : a.mdl.fixed U g)
    (σ r) {z} (hz : z ∈ grid (a.mdl.pairs r)) {x y}
    (hx : x ∈ a.twoBox σ r Uᶜ z) (hy : y ∈ a.twoBox σ r Uᶜ z)
    (he : tag a.d Uᶜ x = tag a.d Uᶜ y) :
    g (a.ofTwo σ x) = g (a.ofTwo σ y) := by
  obtain ⟨hx,_,h1⟩ := a.ofTwo_ok _ _ _ hz hx
  obtain ⟨hy,_,h2⟩ := a.ofTwo_ok _ _ _ hz hy
  obtain ⟨hx,hx'⟩ := (a.cut_spec _ _ hz _).mp hx
  obtain ⟨hy,hy'⟩ := (a.cut_spec _ _ hz _).mp hy
  refine Model.fixed_eq hg (a.mdl.pairs_sub _ hy) (a.mdl.pairs_sub _ hx) ?_
    (fun i hi => (hx' i (mem_compl.mpr hi)).trans (hy' i (mem_compl.mpr hi)).symm)
  intro i hi
  have ht := congrFun he i
  simp only [tag,mem_compl,hi,not_true_eq_false,ite_false,Prod.mk.injEq] at ht
  exact mem_filter.mpr ⟨mem.mp (a.mdl.pairs_sub _ hx) i,
    reflPt_key (s := σ i) (x := (x.1 i,x.2 i)) (y := (y.1 i,y.2 i))
      a.hd (h1 i) (h2 i) ht.1 ht.2.1⟩

theorem frozen_bound {M} (hd : DD a.b a.d h M)
    {F} (hf : Flat (a.b^h) F) (σ) {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/20000)
    {g} (hg : a.mdl.fixed U g) {r} (hr : r ∈ grid a.mdl.plans)
    {z} (hz : z ∈ grid (a.mdl.pairs r)) :
    let t := grid (Model.cut (a.mdl.pairs r) Uᶜ z)
    ∑ w ∈ t, (2 * a.both σ F w * g w - g w^2) ≤ (t.card:ℝ) * M := by
  intro t
  let T := a.twoBox σ r Uᶜ z
  have h1 (w) (hw : w ∈ t) := a.toTwo_ok σ r Uᶜ hz hw
  have h2 (x) (hx : x ∈ T) := a.ofTwo_ok σ r Uᶜ hz hx
  have hcard : t.card = T.card :=
    card_bij' (fun w _ => a.toTwo σ w) (fun x _ => a.ofTwo σ x)
      (fun w hw => (h1 w hw).1) (fun x hx => (h2 x hx).1)
      (fun w hw => (h1 w hw).2) (fun x hx => (h2 x hx).2.1)
  have h0 (i) : (a.toTwo σ z).1 i < a.b ∧ (a.toTwo σ z).2 i < a.b := by
    have hh := a.pair_lt (a.mdl.pairs_sub _ hz) i
    exact ⟨orient_lt _ hh.1,orient_lt _ hh.2⟩
  have hs (i) : a.begins σ r i + a.len r i ≤ a.b := by
    have := a.len_le r i
    unfold begins start
    split <;> omega
  rw [hcard]
  refine le_trans (le_of_eq ?_) (hd Uᶜ _ _ (a.begins σ r) (a.len r) F hu (fun i _ => h0 i)
    (fun i _ => ⟨hs i,a.fits hr i⟩) hf (fun x => g (a.ofTwo σ x))
    (fun _ hx _ hy he => a.same_tag hg σ r hz hx hy he))
  exact sum_bij' (fun w _ => a.toTwo σ w) (fun x _ => a.ofTwo σ x)
    (fun w hw => (h1 w hw).1) (fun x hx => (h2 x hx).1)
    (fun w hw => (h1 w hw).2) (fun x hx => (h2 x hx).2.1)
    (fun w hw => by rw [(h1 w hw).2]; rfl)

theorem projected {M} (hd : DD a.b a.d h M)
    {F} (hf : Flat (a.b^h) F) (σ) {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/20000)
    {g} (hg : a.mdl.fixed U g) : a.mdl.test (a.both σ F) g ≤ M := by
  unfold Model.test
  rw [← a.mdl.marginal]
  apply a.mdl.joint_bound
  intro r hr
  rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr (a.mdl.pairs_ne hr).card_pos)]
  apply partition_bound _ (Model.restrict Uᶜ)
  intro z hz
  rw [Model.cut_eq Uᶜ hz]
  exact a.frozen_bound hd hf σ hu hg hr hz

theorem low_all {M} (hd : DD a.b a.d h M)
    {F} (hf : Flat (a.b^h) F) (σ) {S : Finset (Fin h)} {d : ℕ}
    (hs : h + d ≤ S.card + h/20000) :
    a.mdl.low S d M (a.both σ F) := by
  intro U _ hu g hg
  apply a.projected hd hf σ _ hg
  rw [card_compl,Fintype.card_fin]
  omega

end SpherePC.Cfg
