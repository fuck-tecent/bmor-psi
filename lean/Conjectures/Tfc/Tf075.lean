import Conjectures.Tfc.Tf075.Energy
import Conjectures.Tfc.Tf075.Decay
import Conjectures.Tfc.Tf075.Kernel
import Conjectures.Tfc.Tf075.Extract
import Conjectures.Tfc.Tf075.Scalar
import Conjectures.Tfc.Tf075.Peak
import Conjectures.Tfc.Tf075.Tf072Payment

/-!
# Radial nondegeneracy in an open parameter window

A sequence of counterexamples gives two compact families of potentials.
The first identifies a centered hard-cap minimizer by restoration of the
constraint. The second retains a normalized nonzero radial mode. Off the
contact sphere its density multiplier converges to the clipped derivative.
The limiting Jacobi equation then contradicts the rigidity result of TF-072.

The local dependency modules adapt the verified proofs of TF-000, TF-001,
TF-004 and TF-072 by kamyururi, TF-039 by epiclolia and TF-024 by team109.
-/

open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}
lemma compact_ground (hp : Profiles a p q v) (hm : BoundedMom p q v)
    (hen : Envelope p q v m) {V : X → ℝ} (hV : Continuous V)
    (hconv : ∀ x, Tendsto (fun n => conv (a n) (absPow (p n) (v n)) x) atTop (𝓝 (V x))) :
    ∃ u, cap u ∧ ∀ᵐ y ∂volume, Tendsto (fun n => coef (p n) (q n) (v n) y) atTop (𝓝 (jdens u y)) := by
  let u (x : X) := min ((V x)^2) 1
  have hu : Continuous u := (hV.pow 2).min continuous_const
  have hv (x : X) : Tendsto (fun n => v n x) atTop (𝓝 (u x)) := hp.recover (hconv x)
  have hb (x : X) : u x ∈ Icc 0 1 :=
    ⟨le_min (sq_nonneg _) zero_le_one, min_le_right _ _⟩
  have hne : ¬u =ᵐ[volume] (fun _ => 0) := by
    intro hz
    have hz' := (Continuous.ae_eq_iff_eq volume hu continuous_const).mp hz
    have hn : 1/2 ≤ u 0 :=
      ge_of_tendsto (hv 0) (Eventually.of_forall fun n => (hp.pos_peak n).le)
    rw [hz'] at hn
    norm_num at hn
  have hc : capMin u := optimal hp hm hen hv hu
    (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2) hne
  have hcenter : centered u := HardCap.center_limit (N:=3) (v:=v) (u:=u) hp.cen
    (ae_of_all _ hv) hb
  have huV : V = pot u := by
    funext x
    have hd : ∀ᵐ y ∂volume, Tendsto (fun n => absPow (p n) (v n) y) atTop
        (𝓝 (absPow (N:=3) (3/2) u y)) := by
      exact ae_of_all _ fun y => (hv y).abs.rpow hp.pl (Or.inr (by norm_num))
    exact tendsto_nhds_unique (hconv x) (conv_tendsto hp.al hen.guard hen.density hd x)
  have hclip : clipped u := ae_of_all _ fun x => by rw [← huV]
  have hcap : cap u := ⟨hc, ae_of_all _ fun x => (hb x).1, hcenter, hclip⟩
  refine ⟨u,hcap,?_⟩
  filter_upwards [pot_ne_one_ae hcap] with x hx
  have hx' := hconv x
  rw [huV] at hx'
  exact hp.coef_lim hx' (pot_pos hcap x) hx

theorem solve (hj : JacobiGoal) : Claim := by
  by_contra h
  obtain ⟨a,p,q,v,W,hp,hW⟩ := extract h
  have hb := moment_bound hp
  obtain ⟨m,hen⟩ := envelope hp hb
  obtain ⟨i,hi,V,hV,hvi,_⟩ := conv_compact hp.al hen.guard hen.density
  obtain ⟨u,hu,hcoef⟩ := compact_ground (hp.subseq hi) (moment_bound (hp.subseq hi))
    (hen.subseq i) hV hvi
  let g (n : ℕ) (y : X) := coef (p (i n)) (q (i n)) (v (i n)) y * W (i n) y
  have hg : ∀ n, under m (g n) :=
    fun n => jac_under (hen.linear _) (hW _).cont (hW _).bdd
  obtain ⟨j,hj',Z,hZ,hz,hn⟩ := conv_compact (hp.subseq hi).al hen.guard hg
  have hw (x : X) : Tendsto (fun n => W (i (j n)) x) atTop (𝓝 (Z x)) :=
    (hz x).congr' (Eventually.of_forall fun n => ((hW _).eqn x).symm)
  apply hn
  · intro n
    obtain ⟨x,hx⟩ := (hW (i n)).large
    exact ⟨x, by rw [(hW (i n)).eqn x] at hx; exact hx⟩
  apply hj u hu Z _ hZ
  · refine ⟨1, fun x => le_of_tendsto (hw x).abs (Eventually.of_forall fun n => (hW _).bdd x)⟩
  · intro x
    have hl : ∀ᵐ y ∂volume, Tendsto (fun n => g (j n) y) atTop (𝓝 (jdens u y * Z y)) := by
      filter_upwards [hcoef] with y hy
      exact (hy.comp hj'.tendsto_atTop).mul (hw y)
    have ht := conv_tendsto (hp.al.comp (hi.comp hj').tendsto_atTop) hen.guard
      (fun n => hg (j n)) (f := fun y => jdens u y * Z y) hl x
    refine (tendsto_nhds_unique (hz x) ht).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc _ _ _).symm)
  · intro x y he
    exact tendsto_nhds_unique ((hw x).congr' (Eventually.of_forall fun n => (hW _).rad x y he)) (hw y)
end Near75
lemma Near75.jac_known : JacobiGoal := fun u hu =>
  (TF075Prior.Scout072.Cert.solved_072.1 u hu).2


theorem Conjectures.Tfc.Tf075 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u : X → ℝ, ground u → ∃ z : X,
      (∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, u (x+z)=f ‖x‖) ∧
      ∀ W : X → ℝ, Continuous W → (∃ C : ℝ, ∀ x, |W x| ≤ C) →
      (∀ x y : X, ‖x‖=‖y‖ → W x=W y) →
      (∀ x, W x=∫ y : X, K (x-y) * (p*|u (y+z)|^(2*p-2) / ((2-p)+(q-p)*|u (y+z)|^(q-2))) * W y) →
      ∀ x, W x=0;
    ∃ d Q : ℝ, 0 < d ∧ ∀ α p q : ℝ, |α-1| < d → |p-3/2| < d → 0 < α → α < 3 → 1+α/3 < p → 6*p/(3+α) < q → Q ≤ q → target 3 α p q) := by
  exact Near75.solve Near75.jac_known
