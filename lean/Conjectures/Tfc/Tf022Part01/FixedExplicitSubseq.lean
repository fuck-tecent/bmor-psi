import Conjectures.Tfc.Tf022Part01.FixedShapeCompact
import Conjectures.Tfc.Tf022Part01.BubbleScale
open TfcTf000 HardCap SmallSetInteraction MeasureTheory Filter Set
open scoped Topology
namespace CriticalScale
noncomputable def bubbleW (N : ℕ) (α p : ℝ) (x : Space N) :=
  (1+‖x‖^2/(bubbleScale N α)^2)^(-((N:ℝ)+α)/(2*p))
noncomputable def bubbleV (N : ℕ) (α : ℝ) (x : Space N) :=
  (1+‖x‖^2/(bubbleScale N α)^2)^(-((N:ℝ)-α)/2)

theorem fixed_explicit_subsequence {N : ℕ} {α p : ℝ} (hn : 1≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 2<p) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 (2*N*p/((N:ℝ)+α)))) (hqr : ∀ j, 2*N*p/((N:ℝ)+α)<q j)
    (hg : ∀ j, frozenGround N α p (q j) (u j)) (z : ℕ → Space N) (v : ℕ → Profile N) (R : ℕ → ℝ)
    (hwit : ∀ j, CenteredWitness ⟨N,α,p,q j⟩ (u j) (z j) (v j) (R j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    let l := fun j => (M j)^((q j-2*p)/α)
    let w := fun j x => v j (l j • x)/M j
    let r := 2*N*p/((N:ℝ)+α)
    let t := 2*N/((N:ℝ)+α)
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n => w (φ n)) (bubbleW N α p) atTop ∧
      TendstoLocallyUniformly (fun n => densityPotential N α (absPow p (w (φ n)))) (bubbleV N α) atTop ∧
      Tendsto (fun n => eLpNorm (fun x => (w (φ n) x)^p-(bubbleW N α p x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => w (φ n) x-bubbleW N α p x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) := by
  intro M l w r t
  obtain ⟨_,_,_,_,_,W,φ,hφ,h0,hV,hw,_,_,hEq,h₁,h₂,_,A,hA,hshape⟩ := fixed_shape_compact hn ha han hp hq hqr hg z v R hwit
  have hαN := han.trans_le (min_le_right _ _)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hN ha
  have ha' := bubble_scale_unique hn ha hαN hA W h0 (hEq 0) hshape
  have hW : (W : Profile N) = bubbleV N α := by
    funext x; unfold bubbleV; rw [←ha']; exact hshape x
  have hex : (-((N:ℝ)-α)/2)*(r-p)⁻¹ = -((N:ℝ)+α)/(2*p) := by
    have hr : r-p=p*((N:ℝ)-α)/((N:ℝ)+α) := by dsimp [r]; field_simp <;> ring
    rw [hr]; field_simp [sub_ne_zero.mpr hαN.ne',show p≠0 by linarith] <;> ring
  have hb : (fun x => (W x)^((r-p)⁻¹))=bubbleW N α p := by
    funext x
    rw [show W x=bubbleV N α x from congrFun hW x]
    unfold bubbleV bubbleW
    rw [←Real.rpow_mul (by positivity : 0≤1+‖x‖^2/(bubbleScale N α)^2),hex]
  refine ⟨φ,hφ,?_,?_,?_,?_⟩
  · rw [←hb]; exact hw
  · rw [←hW]; exact hV
  · rw [←hb]; exact h₂
  · rw [←hb]; exact h₁
end CriticalScale
