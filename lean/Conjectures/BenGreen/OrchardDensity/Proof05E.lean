import Conjectures.BenGreen.OrchardDensity.Proof05D

noncomputable section
section
section SourceSectionImage
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label σ : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {d : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem images_finite [Fintype Label] (m h : Label → ℝ) (v : Label → σ → ℝ) (d : ℕ) :
    FiniteDimensional ℝ (images m h v d) := by
  let T : (images m h v d) →ₗ[ℝ] (Label → Fin (d+1) → ℝ) :=
    { toFun := fun p i j => (p.val i).coeff j
      map_add' := by intro p q; funext i j; simp
      map_smul' := by intro z p; funext i j; simp }
  apply FiniteDimensional.of_injective T
  intro p q he
  apply Subtype.ext
  funext i
  apply Polynomial.ext
  intro j
  by_cases hj : j < d+1
  · exact congrFun (congrFun he i) ⟨j, hj⟩
  · have hl : d < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((images_degree p.property i).trans_lt hl),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((images_degree q.property i).trans_lt hl)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Valid (a : Site → Fin 3 → Label) (X : Site → ℝ × ℝ) (m : Label → ℝ)
    (q : Rows Label) : Prop :=
  Compatible a m fun e r => (q (a e r)).eval (X e).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem images_valid (hi : Incident a X m h)
    (hv : ∀ j, (fun i => v i j) ∈ redrawings a m)
    {p : Rows Label} (hp : p ∈ images m h v d) : Valid a X m p := by
  obtain ⟨G, _, _, he⟩ := hp
  intro e
  have hw : (∑ j, value (G j) (X e) • (fun i => v i j)) ∈ redrawings a m :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)
  have hh : (fun r => (p (a e r)).eval (X e).1) =
      (∑ j, value (G j) (X e) • (fun i => v i j)) ∘ a e := by
    funext r
    rw [← he, line_eval, ← hi e r, Prod.mk.eta, value_proj, Function.comp_apply, Finset.sum_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  dsimp only
  rw [hh]
  exact (redraw_iff.mp hw) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem images_represent {p : Rows Label} (hp : p ∈ images m h v d) (hd : d ≤ 1) :
    Slope.Represents m h v d 2 (fun i x => (p i).eval x) := by
  obtain ⟨G, hG, hu, he⟩ := hp
  have hh : (fun i x => (p i).eval x) =
      (fun i x => value (proj (v i) G) (x, m i*x + h i)) := by
    funext i x
    rw [← he, line_eval]
  rw [hh]
  exact represents G (fun j => (hG j).trans (by omega)) hu
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Valid.sub {p q : Rows Label} (hp : Valid a X m p) (hq : Valid a X m q) :
    Valid a X m (p-q) := by
  intro e
  have hh : (fun r => ((p-q) (a e r)).eval (X e).1) =
      (fun r => (p (a e r)).eval (X e).1) - (fun r => (q (a e r)).eval (X e).1) := by
    funext r
    simp only [Pi.sub_apply, Polynomial.eval_sub]
  dsimp only
  rw [hh, map_sub, hp e, hq e, sub_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Valid.smul {p : Rows Label} (hp : Valid a X m p) (z : ℝ) :
    Valid a X m (z • p) := by
  intro e
  have hh : (fun r => ((z • p) (a e r)).eval (X e).1) =
      z • (fun r => (p (a e r)).eval (X e).1) := by
    funext r
    simp only [Pi.smul_apply, Polynomial.eval_smul]
  dsimp only
  rw [hh, map_smul, hp e, smul_zero]
end OrchardTriple.FiniteRank.Section
end
end SourceSectionImage
end
end
