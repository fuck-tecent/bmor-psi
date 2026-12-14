import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeomDiagonal

/-! A Cauchy bound at two cusps with restricted moduli. The second
self-correlation is exactly diagonal on each occupied congruence class. -/
noncomputable section
namespace TDAP.Geo
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped ComplexConjugate Classical

private theorem cluster_bound {R s H : ℕ} (hR : 0 < R) (hs : 0 < s)
    (A : ZMod H → Prop) (z : ZMod H × ZMod H) {Y κ : ℝ} (hY : 0 < Y)
    (hsmall : 128*Y*κ < ((R*s:ℕ):ℝ)) {β : Beta} (hb : GoodBeta β)
    (hn : ∀ t, β t ≠ 0 → |t.2| ≤ κ)
    {F : Point → ℂ} {φ : ℝ → ℂ} (hF : MatTest F) (hG : MatTest (seed Y φ β))
    {B D : ℝ} (hleft : (left (R*s) H F).re ≤ B)
    (hD : (∫ w, ‖seed Y φ β w‖^2 ∂μ) ≤ D) :
    ‖∑' g : Γ R, (cluster s H A z).indicator
        (fun u => corr F (seed Y φ β) (τ R * realSL u.val)) g‖ ≤
      Real.sqrt B * Real.sqrt D := by
  by_cases h : (cluster (R:=R) s H A z).Nonempty
  · obtain ⟨g,hg⟩ := h
    let b := τ R * realSL g.val
    let G := seed Y φ β
    have hc := subgroup_cs (level (R*s) H) hF (hG.translate b)
    have hd := right_diagonal hR hs hg hY hsmall hb hn hG
    dsimp only at hd
    rw [level_tsum,hd] at hc
    have hnn : 0 ≤ ∫ w, ‖G w‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    let J : Γ R → ℂ := fun u => corr F G (τ R * realSL u.val)
    have he : (∑' g : Γ R, (cluster s H A z).indicator J g) =
        ∑' δ : level (R*s) H, corr F (G ∘ act b) (realSL δ.val) := by
      rw [← tsum_subtype (cluster s H A z) J,
        ← (clusterEquiv hR hs hg).tsum_eq (fun u => J u.val)]
      apply tsum_congr
      intro δ
      change corr F G (τ R * realSL (g.val * δ.val)) = _
      rw [corr_translate,map_mul,← mul_assoc]
    rw [he]
    refine (Real.le_sqrt_of_sq_le hc).trans ?_
    rw [Real.sqrt_mul' _ hnn]
    exact mul_le_mul (Real.sqrt_le_sqrt hleft) (Real.sqrt_le_sqrt hD)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    simp only [Set.indicator_empty,tsum_zero,norm_zero]
    positivity

private theorem sum_cluster {R s H : ℕ} [NeZero H] (A : ZMod H → Prop)
    (J : Γ R → ℂ) (g : Γ R) :
    (∑ z : ZMod H × ZMod H, (cluster s H A z).indicator J g) =
      if (s:ℤ) ∣ g.val 0 0 ∧ A (g.val 0 0 : ZMod H) then J g else 0 := by
  rw [Finset.sum_eq_single (key s H g)]
  · simp only [Set.indicator,cluster,Set.mem_ofPred_eq,and_true]
  · intro z _ hz
    exact Set.indicator_of_notMem (fun h : g ∈ cluster s H A z => hz h.2.2.symm) _
  · simp

theorem geom_cs {R s H : ℕ} (hR : 2 ≤ R) (hs : 0 < s) (hH : 0 < H)
    (A : ZMod H → Prop) {T Y κ : ℝ} (hT : 0 < T) (hY : 0 < Y)
    (hsmall : 128*Y*κ < ((R*s:ℕ):ℝ))
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (hn : ∀ t, β₂ t ≠ 0 → |t.2| ≤ κ)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    {B D : ℝ} (hleft : (left (R*s) H (seed T φ₁ β₁)).re ≤ B)
    (hD : (∫ x in Set.Ico (0:ℝ) 1, ‖φ₂ x‖^2) ≤ D) :
    let f := fun t : Triple R => if selected s H A t then
      corr (seed T φ₁ β₁) (seed Y φ₂ β₂) (W hR t) else 0
    Summable f ∧ ‖∑' t, f t‖ ≤ (H:ℝ)^2 * Real.sqrt B * Real.sqrt (128000*Y*D) := by
  let _ : NeZero H := ⟨hH.ne'⟩
  obtain ⟨K,hK⟩ := hI
  have hF := (chartTest_seed hT hb₁ hf₁ ⟨K,fun x => (hK x).1⟩).mat
  have hG := (chartTest_seed hY hb₂ hf₂ ⟨K,fun x => (hK x).2⟩).mat
  have hL := (seed_L2 hY hb₂ hf₂ ⟨K,fun x => (hK x).2⟩).trans
    (mul_le_mul_of_nonneg_left hD (by positivity))
  let J : Γ R → ℂ := fun g => corr (seed T φ₁ β₁) (seed Y φ₂ β₂) (τ R * realSL g.val)
  have hJ : Summable J :=
    (subgroup_summable (Γ R) hF (hG.translate (τ R))).congr (fun g => corr_translate _ _ _ _)
  let V := fun z : ZMod H × ZMod H => (cluster s H A z).indicator J
  have hV (z : ZMod H × ZMod H) (_ : z ∈ univ) : Summable (V z) := hJ.indicator _
  let U := fun g : Γ R => ∑ z, V z g
  let f := fun t : Triple R => if selected s H A t then
    corr (seed T φ₁ β₁) (seed Y φ₂ β₂) (W hR t) else 0
  have he : f = U ∘ (frickeTriple hR) := by
    funext t
    refine Eq.trans ?_ (sum_cluster (s:=s) A J (frickeTriple hR t)).symm
    have heq : (frickeTriple hR t).val 0 0 = t.val.2.1 := rfl
    rw [heq]
    unfold f selected
    split <;> rfl
  change Summable f ∧ ‖∑' t, f t‖ ≤ _
  rw [he,(frickeTriple hR).summable_iff, show (∑' t, (U ∘ frickeTriple hR) t) = ∑' g, U g
    from (frickeTriple hR).tsum_eq U]
  refine ⟨summable_sum hV,?_⟩
  unfold U
  rw [Summable.tsum_finsetSum hV]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ =>
    cluster_bound (by omega : 0 < R) hs A z hY hsmall hb₂ hn hF hG hleft hL)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, ZMod.card,
    Nat.cast_mul]
  exact le_of_eq (by ring)

end TDAP.Geo
