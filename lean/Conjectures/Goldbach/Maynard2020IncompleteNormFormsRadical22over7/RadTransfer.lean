import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MaynardLimit
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.SliceMesh

/-! Transfer to general products with a free prime in an interval.
   We adapt the mesh and model estimates in Maynard2020IncompleteNormFormsAsymptotic4k
   (GridGoal and MaynardLimit, commit 2089407, Apache-2.0). -/

namespace MaynardBilinear
open NumberField Filter Finset CMGold MaynardMaximal MaynardHarman MaynardClassOrbit
open MaynardGridMoment MaynardOrderPartition MaynardTruncated MaynardQuantitativeBrun
open MaynardCell MaynardLocalization MaynardFrozenSeries MaynardMixedModes
open MaynardComparison (window)
open scoped Classical Topology nonZeroDivisors
noncomputable section
namespace PrimeSlices

variable {K : Type} [Field K] [NumberField K] {H Y z n k θ : ℕ} {a c w v τ X ε : ℝ}

theorem representation (B : PrimeSlices K H τ v)
    {S : Finset (Ideal (𝓞 K))} (ha : 0 < a) (hac : a < c)
    (hw : 0 < w) (hw' : w ≤ 1) (hS : ∀ J ∈ S, 2 ≤ J.absNorm)
    (r : Ideal (𝓞 K) → ℕ)
    (hc : ∀ F ∈ B.columns, (primorial z).Coprime F.absNorm) {M : ℝ}
    (hm : (∑ V ∈ smallSets K H ⌊(H:ℝ)^τ⌋₊ v ((H:ℝ)^v),
      1/((modulus V).absNorm:ℝ)) ≤ M) :
    sliceRepresentation n H z a c w τ M S B.columns ∅ r (fun _ => 1) := by
  refine ⟨B.support,fun V => ((modulus V).absNorm:ℝ),B.lo,B.hi,fun _ => 1,
    fun V _ x => B.slab V x w, B.support_mass hm,?_,?_⟩
  · intro V hv
    have hV := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (modulus_ne_zero (B.sub_pool hv)))
    exact ⟨Nat.one_le_cast.mpr hV, B.lower V hv, B.upper V hv,by norm_num,
      fun J x hx => B.slab_slice hv hw.le hx J⟩
  intro J hj F hf x
  have hy := (rowSupport_grid ha hac hw hw' (hS J hj) hf).2.1
  have hx : 0 < x := normLeft_pos hw F
  rw [meanRow,fiberMean_eq_window hw hy,B.slab_total hw.le hx hc r J,sum_div]

private theorem mesh_limit (hw : 0 < w) (hw' : w ≤ 1) (hY : 2*X ≤ (Y:ℝ))
    {t : ℤ} (ht : meshLeft w t ≤ X) : meshLeft w t * (1+w) ≤ (Y:ℝ) := by
  rw [mul_comm]
  exact (mul_le_mul (by linarith : 1+w ≤ 2) ht (meshLeft_pos hw t).le (by norm_num)).trans hY

private theorem signed_double_sum {α β : Type*} (W : Finset α) (Z : Finset β)
    (f : α → β → ℂ) (σ d : α → ℝ) {R M : ℝ}
    (hR : 0 ≤ R) (hs : ∀ V ∈ W, |σ V| = 1)
    (hf : ∀ V ∈ W, ∑ t ∈ Z, ‖f V t‖ ≤ R/d V)
    (hm : ∑ V ∈ W, 1/d V ≤ M) :
    ‖∑ t ∈ Z, ∑ V ∈ W, σ V • f V t‖ ≤ M*R := by
  rw [sum_comm,mul_comm M]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hR)
  rw [mul_sum]
  apply sum_le_sum
  intro V hv
  rw [←Finset.smul_sum,norm_smul,Real.norm_eq_abs,hs V hv,one_mul,mul_one_div]
  exact (norm_sum_le ..).trans (hf V hv)

set_option maxHeartbeats 600000 in
theorem mesh (R0 : ∀ H : ℕ, PrimeSlices K H τ v) (n : ℕ) (c : ℝ)
    (hτ : 0 < τ) (hτv : τ ≤ v) :
    meshEstimate K n c (fun _ => ∅)
      (fun H _ => (R0 H).columns) (fun _ _ => 1) := by
  intro B hB L hL
  have hL' := (le_max_left ..).trans_lt hL
  obtain ⟨κ₀,C₀,R,hk₀,hc₀,hR,h⟩ := relative_mesh_contrast K τ hτ L B hL' hB.le
  obtain ⟨M,hM,hMass⟩ := extension_mass K hτ hτv
  refine ⟨κ₀,C₀,M*R,hk₀,hc₀,by positivity,?_⟩
  intro κ W hκ hκ' hW
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h κ W hκ hκ' hW,cutoff_le_power hκ (hc₀.trans_le hW) hτ,
    hlog.eventually_ge_atTop 1,eventually_gt_atTop (1:ℕ),ht'.eventually_ge_atTop 2,
    pool_modulus_coprime K hτ B] with H he hz hh hH hlarge hcop
  intro Y z w S r hr i j X hX hXY Z hZ d hd hNd I f hf s F hF hF'
  have h₁ : 1 < (H:ℝ) := by exact_mod_cast hH
  have hw : 0 < w := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
  have hw' : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hh (by linarith)
  let A := (R0 H).support
  have hc (P) (hp : P ∈ (R0 H).columns) : (primorial z).Coprime P.absNorm :=
    subprimorial hz ((R0 H).coprime hp)
  let G := fun V t => primeContrast
    (blockPrimes ((R0 H).block S r i j V) (modulus V) w t)
    (screenedWindow K z (meshLeft w t) w) (modulus V) (relativeWeight I f d s (F t))
  refine le_trans (le_of_eq (congrArg norm (sum_congr (s₁:=Z) rfl
    (fun t ht => (R0 H).centered_sum hw (mesh_limit hw hw' hXY (hZ t ht)) S r i j hc
      (relativeWeight I f d s (F t)))))) ?_
  rw [mul_assoc M R w,mul_assoc M]
  refine signed_double_sum A Z G (fun _ => (1:ℝ)) (fun V => ((modulus V).absNorm:ℝ))
    (by positivity) (fun _ _ => by simp) ?_ ((R0 H).support_mass (hMass H h₁ hlarge _))
  intro V hv
  have hs := (R0 H).sub_pool hv
  let P : (Ideal (𝓞 K))⁰ := ⟨modulus V,mem_nonZeroDivisors_of_ne_zero (modulus_ne_zero hs)⟩
  obtain ⟨ha,hp⟩ := (R0 H).block_conditions S r i j hv
  exact he X hX Z hZ _ ha hp hd hNd (I:=I) (V:=P) (hcop hd hNd hs) hf s F
    (fun t _ => hF t) (fun t _ => hF' t)

def rect (W S T : Finset (Ideal (𝓞 K))) (f : Ideal (𝓞 K) → ℝ) : ℝ :=
  ∑ D ∈ T, ∑ J ∈ S with D*J ∈ W, f (D*J)

theorem rect_eq (W S T : Finset (Ideal (𝓞 K))) (f : Ideal (𝓞 K) → ℝ)
    (r : Ideal (𝓞 K) → ℕ) :
    rect W S T f = orderedSum W S T ∅ r (fun _ => 1) f := by
  simp [rect,orderedSum,first,active]

set_option maxHeartbeats 800000 in
theorem transfer (hn : 0 < n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hk : 1 ≤ k) (h3 : 3*k < n) (hθpos : 0 < θ)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (ha : 0 < a) (hac : a < c) {M : ℕ} (b : Fin (n-k) → Fin M)
    (hband : MaynardCell.inBand (n:=n) (k:=k) θ b a c) (hb : ∀ i, 1 ≤ (b i).val)
    (hε : buffer n ε) (hτ : 0 < τ) (ht : τ ≤ ε) (hτv : τ ≤ v)
    (B : ∀ H : ℕ, PrimeSlices K H τ v) (S : ℕ → Finset (Ideal (𝓞 K)))
    (hprof : ∀ᶠ H : ℕ in atTop, S H ⊆ idealBall K ⌊c*(H:ℝ)^n⌋₊ ∧
      (∀ J ∈ S H, (primorial ⌊(H:ℝ)^τ⌋₊).Coprime J.absNorm) ∧
      (B H).columns ⊆ idealBall K (H^(2*n)) ∧ columnRange n k H ε (B H).columns) :
    Tendsto (fun H => rect (window K n a c H) (S H) (B H).columns
      (MaynardCell.discrepancy hn E b a c H) / MaynardStatement.scale (n-k) H) atTop (𝓝 0) := by
  have hgrid := grid_of_mesh hn E k (ha.trans hac) hε.1 _ _ _
    (fun _ _ _ _ _ => by norm_num) (mesh B n c hτ hτv)
  refine estimate_of_grid hn E hk h3 hθ ha hac hε.1 b hband hb S _ _ _
    (fun H => rect (window K n a c H) (S H) (B H).columns
      (MaynardCell.discrepancy hn E b a c H)) hgrid ?_ ?_
  · filter_upwards [hprof] with H hh
    exact ⟨hh.1,fun _ => 0,by simp [ranked],hh.2.2.1,hh.2.2.2,
      fun _ _ => by norm_num,rect_eq _ _ _ _ _⟩
  intro L hL
  obtain ⟨W,hW,hw⟩ := extension_mass K hτ hτv
  obtain ⟨κ₀,C₀,hk',hc',hh⟩ := represented_model hn E hk h3 hθpos hθ ha hac hε hτ ht hL hW
  refine ⟨κ₀,C₀,hk',hc',?_⟩
  intro κ C hκ hκ' hC η hη
  have htt := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh κ C hκ hκ' hC η hη,htt.eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℕ),hprof] with H h hlarge hH hp
  intro r hr V
  have hH' : 1 < (H:ℝ) := by exact_mod_cast hH
  refine h M b hband (S H) (B H).columns ∅ r (fun _ => 1) hp.2.2.2
    (by simp) (fun _ _ => by norm_num) (fun _ h => (B H).coprime h)
    (fun _ hj _ _ _ _ => hp.2.1 _ hj) ?_
  intro hv hw₀ hw₁ hz
  exact (B H).representation ha hac hw₀ hw₁ hv r
    (fun F hF => subprimorial hz ((B H).coprime hF)) (hw H hH' hlarge _)

end PrimeSlices
end
end MaynardBilinear
