import Conjectures.BenGreen.OrchardDensity.Proof05E

noncomputable section
section
section SourceSectionProjection
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label σ : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lin (f g : ℝ) : Polynomial ℝ := Polynomial.C f + Polynomial.C g * Polynomial.X
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lin_degree (f g : ℝ) : (lin f g).natDegree ≤ 1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  refine max_le (by simp) ?_
  exact (Polynomial.natDegree_mul_le).trans (by simp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lin_eval (f g x : ℝ) : (lin f g).eval x = f + g*x := by simp [lin]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem unrepresented
    (hn : ¬ Slope.AffineRepresented a X m h v 2 ∨ ¬ Slope.ConstantRepresented a m h v 2) :
    ∃ d ∈ ({0, 1} : Finset ℕ), ∃ q : Rows Label, Valid a X m q ∧
      (∀ i, (q i).natDegree ≤ d) ∧ q ∉ images m h v d := by
  rcases hn with ha | hq
  · unfold Slope.AffineRepresented at ha
    push Not at ha
    obtain ⟨f, g, hs, hu⟩ := ha
    refine ⟨1, by simp, fun i => lin (f i) (g i), ?_, fun _ => lin_degree _ _, ?_⟩
    · simpa only [Valid, lin_eval, AffineSection] using hs
    · intro he
      apply hu
      simpa only [lin_eval] using images_represent he (by decide)
  · unfold Slope.ConstantRepresented at hq
    push Not at hq
    obtain ⟨f,hs,hu⟩ := hq
    refine ⟨0, by simp, fun i => Polynomial.C (f i), ?_, fun _ => by simp, ?_⟩
    · simpa only [Valid, Compatible, Polynomial.eval_C,redraw_iff,Function.comp_def] using hs
    · intro he
      apply hu
      simpa only [Polynomial.eval_C] using images_represent he (by decide)
variable [Fintype Label] {ρ : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Perpendicular (ρ : ℝ) (m h : Label → ℝ) (v : Label → σ → ℝ)
    (d : ℕ) (q : Rows Label) : Prop :=
  ∀ p ∈ images m h v d, pairing ρ m h q p = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Perpendicular.smul {q : Rows Label} (hp : Perpendicular ρ m h v d q) (z : ℝ) :
    Perpendicular ρ m h v d (z • q) := by
  intro p h'
  rw [map_smul, LinearMap.smul_apply, hp p h', smul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Perpendicular.along {q : Rows Label} (hp : Perpendicular ρ m h v d q)
    (G : σ → Poly) (hG : ∀ j, (G j).totalDegree ≤ d+1)
    (hd : ∀ i, (dSlope (m i))^[d+1] (proj (v i) G) = 0) :
    ∑ i, alongQ (weighted ρ (proj (v i) G)) (m i) (h i) (q i) = 0 := by
  simp_rw [projected_along]
  exact hp (fun i => line (m i) (h i) (proj (v i) G)) ⟨G, hG, hd, fun _ => rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem perpendicular_solution (hi : Incident a X m h) (hh : ∀ i, rad2 (m i) (h i) < ρ^2)
    (hv : ∀ j, (fun i => v i j) ∈ redrawings a m)
    (hn : ¬ Slope.AffineRepresented a X m h v 2 ∨ ¬ Slope.ConstantRepresented a m h v 2) :
    ∃ d ∈ ({0, 1} : Finset ℕ), ∃ q : Rows Label, Valid a X m q ∧
      (∀ i, (q i).natDegree ≤ d) ∧ Perpendicular ρ m h v d q ∧ q ≠ 0 := by
  obtain ⟨d, hd, q, hs, hq, hu⟩ := unrepresented hn
  let _ := images_finite m h v d
  obtain ⟨p, hp, he⟩ := projection hh (images m h v d) q
  refine ⟨d, hd, q-p, hs.sub (images_valid hi hv hp), ?_, he, sub_ne_zero.mpr ?_⟩
  · intro i
    exact Polynomial.natDegree_sub_le _ _ |>.trans (max_le (hq i) (images_degree hp i))
  · exact fun hz => hu (hz.symm ▸ hp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Saturated (q : Rows Label) : Prop := ∃ i, ∃ j : Fin 3, |(q i).coeff j.val| = 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem normalize {q : Rows Label} (hd : ∀ i, (q i).natDegree ≤ 2) (hq : q ≠ 0) :
    ∃ z : ℝ, (∀ i, Bounded 1 ((z • q) i)) ∧ Saturated (z • q) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hq
  let f : Label × Fin 3 → ℝ := fun w => |(q w.1).coeff w.2.val|
  let j : Fin 3 := ⟨(q i).natDegree, Nat.lt_succ_iff.mpr (hd i)⟩
  have hp : 0 < f (i,j) := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hi)
  obtain ⟨w, _, hw⟩ := (univ : Finset (Label × Fin 3)).exists_max_image f
    ⟨(i,j), mem_univ _⟩
  have hs : 0 < f w := hp.trans_le (hw _ (mem_univ _))
  refine ⟨(f w)⁻¹, ?_, w.1, w.2, ?_⟩
  · intro l
    refine ⟨(Polynomial.natDegree_smul_le _ _).trans (hd l), fun k hk => ?_⟩
    rw [Pi.smul_apply, Polynomial.coeff_smul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, mul_one]
    exact hw (l, ⟨k, Nat.lt_succ_iff.mpr hk⟩) (mem_univ _)
  · rw [Pi.smul_apply, Polynomial.coeff_smul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem normalized_solution (hi : Incident a X m h) (hh : ∀ i, rad2 (m i) (h i) < ρ^2)
    (hv : ∀ j, (fun i => v i j) ∈ redrawings a m)
    (hn : ¬ Slope.AffineRepresented a X m h v 2 ∨ ¬ Slope.ConstantRepresented a m h v 2) :
    ∃ d ∈ ({0, 1} : Finset ℕ), ∃ q : Rows Label, Valid a X m q ∧
      (∀ i, (q i).natDegree ≤ d) ∧ Perpendicular ρ m h v d q ∧
      (∀ i, Bounded 1 (q i)) ∧ Saturated q := by
  obtain ⟨d, hd, q, hs, hq, hu, hn⟩ := perpendicular_solution hi hh hv hn
  have hd' : d ≤ 2 := by simp at hd; omega
  obtain ⟨z, hb, hz⟩ := normalize (fun i => (hq i).trans hd') hn
  exact ⟨d, hd, z • q, hs.smul z, fun i => (Polynomial.natDegree_smul_le _ _).trans (hq i),
    hu.smul z, hb, hz⟩
end OrchardTriple.FiniteRank.Section
end
end SourceSectionProjection
section SourceSectionSamples
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem positive_minimum {E : Type*} [TopologicalSpace E] {S : Set E}
    (hs : IsCompact S) (f : E → ℝ) (hf : Continuous f)
    (hp : ∀ x ∈ S, 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε ≤ f x := by
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx, hu⟩ := hs.exists_isMinOn hn hf.continuousOn
    exact ⟨f x, hp x hx, fun _ hy => hu hy⟩
  · exact ⟨1, one_pos, fun y hy => (hn ⟨y, hy⟩).elim⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expand (c : Coeffs 1) : Polynomial ℝ :=
  ∑ j : Fin 3, Polynomial.C (c.val j) * Polynomial.X^j.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_eval (c : Coeffs 1) (x : ℝ) : (expand c).eval x = polyval c x := by
  simp [expand, polyval, Polynomial.eval_finsetSum]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_degree (c : Coeffs 1) : (expand c).natDegree ≤ 2 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  apply Polynomial.natDegree_mul_le.trans
  simpa only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    using Nat.le_of_lt_succ j.isLt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_coeff (c : Coeffs 1) (j : Fin 3) : (expand c).coeff j.val = c.val j := by
  unfold expand
  rw [Polynomial.finsetSum_coeff]
  simp [Fin.val_inj]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pack_norm {p : Polynomial ℝ} (hp : Bounded 1 p) (j : Fin 3)
    (hj : |p.coeff j.val| = 1) : ‖hp.pack.val‖ = 1 := by
  apply le_antisymm
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hp.pack.property
  · have hh := norm_le_pi_norm hp.pack.val j
    rw [Real.norm_eq_abs] at hh
    exact hj.symm.le.trans hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Samples := Coeffs 1 × (Fin 3 → ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def amplitude (s : Samples) :=
  max |polyval s.1 (s.2 0)| (max |polyval s.1 (s.2 1)| |polyval s.1 (s.2 2)|)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem amplitude_continuous : Continuous amplitude := by
  have hh (j : Fin 3) : Continuous (fun w : Samples => |polyval w.1 (w.2 j)|) :=
    ((continuous_polyval 1).comp
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))).abs
  exact (hh 0).max ((hh 1).max (hh 2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem amplitude_pos (s : Samples) (hc : ‖s.1.val‖ = 1)
    (h₁ : s.2 0 < s.2 1) (h₂ : s.2 1 < s.2 2) : 0 < amplitude s := by
  by_contra! hh
  simp only [amplitude, max_le_iff, abs_nonpos_iff] at hh
  have hinj : Function.Injective s.2 := by
    intro i j he
    fin_cases i <;> fin_cases j <;> norm_num at he ⊢ <;> linarith!
  have he : expand s.1 = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro i
      rw [expand_eval]
      fin_cases i
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_iff.mpr (expand_degree _)
  have hz : s.1.val = 0 := by
    funext j
    rw [← expand_coeff, he, Polynomial.coeff_zero]
    rfl
  rw [hz, norm_zero] at hc
  exact zero_ne_one hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem three_samples {t : ℝ} (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ p : Polynomial ℝ, Bounded 1 p → ∀ j : Fin 3, |p.coeff j.val| = 1 →
      ∀ x y z : ℝ, |x| ≤ 2 → |y| ≤ 2 → |z| ≤ 2 → t ≤ y-x → t ≤ z-y →
        b ≤ |p.eval x| ∨ b ≤ |p.eval y| ∨ b ≤ |p.eval z| := by
  let S := (Set.univ : Set (Coeffs 1)) ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) 2
  let K := S ∩ {s : Samples | ‖s.1.val‖ = 1 ∧ t ≤ s.2 1 - s.2 0 ∧ t ≤ s.2 2 - s.2 1}
  have hk : IsCompact K := by
    apply (isCompact_univ.prod (isCompact_closedBall _ _)).inter_right
    have hh (i j : Fin 3) : IsClosed {s : Samples | t ≤ s.2 i - s.2 j} :=
      isClosed_le continuous_const (by fun_prop)
    exact (isClosed_eq (by fun_prop) continuous_const).inter ((hh 1 0).inter (hh 2 1))
  obtain ⟨b, hb, hu⟩ := positive_minimum hk amplitude amplitude_continuous (fun s hs =>
    amplitude_pos s hs.2.1 (sub_pos.mp (ht.trans_le hs.2.2.1))
      (sub_pos.mp (ht.trans_le hs.2.2.2)))
  refine ⟨b, hb, fun p hp j hj x y z hx hy hz h₁ h₂ => ?_⟩
  have he : ![x,y,z] ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro r
    rw [Real.norm_eq_abs]
    fin_cases r
    · exact hx
    · exact hy
    · exact hz
  have hw := hu (hp.pack, ![x,y,z]) ⟨⟨Set.mem_univ _, he⟩, pack_norm hp j hj, h₁, h₂⟩
  change b ≤ max |polyval hp.pack x| (max |polyval hp.pack y| |polyval hp.pack z|) at hw
  rwa [le_max_iff, le_max_iff, hp.eval, hp.eval, hp.eval] at hw
end OrchardTriple.FiniteRank.Section
end
end SourceSectionSamples
section SourceSectionEnergy
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Parameter := Coeffs 1 × ℝ × ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def integrand (ρ : ℝ) (s : Parameter) (x : ℝ) :=
  weight ρ (x, s.2.1*x+s.2.2.1) * (polyval s.1 x)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def energyAt (ρ : ℝ) (s : Parameter) :=
  ∫ x in Metric.closedBall (0 : ℝ) (|ρ|+1), integrand ρ s x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem integrand_continuous (ρ : ℝ) : Continuous (Function.uncurry (integrand ρ)) := by
  have hw : Continuous (fun w : Parameter × ℝ =>
      weight ρ (w.2, w.1.2.1*w.2+w.1.2.2.1)) := (continuous_weight ρ).comp
    (show Continuous (fun w : Parameter × ℝ => (w.2, w.1.2.1*w.2+w.1.2.2.1)) from by fun_prop)
  have he : Continuous (fun w : Parameter × ℝ => polyval w.1.1 w.2) :=
    (continuous_polyval 1).comp (show Continuous (fun w : Parameter × ℝ => (w.1.1,w.2))
      from by fun_prop)
  exact hw.mul (he.pow 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energyAt_continuous (ρ : ℝ) : Continuous (energyAt ρ) :=
  continuous_parametric_integral_of_continuous (integrand_continuous ρ) (isCompact_closedBall _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energyAt_eq (ρ : ℝ) (s : Parameter) :
    energyAt ρ s = linePair ρ s.2.1 s.2.2.1 (expand s.1) (expand s.1) := by
  have hh : energyAt ρ s = ∫ x : ℝ, integrand ρ s x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    dsimp only [integrand]
    rw [line_off _ _ _ _ hx, zero_mul]
  rw [hh]
  simp only [linePair, integrand, expand_eval, sq, mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed_energy (ρ m h x : ℝ) {p : Polynomial ℝ} (hp : Bounded 1 p) :
    energyAt ρ (hp.pack,m,h,x) = alongQ (weight ρ) m h (p^2) := by
  rw [energyAt_eq, square_along]
  simp only [linePair, expand_eval, hp.eval]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem clearance_pos (L : ℝ) {t : ℝ} (ht : 0 < t) : 0 < clearance L t := by
  unfold clearance
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem offset_bound {m h L ρ : ℝ} (hm : |m| ≤ L) (hh : rad2 m h < ρ^2) :
    |h| ≤ 1 + ρ^2 * (1+L^2) := by
  have h₀ : m^2 ≤ L^2 := sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
  have hx : h^2 < ρ^2*(1+m^2) := (div_lt_iff₀ (by positivity : 0 < 1+m^2)).mp hh
  have hy : ρ^2*(1+m^2) ≤ ρ^2*(1+L^2) := by gcongr
  rw [abs_le]
  constructor <;> nlinarith only [hx, hy, sq_nonneg (h-1), sq_nonneg (h+1), sq_nonneg h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem interior_energy (ρ L : ℝ) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ m h : ℝ, |m| ≤ L → rad2 m h ≤ ρ^2 - clearance L t →
      ∀ p : Polynomial ℝ, Bounded 1 p → ∀ x : ℝ, |x| ≤ 2 → b ≤ |p.eval x| →
      η ≤ alongQ (weight ρ) m h (p^2) := by
  let H := 1+ρ^2*(1+L^2)
  let S : Set Parameter := Set.univ ×ˢ Metric.closedBall (0 : ℝ) L ×ˢ
    Metric.closedBall (0 : ℝ) H ×ˢ Metric.closedBall (0 : ℝ) 2
  let K := S ∩ {s : Parameter | rad2 s.2.1 s.2.2.1 ≤ ρ^2 - clearance L t ∧
    b ≤ |polyval s.1 s.2.2.2|}
  have hs : IsCompact S := isCompact_univ.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hk : IsCompact K := by
    have hr : Continuous (fun s : Parameter => rad2 s.2.1 s.2.2.1) := by
      unfold rad2
      have hm : Continuous (fun s : Parameter => s.2.1) := by fun_prop
      have hh : Continuous (fun s : Parameter => s.2.2.1) := by fun_prop
      exact (hh.pow 2).div (continuous_const.add (hm.pow 2))
        (fun s => by nlinarith [sq_nonneg s.2.1])
    have hv : Continuous (fun s : Parameter => |polyval s.1 s.2.2.2|) :=
      ((continuous_polyval 1).comp (show Continuous (fun s : Parameter => (s.1, s.2.2.2))
        from by fun_prop)).abs
    exact hs.inter_right ((isClosed_le hr continuous_const).inter (isClosed_le continuous_const hv))
  have he : ∀ s ∈ K, 0 < energyAt ρ s := by
    intro s h
    rw [energyAt_eq]
    apply linePair_pos (h.2.1.trans_lt (sub_lt_self _ (clearance_pos L ht)))
    intro hz
    have hu := h.2.2
    rw [← expand_eval, hz, Polynomial.eval_zero, abs_zero] at hu
    exact hb.not_ge hu
  obtain ⟨η, hη, hu⟩ := positive_minimum hk (energyAt ρ) (energyAt_continuous ρ) he
  refine ⟨η, hη, fun m h hm hh p hp x hx hv => ?_⟩
  rw [← packed_energy ρ m h x hp]
  apply hu
  have hH := offset_bound hm (hh.trans_lt (sub_lt_self _ (clearance_pos L ht)))
  refine ⟨⟨Set.mem_univ _, ?_, ?_, ?_⟩, hh, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hm
  · simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hH
  · simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx
  · exact (hp.eval x).symm ▸ hv
end OrchardTriple.FiniteRank.Section
end
end SourceSectionEnergy
section SourceSectionPropagation
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label : Type*} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {q : Rows Label} {L sep ρ t c b : ℝ} {R : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def transfer (L sep b : ℝ) := sep*b/(4*L)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer_pos (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b) :
    0 < transfer L sep b := by unfold transfer; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer_two (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b)
    {u v w x y z : ℝ} (hu : sep ≤ |u|) (hv : |v| ≤ 2*L) (hw : |w| ≤ 2*L)
    (hx : b ≤ |x|) (he : u*x + v*y + w*z = 0) :
    transfer L sep b ≤ |y| ∨ transfer L sep b ≤ |z| := by
  by_contra! hh
  have hh' (l f : ℝ) (hl : |l| ≤ 2*L) (hf : |f| < transfer L sep b) :
      |l*f| < sep*b/2 := by
    rw [abs_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hf (show 0 < 2*L by positivity))
    unfold transfer
    field_simp
    norm_num
  have hx' : sep*b ≤ |u*x| := by rw [abs_mul]; exact mul_le_mul hu hx hb.le (abs_nonneg _)
  rw [show u*x = -(v*y + w*z) by linarith only [he], abs_neg] at hx'
  linarith only [hx'.trans (abs_add_le _ _), hh' v y hv hh.1, hh' w z hw hh.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer_mark (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b)
    {u w : Fin 3 → ℝ} (hu : ∀ j, |u j| ≤ L)
    (hg : ∀ i j, i ≠ j → sep ≤ |u i-u j|) (he : detTest u w = 0)
    (r : Fin 3) (hr : b ≤ |w r|) :
    ∃ j, r ≠ j ∧ transfer L sep b ≤ |w j| := by
  have hd (i j : Fin 3) : |u i-u j| ≤ 2*L :=
    (abs_sub _ _).trans (by linarith only [hu i, hu j])
  have he := congrFun he 2
  rw [detTest_eq,Pi.zero_apply] at he
  fin_cases r
  · rcases transfer_two hL hs hb (hg 1 2 (by decide)) (hd 2 0) (hd 0 1) hr he with h | h
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
  · rcases transfer_two hL hs hb (hg 2 0 (by decide)) (hd 0 1) (hd 1 2)
      (x := w 1) (y := w 2) (z := w 0) hr (by linarith only [he]) with h | h
    · exact ⟨2, by decide, h⟩
    · exact ⟨0, by decide, h⟩
  · rcases transfer_two hL hs hb (hg 0 1 (by decide)) (hd 1 2) (hd 2 0)
      (x := w 2) (y := w 0) (z := w 1) hr (by linarith only [he]) with h | h
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Active (q : Rows Label) (b : ℝ) (i : Label) : Prop :=
  ∃ x : ℝ, |x| ≤ 2 ∧ b ≤ |(q i).eval x|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def largeSites [Fintype Site] (a : Site → Fin 3 → Label) (X : Site → ℝ × ℝ)
    (q : Rows Label) (b : ℝ) (i : Label) :=
  Finset.univ.filter fun e => carries a i e ∧ b ≤ |(q i).eval (X e).1|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def activeOthers [Fintype Label] (q : Rows Label) (b : ℝ) (i : Label) :=
  Finset.univ.filter fun j => i ≠ j ∧ Active q b j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Detects (t b : ℝ) : Prop :=
  ∀ p : Polynomial ℝ, Bounded 1 p → ∀ j : Fin 3, |p.coeff j.val| = 1 →
    ∀ x y z : ℝ, |x| ≤ 2 → |y| ≤ 2 → |z| ≤ 2 → t ≤ y-x → t ≤ z-y →
      b ≤ |p.eval x| ∨ b ≤ |p.eval y| ∨ b ≤ |p.eval z|
variable [Fintype Site] [Fintype Label]
namespace Good
variable (H : Good a X m h L sep ρ t c R)
include H
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem x_le (e : Site) : |(X e).1| ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  linarith only [H.bounded e, sq_nonneg (X e).2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_sites (ht : 0 < t) (hd : Detects t b) (hq : ∀ i, Bounded 1 (q i))
    (hu : Saturated q) :
    ∃ i, c*R ≤ ((largeSites a X q b i).card : ℝ) := by
  obtain ⟨i, j, hj⟩ := hu
  let f := foot (m i) (h i)
  refine ⟨i, ?_⟩
  by_contra! hh
  have low (x : ℝ) (hx : |x - f| ≤ 3*t) :
      ∃ e, |(X e).1 - x| ≤ t ∧ |(q i).eval (X e).1| < b := by
    by_contra! hl
    apply (H.rich i x hx).not_gt
    apply lt_of_le_of_lt _ hh
    exact_mod_cast card_le_card (show (Finset.univ.filter fun e =>
      carries a i e ∧ |(X e).1 - x| ≤ t) ⊆ largeSites a X q b i from by
      intro e he
      obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h₁, h₂, hl e h₃⟩)
  obtain ⟨x, hx, hu⟩ := low (f-3*t) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨y, hy, hv⟩ := low f (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨z, hz, hw⟩ := low (f+3*t) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at hx hy hz
  exact (hd _ (hq i) j hj _ _ _ (H.x_le x) (H.x_le y) (H.x_le z) (by linarith) (by linarith)).elim
    hu.not_ge (fun h => h.elim hv.not_ge hw.not_ge)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem second_active (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b)
    (hq : Valid a X m q) {i : Label} {e : Site} (he : e ∈ largeSites a X q b i) :
    ∃ j ∈ activeOthers q (transfer L sep b) i, carries a i e ∧ carries a j e := by
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := mem_filter.mp he
  obtain ⟨s, hrs, hv⟩ := transfer_mark hL hs hb
    (u := m ∘ a e) (w := fun r => (q (a e r)).eval (X e).1)
    (fun j => H.slopes (a e j)) (H.separated e) (hq e) r hr
  have hn : a e r ≠ a e s := by
    intro he
    have hh := H.separated e r s hrs
    rw [he, sub_self, abs_zero] at hh
    exact hs.not_ge hh
  exact ⟨a e s, mem_filter.mpr ⟨mem_univ _, hn, (X e).1, H.x_le e, hv⟩,
    ⟨r, rfl⟩, s, rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem largeSites_bound (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b)
    (hq : Valid a X m q) (i : Label) :
    (largeSites a X q b i).card ≤ (activeOthers q (transfer L sep b) i).card * 2 := by
  let A := activeOthers q (transfer L sep b) i
  let T (j : Label) := Finset.univ.filter fun e => carries a i e ∧ carries a j e
  have he : largeSites a X q b i ⊆ A.biUnion T := by
    intro e h
    obtain ⟨j, hj, hu⟩ := H.second_active hL hs hb hq h
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ A, (2:ℕ) := sum_le_sum fun j hj => H.pairs i j (mem_filter.mp hj).2.1
    _ = _ := by rw [sum_const, smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_interior (hL : 0 < L) (hs : 0 < sep) (hb : 0 < b) (ht : 0 < t)
    (hd : Detects t b) (hq : Valid a X m q) (hv : ∀ i, Bounded 1 (q i)) (hu : Saturated q) :
    ∃ S : Finset Label, 2*c*R/5 ≤ (S.card : ℝ) ∧
      ∀ i ∈ S, rad2 (m i) (h i) ≤ ρ^2 - clearance L t ∧ Active q (transfer L sep b) i := by
  obtain ⟨i, hi⟩ := H.many_sites ht hd hv hu
  let A := activeOthers q (transfer L sep b) i
  let E := Finset.univ.filter fun j => ρ^2 - clearance L t ≤ rad2 (m j) (h j)
  have he : (E.card : ℝ) ≤ c*R/10 := H.few
  have ha : ((largeSites a X q b i).card : ℝ) ≤ (A.card : ℝ) * 2 := by
    exact_mod_cast H.largeSites_bound hL hs hb hq i
  refine ⟨A \ E, ?_, ?_⟩
  · have hh : A.card ≤ (A \ E).card + E.card := by
      exact (card_le_card (show A ⊆ (A \ E) ∪ E by
        intro j hj
        by_cases h : j ∈ E
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hj, h⟩))).trans (card_union_le _ _)
    have hh' : (A.card : ℝ) ≤ ((A \ E).card : ℝ) + E.card := by exact_mod_cast hh
    linarith only [hh', he, hi, ha]
  · intro j hj
    obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
    exact ⟨(lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩))).le,
      (mem_filter.mp hj).2.2⟩
end Good
end OrchardTriple.FiniteRank.Section
end
end SourceSectionPropagation
section SourceSectionExtraction
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {L sep ρ t c : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extraction (hL : 0 < L) (hs : 0 < sep) (_hρ : 0 < ρ) (_hρ₁ : 1 ≤ ρ^2)
    (_hρ₂ : ρ^2 ≤ 2) (ht : 0 < t) (_ht' : t ≤ 1/2) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ {Site Label σ : Type*} [Fintype Site] [Fintype Label] [Fintype σ]
      {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ} {m h : Label → ℝ}
      {v : Label → σ → ℝ} {R : ℕ},
      Good a X m h L sep ρ t c R →
      (∀ j, (fun i => v i j) ∈ redrawings a m) →
      (¬ Slope.AffineRepresented a X m h v 2 ∨ ¬ Slope.ConstantRepresented a m h v 2) →
      ∃ d ∈ ({0, 1} : Finset ℕ), ∃ q, Witness a X m h v ρ ε R d q := by
  obtain ⟨b, hb, hd⟩ := three_samples ht
  obtain ⟨η, hη, he⟩ := interior_energy ρ L ht (transfer_pos hL hs hb)
  refine ⟨2*c*η/5, by positivity, ?_⟩
  intro Site Label σ _ _ _ a X m h v R H hv hn
  obtain ⟨d, hD, q, hq, hdeg, hp, hB, hU⟩ := normalized_solution H.incident H.inside hv hn
  refine ⟨d, hD, q, hdeg, hB, hq, hp.along, ?_⟩
  obtain ⟨S, hS, hlarge⟩ := H.many_interior hL hs hb ht hd hq hB hU
  calc
    2*c*η/5*R = 2*c*R/5*η := by ring
    _ ≤ (S.card : ℝ)*η := mul_le_mul_of_nonneg_right hS hη.le
    _ = ∑ _i ∈ S, η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, alongQ (weight ρ) (m i) (h i) ((q i)^2) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hr, x, hx, hu⟩ := hlarge i hi
      exact he _ _ (H.slopes i) hr _ (hB i) x hx hu
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => ?_
      rw [square_along]
      exact linePair_nonneg _ _ _ _
end OrchardTriple.FiniteRank.Section
end
end SourceSectionExtraction
section SourceSectionLift
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Section
open Moment Transverse
variable {Site Label σ : Type*} [Fintype σ] {m h : Label → ℝ}
    {v : Label → σ → ℝ} {a : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {I : Finset Label} {d R : ℕ} {ρ ε : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def extend (I : Finset Label) (q : I → Polynomial ℝ) (i : Label) :=
  if hi : i ∈ I then q ⟨i,hi⟩ else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extend_mem (q : I → Polynomial ℝ) (i : I) : extend I q i.val = q i := by
  rw [extend, dif_pos i.property]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem extend_sum (q : I → Polynomial ℝ) (f : Label → Polynomial ℝ → ℝ) :
    ∑ i ∈ I, f i (extend I q i) = ∑ i : I, f i.val (q i) := by
  rw [← sum_attach I (fun i => f i (extend I q i))]
  simp only [extend_mem, attach_eq_univ]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Lifted (I : Finset Label) (a : Site → Fin 3 → Label) (X : Site → ℝ × ℝ)
    (m h : Label → ℝ) (v : Label → σ → ℝ) (ρ ε : ℝ) (R d : ℕ)
    (q : Label → Polynomial ℝ) : Prop where
  degree : ∀ i, (q i).natDegree ≤ d
  bounded : ∀ i, Bounded 1 (q i)
  outside : ∀ i ∉ I, q i = 0
  compatible : Compatible a m fun e r => (q (a e r)).eval (X e).1
  orthogonal : ∀ G : σ → Poly, (∀ j, (G j).totalDegree ≤ d+1) →
    (∀ i ∈ I, (dSlope (m i))^[d+1] (proj (v i) G) = 0) →
    ∑ i ∈ I, alongQ (weighted ρ (proj (v i) G)) (m i) (h i) (q i) = 0
  energy : ε*R ≤ ∑ i ∈ I, alongQ (weight ρ) (m i) (h i) ((q i)^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Witness.lift {roles : Site → Fin 3 → I} {q : I → Polynomial ℝ}
    (H : Witness roles X (fun i => m i.val) (fun i => h i.val) (fun i => v i.val) ρ ε R d q) :
    Lifted I (fun e r => (roles e r).val) X m h v ρ ε R d (extend I q) := by
  constructor
  · intro i
    by_cases hi : i ∈ I
    · exact (extend_mem q ⟨i,hi⟩).symm ▸ H.degree ⟨i,hi⟩
    · simp [extend, hi]
  · intro i
    by_cases hi : i ∈ I
    · rw [extend, dif_pos hi]
      exact H.bounded ⟨i,hi⟩
    · simp [extend, hi, Bounded]
  · intro i hi
    rw [extend, dif_neg hi]
  · intro e
    dsimp only
    simp_rw [extend_mem]
    exact H.compatible e
  · intro G hG hd
    rw [extend_sum q (fun i p => alongQ (weighted ρ (proj (v i) G)) (m i) (h i) p)]
    exact H.orthogonal G hG (fun i => hd _ i.property)
  · rw [extend_sum q (fun i p => alongQ (weight ρ) (m i) (h i) (p^2))]
    exact H.energy
end OrchardTriple.FiniteRank.Section
end
end SourceSectionLift
section SourceSectionSequence
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G) {ε : ℝ} {k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liveRoles (w : View) (p : A.marks w) (r : Fin 3) : Live B D :=
  liveRole P ⟨p.val, A.selected_live w p⟩ r
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Fails (w : View) (v : B.Decoration d) : Prop :=
  ¬ Slope.AffineRepresented (A.role w) (A.X w) (A.m w) (A.h w) (A.feat w v) 2 ∨
  ¬ Slope.ConstantRepresented (A.role w) (A.m w) (A.h w) (A.feat w v) 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Solves (w : View) (v : B.Decoration d) (ε : ℝ) (R k : ℕ)
    (Q : Live B D → Polynomial ℝ) :=
  Section.Lifted (A.window w) (A.liveRoles w) (A.X w) (slope B D) (w.height P)
    (vec D v) A.ρ ε R k Q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem finite_redraw (w : View) (hv : B.Redraws D v) (j : Fin d) :
    (fun l => A.feat w v l j) ∈ redrawings (A.role w) (A.m w) := by
  rw [redraw_iff]
  intro p
  exact hv p.val (A.selected_live w p) j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_solution {q : A.keep w → Polynomial ℝ}
    (H : Section.Witness (A.role w) (A.X w) (A.m w) (A.h w) (A.feat w v)
      A.ρ ε w.R k q) :
    ∃ Q : Live B D → Polynomial ℝ, A.Solves w v ε w.R k Q := by
  have hh := Section.Witness.lift (m := B.slope) (h := w.off P) (v := v) H
  refine ⟨fun i => Section.extend (A.keep w) q i.val,
    fun i => hh.degree i.val, fun i => hh.bounded i.val, ?_, hh.compatible, ?_, ?_⟩
  · intro i hi
    exact hh.outside i.val (mt A.mem_window.mpr hi)
  · intro H hH hd
    refine (sum_subtype_of_mem (s := A.keep w) (fun i =>
      Transverse.alongQ (Moment.weighted A.ρ (Moment.proj (v i) H)) (B.slope i)
        (w.off P i) (Section.extend (A.keep w) q i)) (fun _ h => A.live h)).trans ?_
    exact hh.orthogonal H hH (fun i hi => hd ⟨i, A.live hi⟩ (A.mem_window.mpr hi))
  · exact hh.energy.trans_eq (sum_subtype_of_mem (s := A.keep w) (fun i =>
      Transverse.alongQ (Moment.weight A.ρ) (B.slope i) (w.off P i)
        (Section.extend (A.keep w) q i ^ 2)) (fun _ h => A.live h)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sequence {Y : ℕ → View} (hY : ∀ i, (Y i).R = i) (hv : B.Redraws D v)
    (hs : ∀ᶠ i in U, A.Suitable (Y i)) (hn : ∀ᶠ i in U, A.Fails (Y i) v) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k ∈ ({0, 1} : Finset ℕ), ∃ Q : ℕ → Live B D → Polynomial ℝ,
      ∀ᶠ i in U, A.Solves (Y i) v ε i k (Q i) := by
  obtain ⟨ε, hε, h⟩ := Section.extraction (zero_lt_one.trans_le (S.patch 0).one_le)
    (S.patch 0).pos A.positive A.lower A.upper A.length A.short A.density
  have he : ∀ᶠ i in U, ∃ k ∈ ({0, 1} : Finset ℕ), ∃ Q, A.Solves (Y i) v ε i k Q := by
    filter_upwards [hs, hn] with i hi hn'
    obtain ⟨k, hk, q, hq⟩ := h hi (A.finite_redraw _ hv) hn'
    obtain ⟨Q, hQ⟩ := A.lift_solution hq
    rw [hY] at hQ
    exact ⟨k, hk, Q, hQ⟩
  let T (k i : ℕ) := ∃ Q, A.Solves (Y i) v ε i k Q
  obtain ⟨k, hk, hu⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := Ultrafilter.of (atTop : Filter ℕ)) (P := T)
    (Finset.finite_toSet ({0, 1} : Finset ℕ))).mp he
  let Q (i : ℕ) := if h : T k i then h.choose else 0
  refine ⟨ε, hε, k, hk, Q, ?_⟩
  filter_upwards [hu] with i hi
  rw [show Q i = hi.choose from dif_pos hi]
  exact hi.choose_spec
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSectionSequence
section SourceFirstWindow
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {K : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem population_card (w : View) (G : Schedule D.tests) (B : Rooted S) (K : ℕ) :
    (w.population G B K).card ≤ (w.active G B K).card :=
  card_le_card_of_injOn Subtype.val (fun _ hl => mem_population.mp hl)
    Subtype.val_injective.injOn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Cut.window_subset (A : Cut P G) (w : View) :
    A.window w ⊆ w.population G B A.K :=
  fun _ hl => mem_population.mpr (A.mem_keep.mp (A.mem_window.mp hl)).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.population_bounds (s : Survey P G F Y) (Z : B.Routing) (K : ℕ)
    (hv : P.Generic v) (hg : g ∈ attributes P v) (hg' : g' ∈ attributes P v) :
    ∃ C : ℝ, 1 ≤ C ∧ L ≤ C ∧ (∀ l, |g l| ≤ C ∧ |g' l| ≤ C) ∧
      ∀ᶠ i in F, (((Y i).population G B K).card:ℝ) ≤ C*(Y i).R ∧
        ∀ l ∈ (Y i).population G B K, |(Y i).height P l| ≤ C := by
  obtain ⟨C₀,_,h₀⟩ := s.count Z K
  obtain ⟨C₁,_,h₁⟩ := attribute_bound s.geo hv hg
  obtain ⟨C₂,_,h₂⟩ := attribute_bound s.geo hv hg'
  let C := max (max L C₀) (max (max C₁ C₂) ((1+L) * reach P.A K))
  have hl : L ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc : C₀ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hd : max C₁ C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have he : (1+L) * reach P.A K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,(S.patch 0).one_le.trans hl,hl,fun l =>
    ⟨(h₁ l).trans ((le_max_left _ _).trans hd),(h₂ l).trans ((le_max_right _ _).trans hd)⟩,?_⟩
  filter_upwards [h₀,s.off_bound K] with i hi hu
  exact ⟨(Nat.cast_le.mpr (population_card _ _ _ _)).trans (hi.trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))),
    fun l hl => (hu _ (mem_population.mp hl)).trans he⟩
namespace Cut
variable (A : Cut P G)
variable {Y : ℕ → View} {ε : ℝ} {k : ℕ} {Q : ℕ → Live B D → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def moment (Y : ℕ → View) (Q : ℕ → Live B D → Polynomial ℝ)
    (g : Live B D → ℝ) (p : Moment.Poly) :=
  First.L (fun n => A.window (Y n)) (slope B D) (fun n => (Y n).height P) Q A.ρ g p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Vanishes (Y : ℕ → View) (v : B.Decoration d) (Q : ℕ → Live B D → Polynomial ℝ) : Prop :=
  ∀ g ∈ attributes P v, ∀ p : Moment.Poly, Tendsto (A.moment Y Q g p) U (𝓝 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem moment_limit (s : Survey P G U Y) (Z : B.Routing) (hY : ∀ i, (Y i).R = i)
    (hv : P.Generic v) (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hg : g ∈ attributes P v) (p : Moment.Poly) :
    ∃ c, Tendsto (A.moment Y Q g p) U (𝓝 c) := by
  obtain ⟨C,hC,hL,hg',hb⟩ := s.population_bounds Z A.K hv hg hg
  apply First.exists_limit (zero_le_one.trans hC)
  filter_upwards [hb,hq] with n hn hn'
  rw [hY] at hn
  exact ⟨(Nat.cast_le.mpr (card_le_card (A.window_subset _))).trans hn.1,
    fun l _ => ⟨(B.slope_bound _).trans hL,(hg' l).1,(hn'.bounded _).mono hC⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_vanish (s : Survey P G U Y) (Z : B.Routing) (hY : ∀ i, (Y i).R = i)
    (hv : P.Generic v) (hs : B.Spans D v)
    (hf : Slope.Frame (liveRole P) (slope B D) (vec D v) 2) (hk : k ≤ 1)
    (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hzero : ∀ g ∈ attributes P v, (∀ j, totalIntensity P (g * (fun l => vec D v l j)) = 0) →
      ∀ p, Tendsto (A.moment Y Q g p) U (𝓝 0)) :
    A.Vanishes Y v Q := by
  have hs' : Moment.Spans (vec D v) :=
    fun x hx => hs x (fun l hl => hx ⟨l,hl⟩)
  refine First.first_vanish (d := k) A.positive hf hk hs' (faithful s.geo hv)
    (slope_mem _ _) (coordinate_mem _ _) ?_ ?_ ?_ hzero
  · exact hq.mono fun _ hn i _ => hn.degree i
  · exact hq.mono fun _ hn H hH h => hn.orthogonal H hH (fun i _ => h i)
  · exact fun _ hg => A.moment_limit s Z hY hv hq hg
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstWindow
section SourceTransverseKernel
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
variable {δ : ℝ} {k : ℝ → ℝ} {f : Pt → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Kernel (δ : ℝ) (k : ℝ → ℝ) : Prop where
  continuous : Continuous k
  nonneg : ∀ t, 0 ≤ k t
  small : ∀ t, k t ≠ 0 → |t| < δ
  mass : (∫ t, k t) = 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem exists_kernel (hδ : 0 < δ) : ∃ k, Kernel δ k := by
  let b : ContDiffBump (0:ℝ) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨b.normed volume,b.continuous_normed,b.nonneg_normed,?_,b.integral_normed⟩
  intro t ht
  change t ∈ Function.support (b.normed volume) at ht
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  exact ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Kernel.affine (hk : Kernel δ k) {A : ℝ} (hA : A ≠ 0) (B c : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (hs : Off g M)
    (he : ∀ t, |A*t+B| < δ → |g t - c| ≤ ε) :
    |(∫ t, g t * k (A*t+B)) - (c / |A|)| ≤ ε / |A| := by
  let u := fun t => k (A*t+B)
  have hu : (∫ t, u t) = |A|⁻¹ := by
    have h := Measure.integral_comp_mul_left (fun x => k (x+B)) A
    rw [integral_add_right_eq_self,hk.mass,smul_eq_mul,mul_one,abs_inv] at h
    exact h
  have hi : Integrable u := Integrable.of_integral_ne_zero (hu.trans_ne (by positivity))
  have hc : Continuous u := hk.continuous.comp (by fun_prop)
  have hj : Integrable (fun t => g t * u t) :=
    (hg.mul hc).integrable_of_hasCompactSupport hs.compact.mul_right
  have hm : |(∫ t, g t * u t) - (∫ t, c * u t)| ≤ ∫ t, ε * u t := by
    rw [← integral_sub hj (hi.const_mul _),← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (hj.sub (hi.const_mul _)).norm (hi.const_mul _)
    intro t
    change ‖g t * u t - c * u t‖ ≤ ε * u t
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ u t from hk.nonneg _)]
    by_cases h : u t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (he _ (hk.small _ h)) (hk.nonneg _)
  rw [integral_const_mul,integral_const_mul,hu,← div_eq_mul_inv,← div_eq_mul_inv] at hm
  exact hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def strip (k : ℝ → ℝ) (m h : ℝ) (z : Pt) : ℝ := k (z.2-(m*z.1+h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Kernel.strip_continuous (hk : Kernel δ k) (m h : ℝ) :
    Continuous (strip k m h) :=
  hk.continuous.comp (by fun_prop)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_hit {m h m' h' t η : ℝ} (ha : 0 < a) (hm : |m| ≤ C)
    (ht : a ≤ |m-m'|) (hδ : δ ≤ a * (η / (C+1)))
    (hs : |(m-m')*t + (h-h')| < δ) :
    dist (t,m*t+h) (hit m h m' h') < η := by
  let x := (h'-h)/(m-m')
  have hc : 0 ≤ C := (abs_nonneg _).trans hm
  have hn := abs_pos.mp (ha.trans_le ht)
  have he : (m-m')*(t-x) = (m-m')*t + (h-h') := by
    unfold x
    rw [mul_sub,mul_div_cancel₀ _ hn]
    ring
  rw [← he,abs_mul] at hs
  have h₁ : |t-x| < η/(C+1) :=
    (mul_lt_mul_iff_right₀ ha).mp
      ((mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_lt (hs.trans_le hδ))
  have h₂ := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h₁
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  change |t-x| < η ∧ |m*t+h-(m*x+h)| < η
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  constructor
  · exact (le_mul_of_one_le_right (abs_nonneg _) (by linarith : 1 ≤ C+1)).trans_lt h₂
  rw [mul_comm |m|]
  exact (mul_le_mul_of_nonneg_left (hm.trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _)).trans_lt h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Kernel.cross (hk : Kernel δ k) {m h m' h' η : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hm : |m| ≤ C) (ht : a ≤ |m-m'|) (hδ : δ ≤ a * (η / (C+1)))
    (hf : Continuous f) (hs : Off f M)
    (he : ∀ z w, dist z w < η → |f z - f w| ≤ ε) :
    |along (fun z => f z * strip k m' h' z) m h -
      (f (hit m h m' h') / |m-m'|)| ≤ ε / a := by
  let g (t : ℝ) := f (t,m*t+h)
  have hg : Continuous g := hf.comp (by fun_prop)
  have ho : Off g M := fun t h => off_graph hs _ _ (by rwa [← Real.norm_eq_abs])
  have hi := hk.affine (abs_pos.mp (ha.trans_le ht)) (h-h') (f (hit m h m' h')) hg ho
    (fun t h => he _ _ (near_hit ha hm ht hδ h))
  have heq (t : ℝ) : strip k m' h' (t,m*t+h) = k ((m-m')*t + (h-h')) := by
    unfold strip
    congr 1
    ring
  simp only [along,heq]
  exact hi.trans (div_le_div_of_nonneg_left hε ha ht)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Kernel.bulk (hk : Kernel δ k) (m h : ℝ)
    (hf : Continuous f) (hs : Off f M)
    (he : ∀ z w, dist z w < δ → |f z - f w| ≤ ε) :
    |(∫ z, f z * strip k m h z) - along f m h| ≤
      ε * volume.real (Metric.closedBall (0:ℝ) M) := by
  let G (z : Pt) := f z * strip k m h z
  have hi : Integrable G (volume.prod volume) :=
    (hf.mul (hk.strip_continuous m h)).integrable_of_hasCompactSupport hs.compact.mul_right
  have ho : Off (fun x => f (x,m*x+h)) M :=
    fun x hx => off_graph hs _ _ (by rwa [← Real.norm_eq_abs])
  have hj : Integrable (fun x => f (x,m*x+h)) :=
    (hf.comp (by fun_prop)).integrable_of_hasCompactSupport ho.compact
  have hu : Off (fun x => ∫ y, G (x,y)) M := by
    intro x hx
    have hu (y : ℝ) : f (x,y) = 0 := off_graph hs _ _ (by rwa [← Real.norm_eq_abs])
    simp [G,hu]
  rw [show (∫ z, f z * strip k m h z) = ∫ x, ∫ y, G (x,y) from integral_prod G hi]
  apply integral_error hi.integral_prod_left hj hu ho
  intro x
  have hg : Continuous (fun t => f (x,t)) := hf.comp (continuous_const.prodMk continuous_id)
  have ht : Off (fun t => f (x,t)) M :=
    fun t ht => hs.slice x t (by rwa [← Real.norm_eq_abs])
  have hη : ∀ t, |1*t + -(m*x+h)| < δ → |f (x,t) - f (x,m*x+h)| ≤ ε := by
    intro t ht
    rw [one_mul,← sub_eq_add_neg] at ht
    apply he
    rw [Prod.dist_eq,dist_self,Real.dist_eq]
    exact max_lt ((abs_nonneg _).trans_lt ht) ht
  have hb := hk.affine one_ne_zero (-(m*x+h)) (f (x,m*x+h)) hg ht hη
  simpa only [G,strip,one_mul,← sub_eq_add_neg,abs_one,div_one] using hb
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseKernel
section SourceTransverseUniform
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
variable {ι Label : Type*} {F : Filter ι} {I : ι → Finset Label} {R : ι → ℕ}
    {m g : Label → ℝ} {h : ι → Label → ℝ} {Q : ι → Label → Polynomial ℝ}
    {Ω : Set Pt} {A : ℝ} {φ : Pt → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def multiply (φ : Pt → ℝ) (q : Polynomial ℝ) (z : Pt) : ℝ := φ z * q.eval z.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_multiply (hc : Continuous φ) (q : Polynomial ℝ) :
    Continuous (multiply φ q) := hc.mul (q.continuous.comp continuous_fst)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_multiply (hs : Off φ M) (q : Polynomial ℝ) : Off (multiply φ q) M := by
  intro z hz
  rw [multiply,hs _ hz,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
@[simp] theorem multiply_one (φ : Pt → ℝ) : multiply φ 1 = φ := by
  funext z
  simp [multiply]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniform_multiply (C : ℝ) (hc : Continuous φ) (hs : Off φ M) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ q q' : Polynomial ℝ, Bounded C q → Bounded C q' →
      ∀ z w, dist z w < η →
        |multiply (multiply φ q) q' z - multiply (multiply φ q) q' w| ≤ ε := by
  let f (p : Coeffs C × Coeffs C) (z : Pt) :=
    φ z * polyval p.1 z.1 * polyval p.2 z.1
  have hf : Continuous (Function.uncurry f) :=
    ((hc.comp continuous_snd).mul ((continuous_polyval C).comp
      (continuous_fst.fst.prodMk continuous_snd.fst))).mul
      ((continuous_polyval C).comp (continuous_fst.snd.prodMk continuous_snd.fst))
  have ho (p : Coeffs C × Coeffs C) : Off (f p) M := by
    intro z hz
    simp [f,hs z hz]
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuous_iff.mp (uniform_family hf ho) ε he
  refine ⟨η,hη,fun q q' hq hq' z w hzw => ?_⟩
  have h := hη' (a := ((hq.pack,hq'.pack),z)) (b := ((hq.pack,hq'.pack),w))
    (by rw [Prod.dist_eq,dist_self]; exact max_lt hη hzw)
  simpa only [Real.dist_eq,Function.uncurry_apply_pair,f,hq.eval,hq'.eval,multiply] using h.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Parameter (C : ℝ) := ↥(Metric.closedBall (0:ℝ) C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def parameter {x : ℝ} (h : |x| ≤ C) : Parameter C :=
  ⟨x,by rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Weak.strips {T : ι → (Pt → ℝ) → ℝ} (hw : Weak F Ω A T)
    (ht : Controlled F M T) (hM : Fits Ω M) (C : ℝ)
    (hc : Continuous φ) (hs : ∀ z ∉ Ω, φ z = 0)
    {k : ℝ → ℝ} (hk : Continuous k) (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ m' h' : ℝ, |m'| ≤ C → |h'| ≤ C → ∀ q', Bounded C q' →
      |T i (fun z => multiply φ q' z * strip k m' h' z) -
        A * (∫ z, multiply φ q' z * strip k m' h' z)| ≤ ε := by
  let f (p : Coeffs C × Parameter C × Parameter C) (z : Pt) :=
    φ z * polyval p.1 z.1 * strip k p.2.1.val p.2.2.val z
  have hf : Continuous (Function.uncurry f) := by
    refine ((hc.comp continuous_snd).mul ((continuous_polyval C).comp
      (continuous_fst.fst.prodMk continuous_snd.fst))).mul (hk.comp ?_)
    exact continuous_snd.snd.sub
      (((continuous_subtype_val.comp continuous_fst.snd.fst).mul continuous_snd.fst).add
       (continuous_subtype_val.comp continuous_fst.snd.snd))
  have ho (p : Coeffs C × Parameter C × Parameter C) (z : Pt) (hz : z ∉ Ω) : f p z = 0 := by
    simp [f,hs z hz]
  filter_upwards [hw.uniform ht hM f hf ho hε] with i hi
  intro m' h' hm hh q' hq
  simpa only [f,hq.eval,parameter,multiply] using hi (hq.pack,parameter hm,parameter hh)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def entry (φ : Pt → ℝ) (m h m' h' : ℝ) (q q' : Polynomial ℝ) : ℝ :=
  multiply (multiply φ q) q' (hit m h m' h') / |m-m'|
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Kernel.average_error {i : ι} {δ η m' h' : ℝ} {k : ℝ → ℝ}
    (hk : Kernel δ k) (ha : 0 < a) (hc : 0 ≤ C) (hε : 0 ≤ ε)
    (hi : Control C (I i) (R i) g m (Q i))
    (hφ : Continuous φ) (ho : Off φ M)
    (ht : ∀ l ∈ I i, a ≤ |m l-m'|) {q' : Polynomial ℝ} (hq' : Bounded C q')
    (hδ : δ ≤ a * (η / (C+1)))
    (he : ∀ q q' : Polynomial ℝ, Bounded C q → Bounded C q' →
      ∀ z w, dist z w < η →
        |multiply (multiply φ q) q' z - multiply (multiply φ q) q' w| ≤ ε) :
    |average I R g m h Q i (fun z => multiply φ q' z * strip k m' h' z) -
     (∑ l ∈ I i, g l * entry φ (m l) (h i l) m' h' (Q i l) q') / (R i:ℝ)| ≤
        C^2 * (ε/a) := by
  obtain ⟨hr,hn,hu⟩ := hi
  unfold average
  apply avg_error hr hc hn (div_nonneg hε ha.le) (fun l hl => (hu _ hl).2.1)
  intro l hl
  obtain ⟨hm,_,hq⟩ := hu _ hl
  have hh := hk.cross (h := h i l) (h' := h') ha hε hm (ht _ hl) hδ
    (continuous_multiply (continuous_multiply hφ (Q i l)) q')
    (off_multiply (off_multiply ho (Q i l)) q') (he _ _ hq hq')
  have hp : alongQ (fun z => multiply φ q' z * strip k m' h' z) (m l) (h i l) (Q i l) =
      along (fun z => multiply (multiply φ (Q i l)) q' z * strip k m' h' z) (m l) (h i l) := by
    unfold alongQ along
    congr 1
    funext x
    dsimp [multiply]
    ring
  rw [hp]
  exact hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_uniform_core (hc : 1 ≤ C) (ha : 0 < a) (hm : 0 ≤ M) (hM : Fits Ω M)
    (hi : ∀ᶠ i in F, Control C (I i) (R i) g m (Q i))
    (hw : Weak F Ω A (average I R g m h Q))
    (hφ : Continuous φ) (hs : ∀ z ∉ Ω, φ z = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ m' h', |m'| ≤ C → |h'| ≤ C →
      (∀ l ∈ I i, a ≤ |m l-m'|) → ∀ q', Bounded C q' →
      |(∑ l ∈ I i, g l * entry φ (m l) (h i l) m' h' (Q i l) q') / (R i:ℝ) -
        A * along (multiply φ q') m' h'| ≤ ε := by
  intro ε hε
  have hc' : 0 ≤ C := zero_le_one.trans hc
  let V := volume.real (Metric.closedBall (0:ℝ) M)
  have hv : 0 ≤ V := by unfold V; positivity
  let e := ε / (C^2/a + 1 + |A| * V)
  have he : 0 < e := by unfold e; positivity
  have ho := hM.off hs
  obtain ⟨η,hη,hη'⟩ := uniform_multiply C hφ ho he
  let δ := min η (a * (η / (C+1)))
  obtain ⟨k,hk⟩ := exists_kernel (show 0 < δ by unfold δ; positivity)
  have hu := hw.strips (average_controlled hm hc' hi h) hM C hφ hs hk.continuous he
  filter_upwards [hi,hu] with i hi' hu'
  intro m' h' hm' hh' ht q' hq'
  have hu₁ := hk.average_error (h := h) (h' := h') ha hc' he.le hi' hφ ho ht hq'
    (min_le_right _ _) hη'
  rw [abs_sub_comm] at hu₁
  have hu₂ := hu' m' h' hm' hh' q' hq'
  have hh (z w : Pt) (hz : dist z w < δ) :
      |multiply φ q' z - multiply φ q' w| ≤ e := by
    simpa only [multiply_one] using hη' _ _ (Bounded.one hc) hq' z w
      (hz.trans_le (min_le_left _ _))
  have hu₃ := hk.bulk m' h' (continuous_multiply hφ q') (off_multiply ho q') hh
  have hu₄ := mul_le_mul_of_nonneg_left hu₃ (abs_nonneg A)
  rw [← abs_mul,mul_sub] at hu₄
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hu₁ ((abs_sub_le _ _ _).trans (add_le_add hu₂ hu₄))).trans
  have he' : (C^2/a + 1 + |A| * V) * e = ε := mul_div_cancel₀ _ (by positivity)
  change C^2 * (e/a) + (e + |A| * (e * V)) ≤ ε
  exact le_of_eq (Eq.trans (by ring) he')
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_uniform (hc : 1 ≤ C) (ha : 0 < a) (hm : 0 ≤ M)
    (hi : ∀ᶠ i in F, 0 < R i ∧ ((I i).card:ℝ) ≤ C*R i ∧
      ∀ l ∈ I i, |m l| ≤ C ∧ |g l| ≤ C)
    (hw : ∀ ψ : Pt → ℝ, Continuous ψ → Off ψ M →
      Tendsto (fun i => (∑ l ∈ I i, g l * along ψ (m l) (h i l)) / (R i:ℝ))
        F (𝓝 (A * ∫ z, ψ z))) (hφ : Continuous φ) (hs : Off φ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ m' h', |m'| ≤ C → |h'| ≤ C →
      (∀ l ∈ I i, a ≤ |m l-m'|) →
      |(∑ l ∈ I i, g l * φ (hit (m l) (h i l) m' h') / |m l-m'|) / (R i:ℝ) -
        A * along φ m' h'| ≤ ε := by
  let Q : ι → Label → Polynomial ℝ := fun _ _ => 1
  have hi' : ∀ᶠ i in F, Control C (I i) (R i) g m (Q i) :=
    hi.mono fun _ hu => ⟨hu.1,hu.2.1,fun l hl =>
      ⟨(hu.2.2 _ hl).1,(hu.2.2 _ hl).2,Bounded.one hc⟩⟩
  have hw' : Weak F {z | ‖z‖ < M} A (average I R g m h Q) := by
    intro f hf hs'
    simpa only [average,Q,alongQ_one] using hw f hf ((fits_ball M).off hs')
  have hs' (z : Pt) (hz : z ∉ {w | ‖w‖ < M}) : φ z = 0 := hs _ (le_of_not_gt hz)
  intro ε hε
  filter_upwards [pair_uniform_core hc ha hm (fits_ball M) hi' hw' hφ hs' ε hε] with i hi''
  intro m' h' hm' hh' ht
  simpa only [Q,entry,multiply_one,mul_div_assoc] using
    hi'' m' h' hm' hh' ht 1 (Bounded.one hc)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_weighted_uniform (hc : 1 ≤ C) (ha : 0 < a)
    (hi : ∀ᶠ i in F, 0 < R i ∧ ((I i).card:ℝ) ≤ C*R i ∧
      ∀ l ∈ I i, |m l| ≤ C ∧ |g l| ≤ C ∧ Bounded C (Q i l))
    (hw : ∀ p : Poly, Tendsto (fun i =>
      (∑ l ∈ I i, g l * alongQ (weighted ρ p) (m l) (h i l) (Q i l)) / (R i:ℝ)) F (𝓝 0))
    (hφ : Continuous φ) (hs : ∀ z ∉ disk ρ, φ z = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ m' h', |m'| ≤ C → |h'| ≤ C →
      (∀ l ∈ I i, a ≤ |m l-m'|) → ∀ q', Bounded C q' →
      |(∑ l ∈ I i, g l * φ (hit (m l) (h i l) m' h') *
        (Q i l).eval (hit (m l) (h i l) m' h').1 * q'.eval (hit (m l) (h i l) m' h').1 /
        |m l-m'|) / (R i:ℝ)| ≤ ε := by
  have hm : 0 ≤ |ρ|+1 := by positivity
  have hi' : ∀ᶠ i in F, Control C (I i) (R i) g m (Q i) := hi
  have hw' : Weak F (disk ρ) 0 (average I R g m h Q) :=
    weak_of_weighted (average_controlled hm (zero_le_one.trans hc) hi' h) hw
  intro ε hε
  filter_upwards [pair_uniform_core hc ha hm (fits_disk ρ) hi' hw' hφ hs ε hε] with i hi''
  intro m' h' hm' hh' ht q' hq'
  simpa only [entry,multiply,mul_assoc,mul_div_assoc,zero_mul,sub_zero] using
    hi'' m' h' hm' hh' ht q' hq'
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseUniform
section SourceTransverseProduct
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Transverse
open Moment
open Sweep (Off along integral_difference sum_error to_zero close_limit)
variable {C M a ρ ε : ℝ}
variable {ι Label : Type*} {F : Filter ι} {I : ι → Finset Label} {R : ι → ℕ}
    {m g : Label → ℝ} {h : ι → Label → ℝ} {Q : ι → Label → Polynomial ℝ}
    {Ω : Set Pt} {A : ℝ} {φ : Pt → ℝ}
variable {Other : Type*} {J : ι → Finset Other} {g' m' : Other → ℝ}
    {h' : ι → Other → ℝ} {Q' : ι → Other → Polynomial ℝ} {B : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem product_limit (hc : 0 ≤ C)
    (hj : ∀ᶠ i in F, 0 < R i ∧ ((J i).card:ℝ) ≤ C*R i ∧ ∀ j ∈ J i, |g' j| ≤ C)
    (W : ι → Label → Other → ℝ) (Y : ι → Other → ℝ)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ j ∈ J i,
      |(∑ l ∈ I i, W i l j) / (R i:ℝ) - Y i j| ≤ ε)
    (hy : Tendsto (fun i => (∑ j ∈ J i, g' j * Y i j) / (R i:ℝ)) F (𝓝 B)) :
    Tendsto (fun i => (∑ j ∈ J i, ∑ l ∈ I i, g' j * W i l j) / (R i:ℝ)^2) F (𝓝 B) := by
  refine close_limit hy (C^2) fun ε hε => ?_
  filter_upwards [hj,hw ε hε] with i hj' hw'
  have he := avg_error hj'.1 hc hj'.2.1 hε.le hj'.2.2 hw'
  simpa only [sq,← div_div,← mul_sum,← mul_div_assoc,← sum_div] using he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_product (hc : 1 ≤ C) (ha : 0 < a) (hm : 0 ≤ M)
    (hi : ∀ᶠ i in F, 0 < R i ∧ ((I i).card:ℝ) ≤ C*R i ∧
      ∀ l ∈ I i, |m l| ≤ C ∧ |g l| ≤ C)
    (hj : ∀ᶠ i in F, ((J i).card:ℝ) ≤ C*R i ∧
      ∀ j ∈ J i, |m' j| ≤ C ∧ |g' j| ≤ C ∧ |h' i j| ≤ C)
    (ht : ∀ᶠ i in F, ∀ l ∈ I i, ∀ j ∈ J i, a ≤ |m l-m' j|)
    (hw : ∀ ψ : Pt → ℝ, Continuous ψ → Off ψ M →
      Tendsto (fun i => (∑ l ∈ I i, g l * along ψ (m l) (h i l)) / (R i:ℝ))
        F (𝓝 (A * ∫ z, ψ z)))
    (hw' : ∀ ψ : Pt → ℝ, Continuous ψ → Off ψ M →
      Tendsto (fun i => (∑ j ∈ J i, g' j * along ψ (m' j) (h' i j)) / (R i:ℝ))
        F (𝓝 (B * ∫ z, ψ z)))
    (hφ : Continuous φ) (hs : Off φ M) :
    Tendsto (fun i => (∑ j ∈ J i, ∑ l ∈ I i,
        g l * g' j * φ (hit (m l) (h i l) (m' j) (h' i j)) / |m l-m' j|) /
          (R i:ℝ)^2) F (𝓝 (A*B * ∫ z, φ z)) := by
  let W (i : ι) (l : Label) (j : Other) :=
    g l * φ (hit (m l) (h i l) (m' j) (h' i j)) / |m l-m' j|
  let Y (i : ι) (j : Other) := A * along φ (m' j) (h' i j)
  have hj' : ∀ᶠ i in F, 0 < R i ∧ ((J i).card:ℝ) ≤ C*R i ∧ ∀ j ∈ J i, |g' j| ≤ C := by
    filter_upwards [hi,hj] with i hi' hj'
    exact ⟨hi'.1,hj'.1,fun j h => (hj'.2 j h).2.1⟩
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ j ∈ J i,
      |(∑ l ∈ I i, W i l j) / (R i:ℝ) - Y i j| ≤ ε := by
    intro ε hε
    filter_upwards [pair_uniform hc ha hm hi hw hφ hs ε hε,hj,ht] with i hu hj' ht'
    intro j h
    obtain ⟨hm',_,hh'⟩ := hj'.2 j h
    exact hu _ _ hm' hh' (fun l hl => ht' l hl _ h)
  have hy : Tendsto (fun i => (∑ j ∈ J i, g' j * Y i j) / (R i:ℝ)) F
      (𝓝 (A*B * ∫ z, φ z)) := by
    have hu := (hw' φ hφ hs).const_mul A
    rw [← mul_assoc] at hu
    simpa only [Y,mul_left_comm (g' _) A,← mul_sum,mul_div_assoc] using hu
  have hp := product_limit (zero_le_one.trans hc) hj' W Y hu hy
  convert hp using 1
  funext i
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  unfold W
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem pair_product_weighted (hc : 1 ≤ C) (ha : 0 < a)
    (hi : ∀ᶠ i in F, 0 < R i ∧ ((I i).card:ℝ) ≤ C*R i ∧
      ∀ l ∈ I i, |m l| ≤ C ∧ |g l| ≤ C ∧ Bounded C (Q i l))
    (hj : ∀ᶠ i in F, ((J i).card:ℝ) ≤ C*R i ∧
      ∀ j ∈ J i, |m' j| ≤ C ∧ |g' j| ≤ C ∧ |h' i j| ≤ C ∧ Bounded C (Q' i j))
    (ht : ∀ᶠ i in F, ∀ l ∈ I i, ∀ j ∈ J i, a ≤ |m l-m' j|)
    (hw : ∀ p : Poly, Tendsto (fun i =>
      (∑ l ∈ I i, g l * alongQ (weighted ρ p) (m l) (h i l) (Q i l)) / (R i:ℝ)) F (𝓝 0))
    (hφ : Continuous φ) (hs : ∀ z ∉ disk ρ, φ z = 0) :
    Tendsto (fun i => (∑ j ∈ J i, ∑ l ∈ I i,
        g l * g' j * φ (hit (m l) (h i l) (m' j) (h' i j)) *
        (Q i l).eval (hit (m l) (h i l) (m' j) (h' i j)).1 *
        (Q' i j).eval (hit (m l) (h i l) (m' j) (h' i j)).1 / |m l-m' j|) /
          (R i:ℝ)^2) F (𝓝 0) := by
  let W (i : ι) (l : Label) (j : Other) :=
    g l * φ (hit (m l) (h i l) (m' j) (h' i j)) *
    (Q i l).eval (hit (m l) (h i l) (m' j) (h' i j)).1 *
    (Q' i j).eval (hit (m l) (h i l) (m' j) (h' i j)).1 / |m l-m' j|
  let Y (_ : ι) (_ : Other) := (0:ℝ)
  have hj' : ∀ᶠ i in F, 0 < R i ∧ ((J i).card:ℝ) ≤ C*R i ∧ ∀ j ∈ J i, |g' j| ≤ C := by
    filter_upwards [hi,hj] with i hi' hj'
    exact ⟨hi'.1,hj'.1,fun j h => (hj'.2 j h).2.1⟩
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ j ∈ J i,
      |(∑ l ∈ I i, W i l j) / (R i:ℝ) - Y i j| ≤ ε := by
    intro ε hε
    filter_upwards [pair_weighted_uniform hc ha hi hw hφ hs ε hε,hj,ht] with i hu hj' ht'
    intro j h
    obtain ⟨hm',_,hh',hq'⟩ := hj'.2 j h
    simp only [Y,sub_zero]
    exact hu _ _ hm' hh' (fun l hl => ht' l hl _ h) _ hq'
  have hy : Tendsto (fun i => (∑ j ∈ J i, g' j * Y i j) / (R i:ℝ)) F (𝓝 0) := by
    simp only [Y,mul_zero,sum_const_zero,zero_div]
    exact tendsto_const_nhds
  have hp := product_limit (zero_le_one.trans hc) hj' W Y hu hy
  convert hp using 1
  funext i
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  unfold W
  ring
end OrchardTriple.FiniteRank.Transverse
end
end SourceTransverseProduct
section SourceFirstPopulation
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Rooted Arrays
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {K : ℕ} {r t : Fin 3} {g g' : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem group_mono {I J : Finset (Live B D)} (h : I ⊆ J) (r : Fin 3) :
    group I r ⊆ group J r := filter_subset_filter _ h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem group_sum (I : Finset (Live B D)) (r : Fin 3) (f g : Live B D → ℝ) :
    ∑ l ∈ group I r, g l * f l = ∑ l ∈ I, byRole r g l * f l := by
  simp only [group,sum_filter,byRole,ite_mul,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem population_sum (w : View) (G : Schedule D.tests) (B : Rooted S)
    (K : ℕ) (r : Fin 3) (f : B.Carrier → ℝ) :
    ∑ l ∈ group (w.population G B K) r, f l.val = ∑ l ∈ lines w G B K r, f l := by
  refine sum_bij (fun l _ => l.val) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
  · intro l hl
    obtain ⟨hl,hr⟩ := mem_group.mp hl
    exact mem_lines.mpr ⟨mem_population.mp hl,hr⟩
  intro l hl
  obtain ⟨hl,hr⟩ := mem_lines.mp hl
  exact ⟨⟨l,(mem_active.mp hl).1⟩,mem_group.mpr ⟨mem_population.mpr hl,hr⟩,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.population_line (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (r : Fin 3) (hg : g ∈ attributes P v) {M : ℝ} {ψ : Pt → ℝ}
    (hψ : Continuous ψ) (hs : Off ψ M) (hk : aperture P.A M ≤ K) :
    Tendsto (fun i => (∑ l ∈ group ((Y i).population G B K) r,
      g l * along ψ (slope B D l) ((Y i).height P l)) / (Y i).R)
      F (𝓝 (rate P r g * ∫ z, ψ z)) := by
  obtain ⟨f,hf,he⟩ := hg
  have heq (w : View) :
      ∑ l ∈ group (w.population G B K) r, g l * along ψ (slope B D l) (w.height P l) =
      ∑ l ∈ lines w G B K r, f r (P.feature v l) * along ψ (B.slope l) (w.off P l) := by
    refine Eq.trans ?_ (population_sum w G B K r (fun l =>
      f r (P.feature v l) * along ψ (B.slope l) (w.off P l)))
    refine sum_congr rfl fun l hl => ?_
    rw [he,(mem_group.mp hl).2]
    rfl
  simp_rw [heq,rate_eq s.geo he]
  exact s.line_limit Z hv r (hf r) hψ hs hk
namespace Cut
variable (A : Cut P G)
variable {Y : ℕ → View} {ε : ℝ} {k : ℕ} {Q : ℕ → Live B D → Polynomial ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem group_moment (hY : ∀ i, (Y i).R = i) (hq : ∀ᶠ n in U, A.Solves (Y n) v ε n k (Q n))
    (hz : A.Vanishes Y v Q) (r : Fin 3) (hg : g ∈ attributes P v)
    {I : ℕ → Finset (Live B D)} (hi : ∀ n, A.window (Y n) ⊆ I n) (p : Moment.Poly) :
    Tendsto (fun n => (∑ l ∈ group (I n) r, g l *
      Transverse.alongQ (Moment.weighted A.ρ p) (slope B D l) ((Y n).height P l) (Q n l)) /
      (Y n).R) U (𝓝 0) := by
  refine (hz _ (byRole_mem r hg) p).congr' ?_
  filter_upwards [hq] with n hn
  rw [hY,group_sum]
  unfold moment First.L
  congr 1
  refine sum_subset (hi n) fun l _ hl => ?_
  simp [hn.outside _ hl,Transverse.alongQ]
end Cut
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fits_disk : Transverse.Fits (Moment.disk A.ρ) 3 := by
  intro z hz
  have he := Transverse.fits_disk A.ρ z hz
  have hu : |A.ρ| ≤ 2 := by nlinarith [A.upper,sq_abs A.ρ]
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_bound {ψ : Pt → ℝ} (hψ : Continuous ψ) (hs : Off ψ 3)
    {C : ℝ} (hc : ∀ z, |ψ z| ≤ C) (m h : ℝ) :
    |along ψ m h| ≤ C * 6 := by
  have ht := integral_difference (by norm_num : (0:ℝ) ≤ 3)
    (show Continuous (fun x => ψ (x,m*x+h)) from hψ.comp (by fun_prop))
    (show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const)
    (fun x hx => Transverse.off_graph hs x _ hx) (fun _ _ => rfl)
    (ε := C) (fun x => by simpa using hc (x,m*x+h))
  simpa only [integral_zero,sub_zero,along,show (2:ℝ)*3 = 6 by norm_num] using ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem along_zero {ψ : Pt → ℝ} (hs : ∀ z ∉ Moment.disk A.ρ, ψ z = 0)
    {l : Live B D} (hp : l ∈ w.population G B A.K)
    (hw : l ∉ A.window w) (hr : l.val ∉ A.removed w) :
    along ψ (slope B D l) (w.height P l) = 0 := by
  have h (x : ℝ) : ψ (x,slope B D l*x+w.height P l) = 0 := by
    refine hs _ fun hx => hw (A.mem_window.mpr (A.mem_keep.mpr ⟨mem_population.mp hp,?_,hr⟩))
    let z := (x,slope B D l*x+w.height P l)
    have he : len2 z < A.ρ^2 := by
      change 0 < A.ρ^2 - z.1^2 - z.2^2 at hx
      unfold len2
      linarith
    exact (radius2_le (z := z) (m := slope B D l) (h := w.height P l) rfl).trans_lt he
  simp [along,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem missing_sum_bound {α β : Type*} (I J : Finset α) (W : Finset β)
    (u : α → β) (hu : Function.Injective u) (f : α → ℝ)
    (hij : I ⊆ J) (hn : ∀ l ∈ J, l ∉ I → u l ∉ W → f l = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ l, |f l| ≤ C) :
    |(∑ l ∈ J, f l) - ∑ l ∈ I, f l| ≤ (W.card:ℝ) * C := by
  let V := (J \ I).filter fun l => u l ∈ W
  have he : ∑ l ∈ V, f l = ∑ l ∈ J \ I, f l := by
    refine sum_subset (show V ⊆ J \ I from filter_subset _ _) ?_
    intro l hl h'
    exact hn l (mem_sdiff.mp hl).1 (mem_sdiff.mp hl).2 fun hm =>
      h' (mem_filter.mpr ⟨hl,hm⟩)
  have hv : V.card ≤ W.card :=
    card_le_card_of_injOn u (fun _ h => (mem_filter.mp h).2) hu.injOn
  rw [← sum_sdiff_eq_sub hij,← he]
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ (fun l _ => hb l))).trans
    (by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) hc)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_error_removed (w : View) (r : Fin 3)
    {ψ : Pt → ℝ} (hs : ∀ z ∉ Moment.disk A.ρ, ψ z = 0)
    {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ l, |g l * along ψ (slope B D l) (w.height P l)| ≤ C) :
    |(∑ l ∈ group (w.population G B A.K) r, g l * along ψ (slope B D l) (w.height P l)) -
      ∑ l ∈ group (A.window w) r, g l * along ψ (slope B D l) (w.height P l)| ≤
        ((A.removed w).card:ℝ) * C := by
  refine missing_sum_bound _ _ _ Subtype.val Subtype.val_injective _
    (group_mono (A.window_subset w) r) ?_ hc hb
  intro l hj hi hv
  obtain ⟨hp,hr⟩ := mem_group.mp hj
  have hu : l ∉ A.window w := fun hu => hi (mem_group.mpr ⟨hu,hr⟩)
  rw [A.along_zero hs hp hu hv,mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem window_line (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (r : Fin 3) (hg : g ∈ attributes P v) {ψ : Pt → ℝ}
    (hψ : Continuous ψ) (hs : ∀ z ∉ Moment.disk A.ρ, ψ z = 0) :
    Tendsto (fun i => (∑ l ∈ group (A.window (Y i)) r,
      g l * along ψ (slope B D l) ((Y i).height P l)) / (Y i).R)
      F (𝓝 (rate P r g * ∫ z, ψ z)) := by
  have ho := A.fits_disk.off hs
  obtain ⟨Cg,hCg,hg'⟩ := attribute_bound s.geo hv hg
  obtain ⟨Cψ,hCψ,hψ'⟩ := ho.bound hψ
  let C := Cg * (Cψ*6)
  have hc : 0 ≤ C := by unfold C; positivity
  have he (w : View) (l : Live B D) : |g l * along ψ (slope B D l) (w.height P l)| ≤ C := by
    rw [abs_mul]
    exact mul_le_mul (hg' l) (along_bound hψ ho hψ' _ _) (abs_nonneg _) hCg.le
  refine close_limit (s.population_line Z hv r hg hψ ho A.big) C fun ε hε => ?_
  filter_upwards [(A.removed_limit s).eventually (gt_mem_nhds hε)] with i hi
  rw [abs_sub_comm,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ ((Y i).R:ℝ))]
  apply (div_le_div_of_nonneg_right (A.sum_error_removed _ r hs hc (he _))
    (Nat.cast_nonneg _)).trans
  rw [mul_comm _ C,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hi) hc
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceFirstPopulation
section SourceSweepMultiplicity
open Filter Topology Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Rooted.Physical
open Arrays
variable {L a δ : ℝ} {S : Patches L a δ} {B : Rooted S} {D : S.Data}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SparseCoincidences (P : B.Physical D) : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ R : ℕ in U,
    ∃ E : Finset B.Node, (E.card:ℝ) ≤ ε * (R:ℝ)^2 ∧
      ∀ p : B.Node, p.val ∈ box 0 (K*R) → p ∉ E → ∀ r : Fin 3, ∀ I : Finset B.Carrier,
        (I.filter fun l => B.slope l = B.slope (B.atRole p r) ∧
          P.offset l = P.offset (B.atRole p r)).card ≤ M
end OrchardTriple.FiniteRank.Rooted.Physical
end
end SourceSweepMultiplicity
section SourceLineWindow
open Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Multiplicity {Label : Type*} (I : Finset Label) (m h : Label → ℝ) (M : ℕ) :=
  ∀ c d, (I.filter fun i => m i = c ∧ h i = d).card ≤ M
end OrchardTriple.FiniteRank
end
end SourceLineWindow
section SourceSweepScale
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def rootView (ν : ℕ → ℕ) (n : ℕ) : View := ⟨0,n,ν n⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def zoom (P : B.Physical D) (w : View) (h : 0 < P.scale w.q w.R)
    (ho : P.origin w.q = 0) : Blowup S B.atRole (w.site P) B.slope where
  scale n := P.blowup.scale n * P.scale w.q w.R
  positive n := mul_pos (P.blowup.positive n) h
  shrink := by simpa only [zero_mul] using P.blowup.shrink.mul_const (P.scale w.q w.R)
  origin := P.blowup.origin
  horiz := P.blowup.horiz
  vert := P.blowup.vert
  z := P.blowup.z
  i := P.blowup.i
  site := P.blowup.site
  label := P.blowup.label
  sepSite := P.blowup.sepSite
  sepLabel := P.blowup.sepLabel
  through := P.blowup.through
  loc p := by
    rw [View.site,Physical.scaledSite,ho,sub_zero]
    refine ((P.blowup.loc p).const_smul (P.scale w.q w.R)⁻¹).congr' ?_
    refine .of_forall fun n => ?_
    ext <;> simp only [magnify,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← div_eq_inv_mul,div_div]
  slope := P.blowup.slope
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def blowup (w : View) (h : 0 < P.scale w.q w.R) (ho : P.origin w.q = 0) :
    Blowup S (A.role w) (A.X w) (A.m w) :=
  (zoom P w h ho).restrict (Function.Embedding.subtype _) (Function.Embedding.subtype _)
    (A.role w) (fun _ _ => rfl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem same (hs : 0 < P.scale w.q w.R) {i j : A.keep w}
    (hm : A.m w i = A.m w j) (hh : A.h w i = A.h w j) :
    P.offset i.val = P.offset j.val := by
  change B.slope i.val = B.slope j.val at hm
  simp only [Cut.h,View.off,Physical.scaledOffset,hm,div_left_inj' hs.ne',
    sub_left_inj,add_left_inj] at hh
  exact hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def usedBy (W : Finset (A.marks w)) := W.biUnion fun p => univ.image (A.role w p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_usedBy {W : Finset (A.marks w)} {l : A.keep w} :
    l ∈ A.usedBy W ↔ ∃ p ∈ W, ∃ r, A.role w p r = l := by
  simp only [usedBy,mem_biUnion,mem_image,mem_univ,true_and]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem limited (hs : 0 < P.scale w.q w.R) {W : Finset (A.marks w)} {M : ℕ}
    (hw : ∀ p ∈ W, ∀ r : Fin 3, ∀ I : Finset B.Carrier,
      (I.filter fun l => B.slope l = B.slope (B.atRole p.val r) ∧
        P.offset l = P.offset (B.atRole p.val r)).card ≤ M) :
    Multiplicity (A.usedBy W) (A.m w) (A.h w) M := by
  intro c d
  let T := (A.usedBy W).filter fun l => A.m w l = c ∧ A.h w l = d
  rcases T.eq_empty_or_nonempty with h|⟨j,hj⟩
  · change T.card ≤ M
    rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨hj,hc,hd⟩ := mem_filter.mp hj
  obtain ⟨p,hp,r,rfl⟩ := A.mem_usedBy.mp hj
  apply le_trans _ (hw p hp r (A.keep w))
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  obtain ⟨_,hc',hd'⟩ := mem_filter.mp hi
  have he := hc'.trans hc.symm
  exact mem_filter.mpr ⟨i.property,he,A.same hs he (hd'.trans hd.symm)⟩
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepScale
section SourceSweepQuadrature
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
namespace Cut
variable (A : Cut P G) {ν : ℕ → ℕ} {ε : ℝ} {k : ℕ}
    {Q H : ℕ → Live B D → Polynomial ℝ} {g : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem polynomial_flags (s : Survey P G U (rootView ν)) (Z : B.Routing)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hH : ∀ᶠ n in U, ∀ l, Transverse.Bounded 1 (H n l))
    {C : ℝ} (hc : 0 ≤ C) (hg : ∀ l, |g l| ≤ C) {f : Pt → ℝ}
    (hf : Continuous f) (ho : ∀ z ∉ Moment.disk A.ρ, f z = 0) :
    Tendsto (fun n =>
      (∑ l ∈ A.window (rootView ν n), g l *
        Transverse.alongQ f (slope B D l) ((rootView ν n).height P l) (Q n l * H n l)) /
          (n:ℝ) -
        flagMean (rootView ν n) P A.K
          (fun l z => g l * (f z * (Q n l * H n l).eval z.1))) U (𝓝 0) := by
  obtain ⟨C₀,_,h₀⟩ := s.count Z A.K
  let M := max C C₀
  have hm : 0 ≤ M := hc.trans (le_max_left _ _)
  apply to_zero (M^2 * 9)
  intro η hη
  filter_upwards [hq,hH,h₀,s.pos,s.integrate_products Z A.big hf (A.fits_disk.off ho) hη]
    with n hn hu hv hp ht
  let w := rootView ν n
  have hI : ((A.window w).card:ℝ) ≤ M*w.R :=
    (Nat.cast_le.mpr ((card_le_card (A.window_subset w)).trans
      (population_card _ _ _ _))).trans (hv.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
  rw [flagMean_weighted w P A.K (A.window w) g
    (fun l z => f z * (Q n l * H n l).eval z.1) (fun l hl z => by simp [hn.outside l hl])]
  rw [mul_assoc (M^2)]
  exact Transverse.avg_error hp hm hI (by positivity : 0 ≤ 9 * η)
    (fun l _ => (hg l).trans (le_max_left _ _))
    (fun l hl => ht l.val (mem_population.mp (A.window_subset w hl)) _ _ (hn.bounded l) (hu l))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem moment_flags (s : Survey P G U (rootView ν)) (Z : B.Routing) (hv : P.Generic v)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n))
    (hg : g ∈ attributes P v) (p : Moment.Poly) :
    Tendsto (fun n => A.moment (rootView ν) Q g p n -
      flagMean (rootView ν n) P A.K
        (fun l z => g l * Moment.weighted A.ρ p z * (Q n l).eval z.1)) U (𝓝 0) := by
  obtain ⟨C,hC,hg'⟩ := attribute_bound s.geo hv hg
  have hh : ∀ᶠ _n : ℕ in U, ∀ _l : Live B D, Transverse.Bounded 1 1 :=
    .of_forall fun _ _ => Transverse.Bounded.one le_rfl
  simpa only [moment,First.L,mul_one,mul_assoc] using
    A.polynomial_flags (H := fun _ _ => 1) s Z hq hh hC.le hg'
      (Moment.continuous_weighted A.ρ p) (fun _ hz => Moment.weighted_off p hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_flags (s : Survey P G U (rootView ν)) (Z : B.Routing)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) :
    Tendsto (fun n =>
      (∑ l ∈ A.window (rootView ν n),
        Transverse.alongQ (Moment.weight A.ρ) (slope B D l)
          ((rootView ν n).height P l) ((Q n l)^2)) / (n:ℝ) -
        flagMean (rootView ν n) P A.K
          (fun l z => Moment.weight A.ρ z * ((Q n l).eval z.1)^2)) U (𝓝 0) := by
  have ho : ∀ z ∉ Moment.disk A.ρ, Moment.weight A.ρ z = 0 :=
    fun _ hz => max_eq_left (le_of_not_gt hz)
  simpa only [one_mul,sq,Polynomial.eval_mul] using
    A.polynomial_flags (g := fun _ => 1) (H := Q) s Z hq
      (hq.mono fun _ hn => hn.bounded) zero_le_one (fun _ => by simp)
      (Moment.continuous_weight A.ρ) ho
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem energy_lower (s : Survey P G U (rootView ν)) (Z : B.Routing) (he : 0 < ε)
    (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) :
    ∀ᶠ n in U, ε / 2 ≤ flagMean (rootView ν n) P A.K
      (fun l z => Moment.weight A.ρ z * ((Q n l).eval z.1)^2) := by
  filter_upwards [hq,s.pos,(A.energy_flags s Z hq).eventually (gt_mem_nhds (half_pos he))]
    with n hn hp hh
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  have hu := (le_div_iff₀ hpos).mpr hn.energy
  linarith only [hu,hh]
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepQuadrature
section SourceSweepMass
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def cutoff (z : Pt) : ℝ := max 0 (min 1 (4 - ‖z‖))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def kernel : Pt → ℝ := Moment.weight 1
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {α : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def front (P : B.Physical D) (n : ℕ) (p : Index) := cutoff (P.scaledRank 0 n p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def micro (P : B.Physical D) (x : Τ) (p : Index) := kernel (P.scaledRank x.2.2 x.1 p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def largeSum (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α)
    (f : ℕ → α → ℝ) (n : ℕ) :=
  (∑ i ∈ W n, front P n (loc i) * f n i) / (n:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def localSum (P : B.Physical D) (loc : α → Index) (V : Τ → Finset α)
    (f : ℕ → α → ℝ) (x : Τ) :=
  (∑ i ∈ V x, micro P x (loc i) * f x.2.1 i) / (x.1:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Mass (P : B.Physical D) (J : ℕ) (loc : α → Index)
    (W : ℕ → Finset α) (V : Τ → Finset α) (b : α → ℝ) (c : ℝ) : Prop where
  positive : ∀ᶠ n in U, ∀ i ∈ W n, 0 ≤ b i
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U, (∑ i ∈ W n, b i) ≤ C*(n:ℝ)^2
  included : ∀ᶠ x in typical J, V x ⊆ W x.2.1
  large : Tendsto (largeSum P loc W (fun _ => b)) U (𝓝 (c * ∫ z, cutoff z))
  small : Tendsto (localSum P loc V (fun _ => b)) (typical J) (𝓝 (c * ∫ z, kernel z))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Approx (P : B.Physical D) (J : ℕ) (loc : α → Index)
    (W : ℕ → Finset α) (V : Τ → Finset α) (b : α → ℝ)
    (f : ℕ → α → ℝ) (m : Τ → ℝ) : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ (∀ x, |m x| ≤ C) ∧ ∀ᶠ n in U, ∀ i ∈ W n, |f n i| ≤ C * b i
  small : Tendsto (fun x => localSum P loc V f x - m x * ∫ z, kernel z) (typical J) (𝓝 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nested : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry U
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mean (P : B.Physical D) (J : ℕ) (m : Τ → ℝ) (b : ℕ × ℕ) :=
  amount 0 b.2 J (fun q => front P b.2 q * m (b.1,b.2,q)) / jac P.A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def moving (ν : ℕ → ℕ) (x : Τ) : View := ⟨x.2.2,x.1,ν x.1⟩
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepMass
section SourceSweepSignal
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Moment
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_cutoff : Off cutoff 4 := by
  intro z hz
  rw [cutoff,max_eq_left]
  exact (min_le_right _ _).trans (sub_nonpos.mpr hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cutoff_one {z : Pt} (hz : ‖z‖ ≤ 3) : cutoff z = 1 := by
  rw [cutoff,min_eq_left (by linarith : 1 ≤ 4-‖z‖),max_eq_right zero_le_one]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cutoff_nonneg (z : Pt) : 0 ≤ cutoff z := le_max_left _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cutoff_le (z : Pt) : cutoff z ≤ 1 := max_le zero_le_one (min_le_left _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_kernel : Continuous kernel := continuous_weight 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kernel_nonneg (z : Pt) : 0 ≤ kernel z := weight_nonneg _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_kernel : Off kernel 1 := by
  intro z hz
  rw [kernel,weight,max_eq_left]
  have h : ‖z‖^2 ≤ z.1^2 + z.2^2 := norm_sq_le z
  nlinarith only [hz,h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weight_off {ρ : ℝ} {z : Pt} (hz : z ∉ disk ρ) : weight ρ z = 0 :=
  max_eq_left (le_of_not_gt hz)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def signal (ρ : ℝ) (q : Polynomial ℝ) (z : Pt) :=
  Real.sqrt (weight ρ z) * q.eval z.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signal_off {ρ : ℝ} {z : Pt} (q : Polynomial ℝ) (hz : z ∉ disk ρ) :
    signal ρ q z = 0 := by rw [signal,weight_off hz,Real.sqrt_zero,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signal_square (ρ : ℝ) (q : Polynomial ℝ) (z : Pt) :
    signal ρ q z ^ 2 = weight ρ z * (q.eval z.1)^2 := by
  rw [signal,mul_pow,Real.sq_sqrt (weight_nonneg _ _)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def packed (ρ : ℝ) (b : Transverse.Coeffs 1) (z : Pt) :=
  Real.sqrt (weight ρ z) * Transverse.polyval b z.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed_eq (ρ : ℝ) {q : Polynomial ℝ} (h : Transverse.Bounded 1 q) :
    packed ρ h.pack = signal ρ q := by
  funext z
  rw [packed,h.eval,signal]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem continuous_packed (ρ : ℝ) : Continuous (Function.uncurry (packed ρ)) :=
  ((continuous_weight ρ).comp continuous_snd).sqrt.mul
    ((Transverse.continuous_polyval 1).comp
      (f := fun z : Transverse.Coeffs 1 × Pt => (z.1,z.2.1)) (by fun_prop))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem off_packed (ρ : ℝ) (b : Transverse.Coeffs 1) : Off (packed ρ b) (|ρ|+1) := by
  apply (Transverse.fits_disk ρ).off
  intro z hz
  rw [packed,weight_off hz,Real.sqrt_zero,zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signal_bound (ρ : ℝ) : ∃ C : ℝ, 0<C ∧ ∀ q : Polynomial ℝ,
    Transverse.Bounded 1 q → ∀ z, |signal ρ q z| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_univ (X := Transverse.Coeffs 1) |>.prod
    (isCompact_closedBall (0:Pt) (|ρ|+1))).exists_bound_of_continuousOn
    (continuous_packed ρ).continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun q h z => ?_⟩
  rw [← packed_eq _ h]
  rcases le_total ‖z‖ (|ρ|+1) with hz|hz
  · exact (hC (h.pack,z) ⟨Set.mem_univ _,by rwa [Metric.mem_closedBall,dist_zero_right]⟩).trans
      (le_max_right _ _)
  rw [off_packed _ _ _ hz,abs_zero]
  exact zero_le_one.trans (le_max_left _ _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem signal_close (ρ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ q : Polynomial ℝ, Transverse.Bounded 1 q →
      ∀ x y, dist x y ≤ η → |signal ρ q x - signal ρ q y| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (Transverse.uniform_family (continuous_packed ρ) (off_packed ρ)) ε he
  refine ⟨δ/2,half_pos hd,fun q h x y hxy => ?_⟩
  rw [← packed_eq _ h,← Real.dist_eq]
  exact (hδ (a := (h.pack,x)) (b := (h.pack,y)) (by
    rw [Prod.dist_eq,dist_self];exact max_lt hd (hxy.trans_lt (half_lt_self hd)))).le
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepSignal
section SourceSweepFlagData
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays Rooted
variable {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {N : ℕ} {ν η : ℕ → ℕ}
    {Q : ℕ → Live B D → Polynomial ℝ} {θ : Τ → Fin d → ℝ}
    {C ε : ℝ} {k : ℕ} {g : Live B D → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev LiveFlag (B : Rooted S) (D : S.Data) :=
  {i : B.Incident // B.live D (B.carrier i)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagLoc (i : LiveFlag B D) : Index := i.val.1.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagLabel (i : LiveFlag B D) : Live B D := ⟨B.carrier i.val,i.property⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagBase (P : B.Physical D) (i : LiveFlag B D) := P.speed (B.carrier i.val)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagSet (w : View) (B : Rooted S) (D : S.Data) (K : ℕ) : Finset (LiveFlag B D) :=
  Finset.subtype (fun i : B.Incident => B.live D (B.carrier i))
    (w.nodes B K ×ˢ univ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def largeFlags (B : Rooted S) (D : S.Data) (N n : ℕ) : Finset (LiveFlag B D) :=
  flagSet (rootView id n) B D N
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def localFlags (B : Rooted S) (D : S.Data) (K : ℕ) (x : Τ) : Finset (LiveFlag B D) :=
  flagSet (moving id x) B D K
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_flagSet {i : LiveFlag B D} :
    i ∈ flagSet w B D K ↔ flagLoc i ∈ box w.q (K*w.R) := by
  simp only [flagSet,mem_subtype,mem_product,mem_univ,and_true,mem_nodes,flagLoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sum_flagSet (w : View) (B : Rooted S) (D : S.Data) (K : ℕ)
    (f : LiveFlag B D → ℝ) :
    ∑ i ∈ flagSet w B D K, f i =
      ∑ p ∈ w.nodes B K, ∑ r : Fin 3,
        if h : B.live D (B.atRole p r) then f ⟨(p,r),h⟩ else 0 := by
  let t (i : B.Incident) := if h : B.live D (B.carrier i) then f ⟨i,h⟩ else 0
  have he (i : LiveFlag B D) : f i = t i.val := by simp [t,i.property]
  simp_rw [he]
  rw [flagSet,sum_subtype_eq_sum_filter,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  unfold t
  change (if B.live D (B.atRole p r) then _ else _) = _
  split_ifs <;> rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FlagFit (A : Cut P G) (v : B.Decoration d) (ν : ℕ → ℕ)
    (Q : ℕ → Live B D → Polynomial ℝ) (θ : Τ → Fin d → ℝ) (J K : ℕ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J, ∀ p : B.Node, p.val ∈ box x.2.2 (K*x.1) →
    ∀ r : Fin 3, ∀ hl : B.live D (B.atRole p r),
      |signal A.ρ (Q x.2.1 ⟨_,hl⟩) ((rootView ν x.2.1).pos P p) -
        First.dot (vec D v) (θ x) ⟨_,hl⟩| ≤ e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagRank (w : View) (P : B.Physical D) (i : LiveFlag B D) : Pt :=
  w.pos P i.val.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flagSignal (ρ : ℝ) (P : B.Physical D) (ν : ℕ → ℕ)
    (Q : ℕ → Live B D → Polynomial ℝ) (n : ℕ) (i : LiveFlag B D) : ℝ :=
  signal ρ (Q n (flagLabel i)) (flagRank (rootView ν n) P i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def momentFactor (ρ : ℝ) (p : Moment.Poly) (z : Pt) :=
  Real.sqrt (Moment.weight ρ z) * Moment.value p z
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def momentValue (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (g : Live B D → ℝ) (p : Moment.Poly) (n : ℕ) (i : LiveFlag B D) :=
  flagBase P i * (g (flagLabel i) * momentFactor A.ρ p (flagRank (rootView ν n) P i) *
    flagSignal A.ρ P ν Q n i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def energyValue (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (n : ℕ) (i : LiveFlag B D) :=
  flagBase P i * flagSignal A.ρ P ν Q n i ^ 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_values (ν : ℕ → ℕ) (n : ℕ) (u : Live B D → Pt → ℝ)
    (hu : ∀ l z, z ∉ Moment.disk A.ρ → u l z = 0) :
    (∑ i ∈ largeFlags B D A.K n, front P n (flagLoc i) *
      (flagBase P i * u (flagLabel i) (flagRank (rootView ν n) P i))) / (n:ℝ)^2 =
      flagMean (rootView ν n) P A.K u := by
  rw [largeFlags,sum_flagSet,flagMean]
  congr 1
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  split
  next hl =>
    let z := (rootView ν n).pos P p
    let l : Live B D := ⟨B.atRole p r,hl⟩
    change cutoff z * (P.speed l.val * u l z) = P.speed l.val * u l z
    by_cases hz : z ∈ Moment.disk A.ρ
    · rw [cutoff_one (A.fits_disk _ hz).le,one_mul]
    rw [hu l z hz,mul_zero,mul_zero]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_moment (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (g : Live B D → ℝ) (p : Moment.Poly) (n : ℕ) :
    largeSum P flagLoc (largeFlags B D A.K) (A.momentValue ν Q g p) n =
      flagMean (rootView ν n) P A.K
        (fun l z => g l * Moment.weighted A.ρ p z * (Q n l).eval z.1) := by
  have he (l : Live B D) (z : Pt) :
      g l * momentFactor A.ρ p z * signal A.ρ (Q n l) z =
        g l * Moment.weighted A.ρ p z * (Q n l).eval z.1 := by
    unfold momentFactor signal Moment.weighted
    conv_rhs => rw [← Real.sq_sqrt (Moment.weight_nonneg A.ρ z)]
    ring
  simp only [largeSum,momentValue,flagSignal,he]
  exact A.large_values ν n (fun l z => g l * Moment.weighted A.ρ p z * (Q n l).eval z.1)
    (fun l z hz => by rw [Moment.weighted_off p hz,mul_zero,zero_mul])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_energy (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ) (n : ℕ) :
    largeSum P flagLoc (largeFlags B D A.K) (A.energyValue ν Q) n =
      flagMean (rootView ν n) P A.K
        (fun l z => Moment.weight A.ρ z * ((Q n l).eval z.1)^2) := by
  simp only [largeSum,energyValue,flagSignal,signal_square]
  exact A.large_values ν n (fun l z => Moment.weight A.ρ z * ((Q n l).eval z.1)^2)
    (fun l z hz => by rw [weight_off hz,zero_mul])
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepFlagData
section SourceFiniteReproduces
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays
namespace Rooted
variable {L a δ : ℝ} {S : Patches L a δ} (B : Rooted S)
variable (D : S.Data) {d : ℕ} (v : B.Decoration d)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def GoodNear (z : B.Node → Fin 3 → ℝ) (q : Index) (t : ℕ) (ε : ℝ) : Prop :=
  (∀ p : B.Node, p.val ∈ box q t → B.chosen D p →
    ‖detTest (B.slope ∘ B.atRole p) (z p)‖ ≤ ε) ∧
  ∀ p u : B.Node, p.val ∈ box q t → u.val ∈ box q t →
    ∀ r : Fin 3, B.atRole p r = B.atRole u r → B.live D (B.atRole p r) →
      |z p r - z u r| ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def FitsNear (C : ℝ) (z : B.Node → Fin 3 → ℝ) (q : Index) (t : ℕ) (ε : ℝ) : Prop :=
  ∃ θ : Fin d → ℝ, (∀ j, |θ j| ≤ C) ∧
  ∀ p : B.Node, p.val ∈ box q t → ∀ r : Fin 3, B.live D (B.atRole p r) →
    |z p r - ∑ j, v (B.atRole p r) j * θ j| ≤ ε
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def MostCenters (J : ℕ) (E : ℕ → Set Index) (P : ℕ → Index → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in U,
    (((box (0,0) (J*n)).filter fun q => q ∈ E n ∧ ¬ P n q).card : ℝ) < η*(n:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Reproduces : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ) (E : ℕ → Set Index) (z : ℕ → B.Node → Fin 3 → ℝ),
      (∀ᶠ n in U, ∀ p r, |z n p r| ≤ K) →
      (∀ t : ℕ, ∀ ε : ℝ, 0 < ε → MostCenters J E (fun n q => B.GoodNear D (z n) q t ε)) →
      ∀ t : ℕ, ∀ ε : ℝ, 0 < ε → MostCenters J E (fun n q => B.FitsNear D v C (z n) q t ε)
end Rooted
end OrchardTriple.FiniteRank
end
end SourceFiniteReproduces
section SourceSweepValues
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
namespace Cut
variable (A : Cut P G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def field (ν : ℕ → ℕ) (Q : ℕ → Live B D → Polynomial ℝ)
    (n : ℕ) (p : B.Node) (r : Fin 3) : ℝ :=
  if h : B.live D (B.atRole p r) then
    signal A.ρ (Q n ⟨_,h⟩) ((rootView ν n).site P p)
  else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_bound (hq : ∀ᶠ n in U, A.Solves (rootView ν n) v ε n k (Q n)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in U, ∀ p r, |A.field ν Q n p r| ≤ M := by
  obtain ⟨M,hM,hm⟩ := signal_bound A.ρ
  refine ⟨M,hM,?_⟩
  filter_upwards [hq] with n hn
  intro p r
  unfold field
  split
  · exact hm _ (hn.bounded _) _
  exact abs_zero.trans_le hM.le
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_label {n : ℕ} {p : B.Node} {r : Fin 3} (hl : B.live D (B.atRole p r)) :
    A.field ν Q n p r = signal A.ρ (Q n ⟨_,hl⟩) ((rootView ν n).site P p) := dif_pos hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_zero {n : ℕ} {p : B.Node} (ho : (rootView ν n).site P p ∉ Moment.disk A.ρ) :
    A.field ν Q n p = 0 := by
  funext r
  rw [Pi.zero_apply,field]
  split
  · exact signal_off _ ho
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_det {n : ℕ} (hq : A.Solves (rootView ν n) v ε n k (Q n))
    {p : B.Node} (hp : p ∈ (rootView ν n).nodes B A.K)
    (hc : B.chosen D p) (h : p ∉ A.lost (rootView ν n)) :
    detTest (B.slope ∘ B.atRole p) (A.field ν Q n p) = 0 := by
  let w := rootView ν n
  by_cases ho : w.site P p ∈ Moment.disk A.ρ
  · have hd : len2 (w.site P p) < A.ρ^2 := by
      unfold len2
      change 0 < A.ρ^2 - (w.site P p).1^2 - (w.site P p).2^2 at ho
      linarith only [ho]
    let e : A.marks w := ⟨p,A.marked hp hd h hc⟩
    let c := Real.sqrt (Moment.weight A.ρ (w.site P p))
    have he : A.field ν Q n p = c •
        (fun r => (Q n (A.liveRoles w e r)).eval (A.X w e).1) := by
      funext r
      rw [A.field_label (P.good.chosen_live hc r)]
      rfl
    rw [he,map_smul]
    exact (congrArg (c • ·) (hq.compatible e)).trans (smul_zero _)
  rw [A.field_zero ho,map_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem field_near {n : ℕ} {e y : ℝ} (hq : A.Solves (rootView ν n) v ε n k (Q n))
    (hf : ∀ q : Polynomial ℝ, Transverse.Bounded 1 q →
      ∀ x z, dist x z ≤ y → |signal A.ρ q x - signal A.ρ q z| ≤ e)
    (p u : B.Node) (hp : dist ((rootView ν n).site P p) ((rootView ν n).site P u) ≤ y)
    (r : Fin 3) (he : B.atRole p r = B.atRole u r) (hl : B.live D (B.atRole p r)) :
    |A.field ν Q n p r - A.field ν Q n u r| ≤ e := by
  have hl' : B.live D (B.atRole u r) := he ▸ hl
  have hi : (⟨B.atRole p r,hl⟩ : Live B D) = ⟨_,hl'⟩ := Subtype.ext he
  rw [A.field_label hl,A.field_label hl',hi]
  exact hf _ (hq.bounded _) _ _ hp
end Cut
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepValues
section SourceSweepLocal
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rank_dist (P : B.Physical D) (n : ℕ) {p q : Index} {t : ℕ}
    (h : p ∈ box q t) :
    dist (P.scaledRank 0 n p) (P.scaledRank 0 n q) ≤ ‖P.A.toContinuousLinearMap‖ * t / n := by
  rw [dist_eq_norm,Physical.scaledRank,Physical.scaledRank,← smul_sub,← map_sub,← indexReal_sub,
    sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((P.A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (index_le.mpr h) (norm_nonneg _))) (Nat.cast_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Survey.nearby (s : Survey P G U (rootView ν)) (K t : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in U, ∀ p ∈ (rootView ν n).nodes B K, ∀ u ∈ (rootView ν n).nodes B K,
      p.val ∈ box u.val (t+t) → dist ((rootView ν n).site P p) ((rootView ν n).site P u) ≤ e := by
  have hh : Tendsto (fun n : ℕ => ‖P.A.toContinuousLinearMap‖ * (↑(t+t) : ℝ) / n) U (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.const_div_atTop _).mono_left U_le
  have hd : 0 < e/3 := by positivity
  filter_upwards [s.close K hd,hh.eventually (gt_mem_nhds hd)] with n hn he'
  intro p hp u hu hx
  let w := rootView ν n
  have h₀ : dist (w.pos P p) (w.pos P u) ≤ e/3 := (rank_dist P n hx).trans (le_of_lt he')
  exact (dist_triangle _ (w.pos P p) _).trans ((add_le_add (hn p hp)
    ((dist_triangle _ (w.pos P u) _).trans
      (add_le_add h₀ ((dist_comm _ _).trans_le (hn u hu))))).trans_eq (by ring))
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepLocal
section SourceSweepNested
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem kernel_pos : 0 < ∫ z, kernel z :=
  continuous_kernel.integral_pos_of_hasCompactSupport_nonneg_nonzero off_kernel.compact
    kernel_nonneg (x := 0) (by norm_num [kernel,Moment.weight])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nested_local : Tendsto Prod.fst nested atTop :=
  tendsto_def.mpr fun _ h => eventually_curry_iff.mpr (by
    filter_upwards [h] with i hi
    exact .of_forall fun _ => hi)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nested_global : Tendsto Prod.snd nested U :=
  tendsto_def.mpr fun _ h => eventually_curry_iff.mpr (.of_forall fun _ => h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nested_scale : Tendsto (fun b => (b.1:ℝ)/(b.2:ℝ)) nested (𝓝 0) :=
  Tendsto.curry (f := fun i j : ℕ => (i:ℝ)/j) (.of_forall fun _ =>
    (tendsto_natCast_atTop_atTop.const_div_atTop _).mono_left U_le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nested_exists {u : ℕ × ℕ → Prop} (hu : ∀ᶠ b in nested, u b) : ∃ b, u b := by
  obtain ⟨i,hi⟩ := (eventually_curry_iff.mp hu).exists
  obtain ⟨j,hj⟩ := hi.exists
  exact ⟨(i,j),hj⟩
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def κ (P : B.Physical D) := jac P.A * ∫ z, kernel z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem κ_pos (P : B.Physical D) : 0 < κ P := mul_pos (jac_pos _) kernel_pos
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def massAt (P : B.Physical D) (t : ℕ) :=
  (∑ q ∈ box 0 (aperture P.A 1*t), kernel (P.scaledRank 0 t q)) / (t:ℝ)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lattice_integral (P : B.Physical D) {φ : Pt → ℝ} (hc : Continuous φ)
    {r : ℝ} (hs : Off φ r) (hj : aperture P.A r ≤ J) :
    Tendsto (fun R : ℕ => (∑ q ∈ box 0 (J*R), φ (P.scaledRank 0 R q)) / (R:ℝ)^2)
      atTop (𝓝 (jac P.A * ∫ z, φ z)) := by
  have hh := square_limit J (hc.comp P.A.continuous) (hs.frame P.A hj)
  simp only [Function.comp_apply,map_smul] at hh
  rw [integral_frame _ hc] at hh
  simpa only [Physical.scaledRank,sub_zero] using hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mass_limit (P : B.Physical D) :
    Tendsto (massAt P) atTop (𝓝 (κ P)) :=
  lattice_integral P continuous_kernel off_kernel le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mean_const (P : B.Physical D) (hj : aperture P.A 4 ≤ J) (c : ℝ) :
    Tendsto (mean P J (fun _ => c)) nested (𝓝 (c * ∫ z, cutoff z)) := by
  have hh := ((lattice_integral P continuous_cutoff off_cutoff hj).mono_left U_le).comp
    nested_global
  have h := (hh.mul_const c).div_const (jac P.A)
  rw [show jac P.A * (∫ z, cutoff z) * c / jac P.A = c * ∫ z, cutoff z by
    have := jac_pos P.A
    field_simp] at h
  exact h.congr fun i => by simp only [mean,amount,front,← sum_mul,div_mul_eq_mul_div,
    Function.comp_apply]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem micro_box {x : Τ} {p : Index} (h : 0 < x.1) (hm : micro P x p ≠ 0) :
    p ∈ box x.2.2 (aperture P.A 1*x.1) :=
  scaledRank_le h (le_of_not_gt fun he => hm (off_kernel _ he.le))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_difference {x : Τ} {p : Index} (h : 0 < x.1) (hm : micro P x p ≠ 0) :
    dist (P.scaledRank 0 x.2.1 p) (P.scaledRank 0 x.2.1 x.2.2) ≤ (x.1:ℝ) / x.2.1 := by
  have h₁ : ‖P.scaledRank x.2.2 x.1 p‖ ≤ 1 := le_of_not_gt fun he => hm (off_kernel _ he.le)
  rw [dist_eq_norm]
  have he : P.scaledRank 0 x.2.1 p - P.scaledRank 0 x.2.1 x.2.2 =
      ((x.1:ℝ) / x.2.1) • P.scaledRank x.2.2 x.1 p := by
    rw [Physical.scaledRank,Physical.scaledRank,Physical.scaledRank,← smul_sub,← map_sub,
      ← indexReal_sub,sub_sub_sub_cancel_right,smul_smul,div_mul_eq_mul_div,
      mul_inv_cancel₀ (by positivity : (x.1:ℝ) ≠ 0),one_div]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (x.1:ℝ)/x.2.1)]
  exact mul_le_of_le_one_right (by positivity) h₁
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepNested
section SourceSweepCover
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {b : α → ℝ} {c : ℝ} {f : ℕ → α → ℝ} {m : Τ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def covered (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α)
    (f : ℕ → α → ℝ) :=
  localSum P loc (fun x => W x.2.1) (fun n i => front P n (loc i) * f n i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def volumeMean (J : ℕ) (u : Τ → ℝ) (b : ℕ × ℕ) :=
  amount 0 b.2 J fun q => u (b.1,b.2,q)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem covered_nonneg {t n : ℕ} (h : ∀ i ∈ W n, 0 ≤ f n i) (q : Index) :
    0 ≤ covered P loc W f (t,n,q) :=
  div_nonneg (sum_nonneg fun _ hi => mul_nonneg (kernel_nonneg _)
    (mul_nonneg (cutoff_nonneg _) (h _ hi))) (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem micro_sum (P : B.Physical D) (S : Finset Index) (p : Index) {t : ℕ} (n : ℕ)
    (ht : 0 < t) :
    (∑ q ∈ S, micro P (t,n,q) p) / (t:ℝ)^2 ≤ massAt P t := by
  let V := S.filter fun q => micro P (t,n,q) p ≠ 0
  have he : ∑ q ∈ S, micro P (t,n,q) p =
      ∑ i ∈ V.image (fun q => p-q), kernel (P.scaledRank 0 t i) := by
    rw [sum_image]
    · have hq : (fun q => kernel (P.scaledRank 0 t (p-q))) = fun q => micro P (t,n,q) p :=
        funext fun _ => by simp only [Physical.scaledRank,sub_zero,micro]
      rw [hq]
      exact (sum_subset (show V ⊆ S from filter_subset _ _) fun i hi hh =>
        Classical.byContradiction fun hn => hh (mem_filter.mpr ⟨hi,hn⟩)).symm
    exact fun _ _ _ _ hh => sub_right_inj.mp hh
  rw [he]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => kernel_nonneg _)
  intro i hi
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  rw [← index_le,sub_zero,index_le]
  exact micro_box (x := (t,n,q)) ht (mem_filter.mp hq).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover_le {t n : ℕ} (ht : 0 < t) (h : ∀ i ∈ W n, 0 ≤ f n i) :
    volumeMean J (covered P loc W f) (t,n) ≤ massAt P t * largeSum P loc W f n := by
  unfold volumeMean amount covered localSum largeSum
  dsimp only
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_div,sum_comm,sum_div,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sum_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (micro_sum P _ _ n ht)
    (mul_nonneg (cutoff_nonneg _) (h i hi))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover_lower {x : Τ} {δ : ℝ}
    (h : ∀ i ∈ W x.2.1, 0 ≤ f x.2.1 i) (hv : V x ⊆ W x.2.1)
    (he : ∀ p, micro P x p ≠ 0 → |front P x.2.1 p - front P x.2.1 x.2.2| ≤ δ) :
    (front P x.2.1 x.2.2 - δ) * localSum P loc V f x ≤ covered P loc W f x := by
  unfold covered localSum
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hv
    (fun i hi _ => mul_nonneg (kernel_nonneg _) (mul_nonneg (cutoff_nonneg _) (h i hi))))
  apply sum_le_sum
  intro i hi
  change _ ≤ micro P x (loc i) * (front P x.2.1 (loc i)*f x.2.1 i)
  rw [mul_left_comm]
  by_cases hn : micro P x (loc i) = 0
  · rw [hn,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp (he (loc i) hn)).1]) (h i (hv hi))) (kernel_nonneg _)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepCover
end
section
section SourceSweepTypicalMean
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eps_bound {ε : ℝ} (h : 0 < ε) (C : ℝ) :
    ∃ η : ℝ, 0 < η ∧ C * η ≤ ε := by
  refine ⟨ε/(|C|+1),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (lt_add_one _).le)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem omit_small {α : Type*} (I : Finset α) {a b : α → ℝ} {M e : ℝ}
    (he : 0 ≤ e)
    (ha : ∀ i, a i ≤ M) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ I, a i ≤ (∑ i ∈ I, b i) + I.card * e +
      ((I.filter (fun i => ¬ a i ≤ b i + e)).card:ℝ) * M := by
  have h (i) : a i ≤ b i + e + (if ¬ a i ≤ b i + e then M else 0) := by
    by_cases h : a i ≤ b i + e
    · rw [if_neg (not_not.mpr h),add_zero]
      exact h
    rw [if_pos h]
    exact (ha i).trans (le_add_of_nonneg_left (add_nonneg (hb i) he))
  have hs := sum_le_sum (s := I) (fun i _ => h i)
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] using hs
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem volume_upper {J : ℕ} {u w : Τ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ x, u x ≤ C) (hw : ∀ᶠ n in U, ∀ t q, 0 ≤ w (t,n,q))
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ x in typical J, u x ≤ w x + e) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b in nested, volumeMean J u b ≤ volumeMean J w b + ε := by
  intro ε he
  obtain ⟨e,he',hh⟩ := eps_bound he (cap J+C)
  have hh' : ∀ᶠ b in nested,
      (((box 0 (J*b.2)).filter (fun q => ¬ u (b.1,b.2,q) ≤ w (b.1,b.2,q)+e)).card:ℝ) <
        e * (b.2:ℝ)^2 := eventually_curry_iff.mpr (eventually_typical.mp (h e he') e he')
  filter_upwards [hh',nested_global.eventually hw,
    nested_global.eventually ((eventually_gt_atTop 0).filter_mono U_le)] with b he'' hw hn
  unfold volumeMean amount
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity : 0 < (b.2:ℝ)^2)]
  have hs := omit_small (box 0 (J*b.2)) (a := fun q => u (b.1,b.2,q)) (b := fun q => w (b.1,b.2,q))
    (M := C) he'.le
    (fun _ => hu _) (hw b.1)
  have ht := mul_le_mul_of_nonneg_right (box_card_le J hn 0) he'.le
  have ht' := mul_le_mul_of_nonneg_right he''.le hc
  linarith only [hs,ht,ht',mul_le_mul_of_nonneg_right hh (sq_nonneg (b.2:ℝ))]
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nested_typical (J : ℕ) {p : ℕ × ℕ → Prop} (hp : ∀ᶠ b in nested, p b) :
    ∀ᶠ x in typical J, p (x.1,x.2.1) := by
  refine eventually_typical.mpr fun ε he => ?_
  filter_upwards [eventually_curry_iff.mp hp] with t ht
  filter_upwards [ht,(eventually_gt_atTop 0).filter_mono U_le] with n hn hn'
  simp only [hn,not_true_eq_false,filter_false,card_empty,Nat.cast_zero]
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_scale (J : ℕ) :
    Tendsto (fun x : Τ => (x.1:ℝ) / x.2.1) (typical J) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  exact nested_typical J (p := fun b => dist ((b.1:ℝ) / b.2) 0 < ε)
    (Metric.tendsto_nhds.mp nested_scale ε he)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem typical_cutoff (P : B.Physical D) (J : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in typical J, ∀ p : Index, micro P x p ≠ 0 →
      |front P x.2.1 p - front P x.2.1 x.2.2| ≤ e := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (off_cutoff.compact.uniformContinuous_of_continuous continuous_cutoff) e he
  filter_upwards [(typical_scale J).eventually (gt_mem_nhds hd),
    (typical_local J).eventually (eventually_gt_atTop 0)] with x he ht
  intro p hp
  rw [← Real.dist_eq]
  exact (hδ ((global_difference ht hp).trans_lt he)).le
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepTypicalMean
section SourceSweepPositive
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {b : α → ℝ} {c : ℝ} {f : ℕ → α → ℝ} {m : Τ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def target (P : B.Physical D) (m : Τ → ℝ) (x : Τ) :=
  front P x.2.1 x.2.2 * (m x * ∫ z, kernel z)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem target_mean (P : B.Physical D) (m : Τ → ℝ) (J : ℕ) (b : ℕ × ℕ) :
    volumeMean J (target P m) b = κ P * mean P J m b := by
  simp only [volumeMean,mean,amount,target,← mul_assoc,← sum_mul,κ]
  have := jac_pos P.A
  field_simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem target_bound {C : ℝ} (hc : 0 ≤ C) (hm : ∀ x, m x ≤ C) (x : Τ) :
    target P m x ≤ C * ∫ z, kernel z :=
  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm x) kernel_pos.le)
    (cutoff_nonneg _)).trans (mul_le_of_le_one_left (mul_nonneg hc kernel_pos.le) (cutoff_le _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem target_lower {C : ℝ} (hm : ∀ x, m x ≤ C)
    (hb : ∀ᶠ n in U, ∀ i ∈ W n, 0 ≤ f n i)
    (hi : ∀ᶠ x in typical J, V x ⊆ W x.2.1)
    (hl : Tendsto (fun x => localSum P loc V f x - m x * ∫ z, kernel z) (typical J) (𝓝 0))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ x in typical J, target P m x ≤ covered P loc W f x + e := by
  obtain ⟨d,hd,hd'⟩ := eps_bound (half_pos he) (C * (∫ z, kernel z) + e/2)
  filter_upwards [hi,(typical_global J).eventually hb,typical_cutoff P J hd,
    Metric.tendsto_nhds.mp hl (e/2) (half_pos he)] with x hv hf hu h
  rw [Real.dist_eq,sub_zero] at h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have hc := cover_lower (loc := loc) hf hv hu
  let k := front P x.2.1 x.2.2
  have hk : 0 ≤ k := cutoff_nonneg _
  have hk' : k ≤ 1 := cutoff_le _
  have hs : localSum P loc V f x ≤ C * (∫ z, kernel z) + e/2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right (hm x) kernel_pos.le]
  have hh : k*(e/2) ≤ e/2 := mul_le_of_le_one_left (half_pos he).le hk'
  change (k-d)*_ ≤ _ at hc
  change k * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁.le hk,hh,
    (mul_le_mul_of_nonneg_right hs hd.le).trans hd',hc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem majorize {C : ℝ} (hc : 0 ≤ C) (hm : ∀ x, m x ≤ C)
    (hb : ∀ᶠ n in U, ∀ i ∈ W n, 0 ≤ f n i)
    (hi : ∀ᶠ x in typical J, V x ⊆ W x.2.1)
    (hl : Tendsto (fun x => localSum P loc V f x - m x * ∫ z, kernel z) (typical J) (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in nested, κ P * mean P J m b ≤ massAt P b.1 * largeSum P loc W f b.2 + ε := by
  have hh := volume_upper (mul_nonneg hc kernel_pos.le)
    (target_bound (P := P) hc hm) (w := covered P loc W f)
    (hb.mono fun _ h _ => covered_nonneg h) (fun _ => target_lower hm hb hi hl) ε he
  filter_upwards [hh,nested_global.eventually hb,
    nested_local.eventually (eventually_gt_atTop 0)] with b hm' hb' ht
  rw [target_mean] at hm'
  exact hm'.trans (add_le_add (cover_le ht hb') le_rfl)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepPositive
section SourceSweepDominate
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {b : α → ℝ} {c : ℝ} {f : ℕ → α → ℝ} {m : Τ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mean_linear (P : B.Physical D) (J : ℕ) (u v : Τ → ℝ) (C z : ℝ) (n : ℕ × ℕ) :
    mean P J (fun x => C * u x + z * v x) n = C * mean P J u n + z * mean P J v n := by
  simp only [mean,amount,mul_add,mul_left_comm (front P _ _) C,mul_left_comm (front P _ _) z,
    sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem large_linear (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α)
    (u v : ℕ → α → ℝ) (C z : ℝ) (n : ℕ) :
    largeSum P loc W (fun n i => C * u n i + z * v n i) n =
      C * largeSum P loc W u n + z * largeSum P loc W v n := by
  simp only [largeSum,mul_add,mul_left_comm (front P _ _) C,mul_left_comm (front P _ _) z,
    sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_linear (P : B.Physical D) (loc : α → Index) (V : Τ → Finset α)
    (u v : ℕ → α → ℝ) (C z : ℝ) (x : Τ) :
    localSum P loc V (fun n i => C * u n i + z * v n i) x =
      C * localSum P loc V u x + z * localSum P loc V v x := by
  simp only [localSum,mul_add,mul_left_comm (micro P _ _) C,mul_left_comm (micro P _ _) z,
    sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.dominate (h : Mass P J loc W V b c) (ha : Approx P J loc W V b f m)
    {C : ℝ} (hc : 0 < C) (hm : ∀ x, |m x| ≤ C)
    (hf : ∀ᶠ n in U, ∀ i ∈ W n, |f n i| ≤ C * b i)
    {z : ℝ} (hz : |z| = 1) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in nested,
      z * (κ P * mean P J m n - massAt P n.1 * largeSum P loc W f n.2) ≤
      C * (massAt P n.1 * largeSum P loc W (fun _ => b) n.2 -
        κ P * mean P J (fun _ => c) n) + ε := by
  let r := fun x => C*c + z*m x
  let g := fun n i => C*b i + z*f n i
  have hr (x : Τ) : r x ≤ |C*c|+C := by
    refine add_le_add (le_abs_self _) ((le_abs_self _).trans ?_)
    rw [abs_mul,hz,one_mul]
    exact hm x
  have hg : ∀ᶠ n in U, ∀ i ∈ W n, 0 ≤ g n i := by
    filter_upwards [hf] with n he
    intro i hi
    have hh := he i hi
    have ht : |z*f n i| ≤ C*b i := by rw [abs_mul,hz,one_mul]; exact hh
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp ht).1
  have hh : Tendsto (fun x => localSum P loc V g x - r x * ∫ z, kernel z)
      (typical J) (𝓝 0) := by
    have hu := ((h.small.sub_const (c * ∫ z, kernel z)).const_mul C).add (ha.small.const_mul z)
    rw [sub_self,mul_zero,mul_zero,zero_add] at hu
    refine hu.congr fun x => ?_
    unfold r g
    rw [local_linear P loc V (fun _ => b) f C z]
    ring
  filter_upwards [majorize (by positivity : 0 ≤ |C*c|+C) hr hg h.included hh he] with n hn
  unfold r g at hn
  rw [mean_linear P J (fun _ => c) m C z,large_linear P loc W (fun _ => b) f C z] at hn
  linarith only [hn]
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepDominate
section SourceSweepCompare
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {b : α → ℝ} {c : ℝ} {f : ℕ → α → ℝ} {m : Τ → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.balance (h : Mass P J loc W V b c) (hj : aperture P.A 4 ≤ J)
    (ha : Approx P J loc W V b f m) :
    Tendsto (fun n => κ P * mean P J m n - massAt P n.1 * largeSum P loc W f n.2)
      nested (𝓝 0) := by
  obtain ⟨C,hC,hm,hf⟩ := ha.bounded
  have hh := ((((mass_limit P).comp nested_local).mul (h.large.comp nested_global)).sub
    ((mean_const P hj c).const_mul (κ P))).const_mul C
  rw [sub_self,mul_zero] at hh
  refine to_zero 2 fun ε he => ?_
  filter_upwards [h.dominate ha hC hm hf (z := 1) (by norm_num) he,
    h.dominate ha hC hm hf (z := -1) (by norm_num) he,hh.eventually (gt_mem_nhds he)]
    with n hp hn hb
  simp only [Function.comp_apply] at hb
  change _ < ε at hb
  rw [abs_le]
  constructor <;> linarith only [hp,hn,hb]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.large_bound (h : Mass P J loc W V b c) (ha : Approx P J loc W V b f m) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in U, |largeSum P loc W f n| ≤ B := by
  obtain ⟨C,hC,_,hf⟩ := ha.bounded
  obtain ⟨M,hM,ht⟩ := h.bounded
  refine ⟨C*M,mul_pos hC hM,?_⟩
  filter_upwards [ht,hf,(eventually_gt_atTop 0).filter_mono U_le] with n hn hf hr
  rw [largeSum,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
    div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hn hC.le)
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul,front,abs_of_nonneg (cutoff_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le _)).trans (hf i hi)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.compare (h : Mass P J loc W V b c) (hj : aperture P.A 4 ≤ J)
    (ha : Approx P J loc W V b f m) :
    Tendsto (fun n => mean P J m n - largeSum P loc W f n.2) nested (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := h.large_bound ha
  have hh : Tendsto (fun n => (massAt P n.1 - κ P) * largeSum P loc W f n.2)
      nested (𝓝 0) := by
    refine to_zero C fun ε he => ?_
    filter_upwards [nested_global.eventually hb,
      Metric.tendsto_nhds.mp ((mass_limit P).comp nested_local) ε he] with n hn he'
    rw [abs_mul,mul_comm]
    rw [Real.dist_eq] at he'
    exact mul_le_mul hn he'.le (abs_nonneg _) hC.le
  have hu := ((h.balance hj ha).add hh).div_const (κ P)
  rw [zero_add,zero_div] at hu
  refine hu.congr fun n => ?_
  apply (div_eq_iff (κ_pos P).ne').mpr
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mean_zero (P : B.Physical D) (J : ℕ) (n : ℕ × ℕ) : mean P J 0 n = 0 := by
  simp [mean,amount]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.to_zero (h : Mass P J loc W V b c) (hj : aperture P.A 4 ≤ J)
    (ha : Approx P J loc W V b f 0) :
    Tendsto (largeSum P loc W f) U (𝓝 0) := by
  have ht := (h.compare hj ha).neg
  simp only [mean_zero,zero_sub,neg_neg,neg_zero] at ht
  exact tendsto_def.mpr fun s hs => (eventually_curry_iff.mp
    (show ∀ᶠ n in nested, largeSum P loc W f n.2 ∈ s from ht hs)).exists.choose_spec
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Mass.of_zero (h : Mass P J loc W V b c) (hj : aperture P.A 4 ≤ J)
    (ha : Approx P J loc W V b f m) (hf : Tendsto (largeSum P loc W f) U (𝓝 0)) :
    Tendsto (mean P J m) nested (𝓝 0) := by
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using
    (h.compare hj ha).add (hf.comp nested_global)
end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepCompare
section SourceSweepAvoid
open Filter Topology MeasureTheory Finset
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank.Sweep
open Arrays
open Rooted
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def nearly (J : ℕ) (u : ℕ → Index → Prop) := MostCenters J (fun _ => Set.univ) u
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearly_iff {J : ℕ} {u : ℕ → Index → Prop} :
    nearly J u ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U,
      (((box 0 (J*n)).filter fun q => ¬ u n q).card:ℝ) < ε*(n:ℝ)^2 := by
  simp only [nearly,MostCenters,Set.mem_univ,true_and]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearly_imp {J : ℕ} {u w : ℕ → Index → Prop} (hu : nearly J u)
    (h : ∀ᶠ n in U, ∀ q ∈ box 0 (J*n), u n q → w n q) : nearly J w := by
  refine nearly_iff.mpr fun ε he => ?_
  filter_upwards [nearly_iff.mp hu ε he,h] with n hn hw
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun q hq =>
    mt (hw _ hq)))) hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem nearly_typical {J : ℕ} {u : Τ → Prop} (h : ∀ t, nearly J (fun n q => u (t,n,q))) :
    ∀ᶠ x in typical J, u x :=
  eventually_typical.mpr fun e he => .of_forall fun t => nearly_iff.mp (h t) e he
variable {ι : Type*} {F : Filter ι} {L a δ : ℝ} {S : Patches L a δ}
    {B : Rooted S} {D : S.Data} {G : Schedule D.tests}
    {P : B.Physical D} {Y : ι → View} {d : ℕ} {v : B.Decoration d}
    {w : View} {J K : ℕ}
variable {ν η : ℕ → ℕ} {Q : ℕ → Live B D → Polynomial ℝ} {ε C : ℝ} {k : ℕ}
    {θ : Τ → Fin d → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def avoids (W : ℕ → Finset B.Node) (t n : ℕ) (q : Index) :=
  ∀ p : B.Node, p.val ∈ box q t → p ∉ W n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avoid_count (J : ℕ) (W : ℕ → Finset B.Node) (t n : ℕ) :
    ((box 0 (J*n)).filter fun q => ¬ avoids W t n q).card ≤ (W n).card * (2*t+1)^2 := by
  have hh : (box 0 (J*n)).filter (fun q => ¬ avoids W t n q) ⊆
      (W n).biUnion fun p => box p.val t := by
    intro q hq
    have hu := (mem_filter.mp hq).2
    unfold avoids at hu
    push Not at hu
    obtain ⟨p,hp,h⟩ := hu
    exact mem_biUnion.mpr ⟨p,h,mem_box_comm.mp hp⟩
  apply (card_le_card hh).trans
  exact card_biUnion_le.trans (by simp only [card_box,sum_const,smul_eq_mul,le_refl])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem avoids_nearly {W : ℕ → Finset B.Node}
    (h : Tendsto (fun n => ((W n).card:ℝ)/(n:ℝ)^2) U (𝓝 0)) (J t : ℕ) :
    nearly J (avoids W t) := by
  have hh := h.mul_const (((2*t+1)^2 : ℕ):ℝ)
  rw [zero_mul] at hh
  refine nearly_iff.mpr fun e he => ?_
  filter_upwards [hh.eventually (gt_mem_nhds he),(eventually_gt_atTop 0).filter_mono U_le]
    with n hn hr
  rw [div_mul_eq_mul_div,← Nat.cast_mul,div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)] at hn
  exact lt_of_le_of_lt (Nat.cast_le.mpr (avoid_count J W t n)) hn

end OrchardTriple.FiniteRank.Sweep
end
end SourceSweepAvoid
end
end
