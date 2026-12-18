import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part039

open MeasureTheory

namespace Port322
section Source529
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
section NumberField
variable {K : Type} [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rpow_add (w : Place K) (x y : K) {p : ℝ} (hp : 0 ≤ p) :
    (w.abv (x + y)) ^ p ≤ max (1 ^ p : ℝ) (w.abv ((2 : ℕ) : K) ^ p) *
      max (w.abv x ^ p) (w.abv y ^ p) := by
  rw [← Real.rpow_max zero_le_one (w.abv.nonneg _) hp,
    ← Real.rpow_max (w.abv.nonneg _) (w.abv.nonneg _) hp]
  have hm : 0 ≤ max (w.abv x) (w.abv y) := le_max_of_le_left (w.abv.nonneg _)
  rw [← Real.mul_rpow (le_max_of_le_left zero_le_one) hm]
  refine Real.rpow_le_rpow (w.abv.nonneg _) ?_ hp
  cases w with
  | inf v =>
    rw [show (Place.inf v).abv ((2 : ℕ) : K) = 2 by exact (v.map_natCast _).trans (by norm_num),
      max_eq_right (by norm_num), two_mul]
    exact ((Place.inf v).abv.add_le x y).trans (add_le_add (le_max_left ..) (le_max_right ..))
  | fin v => exact (v.isNonarchimedean _ _).trans (le_mul_of_one_le_left hm (le_max_left ..))
end NumberField
variable {ι F : Type} [Field F] {u : Ultrafilter ι} {N : ι → Type}
    [∀ i, Field (N i)] [∀ i, NumberField (N i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma makeAbs (φ : letI := @Ultrafield.instField.{0,0}; F →+* Ultrafield u N)
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) (v : (Spot u (fun i ↦ Place (N i)))) (l : F → ℝ)
    (h : ∀ {x X}, Ultrafield.mk X = φ x →
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x)))
    (hn : ∀ n : ℕ, l n = 0) :
    ∃ a : AbsoluteValue F ℝ, IsNonarchimedean a ∧
      (∀ x, Real.log (a x) = l x) ∧ ∀ n : ℕ, n ≠ 0 → a (n : F) = 1 := by
  classical
  let _field := @Ultrafield.instField.{0,0}
  let _char := @Ultrafield.ultrafieldCharZero.{0,0}
  let f x := if x = 0 then 0 else Real.exp (l x)
  have ht {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ z.2.abv (X z.1) ^ (s z)⁻¹) v.val (𝓝 (f x)) := by
    unfold f
    split
    next hx =>
      subst x
      rw [map_zero, Ultrafield.mk_eq_zero] at hX
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [v.tendsto_fst.eventually hX] with z hz
      rw [hz, map_zero, Real.zero_rpow (inv_ne_zero (hs z).ne')]
    next hx =>
      refine (h hX).rexp.congr' ?_
      have : Ultrafield.mk (u := u) X ≠ 0 := hX ▸ (map_ne_zero φ).mpr hx
      filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_ne_zero.mp this)] with z hz
      rw [Real.rpow_def_of_pos (z.2.abv.pos hz), div_eq_mul_inv]
  let := φ.charZero
  have nneg x : 0 ≤ f x := by unfold f; split <;> positivity
  have trivial (n : ℕ) (hne : n ≠ 0) : f (n : F) = 1 := by simp [f, hn, hne]
  have hrep x := ht (Ultrafield.mk_rep (φ x))
  have nonarch : IsNonarchimedean f := by
    intro x y
    have h2 := ht (show Ultrafield.mk ((2 : ℕ) : ∀ i, N i) = φ ((2 : ℕ) : F) by
      rw [map_natCast, map_natCast])
    rw [trivial 2 (by decide)] at h2
    have hr := ((tendsto_const_nhds (x := (1 : ℝ))).max h2).mul ((hrep x).max (hrep y))
    rw [max_self, one_mul] at hr
    refine le_of_tendsto_of_tendsto' (ht (X := (φ x).rep + (φ y).rep) (by simp [Ultrafield.mk_rep]))
      hr (fun z ↦ ?_)
    exact (rpow_add _ _ _ (inv_nonneg.mpr (hs z).le)).trans (by rw [Real.one_rpow]; rfl)
  refine ⟨⟨⟨f, ?_⟩, nneg, fun x ↦ by simp [f], fun _ _ ↦ nonarch.add_le nneg⟩,
    nonarch, ?_, trivial⟩
  · intro x y
    refine tendsto_nhds_unique (ht (X := (φ x).rep * (φ y).rep) (by simp [Ultrafield.mk_rep]))
      (((hrep x).mul (hrep y)).congr fun z ↦ ?_)
    rw [Pi.mul_apply, map_mul, Real.mul_rpow (z.2.abv.nonneg _) (z.2.abv.nonneg _)]
  · intro x
    change Real.log (f x) = _
    by_cases hx : x = 0
    · simpa [hx, f] using (hn 0).symm
    simp [f, hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma makeTau [MeasurableSpace (Spot u (fun i ↦ Place (N i)))] [BorelSpace (Spot u (fun i ↦ Place (N i)))]
    (s : ((Σ i, Place (N i))) → ℝ) (hs : ∀ z, 0 < s z) :
    ∃ τ : (Spot u (fun i ↦ Place (N i))) → ℝ, (∀ v, 0 ≤ τ v) ∧ Measurable τ ∧
      ∀ v : (Spot u (fun i ↦ Place (N i))),
        Tendsto (fun z ↦ step z.2 / s z) v.val (𝓝 (τ v)) ∨
        τ v = 0 ∧ Tendsto (fun z ↦ step z.2 / s z) v.val atTop := by
  let f z := ENNReal.ofReal (step z.2 / s z)
  let g (v : (Spot u (fun i ↦ Place (N i)))) := Ultrafilter.extend f v.val
  refine ⟨fun v ↦ (g v).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.measurable_toReal.comp ((continuous_ultrafilter_extend f).comp
      continuous_subtype_val).measurable, fun v ↦ ?_⟩
  have h : Tendsto f v.val (𝓝 (g v)) := ultrafilter_extend_eq_iff.mp rfl
  by_cases ht : g v = ⊤
  · simp only [ht] at h ⊢
    refine Or.inr ⟨rfl, tendsto_atTop.2 fun r ↦ ?_⟩
    filter_upwards [h.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := r)))] with z hz
    exact le_of_not_gt fun hr ↦ (ENNReal.ofReal_le_ofReal hr.le).not_gt hz
  · exact Or.inl (((ENNReal.tendsto_toReal ht).comp h).congr fun z ↦
      ENNReal.toReal_ofReal (div_nonneg (step_nonneg _) (hs z).le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem construct [Countable F] (h : ι → ℝ) (φ : letI := @Ultrafield.instField.{0,0}; F →+* Ultrafield u N)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i) :
    Nonempty (ArithmeticLimit u h N φ) := by
  let _field := @Ultrafield.instField.{0,0}
  let := borel (Spot u (fun i ↦ Place (N i)))
  have : BorelSpace (Spot u (fun i ↦ Place (N i))) := ⟨rfl⟩
  have : ∀ i, Nonempty (Place (N i)) := fun i ↦ ⟨.inf (Classical.arbitrary _)⟩
  let c : F ⊕ ℕ → ((Σ i, Place (N i))) → ℝ := Sum.elim
    (fun x z ↦ Real.log (z.2.abv ((φ x).rep z.1)))
    (fun n z ↦ h z.1 * Real.log (z.2.abv (n : N z.1)))
  have fin : ∀ j i, Function.HasFiniteSupport (fun w ↦ c j ⟨i, w⟩) := by
    rintro (x|n) i
    · exact Place.hasFiniteSupport_log ((φ x).rep i)
    · exact (Place.hasFiniteSupport_log (n : N i)).subset (Function.support_mul_subset_right ..)
  obtain ⟨ρ, s, μ, -, nρ, -, hs, ctrl, integral⟩ :=
    exists_scaled_measure h hl (fun z : ((Σ i, Place (N i))) ↦ z.2.weight) (fun _ ↦ Place.weight_pos _) c fin (by
      rintro (x|n)
      · obtain ⟨C, hC⟩ := bd x
        refine ⟨2*C, ?_⟩
        filter_upwards [hC] with i hi
        simp only [c, Sum.elim_inl, mul_assoc]
        rw [abs_log_sum ((φ x).rep i)]
        exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · refine ⟨2 * height (n : ℚ), ?_⟩
        filter_upwards [hl.eventually (eventually_ge_atTop 0)] with i hi
        simp only [c, Sum.elim_inr, abs_mul, abs_of_nonneg hi,
          mul_left_comm _ (h i), ← mul_finsum]
        rw [abs_log_sum (n : N i), ← height_map (algebraMap ℚ (N i)) (n : ℚ),
          map_natCast, mul_comm])
  choose l hint hlog hglob using fun x ↦ integral _ (ctrl (.inl x))
  have hlog' (v : (Spot u (fun i ↦ Place (N i)))) {x X} (hX : Ultrafield.mk X = φ x) :
      Tendsto (fun z ↦ Real.log (z.2.abv (X z.1)) / s z) v.val (𝓝 (l x v)) := by
    refine (hlog x v).congr' ?_
    filter_upwards [v.tendsto_fst.eventually (Ultrafield.mk_eq_iff.mp hX)] with z hz
    rw [hz]
    rfl
  have hn (v : (Spot u (fun i ↦ Place (N i)))) (n : ℕ) : l n v = 0 := by
    obtain ⟨_, -, ht, -⟩ := integral _ (ctrl (.inr n))
    refine tendsto_nhds_unique (hlog' v (X := (n : ∀ i, N i)) (by simp))
      (((ht v).div_atTop (hl.comp v.tendsto_fst)).congr' ?_)
    filter_upwards [(hl.comp v.tendsto_fst).eventually (eventually_gt_atTop 0)] with z hz
    simp only [Function.comp_apply, c, Sum.elim_inr, Pi.natCast_apply] at hz ⊢
    rw [div_right_comm, mul_div_cancel_left₀ _ hz.ne']
  choose a hna ha hat using fun v ↦ makeAbs φ s hs v (fun x ↦ l x v) (hlog' v) (hn v)
  obtain ⟨τ, hτ, hm, ht⟩ := makeTau (u := u) s hs
  have hint' x : Integrable (fun v ↦ Real.log (a v x)) μ := by simpa only [ha] using hint x
  have prod x : ∫ v, Real.log (a v x) ∂μ = 0 := by
    simp only [ha]
    exact tendsto_nhds_unique (hglob x) (by
      refine tendsto_const_nhds.congr fun i ↦ ?_
      simp only [c, Sum.elim_inl]
      rw [Place.product_formula ((φ x).rep i), zero_div])
  refine ⟨⟨(Spot u (fun i ↦ Place (N i))), ⟨μ, a, hna, hint', prod, .inl inferInstance⟩, Subtype.val,
    fun v ↦ v.tendsto_fst, s, hs, τ, hτ, hm, ht, ρ, nρ, ?_, ?_, hat, fun hc ↦ integral _ hc⟩⟩
  · intro x X hX
    obtain ⟨C, nC, hC⟩ := ctrl (.inl x)
    refine ⟨C, nC, ?_⟩
    filter_upwards [Ultrafield.mk_eq_iff.mp hX, hC] with i hi hi' w
    simpa only [hi, c, Sum.elim_inl] using hi' w
  · intro v x X hX
    change Tendsto _ _ (𝓝 (Real.log (a v x)))
    rw [ha]
    exact hlog' v hX
end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end Source529
section Source530
noncomputable section
open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry
namespace ArithmeticLimit
open Boundary
variable {ι F K : Type} [Field F] [Field K] {u : Ultrafilter ι} {h : ι → ℝ}
    {N : ι → Type} [∀ i, Field (N i)] [∀ i, NumberField (N i)]
    {φ : letI := @Ultrafield.instField.{0,0}; F →+* Ultrafield u N}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma weighted_rat [NumberField K] (f : Place ℚ → ℝ) :
    (∑ᶠ w : Place K, w.weight * f (w.comap (algebraMap ℚ K))) = ∑ᶠ w, f w := by
  by_cases hf : Function.HasFiniteSupport f
  · simpa only [Place.rat_weight, one_mul] using Place.weighted_comap (algebraMap ℚ K) hf
  rw [finsum_of_infinite_support hf]
  refine finsum_of_infinite_support fun hg ↦ hf
    ((hg.image (Place.comap (algebraMap ℚ K))).subset ?_)
  intro v hv
  obtain ⟨w, rfl⟩ := Place.comap_surjective (algebraMap ℚ K) v
  exact ⟨w, mul_ne_zero w.weight_pos.ne' hv, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def under (z : ((Σ i, Place (N i)))) : Place ℚ := z.2.comap (algebraMap ℚ _)
variable (L : ArithmeticLimit u h N φ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma max_transfer (hl : Tendsto h u atTop)
    {A : Type} [Fintype A] [Nonempty A]
    (c : ι → Place ℚ → A → ℝ) (g : L.V → A → ℝ)
    (glob : ∀ ε, 0 < ε → ∀ᶠ i in u, ∀ sel : Place ℚ → A, ∑ᶠ w, c i w (sel w) ≤ ε * h i)
    (ctrl : ∀ a, Controlled u L.ρ (fun z ↦ c z.1 (under z) a))
    (hlim : ∀ v a, Tendsto (fun z ↦ c z.1 (under z) a / L.scl z)
      (L.spot v) (𝓝 (g v a))) :
    letI := L.meas
    ∫ v, (⨆ a, g v a) ∂L.G.μ ≤ 0 := by
  let _meas := L.meas
  have ht v : Tendsto (fun z ↦ (⨆ a, c z.1 (under z) a) / L.scl z)
      (L.spot v) (𝓝 (⨆ a, g v a)) := by
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := g v)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [← ha] at hr
      exact ((hlim v a).eventually (lt_mem_nhds hr)).mono fun z hz ↦
        hz.trans_le (div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range _).bddAbove _) (L.scl_pos _).le)
    · filter_upwards [eventually_all.mpr fun a ↦ (hlim v a).eventually
        (gt_mem_nhds ((le_ciSup (Set.finite_range _).bddAbove a).trans_lt hr))] with z hz
      obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := c z.1 (under z))
      rw [← hb]
      exact hz b
  refine le_of_forall_gt_imp_ge_of_dense fun ε he ↦ le_of_tendsto
    (L.total_limit (Controlled.iSup ctrl) ht).2 ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0), glob ε he] with i hi hi'
  simp only [under]
  rw [div_le_iff₀ hi, weighted_rat (fun w ↦ ⨆ a, c i w a)]
  choose sel hs using fun w ↦ exists_eq_ciSup_of_finite (f := c i w)
  exact (finsum_congr (fun w ↦ (hs w).symm)).trans_le (hi' sel)
section Charge
variable {I : Type} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma under_abv (z : ((Σ i, Place (N i)))) (x : ℚ) :
    (under z).abv x = z.2.abv (x : N z.1) :=
  Place.abv_comap ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_under (z : ((Σ i, Place (N i)))) (y : I → ℚ) :
    charge (under z) y =
      if ∀ j, z.2.abv (y j : N z.1) = 1 then 0 else step z.2 := by
  have eq (w : Place ℚ) : charge w y = if ∀ j, w.abv (y j) = 1 then 0 else step w := by
    cases w with
    | inf _ => exact (ite_self 0).symm
    | fin _ => simp [charge, step, Place.abv_fin, Place.base_fin]; congr
  simp only [eq, under_abv]
  rw [under, step_comap]
variable {y : I → F} {Y : I → ι → ℚ}
    (hY : ∀ j, Ultrafield.mk (fun i ↦ (Y j i : N i)) = φ (y j))
    (hy : ∀ j, y j ≠ 0)
include hY hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_ctrl :
    Controlled u L.ρ (fun z ↦ charge (under z) (fun j ↦ Y j z.1)) := by
  let _field := @Ultrafield.instField.{0,0}
  apply Controlled.cases (fun j ↦ L.ctrl (hY j))
  have : ∀ᶠ i in u, ∀ j, (Y j i : N i) ≠ 0 := eventually_all.mpr fun j ↦
    Ultrafield.mk_ne_zero.mp ((hY j) ▸ (map_ne_zero φ).mpr (hy j))
  filter_upwards [this] with i hi w
  rw [charge_under]
  split
  · exact Or.inl rfl
  next hn =>
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [abs_of_nonneg (step_nonneg _)]
    exact Or.inr ⟨j, (ticks_ratCast _ _).le_abs_log (w.abv.pos (hi j)) hj⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_lim (v : L.V) :
    letI := L.meas
    Tendsto (fun z ↦ charge (under z) (fun j ↦ Y j z.1) / L.scl z) (L.spot v)
      (𝓝 (if ∀ j, L.G.abs v (y j) = 1 then 0 else L.τ v)) := by
  let _meas := L.meas
  simp only [charge_under]
  have htick j : ∀ᶠ z : ((Σ i, Place (N i))) in L.spot v,
      Ticks (step z.2) (z.2.abv (Y j z.1 : N z.1)) :=
    Eventually.of_forall fun _ ↦ ticks_ratCast _ _
  rcases L.τ_lim v with ht|⟨hz, ht⟩
  · rcases (L.τ_nonneg v).eq_or_lt with hz|hp
    · rw [← hz] at ht ⊢
      rw [ite_self]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun z ↦ ?_) (fun z ↦ ?_)
      · refine div_nonneg ?_ (L.scl_pos _).le
        split
        · exact le_rfl
        · exact step_nonneg _
      · refine div_le_div_of_nonneg_right ?_ (L.scl_pos _).le
        split
        · exact step_nonneg _
        · exact le_rfl
    · have he := eventually_all.mpr fun j ↦ L.eventual_unit_iff v (hY j) ht hp (htick j)
      by_cases hall : ∀ j, L.G.abs v (y j) = 1
      · rw [ite_eq_left hall]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_left (fun j ↦ (hz j).mpr (hall j)), zero_div]
      · rw [ite_eq_right hall]
        refine ht.congr' ?_
        filter_upwards [he] with z hz
        rw [ite_eq_right (fun h ↦ hall (fun j ↦ (hz j).mp (h j)))]
  · rw [hz, ite_self]
    have he := eventually_all.mpr fun j ↦ L.eventual_unit_of_lt v (hY j) (hy j)
      (lt_add_one _) (ht.eventually (eventually_ge_atTop _)) (htick j)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with z hz
    rw [ite_eq_left hz, zero_div]
end Charge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_germ_hom (σ : K →+* F) (ev : K → ι → ℚ)
    (he : ∀ x, Ultrafield.mk (fun i ↦ (ev x i : N i)) = φ (σ x)) :
    ∃ ψ : K →+* Germ (u : Filter ι) ℚ, ∀ x, ψ x = (ev x : Germ (u : Filter ι) ℚ) := by
  let _field := @Ultrafield.instField.{0,0}
  let f := Ultrafield.map (u := u) (fun i ↦ algebraMap ℚ (N i))
  let g (x : K) := Ultrafield.mk (u := u) (ev x)
  have hg x : f (g x) = φ (σ x) := (Ultrafield.map_mk ..).trans (he x)
  let r : K →+* Ultrafield u (fun _ ↦ ℚ) :=
    { toFun := g
      map_zero' := f.injective (by simp [hg])
      map_one' := f.injective (by simp [hg])
      map_add' := fun _ _ ↦ f.injective (by simp [hg])
      map_mul' := fun _ _ ↦ f.injective (by simp [hg]) }
  exact ⟨(Ultrafield.germEquiv u ℚ).toRingHom.comp r, fun x ↦ Ultrafield.germEquiv_mk ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma steps (σ : K →+* F) (hσ : RationalImage u φ σ) :
    letI := L.meas
    (restrict L.G σ).Steps L.τ := by
  let _meas := L.meas
  refine ⟨L.τ_meas.aemeasurable, Eventually.of_forall L.τ_nonneg,
    Eventually.of_forall fun v x ↦ ?_⟩
  change Real.log (L.G.abs v (σ x)) ≤ 0 ∨ L.τ v ≤ Real.log (L.G.abs v (σ x))
  rcases le_or_gt (Real.log (L.G.abs v (σ x))) 0 with hn|hp
  · exact Or.inl hn
  · right
    rw [← abs_of_pos hp]
    have h := (Real.log_pos_iff ((L.G.abs v).nonneg _)).mp hp
    exact (L.ticks_rational hσ v x).le_abs_log (one_pos.trans h) h.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma logJac [CharZero K] (r : RationalLogJacobianBound)
    (hl : Tendsto h u atTop)
    (bd : ∀ x, ∃ C : ℝ, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * h i)
    (σ : K →+* F) (hσ : RationalImage u φ σ) :
    letI := L.meas
    (restrict L.G σ).LogJac ℚ L.τ := by
  let _meas := L.meas
  intro E I _ _ x hx hx' b A _ _ y hy hj
  let j a := b.det (fun k ↦ dlog ℚ (y a k))
  let s := σ.comp E.val.toRingHom
  have hs : RationalImage u φ s := fun e ↦ hσ (e : K)
  choose ev he using hs
  obtain ⟨ψ, hψ⟩ := exists_germ_hom s ev he
  have bd' (e : E) : ∃ C : ℝ, ∀ᶠ i in u, height (ev e i) ≤ C * h i := by
    obtain ⟨C, hC⟩ := bd (s e)
    refine ⟨C, ?_⟩
    filter_upwards [hC, Ultrafield.mk_eq_iff.mp (he e)] with i hi hi'
    rw [← height_map (algebraMap ℚ (N i))]
    rwa [← hi'] at hi
  let c i (w : Place ℚ) a := Real.log (w.abv (ev (j a) i)) -
    charge w (fun k ↦ ev (y a k) i)
  let g v a := Real.log (L.G.abs v (s (j a))) -
    if (∀ k, L.G.abs v (s (y a k)) = 1) then 0 else L.τ v
  have hy' a k : s (y a k) ≠ 0 := (map_ne_zero s).mpr (hy a k)
  refine L.max_transfer hl c g
    (r ι u h hl E ψ ev hψ bd' I x hx hx' b A y j (fun _ ↦ rfl) hj) ?_ ?_
  · intro a
    simp only [c, under_abv]
    exact (L.ctrl (he (j a))).sub (L.charge_ctrl (fun k ↦ he (y a k)) (hy' a))
  · intro v a
    simp only [c, under_abv, sub_div]
    exact (L.val_lim v (he (j a))).sub (L.charge_lim (fun k ↦ he (y a k)) (hy' a) v)
end ArithmeticLimit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithLimitTheorem (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨L⟩ := ArithmeticLimit.construct h φ hl bd
  exact ⟨L, fun σ hσ ↦ ⟨L.steps σ hσ, L.logJac r hl bd σ hσ⟩⟩
end OAI.NumberTheory.Vojta.Geometry
end
end Source530
end Port322
namespace Port322
section Source252
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {S S' S'' I X Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0
variable {r s t : Raw S}
namespace Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonemptyData (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩
end Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Obj (S : Type) := Quotient (Raw.isoSetoid S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Raw.prod (r s : Raw S) : Raw S :=
  let _lcr := @Raw.finite
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Obj.oneData : One (Obj S) := ⟨(Raw.one S).obj⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Obj.mulData : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Raw.one_obj : letI := @Obj.oneData; (Raw.one S).obj = 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Raw.prod_obj (r s : Raw S) : letI := @Obj.mulData; (r.prod s).obj = r.obj * s.obj := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Obj.monoidData : CommMonoid (Obj S) :=
  let _lca := @Obj.oneData
  let _lcb := @Obj.mulData
  {
    one_mul x := by
      obtain ⟨r, rfl⟩ := x.exists_rep
      rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
      exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
    mul_one x := by
      obtain ⟨r, rfl⟩ := x.exists_rep
      rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
      exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
    mul_comm x y := by
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨s, rfl⟩ := y.exists_rep
      rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
      exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
        fun x => mul_comm (r.val x.1) (s.val x.2)⟩
    mul_assoc x y z := by
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨s, rfl⟩ := y.exists_rep
      obtain ⟨t, rfl⟩ := z.exists_rep
      simp only [← Raw.prod_obj, Raw.obj_eq]
      exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
        fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩ }
namespace Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  let _lcr := @Raw.finite
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pi_obj [Fintype I] (R : I → Raw S) :
    letI := @Obj.monoidData; (pi R).obj = ∏ i, (R i).obj := by
  let _lco := @Obj.monoidData
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma power_obj (r : Raw S) (n : ℕ) : letI := @Obj.monoidData; (r.power n).obj = r.obj ^ n := by
  let _lco := @Obj.monoidData
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  let _lcr := @Raw.finite
  .of (r.lay.map f) r.val r.ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  let _lcr := @Raw.finite
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext
  intro s x y
  simp [Layout.rel_map, Layout.rel_subsingle]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  let _lcr := @Raw.finite
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_id (r : Raw S) : r.map id = r :=
  let _lcr := @Raw.finite
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Obj.map (f : S → S') : letI := @Obj.monoidData; Obj S →* Obj S' :=
  let _lco := @Obj.monoidData
  {
    toFun := Quotient.lift (fun r => (r.map f).obj)
      (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
    map_one' := congrArg Raw.obj (Raw.map_one f)
    map_mul' x y := by
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨s, rfl⟩ := y.exists_rep
      exact congrArg Raw.obj (Raw.map_prod f r s) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def B (k : ℕ) : ℝ := 2 ^ k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_zero : B 0 = 1 := pow_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖
variable {k l : ℕ}
namespace Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  let _lcr := @Raw.finite
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp [B_zero]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))
end Raw
variable {x y : Obj S}
namespace Obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded_one : letI := @Obj.monoidData; (1 : Obj S).Bounded 0 :=
  let _lco := @Obj.monoidData
  Raw.bounded_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : letI := @Obj.monoidData; (x * y).Bounded (k + l) := by
  let _lco := @Obj.monoidData
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : letI := @Obj.monoidData; (x ^ n).Bounded (k * n) := by
  let _lco := @Obj.monoidData
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    letI := @Obj.monoidData; (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  let _lco := @Obj.monoidData
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f
end Obj
inductive Mode
  | strict
  | mod
variable {m : Mode}
namespace Obj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma allowed_one : letI := @Obj.monoidData; (1 : Obj S).Allowed m := by
  let _lco := @Obj.monoidData
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : letI := @Obj.monoidData; (x * y).Allowed m := by
  let _lco := @Obj.monoidData
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : letI := @Obj.monoidData; (x ^ n).Allowed m := by
  let _lco := @Obj.monoidData
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : letI := @Obj.monoidData; (∏ i ∈ s, a i).Allowed m := by
  let _lco := @Obj.monoidData
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h
end Obj
open Classical
namespace Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)
variable (a b : S) [Finite X] [Nonempty X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire, Layout.map_prod, Layout.map_atom]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma edge_equiv [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    (edge a b X).obj = (edge a b Y).obj := by
  refine obj_eq.mpr ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩
  intro p
  change wire X ℂ p = wire Y ℂ (e p.1, e p.2)
  simp [wire]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma edge_pow (n : ℕ) :
    letI := @Obj.monoidData; (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  let _lco := @Obj.monoidData
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma star_obj : letI := @Obj.monoidData; (star a X).obj = ∏ b, (edge a b X).obj :=
  let _lco := @Obj.monoidData
  pi_obj _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma star_allowed : (star a X).obj.Allowed m := by
  let _lco := @Obj.monoidData
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma star_pow (n : ℕ) :
    letI := @Obj.monoidData; (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  let _lco := @Obj.monoidData
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]
end Raw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
namespace Realizes
variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let _lcr := @Raw.finite
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : letI := @Obj.monoidData; r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  let _lco := @Obj.monoidData
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let _lcr := @Raw.finite
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  let _lco := @Obj.monoidData
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp [Raw.power_obj])
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [Raw.power_obj, Raw.prod_obj, pow_succ])) (by simp [Raw.power_obj, Raw.prod_obj, pow_succ])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  let _lcr := @Raw.finite
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let _lcr := @Raw.finite
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, Layout.coord_eq_iff, eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let _lcr := @Raw.finite
  let _lcn := @Raw.nonemptyData
  let _lco := @Obj.monoidData
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp [Raw.prod_obj, Raw.one_obj])).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl
end Realizes
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end Source252
section Source253
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Dyadic (k : ℕ) (z : ℂ) : Prop :=
  ∃ a : GaussianInt, 2 ^ k * z = (GaussianInt.toComplex) a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * (GaussianInt.toComplex) a‖ ≤ (B p)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]
section Close
variable {x y z : ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]
end Close
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [B_zero] using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := (GaussianInt.toComplex) a / 2 ^ p
  have e : 2 ^ p * w = (GaussianInt.toComplex) a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - (GaussianInt.toComplex) a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)
section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def roundCost (S : Type) := 3 + 3 * Nat.card S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩
end Round
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)
variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩
namespace Sim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : letI := @Obj.monoidData; ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  let _lco := @Obj.monoidData
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let _lcr := @Raw.finite
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def inner (S : Type) := 2 + roundCost S * Nat.card S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expand (hr : r.Bounded k) (ha : letI := @Obj.monoidData; 1 ∈ A) : Sim m A p k k r.lay r.val := by
  let _lcr := @Raw.finite
  let _lco := @Obj.monoidData
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _
end Sim
open scoped Pointwise
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val
namespace Play
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : letI := @Obj.monoidData; ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  let _lco := @Obj.monoidData
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    letI := @Obj.monoidData; Play m p h k (A * C) (D * C) := by
  let _lco := @Obj.monoidData
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩
end Play
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)
variable {a b c : ℕ → Set (Obj S)}
namespace Run
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    letI := @Obj.monoidData; Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let _lco := @Obj.monoidData
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : letI := @Obj.monoidData; ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  let _lco := @Obj.monoidData
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    letI := @Obj.monoidData; Run m p d a (fun _ => 1) := by
  let _lco := @Obj.monoidData
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  let _lcr := @Raw.finite
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))
end Run
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tendsto_divide (hk : 0 < k) : Tendsto (fun n => n / k) atTop atTop :=
  (map_div_atTop_eq_nat k hk).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    letI := @Obj.monoidData; ExpBound (fun n => a n * b n) := by
  let _lco := @Obj.monoidData
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma expBound_ray (x : Obj S) : letI := @Obj.monoidData; ExpBound (fun n => {x ^ n}) := by
  let _lco := @Obj.monoidData
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    letI := @Obj.monoidData; Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  let _lco := @Obj.monoidData
  let _lcr := @Raw.finite
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    letI := @Obj.monoidData; ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  let _lco := @Obj.monoidData
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end Source253
section Source254
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open scoped Pointwise
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN
variable {S S' S'' : Type} {m : Mode}
namespace Traj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ext {x y : Traj S m} (h : x.atN = y.atN) : x = y := by
  rcases x with ⟨a, _, _, _⟩
  rcases y with ⟨b, _, _, _⟩
  change a = b at h
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev orderData : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev supData : SemilatticeSup (Traj S m) :=
  let _lcp := @Traj.orderData
  {
    sup x y := {
      atN n := x.atN n ∪ y.atN n
      nonempty n := (x.nonempty n).mono Set.subset_union_left
      allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
      bound := x.bound.union y.bound
    }
    le_sup_left _ _ _ := Set.subset_union_left
    le_sup_right _ _ _ := Set.subset_union_right
    sup_le _ _ _ h g n := Set.union_subset (h n) (g n) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev oneData : One (Traj S m) :=
  let _lco := @Obj.monoidData
  ⟨konst 1 Obj.allowed_one⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev mulData : Mul (Traj S m) :=
  let _lco := @Obj.monoidData
  {
    mul x y := {
      atN n := x.atN n * y.atN n
      nonempty n := (x.nonempty n).mul (y.nonempty n)
      allowed n := by
        rintro _ h
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
        exact (x.allowed n a ha).mul (y.allowed n b hb)
      bound := x.bound.mul y.bound
    } }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev monoidData : CommMonoid (Traj S m) :=
  let _lco := @Obj.monoidData
  let _lcu := @Traj.oneData
  let _lcv := @Traj.mulData
  {
    one_mul x := extn fun n => one_mul (x.atN n)
    mul_one x := extn fun n => mul_one (x.atN n)
    mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
    mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distribData : letI := @Traj.monoidData; letI := @Traj.supData; SupDistrib (Traj S m) :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  {
    sup_mul _ _ _ := extn fun _ => Set.union_mul }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eval (n : ℕ) : letI := @Obj.monoidData; letI := @Traj.monoidData; Traj S m →* Set (Obj S) :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  {
    toFun x := x.atN n
    map_mul' _ _ := rfl
    map_one' := rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_atN (n : ℕ) : letI := @Obj.monoidData; letI := @Traj.monoidData; (1 : Traj S m).atN n = 1 :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_atN (x y : Traj S m) (n) :
    letI := @Obj.monoidData; letI := @Traj.monoidData; (x * y).atN n = x.atN n * y.atN n :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_atN (x : Traj S m) (k n : ℕ) :
    letI := @Obj.monoidData; letI := @Traj.monoidData; (x ^ k).atN n = x.atN n ^ k :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  map_pow (eval n) x k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sup_atN (x y : Traj S m) (n) :
    letI := @Traj.supData; (x ⊔ y).atN n = x.atN n ∪ y.atN n :=
  let _lcs := @Traj.supData
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_iff {x y : Traj S m} : letI := @Traj.supData; x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n :=
  let _lcs := @Traj.supData
  Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def map (f : S → S') : letI := @Traj.monoidData; Traj S m →* Traj S' m :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  {
    toFun x := {
      atN n := Obj.map f '' x.atN n
      nonempty n := (x.nonempty n).image _
      allowed := by
        rintro n _ ⟨a, ha, rfl⟩
        exact (x.allowed _ a ha).map _
      bound := x.bound.map _
    }
    map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
    map_mul' _ _ := extn fun _ => Set.image_mul _ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_sup (f : S → S') (x y : Traj S m) : letI := @Traj.supData; map f (x ⊔ y) = map f x ⊔ map f y :=
  let _lcs := @Traj.supData
  extn fun _ => Set.image_union ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sample {k : ℕ} (hk : 0 < k) : letI := @Traj.monoidData; Traj S m →* Traj S m :=
  let _lct := @Traj.monoidData
  {
    toFun x := {
      atN n := x.atN (n / k)
      nonempty _ := x.nonempty _
      allowed _ := x.allowed _
      bound := x.bound.sample hk
    }
    map_one' := rfl
    map_mul' _ _ := rfl }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lift : letI := @Traj.monoidData; Traj S .mod →* Traj S .strict :=
  let _lct := @Traj.monoidData
  {
    toFun x := {
      atN := x.atN
      nonempty := x.nonempty
      allowed := fun _ _ _ => Obj.allowed_strict _
      bound := x.bound
    }
    map_one' := rfl
    map_mul' _ _ := rfl }
end Traj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN
variable {x y z : Traj S m}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.of_le (h : letI := @Traj.supData; x ≤ y) : Tx x y :=
  let _lcs := @Traj.supData
  fun _ _ _ => Run.of_subset h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.of_dvd (h : letI := @Obj.monoidData; ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  let _lco := @Obj.monoidData
  fun _ _ _ => Run.of_dvd x.bound y.bound h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.refl (x : Traj S m) : Tx x x :=
  let _lcs := @Traj.supData
  .of_le le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tx_compatible [Fintype S] [Nonempty S] : letI := @Traj.monoidData; letI := @Traj.supData; Compatible (Tx (S := S) (m := m)) :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  {
    of_le := Tx.of_le
    trans := Tx.trans
    mul_right z h p d hd := (h p d hd).mul _ z.allowed
    sup_le h g p d hd := (h p d hd).union (g p d hd)
    one_le x := by
      refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
      obtain ⟨b, hb⟩ := x.nonempty n
      exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩ }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.sample (h : Tx x y) {k : ℕ} (hk : 0 < k) :
    Tx (Traj.sample hk x) (Traj.sample hk y) :=
  fun _ d hd => (h _ d hd).sample hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.konst (a : Obj S) (ha : a.Allowed m) : letI := @Traj.monoidData; Tx (Traj.konst a ha) 1 := by
  let _lct := @Traj.monoidData
  intro p d hd
  obtain ⟨k, hk⟩ := a.exists_bounded
  exact Run.expand ((tendsto_divide hd).eventually (eventually_ge_atTop k) |>.mono (by
    intro n hn b hb
    rw [show b = a from hb]
    exact hk.mono hn))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.drop [Fintype S] [Nonempty S]
    (h : letI := @Traj.monoidData; ∀ d : ℕ, 0 < d → ∃ z : Traj S m, Tx x (y * z) ∧
      ∀ᶠ n in atTop, ∀ a ∈ z.atN n, a.Bounded (n / d)) : Tx x y := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  intro p d hd
  have hd' : 0 < d * 2 := by omega
  obtain ⟨z, htx, hb⟩ := h _ hd'
  rw [mul_comm] at htx
  refine (htx (p + 1) _ hd').compose (z * y).bound (fun q => ?_)
  simpa only [one_mul] using! (Run.expand (p := q) hb).mul _ y.allowed
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ray (m : Mode) (a : Obj S) : Traj S m :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1
variable {a b : Obj S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ray_atN (ha : a.Allowed m) (n) : letI := @Obj.monoidData; (ray m a).atN n = {a ^ n} := by
  let _lco := @Obj.monoidData
  rw [ray, dite_eq_left ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ray_one : letI := @Obj.monoidData; letI := @Traj.monoidData; ray m (1 : Obj S) = 1 :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    letI := @Obj.monoidData; letI := @Traj.monoidData; ray m (a * b) = ray m a * ray m b :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    letI := @Obj.monoidData; letI := @Traj.monoidData; ray m (a ^ k) = ray m a ^ k :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    letI := @Obj.monoidData; letI := @Traj.monoidData; ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma star_unit [Fintype S] (s : S) :
    letI := @Traj.monoidData; letI := @Traj.supData; IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d
section Finite
variable [Fintype S] [Nonempty S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : letI := @Traj.monoidData; Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : letI := @Traj.monoidData; Tx (Traj.sample hk (x ^ k)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Stable.compare (hx : Stable x) (hy : Stable y)
    (hv : letI := @Traj.monoidData; letI := @Traj.supData; ∀ v, IsPrice Tx v → v x ≤ v y) : Tx x y := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lcd := @Traj.distribData
  let s := Classical.arbitrary S
  let a := (Raw.star s (Fin 2)).obj
  have ha : a.Allowed m := Raw.star_allowed _
  obtain ⟨k, hk⟩ := a.exists_bounded
  refine Tx.drop (fun d hd => ?_)
  let M := k * d + 1
  obtain ⟨j, hj, hr⟩ := tx_compatible.iterates (star_unit s) hv M
  have hpos : 0 < M * j := Nat.mul_pos (Nat.succ_pos _) hj
  have hs := hr.sample hpos
  rw [map_mul] at hs
  refine ⟨Traj.sample hpos (ray m a ^ j),
    (hx.entry hpos).trans (hs.trans (tx_compatible.mul_right _ (hy.exit hpos))),
    Eventually.of_forall (fun n => ?_)⟩
  rw [← ray_pow ha, Traj.sample_atN, ray_atN (ha.pow j)]
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  refine ((hk.pow j).pow _).mono ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rw [mul_right_comm, mul_right_comm k j d]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
    (Nat.mul_div_le n (M * j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) :
    letI := @Traj.monoidData; letI := @Traj.supData; ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lcd := @Traj.distribData
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s
end Finite
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n
variable {f : S → S'} {u w : Traj S' m}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : letI := @Traj.supData; Moves f (u ⊔ w) (x ⊔ y) := by
  let _lcs := @Traj.supData
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    letI := @Traj.monoidData; letI := @Traj.supData; ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  let _lcd := @Traj.distribData
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) (f : S → S') :
    letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx (fun x => v (Traj.map f x)) :=
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  {
    mono h := hv.mono (h.map f)
    mul x y := by rw [map_mul, hv.mul]
    sup x y := by rw [Traj.map_sup, hv.sup] }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i
namespace Basket
variable {I : Type} [Fintype I] (b : Basket S m I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pack (p : I → ℕ) : Obj S :=
  let _lco := @Obj.monoidData
  ∏ i, b.letter i ^ p i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pack_zero : letI := @Obj.monoidData; b.pack 0 = 1 :=
  let _lco := @Obj.monoidData
  by simp [pack]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_zero : b.cost 0 = 0 := by simp [cost]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pack_add (p q) : letI := @Obj.monoidData; b.pack (p + q) = b.pack p * b.pack q := by
  let _lco := @Obj.monoidData
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pack_scale (p : I → ℕ) (k : ℕ) :
    letI := @Obj.monoidData; b.pack (fun i => p i * k) = b.pack p ^ k := by
  let _lco := @Obj.monoidData
  simp only [pack, pow_mul, Finset.prod_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pack_allowed (p) : (b.pack p).Allowed m :=
  let _lco := @Obj.monoidData
  Obj.allowed_prod _ fun i => (b.allowed i).pow _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pack_dvd {p q} (h : p ≤ q) : letI := @Obj.monoidData; b.pack p ∣ b.pack q :=
  let _lco := @Obj.monoidData
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    letI := @Obj.monoidData; b.letter i ^ k ∈ b.menu c := by
  let _lco := @Obj.monoidData
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_mem {c : ℝ} (hc : 0 ≤ c) : letI := @Obj.monoidData; 1 ∈ b.menu c :=
  let _lco := @Obj.monoidData
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    letI := @Obj.monoidData; x * y ∈ b.menu (c + d) := by
  let _lco := @Obj.monoidData
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma menu_pow (c : ℝ) (k : ℕ) : letI := @Obj.monoidData; b.menu c ^ k ⊆ b.menu (k * c) := by
  let _lco := @Obj.monoidData
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    letI := @Obj.monoidData; (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  let _lco := @Obj.monoidData
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def traj : Traj S m :=
  let _lco := @Obj.monoidData
  {
    atN n := b.menu n
    nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
    allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
    bound := by
      obtain ⟨C, hC⟩ := b.counts_bounded
      choose k hk using fun i => (b.letter i).exists_bounded
      refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
      rintro n _ ⟨p, hp, rfl⟩
      rw [Finset.sum_mul]
      exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (hC n p hp i)) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma traj_asStrict (b : Basket S .mod I) : b.asStrict.traj = Traj.lift b.traj := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma split_budget (k : ℕ) (hk : 0 < k) (r : ℝ) :
    letI := @Obj.monoidData; ∃ z : Obj S, z.Allowed m ∧ ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ b.menu (k * c + r), ∃ y ∈ b.menu c ^ k, x ∣ y * z := by
  let _lco := @Obj.monoidData
  choose C hC using fun i => exists_nat_gt (r / b.weight i)
  let D i := C i + k
  refine ⟨_, b.pack_allowed D, ?_⟩
  rintro c hc x ⟨p, hp, rfl⟩
  let u i := p i - C i
  have hu : b.cost u ≤ k * c := by
    by_cases h : ∀ i, p i ≤ C i
    · rw [show u = 0 from funext (fun i => Nat.sub_eq_zero_of_le (h i)), b.cost_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hc
    obtain ⟨i, hi⟩ := not_forall.mp h
    let w j := p j - u j
    have hw : r ≤ b.cost w := by
      refine le_trans ?_ (b.le_cost w i)
      rw [show w i = C i by dsimp [w, u]; omega]
      exact ((div_lt_iff₀ (b.pos i)).mp (hC i)).le
    apply le_of_add_le_add_right (a := r)
    have eq : u + w=p := by
      funext j
      exact Nat.add_sub_of_le (Nat.sub_le _ _)
    refine (add_le_add_right hw _).trans ?_
    rwa [← b.cost_add, eq]
  let q i := u i / k
  have hq : b.cost q ≤ c := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)]
    refine le_trans ?_ hu
    rw [mul_comm, ← b.cost_scale]
    exact b.cost_mono (fun i => Nat.div_mul_le_self _ _)
  have hmem : b.pack q ∈ b.menu c := ⟨q, hq, rfl⟩
  refine ⟨_, Set.pow_mem_pow hmem, ?_⟩
  rw [← b.pack_scale, ← b.pack_add]
  refine b.pack_dvd (fun i => ?_)
  change p i ≤ u i / k * k + (C i + k)
  have := Nat.div_add_mod (u i) k
  have := Nat.mod_lt (u i) hk
  have he : u i = p i - C i := rfl
  rw [mul_comm]
  omega
variable [Fintype S] [Nonempty S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tx_split (x y : Traj S m) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : letI := @Obj.monoidData; ∀ n, ∃ c : ℝ, 0 ≤ c ∧ x.atN n ⊆ b.menu (k * c + r) ∧ b.menu c ^ k ⊆ y.atN n) :
    Tx x y := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  obtain ⟨z, hz, hs⟩ := b.split_budget k hk r
  have g : Tx x (y * Traj.konst z hz) := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨c, hc, hx, hy⟩ := h n
    obtain ⟨w, hw, d⟩ := hs c hc a (hx ha)
    exact ⟨w * z, Set.mul_mem_mul (hy hw) (Set.mem_singleton _), d⟩
  simpa using g.trans (tx_compatible.mul_left y (Tx.konst z hz))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable : Stable b.traj :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  {
    entry {k} hk := by
      refine b.tx_split _ _ k hk k (fun n => ?_)
      rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
      refine ⟨_, Nat.cast_nonneg (n / k), b.menu_mono ?_, Set.Subset.rfl⟩
      norm_cast
      have := Nat.div_add_mod n k
      have := Nat.mod_lt n hk
      omega
    exit {k} hk := by
      refine Tx.of_le (Traj.le_iff.mpr (fun n => ?_))
      rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
      refine (b.menu_pow _ k).trans (b.menu_mono ?_)
      exact_mod_cast Nat.mul_div_le n k }
variable {v : Traj S m → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_letter_le (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) (i) :
    v (ray m (b.letter i)) ≤ b.weight i * v b.traj := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  refine le_of_amortized (v b.traj) (fun l hl => ?_)
  let k := ⌈l * b.weight i⌉₊
  have hpos : 0 < l * b.weight i := mul_pos (Nat.cast_pos.mpr hl) (b.pos i)
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  have g : Tx (ray m (b.letter i) ^ l) (b.traj ^ k) := by
    refine b.tx_split _ _ k hk 0 (fun n => ?_)
    rw [Traj.pow_atN b.traj, traj_atN]
    refine ⟨n, Nat.cast_nonneg _, ?_, Set.Subset.rfl⟩
    rw [add_zero, ← ray_pow (b.allowed i), ray_atN ((b.allowed i).pow l),
      ← pow_mul, Set.singleton_subset_iff]
    refine b.pow_mem i _ ?_
    rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  rw [← hv.pow]
  refine (hv.mono g).trans ?_
  rw [hv.pow]
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le
    (hv.nonneg tx_compatible _)).trans ?_
  rw [add_mul, mul_assoc, one_mul]
omit [Fintype S] [Nonempty S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_pack_le (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)
omit [Fintype S] [Nonempty S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    letI := @Obj.monoidData; ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  let _lco := @Obj.monoidData
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le
omit [Fintype S] [Nonempty S] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_le (hv : letI := @Traj.monoidData; letI := @Traj.supData; IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)
end Basket
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) :=
  let _lco := @Obj.monoidData
  let _lct := @Traj.monoidData
  let _lcs := @Traj.supData
  {
    entry {k} hk := by
      let z := Traj.konst (a ^ k) (ha.pow k)
      let y := Traj.sample hk (ray m a ^ k)
      have g : Tx (ray m a) (y * z) := by
        refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
        rw [ray_atN ha]
        rintro _ rfl
        change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
        rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
          ← pow_mul, ← pow_add]
        exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
      have h : Tx z 1 := Tx.konst _ _
      exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
    exit {k} hk := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
      rintro _ rfl
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩ }
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end Source254

end Port322
