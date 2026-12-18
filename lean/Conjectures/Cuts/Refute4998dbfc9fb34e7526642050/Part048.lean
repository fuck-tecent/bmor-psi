import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part047

open IntermediateField
open MeasureTheory
open MvPolynomial

namespace Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
open HeightFiltration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem frame_bound {k F V : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
    (x : Fin 4 → F) (z : Fin r → Fin 4) (D : Fin r → Derivation k F F)
    (hz : ∀ i j, D i (x (z j)) = if i = j then 1 else 0)
    (hno : NoTrajectory k x)
    (O : V → ValuationSubring F) (h : V → F) (B : Budget O h)
    (hq : ∀ v, ∀ m : ℕ, ((m : F) + 1)⁻¹ ∈ O v)
    (hx : ∀ v i, h v * x i ∈ O v)
    (E : V → Fin r → Derivation k F F) (b : V → Fin r → Fin r → F)
    (he : ∀ v j w, E v j w = ∑ i, b v i j * D i w)
    (ht : ∀ v i j, j < i → b v i j = 0)
    (hs : ∀ v j w, h v * w ∈ O v → h v * E v j w ∈ O v) :
    ∀ l : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ c : F, c ≠ 0 ∧
      ∀ v, (h v * (∏ i, b v i i)^l)^m * c ∈ O v := by
  classical
  obtain ⟨L, _, hL⟩ := barrier x D hno
  let diag (v : V) := (Fin.cons 1 (fun i => b v i i) : Fin (r+1) → F)
  have htst : ∀ n : ℕ, 0 < n → Nonempty (Test O h n (r+1) L diag) := by
    intro n _
    have hg := generates x z D hz n
    exact ⟨{
      images := fun v => Jet.image n (E v) (b v) 1
      images_hom := fun v => Jet.image_hom n (E v) (b v) 1
      images_tri := fun v => Jet.image_tri n (E v) (b v) 1 (ht v)
      images_diag := fun v => Jet.image_diag n (E v) (b v) 1 one_ne_zero
      ι := Fin 5
      boundary := {0}
      coords := fun i j => PowerSeries.coeff j (Jet.traj n D ((Fin.cons 1 x : Fin 5 → F) i))
      coords_hom := fun i j _ => Jet.traj_hom n D _ j
      generates := hg
      coords_cost := fun i j hj v =>
        coords_cost n x D (E v) (b v) (he v) (O v) (h v) (hq v) (B.integral v)
          (hx v) (hs v) i j hj
      coords_local := fun v => coords_local n x D (E v) (b v) (he v) (O v)
      arc := hL n hg
    }⟩
  have hd (v) : (∏ i, diag v i) = ∏ i, b v i i := by
    rw [Fin.prod_univ_succ]
    simp [diag]
  simpa only [hd] using cheapDeterminant O h B (r+1) L diag htst
end Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
namespace Ac322
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rows (D : Fin r → Derivation k F F) (y : Fin r → F) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => (y i)⁻¹ * D j (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Values (w : AbsoluteValue F ℝ) (τ : ℝ) (D : Fin r → Derivation k F F) : Set ℝ :=
  {s | ∃ y : Fin r → F, (∀ i, τ = 0 ∨ w (y i) = 1) ∧ (rows D y).det ≠ 0 ∧
    Real.log (w (rows D y).det) = s}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def peak (w : AbsoluteValue F ℝ) (τ : ℝ) (D : Fin r → Derivation k F F) : ℝ :=
  sSup (Values w τ D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Op (D : Fin r → Derivation k F F) (b : Matrix (Fin r) (Fin r) F)
    (j : Fin r) : Derivation k F F :=
  ∑ i, b i j • D i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem op_apply (D : Fin r → Derivation k F F) (b : Matrix (Fin r) (Fin r) F)
    (j : Fin r) (x : F) : Op D b j x = ∑ i, b i j * D i x := by
  simp [Op]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Polar (w : AbsoluteValue F ℝ) (τ : ℝ) (D : Fin r → Derivation k F F)
    (b : Matrix (Fin r) (Fin r) F) : Prop :=
  ∀ j y, (τ = 0 ∨ w y = 1) → w (Op D b j y) ≤ w y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def NormedCoords (x : Fin 4 → F) (z : Fin r → Fin 4)
    (D : Fin r → Derivation k F F) : Prop :=
  ∀ i j, D i (x (z j)) = if i = j then 1 else 0
end
end Ac322
namespace Ac322
open Filter
open Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def heightPhi (u : Ultrafilter ℕ) {E : Type} [Field E] (e : E →+* Ultra u) :
    letI := @Ultrafield.instField.{0,0}
    E →+* Ultrafield u (fun _ => ℚ) :=
  letI := @Ultrafield.instField.{0,0}
  (Ultrafield.germEquiv u ℚ).symm.toRingHom.comp e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heightPhi_mk (u : Ultrafilter ℕ) {E : Type} [Field E] (e : E →+* Ultra u)
    (x : E) (f : ℕ → ℚ) (hf : q u f = e x) :
    Ultrafield.mk f = heightPhi u e x := by
  let _ := @Ultrafield.instField.{0,0}
  change Ultrafield.mk f = (Ultrafield.germEquiv u ℚ).symm (e x)
  rw [← hf]
  exact (Ultrafield.germEquiv_symm_coe u ℚ f).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heightLogLimit (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ)) u atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.mono_left hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem height_nat_le_log (m n : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    height (m : ℚ) ≤ Real.log (n : ℝ) := by
  have h : height (m : ℚ) = Real.log (max 1 (m : ℝ)) := by
    simpa using height_intCast ℚ (m : ℤ)
  rw [h]
  exact Real.log_le_log (by positivity) (max_le (by exact_mod_cast hn) (by exact_mod_cast hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heightPhi_bound (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {E : Type} [Field E] [CharZero E] (e : E →+* Ultra u)
    (hgen : IntermediateField.adjoin ℚ {x | small u (e x)} = ⊤) (x : E) :
    ∃ C : ℝ, ∀ᶠ i in u, height ((heightPhi u e x).rep i) ≤ C * Real.log (i : ℝ) := by
  let P (y : E) := ∃ f : ℕ → ℚ, q u f = e y ∧
    ∃ C : ℝ, ∀ᶠ i in u, height (f i) ≤ C * Real.log (i : ℝ)
  have hx : x ∈ IntermediateField.adjoin ℚ {y | small u (e y)} := by
    rw [hgen]
    exact IntermediateField.mem_top
  have HP : P x := by
    refine IntermediateField.adjoin_induction ℚ (motive := fun y _ => P y) ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      obtain ⟨f, hf, hq⟩ := (show small u (e y) from hy)
      refine ⟨fun i => (f i : ℚ), hq, 1, ?_⟩
      filter_upwards [hf, (eventually_ge_atTop 1).filter_mono hu] with i hi hi'
      rw [one_mul]
      exact height_nat_le_log _ _ hi' hi
    · intro r
      let j : ℚ →+* (ℕ → ℚ) := RingHom.pi fun _ => RingHom.id ℚ
      have he : (q u).comp j = e.comp (algebraMap ℚ E) := Subsingleton.elim _ _
      refine ⟨fun _ => r, DFunLike.congr_fun he r, 1, ?_⟩
      simpa only [one_mul] using (heightLogLimit u hu).eventually (eventually_ge_atTop (height r))
    · rintro a b _ _ ⟨f, hf, C, hC⟩ ⟨g, hg, D, hD⟩
      refine ⟨f + g, by rw [map_add, hf, hg, map_add], 1 + (C + D), ?_⟩
      filter_upwards [hC, hD, (heightLogLimit u hu).eventually (eventually_ge_atTop (Real.log 2))]
        with i hi hj hk
      rw [Pi.add_apply, add_mul, one_mul, add_mul]
      exact (height_add_le _ _).trans (add_le_add hk (add_le_add hi hj))
    · rintro a _ ⟨f, hf, C, hC⟩
      refine ⟨f⁻¹, ?_, C, ?_⟩
      · rw [map_inv₀, ← hf]
        rfl
      · simpa only [Pi.inv_apply, height_inv] using hC
    · rintro a b _ _ ⟨f, hf, C, hC⟩ ⟨g, hg, D, hD⟩
      refine ⟨f * g, by rw [map_mul, hf, hg, map_mul], C + D, ?_⟩
      filter_upwards [hC, hD] with i hi hj
      rw [Pi.mul_apply, add_mul]
      exact (height_mul_le _ _).trans (add_le_add hi hj)
  obtain ⟨f, hf, C, hC⟩ := HP
  refine ⟨C, ?_⟩
  filter_upwards [Ultrafield.mk_eq_iff.mp (heightPhi_mk u e x f hf), hC] with i hi h
  rwa [← hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem heightIn (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {E : Type} [Field E] [CharZero E] [Countable E] (e : E →+* Ultra u)
    (hgen : IntermediateField.adjoin ℚ {x | small u (e x)} = ⊤) :
    ∃ L : ArithmeticLimit u (fun i => Real.log (i : ℝ)) (fun _ => ℚ) (heightPhi u e),
      L.Jacobian :=
  arithmeticInput u (fun i => Real.log (i : ℝ)) (fun _ => ℚ) (heightPhi u e)
    (heightLogLimit u hu) (heightPhi_bound u hu e hgen)
end
end Ac322
namespace Ac322
open Filter MeasureTheory Topology
open Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Transcendence.Arith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem log_mass {E : Type} [Field E] [CharZero E] {u : Ultrafilter ℕ}
    (hu : (u : Filter ℕ) ≤ atTop)
    {φ : letI := @Ultrafield.instField.{0,0}; E →+* Ultrafield u (fun _ => ℚ)}
    (L : ArithmeticLimit u (fun i => Real.log (i : ℝ)) (fun _ => ℚ) φ)
    {n : E} (hn : Ultrafield.mk (fun i : ℕ => (i : ℚ)) = φ n) :
    letI := L.meas
    (∫ v, max 0 (Real.log (L.G.abs v n)) ∂L.G.μ) = 1 := by
  let _meas := L.meas
  have ht := L.total_limit (L.ctrl hn).abs
    (g := fun v => |Real.log (L.G.abs v n)|) (fun v => by
      refine (L.val_lim v hn).abs.congr' (Eventually.of_forall fun z => ?_)
      rw [abs_div, abs_of_pos (L.scl_pos z)])
  have mass : (∫ v, |Real.log (L.G.abs v n)| ∂L.G.μ) = 2 := by
    refine tendsto_nhds_unique ht.2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_gt_atTop (1 : ℕ)).filter_mono hu] with i hi
    have h : 1 < (i : ℝ) := by exact_mod_cast hi
    change (2 : ℝ) = (∑ᶠ w : Place ℚ, w.weight * |Real.log (w.abv (i : ℚ))|) /
      Real.log (i : ℝ)
    rw [ArithmeticLimit.abs_log_sum, ← Int.cast_natCast, height_intCast, Int.norm_eq_abs,
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right h.le]
    exact (mul_div_cancel_right₀ _ (Real.log_pos h).ne').symm
  have split (x : ℝ) : max 0 x = (x + |x|) / 2 := by
    rcases le_total 0 x with h | h
    · rw [max_eq_right h, abs_of_nonneg h]
      ring
    · rw [max_eq_left h, abs_of_nonpos h]
      ring
  simp_rw [split]
  rw [integral_div, integral_add (L.G.integrable n) ht.1, L.G.prod_eq n, mass]
  norm_num
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logInput {E : Type} [Field E] [CharZero E] [Countable E]
    {u : Ultrafilter ℕ}
    {φ : letI := @Ultrafield.instField.{0,0}; E →+* Ultrafield u (fun _ => ℚ)}
    {L : ArithmeticLimit u (fun i => Real.log (i : ℝ)) (fun _ => ℚ) φ}
    (hL : L.Jacobian) :
    letI := L.meas
    L.G.DetBound ℚ L.τ ∧ ∀ v x, ArithmeticLimit.Ticks (L.τ v) (L.G.abs v x) := by
  let _meas := L.meas
  have hi : ArithmeticLimit.RationalImage u φ (RingHom.id E) :=
    fun x => ⟨(φ x).rep, Ultrafield.mk_rep (φ x)⟩
  obtain ⟨hs, hj⟩ := hL _ hi
  refine ⟨hj.detBound hs (Filter.Eventually.of_forall ?_) dlogIsometry, L.ticks_rational hi⟩
  intro v q
  change L.G.abs v (q : E) ≤ 1
  rw [Rat.cast_def, map_div₀, L.trivial_nat v q.den q.den_ne_zero, div_one]
  exact (L.G.nonarch v).apply_intCast_le_one (by simp) (map_one _) (by simp)
end Ac322
namespace Ac322
open Filter Topology Port322.OAI.NumberTheory.Vojta.Geometry
  Port322.OAI.NumberTheory.Transcendence.Arith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem transfer_inf_rat (w : Place ℚ) (hw : w.IsInf) (a : ℚ) :
    w.abv a = (↑|a| : ℝ) := by
  cases w with
  | inf v =>
    have h := v.map_ratCast a
    rw [Rat.cast_id, ← Rat.norm_cast_real, Real.norm_eq_abs, ← Rat.cast_abs] at h
    exact h
  | fin w => exact (Place.not_isInf_fin _ hw).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem transfer_inf_ineq (w : Place ℚ) (hw : w.IsInf) (i m d : ℕ)
    (a b : ℚ) (hi : i ≤ m ^ d) (hab : (m : ℚ) * |a - b| ≤ |a|) :
    w.abv ((a - b)^d * i) ≤ w.abv (a ^ d) := by
  rw [transfer_inf_rat w hw, transfer_inf_rat w hw, Rat.cast_le, abs_mul,
    abs_pow, abs_pow, abs_of_nonneg (show 0 ≤ (i : ℚ) from Nat.cast_nonneg i)]
  calc
    _ ≤ |a - b| ^ d * (m : ℚ) ^ d :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (pow_nonneg (abs_nonneg _) _)
    _ = ((m : ℚ) * |a - b|) ^ d := by rw [mul_comm, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hab _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_transfer {E : Type} [Field E] [CharZero E]
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (e : E →+* Ultra u)
    (φ : letI := @Ultrafield.instField.{0,0}; E →+* Ultrafield u (fun _ => ℚ))
    (hφ : ∀ x (f : ℕ → ℚ), q u f = e x → Ultrafield.mk f = φ x)
    (L : ArithmeticLimit u (fun i => Real.log (i : ℝ)) (fun _ => ℚ) φ)
    (n : E) (hn : e n = N u) (m : ℕ → ℕ) (d : ℕ) (hm : ∀ᶠ i in u, i ≤ (m i)^d) :
    letI := L.meas
    ∀ v, (∀ x, small u (e x) → L.G.abs v x ≤ max 1 (L.G.abs v n)) ∧
      (1 < L.G.abs v n → L.τ v = 0 ∧ ∀ x y, near u m (e x) (e y) →
        L.G.abs v (x-y)^d * L.G.abs v n ≤ L.G.abs v x ^ d) := by
  let _meas := L.meas
  let _field := @Ultrafield.instField.{0,0}
  intro v
  have hlim (x : E) (f : ℕ → ℚ) (hf : q u f = e x) :
      Tendsto (fun z => z.2.abv (f z.1) ^ (L.scl z)⁻¹) (L.spot v) (𝓝 (L.G.abs v x)) := by
    by_cases hx : x = 0
    · subst x
      rw [map_zero, ← map_zero (q u), qeq] at hf
      rw [map_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(L.proj v).eventually hf] with z hz
      rw [hz, Pi.zero_apply, map_zero, Real.zero_rpow (inv_ne_zero (L.scl_pos z).ne')]
    have h := (L.val_lim v (hφ x f hf)).rexp
    rw [Real.exp_log ((L.G.abs v).pos hx)] at h
    refine h.congr' ?_
    filter_upwards [L.eventual_pos v (hφ x f hf) hx] with z hz
    rw [Real.rpow_def_of_pos hz, div_eq_mul_inv]
  have hn' : q u (fun i => (i : ℚ)) = e n := hn.symm
  constructor
  · rintro x ⟨f, hfi, hf⟩
    refine le_of_tendsto_of_tendsto (hlim x (fun i => (f i : ℚ)) hf)
      ((tendsto_const_nhds (x := (1 : ℝ))).max (hlim n _ hn')) ?_
    filter_upwards [(L.proj v).eventually hfi] with z hz
    have hp := inv_nonneg.mpr (L.scl_pos z).le
    rw [← Real.one_rpow (L.scl z)⁻¹,
      ← Real.rpow_max zero_le_one (z.2.abv.nonneg _) hp]
    refine Real.rpow_le_rpow (z.2.abv.nonneg _) ?_ hp
    by_cases hi : z.2.IsInf
    · apply le_max_of_le_right
      rw [transfer_inf_rat _ hi, transfer_inf_rat _ hi,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hz
    exact le_max_of_le_left ((z.2.isNonarchimedean hi).apply_natCast_le_one
      (map_zero_le z.2.abv 1) (map_one z.2.abv))
  intro hv
  have hinf : ∀ᶠ z : (Σ _i : ℕ, Place ℚ) in L.spot v, z.2.IsInf := by
    filter_upwards [(L.val_lim v (hφ n _ hn')).eventually (lt_mem_nhds (Real.log_pos hv)),
      (L.proj v).eventually ((eventually_gt_atTop 0).filter_mono hu)] with z hz hi
    by_contra hw
    have hle : z.2.abv (z.1 : ℚ) ≤ 1 := (z.2.isNonarchimedean hw).apply_natCast_le_one
      (map_zero_le z.2.abv 1) (map_one z.2.abv)
    exact hz.not_ge (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (z.2.abv.pos (Nat.cast_ne_zero.mpr hi.ne')).le hle) (L.scl_pos z).le)
  constructor
  · by_contra ht
    obtain ⟨z, hi, hf⟩ := (hinf.and (L.eventual_fin (lt_of_le_of_ne (L.τ_nonneg v) (Ne.symm ht)))).exists
    exact hf hi
  rintro x y ⟨f, g, hf, hg, hfg⟩
  rw [← map_pow, ← map_mul, ← map_pow]
  refine le_of_tendsto_of_tendsto (hlim _ ((f - g)^d * (fun i : ℕ => (i : ℚ))) ?_)
    (hlim _ (f ^ d) ?_) ?_
  · rw [map_mul, map_pow, map_sub, hf, hg, hn', ← map_sub, ← map_pow, ← map_mul]
  · rw [map_pow, hf, map_pow]
  filter_upwards [hinf, (L.proj v).eventually hm, (L.proj v).eventually hfg] with z hi hm' hfg'
  exact Real.rpow_le_rpow (z.2.abv.nonneg _)
    (transfer_inf_ineq z.2 hi z.1 (m z.1) d (f z.1) (g z.1) hm' hfg')
    (inv_nonneg.mpr (L.scl_pos z).le)
end Ac322
namespace Ac322
open Filter MeasureTheory Port322.OAI.NumberTheory.Vojta.Geometry
noncomputable section
variable {E : Type} [Field E] [CharZero E] {V : Type} [MeasurableSpace V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Bound (G : GloballyValuedField E V) (τ : V → ℝ)
    (u : Ultrafilter ℕ) (e : E →+* Ultra u) (n : E) (m : ℕ → ℕ) (d : ℕ) : Prop where
  db : G.DetBound ℚ τ
  ticks : ∀ v y, ArithmeticLimit.Ticks (τ v) (G.abs v y)
  nat : ∀ v (a : ℕ), a ≠ 0 → G.abs v (a : E) = 1
  pos : ∀ v, 0 ≤ τ v
  mass : (∫ v, max 0 (Real.log (G.abs v n)) ∂G.μ) = 1
  size : ∀ v x, small u (e x) → G.abs v x ≤ max 1 (G.abs v n)
  gain : ∀ v, 1 < G.abs v n → τ v = 0 ∧ ∀ x y, near u m (e x) (e y) →
    G.abs v (x-y)^d * G.abs v n ≤ G.abs v x ^ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound_exists [Countable E] (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (e : E →+* Ultra u) (hgen : IntermediateField.adjoin ℚ {x | small u (e x)} = ⊤)
    (n : E) (hn : e n = N u) (m : ℕ → ℕ) (d : ℕ) (hm : ∀ᶠ i in u, i ≤ (m i)^d) :
    ∃ (W : Type) (_ : MeasurableSpace W) (G : GloballyValuedField E W) (τ : W → ℝ),
      Bound G τ u e n m d := by
  obtain ⟨L, hL⟩ := heightIn u hu e hgen
  let _meas := L.meas
  refine ⟨L.V, L.meas, L.G, L.τ, ?_⟩
  have hr := norm_transfer u hu e (heightPhi u e) (heightPhi_mk u e) L n hn m d hm
  refine ⟨(logInput (L := L) hL).1, (logInput (L := L) hL).2,
    L.trivial_nat, L.τ_nonneg, ?_, fun v => (hr v).1, fun v => (hr v).2⟩
  exact log_mass hu L (n := n) (heightPhi_mk u e n (fun i => (i : ℚ)) hn.symm)
end
end Ac322
namespace Ac322
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem approxPair (S : Set ℝ) (hne : S.Nonempty) (hbd : BddAbove S)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ S, ∃ q ∈ S, sSup S + p ≤ q + q ∧
      -sSup S - ε ≤ (r : ℝ) * (p - q) - q := by
  have hr : 0 < (r : ℝ) + 1 := by positivity
  obtain ⟨p, hp, hnear⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self (sSup S) (div_pos hε hr))
  have hcost : (sSup S - p) * ((r : ℝ) + 1) < ε := by
    apply (lt_div_iff₀ hr).mp
    linarith only [hnear]
  have hp' := le_csSup hbd hp
  have hex : ∃ q ∈ S, sSup S + p ≤ q + q := by
    rcases hp'.eq_or_lt with he | hl
    · exact ⟨p, hp, by rw [he]⟩
    · obtain ⟨q, hq, hmid⟩ := exists_lt_of_lt_csSup hne
        (show (sSup S + p) / 2 < sSup S by linarith)
      exact ⟨q, hq, by linarith only [hmid]⟩
  obtain ⟨q, hq, hgap⟩ := hex
  refine ⟨p, hp, q, hq, hgap, ?_⟩
  have hq' := le_csSup hbd hq
  linarith only [hcost, hp', hq', mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg r)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem approxRowDet (D : Fin r → Derivation k F F) (y : Fin r → F)
    (hy : (rows D y).det ≠ 0) (j : Fin r) (t : F) :
    (rows D (Function.update y j t)).det =
      Matrix.vecMul (fun i => t⁻¹ * D i t) (rows D y)⁻¹ j * (rows D y).det := by
  let v : Fin r → F := fun i => t⁻¹ * D i t
  have hrow : rows D (Function.update y j t) = (rows D y).updateRow j v := by
    ext a b
    by_cases ha : a = j <;> simp [Matrix.updateRow_apply, rows, ha, v]
  have h := Matrix.det_updateRow_sum (rows D y) j (Matrix.vecMul v (rows D y)⁻¹)
  rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy), Matrix.vecMul_one, smul_eq_mul] at h
  rw [hrow]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem approxPolar (w : AbsoluteValue F ℝ) (τ : ℝ) (D : Fin r → Derivation k F F)
    (hbd : BddAbove (Values w τ D)) (y : Fin r → F)
    (hy : ∀ i, τ = 0 ∨ w (y i) = 1) (hdet : (rows D y).det ≠ 0)
    (c : F) (hc : c ≠ 0)
    (hcost : peak w τ D + Real.log (w c) ≤ Real.log (w (rows D y).det)) :
    Polar w τ D (c • (rows D y)⁻¹) := by
  intro j t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  let z := Matrix.vecMul (fun i => t⁻¹ * D i t) (rows D y)⁻¹ j
  have hOp : Op D (c • (rows D y)⁻¹) j t = t * (c * z) := by
    unfold z
    rw [op_apply, Matrix.vecMul_apply_eq_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.smul_apply, smul_eq_mul]
    field_simp
  rw [hOp, map_mul]
  apply mul_le_of_le_one_right (w.nonneg t)
  by_cases hz : z = 0
  · simp [hz]
  have hzdet : (rows D (Function.update y j t)).det = z * (rows D y).det :=
    approxRowDet D y hdet j t
  have hval : Real.log (w (z * (rows D y).det)) ∈ Values w τ D := by
    refine ⟨Function.update y j t, ?_, hzdet.symm ▸ mul_ne_zero hz hdet, by rw [hzdet]⟩
    intro i
    by_cases hij : i = j
    · simpa [hij] using ht
    · simpa [hij] using hy i
  have he : Real.log (w (z * (rows D y).det)) ≤ peak w τ D := le_csSup hbd hval
  rw [map_mul, Real.log_mul (w.ne_zero hz) (w.ne_zero hdet)] at he
  apply (Real.log_nonpos_iff (w.nonneg _)).mp
  rw [map_mul, Real.log_mul (w.ne_zero hc) (w.ne_zero hz)]
  linarith only [he, hcost]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_polar_approx [CharZero F] (w : AbsoluteValue F ℝ) (τ : ℝ)
    (D : Fin r → Derivation k F F) (hne : (Values w τ D).Nonempty)
    (hbd : BddAbove (Values w τ D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Matrix (Fin r) (Fin r) F, Polar w τ D b ∧ b.det ≠ 0 ∧
      -peak w τ D - ε ≤ Real.log (w b.det) := by
  obtain ⟨p, hp, q, hq, hgap, hcost⟩ := approxPair (Values w τ D) hne hbd r hε
  obtain ⟨x, _, hx, hp⟩ := hp
  obtain ⟨y, hy, hdet, hq⟩ := hq
  let c := (rows D x).det / (rows D y).det
  have hc : c ≠ 0 := div_ne_zero hx hdet
  have hcLog : Real.log (w c) = p - q := by
    unfold c
    rw [map_div₀, Real.log_div (w.ne_zero hx) (w.ne_zero hdet), hp, hq]
  have hinv : ((rows D y)⁻¹).det = (rows D y).det⁻¹ := by
    exact eq_inv_of_mul_eq_one_left
      (Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr hdet))
  refine ⟨c • (rows D y)⁻¹, approxPolar w τ D hbd y hy hdet c hc ?_, ?_, ?_⟩
  · rw [hcLog, hq, peak]
    linarith only [hgap]
  · rw [Matrix.det_smul, hinv]
    exact mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero hdet)
  · rw [Matrix.det_smul, Fintype.card_fin, hinv, map_mul,
      Real.log_mul (w.ne_zero (pow_ne_zero r hc)) (w.ne_zero (inv_ne_zero hdet)),
      map_pow, map_inv₀, Real.log_pow, Real.log_inv, hcLog, hq, ← sub_eq_add_neg]
    exact hcost
end
end Ac322
namespace Ac322
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
  {w : AbsoluteValue F ℝ} {τ : ℝ} {D : Fin r → Derivation k F F}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_one_add (hw : IsNonarchimedean w) {a : F} (ha : w a < 1) :
    w (1 + a) = 1 := by
  have h : w a < w 1 := by simpa using ha
  exact (hw.add_eq_left_of_lt w.map_neg h).trans (map_one w)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Polar.integral {b : Matrix (Fin r) (Fin r) F} (hb : Polar w τ D b)
    (hw : IsNonarchimedean w) (j : Fin r) {y : F} (hy : w y ≤ 1) :
    w (Op D b j y) ≤ 1 := by
  rcases hy.eq_or_lt with h | h
  · exact (hb j y (.inr h)).trans hy
  · have hu := seed_one_add hw h
    have he := hb j (1 + y) (.inr hu)
    rwa [map_add, Derivation.map_one_eq_zero, zero_add, hu] at he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seed_unit_scale (hw : IsNonarchimedean w) (D : Fin r → Derivation k F F)
    (a : F) : ∃ u c : F, w u = 1 ∧ c ≠ 0 ∧ ∀ i, D i u = c * D i a := by
  rcases lt_trichotomy (w a) 1 with h | h | h
  · refine ⟨1 + a, 1, seed_one_add hw h, one_ne_zero, fun i => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add, one_mul]
  · exact ⟨a, 1, h, one_ne_zero, fun i => (one_mul _).symm⟩
  · have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt.mpr zero_le_one h
    have hi : w a⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + a⁻¹, -(a⁻¹ ^ 2), seed_one_add hw hi,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero ha)), fun i => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NormedCoords.values_nonempty {x : Fin 4 → F} {z : Fin r → Fin 4}
    (hx : NormedCoords x z D) (hw : IsNonarchimedean w) (τ : ℝ) :
    (Values w τ D).Nonempty := by
  choose u c hu hc hd using fun i : Fin r => seed_unit_scale hw D (x (z i))
  refine ⟨Real.log (w (rows D u).det), u, fun i => .inr (hu i), ?_, rfl⟩
  have hm : rows D u = Matrix.diagonal (fun i => (u i)⁻¹ * c i) := by
    ext i j
    change (u i)⁻¹ * D j (u i) = _
    rw [hd i j, hx j i, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  rw [hm, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (inv_ne_zero ?_) (hc i)
  intro h
  have hh := hu i
  simp [h] at hh
end
end Ac322
namespace Ac322
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem polar_pivot_two {D : Fin 2 → Derivation k F F}
    {w : AbsoluteValue F ℝ} {τ : ℝ} {b : Matrix (Fin 2) (Fin 2) F}
    (hw : IsNonarchimedean w) (hp : Polar w τ D b) (hb : b.det ≠ 0) :
    ∃ c : Matrix (Fin 2) (Fin 2) F, Polar w τ D c ∧
      (∀ i j, j < i → c i j = 0) ∧ w (∏ i, c i i) = w b.det := by
  obtain ⟨u, v, hle, hdet⟩ : ∃ u v : Fin 2, w (b 1 u) ≤ w (b 1 v) ∧
      w (b 0 u * b 1 v - b 0 v * b 1 u) = w b.det := by
    rw [Matrix.det_fin_two]
    rcases le_total (w (b 1 0)) (w (b 1 1)) with h | h
    · exact ⟨0, 1, h, rfl⟩
    · exact ⟨1, 0, h, w.map_sub _ _⟩
  have hv : b 1 v ≠ 0 := by
    intro h
    rw [h, map_zero] at hle
    have hu := (map_eq_zero w).mp (le_antisymm hle (w.nonneg _))
    rw [h, hu, mul_zero, mul_zero, sub_zero, map_zero] at hdet
    exact (w.pos hb).ne hdet
  let a := b 1 u / b 1 v
  have ha : w a ≤ 1 := by
    rw [show a = b 1 u / b 1 v from rfl, map_div₀, div_le_one (w.pos hv)]
    exact hle
  have hmul : a * b 1 v = b 1 u := div_mul_cancel₀ _ hv
  let c : Matrix (Fin 2) (Fin 2) F :=
    Matrix.of fun i j => if j = 0 then b i u - a * b i v else b i v
  refine ⟨c, ?_, ?_, ?_⟩
  · intro j y hy
    by_cases hj : j = 0
    · have he : Op D c j y = Op D b u y - a * Op D b v y := by
        simp only [op_apply, c, Matrix.of_apply, if_pos hj, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, Finset.mul_sum]
      rw [he, sub_eq_add_neg]
      refine (hw _ _).trans (sup_le (hp u y hy) ?_)
      rw [w.map_neg, map_mul]
      exact (mul_le_of_le_one_left (w.nonneg _) ha).trans (hp v y hy)
    · simpa only [op_apply, c, Matrix.of_apply, if_neg hj] using hp v y hy
  · intro i j hji
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    simp [c, hi, hj, hmul]
  · rw [Fin.prod_univ_two]
    refine Eq.trans (congrArg w ?_) hdet
    simp only [c, Matrix.of_apply, if_true, one_ne_zero, if_false]
    rw [sub_mul, mul_comm a (b 0 v), mul_assoc, hmul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polar_pivot [CharZero F] {D : Fin r → Derivation k F F}
    {w : AbsoluteValue F ℝ} {τ : ℝ} {b : Matrix (Fin r) (Fin r) F}
    (hw : IsNonarchimedean w) (hr : r ≤ 2) (hp : Polar w τ D b) (hb : b.det ≠ 0) :
    ∃ c : Matrix (Fin r) (Fin r) F, Polar w τ D c ∧
      (∀ i j, j < i → c i j = 0) ∧ w (∏ i, c i i) = w b.det := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    exact polar_pivot_two hw hp hb
  · have ht : ∀ i j, j < i → b i j = 0 := by
      intro i j hji
      omega
    exact ⟨b, hp, ht, congrArg w (Matrix.det_of_isUpperTriangular ht).symm⟩
end
end Ac322
namespace Ac322
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_det_le (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (b : Matrix (Fin r) (Fin r) F) (R : ℝ) (h : ∀ i j, w (b i j) ≤ R) :
    w b.det ≤ R ^ r := by
  rw [Matrix.det_apply']
  refine le_trans (hw.apply_sum_le_sup Finset.univ_nonempty) ?_
  apply Finset.sup'_le
  intro σ _
  have hs : w (((Equiv.Perm.sign σ : ℤ) : F)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
  rw [map_mul, hs, one_mul, map_prod]
  calc
    _ ≤ ∏ _i : Fin r, R := Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => h _ _)
    _ = _ := by simp
variable [CharZero F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_diff (x : Fin 4 → F) (n : F) (hs : ∑ i, x i ^ 4 = n)
    (E : Derivation k F F) (hEn : E n = 0) : ∑ i, x i ^ 3 * E (x i) = 0 := by
  refine (mul_eq_zero.mp (show (4 : F) * (∑ i, x i ^ 3 * E (x i)) = 0 from ?_)).resolve_left
    (by norm_num)
  rw [← hs, map_sum] at hEn
  rw [Finset.mul_sum]
  simpa only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, mul_assoc] using hEn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wedge_bound (x : Fin 4 → F) (z : Fin r → Fin 4) (D : Fin r → Derivation k F F)
    (hc : NormedCoords x z D) (n : F) (hn : n ≠ 0) (hdn : ∀ j, D j n = 0)
    (hs : ∑ i, x i ^ 4 = n) :
    r ≤ 2 ∨ ∃ a : Fin 4, r = 3 ∧ x a ≠ 0 ∧
      ∀ (w : AbsoluteValue F ℝ), IsNonarchimedean w →
      ∀ (b : Matrix (Fin r) (Fin r) F) (R : ℝ), 0 < R → (∃ i, w (x i) = R) →
        (∀ j i, w (Op D b j (x i)) ≤ R) → w b.det ≤ w (x a) ^ 3 := by
  classical
  by_cases hr : r ≤ 2
  · exact Or.inl hr
  right
  unfold NormedCoords at hc
  have hz : Function.Injective z := by
    intro i j h
    by_contra hij
    have he := hc i i
    rw [h, hc, ite_eq_right hij, ite_eq_left rfl] at he
    exact zero_ne_one he
  let s := Finset.univ.image z
  have ha : ∃ a : Fin 4, a ∉ s ∧ x a ≠ 0 := by
    by_contra! h
    apply hn
    rw [← hs]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      have he := wedge_diff x n hs (D j) (hdn j)
      rw [Finset.sum_eq_single (z j)] at he
      · rw [hc, ite_eq_left rfl, mul_one] at he
        exact (pow_succ (x (z j)) 3).trans (by rw [he, zero_mul])
      · intro a _ haj
        by_cases hmem : a ∈ s
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hmem
          have hjl : j ≠ l := fun h => haj (congrArg z h.symm)
          rw [hc, ite_eq_right hjl, mul_zero]
        · simp [h a hmem]
      · simp
    · simp [h i hi]
  obtain ⟨a, ha, hxa⟩ := ha
  have hcard : (insert a s).card = r + 1 := by
    unfold s
    rw [Finset.card_insert_of_notMem ha, Finset.card_image_of_injective _ hz,
      Finset.card_univ, Fintype.card_fin]
  have hr3 : r = 3 := by
    have hh := (insert a s).card_le_univ
    rw [hcard, Fintype.card_fin] at hh
    omega
  have hall : insert a s = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [hcard, hr3, Fintype.card_fin])
  refine ⟨a, hr3, hxa, ?_⟩
  intro w hw b R hR hmax hE
  have hb : ∀ i j, Op D b j (x (z i)) = b i j := by
    intro i j
    simp [op_apply, hc]
  have hbR : ∀ i j, w (b i j) ≤ R := fun i j => by rw [← hb]; exact hE j (z i)
  obtain ⟨i, hi⟩ := hmax
  have himem : i ∈ insert a s := by rw [hall]; exact Finset.mem_univ _
  rcases Finset.mem_insert.mp himem with rfl | himem
  · simpa only [hr3, hi] using wedge_det_le w hw b R hbR
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp himem
  let v : Fin r → F := fun j => Op D b j (x a)
  let c : Fin r → F := fun q => x (z q) ^ 3
  have hv : ∑ q, c q • b q = (-(x a ^ 3)) • v := by
    funext j
    have he := wedge_diff x n hs (Op D b j) (by simp [op_apply, hdn])
    rw [← hall, Finset.sum_insert ha] at he
    unfold s at he
    rw [Finset.sum_image hz.injOn] at he
    simp only [hb] at he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, v, neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  have hdet := Matrix.det_updateRow_sum b l c
  rw [hv, Matrix.det_updateRow_smul, smul_eq_mul] at hdet
  have hnew : ∀ q j, w ((b.updateRow l v) q j) ≤ R := by
    intro q j
    by_cases hq : q = l
    · subst q
      simpa [v] using hE j a
    · simpa [hq] using hbR q j
  have hd := (wedge_det_le w hw _ R hnew).trans_eq (congrArg (fun m : ℕ => R ^ m) hr3)
  apply le_of_mul_le_mul_left _ (pow_pos hR 3)
  calc
    R ^ 3 * w b.det = w (c l * b.det) := by rw [map_mul]; simp only [c, map_pow, hi]
    _ = w (x a) ^ 3 * w (b.updateRow l v).det := by rw [← hdet, map_mul]; simp
    _ ≤ w (x a) ^ 3 * R ^ 3 := mul_le_mul_of_nonneg_left hd (pow_nonneg (w.nonneg _) _)
    _ = _ := mul_comm _ _
end
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
variable {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tick_bound_of_unit (w : AbsoluteValue F ℝ) (τ : ℝ)
    (hQ : ∀ m : ℕ, m ≠ 0 → w (m : F) = 1) (ht : 0 < τ)
    (hT : ∀ y, ArithmeticLimit.Ticks τ (w y))
    (n : F) (hn : n ≠ 0) (hnw : w n ≠ 1)
    (E : Derivation k F F) (hEn : E n = 0)
    (hE : ∀ y, w y = 1 → w (E y) ≤ w y) (y : F) : w (E y) ≤ w y := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a, ha⟩ := hT n ht
  obtain ⟨c, hc⟩ := hT y ht
  have ha0 : a ≠ 0 := by
    intro he
    apply hnw
    rw [← Real.exp_log (w.pos hn), ha, he]
    simp
  have hwa : w (a : F) = 1 := by
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg a
    · rw [hm, Int.cast_natCast]
      exact hQ m (by intro hz; apply ha0; simp [hm, hz])
    · rw [hm, Int.cast_neg, Int.cast_natCast, w.map_neg]
      exact hQ m (by intro hz; apply ha0; simp [hm, hz])
  have heq : (w y) ^ a = (w n) ^ c := by
    rw [← Real.exp_log (zpow_pos (w.pos hy) a), ← Real.exp_log (zpow_pos (w.pos hn) c),
      Real.log_zpow, Real.log_zpow, ha, hc]
    ring_nf
  have hu : w (y ^ a / n ^ c) = 1 := by
    rw [map_div₀, map_zpow₀, map_zpow₀, heq, div_self (zpow_pos (w.pos hn) c).ne']
  have hu' := hE _ hu
  have hnc : E (n ^ c) = 0 := by rw [E.leibniz_zpow, hEn, smul_zero, smul_zero]
  rw [E.leibniz_div_const _ _ hnc, smul_eq_mul, map_mul, div_eq_inv_mul, map_mul] at hu'
  have hya := le_of_mul_le_mul_left hu' (w.pos (inv_ne_zero (zpow_ne_zero _ hn)))
  have hsplit : y ^ a = y ^ (a - 1) * y := by rw [← zpow_add_one₀ hy, sub_add_cancel]
  rw [E.leibniz_zpow, smul_eq_mul, zsmul_eq_mul, map_mul, hwa, one_mul,
    map_mul, hsplit, map_mul] at hya
  exact le_of_mul_le_mul_left hya (w.pos (zpow_ne_zero _ hy))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tick_polar (D : Fin r → Derivation k F F) (w : AbsoluteValue F ℝ) (τ : ℝ)
    (hw : IsNonarchimedean w) (hQ : ∀ m : ℕ, m ≠ 0 → w (m : F) = 1)
    (ht : 0 ≤ τ) (hT : ∀ y, ArithmeticLimit.Ticks τ (w y))
    (n : F) (hn : n ≠ 0) (hDn : ∀ j, D j n = 0)
    (x : Fin 4 → F) (hs : ∑ i, x i ^ 4 = n) (hx : ∀ i, w (x i) ≤ max 1 (w n))
    (hinf : 1 < w n → τ = 0) (b : Matrix (Fin r) (Fin r) F) (hb : Polar w τ D b) :
    ∃ R : ℝ, 0 < R ∧ (∃ i, w (x i) = R) ∧ ∀ j i, w (Op D b j (x i)) ≤ R := by
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun i => w (x i))
    Finset.univ_nonempty
  have hmax (i : Fin 4) : w (x i) ≤ w (x p) := hp i (Finset.mem_univ i)
  obtain ⟨l, _, hl⟩ := hw.finset_image_add_of_nonempty (fun i => x i ^ 4)
    Finset.univ_nonempty
  rw [hs, map_pow] at hl
  have hl0 : 0 < w (x l) := by
    apply w.pos
    intro hz
    have h := (w.pos hn).trans_le hl
    simp [hz] at h
  refine ⟨w (x p), hl0.trans_le (hmax l), ⟨p, rfl⟩, ?_⟩
  intro j i
  rcases ht.eq_or_lt with ht0 | ht'
  · exact (hb j _ (.inl ht0.symm)).trans (hmax i)
  by_cases hn1 : w n = 1
  · have h1 : 1 ≤ w (x l) := by
      apply le_of_pow_le_pow_left₀ (show (4 : ℕ) ≠ 0 by decide) hl0.le
      simpa [hn1] using hl
    have hi : w (x i) ≤ 1 := by simpa [hn1] using hx i
    rcases hi.eq_or_lt with he | hlt
    · exact (hb j _ (.inr he)).trans (hmax i)
    have hu : w (x i + 1) = 1 :=
      (hw.add_eq_right_of_lt w.map_neg (hlt.trans_eq (map_one w).symm)).trans (map_one w)
    have hu' := (hb j _ (.inr hu)).trans_eq hu
    rw [map_add, Derivation.map_one_eq_zero, add_zero] at hu'
    exact hu'.trans (h1.trans (hmax l))
  have hEn : Op D b j n = 0 := by simp [op_apply, hDn]
  exact (tick_bound_of_unit w τ hQ ht' hT n hn hn1 _ hEn
    (fun y hy => hb j y (.inr hy)) (x i)).trans (hmax i)
end Ac322
namespace Ac322
noncomputable section ArcLower
open Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arc_lower {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
    (x : Fin 4 → F) (z : Fin r → Fin 4) (D : Fin r → Derivation k F F)
    (hz : NormedCoords x z D) (hno : NoTrajectory k x)
    (n : F) (hn : n ≠ 0)
    (S : Set F) (hS : IntermediateField.adjoin ℚ S = ⊤) (hx : ∀ i, x i ∈ S)
    (l : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : F, c ≠ 0 ∧
      ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w →
        (∀ a : ℕ, a ≠ 0 → w (a : F) = 1) →
        (∀ a ∈ S, w a ≤ max 1 (w n)) →
        ∀ b : Matrix (Fin r) (Fin r) F,
          (∀ i j, j < i → b i j = 0) →
          (∀ j y, w y ≤ max 1 (w n) → w (Op D b j y) ≤ max 1 (w n)) →
          (w (∏ i, b i i) ^ l / max 1 (w n)) ^ m * w c ≤ 1 := by
  let V := {p : AbsoluteValue F ℝ × Matrix (Fin r) (Fin r) F //
    IsNonarchimedean p.1 ∧
    (∀ a : ℕ, a ≠ 0 → p.1 (a : F) = 1) ∧
    (∀ a ∈ S, p.1 a ≤ max 1 (p.1 n)) ∧
    (∀ i j, j < i → p.2 i j = 0) ∧
    (∀ j y, p.1 y ≤ max 1 (p.1 n) → p.1 (Op D p.2 j y) ≤ max 1 (p.1 n))}
  let w (v : V) := v.1.1
  let b (v : V) := v.1.2
  let O (v : V) : ValuationSubring F :=
    (Port322.OAI.NumberTheory.Transcendence.Gauss.toValuation (w v) v.2.1).valuationSubring
  let h (v : V) := if 1 < w v n then n⁻¹ else 1
  have hne (v : V) : h v ≠ 0 := by
    dsimp only [h]
    split
    · exact inv_ne_zero hn
    · exact one_ne_zero
  have wh (v : V) : w v (h v) = (max 1 (w v n))⁻¹ := by
    dsimp only [h]
    split
    next ht => rw [map_inv₀, max_eq_right ht.le]
    next ht => rw [map_one, max_eq_left (le_of_not_gt ht), inv_one]
  have mem (v : V) (y : F) : h v * y ∈ O v ↔ w v y ≤ max 1 (w v n) := by
    change w v (h v * y) ≤ 1 ↔ _
    rw [map_mul, wh, inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))]
  have hint (v : V) : h v ∈ O v := by
    simpa only [mul_one] using (mem v 1).mpr (by rw [map_one]; exact le_max_left _ _)
  have gen (v : V) (a : F) (ha : a ∈ S) : h v * a ∈ O v :=
    (mem v a).mpr (v.2.2.2.1 a ha)
  have B := QBudget_of_adjoin O h hne hint S hS gen
  have hq (v : V) (a : ℕ) : ((a : F) + 1)⁻¹ ∈ O v := by
    have ha : w v ((a + 1 : ℕ) : F) = 1 := v.2.2.1 _ (Nat.succ_ne_zero a)
    change w v (((a : F) + 1)⁻¹) ≤ 1
    rw [map_inv₀, ← Nat.cast_succ, ha, inv_one]
  have hs (v : V) (j : Fin r) (y : F) (hy : h v * y ∈ O v) :
      h v * Op D (b v) j y ∈ O v :=
    (mem v _).mpr (v.2.2.2.2.2 j y ((mem v y).mp hy))
  obtain ⟨m, hm, c, hc, bound⟩ := frame_bound x z D hz hno O h B hq
    (fun v i => gen v _ (hx i)) (fun v => Op D (b v)) (fun v i j => b v i j)
    (fun v => op_apply D (b v)) (fun v => v.2.2.2.2.1) hs l
  refine ⟨m, hm, c, hc, ?_⟩
  intro u hu huq hug A ht ha
  let v : V := ⟨(u, A), hu, huq, hug, ht, ha⟩
  have hb : w v ((h v * (∏ i, b v i i) ^ l) ^ m * c) ≤ 1 := bound v
  rw [map_mul, map_pow, map_mul, wh, map_pow, ← div_eq_inv_mul] at hb
  exact hb
end ArcLower
end Ac322
namespace Ac322
noncomputable section PeakLower
open Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F] {r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem peak_of_polar_estimate (w : AbsoluteValue F ℝ) (τ : ℝ)
    (D : Fin r → Derivation k F F) (hne : (Values w τ D).Nonempty)
    (hbd : BddAbove (Values w τ D)) {t : ℝ}
    (est : ∀ b : Matrix (Fin r) (Fin r) F, Polar w τ D b → b.det ≠ 0 →
      t ≤ -Real.log (w b.det)) : t ≤ peak w τ D := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, hp, hb, hlog⟩ := exists_polar_approx w τ D hne hbd hε
  linarith only [hlog, est b hp hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem peak_log_estimate {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (h : (u ^ l / max 1 v) ^ m * t ≤ 1) :
    1 / ((m : ℝ) * (l : ℝ)) * Real.log t - max 0 (Real.log v) / (l : ℝ) ≤
      -Real.log u := by
  have hp : 0 < max 1 v := zero_lt_one.trans_le (le_max_left _ _)
  have he : Real.log (max 1 v) = max 0 (Real.log v) := by
    rcases le_total 1 v with h₁ | h₁
    · rw [max_eq_right h₁, max_eq_right (Real.log_nonneg h₁)]
    · rw [max_eq_left h₁, max_eq_left (Real.log_nonpos hv.le h₁), Real.log_one]
  have hd : 0 < u ^ l / max 1 v := div_pos (pow_pos hu _) hp
  have hh := Real.log_nonpos (mul_pos (pow_pos hd m) ht).le h
  rw [Real.log_mul (pow_ne_zero m hd.ne') ht.ne', Real.log_pow,
    Real.log_div (pow_ne_zero l hu.ne') hp.ne', Real.log_pow, he] at hh
  field_simp
  linarith only [hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem peak_lower (x : Fin 4 → F) (z : Fin r → Fin 4)
    (D : Fin r → Derivation k F F)
    (hz : NormedCoords x z D) (hno : r ≤ 2 → NoTrajectory k x)
    (n : F) (hn : n ≠ 0) (hdn : ∀ j, D j n = 0)
    (hs : ∑ i, x i ^ 4 = n) (S : Set F)
    (hS : IntermediateField.adjoin ℚ S = ⊤) (hx : ∀ i, x i ∈ S)
    (l : ℕ) (hl : 0 < l) :
    ∃ c : F, c ≠ 0 ∧ ∃ a : ℝ, ∀ (w : AbsoluteValue F ℝ) (τ : ℝ),
      IsNonarchimedean w → (∀ j : ℕ, j ≠ 0 → w (j : F) = 1) →
      0 ≤ τ → (∀ y, ArithmeticLimit.Ticks τ (w y)) →
      (∀ y ∈ S, w y ≤ max 1 (w n)) → (1 < w n → τ = 0) →
      BddAbove (Values w τ D) →
      a * Real.log (w c) - max 0 (Real.log (w n)) / (l : ℝ) ≤ peak w τ D := by
  rcases wedge_bound x z D hz n hn hdn hs with hr | ⟨i, _, hi, wedge⟩
  · obtain ⟨m, hm, c, hc, frame⟩ := arc_lower x z D hz (hno hr) n hn S hS hx l
    refine ⟨c, hc, 1 / ((m : ℝ) * (l : ℝ)), ?_⟩
    intro w τ hw hq _ _ hg hinf hbd
    refine peak_of_polar_estimate w τ D (hz.values_nonempty hw τ) hbd ?_
    intro b hp hb
    obtain ⟨A, hA, htri, hdet⟩ := polar_pivot hw hr hp hb
    have hstable (j : Fin r) (y : F) (hy : w y ≤ max 1 (w n)) :
        w (Op D A j y) ≤ max 1 (w n) := by
      by_cases h : 1 < w n
      · exact (hA j y (.inl (hinf h))).trans hy
      · rw [max_eq_left (le_of_not_gt h)] at hy ⊢
        exact hA.integral hw j hy
    have hval := frame w hw hq hg A htri hstable
    rw [hdet] at hval
    exact peak_log_estimate hm hl (w.pos hb) (w.pos hn) (w.pos hc) hval
  · refine ⟨x i, hi, -3, ?_⟩
    intro w τ hw hq ht hT hg hinf hbd
    refine peak_of_polar_estimate w τ D (hz.values_nonempty hw τ) hbd ?_
    intro b hp hb
    obtain ⟨R, hR, hmax, hder⟩ := tick_polar D w τ hw hq ht hT n hn hdn x hs
      (fun j => hg _ (hx j)) hinf b hp
    have hlog := Real.log_le_log (w.pos hb) (wedge w hw b R hR hmax hder)
    rw [Real.log_pow] at hlog
    have hdiv : 0 ≤ max 0 (Real.log (w n)) / (l : ℝ) :=
      div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    norm_num at hlog
    linarith only [hlog, hdiv]
end PeakLower
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Realized (u : Ultrafilter ℕ) (A : Finset (Ultra u)) (S : Sets4) (r : ℕ) : Prop :=
  ∃ t : Track, follows u S t ∧ ∃ z : Fin r → Fin 4,
    AlgebraicIndependent (base u A) (pt u t ∘ z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Realized.le_four {u : Ultrafilter ℕ} {A : Finset (Ultra u)} {S : Sets4}
    {r : ℕ} (h : Realized u A S r) : r ≤ 4 := by
  obtain ⟨t, _, z, hz⟩ := h
  have hinj : Function.Injective z := fun _ _ e => hz.injective (congrArg (pt u t) e)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective z hinj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Realized.mono {u : Ultrafilter ℕ} {A : Finset (Ultra u)} {S : Sets4}
    {r s : ℕ} (h : Realized u A S r) (hs : s ≤ r) : Realized u A S s := by
  obtain ⟨t, ht, z, hz⟩ := h
  exact ⟨t, ht, z ∘ Fin.castLE hs, hz.comp _ (Fin.castLE_injective hs)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minimal_rank (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (S : Sets4)
    (hv : Valid u S) (hr : Rich u S) :
    ∃ (A : Finset (Ultra u)) (T : Sets4) (r : ℕ),
      Good u A ∧ Valid u T ∧ Rich u T ∧ 0 < r ∧ ¬ Realized u A T (r+1) ∧
      ∀ (B : Finset (Ultra u)) (U : Sets4),
        Good u B → Valid u U → Rich u U → Realized u B U r := by
  classical
  have hOne (B : Finset (Ultra u)) (U : Sets4) (hB : Good u B)
      (hV : Valid u U) (hR : Rich u U) : Realized u B U 1 := by
    obtain ⟨t, ht, j, hj⟩ := exists_transcendental_track u hu U hV hR B hB
    refine ⟨t, ht, fun _ => j, ?_⟩
    exact (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr hj
  let d := fun B U => Nat.findGreatest (Realized u B U) 4
  let P := fun r => ∃ (B : Finset (Ultra u)) (U : Sets4),
    Good u B ∧ Valid u U ∧ Rich u U ∧ d B U = r
  have hN : Good u {N u} := by
    refine ⟨Finset.mem_singleton_self _, ?_⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨id, Eventually.of_forall fun _ => le_rfl, rfl⟩
  have hex : ∃ r, P r := ⟨_, {N u}, S, hN, hv, hr, rfl⟩
  obtain ⟨A, T, hA, hT, hR, hd⟩ := Nat.find_spec hex
  refine ⟨A, T, d A T, hA, hT, hR, ?_, ?_, ?_⟩
  · exact Nat.le_findGreatest (by decide : 1 ≤ 4) (hOne A T hA hT hR)
  · intro h
    exact Nat.not_succ_le_self (d A T) (Nat.le_findGreatest h.le_four h)
  · intro B U hB hvU hrU
    have hmin : d A T ≤ d B U := hd.trans_le (Nat.find_min' hex ⟨B, U, hB, hvU, hrU, rfl⟩)
    have hmax : Realized u B U (d B U) :=
      Nat.findGreatest_spec (by decide : 1 ≤ 4) (hOne B U hB hvU hrU)
    exact hmax.mono hmin
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem follows_small {u : Ultrafilter ℕ} {T : Sets4} {t : Track}
    (hv : Valid u T) (ht : follows u T t) (j : Fin 4) : small u (pt u t j) := by
  refine ⟨fun n => t n j, ?_, rfl⟩
  filter_upwards [hv, ht] with n hn htn
  exact (hn _ htn).1 j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem follows_sum {u : Ultrafilter ℕ} {T : Sets4} {t : Track}
    (hv : Valid u T) (ht : follows u T t) : (∑ j, pt u t j ^ 4) = N u := by
  let X : Fin 4 → ℕ → ℚ := fun j n => (t n j : ℚ)
  have he : q u (∑ j, X j ^ 4) = q u (fun n => (n : ℚ)) := by
    apply (qeq u _ _).mpr
    filter_upwards [hv, ht] with n hn htn
    simp only [Finset.sum_apply, Pi.pow_apply, X]
    exact_mod_cast (hn _ htn).2
  simp only [map_sum, map_pow] at he
  exact he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def prior (u : Ultrafilter ℕ) (A : Finset (Ultra u)) {h : ℕ}
    (t : Fin h → Track) (j : Fin h) : Finset (Ultra u) := by
  classical
  exact A ∪ (Finset.univ.filter (· < j)).biUnion (fun i => Finset.univ.image (pt u (t i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_prior_iff {u : Ultrafilter ℕ} {A : Finset (Ultra u)} {h : ℕ}
    {t : Fin h → Track} {j : Fin h} {a : Ultra u} :
    a ∈ prior u A t j ↔ a ∈ A ∨ ∃ i < j, ∃ k, pt u (t i) k = a := by
  classical
  simp only [prior, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem good_prior {u : Ultrafilter ℕ} {A : Finset (Ultra u)} {T : Sets4}
    {h : ℕ} {t : Fin h → Track} {j : Fin h} (hA : Good u A) (hv : Valid u T)
    (ht : ∀ i < j, follows u T (t i)) : Good u (prior u A t j) := by
  refine ⟨mem_prior_iff.mpr (.inl hA.1), ?_⟩
  intro a ha
  rcases mem_prior_iff.mp ha with h | ⟨i, hi, k, rfl⟩
  · exact hA.2 _ h
  · exact follows_small hv (ht i hi) k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prior_congr {u : Ultrafilter ℕ} {A : Finset (Ultra u)} {h : ℕ}
    {t s : Fin h → Track} {j : Fin h} (ht : ∀ i < j, t i = s i) :
    prior u A t j = prior u A s j := by
  classical
  unfold prior
  apply congrArg (fun B => A ∪ B)
  apply Finset.biUnion_congr rfl
  intro i hi
  rw [ht i (Finset.mem_filter.mp hi).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_tracks (u : Ultrafilter ℕ) (A : Finset (Ultra u)) (hA : Good u A)
    (T : Sets4) (hv : Valid u T) (_hr : Rich u T) (r : ℕ)
    (hs : ∀ B : Finset (Ultra u), Good u B → Realized u B T r) (h : ℕ) :
    ∃ (t : Fin h → Track) (z : Fin h → Fin r → Fin 4),
      (∀ j, follows u T (t j)) ∧
      ∀ j, AlgebraicIndependent (base u (prior u A t j)) (pt u (t j) ∘ z j) := by
  classical
  have aux (n : ℕ) : n ≤ h → ∃ t : Fin h → Track, ∀ j : Fin h, j.val < n →
      follows u T (t j) ∧ ∃ z : Fin r → Fin 4,
        AlgebraicIndependent (base u (prior u A t j)) (pt u (t j) ∘ z) := by
    induction n with
    | zero =>
      exact fun _ => ⟨fun _ => 0, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ n ih =>
      intro hn
      let j : Fin h := ⟨n, hn⟩
      obtain ⟨t, ht⟩ := ih (Nat.le_of_succ_le hn)
      have hB : Good u (prior u A t j) := good_prior hA hv fun i hi => (ht i hi).1
      obtain ⟨s, hsT, z, hz⟩ := hs _ hB
      refine ⟨Function.update t j s, ?_⟩
      intro i hi
      have hij : i ≤ j := Nat.le_of_lt_succ hi
      have he : prior u A (Function.update t j s) i = prior u A t i :=
        prior_congr fun k hk => Function.update_of_ne (lt_of_lt_of_le hk hij).ne _ _
      rw [he]
      rcases hij.eq_or_lt with rfl | hlt
      · rw [Function.update_self]
        exact ⟨hsT, z, hz⟩
      · rw [Function.update_of_ne hlt.ne]
        exact ht i hlt
  obtain ⟨t, ht⟩ := aux h le_rfl
  choose z hz using fun i => (ht i i.isLt).2
  exact ⟨t, z, fun i => (ht i i.isLt).1, hz⟩
end Ac322
namespace Ac322
open Filter
open Erdos322 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rich_of_quartic (c : ℝ) (hc : 0 < c)
    (hfreq : {n : ℕ | (n : ℝ) ^ c < representationCount 4 n}.Infinite) :
    ∃ (u : Ultrafilter ℕ) (S : Sets4), (u : Filter ℕ) ≤ atTop ∧ Valid u S ∧ Rich u S := by
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr hfreq.cofinite_inf_principal_neBot
  have ht : (u : Filter ℕ) ≤ atTop := (hu.trans inf_le_left).trans_eq Nat.cofinite_eq_atTop
  have hu' : ∀ᶠ n : ℕ in u, (n : ℝ) ^ c < representationCount 4 n :=
    le_principal_iff.mp (hu.trans inf_le_right)
  let F (n : ℕ) := (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
  let e (n : ℕ) : (Fin 4 → Fin (n + 1)) ↪ Quad :=
    ⟨fun a i => (a i).val, fun _ _ he => funext fun i => Fin.ext (congrFun he i)⟩
  let S : Sets4 := fun n => (F n).map (e n)
  have hcard (n : ℕ) : (S n).card = representationCount 4 n := Finset.card_map _
  refine ⟨u, S, ht, ?_, ?_⟩
  · apply Eventually.of_forall
    intro n x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    exact ⟨fun i => Nat.le_of_lt_succ (a i).isLt, (Finset.mem_filter.mp ha).2.2⟩
  · obtain ⟨m, hm⟩ := exists_nat_ge (1 / c)
    have hcm : 1 ≤ c * ((m + 1 : ℕ) : ℝ) :=
      (div_le_iff₀' hc).mp (hm.trans (by exact_mod_cast Nat.le_succ m))
    refine ⟨m + 1, ?_⟩
    filter_upwards [hu', (eventually_ge_atTop 1).filter_mono ht] with n hn hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h0 : (0 : ℝ) ≤ n := zero_le_one.trans hnR
    have hpow : (n : ℝ) < (representationCount 4 n : ℝ) ^ (m + 1) := by
      calc
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (c * ((m + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hnR hcm
        _ = ((n : ℝ) ^ c) ^ (m + 1) := Real.rpow_mul_natCast h0 c _
        _ < _ := pow_lt_pow_left₀ hn (Real.rpow_nonneg h0 c) (Nat.succ_ne_zero m)
    rw [hcard]
    exact_mod_cast hpow
end Ac322
namespace Tree322
open Set
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Segment (R : X → X → Prop) (x z : X) : Set X :=
  {p | R x p ∧ R p z}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure UpTree (X : Type) [TopologicalSpace X] where
  R : X → X → Prop
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  anti : ∀ {x y}, R x y → R y x → x = y
  comp : ∀ {x y z}, R x y → R x z → R y z ∨ R z y
  meet : X → X → X
  left : ∀ x y, R x (meet x y)
  right : ∀ x y, R y (meet x y)
  least : ∀ {x y z}, R x z → R y z → R (meet x y) z
  path : ∀ {x z}, R x z → ∃ p : Path x z, Set.range p = Segment R x z
  cut : ∀ {x p z}, R x p → R p z → x ≠ p → p ≠ z →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ insert p U ∧
      ∀ y ∈ U, R y p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LeastPaths (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ a b : Y, ∃ p : Path a b, ∀ C : Set Y, IsCompact C → IsPreconnected C →
    a ∈ C → b ∈ C → Set.range p ⊆ C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def seg (a b : Y) : Set Y :=
  {y | ∀ C : Set Y, IsCompact C → IsPreconnected C → a ∈ C → b ∈ C → y ∈ C}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Covering (f : X → Y) : Prop where
  cont : Continuous f
  onto : Function.Surjective f
  op : IsOpenMap f
  cl : IsClosedMap f
  fin : ∀ y : Y, Set.Finite (f ⁻¹' {y})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Motion (Y : Type) [TopologicalSpace Y] where
  G : Set (Y ≃ₜ Y)
  ident : Homeomorph.refl Y ∈ G
  mul : ∀ {g h}, g ∈ G → h ∈ G → g.trans h ∈ G
  inv : ∀ {g}, g ∈ G → g.symm ∈ G
  recurrent : ∀ g ∈ G, ∀ x : Y, ∀ U : Set Y, IsOpen U → x ∈ U →
    ∃ n : ℕ, 0 < n ∧ g^[n] x ∈ U
end Tree322
namespace Tree322
open Set
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deepest_pair (A : UpTree X) {f : X → Y} (hf : Covering f) (a b : Y) :
    ∃ x y z : X, f x = a ∧ f y = b ∧ A.R x z ∧ A.R y z ∧
      ∀ u v p : X, f u = a → f v = b → A.R u p → A.R v p → A.R p z → p = z := by
  letI : LE X := ⟨A.R⟩
  letI : IsTrans X (· ≤ ·) := ⟨fun _ _ _ h k => A.trans h k⟩
  obtain ⟨x₀, hx₀⟩ := hf.onto a
  obtain ⟨y₀, hy₀⟩ := hf.onto b
  have hfin := (hf.fin a).prod (hf.fin b)
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := Set.Finite.exists_minimalFor
    (fun q : X × X => A.meet q.1 q.2) _ hfin ⟨(x₀, y₀), hx₀, hy₀⟩
  refine ⟨x, y, A.meet x y, hxy.1, hxy.2, A.left x y, A.right x y, ?_⟩
  intro u v p hu hv hup hvp hp
  have hz : A.R (A.meet u v) p := A.least hup hvp
  have hrev : A.R (A.meet x y) (A.meet u v) :=
    @hmin (u, v) ⟨hu, hv⟩ (A.trans hz hp)
  exact A.anti hp (A.trans hrev hz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deepest_segment [T2Space Y] (A : UpTree X) {f : X → Y} (hf : Covering f)
    {x z : X} (q : Path x z) (hq : range q = Segment A.R x z)
    {b : Y} (hdeep : ∀ p w, A.R x p → A.R p z → f w = b → A.R w p → p = z)
    {C : Set Y} (hc : IsCompact C) (hd : IsPreconnected C) (ha : f x ∈ C) (hb : b ∈ C) :
    range (q.map hf.cont) ⊆ C := by
  have hcover : range (q.map hf.cont) ⊆ C ∪ {f z} := by
    rw [Path.map_coe, Set.range_comp, hq]
    rintro _ ⟨p, hp, rfl⟩
    by_cases hxp : x = p
    · left
      rwa [← hxp]
    by_cases hpz : p = z
    · right
      exact congrArg f hpz
    left
    obtain ⟨U, ho, hxU, hcl, hU⟩ := A.cut hp.1 hp.2 hxp hpz
    have hmiss : b ∈ (f '' U)ᶜ := by
      rintro ⟨w, hw, hw'⟩
      exact hpz (hdeep p w hp.1 hp.2 hw' (hU w hw))
    have hsub : C ⊆ f '' closure U ∪ (f '' U)ᶜ := by
      intro r _
      by_cases h : r ∈ f '' U
      · exact Or.inl (image_mono subset_closure h)
      · exact Or.inr h
    obtain ⟨_, hC, ⟨w, hw, rfl⟩, hnot⟩ := isPreconnected_closed_iff.mp hd
      (f '' closure U) (f '' U)ᶜ (hf.cl _ isClosed_closure) (hf.op U ho).isClosed_compl
      hsub ⟨f x, ha, x, subset_closure hxU, rfl⟩ ⟨b, hb, hmiss⟩
    rcases hcl hw with he | he
    · rwa [← he]
    · exact (hnot ⟨w, he, rfl⟩).elim
  have hqcon := isPreconnected_range (q.map hf.cont).continuous
  obtain ⟨v, _, hv, he⟩ := isPreconnected_closed_iff.mp hqcon C {f z}
    hc.isClosed isClosed_singleton hcover
    ⟨f x, (q.map hf.cont).source_mem_range, ha⟩
    ⟨f z, (q.map hf.cont).target_mem_range, rfl⟩
  have hz : f z ∈ C := (mem_singleton_iff.mp he) ▸ hv
  exact hcover.trans (union_subset (Subset.refl _) (singleton_subset_iff.mpr hz))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem least_paths [T2Space X] [T2Space Y] (A : UpTree X) {f : X → Y}
    (hf : Covering f) : LeastPaths Y := by
  intro a b
  obtain ⟨x, y, z, rfl, rfl, hx, hy, hdeep⟩ := deepest_pair A hf a b
  obtain ⟨q, hq⟩ := A.path hx
  obtain ⟨r, hr⟩ := A.path hy
  refine ⟨(q.map hf.cont).trans (r.map hf.cont).symm, ?_⟩
  intro C hc hd ha hb
  rw [Path.trans_range, Path.symm_range]
  exact union_subset
    (deepest_segment A hf q hq
      (fun p w hp h' hw hw' => hdeep x w p rfl hw hp hw' h') hc hd ha hb)
    (deepest_segment A hf r hr
      (fun p w hp h' hw hw' => hdeep w y p hw rfl hw' hp h') hc hd hb ha)
end Tree322
namespace Tree322
open Set
variable {Y : Type} [TopologicalSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seg_left (a b : Y) : a ∈ seg a b :=
  fun _ _ _ ha _ => ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seg_right (a b : Y) : b ∈ seg a b :=
  fun _ _ _ _ hb => hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seg_symm (a b : Y) : seg a b = seg b a := by
  apply Subset.antisymm
  · exact fun _ hx C hc hd hb ha => hx C hc hd ha hb
  · exact fun _ hx C hc hd ha hb => hx C hc hd hb ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_path (h : LeastPaths Y) (a b : Y) :
    ∃ γ : Path a b, range γ = seg a b := by
  obtain ⟨γ, hγ⟩ := h a b
  refine ⟨γ, Subset.antisymm ?_ ?_⟩
  · exact fun _ hx C hc hd ha hb => hγ C hc hd ha hb hx
  · exact fun _ hx => hx (range γ) (isCompact_range γ.continuous)
      (isPreconnected_range γ.continuous) γ.source_mem_range γ.target_mem_range
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_compact (h : LeastPaths Y) (a b : Y) : IsCompact (seg a b) := by
  obtain ⟨γ, hγ⟩ := h.seg_path a b
  rw [← hγ]
  exact isCompact_range γ.continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_conn (h : LeastPaths Y) (a b : Y) : IsPreconnected (seg a b) := by
  obtain ⟨γ, hγ⟩ := h.seg_path a b
  rw [← hγ]
  exact isPreconnected_range γ.continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_tri (h : LeastPaths Y) (a b c : Y) :
    seg a b ⊆ seg a c ∪ seg c b := by
  intro x hx
  exact hx _ ((h.seg_compact a c).union (h.seg_compact c b))
    ((h.seg_conn a c).union c (seg_right a c) (seg_left c b) (h.seg_conn c b))
    (Or.inl (seg_left a c)) (Or.inr (seg_right c b))
variable [T2Space Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_antisymm (h : LeastPaths Y) {a p q : Y}
    (hq : q ∈ seg a p) (hp : p ∈ seg a q) : q = p := by
  obtain ⟨γ, _⟩ := h a p
  have hc : IsCompact (γ ⁻¹' {p}) :=
    (isClosed_singleton.preimage γ.continuous).isCompact
  obtain ⟨t, ht⟩ := hc.exists_isLeast ⟨1, γ.target⟩
  obtain ⟨s, hst, hs⟩ := hq (γ '' Iic t) (isClosed_Iic.isCompact.image γ.continuous)
    (isPreconnected_Iic.image γ γ.continuous.continuousOn)
    ⟨0, t.property.1, γ.source⟩ ⟨t, self_mem_Iic, ht.1⟩
  obtain ⟨r, hrs, hr⟩ := hp (γ '' Iic s) (isClosed_Iic.isCompact.image γ.continuous)
    (isPreconnected_Iic.image γ γ.continuous.continuousOn)
    ⟨0, s.property.1, γ.source⟩ ⟨s, self_mem_Iic, hs⟩
  have htr : t ≤ r := ht.2 hr
  have hsr : s = r := le_antisymm (le_trans hst htr) hrs
  exact hs.symm.trans ((congrArg γ hsr).trans hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_split (h : LeastPaths Y) {a b p : Y} (hp : p ∈ seg a b) :
    seg a p ∩ seg p b = {p} := by
  apply Subset.antisymm
  · rintro q ⟨ha, hb⟩
    rcases h.seg_tri a b q hp with hq | hq
    · exact h.seg_antisymm ha hq
    · rw [seg_symm p b] at hb
      rw [seg_symm q b] at hq
      exact h.seg_antisymm hb hq
  · exact singleton_subset_iff.mpr ⟨seg_right a p, seg_left p b⟩
end Tree322
namespace Tree322
open Set
variable {Y : Type} [TopologicalSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_sub (h : LeastPaths Y) {a b p q : Y}
    (hp : p ∈ seg a b) (hq : q ∈ seg a b) : seg p q ⊆ seg a b :=
  fun _ hx => hx _ (h.seg_compact a b) (h.seg_conn a b) hp hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.seg_map (h : LeastPaths Y) (g : Y ≃ₜ Y) (a b : Y) :
    g '' (seg a b) = seg (g a) (g b) := by
  have sub (k : Y ≃ₜ Y) (u v : Y) : seg (k u) (k v) ⊆ k '' (seg u v) :=
    fun _ hx => hx _ ((h.seg_compact u v).image k.continuous)
      ((h.seg_conn u v).image k k.continuous.continuousOn)
      ⟨u, seg_left u v, rfl⟩ ⟨v, seg_right u v, rfl⟩
  refine Subset.antisymm ?_ (sub g a b)
  rintro _ ⟨x, hx, rfl⟩
  have hm := sub g.symm (g a) (g b)
  rw [g.symm_apply_apply, g.symm_apply_apply] at hm
  obtain ⟨y, hy, rfl⟩ := hm hx
  rwa [g.apply_symm_apply]
variable [T2Space Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.median (h : LeastPaths Y) (a b c : Y) :
    ∃! x, x ∈ seg a b ∧ x ∈ seg b c ∧ x ∈ seg c a := by
  obtain ⟨x, xab, xac, xcb⟩ := isPreconnected_closed_iff.mp (h.seg_conn a b)
    (seg a c) (seg c b) (h.seg_compact a c).isClosed (h.seg_compact c b).isClosed
    (h.seg_tri a b c) ⟨a, seg_left a b, seg_left a c⟩ ⟨b, seg_right a b, seg_right c b⟩
  refine ⟨x, ⟨xab, (seg_symm c b) ▸ xcb, (seg_symm a c) ▸ xac⟩, ?_⟩
  rintro y ⟨yab, ybc, yca⟩
  have both {d e : Y} (hx : x ∈ seg d e) (hd : y ∈ seg d x) (he : y ∈ seg x e) :
      y = x :=
    mem_singleton_iff.mp ((h.seg_split hx).subset ⟨hd, he⟩)
  rcases h.seg_tri a b x yab with ha | hb
  · rcases h.seg_tri b c x ybc with hb | hc
    · rw [seg_symm b x] at hb
      exact both xab ha hb
    · exact both xac ha hc
  · rcases h.seg_tri c a x yca with hc | ha
    · exact both xcb hc hb
    · rw [seg_symm x a] at ha
      exact both xab ha hb
end Tree322
namespace Tree322
open Set
variable {Y : Type} [TopologicalSpace Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def medianHull (S : Set Y) : Set Y :=
  {p | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, p ∈ seg a b ∧ p ∈ seg b c ∧ p ∈ seg c a}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.maps_medianHull (h : LeastPaths Y) {S : Set Y} {g : Y ≃ₜ Y}
    (hg : MapsTo g S S) : MapsTo g (medianHull S) (medianHull S) := by
  rintro p ⟨a, ha, b, hb, c, hc, hab, hbc, hca⟩
  have transport {u v : Y} (hp : p ∈ seg u v) : g p ∈ seg (g u) (g v) := by
    rw [← h.seg_map]
    exact ⟨p, hp, rfl⟩
  exact ⟨g a, hg ha, g b, hg hb, g c, hg hc, transport hab, transport hbc, transport hca⟩
variable [T2Space Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.finite_medianHull (h : LeastPaths Y) {S : Set Y} (hf : S.Finite) :
    (medianHull S).Finite := by
  choose m hm using fun a b c => (h.median a b c).exists
  refine ((hf.prod (hf.prod hf)).image (fun t => m t.1 t.2.1 t.2.2)).subset ?_
  rintro p ⟨a, ha, b, hb, c, hc, hp⟩
  exact ⟨(a, b, c), ⟨ha, hb, hc⟩, (h.median a b c).unique (hm a b c) hp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.extend_crossing (h : LeastPaths Y) {u v a p : Y}
    (hu : u ≠ p) (ha : u ∈ seg p a) (hp : p ∈ seg u v) : p ∈ seg a v := by
  rcases h.seg_tri u v a hp with hpa | hpa
  · rw [seg_symm p a] at ha
    rw [seg_symm u a] at hpa
    exact (hu (h.seg_antisymm ha hpa)).elim
  · exact hpa
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.medianHull_closed (h : LeastPaths Y) (S : Set Y) :
    ∀ a ∈ medianHull S, ∀ b ∈ medianHull S, ∀ c ∈ medianHull S,
      ∀ p, p ∈ seg a b → p ∈ seg b c → p ∈ seg c a → p ∈ medianHull S := by
  intro a ha b hb c hc p hab hbc hca
  by_cases h₁ : a = p
  · exact h₁ ▸ ha
  by_cases h₂ : b = p
  · exact h₂ ▸ hb
  by_cases h₃ : c = p
  · exact h₃ ▸ hc
  have outward {u : Y} (hu : u ∈ medianHull S) : ∃ d ∈ S, u ∈ seg p d := by
    obtain ⟨d, hd, e, he, _, _, hde, _⟩ := hu
    rcases h.seg_tri d e p hde with hpd | hpe
    · exact ⟨d, hd, (seg_symm d p) ▸ hpd⟩
    · exact ⟨e, he, hpe⟩
  have extend {u v d e : Y} (hu : u ≠ p) (hv : v ≠ p)
      (hd : u ∈ seg p d) (he : v ∈ seg p e) (hp : p ∈ seg u v) : p ∈ seg d e := by
    have hdv := h.extend_crossing hu hd hp
    rw [seg_symm d v] at hdv
    rw [seg_symm d e]
    exact h.extend_crossing hv he hdv
  obtain ⟨d, hd, had⟩ := outward ha
  obtain ⟨e, he, hbe⟩ := outward hb
  obtain ⟨f, hf, hcf⟩ := outward hc
  exact ⟨d, hd, e, he, f, hf, extend h₁ h₂ had hbe hab, extend h₂ h₃ hbe hcf hbc,
    extend h₃ h₁ hcf had hca⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.finite_median_hull (h : LeastPaths Y) (A : Motion Y) (x : Y)
    (hf : Set.Finite {y | ∃ g ∈ A.G, g x = y}) :
    ∃ S : Set Y, S.Finite ∧ S.Nonempty ∧ (∀ g ∈ A.G, MapsTo g S S) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ p, p ∈ seg a b → p ∈ seg b c → p ∈ seg c a → p ∈ S) := by
  let O := {y | ∃ g ∈ A.G, g x = y}
  have hx : x ∈ O := ⟨Homeomorph.refl Y, A.ident, rfl⟩
  refine ⟨medianHull O, h.finite_medianHull hf, ?_, ?_, h.medianHull_closed O⟩
  · exact ⟨x, x, hx, x, hx, x, hx, seg_left x x, seg_left x x, seg_left x x⟩
  · intro g hg
    apply h.maps_medianHull
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k.trans g, A.mul hk hg, rfl⟩
end Tree322
namespace Tree322
open Set
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.prune_leaf (h : LeastPaths Y) (T : Set Y)
    (hf : T.Finite) (hne : T.Nonempty) :
    ∃ x ∈ T, ∀ p ∈ T, ∀ q ∈ T, x ∈ seg p q → x = p ∨ x = q := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx, hmax⟩ := hf.exists_maximalFor (seg a) T ⟨a, ha⟩
  have tip (u : Y) (hu : u ∈ T) (hxu : x ∈ seg a u) : x = u := by
    have hsub : seg a x ⊆ seg a u := h.seg_sub (seg_left a u) hxu
    have hback : seg a u ⊆ seg a x := hmax hu hsub
    exact h.seg_antisymm hxu (hback (seg_right a u))
  refine ⟨x, hx, ?_⟩
  intro p hp q hq hxq
  rcases h.seg_tri p q a hxq with hp' | hq'
  · rw [seg_symm p a] at hp'
    exact Or.inl (tip p hp hp')
  · exact Or.inr (tip q hq hq')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.pair_exists (h : LeastPaths Y) (A : Motion Y) (S : Set Y)
    (hf : S.Finite) (hne : S.Nonempty) (hi : ∀ g ∈ A.G, Set.MapsTo g S S)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ x, x ∈ seg a b → x ∈ seg b c →
      x ∈ seg c a → x ∈ S) :
    ∃ a b : Y, ∀ g ∈ A.G, (g a = a ∧ g b = b) ∨ (g a = b ∧ g b = a) := by
  let F : Set (Set Y) := {T | T ⊆ S ∧ T.Nonempty ∧ (∀ g ∈ A.G, Set.MapsTo g T T) ∧
    ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ x, x ∈ seg a b → x ∈ seg b c →
      x ∈ seg c a → x ∈ T}
  have hF : F.Finite := hf.powerset.subset (fun _ ht => ht.1)
  obtain ⟨T, ⟨hts, htn, hti, htc⟩, hmin⟩ :=
    hF.exists_minimal ⟨S, Subset.rfl, hne, hi, hc⟩
  let R : Set Y := {x | x ∈ T ∧ ∃ p ∈ T, ∃ q ∈ T, x ∈ seg p q ∧ x ≠ p ∧ x ≠ q}
  have hrt : R ⊆ T := fun _ hx => hx.1
  have hem : ¬ R.Nonempty := by
    intro hr
    have hrf : R ∈ F := by
      refine ⟨hrt.trans hts, hr, ?_, ?_⟩
      · rintro g hg x ⟨hx, p, hp, q, hq, hpq, hxp, hxq⟩
        have hm := hti g hg
        refine ⟨hm hx, g p, hm hp, g q, hm hq, ?_, g.injective.ne hxp, g.injective.ne hxq⟩
        rw [← h.seg_map g p q]
        exact ⟨x, hpq, rfl⟩
      · intro a ha b hb c hc' x hab hbc hca
        by_cases hxa : x = a
        · exact hxa.symm ▸ ha
        by_cases hxb : x = b
        · exact hxb.symm ▸ hb
        exact ⟨htc a ha.1 b hb.1 c hc'.1 x hab hbc hca, a, ha.1, b, hb.1, hab, hxa, hxb⟩
    have htr : T ⊆ R := hmin hrf hrt
    obtain ⟨x, hx, hleaf⟩ := h.prune_leaf T (hf.subset hts) htn
    obtain ⟨_, p, hp, q, hq, hpq, hxp, hxq⟩ := htr hx
    exact (hleaf p hp q hq hpq).elim hxp hxq
  have ends {x p q : Y} (hx : x ∈ T) (hp : p ∈ T) (hq : q ∈ T)
      (hxq : x ∈ seg p q) : x = p ∨ x = q := by
    by_cases hxp : x = p
    · exact Or.inl hxp
    right
    by_contra hn
    exact hem ⟨x, hx, p, hp, q, hq, hxq, hxp, hn⟩
  obtain ⟨a, ha⟩ := htn
  by_cases hother : ∃ b ∈ T, a ≠ b
  · obtain ⟨b, hb, hab⟩ := hother
    have cover (c : Y) (hc' : c ∈ T) : c = a ∨ c = b := by
      obtain ⟨x, ⟨xab, xbc, xca⟩, _⟩ := h.median a b c
      have hx := htc a ha b hb c hc' x xab xbc xca
      rcases ends hx ha hb xab with rfl | rfl
      · exact Or.inl ((ends hx hb hc' xbc).resolve_left hab).symm
      · exact Or.inr ((ends hx hc' ha xca).resolve_right hab.symm).symm
    refine ⟨a, b, ?_⟩
    intro g hg
    have hne' := g.injective.ne hab
    rcases cover (g a) (hti g hg ha) with hga | hga <;>
      rcases cover (g b) (hti g hg hb) with hgb | hgb
    · exact (hne' (hga.trans hgb.symm)).elim
    · exact Or.inl ⟨hga, hgb⟩
    · exact Or.inr ⟨hga, hgb⟩
    · exact (hne' (hga.trans hgb.symm)).elim
  · refine ⟨a, a, ?_⟩
    intro g hg
    have hga : g a = a := by
      by_contra hn
      exact hother ⟨g a, hti g hg ha, fun heq => hn heq.symm⟩
    exact Or.inl ⟨hga, hga⟩
end Tree322
namespace Tree322
open Set
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.flip_recurrent (h : LeastPaths Y) (A : Motion Y)
    {g : Y ≃ₜ Y} (hg : g ∈ A.G) {a x : Y} (ha : g a = a)
    (hx : g x ∈ seg a x) : g x = x := by
  have hm : MapsTo g (seg a x) (seg a (g x)) := by
    intro z hz
    have hi : g z ∈ g '' seg a x := ⟨z, hz, rfl⟩
    rwa [h.seg_map, ha] at hi
  have hs : MapsTo g (seg a x) (seg a x) :=
    fun _ hz => h.seg_sub (seg_left a x) hx (hm hz)
  apply h.seg_antisymm hx
  by_contra he
  obtain ⟨n, hn, hr⟩ := A.recurrent g hg x (seg a (g x))ᶜ
    (h.seg_compact a (g x)).isClosed.isOpen_compl he
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    rw [Function.iterate_succ_apply'] at hr
    exact hr (hm (hs.iterate k (seg_right a x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.flip_stabilizer (h : LeastPaths Y) (A : Motion Y)
    {g : Y ≃ₜ Y} (hg : g ∈ A.G) {a b x : Y} (ha : g a = a) (hb : g b = b)
    (hx : x ∈ seg a b) : g x = x := by
  have hix : g x ∈ g '' seg a b := ⟨x, hx, rfl⟩
  rw [h.seg_map, ha, hb] at hix
  rcases h.seg_tri a b x hix with hl | hr
  · exact h.flip_recurrent A hg ha hl
  · rw [seg_symm x b] at hr
    exact h.flip_recurrent A hg hb hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.flip_cut (h : LeastPaths Y) {a b x y : Y}
    (hy : y ∈ seg a b) (hx : x ∈ seg a y) (c : Y) :
    x ∈ seg a c ∨ y ∈ seg b c := by
  rcases h.seg_tri a b c hy with hl | hr
  · exact Or.inl (h.seg_sub (seg_left a c) hl hx)
  · rw [seg_symm c b] at hr
    exact Or.inr hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.flip_cut_eq (h : LeastPaths Y) {a b x y : Y}
    (hy : y ∈ seg a b) (hx : x ∈ seg a y)
    (hc : ∀ c : Y, x ∈ seg b c ∨ y ∈ seg a c) : x = y := by
  rcases h.seg_tri a b x hy with hl | hr
  · exact h.seg_antisymm hx hl
  rw [seg_symm x b] at hr
  have hs : seg x y ⊆ {x} ∪ ({y} : Set Y) := by
    intro c hxy
    rcases hc c with hxc | hyc
    · exact Or.inl (h.seg_antisymm (h.seg_sub (seg_right b x) hr hxy) hxc)
    · exact Or.inr (h.seg_antisymm (h.seg_sub hx (seg_right a y) hxy) hyc)
  obtain ⟨z, _, hz, hz'⟩ := isPreconnected_closed_iff.mp (h.seg_conn x y)
    {x} {y} isClosed_singleton isClosed_singleton hs
    ⟨x, seg_left x y, rfl⟩ ⟨y, seg_right x y, rfl⟩
  exact (mem_singleton_iff.mp hz).symm.trans (mem_singleton_iff.mp hz')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.flip_fixed (h : LeastPaths Y) (g : Y ≃ₜ Y) {a b : Y}
    (ha : g a = b) (hb : g b = a) : ∃ x ∈ seg a b, g x = x := by
  let side (u v : Y) : Set Y := ⋂ c : Y, seg u c ∪ g ⁻¹' seg v c
  have closed (u v : Y) : IsClosed (side u v) :=
    isClosed_iInter fun c => (h.seg_compact u c).isClosed.union
      ((h.seg_compact v c).isClosed.preimage g.continuous)
  have start (u v : Y) : u ∈ side u v :=
    mem_iInter.mpr fun c => Or.inl (seg_left u c)
  have maps {x : Y} (hx : x ∈ seg a b) : g x ∈ seg a b := by
    have hi : g x ∈ g '' seg a b := ⟨x, hx, rfl⟩
    rwa [h.seg_map, ha, hb, seg_symm b a] at hi
  have cover : seg a b ⊆ side a b ∪ side b a := by
    intro x hx
    have hy := maps hx
    rcases h.seg_tri a b (g x) hx with hl | hr
    · exact Or.inl (mem_iInter.mpr (h.flip_cut hy hl))
    · rw [seg_symm a b] at hy
      rw [seg_symm (g x) b] at hr
      exact Or.inr (mem_iInter.mpr (h.flip_cut hy hr))
  obtain ⟨x, hx, hl, hr⟩ := isPreconnected_closed_iff.mp (h.seg_conn a b)
    (side a b) (side b a) (closed a b) (closed b a) cover
    ⟨a, seg_left a b, start a b⟩ ⟨b, seg_right a b, start b a⟩
  refine ⟨x, hx, Eq.symm ?_⟩
  have hy := maps hx
  rcases h.seg_tri a b (g x) hx with hxl | hxr
  · exact h.flip_cut_eq hy hxl (mem_iInter.mp hr)
  · rw [seg_symm a b] at hy
    rw [seg_symm (g x) b] at hxr
    exact h.flip_cut_eq hy hxr (mem_iInter.mp hl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LeastPaths.pair_fixed (h : LeastPaths Y) (A : Motion Y) (a b : Y)
    (hf : ∀ g ∈ A.G, (g a = a ∧ g b = b) ∨ (g a = b ∧ g b = a)) :
    ∃ y : Y, ∀ g ∈ A.G, g y = y := by
  by_cases hs : ∃ g ∈ A.G, g a = b ∧ g b = a
  · obtain ⟨g, hg, ha, hb⟩ := hs
    obtain ⟨x, hx, hfix⟩ := h.flip_fixed g ha hb
    refine ⟨x, ?_⟩
    intro k hk
    rcases hf k hk with ⟨hka, hkb⟩ | ⟨hka, hkb⟩
    · exact h.flip_stabilizer A hk hka hkb hx
    · have he := h.flip_stabilizer A (A.mul hg hk)
        ((congrArg k ha).trans hkb) ((congrArg k hb).trans hka) hx
      change k (g x) = x at he
      rwa [hfix] at he
  · refine ⟨a, ?_⟩
    intro g hg
    exact ((hf g hg).resolve_right (fun he => hs ⟨g, hg, he⟩)).1
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tree_fixed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (T : UpTree X) {f : X → Y} (hf : Covering f)
    (A : Motion Y) (x : Y) (hx : Set.Finite {y | ∃ g ∈ A.G, g x = y}) :
    ∃ y : Y, ∀ g ∈ A.G, g y = y := by
  have h := least_paths T hf
  obtain ⟨S, hs, hn, hi, hc⟩ := h.finite_median_hull A x hx
  obtain ⟨a, b, ha⟩ := h.pair_exists A S hs hn hi hc
  exact h.pair_fixed A a b ha
end Tree322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Idx (b h r : ℕ) := Fin b ⊕ (Fin h × Fin r)
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Frame (E : Type) [Field E] [CharZero E] (b h r : ℕ) :=
  Idx b h r → Derivation ℚ E E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def absRows (δ : Frame E b h r) (y : Idx b h r → E) :
    Matrix (Idx b h r) (Idx b h r) E :=
  Matrix.of fun i j => (y i)⁻¹ * δ j (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockRows (δ : Frame E b h r) (j : Fin h) (y : Fin r → E) :
    Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i a => (y i)⁻¹ * δ (.inr (j,a)) (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Pay (δ : Frame E b h r) (j : Fin h) (w : AbsoluteValue E ℝ) (τ t : ℝ) : Prop :=
  ∃ y : Fin r → E, (∀ i, τ = 0 ∨ w (y i) = 1) ∧
    (∀ i k a, k ≠ j → δ (.inr (k,a)) (y i) = 0) ∧
    (blockRows δ j y).det ≠ 0 ∧ t ≤ Real.log (w (blockRows δ j y).det)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Lp (w : AbsoluteValue E ℝ) (n : E) := max 0 (Real.log (w n))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Dual (δ : Frame E b h r) (t : Idx b h r → E) : Prop :=
  ∀ i j, δ i (t j) = if i = j then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Still (δ : Frame E b h r) (x : E) : Prop :=
  ∀ j a, δ (.inr (j,a)) x = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Compare (δ : Frame E b h r) (w : AbsoluteValue E ℝ) (n : E) (d : ℕ) (x : E) : Prop :=
  ∃ y : E, Still δ y ∧ w (x-y)^d * w n ≤ w x ^ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasRatios (δ : Frame E b h r) (u : Ultrafilter ℕ) (e : E →+* Ultra u)
    (m : ℕ → ℕ) (x : E) : Prop :=
  ∃ a b a' b' : E, x = a / b ∧ Still δ a' ∧ Still δ b' ∧
    near u m (e a) (e a') ∧ near u m (e b) (e b')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Match {k F : Type} [Field k] [Field F] [Algebra k F]
    (δ : Frame E b h r) (j : Fin h) (i : F →+* E) (D : Fin r → Derivation k F F) : Prop :=
  (∀ a x, δ (.inr (j,a)) (i x) = i (D a x)) ∧
  ∀ k a x, k ≠ j → δ (.inr (k,a)) (i x) = 0
end
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rigidity : Prop :=
  ∀ {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Countable F] [Algebra k F]
    (u : Ultrafilter ℕ) (_ : F →+* Ultra u)
    (x : Fin 4 → F) {r : ℕ} (_ : r ≤ 2) (z : Fin r → Fin 4),
    IsTranscendenceBasis k (x ∘ z) →
    IntermediateField.adjoin k (Set.range x) = ⊤ →
    ∀ n : k, n ≠ 0 → (∑ i, x i ^ 4) = algebraMap k F n → NoTrajectory k x
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Prepared (δ : Frame E b h r) (j : Fin h) (u : Ultrafilter ℕ) (e : E →+* Ultra u)
    (n : E) (m : ℕ → ℕ) : Prop :=
  ∃ (k F : Type) (_ : Field k) (_ : CharZero k) (_ : Field F) (_ : CharZero F)
    (_ : Algebra k F) (i : F →+* E) (x : Fin 4 → F) (z : Fin r → Fin 4)
    (D : Fin r → Derivation k F F) (a : k),
    i (algebraMap k F a) = n ∧
    (∑ j, x j ^ 4) = algebraMap k F a ∧
    IsTranscendenceBasis k (x ∘ z) ∧
    IntermediateField.adjoin k (Set.range x) = ⊤ ∧
    IntermediateField.adjoin ℚ {y | small u (e (i y))} = ⊤ ∧
    (∀ l, small u (e (i (x l)))) ∧
    NormedCoords x z D ∧ Match δ j i D ∧
    ∀ y, HasRatios δ u e m (i y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem value_near_peak {S : Set ℝ} (hne : S.Nonempty) {p ε : ℝ} (hε : 0 < ε)
    (hb : BddAbove S → p ≤ sSup S) : ∃ s ∈ S, p - ε ≤ s := by
  by_contra! hm
  have hh : ∀ s ∈ S, s ≤ p - ε := fun s hs => (hm _ hs).le
  exact (not_le.mpr (sub_lt_self p hε)) ((hb ⟨p-ε, hh⟩).trans (csSup_le hne hh))
end
end Ac322
namespace Ac322
noncomputable section
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
    {δ : Frame E b h r} {j : Fin h}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem pay_shift {w : AbsoluteValue E ℝ} {n : E} {d : ℕ} (hd : 0 < d)
    (hn : 1 < w n) (x : Fin r → E)
    (hx : ∀ l k a, k ≠ j → δ (.inr (k,a)) (x l) = 0)
    (hb : (blockRows δ j x).det ≠ 0)
    (hc : ∀ l, Compare δ w n d (x l)) :
    Pay δ j w 0 (Real.log (w (blockRows δ j x).det) + (r : ℝ) / d * Lp w n) := by
  choose y hy hcmp using hc
  let z : Fin r → E := fun l => x l - y l
  have hx0 (l : Fin r) : x l ≠ 0 := by
    intro he
    apply hb
    exact Matrix.det_eq_zero_of_row_eq_zero l (fun a => by simp [blockRows, he])
  have hz0 (l : Fin r) : z l ≠ 0 := by
    intro he
    have heq : x l = y l := sub_eq_zero.mp he
    apply hb
    exact Matrix.det_eq_zero_of_row_eq_zero l (fun a => by simp [blockRows, heq, hy l j a])
  let q : Fin r → E := fun l => x l / z l
  have hq (l : Fin r) : q l ≠ 0 := div_ne_zero (hx0 l) (hz0 l)
  have hp : (∏ l, q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ => hq l)
  have hdet : (blockRows δ j z).det = (∏ l, q l) * (blockRows δ j x).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext l a
    change (z l)⁻¹ * δ (.inr (j,a)) (z l) =
      (x l / z l) * ((x l)⁻¹ * δ (.inr (j,a)) (x l))
    have he : δ (.inr (j,a)) (z l) = δ (.inr (j,a)) (x l) := by
      rw [show z l = x l - y l from rfl, map_sub, hy l j a, sub_zero]
    rw [he, div_eq_mul_inv, mul_comm (x l), mul_assoc, ← mul_assoc (x l),
      mul_inv_cancel₀ (hx0 l), one_mul]
  have hg (l : Fin r) : Lp w n / d ≤ Real.log (w (q l)) := by
    have ht : w n ≤ (w (q l)) ^ d := by
      unfold q
      rw [map_div₀, div_pow, le_div_iff₀ (pow_pos (w.pos (hz0 l)) d), mul_comm]
      exact hcmp l
    rw [Lp, max_eq_right (Real.log_nonneg hn.le), div_le_iff₀ (Nat.cast_pos.mpr hd),
      mul_comm, ← Real.log_pow]
    exact Real.log_le_log (zero_lt_one.trans hn) ht
  refine ⟨z, fun _ => Or.inl rfl, ?_, ?_, ?_⟩
  · intro l k a hkj
    rw [show z l = x l - y l from rfl, map_sub, hx l k a hkj, hy l k a, sub_zero]
  · rw [hdet]
    exact mul_ne_zero hp hb
  · rw [hdet, map_mul, Real.log_mul (w.pos hp).ne' (w.pos hb).ne', map_prod,
      Real.log_prod (fun l _ => (w.pos (hq l)).ne'), add_comm]
    refine add_le_add ?_ le_rfl
    calc
      _ = ∑ _ : Fin r, Lp w n / d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := Finset.sum_le_sum (fun l _ => hg l)
variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero F]
    {D : Fin r → Derivation k F F} {i : F →+* E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pay_of_compare {w : AbsoluteValue E ℝ} {τ : ℝ} {n : E} {d : ℕ}
    (hw : IsNonarchimedean w) (hd : 0 < d) (hinf : 1 < w n → τ = 0)
    (hmatch : Match δ j i D) (hc : 1 < w n → ∀ x : F, Compare δ w n d (i x))
    {s : ℝ} (hs : s ∈ Values (w.comp i.injective) τ D) :
    Pay δ j w τ (s + (r : ℝ) / (d : ℝ) * Lp w n) := by
  clear hw
  obtain ⟨u, hu, hdet, hs⟩ := hs
  let x : Fin r → E := fun l => i (u l)
  have hx (l k a) (hkj : k ≠ j) : δ (.inr (k,a)) (x l) = 0 :=
    hmatch.2 k a (u l) hkj
  have he : (blockRows δ j x).det = i (rows D u).det := by
    rw [i.map_det]
    congr 1
    ext l a
    change (i (u l))⁻¹ * δ (.inr (j,a)) (i (u l)) = i ((u l)⁻¹ * D a (u l))
    rw [hmatch.1, map_mul, map_inv₀]
  have hb : (blockRows δ j x).det ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff i i.injective).mpr hdet
  have hs' : Real.log (w (blockRows δ j x).det) = s := by
    rw [he]
    exact hs
  rw [← hs']
  by_cases hn : 1 < w n
  · rw [hinf hn]
    exact pay_shift hd hn x hx hb (fun l => hc hn (u l))
  · rw [Lp, max_eq_left (Real.log_nonpos (w.nonneg n) (le_of_not_gt hn)), mul_zero,
      (add_zero)]
    exact ⟨x, hu, hx, hb, le_rfl⟩
end
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
variable {E : Type} [Field E] [CharZero E] {V : Type} [MeasurableSpace V]
    {b h r : ℕ} {δ : Frame E b h r}
    {G : GloballyValuedField E V} {τ : V → ℝ} {u : Ultrafilter ℕ}
    {e : E →+* Ultra u} {n : E} {m : ℕ → ℕ} {d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bound.compare (H : Bound G τ u e n m d) (hd : 0 < d)
    (v : V) (hv : 1 < G.abs v n) {x : E} (hx : HasRatios δ u e m x) :
    Compare δ (G.abs v) n d x := by
  let w := G.abs v
  have hz : Compare δ w n d 0 := by
    refine ⟨0, fun _ _ => map_zero _, ?_⟩
    simp [zero_pow hd.ne']
  obtain ⟨a, c, a', c', rfl, sa, sc, ha, hc⟩ := hx
  by_cases za : a = 0
  · rw [za, zero_div]
    exact hz
  by_cases zc : c = 0
  · rw [zc, div_zero]
    exact hz
  have gain := (H.gain v hv).2
  have ga := gain a a' ha
  have gc := gain c c' hc
  have same (t t' : E) (ht : t ≠ 0) (hg : w (t - t') ^ d * w n ≤ w t ^ d) :
      w t' = w t := by
    have small : w (t - t') < w t := by
      by_contra! hle
      exact (lt_mul_of_one_lt_right (pow_pos (w.pos ht) d) hv).not_ge
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w.nonneg _) hle d) (w.nonneg n)).trans hg)
    have small' : w (t' - t) < w t := by rw [w.map_sub]; exact small
    simpa only [sub_add_cancel] using
      (G.nonarch v).add_eq_right_of_lt w.map_neg small'
  have ec := same c c' zc gc
  have zc' : c' ≠ 0 := by
    intro he
    rw [he, map_zero] at ec
    exact (w.pos zc).ne ec
  have eq : w (a' / c') = w (a / c) := by
    rw [map_div₀, map_div₀, same a a' za ga, ec]
  refine ⟨a' / c', ?_, ?_⟩
  · intro j i
    rw [Derivation.leibniz_div_const _ _ _ (sc j i), sa j i, smul_zero]
  change w (a / c - a' / c') ^ d * w n ≤ w (a / c) ^ d
  have cross : (a / c - a' / c') * c = (a - a') + -(a' / c' * (c - c')) := by
    rw [sub_mul, div_mul_cancel₀ _ zc, mul_sub, div_mul_cancel₀ _ zc']
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos (w.pos zc) d)).mp
  rw [mul_right_comm, ← mul_pow, ← map_mul, cross, ← mul_pow, ← map_mul, div_mul_cancel₀ _ zc]
  rcases le_max_iff.mp (G.nonarch v (a - a') (-(a' / c' * (c - c')))) with hl | hr
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w.nonneg _) hl d) (w.nonneg n)).trans ga
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w.nonneg _) hr d) (w.nonneg n)).trans ?_
    rw [w.map_neg, map_mul, eq, mul_pow, mul_assoc]
    calc
      _ ≤ w (a / c) ^ d * w c ^ d :=
        mul_le_mul_of_nonneg_left gc (pow_nonneg (w.nonneg _) _)
      _ = _ := by rw [← mul_pow, ← map_mul, div_mul_cancel₀ _ zc]
end Ac322
namespace Ac322
open Filter MeasureTheory Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Transcendence.Fields
noncomputable section
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem coordDual {t : Idx b h r → E} (ht : IsTranscendenceBasis ℚ t) :
    Dual (fun i => ((kaehlerBasis ht).coord i).compDer (KaehlerDifferential.D ℚ E)) t := by
  intro i j
  change (kaehlerBasis ht).repr (KaehlerDifferential.D ℚ E (t j)) i = _
  rw [← kaehlerBasis_apply ht, Module.Basis.repr_self_apply]
  by_cases e : i = j
  · simp [e]
  · rw [if_neg (Ne.symm e), if_neg e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_dual {t : Idx b h r → E} (ht : IsTranscendenceBasis ℚ t) :
    ∃ δ : Frame E b h r, Dual δ t :=
  ⟨_, coordDual ht⟩
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField E V} {τ : V → ℝ}
    {u : Ultrafilter ℕ} {e : E →+* Ultra u} {n : E} {m : ℕ → ℕ} {d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bound.upper (H : Bound G τ u e n m d) {t : Idx b h r → E}
    (ht : IsTranscendenceBasis ℚ t) (δ : Frame E b h r) (hδ : Dual δ t) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : Idx b h r → E, (∀ i, τ v = 0 ∨ G.abs v (y i) = 1) →
        G.abs v (absRows δ y).det ≤ Real.exp (g v) := by
  let B := kaehlerBasis ht
  have hc (i) : δ i = (B.coord i).compDer (KaehlerDifferential.D ℚ E) :=
    deriv_ext ht fun j => (hδ i j).trans (coordDual ht i j).symm
  obtain ⟨g, hi, hn, hg⟩ := H.db ht.1 B LinearMap.id Function.injective_id
    (kaehlerBasis_apply ht)
  refine ⟨g, hi, hn, ?_⟩
  filter_upwards [hg] with v hv y hy
  have he : (absRows δ y).det = B.det (fun j => dlog ℚ (y j)) := by
    rw [← Matrix.det_transpose, B.det_apply]
    congr 1
    ext i j
    change (y j)⁻¹ * δ i (y j) = B.coord i (dlog ℚ (y j))
    rw [hc, dlog, map_smul, smul_eq_mul]
    rfl
  rw [he]
  exact hv _ (fun i => GloballyValuedField.lat_mem (hy i))
end
end Ac322
namespace Ac322
noncomputable section
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ} {δ : Frame E b h r}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine_pay_det (x : Fin b → E) (z : Fin h → Fin r → E)
    (hx : ∀ i j, δ j (x i) = if j = .inl i then 1 else 0)
    (hz : ∀ j i k a, k ≠ j → δ (.inr (k,a)) (z j i) = 0) :
    (absRows δ (Sum.elim x (fun u => z u.1 u.2))).det =
      (∏ i, (x i)⁻¹) * ∏ j, (blockRows δ j (z j)).det := by
  let M := fun j => blockRows δ j (z j)
  let e := Equiv.prodComm (Fin h) (Fin r)
  let C : Matrix (Fin h × Fin r) (Fin b) E :=
    Matrix.of fun u i => (z u.1 u.2)⁻¹ * δ (.inl i) (z u.1 u.2)
  have he : absRows δ (Sum.elim x (fun u => z u.1 u.2)) =
      Matrix.fromBlocks (Matrix.diagonal (fun i => (x i)⁻¹)) 0 C
        ((Matrix.blockDiagonal M).submatrix e e) := by
    ext (i | ⟨j,i⟩) (l | ⟨k,a⟩)
    · by_cases hil : i = l
      · subst l
        simp [absRows, hx]
      · simp [absRows, hx, hil, Ne.symm hil]
    · simp [absRows, hx]
    · rfl
    · change (z j i)⁻¹ * δ (.inr (k,a)) (z j i) =
        Matrix.blockDiagonal M (i,j) (a,k)
      by_cases hjk : j = k
      · subst k
        rw [Matrix.blockDiagonal_apply_eq]
        rfl
      · rw [Matrix.blockDiagonal_apply_ne M i a hjk, hz j i k a (Ne.symm hjk), mul_zero]
  rw [he, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal,
    Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine_pay {w : AbsoluteValue E ℝ} {τ g : ℝ} {n : E}
    (hw : IsNonarchimedean w) (hinf : 1 < w n → τ = 0)
    {t : Idx b h r → E} (hδ : Dual δ t)
    (hs : ∀ i, w (t (.inl i)) ≤ max 1 (w n))
    (hu : ∀ y, (∀ i, τ = 0 ∨ w (y i) = 1) → w (absRows δ y).det ≤ Real.exp g)
    (p : Fin h → ℝ) (hp : ∀ j, Pay δ j w τ (p j)) :
    (∑ j, p j) - (b : ℝ) * Lp w n ≤ g := by
  unfold Pay at hp
  choose z hunit hz hne hlog using hp
  let x := fun i : Fin b => if 1 ≤ w (t (.inl i)) then t (.inl i) else 1 + t (.inl i)
  have hx : ∀ i j, δ j (x i) = if j = .inl i then 1 else 0 := by
    intro i j
    dsimp only [x]
    split
    · exact hδ j (.inl i)
    · rw [map_add, Derivation.map_one_eq_zero, zero_add, hδ j (.inl i)]
  have hxw (i : Fin b) : w (x i) = max 1 (w (t (.inl i))) := by
    dsimp only [x]
    split
    next hi => exact (max_eq_right hi).symm
    next hi =>
      have hlt : w (t (.inl i)) < w 1 := by rw [map_one]; exact lt_of_not_ge hi
      rw [hw.add_eq_left_of_lt w.map_neg hlt, map_one, max_eq_left (lt_of_not_ge hi).le]
  have hxb (i : Fin b) : w (x i) ≤ max 1 (w n) := by
    rw [hxw]
    exact max_le (le_max_left _ _) (hs i)
  have hxl (i : Fin b) : 1 ≤ w (x i) := by rw [hxw]; exact le_max_left _ _
  have htotal := hu (Sum.elim x (fun u => z u.1 u.2)) (by
    rintro (i | ⟨j,i⟩)
    · by_cases hn : 1 < w n
      · exact Or.inl (hinf hn)
      · exact Or.inr (le_antisymm ((hxb i).trans_eq (max_eq_left (le_of_not_gt hn))) (hxl i))
    · exact hunit j i)
  rw [combine_pay_det x z hx hz, map_mul, map_prod, map_prod] at htotal
  have hbase : Real.exp (-((b : ℝ) * Lp w n)) ≤ ∏ i, w ((x i)⁻¹) := by
    have hcost : max 1 (w n) ≤ Real.exp (Lp w n) := by
      apply max_le
      · exact Real.one_le_exp (le_max_left _ _)
      · exact (Real.le_exp_log (w n)).trans (Real.exp_le_exp.mpr (le_max_right _ _))
    rw [← mul_neg, Real.exp_nat_mul]
    have hb : (∏ _i : Fin b, Real.exp (-Lp w n)) ≤ ∏ i, w ((x i)⁻¹) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
      intro i _
      rw [Real.exp_neg, map_inv₀]
      exact inv_anti₀ (zero_lt_one.trans_le (hxl i)) ((hxb i).trans hcost)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hb
  have hblocks : Real.exp (∑ j, p j) ≤ ∏ j, w (blockRows δ j (z j)).det := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun j _ => (Real.le_log_iff_exp_le (w.pos_iff.mpr (hne j))).mp (hlog j))
  rw [← Real.exp_le_exp, sub_eq_add_neg, add_comm, Real.exp_add]
  exact (mul_le_mul hbase hblocks (Real.exp_pos _).le
    (Finset.prod_nonneg (fun _ _ => w.nonneg _))).trans htotal
end
end Ac322
namespace Ac322
open Filter MeasureTheory Port322.OAI.NumberTheory.Vojta.Geometry
variable {E : Type} [Field E] [CharZero E] {V : Type} [MeasurableSpace V]
    {G : GloballyValuedField E V} {τ : V → ℝ} {u : Ultrafilter ℕ}
    {e : E →+* Ultra u} {n : E} {m : ℕ → ℕ} {d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Bound.no_sum (H : Bound G τ u e n m d) {b h r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hh : h = (b+2)*d)
    (a : Fin h → ℝ) (c : Fin h → E) (g : V → ℝ)
    (hg : Integrable g G.μ) (hi : (∫ v, g v ∂G.μ) ≤ 0)
    (hb : ∀ᵐ v ∂G.μ, ∀ ε : ℝ, 0 < ε →
      (∑ j, (a j * Real.log (G.abs v (c j)) - Lp (G.abs v) n / (h : ℝ) - ε +
        (r : ℝ) / (d : ℝ) * Lp (G.abs v) n)) - (b : ℝ) * Lp (G.abs v) n ≤ g v) :
    False := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hh' : 0 < (h : ℝ) := by rw [hh]; positivity
  have gain : (b : ℝ) + 2 ≤ (h : ℝ) * ((r : ℝ) / d) := by
    rw [hh]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ hd'.ne']
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hr)
  let f (j : Fin h) (v : V) := a j * Real.log (G.abs v (c j))
  let p (v : V) := Lp (G.abs v) n
  have hle : ∀ᵐ v ∂G.μ, (∑ j, f j v) + p v ≤ g v := by
    filter_upwards [hb] with v hv
    apply le_of_forall_pos_le_add
    intro t ht
    have hy := hv (t / h) (div_pos ht hh')
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hh'.ne'] at hy
    have pn : 0 ≤ Lp (G.abs v) n := le_max_left _ _
    dsimp only [f, p]
    linarith only [hy, mul_le_mul_of_nonneg_right gain pn]
  have hf (j : Fin h) (_ : j ∈ Finset.univ) : Integrable (f j) G.μ :=
    (G.integrable (c j)).const_mul (a j)
  have hp : Integrable p G.μ := by
    by_contra hbad
    exact one_ne_zero (H.mass.symm.trans (integral_undef hbad))
  have hzero (j : Fin h) : (∫ v, f j v ∂G.μ) = 0 := by
    unfold f
    rw [integral_const_mul, G.prod_eq, mul_zero]
  have hsum := integrable_finsetSum Finset.univ hf
  have hfinal : (∫ v, (∑ j, f j v) + p v ∂G.μ) ≤ 0 :=
    (integral_mono_ae (hsum.add hp) hg hle).trans hi
  rw [integral_add hsum hp, integral_finsetSum Finset.univ hf,
    show (∫ v, p v ∂G.μ) = 1 from H.mass] at hfinal
  simp [hzero] at hfinal
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) hfinal
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
open Port322.OAI.NumberTheory.Vojta.Geometry.Arc.Affine
open Filter MeasureTheory
noncomputable section
variable {E : Type} [Field E] [CharZero E] [Countable E] {b h r : ℕ}
  {u : Ultrafilter ℕ} {e : E →+* Ultra u} {n : E} {m : ℕ → ℕ} {d : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem each_pay {V : Type} [MeasurableSpace V] {G : GloballyValuedField E V}
    {τ : V → ℝ} (H : Bound G τ u e n m d) (R : Rigidity)
    {δ : Frame E b h r} {j : Fin h} (hp : Prepared δ j u e n m)
    (hn : n ≠ 0) (hd : 0 < d) (hh : 0 < h) :
    ∃ (a : ℝ) (c : E), ∀ v ε, 0 < ε → Pay δ j (G.abs v) (τ v)
      (a * Real.log (G.abs v c) - Lp (G.abs v) n / (h:ℝ) - ε +
        (r:ℝ) / (d:ℝ) * Lp (G.abs v) n) := by
  obtain ⟨k, F, _, _, _, _, _, i, x, z, D, a, ha, hs, ht, hgen, hS, hx,
    hz, hmatch, hrat⟩ := hp
  letI : Countable F := i.injective.countable
  have ha0 : algebraMap k F a ≠ 0 := fun h0 => hn (by rw [← ha, h0, map_zero])
  have ha' : a ≠ 0 := (map_ne_zero_iff _ (algebraMap k F).injective).mp ha0
  have hno : r ≤ 2 → NoTrajectory k x := fun hr =>
    R u (e.comp i) x hr z ht hgen a ha' hs
  have hdn (l) : D l (algebraMap k F a) = 0 := Derivation.map_algebraMap _ _
  obtain ⟨c, _, A, hA⟩ := peak_lower x z D hz hno _ ha0 hdn hs _ hS hx h hh
  refine ⟨A, i c, ?_⟩
  intro v ε hε
  let w := (G.abs v).comp i.injective
  have hw : IsNonarchimedean w := by
    intro p q
    change G.abs v (i (p+q)) ≤ max (G.abs v (i p)) (G.abs v (i q))
    rw [map_add]
    exact G.nonarch v _ _
  have he : w (algebraMap k F a) = G.abs v n := congrArg (G.abs v) ha
  have hinf : 1 < G.abs v n → τ v = 0 := fun h' => (H.gain v h').1
  have hb : BddAbove (Values w (τ v) D) →
      A * Real.log (G.abs v (i c)) - Lp (G.abs v) n / (h:ℝ) ≤ peak w (τ v) D := by
    unfold Lp
    rw [← he]
    refine hA w (τ v) hw ?_ (H.pos v) (fun y => H.ticks v (i y)) ?_ ?_
    · intro l hl
      change G.abs v (i (l : F)) = 1
      rw [map_natCast]
      exact H.nat v l hl
    · intro y hy
      rw [he]
      exact H.size v (i y) hy
    · rwa [he]
  obtain ⟨s, hs', hle⟩ := value_near_peak (hz.values_nonempty hw (τ v)) hε hb
  obtain ⟨y, h1, h2, h3, h4⟩ := pay_of_compare (G.nonarch v) hd hinf hmatch
    (fun hn' x' => H.compare hd v hn' (hrat x')) hs'
  exact ⟨y, h1, h2, h3, (add_le_add hle le_rfl).trans h4⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prepared_false (R : Rigidity) (hu : (u : Filter ℕ) ≤ atTop)
    (hgen : IntermediateField.adjoin ℚ {y | small u (e y)} = ⊤)
    (hn : e n = N u) (hn' : n ≠ 0)
    (hm : ∀ᶠ i in u, i ≤ (m i)^d) (hd : 0 < d) (hr : 0 < r)
    (hh : h = (b+2)*d) {t : Idx b h r → E} (ht : IsTranscendenceBasis ℚ t)
    (hs : ∀ i, small u (e (t (.inl i))))
    (hp : ∀ δ : Frame E b h r, Dual δ t → ∀ j, Prepared δ j u e n m) :
    False := by
  obtain ⟨V, _, G, τ, H⟩ := bound_exists u hu e hgen n hn m d hm
  obtain ⟨δ, hδ⟩ := exists_dual ht
  have hh' : 0 < h := by rw [hh]; exact Nat.mul_pos (by omega) hd
  choose a c ha using fun j => each_pay H R (hp δ hδ j) hn' hd hh'
  obtain ⟨g, hg, hi, hu'⟩ := H.upper ht δ hδ
  apply H.no_sum hd hr hh a c g hg hi
  filter_upwards [hu'] with v hv ε hε
  exact combine_pay (G.nonarch v) (fun h => (H.gain v h).1) hδ
    (fun i => H.size v _ (hs i)) hv _ (fun j => ha j v ε hε)
end
end Ac322
namespace Ac322
open Port322.OAI.NumberTheory.Transcendence.Fields
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_match {k F E : Type} [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [Field E] [CharZero E] {b h r : ℕ}
    (δ : Frame E b h r) (j : Fin h) (i : F →+* E) (x : Fin 4 → F) (z : Fin r → Fin 4)
    (hx : IsTranscendenceBasis k (x ∘ z))
    (hb : ∀ a : k, Still δ (i (algebraMap k F a)))
    (hc : ∀ j' a l, δ (.inr (j',a)) (i (x (z l))) = if (j',a) = (j,l) then 1 else 0) :
    ∃ D : Fin r → Derivation k F F, NormedCoords x z D ∧ Match δ j i D := by
  choose D hD using fun a : Fin r =>
    exists_derivation hx.1 (fun l => if a = l then (1 : F) else 0)
  have hn : NormedCoords x z D := hD
  letI : Algebra F E := i.toAlgebra
  letI : Algebra k E := (i.comp (algebraMap k F)).toAlgebra
  letI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq' rfl
  let d (j' : Fin h) (a : Fin r) : Derivation k F E := {
    toFun y := δ (.inr (j',a)) (i y)
    map_add' := by
      intro y t
      rw [map_add, map_add]
    map_smul' := by
      intro c y
      change δ (.inr (j',a)) (i (c • y)) = i (algebraMap k F c) * δ (.inr (j',a)) (i y)
      rw [Algebra.smul_def, map_mul, Derivation.leibniz, hb c j' a, smul_zero, add_zero,
        smul_eq_mul]
    map_one_eq_zero' := by
      change δ (.inr (j',a)) (i 1) = 0
      rw [map_one, Derivation.map_one_eq_zero]
    leibniz' := by
      intro y t
      change δ (.inr (j',a)) (i (y * t)) =
        i y * δ (.inr (j',a)) (i t) + i t * δ (.inr (j',a)) (i y)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
  refine ⟨D, hn, ?_, ?_⟩
  · intro a y
    have he : d j a = (Algebra.linearMap F E).compDer (D a) := by
      apply deriv_ext hx
      intro l
      change δ (.inr (j,a)) (i (x (z l))) = i (D a (x (z l)))
      rw [hc, hn a l]
      by_cases hal : a = l <;> simp [hal]
    exact DFunLike.congr_fun he y
  · intro j' a y hj
    have he : d j' a = 0 := by
      apply deriv_ext hx
      intro l
      change δ (.inr (j',a)) (i (x (z l))) = 0
      rw [hc]
      simp [hj]
    exact DFunLike.congr_fun he y
end Ac322
namespace Ac322
open MvPolynomial
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem int_ratio_of_mem_adjoin {ι : Type} (x : ι → E) {y : E}
    (hy : y ∈ IntermediateField.adjoin ℚ (Set.range x)) :
    ∃ p q : MvPolynomial ι ℤ, aeval x p / aeval x q = y := by
  have hcl : y ∈ Subfield.closure (Set.range x) := by
    refine IntermediateField.adjoin_le_subfield ℚ (Set.range x) ?_ Subfield.subset_closure hy
    rintro _ ⟨a, rfl⟩
    exact SubfieldClass.ratCast_mem _ a
  have hr : Subring.closure (Set.range x) ≤ (aeval (R := ℤ) x).range.toSubring := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, aeval_X x i⟩
  obtain ⟨a, ha, c, hc, he⟩ := Subfield.mem_closure_iff.mp hcl
  obtain ⟨p, rfl⟩ := hr ha
  obtain ⟨q, rfl⟩ := hr hc
  exact ⟨p, q, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem still_aeval_int {ι : Type} {δ : Frame E b h r} {x : ι → E}
    (hx : ∀ i, Still δ (x i)) (p : MvPolynomial ι ℤ) : Still δ (aeval x p) := by
  intro j a
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C]
    exact Derivation.map_intCast _ n
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hx i j a, hp, smul_zero, smul_zero, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_aeval_int_lift {ι L : Type} [Field L] (e : E →+* L) {x : ι → E} {z : ι → L}
    (hx : ∀ i, e (x i) = z i) (p : MvPolynomial ι ℤ) : e (aeval x p) = aeval z p := by
  rw [MvPolynomial.map_aeval, aeval_eq_eval₂Hom, funext hx,
    Subsingleton.elim (e.comp (algebraMap ℤ E)) (algebraMap ℤ L)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasRatios_of_adjoin {δ : Frame E b h r} {u : Ultrafilter ℕ} {e : E →+* Ultra u}
    {A : Finset (Ultra u)} {m : ℕ → ℕ} {t s : Track}
    (ht : ∀ j, valAt u A t j ∈ Set.range e)
    (hs : ∀ j, ∃ y, Still δ y ∧ e y = valAt u A s j)
    (hc : ∀ p : MvPolynomial (A ⊕ Fin 4) ℤ,
      near u m (aeval (valAt u A t) p) (aeval (valAt u A s) p))
    (y : E) (hy : e y ∈ IntermediateField.adjoin ℚ (Set.range (valAt u A t))) :
    HasRatios δ u e m y := by
  choose x hx using ht
  choose z hz hze using hs
  obtain ⟨p, q, hpq⟩ := int_ratio_of_mem_adjoin (valAt u A t) hy
  have hn (w : MvPolynomial (A ⊕ Fin 4) ℤ) :
      near u m (e (aeval x w)) (e (aeval z w)) := by
    rw [map_aeval_int_lift e hx, map_aeval_int_lift e hze]
    exact hc w
  refine ⟨aeval x p, aeval x q, aeval z p, aeval z q, ?_,
    still_aeval_int hz p, still_aeval_int hz q, hn p, hn q⟩
  apply e.injective
  rw [map_div₀, map_aeval_int_lift e hx, map_aeval_int_lift e hx, hpq]
end Ac322
namespace Ac322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_field {E : Type} [Field E] [CharZero E] (u : Ultrafilter ℕ)
    (e : E →+* Ultra u) (A : Finset (Ultra u)) (hA : Good u A)
    (t : Track) (hs : ∀ j, small u (pt u t j))
    (he : ∀ j, valAt u A t j ∈ Set.range e) :
    let K := base u A
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : Algebra K F)
      (i : F →+* E) (x : Fin 4 → F),
      (∀ a : K, e (i (algebraMap K F a)) = a.val) ∧
      (∀ j, e (i (x j)) = pt u t j) ∧
      adjoin K (Set.range x) = ⊤ ∧
      adjoin ℚ {y | small u (e (i y))} = ⊤ ∧
      ∀ y, e (i y) ∈ adjoin ℚ (Set.range (valAt u A t)) := by
  intro K
  let F := adjoin K (Set.range (pt u t))
  let x : Fin 4 → F := fun j => ⟨pt u t j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hr : (A : Set (Ultra u)) ∪ Set.range (pt u t) = Set.range (valAt u A t) := by
    ext a
    constructor
    · rintro (ha | ⟨j, rfl⟩)
      · exact ⟨.inl ⟨a, ha⟩, rfl⟩
      · exact ⟨.inr j, rfl⟩
    · rintro ⟨a | j, rfl⟩
      · exact .inl a.property
      · exact .inr ⟨j, rfl⟩
  have hF : F.restrictScalars ℚ = adjoin ℚ (Set.range (valAt u A t)) := by
    rw [← hr]
    exact adjoin_adjoin_left ℚ (A : Set (Ultra u)) (Set.range (pt u t))
  have hle : F.restrictScalars ℚ ≤ e.toRatAlgHom.fieldRange := by
    rw [hF]
    exact adjoin_le_iff.mpr (Set.range_subset_iff.mpr he)
  let d := e.toRatAlgHom.equivFieldRange
  let i : F →+* E := d.symm.toRingHom.comp (inclusion hle).toRingHom
  have hi (y : F) : e (i y) = y.val :=
    congrArg Subtype.val (d.apply_symm_apply (inclusion hle y))
  refine ⟨F, inferInstance, inferInstance, inferInstance, i, x,
    fun a => hi (algebraMap K F a), fun j => hi (x j), ?_, ?_, ?_⟩
  · apply top_le_iff.mp
    intro y _
    apply (map_mem_map _ F.val).mp
    rw [adjoin_map, ← Set.range_comp]
    exact y.property
  · let S := adjoin ℚ {y : F | small u (e (i y))}
    let f := F.val.toRingHom.toRatAlgHom
    have hgen : F.restrictScalars ℚ ≤ S.map f := by
      rw [hF]
      apply adjoin_le_iff.mpr
      rintro _ ⟨a | j, rfl⟩
      · let a' : K := ⟨a.val, subset_adjoin ℚ (A : Set (Ultra u)) a.property⟩
        refine ⟨algebraMap K F a', subset_adjoin _ _ ?_, rfl⟩
        change small u (e (i (algebraMap K F a')))
        rw [hi]
        exact hA.2 _ a.property
      · refine ⟨x j, subset_adjoin _ _ ?_, rfl⟩
        change small u (e (i (x j)))
        rw [hi]
        exact hs j
    exact top_le_iff.mp fun y _ => (map_mem_map S f).mp (hgen y.property)
  · intro y
    rw [hi, ← hF]
    exact y.property
end Ac322
namespace Ac322
open IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_base_basis (u : Ultrafilter ℕ) (C : Finset (Ultra u)) :
    ∃ (b : ℕ) (f : Fin b → Ultra u), (∀ i, f i ∈ C) ∧ AlgebraicIndependent ℚ f ∧
      ∀ x ∈ C, IsAlgebraic (adjoin ℚ (Set.range f)) x := by
  obtain ⟨s, hs, hi, ha⟩ := Port322.IntermediateField.exists_basis_subset ℚ (C : Set (Ultra u))
  letI : Fintype s := (C.finite_toSet.subset hs).fintype
  let p := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) → Ultra u := (Subtype.val : s → Ultra u) ∘ p
  have hf : Set.range f = s := by
    rw [show f = (Subtype.val : s → Ultra u) ∘ p from rfl, Set.range_comp,
      p.surjective.range_eq, Set.image_univ, Subtype.range_coe]
  refine ⟨_, f, fun i => hs (p i).property, hi.comp p p.injective, ?_⟩
  intro x hx
  rw [hf]
  exact Port322.IntermediateField.mem_acl.mp (ha hx)
variable {E : Type} [Field E] [CharZero E] {b h r : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem still_of_mem_base (δ : Frame E b h r) (u : Ultrafilter ℕ) (e : E →+* Ultra u)
    (C : Finset (Ultra u)) (f : Fin b → Ultra u)
    (hc : ∀ x ∈ C, IsAlgebraic (adjoin ℚ (Set.range f)) x)
    (g : Fin b → E) (he : ∀ i, e (g i) = f i) (hz : ∀ i, Still δ (g i)) :
    ∀ x : E, e x ∈ base u C → Still δ x := by
  have hC : base u C ≤ Port322.IntermediateField.acl (adjoin ℚ (Set.range f)) :=
    adjoin_le_iff.mpr fun x hx => Port322.IntermediateField.mem_acl.mpr (hc x hx)
  have hmap : (adjoin ℚ (Set.range g)).map e.toRatAlgHom = adjoin ℚ (Set.range f) := by
    have hfg : e.toRatAlgHom ∘ g = f := funext he
    rw [adjoin_map, ← Set.range_comp, hfg]
  intro x hx j a
  have halg : IsAlgebraic (adjoin ℚ (Set.range g)) x := by
    apply Port322.IntermediateField.mem_acl.mp
    apply (Port322.IntermediateField.map_mem_acl e.toRatAlgHom).mp
    rw [hmap]
    exact hC hx
  apply Port322.OAI.NumberTheory.Transcendence.FieldDerivation.deriv_zero_of_isAlgebraic_adjoin halg
  rintro _ ⟨i, rfl⟩
  exact hz i j a
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_ai {b h r : ℕ} (u : Ultrafilter ℕ) (C : Finset (Ultra u))
    (f : Fin b → Ultra u) (t : Fin h → Track) (z : Fin h → Fin r → Fin 4)
    (hf : AlgebraicIndependent ℚ f) (hm : ∀ i, f i ∈ C)
    (ht : ∀ j, AlgebraicIndependent (base u (prior u C t j)) (pt u (t j) ∘ z j)) :
    AlgebraicIndependent ℚ (Sum.elim f (fun p : Fin h × Fin r => pt u (t p.1) (z p.1 p.2))) := by
  let X : Idx b h r → Ultra u := Sum.elim f (fun p => pt u (t p.1) (z p.1 p.2))
  let P (n : ℕ) : Idx b h r → Prop := Sum.elim (fun _ => True) (fun p => p.1.val < n)
  have aux (n : ℕ) : n ≤ h → ∃ (I : Type) (g : I → Idx b h r),
      AlgebraicIndependent ℚ (X ∘ g) ∧ ∀ p, p ∈ Set.range g ↔ P n p := by
    induction n with
    | zero =>
      intro _
      refine ⟨Fin b, Sum.inl, hf, ?_⟩
      rintro (i | ⟨j,a⟩) <;> simp [P]
    | succ n ih =>
      intro hn
      let j : Fin h := ⟨n, hn⟩
      obtain ⟨I, g, hg, hg'⟩ := ih (Nat.le_of_succ_le hn)
      have hsub : Set.range (X ∘ g) ⊆ Set.range (algebraMap (base u (prior u C t j)) (Ultra u)) := by
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨_, IntermediateField.subset_adjoin ℚ _ ?_⟩, rfl⟩
        change X (g i) ∈ prior u C t j
        have hi := (hg' (g i)).mp (Set.mem_range_self i)
        apply mem_prior_iff.mpr
        generalize g i = p at hi ⊢
        rcases p with k | ⟨l,a⟩
        · exact .inl (hm k)
        · exact .inr ⟨l, hi, z l a, rfl⟩
      let w : Fin r → Idx b h r := fun a => .inr (j, a)
      refine ⟨Fin r ⊕ I, Sum.elim w g, ?_, ?_⟩
      · have he : X ∘ Sum.elim w g = Sum.elim (pt u (t j) ∘ z j) (X ∘ g) := by
          funext p
          cases p <;> rfl
        rw [he]
        exact hg.sumElim_of_tower hsub (ht j)
      · intro p
        rw [Set.Sum.elim_range, Set.mem_union, hg']
        rcases p with i | ⟨l,a⟩
        · exact iff_of_true (.inr trivial) trivial
        · change Sum.inr (l,a) ∈ Set.range w ∨ l.val < n ↔ l.val < n + 1
          have hw : Sum.inr (l,a) ∈ Set.range w ↔ j = l := by
            constructor
            · rintro ⟨k, hk⟩
              exact congrArg Prod.fst (Sum.inr.inj hk)
            · intro hj
              exact ⟨a, by rw [← hj]⟩
          rw [hw, Fin.ext_iff]
          change n = l.val ∨ l.val < n ↔ l.val < n + 1
          omega
  obtain ⟨I, g, hg, hg'⟩ := aux h le_rfl
  have hs : Function.Surjective g := by
    intro p
    apply (hg' p).mpr
    rcases p with i | ⟨j,a⟩
    · trivial
    · exact j.isLt
  obtain ⟨v, hv⟩ := hs.hasRightInverse
  have H := hg.comp v hv.injective
  rw [Function.comp_assoc, hv.comp_eq_id, Function.comp_id] at H
  exact H
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem max_coords_algebraic {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : Fin 4 → F} {r : ℕ} {z : Fin r → Fin 4}
    (ha : AlgebraicIndependent k (x ∘ z))
    (hn : ∀ z' : Fin (r + 1) → Fin 4, ¬AlgebraicIndependent k (x ∘ z')) (i : Fin 4) :
    IsAlgebraic (IntermediateField.adjoin k (Set.range (x ∘ z))) (x i) := by
  by_contra ht
  have h : AlgebraicIndependent k (Sum.elim (x ∘ z) (fun _ : Unit => x i)) :=
    Port322.IntermediateField.ai_sum_iff.mpr
      ⟨ha, (algebraicIndependent_singleton_iff ()).mpr ht⟩
  let e : Fin (r + 1) ≃ Fin r ⊕ Unit := Fintype.equivOfCardEq (by simp)
  apply hn (Sum.elim z (fun _ : Unit => i) ∘ e)
  have he : x ∘ Sum.elim z (fun _ : Unit => i) = Sum.elim (x ∘ z) (fun _ : Unit => x i) := by
    funext j
    cases j <;> rfl
  rw [← Function.comp_assoc, he]
  exact h.comp e e.injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem max_coords_tb {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : Fin 4 → F} {r : ℕ} {z : Fin r → Fin 4}
    (ha : AlgebraicIndependent k (x ∘ z))
    (hn : ∀ z' : Fin (r + 1) → Fin 4, ¬AlgebraicIndependent k (x ∘ z'))
    (hg : IntermediateField.adjoin k (Set.range x) = ⊤) :
    IsTranscendenceBasis k (x ∘ z) := by
  refine Port322.IntermediateField.tb_iff.mpr ⟨ha, top_unique ?_⟩
  rw [← hg, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact Port322.IntermediateField.mem_acl.mpr (max_coords_algebraic ha hn i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem max_pt_algebraic {u : Ultrafilter ℕ} {A : Finset (Ultra u)}
    {t : Track} {r : ℕ} {z : Fin r → Fin 4}
    (ha : AlgebraicIndependent (base u A) (pt u t ∘ z))
    (hn : ∀ z' : Fin (r + 1) → Fin 4, ¬AlgebraicIndependent (base u A) (pt u t ∘ z'))
    {S : Set (Ultra u)}
    (hA : ∀ y ∈ A, IsAlgebraic (IntermediateField.adjoin ℚ S) y)
    (hz : ∀ j, pt u t (z j) ∈ S) (i : Fin 4) :
    IsAlgebraic (IntermediateField.adjoin ℚ S) (pt u t i) := by
  let K := IntermediateField.adjoin ℚ S
  let L := Port322.IntermediateField.adjoinSet (base u A) (Set.range (pt u t ∘ z))
  have hL : L ≤ Port322.IntermediateField.acl K := by
    refine Port322.IntermediateField.adjoinSet_le_iff.mpr ⟨?_, ?_⟩
    · exact IntermediateField.adjoin_le_iff.mpr fun y hy =>
        Port322.IntermediateField.mem_acl.mpr (hA y hy)
    · rintro _ ⟨j, rfl⟩
      exact Port322.IntermediateField.le_acl K (IntermediateField.subset_adjoin ℚ S (hz j))
  have hi : pt u t i ∈ Port322.IntermediateField.acl L :=
    Port322.IntermediateField.mem_acl.mpr (max_coords_algebraic ha hn i)
  exact Port322.IntermediateField.mem_acl.mp (Port322.IntermediateField.acl_le_acl.mpr hL hi)
end Ac322

