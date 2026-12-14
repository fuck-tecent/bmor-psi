import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part004Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part047RamificationMean
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part009OrderTheory
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part026MarkCount
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part042HeightProperties
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part045LocalSlopes

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Basic
section

/-!
# Comparisons to usual heights, principal divisors, and automorphisms
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [RiemannRochBounds]

lemma divHt_nonneg (P : Place F) {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ divHt P D :=
  Emb.mean_nonneg ((loc_tropical D).light P) (loc_nonneg P hD)

private lemma compare {D : Divisor F} {L} (h : Tropical D L) :
    ∃ C, ∀ P, |divHt P D - Emb.mean K (L P)| ≤ C :=
  (loc_tropical D).compare_abs h

lemma divHt_divs (x : F) : ∃ C, ∀ P : Place F, |divHt P (divs x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare (ld_tropical x)
  refine ⟨C, fun P => ?_⟩
  have e : Emb.mean K (ld x P) = 0 := Emb.product_formula (P.res x)
  simpa [e] using hC P

omit [RiemannRochBounds] in
private lemma logMax (v : Emb K) (a : K) :
    max (Real.log (v.abv a)) 0 = v.logsAff (fun _ : Unit => a) := by
  have hn := v.logsAff_nonneg (x := fun _ : Unit => a) (Set.finite_range _)
  refine le_antisymm (max_le ?_ hn) (v.logsAff_le (le_max_right _ _) (fun _ =>
    (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (le_max_left _ _))))
  by_cases ha : a = 0
  · simpa [ha] using hn
  exact (Real.log_le_iff_le_exp (v.abv.pos ha)).mpr
    (v.abv_le_exp_logsAff (Set.finite_range fun _ => a) ())

lemma divHt_poles (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (poles x) - height (P.res x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare ((ld_tropical x).sup .zero)
  refine ⟨C, fun P => ?_⟩
  have e : (ld x ⊔ 0) P = fun v => v.logsAff (fun _ : Unit => P.res x) :=
    funext fun v => logMax v (P.res x)
  rw [height, ← Emb.mean_logsAff (Set.finite_range _), ← e]
  exact hC P

variable {ι : Type}

omit [RiemannRochBounds] in
private lemma extend {α : Type} {f : α → ℝ} {C : ℝ}
    (h : ∀ᶠ p in cofinite, f p ≤ C) : ∃ C, ∀ p, f p ≤ C := by
  have hb : BddAbove (Set.range f) :=
    IsBoundedUnder.bddAbove_range_of_cofinite ⟨C, h⟩
  obtain ⟨c, hc⟩ := hb
  exact ⟨c, fun p => hc (Set.mem_range_self _)⟩

omit [RiemannRochBounds] in
private lemma logSup [Fintype ι] [Nonempty ι]
    (v : Emb K) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun i => Real.log (v.abv (x i))) = v.logs x := by
  have h0 : x ≠ 0 := Function.ne_iff.mpr ⟨_, hx (Classical.ofNonempty)⟩
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) (v.logs_le h0 fun i => ?_)
  · exact (Real.log_le_iff_le_exp (v.abv.pos (hx i))).mpr (v.abv_le_exp_logs (Set.finite_range _) i)
  · exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr
      (Finset.le_sup' (fun j => Real.log (v.abv (x j))) (Finset.mem_univ i)))

lemma divHt_lineDiv [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place F, |divHt P (lineDiv x) - hgt (fun i => P.res (x i))| ≤ C := by
  let := Fintype.ofFinite ι
  let L := Finset.univ.sup' Finset.univ_nonempty fun i => ld (x i)
  have ht : Tropical (lineDiv x) L :=
    Tropical.sup' _ _ (fun i => ld_tropical (x i))
  obtain ⟨C, hC⟩ := compare ht
  have hev : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (x i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hx i)
  apply extend (C := C)
  filter_upwards [hev] with P hP
  have e : L P = fun v => v.logs (fun i => P.res (x i)) := by
    funext v
    unfold L
    rw [Finset.sup'_apply, Finset.sup'_apply]
    exact logSup v _ hP
  rw [hgt, ← Emb.mean_logs (Set.finite_range _), ← e]
  exact hC P

variable (σ : F ≃ₐ[K] F) (j : Place F ≃ Place F)
    (hord : ∀ P x, (j P).ord x = P.ord (σ x))
    (hres : ∀ P x, (j P).res x = P.res (σ x))

include hord hres

private lemma data_equiv {D : Divisor F} {L} (h : Tropical D L) :
    ∃ D', Tropical D' (fun P => L (j P)) ∧ ∀ P, D' P = D (j P) := by
  induction h with
  | zero => exact ⟨_, .zero, fun _ => rfl⟩
  | @of_ne_zero x _ =>
    have e : (fun P => ld x (j P)) = ld (σ x) := by
      funext P v
      rw [ld, ld, hres]
    rw [e]
    exact ⟨_, ld_tropical _, fun _ => by simp [hord]⟩
  | sub _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sub g, fun _ => by simp [eh, eg]⟩
  | sup _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sup g, fun _ => by simp [eh, eg]⟩

lemma divHt_equiv (D D' : Divisor F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place F, |divHt (j P) D - divHt P D'| ≤ C := by
  obtain ⟨d, hd, ed⟩ := data_equiv σ j hord hres (loc_tropical D)
  have : d = D' := Finsupp.ext fun P => (ed P).trans (hD P).symm
  subst d
  exact hd.compare_abs (loc_tropical D')

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Positivity
section

/-!
# Heights of positive-degree real combinations are bounded below

Scale and round to an integral combination still of positive degree, even high enough that
it is linearly equivalent to effective. Use one-sided rounding to avoid needing control of
unbounded individual heights.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

variable {F : Type} [Field F] [Algebra K F]
variable {ι : Type} [Fintype ι]

private def rounded (D : ι → Divisor F) (c : ι → ℝ) (N : ℝ) : Divisor F :=
  ∑ i, (⌊N * c i⌋ • D i - |D i|)

private lemma rounded_one (f : Divisor F →+ ℝ) (hf : Monotone f) (D : Divisor F) (x : ℝ) :
    x * f D - f (⌊x⌋ • D - |D|) ∈ Set.Icc 0 (2 * f |D|) := by
  have h : |f D| ≤ f |D| :=
    max_le (hf (le_abs_self _)) (by rw [← map_neg]; exact hf (neg_le_abs _))
  have h' : |(x - ⌊x⌋) * f D| ≤ f |D| := by
    change |Int.fract x * f D| ≤ f |D|
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans h
  rw [Set.mem_Icc, map_sub, map_zsmul, zsmul_eq_mul]
  obtain ⟨hl, hr⟩ := abs_le.mp h'
  constructor
  · linarith only [hl]
  · linarith only [hr]

private lemma rounded_estimate (D : ι → Divisor F) (c : ι → ℝ) (N : ℝ)
    (f : Divisor F →+ ℝ) (hf : Monotone f) :
    N * (∑ i, c i * f (D i)) - f (rounded D c N) ∈ Set.Icc 0 (∑ i, 2 * f |D i|) := by
  rw [Finset.mul_sum, rounded, map_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_assoc]
  exact ⟨Finset.sum_nonneg fun _ _ => (rounded_one f hf _ _).1,
    Finset.sum_le_sum fun _ _ => (rounded_one f hf _ _).2⟩

private lemma choose_scale (D : ι → Divisor F) (c : ι → ℝ)
    (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ N : ℝ, 0 < N ∧ (genus F : ℤ) ≤ deg (rounded D c N) := by
  let d : Divisor F →+ ℝ := (Int.castAddHom ℝ).comp deg
  have hd : Monotone d := fun _ _ h => Int.cast_le.mpr (deg_mono h)
  change 0 < ∑ i, c i * d (D i) at hD
  obtain ⟨N, hn⟩ := exists_gt (max (0 : ℝ)
    ((genus F + ∑ i, 2 * d |D i|) / ∑ i, c i * d (D i)))
  obtain ⟨hn, hN⟩ := max_lt_iff.mp hn
  have h := (rounded_estimate D c N d hd).2
  have h' : genus F ≤ d (rounded D c N) :=
    le_of_add_le_add_right (((div_lt_iff₀ hD).mp hN).le.trans (sub_le_iff_le_add'.mp h))
  change genus F ≤ (deg (rounded D c N) : ℝ) at h'
  exact ⟨N, hn, by exact_mod_cast h'⟩

lemma divHt_lower [IsCurve F] [RiemannRochBounds]
    (D : ι → Divisor F) (c : ι → ℝ) (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place F, C ≤ ∑ i, c i * divHt P (D i) := by
  obtain ⟨N, hn, hN⟩ := choose_scale D c hD
  obtain ⟨x, _, hx⟩ := exists_effective hN
  obtain ⟨C, hC⟩ := divHt_divs x
  refine ⟨-C / N, fun P => (div_le_iff₀' hn).mpr ?_⟩
  have hm : Monotone (divHt P) :=
    (monotone_iff_map_nonneg _).mpr fun _ h => divHt_nonneg P h
  apply le_trans _ (sub_nonneg.mp (rounded_estimate D c N (divHt P) hm).1)
  have h := divHt_nonneg P hx
  rw [map_add] at h
  exact (neg_le_neg (le_of_abs_le (hC P))).trans (neg_le_iff_add_nonneg'.mpr h)

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.AdelicCharges
section

/-!
# The radical's adelic charges

We also prove that, over fields containing the necessary evaluations, a tropical expression
taking positive value has that value at least a local charge. This uses the tropical
expressions with **integral** coefficients.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith

variable (E : Num) [NumberField E]

/-- One step of the valuation (zero at infinity). -/
def gamma (v : Emb K) : ℝ := Geometry.ArithmeticJacobian.step (v.comap E.val.toRingHom).place

variable {ι : Type}

open Classical in
def charge (x : ι → K) (v : Emb K) : ℝ :=
  if ∀ i j, v.abv (x i) = v.abv (x j) then 0 else gamma E v

lemma gamma_nonneg (v : Emb K) : 0 ≤ gamma E v :=
  Geometry.ArithmeticJacobian.step_nonneg _

lemma charge_nonneg (x : ι → K) (v : Emb K) : 0 ≤ charge E x v := by
  unfold charge
  split
  · exact le_rfl
  · exact gamma_nonneg ..

lemma charge_le (x : ι → K) (v : Emb K) : charge E x v ≤ gamma E v := by
  unfold charge
  split
  · exact gamma_nonneg ..
  · exact le_rfl

lemma gamma_le {v : Emb K} {p : Nat.Primes} (hp : v.base = some p) :
    gamma E v ≤ Real.log p.val := by
  have h : (v.comap E.val.toRingHom).place.base = some p := by simpa
  unfold gamma
  cases hv : (v.comap E.val.toRingHom).place with
  | inf => rw [hv] at h; cases h
  | fin w =>
    rw [hv] at h
    have : w.resPrime = p := Option.some.inj h
    subst p
    exact (le_add_of_nonneg_left (Geometry.ArithmeticJacobian.ram_nonneg _)).trans_eq
      (Geometry.ArithmeticJacobian.ram_add_step w)

lemma mean_charge [Finite ι] {x : ι → K} (hx : ∀ i, x i ∈ E) (hx0 : ∀ i, x i ≠ 0) :
    Emb.light (charge E x) ∧ Emb.mean K (charge E x) = rad E x := by
  let y : ι → E := fun i => ⟨x i, hx i⟩
  have hc (v : Emb K) : localRad y (v.comap E.val.toRingHom).place = charge E x v := by
    have hy i : (v.comap E.val.toRingHom).place.abv (y i) = v.abv (x i) := by
      rw [Emb.place_abv, Emb.abv_comap]
      rfl
    unfold localRad charge
    classical
    refine if_congr (forall_congr' fun i => forall_congr' fun j => ?_) rfl rfl
    rw [hy, hy]
  have hy0 : ∀ i, y i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  rw [← funext hc]
  refine ⟨Emb.light_comp_place _ _ (localRad_fin hy0), ?_⟩
  rw [Emb.mean_comp_place _ _ (localRad_fin hy0), rad_eq hx, radical_eq_mean]
  rfl

variable {F : Type} [Field F] [Algebra K F]
    {d : Divisor F} {L : Place F → Emb K → ℝ}

private lemma values (h : Tropical d L) :
    ∃ s : Finset F, ∀ (P : Place F) (E : Num), (∀ z ∈ s, P.res z ∈ E) → ∀ v : Emb K,
      ∃ a : K, a ∈ E ∧ a ≠ 0 ∧ L P v = Real.log (v.abv a) := by
  classical
  induction h with
  | zero => exact ⟨∅, fun _ E _ _ => ⟨1, E.one_mem, one_ne_zero, by simp⟩⟩
  | @of_ne_zero x _ =>
    refine ⟨{x}, fun P E h v => ?_⟩
    by_cases hx : P.res x = 0
    · exact ⟨1, E.one_mem, one_ne_zero, by simp [ld, hx]⟩
    · exact ⟨P.res x, h x (by simp), hx, rfl⟩
  | sub _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun P E h v => ?_⟩
    obtain ⟨a, ha, ha0, ea⟩ := hs P E (fun z hz => h z (Finset.mem_union_left _ hz)) v
    obtain ⟨b, hb, hb0, eb⟩ := ht P E (fun z hz => h z (Finset.mem_union_right _ hz)) v
    exact ⟨a / b, E.div_mem ha hb, div_ne_zero ha0 hb0, by
      rw [Pi.sub_apply, Pi.sub_apply, ea, eb, map_div₀,
        Real.log_div (v.abv.pos ha0).ne' (v.abv.pos hb0).ne']⟩
  | @sup _ _ L M _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun P E h v => ?_⟩
    rw [Pi.sup_apply, Pi.sup_apply]
    rcases le_total (L P v) (M P v) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact ht P E (fun z hz => h z (Finset.mem_union_right _ hz)) v
    · rw [sup_eq_left.mpr hle]
      exact hs P E (fun z hz => h z (Finset.mem_union_left _ hz)) v

lemma Tropical.granularity (h : Tropical d L) :
    ∃ s : Finset F, ∀ (P : Place F) (E : Num) [NumberField E], (∀ z ∈ s, P.res z ∈ E) →
      ∀ v : Emb K, 0 < L P v → gamma E v ≤ L P v := by
  obtain ⟨s, hs⟩ := values h
  refine ⟨s, fun P E _ hf v hv => ?_⟩
  obtain ⟨a, ha, _, e⟩ := hs P E hf v
  have hv' : L P v = Real.log ((v.comap E.val.toRingHom).place.abv ⟨a, ha⟩) := by
    rw [e, Emb.place_abv, Emb.abv_comap]
    rfl
  unfold gamma
  cases hw : (v.comap E.val.toRingHom).place with
  | inf => exact hv.le
  | fin w =>
    rw [hw, OAI.NumberTheory.Transcendence.Arith.Place.abv_fin] at hv'
    rw [hv'] at hv ⊢
    rw [Geometry.ArithmeticJacobian.step_eq_log w]
    exact Real.log_le_log w.step_pos (le_of_not_gt fun lt =>
      hv.not_ge (Real.log_nonpos (w.abv.nonneg _) ((w.abv_lt_step_iff _).mp lt)))

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end
