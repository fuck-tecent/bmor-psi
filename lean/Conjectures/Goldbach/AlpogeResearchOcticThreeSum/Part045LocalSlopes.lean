import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part003Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part004Basic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part006Degree
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part009OrderTheory
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part042HeightProperties

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
section

/-!
# Tropical transfer on a fixed curve: expressions

We ultimately compare expressions involving logs of absolute values, addition/subtraction
and maximum. Compute their slopes at points of the curve by replacing logs by
negative orders of vanishing. This file packages expressions as the relation `Tropical D L`
between slope `D` (a divisor!) and evaluated function `L`, and gives basic properties.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] [Algebra K F]

/-- Slopes and evaluated function correspond. -/
inductive Tropical : Divisor F → (Place F → Emb K → ℝ) → Prop
  | zero : Tropical 0 0
  | of_ne_zero {x : F} : x ≠ 0 → Tropical (-divs x) (ld x)
  | sub {d e L M} : Tropical d L → Tropical e M → Tropical (d - e) (L - M)
  | sup {d e L M} : Tropical d L → Tropical e M → Tropical (d ⊔ e) (L ⊔ M)

namespace Tropical

variable {d e : Divisor F} {L M : Place F → Emb K → ℝ}

lemma light (h : Tropical d L) (P : Place F) : Emb.light (L P) := by
  induction h with
  | zero => exact Emb.light_zero
  | of_ne_zero => exact Emb.light_log _
  | sub _ _ ih jh => exact ih.sub jh
  | sup _ _ ih jh => exact ih.max jh

lemma neg (h : Tropical d L) : Tropical (-d) (-L) := by
  simpa only [zero_sub] using zero.sub h

lemma add (h : Tropical d L) (g : Tropical e M) : Tropical (d + e) (L + M) := by
  simpa only [sub_neg_eq_add] using h.sub g.neg

lemma inf (h : Tropical d L) (g : Tropical e M) : Tropical (d ⊓ e) (L ⊓ M) := by
  simpa only [neg_sup, neg_neg] using (h.neg.sup g.neg).neg

lemma nsmul (h : Tropical d L) (n : ℕ) : Tropical (n • d) (n • L) := by
  induction n with
  | zero => simp [Tropical.zero]
  | succ _ ih => simpa only [succ_nsmul] using ih.add h

lemma zsmul (h : Tropical d L) (n : ℤ) : Tropical (n • d) (n • L) := by
  cases n with
  | ofNat n => simpa using h.nsmul n
  | negSucc n => simpa only [negSucc_zsmul] using (h.nsmul (n+1)).neg

lemma sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {d : ι → Divisor F}
    {L : ι → Place F → Emb K → ℝ} (h : ∀ i, Tropical (d i) (L i)) :
    Tropical (s.sup' hs d) (s.sup' hs L) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i
  | cons i s hi hne ih => simpa only [Finset.sup'_cons hne] using (h i).sup ih

end Tropical

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalTransfer
section

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

private lemma uniform {α : Type} (L : α → Emb K → ℝ) (hL : ∀ a, Emb.light (L a))
    (loc : ∀ u : Ultrafilter (α × Emb K), Tendsto Prod.fst u.toFilter cofinite →
      ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ a v, L a v ≤ c v := by
  by_contra! h
  let T := {c : Emb K → ℝ // Emb.light c}
  have : Nonempty T := ⟨⟨_, Emb.light_zero⟩⟩
  have : IsDirectedOrder T :=
    ⟨fun a b => ⟨⟨_, a.property.max b.property⟩,
      fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩⟩
  choose a v hv using fun c : T => h c.val c.property
  let u := (Ultrafilter.of atTop).map (fun c => (a c, v c))
  have hex : ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2 := by
    rcases (u.map Prod.fst).le_cofinite_or_eq_pure with hg | ⟨x, hx⟩
    · exact loc u hg
    · refine ⟨L x, hL x, ?_⟩
      have hx' : ∀ᶠ y in (u.map Prod.fst).toFilter, y = x := by rw [hx]; simp
      filter_upwards [show ∀ᶠ p in u.toFilter, p.1 = x from hx'] with p hp
      rw [hp]
  obtain ⟨c, hc, hub⟩ := hex
  change ∀ᶠ d in (Ultrafilter.of atTop).toFilter, L (a d) (v d) ≤ c (v d) at hub
  obtain ⟨d, hd, hcd⟩ := (hub.and (Ultrafilter.of_le _
    (eventually_ge_atTop (⟨c, hc⟩ : T)))).exists
  exact (hv d).not_ge (hd.trans (hcd _))

variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FinitenessOfSupport]

variable (u : Ultrafilter (Place F × Emb K))
    (hu : Tendsto Prod.fst u.toFilter cofinite)

private def Bounded (x : F) : Prop :=
  ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter,
    p.2.abv (p.1.res x) ≤ Real.exp (c p.2)

omit [IsCurve F] [FinitenessOfSupport] in
private lemma bounded_const (x : K) : Bounded u (algebraMap K F x) := by
  refine ⟨_, Emb.light_log x, .of_forall fun p => ?_⟩
  rw [Place.res_algebraMap]
  exact Real.le_exp_log _

include hu in
private lemma mul_bounded {x y : F} (hx : Bounded u x) (hy : Bounded u y) :
    Bounded u (x * y) := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [ha', hb', hu.eventually (eventually_reg x),
    hu.eventually (eventually_reg y)] with p ha hb hx hy
  rw [p.1.res_mul hx hy]
  exact p.2.abv_mul_le ha hb

/-- Elements whose evaluations at the moving place are bounded, in the adelic sense. -/
private def ringAt (hu : Tendsto Prod.fst u.toFilter cofinite) : ValuationSubring F :=
  { add_mem' := by
      rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      refine ⟨_, (Emb.light_arch (Real.log 2)).add (ha.max hb), ?_⟩
      filter_upwards [ha', hb', hu.eventually (eventually_reg x),
        hu.eventually (eventually_reg y)] with p ha hb hx hy
      rw [p.1.res_add hx hy]
      have hx := ha.trans (Real.exp_le_exp.mpr (le_max_left _ (b p.2)))
      have hy := hb.trans (Real.exp_le_exp.mpr (le_max_right (a p.2) _))
      exact p.2.abv_add_le hx hy
    carrier := {x | Bounded u x}
    zero_mem' := (map_zero (algebraMap K F)) ▸ bounded_const u 0
    one_mem' := (map_one (algebraMap K F)) ▸ bounded_const u 1
    mul_mem' := mul_bounded u hu
    neg_mem' := by
      intro x hx
      have := mul_bounded u hu (bounded_const u (-1)) hx
      simpa using this
    mem_or_inv_mem' x := by
      rcases Ultrafilter.eventually_or.mp (.of_forall (f := u.toFilter)
        (fun p => le_total (p.2.abv (p.1.res x)) 1)) with h | h
      · exact .inl ⟨_, Emb.light_zero, by simpa⟩
      right
      refine ⟨_, Emb.light_zero, ?_⟩
      filter_upwards [h] with p hp
      rw [Place.res_inv, map_inv₀, Real.exp_zero]
      exact inv_le_one_of_one_le₀ hp }

private def Reads (P : Place F) : Prop := ∀ x : F, P.Reg x ↔ Bounded u x

include hu

private lemma ld_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ p in u.toFilter, ld (x / y) p.1 p.2 = ld x p.1 p.2 - ld y p.1 p.2 := by
  filter_upwards [hu.eventually (eventually_res_ne_zero hx),
    hu.eventually (eventually_res_ne_zero hy)] with p hx hy
  have he := p.1.res_div (p.1.reg_of_res_ne hx) ((p.1.res_ne_zero_iff.mp hy).2.le)
  rw [ld, ld, ld, he, map_div₀, Real.log_div (p.2.abv.pos hx).ne' (p.2.abv.pos hy).ne']

private lemma reads_le {P : Place F} (hP : Reads u P)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ᶠ p in u.toFilter, ld x p.1 p.2 ≤ ld y p.1 p.2) :
    -P.ord x ≤ -P.ord y := by
  rw [neg_le_neg_iff, ← sub_nonneg, ← Place.ord_div P hx hy]
  refine (hP _).mpr ⟨_, Emb.light_zero, ?_⟩
  filter_upwards [h, ld_div u hu hx hy] with p hp hdiv
  apply (Real.le_exp_log _).trans
  exact Real.exp_le_exp.mpr (show ld (x / y) _ _ ≤ 0 from hdiv.trans_le (sub_nonpos.mpr hp))

/-- An expression reduces to a log-element along the ultrafilter. -/
private lemma branch {d : Divisor F} {L} (h : Tropical d L) :
    ∃ x : F, x ≠ 0 ∧ (∀ᶠ p in u.toFilter, L p.1 p.2 = ld x p.1 p.2) ∧
      ∀ P, Reads u P → d P = -P.ord x := by
  induction h with
  | zero =>
    refine ⟨algebraMap K F 1, by simp, .of_forall fun p => ?_, fun P _ => ?_⟩
    · rw [ld, Place.res_algebraMap, map_one, Real.log_one]
      rfl
    · rw [P.ord_algebraMap, neg_zero]
      rfl
  | of_ne_zero hx =>
    exact ⟨_, hx, .of_forall fun _ => rfl, fun _ _ => by rw [Finsupp.neg_apply, divs_apply]⟩
  | sub _ _ ih jh =>
    obtain ⟨x, hx, ex, dx⟩ := ih
    obtain ⟨y, hy, ey, dy⟩ := jh
    refine ⟨x / y, div_ne_zero hx hy, ?_, fun P hp => ?_⟩
    · filter_upwards [ex, ey, ld_div u hu hx hy] with p ex ey e
      simp only [Pi.sub_apply, ex, ey, e]
    · rw [Finsupp.sub_apply, dx P hp, dy P hp, Place.ord_div P hx hy, neg_sub_neg, neg_sub]
  | sup _ _ ih jh =>
    obtain ⟨x, hx, ex, dx⟩ := ih
    obtain ⟨y, hy, ey, dy⟩ := jh
    rcases Ultrafilter.eventually_or.mp (.of_forall (f := u.toFilter)
      (fun p => le_total (ld x p.1 p.2) (ld y p.1 p.2))) with le | le
    · refine ⟨y, hy, ?_, fun P hp => ?_⟩
      · filter_upwards [ex, ey, le] with p ex ey le
        simp only [Pi.sup_apply, ex, ey, sup_eq_right.mpr le]
      · rw [Finsupp.sup_apply, dx P hp, dy P hp,
          sup_eq_right.mpr (reads_le u hu hp hx hy le)]
    · refine ⟨x, hx, ?_, fun P hp => ?_⟩
      · filter_upwards [ex, ey, le] with p ex ey le
        simp only [Pi.sup_apply, ex, ey, sup_eq_left.mpr le]
      · rw [Finsupp.sup_apply, dx P hp, dy P hp,
          sup_eq_left.mpr (reads_le u hu hp hy hx le)]

private lemma limit_upper {d : Divisor F} {L} (h : Tropical d L) (hd : d ≤ 0) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ᶠ p in u.toFilter, L p.1 p.2 ≤ c p.2 := by
  obtain ⟨x, hx, ex, dx⟩ := branch u hu h
  have hb : Bounded u x := by
    by_cases ht : ringAt u hu = ⊤
    · change x ∈ ringAt u hu
      rw [ht]; trivial
    obtain ⟨P, hP⟩ := place_of_not_top _ ht (bounded_const u)
    have hd := hd P
    rw [dx P hP] at hd
    exact (hP x).mp (neg_nonpos.mp hd)
  obtain ⟨c, hc, ec⟩ := hb
  refine ⟨c, hc, ?_⟩
  filter_upwards [ex, ec, hu.eventually (eventually_res_ne_zero hx)] with p ex ec hx
  exact ex.trans_le ((Real.log_le_iff_le_exp (p.2.abv.pos hx)).mpr ec)

omit hu

namespace Tropical

variable {d e : Divisor F} {L M : Place F → Emb K → ℝ}

lemma compare (h : Tropical d L) (g : Tropical e M) (hle : d ≤ e) :
    ∃ c : Emb K → ℝ, Emb.light c ∧ ∀ P v, L P v ≤ M P v + c v := by
  obtain ⟨c, hc, hub⟩ := uniform _ (h.sub g).light
    (fun u hu => limit_upper u hu (h.sub g) (sub_nonpos.mpr hle))
  exact ⟨c, hc, fun P v => sub_le_iff_le_add'.mp (hub P v)⟩

lemma compare_mean (h : Tropical d L) (g : Tropical e M) (hle : d ≤ e) :
    ∃ C, ∀ P, Emb.mean K (L P) ≤ Emb.mean K (M P) + C := by
  obtain ⟨c, hc, hub⟩ := h.compare g hle
  refine ⟨Emb.mean K c, fun P => ?_⟩
  rw [← map_add]
  exact Emb.mean_mono (h.light P) ((g.light P).add hc) (hub P)

lemma compare_abs (h : Tropical d L) (g : Tropical d M) :
    ∃ C, ∀ P, |Emb.mean K (L P) - Emb.mean K (M P)| ≤ C := by
  obtain ⟨c, hc⟩ := h.compare_mean g le_rfl
  obtain ⟨b, hb⟩ := g.compare_mean h le_rfl
  exact ⟨max c b, fun P => abs_sub_le_iff.mpr
    ⟨le_max_of_le_left (sub_le_iff_le_add'.mpr (hc P)),
     le_max_of_le_right (sub_le_iff_le_add'.mpr (hb P))⟩⟩

end Tropical

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
section

/-!
# Slopes of the local heights

Our local-height recipe for divisor D has slope exactly D.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

open OAI.NumberTheory.Transcendence.Arith Filter

variable {F : Type} [Field F] [Algebra K F]

private lemma loc_single (P Q : Place F) (n : ℤ) :
    loc Q (Finsupp.single P n) = n • detector P Q := by
  rw [loc, Finsupp.liftAddHom_apply_single]
  rfl

lemma loc_nonneg (Q : Place F) {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ loc Q D := by
  refine divisor_nonneg_induction (M := fun D => 0 ≤ loc Q D) ?_ ?_ D hD
  · rw [map_zero]
  · intro D _ ih P
    rw [map_add, loc_single, one_smul]
    exact add_nonneg ih (fun v => le_max_left _ _)

variable [IsCurve F]

lemma ld_tropical [FinitenessOfSupport] (x : F) : Tropical (-divs x) (ld x) := by
  by_cases hx : x = 0
  · have h : ld x = 0 := by
      funext P v
      simp [ld, hx]
    rw [h, hx, divs_zero, neg_zero]
    exact .zero
  exact .of_ne_zero hx

variable [RiemannRochBounds]

private lemma singlePole_spec (P : Place F) :
    P.ord (singlePole P) < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord (singlePole P) := by
  obtain ⟨n, hn, x, hx⟩ := ((eventually_gt_atTop 0).and P.exists_poles_single).exists
  unfold singlePole
  refine Classical.epsilon_spec (p := fun x =>
    P.ord x < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord x) ⟨x, ?_, fun Q hQ => ?_⟩
  · rwa [← poles_apply_pos, hx, Finsupp.single_eq_same]
  · exact poles_apply_eq_zero.mp (by rw [hx, Finsupp.single_eq_of_ne hQ])

private lemma detector_tropical (P : Place F) :
    Tropical (Finsupp.single P 1) (detector P) := by
  have hp : P.ord (parameter P) = 1 := Classical.epsilon_spec P.exists_ord_one
  obtain ⟨hv, hv'⟩ := singlePole_spec P
  have he : Finsupp.single P 1 =
      0 ⊔ (- -divs (parameter P) ⊓ -divs (singlePole P)) := by
    rw [neg_neg]
    apply Finsupp.ext
    intro Q
    simp only [Finsupp.sup_apply, Finsupp.zero_apply, Finsupp.inf_apply, Finsupp.neg_apply,
      divs_apply]
    by_cases h : Q = P
    · subst Q
      rw [Finsupp.single_eq_same, hp]
      omega
    · rw [Finsupp.single_eq_of_ne h]
      specialize hv' Q h
      omega
  rw [he]
  exact Tropical.zero.sup ((ld_tropical _).neg.inf (ld_tropical _))

lemma loc_tropical (D : Divisor F) : Tropical D (fun Q => loc Q D) := by
  induction D using Finsupp.induction with
  | zero =>
    simp_rw [map_zero]
    exact .zero
  | single_add P n D _ _ ih =>
    simp_rw [map_add, loc_single]
    have ht := (detector_tropical P).zsmul n
    have e : n • (1 : ℤ) = n := by simp
    rw [Finsupp.smul_single, e] at ht
    exact ht.add ih

end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight

end
end
