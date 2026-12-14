import Conjectures.Erdos.P324.PlaneCurves

-- Four-term estimates from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- ported and specialized to 4.36.0 using the CRX sources and changes.
-- Apache License, Version 2.0. See P324 for versions, credits and modifications.

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
variable {F : Type} [Field F] [Algebra K F]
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
noncomputable section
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
private def ringAt (hu : Tendsto Prod.fst u.toFilter cofinite) : ValuationSubring F := {
  carrier := {x | Bounded u x}
  zero_mem' := (map_zero (algebraMap K F)) ▸ bounded_const u 0
  one_mem' := (map_one (algebraMap K F)) ▸ bounded_const u 1
  mul_mem' := mul_bounded u hu, add_mem' := by
    rintro x y ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨_, (Emb.light_arch (Real.log 2)).add (ha.max hb), ?_⟩
    filter_upwards [ha', hb', hu.eventually (eventually_reg x),
      hu.eventually (eventually_reg y)] with p ha hb hx hy
    rw [p.1.res_add hx hy]
    have hx := ha.trans (Real.exp_le_exp.mpr (le_max_left _ (b p.2)))
    have hy := hb.trans (Real.exp_le_exp.mpr (le_max_right (a p.2) _))
    exact p.2.abv_add_le hx hy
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
    exact inv_le_one_of_one_le₀ hp
}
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
noncomputable section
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

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Basic
noncomputable section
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
noncomputable section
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
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
variable (E : Num) [NumberField E]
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

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Radical
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith Filter
variable {F : Type} [Field F] [Algebra K F]
variable {ι κ : Type}
section
variable [Fintype ι] [Nonempty ι]
private def spread {G : Type} [AddCommGroup G] [SemilatticeSup G] (f : ι → G) : G :=
  Finset.univ.sup' Finset.univ_nonempty fun ij : ι × ι => f ij.1 - f ij.2
private lemma spread_nonneg {G : Type} [AddCommGroup G] [SemilatticeSup G] (f : ι → G) :
    0 ≤ spread f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  unfold spread
  rw [← sub_self (f i)]
  exact Finset.le_sup' (fun ij => f ij.1 - f ij.2) (Finset.mem_univ (i, i))
private lemma spread_nonpos {G : Type} [AddCommGroup G] [SemilatticeSup G]
    [IsOrderedAddMonoid G] (f : ι → G) :
    spread f ≤ 0 ↔ ∀ i j, f i = f j := by
  simp only [spread, Finset.sup'_le_iff, Finset.mem_univ, forall_const, Prod.forall, sub_nonpos]
  exact ⟨fun h i j => le_antisymm (h i j) (h j i), fun h i j => (h i j).le⟩
private def slope (x : ι → F) : Divisor F :=
  spread (fun i => -divs (x i))
private def value (x : ι → F) : Place F → Emb K → ℝ :=
  spread (fun i => ld (x i))
private lemma value_nonpos (x : ι → F) (P : Place F) (hx : ∀ i, P.res (x i) ≠ 0)
    (v : Emb K) :
    value x P v ≤ 0 ↔ ∀ i j, v.abv (P.res (x i)) = v.abv (P.res (x j)) := by
  rw [value, spread, Finset.sup'_apply, Finset.sup'_apply]
  refine (spread_nonpos (fun i => ld (x i) P v)).trans ?_
  exact ⟨fun h i j => Real.log_injOn_pos (v.abv.pos (hx i)) (v.abv.pos (hx j)) (h i j),
    fun h i j => congrArg Real.log (h i j)⟩
variable [IsCurve F] [FinitenessOfSupport]
private lemma spread_tropical (x : ι → F) : Tropical (slope x) (value x) :=
  Tropical.sup' _ Finset.univ_nonempty fun _ => (ld_tropical _).sub (ld_tropical _)
private lemma slope_pos (x : ι → F) (P : Place F) :
    0 < slope x P ↔ P ∈ marks x := by
  have e : slope x P = spread (fun i => (-divs (x i)) P) :=
    Finset.apply_sup'_eq_sup'_comp _ (fun D : Divisor F => D P)
      (fun _ _ => Finsupp.sup_apply ..)
  simp [e, ← not_le, spread_nonpos, marks]
private lemma slope_le [Fintype κ] [Nonempty κ]
    (x : ι → F) (y : κ → F) (D : Divisor F) (hD : 0 ≤ D)
    (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ n : ℕ, slope x ≤ n • (slope y + D) := by
  refine ⟨(deg (slope x)).toNat, fun P => ?_⟩
  rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply]
  have hy : 0 ≤ slope y P := (show 0 ≤ slope y from spread_nonneg _) P
  rcases le_or_gt (slope x P) 0 with h | h
  · exact h.trans (mul_nonneg (Int.natCast_nonneg _) (add_nonneg hy (hD P)))
  have hp : 0 < slope y P + D P := by
    rcases hs ((slope_pos x P).mp h) with hm | hm
    · exact add_pos_of_pos_of_nonneg ((slope_pos y P).mpr hm) (hD P)
    · exact add_pos_of_nonneg_of_pos hy
        (lt_of_le_of_ne' (hD P) (Finsupp.mem_support_iff.mp hm))
  have hdeg : slope x P ≤ deg (slope x) := coeff_le_deg (spread_nonneg _) P
  exact hdeg.trans ((Int.self_le_toNat _).trans
    (le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)))
end
variable [IsCurve F] [RiemannRochBounds]
variable [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
private lemma compare_charge
    (x : ι → F) (y : κ → F) (D : Divisor F) (hD : 0 ≤ D)
    (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (c : Emb K → ℝ), Emb.light c ∧ (∀ v, 0 ≤ c v) ∧
      ∀ (P : Place F), (∀ i, P.res (x i) ≠ 0) → (∀ i, P.res (y i) ≠ 0) →
        ∀ (E : Num) [NumberField E], (∀ a ∈ s, P.res a ∈ E) → ∀ v : Emb K,
        charge E (P.res ∘ x) v ≤ charge E (P.res ∘ y) v + loc P D v + c v := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨n, hn⟩ := slope_le x y D hD hs
  obtain ⟨c, hc, hub⟩ := (spread_tropical x).compare
    (((spread_tropical y).add (loc_tropical D)).nsmul n) hn
  obtain ⟨s, hs⟩ := (spread_tropical x).granularity
  obtain ⟨t, ht⟩ := (loc_tropical D).granularity
  refine ⟨s ∪ t, _, hc.abs, fun _ => abs_nonneg _, fun P hx hy E _ h v => ?_⟩
  have hl : 0 ≤ loc P D v := loc_nonneg P hD v
  have hr := charge_nonneg E (P.res ∘ y) v
  rw [charge]
  split
  · exact add_nonneg (add_nonneg hr hl) (abs_nonneg _)
  next hxx =>
    rcases le_or_gt (loc P D v) 0 with hl' | hl'
    · rw [charge]
      split
      next hyy =>
        have gx := hs P E (fun a ha => h a (Finset.mem_union_left _ ha)) v
          (lt_of_not_ge ((value_nonpos x P hx v).not.mpr hxx))
        have hb := hub P v
        change value x P v ≤ n • (value y P v + loc P D v) + c v at hb
        have gy := (value_nonpos y P hy v).mpr hyy
        apply gx.trans (hb.trans (add_le_add _ (le_abs_self _)))
        exact (nsmul_nonpos (add_nonpos gy hl') n).trans (add_nonneg le_rfl hl)
      · exact (le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right (abs_nonneg _))
    · have g := ht P E (fun a ha => h a (Finset.mem_union_right _ ha)) v hl'
      exact (g.trans (le_add_of_nonneg_left hr)).trans (le_add_of_nonneg_right (abs_nonneg _))
omit [RiemannRochBounds] in
private lemma mean_lower (p : Nat.Primes) {f : Emb K → ℝ} (hf : Emb.light f)
    (hn : ∀ v, 0 ≤ f v) {L : ℝ} (hL : ∀ v, v.base = some p → L ≤ f v) :
    L ≤ Emb.mean K f := by
  apply le_trans _ (Emb.contribution_le_mean (some p) hf hn)
  rw [Emb.contribution_apply]
  obtain ⟨B, hB⟩ := hf.bounded
  exact (Emb.localMean_mem_Icc (b := B) (fun _ =>
    ⟨hL _ rfl, le_of_abs_le (hB _)⟩)).1
private lemma loc_lower (D : Divisor F) (z : F) (m : ℕ)
    (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ B, ∀ P v, ld z P v / m ≤ loc P D v + B := by
  have h : -divs z ≤ m • D := le_trans le_sup_left hz
  obtain ⟨c, hc, hub⟩ := (ld_tropical z).compare ((loc_tropical D).nsmul m) h
  obtain ⟨B, hB⟩ := hc.bounded
  refine ⟨B / m, fun P v => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [div_le_iff₀' hm', mul_add, mul_div_cancel₀ _ hm'.ne']
  apply (hub P v).trans (add_le_add _ (le_of_abs_le (hB v)))
  exact (nsmul_eq_mul _ _).le
lemma rad_compare_save
    (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support)
    (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb K, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (P.res ∘ x) ≤ rad E (P.res ∘ y) + divHt P D - M / m + C := by
  classical
  obtain ⟨s, c, hc, hcn, hcomp⟩ := compare_charge x y D hD hs
  obtain ⟨B, hB⟩ := loc_lower D z m hm hz
  let L := Real.log p.val
  let t := ((Set.finite_range x).union (Set.finite_range y)).toFinset
  refine ⟨s ∪ t, Emb.mean K c + B + L, ?_⟩
  have hevx : ∀ᶠ P : Place F in cofinite, ∀ i, (P.res ∘ x) i ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hx i)
  have hevy : ∀ᶠ P : Place F in cofinite, ∀ i, (P.res ∘ y) i ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hy i)
  filter_upwards [hevx, hevy] with P hx hy E _ h M hM
  obtain ⟨lx, ex⟩ := mean_charge E (x := P.res ∘ x)
    (fun i => h (x i) (Finset.mem_union_right _
      (Set.Finite.mem_toFinset _ |>.mpr (.inl (Set.mem_range_self i))))) hx
  obtain ⟨ly, ey⟩ := mean_charge E (x := P.res ∘ y)
    (fun i => h (y i) (Finset.mem_union_right _
      (Set.Finite.mem_toFinset _ |>.mpr (.inr (Set.mem_range_self i))))) hy
  have surplus :
      M / m - B - L ≤ Emb.mean K
        (fun v => charge E (P.res ∘ y) v + loc P D v + c v - charge E (P.res ∘ x) v) := by
    refine mean_lower p (((ly.add ((loc_tropical D).light P)).add hc).sub lx) ?_ ?_
    · exact fun v => sub_nonneg.mpr (hcomp P hx hy E
        (fun a ha => h a (Finset.mem_union_left _ ha)) v)
    · intro v hv
      have hlow : M / m - B ≤ loc P D v := sub_le_iff_le_add.mpr
        ((div_le_div_of_nonneg_right (hM v hv) (Nat.cast_nonneg m)).trans (hB P v))
      exact sub_le_sub
        ((hlow.trans (le_add_of_nonneg_left (charge_nonneg ..))).trans
          (le_add_of_nonneg_right (hcn v)))
        ((charge_le ..).trans (gamma_le E hv))
  rw [Emb.mean_sub, Emb.mean_add, Emb.mean_add, ex, ey] at surplus
  rw [show divHt P D = Emb.mean K (loc P D) from rfl]
  linarith only [surplus]
lemma rad_compare
    (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) →
      rad E (P.res ∘ x) ≤ rad E (P.res ∘ y) + divHt P D + C := by
  obtain ⟨s, C, h⟩ := rad_compare_save x y hx hy D hD hs
    ⟨2, Nat.prime_two⟩ 1 1 Nat.one_pos (by simpa)
  refine ⟨s, C, ?_⟩
  filter_upwards [h] with P h E _ hE
  simpa using h E hE 0 (by simp)
end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Evaluation
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open Filter
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FinitenessOfSupport]
private lemma res_mem_aux (S : Set F) (hS : IntermediateField.adjoin K S = ⊤) (x : F) :
    ∀ᶠ a : Finset K × Place F in atTop ×ˢ cofinite, ∀ E : Num,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E := by
  classical
  have hx : x ∈ IntermediateField.adjoin K S := by rw [hS]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact .of_forall fun _ _ _ h => h x hx
  | algebraMap c =>
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop ({c} : Finset K))]
      with a ha E hc _
    rw [Place.res_algebraMap]
    exact hc c (ha (Finset.mem_singleton_self _))
  | inv x _ ih =>
    filter_upwards [ih] with a ih E hc h
    rw [Place.res_inv]
    exact E.inv_mem (ih E hc h)
  | add x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_add hx hy]
    exact E.add_mem (ih E hc h) (jh E hc h)
  | mul x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_mul hx hy]
    exact E.mul_mem (ih E hc h) (jh E hc h)
lemma res_mem (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
    (s : Finset F) :
    ∃ E₀ : Num, NumberField E₀ ∧
      ∀ᶠ P : Place F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E := by
  classical
  have hev : ∀ᶠ a : Finset K × Place F in atTop ×ˢ cofinite, ∀ x ∈ s, ∀ E : Num,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E :=
    s.eventually_all.mpr fun x _ => res_mem_aux S hS x
  obtain ⟨t, ht⟩ := hev.curry.exists
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (t : Set K)) :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  refine ⟨_, NumberField.of_module_finite ℚ (IntermediateField.adjoin ℚ (t : Set K)), ?_⟩
  filter_upwards [ht] with P ht E hE h x hx
  exact ht x hx E (fun y hy => hE (IntermediateField.subset_adjoin _ _ hy)) h
end OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightMachine
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
theorem heightMachine [FunctionFieldTheory] : HeightMachine where
  divHt_nonneg := CurveHeight.divHt_nonneg
  divHt_lineDiv := CurveHeight.divHt_lineDiv
  divHt_poles := CurveHeight.divHt_poles
  divHt_divs := CurveHeight.divHt_divs
  divHt_equiv := CurveHeight.divHt_equiv
  divHt_lower := CurveHeight.divHt_lower
  rad_compare := CurveHeight.rad_compare
  rad_compare_save := CurveHeight.rad_compare_save
  res_mem := CurveHeight.res_mem
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimateStatement
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
def Sufficiency : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [IsCurve F]
    (x : Fin 4 → F), (∀ i, x i ≠ 0) →
    IntermediateField.adjoin K (Set.range x) = ⊤ →
    ∀ c : ℝ, 0 < c →
    (2 ≤ genus F ∨
     (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks x).ncard)) →
    ∀ u : ℝ, 0 < u → ∃ C : ℝ,
      ∀ (P : Place F) (E : Num) [NumberField E],
        (∀ i, P.res (x i) ∈ E) →
        hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ x) + C * cost u E
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.ABC.DiscriminantBound
noncomputable section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Arith Module Real
variable {K : Type*} [Field K] [NumberField K]
private def gram (x y : Fin (finrank ℚ K) → K) : Matrix (Fin (finrank ℚ K)) (Fin (finrank ℚ K)) ℚ :=
  Matrix.of fun i j => Algebra.trace ℚ K (x i * y j)
private lemma gram_self_det (x : Fin (finrank ℚ K) → K) :
    (gram x x).det = Algebra.discr ℚ x := rfl
private lemma trace_le {x : K} {A : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ exp A) :
    ‖Algebra.trace ℚ K x‖ ≤ exp (log (finrank ℚ K) + A) := by
  rw [← norm_algebraMap' ℂ, trace_eq_sum_embeddings, exp_add,
    exp_log (by exact_mod_cast Module.finrank_pos)]
  refine (norm_sum_le ..).trans ?_
  exact (Finset.sum_le_sum (fun σ _ => h (InfinitePlace.mk σ.toRingHom))).trans_eq (by
    simp [AlgHom.card])
private lemma gram_det_bound {x y : Fin (finrank ℚ K) → K}
    (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i))
    {A : ℝ} (ha : ∀ i (v : InfinitePlace K), v (x i) ≤ exp A)
    {B : Fin (finrank ℚ K) → ℝ} (hb : ∀ i (v : InfinitePlace K), v (y i) ≤ exp (B i)) :
    ∃ d : ℤ, (d : ℚ) = (gram x y).det ∧
      |(d : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + A) + ∑ i, B i) := by
  have hi : IsIntegral ℤ (gram x y).det :=
    IsIntegral.det (fun i j => Algebra.isIntegral_trace ((hx i).mul (hy j)))
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  refine ⟨d, hd, ?_⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  have aw (r : ℚ) : Gauge.abv (Place.inf w) r = ‖r‖ := by
    rw [Gauge.abv_place]
    change w r = _
    simpa only [Rat.cast_id] using w.map_ratCast r
  have g := Gauge.abv_det_le (Gauge.isSeminorm_abv (Place.inf w)) (gram x y)
    (fun _ => log (finrank ℚ K) + A) B (by
      intro i j
      rw [aw, add_assoc]
      refine trace_le (fun v => ?_)
      rw [map_mul, exp_add]
      exact mul_le_mul (ha i v) (hb j v) (v.val.nonneg _) (exp_pos _).le)
  rw [aw, ← hd, Gauge.arch_eq (by rfl), Fintype.card_fin, Finset.sum_const] at g
  convert g using 1
  · simp [Int.norm_eq_abs]
  · simp
    ring_nf
private lemma abs_field_discr_le (b : Basis (Fin (finrank ℚ K)) ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := b.indexEquiv (integralBasis K)
  let c := b.reindex e
  let P := (integralBasis K).toMatrix c
  have key : Algebra.discr ℚ b = P.det ^ 2 * discr K := by
    calc
      _ = Algebra.discr ℚ c := by rw [show c = b.reindex e from rfl, Basis.coe_reindex,
        Algebra.discr_reindex]
      _ = _ := by
        rw [coe_discr, ← Algebra.discr_of_matrix_vecMul]
        unfold P
        rw [Basis.toMatrix_map_vecMul]
  have hi : IsIntegral ℤ P.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨c j, by unfold c; rw [Basis.reindex_apply]; exact h _⟩
    unfold P
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  rw [← hd] at key
  have nd : d ≠ 0 := fun h => Algebra.discr_not_zero_of_basis ℚ b (by simp [key, h])
  rw [key, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀
    (by exact_mod_cast Int.one_le_abs nd))
variable (b : Basis (Fin (finrank ℚ K)) ℚ K) (h : ∀ i, IsIntegral ℤ (b i)) {A : ℝ}
  (ha : ∀ i (v : InfinitePlace K), v (b i) ≤ exp A)
include h ha
private lemma determinant :
    ∃ D : ℤ, (D : ℚ) = Algebra.discr ℚ b ∧
      |(D : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + 2 * A)) := by
  obtain ⟨D, hD, g⟩ := gram_det_bound h h ha (B := fun _ => A) ha
  refine ⟨D, hD.trans (gram_self_det b), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  convert g using 2
  ring
lemma logRootDiscriminant_le_of_basis : logRootDiscriminant K ≤ 2 * log (finrank ℚ K) + 2 * A := by
  obtain ⟨D, hD, g⟩ := determinant b h ha
  rw [logRootDiscriminant, div_le_iff₀' (by exact_mod_cast Module.finrank_pos),
    log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))]
  have hd := abs_field_discr_le b h
  rw [← hD] at hd
  exact le_trans (by exact_mod_cast hd) g
end OAI.NumberTheory.ABC
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CompositumCost
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open NumberField Module Real OAI.NumberTheory.Transcendence.Exponential.RR.K
private lemma bound_of_small_spanning {L : Type} [Field L] [NumberField L]
    {S : Set L} {A : ℝ} (hs : Submodule.span ℚ S = ⊤)
    (h : ∀ x ∈ S, IsIntegral ℤ x ∧ ∀ w : InfinitePlace L, w x ≤ exp A) :
    normalizedLogDiscriminant L ≤ 2 * log (finrank ℚ L) + 2 * A := by
  let b := Basis.ofSpan hs.ge
  let c := b.reindex (b.indexEquiv (finBasis ℚ L))
  have hc i : c i ∈ S := by
    rw [show c i = _ from b.reindex_apply _ i]
    exact Basis.ofSpan_subset hs.ge (Set.mem_range_self _)
  exact OAI.NumberTheory.ABC.logRootDiscriminant_le_of_basis c (fun i => (h _ (hc i)).1) (fun i => (h _ (hc i)).2)
private lemma exp_scale (L : Type) [Field L] [NumberField L] :
    exp (log 64 + normalizedLogDiscriminant L) = 64 * rootDiscr L := by
  have hl : normalizedLogDiscriminant L = log (rootDiscr L) := by
    rw [SpanCost.log_rootDiscr, normalizedLogDiscriminant, log_abs]
  rw [hl, exp_add, exp_log (by norm_num),
    exp_log (zero_lt_one.trans_le (SpanCost.root_one_le L))]
variable {Ω : Type} [Field Ω] [CharZero Ω] (E k : IntermediateField ℚ Ω)
open scoped TensorProduct
open Algebra.TensorProduct IntermediateField
private lemma basic_bound [NumberField E] [NumberField k] [NumberField ↥(E ⊔ k)] :
    normalizedLogDiscriminant ↥(E ⊔ k) ≤
      2 * log (finrank ℚ ↥(E ⊔ k)) +
      2 * ((log 64 + normalizedLogDiscriminant E) + (log 64 + normalizedLogDiscriminant k)) := by
  obtain ⟨b, hb⟩ := SpanCost.small_basis E
  obtain ⟨c, hc⟩ := SpanCost.small_basis k
  let f := productMap E.val k.val
  have hf : f.range = (E ⊔ k).toSubalgebra := by
    rw [productMap_range, range_val, range_val, sup_toSubalgebra_of_left]
  let g : E ⊗[ℚ] k →ₐ[ℚ] ↥(E ⊔ k) :=
    f.codRestrict _ (fun x => hf ▸ Set.mem_range_self x)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ : x.val ∈ f.range := hf.symm ▸ x.property
    exact ⟨y, Subtype.ext hy⟩
  have hS : Submodule.span ℚ (g.toLinearMap '' Set.range (b.tensorProduct c)) = ⊤ := by
    rw [← Submodule.map_span, Basis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hg
  let iE := inclusion (show E ≤ E ⊔ k from le_sup_left)
  let ik := inclusion (show k ≤ E ⊔ k from le_sup_right)
  apply bound_of_small_spanning hS
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  rw [Basis.tensorProduct_apply, show g.toLinearMap (b i ⊗ₜ[ℚ] c j) =
    iE (b i) * ik (c j) from Subtype.ext (productMap_apply_tmul ..)]
  constructor
  · exact ((hb i).1.map iE).mul ((hc j).1.map ik)
  intro w
  have hi : w (iE (b i)) ≤ exp (log 64 + normalizedLogDiscriminant E) := by
    rw [exp_scale]
    exact (hb i).2 (w.comap iE.toRingHom)
  have hj : w (ik (c j)) ≤ exp (log 64 + normalizedLogDiscriminant k) := by
    rw [exp_scale]
    exact (hc j).2 (w.comap ik.toRingHom)
  rw [map_mul, exp_add]
  exact mul_le_mul hi hj (w.val.nonneg _) (exp_pos _).le
private lemma scalar {d c δ v : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hv : 0 < v) :
    1 + 2 * (log d + δ + c) ≤
      (1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + δ)) := by
  have he : d ^ v ≤ d ^ v * (1 + δ) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hk := (one_le_rpow hd hv.le).trans he
  have ha : log d ≤ v⁻¹ * (d ^ v * (1 + δ)) := by
    apply (log_le_rpow_div (by positivity) hv).trans
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hb : δ ≤ d ^ v * (1 + δ) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hd hv.le))
  have hc' : c ≤ c * (d ^ v * (1 + δ)) := le_mul_of_one_le_right hc hk
  linear_combination hk + 2 * ha + 2 * hb + 2 * hc'
theorem bound_sup_cost [NumberField k] {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (E : IntermediateField ℚ Ω) [NumberField E] [NumberField ↥(E ⊔ k)],
      cost (u / 2) ↥(E ⊔ k) ≤ C * cost u E := by
  let v := u / 2
  let n : ℝ := finrank ℚ k
  let c := log n + normalizedLogDiscriminant k + 2 * log 64
  have hv : 0 < v := half_pos hu
  have hn : 1 ≤ n := by unfold n; exact_mod_cast finrank_pos
  have hk : 0 ≤ normalizedLogDiscriminant k := OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨n ^ v * (1 + 2 * (v⁻¹ + 1 + c)), ?_⟩
  intro E _ _
  let d : ℝ := finrank ℚ E
  let D : ℝ := finrank ℚ ↥(E ⊔ k)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast finrank_pos
  have hD : 0 < D := by unfold D; exact_mod_cast finrank_pos
  have hr : D ≤ d * n := by unfold D d n; exact_mod_cast E.finrank_sup_le k
  have hl : log D ≤ log d + log n := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hD hr
  have h : normalizedLogDiscriminant ↥(E ⊔ k) ≤ 2 * (log d + normalizedLogDiscriminant E + c) := by
    unfold c
    linear_combination basic_bound E k + 2 * hl
  have hs := (add_le_add_right h 1).trans (scalar hd hc (OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _) hv)
  calc
    cost (u / 2) ↥(E ⊔ k)
        ≤ (d * n) ^ v * ((1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + normalizedLogDiscriminant E))) :=
          mul_le_mul (rpow_le_rpow hD.le hr hv.le) hs
            (add_nonneg zero_le_one (OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _)) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity), cost,
        show (finrank ℚ E : ℝ) = d from rfl, show u = v + v by unfold v; ring,
        rpow_add (by positivity)]
      ring
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.ReducedDivisor
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Classical
variable {F : Type} [Field F] [Algebra K F] (s : Finset (Place F))
def reduced : Divisor F :=
  ⟨s, fun P => if P ∈ s then 1 else 0, by simp⟩
@[simp] lemma support_reduced : (reduced s).support = s := rfl
lemma reduced_apply (P) : reduced s P = if P ∈ s then 1 else 0 := rfl
lemma reduced_nonneg : 0 ≤ reduced s := fun P => by
  rw [Finsupp.coe_zero, Pi.zero_apply, reduced_apply]
  split <;> simp
@[simp] lemma deg_reduced : deg (reduced s) = s.card := by
  rw [deg_apply, support_reduced, Finset.sum_congr rfl
    (show ∀ P ∈ s, reduced s P = 1 from fun _ h => ite_eq_left h)]
  simp
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
noncomputable section
open Polynomial hiding map_ne_zero
namespace OAI.NumberTheory.Vojta.Unbounded
namespace Belyi
variable {K : Type*} [Field K] [CharZero K]
private def Solves (S : Set K) : Prop :=
  ∃ f : ℚ[X], 0 < f.natDegree ∧ ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 →
    aeval x f = 0 ∨ aeval x f = 1
private lemma compose {S T : Set K} {f : ℚ[X]} (h : Solves T)
    (hf : 0 < f.natDegree)
    (hs : ∀ x : K, x ∈ S ∨ aeval x (derivative f) = 0 → aeval x f ∈ T) :
    Solves S := by
  obtain ⟨g, hg, maps⟩ := h
  refine ⟨g.comp f, by rw [natDegree_comp]; exact Nat.mul_pos hg hf, fun x hx => ?_⟩
  rw [aeval_comp]
  apply maps
  rcases hx with hx | hx
  · exact .inl (hs x (.inl hx))
  rw [derivative_comp, map_mul, aeval_comp, mul_eq_zero] at hx
  exact hx.imp_left fun h => hs x (.inr h)
private lemma exists_exponents {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ m n : ℕ, ((m : ℚ) + 1) * (c - b) + ((n : ℚ) + 1) * (c - a) = 0 := by
  let r := (c - a) / (b - c)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero r.den_pos.ne'
  have hr : 0 < r.num := Rat.num_pos.mpr (div_pos (sub_pos.mpr hac) (sub_pos.mpr hcb))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r.num = (m : ℤ) + 1 := ⟨(r.num - 1).toNat, by omega⟩
  have hr' := (div_eq_div_iff (by exact_mod_cast r.den_pos.ne')
    (sub_pos.mpr hcb).ne').mp (show (r.num : ℚ) / r.den = (c - a) / (b - c) from r.num_div_den)
  rw [hn, hm] at hr'
  push_cast at hr'
  exact ⟨m, n, by linear_combination -hr'⟩
variable (K) in
private lemma merge {a b c : ℚ} (hac : a < c) (hcb : c < b) :
    ∃ f : ℚ[X], 0 < f.natDegree ∧ aeval a f = 0 ∧ aeval b f = 0 ∧ aeval c f = 1 ∧
      ∀ x : K, aeval x (derivative f) = 0 →
        x = algebraMap ℚ K a ∨ x = algebraMap ℚ K b ∨ x = algebraMap ℚ K c := by
  obtain ⟨m, n, hmn⟩ := exists_exponents hac hcb
  let d := (c - a) ^ (m + 1) * (c - b) ^ (n + 1)
  have hd : d ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr hac.ne')) (pow_ne_zero _ (sub_ne_zero.mpr hcb.ne))
  let f := C d⁻¹ * ((X - C a) ^ (m + 1) * (X - C b) ^ (n + 1))
  have ha : aeval a f = 0 := by simp [f]
  have hb : aeval b f = 0 := by simp [f]
  have hc : aeval c f = 1 := by simpa [f] using inv_mul_cancel₀ hd
  refine ⟨f, Nat.pos_of_ne_zero (fun h => ?_), ha, hb, hc,
    fun x hx => ?_⟩
  · apply zero_ne_one (α := ℚ)
    rw [← ha, ← hc, eq_C_of_natDegree_eq_zero h, aeval_C, aeval_C]
  · have hlin :
        C ((m : ℚ) + 1) * (X - C b) + C ((n : ℚ) + 1) * (X - C a) =
        C ((m : ℚ) + 1 + (n + 1)) * (X - C c) := by
      have := congrArg C hmn
      simp only [map_mul, map_sub, map_add, map_zero] at this ⊢
      linear_combination this
    have hderiv : derivative f =
        C d⁻¹ * ((C ((m : ℚ) + 1 + (n + 1)) * (X - C c)) *
          ((X - C a) ^ m * (X - C b) ^ n)) := by
      rw [← hlin]
      dsimp only [f]
      rw [derivative_C_mul, derivative_mul, derivative_pow_succ, derivative_pow_succ,
        derivative_X_sub_C, derivative_X_sub_C, pow_succ _ m, pow_succ _ n]
      generalize X - C a = A
      generalize X - C b = B
      ring
    by_contra! h
    refine (show aeval x (derivative f) ≠ 0 from ?_) hx
    rw [hderiv]
    simp only [map_mul, map_sub, map_pow, aeval_C, aeval_X]
    exact mul_ne_zero ((map_ne_zero _).mpr (inv_ne_zero hd))
      (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (by positivity))
        (sub_ne_zero.mpr h.2.2)) (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.1))
          (pow_ne_zero _ (sub_ne_zero.mpr h.2.1))))
private lemma rational_step (S : Finset ℚ) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    Solves (algebraMap ℚ K '' S) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hbase : ∀ x ∈ S, x = 0 ∨ x = 1
    · refine ⟨X, by simp, fun x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · rcases hbase y hy with rfl | rfl <;> simp
      · simp at hx
    obtain ⟨a, ha, b, hb, c, hc, hac, hcb⟩ :
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < c ∧ c < b := by
      push Not at hbase
      obtain ⟨x, hx, hx₀, hx₁⟩ := hbase
      rcases lt_or_gt_of_ne hx₀ with hx₀ | hx₀
      · exact ⟨_, hx, _, h₁, _, h₀, hx₀, zero_lt_one⟩
      rcases lt_or_gt_of_ne hx₁ with hx₁ | hx₁
      · exact ⟨_, h₀, _, h₁, _, hx, hx₀, hx₁⟩
      · exact ⟨_, h₀, _, hx, _, h₁, zero_lt_one, hx₁⟩
    obtain ⟨f, hf, hfa, hfb, hfc, crit⟩ := merge K hac hcb
    let T := S.image fun x => aeval x f
    have hcard : T.card < S.card :=
      lt_of_le_of_ne Finset.card_image_le (fun he =>
        (hac.trans hcb).ne (Finset.card_image_iff.mp he ha hb (hfa.trans hfb.symm)))
    have ht : Solves (algebraMap ℚ K '' T) :=
      ih _ (hn ▸ hcard) T (Finset.mem_image.mpr ⟨_, ha, hfa⟩)
        (Finset.mem_image.mpr ⟨_, hc, hfc⟩) rfl
    apply compose ht hf
    intro x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, algebraMap ℚ K y = x := by
      rcases hx with hx | hx
      · exact hx
      rcases crit x hx with rfl | rfl | rfl
      · exact ⟨_, ha, rfl⟩
      · exact ⟨_, hb, rfl⟩
      · exact ⟨_, hc, rfl⟩
    exact ⟨aeval y f, Finset.mem_image.mpr ⟨_, hy, rfl⟩,
      (aeval_algebraMap_apply K y f).symm⟩
private lemma Solves.mono {S T : Set K} (h : Solves T) (hST : S ⊆ T) :
    Solves S := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf, fun x hx => h x (hx.imp_left fun hs => hST hs)⟩
private lemma rational (S : Finset ℚ) : Solves (algebraMap ℚ K '' S) :=
  (rational_step (insert 0 (insert 1 S)) (by simp) (by simp)).mono
    (Set.image_mono (fun _ hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
variable (K) in
private lemma cover_images {p : ℚ[X]} (hp : p ≠ 0) (f : ℚ[X]) :
    ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ p.natDegree ∧
      ∀ x : K, aeval x p = 0 → aeval (aeval x f) q = 0 := by
  let y := AdjoinRoot.mk p f
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  refine ⟨minpoly ℚ y, minpoly.ne_zero (IsIntegral.of_finite ℚ y),
    (minpoly.natDegree_le y).trans ?_, fun x hx => ?_⟩
  · rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
  · let g := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
    have h : g y = aeval x f := rfl
    rw [← h, aeval_algHom_apply, minpoly.aeval, map_zero]
private lemma algebraic_step (S : Finset ℚ) (p : ℚ[X]) (hp : p ≠ 0) :
    Solves ((algebraMap ℚ K '' S) ∪ {x | aeval x p = 0}) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing S p with
  | ind n ih =>
    by_cases h : p.natDegree = 0
    · apply (rational S).mono
      rintro x (hx | hx)
      · exact hx
      change aeval x p = 0 at hx
      rw [eq_C_of_natDegree_eq_zero h, aeval_C, map_eq_zero] at hx
      exact (hp (by rw [eq_C_of_natDegree_eq_zero h, hx, map_zero])).elim
    obtain ⟨q, hq, hqd, hcrit⟩ := cover_images K (derivative_ne_zero.mpr h) p
    let T := insert 0 (S.image fun x => aeval x p)
    have hqd' : q.natDegree < n := hn ▸ hqd.trans_lt (natDegree_derivative_lt h)
    apply compose (ih _ hqd' T q hq rfl) (Nat.pos_of_ne_zero h)
    rintro x ((⟨y, hy, rfl⟩ | hx) | hx)
    · exact .inl ⟨aeval y p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, hy, rfl⟩),
        (aeval_algebraMap_apply K y p).symm⟩
    · exact .inl ⟨0, Finset.mem_insert_self .., (map_zero _).trans (Eq.symm hx)⟩
    · exact .inr (hcrit x hx)
private lemma algebraic [IsAlgClosure ℚ K] (S : Finset K) :
    Solves (S : Set K) := by
  let p := ∏ x ∈ S, minpoly ℚ x
  have hp : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  apply (algebraic_step ∅ p hp).mono
  intro x hx
  right
  change aeval x (∏ y ∈ S, minpoly ℚ y) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)
private lemma dvd_of_dvd_derivative [IsAlgClosed K] {P d : K[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x, d.IsRoot x → P.IsRoot x) : d ∣ P := by
  classical
  have hder := derivative_ne_zero.mpr hP.ne'
  rw [IsAlgClosed.dvd_iff_roots_le_roots (ne_zero_of_dvd_ne_zero hder hd)
    (ne_zero_of_natDegree_gt hP), Multiset.le_iff_count]
  intro x
  rw [count_roots, count_roots]
  by_cases hxd : d.IsRoot x
  · refine (rootMultiplicity_le_rootMultiplicity_of_dvd hder hd x).trans ?_
    rw [derivative_rootMultiplicity_of_root (h x hxd)]
    exact Nat.sub_le ..
  · rw [rootMultiplicity_eq_zero hxd]
    exact Nat.zero_le _
private lemma dvd_support_pow [IsAlgClosed K] {P E : K[X]}
    (hP : P ≠ 0) (hE : E ≠ 0) (h : P ∣ derivative P * E) :
    P ∣ E ^ P.natDegree := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hP (pow_ne_zero _ hE), Multiset.le_iff_count]
  intro x
  by_cases hx : P.IsRoot x
  · have hx' := (isRoot_of_isRoot_iff_dvd_derivative_mul hP).mpr h x hx
    refine ((Multiset.count_le_card x _).trans (card_roots' P)).trans ?_
    rw [count_roots, le_rootMultiplicity_iff (pow_ne_zero _ hE)]
    exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hx') _
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _
private lemma quotient [IsAlgClosed K] {P d : ℚ[X]}
    (hP : 0 < P.natDegree) (hd : d ∣ derivative P)
    (h : ∀ x : K, aeval x d = 0 → aeval x P = 0) :
    ∃ E : ℚ[X], P = d * E ∧ P ∣ E ^ P.natDegree := by
  have hdP : d ∣ P := by
    apply (map_dvd_map' (algebraMap ℚ K)).mp
    apply dvd_of_dvd_derivative (by rwa [natDegree_map])
    · rw [derivative_map]
      exact Polynomial.map_dvd _ hd
    · simpa only [IsRoot, eval_map, ← aeval_def]
  obtain ⟨E, hE⟩ := hdP
  have hP0 := ne_zero_of_natDegree_gt hP
  have hE0 : E ≠ 0 := right_ne_zero_of_mul (hE ▸ hP0)
  have hPE : P ∣ derivative P * E := dvd_trans (dvd_of_eq hE) (mul_dvd_mul_right hd E)
  refine ⟨E, hE, (map_dvd_map' (algebraMap ℚ K)).mp ?_⟩
  rw [Polynomial.map_pow, ← natDegree_map (algebraMap ℚ K)]
  apply dvd_support_pow (Polynomial.map_ne_zero hP0) (Polynomial.map_ne_zero hE0)
  rw [derivative_map, ← Polynomial.map_mul]
  exact Polynomial.map_dvd _ hPE
end Belyi
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosure ℚ K]
theorem exists_belyi (S : Finset K) :
    ∃ R E : ℚ[X], 0 < R.natDegree ∧ E.natDegree = R.natDegree + 1 ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      (∀ x ∈ S, aeval x E = 0) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨R, hR, h⟩ := Belyi.algebraic S
  let P := R * (R - 1)
  have hroot (x : K) (hx : x ∈ S ∨ aeval x (derivative R) = 0) :
      aeval x P = 0 := by
    rcases h x hx with h' | h' <;> simp [P, h']
  have hnm : (R - 1).natDegree = R.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_one])
  have hPdeg : P.natDegree = R.natDegree + R.natDegree := by
    unfold P
    rw [natDegree_mul (ne_zero_of_natDegree_gt hR)
      (ne_zero_of_natDegree_gt (hnm.symm ▸ hR)), hnm]
  have hP : 0 < P.natDegree := by omega
  have hd : derivative R ∣ derivative P := by
    unfold P
    rw [derivative_mul, derivative_sub, derivative_one, sub_zero]
    exact dvd_add (dvd_mul_right ..) (dvd_mul_left ..)
  obtain ⟨E, hE, hdiv⟩ := Belyi.quotient hP hd (fun x hx => hroot x (.inr hx))
  refine ⟨R, E, hR, ?_, hE, hdiv, fun x hx => ?_⟩
  · have hnz := mul_ne_zero_iff.mp (hE ▸ ne_zero_of_natDegree_gt hP)
    rw [hE, natDegree_mul hnz.1 hnz.2, natDegree_derivative] at hPdeg
    omega
  · have := map_dvd (aeval x) hdiv
    rw [hroot x (.inl hx), map_pow, zero_dvd_iff] at this
    exact of_not_not fun hx => pow_ne_zero _ hx this
theorem exists_belyi_small (S : Finset K) :
    ∃ f : K[X], 0 < f.natDegree ∧ ∃ T : Finset K, S ⊆ T ∧
      T.card ≤ f.natDegree + 1 ∧ ∀ x, x ∈ T ↔ f.eval x = 0 ∨ f.eval x = 1 := by
  classical
  obtain ⟨R, E, hR, hE, heq, hdvd, hS⟩ := exists_belyi S
  let T := (E.map (algebraMap ℚ K)).roots.toFinset
  have hT (x) : x ∈ T ↔ aeval x E = 0 := by
    rw [Multiset.mem_toFinset, mem_roots (ne_zero_of_natDegree_gt
      (by rw [natDegree_map, hE]; exact Nat.succ_pos _)), IsRoot, eval_map, ← aeval_def]
  refine ⟨R.map (algebraMap ℚ K), by rwa [natDegree_map], T,
    fun x hx => (hT x).mpr (hS x hx), ?_, fun x => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_map, natDegree_map, hE]
  · rw [hT, eval_map, ← aeval_def, ← sub_eq_zero (b := 1), ← mul_eq_zero,
      ← map_one (aeval (R := ℚ) x), ← map_sub, ← map_mul]
    constructor
    · intro h
      rw [heq, map_mul, h, mul_zero]
    · intro h
      have := map_dvd (aeval x) hdvd
      rw [h, map_pow, zero_dvd_iff] at this
      exact of_not_not fun hx => pow_ne_zero _ hx this
end OAI.NumberTheory.Vojta.Unbounded
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.Preimages
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial
private theorem prepare (s : Finset (Option K)) :
    ∃ (f : K[X]) (t : Finset (Option K)),
      0 < f.natDegree ∧ s ⊆ t ∧ t.card ≤ f.natDegree + 2 ∧
      ∀ a, a ∈ t ↔ Option.map (fun x => f.eval x) a ∈ ({some 0, some 1, none} : Set _) := by
  classical
  obtain ⟨f, hf, t, hsub, hcard, h⟩ := exists_belyi_small s.eraseNone
  refine ⟨f, t.insertNone, hf, ?_, ?_, ?_⟩
  · rintro (_ | a) ha
    · simp
    · simpa using (hsub (by simpa using ha : a ∈ s.eraseNone))
  · simpa using Nat.add_le_add_right hcard 1
  · rintro (_ | a) <;> simp [h]
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]
theorem counted_pullback {x : F} (hx : Nonconstant x)
    (h₂ : ∀ a, (fiber x a).ncard ≤ fdeg x)
    {S : Set (Place F)} (hS : S.Finite) :
    ∃ f : K[X], 0 < f.natDegree ∧
      let U : Set (Place F) := {P | Option.map (fun t => f.eval t) (P.value x) ∈
        ({some 0, some 1, none} : Set _)}
      S ⊆ U ∧
      (U.ncard : ℤ) ≤ (f.natDegree : ℤ) * fdeg x - (2 * (genus F : ℤ) - 2) := by
  classical
  obtain ⟨s, hs⟩ := hurwitz hx
  obtain ⟨f, t, hf, ht, ht', ht''⟩ := prepare
    (s ∪ hS.toFinset.image (fun P => P.value x))
  refine ⟨f, hf, ?_⟩
  intro U
  refine ⟨fun P hP => (ht'' _).mp (ht (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hP)))), ?_⟩
  have hle : s ⊆ t := Finset.Subset.trans Finset.subset_union_left ht
  replace hs := hs.trans (Finset.sum_le_sum_of_subset_of_nonneg hle fun a _ _ =>
    sub_nonneg.mpr (Int.ofNat_le.mpr (h₂ _)))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hmul := Nat.mul_le_mul_right (fdeg x) ht'
  replace hmul := Int.ofNat_le.mpr hmul
  push_cast at hmul
  have he : U = ⋃ a ∈ t, fiber x a := by ext; simp [fiber, U, ht'']
  apply le_trans (b := ∑ a ∈ t, ((fiber x a).ncard : ℤ))
  · rw [he]
    exact_mod_cast t.set_ncard_biUnion_le (fiber x)
  · linear_combination hs + hmul
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.MarkedTriple
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial
variable {F : Type} [Field F] [Algebra K F] [IsCurve F] [FunctionFieldTheory]
private def abc (x : F) := ![-x, x - 1, 1]
private theorem lineDiv_abc {x : F} (hx : x - 1 ≠ 0) :
    lineDiv (abc x) = poles x := by
  ext P
  have lo := neg_ord_le_lineDiv (abc x) P
  have hi := exists_neg_ord_eq_lineDiv (abc x) P
  have ord := P.min_ord_sub_le hx
  rw [poles_apply]
  simp [abc, Fin.forall_fin_succ, Fin.exists_fin_succ] at lo hi ord ⊢
  omega
private theorem marks_abc {x : F} (hx : x ≠ 0) (hy : x - 1 ≠ 0) :
    marks (abc x) =
      {P | P.value x ∈ ({some 0, some 1, none} : Set _)} := by
  ext P
  rw [mem_marks_iff, lineDiv_abc hy, poles_apply]
  simp [abc, Fin.exists_fin_succ, P.value_eq_iff_van,
    P.van_iff hx, P.van_iff hy]
  omega
theorem exists_marked_triple {ι : Type} [Finite ι] [Nonempty ι] (z : ι → F) :
    ∃ (t : Fin 3 → F) (V : Divisor F),
      (∀ i, t i ≠ 0) ∧ ∑ i, t i = 0 ∧ 0 ≤ V ∧ marks t ⊆ marks z ∪ V.support ∧
      2 * (genus F : ℤ) - 2 + (marks z).ncard ≤ deg (lineDiv t) - deg V := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨f, hf, h⟩ := counted_pullback hx hx.ncard_fiber_le (marks_finite z)
  have hy := hx.aeval hf
  have hy1 : aeval x f - 1 ≠ 0 := by simpa using (hy.sub_algebraMap 1).ne_zero
  have eq := marks_abc hy.ne_zero hy1
  simp only [Place.value_aeval _ x hf] at eq
  rw [← eq] at h
  obtain ⟨hs, hc⟩ := h
  have hm := marks_finite (abc (aeval x f))
  have he := hm.sdiff (t := marks z)
  refine ⟨abc (aeval x f), reduced he.toFinset, ?_, ?_, reduced_nonneg _, ?_, ?_⟩
  · simp [abc, Fin.forall_fin_succ, hy.ne_zero, hy1]
  · simp [abc, Fin.sum_univ_three, add_assoc]
  · rw [support_reduced, Set.Finite.coe_toFinset, Set.union_sdiff_cancel hs]
  · rw [deg_reduced, ← Set.ncard_eq_toFinset_card _ he, Set.cast_ncard_sdiff hs hm,
      lineDiv_abc hy1, deg_poles, fdeg_aeval, Nat.cast_mul]
    omega
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.RadicalExtension
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
lemma rad_anti {ι : Type} [Finite ι] {E F : Num} [NumberField E] [NumberField F]
    (hle : E ≤ F) {x : ι → K} (hmem : ∀ i, x i ∈ E) (hx : ∀ i, x i ≠ 0) :
    rad F x ≤ rad E x := by
  rw [rad_eq (fun i => hle (hmem i)), rad_eq hmem]
  apply radical_map_le (IntermediateField.inclusion hle).toRingHom
    (a := fun i => ⟨x i, hmem i⟩)
  intro i hi
  exact hx i (congrArg Subtype.val hi)
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CurveEstimate
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Filter
open scoped Topology in
private theorem shrink {m c d e : ℝ} (h : m < c * (d - e)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ m < c * (α * d - e) := by
  have cont : Continuous (fun α : ℝ => c * (α * d - e)) := by fun_prop
  have H : ∀ᶠ α : ℝ in 𝓝[<] 1, m < c * (α * d - e) :=
    cont.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa))
  obtain ⟨α, ha, h0, h1⟩ := (H.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  exact ⟨α, h0, h1, ha⟩
private theorem triple_form (H : Triple) {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, ∀ (E : Num) [NumberField E] (t : Fin 3 → K),
      (∀ i, t i ∈ E) → (∀ i, t i ≠ 0) → ∑ i, t i = 0 →
      α * hgt t ≤ rad E t + B * cost u E := by
  obtain ⟨C, hC⟩ := H α⁻¹ ((one_lt_inv₀ h0).mpr h1) u hu
  refine ⟨α * C, ?_⟩
  intro E _ t hmem ht hs
  apply (mul_le_mul_of_nonneg_left (hC E t hmem ht hs) h0.le).trans
  rw [mul_add, mul_inv_cancel_left₀ h0.ne', mul_assoc]
variable {F ι κ : Type} [Field F] [Algebra K F] [IsCurve F]
variable [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ]
private theorem compare [HeightMachine] (x : ι → F) (t : Fin 3 → F)
    (hx : ∀ i, x i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (V : Divisor F) {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (deg (lineDiv t) - (deg V : ℝ))) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ A, ∀ P : Place F,
      hgt (P.res ∘ x) ≤ c * (α * hgt (P.res ∘ t) - divHt P V) + A := by
  obtain ⟨α, h0, h1, ha⟩ := shrink h
  obtain ⟨B, hB⟩ :=
    divHt_lower ![lineDiv x, lineDiv t, V] ![-1, c * α, -c] (by
      simp [Fin.sum_univ_three]
      linear_combination ha)
  obtain ⟨X, hX⟩ := divHt_lineDiv x hx
  obtain ⟨T, hT⟩ := divHt_lineDiv t ht
  refine ⟨α, h0, h1, X + c * α * T - B, fun P => ?_⟩
  have hb := hB P
  simp [Fin.sum_univ_three] at hb
  simp only [Function.comp_def]
  linear_combination hb + (abs_le.mp (hX P)).1 + c * α * (abs_le.mp (hT P)).2
private theorem curve_eventually [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  classical
  obtain ⟨t, V, ht, hs, hV, hm, hd⟩ := exists_marked_triple z
  obtain ⟨α, h0, h1, A, hA⟩ :=
    compare x t hx ht V hc (h.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc.le))
  obtain ⟨B, hB⟩ := triple_form H h0 h1 (half_pos hu)
  obtain ⟨s, D, hD⟩ := rad_compare t z ht hz V hV hm
  obtain ⟨k, _, hk⟩ := HeightMachine.res_mem _ hgen (s ∪ Finset.univ.image t)
  obtain ⟨M, hM⟩ := bound_sup_cost k hu
  refine ⟨|A + c * D| + c * |B| * M, ?_⟩
  have et : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (t i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (ht i)
  have ez : ∀ᶠ P : Place F in cofinite, ∀ i, P.res (z i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_res_ne_zero (hz i)
  filter_upwards [hD, hk, et, ez] with P hDP hmem htP hzP
  intro E _ hEx hEz
  let L := E ⊔ k
  let : NumberField L := {}
  have hEL : E ≤ L := le_sup_left
  specialize hmem L le_sup_right (by rintro _ ⟨i,rfl⟩; exact hEL (hEx i))
  specialize hB L (P.res ∘ t)
    (fun i => hmem _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem t (Finset.mem_univ i)))) htP
    (by
      simp only [Function.comp_apply]
      rw [← P.res_sum (fun i _ => P.reg_of_res_ne (htP i)), hs, P.res_zero])
  have count : rad L (P.res ∘ t) ≤ rad E (P.res ∘ z) + divHt P V + D :=
    (hDP L (fun _ h => hmem _ (Finset.mem_union_left _ h))).trans
      (add_le_add_left (add_le_add_left (rad_anti hEL hEz hzP) _) _)
  have term : B * cost (u / 2) L ≤ |B| * (M * cost u E) :=
    mul_le_mul (le_abs_self _) (hM E) (cost_pos _ _).le (abs_nonneg _)
  have slack := (le_abs_self (A + c * D)).trans
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le))
  linear_combination hA P + c * (hB + count + term) + slack
private theorem curve_estimate [FunctionFieldTheory] [HeightMachine] (H : Triple)
    (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (z : κ → F) (hz : ∀ i, z i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (h : (deg (lineDiv x) : ℝ) < c * (2 * (genus F : ℝ) - 2 + (marks z).ncard))
    {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (P : Place F) (E : Num) [NumberField E],
      (∀ i, P.res (x i) ∈ E) → (∀ i, P.res (z i) ∈ E) →
      hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + C * cost u E := by
  obtain ⟨A, hA⟩ := curve_eventually H x hx hgen z hz hc h hu
  obtain ⟨B, hB⟩ := ((eventually_cofinite.mp hA).image (fun P => hgt (P.res ∘ x))).bddAbove
  refine ⟨max A |B|, ?_⟩
  intro P E _ hEx hEz
  by_cases hp : hgt (P.res ∘ x) ≤ c * rad E (P.res ∘ z) + A * cost u E
  · exact hp.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (cost_pos _ _).le) _)
  have hb : hgt (P.res ∘ x) ≤ B := hB ⟨P, fun hh => hp (hh E hEx hEz), rfl⟩
  calc
    _ ≤ |B| := hb.trans (le_abs_self _)
    _ ≤ |B| * cost u E := le_mul_of_one_le_right (abs_nonneg _) (one_le_cost E hu.le)
    _ ≤ max A |B| * cost u E :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (cost_pos _ _).le
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _))
theorem suff [FunctionFieldTheory] [HeightMachine] (H : Triple) : Sufficiency := by
  intro F _ _ _ x hx hgen c hc h u hu
  rcases h with g | d
  · let z : Unit → F := fun _ => 1
    let a := |(deg (lineDiv x) : ℝ)| + 1
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨C, hC⟩ := curve_estimate H x hx hgen z (fun _ => one_ne_zero) ha
      (by
        have lt : (deg (lineDiv x) : ℝ) < a := (le_abs_self _).trans_lt (lt_add_one _)
        refine lt.trans_le (le_mul_of_one_le_right ha.le ?_)
        have gg : 2 ≤ (genus F : ℝ) := by exact_mod_cast g
        linarith [(Nat.cast_nonneg (marks z).ncard : (0 : ℝ) ≤ _)])
      hu
    refine ⟨C, ?_⟩
    intro P E _ hEx
    have hm : ∀ i, P.res (z i) ∈ E := by simp [z]
    specialize hC P E hEx hm
    have r : rad E (P.res ∘ z) = 0 := by
      simp [Function.comp_def, rad_eq hm, radical]
    rw [r, mul_zero, zero_add] at hC
    exact hC.trans (le_add_of_nonneg_left (mul_nonneg hc.le (rad_nonneg _ _)))
  · obtain ⟨C, hC⟩ := curve_estimate H x hx hgen x hx hc d hu
    exact ⟨C, fun P E _ hm => hC P E hm hm⟩
end OAI.NumberTheory.Vojta.Unbounded.Four
end

