import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.TangentBound
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.HashPrepare
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseSample
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleDataFrame
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.SampleFinish
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ChartDeriv
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields

/- ChartFinish -/
section

/-! A full-dimensional sample cannot avoid all the short normal vectors. -/
noncomputable section
namespace MixPow
open BLLarge Filter
open scoped Classical

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}
  {s : Finset Index} {F : Eqns ↥s (K l)} {f : ℕ → Eqns ↥s ℚ}

theorem chart_finish (hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    (hd : BLBasisPick.Dense (points l T) s)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k))
    (hF : ∀ j m, (F j).coeff m ∈ BLHeight.growthField hX) (k₀ : ↥s) (hk : k₀.val = none)
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k, Valid (X k) z ∧
      Adapted s k₀ z (chart s (f k) z) ∧ ¬Bad (X k) s (f k) z)
    (hreg : ∀ x ∈ points l T, Regular F (proj s x) (cols x))
    (hch : ∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
      Germ.ofFun (fun k => chart s (f k) (x k) i j)) : False := by
  obtain ⟨C₀,D,Δ,good⟩ := choose_minors hX hF k₀ hk hv hch
  obtain ⟨p,a₀,a₁,a₂,R,S,hR,hp,hdense⟩ := Hash.prepare (D := D) (C := C₀) hδ hX ht hl hd hi
    (hv.mono fun _ h x hx => (h x hx).1)
    (good.mono fun _ h x hx => ⟨(h x hx).2.1.nonzero,(h x hx).2.2.2.1⟩)
  obtain ⟨⟨C,hC⟩,htheta⟩ := sample_params (p := p) (a₀ := a₀) (a₁ := a₁) (a₂ := a₂) hX hδ hR
    (hp.mono fun _ h =>
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩) hF
  have : Countable ↥C := BLBasisPick.countable_fg C hC.fg
  refine sample_contra hX hδ (hp.mono fun _ h => h.1)
    (hp.mono fun _ h => h.2.2.2.2.2.2.1) htheta hC k₀ hk ?_
  intro m
  obtain ⟨x,hx,hai⟩ := mix_sample hX S (sel s) hdense C (Fin m)
  exact ⟨x,fun r => sample_make hX hch hreg good
    (hp.mono fun _ h => h.2.2.2.2.2.2.2) _ (hx r),hai⟩

end MixPow
end

end

/- ChartGerm -/
section

/-! Lift the coefficients to rational sequences before taking derivatives.
Both taking the germ and taking a term commute with these operations.
The evaluation induction follows BLLarge.exists_rep (PolynomialTripleCollisions.RowFields),
with coefficient sequences chosen before evaluation. -/

namespace MixPow
open Filter MvPolynomial BLLarge

private theorem term_eval {σ : Type} (l : Ultrafilter ℕ)
    (p : MvPolynomial σ (ℕ → ℚ)) (x : ℕ → σ → ℚ) :
    eval (point l x) (MvPolynomial.map (Germ.coeRingHom (l : Filter ℕ)) p) =
      Germ.ofFun (fun k => eval (x k) (MvPolynomial.map (Pi.evalRingHom (fun _ => ℚ) k) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C,eval_C]
    rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | mul_X p j hp =>
    simp only [map_mul,map_X,eval_X,hp]
    rfl

private theorem term_ins (l : Ultrafilter ℕ) (s : Finset Index)
    (x : ℕ → Index → ℚ) (j : Col) :
    ins (cols (point l x) j) (proj s (point l x)) =
      point l (fun k => ins (cols (x k) j) (proj s (x k))) := by
  funext i
  cases i <;> rfl

theorem chart_germ (l : Ultrafilter ℕ) (s : Finset Index) (F : Eqns ↥s (K l)) :
    ∃ f : ℕ → Eqns ↥s ℚ, ∃ U : Finset (Option ↥s →₀ ℕ),
      (∀ k j, (f k j).support ⊆ U) ∧
      (∀ x : ℕ → Index → ℚ,
        Regular F (proj s (point l x)) (cols (point l x)) ↔
          ∀ᶠ k in (l : Filter ℕ), Regular (f k) (proj s (x k)) (cols (x k))) ∧
      (∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
        Germ.ofFun (fun k => chart s (f k) (x k) i j)) := by
  classical
  let π : (ℕ → ℚ) →+* K l := Germ.coeRingHom (l : Filter ℕ)
  have ho : Function.Surjective π := fun z => Germ.inductionOn z (fun a => ⟨a,rfl⟩)
  choose P hP using (fun j => MvPolynomial.map_surjective π ho (F j))
  let f : ℕ → Eqns ↥s ℚ := fun k j => MvPolynomial.map (Pi.evalRingHom (fun _ => ℚ) k) (P j)
  refine ⟨f, Finset.univ.biUnion (fun j => (P j).support), ?_, ?_, ?_⟩
  · intro k j
    exact (MvPolynomial.support_map_subset _ _).trans
      (Finset.subset_biUnion_of_mem (fun j => (P j).support) (Finset.mem_univ j))
  · intro x
    have h0 (j : Col) : eval (ins (cols (point l x) j) (proj s (point l x))) (F j) = 0 ↔
        ∀ᶠ k in (l : Filter ℕ), eval (ins (cols (x k) j) (proj s (x k))) (f k j) = 0 := by
      rw [← hP j, term_ins]
      exact (BLLarge.Represents.eval_eq_zero (term_eval l (P j)) _)
    have h1 (j : Col) :
        eval (ins (cols (point l x) j) (proj s (point l x))) (pderiv none (F j)) ≠ 0 ↔
        ∀ᶠ k in (l : Filter ℕ),
          eval (ins (cols (x k) j) (proj s (x k))) (pderiv none (f k j)) ≠ 0 := by
      simp only [← hP j, term_ins, f, pderiv_map, Ne, Ultrafilter.eventually_not]
      exact not_congr (BLLarge.Represents.eval_eq_zero (term_eval l (pderiv none (P j))) _)
    constructor
    · intro h
      filter_upwards [eventually_all.mpr (fun j => (h0 j).mp (h.zero j)),
        eventually_all.mpr (fun j => (h1 j).mp (h.nz j))] with k hz hu
      exact ⟨hz,hu⟩
    · intro h
      exact ⟨fun j => (h0 j).mpr (h.mono fun _ hk => hk.zero j),
        fun j => (h1 j).mpr (h.mono fun _ hk => hk.nz j)⟩
  · intro x i j
    simp only [chart,tangent,Matrix.of_apply,← hP j,term_ins,f,pderiv_map]
    rw [term_eval l (pderiv (some i) (P j)), term_eval l (pderiv none (P j))]
    rfl

end MixPow

end

/- ChartAdapt -/
section

/-! At an independent point, coordinate derivations recover the chart.
The countability argument for the coefficient field adapts OpenAI's
countable_field_adjoin from PolynomialTripleCollisions.FoundationFields
(Apache-2.0). -/

open BLLarge Filter Finset
open OAI.NumberTheory.Transcendence.FieldDerivation
open scoped Classical
namespace MixPow
noncomputable section

variable {s : Finset Index}

theorem adapted_of_independent {E : Type} [Field E] [CharZero E]
    (k₀ : ↥s) (hk : k₀.val = none) {F : Eqns ↥s E} {x : Index → E}
    (C : IntermediateField ℚ E) (hc : ∀ j m, (F j).coeff m ∈ C)
    (hi : AlgebraicIndependent C (proj s x)) (hr : Regular F (proj s x) (cols x))
    (he : ∀ i : Slot, x (some (.inl i)) ^ 2 + x (some (.inr i)) ^ 3 = x none) :
    Adapted s k₀ x (chart s F x) := by
  have lift (k : ↥s) : ∃ d : Derivation C E E,
      (∀ j : ↥s, d (x j.val) = if k = j then 1 else 0) ∧
      (∀ c : Col, d (x (some c)) = chart s F x k c) := by
    obtain ⟨d, hd⟩ := derivation_of_independent hi (fun j => if k = j then (1:E) else 0)
    have hz (j) (m) : d ((F j).coeff m) = 0 := d.map_algebraMap (⟨_, hc j m⟩ : C)
    refine ⟨d, hd, fun c => ?_⟩
    simpa [hd, chart, mul_ite] using hr.deriv d hz c
  constructor
  · intro k j c hj
    obtain ⟨d, hd, hv⟩ := lift k
    rw [← hv, ← hj, hd]
  · intro k i
    obtain ⟨d, hd, hv⟩ := lift k
    have he' : d (x none) = 2 * x (some (.inl i)) * chart s F x k (.inl i) +
        3 * x (some (.inr i)) ^ 2 * chart s F x k (.inr i) := by
      rw [← he i, map_add, d.leibniz_pow, d.leibniz_pow, hv, hv]
      simp only [smul_eq_mul, nsmul_eq_mul]
      norm_num
      ring
    rw [← he', ← hk, hd]

variable {l : Ultrafilter ℕ}

private theorem germ_indicator {f : ℕ → ℚ} {P : Prop} [Decidable P]
    (h : (Germ.ofFun f : K l) = if P then 1 else 0) :
    ∀ᶠ n in (l : Filter ℕ), f n = if P then 1 else 0 := by
  split_ifs at h ⊢ <;> exact Germ.coe_eq.mp h

private theorem eventually_adapted {k₀ : ↥s} {F : Eqns ↥s (K l)} {y : ℕ → Index → ℚ}
    {f : ℕ → Eqns ↥s ℚ} (hg : Adapted s k₀ (point l y) (chart s F (point l y)))
    (hch : ∀ i j, chart s F (point l y) i j =
      Germ.ofFun (fun n => chart s (f n) (y n) i j)) :
    ∀ᶠ n in (l : Filter ℕ), Adapted s k₀ (y n) (chart s (f n) (y n)) := by
  have hs : ∀ᶠ n in (l : Filter ℕ), ∀ k j : ↥s, ∀ c : Col, j.val = some c →
      chart s (f n) (y n) k c = if k = j then 1 else 0 := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun j => eventually_all.mpr fun c => ?_
    by_cases hj : j.val = some c
    · have e := hg.slot k j c hj
      rw [hch] at e
      exact (germ_indicator e).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hc : ∀ᶠ n in (l : Filter ℕ), ∀ k : ↥s, ∀ i : Slot,
      2 * y n (some (.inl i)) * chart s (f n) (y n) k (.inl i) +
      3 * y n (some (.inr i)) ^ 2 * chart s (f n) (y n) k (.inr i) =
        if k = k₀ then 1 else 0 := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    apply germ_indicator
    have e := hg.chain k i
    rw [hch, hch] at e
    exact e
  filter_upwards [hs,hc] with n hn hn'
  exact ⟨hn,hn'⟩

variable {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}

open Cardinal in
theorem not_dense_unadapted (_hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (ht : DenseStable l X δ T) (_hl : DenseSize l X δ T)
    (hd : BLBasisPick.Dense (points l T) s) (k₀ : ↥s) (hk : k₀.val = none)
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x)
    (F : Eqns ↥s (K l)) (hreg : ∀ x ∈ points l T, Regular F (proj s x) (cols x))
    (f : ℕ → Eqns ↥s ℚ)
    (hch : ∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
      Germ.ofFun (fun k => chart s (f k) (x k) i j)) :
    ¬ DenseSize l X δ (fun k => (T k).filter fun x => ¬ Adapted s k₀ x (chart s (f k) x)) := by
  intro hu
  let U := fun k => (T k).filter fun x => ¬ Adapted s k₀ x (chart s (f k) x)
  have hsub : ∀ᶠ k in (l : Filter ℕ), U k ⊆ T k :=
    Eventually.of_forall fun _ => filter_subset _ _
  have hdU := (dense_iff_of_ideal (ht U hsub hu) s).mpr hd
  let V := Set.range (fun jm : Col × (Option ↥s →₀ ℕ) => (F jm.1).coeff jm.2)
  let C := IntermediateField.adjoin ℚ V
  have hc (j) (m) : (F j).coeff m ∈ C :=
    IntermediateField.subset_adjoin ℚ V ⟨(j,m), rfl⟩
  have hV : V.Countable := Set.countable_range _
  let : Countable ↥C := mk_le_aleph0_iff.mp
    ((IntermediateField.cardinalMk_adjoin_le ℚ V).trans
      (sup_le (sup_le mk_le_aleph0 hV.le_aleph0) le_rfl))
  obtain ⟨_, ⟨y, hy, rfl⟩, hi⟩ := mix_one hX U (Subtype.val : ↥s → Index) hdU C
  have hyt : ∀ᶠ k in (l : Filter ℕ), y k ∈ T k :=
    hy.mono fun _ h => (mem_filter.mp h).1
  have hr := hreg (point l y) ⟨y, hyt, rfl⟩
  have he (i : Slot) : point l y (some (.inl i)) ^ 2 + point l y (some (.inr i)) ^ 3 =
      point l y none := by
    change (Germ.ofFun (fun k => y k (some (.inl i)) ^ 2 + y k (some (.inr i)) ^ 3) : K l) =
      Germ.ofFun (fun k => y k none)
    apply Germ.coe_eq.mpr
    filter_upwards [hv,hyt] with k h k'
    obtain ⟨n, a, b, _, _, hr', he'⟩ := h _ k'
    simp only [he', pack, coords, Option.elim, Sum.elim_inl, Sum.elim_inr]
    exact_mod_cast hr'.eqn i
  have hg := adapted_of_independent k₀ hk C hc hi hr he
  obtain ⟨k,hbad,hgood⟩ := (hy.and (eventually_adapted hg (hch y))).exists
  exact (mem_filter.mp hbad).2 hgood

end
end MixPow

end
