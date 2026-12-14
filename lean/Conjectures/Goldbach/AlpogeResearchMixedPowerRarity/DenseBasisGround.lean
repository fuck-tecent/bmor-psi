import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPolynomial

/- DenseIdealDefs -/
section

/-! Positive-density analogues of the size and stability assumptions in
Goldbach-Proofs, PolynomialTripleCollisions.RowFields (BLLarge). -/

open Filter BLLarge
namespace MixPow

variable {σ : Type*}

/-- A fixed positive fraction of the target scale on the ultrafilter. -/
def DenseSize (l : Ultrafilter ℕ) (X : ℕ → ℕ) (δ : ℝ) (T : ℕ → Finset (σ → ℚ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in (l : Filter ℕ), c * (X k : ℝ)^(1 / 2 + δ) ≤ ((T k).card : ℝ)

/-- Removing points cannot change the ideal while preserving the target size. -/
def DenseStable (l : Ultrafilter ℕ) (X : ℕ → ℕ) (δ : ℝ) (T : ℕ → Finset (σ → ℚ)) : Prop :=
  ∀ U, (∀ᶠ k in (l : Filter ℕ), U k ⊆ T k) → DenseSize l X δ U → ideal l U = ideal l T

end MixPow

end

/- DenseIdealBasic -/
section

/-! Noetherian extraction with a fixed density threshold. Adapted from
Goldbach-Proofs, PolynomialTripleCollisions.RowFields, BLLarge, Apache-2.0.
Every restriction retains a positive fraction of the original power scale. -/

open Filter MvPolynomial BLLarge
open scoped Classical
namespace MixPow

variable {σ : Type*} {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}
  {S T U : ℕ → Finset (σ → ℚ)}

theorem DenseSize.mono (hs : DenseSize l X δ S)
    (hst : ∀ᶠ i in (l : Filter ℕ), S i ⊆ T i) : DenseSize l X δ T := by
  obtain ⟨c, hc, h⟩ := hs
  refine ⟨c,hc,?_⟩
  filter_upwards [h,hst] with i hi hi'
  exact hi.trans (Nat.cast_le.mpr (Finset.card_le_card hi'))

theorem DenseSize.of_le_mul (hs : DenseSize l X δ S) {k : ℕ} (hk : 0 < k)
    (hle : ∀ᶠ i in (l : Filter ℕ), (S i).card ≤ k * (T i).card) : DenseSize l X δ T := by
  obtain ⟨c,hc,h⟩ := hs
  refine ⟨c / k, by positivity, ?_⟩
  filter_upwards [h, hle] with i hi hi'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < k), mul_comm _ (k:ℝ)]
  exact hi.trans (by exact_mod_cast hi')

theorem DenseSize.of_le_double (hs : DenseSize l X δ S)
    (hle : ∀ᶠ i in (l : Filter ℕ), (S i).card ≤ 2 * (T i).card) : DenseSize l X δ T :=
  hs.of_le_mul (by decide : 0 < (2:ℕ)) hle

theorem DenseSize.or_sdiff (hs : DenseSize l X δ S)
    (ht : ∀ i, T i ⊆ S i) : DenseSize l X δ T ∨ DenseSize l X δ (fun i => S i \ T i) := by
  have h : ∀ᶠ i in (l : Filter ℕ),
      (S i).card ≤ 2 * (T i).card ∨ (S i).card ≤ 2 * (S i \ T i).card := by
    refine Eventually.of_forall fun i => ?_
    have := Finset.card_sdiff_add_card_eq_card (ht i)
    omega
  exact (Ultrafilter.eventually_or.mp h).imp hs.of_le_double hs.of_le_double

theorem DenseSize.card_pos (hs : DenseSize l X δ S) (hX : Tendsto X (l : Filter ℕ) atTop) :
    ∀ᶠ i in (l : Filter ℕ), 0 < (S i).card := by
  obtain ⟨c,hc,h⟩ := hs
  filter_upwards [h,hX.eventually (eventually_gt_atTop 0)] with i hi hx
  exact Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hi)

theorem DenseSize.large (hs : DenseSize l X δ S) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hδ : 0 < δ) : Large l X S := by
  obtain ⟨c,hc,h⟩ := hs
  have ht : Tendsto (fun i => (X i:ℝ)^δ) (l : Filter ℕ) atTop :=
    (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop.comp hX)
  refine ⟨2, ?_⟩
  filter_upwards [h, hX.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (1/c))] with i hi hx hi'
  have hp : 0 < (X i:ℝ) := by exact_mod_cast hx
  have hle : Real.sqrt (X i) ≤ ((S i).card : ℝ) := by
    refine le_trans ?_ hi
    rw [Real.sqrt_eq_rpow,Real.rpow_add hp,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hc).mp hi')
  exact_mod_cast (Real.sq_sqrt hp.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)

theorem DenseStable.dichotomy (ht : DenseStable l X δ T) {p : MvPolynomial σ (K l)}
    {q : ℕ → MvPolynomial σ ℚ} (hq : Represents l p q) :
    (∀ᶠ i in (l : Filter ℕ), ∀ x ∈ T i, eval x (q i) = 0) ∨ ¬ DenseSize l X δ (hits T q) := by
  rw [← hq.mem_ideal_iff]
  by_cases h : DenseSize l X δ (hits T q)
  · left
    rw [← ht (hits T q) (Eventually.of_forall fun _ => Finset.filter_subset _ _) h]
    exact hq.mem_ideal_iff.mpr (Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2)
  · exact Or.inr h

theorem DenseSize.extract [Finite σ] (hs : DenseSize l X δ S) :
    ∃ E : Finset (MvPolynomial σ (K l)), DenseSize l X δ (cut l S E) ∧
      DenseStable l X δ (cut l S E) := by
  let C : Set (Ideal (MvPolynomial σ (K l))) :=
    {I | ∃ E : Finset (MvPolynomial σ (K l)), DenseSize l X δ (cut l S E) ∧ I = ideal l (cut l S E)}
  have hC : C.Nonempty := by
    refine ⟨_, ∅, ?_, rfl⟩
    have hempty : cut l S ∅ = S := by funext i; simp [cut]
    rwa [hempty]
  obtain ⟨I, hI, hmax⟩ := (set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial σ (K l)) (MvPolynomial σ (K l)))) C hC
  obtain ⟨E, he, rfl⟩ := hI
  refine ⟨E, he, ?_⟩
  intro U hu hlarge
  apply le_antisymm _ (ideal_anti hu)
  intro p hp
  have hq := rep_spec l p
  have hmore : DenseSize l X δ (cut l S (insert p E)) := by
    apply hlarge.mono
    filter_upwards [hu, hq.mem_ideal_iff.mp hp] with i hi hz
    intro x hx
    obtain ⟨hsx, hex⟩ := Finset.mem_filter.mp (hi hx)
    exact Finset.mem_filter.mpr ⟨hsx, by simp only [Finset.forall_mem_insert]; exact ⟨hz x hx, hex⟩⟩
  have hle : ideal l (cut l S E) ≤ ideal l (cut l S (insert p E)) := by
    apply ideal_anti
    refine Eventually.of_forall fun i x hx => ?_
    obtain ⟨hsx, hex⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsx, fun q h => hex q (Finset.mem_insert_of_mem h)⟩
  have hn := hmax _ ⟨insert p E, hmore, rfl⟩
  rw [eq_of_le_of_not_lt hle hn]
  exact hq.mem_ideal_iff.mpr (Eventually.of_forall fun _ _ hx =>
    (Finset.mem_filter.mp hx).2 p (Finset.mem_insert_self ..))

theorem DenseStable.restrict (ht : DenseStable l X δ T)
    (hu : ∀ᶠ i in (l : Filter ℕ), U i ⊆ T i) (hlu : DenseSize l X δ U) :
    DenseStable l X δ U := by
  intro V hv hlv
  rw [ht _ hu hlu]
  exact ht V ((hv.and hu).mono fun _ hi => hi.1.trans hi.2) hlv

theorem DenseStable.prime (ht : DenseStable l X δ T) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hl : DenseSize l X δ T) : (ideal l T).IsPrime := by
  constructor
  · intro top
    have h1 : (1 : MvPolynomial σ (K l)) ∈ ideal l T := by rw [top]; exact Submodule.mem_top
    have ho : Represents l (1 : MvPolynomial σ (K l)) (fun _ => 1) := by
      intro x
      simp only [map_one]
      rfl
    obtain ⟨i, hi, he⟩ := ((hl.card_pos hX).and (ho.mem_ideal_iff.mp h1)).exists
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hi
    simpa using he x hx
  · intro p q hpq
    let U := hits T (rep l p)
    have hu : ∀ i, U i ⊆ T i := fun _ => Finset.filter_subset _ _
    rcases hl.or_sdiff hu with h | h
    · left
      rw [← ht U (Eventually.of_forall hu) h]
      exact (rep_spec l p).mem_ideal_iff.mpr
        (Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2)
    · right
      rw [← ht _ (Eventually.of_forall fun _ => Finset.sdiff_subset) h]
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      have hxT : point l x ∈ points l T :=
        ⟨x, hx.mono fun _ hi => (Finset.mem_sdiff.mp hi).1, rfl⟩
      have he : eval (point l x) (p * q) = 0 := mem_vanishingIdeal_iff.mp hpq _ hxT
      rw [map_mul] at he
      apply (mul_eq_zero.mp he).resolve_left
      intro hz
      obtain ⟨i, hi, hi'⟩ := (hx.and ((rep_spec l p).eval_eq_zero x |>.mp hz)).exists
      obtain ⟨ht', hn⟩ := Finset.mem_sdiff.mp hi
      exact hn (Finset.mem_filter.mpr ⟨ht', hi'⟩)

end MixPow

end

/- DenseIdealPoly -/
section

/-! Uniform nonconcentration on a transcendence basis. The bounded-degree
coefficient coordinates are those of PolynomialTripleCollisions.FoundationPolynomial.
They allow the tested rational polynomial to vary with the index. -/

open Filter MvPolynomial BLLarge
open OAI.NumberTheory.Transcendence.PolyAction
open scoped Classical
noncomputable section
namespace MixPow

variable {σ : Type*} {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}
  {T : ℕ → Finset (σ → ℚ)}

def densePoly (l : Ultrafilter ℕ) {τ : Type*} [Finite τ] (D : ℕ)
    (q : ℕ → MvPolynomial τ ℚ) : MvPolynomial τ (K l) :=
  fromCoeffs (fun m : Mon τ D => Germ.ofFun fun i => coeffVec D (q i) m)

theorem densePoly_rep {τ : Type*} [Finite τ] {D : ℕ} {q : ℕ → MvPolynomial τ ℚ}
    (hq : ∀ i, (q i).totalDegree ≤ D) : Represents l (densePoly l D q) q := by
  let := Fintype.ofFinite τ
  intro x
  rw [densePoly, eval_fromCoeffs]
  have e (m : Mon τ D) : evalVec D (point l x) m =
      (Germ.ofFun (fun i => evalVec D (x i) m) : K l) := by
    simp only [evalVec_prod, point]
    refine (Germ.coe_prod (l : Filter ℕ) ℚ
      (fun j i => (x i j) ^ m.val j) Finset.univ).symm.trans ?_
    congr 1
    funext i
    rw [Finset.prod_apply]
  simp only [dotProduct, e]
  refine (Germ.coe_sum (l : Filter ℕ) ℚ
    (fun m i => coeffVec D (q i) m * evalVec D (x i) m) Finset.univ).symm.trans ?_
  congr 1
  funext i
  rw [Finset.sum_apply]
  exact coeffVec_dotProduct (x i) (hq i)

theorem densePoly_ne {τ : Type*} [Finite τ] {D : ℕ} {q : ℕ → MvPolynomial τ ℚ}
    (hq : ∀ i, (q i).totalDegree ≤ D)
    (hn : ∀ᶠ i in (l : Filter ℕ), q i ≠ 0) : densePoly l D q ≠ 0 := by
  intro hp
  have hc := congrArg (coeffVec D) hp
  rw [densePoly, coeffVec_fromCoeffs, map_zero] at hc
  have hv : ∀ᶠ i in (l : Filter ℕ), ∀ m : Mon τ D, coeffVec D (q i) m = 0 :=
    eventually_all.mpr fun m => Germ.coe_eq.mp (congrFun hc m)
  obtain ⟨i,hi,hi'⟩ := (hn.and hv).exists
  exact hi (coeffVec_ext (hq i) (by simp) (by rw [map_zero]; exact funext hi'))

theorem DenseStable.zeros_mul (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    {s : Finset σ} (hd : BLBasisPick.Dense (points l T) s) (D k : ℕ) (hk : 0 < k) :
    ∀ᶠ i in (l : Filter ℕ), ∀ p : MvPolynomial (↥s) ℚ, p ≠ 0 → p.totalDegree ≤ D →
      k * ((T i).filter fun z => eval (fun a : ↥s => z a.val) p = 0).card < (T i).card := by
  by_contra hn
  let bad (i : ℕ) (p : MvPolynomial (↥s) ℚ) :=
    p ≠ 0 ∧ p.totalDegree ≤ D ∧
      (T i).card ≤ k * ((T i).filter fun z => eval (fun a : ↥s => z a.val) p = 0).card
  have he : ∀ᶠ i in (l : Filter ℕ), ∃ p, bad i p := by
    simpa only [bad, not_forall, exists_prop, not_lt] using (Ultrafilter.eventually_not.mpr hn)
  let q := fun i => if h : ∃ p, bad i p then h.choose else 0
  have hq : ∀ i, (q i).totalDegree ≤ D := by
    intro i
    by_cases h : ∃ p, bad i p
    · simpa only [q, dite_eq_left h] using h.choose_spec.2.1
    · simp [q,h]
  have ha : ∀ᶠ i in (l : Filter ℕ), bad i (q i) := by
    filter_upwards [he] with i hi
    simpa only [q, dite_eq_left hi] using hi.choose_spec
  let p := densePoly l D q
  let f := fun i => rename (Subtype.val : ↥s → σ) (q i)
  have hr : Represents l (rename (Subtype.val : ↥s → σ) p) f := by
    intro x
    simp only [f,eval_rename]
    exact densePoly_rep hq (fun i a => x i a.val)
  have hu : DenseSize l X δ (hits T f) := by
    apply hl.of_le_mul hk
    filter_upwards [ha] with i hi
    simpa only [hits,f,eval_rename,Function.comp_def] using hi.2.2
  have hm : rename (Subtype.val : ↥s → σ) p ∈ ideal l T := by
    rw [← ht (hits T f) (Eventually.of_forall fun _ => Finset.filter_subset _ _) hu]
    exact hr.mem_ideal_iff.mpr (Eventually.of_forall fun _ _ hx => (Finset.mem_filter.mp hx).2)
  refine densePoly_ne hq (ha.mono fun _ hi => hi.1) (hd p ?_)
  intro x hx
  have hz : eval x (rename (Subtype.val : ↥s → σ) p) = 0 := mem_vanishingIdeal_iff.mp hm _ hx
  rw [eval_rename] at hz
  exact hz

theorem DenseStable.zeros (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    (hX : Tendsto X (l : Filter ℕ) atTop)
    {s : Finset σ} (hd : BLBasisPick.Dense (points l T) s) (D : ℕ) :
    ∀ᶠ i in (l : Filter ℕ), ∀ p : MvPolynomial (↥s) ℚ, p ≠ 0 → p.totalDegree ≤ D →
      8 * ((T i).filter fun z => eval (fun a : ↥s => z a.val) p = 0).card < (T i).card := by
  filter_upwards [hl.card_pos hX, ht.zeros_mul hl hd D 8 (by decide)] with i _ hi
  exact hi

end MixPow
end

end

/- DenseIdeal -/
section

/-! Zero counting for pairs of independent choices from a finite set. A
single nonzero specialization detects the exceptional first coordinates.
For all other first coordinates the usual single-point estimate applies. -/

open Filter MvPolynomial BLLarge Finset
open scoped Classical
noncomputable section
namespace MixPow

variable {σ τ : Type*}

private theorem bind_linear {ι : Type*} (f : ι → MvPolynomial τ ℚ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial ι ℚ) :
    (bind₁ f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_one _))

private def firstPoly (p : MvPolynomial (Fin 2 × τ) ℚ) (y : τ → ℚ) :
    MvPolynomial τ ℚ :=
  bind₁ (fun a => if a.1 = 0 then X a.2 else C (y a.2)) p

private def secondPoly (p : MvPolynomial (Fin 2 × τ) ℚ) (x : τ → ℚ) :
    MvPolynomial τ ℚ :=
  bind₁ (fun a => if a.1 = 0 then C (x a.2) else X a.2) p

private theorem eval_first (p : MvPolynomial (Fin 2 × τ) ℚ) (x y : τ → ℚ) :
    eval x (firstPoly p y) = eval (fun a => (![x,y] : Fin 2 → τ → ℚ) a.1 a.2) p := by
  unfold firstPoly
  rw [eval, eval₂Hom_bind₁]
  congr 2
  funext a
  rcases a with ⟨i,j⟩
  fin_cases i <;> simp

private theorem eval_second (p : MvPolynomial (Fin 2 × τ) ℚ) (x y : τ → ℚ) :
    eval y (secondPoly p x) = eval (fun a => (![x,y] : Fin 2 → τ → ℚ) a.1 a.2) p := by
  unfold secondPoly
  rw [eval, eval₂Hom_bind₁]
  congr 2
  funext a
  rcases a with ⟨i,j⟩
  fin_cases i <;> simp

private theorem first_ne {p : MvPolynomial (Fin 2 × τ) ℚ} (hp : p ≠ 0) :
    ∃ y, firstPoly p y ≠ 0 := by
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro z
  have he := eval_first p (fun a => z (0,a)) (fun a => z (1,a))
  have hz : (fun a : Fin 2 × τ =>
      (![(fun b => z (0,b)),(fun b => z (1,b))] : Fin 2 → τ → ℚ) a.1 a.2) = z := by
    funext a
    rcases a with ⟨i,j⟩
    fin_cases i <;> rfl
  rw [h, map_zero, hz] at he
  rw [map_zero]
  exact he.symm

private theorem pair_count {S : Finset (σ → ℚ)} {s : Finset σ} {D : ℕ}
    (hs : ∀ p : MvPolynomial (↥s) ℚ, p ≠ 0 → p.totalDegree ≤ D →
      8 * (S.filter fun z => eval (fun a : ↥s => z a.val) p = 0).card < S.card)
    (p : MvPolynomial (Fin 2 × ↥s) ℚ) (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    2 * ((S ×ˢ S).filter fun z =>
      eval (fun a => (![z.1,z.2] : Fin 2 → σ → ℚ) a.1 a.2.val) p = 0).card < S.card ^ 2 := by
  obtain ⟨y,hy⟩ := first_ne hp
  have hyD : (firstPoly p y).totalDegree ≤ D := by
    refine le_trans (bind_linear _ ?_ p) hd
    intro i
    split <;> simp
  let π := fun (z : σ → ℚ) (a : ↥s) => z a.val
  let P := fun z : (σ → ℚ) × (σ → ℚ) =>
    eval (fun a : Fin 2 × ↥s => (![z.1,z.2] : Fin 2 → σ → ℚ) a.1 a.2.val) p = 0
  let E := S.filter fun z => eval (π z) (firstPoly p y) = 0
  have hE : 8 * E.card < S.card := hs _ hy hyD
  have hrow (x : σ → ℚ) (hx : x ∈ S) :
      8 * (S.filter fun z => P (x,z)).card ≤ S.card + if x ∈ E then 8 * S.card else 0 := by
    by_cases he : x ∈ E
    · rw [ite_eq_left he]
      exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    rw [ite_eq_right he, add_zero]
    have hg : secondPoly p (π x) ≠ 0 := by
      intro hg
      apply he
      refine mem_filter.mpr ⟨hx, ?_⟩
      rw [eval_first, ← eval_second, hg, map_zero]
    have hgD : (secondPoly p (π x)).totalDegree ≤ D := by
      refine le_trans (bind_linear _ ?_ p) hd
      intro i
      split <;> simp
    have heval (z : σ → ℚ) : P (x,z) ↔ eval (π z) (secondPoly p (π x)) = 0 := by
      rw [eval_second]
      have heq : (fun a : Fin 2 × ↥s =>
          (![π x,π z] : Fin 2 → ↥s → ℚ) a.1 a.2) =
          (fun a => (![x,z] : Fin 2 → σ → ℚ) a.1 a.2.val) := by
        funext a
        rcases a with ⟨i,j⟩
        fin_cases i <;> rfl
      rw [heq]
    simp_rw [heval]
    exact (hs _ hg hgD).le
  have hsum : 8 * ((S ×ˢ S).filter P).card ≤ S.card ^ 2 + E.card * (8*S.card) := by
    calc
      _ = ∑ x ∈ S, 8 * (S.filter fun z => P (x,z)).card := by
        simp only [card_filter, sum_product, mul_sum]
      _ ≤ ∑ x ∈ S, (S.card + if x ∈ E then 8 * S.card else 0) := sum_le_sum hrow
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
          inter_eq_right.mpr (filter_subset _ _), sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          sq]
  have hS : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hE
  have hlt : E.card * (8*S.card) < S.card ^ 2 := by
    rw [← mul_assoc, mul_comm E.card, sq]
    exact Nat.mul_lt_mul_of_pos_right hE hS
  change 2 * ((S ×ˢ S).filter P).card < S.card ^ 2
  omega

theorem DenseStable.pair_zeros {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}
    {T : ℕ → Finset (σ → ℚ)} (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    (hX : Tendsto X (l : Filter ℕ) atTop) {s : Finset σ} (hd : BLBasisPick.Dense (points l T) s)
    (D : ℕ) :
    ∀ᶠ k in (l : Filter ℕ), ∀ p : MvPolynomial (Fin 2 × ↥s) ℚ, p ≠ 0 → p.totalDegree ≤ D →
      2 * (((T k) ×ˢ (T k)).filter fun z =>
        eval (fun a => (![z.1,z.2] : Fin 2 → σ → ℚ) a.1 a.2.val) p = 0).card < (T k).card ^ 2 :=
  (ht.zeros hl hX hd D).mono fun _ hs => pair_count hs

end MixPow
end

end

/- DenseBasisGround -/
section

/-! Coordinate growth and a maximal dense set through the first coordinate.
The singleton and maximality arguments are adapted from Goldbach-Proofs,
PolynomialTripleCollisions.RowFields, BLBasisPick (Apache-2.0). -/

open Filter MvPolynomial BLLarge BLBasisPick
open scoped Classical
namespace MixPow

theorem dense_iff_of_ideal {σ : Type*} {l : Ultrafilter ℕ} {S T : ℕ → Finset (σ → ℚ)}
    (he : ideal l S = ideal l T) (s : Finset σ) :
    Dense (points l S) s ↔ Dense (points l T) s := by
  have h (U : ℕ → Finset (σ → ℚ)) (p : MvPolynomial (↥s) (K l)) :
      (∀ x ∈ points l U, eval (fun j : ↥s => x j.val) p = 0) ↔
      rename (Subtype.val : ↥s → σ) p ∈ ideal l U := by
    simp only [ideal, mem_vanishingIdeal_iff, aeval_eq_eval, eval_rename, Function.comp_def]
  simp only [BLBasisPick.Dense, h, he]

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}

theorem points_mem_growthField (hX : Tendsto X (l : Filter ℕ) atTop)
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k, Valid (X k) z) :
    ∀ z ∈ points l T, ∀ j, z j ∈ BLHeight.growthField hX := by
  rintro _ ⟨y, hy, rfl⟩ j
  have h : BLHeight.Uniform l X T (fun _ z => z j) := by
    refine ⟨1, ?_⟩
    filter_upwards [hv] with k hk
    intro z hz
    obtain ⟨n, a, b, hn, hnk, hr, rfl⟩ := hk z hz
    have h₁ := hn.trans hnk
    rcases j with _ | (i | i)
    · simpa [pack, coords, BLHeight.Within] using And.intro hnk h₁
    · have hi : a i ≤ X k := (Nat.le_self_pow (by decide : 2 ≠ 0) (a i)).trans
        ((Nat.le_add_right _ (b i ^ 3)).trans ((hr.eqn i).le.trans hnk))
      simpa [pack, coords, BLHeight.Within] using And.intro hi h₁
    · have hi : b i ≤ X k := (Nat.le_self_pow (by decide : 3 ≠ 0) (b i)).trans
        ((Nat.le_add_left _ (a i ^ 2)).trans ((hr.eqn i).le.trans hnk))
      simpa [pack, coords, BLHeight.Within] using And.intro hi h₁
  exact (BLHeight.mem_growthField_iff hX _).mpr (h.along hy)

theorem points_inj_none (hi : ∀ᶠ k in (l : Filter ℕ),
    Set.InjOn (fun z : Index → ℚ => z none) (↑(T k) : Set (Index → ℚ))) :
    Set.InjOn (fun z : Index → K l => z none) (points l T) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ e
  have he : ∀ᶠ k in (l : Filter ℕ), u k none = v k none := Germ.coe_eq.mp e
  funext j
  apply Germ.coe_eq.mpr
  filter_upwards [hu, hv, hi, he] with k huk hvk hik hek
  exact congrFun (hik huk hvk hek) j

theorem dense_maximal (hl : DenseSize l X δ T) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hδ : 0 < δ) (hi : ∀ᶠ k in (l : Filter ℕ),
      Set.InjOn (fun z : Index → ℚ => z none) (↑(T k) : Set (Index → ℚ))) :
    ∃ s : Finset Index, none ∈ s ∧ Dense (points l T) s ∧
      ∀ j ∉ s, ¬ Dense (points l T) (insert j s) := by
  have hj := (points_infinite hX (hl.large hX hδ)).image (points_inj_none hi)
  have hd : Dense (points l T) {none} := by
    intro p hp
    let a : ↥({none} : Finset Index) := ⟨none, Finset.mem_singleton_self _⟩
    apply MvPolynomial.funext_set (fun _ => (fun x : Index → K l => x none) '' points l T)
      (fun _ => hj)
    intro z hz
    obtain ⟨x, hx, he⟩ := hz a (Set.mem_univ _)
    have e : (fun i : ↥({none} : Finset Index) => x i.val) = z := by
      funext i
      have hia : i = a := Subtype.ext (Finset.mem_singleton.mp i.property)
      rw [hia]
      exact he
    rw [map_zero, ← e]
    exact hp x hx
  let C := Finset.univ.filter fun s : Finset Index => none ∈ s ∧ Dense (points l T) s
  have hc : {none} ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _, hd⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image Finset.card ⟨_, hc⟩
  obtain ⟨hn, hd'⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨s, hn, hd', ?_⟩
  intro j hj' h'
  have h := hmax (insert j s)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hn, h'⟩)
  rw [Finset.card_insert_of_notMem hj'] at h
  omega

end MixPow

end
