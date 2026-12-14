import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitive
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ShortNormal

/- DenseBasisDeriv -/
section

/-! A minimal relation in the extra variable has a generically nonzero derivative.
The coefficient argument follows the characteristic-zero version of the method in
Goldbach-Proofs, PolynomialTripleCollisions.AbcZero (OpenAI, Apache-2.0). -/

open MvPolynomial
open scoped Classical
namespace MixPow

variable {k : Type} [Field k] [CharZero k] {σ : Type}

private theorem deriv_ne_zero {p : MvPolynomial σ k} {i : σ} (hi : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hn := Finsupp.mem_support_iff.mp hmi
  intro h
  have hc := congrArg (fun q => AddMonoidAlgebra.coeff q (m - Finsupp.single i 1)) h
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hn,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← Nat.cast_add_one] at hc
  exact (mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))) hc

omit [CharZero k] in
private theorem deriv_degree_lt {p : MvPolynomial σ k} {i : σ} (hi : i ∈ p.vars) :
    degreeOf i (pderiv i p) < degreeOf i p := by
  apply (degreeOf_lt_iff (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi))).mpr
  intro m hm
  have he := mem_support_iff.mp hm
  rw [coeff_pderiv] at he
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul he)
  have h := monomial_le_degreeOf i hm'
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
  exact h

variable {V : Set (σ → k)} {s : Finset σ}

omit [CharZero k] in
private theorem relation_vars {j : σ}
    (hd : BLBasisPick.Dense V s) {p : MvPolynomial (Option ↥s) k}
    (hp : p ≠ 0) (hv : ∀ x ∈ V, eval (x ∘ BLBasisPick.extra s j) p = 0) :
    none ∈ p.vars := by
  by_contra hn
  have hr : ↑p.vars ⊆ Set.range (some : ↥s → Option ↥s) := by
    rintro (_ | i) hi
    · exact (hn hi).elim
    · exact ⟨i, rfl⟩
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p some (Option.some_injective _) hr
  have hq0 : q = 0 := hd q fun x hx => by
    have h := hv x hx
    rw [← hq, eval_rename] at h
    exact h
  exact hp (by rw [← hq, hq0, map_zero])

theorem relation_deriv (D : IntermediateField ℚ k)
    (hD : ∀ x ∈ V, ∀ i, x i ∈ D)
    (hd : BLBasisPick.Dense V s)
    (hmax : ∀ j ∉ s, ¬ BLBasisPick.Dense V (insert j s)) (j : σ) :
    ∃ p : MvPolynomial (Option ↥s) k, (∀ m, p.coeff m ∈ D) ∧
      (∀ x ∈ V, eval (x ∘ BLBasisPick.extra s j) p = 0) ∧
      ¬ ∀ x ∈ V, eval (x ∘ BLBasisPick.extra s j) (pderiv none p) = 0 := by
  have hex : ∃ p : MvPolynomial (Option ↥s) k, p ≠ 0 ∧
      ∀ x ∈ V, eval (x ∘ BLBasisPick.extra s j) p = 0 := by
    by_cases hj : j ∈ s
    · refine ⟨X none - X (some ⟨j,hj⟩), sub_ne_zero.mpr (fun h => ?_), ?_⟩
      · have h' := X_injective (R := k) (σ := Option ↥s) h
        cases h'
      · intro x _
        rw [map_sub, eval_X, eval_X]
        exact sub_self _
    · exact BLBasisPick.extra_relation (hmax j hj)
  let P := fun n : ℕ => ∃ p : MvPolynomial (Option ↥s) k, p.degreeOf none = n ∧
    p ≠ 0 ∧ (∀ m, p.coeff m ∈ D) ∧ ∀ x ∈ V, eval (x ∘ BLBasisPick.extra s j) p = 0
  have hx : ∃ n, P n := by
    obtain ⟨p, hp, hv⟩ := BLBasisPick.relation_over D hD (BLBasisPick.extra s j) hex
    let a := algebraMap D k
    refine ⟨_, MvPolynomial.map a p, rfl, ?_, ?_, ?_⟩
    · exact fun e => hp (MvPolynomial.map_injective a a.injective (e.trans (map_zero _).symm))
    · intro m
      change AddMonoidAlgebra.coeff (MvPolynomial.map a p) m ∈ D
      rw [coeff_map]
      exact (p.coeff m).property
    · intro x h
      rw [eval_map]
      exact hv x h
  obtain ⟨p, pn, hp, hmem, hv⟩ := Nat.find_spec hx
  refine ⟨p, hmem, hv, ?_⟩
  intro hvan
  have hi := relation_vars hd hp hv
  have hlt := deriv_degree_lt hi
  rw [pn] at hlt
  refine Nat.find_min hx hlt ⟨_, rfl, deriv_ne_zero hi, ?_, hvan⟩
  intro m
  change AddMonoidAlgebra.coeff (pderiv none p) m ∈ D
  rw [coeff_pderiv]
  exact D.mul_mem (hmem _) (D.add_mem (D.natCast_mem _) D.one_mem)

end MixPow

end

/- DenseBasis -/
section

/-! Simultaneously imposing regularity of the six equations by deleting
the zero set of one product outside the stable prime ideal. -/

open Filter MvPolynomial BLLarge
open scoped Classical
namespace MixPow

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}

theorem DenseStable.avoid {σ : Type*} {T : ℕ → Finset (σ → ℚ)}
    (ht : DenseStable l X δ T) (hl : DenseSize l X δ T)
    {p : MvPolynomial σ (K l)} (hp : p ∉ ideal l T) :
    ∃ U : ℕ → Finset (σ → ℚ), (∀ k, U k ⊆ T k) ∧ DenseSize l X δ U ∧
      ideal l U = ideal l T ∧ ∀ z ∈ points l U, eval z p ≠ 0 := by
  have hq := rep_spec l p
  have hs : ∀ k, hits T (rep l p) k ⊆ T k := fun _ => Finset.filter_subset _ _
  have hsmall := (ht.dichotomy hq).resolve_left (fun h => hp (hq.mem_ideal_iff.mpr h))
  have hlu := (hl.or_sdiff hs).resolve_left hsmall
  let U := fun k => T k \ hits T (rep l p) k
  have hu : ∀ k, U k ⊆ T k := fun _ => Finset.sdiff_subset
  refine ⟨U, hu, hlu, ht U (Eventually.of_forall hu) hlu, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ he
  obtain ⟨k, hk, hk'⟩ := (hy.and ((hq.eval_eq_zero y).mp he)).exists
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hk
  exact hn (Finset.mem_filter.mpr ⟨hm, hk'⟩)

theorem dense_basis {T : ℕ → Finset (Index → ℚ)}
    (hl : DenseSize l X δ T) (ht : DenseStable l X δ T)
    (hX : Tendsto X (l : Filter ℕ) atTop) (hδ : 0 < δ)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun z : Index → ℚ => z none)
      (↑(T k) : Set (Index → ℚ)))
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k, Valid (X k) z) :
    ∃ (s : Finset Index) (f : Eqns ↥s (K l)) (U : ℕ → Finset (Index → ℚ)),
       none ∈ s ∧ BLBasisPick.Dense (points l T) s ∧
       (∀ j ∉ s, ¬ BLBasisPick.Dense (points l T) (insert j s)) ∧
       (∀ j m, (f j).coeff m ∈ BLHeight.growthField hX) ∧
       (∀ k, U k ⊆ T k) ∧ DenseSize l X δ U ∧ ideal l U = ideal l T ∧
       ∀ z ∈ points l U, Regular f (proj s z) (cols z) := by
  obtain ⟨s, hn, hd, hmax⟩ := dense_maximal hl hX hδ hi
  have hdg := points_mem_growthField hX hv
  choose f hf hz he using fun j : Col =>
    relation_deriv (BLHeight.growthField hX) hdg hd (by
      intro i hi' h
      apply hmax i hi'
      convert h using 1
      ext
      simp) (some j)
  let g : Col → MvPolynomial Index (K l) := fun j =>
    rename (BLBasisPick.extra s (some j)) (pderiv none (f j))
  have hp : (∏ j : Col, g j) ∉ ideal l T := by
    let := ht.prime hX hl
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    apply he j
    intro x hx
    have hx' : eval x (g j) = 0 := mem_vanishingIdeal_iff.mp hj x hx
    simpa only [g, eval_rename] using hx'
  obtain ⟨U, hu, hlu, hiu, hnz⟩ := ht.avoid hl hp
  refine ⟨s, f, U, hn, hd, hmax, hf, hu, hlu, hiu, ?_⟩
  intro z hzU
  have hzT := points_mono (l := l) (Eventually.of_forall hu) hzU
  have heq (j : Col) : ins (cols z j) (proj s z) = z ∘ BLBasisPick.extra s (some j) := by
    funext i
    cases i <;> rfl
  constructor
  · intro j
    rw [heq]
    exact hz j z hzT
  · intro j
    have h := hnz z hzU
    rw [map_prod, Finset.prod_ne_zero_iff] at h
    have hj := h j (Finset.mem_univ _)
    rw [heq]
    simpa only [g, eval_rename] using hj

end MixPow

end

/- TangentBound -/
section

/-! Heights of implicit derivatives, and the lower bound for a maximal minor. -/
noncomputable section
namespace MixPow
open BLLarge Filter
open scoped Classical

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}
  {s : Finset Index} {F : Eqns ↥s (K l)} {f : ℕ → Eqns ↥s ℚ}

open MvPolynomial

private theorem slope_mem (hX : Tendsto X (l : Filter ℕ) atTop)
    (hF : ∀ j m, (F j).coeff m ∈ BLHeight.growthField hX)
    {x : Index → K l} (hx : ∀ j, x j ∈ BLHeight.growthField hX) (i : ↥s) (j : Col) :
    chart s F x i j ∈ BLHeight.growthField hX := by
  have he (q : Option ↥s) : eval (ins (cols x j) (proj s x)) (pderiv q (F j)) ∈
      BLHeight.growthField hX := by
    refine BLHeight.eval_mem hX _ (fun m _ => ?_) _ ?_
    · rw [coeff_pderiv]
      exact mul_mem (hF j _) (add_mem (natCast_mem _ _) (one_mem _))
    · rintro (_|b)
      · exact hx (some j)
      · exact hx b.val
  exact (BLHeight.growthField hX).div_mem (neg_mem (he (some i))) (he none)

theorem uniform_slope (hX : Tendsto X (l : Filter ℕ) atTop)
    (hF : ∀ j m, (F j).coeff m ∈ BLHeight.growthField hX)
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x)
    (hch : ∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
      Germ.ofFun (fun k => chart s (f k) (x k) i j)) :
    ∃ d : ℕ, ∀ᶠ k in (l : Filter ℕ), 2 ≤ X k ^ d ∧
      ∀ x ∈ T k, ∀ j i, BLHeight.Within (X k ^ d) (chart s (f k) x i j) := by
  have hu (a : Col × ↥s) :
      BLHeight.Uniform l X T (fun k x => chart s (f k) x a.2 a.1) := by
    apply (BLHeight.uniform_iff_germ hX).mpr
    intro x hx
    rw [← hch]
    exact slope_mem hX hF (points_mem_growthField hX hv _ ⟨x,hx,rfl⟩) _ _
  unfold BLHeight.Uniform at hu
  choose d hd using hu
  let D := (Finset.univ.sup d) + 1
  refine ⟨D, ?_⟩
  filter_upwards [hX.eventually_ge_atTop 2, eventually_all.mpr hd] with k hk hb
  refine ⟨hk.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), fun x hx j i => ?_⟩
  exact ((hb (j,i)) x hx).mono (Nat.pow_le_pow_right (by omega)
    (Nat.le_succ_of_le (Finset.le_sup (f := d) (Finset.mem_univ (j,i)))))

private theorem high_of {s : Finset Index} {k₀ : ↥s} (hk : k₀.val = none)
    {X : ℕ} {f : Eqns ↥s ℚ} {x : Index → ℚ} {D : ℤ} {Δ : (↥s → Col) → ℤ}
    (hv : Valid X x) (ha : Adapted s k₀ x (chart s f x))
    (hb : ¬Bad X s f x) (hp : Primitive (chart s f x) D Δ) :
    High X x Δ := by
  obtain ⟨n,a,b,hn,hX,h,rfl⟩ := hv
  by_contra hlow
  apply hb
  refine short_normal h hn hX ?_ hp.nonzero hp.ratio (ha.nonzero_minor hk) ?_ ?_
  · simpa only [Fintype.card_coe] using ha.card_le hk
  · exact fun k i j => (ha.chain k i).trans (ha.chain k j).symm
  · intro J
    have he (c : Col) :
        ((pack n a b (some c)) : ℝ) = (Short.coord a b c : ℝ) := by
      cases c <;> simp [pack,coords,Short.coord]
    have hh := lt_of_not_ge (fun h' => hlow ⟨J,h'⟩)
    simpa only [he] using hh

theorem choose_minors (hX : Tendsto X (l : Filter ℕ) atTop)
    (hF : ∀ j m, (F j).coeff m ∈ BLHeight.growthField hX) (k₀ : ↥s) (hk : k₀.val = none)
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k, Valid (X k) z ∧
      Adapted s k₀ z (chart s (f k) z) ∧ ¬Bad (X k) s (f k) z)
    (hch : ∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
      Germ.ofFun (fun k => chart s (f k) (x k) i j)) :
    ∃ (C : ℕ) (D : ℕ → (Index → ℚ) → ℤ) (Δ : ℕ → (Index → ℚ) → (↥s → Col) → ℤ),
      ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k,
        Valid (X k) z ∧ Primitive (chart s (f k) z) (D k z) (Δ k z) ∧
          High (X k) z (Δ k z) ∧ (D k z).natAbs ≤ (X k)^C ∧
          ∀ J, (Δ k z J).natAbs ≤ (X k)^C := by
  obtain ⟨d,hd⟩ := uniform_slope hX hF (hv.mono fun _ h x hx => (h x hx).1) hch
  obtain ⟨c,hc⟩ := primitive_bound s
  have h (k : ℕ) (z : Index → ℚ) (ha : Valid (X k) z)
      (hb : Adapted s k₀ z (chart s (f k) z)) (hl : 2 ≤ X k ^ d)
      (hz : ∀ j i, BLHeight.Within (X k ^ d) (chart s (f k) z i j)) :=
    hc hk ha hb hl hz
  choose! D Δ H using h
  refine ⟨d*c, D, Δ, ?_⟩
  filter_upwards [hv,hd] with k gv gd
  intro z hz
  obtain ⟨ha,hb,hn⟩ := gv z hz
  obtain ⟨hp,hD,hΔ⟩ := H k z ha hb gd.1 (gd.2 z hz)
  rw [pow_mul]
  exact ⟨ha,hp,high_of hk ha hb hn hp,hD,hΔ⟩

end MixPow
end

end
