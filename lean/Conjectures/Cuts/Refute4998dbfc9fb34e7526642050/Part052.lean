import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part051

open IntermediateField

namespace Vert322
open Polynomial
variable {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
    [Algebra M H] [Algebra C R] [IsAlgClosed M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem red_adjoin_of_linear (t : H) {v : AbsoluteValue H ℝ} {ρ : H → R}
    (hr : Tree322.Red v ρ)
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    (U : IntermediateField C R)
    (h : ∀ a d : M, v ((t - algebraMap M H a) / algebraMap M H d) = 1 →
      ρ ((t - algebraMap M H a) / algebraMap M H d) ∈ U)
    (hval : ∀ y : H, ∃ a : M, v y = v (algebraMap M H a)) :
    ∀ y ∈ IntermediateField.adjoin M {t}, v y ≤ 1 → ρ y ∈ U := by
  let P (x : H) := ∃ (d : M) (u : H), x = algebraMap M H d * u ∧ v u = 1 ∧ ρ u ∈ U
  have hconst (a : M) : P (algebraMap M H a) :=
    ⟨a, 1, (mul_one _).symm, map_one _, by rw [hr.one]; exact U.one_mem⟩
  have hmul {x y : H} (hx : P x) (hy : P y) : P (x * y) := by
    obtain ⟨a, u, rfl, hu, hu'⟩ := hx
    obtain ⟨b, w, rfl, hw, hw'⟩ := hy
    refine ⟨a * b, u * w, ?_, ?_, ?_⟩
    · rw [map_mul, mul_mul_mul_comm]
    · rw [map_mul, hu, hw, one_mul]
    · rw [hr.mul hu.le hw.le]
      exact U.mul_mem hu' hw'
  have hdiv {x y : H} (hx : P x) (hy : P y) : P (x / y) := by
    obtain ⟨a, u, rfl, hu, hu'⟩ := hx
    obtain ⟨b, w, rfl, hw, hw'⟩ := hy
    have hq : v (u / w) = 1 := by rw [map_div₀, hu, hw, div_one]
    refine ⟨a / b, u / w, by rw [map_div₀, mul_div_mul_comm], hq, ?_⟩
    have hw0 : w ≠ 0 := v.ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
    have hρw : ρ w ≠ 0 := fun e => hw.not_lt ((hr.ker hw.le).mp e)
    have hρq : ρ (u / w) = ρ u / ρ w := by
      apply (eq_div_iff hρw).mpr
      rw [← hr.mul hq.le hw.le, div_mul_cancel₀ _ hw0]
    rw [hρq]
    exact U.div_mem hu' hw'
  have hlin (a : M) : P (t - algebraMap M H a) := by
    by_cases he : t - algebraMap M H a = 0
    · rw [he]
      simpa only [map_zero] using hconst 0
    obtain ⟨d, hd⟩ := hval (t - algebraMap M H a)
    have hdv : v (algebraMap M H d) ≠ 0 := hd ▸ v.ne_zero he
    have hn : v ((t - algebraMap M H a) / algebraMap M H d) = 1 := by
      rw [map_div₀, hd, div_self hdv]
    exact ⟨d, _, (mul_div_cancel₀ _ (v.ne_zero_iff.mp hdv)).symm, hn, h a d hn⟩
  have hprod (s : Multiset M) :
      P (aeval t (s.map (X - Polynomial.C ·)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      simpa only [map_one] using hconst 1
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      exact hmul (hlin a) ih
  have hpoly (p : M[X]) : P (aeval t p) := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, aeval_C]
    exact hmul (hconst _) (hprod _)
  intro y hy hyv
  have hnorm : P y := by
    obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff M y).mp hy
    exact hdiv (hpoly p) (hpoly q)
  obtain ⟨d, u, rfl, hu, hu'⟩ := hnorm
  rw [map_mul, hu, mul_one] at hyv
  rw [hr.mul hyv hu.le]
  obtain ⟨c, hc⟩ := hm d hyv
  rw [← hc]
  exact U.mul_mem (U.algebraMap_mem c) hu'
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_adjoin_simple {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
    [Algebra M H] [Algebra C H] [Algebra C R] [IsAlgClosed M] [IsAlgClosed C]
    (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    {v : AbsoluteValue H ℝ} (hv : Curve322.Place C v) {ρ : H → R} (hr : Tree322.Red v ρ)
    (hm : ∀ a : M, v (algebraMap M H a) ≤ 1 →
      ρ (algebraMap M H a) ∈ Set.range (algebraMap C R))
    (z : H) (hz : v z ≤ 1) (htr : Transcendental C (ρ z))
    (hzm : z ∈ IntermediateField.adjoin M {t}) :
    ∃ u : R, Transcendental C u ∧ ∀ y ∈ IntermediateField.adjoin M {t}, v y ≤ 1 →
      ρ y ∈ IntermediateField.adjoin C {u} := by
  haveI := Curve322.algebraic_change_generator t ht z (vval_trans hm hz htr)
  have hval := value_in_base z v hv.1 (vval_adjoin hv.1 hr hm hz htr)
  let w (a d : M) := (t - algebraMap M H a) / algebraMap M H d
  have hex : ∃ a d : M, v (w a d) = 1 ∧ Transcendental C (ρ (w a d)) := by
    by_contra h
    have hlin (a d : M) (hu : v (w a d) = 1) :
        ρ (w a d) ∈ (⊥ : IntermediateField C R) := by
      have halg : IsAlgebraic C (ρ (w a d)) := by
        by_contra hn
        exact h ⟨a, d, hu, hn⟩
      exact IntermediateField.mem_bot.mpr
        (halg.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := C) (IsAlgClosed.splits _))
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      (red_adjoin_of_linear t hr hm ⊥ hlin hval z hzm hz)
    apply htr
    rw [← hc]
    exact isAlgebraic_algebraMap c
  obtain ⟨a, d, hu, htu⟩ := hex
  exact ⟨ρ (w a d), htu, red_adjoin_of_linear t hr hm _
    (normalized_reduction_mem hv hr hm t a d hu htu) hval⟩
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irrat_no_ratFunc {C E : Type} [Field C] [Field E] [Algebra C E]
    (f : E →ₐ[C] RatFunc C) {x : E} (hx : Transcendental C x)
    (hn : Curve322.Irrat C E) : False := by
  have hne : f.fieldRange ≠ ⊥ := by
    intro he
    have hm : f x ∈ f.fieldRange := ⟨x, rfl⟩
    rw [he, IntermediateField.mem_bot] at hm
    obtain ⟨c, hc⟩ := hm
    apply hx
    apply (isAlgebraic_algHom_iff f f.injective).mp
    rw [← hc]
    exact isAlgebraic_algebraMap c
  let e : RatFunc C ≃ₐ[C] E := (RatFunc.Luroth.algEquiv hne).trans f.equivFieldRange.symm
  refine hn ⟨e RatFunc.X, ?_, ?_⟩
  · intro ha
    exact RatFunc.transcendental_X ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp ha)
  · have h := IntermediateField.adjoin_map C {(RatFunc.X : RatFunc C)} e.toAlgHom
    rw [Set.image_singleton, RatFunc.adjoin_X, ← AlgHom.fieldRange_eq_map,
      AlgEquiv.fieldRange_eq_top] at h
    exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem luroth_contra {C R T : Type} [Field C] [Field R] [Field T]
    [Algebra C R] [Algebra C T] (i : R →ₐ[C] T) (y : Fin 4 → R)
    (ht : ∃ j, Transcendental C (y j))
    (hn : Curve322.Irrat C (IntermediateField.adjoin C (Set.range y)))
    (u : T) (hu : Transcendental C u)
    (hm : ∀ j, i (y j) ∈ IntermediateField.adjoin C {u}) : False := by
  let E := IntermediateField.adjoin C (Set.range y)
  let U := IntermediateField.adjoin C {u}
  have hle : E ≤ U.comap i := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact hm j
  let g : E →ₐ[C] U := (i.comp E.val).codRestrict U.toSubalgebra (fun z => hle z.property)
  obtain ⟨j, hj⟩ := ht
  let x : E := ⟨y j, IntermediateField.subset_adjoin C (Set.range y) ⟨j, rfl⟩⟩
  have hx : Transcendental C x := fun ha => hj (ha.algHom E.val)
  exact irrat_no_ratFunc ((RatFunc.algEquivOfTranscendental u hu).symm.toAlgHom.comp g) hx hn
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irrat_of_equiv {C M R : Type} [Field C] [Field M] [Field R]
    [Algebra C M] [Algebra C R] (e : M ≃ₐ[C] R) (hn : Curve322.Irrat C M) :
    Curve322.Irrat C R := by
  rintro ⟨t, ht, hgen⟩
  refine hn ⟨e.symm t, ?_, ?_⟩
  · intro ha
    exact ht ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp ha)
  · have h := IntermediateField.adjoin_map C {t} e.symm.toAlgHom
    rw [Set.image_singleton, hgen, ← AlgHom.fieldRange_eq_map, AlgEquiv.fieldRange_eq_top] at h
    exact h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irrat_map_iff {C M R : Type} [Field C] [Field M] [Field R]
    [Algebra C M] [Algebra C R] (i : M →ₐ[C] R) (y : Fin 4 → M) :
    Curve322.Irrat C (IntermediateField.adjoin C (Set.range (i ∘ y))) ↔
    Curve322.Irrat C (IntermediateField.adjoin C (Set.range y)) := by
  rw [Set.range_comp, ← IntermediateField.adjoin_map]
  let e := (IntermediateField.adjoin C (Set.range y)).equivMap i
  exact ⟨irrat_of_equiv e.symm, irrat_of_equiv e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irrat_pull {C M R : Type} [Field C] [Field M] [Field R]
    [Algebra C M] [Algebra C R] (i : M →ₐ[C] R) (y : Fin 4 → R)
    (ht : ∃ j, Transcendental C (y j))
    (hn : Curve322.Irrat C (IntermediateField.adjoin C (Set.range y)))
    (hm : ∀ j, y j ∈ Set.range i) :
    ∃ y' : Fin 4 → M, (∀ j, i (y' j) = y j) ∧ (∃ j, Transcendental C (y' j)) ∧
      Curve322.Irrat C (IntermediateField.adjoin C (Set.range y')) := by
  choose y' hy using hm
  refine ⟨y', hy, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := ht
    rw [← hy j] at hj
    exact ⟨j, fun ha => hj (ha.algHom i)⟩
  · apply (irrat_map_iff i y').mp
    rw [show i ∘ y' = y from funext hy]
    exact hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem irrat_push {C R T : Type} [Field C] [Field R] [Field T]
    [Algebra C R] [Algebra C T] (i : R →ₐ[C] T) (y : Fin 4 → R)
    (ht : ∃ j, Transcendental C (y j))
    (hn : Curve322.Irrat C (IntermediateField.adjoin C (Set.range y))) :
    (∃ j, Transcendental C ((i ∘ y) j)) ∧
      Curve322.Irrat C (IntermediateField.adjoin C (Set.range (i ∘ y))) := by
  obtain ⟨j, hj⟩ := ht
  exact ⟨⟨j, fun ha => hj ((isAlgebraic_algHom_iff i i.injective).mp ha)⟩,
    (irrat_map_iff i y).mpr hn⟩
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem place_of_irrat_residue {C M H K R : Type} [Field C] [Field M] [Field H] [Field K] [Field R]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    [Algebra C R] [Algebra C K] [IsAlgClosed C] [IsAlgClosed M]
    (i : K →ₐ[C] H) (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (hthin : ∀ a : M, Transcendental C a →
      Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M)
    (hik : ∀ a : K, i a ∈ IntermediateField.adjoin M {t})
    (w : AbsoluteValue K ℝ) (hw : Curve322.Place C w)
    (ρ : K → R) (hr : Tree322.Red w ρ)
    (hc : ∀ c : C, ρ (algebraMap C K c) = algebraMap C R c)
    (q : Fin 4 → K) (hq : ∀ j, w (q j) ≤ 1)
    (htr : ∃ j, Transcendental C (ρ (q j)))
    (hn : Curve322.Irrat C (IntermediateField.adjoin C (Set.range (ρ ∘ q))))
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v) (he : ∀ a, v (i a) = w a) :
    Curve322.Place M v := by
  by_contra h
  have hcv : Curve322.Place C v := by
    refine ⟨hv, ?_⟩
    intro c hcz
    rw [← i.commutes, he]
    exact hw.2 c hcz
  obtain ⟨T, _, _, π, hp, hpc⟩ := Tree322.exists_red v hv hcv.2
  obtain ⟨j, hj⟩ := Tree322.Red.exists_ringHom hw.1 hv hr hp i.toRingHom he
  have hmap (a : K) (ha : w a ≤ 1) : j (ρ a) = π (i a) := hj a ha
  have hcomm (c : C) : j (algebraMap C R c) = algebraMap C T c := by
    have hb : w (algebraMap C K c) ≤ 1 := by
      by_cases hz : c = 0
      · simp [hz]
      exact (hw.2 c hz).le
    rw [← hc, hmap _ hb, i.commutes, hpc]
  let f : R →ₐ[C] T := { j with commutes' := hcomm }
  have hf (k : Fin 4) : f (ρ (q k)) = π (i (q k)) := hmap _ (hq k)
  have hb (k : Fin 4) : v (i (q k)) ≤ 1 := (he _).le.trans (hq k)
  have hm := residue_mem_of_not_place hcv hp hpc hthin h
  obtain ⟨k, hk⟩ := htr
  have ht' : Transcendental C (π (i (q k))) := by
    rw [← hf]
    exact fun ha => hk ((isAlgebraic_algHom_iff f f.injective).mp ha)
  obtain ⟨u, hu, hmem⟩ := residue_adjoin_simple t ht hcv hp hm _ (hb k) ht' (hik _)
  refine luroth_contra f (ρ ∘ q) ⟨k, hk⟩ hn u hu ?_
  intro m
  rw [Function.comp_apply, hf]
  exact hmem _ (hik _) (hb m)
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_surjective_of_place {C M H R : Type} [Field C] [Field M] [Field H] [Field R]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H] [Algebra C R]
    [IsAlgClosed M] (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (v : AbsoluteValue H ℝ) (ρ : H → R) (hr : Tree322.Red v ρ)
    (hc : ∀ a : C, ρ (algebraMap C H a) = algebraMap C R a)
    (hm : Curve322.Place M v) (htv : 1 < v t) :
    ∃ i : M →ₐ[C] R, (∀ a : M, i a = ρ (algebraMap M H a)) ∧ Function.Surjective i := by
  have hb (a : M) : v (algebraMap M H a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    exact (hm.2 a ha).le
  let i : M →ₐ[C] R :=
    { toFun := fun a => ρ (algebraMap M H a)
      map_one' := by rw [map_one, hr.one]
      map_zero' := by rw [map_zero, hr.zero]
      map_add' := fun a b => by rw [map_add, hr.add (hb a) (hb b)]
      map_mul' := fun a b => by rw [map_mul, hr.mul (hb a) (hb b)]
      commutes' := fun a => by rw [← IsScalarTower.algebraMap_apply C M H, hc] }
  refine ⟨i, fun _ => rfl, ?_⟩
  intro r
  obtain ⟨x, hx, rfl⟩ := hr.onto r
  obtain ⟨a, ha⟩ := Curve322.exists_residue (Curve322.algebraic_change_generator t ht)
    v hm ⟨t, htv⟩ x hx
  have he := (hr.ker ha.le).mpr ha
  rw [hr.sub hx (hb a), sub_eq_zero] at he
  exact ⟨a, he.symm⟩
end Vert322
namespace Vert322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue_comparison {C K H R T : Type} [Field C] [Field K] [Field H] [Field R] [Field T]
    [Algebra C K] [Algebra C H] [Algebra C R] [Algebra C T]
    (i : K →ₐ[C] H) (w : AbsoluteValue K ℝ) (hw : Curve322.Place C w)
    (ρ : K → R) (hr : Tree322.Red w ρ) (hc : ∀ c : C, ρ (algebraMap C K c) = algebraMap C R c)
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v) (he : ∀ a, v (i a) = w a)
    (π : H → T) (hp : Tree322.Red v π) (hpc : ∀ c : C, π (algebraMap C H c) = algebraMap C T c) :
    ∃ g : R →ₐ[C] T, ∀ a, w a ≤ 1 → g (ρ a) = π (i a) := by
  obtain ⟨f, hf⟩ := Tree322.Red.exists_ringHom hw.1 hv hr hp i.toRingHom he
  have hcomm (c : C) : f (algebraMap C R c) = algebraMap C T c := by
    have hb : w (algebraMap C K c) ≤ 1 := by
      by_cases h : c = 0
      · simp [h]
      exact (hw.2 c h).le
    rw [← hc, hf _ hb]
    change π (i (algebraMap C K c)) = _
    rw [i.commutes, hpc]
  exact ⟨{ toRingHom := f, commutes' := hcomm }, hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lift_residue_quartic {C M H K R : Type}
    [Field C] [Field M] [Field H] [Field K] [Field R]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    [Algebra C K] [Algebra C R] [IsAlgClosed M]
    (i : K →ₐ[C] H) (t : H) (ht : Transcendental M t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (w : AbsoluteValue K ℝ) (hw : Curve322.Place C w)
    (ρ : K → R) (hr : Tree322.Red w ρ) (hc : ∀ c : C, ρ (algebraMap C K c) = algebraMap C R c)
    (q : Fin 4 → K) (hq : ∀ j, w (q j) ≤ 1) (htr : ∃ j, Transcendental C (ρ (q j)))
    (hn : Curve322.Irrat C (IntermediateField.adjoin C (Set.range (ρ ∘ q))))
    (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v) (hvt : 1 < v t)
    (he : ∀ a, v (i a) = w a) :
    ∃ y : Fin 4 → M, (∀ j, v (i (q j) - algebraMap M H (y j)) < 1) ∧
      Curve322.Irrat C (IntermediateField.adjoin C (Set.range y)) ∧
      (∀ j, ρ (q j) = 0 ↔ y j = 0) ∧
      ((∑ j, ρ (q j) ^ 4) = 0 → (∑ j, y j ^ 4) = 0) := by
  have hvc (c : C) (h : c ≠ 0) : v (algebraMap C H c) = 1 := by
    rw [← i.commutes, he, hw.2 c h]
  obtain ⟨T, _, _, π, hp, hpc⟩ := Tree322.exists_red v hv.1 hvc
  obtain ⟨g, hg⟩ := residue_comparison i w hw ρ hr hc v hv.1 he π hp hpc
  obtain ⟨k, hk, hks⟩ := residue_surjective_of_place t ht v π hp hpc hv hvt
  obtain ⟨ht', hn'⟩ := irrat_push g (ρ ∘ q) htr hn
  obtain ⟨y, hy, _, hyn⟩ := irrat_pull k (g ∘ (ρ ∘ q)) ht' hn' (fun _ => hks _)
  have hgy (j : Fin 4) : k (y j) = g (ρ (q j)) := hy j
  have ki : Function.Injective k := k.injective
  have gi : Function.Injective g := g.injective
  refine ⟨y, ?_, hyn, ?_, ?_⟩
  · intro j
    have hb : v (i (q j)) ≤ 1 := (he _).le.trans (hq j)
    have hb' : v (algebraMap M H (y j)) ≤ 1 := by
      by_cases h : y j = 0
      · simp [h]
      exact (hv.2 _ h).le
    have hd : v (i (q j) - algebraMap M H (y j)) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hv.1 _ _).trans (max_le hb (by rw [v.map_neg]; exact hb'))
    apply (hp.ker hd).mp
    rw [hp.sub hb hb', ← hk, hgy, hg _ (hq j), sub_self]
  · intro j
    constructor
    · intro hz
      apply ki
      rw [hgy, hz, map_zero, map_zero]
    · intro hz
      apply gi
      rw [← hgy, hz, map_zero, map_zero]
  · intro hs
    apply ki
    rw [map_sum, map_zero]
    simp only [map_pow, hgy]
    simpa only [map_sum, map_pow, map_zero] using congrArg g hs
end Vert322
namespace Vert322
variable {M H : Type} [Field M] [Field H] [Algebra M H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inf_adjoin_lt_one (t : H) (v w : AbsoluteValue H ℝ)
    (hv : Curve322.Place M v) (hw : Curve322.Place M w) (h : 1 < v t) (g : 1 < w t) :
    ∀ x ∈ IntermediateField.adjoin M {t}, v x < 1 → w x < 1 := by
  intro x hx hxv
  by_cases hzero : x = 0
  · rw [hzero, map_zero]
    exact zero_lt_one
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff M x).mp hx
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hzero
  have hp' : p ≠ 0 := fun e => hp (e ▸ map_zero _)
  have hq' : q ≠ 0 := fun e => hq (e ▸ map_zero _)
  rw [map_div₀, Curve322.inf_aeval hv h p hp', Curve322.inf_aeval hv h q hq',
    div_lt_one (pow_pos (zero_lt_one.trans h) _), pow_lt_pow_iff_right₀ h] at hxv
  rw [map_div₀, Curve322.inf_aeval hw g p hp', Curve322.inf_aeval hw g q hq',
    div_lt_one (pow_pos (zero_lt_one.trans g) _), pow_lt_pow_iff_right₀ g]
  exact hxv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_lt_of_exists_aeval (t : H) (v : AbsoluteValue H ℝ) (hv : Curve322.Place M v)
    (h : ∃ p : Polynomial M, 1 < v (Polynomial.aeval t p)) : 1 < v t := by
  by_contra! ht
  have hb (p : Polynomial M) : v (Polynomial.aeval t p) ≤ 1 := by
    induction p using Polynomial.recOnHorner with
    | M0 => rw [map_zero, map_zero]; exact zero_le_one
    | MC p a _ ha ih =>
      rw [map_add, Polynomial.aeval_C]
      exact (hv.1 _ _).trans (max_le ih (hv.2 a ha).le)
    | MX p _ ih =>
      rw [map_mul, Polynomial.aeval_X, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg t) ih).trans ht
  obtain ⟨p, hp⟩ := h
  exact hp.not_ge (hb p)
end Vert322
namespace Join322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict_normal_preserves {C V K H : Type} [Field C] [Field V] [Field K] [Field H]
    [Algebra V K] [Algebra K H] [Algebra V H] [IsScalarTower V K H]
    [Algebra C K] [Algebra C H] [IsScalarTower C K H] [Normal V K]
    (hc : ∀ (g : K ≃ₐ[V] K) a, g a ∈ Set.range (algebraMap C K) ↔
      a ∈ Set.range (algebraMap C K))
    (w : AbsoluteValue K ℝ) (hw : ∀ (g : K ≃ₐ[V] K) a, w (g a) = w a)
    (v : AbsoluteValue H ℝ) (he : ∀ a, v (algebraMap K H a) = w a) :
    ∀ (τ : H ≃ₐ[V] H),
      (∀ a ∈ Set.range (algebraMap K H), τ a ∈ Set.range (algebraMap K H)) ∧
      (∀ c : C, τ (algebraMap C H c) ∈ Set.range (algebraMap C H)) ∧
      (∀ a, v (τ (algebraMap K H a)) = w a) := by
  intro τ
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨τ.restrictNormal K a, τ.restrictNormal_commutes K a⟩
  · intro c
    obtain ⟨d, hd⟩ := (hc (τ.restrictNormal K) (algebraMap C K c)).mpr ⟨c, rfl⟩
    refine ⟨d, ?_⟩
    rw [IsScalarTower.algebraMap_apply C K H d, IsScalarTower.algebraMap_apply C K H c,
      hd, τ.restrictNormal_commutes]
  · intro a
    rw [← τ.restrictNormal_commutes K a, he, hw]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_quartic_zero {V H : Type} [Field V] [Field H] [Algebra V H]
    [IsAlgClosed H] [CharZero V] [Algebra.IsAlgebraic V H]
    (hs : Geo322.Safe V) (y : Fin 4 → H)
    (hy : ∀ (τ : H ≃ₐ[V] H) j, τ (y j) = y j) (hz : ∑ i, y i ^ 4 = 0) :
    ∀ j, y j = 0 := by
  letI : IsAlgClosure V H := ⟨inferInstance, inferInstance⟩
  have hmem : ∀ j, y j ∈ Set.range (algebraMap V H) :=
    fun j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (y j)).mpr fun τ => hy τ j
  choose x hx using hmem
  have hz' : ∑ i, x i ^ 4 = 0 := by
    apply (algebraMap V H).injective
    simpa only [map_sum, map_pow, hx, map_zero] using hz
  intro j
  rw [← hx j, hs.free x hz' j, map_zero]
end Join322
namespace Join322
open Polynomial Set
variable {C N : Type} [Field C] [Field N] [Algebra C N] [Algebra C (RatFunc N)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_adjoin (P : Fin 4 → N[X])
    (x : Fin 4 → IntermediateField.adjoin C (range (Tree322.emb ∘ P)))
    (hx : ∀ i, (x i : RatFunc N) = Tree322.emb (P i)) :
    IntermediateField.adjoin C (range x) = ⊤ := by
  let K := IntermediateField.adjoin C (range (Tree322.emb ∘ P))
  have he : K.val ∘ x = Tree322.emb ∘ P := funext hx
  apply IntermediateField.map_injective K.val
  rw [IntermediateField.adjoin_map, ← range_comp, he, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_transcendental
    (ht : ∀ a : C, algebraMap C (RatFunc N) a = RatFunc.C (algebraMap C N a))
    (P : Fin 4 → N[X]) (hp : Tree322.climbs P)
    (x : Fin 4 → IntermediateField.adjoin C (range (Tree322.emb ∘ P)))
    (hx : ∀ i, (x i : RatFunc N) = Tree322.emb (P i)) :
    ∃ i, Transcendental C (x i) := by
  let K := IntermediateField.adjoin C (range (Tree322.emb ∘ P))
  obtain ⟨i, hi⟩ := Param322.param_transcendental ht P hp
  rw [← hx i] at hi
  exact ⟨i, fun ha => hi (ha.algHom K.val)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_fixed [CharZero C]
    (ht : ∀ a : C, algebraMap C (RatFunc N) a = RatFunc.C (algebraMap C N a))
    (P : Fin 4 → N[X]) (hp : Tree322.climbs P) (hthin : Tree322.Thin C N)
    (hf : FiniteDimensional (IntermediateField.adjoin C (range (Tree322.emb ∘ P)))
      (RatFunc N)) :
    let K := IntermediateField.adjoin C (range (Tree322.emb ∘ P))
    ∀ (x : Fin 4 → K), (∀ i, (x i : RatFunc N) = Tree322.emb (P i)) →
      ∀ (V : Type) [Field V] [Algebra V K] [Algebra.IsAlgebraic V K],
      (∀ (g : K ≃ₐ[V] K) i, g (x i) = x i) →
      (∀ (g : K ≃ₐ[V] K) a, g a ∈ range (algebraMap C K) ↔ a ∈ range (algebraMap C K)) →
      ∃ v : Tree322.Space C x, ∀ (g : K ≃ₐ[V] K) a, Tree322.av v (g a) = Tree322.av v a := by
  intro K x hx V _ _ _ hfix hc
  let i := IsScalarTower.toAlgHom C K (RatFunc N)
  have he : i ∘ x = Tree322.emb ∘ P := funext hx
  have htree : Nonempty (Tree322.UpTree (Tree322.Space C (i ∘ x))) := by
    rw [he]
    exact Tree322.tree_above ht hp hthin
  obtain ⟨T⟩ := htree
  exact Tree322.fixed_in_space x (coord_adjoin P x hx) (coord_transcendental ht P hp x hx)
    hfix hc T (Tree322.covering (k := C) (L := RatFunc N) x)
end Join322
namespace Param322
open IntermediateField Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduction_with_equation {D C K : Type} [Field D] [Field C] [Field K]
    [CharZero C] [CharZero K] [Algebra D C] [Algebra C K] [Algebra D K]
    [IsScalarTower D C K] [IsAlgClosed C] [Algebra.IsAlgebraic D C]
    (x : Fin 4 → K) (hg : adjoin C (Set.range x) = ⊤)
    (hs : Geo322.Safe (adjoin D (Set.range x)))
    (n : C) (hsum : (∑ i, x i ^ 4) = algebraMap C K n)
    (v : Space C x)
    (hv : ∀ (g : K ≃ₐ[adjoin D (Set.range x)] K) a, av v (g a) = av v a) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra C R) (ρ : K → R) (j : Fin 4),
      Red (av v) ρ ∧ (∀ c, ρ (algebraMap C K c) = algebraMap C R c) ∧
      (∀ i, av v (x i / x j) ≤ 1) ∧ ρ (x j / x j) = 1 ∧
      (∑ i, ρ (x i / x j) ^ 4) = 0 ∧ (∃ i, Transcendental C (ρ (x i / x j))) ∧
      Curve322.Irrat C (adjoin C (Set.range (fun i => ρ (x i / x j)))) := by
  let V := adjoin D (Set.range x)
  let _ : Normal V K := normal_param_adjoin (D := D) x hg
  obtain ⟨τ, hτ, hsafe⟩ := exists_safe_fixed_action (C := C) (F := V) (K := K) hs
    (param_const_iff (D := D) (C := C) x)
  have hd (g : K ≃ₐ[V] K) (a : D) : τ g (algebraMap D C a) = algebraMap D C a := by
    apply (algebraMap C K).injective
    rw [← hτ, ← IsScalarTower.algebraMap_apply D C K]
    exact (g.restrictScalars D).commutes a
  have ha := algebraic_over_fixed (D := D) τ hd
  have ht (c : C) (hc : c ≠ 0) : av v (algebraMap C K c) = 1 :=
    (av_eq v _).trans (v.property.triv c hc)
  obtain ⟨R, _, _, ρ, hr, hρ⟩ := exists_red (av v) (av_nonarch v) ht
  obtain ⟨j, hj, h1, h0⟩ := reduced_quartic x v ρ hr n hsum
  refine ⟨R, inferInstance, inferInstance, ρ, j, hr, hρ, hj, h1, h0, ?_⟩
  choose σ hσ using fun g : K ≃ₐ[V] K =>
    Red.exists_ringEquiv (av_nonarch v) (av_nonarch v) hr hr g.toRingEquiv (hv g)
  have hact (g : K ≃ₐ[V] K) (a : K) (hb : av v a ≤ 1) :
      σ g (ρ a) = ρ (g a) := hσ g a hb
  have hc (g : K ≃ₐ[V] K) (c : C) :
      σ g (algebraMap C R c) = algebraMap C R (τ g c) := by
    have hb : av v (algebraMap C K c) ≤ 1 := by
      by_cases h : c = 0
      · simp [h]
      · exact (ht c h).le
    rw [← hρ, hact g _ hb, hτ, hρ]
  have hx (g : K ≃ₐ[V] K) (i : Fin 4) : g (x i) = x i :=
    g.commutes ⟨x i, subset_adjoin D _ (Set.mem_range_self i)⟩
  have hy (g : K ≃ₐ[V] K) (i : Fin 4) : σ g (ρ (x i / x j)) = ρ (x i / x j) := by
    rw [hact g _ (hj i), map_div₀, hx, hx]
  exact Desc322.exclude_rational_coordinate_field σ τ hc hsafe ha
    (fun i => ρ (x i / x j)) hy h0 ⟨j, h1⟩
end Param322
namespace Join322
open Tree322 Vert322 Curve322 Set
variable {C M H K V R : Type} [Field C] [Field M] [Field H] [Field K] [Field R] [Field V]
    [CharZero C] [CharZero M] [CharZero H] [CharZero V] [IsAlgClosed C] [IsAlgClosed M] [IsAlgClosed H]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    [Algebra C K] [Algebra K H] [IsScalarTower C K H] [Algebra C R]
    [Algebra V K] [Algebra V H] [IsScalarTower V K H] [Normal V K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem near_conjugate (t : H) (v : AbsoluteValue H ℝ) (hv : Place M v) (hvt : 1 < v t)
    (q : H) (hq : q ∈ IntermediateField.adjoin M {t})
    (a : M) (ha : v (q - algebraMap M H a) < 1)
    (γ : H ≃+* H) (hγ : γ q = q)
    (hw : Place M (v.comp γ.toRingHom.injective)) (hwt : 1 < v (γ t)) :
    v (γ (algebraMap M H a) - algebraMap M H a) < 1 := by
  have h : v (γ (q - algebraMap M H a)) < 1 :=
    inf_adjoin_lt_one t v _ hv hw hvt hwt _ ((IntermediateField.adjoin M {t}).sub_mem hq
        ((IntermediateField.adjoin M {t}).algebraMap_mem a)) ha
  rw [map_sub, hγ, ← v.map_neg, neg_sub] at h
  have h' := (hv.1 _ _).trans_lt (max_lt h ha)
  rwa [sub_add_sub_cancel] at h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem descent_false [Algebra.IsAlgebraic K H]
    (t : H) (ht : Transcendental M t) [Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H]
    (hthin : ∀ a : M, Transcendental C a → Algebra.IsAlgebraic (IntermediateField.adjoin C {a}) M)
    (hik : ∀ a : K, algebraMap K H a ∈ IntermediateField.adjoin M {t})
    (hs : Geo322.Safe V)
    (hc : ∀ (g : K ≃ₐ[V] K) a, g a ∈ range (algebraMap C K) ↔ a ∈ range (algebraMap C K))
    (w : AbsoluteValue K ℝ) (hw : Place C w)
    (hwg : ∀ (g : K ≃ₐ[V] K) a, w (g a) = w a)
    (hsat : ∃ a:K, 1 < w a ∧ ∃ p : Polynomial M, algebraMap K H a = Polynomial.aeval t p)
    (ρ : K → R) (hr : Red w ρ) (hρ : ∀ c:C, ρ (algebraMap C K c) = algebraMap C R c)
    (q : Fin 4 → K) (hq : ∀ i, w (q i) ≤ 1)
    (hfix : ∀ i, q i ∈ range (algebraMap V K))
    (heq : (∑ i, ρ (q i) ^ 4) = 0)
    (htr : ∃ i, Transcendental C (ρ (q i)))
    (hn : Irrat C (IntermediateField.adjoin C (range (ρ ∘ q)))) : False := by
  let i := IsScalarTower.toAlgHom C K H
  obtain ⟨a, ha, p, hp⟩ := hsat
  have good (u : AbsoluteValue H ℝ) (hu : IsNonarchimedean u)
      (he : ∀ b : K, u (algebraMap K H b) = w b) : Place M u ∧ 1 < u t := by
    have hm := place_of_irrat_residue i t ht hthin hik w hw ρ hr hρ q hq htr hn u hu he
    refine ⟨hm, one_lt_of_exists_aeval t u hm ⟨p, ?_⟩⟩
    rw [← hp, he]
    exact ha
  obtain ⟨v,hv,he⟩ := norm_extends K H w hw.1
  obtain ⟨hm,htv⟩ := good v hv he
  obtain ⟨y,hy,hyn,hy0,hys⟩ := lift_residue_quartic i t ht w hw ρ hr hρ q hq htr hn v hm htv he
  let Y := algebraMap M H ∘ y
  have close (γ : H ≃+* H) (hg : ∀ b : K, v (γ (algebraMap K H b)) = w b)
      (hf : ∀ j, γ (algebraMap K H (q j)) = algebraMap K H (q j)) :
      ∀ j, v (γ (Y j) - Y j) < 1 := by
    let u := v.comp γ.toRingHom.injective
    have hu : IsNonarchimedean u := by
      intro a b
      change v (γ (a+b)) ≤ max (v (γ a)) (v (γ b))
      rw [map_add]
      exact hv _ _
    obtain ⟨h,h'⟩ := good u hu hg
    exact fun j => near_conjugate t v hm htv _ (hik (q j)) (y j) (hy j) γ (hf j) h h'
  have fixed (τ : H ≃ₐ[V] H) (j) : τ (Y j) = Y j := by
    obtain ⟨hτ,hτC,hτv⟩ := restrict_normal_preserves hc w hwg v he τ
    refine Diff322.conjugate_fixed (K:=K) t ht ?_ ?_ hthin v hm htv y hyn ?_ τ.toRingEquiv hτ hτC
       (close τ.toRingEquiv hτv ?_) j
    · rintro _ ⟨a,rfl⟩
      exact hik a
    · rintro _ ⟨c,rfl⟩
      exact ⟨algebraMap C K c,(IsScalarTower.algebraMap_apply C K H c).symm⟩
    · intro γ hγ
      exact close γ (fun a => by rw [hγ _ (mem_range_self a),he]) (fun _ => hγ _ (mem_range_self _))
    · intro l
      obtain ⟨d,hd⟩ := hfix l
      rw [← hd, ← IsScalarTower.algebraMap_apply V K H]
      exact τ.commutes _
  let _ := Algebra.IsAlgebraic.trans V K H
  have hY : ∑ j, (Y j)^4 = 0 := by
    simpa only [Y,Function.comp_apply,map_sum,map_pow,map_zero] using congrArg (algebraMap M H) (hys heq)
  obtain ⟨j,hj⟩ := htr
  have hj0 : y j = 0 := (algebraMap M H).injective
    ((fixed_quartic_zero hs Y fixed hY j).trans (map_zero _).symm)
  exact hj (by rw [(hy0 j).mpr hj0]; exact isAlgebraic_zero)
end Join322
namespace Join322
open Tree322 Set IntermediateField
variable {D C M H K : Type} [Field D] [Field C] [Field M] [Field H] [Field K]
    [CharZero C] [CharZero M] [CharZero H] [CharZero K]
    [IsAlgClosed C] [IsAlgClosed M] [IsAlgClosed H]
    [Algebra D C] [Algebra.IsAlgebraic D C] [Algebra C K] [Algebra D K] [IsScalarTower D C K]
    [Algebra C M] [Algebra M H] [Algebra C H] [IsScalarTower C M H]
    [Algebra K H] [IsScalarTower C K H] [Algebra.IsAlgebraic K H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_X (t : H) (ht : Transcendental M t) [Algebra.IsAlgebraic (adjoin M {t}) H]
    (hthin : ∀ a : M, Transcendental C a → Algebra.IsAlgebraic (adjoin C {a}) M)
    (x : Fin 4 → K) (hg : adjoin C (range x) = ⊤)
    (hpoly : ∀ j, ∃ p : Polynomial M, algebraMap K H (x j) = Polynomial.aeval t p)
    (hs : Geo322.Safe (adjoin D (range x)))
    (n : C) (hsum : (∑ j, x j ^ 4) = algebraMap C K n)
    (v : Space C x)
    (hv : ∀ (g : K ≃ₐ[adjoin D (range x)] K) a, av v (g a) = av v a) : False := by
  let V := adjoin D (range x)
  let U := adjoin M {t}
  let _ : Normal V K := Param322.normal_param_adjoin (D := D) x hg
  have hik (b : K) : algebraMap K H b ∈ U := by
    have hb : b ∈ adjoin C (range x) := by rw [hg]; exact mem_top
    induction hb using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      obtain ⟨p,hp⟩ := hpoly j
      rw [hp]
      exact (mem_adjoin_simple_iff M _).mpr ⟨p,1,by simp⟩
    | algebraMap a =>
      rw [← IsScalarTower.algebraMap_apply C K H, IsScalarTower.algebraMap_apply C M H]
      exact U.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact U.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact U.inv_mem hx
  obtain ⟨R, _, _, ρ, j, hr,hρ,hq,_,h0,htr,hn⟩ :=
    Param322.reduction_with_equation (D:=D) x hg hs n hsum v hv
  obtain ⟨l,hl⟩ := v.property.sat
  refine descent_false t ht hthin hik hs (Param322.param_const_iff (D := D) (C := C) x)
    (av v) ⟨av_nonarch v, fun c hc => (av_eq v _).trans (v.property.triv c hc)⟩ hv
    ⟨x l, ?_, hpoly l⟩ ρ hr hρ (fun i => x i / x j) hq ?_ h0 htr hn
  · rw [av_eq,hl]
    norm_num
  intro i
  have hm (a : Fin 4) : x a ∈ V := subset_adjoin _ _ (mem_range_self a)
  exact ⟨⟨x i / x j, V.div_mem (hm i) (hm j)⟩,rfl⟩
end Join322
namespace Join322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relative_variable {N H : Type} [Field N] [Field H] [Algebra N H]
    (t : H) (ht : Transcendental N t)
    [Algebra.IsAlgebraic (IntermediateField.adjoin N {t}) H] :
    let M := algebraicClosure N H
    Transcendental M t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin M {t}) H ∧
      ∀ p : Polynomial N, ∃ q : Polynomial M, aeval t p = aeval t q := by
  let M := algebraicClosure N H
  refine ⟨ht.algebraicClosure, ?_, fun p =>
    ⟨p.map (algebraMap N M), (aeval_map_algebraMap M t p).symm⟩⟩
  let A := IntermediateField.adjoin N {t}
  let B := IntermediateField.adjoin M {t}
  have h : A ≤ B.restrictScalars N := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self M t))
  let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower A B H := .of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := A) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ratFunc_variable {N H : Type} [Field N] [Field H] [Algebra N H]
    [Algebra (RatFunc N) H] [IsScalarTower N (RatFunc N) H]
    [Algebra.IsAlgebraic (RatFunc N) H] :
    let t := algebraMap (RatFunc N) H RatFunc.X
    Transcendental N t ∧ Algebra.IsAlgebraic (IntermediateField.adjoin N {t}) H ∧
      ∀ p : Polynomial N, algebraMap (RatFunc N) H (Tree322.emb p) = aeval t p := by
  refine ⟨(transcendental_algebraMap_iff (algebraMap (RatFunc N) H).injective).mpr
    RatFunc.transcendental_X, ?_, ?_⟩
  · let A := IntermediateField.adjoin N {(RatFunc.X : RatFunc N)}
    have : Algebra.IsAlgebraic A (RatFunc N) := by
      unfold A
      rw [RatFunc.adjoin_X]
      infer_instance
    have : Algebra.IsAlgebraic A H := Algebra.IsAlgebraic.trans A (RatFunc N) H
    exact Algebra.IsAlgebraic.tower_top (K := A) _
  · intro p
    rw [aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
end Join322
namespace Join322
open Tree322 Set IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem from_original {D C N K : Type} [Field D] [Field C] [Field N] [Field K]
    [CharZero C] [CharZero N] [CharZero K] [IsAlgClosed C]
    [Algebra D C] [Algebra.IsAlgebraic D C] [Algebra C K] [Algebra D K] [IsScalarTower D C K]
    [Algebra C N] [Algebra C (RatFunc N)] [Algebra K (RatFunc N)]
    [FiniteDimensional K (RatFunc N)]
    (hck : ∀ a:C, algebraMap C (RatFunc N) a =
      algebraMap K (RatFunc N) (algebraMap C K a))
    (ht : ∀ a : C, algebraMap C (RatFunc N) a = RatFunc.C (algebraMap C N a))
    (hthin : Thin C N) (P : Fin 4 → Polynomial N)
    (x : Fin 4 → K) (hg : adjoin C (range x) = ⊤)
    (hx : ∀ j, algebraMap K (RatFunc N) (x j) = emb (P j))
    (hs : Geo322.Safe (adjoin D (range x)))
    (n : C) (hsum : (∑ j, x j ^ 4) = algebraMap C K n)
    (v : Space C x)
    (hv : ∀ (g : K ≃ₐ[adjoin D (range x)] K) a, av v (g a) = av v a) : False := by
  have htw := IsScalarTower.of_algebraMap_eq (R := C) (S := N) (A := RatFunc N)
    (fun a => by rw [ht, RatFunc.algebraMap_eq_C])
  let H := AlgebraicClosure (RatFunc N)
  let M := algebraicClosure N H
  let _ : IsAlgClosed M := IsAlgClosure.isAlgClosed N
  let t := algebraMap (RatFunc N) H RatFunc.X
  obtain ⟨htn,_,he⟩ := ratFunc_variable (N := N) (H := H)
  obtain ⟨htm,_,he'⟩ := relative_variable t htn
  have hcmh := IsScalarTower.of_algebraMap_eq (R := C) (S := ↥M) (A := H) (fun a => by
    rw [IsScalarTower.algebraMap_apply C N H, IsScalarTower.algebraMap_apply C N M,
      ← IsScalarTower.algebraMap_apply N M H])
  have hckh := IsScalarTower.of_algebraMap_eq (R := C) (S := K) (A := H) (fun a => by
    rw [IsScalarTower.algebraMap_apply C (RatFunc N) H, IsScalarTower.algebraMap_apply K (RatFunc N) H,
      ← hck])
  let _ : Algebra.IsAlgebraic K H := Algebra.IsAlgebraic.trans K (RatFunc N) H
  refine from_X t htm (Vert322.algebraic_of_thin (M := M) hthin) x hg ?_ hs n hsum v hv
  intro j
  obtain ⟨p,hp⟩ := he' (P j)
  exact ⟨p, by rw [IsScalarTower.algebraMap_apply K (RatFunc N) H, hx, he]; exact hp⟩
end Join322
namespace Param322
open Join322 Tree322 Set IntermediateField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_family : NoFamily := by
  intro D C N _ _ _ _ _ _ _ _ _ _ _ _ hcomp ht P hp hthin hf hs n hsum
  let K := adjoin C (range (emb ∘ P))
  let x : Fin 4 → K := fun i => ⟨emb (P i), subset_adjoin C _ (mem_range_self i)⟩
  have hx (i : Fin 4) : (x i : RatFunc N) = emb (P i) := rfl
  have hg := coord_adjoin P x hx
  let _ : Algebra D K := ((algebraMap C K).comp (algebraMap D C)).toAlgebra
  have tw := IsScalarTower.of_algebraMap_eq (R := D) (S := C) (A := ↥K) (fun _ => rfl)
  let V := adjoin D (range x)
  let _ : Normal V K := normal_param_adjoin (D := D) x hg
  have hfix (g : K ≃ₐ[V] K) (i) : g (x i) = x i :=
    g.commutes ⟨x i, subset_adjoin D _ (mem_range_self i)⟩
  obtain ⟨v,hv⟩ := coord_fixed ht P hp hthin hf x hx V hfix
    (param_const_iff (D := D) (C := C) x)
  have hsk : Geo322.Safe V := by
    refine small_adjoin_safe (k := D) (D := D) (algebraMap K (RatFunc N)) (range x) ∅ ?_ ?_
    · rw [union_empty, ← range_comp, show algebraMap K (RatFunc N) ∘ x = emb ∘ P from rfl]
      exact hs
    intro d
    change algebraMap C (RatFunc N) (algebraMap D C d) ∈ _
    rw [← hcomp]
    exact IntermediateField.algebraMap_mem _ _
  refine from_original (C := C) (N := N) (D := D) (K := ↥K) (fun _ => rfl) ht hthin P x hg hx hsk n ?_ v hv
  apply (algebraMap K (RatFunc N)).injective
  rw [map_sum]
  simp only [map_pow]
  exact hsum
end Param322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem quartic_subpower (c : ℝ) (hc : 0 < c) :
    {n : ℕ | (n : ℝ) ^ c < Erdos322.representationCount 4 n}.Finite := by
  by_contra h
  obtain ⟨u,S,hu,hv,hr⟩ := Ac322.rich_of_quartic c hc h
  exact Ac322.no_rich (Ac322.from_family Param322.no_family) u hu S hv hr

